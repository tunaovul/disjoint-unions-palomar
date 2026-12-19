module

public import DisjointUnions.Stars.Defs

/-!
# Disjoint unions, stars: `μ_p` moves little when `p` moves little (chi-square bound)
-/

@[expose] public section

open Finset

namespace DUStar

lemma pw_pos {ι α : Type*} [Fintype ι] {w : α → ℝ} (hw : ∀ a, 0 < w a) (ω : ι → α) :
    0 < pw w ω := Finset.prod_pos fun i _ => hw (ω i)

lemma bern_pos {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (b : Bool) : 0 < bern p b := by
  cases b <;> simp [bern] <;> linarith

lemma one_add_pow_le {x : ℝ} (hx : 0 ≤ x) (n : ℕ) (h : 2 * n * x ≤ 1) :
    (1 + x) ^ n ≤ 1 + 2 * n * x := by
  have key : ∀ k : ℕ, k ≤ n → (1 + x) ^ k ≤ 1 + 2 * k * x := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have ih' := ih (Nat.le_of_succ_le hk)
      have hkn : (k : ℝ) ≤ n := by exact_mod_cast Nat.le_of_succ_le hk
      have h2 : 2 * (k : ℝ) * x ≤ 1 := by nlinarith
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      rw [pow_succ]
      push_cast
      have h3 : (1 + x) ^ k * (1 + x) ≤ (1 + 2 * k * x) * (1 + x) :=
        mul_le_mul_of_nonneg_right ih' (by linarith)
      nlinarith [mul_nonneg hx (sub_nonneg.mpr h2)]
  exact key n le_rfl

/-- the chi-square sum tensorises -/
lemma sum_sq_div (n : ℕ) (p q : ℝ) :
    ∑ z : Fin n → Bool, pw (bern q) z ^ 2 / pw (bern p) z
      = (q ^ 2 / p + (1 - q) ^ 2 / (1 - p)) ^ n := by
  have h1 : ∀ z : Fin n → Bool, pw (bern q) z ^ 2 / pw (bern p) z
      = pw (fun b => bern q b ^ 2 / bern p b) z := by
    intro z
    simp only [pw, Finset.prod_div_distrib, Finset.prod_pow]
  simp only [h1]
  rw [sum_pw]
  simp [bern]

theorem mu_shift (n : ℕ) {p q τ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (h : 2 * n * (q - p) ^ 2 ≤ τ ^ 2 / 4 * (p * (1 - p))) (F : Finset (Fin n) → Prop) :
    mu n p F - τ / 2 ≤ mu n q F := by
  classical
  set W : (Fin n → Bool) → ℝ := pw (bern p) with hW
  set W' : (Fin n → Bool) → ℝ := pw (bern q) with hW'
  set I : (Fin n → Bool) → ℝ := fun z => if F (supp z) then 1 else 0 with hI
  have hWpos : ∀ z, 0 < W z := fun z => pw_pos (bern_pos hp0 hp1) z
  have hI01 : ∀ z, I z = 0 ∨ I z = 1 := by
    intro z; simp only [hI]; split_ifs <;> simp
  have hI0 : ∀ z, 0 ≤ I z := fun z => by rcases hI01 z with h | h <;> simp [h]
  have hI1 : ∀ z, I z ≤ 1 := fun z => by rcases hI01 z with h | h <;> simp [h]
  have hsW : ∑ z, W z = 1 := sum_pw_one (sum_bern p)
  have hsW' : ∑ z, W' z = 1 := sum_pw_one (sum_bern q)
  have hmup : mu n p F = ∑ z, W z * I z := by
    unfold mu; exact Finset.sum_congr rfl fun z _ => by simp only [hW, hI]
  have hmuq : mu n q F = ∑ z, W' z * I z := by
    unfold mu; exact Finset.sum_congr rfl fun z _ => by simp only [hW', hI]
  have hdiff : mu n q F - mu n p F = ∑ z, (W' z - W z) * I z := by
    rw [hmup, hmuq, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun z _ => by ring
  -- Cauchy-Schwarz
  have hCS : (∑ z, (W' z - W z) * I z) ^ 2
      ≤ (∑ z, W z * I z) * (∑ z, (W' z - W z) ^ 2 / W z) := by
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    · intro z _; exact mul_nonneg (hWpos z).le (hI0 z)
    · intro z _; exact div_nonneg (sq_nonneg _) (hWpos z).le
    · intro z _
      have hne := (hWpos z).ne'
      apply le_of_eq
      rcases hI01 z with h0 | h0
      · simp [h0]
      · rw [h0]; field_simp
  have hf0 : 0 ≤ ∑ z, W z * I z :=
    Finset.sum_nonneg fun z _ => mul_nonneg (hWpos z).le (hI0 z)
  have hf1 : ∑ z, W z * I z ≤ 1 := by
    rw [← hsW]
    exact Finset.sum_le_sum fun z _ => by nlinarith [hWpos z, hI1 z]
  have hg : ∑ z, (W' z - W z) ^ 2 / W z = (q ^ 2 / p + (1 - q) ^ 2 / (1 - p)) ^ n - 1 := by
    rw [← sum_sq_div n p q]
    have : ∀ z, (W' z - W z) ^ 2 / W z = W' z ^ 2 / W z - 2 * W' z + W z := by
      intro z
      have hne := (hWpos z).ne'
      field_simp; ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsW, hsW']
    ring
  have hg0 : 0 ≤ ∑ z, (W' z - W z) ^ 2 / W z :=
    Finset.sum_nonneg fun z _ => div_nonneg (sq_nonneg _) (hWpos z).le
  -- the elementary bound
  have hpp : 0 < p * (1 - p) := mul_pos hp0 (by linarith)
  set x : ℝ := (q - p) ^ 2 / (p * (1 - p)) with hx
  have hx0 : 0 ≤ x := div_nonneg (sq_nonneg _) hpp.le
  have hbase : q ^ 2 / p + (1 - q) ^ 2 / (1 - p) = 1 + x := by
    have h1 : p ≠ 0 := hp0.ne'
    have h2 : 1 - p ≠ 0 := by linarith
    rw [hx]; field_simp; ring
  have h2nx : 2 * n * x ≤ τ ^ 2 / 4 := by
    rw [hx, ← mul_div_assoc, div_le_iff₀ hpp]; exact h
  have hτ2 : τ ^ 2 / 4 ≤ 1 := by nlinarith
  have hpow := one_add_pow_le hx0 n (h2nx.trans hτ2)
  have hgle : ∑ z, (W' z - W z) ^ 2 / W z ≤ τ ^ 2 / 4 := by
    rw [hg, hbase]; linarith
  have hsq : (mu n q F - mu n p F) ^ 2 ≤ (τ / 2) ^ 2 := by
    rw [hdiff]
    calc _ ≤ (∑ z, W z * I z) * (∑ z, (W' z - W z) ^ 2 / W z) := hCS
      _ ≤ 1 * (τ ^ 2 / 4) := mul_le_mul hf1 hgle hg0 zero_le_one
      _ = (τ / 2) ^ 2 := by ring
  have := abs_le_of_sq_le_sq' hsq (by linarith)
  linarith [this.1]

end DUStar
