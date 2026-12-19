module

public import DisjointUnions.Stars.Model
public import DisjointUnions.Stars.Chi

/-!
# Disjoint unions, stars: all families are hit at one fixed corner

`prod_lb`: a product of nearly constant `[0,1]`-valued functions has mean close to the product of
the means.  `perv`: for a fixed corner `v`, the conditional probabilities of the `q` families
given the labels are simultaneously large with probability bounded below.
-/

@[expose] public section

open Finset

namespace DUStar

lemma pv_prod_ge {ι : Type*} (s : Finset ι) (x y : ι → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1) :
    ∏ i ∈ s, y i - ∑ i ∈ s, |x i - y i| ≤ ∏ i ∈ s, x i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    have hY0 : 0 ≤ ∏ i ∈ s, y i := Finset.prod_nonneg fun i _ => (hy i).1
    have hY1 : ∏ i ∈ s, y i ≤ 1 := Finset.prod_le_one₀ (fun i _ => (hy i).1) fun i _ => (hy i).2
    have hS0 : 0 ≤ ∑ i ∈ s, |x i - y i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    have hd0 : 0 ≤ |x a - y a| := abs_nonneg _
    have hd1 : y a - x a ≤ |x a - y a| := by rw [abs_sub_comm]; exact le_abs_self _
    have h1 := mul_nonneg (hx a).1 (sub_nonneg.2 ih)
    have h2 := mul_nonneg hS0 (sub_nonneg.2 (hx a).2)
    have h3 := mul_nonneg (sub_nonneg.2 hd1) hY0
    have h4 := mul_nonneg hd0 (sub_nonneg.2 hY1)
    nlinarith

/-- product of nearly constant functions: abstract second-moment bound -/
theorem prod_lb {Ω : Type*} [Fintype Ω] (W : Ω → ℝ) (hW0 : ∀ ω, 0 ≤ W ω) (hW1 : ∑ ω, W ω = 1)
    (q : ℕ) (h : Fin q → Ω → ℝ) (h0 : ∀ c ω, 0 ≤ h c ω) (h1 : ∀ c ω, h c ω ≤ 1)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hvar : ∀ c, ∑ ω, W ω * h c ω ^ 2 ≤ (∑ ω, W ω * h c ω) ^ 2 + δ ^ 2) :
    ∏ c, (∑ ω, W ω * h c ω) - q * δ ≤ ∑ ω, W ω * ∏ c, h c ω := by
  obtain ⟨μ, hμ⟩ : ∃ μ : Fin q → ℝ, ∀ c, μ c = ∑ ω, W ω * h c ω := ⟨_, fun _ => rfl⟩
  simp only [← hμ]
  have hμ0 : ∀ c, 0 ≤ μ c := fun c => by
    rw [hμ]; exact Finset.sum_nonneg fun ω _ => mul_nonneg (hW0 ω) (h0 c ω)
  have hμ1 : ∀ c, μ c ≤ 1 := fun c => by
    rw [hμ, ← hW1]
    exact Finset.sum_le_sum fun ω _ => mul_le_of_le_one_right (hW0 ω) (h1 c ω)
  have hdev : ∀ c, ∑ ω, W ω * |h c ω - μ c| ≤ δ := by
    intro c
    have hj := sq_sum_le_sum_sq W (fun ω => |h c ω - μ c|) hW0 hW1
    have he : ∑ ω, W ω * |h c ω - μ c| ^ 2 = ∑ ω, W ω * h c ω ^ 2 - μ c ^ 2 := by
      have : ∑ ω, W ω * |h c ω - μ c| ^ 2 =
          ∑ ω, W ω * h c ω ^ 2 - 2 * μ c * ∑ ω, W ω * h c ω + μ c ^ 2 * ∑ ω, W ω := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun ω _ => by rw [sq_abs]; ring
      rw [this, hW1, ← hμ]
      ring
    have hv := hvar c
    rw [← hμ] at hv
    have : (∑ ω, W ω * |h c ω - μ c|) ^ 2 ≤ δ ^ 2 := by
      linarith
    exact (abs_le_of_sq_le_sq' this hδ).2
  have hpt : ∀ ω, W ω * (∏ c, μ c - ∑ c, |h c ω - μ c|) ≤ W ω * ∏ c, h c ω := fun ω =>
    mul_le_mul_of_nonneg_left
      (pv_prod_ge univ (fun c => h c ω) μ (fun c => ⟨h0 c ω, h1 c ω⟩) fun c => ⟨hμ0 c, hμ1 c⟩)
      (hW0 ω)
  have hsum := Finset.sum_le_sum fun ω (_ : ω ∈ univ) => hpt ω
  have hL : ∑ ω, W ω * (∏ c, μ c - ∑ c, |h c ω - μ c|) =
      ∏ c, μ c - ∑ c, ∑ ω, W ω * |h c ω - μ c| := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hW1, one_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
  have hq : ∑ c : Fin q, ∑ ω, W ω * |h c ω - μ c| ≤ q * δ := by
    calc _ ≤ ∑ _c : Fin q, δ := Finset.sum_le_sum fun c _ => hdev c
      _ = q * δ := by simp
  linarith

lemma pv_sum_wLab (m L : ℕ) (ε : ℝ) : ∑ l, wLab m L ε l = 1 := by
  rw [Fintype.sum_option]
  simp [wLab]

lemma pv_tt_none {m L : ℕ} (v : Fin m → Fin (L + 1)) (p' : ℝ) :
    tt (bern p') (gA v) (none : Lab m L) = p' := by
  simp [tt, gA, bern]

lemma pv_tt_some {m L : ℕ} (v : Fin m → Fin (L + 1)) (p' : ℝ) (x : Fin m × Fin L) :
    tt (bern p') (gA v) (some x : Lab m L) = if x.2.val < (v x.1).val then 1 else 0 := by
  obtain ⟨j, h⟩ := x
  by_cases hh : h.val < (v j).val <;> simp [tt, gA, bern, hh]

lemma pv_cE_nonneg {m L n : ℕ} (v : Fin m → Fin (L + 1)) {p' : ℝ} (h0 : 0 ≤ p') (h1 : p' ≤ 1)
    (G : Finset (Fin n) → Prop) (ℓ : Fin n → Lab m L) :
    0 ≤ cE (bern p') (gA v) (ind G) ℓ ∧ cE (bern p') (gA v) (ind G) ℓ ≤ 1 := by
  have hi : ∀ z, 0 ≤ ind G z ∧ ind G z ≤ 1 := fun z => by
    unfold ind; split_ifs <;> norm_num
  constructor
  · exact Finset.sum_nonneg fun b _ => mul_nonneg (pw_nonneg (bern_nonneg h0 h1) b) (hi _).1
  · rw [← sum_pw_one (ι := Fin n) (sum_bern p')]
    exact Finset.sum_le_sum fun b _ =>
      mul_le_of_le_one_right (pw_nonneg (bern_nonneg h0 h1) b) (hi _).2

/-- first and second moment of one family at a fixed corner -/
lemma pv_moments (n m L : ℕ) (ε p τ θ : ℝ) (hθd : θ = m * L * ε) (hε : 0 < ε) (hτ0 : 0 < τ)
    (hτ1 : τ ≤ 1) (hp : 0 < p) (hθ : θ ≤ 1 / 4) (h3 : 3 * θ ≤ p)
    (hM : 16 * (n : ℝ) * θ ^ 2 ≤ τ ^ 2 * p)
    (P : ℝ) (hP0 : p ≤ P) (hP1 : P ≤ 1 / 4)
    (G : Finset (Fin n) → Prop) (hG : τ ≤ mu n P G) (v : Fin m → Fin (L + 1)) :
    τ / 2 ≤ ∑ ℓ : Fin n → Lab m L, pw (wLab m L ε) ℓ * cE (bern (P / (1 - θ))) (gA v) (ind G) ℓ ∧
    ∑ ℓ : Fin n → Lab m L, pw (wLab m L ε) ℓ * cE (bern (P / (1 - θ))) (gA v) (ind G) ℓ ^ 2 ≤
      (∑ ℓ : Fin n → Lab m L, pw (wLab m L ε) ℓ * cE (bern (P / (1 - θ))) (gA v) (ind G) ℓ) ^ 2
        + 3 * θ / p := by
  have hθ0 : 0 ≤ θ := by rw [hθd]; positivity
  have h1θ : 0 < 1 - θ := by linarith
  obtain ⟨p', hp'⟩ : ∃ p', p' = P / (1 - θ) := ⟨_, rfl⟩
  rw [← hp']
  have hPp : (1 - θ) * p' = P := by rw [hp']; field_simp
  have hp'0 : 0 ≤ p' := by rw [hp']; exact div_nonneg (by linarith) h1θ.le
  have hp'1 : p' ≤ 1 / 3 := by rw [hp', div_le_iff₀ h1θ]; linarith
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = ∑ x : Fin m × Fin L, if x.2.val < (v x.1).val then (1 : ℝ) else 0 :=
    ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by
    rw [hK]; exact Finset.sum_nonneg fun x _ => by split_ifs <;> norm_num
  have hK1 : K ≤ m * L := by
    rw [hK]
    calc _ ≤ ∑ _x : Fin m × Fin L, (1 : ℝ) := Finset.sum_le_sum fun x _ => by split_ifs <;> norm_num
      _ = m * L := by simp
  obtain ⟨a, ha⟩ : ∃ a, a = ε * K := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; exact mul_nonneg hε.le hK0
  have ha1 : a ≤ θ := by rw [ha, hθd]; nlinarith
  have hsqi : ∀ x : Fin m × Fin L, (if x.2.val < (v x.1).val then (1 : ℝ) else 0) ^ 2 =
      if x.2.val < (v x.1).val then 1 else 0 := fun x => by split_ifs <;> norm_num
  have hmean : ∑ l, wLab m L ε l * tt (bern p') (gA v) l = P + a := by
    rw [Fintype.sum_option]
    simp only [pv_tt_none, pv_tt_some, wLab]
    rw [← Finset.mul_sum, ← hK, ← hθd, hPp, ha]
  have hsq : ∑ l, wLab m L ε l * tt (bern p') (gA v) l ^ 2 = P * p' + a := by
    rw [Fintype.sum_option]
    simp only [pv_tt_none, pv_tt_some, wLab, hsqi]
    rw [← Finset.mul_sum, ← hK, ← hθd, ← hPp, ha]
    ring
  have hΛ1 := pv_sum_wLab m L ε
  have hΛ0 : ∀ l, 0 ≤ wLab m L ε l := by
    intro l
    cases l with
    | none => simp only [wLab]; rw [← hθd]; exact h1θ.le
    | some x => exact hε.le
  have hm := cE_mean (wLab m L ε) (bern p') (gA v) hΛ1 (sum_bern p') hmean (ind G)
  have hshift : mu n P G - τ / 2 ≤ mu n (P + a) G := by
    refine mu_shift n (by linarith) (by linarith) hτ0.le hτ1 ?_ G
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have e1 : (P + a - P) ^ 2 ≤ θ ^ 2 := by
      have : P + a - P = a := by ring
      rw [this]; nlinarith
    have e2 : 2 * (n : ℝ) * (P + a - P) ^ 2 ≤ 2 * n * θ ^ 2 :=
      mul_le_mul_of_nonneg_left e1 (by positivity)
    have e3 : 3 / 4 * p ≤ P * (1 - P) := by nlinarith
    have e4 : τ ^ 2 / 4 * (3 / 4 * p) ≤ τ ^ 2 / 4 * (P * (1 - P)) :=
      mul_le_mul_of_nonneg_left e3 (by positivity)
    have e5 : 0 ≤ τ ^ 2 * p := by positivity
    linarith
  have hμ : τ / 2 ≤ mu n (P + a) G := by linarith
  refine ⟨by rw [hm, ← mu_eq_ind]; exact hμ, ?_⟩
  have hρ0 : 0 ≤ 3 * θ / p := by positivity
  have hρ1 : 3 * θ / p ≤ 1 := by rw [div_le_one hp]; exact h3
  have hc : ∑ l, wLab m L ε l * tt (bern p') (gA v) l ^ 2 - (P + a) ^ 2 ≤
      3 * θ / p * ((P + a) * (1 - (P + a))) := by
    rw [hsq]
    have hA : p / 2 ≤ (P + a) * (1 - (P + a)) := by nlinarith
    have hB : 3 * θ / p * (p / 2) ≤ 3 * θ / p * ((P + a) * (1 - (P + a))) :=
      mul_le_mul_of_nonneg_left hA hρ0
    have hB' : 3 * θ / p * (p / 2) = 3 * θ / 2 := by field_simp
    have hC : p' - P = θ * p' := by rw [← hPp]; ring
    have hD : P * p' ≤ 1 / 12 := by nlinarith
    have hE : P * p' * θ ≤ 1 / 12 * θ := mul_le_mul_of_nonneg_right hD hθ0
    have hF : P * p' + a - (P + a) ^ 2 = a - 2 * P * a - a ^ 2 + P * (p' - P) := by ring
    have hPa : 0 ≤ P * a := mul_nonneg (by linarith) ha0
    have hG' : P * (θ * p') = P * p' * θ := by ring
    rw [hF, hC, hG']
    linarith [sq_nonneg a]
  have hs := cE_sq (wLab m L ε) (bern p') (gA v) hΛ0 (bern_nonneg hp'0 (by linarith))
    hΛ1 (sum_bern p') hmean hρ0 hρ1 hc (ind G)
  rw [← hm] at hs
  have hP0' : 0 ≤ P + a := by linarith
  have hP1' : P + a ≤ 1 := by linarith
  have hI : ∑ z : Fin n → Bool, pw (bern (P + a)) z * ind G z ^ 2 ≤ 1 := by
    rw [← sum_pw_one (ι := Fin n) (sum_bern (P + a))]
    refine Finset.sum_le_sum fun z _ =>
      mul_le_of_le_one_right (pw_nonneg (bern_nonneg hP0' hP1') z) ?_
    unfold ind; split_ifs <;> norm_num
  have hX := mul_le_mul_of_nonneg_left hI hρ0
  have hY : 0 ≤ 3 * θ / p * (∑ ℓ : Fin n → Lab m L,
      pw (wLab m L ε) ℓ * cE (bern p') (gA v) (ind G) ℓ) ^ 2 :=
    mul_nonneg hρ0 (sq_nonneg _)
  linarith

/-- for every fixed corner `v`, all families are hit at once with probability ≥ ½(τ/2)^q -/
theorem perv (n m L q : ℕ) (ε p τ : ℝ) (hε : 0 < ε) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hp : 0 < p)
    (hθ : (m : ℝ) * L * ε ≤ 1 / 4)
    (hV : 12 * (q : ℝ) ^ 2 * (m * L * ε) ≤ p * (τ / 2) ^ (2 * q))
    (hM : 16 * (n : ℝ) * (m * L * ε) ^ 2 ≤ τ ^ 2 * p)
    (P : Fin q → ℝ) (hP : ∀ c, p ≤ P c ∧ P c ≤ 1 / 4)
    (G : Fin q → Finset (Fin n) → Prop) (hG : ∀ c, τ ≤ mu n (P c) (G c))
    (v : Fin m → Fin (L + 1)) :
    1 / 2 * (τ / 2) ^ q ≤
      ∑ ℓ : Fin n → Lab m L, pw (wLab m L ε) ℓ *
        ∏ c, cE (bern (P c / (1 - m * L * ε))) (gA v) (ind (G c)) ℓ := by
  have hΛ0 : ∀ l, 0 ≤ wLab m L ε l := by
    intro l
    cases l with
    | none => simp only [wLab]; linarith
    | some x => exact hε.le
  have hW1 : ∑ ℓ : Fin n → Lab m L, pw (wLab m L ε) ℓ = 1 := sum_pw_one (pv_sum_wLab m L ε)
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, pow_zero, hW1]
    norm_num
  obtain ⟨θ, hθd⟩ : ∃ θ : ℝ, θ = m * L * ε := ⟨_, rfl⟩
  rw [← hθd] at hθ hV hM ⊢
  have hθ0 : 0 ≤ θ := by rw [hθd]; positivity
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hT0 : 0 < (τ / 2) ^ q := by positivity
  have hT1 : (τ / 2) ^ q ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
  have hT2 : (τ / 2) ^ (2 * q) = ((τ / 2) ^ q) ^ 2 := by rw [mul_comm, pow_mul]
  rw [hT2] at hV
  have h3 : 3 * θ ≤ p := by
    have hq2 : (1 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
    have e1 : 12 * θ ≤ 12 * (q : ℝ) ^ 2 * θ := by
      nlinarith [mul_nonneg hθ0 (sub_nonneg.2 hq2)]
    have e2 : p * ((τ / 2) ^ q) ^ 2 ≤ p := by
      have : ((τ / 2) ^ q) ^ 2 ≤ 1 := pow_le_one₀ hT0.le hT1
      nlinarith
    linarith
  set δ : ℝ := (τ / 2) ^ q / (2 * q) with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hδ2 : 3 * θ / p ≤ δ ^ 2 := by
    rw [hδ, div_pow, div_le_div_iff₀ hp (by positivity)]
    nlinarith
  have hqδ : (q : ℝ) * δ = (τ / 2) ^ q / 2 := by rw [hδ]; field_simp
  have hmom := fun c => pv_moments n m L ε p τ θ hθd hε hτ0 hτ1 hp hθ h3 hM (P c) (hP c).1
    (hP c).2 (G c) (hG c) v
  have hp'0 : ∀ c, 0 ≤ P c / (1 - θ) := fun c => div_nonneg (by linarith [(hP c).1]) (by linarith)
  have hp'1 : ∀ c, P c / (1 - θ) ≤ 1 := fun c => by
    rw [div_le_one (by linarith)]; linarith [(hP c).2]
  have key := prod_lb (fun ℓ : Fin n → Lab m L => pw (wLab m L ε) ℓ) (fun ℓ => pw_nonneg hΛ0 ℓ)
    hW1 q (fun c ℓ => cE (bern (P c / (1 - θ))) (gA v) (ind (G c)) ℓ)
    (fun c ℓ => (pv_cE_nonneg v (hp'0 c) (hp'1 c) (G c) ℓ).1)
    (fun c ℓ => (pv_cE_nonneg v (hp'0 c) (hp'1 c) (G c) ℓ).2) δ hδ0
    (fun c => (hmom c).2.trans (by linarith))
  have hprod : (τ / 2) ^ q ≤ ∏ c : Fin q, ∑ ℓ : Fin n → Lab m L,
      pw (wLab m L ε) ℓ * cE (bern (P c / (1 - θ))) (gA v) (ind (G c)) ℓ := by
    calc (τ / 2) ^ q = ∏ _c : Fin q, τ / 2 := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ _ := Finset.prod_le_prod₀ (fun c _ => by positivity) fun c _ => (hmom c).1
  linarith

end DUStar
