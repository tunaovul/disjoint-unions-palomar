module

public import DisjointUnions.Stars.PerV
public import DisjointUnions.Stars.Geom
public import DisjointUnions.Stars.Box
public import DisjointUnions.Stars.Stmt

/-!
# The two-scale lemma (Lemma 4): assembly
-/

@[expose] public section

open Finset

namespace DUStar

theorem two_scale : TwoScaleStatement := by
  classical
  intro n m L q ε p τ hε hτ0 hτ1 hp hθ hV hM hC P hP G hG H hH0 hH
  have hθ0 : 0 ≤ (m : ℝ) * L * ε := by positivity
  have hα : 0 < 1 / 2 * (τ / 2) ^ q := by positivity
  have hβ : 0 < (1 / 2 * (τ / 2) ^ q) ^ (2 ^ m) := by positivity
  set β : ℝ := (1 / 2 * (τ / 2) ^ q) ^ (2 ^ m) with hβdef
  -- weights
  let u : Fin (L + 1) → ℝ := fun _ => 1 / ((L : ℝ) + 1)
  have hL : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  have hu0 : ∀ a, 0 ≤ u a := fun a => by simp only [u]; positivity
  have hu1 : ∑ a, u a = 1 := by
    simp only [u, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; field_simp
  have hpu0 : ∀ v : Fin m → Fin (L + 1), 0 ≤ pw u v := fun v => pw_nonneg hu0 v
  have hpu1 : ∑ v : Fin m → Fin (L + 1), pw u v = 1 := sum_pw_one hu1
  let wΛ : Lab m L → ℝ := wLab m L ε
  have hΛ0 : ∀ l, 0 ≤ wΛ l := by
    intro l; cases l with
    | none => simp only [wΛ, wLab]; linarith
    | some x => simp only [wΛ, wLab]; exact hε.le
  have hΛ1 : ∑ l, wΛ l = 1 := pv_sum_wLab m L ε
  have hpΛ1 : ∑ ℓ : Fin n → Lab m L, pw wΛ ℓ = 1 := sum_pw_one hΛ1
  let wB : Fin q → Bool → ℝ := fun c => bern (P c / (1 - m * L * ε))
  have hB0 : ∀ c b, 0 ≤ wB c b := by
    intro c b
    have h1 : 0 ≤ P c / (1 - m * L * ε) := div_nonneg (by linarith [(hP c).1]) (by linarith)
    have h2 : P c / (1 - m * L * ε) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith [(hP c).2]
    exact bern_nonneg h1 h2 b
  have hpB1 : ∀ c, ∑ x : Fin n → Bool, pw (wB c) x = 1 := fun c => sum_pw_one (sum_bern _)
  let W : (Fin n → Lab m L) × (Fin q → Fin n → Bool) → ℝ :=
    fun ω => pw wΛ ω.1 * ∏ c, pw (wB c) (ω.2 c)
  have hW0 : ∀ ω, 0 ≤ W ω := fun ω =>
    mul_nonneg (pw_nonneg hΛ0 _) (Finset.prod_nonneg fun c _ => pw_nonneg (hB0 c) _)
  -- factorisation over the families
  have hfac : ∀ f : Fin q → (Fin n → Lab m L) → (Fin n → Bool) → ℝ,
      ∑ ω, W ω * ∏ c, f c ω.1 (ω.2 c) =
        ∑ ℓ : Fin n → Lab m L, pw wΛ ℓ * ∏ c, ∑ x : Fin n → Bool, pw (wB c) x * f c ℓ x := by
    intro f
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    have := Finset.prod_univ_sum (fun _ : Fin q => (Finset.univ : Finset (Fin n → Bool)))
      (fun c x => pw (wB c) x * f c ℓ x)
    simp only [Fintype.piFinset_univ] at this
    rw [this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [W, Finset.prod_mul_distrib, mul_assoc]
  have hmarg : ∀ F : (Fin n → Lab m L) → ℝ,
      ∑ ω, W ω * F ω.1 = ∑ ℓ : Fin n → Lab m L, pw wΛ ℓ * F ℓ := by
    intro F
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    have hb : ∑ b : Fin q → Fin n → Bool, ∏ c, pw (wB c) (b c) = 1 := by
      have := Finset.prod_univ_sum (fun _ : Fin q => (Finset.univ : Finset (Fin n → Bool)))
        (fun c x => pw (wB c) x)
      simp only [Fintype.piFinset_univ, hpB1, Finset.prod_const_one] at this
      exact this.symm
    simp only [W]
    calc ∑ b : Fin q → Fin n → Bool, (pw wΛ ℓ * ∏ c, pw (wB c) (b c)) * F ℓ
        = (pw wΛ ℓ * F ℓ) * ∑ b : Fin q → Fin n → Bool, ∏ c, pw (wB c) (b c) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_; ring
      _ = pw wΛ ℓ * F ℓ := by rw [hb, mul_one]
  have hW1 : ∑ ω, W ω = 1 := by
    have := hmarg (fun _ => 1)
    simpa [hpΛ1] using this
  -- the indicator of all families at a corner
  let Gf : (Fin n → Lab m L) × (Fin q → Fin n → Bool) → (Fin m → Fin (L + 1)) → ℝ :=
    fun ω v => ∏ c, ind (G c) (fun i => gA v (ω.1 i) (ω.2 c i))
  have hind0 : ∀ (F : Finset (Fin n) → Prop) z, 0 ≤ ind F z := by
    intro F z; unfold ind; split_ifs <;> norm_num
  have hind1 : ∀ (F : Finset (Fin n) → Prop) z, ind F z ≤ 1 := by
    intro F z; unfold ind; split_ifs <;> norm_num
  have hGf0 : ∀ ω v, 0 ≤ Gf ω v := fun ω v => Finset.prod_nonneg fun c _ => hind0 _ _
  have hGf1 : ∀ ω v, Gf ω v ≤ 1 := fun ω v =>
    Finset.prod_le_one₀ (fun c _ => hind0 _ _) (fun c _ => hind1 _ _)
  have hmean : ∀ v, 1 / 2 * (τ / 2) ^ q ≤ ∑ ω, W ω * Gf ω v := by
    intro v
    have h := hfac (fun c ℓ x => ind (G c) (fun i => gA v (ℓ i) (x i)))
    simp only [Gf]
    rw [h]
    exact perv n m L q ε p τ hε hτ0 hτ1 hp hθ hV hM P hP G hG v
  -- the box
  let good : (Fin n → Lab m L) × (Fin q → Fin n → Bool) → (Fin m → Fin (L + 1)) →
      (Fin m → Fin (L + 1)) → ℝ :=
    fun ω v0 v1 => ∏ σ : Fin m → Bool, Gf ω (fun j => if σ j then v1 j else v0 j)
  let coin : (Fin m → Fin (L + 1)) → (Fin m → Fin (L + 1)) → ℝ :=
    fun v0 v1 => if ∃ j, v0 j = v1 j then 1 else 0
  let Jne : Finset (Finset (Fin m)) := univ.filter fun J => J.Nonempty
  let bH : (Fin n → Lab m L) → (Fin m → Fin (L + 1)) → (Fin m → Fin (L + 1)) → ℝ :=
    fun ℓ v0 v1 => if ∃ j, v0 j = v1 j then 0 else
      ∑ J ∈ Jne, (if H (setE J v0 v1 ℓ) then (1 : ℝ) else 0)
  have hmain : β ≤ ∑ ω, W ω * ∑ v0, ∑ v1, pw u v0 * pw u v1 * good ω v0 v1 := by
    have h1 : 1 / 2 * (τ / 2) ^ q ≤ ∑ ω, W ω * ∑ v, pw u v * Gf ω v := by
      have : ∑ ω, W ω * ∑ v, pw u v * Gf ω v = ∑ v, pw u v * ∑ ω, W ω * Gf ω v := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun ω _ => ?_
        ring
      rw [this]
      calc 1 / 2 * (τ / 2) ^ q = ∑ v, pw u v * (1 / 2 * (τ / 2) ^ q) := by
            rw [← Finset.sum_mul, hpu1, one_mul]
        _ ≤ _ := Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hmean v) (hpu0 v)
    have h2 := Real.pow_arith_mean_le_arith_mean_pow (univ : Finset _) W
      (fun ω => ∑ v, pw u v * Gf ω v) (fun ω _ => hW0 ω) hW1
      (fun ω _ => Finset.sum_nonneg fun v _ => mul_nonneg (hpu0 v) (hGf0 ω v)) (2 ^ m)
    calc β ≤ (∑ ω, W ω * ∑ v, pw u v * Gf ω v) ^ (2 ^ m) :=
          pow_le_pow_left₀ hα.le h1 _
      _ ≤ _ := h2
      _ ≤ _ := Finset.sum_le_sum fun ω _ =>
          mul_le_mul_of_nonneg_left (box m u hu0 hu1 (Gf ω) (hGf0 ω)) (hW0 ω)
  have hcoin : ∑ ω, W ω * ∑ v0, ∑ v1, pw u v0 * pw u v1 * coin v0 v1 ≤ β / 4 := by
    rw [← Finset.sum_mul, hW1, one_mul]
    have h := coincide m L
    have h2 : (m : ℝ) / ((L : ℝ) + 1) ≤ β / 4 := by
      rw [div_le_div_iff₀ hL (by norm_num)]; linarith
    refine le_trans (le_of_eq ?_) (le_trans h h2)
    refine Finset.sum_congr rfl fun v0 _ => Finset.sum_congr rfl fun v1 _ => ?_
    simp only [coin, u]
  have hbad : ∑ ω, W ω * ∑ v0, ∑ v1, pw u v0 * pw u v1 * bH ω.1 v0 v1 ≤ β / 4 := by
    have hsw : ∑ ω, W ω * ∑ v0, ∑ v1, pw u v0 * pw u v1 * bH ω.1 v0 v1 =
        ∑ v0, ∑ v1, pw u v0 * pw u v1 * ∑ ω, W ω * bH ω.1 v0 v1 := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v0 _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v1 _ => Finset.sum_congr rfl fun ω _ => ?_
      ring
    rw [hsw]
    have hone : ∀ v0 v1, ∑ ω, W ω * bH ω.1 v0 v1 ≤ β / 4 := by
      intro v0 v1
      rw [hmarg (fun ℓ => bH ℓ v0 v1)]
      by_cases hc : ∃ j, v0 j = v1 j
      · simp only [bH, ite_eq_left hc, mul_zero, Finset.sum_const_zero]; positivity
      · simp only [bH, ite_eq_right hc]
        have hv : ∀ j, v0 j ≠ v1 j := fun j hj => hc ⟨j, hj⟩
        have hJ : ∀ J ∈ Jne, ∑ ℓ : Fin n → Lab m L,
            pw wΛ ℓ * (if H (setE J v0 v1 ℓ) then (1 : ℝ) else 0) ≤ β / 2 ^ (m + 2) := by
          intro J hJ
          obtain ⟨b, hb1, hb2, hb⟩ := lawE n m L ε J (Finset.mem_filter.mp hJ).2 v0 v1 hv H
          have := hH b hb1 hb2
          rw [← hb] at this
          rw [le_div_iff₀ (by positivity)]
          exact this
        calc ∑ ℓ : Fin n → Lab m L, pw wΛ ℓ *
              ∑ J ∈ Jne, (if H (setE J v0 v1 ℓ) then (1 : ℝ) else 0)
            = ∑ J ∈ Jne, ∑ ℓ : Fin n → Lab m L,
                pw wΛ ℓ * (if H (setE J v0 v1 ℓ) then (1 : ℝ) else 0) := by
              simp only [Finset.mul_sum]; rw [Finset.sum_comm]
          _ ≤ ∑ J ∈ Jne, β / 2 ^ (m + 2) := Finset.sum_le_sum hJ
          _ = Jne.card * (β / 2 ^ (m + 2)) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 2 ^ m * (β / 2 ^ (m + 2)) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have : Jne.card ≤ 2 ^ m := by
                calc Jne.card ≤ (univ : Finset (Finset (Fin m))).card := Finset.card_filter_le _ _
                  _ = 2 ^ m := by simp
              exact_mod_cast this
          _ = β / 4 := by rw [pow_add]; field_simp; ring
    calc ∑ v0, ∑ v1, pw u v0 * pw u v1 * ∑ ω, W ω * bH ω.1 v0 v1
        ≤ ∑ v0 : Fin m → Fin (L + 1), ∑ v1 : Fin m → Fin (L + 1), pw u v0 * pw u v1 * (β / 4) :=
          Finset.sum_le_sum fun v0 _ => Finset.sum_le_sum fun v1 _ =>
            mul_le_mul_of_nonneg_left (hone v0 v1) (mul_nonneg (hpu0 v0) (hpu0 v1))
      _ = β / 4 := by
          simp only [← Finset.sum_mul, ← Finset.mul_sum, hpu1, mul_one, one_mul]
  -- a good outcome
  have hex : ∃ ω v0 v1, 0 < good ω v0 v1 - coin v0 v1 - bH ω.1 v0 v1 := by
    by_contra hno
    push Not at hno
    have hle : ∑ ω, W ω * ∑ v0, ∑ v1, pw u v0 * pw u v1 *
        (good ω v0 v1 - coin v0 v1 - bH ω.1 v0 v1) ≤ 0 :=
      Finset.sum_nonpos fun ω _ => mul_nonpos_of_nonneg_of_nonpos (hW0 ω)
        (Finset.sum_nonpos fun v0 _ => Finset.sum_nonpos fun v1 _ =>
          mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hpu0 v0) (hpu0 v1)) (hno ω v0 v1))
    have heq : ∑ ω, W ω * ∑ v0, ∑ v1, pw u v0 * pw u v1 *
        (good ω v0 v1 - coin v0 v1 - bH ω.1 v0 v1) =
        ∑ ω, W ω * ∑ v0, ∑ v1, pw u v0 * pw u v1 * good ω v0 v1
        - ∑ ω, W ω * ∑ v0, ∑ v1, pw u v0 * pw u v1 * coin v0 v1
        - ∑ ω, W ω * ∑ v0, ∑ v1, pw u v0 * pw u v1 * bH ω.1 v0 v1 := by
      simp only [mul_sub, Finset.sum_sub_distrib]
    linarith
  obtain ⟨ω, v0, v1, hpos⟩ := hex
  have hgood1 : good ω v0 v1 ≤ 1 :=
    Finset.prod_le_one₀ (fun σ _ => hGf0 _ _) (fun σ _ => hGf1 _ _)
  have hcoin0 : 0 ≤ coin v0 v1 := by simp only [coin]; split_ifs <;> norm_num
  have hbH0 : 0 ≤ bH ω.1 v0 v1 := by
    simp only [bH]; split_ifs
    · exact le_refl _
    · exact Finset.sum_nonneg fun J _ => by split_ifs <;> norm_num
  have hv : ∀ j, v0 j ≠ v1 j := by
    intro j hj
    have : coin v0 v1 = 1 := by simp only [coin]; rw [ite_eq_left ⟨j, hj⟩]
    linarith
  have hnc : ¬ ∃ j, v0 j = v1 j := fun ⟨j, hj⟩ => hv j hj
  have hHJ : ∀ J : Finset (Fin m), J.Nonempty → ¬ H (setE J v0 v1 ω.1) := by
    intro J hJ hHJ
    have h1 : (1 : ℝ) ≤ bH ω.1 v0 v1 := by
      simp only [bH, ite_eq_right hnc]
      calc (1 : ℝ) = if H (setE J v0 v1 ω.1) then (1 : ℝ) else 0 := by rw [ite_eq_left hHJ]
        _ ≤ _ := Finset.single_le_sum (f := fun J => if H (setE J v0 v1 ω.1) then (1 : ℝ) else 0)
            (fun J _ => by split_ifs <;> norm_num) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJ⟩)
    linarith
  have hgpos : 0 < good ω v0 v1 := by linarith
  have hall : ∀ (σ : Fin m → Bool) (c : Fin q),
      G c (setA (fun j => if σ j then v1 j else v0 j) ω.1 (ω.2 c)) := by
    intro σ c
    by_contra hG'
    have h0 : Gf ω (fun j => if σ j then v1 j else v0 j) = 0 := by
      simp only [Gf]
      refine Finset.prod_eq_zero (Finset.mem_univ c) ?_
      unfold ind
      rw [ite_eq_right]
      exact hG'
    have : good ω v0 v1 = 0 := Finset.prod_eq_zero (Finset.mem_univ σ) h0
    linarith
  refine ⟨fun j => setE {j} v0 v1 ω.1, fun c => setA (vmin v0 v1) ω.1 (ω.2 c),
    fun i j hij => setE_disjoint v0 v1 ω.1 hij, fun c j => setA_disjoint v0 v1 ω.1 (ω.2 c) {j},
    ?_, ?_⟩
  · intro J hJ
    rw [setE_biUnion]
    exact hHJ J hJ
  · intro c J
    rw [setE_biUnion, setA_union v0 v1 hv]
    exact hall (fun j => decide (j ∈ J ↔ v0 j < v1 j)) c

end DUStar
