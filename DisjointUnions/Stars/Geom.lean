module

public import DisjointUnions.Stars.Model

/-!
# Geometry of the box: corners, the sets `e_J`, and their laws
-/

@[expose] public section

open Finset

namespace DUStar

/-- marginal of a product weight on one coordinate -/
lemma ge_marg {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] (u : α → ℝ)
    (hu : ∑ a, u a = 1) (j : ι) (F : α → ℝ) :
    ∑ v : ι → α, pw u v * F (v j) = ∑ x, u x * F x := by
  have := Finset.prod_univ_sum (fun _ : ι => (Finset.univ : Finset α))
    (fun i x => u x * (if i = j then F x else 1))
  simp only [Fintype.piFinset_univ] at this
  have h1 : ∀ v : ι → α, ∏ i, (u (v i) * (if i = j then F (v i) else 1)) = pw u v * F (v j) := by
    intro v
    rw [Finset.prod_mul_distrib]
    simp [pw]
  have h2 : ∀ i : ι, ∑ x, u x * (if i = j then F x else 1) =
      if i = j then ∑ x, u x * F x else 1 := by
    intro i
    split_ifs <;> simp [hu]
  simp only [h1, h2] at this
  rw [← this]
  simp

/-- two independent uniform corners rarely agree in a coordinate -/
theorem coincide (m L : ℕ) :
    ∑ v0 : Fin m → Fin (L + 1), ∑ v1 : Fin m → Fin (L + 1),
      pw (fun _ : Fin (L + 1) => 1 / ((L : ℝ) + 1)) v0 * pw (fun _ : Fin (L + 1) => 1 / ((L : ℝ) + 1)) v1 *
        (open Classical in if ∃ j, v0 j = v1 j then (1 : ℝ) else 0) ≤ m / ((L : ℝ) + 1) := by
  classical
  set u : Fin (L + 1) → ℝ := fun _ => 1 / ((L : ℝ) + 1) with hu
  have hL : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  have hu0 : ∀ a, 0 ≤ u a := fun a => by simp only [hu]; positivity
  have hu1 : ∑ a, u a = 1 := by
    simp only [hu, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
  have hj : ∀ j : Fin m, ∑ v0 : Fin m → Fin (L + 1), ∑ v1 : Fin m → Fin (L + 1),
      pw u v0 * pw u v1 * (if v0 j = v1 j then (1 : ℝ) else 0) = 1 / ((L : ℝ) + 1) := by
    intro j
    have h1 : ∀ v0 : Fin m → Fin (L + 1), ∑ v1 : Fin m → Fin (L + 1),
        pw u v0 * pw u v1 * (if v0 j = v1 j then (1 : ℝ) else 0) =
          pw u v0 * (1 / ((L : ℝ) + 1)) := by
      intro v0
      simp only [mul_assoc]
      rw [← Finset.mul_sum, ge_marg u hu1 j (fun y => if v0 j = y then (1 : ℝ) else 0)]
      simp [hu]
    simp only [h1]
    rw [← Finset.sum_mul, sum_pw_one hu1, one_mul]
  calc _ ≤ ∑ v0 : Fin m → Fin (L + 1), ∑ v1 : Fin m → Fin (L + 1),
        ∑ j : Fin m, pw u v0 * pw u v1 * (if v0 j = v1 j then (1 : ℝ) else 0) := by
        refine Finset.sum_le_sum fun v0 _ => Finset.sum_le_sum fun v1 _ => ?_
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (pw_nonneg hu0 _) (pw_nonneg hu0 _))
        split_ifs with h
        · obtain ⟨j, hj'⟩ := h
          refine le_trans ?_ (Finset.single_le_sum (f := fun j => if v0 j = v1 j then (1 : ℝ) else 0)
            (fun i _ => by positivity) (Finset.mem_univ j))
          simp [hj']
        · exact Finset.sum_nonneg fun i _ => by positivity
    _ = ∑ j : Fin m, 1 / ((L : ℝ) + 1) := by
        rw [← Finset.sum_congr rfl fun j _ => hj j]
        rw [Finset.sum_comm (γ := Fin m)]
        refine Finset.sum_congr rfl fun v0 _ => ?_
        rw [Finset.sum_comm]
    _ = m / ((L : ℝ) + 1) := by simp [div_eq_mul_inv]

/-- the law of `e_J` is `μ_{bε}` for some `1 ≤ b ≤ m L` -/
theorem lawE (n m L : ℕ) (ε : ℝ) (J : Finset (Fin m)) (hJ : J.Nonempty)
    (v0 v1 : Fin m → Fin (L + 1)) (hv : ∀ j, v0 j ≠ v1 j) (H : Finset (Fin n) → Prop) :
    ∃ b : ℕ, 1 ≤ b ∧ b ≤ m * L ∧
      ∑ ℓ : Fin n → Lab m L, pw (wLab m L ε) ℓ * (open Classical in if H (setE J v0 v1 ℓ) then (1 : ℝ) else 0)
        = mu n (b * ε) H := by
  classical
  set S : Finset (Fin m × Fin L) := univ.filter fun p =>
    p.1 ∈ J ∧ min (v0 p.1).val (v1 p.1).val ≤ p.2.val ∧ p.2.val < max (v0 p.1).val (v1 p.1).val
    with hS
  refine ⟨S.card, ?_, ?_, ?_⟩
  · obtain ⟨j, hj⟩ := hJ
    have h0 := (v0 j).isLt
    have h1 := (v1 j).isLt
    have hne : (v0 j).val ≠ (v1 j).val := fun h => hv j (Fin.ext h)
    have hlt : min (v0 j).val (v1 j).val < L := by omega
    refine Finset.card_pos.mpr ⟨(j, ⟨min (v0 j).val (v1 j).val, hlt⟩), ?_⟩
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hj, le_refl _, ?_⟩
    show min (v0 j).val (v1 j).val < max (v0 j).val (v1 j).val
    omega
  · calc S.card ≤ (univ : Finset (Fin m × Fin L)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = m * L := by simp
  · have hΛ1 : ∑ l, wLab m L ε l = 1 := by
      rw [Fintype.sum_option]
      simp [wLab]
    have hB1 : ∑ _β : Unit, (1 : ℝ) = 1 := by simp
    have hP : ∑ l, wLab m L ε l * tt (fun _ : Unit => (1 : ℝ)) (gE J v0 v1) l = S.card * ε := by
      rw [Fintype.sum_option]
      simp only [tt, wLab, gE, Finset.univ_unique, Finset.sum_singleton, one_mul]
      simp only [decide_eq_true_eq, Bool.false_eq_true, ite_false, mul_zero, zero_add]
      rw [← Finset.mul_sum, mul_comm, hS, Finset.card_filter]
      push_cast
      rfl
    have := cE_mean (wLab m L ε) (fun _ : Unit => (1 : ℝ)) (gE J v0 v1) hΛ1 hB1 hP (ind H)
    rw [mu_eq_ind, ← this]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    congr 1
    simp only [cE, pw, Finset.univ_unique, Finset.sum_singleton, Finset.prod_const_one, one_mul]
    rfl

lemma ge_mem_setE {n m L : ℕ} (J : Finset (Fin m)) (v0 v1 : Fin m → Fin (L + 1))
    (ℓ : Fin n → Lab m L) (i : Fin n) :
    i ∈ setE J v0 v1 ℓ ↔ gE J v0 v1 (ℓ i) () = true := by
  simp [setE, supp]

lemma ge_mem_setA {n m L : ℕ} (v : Fin m → Fin (L + 1)) (ℓ : Fin n → Lab m L)
    (b : Fin n → Bool) (i : Fin n) : i ∈ setA v ℓ b ↔ gA v (ℓ i) (b i) = true := by
  simp [setA, supp]

theorem setE_biUnion {n m L : ℕ} (J : Finset (Fin m)) (v0 v1 : Fin m → Fin (L + 1))
    (ℓ : Fin n → Lab m L) : J.biUnion (fun j => setE {j} v0 v1 ℓ) = setE J v0 v1 ℓ := by
  ext i
  simp only [Finset.mem_biUnion, ge_mem_setE]
  rcases h : ℓ i with _ | ⟨j, h'⟩
  · simp [gE]
  · simp only [gE, decide_eq_true_eq, Finset.mem_singleton]
    constructor
    · rintro ⟨a, ha, rfl, h2⟩
      exact ⟨ha, h2⟩
    · rintro ⟨ha, h2⟩
      exact ⟨j, ha, rfl, h2⟩

theorem setE_disjoint {n m L : ℕ} (v0 v1 : Fin m → Fin (L + 1)) (ℓ : Fin n → Lab m L)
    {i j : Fin m} (hij : i ≠ j) : Disjoint (setE {i} v0 v1 ℓ) (setE {j} v0 v1 ℓ) := by
  rw [Finset.disjoint_left]
  intro a
  simp only [ge_mem_setE]
  rcases h : ℓ a with _ | ⟨k, h'⟩
  · simp [gE]
  · simp only [gE, decide_eq_true_eq, Finset.mem_singleton]
    rintro ⟨rfl, -⟩ ⟨h2, -⟩
    exact hij h2

/-- the lower corner -/
def vmin {m L : ℕ} (v0 v1 : Fin m → Fin (L + 1)) : Fin m → Fin (L + 1) := fun j => min (v0 j) (v1 j)

lemma ge_vmin_val {m L : ℕ} (v0 v1 : Fin m → Fin (L + 1)) (j : Fin m) :
    (vmin v0 v1 j).val = min (v0 j).val (v1 j).val := by
  simp only [vmin, min_def, Fin.le_def]
  split_ifs <;> rfl

theorem setA_disjoint {n m L : ℕ} (v0 v1 : Fin m → Fin (L + 1)) (ℓ : Fin n → Lab m L)
    (b : Fin n → Bool) (J : Finset (Fin m)) : Disjoint (setA (vmin v0 v1) ℓ b) (setE J v0 v1 ℓ) := by
  rw [Finset.disjoint_left]
  intro a
  simp only [ge_mem_setE, ge_mem_setA]
  rcases h : ℓ a with _ | ⟨k, h'⟩
  · simp [gE]
  · simp only [gE, gA, decide_eq_true_eq, ge_vmin_val]
    omega

/-- `x ∪ e_J` is the set `y ∪ s^u` for the corner `u` of the box that takes `v1 j` or `v0 j`
according to the bit `decide (j ∈ J ↔ v0 j < v1 j)` -/
theorem setA_union {n m L : ℕ} (v0 v1 : Fin m → Fin (L + 1)) (hv : ∀ j, v0 j ≠ v1 j)
    (ℓ : Fin n → Lab m L) (b : Fin n → Bool) (J : Finset (Fin m)) :
    setA (vmin v0 v1) ℓ b ∪ setE J v0 v1 ℓ =
      setA (fun j => if (decide (j ∈ J ↔ v0 j < v1 j)) = true then v1 j else v0 j) ℓ b := by
  have _ := hv
  ext a
  simp only [Finset.mem_union, ge_mem_setE, ge_mem_setA]
  rcases h : ℓ a with _ | ⟨k, h'⟩
  · simp [gE, gA]
  · simp only [gE, gA, decide_eq_true_eq, ge_vmin_val, Fin.lt_def]
    by_cases hk : k ∈ J <;> by_cases hlt : (v0 k).val < (v1 k).val <;> simp [hk, hlt] <;> omega

end DUStar
