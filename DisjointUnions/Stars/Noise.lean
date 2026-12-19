module

public import DisjointUnions.Stars.Defs

/-!
# Disjoint unions, stars: the noise inequality

`cE_mean` and `cE_sq`: first and second moment of a conditional expectation given the labels,
for a product measure whose one-point conditional probability `tt` has small variance.
-/

@[expose] public section

open Finset

namespace DUStar

variable {Λ B : Type*} [Fintype Λ] [Fintype B]

/-- conditional expectation of `f` of the 0/1 vector `i ↦ g (ℓ i) (b i)` given the labels `ℓ` -/
def cE (wB : B → ℝ) (g : Λ → B → Bool) {n : ℕ} (f : (Fin n → Bool) → ℝ) (ℓ : Fin n → Λ) : ℝ :=
  ∑ b : Fin n → B, pw wB b * f (fun i => g (ℓ i) (b i))

/-- probability that one point is in the set, given its label -/
def tt (wB : B → ℝ) (g : Λ → B → Bool) (l : Λ) : ℝ := ∑ β, wB β * (if g l β then 1 else 0)

omit [Fintype Λ] in
lemma tt_nonneg {wB : B → ℝ} (g : Λ → B → Bool) (hB0 : ∀ β, 0 ≤ wB β) (l : Λ) :
    0 ≤ tt wB g l :=
  Finset.sum_nonneg fun β _ => mul_nonneg (hB0 β) (by split_ifs <;> norm_num)

omit [Fintype Λ] in
lemma tt_le_one {wB : B → ℝ} (g : Λ → B → Bool) (hB0 : ∀ β, 0 ≤ wB β) (hB1 : ∑ β, wB β = 1)
    (l : Λ) : tt wB g l ≤ 1 := by
  rw [← hB1]
  refine Finset.sum_le_sum fun β _ => ?_
  split_ifs <;> nlinarith [hB0 β]

/-- weighted Jensen for the square -/
lemma sq_sum_le_sum_sq {ι : Type*} [Fintype ι] (w x : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (h1 : ∑ i, w i = 1) : (∑ i, w i * x i) ^ 2 ≤ ∑ i, w i * x i ^ 2 := by
  have h0 : ∀ m : ℝ, 0 ≤ ∑ i, w i * (x i - m) ^ 2 := fun m =>
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  have h2 : ∀ m : ℝ, ∑ i, w i * (x i - m) ^ 2 =
      ∑ i, w i * x i ^ 2 - 2 * m * ∑ i, w i * x i + m ^ 2 * ∑ i, w i := by
    intro m
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h3 := h0 (∑ i, w i * x i)
  rw [h2, h1] at h3
  nlinarith

omit [Fintype Λ] in
lemma cE_cons (wB : B → ℝ) (g : Λ → B → Bool) (hB1 : ∑ β, wB β = 1) {n : ℕ}
    (f : (Fin (n + 1) → Bool) → ℝ) (l : Λ) (ℓ : Fin n → Λ) :
    cE wB g f (Fin.cons l ℓ) =
      tt wB g l * cE wB g (fun z => f (Fin.cons true z)) ℓ +
        (1 - tt wB g l) * cE wB g (fun z => f (Fin.cons false z)) ℓ := by
  have h1 : 1 - tt wB g l = ∑ β, wB β * (if g l β then 0 else 1) := by
    have : 1 - tt wB g l = ∑ β, wB β - tt wB g l := by rw [hB1]
    rw [this, tt, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun β _ => by split_ifs <;> ring
  have hc : ∀ (β : B) (b : Fin n → B),
      (fun i => g ((Fin.cons l ℓ : Fin (n + 1) → Λ) i) ((Fin.cons β b : Fin (n + 1) → B) i)) =
        (Fin.cons (g l β) (fun i => g (ℓ i) (b i)) : Fin (n + 1) → Bool) := by
    intro β b
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  rw [h1]
  unfold cE tt
  rw [sum_cons, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp only [pw_cons, hc]
  cases g l β <;> simp [Finset.mul_sum, mul_assoc]

omit [Fintype Λ] in
lemma cE_lin (wB : B → ℝ) (g : Λ → B → Bool) {n : ℕ} (a c : ℝ) (f₁ f₀ : (Fin n → Bool) → ℝ)
    (ℓ : Fin n → Λ) :
    cE wB g (fun z => a * f₁ z + c * f₀ z) ℓ = a * cE wB g f₁ ℓ + c * cE wB g f₀ ℓ := by
  unfold cE
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b _ => by ring

lemma sum_bern_cons (P : ℝ) {n : ℕ} (F : (Fin (n + 1) → Bool) → ℝ) :
    ∑ z : Fin (n + 1) → Bool, pw (bern P) z * F z =
      P * ∑ z : Fin n → Bool, pw (bern P) z * F (Fin.cons true z) +
        (1 - P) * ∑ z : Fin n → Bool, pw (bern P) z * F (Fin.cons false z) := by
  rw [sum_cons, Fintype.sum_bool]
  simp only [pw_cons, bern, Finset.mul_sum, mul_assoc]
  simp

theorem cE_mean (wΛ : Λ → ℝ) (wB : B → ℝ) (g : Λ → B → Bool)
    (hΛ1 : ∑ l, wΛ l = 1) (hB1 : ∑ β, wB β = 1) {P : ℝ} (hP : ∑ l, wΛ l * tt wB g l = P)
    {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    ∑ ℓ : Fin n → Λ, pw wΛ ℓ * cE wB g f ℓ = ∑ z : Fin n → Bool, pw (bern P) z * f z := by
  induction n with
  | zero =>
    simp only [cE, pw, Finset.univ_unique, Finset.sum_singleton, Finset.univ_eq_empty,
      Finset.prod_empty, one_mul]
    congr 1
    funext i
    exact i.elim0
  | succ n ih =>
    rw [sum_bern_cons, ← ih, ← ih, sum_cons]
    have hQ : ∑ l, wΛ l * (1 - tt wB g l) = 1 - P := by
      have : 1 - P = ∑ l, wΛ l - ∑ l, wΛ l * tt wB g l := by rw [hΛ1, hP]
      rw [this, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [← hQ, ← hP, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [pw_cons, cE_cons wB g hB1]
    ring

theorem cE_sq (wΛ : Λ → ℝ) (wB : B → ℝ) (g : Λ → B → Bool)
    (hΛ0 : ∀ l, 0 ≤ wΛ l) (hB0 : ∀ β, 0 ≤ wB β)
    (hΛ1 : ∑ l, wΛ l = 1) (hB1 : ∑ β, wB β = 1) {P ρ : ℝ} (hP : ∑ l, wΛ l * tt wB g l = P)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hc : ∑ l, wΛ l * tt wB g l ^ 2 - P ^ 2 ≤ ρ * (P * (1 - P)))
    {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    ∑ ℓ : Fin n → Λ, pw wΛ ℓ * cE wB g f ℓ ^ 2 ≤
      (1 - ρ) * (∑ z : Fin n → Bool, pw (bern P) z * f z) ^ 2 +
        ρ * ∑ z : Fin n → Bool, pw (bern P) z * f z ^ 2 := by
  have _ := hρ0
  have hP0 : 0 ≤ P := by
    rw [← hP]
    exact Finset.sum_nonneg fun l _ => mul_nonneg (hΛ0 l) (tt_nonneg g hB0 l)
  have hP1 : P ≤ 1 := by
    rw [← hP, ← hΛ1]
    exact Finset.sum_le_sum fun l _ =>
      mul_le_of_le_one_right (hΛ0 l) (tt_le_one g hB0 hB1 l)
  have hc0 : 0 ≤ ∑ l, wΛ l * tt wB g l ^ 2 - P ^ 2 := by
    have := sq_sum_le_sum_sq wΛ (tt wB g) hΛ0 hΛ1
    rw [hP] at this
    linarith
  induction n with
  | zero =>
    obtain ⟨x, rfl⟩ : ∃ x, f = fun _ => x :=
      ⟨f default, funext fun z => congrArg f (Subsingleton.elim _ _)⟩
    simp only [cE, pw, Finset.univ_unique, Finset.sum_singleton, Finset.univ_eq_empty,
      Finset.prod_empty, one_mul]
    nlinarith
  | succ n ih =>
    set c := ∑ l, wΛ l * tt wB g l ^ 2 - P ^ 2 with hcdef
    set f₁ : (Fin n → Bool) → ℝ := fun z => f (Fin.cons true z) with hf₁
    set f₀ : (Fin n → Bool) → ℝ := fun z => f (Fin.cons false z) with hf₀
    set g' : (Fin n → Bool) → ℝ := fun z => P * f₁ z + (1 - P) * f₀ z with hg'
    set d : (Fin n → Bool) → ℝ := fun z => 1 * f₁ z + (-1) * f₀ z with hd
    -- the left side
    have hL : ∑ ℓ : Fin (n + 1) → Λ, pw wΛ ℓ * cE wB g f ℓ ^ 2 =
        ∑ ℓ : Fin n → Λ, pw wΛ ℓ * cE wB g g' ℓ ^ 2 +
          c * ∑ ℓ : Fin n → Λ, pw wΛ ℓ * cE wB g d ℓ ^ 2 := by
      rw [sum_cons, Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [cE_lin, cE_lin]
      simp only [pw_cons, cE_cons wB g hB1]
      set a := cE wB g f₁ ℓ
      set b := cE wB g f₀ ℓ
      have h1 : ∀ l, wΛ l * pw wΛ ℓ * (tt wB g l * a + (1 - tt wB g l) * b) ^ 2 =
          pw wΛ ℓ * (b ^ 2 * wΛ l + 2 * b * (a - b) * (wΛ l * tt wB g l) +
            (a - b) ^ 2 * (wΛ l * tt wB g l ^ 2)) := fun l => by ring
      simp only [h1]
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, ← Finset.mul_sum, hΛ1, hP]
      have : ∑ l, wΛ l * tt wB g l ^ 2 = c + P ^ 2 := by rw [hcdef]; ring
      rw [this]
      ring
    have ihg := ih g'
    have ihd := ih d
    have hjd := sq_sum_le_sum_sq (fun z : Fin n → Bool => pw (bern P) z) d
      (fun z => pw_nonneg (bern_nonneg hP0 hP1) z) (sum_pw_one (sum_bern P))
    have hX0 : 0 ≤ ∑ ℓ : Fin n → Λ, pw wΛ ℓ * cE wB g d ℓ ^ 2 :=
      Finset.sum_nonneg fun ℓ _ => mul_nonneg (pw_nonneg hΛ0 ℓ) (sq_nonneg _)
    have hD0 : 0 ≤ ∑ z : Fin n → Bool, pw (bern P) z * d z ^ 2 :=
      Finset.sum_nonneg fun z _ =>
        mul_nonneg (pw_nonneg (bern_nonneg hP0 hP1) z) (sq_nonneg _)
    -- the right side
    have hm : ∑ z : Fin (n + 1) → Bool, pw (bern P) z * f z =
        ∑ z : Fin n → Bool, pw (bern P) z * g' z := by
      rw [sum_bern_cons, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun z _ => by simp only [hg', hf₁, hf₀]; ring
    have h2 : ∑ z : Fin (n + 1) → Bool, pw (bern P) z * f z ^ 2 =
        ∑ z : Fin n → Bool, pw (bern P) z * g' z ^ 2 +
          P * (1 - P) * ∑ z : Fin n → Bool, pw (bern P) z * d z ^ 2 := by
      rw [sum_bern_cons (F := fun z => f z ^ 2), Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun z _ => by simp only [hg', hd, hf₁, hf₀]; ring
    rw [hL, hm, h2]
    set X := ∑ ℓ : Fin n → Λ, pw wΛ ℓ * cE wB g d ℓ ^ 2
    set D2 := ∑ z : Fin n → Bool, pw (bern P) z * d z ^ 2
    set Ed := ∑ z : Fin n → Bool, pw (bern P) z * d z
    have hXD : X ≤ D2 := by nlinarith
    have h3 : c * X ≤ ρ * (P * (1 - P)) * D2 :=
      (mul_le_mul_of_nonneg_left hXD hc0).trans (mul_le_mul_of_nonneg_right hc hD0)
    linarith
