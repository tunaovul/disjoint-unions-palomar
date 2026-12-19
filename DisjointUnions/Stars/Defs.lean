module

public import Mathlib

/-!
# Disjoint unions, stars: shared definitions

* `pw w ω`: the weight `∏ i, w (ω i)` of a configuration `ω : ι → α` under the product of the
  one-point weight `w`.
* `bern p`, `mu n p F`: the law `μ_p` of the random subset of `Fin n` containing each point
  independently with probability `p`, as a finite sum over `Fin n → Bool`.
* `Mono χ t`, `HasU t r n`, `StarSys χ m`: one-coloured systems and systems with stars.
* `tw h x`: a tower of `h` twos topped by `x`.
-/

@[expose] public section

open Finset

namespace DUStar

/-- product weight of a configuration -/
def pw {ι α : Type*} [Fintype ι] (w : α → ℝ) (ω : ι → α) : ℝ := ∏ i, w (ω i)

lemma pw_nonneg {ι α : Type*} [Fintype ι] {w : α → ℝ} (hw : ∀ a, 0 ≤ w a) (ω : ι → α) :
    0 ≤ pw w ω := Finset.prod_nonneg fun i _ => hw (ω i)

lemma sum_pw {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] (w : α → ℝ) :
    ∑ ω : ι → α, pw w ω = (∑ a, w a) ^ Fintype.card ι := by
  unfold pw
  have := Finset.prod_univ_sum (fun _ : ι => (Finset.univ : Finset α)) (fun _ a => w a)
  simp only [Fintype.piFinset_univ] at this
  rw [← this]; simp

lemma sum_pw_one {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] {w : α → ℝ}
    (hw : ∑ a, w a = 1) : ∑ ω : ι → α, pw w ω = 1 := by
  rw [sum_pw, hw, one_pow]

lemma pw_cons {n : ℕ} {α : Type*} (w : α → ℝ) (a : α) (x : Fin n → α) :
    pw w (Fin.cons a x : Fin (n + 1) → α) = w a * pw w x := by
  simp [pw, Fin.prod_univ_succ]

/-- summing over `Fin (n+1) → α` by splitting off the first coordinate -/
lemma sum_cons {n : ℕ} {α : Type*} [Fintype α] (F : (Fin (n + 1) → α) → ℝ) :
    ∑ x : Fin (n + 1) → α, F x = ∑ a : α, ∑ x : Fin n → α, F (Fin.cons a x) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv (fun _ => α)) _ _ (fun p => rfl)).symm

/-- the one-point Bernoulli weight -/
def bern (p : ℝ) : Bool → ℝ := fun b => if b then p else 1 - p

lemma sum_bern (p : ℝ) : ∑ b, bern p b = 1 := by simp [bern]

lemma bern_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (b : Bool) : 0 ≤ bern p b := by
  cases b <;> simp [bern] <;> linarith

/-- the set coded by a 0/1 vector -/
def supp {n : ℕ} (z : Fin n → Bool) : Finset (Fin n) := univ.filter fun i => z i = true

/-- `μ_p(F)` -/
noncomputable def mu (n : ℕ) (p : ℝ) (F : Finset (Fin n) → Prop) : ℝ :=
  ∑ z : Fin n → Bool, pw (bern p) z * (open Classical in if F (supp z) then 1 else 0)

/-- a system of `t` nonempty pairwise disjoint sets all of whose nonempty unions have one
colour -/
def Mono {n : ℕ} {C : Type*} (χ : Finset (Fin n) → C) (t : ℕ) : Prop :=
  ∃ E : Fin t → Finset (Fin n), (∀ i, (E i).Nonempty) ∧ (∀ i j, i ≠ j → Disjoint (E i) (E j)) ∧
    ∃ c : C, ∀ J : Finset (Fin t), J.Nonempty → χ (J.biUnion E) = c

/-- `n` has the property that defines `U(t,r) ≤ n` -/
def HasU (t r n : ℕ) : Prop := ∀ χ : Finset (Fin n) → Fin r, Mono χ t

/-- a system of size `m` such that every colour occurring on its nonempty unions has a star -/
def StarSys {n : ℕ} {C : Type*} (χ : Finset (Fin n) → C) (m : ℕ) : Prop :=
  ∃ D : Fin m → Finset (Fin n), (∀ i, (D i).Nonempty) ∧ (∀ i j, i ≠ j → Disjoint (D i) (D j)) ∧
    ∀ J : Finset (Fin m), J.Nonempty → ∃ x : Finset (Fin n), x.Nonempty ∧
      (∀ j, Disjoint x (D j)) ∧ χ x = χ (J.biUnion D) ∧
      ∀ J' : Finset (Fin m), J'.Nonempty → χ (x ∪ J'.biUnion D) = χ (J.biUnion D)

/-- `tw h x`: a tower of `h` twos topped by `x`. -/
def tw (h x : ℕ) : ℕ := (fun y => 2 ^ y)^[h] x

lemma tw_add_two (h x : ℕ) : tw (h + 2) x = 2 ^ (2 ^ (tw h x)) := by
  simp only [tw, Function.iterate_succ_apply']

end DUStar
