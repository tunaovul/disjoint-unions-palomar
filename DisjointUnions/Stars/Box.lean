module

public import DisjointUnions.Stars.Defs

/-!
# The box (Gowers–Cauchy–Schwarz) inequality for product weights

`box`: for a probability weight `u` on `X` and a nonnegative `G` on `Fin m → X`,
`(𝔼 G) ^ (2 ^ m) ≤ 𝔼_{v0, v1} ∏_σ G (v^σ)`, where `v^σ` takes coordinate `j` from `v1` if `σ j`
and from `v0` otherwise.
-/

@[expose] public section

open Finset

namespace DUStar

/-- product over `Fin (n+1) → α` by splitting off the first coordinate -/
lemma prod_cons {n : ℕ} {α : Type*} [Fintype α] (F : (Fin (n + 1) → α) → ℝ) :
    ∏ x : Fin (n + 1) → α, F x = ∏ a : α, ∏ x : Fin n → α, F (Fin.cons a x) := by
  rw [← Fintype.prod_prod_type']
  exact (Fintype.prod_equiv (Fin.consEquiv (fun _ => α)) _ _ (fun p => rfl)).symm

lemma mix_cons {m : ℕ} {X : Type*} (s : Bool) (σ : Fin m → Bool) (w0 w1 : X)
    (v0 v1 : Fin m → X) :
    (fun j : Fin (m + 1) => if (Fin.cons s σ : Fin (m + 1) → Bool) j
        then (Fin.cons w1 v1 : Fin (m + 1) → X) j else (Fin.cons w0 v0 : Fin (m + 1) → X) j) =
      Fin.cons (if s then w1 else w0) (fun j => if σ j then v1 j else v0 j) := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · cases s <;> simp
  · simp

theorem box (m : ℕ) {X : Type*} [Fintype X] (u : X → ℝ) (hu : ∀ x, 0 ≤ u x)
    (hu1 : ∑ x, u x = 1) (G : (Fin m → X) → ℝ) (hG : ∀ v, 0 ≤ G v) :
    (∑ v : Fin m → X, pw u v * G v) ^ (2 ^ m) ≤
      ∑ v0 : Fin m → X, ∑ v1 : Fin m → X, pw u v0 * pw u v1 *
        ∏ σ : Fin m → Bool, G (fun j => if σ j then v1 j else v0 j) := by
  induction m with
  | zero =>
    simp only [Fintype.sum_unique, Fintype.prod_unique, pw, Finset.univ_eq_empty,
      Finset.prod_empty, one_mul, pow_zero, pow_one]
    exact le_of_eq (congrArg G (Subsingleton.elim _ _))
  | succ m ih =>
    -- notation
    set A : (Fin m → X) → ℝ := fun v' => ∑ w, u w * G (Fin.cons w v') with hA
    set H : X → X → ℝ := fun w0 w1 =>
      ∑ v' : Fin m → X, pw u v' * (G (Fin.cons w0 v') * G (Fin.cons w1 v')) with hH
    have hA0 : ∀ v', 0 ≤ A v' := fun v' =>
      Finset.sum_nonneg fun w _ => mul_nonneg (hu w) (hG _)
    have hH0 : ∀ w0 w1, 0 ≤ H w0 w1 := fun w0 w1 =>
      Finset.sum_nonneg fun v' _ => mul_nonneg (pw_nonneg hu v') (mul_nonneg (hG _) (hG _))
    -- the mean of G
    have hS : ∑ v : Fin (m + 1) → X, pw u v * G v = ∑ v' : Fin m → X, pw u v' * A v' := by
      rw [sum_cons, Finset.sum_comm]
      refine Finset.sum_congr rfl fun v' _ => ?_
      rw [hA, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [pw_cons]; ring
    -- Jensen for the square
    have hJ2 : (∑ v' : Fin m → X, pw u v' * A v') ^ 2 ≤ ∑ v' : Fin m → X, pw u v' * A v' ^ 2 :=
      Real.pow_arith_mean_le_arith_mean_pow univ (fun v' => pw u v') A
        (fun v' _ => pw_nonneg hu v') (sum_pw_one hu1) (fun v' _ => hA0 v') 2
    -- the middle identity
    have hmid : ∑ v' : Fin m → X, pw u v' * A v' ^ 2 =
        ∑ p : X × X, (u p.1 * u p.2) * H p.1 p.2 := by
      have h1 : ∀ v' : Fin m → X, pw u v' * A v' ^ 2 = ∑ w0 : X, ∑ w1 : X,
          (u w0 * u w1) * (pw u v' * (G (Fin.cons w0 v') * G (Fin.cons w1 v'))) := fun v' => by
        change pw u v' * (∑ w, u w * G (Fin.cons w v')) ^ 2 = _
        rw [pow_two, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w0 _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w1 _ => ?_
        ring
      rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun v' _ => h1 v', Finset.sum_comm]
      refine Finset.sum_congr rfl fun w0 _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w1 _ => ?_
      change _ = u w0 * u w1 * ∑ v' : Fin m → X, pw u v' * (G (Fin.cons w0 v') * G (Fin.cons w1 v'))
      rw [Finset.mul_sum]
    -- Jensen for the power 2 ^ m
    have hJm : (∑ p : X × X, (u p.1 * u p.2) * H p.1 p.2) ^ (2 ^ m) ≤
        ∑ p : X × X, (u p.1 * u p.2) * H p.1 p.2 ^ (2 ^ m) := by
      refine Real.pow_arith_mean_le_arith_mean_pow univ (fun p : X × X => u p.1 * u p.2)
        (fun p => H p.1 p.2) (fun p _ => mul_nonneg (hu _) (hu _)) ?_ (fun p _ => hH0 _ _) _
      rw [Fintype.sum_prod_type]
      simp only [← Finset.mul_sum, hu1, mul_one]
    -- induction hypothesis, for each pair of first coordinates
    have hIH : ∀ w0 w1 : X, H w0 w1 ^ (2 ^ m) ≤
        ∑ v0 : Fin m → X, ∑ v1 : Fin m → X, pw u v0 * pw u v1 *
          ∏ σ : Fin m → Bool, (G (Fin.cons w0 (fun j => if σ j then v1 j else v0 j)) *
            G (Fin.cons w1 (fun j => if σ j then v1 j else v0 j))) := fun w0 w1 =>
      ih (fun v' => G (Fin.cons w0 v') * G (Fin.cons w1 v'))
        (fun v' => mul_nonneg (hG _) (hG _))
    -- the right side
    have hR : ∑ v0 : Fin (m + 1) → X, ∑ v1 : Fin (m + 1) → X, pw u v0 * pw u v1 *
          ∏ σ : Fin (m + 1) → Bool, G (fun j => if σ j then v1 j else v0 j) =
        ∑ p : X × X, (u p.1 * u p.2) *
          ∑ v0 : Fin m → X, ∑ v1 : Fin m → X, pw u v0 * pw u v1 *
            ∏ σ : Fin m → Bool, (G (Fin.cons p.1 (fun j => if σ j then v1 j else v0 j)) *
              G (Fin.cons p.2 (fun j => if σ j then v1 j else v0 j))) := by
      rw [Fintype.sum_prod_type, sum_cons]
      refine Finset.sum_congr rfl fun w0 _ => ?_
      rw [Finset.sum_congr rfl fun v0 _ => sum_cons _, Finset.sum_comm]
      refine Finset.sum_congr rfl fun w1 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v0 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v1 _ => ?_
      rw [pw_cons, pw_cons, prod_cons, Fintype.prod_bool, Finset.prod_mul_distrib]
      simp only [mix_cons]
      simp only [ite_true, Bool.false_eq_true, ite_false]
      ring
    calc (∑ v : Fin (m + 1) → X, pw u v * G v) ^ (2 ^ (m + 1))
        = ((∑ v' : Fin m → X, pw u v' * A v') ^ 2) ^ (2 ^ m) := by
          rw [hS, ← pow_mul, pow_succ, mul_comm]
      _ ≤ (∑ p : X × X, (u p.1 * u p.2) * H p.1 p.2) ^ (2 ^ m) := by
          rw [← hmid]
          exact pow_le_pow_left₀ (sq_nonneg _) hJ2 _
      _ ≤ ∑ p : X × X, (u p.1 * u p.2) * H p.1 p.2 ^ (2 ^ m) := hJm
      _ ≤ _ := by
          rw [hR]
          exact Finset.sum_le_sum fun p _ =>
            mul_le_mul_of_nonneg_left (hIH p.1 p.2) (mul_nonneg (hu _) (hu _))

end DUStar
