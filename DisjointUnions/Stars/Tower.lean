module

public import DisjointUnions.Stars.Sizes
public import DisjointUnions.Stars.Base

/-!
# From the star theorem to the tower bound

`step`: a system with stars of size `m`, with `U(t,r) ≤ m`, gives a one-coloured system of size
`t + 1`.

`tower`: `U(t,r) ≤ tw (2 (t - 2)) (6 r r!)`, given the abstract star theorem.
-/

@[expose] public section

open Finset

namespace DUStar

/-- Theorem 1 ⇒ recursion step: a system with stars of size m, and U(t,r) ≤ m, give a
one-coloured system of size t+1 -/
theorem step (t r m n : ℕ) (ht : 1 ≤ t) (hU : HasU t r m)
    (hS : ∀ χ : Finset (Fin n) → Fin r, StarSys χ m) : HasU (t + 1) r n := by
  intro χ
  obtain ⟨D, hDne, hDdis, hstar⟩ := hS χ
  obtain ⟨E', hE'ne, hE'dis, c, hc⟩ := hU (fun J => χ (J.biUnion D))
  have hc0 : χ ((E' ⟨0, ht⟩).biUnion D) = c := by
    have := hc {⟨0, ht⟩} (singleton_nonempty _)
    rwa [singleton_biUnion] at this
  obtain ⟨x, hxne, hxdis, hxc, hxstar⟩ := hstar (E' ⟨0, ht⟩) (hE'ne _)
  rw [hc0] at hxc hxstar
  have hbb : ∀ J : Finset (Fin t),
      J.biUnion (fun i => (E' i).biUnion D) = (J.biUnion E').biUnion D :=
    fun J => by rw [biUnion_biUnion]
  refine ⟨Fin.cons x (fun i => (E' i).biUnion D), ?_, ?_, c, ?_⟩
  · intro i
    induction i using Fin.cases with
    | zero => simpa using hxne
    | succ i =>
      simp only [Fin.cons_succ, biUnion_nonempty]
      obtain ⟨j, hj⟩ := hE'ne i
      exact ⟨j, hj, hDne j⟩
  · have hxE : ∀ j : Fin t, Disjoint x ((E' j).biUnion D) := fun j =>
      (disjoint_biUnion_right _ _ _).mpr fun a _ => hxdis a
    intro i j hij
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact absurd rfl hij
      | succ j => simpa using hxE j
    | succ i =>
      induction j using Fin.cases with
      | zero => simpa using (hxE i).symm
      | succ j =>
        simp only [Fin.cons_succ]
        have hij' : i ≠ j := fun h => hij (by rw [h])
        refine (disjoint_biUnion_left _ _ _).mpr fun a ha =>
          (disjoint_biUnion_right _ _ _).mpr fun b hb => hDdis a b ?_
        rintro rfl
        exact disjoint_left.mp (hE'dis i j hij') ha hb
  · intro J hJ
    set J' : Finset (Fin t) := univ.filter (fun i => i.succ ∈ J) with hJ'
    have hsucc : ∀ y, y ∈ J'.biUnion (fun i => (E' i).biUnion D) ↔
        ∃ i : Fin t, i.succ ∈ J ∧ y ∈ (E' i).biUnion D := by
      intro y
      rw [mem_biUnion]
      constructor
      · rintro ⟨i, hi, hy⟩; exact ⟨i, (mem_filter.mp hi).2, hy⟩
      · rintro ⟨i, hi, hy⟩; exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩, hy⟩
    by_cases h0 : (0 : Fin (t + 1)) ∈ J
    · have hJeq : J.biUnion (Fin.cons x (fun i => (E' i).biUnion D) : Fin (t + 1) → _) =
          x ∪ J'.biUnion (fun i => (E' i).biUnion D) := by
        ext y
        rw [mem_union, hsucc, mem_biUnion]
        constructor
        · rintro ⟨i, hi, hy⟩
          induction i using Fin.cases with
          | zero => left; simpa using hy
          | succ i => right; exact ⟨i, hi, by simpa using hy⟩
        · rintro (hy | ⟨i, hi, hy⟩)
          · exact ⟨0, h0, by simpa using hy⟩
          · exact ⟨i.succ, hi, by simpa using hy⟩
      rw [hJeq, hbb]
      by_cases hJ'e : J'.Nonempty
      · apply hxstar
        obtain ⟨i, hi⟩ := hJ'e
        obtain ⟨j, hj⟩ := hE'ne i
        exact ⟨j, mem_biUnion.mpr ⟨i, hi, hj⟩⟩
      · rw [not_nonempty_iff_eq_empty] at hJ'e
        rw [hJ'e]; simpa using hxc
    · have hJeq : J.biUnion (Fin.cons x (fun i => (E' i).biUnion D) : Fin (t + 1) → _) =
          J'.biUnion (fun i => (E' i).biUnion D) := by
        ext y
        rw [hsucc, mem_biUnion]
        constructor
        · rintro ⟨i, hi, hy⟩
          induction i using Fin.cases with
          | zero => exact absurd hi h0
          | succ i => exact ⟨i, hi, by simpa using hy⟩
        · rintro ⟨i, hi, hy⟩
          exact ⟨i.succ, hi, by simpa using hy⟩
      rw [hJeq, hbb]
      apply hc
      obtain ⟨i, hi⟩ := hJ
      induction i using Fin.cases with
      | zero => exact absurd hi h0
      | succ i => exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩

/-- the size inequality that drives the recursion -/
lemma tw_star (r B : ℕ) (hr : 2 ≤ r) (hB : 3 * r.factorial - 1 ≤ B) :
    Nreq B r + r + 1 ≤ 2 ^ (2 * r * B + 3) := by
  unfold Nreq
  rcases Nat.eq_or_lt_of_le hr with rfl | hr3
  · have hB5 : 5 ≤ B := by simpa [Nat.factorial] using hB
    have hy : 2 ^ 5 ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) hB5
    have e : 2 * 2 * B + 3 = B * 4 + 3 := by ring
    rw [e, pow_add (2 : ℕ) (B * 4), pow_mul]
    generalize 2 ^ B = y at hy ⊢
    have h1 : 32 * 32 ≤ y * y := Nat.mul_le_mul hy hy
    have h2 : 1024 * (y * y) ≤ (y * y) * (y * y) := Nat.mul_le_mul_right _ h1
    have e1 : 4 ^ (2 + 1) * (2 * (3 * y * 2) ^ 2) = 4608 * (y * y) := by ring
    have e2 : y ^ 4 * 2 ^ 3 = 8 * ((y * y) * (y * y)) := by ring
    rw [e1, e2]
    omega
  · have hfac : r ≤ r.factorial := Nat.self_le_factorial r
    have hB4 : r + 4 ≤ B := by omega
    have hr2 : r ≤ 2 ^ (r - 1) := by
      have := Nat.lt_two_pow_self (n := r - 1); omega
    have h3r : 3 * r ≤ 2 ^ (r + 1) := by
      have e : r + 1 = (r - 1) + 2 := by omega
      rw [e, pow_add]; omega
    have h1 : (3 * 2 ^ B * r) ^ r ≤ 2 ^ ((r + 1) * r + B * r) := by
      rw [pow_add, pow_mul, pow_mul, ← mul_pow]
      apply Nat.pow_le_pow_left
      calc 3 * 2 ^ B * r = 3 * r * 2 ^ B := by ring
        _ ≤ 2 ^ (r + 1) * 2 ^ B := Nat.mul_le_mul_right _ h3r
    have h2 : 4 ^ (r + 1) * (r * (3 * 2 ^ B * r) ^ r) ≤
        2 ^ (2 * (r + 1) + ((r - 1) + ((r + 1) * r + B * r))) := by
      rw [pow_add (2 : ℕ) (2 * (r + 1)), pow_add (2 : ℕ) (r - 1), pow_mul]
      exact Nat.mul_le_mul (le_of_eq (by norm_num)) (Nat.mul_le_mul hr2 h1)
    have h3 : r + 3 ≤ 2 ^ (2 * (r + 1) + ((r - 1) + ((r + 1) * r + B * r))) := by
      have h := Nat.lt_two_pow_self (n := r + 3)
      have : 2 ^ (r + 3) ≤ 2 ^ (2 * (r + 1) + ((r - 1) + ((r + 1) * r + B * r))) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have h4 : 2 ^ (2 * (r + 1) + ((r - 1) + ((r + 1) * r + B * r)) + 1) ≤
        2 ^ (2 * r * B + 3) := by
      apply Nat.pow_le_pow_right (by norm_num)
      have h5 : r * (r + 4) ≤ r * B := Nat.mul_le_mul_left _ hB4
      have e1 : (r + 1) * r = r * r + r := by ring
      have e2 : r * (r + 4) = r * r + 4 * r := by ring
      have e3 : 2 * r * B = 2 * (r * B) := by ring
      have e4 : B * r = r * B := by ring
      omega
    rw [pow_succ] at h4
    omega

theorem tower (hA : StarAbstractStatement) (t r : ℕ) (ht : 2 ≤ t) (hr : 2 ≤ r) :
    HasU t r (tw (2 * (t - 2)) (6 * r * r.factorial)) := by
  have hfac : 1 ≤ r.factorial := Nat.factorial_pos r
  have hfac2 : r ≤ r.factorial := Nat.self_le_factorial r
  have key : ∃ B, HasU t r B ∧ 3 * r.factorial - 1 ≤ B ∧
      2 * r * B + 3 ≤ tw (2 * (t - 2)) (6 * r * r.factorial) := by
    induction t, ht using Nat.le_induction with
    | base =>
      refine ⟨3 * r.factorial - 1, ?_, le_rfl, ?_⟩
      · exact hasU_mono (by have := schur_le r (by omega); omega) (hasU_two r)
      · simp only [Nat.sub_self, Nat.mul_zero, tw, Function.iterate_zero, id_eq]
        obtain ⟨b, hb⟩ : ∃ b, 3 * r.factorial = b + 1 := ⟨3 * r.factorial - 1, by omega⟩
        have e1 : 6 * r * r.factorial = 2 * r * (3 * r.factorial) := by ring
        rw [e1, hb, Nat.add_sub_cancel, Nat.mul_add]
        omega
    | succ t ht ih =>
      obtain ⟨B, hUB, hB, hM⟩ := ih
      have et : 2 * (t + 1 - 2) = 2 * (t - 2) + 2 := by omega
      rw [et, tw_add_two]
      generalize tw (2 * (t - 2)) (6 * r * r.factorial) = M at hM
      have hstar := tw_star r B hr hB
      have hpowM : 2 ^ (2 * r * B + 3) ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) hM
      have hB5 : 5 ≤ B := by omega
      have hrB : 2 * B ≤ r * B := Nat.mul_le_mul_right _ hr
      have hrB' : r * 5 ≤ r * B := Nat.mul_le_mul_left _ hB5
      have e3 : 2 * r * B = 2 * (r * B) := by ring
      have h2M : 2 * M ≤ 2 ^ M := by
        obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
        have := Nat.lt_two_pow_self (n := M')
        rw [pow_succ]; omega
      obtain ⟨N', hN'⟩ : ∃ N', 2 ^ M = N' + r + 1 := ⟨2 ^ M - r - 1, by omega⟩
      have hNreq : Nreq B r ≤ N' := by omega
      have hBN : B ≤ N' := by omega
      have hS : ∀ χ : Finset (Fin (2 ^ N')) → Fin r, StarSys χ B :=
        star_thm hA B r (2 ^ N') (by omega) hr (Nat.pow_le_pow_right (by norm_num) hNreq)
      refine ⟨2 ^ N', step t r B (2 ^ N') (by omega) hUB hS, ?_, ?_⟩
      · have := Nat.lt_two_pow_self (n := N'); omega
      · rw [hN', pow_succ, pow_add]
        have h1 : r + 1 ≤ 2 ^ r := Nat.lt_two_pow_self
        have h2 : 2 ^ 1 ≤ 2 ^ N' := Nat.pow_le_pow_right (by norm_num) (by omega)
        nlinarith [Nat.mul_le_mul_left (2 ^ N') h1]
  obtain ⟨B, hUB, -, hM⟩ := key
  refine hasU_mono ?_ hUB
  have : 1 * B ≤ 2 * r * B := Nat.mul_le_mul_right _ (by omega)
  omega

end DUStar
