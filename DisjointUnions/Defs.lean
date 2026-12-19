module

public import Mathlib

/-!
# Disjoint unions theorem: shared definitions

`Cfg χ col m n`: there are `m` pairwise disjoint nonempty subsets of `range n` all of whose
nonempty unions have colour `col` under `χ`.  `tw h x`: a tower of `h` twos topped by `x`.
`cfg_fin` moves a configuration from `range n ⊆ ℕ` to `Fin n`.
-/

@[expose] public section

open Finset

namespace DisjointUnions

variable {C : Type*}

def Cfg (χ : Finset ℕ → C) (col : C) (m n : ℕ) : Prop :=
  ∃ D : ℕ → Finset ℕ, (∀ j < m, (D j).Nonempty ∧ D j ⊆ range n) ∧
    (∀ i < m, ∀ j < m, i ≠ j → Disjoint (D i) (D j)) ∧
    ∀ T ⊆ range m, T.Nonempty → χ (T.biUnion D) = col

lemma Cfg_zero (χ : Finset ℕ → C) (c : C) (n : ℕ) : Cfg χ c 0 n := by
  refine ⟨fun _ => ∅, by simp, by simp, ?_⟩
  intro T hT hne
  obtain ⟨x, hx⟩ := hne
  have := hT hx
  simp at this

lemma Cfg_mono {χ : Finset ℕ → C} {c : C} {m n n' : ℕ} (h : n ≤ n') :
    Cfg χ c m n → Cfg χ c m n' := by
  rintro ⟨D, h1, h2, h3⟩
  exact ⟨D, fun j hj => ⟨(h1 j hj).1, fun x hx =>
    mem_range.mpr (lt_of_lt_of_le (mem_range.mp ((h1 j hj).2 hx)) h)⟩, h2, h3⟩

/-- `tw h x`: a tower of `h` twos topped by `x`. -/
def tw (h x : ℕ) : ℕ := (fun y => 2 ^ y)^[h] x

lemma tw_add_two (h x : ℕ) : tw (h + 2) x = 2 ^ (2 ^ (tw h x)) := by
  simp only [tw, Function.iterate_succ_apply']

lemma tw_mono_right (h : ℕ) {x y : ℕ} (hxy : x ≤ y) : tw h x ≤ tw h y := by
  induction h with
  | zero => exact hxy
  | succ h ih =>
    simp only [tw, Function.iterate_succ_apply'] at ih ⊢
    exact Nat.pow_le_pow_right (by norm_num) ih

/-- From configurations inside `range n ⊆ ℕ` to configurations in `Fin n`. -/
theorem cfg_fin (n m : ℕ) (χ : Finset (Fin n) → C) (col : C)
    (h : Cfg (fun S : Finset ℕ => χ (univ.filter (fun x : Fin n => (x : ℕ) ∈ S))) col m n) :
    ∃ D : Fin m → Finset (Fin n), (∀ i, (D i).Nonempty) ∧
      (∀ i j, i ≠ j → Disjoint (D i) (D j)) ∧
      ∀ T : Finset (Fin m), T.Nonempty → χ (T.biUnion D) = col := by
  obtain ⟨D', h1, h2, h3⟩ := h
  refine ⟨fun i => univ.filter (fun x : Fin n => (x : ℕ) ∈ D' i), ?_, ?_, ?_⟩
  · intro i
    obtain ⟨x, hx⟩ := (h1 i i.2).1
    have hxn : x < n := mem_range.mp ((h1 i i.2).2 hx)
    exact ⟨⟨x, hxn⟩, by simp [hx]⟩
  · intro i j hij
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [mem_filter, mem_univ, true_and] at hx hx'
    exact Finset.disjoint_left.mp (h2 i i.2 j j.2 (Fin.val_ne_of_ne hij)) hx hx'
  · intro T hT
    have := h3 (T.map Fin.valEmbedding) (by
      intro x hx
      simp only [mem_map, Fin.valEmbedding_apply] at hx
      obtain ⟨i, -, rfl⟩ := hx
      exact mem_range.mpr i.2) (by simpa using hT)
    simp only at this
    convert this using 2
    ext x
    simp

end DisjointUnions
