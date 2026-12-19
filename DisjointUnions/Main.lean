module

public import DisjointUnions.Tower

/-!
# The disjoint unions theorem with a tower of height `2 (t + r - 2)`

`tw h x` is a tower of `h` twos topped by `x` (`tw 0 x = x`, `tw (h+1) x = 2 ^ tw h x`).

`disjoint_unions`: for `t, r ≥ 1` and `n ≥ tw (2 (t + r - 2)) 12`, every colouring
`χ : Finset (Fin n) → Fin r` has `t` pairwise disjoint nonempty sets all of whose nonempty unions
have one colour.  In Taylor's notation `U(t, r) ≤ tw_{2(t+r-2)}(12)`, against his alternating
stack of height `2 r (t - 1)` (JCTA 30 (1981) 339–344).
-/

@[expose] public section

open Finset

namespace DisjointUnions

/-- `4 U(t, r) ≤ tw (2 (t + r - 2)) 12`. -/
theorem DU_tower_four (t r n : ℕ) (ht : 1 ≤ t) (hr : 1 ≤ r)
    (hn : tw (2 * (t + r - 2)) 12 ≤ 4 * n) : DU t r n := by
  obtain ⟨i, rfl⟩ : ∃ i, t = i + 1 := ⟨t - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, r = j + 1 := ⟨r - 1, by omega⟩
  have h := G_bound i j
  rw [show i + 1 + (j + 1) - 2 = i + j by omega] at hn
  exact DU_mono (by omega) (DU_G i j)

theorem DU_tower (t r : ℕ) (ht : 1 ≤ t) (hr : 1 ≤ r) : DU t r (tw (2 * (t + r - 2)) 12) :=
  DU_tower_four t r _ ht hr (by omega)

/-- **Disjoint unions theorem.** -/
theorem disjoint_unions (t r n : ℕ) (ht : 1 ≤ t) (hr : 1 ≤ r)
    (hn : tw (2 * (t + r - 2)) 12 ≤ n) (χ : Finset (Fin n) → Fin r) :
    ∃ D : Fin t → Finset (Fin n), (∀ i, (D i).Nonempty) ∧
      (∀ i j, i ≠ j → Disjoint (D i) (D j)) ∧
      ∃ c, ∀ T : Finset (Fin t), T.Nonempty → χ (T.biUnion D) = c := by
  obtain ⟨c, hc⟩ := DU_mono hn (DU_tower t r ht hr) (Fin r)
    (fun S : Finset ℕ => χ (univ.filter (fun x : Fin n => (x : ℕ) ∈ S))) univ
    (by rw [card_univ, Fintype.card_fin]) (fun _ _ _ => mem_univ _)
  obtain ⟨D, hD1, hD2, hD3⟩ := cfg_fin n t χ c hc
  exact ⟨D, hD1, hD2, c, hD3⟩

/-- The same with the ground set of size exactly the tower. -/
theorem disjoint_unions_tw (t r : ℕ) (ht : 1 ≤ t) (hr : 1 ≤ r)
    (χ : Finset (Fin (tw (2 * (t + r - 2)) 12)) → Fin r) :
    ∃ D : Fin t → Finset (Fin (tw (2 * (t + r - 2)) 12)), (∀ i, (D i).Nonempty) ∧
      (∀ i j, i ≠ j → Disjoint (D i) (D j)) ∧
      ∃ c, ∀ T : Finset (Fin t), T.Nonempty → χ (T.biUnion D) = c :=
  disjoint_unions t r _ ht hr le_rfl χ

end DisjointUnions
