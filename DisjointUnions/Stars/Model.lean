module

public import DisjointUnions.Stars.Noise

/-!
# The random labelling used in the two-scale lemma

Each point of `Fin n` gets a label in `Lab m L = Option (Fin m × Fin L)`: the label
`some (j, h)` with probability `ε` each, no label with probability `1 - m L ε`.
For `v : Fin m → Fin (L+1)` the set `s^v` consists of the points with a label `(j, h)`, `h < v j`.
An unlabelled point is in `y` when its extra bit is `true`.
-/

@[expose] public section

open Finset

namespace DUStar

/-- labels -/
abbrev Lab (m L : ℕ) := Option (Fin m × Fin L)

/-- weight of a label -/
def wLab (m L : ℕ) (ε : ℝ) : Lab m L → ℝ
  | none => 1 - m * L * ε
  | some _ => ε

/-- the point is in `y ∪ s^v` -/
def gA {m L : ℕ} (v : Fin m → Fin (L + 1)) : Lab m L → Bool → Bool
  | none, b => b
  | some (j, h), _ => decide (h.val < (v j).val)

/-- the point is in `e_J`, the union over `j ∈ J` of the slices strictly between the two
corners `v0 j`, `v1 j` (in either order) -/
def gE {m L : ℕ} (J : Finset (Fin m)) (v0 v1 : Fin m → Fin (L + 1)) : Lab m L → Unit → Bool
  | none, _ => false
  | some (j, h), _ =>
    decide (j ∈ J ∧ min (v0 j).val (v1 j).val ≤ h.val ∧ h.val < max (v0 j).val (v1 j).val)

/-- indicator of a family, on 0/1 vectors -/
noncomputable def ind {n : ℕ} (F : Finset (Fin n) → Prop) (z : Fin n → Bool) : ℝ :=
  open Classical in if F (supp z) then 1 else 0

lemma mu_eq_ind (n : ℕ) (p : ℝ) (F : Finset (Fin n) → Prop) :
    mu n p F = ∑ z : Fin n → Bool, pw (bern p) z * ind F z := rfl

/-- `y ∪ s^v` -/
def setA {n m L : ℕ} (v : Fin m → Fin (L + 1)) (ℓ : Fin n → Lab m L) (b : Fin n → Bool) :
    Finset (Fin n) := supp fun i => gA v (ℓ i) (b i)

/-- `e_J` -/
def setE {n m L : ℕ} (J : Finset (Fin m)) (v0 v1 : Fin m → Fin (L + 1)) (ℓ : Fin n → Lab m L) :
    Finset (Fin n) := supp fun i => gE J v0 v1 (ℓ i) ()

end DUStar
