module

public import DisjointUnions.Stars.Defs

/-!
# Interfaces between the parts of the proof

`TwoScaleStatement`: the two-scale lemma (Lemma 4 of the write-up), with the empty set put
into the rare family `H`, and one-step conditions `hV` (variance), `hM` (mean shift),
`hC` (coincidences in the box).

`StarAbstractStatement`: the star theorem for abstract scales `ε 1 < … < ε (r+1)` and
thresholds `τ 0 ≤ … ≤ τ r`.
-/

@[expose] public section

open Finset

namespace DUStar

def TwoScaleStatement : Prop :=
  ∀ (n m L q : ℕ) (ε p τ : ℝ), 0 < ε → 0 < τ → τ ≤ 1 → 0 < p →
    (m : ℝ) * L * ε ≤ 1 / 4 →
    12 * (q : ℝ) ^ 2 * (m * L * ε) ≤ p * (τ / 2) ^ (2 * q) →
    16 * (n : ℝ) * (m * L * ε) ^ 2 ≤ τ ^ 2 * p →
    4 * (m : ℝ) ≤ (L + 1) * (1 / 2 * (τ / 2) ^ q) ^ (2 ^ m) →
    ∀ (P : Fin q → ℝ), (∀ c, p ≤ P c ∧ P c ≤ 1 / 4) →
    ∀ (G : Fin q → Finset (Fin n) → Prop), (∀ c, τ ≤ mu n (P c) (G c)) →
    ∀ (H : Finset (Fin n) → Prop), H ∅ →
    (∀ b : ℕ, 1 ≤ b → b ≤ m * L →
      mu n (b * ε) H * 2 ^ (m + 2) ≤ (1 / 2 * (τ / 2) ^ q) ^ (2 ^ m)) →
    ∃ (D : Fin m → Finset (Fin n)) (x : Fin q → Finset (Fin n)),
      (∀ i j, i ≠ j → Disjoint (D i) (D j)) ∧ (∀ c j, Disjoint (x c) (D j)) ∧
      (∀ J : Finset (Fin m), J.Nonempty → ¬ H (J.biUnion D)) ∧
      ∀ c, ∀ J : Finset (Fin m), G c (x c ∪ J.biUnion D)

def StarAbstractStatement : Prop :=
  ∀ (n m r : ℕ) (τ ε : ℕ → ℝ) (L : ℕ → ℕ), 1 ≤ r →
    (∀ k, k ≤ r → 0 < τ k ∧ τ k ≤ 1) → (∀ k, k < r → τ k ≤ τ (k + 1)) →
    (∀ k, 0 < ε k) → (∀ k, 1 ≤ k → k ≤ r → ε k ≤ ε (k + 1)) → ε (r + 1) ≤ 1 / 4 →
    (r : ℝ) * τ r ≤ 1 / 2 → 1 ≤ (n : ℝ) * ε (r + 1) →
    (∀ k, 1 ≤ k → k ≤ r → 1 ≤ (1 + (n : ℝ) * ε k) * τ (k - 1)) →
    (∀ k, 1 ≤ k → k ≤ r → (m : ℝ) * L k * ε k ≤ 1 / 4) →
    (∀ k, 1 ≤ k → k ≤ r →
      12 * (r : ℝ) ^ 2 * (m * L k * ε k) ≤ ε (k + 1) * (τ k / 2) ^ (2 * r)) →
    (∀ k, 1 ≤ k → k ≤ r → 16 * (n : ℝ) * (m * L k * ε k) ^ 2 ≤ τ k ^ 2 * ε (k + 1)) →
    (∀ k, 1 ≤ k → k ≤ r → 4 * (m : ℝ) ≤ (L k + 1) * (1 / 2 * (τ k / 2) ^ r) ^ (2 ^ m)) →
    (∀ k, 1 ≤ k → k ≤ r →
      ((r : ℝ) + 1) * τ (k - 1) * 2 ^ (m + 2) ≤ (1 / 2 * (τ k / 2) ^ r) ^ (2 ^ m)) →
    ∀ χ : Finset (Fin n) → Fin r, StarSys χ m

end DUStar
