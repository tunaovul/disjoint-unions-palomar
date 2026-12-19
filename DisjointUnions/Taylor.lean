module

public import DisjointUnions.Defs

/-!
# Taylor's Lemma 2.1 (A. D. Taylor, JCTA 30 (1981) 339–344)

For every colouring `χ` of finite sets with at most `κ` colours there are `m + 1` pairwise
disjoint nonempty subsets `d 0, …, d m` of `range (bT m κ)` such that `d 0 ∪ s` has the colour of
`d 0` for every union `s` of some of `d 1, …, d m`.

`bT m κ` follows Taylor's recursion `b(1,k) = 1`, `b(r,k) ≤ (k+1) + b(r-1, ·)`, with the slightly
wasteful colour count `(κ+1)² κ` (ordered pairs) in place of his `κ²(κ+1)/2`.
-/

@[expose] public section

open Finset

namespace DisjointUnions

/-- `bT m κ` bounds Taylor's `b(m + 1, κ)`. -/
def bT : ℕ → ℕ → ℕ
  | 0, _ => 1
  | m + 1, κ => (κ + 1) + bT m ((κ + 1) ^ 2 * κ)

lemma bT_pos : ∀ m κ, 0 < bT m κ
  | 0, _ => by simp [bT]
  | m + 1, κ => by simp [bT]

/-- Conclusion of Taylor's Lemma 2.1 inside `range b`. -/
def Lem {K : Type*} (χ : Finset ℕ → K) (m b : ℕ) : Prop :=
  ∃ d : ℕ → Finset ℕ, (∀ i ≤ m, (d i).Nonempty ∧ d i ⊆ range b) ∧
    (∀ i ≤ m, ∀ j ≤ m, i ≠ j → Disjoint (d i) (d j)) ∧
    ∀ T ⊆ Icc 1 m, χ (d 0 ∪ T.biUnion d) = χ (d 0)

theorem lemma21 : ∀ (m : ℕ) (K : Type) [Fintype K] (κ : ℕ), Fintype.card K ≤ κ →
    ∀ χ : Finset ℕ → K, Lem χ m (bT m κ) := by
  intro m
  induction m with
  | zero =>
    intro K _ κ _ χ
    refine ⟨fun _ => {0}, ?_, ?_, ?_⟩
    · intro i _; exact ⟨singleton_nonempty 0, by simp [bT]⟩
    · intro i hi j hj hij; omega
    · intro T hT
      have : T = ∅ := by
        apply eq_empty_of_forall_notMem
        intro x hx
        have := mem_Icc.mp (hT hx)
        omega
      subst this
      simp
  | succ m ih =>
    intro K _ κ hK χ
    classical
    obtain ⟨c, hc⟩ : ∃ c, c = κ + 1 := ⟨_, rfl⟩
    have hbT : bT (m + 1) κ = c + bT m (c ^ 2 * κ) := by rw [hc]; rfl
    rw [hbT]
    obtain ⟨sh, hsh⟩ : ∃ sh : Finset ℕ → Finset ℕ, ∀ U, sh U = U.image (· + c) :=
      ⟨_, fun _ => rfl⟩
    have mem_sh : ∀ U x, x ∈ sh U ↔ c ≤ x ∧ x - c ∈ U := by
      intro U x
      rw [hsh, mem_image]
      constructor
      · rintro ⟨y, hy, rfl⟩; exact ⟨by omega, by simpa using hy⟩
      · rintro ⟨h1, h2⟩; exact ⟨x - c, h2, by omega⟩
    have key : ∀ U : Finset ℕ, ∃ pq : Fin c × Fin c, pq.1 < pq.2 ∧
        χ (range ((pq.1 : ℕ) + 1) ∪ sh U) = χ (range ((pq.2 : ℕ) + 1) ∪ sh U) := by
      intro U
      obtain ⟨x, y, hxy, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt
        (fun p : Fin c => χ (range ((p : ℕ) + 1) ∪ sh U)) (by rw [Fintype.card_fin]; omega)
      rcases lt_or_gt_of_ne hxy with h | h
      · exact ⟨(x, y), h, hf⟩
      · exact ⟨(y, x), h, hf.symm⟩
    choose g hg using key
    obtain ⟨t, ht1, ht2, ht3⟩ := ih ((Fin c × Fin c) × K) (c ^ 2 * κ) (by
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, sq]
      exact Nat.mul_le_mul_left _ hK)
      (fun U => (g U, χ (range (((g U).1 : ℕ) + 1) ∪ sh U)))
    obtain ⟨p, hp⟩ : ∃ p : ℕ, p = ((g (t 0)).1 : ℕ) := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q : ℕ, q = ((g (t 0)).2 : ℕ) := ⟨_, rfl⟩
    have hpq : p < q := by rw [hp, hq]; exact (hg (t 0)).1
    have hqc : q < c := by rw [hq]; exact (g (t 0)).2.2
    obtain ⟨d, hd⟩ : ∃ d : ℕ → Finset ℕ, ∀ i, d i = if i = 0 then range (p + 1) ∪ sh (t 0)
        else if i ≤ m then sh (t i) else Ico (p + 1) (q + 1) := ⟨_, fun _ => rfl⟩
    have hmem : ∀ i ≤ m + 1, ∀ x, x ∈ d i ↔ (i = 0 ∧ x ≤ p) ∨ (i ≤ m ∧ c ≤ x ∧ x - c ∈ t i)
        ∨ (i = m + 1 ∧ p + 1 ≤ x ∧ x ≤ q) := by
      intro i hi x
      rw [hd]
      by_cases h0 : i = 0
      · subst h0
        rw [ite_eq_left rfl, mem_union, mem_range, mem_sh]
        constructor
        · rintro (h | h)
          · exact Or.inl ⟨rfl, by omega⟩
          · exact Or.inr (Or.inl ⟨Nat.zero_le _, h⟩)
        · rintro (⟨-, h⟩ | ⟨-, h⟩ | ⟨h, -⟩)
          · exact Or.inl (by omega)
          · exact Or.inr h
          · omega
      · by_cases hm : i ≤ m
        · rw [ite_eq_right h0, ite_eq_left hm, mem_sh]
          constructor
          · intro h; exact Or.inr (Or.inl ⟨hm, h⟩)
          · rintro (⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩)
            · exact absurd h h0
            · exact h
            · omega
        · rw [ite_eq_right h0, ite_eq_right hm, mem_Ico]
          constructor
          · intro h; exact Or.inr (Or.inr ⟨by omega, h.1, by omega⟩)
          · rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h1, h2⟩)
            · exact absurd h h0
            · exact absurd h hm
            · exact ⟨h1, by omega⟩
    refine ⟨d, ?_, ?_, ?_⟩
    · intro i hi
      constructor
      · by_cases h0 : i = 0
        · exact ⟨0, (hmem i hi 0).mpr (Or.inl ⟨h0, Nat.zero_le _⟩)⟩
        · by_cases hm : i ≤ m
          · obtain ⟨y, hy⟩ := (ht1 i hm).1
            exact ⟨y + c, (hmem i hi _).mpr (Or.inr (Or.inl ⟨hm, by omega, by simpa using hy⟩))⟩
          · exact ⟨p + 1, (hmem i hi _).mpr (Or.inr (Or.inr ⟨by omega, le_rfl, by omega⟩))⟩
      · intro x hx
        rw [mem_range]
        rcases (hmem i hi x).mp hx with ⟨-, h⟩ | ⟨hm, h1, h2⟩ | ⟨-, -, h⟩
        · omega
        · have := mem_range.mp ((ht1 i hm).2 h2); omega
        · omega
    · intro i hi j hj hij
      rw [Finset.disjoint_left]
      intro x hx hx'
      rcases (hmem i hi x).mp hx with ⟨h0, h⟩ | ⟨hm, h1, h2⟩ | ⟨hl, h1, h2⟩ <;>
        rcases (hmem j hj x).mp hx' with ⟨h0', h'⟩ | ⟨hm', h1', h2'⟩ | ⟨hl', h1', h2'⟩ <;>
        first
          | omega
          | exact Finset.disjoint_left.mp (ht2 i hm j hm' hij) h2 h2'
    · intro T hT
      obtain ⟨T', hT'⟩ : ∃ T', T' = T.erase (m + 1) := ⟨_, rfl⟩
      have hT'sub : T' ⊆ Icc 1 m := by
        intro i hi
        rw [hT', mem_erase] at hi
        have := mem_Icc.mp (hT hi.2)
        rw [mem_Icc]; omega
      have hψ := ht3 T' hT'sub
      simp only [Prod.mk.injEq] at hψ
      obtain ⟨hg1, hχ1⟩ := hψ
      have hgg := hg (t 0 ∪ T'.biUnion t)
      rw [hg1] at hgg hχ1
      rw [← hp] at hgg hχ1
      rw [← hq] at hgg
      have hd0 : d 0 = range (p + 1) ∪ sh (t 0) := by rw [hd, ite_eq_left rfl]
      have hset : d 0 ∪ T.biUnion d
          = range ((if m + 1 ∈ T then q else p) + 1) ∪ sh (t 0 ∪ T'.biUnion t) := by
        ext x
        simp only [mem_union, mem_biUnion, mem_range, mem_sh]
        constructor
        · rintro (hx | ⟨i, hiT, hx⟩)
          · rcases (hmem 0 (Nat.zero_le _) x).mp hx with ⟨-, h⟩ | ⟨-, h1, h2⟩ | ⟨h, -⟩
            · left; split_ifs <;> omega
            · exact Or.inr ⟨h1, Or.inl h2⟩
            · omega
          · have hi := mem_Icc.mp (hT hiT)
            rcases (hmem i hi.2 x).mp hx with ⟨h, -⟩ | ⟨hm, h1, h2⟩ | ⟨hl, h1, h2⟩
            · omega
            · exact Or.inr ⟨h1, Or.inr ⟨i, by rw [hT']; exact mem_erase.mpr ⟨by omega, hiT⟩, h2⟩⟩
            · left; rw [ite_eq_left (hl ▸ hiT)]; omega
        · rintro (hx | ⟨h1, h2 | ⟨i, hiT', h2⟩⟩)
          · by_cases hxp : x ≤ p
            · exact Or.inl ((hmem 0 (Nat.zero_le _) x).mpr (Or.inl ⟨rfl, hxp⟩))
            · have hT1 : m + 1 ∈ T := by
                by_contra hn
                rw [ite_eq_right hn] at hx
                omega
              rw [ite_eq_left hT1] at hx
              exact Or.inr ⟨m + 1, hT1, (hmem (m + 1) le_rfl x).mpr
                (Or.inr (Or.inr ⟨rfl, by omega, by omega⟩))⟩
          · exact Or.inl ((hmem 0 (Nat.zero_le _) x).mpr (Or.inr (Or.inl ⟨Nat.zero_le _, h1, h2⟩)))
          · have hi := mem_Icc.mp (hT'sub hiT')
            rw [hT'] at hiT'
            exact Or.inr ⟨i, (mem_erase.mp hiT').2, (hmem i (by omega) x).mpr
              (Or.inr (Or.inl ⟨hi.2, h1, h2⟩))⟩
      rw [hset, hd0]
      split_ifs
      · exact hgg.2.symm.trans hχ1
      · exact hχ1

/-- Lemma 2.1 placed in the block `[o, o + bT m κ)`. -/
theorem lemma21_shift (m : ℕ) (K : Type) [Fintype K] (κ : ℕ) (hK : Fintype.card K ≤ κ)
    (o : ℕ) (χ : Finset ℕ → K) :
    ∃ d : ℕ → Finset ℕ, (∀ i ≤ m, (d i).Nonempty ∧ ∀ x ∈ d i, o ≤ x ∧ x < o + bT m κ) ∧
      (∀ i ≤ m, ∀ j ≤ m, i ≠ j → Disjoint (d i) (d j)) ∧
      ∀ T ⊆ Icc 1 m, χ (d 0 ∪ T.biUnion d) = χ (d 0) := by
  obtain ⟨d, h1, h2, h3⟩ := lemma21 m K κ hK (fun U => χ (U.image (· + o)))
  have hinj : Function.Injective (· + o) := fun a b h => by simpa using h
  refine ⟨fun i => (d i).image (· + o), ?_, ?_, ?_⟩
  · intro i hi
    refine ⟨(h1 i hi).1.image _, ?_⟩
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    have := mem_range.mp ((h1 i hi).2 hy)
    constructor <;> omega
  · intro i hi j hj hij
    exact (Finset.disjoint_image hinj).mpr (h2 i hi j hj hij)
  · intro T hT
    have := h3 T hT
    simp only [Finset.image_union, Finset.biUnion_image] at this
    exact this

end DisjointUnions
