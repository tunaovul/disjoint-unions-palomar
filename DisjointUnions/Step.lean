module

public import DisjointUnions.Taylor

/-!
# The step `U(t, r) ≤ (r (L - 1) + 1) · b(M + 1, r^(r 2^(L-1)))`

`DU t r n`: every colouring of the nonempty subsets of `range n` with at most `r` colours has `t`
pairwise disjoint nonempty sets all of whose nonempty unions have one colour (`U(t, r) ≤ n`).

`DU_step`: if `DU t (r-1) L` and `DU (t-1) r M` then
`DU t r ((r (L-1) + 1) * bT M (r^(r 2^(L-1))))`, for `t ≥ 2`.

Proof (see PROOF_SHORT.md): cut the ground set into `r (L-1) + 1` blocks. For each colour `c` keep a
list `V c` of disjoint sets from used blocks with no union of colour `c`. In a fresh block apply
Taylor's Lemma 2.1 to the vector colouring `S ↦ (χ (X ∪ S))_X`, `X` over the unions of the lists.
Either `d 0` can be appended to some list (at most `r (L-1)` times before a list reaches length
`L`, where `DU t (r-1) L` finishes), or every colour `c` is the colour of some `X_c ∪ d 0`, and
`DU (t-1) r M` inside `d 1, …, d M` finishes with `X_c ∪ d 0` as the last set.
-/

@[expose] public section

open Finset
open scoped Classical

namespace DisjointUnions

def DU (t r n : ℕ) : Prop :=
  ∀ (C : Type) (χ : Finset ℕ → C) (A : Finset C), A.card ≤ r →
    (∀ S ⊆ range n, S.Nonempty → χ S ∈ A) → ∃ col, Cfg χ col t n

lemma DU_mono {t r n n' : ℕ} (h : n ≤ n') (hDU : DU t r n) : DU t r n' := by
  intro C χ A hA hmem
  obtain ⟨col, hcol⟩ := hDU C χ A hA (fun S hS hSne => hmem S (fun x hx =>
    mem_range.mpr (lt_of_lt_of_le (mem_range.mp (hS hx)) h)) hSne)
  exact ⟨col, Cfg_mono h hcol⟩

/-- One colour: `U(t, 1) = t`. -/
theorem DU_one_colour (t r : ℕ) (hr : r ≤ 1) : DU t r t := by
  intro C χ A hA hmem
  refine ⟨χ {0}, fun i => {i}, ?_, ?_, ?_⟩
  · intro j hj; exact ⟨singleton_nonempty j, by simpa using hj⟩
  · intro i _ j _ hij; simpa using hij
  · intro T hT hTne
    rw [Finset.biUnion_singleton_eq_self]
    obtain ⟨x, hx⟩ := hTne
    have hxt := mem_range.mp (hT hx)
    have h0 : χ {0} ∈ A := hmem {0} (by
      intro y hy; rw [mem_singleton] at hy; rw [hy, mem_range]; omega) (singleton_nonempty 0)
    exact Finset.card_le_one.mp (le_trans hA hr) _ (hmem T hT ⟨x, hx⟩) _ h0

/-- One set: `U(1, r) = 1`. -/
theorem DU_one_set (r : ℕ) : DU 1 r 1 := by
  intro C χ A _ _
  refine ⟨χ {0}, fun _ => {0}, ?_, ?_, ?_⟩
  · intro j _; exact ⟨singleton_nonempty 0, by simp⟩
  · intro i hi j hj hij; omega
  · intro T hT hTne
    have : T.biUnion (fun _ => ({0} : Finset ℕ)) = {0} := by
      ext x; simp only [mem_biUnion]; constructor
      · rintro ⟨_, _, hx⟩; exact hx
      · intro hx; obtain ⟨t, ht⟩ := hTne; exact ⟨t, ht, hx⟩
    rw [this]

lemma Cfg_lift {C : Type*} (χ : Finset ℕ → C) (B : ℕ → Finset ℕ) (d n m : ℕ) (col : C)
    (hB1 : ∀ i < d, (B i).Nonempty ∧ B i ⊆ range n)
    (hB2 : ∀ i < d, ∀ j < d, i ≠ j → Disjoint (B i) (B j))
    (h : Cfg (fun U => χ (U.biUnion B)) col m d) : Cfg χ col m n := by
  obtain ⟨E, hE1, hE2, hE3⟩ := h
  refine ⟨fun i => (E i).biUnion B, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨e, he⟩ := (hE1 i hi).1
    have hed := mem_range.mp ((hE1 i hi).2 he)
    obtain ⟨x, hx⟩ := (hB1 e hed).1
    refine ⟨⟨x, mem_biUnion.mpr ⟨e, he, hx⟩⟩, ?_⟩
    intro y hy
    obtain ⟨e', he', hy⟩ := mem_biUnion.mp hy
    exact (hB1 e' (mem_range.mp ((hE1 i hi).2 he'))).2 hy
  · intro i hi j hj hij
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨e, he, hx⟩ := mem_biUnion.mp hx
    obtain ⟨e', he', hx'⟩ := mem_biUnion.mp hx'
    have hed := mem_range.mp ((hE1 i hi).2 he)
    have hed' := mem_range.mp ((hE1 j hj).2 he')
    by_cases hee : e = e'
    · subst hee
      exact Finset.disjoint_left.mp (hE2 i hi j hj hij) he he'
    · exact Finset.disjoint_left.mp (hB2 e hed e' hed' hee) hx hx'
  · intro T hT hTne
    rw [← Finset.biUnion_biUnion]
    exact hE3 T hT hTne

/-- Index set of the vector colouring: a colour and a subset of `range (L - 1)`. -/
abbrev Idx {C : Type} (A : Finset C) (L : ℕ) : Type := ↥A × ↥((range (L - 1)).powerset)

lemma card_vec {C : Type} (A : Finset C) (L r : ℕ) (hAr : A.card ≤ r) :
    Fintype.card (Idx A L → ↥A) ≤ r ^ (r * 2 ^ (L - 1)) := by
  rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, card_powerset,
    card_range]
  rcases Nat.eq_zero_or_pos r with h0 | hpos
  · subst h0
    have : A.card = 0 := by omega
    rw [this]
  · exact le_trans (Nat.pow_le_pow_left hAr _)
      (Nat.pow_le_pow_right hpos (Nat.mul_le_mul_right _ hAr))

theorem step_aux {C : Type} (χ : Finset ℕ → C) (A : Finset C) (t r L M n : ℕ) (ht : 2 ≤ t)
    (hAr : A.card ≤ r) (hL : DU t (r - 1) L) (hM : DU (t - 1) r M)
    (hA : ∀ S ⊆ range n, S.Nonempty → χ S ∈ A) :
    ∀ (s o : ℕ) (V : C → ℕ → Finset ℕ) (ℓ : C → ℕ),
      (∀ c ∈ A, ∀ i < ℓ c, (V c i).Nonempty ∧ V c i ⊆ range o) →
      (∀ c ∈ A, ∀ i < ℓ c, ∀ j < ℓ c, i ≠ j → Disjoint (V c i) (V c j)) →
      (∀ c ∈ A, ∀ T ⊆ range (ℓ c), T.Nonempty → χ (T.biUnion (V c)) ≠ c) →
      ∑ c ∈ A, (L - ℓ c) + 1 ≤ s + A.card →
      o + s * bT M (r ^ (r * 2 ^ (L - 1))) ≤ n →
      ∃ col, Cfg χ col t n := by
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = r ^ (r * 2 ^ (L - 1)) := ⟨_, rfl⟩
  rw [← hκ]
  obtain ⟨b, hb⟩ : ∃ b, b = bT M κ := ⟨_, rfl⟩
  rw [← hb]
  have hbpos : 0 < b := by rw [hb]; exact bT_pos _ _
  have hVun : ∀ (o : ℕ) (V : C → ℕ → Finset ℕ) (ℓ : C → ℕ) (c : C),
      (∀ i < ℓ c, (V c i).Nonempty ∧ V c i ⊆ range o) → ∀ T ⊆ range (ℓ c),
      T.biUnion (V c) ⊆ range o ∧ (T.Nonempty → (T.biUnion (V c)).Nonempty) := by
    intro o V ℓ c h T hT
    constructor
    · intro x hx
      obtain ⟨i, hi, hx⟩ := mem_biUnion.mp hx
      exact (h i (mem_range.mp (hT hi))).2 hx
    · rintro ⟨i, hi⟩
      obtain ⟨x, hx⟩ := (h i (mem_range.mp (hT hi))).1
      exact ⟨x, mem_biUnion.mpr ⟨i, hi, hx⟩⟩
  have fin : ∀ (o : ℕ) (V : C → ℕ → Finset ℕ) (ℓ : C → ℕ),
      (∀ c ∈ A, ∀ i < ℓ c, (V c i).Nonempty ∧ V c i ⊆ range o) →
      (∀ c ∈ A, ∀ i < ℓ c, ∀ j < ℓ c, i ≠ j → Disjoint (V c i) (V c j)) →
      (∀ c ∈ A, ∀ T ⊆ range (ℓ c), T.Nonempty → χ (T.biUnion (V c)) ≠ c) →
      o ≤ n → (∃ c ∈ A, L ≤ ℓ c) → ∃ col, Cfg χ col t n := by
    intro o V ℓ hV1 hV2 hV3 hon ⟨c, hc, hLc⟩
    have hsub : ∀ S ⊆ range L, S ⊆ range (ℓ c) := fun S hS x hx =>
      mem_range.mpr (lt_of_lt_of_le (mem_range.mp (hS hx)) hLc)
    obtain ⟨col, hcol⟩ := hL C (fun U => χ (U.biUnion (V c))) (A.erase c)
      (by rw [card_erase_of_mem hc]; omega) (by
        intro S hS hSne
        have h := hVun o V ℓ c (hV1 c hc) S (hsub S hS)
        refine mem_erase.mpr ⟨hV3 c hc S (hsub S hS) hSne, hA _ ?_ (h.2 hSne)⟩
        exact fun x hx => mem_range.mpr (lt_of_lt_of_le (mem_range.mp (h.1 hx)) hon))
    exact ⟨col, Cfg_lift χ (V c) L n t col
      (fun i hi => ⟨(hV1 c hc i (by omega)).1, fun x hx => mem_range.mpr
        (lt_of_lt_of_le (mem_range.mp ((hV1 c hc i (by omega)).2 hx)) hon)⟩)
      (fun i hi j hj hij => hV2 c hc i (by omega) j (by omega) hij) hcol⟩
  intro s
  induction s with
  | zero =>
    intro o V ℓ hV1 hV2 hV3 hδ hn
    apply fin o V ℓ hV1 hV2 hV3 (by omega)
    by_contra hcon
    push Not at hcon
    have : A.card ≤ ∑ c ∈ A, (L - ℓ c) := by
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum (fun c hc => by have := hcon c hc; omega)
    omega
  | succ s ih =>
    intro o V ℓ hV1 hV2 hV3 hδ hn
    have hn' : o + b + s * b ≤ n := by rw [Nat.succ_mul] at hn; omega
    by_cases hfin : ∃ c ∈ A, L ≤ ℓ c
    · exact fin o V ℓ hV1 hV2 hV3 (by omega) hfin
    push Not at hfin
    have ha0 : χ {o} ∈ A := hA {o} (by
      intro x hx; rw [mem_singleton] at hx; rw [hx, mem_range]; omega) (singleton_nonempty o)
    obtain ⟨X, hXdef⟩ : ∃ X : Idx A L → Finset ℕ,
        ∀ z, X z = (z.2.1.filter (· < ℓ z.1.1)).biUnion (V z.1.1) := ⟨_, fun _ => rfl⟩
    have hX : ∀ z : Idx A L, X z ⊆ range o := by
      intro z x hx
      rw [hXdef] at hx
      obtain ⟨i, hi, hx⟩ := mem_biUnion.mp hx
      exact (hV1 z.1.1 z.1.2 i (mem_filter.mp hi).2).2 hx
    obtain ⟨ψ, hψ⟩ : ∃ ψ : Finset ℕ → (Idx A L → ↥A),
        ∀ U z, ψ U z = if h : χ (X z ∪ U) ∈ A then ⟨_, h⟩ else ⟨_, ha0⟩ := ⟨_, fun _ _ => rfl⟩
    obtain ⟨d, hd1, hd2, hd3⟩ := lemma21_shift M (Idx A L → ↥A) κ
      (by rw [hκ]; exact card_vec A L r hAr) o ψ
    rw [← hb] at hd1
    have hdn : ∀ i ≤ M, d i ⊆ range n := fun i hi x hx =>
      mem_range.mpr (by have := (hd1 i hi).2 x hx; omega)
    have hd0ne := (hd1 0 (Nat.zero_le _)).1
    have hF : ∀ (z : Idx A L) (T : Finset ℕ), T ⊆ Icc 1 M →
        χ (X z ∪ (d 0 ∪ T.biUnion d)) = χ (X z ∪ d 0) := by
      intro z T hT
      have h := congrFun (hd3 T hT) z
      rw [hψ, hψ] at h
      have hXn : X z ⊆ range n := fun x hx =>
        mem_range.mpr (by have := mem_range.mp (hX z hx); omega)
      have m1 : χ (X z ∪ (d 0 ∪ T.biUnion d)) ∈ A :=
        hA _ (union_subset hXn (union_subset (hdn 0 (Nat.zero_le _)) (by
          intro x hx
          obtain ⟨i, hi, hx⟩ := mem_biUnion.mp hx
          exact hdn i (mem_Icc.mp (hT hi)).2 hx)))
        ((hd0ne.mono subset_union_left).mono subset_union_right)
      have m2 : χ (X z ∪ d 0) ∈ A :=
        hA _ (union_subset hXn (hdn 0 (Nat.zero_le _))) (hd0ne.mono subset_union_right)
      rw [dite_eq_left m1, dite_eq_left m2] at h
      exact Subtype.ext_iff.mp h
    by_cases hcase : ∃ c ∈ A, χ (d 0) ≠ c ∧
        ∀ T ⊆ range (ℓ c), T.Nonempty → χ (T.biUnion (V c) ∪ d 0) ≠ c
    · -- Case 1: append `d 0` to the list of colour `c`
      obtain ⟨c, hc, hc0, hcT⟩ := hcase
      have hℓ := hfin c hc
      obtain ⟨V', hV'⟩ : ∃ V' : C → ℕ → Finset ℕ,
          ∀ c' i, V' c' i = if c' = c ∧ i = ℓ c then d 0 else V c' i := ⟨_, fun _ _ => rfl⟩
      obtain ⟨ℓ', hℓ'⟩ : ∃ ℓ' : C → ℕ, ∀ c', ℓ' c' = if c' = c then ℓ c + 1 else ℓ c' :=
        ⟨_, fun _ => rfl⟩
      have hlt : ∀ c' i, i < ℓ' c' → ¬(c' = c ∧ i = ℓ c) → i < ℓ c' := by
        intro c' i hi h1
        rw [hℓ'] at hi
        by_cases h2 : c' = c
        · rw [ite_eq_left h2] at hi
          have : i ≠ ℓ c := fun h => h1 ⟨h2, h⟩
          rw [h2]; omega
        · rw [ite_eq_right h2] at hi; exact hi
      have hdV : ∀ c' ∈ A, ∀ j < ℓ c', Disjoint (d 0) (V c' j) := by
        intro c' hc' j hj
        rw [Finset.disjoint_left]
        intro x hx hx'
        have := (hd1 0 (Nat.zero_le _)).2 x hx
        have := mem_range.mp ((hV1 c' hc' j hj).2 hx')
        omega
      refine ih (o + b) V' ℓ' ?_ ?_ ?_ ?_ hn'
      · intro c' hc' i hi
        rw [hV']
        by_cases h1 : c' = c ∧ i = ℓ c
        · rw [ite_eq_left h1]
          exact ⟨hd0ne, fun x hx => mem_range.mpr ((hd1 0 (Nat.zero_le _)).2 x hx).2⟩
        · rw [ite_eq_right h1]
          have hi' := hlt c' i hi h1
          exact ⟨(hV1 c' hc' i hi').1, fun x hx => mem_range.mpr (by
            have := mem_range.mp ((hV1 c' hc' i hi').2 hx); omega)⟩
      · intro c' hc' i hi j hj hij
        rw [hV', hV']
        by_cases h1 : c' = c ∧ i = ℓ c <;> by_cases h2 : c' = c ∧ j = ℓ c
        · omega
        · rw [ite_eq_left h1, ite_eq_right h2]
          exact hdV c' hc' j (hlt c' j hj h2)
        · rw [ite_eq_right h1, ite_eq_left h2]
          exact (hdV c' hc' i (hlt c' i hi h1)).symm
        · rw [ite_eq_right h1, ite_eq_right h2]
          exact hV2 c' hc' i (hlt c' i hi h1) j (hlt c' j hj h2) hij
      · intro c' hc' T hT hTne
        rw [hℓ'] at hT
        by_cases h2 : c' = c
        · rw [ite_eq_left h2] at hT
          rw [h2]
          by_cases hl : ℓ c ∈ T
          · have hT0 : T.erase (ℓ c) ⊆ range (ℓ c) := by
              intro i hi
              rw [mem_erase] at hi
              have := mem_range.mp (hT hi.2)
              rw [mem_range]; omega
            have e : T.biUnion (V' c) = (T.erase (ℓ c)).biUnion (V c) ∪ d 0 := by
              conv_lhs => rw [← insert_erase hl]
              rw [biUnion_insert, hV', ite_eq_left ⟨rfl, rfl⟩, union_comm]
              congr 1
              apply Finset.biUnion_congr rfl
              intro i hi
              rw [hV', ite_eq_right (fun h => (mem_erase.mp hi).1 h.2)]
            rw [e]
            by_cases he : (T.erase (ℓ c)).Nonempty
            · exact hcT _ hT0 he
            · rw [not_nonempty_iff_eq_empty.mp he, biUnion_empty, empty_union]
              exact hc0
          · have hT0 : T ⊆ range (ℓ c) := by
              intro i hi
              have := mem_range.mp (hT hi)
              have : i ≠ ℓ c := fun h => hl (h ▸ hi)
              rw [mem_range]; omega
            have e : T.biUnion (V' c) = T.biUnion (V c) := by
              apply Finset.biUnion_congr rfl
              intro i hi
              rw [hV', ite_eq_right (by rintro ⟨-, h⟩; exact hl (h ▸ hi))]
            rw [e]
            exact hV3 c hc T hT0 hTne
        · rw [ite_eq_right h2] at hT
          have e : T.biUnion (V' c') = T.biUnion (V c') := by
            apply Finset.biUnion_congr rfl
            intro i hi
            rw [hV', ite_eq_right (fun h => h2 h.1)]
          rw [e]
          exact hV3 c' hc' T hT hTne
      · have e1 := Finset.add_sum_erase A (fun c' => L - ℓ c') hc
        have e2 := Finset.add_sum_erase A (fun c' => L - ℓ' c') hc
        have e3 : ∑ x ∈ A.erase c, (L - ℓ' x) = ∑ x ∈ A.erase c, (L - ℓ x) :=
          Finset.sum_congr rfl (fun x hx => by rw [hℓ', ite_eq_right (mem_erase.mp hx).1])
        have e4 : ℓ' c = ℓ c + 1 := by rw [hℓ', ite_eq_left rfl]
        beta_reduce at e1 e2
        omega
    · -- Case 2: every colour is the colour of some `X_c ∪ d 0`
      push Not at hcase
      have hXc : ∀ c ∈ A, ∃ Y : Finset ℕ, Y ⊆ range o ∧ χ (Y ∪ d 0) = c ∧
          ∀ T ⊆ Icc 1 M, χ (Y ∪ (d 0 ∪ T.biUnion d)) = χ (Y ∪ d 0) := by
        intro c hc
        by_cases h0 : χ (d 0) = c
        · have hem : (∅ : Finset ℕ) ∈ (range (L - 1)).powerset := by simp
          have : X (⟨c, hc⟩, ⟨∅, hem⟩) = ∅ := by rw [hXdef]; simp
          refine ⟨X (⟨c, hc⟩, ⟨∅, hem⟩), hX _, ?_, hF _⟩
          rw [this, empty_union]; exact h0
        · obtain ⟨T, hT, hTne, hTc⟩ := hcase c hc h0
          have hTm : T ∈ (range (L - 1)).powerset := mem_powerset.mpr (fun i hi =>
            mem_range.mpr (by have := mem_range.mp (hT hi); have := hfin c hc; omega))
          have : X (⟨c, hc⟩, ⟨T, hTm⟩) = T.biUnion (V c) := by
            rw [hXdef]
            show (T.filter (· < ℓ c)).biUnion (V c) = T.biUnion (V c)
            rw [filter_true_of_mem (fun i hi => mem_range.mp (hT hi))]
          refine ⟨_, hX _, ?_, hF (⟨c, hc⟩, ⟨T, hTm⟩)⟩
          rw [this]; exact hTc
      obtain ⟨Dm, hDm⟩ : ∃ Dm : ℕ → Finset ℕ, ∀ i, Dm i = d (i + 1) := ⟨_, fun _ => rfl⟩
      have hDm1 : ∀ i < M, (Dm i).Nonempty ∧ Dm i ⊆ range n := fun i hi => by
        rw [hDm]; exact ⟨(hd1 (i + 1) (by omega)).1, hdn (i + 1) (by omega)⟩
      have hDm2 : ∀ i < M, ∀ j < M, i ≠ j → Disjoint (Dm i) (Dm j) := fun i hi j hj hij => by
        rw [hDm, hDm]; exact hd2 (i + 1) (by omega) (j + 1) (by omega) (by omega)
      have hDmsub : ∀ S ⊆ range M, S.biUnion Dm ⊆ range n := by
        intro S hS x hx
        obtain ⟨i, hi, hx⟩ := mem_biUnion.mp hx
        exact (hDm1 i (mem_range.mp (hS hi))).2 hx
      have hDmne : ∀ S ⊆ range M, S.Nonempty → (S.biUnion Dm).Nonempty := by
        intro S hS ⟨i, hi⟩
        obtain ⟨x, hx⟩ := (hDm1 i (mem_range.mp (hS hi))).1
        exact ⟨x, mem_biUnion.mpr ⟨i, hi, hx⟩⟩
      obtain ⟨col, E, hE1, hE2, hE3⟩ := hM C (fun U => χ (U.biUnion Dm)) A hAr
        (fun S hS hSne => hA _ (hDmsub S hS) (hDmne S hS hSne))
      have hcolA : col ∈ A := by
        have e := hE3 {0} (by
          intro x hx; rw [mem_singleton] at hx; rw [hx, mem_range]; omega) (singleton_nonempty 0)
        simp only [singleton_biUnion] at e
        rw [← e]
        exact hA _ (hDmsub _ (hE1 0 (by omega)).2) (hDmne _ (hE1 0 (by omega)).2 (hE1 0 (by omega)).1)
      obtain ⟨Y, hYo, hYc, hYF⟩ := hXc col hcolA
      have hEsub : ∀ T0 ⊆ range (t - 1), T0.biUnion E ⊆ range M := by
        intro T0 hT0 x hx
        obtain ⟨i, hi, hx⟩ := mem_biUnion.mp hx
        exact (hE1 i (mem_range.mp (hT0 hi))).2 hx
      have hYD : ∀ W ⊆ range M, Disjoint (W.biUnion Dm) (Y ∪ d 0) := by
        intro W hW
        rw [Finset.disjoint_left]
        intro x hx hx'
        obtain ⟨i, hi, hx⟩ := mem_biUnion.mp hx
        have hiM := mem_range.mp (hW hi)
        rw [hDm] at hx
        rcases mem_union.mp hx' with h | h
        · have := mem_range.mp (hYo h)
          have := (hd1 (i + 1) (by omega)).2 x hx
          omega
        · exact Finset.disjoint_left.mp (hd2 (i + 1) (by omega) 0 (Nat.zero_le _) (by omega)) hx h
      obtain ⟨F, hFdef⟩ : ∃ F : ℕ → Finset ℕ,
          ∀ i, F i = if i < t - 1 then (E i).biUnion Dm else Y ∪ d 0 := ⟨_, fun _ => rfl⟩
      refine ⟨col, F, ?_, ?_, ?_⟩
      · intro i _
        rw [hFdef]
        by_cases hi : i < t - 1
        · rw [ite_eq_left hi]
          exact ⟨hDmne _ (hE1 i hi).2 (hE1 i hi).1, hDmsub _ (hE1 i hi).2⟩
        · rw [ite_eq_right hi]
          exact ⟨hd0ne.mono subset_union_right, union_subset (fun x hx => mem_range.mpr (by
            have := mem_range.mp (hYo hx); omega)) (hdn 0 (Nat.zero_le _))⟩
      · intro i hi j hj hij
        rw [hFdef, hFdef]
        by_cases h1 : i < t - 1 <;> by_cases h2 : j < t - 1
        · rw [ite_eq_left h1, ite_eq_left h2, Finset.disjoint_left]
          intro x hx hx'
          obtain ⟨e, he, hx⟩ := mem_biUnion.mp hx
          obtain ⟨e', he', hx'⟩ := mem_biUnion.mp hx'
          by_cases hee : e = e'
          · subst hee
            exact Finset.disjoint_left.mp (hE2 i h1 j h2 hij) he he'
          · exact Finset.disjoint_left.mp (hDm2 e (mem_range.mp ((hE1 i h1).2 he)) e'
              (mem_range.mp ((hE1 j h2).2 he')) hee) hx hx'
        · rw [ite_eq_left h1, ite_eq_right h2]
          exact hYD _ (hE1 i h1).2
        · rw [ite_eq_right h1, ite_eq_left h2]
          exact (hYD _ (hE1 j h2).2).symm
        · omega
      · intro T hT hTne
        have hcongr : ∀ T0 : Finset ℕ, T0 ⊆ range (t - 1) →
            T0.biUnion F = (T0.biUnion E).biUnion Dm := by
          intro T0 hT0
          rw [Finset.biUnion_biUnion]
          apply Finset.biUnion_congr rfl
          intro i hi
          rw [hFdef, ite_eq_left (mem_range.mp (hT0 hi))]
        by_cases hl : t - 1 ∈ T
        · have hT0 : T.erase (t - 1) ⊆ range (t - 1) := by
            intro i hi
            rw [Finset.mem_erase] at hi
            have := mem_range.mp (hT hi.2)
            rw [mem_range]; omega
          rw [← Finset.insert_erase hl, Finset.biUnion_insert, hcongr _ hT0, hFdef,
            ite_eq_right (lt_irrefl _)]
          have hW := hEsub _ hT0
          have e : ((T.erase (t - 1)).biUnion E).biUnion Dm
              = (((T.erase (t - 1)).biUnion E).image (· + 1)).biUnion d := by
            rw [Finset.image_biUnion]
            apply Finset.biUnion_congr rfl
            intro i _
            rw [hDm]
          have hIcc : ((T.erase (t - 1)).biUnion E).image (· + 1) ⊆ Icc 1 M := by
            intro x hx
            obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
            have := mem_range.mp (hW hy)
            rw [mem_Icc]; omega
          rw [e, union_assoc, hYF _ hIcc]
          exact hYc
        · have hT0 : T ⊆ range (t - 1) := by
            intro i hi
            have := mem_range.mp (hT hi)
            have : i ≠ t - 1 := fun h => hl (h ▸ hi)
            rw [mem_range]; omega
          rw [hcongr _ hT0]
          exact hE3 T hT0 hTne

/-- **The step.** `U(t, r) ≤ (r (L - 1) + 1) · b(M + 1, r^(r 2^(L-1)))` with `L = U(t, r-1)`,
`M = U(t-1, r)`. -/
theorem DU_step (t r L M : ℕ) (ht : 2 ≤ t) (hL : DU t (r - 1) L) (hM : DU (t - 1) r M) :
    DU t r ((r * (L - 1) + 1) * bT M (r ^ (r * 2 ^ (L - 1)))) := by
  intro C χ A hAr hA
  refine step_aux χ A t r L M _ ht hAr hL hM hA (r * (L - 1) + 1) 0 (fun _ _ => ∅) (fun _ => 0)
    (by intro c _ i hi; omega) (by intro c _ i hi; omega) ?_ ?_ (by simp)
  · intro c _ T hT hTne
    obtain ⟨x, hx⟩ := hTne
    have := hT hx
    simp at this
  · simp only [Nat.sub_zero, sum_const, smul_eq_mul]
    have h1 : A.card * (L - 1) ≤ r * (L - 1) := Nat.mul_le_mul_right _ hAr
    have h2 : A.card * L ≤ A.card * (L - 1) + A.card := by
      rcases L with _ | L'
      · simp
      · rw [Nat.add_sub_cancel, Nat.mul_succ]
    omega

end DisjointUnions
