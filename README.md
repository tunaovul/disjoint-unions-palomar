# Two tower bounds for the disjoint unions theorem in Lean 4: Palomar entry

A [Palomar](https://palomar-registry.org/) submission of complete Lean 4 / Mathlib proofs of two
upper bounds for the disjoint unions theorem, of their comparison with the bound of A. D. Taylor
(1981), and of a corollary for subspaces of $\mathbb F_2^n$.

The disjoint unions theorem of Graham and Rothschild (1971) says that for all $t$ and $r$ there is
an $n$ such that for every colouring of the subsets of $\lbrace 1, \dots, n \rbrace$ with $r$
colours there are $t$ pairwise disjoint nonempty sets all of whose nonempty unions have the same
colour. Let $U(t,r)$ be the least such $n$, and write $T_h(x)$ for a tower of $h$ twos with $x$ on
top, so $T_0(x) = x$ and $T_{h+1}(x) = 2^{T_h(x)}$. This entry proves

$$U(t,r) \le T_{2(t-2)}(6r \cdot r!) \quad (t, r \ge 2) \qquad\text{and}\qquad U(t,r) \le T_{2(t+r-2)}(12) \quad (t, r \ge 1),$$

and that both are smaller than Taylor's bound, the stack $r^{3^{r^{3^{\cdots}}}}$ with $2r(t-1)$
entries. The first bound, the star bound, has a height that does not depend on the number of
colours. We found no earlier statement of either bound (search of 18 December 2026), but bounds of this
kind may be known to experts, as was the case for Folkman numbers. **No human expert has checked
the proofs in words.** The proofs in words, five AI referee reports and the literature search are in
[tunaovul/disjoint-unions-bounds](https://github.com/tunaovul/disjoint-unions-bounds). This entry
is the Lean verification.

Submissions go through the form at https://submit.palomar-registry.org/.

## The statements

`Challenge.lean` imports Mathlib only:

```lean
namespace DisjointUnionsBounds

theorem star_bound (t r n : ℕ) (ht : 2 ≤ t) (hr : 2 ≤ r)
    (hn : (fun y => 2 ^ y)^[2 * (t - 2)] (6 * r * r.factorial) ≤ n)
    (χ : Finset (Fin n) → Fin r) :
    ∃ D : Fin t → Finset (Fin n), (∀ i, (D i).Nonempty) ∧
      (∀ i j, i ≠ j → Disjoint (D i) (D j)) ∧
      ∃ c, ∀ T : Finset (Fin t), T.Nonempty → χ (T.biUnion D) = c

theorem star_bound_lt_taylor (t r : ℕ) (ht : 2 ≤ t) (hr : 2 ≤ r) :
    (fun y => 2 ^ y)^[2 * (t - 2)] (6 * r * r.factorial) <
      (fun y => r ^ 3 ^ y)^[r * (t - 1)] 1

theorem short_bound (t r n : ℕ) (ht : 1 ≤ t) (hr : 1 ≤ r)
    (hn : (fun y => 2 ^ y)^[2 * (t + r - 2)] 12 ≤ n) (χ : Finset (Fin n) → Fin r) :
    ∃ D : Fin t → Finset (Fin n), (∀ i, (D i).Nonempty) ∧
      (∀ i j, i ≠ j → Disjoint (D i) (D j)) ∧
      ∃ c, ∀ T : Finset (Fin t), T.Nonempty → χ (T.biUnion D) = c

theorem short_bound_lt_taylor (t r : ℕ) (ht : 3 ≤ t) (hr : 2 ≤ r) :
    (fun y => 2 ^ y)^[2 * (t + r - 2)] 12 < (fun y => r ^ 3 ^ y)^[r * (t - 1)] 1

theorem subspace_bound (t k n : ℕ) (ht : 2 ≤ t) (hk : 2 ≤ k)
    (hn : (fun y => 2 ^ y)^[2 * (t - 2)] (6 * k * k.factorial) ≤ n)
    (χ : (Fin n → ZMod 2) → Fin k) :
    ∃ W : Submodule (ZMod 2) (Fin n → ZMod 2), Module.finrank (ZMod 2) W = t ∧
      ∃ c, ∀ w ∈ W, w ≠ 0 → χ w = c

end DisjointUnionsBounds
```

- These are the five statements of `Check.lean` in
  [disjoint-unions-bounds](https://github.com/tunaovul/disjoint-unions-bounds/blob/bf21491d6bc7a2c78466c2a961dd913b84d10d8c/Check.lean)
  at commit `bf21491`, word for word, under new names. They use no definitions of their own.
- `(fun y => 2 ^ y)^[h] x` is $T_h(x)$, with Mathlib's `Nat.iterate`. Taylor's bound
  (Theorem 3.1 of his paper) is `(fun y => r ^ 3 ^ y)^[r * (t - 1)] 1`, where `r ^ 3 ^ y` is
  `r ^ (3 ^ y)`. For example $t = r = 2$ gives $2^{3^{2^3}}$.
- The bounds hold for every $n$ at least the tower, which is the claim $U(t,r) \le$ tower. $U$
  itself is not defined. The ground set is `Fin n`. A colouring also gives a colour to the empty
  set, which plays no role, because the unions in the conclusion are unions of nonempty sets.
  `T.biUnion D` is the union of the sets `D i` with `i ∈ T`.
- In `subspace_bound`, $\mathbb F_2^n$ is `Fin n → ZMod 2`, and the colour of the zero vector
  plays no role. The reduction from the disjoint unions theorem is well known: disjoint nonempty
  sets have linearly independent indicator vectors.
- `t - 2`, `t + r - 2` and `t - 1` are natural subtraction, harmless under the hypotheses.
  `short_bound_lt_taylor` assumes $t \ge 3$. For $t = r = 2$ the short bound is larger than
  Taylor's.

## The bounds

To compare towers we count the entries of the stack, the top entry included: $T_h(x)$ has $h + 1$
entries.

| Bound | Valid for | Entries | $t=3$, $r=2$ | $t=r=3$ | $t=r=5$ |
|---|---|---|---|---|---|
| Taylor 1981, Theorem 3.1 | $t,r \ge 2$ | $2r(t-1)$ | 8 | 12 | 40 |
| Short bound, $T_{2(t+r-2)}(12)$ | $t,r \ge 1$ | $2(t+r)-3$ | 7 | 9 | 17 |
| Star bound, $T_{2(t-2)}(6r \cdot r!)$ | $t,r \ge 2$ | $2t-3$ | 3 | 3 | 7 |

The source repository also has a better form of the short bound, $T_{2(t+r-4)}(15)$ for
$t \ge 3$, $r \ge 2$, and a version of the star bound with a different size for each colour. Both
are by hand only and are not part of this entry.

For $\mathbb F_2^n$, the corollary is smaller than the bounds stated by Frederickson and Yepremyan
(2025) and by Bishnoi and Kucheriya (2026) for every fixed $t \ge 4$ and many colours. It is not
necessarily the best that known methods give: Conlon, Fox, Pham and Yepremyan (2024) remark, without
a proof, that an adaptation of Sanders' method gives, for two colours, a tower whose height is
bounded independently of $t$. These comparisons are by hand, not in Lean. See the source README.

## Layout

- `Challenge.lean`: the five theorems above, with `sorry`.
- `Solution.lean`: the same theorems, each proved by a theorem of the development.
- `DisjointUnions/Defs.lean`, `Taylor.lean`, `Step.lean`, `Tower.lean`, `Main.lean`: the short
  bound (`DisjointUnions.disjoint_unions`). `Taylor.lean` is Taylor's Lemma 2.1.
- `DisjointUnions/Compare.lean`: the short bound against Taylor's (`DisjointUnions.new_lt_taylor`).
- `DisjointUnions/Stars/` (15 files): the star bound. `Main.lean` has the two main theorems, and
  `Corollaries.lean` has `DUStar.disjoint_unions_stars`, `DUStar.star_lt_taylor` and
  `DUStar.subspace`.
- `comparator.json`, `formalization.yaml`: Palomar metadata.

The development is about 3,200 lines.

## The proofs

The proofs in words are
[PROOF_SHORT.md](https://github.com/tunaovul/disjoint-unions-bounds/blob/main/PROOF_SHORT.md) and
[PROOF_STARS.md](https://github.com/tunaovul/disjoint-unions-bounds/blob/main/PROOF_STARS.md). In
brief:

- **Short bound.** Taylor's Lemma 2.1 is used in separate blocks rather than nested. Cut the ground
  set into blocks and keep, for each colour $c$, a system of disjoint sets none of whose unions has
  colour $c$. In each fresh block either one of these systems grows, or the block gives a set that
  extends a monochromatic system of size $t - 1$. This gives
  $U(t,r) \le (r(L-1)+1) \cdot b(M+1, r^{r 2^{L-1}})$ with $L = U(t, r-1)$, $M = U(t-1, r)$ and
  Taylor's $b$, a recursion in which $t$ and $r$ add instead of multiplying.
- **Star bound.** Densities at $r + 1$ scales. A two-scale lemma (change of density, a noise
  inequality and a box lemma for product measures) gives a system $D$ of disjoint sets over which
  every colour that is dense at a larger scale has a star: a set $x$, disjoint from the members of
  $D$, such that $x$ and all $x \cup s$, $s$ a union of members of $D$, have that colour. A pigeonhole over the scales gives
  $U(t,r) \le 2^{2^{2r \cdot U(t-1,r)}}$. The argument is an analogue for set unions of density
  methods known for sums of integers and for $\mathbb F_2^n$ (work of Sanders, of Chapman and Prendiville, and of
  Bishnoi and Kucheriya), not a new method.

This repository is a port of
[disjoint-unions-bounds](https://github.com/tunaovul/disjoint-unions-bounds) (Lean v4.33.1,
Mathlib v4.33.1) to Lean v4.35.0, Mathlib `v4.35.0` and the module system. The changes are:

- Module headers: every file starts with `module`, uses `public import`, and opens
  `@[expose] public section`.
- Two Mathlib renames: `Finset.prod_le_one` and `Finset.prod_le_prod` with nonnegativity
  hypotheses are now `Finset.prod_le_one₀` and `Finset.prod_le_prod₀` (four places).
- The deprecated `if_pos`, `if_neg`, `dif_pos`, `if_true` and `if_false` are replaced by
  `ite_eq_left`, `ite_eq_right`, `dite_eq_left`, `ite_true` and `ite_false`, which have the same
  statements.

The text of the proof is otherwise unchanged.

## Checking

```text
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh     # Linux with bubblewrap, as in Palomar's CI
```

`lake comparator` accepts the solution with Lean's kernel and the bundled nanoda and con-ron
kernels, and the five theorems use exactly `propext`, `Classical.choice` and `Quot.sound`.

## Provenance and AI use

The proofs in words, the referee reports, the formal statements and the Lean proofs were produced
by Claude (Anthropic) models. The human maintainer chose the direction and decided on publication.
The referees belong to the same family of models as the authors, so a reading by a human expert
would be very welcome. See `formalization.yaml` for details.

## References

- R. L. Graham, B. L. Rothschild, *Ramsey's theorem for n-parameter sets*, Trans. Amer. Math. Soc.
  159 (1971) 257–292.
- A. D. Taylor, *Bounds for the disjoint unions theorem*, J. Combin. Theory Ser. A 30 (1981)
  339–344.
- P. Frankl, R. L. Graham, V. Rödl, *Iterated combinatorial density theorems*, J. Combin. Theory
  Ser. A 54 (1990) 95–111.
- T. Sanders, *Bootstrapping partition regularity of linear systems*, Proc. Edinb. Math. Soc. 63
  (2020) 630–653. [arXiv:1904.07581](https://arxiv.org/abs/1904.07581).
- J. Chapman, S. Prendiville, *On the Ramsey number of the Brauer configuration*, Bull. Lond. Math.
  Soc. 52 (2020) 316–334. [arXiv:1904.07567](https://arxiv.org/abs/1904.07567).
- D. Conlon, J. Fox, H. T. Pham, L. Yepremyan, *On the clique number of random Cayley graphs and
  related topics*, 2024. [arXiv:2412.21194](https://arxiv.org/abs/2412.21194).
- B. Frederickson, L. Yepremyan, *Vector space Ramsey numbers and weakly Sidorenko affine
  configurations*, Q. J. Math. 76 (2025) 77–94. [arXiv:2308.13489](https://arxiv.org/abs/2308.13489).
- A. Bishnoi, G. Kucheriya, *Multicolor vector space Ramsey numbers over the binary field*, 2026.
  [arXiv:2607.17263](https://arxiv.org/abs/2607.17263).

## Licence

Apache-2.0 (`LICENSE`).
