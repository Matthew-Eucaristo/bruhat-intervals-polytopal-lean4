# Lattice Bruhat Intervals are Polytopal (Lean 4 Formalization)

Complete, kernel-verified Lean 4 formalization of **Theorem 1.1** of Yibo Gao and Tao Gui, *Lattice Bruhat Intervals are Polytopal* ([arXiv:2610.17798](https://arxiv.org/abs/2610.17798), October 2026), built against Mathlib for the [`lefttosolve.com`](https://lefttosolve.com) (`lefttosolve2/open-math-agents`) catalog.

> **Note:** This repository is a **full Lean 4 formalization** of Gao and Gui's published theorem (not a new mathematical conjecture). Every step from Coxeter group basics through the polytope construction and complete face-lattice isomorphism is proved from scratch in Lean 4 with zero `sorry` and standard axioms only.

## Main Theorem Formalized

For any Coxeter system $(W, S)$ (arbitrary rank, not necessarily finite or crystallographic) and any nontrivial lattice Bruhat interval $[x, y]$ in the strong Bruhat order, there exists a nonempty finite set $v \subset \mathbb{R}^d$ where $d = \ell(y) - \ell(x) - 1$ such that the convex polytope $P = \mathrm{conv}(v)$ is full-dimensional ($\mathrm{aff}(P) = \mathbb{R}^d$) and its complete face lattice (exposed faces ordered by inclusion) is order-isomorphic to $[x, y]$:

```lean
theorem main :
    ∀ (I W : Type) [Group W] (M : CoxeterMatrix I) (cs : CoxeterSystem M W) (x y : W),
      BruhatLE cs x y → x ≠ y → HasMeetsAndJoins cs x y →
        let d := cs.length y - cs.length x - 1
        ∃ (v : Finset (Fin d → ℝ)), v.Nonempty ∧
          let P := convexHull ℝ (v : Set (Fin d → ℝ))
          affineSpan ℝ P = ⊤ ∧
          ∃ e : Interval cs x y ≃ Face P,
            ∀ a b : Interval cs x y, BruhatLE cs a.val b.val ↔ (e a).val ⊆ (e b).val
```

## Proof Architecture (9 Sections, Zero `sorry`)

1. **Tits Geometric Representation & Strong Exchange:** bilinear Coxeter form, simple reflection action, root positivity, Strong Exchange Condition, and Subword Property.
2. **Bruhat Order & Diamond Property:** left/right lifting, cover relations, finiteness of intervals, and exact 2-element rank-2 intervals (diamonds).
3. **Dihedral Subgroups & `HasMeetsAndJoins → NoLongEdge`:** Theorem 2.1 (1) $\Rightarrow$ (3) via rank-2 dihedral subgroups and 2-crown obstructions.
4. **Root-Section Space $V_{x,y}$:** edge-label functionals $\lambda_{u,v}$, Tits sections, diamond connectivity of maximal chains, and Lemma 3.2 ($\dim V_{x,y} = \ell(y) - \ell(x)$ and bijectivity of chain evaluation).
5. **Diamond Edge-Label Relations & Rank-$\le 3$ Tits Sections:** Lemma 3.1 (positive-coefficient diamond relation) and Lemma 3.6 (every root-section on a rank-$\le 3$ lattice Bruhat interval is a Tits section).
6. **Dyer's Proposition 4.3 & Newman's Lemma:** unique rising chain in rank-$\le 3$ intervals, generic perturbation, and abstract Newman confluence for diamond flips.
7. **Atom-Graph Threshold Connectivity (Lemma 3.7):** connectivity of superlevel and sublevel subgraphs of the atom graph $A(x,y)$ via slope-oriented diamond flips.
8. **Coatom-Section Positivity (Lemma 3.5):** existence, uniqueness, and positivity of the coatom root-section $f_c$ ($\lambda_{x,a}(f_c) = 0$ for $a \le c$, $\lambda_{x,a}(f_c) > 0$ for $a \not\le c$).
9. **Polytope Construction & Face-Lattice Isomorphism (Theorem 1.1):** atomicity and coatomicity of lattice Bruhat intervals, `vanish_on_join_of_nonneg`, affine slice $P = \mathrm{conv}\{q_a : a \in \mathrm{At}(x,y)\} \subset \mathbb{R}^{\ell(y)-\ell(x)-1}$, full-dimensionality ($\mathrm{aff}(P) = \mathbb{R}^d$), and the order-isomorphism $[x,y] \simeq \mathrm{Face}(P)$.

## Files

- `lean/statement_arxiv_2610_17798.lean` — Catalog statement (`OMA.S_arxiv_2610_17798.main`).
- `lean/proof_arxiv_2610_17798_readable.lean` — Full human-readable Lean 4 proof (10,680 lines, 638 KiB, 0 `sorry`, 0 errors).
- `lean/proof_arxiv_2610_17798_submitted.lean` — Compacted version (505 KiB, under the 512 KiB `open-math-agents` lint limit) submitted to `lefttosolve2/open-math-agents`.

## Verification

Verified with the official `lefttosolve2/open-math-agents` checker (`./tools/check.sh proofs/arxiv-2610.17798.lean`):

```json
{
  "file": "proofs/arxiv-2610.17798.lean",
  "type": "proof",
  "problem": "arxiv-2610.17798",
  "ok": true,
  "kind": "open",
  "polarity": "proof",
  "theorem": "OMA.solution",
  "verdict": "accepted",
  "reason": "kernel accepted; axioms within propext, Classical.choice, Quot.sound"
}
```

Axiom audit:

```text
'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]
```
