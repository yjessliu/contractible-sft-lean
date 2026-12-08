# Every contractible SFT is strongly contractible: a Lean proof

This repository contains a complete Lean 4 + Mathlib proof that, on every group, every contractible
subshift of finite type (SFT) is strongly contractible. This answers a question of Poirier and Salo
in the negative.

## The question

L. Poirier and V. Salo, *Contractible subshifts*, arXiv:2401.16774, Question 7.8 in v3 (Question 7.7 in v1), section "Strong contractibility":

> Is there a contractible SFT that is not strongly contractible?

In arXiv v1 "strongly contractible" is called "equiconnected", with the same definition. The question is also
listed on V. Salo's open-problems page (Q32530541), for finitely generated groups. Poirier and Salo show the
answer is no on abelian groups and for SFTs with a fixed point.

**Theorem.** No. Let G be any group, A a finite alphabet and X ⊆ A^G a subshift of finite type. If X is
contractible, then X is strongly contractible.

The paper mostly works with finitely generated groups, and the open-problems entry asks about
finitely generated groups. The theorem here holds for every group, so it covers that case.

## The statement

Everything the theorem depends on is in [`ContractibleSFT/Statement.lean`](ContractibleSFT/Statement.lean). It
imports only Mathlib. The definitions below are copied from that file; some docstrings are shortened.

```lean
/-- The shift action of `G` on configurations: `(a • x)_b = x_{a⁻¹ b}`. -/
def shift {G : Type u} [Group G] {B : Type v} (a : G) (x : G → B) : G → B :=
  fun b => x (a⁻¹ * b)

def zeroT {G : Type u} : G → Bool := fun _ => false
def oneT {G : Type u} : G → Bool := fun _ => true

/-- `X` is an SFT: a finite `D ⊆ G` and forbidden patterns `P` on `D`;
`x ∈ X` iff no pattern of `P` appears in `x` at any position `g` (read on `gD`). -/
def IsSFT {G : Type u} [Group G] {A : Type v} (X : Set (G → A)) : Prop :=
  ∃ (D : Finset G) (P : Set (D → A)),
    ∀ x : G → A, x ∈ X ↔ ∀ g : G, (fun d : D => x (g * d)) ∉ P

/-- `h` is a block map `I × X × X → X`: values in `X`, continuous on `I × X × X`,
commuting with the diagonal shift action. -/
def IsHomotopyBlockMap {G : Type u} [Group G] {A : Type v} [TopologicalSpace A]
    (X : Set (G → A)) (h : (G → Bool) → (G → A) → (G → A) → (G → A)) : Prop :=
  (∀ t x y, x ∈ X → y ∈ X → h t x y ∈ X) ∧
  ContinuousOn (fun p : (G → Bool) × (G → A) × (G → A) => h p.1 p.2.1 p.2.2)
    (Set.univ ×ˢ X ×ˢ X) ∧
  (∀ (a : G) t x y, x ∈ X → y ∈ X → h (shift a t) (shift a x) (shift a y) = shift a (h t x y))

def IsContractionHomotopy {G : Type u} [Group G] {A : Type v} [TopologicalSpace A]
    (X : Set (G → A)) (h : (G → Bool) → (G → A) → (G → A) → (G → A)) : Prop :=
  IsHomotopyBlockMap X h ∧ ∀ x ∈ X, ∀ y ∈ X, h zeroT x y = x ∧ h oneT x y = y

def IsContractible {G : Type u} [Group G] {A : Type v} [TopologicalSpace A]
    (X : Set (G → A)) : Prop :=
  ∃ h, IsContractionHomotopy X h

def IsStronglyContractible {G : Type u} [Group G] {A : Type v} [TopologicalSpace A]
    (X : Set (G → A)) : Prop :=
  ∃ h, IsContractionHomotopy X h ∧ ∀ t, ∀ x ∈ X, h t x x = x

def MainClaim : Prop :=
  ∀ (G : Type u) [Group G] (A : Type v) [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    (X : Set (G → A)), IsSFT X → IsContractible X → IsStronglyContractible X
```

The proof is `theorem ContractibleSFT.mainClaim : MainClaim` at the end of
[`ContractibleSFT/Main.lean`](ContractibleSFT/Main.lean).

### Hypotheses in plain words

- G is an arbitrary group. It need not be finitely generated, abelian, amenable, or have any patching property.
- A is a finite alphabet with the discrete topology. A^G = `G → A` has the product topology and the shift action
  (a·x)_b = x_{a⁻¹b}, as in Poirier–Salo.
- X is an SFT: it is cut out by finitely many forbidden patterns on one finite window D.
- X is contractible: there is a contraction homotopy h, i.e. a block map I × X × X → X with h(0̄, x, y) = x and
  h(1̄, x, y) = y. Here I = {0,1}^G is the space of time parameters and 0̄, 1̄ are the constant ones. A block
  map is a continuous map that commutes with the shift action, as in the paper.

No published theorem is assumed, and there are no extra hypotheses. The Curtis–Hedlund–Lyndon step (a continuous
shift-commuting map has a finite window) is proved here for the map that is needed.

### Deviations from the paper's wording

- A map I × X × X → X is represented by a total function `h : (G → Bool) → (G → A) → (G → A) → (G → A)`. All
  conditions (values in X, continuity, shift-commutation, endpoints, diagonal) are imposed only on I × X × X, so
  the values of `h` elsewhere play no role. This matches a map defined on I × X × X.
- I = {0,1}^G is written `G → Bool`, with `false` = 0 and `true` = 1.
- The SFT definition reads the pattern of x at position g as d ↦ x(g d), i.e. (g⁻¹x)|D, as in the paper.
- Proof-level differences from the note: the validity window is N = E⁻¹E (the note adds 1, which is not needed),
  and the relaxation h̃ is not shown separately to be a block map. Continuity and shift-commutation are proved
  for the final map H directly.

### What is and is not formalized

- Formalized: the theorem above (`MainClaim`), with the definitions of the paper, and with no
  hypotheses beyond those in `MainClaim`.
- Not formalized: the corollary in the note, that on groups with Poirier and Salo's patching
  property a subshift is strongly contractible if and only if it is a contractible SFT. Its other
  direction is Poirier and Salo's theorem (Theorem 7.5 in v3), which is not part of this
  repository.
- Not formalized: the existence of contractible SFTs other than the full shift (Poirier and Salo
  give examples, e.g. SFTs with a safe symbol). The sanity check below only shows the
  hypotheses can be met.

### Sanity checks

[`ContractibleSFT/Sanity.lean`](ContractibleSFT/Sanity.lean) shows that the definitions are not vacuous. The full
shift is an SFT, and it is strongly contractible via the cell-by-cell gluing h(t, x, y)_a = (t_a ? y_a : x_a).

## How to check it

```sh
# needs elan (https://github.com/leanprover/elan)
lake exe cache get     # download prebuilt Mathlib
lake build
lake env lean Axioms.lean
```

The last command prints

    'ContractibleSFT.mainClaim' depends on axioms: [propext, Classical.choice, Quot.sound]

These are Lean's three standard axioms. There is no `sorry`, no `native_decide` and no added axiom.
`Axioms.lean` also checks by type that `mainClaim` proves exactly the frozen `MainClaim`.

## The proof in plain words

Fix a contraction homotopy h of X. Let D be the window of the forbidden patterns.

1. **Finite window of h.** I × X × X is compact, because X is closed. So the continuous map
   (t, x, y) ↦ h(t, x, y) at the origin depends only on t, x, y restricted to a finite set M. We may assume
   1 ∈ M.
2. **Natural relaxation.** Extend h to a map h̃ on all of I × A^G × A^G using the same window M. At a cell a:
   - if u and v agree on aM with points x′, y′ of X, output h(s, x′, y′) at a;
   - otherwise output v at a if s ≡ 1 on aM, and u at a if not.

   Then h̃(0̄, u, v) = u for all u, v. Also, h̃(s, u, v) at a equals v at a whenever s ≡ 1 on aM.
3. **Naive gluing.** Let c(t, x, y) take x at cells where t = 0 and y at cells where t = 1.
4. **Validity marker.** Put E = DM and N = E⁻¹E. Let τ(u) be 0 at a if u restricted to aN agrees with some
   point of X, and 1 otherwise. If u ∈ X then τ(u) = 0̄.
5. **The new homotopy.** H(t, x, y) = h̃(τ(u), u, y) with u = c(t, x, y).
   - If x = y, or t = 0̄, or t = 1̄, then u ∈ X, so τ(u) = 0̄ and H = u. This gives H(t, x, x) = x,
     H(0̄, x, y) = x and H(1̄, x, y) = y.
6. **H lands in X.** Fix a position g and look at the pattern of w = H(t, x, y) on gD. It depends only on the
   inputs on gE.
   - If τ(u) ≡ 1 on gE, then w = y on gD. That is a pattern of y ∈ X, so it is not forbidden.
   - Otherwise τ(u) = 0 at some b ∈ gE. Then u agrees with a point x′ ∈ X on bN, and bN ⊇ gE. So
     w = h(τ(u), x′, y) on gD. That is a pattern of a point of X, so it is not forbidden.
7. **Block map.** H commutes with the shift because each step is defined by a rule at the origin, applied at
   every cell. Each coordinate of H depends on finitely many input coordinates, so H is continuous.

| File | Content |
|---|---|
| `Statement.lean` | definitions and `MainClaim` (frozen) |
| `Basic.lean` | shift action; SFTs are closed and shift-invariant; finite window from compactness; continuity from finite windows |
| `Main.lean` | relaxation, gluing, validity marker, the new homotopy; `mainClaim` |
| `Sanity.lean` | the full shift is an SFT and strongly contractible |
| `Axioms.lean` | `#print axioms` and the type check against `MainClaim` |

## Credits and context

The result and its proof are from the note "Every contractible subshift of finite type is strongly contractible".
Proved by Claude agents (in a human-designed research program). The proof applies Poirier and Salo's own
stitching idea, using the second input point y as the anchor in place of a fixed point. This repository
formalizes that proof.

The formalization verifies correctness of the proof; it is not itself a claim of novelty. The argument is short
and close to the source paper's tools, so it may be known to its authors. The literature search (AI-run) did not
find an earlier answer, but it did not cover every source.

## Use of generative AI

The proof was found by Claude agents (Anthropic Claude models, run in Claude Code) in December 2026, and was
checked by independent AI referee passes. This Lean formalization was written by a Claude agent on
7 December 2026. Literature searches were also AI-run. Trust in the theorem rests on the Lean check above, which
anyone can rerun.

## Author

Jessica Liu, CUNY Graduate Center.

## License

Apache License 2.0 (see `LICENSE`).
