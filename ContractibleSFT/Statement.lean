import Mathlib

/-!
# Statement: every contractible SFT is strongly contractible

L. Poirier and V. Salo, *Contractible subshifts*, arXiv:2401.16774, section "Strong
contractibility", ask:

> Is there a contractible SFT that is not strongly contractible?

(In arXiv v1 "strongly contractible" is called "equiconnected", with the same definition.)
We state the negative answer, on every group `G` and every finite alphabet `A`.

Conventions, following the paper:
* `G` is any group, `A` a finite alphabet with the discrete topology, `A^G = G → A` the full shift
  with the product topology and the shift action `(a • x)_b = x_{a⁻¹ b}` (`shift a x`).
* The space of time parameters is `I = {0,1}^G`, written `G → Bool` (`false` = 0, `true` = 1).
* A *block map* is a continuous map commuting with the shift action. A map `I × X × X → X` is
  represented by a function `h : (G → Bool) → (G → A) → (G → A) → (G → A)`; only its values on
  `I × X × X` matter, and we require that these lie in `X`, that it is continuous on
  `I × X × X` (subspace of the product topology) and that it commutes with the diagonal shift
  action there.

This file imports only Mathlib and is frozen: the proof is elsewhere and is checked against
`MainClaim` by type.
-/

universe u v

namespace ContractibleSFT

/-- The shift action of `G` on configurations: `(a • x)_b = x_{a⁻¹ b}`. -/
def shift {G : Type u} [Group G] {B : Type v} (a : G) (x : G → B) : G → B :=
  fun b => x (a⁻¹ * b)

/-- The constant time parameter `0̄`. -/
def zeroT {G : Type u} : G → Bool := fun _ => false

/-- The constant time parameter `1̄`. -/
def oneT {G : Type u} : G → Bool := fun _ => true

/-- `X ⊆ A^G` is a *subshift of finite type*: there are a finite set `D ⊆ G` and a set `P` of
forbidden patterns on `D` such that `x ∈ X` iff for every `g ∈ G` the pattern of `x` read on
`gD`, i.e. `(g⁻¹ • x)|D = (d ↦ x (g d))`, is not in `P`. -/
def IsSFT {G : Type u} [Group G] {A : Type v} (X : Set (G → A)) : Prop :=
  ∃ (D : Finset G) (P : Set (D → A)),
    ∀ x : G → A, x ∈ X ↔ ∀ g : G, (fun d : D => x (g * d)) ∉ P

/-- `h` is a block map `I × X × X → X`: it maps `I × X × X` into `X`, it is continuous on
`I × X × X` (product topology), and it commutes with the diagonal shift action. -/
def IsHomotopyBlockMap {G : Type u} [Group G] {A : Type v} [TopologicalSpace A]
    (X : Set (G → A)) (h : (G → Bool) → (G → A) → (G → A) → (G → A)) : Prop :=
  (∀ t x y, x ∈ X → y ∈ X → h t x y ∈ X) ∧
  ContinuousOn (fun p : (G → Bool) × (G → A) × (G → A) => h p.1 p.2.1 p.2.2)
    (Set.univ ×ˢ X ×ˢ X) ∧
  (∀ (a : G) t x y, x ∈ X → y ∈ X → h (shift a t) (shift a x) (shift a y) = shift a (h t x y))

/-- A *contraction homotopy* of `X`: a block map `h : I × X × X → X` with `h(0̄, x, y) = x` and
`h(1̄, x, y) = y` for all `x, y ∈ X`. -/
def IsContractionHomotopy {G : Type u} [Group G] {A : Type v} [TopologicalSpace A]
    (X : Set (G → A)) (h : (G → Bool) → (G → A) → (G → A) → (G → A)) : Prop :=
  IsHomotopyBlockMap X h ∧ ∀ x ∈ X, ∀ y ∈ X, h zeroT x y = x ∧ h oneT x y = y

/-- `X` is *contractible*: it has a contraction homotopy. -/
def IsContractible {G : Type u} [Group G] {A : Type v} [TopologicalSpace A]
    (X : Set (G → A)) : Prop :=
  ∃ h, IsContractionHomotopy X h

/-- `X` is *strongly contractible* (in arXiv v1: *equiconnected*): it has a contraction homotopy
that fixes the diagonal, `h(t, x, x) = x` for all `t ∈ I` and `x ∈ X`. -/
def IsStronglyContractible {G : Type u} [Group G] {A : Type v} [TopologicalSpace A]
    (X : Set (G → A)) : Prop :=
  ∃ h, IsContractionHomotopy X h ∧ ∀ t, ∀ x ∈ X, h t x x = x

/-- **Main claim.** On every group, every contractible subshift of finite type is strongly
contractible. So the answer to the Poirier–Salo question is *no*. -/
def MainClaim : Prop :=
  ∀ (G : Type u) [Group G] (A : Type v) [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    (X : Set (G → A)), IsSFT X → IsContractible X → IsStronglyContractible X

end ContractibleSFT
