import ContractibleSFT.Statement

/-!
# Basic facts: the shift action, SFTs, finite windows

* `shift_shift`: the shift is an action.
* `IsSFT.isClosed`, `IsSFT.shift_mem`: an SFT is closed and shift-invariant.
* `exists_window`: a map continuous on a compact subset of `I × A^G × A^G` with values in a
  discrete space depends only on a finite window (the "continuous ⇒ local" half of the
  Curtis–Hedlund–Lyndon theorem, in the form needed here).
* `continuous_of_local`: a map each of whose coordinates depends only on a finite window is
  continuous.
-/

universe u v

namespace ContractibleSFT

variable {G : Type u} [Group G] {A : Type v}

@[simp] lemma shift_apply {B : Type*} (a : G) (x : G → B) (b : G) :
    shift a x b = x (a⁻¹ * b) := rfl

lemma shift_shift {B : Type*} (a b : G) (x : G → B) : shift a (shift b x) = shift (a * b) x := by
  funext c; simp [shift, mul_inv_rev, mul_assoc]

/-- Two points of `I × A^G × A^G` agree on the finite set `F` (in all three components). -/
def Agree (F : Finset G) (p q : (G → Bool) × (G → A) × (G → A)) : Prop :=
  ∀ i ∈ F, p.1 i = q.1 i ∧ p.2.1 i = q.2.1 i ∧ p.2.2 i = q.2.2 i

omit [Group G] in
lemma agree_refl (F : Finset G) (p : (G → Bool) × (G → A) × (G → A)) : Agree F p p :=
  fun _ _ => ⟨rfl, rfl, rfl⟩

omit [Group G] in
lemma isOpen_agree [TopologicalSpace A] [DiscreteTopology A] (F : Finset G)
    (p : (G → Bool) × (G → A) × (G → A)) : IsOpen {q | Agree F p q} := by
  have : {q : (G → Bool) × (G → A) × (G → A) | Agree F p q} =
      ⋂ i ∈ F, ((fun q : (G → Bool) × (G → A) × (G → A) => q.1 i) ⁻¹' {p.1 i} ∩
        (fun q : (G → Bool) × (G → A) × (G → A) => q.2.1 i) ⁻¹' {p.2.1 i} ∩
        (fun q : (G → Bool) × (G → A) × (G → A) => q.2.2 i) ⁻¹' {p.2.2 i}) := by
    ext q; simp [Agree, eq_comm, and_assoc]
  rw [this]
  refine isOpen_biInter_finset fun i _ => ?_
  refine (((isOpen_discrete _).preimage ?_).inter ((isOpen_discrete _).preimage ?_)).inter
    ((isOpen_discrete _).preimage ?_)
  · exact (continuous_apply i).comp continuous_fst
  · exact (continuous_apply i).comp (continuous_fst.comp continuous_snd)
  · exact (continuous_apply i).comp (continuous_snd.comp continuous_snd)

omit [Group G] in
/-- Every open neighbourhood of `p` contains a cylinder around `p`. -/
lemma exists_agree_subset [TopologicalSpace A] [DiscreteTopology A]
    {V : Set ((G → Bool) × (G → A) × (G → A))} (hV : IsOpen V) {p} (hp : p ∈ V) :
    ∃ F : Finset G, ∀ q, Agree F p q → q ∈ V := by
  classical
  obtain ⟨u1, w, hu1, hw, hpu1, hpw, hsub⟩ := isOpen_prod_iff.1 hV p.1 p.2 hp
  obtain ⟨u2, u3, hu2, hu3, hpu2, hpu3, hsub2⟩ := isOpen_prod_iff.1 hw p.2.1 p.2.2 hpw
  obtain ⟨I1, f1, hf1, hI1⟩ := isOpen_pi_iff.1 hu1 p.1 hpu1
  obtain ⟨I2, f2, hf2, hI2⟩ := isOpen_pi_iff.1 hu2 _ hpu2
  obtain ⟨I3, f3, hf3, hI3⟩ := isOpen_pi_iff.1 hu3 _ hpu3
  refine ⟨I1 ∪ I2 ∪ I3, fun q hq => ?_⟩
  have h1 : q.1 ∈ u1 := hI1 fun i hi => by
    rw [← (hq i (by simp_all)).1]; exact (hf1 i hi).2
  have h2 : q.2.1 ∈ u2 := hI2 fun i hi => by
    rw [← (hq i (by simp_all)).2.1]; exact (hf2 i hi).2
  have h3 : q.2.2 ∈ u3 := hI3 fun i hi => by
    rw [← (hq i (by simp_all)).2.2]; exact (hf3 i hi).2
  exact hsub (Set.mk_mem_prod h1 (hsub2 (Set.mk_mem_prod h2 h3)))

omit [Group G] in
/-- **Finite window.** A map that is continuous on a compact set `K ⊆ I × A^G × A^G`, with values
in a discrete space, takes equal values at points of `K` that agree on some fixed finite set. -/
lemma exists_window [TopologicalSpace A] [DiscreteTopology A] {C : Type*} [TopologicalSpace C]
    [DiscreteTopology C] {K : Set ((G → Bool) × (G → A) × (G → A))} (hK : IsCompact K)
    {f : (G → Bool) × (G → A) × (G → A) → C} (hf : ContinuousOn f K) :
    ∃ F : Finset G, ∀ p ∈ K, ∀ q ∈ K, Agree F p q → f p = f q := by
  classical
  have hloc : ∀ p, ∃ F : Finset G, p ∈ K → ∀ q ∈ K, Agree F p q → f q = f p := by
    intro p
    by_cases hp : p ∈ K
    · obtain ⟨U, hU, hpU, hUsub⟩ := continuousOn_iff.1 hf p hp {f p} (isOpen_discrete _) rfl
      obtain ⟨F, hF⟩ := exists_agree_subset hU hpU
      exact ⟨F, fun _ q hq hagree => hUsub ⟨hF q hagree, hq⟩⟩
    · exact ⟨∅, fun h => absurd h hp⟩
  choose F hF using hloc
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun p : K => {q | Agree (F p) p q})
    (fun p => isOpen_agree _ _) (fun p hp => Set.mem_iUnion.2 ⟨⟨p, hp⟩, agree_refl _ _⟩)
  refine ⟨t.biUnion (fun r => F r), fun p hp q hq hpq => ?_⟩
  obtain ⟨r, hrt, hr⟩ := Set.mem_iUnion₂.1 (ht hp)
  have hrq : Agree (F r) r q := fun i hi => by
    obtain ⟨a, b, c⟩ := hr i hi
    obtain ⟨a', b', c'⟩ := hpq i (Finset.mem_biUnion.2 ⟨r, hrt, hi⟩)
    exact ⟨a.trans a', b.trans b', c.trans c'⟩
  rw [hF r r.2 p hp hr, hF r r.2 q hq hrq]

omit [Group G] in
/-- A map into `A^G` each of whose coordinates depends only on a finite window is continuous. -/
lemma continuous_of_local [TopologicalSpace A] [DiscreteTopology A]
    (H : (G → Bool) × (G → A) × (G → A) → (G → A))
    (hH : ∀ a, ∃ F : Finset G, ∀ p q, Agree F p q → H q a = H p a) : Continuous H := by
  refine continuous_pi fun a => ?_
  obtain ⟨F, hF⟩ := hH a
  refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_eventually_eq _).2 fun p => ?_)
  exact Filter.mem_of_superset ((isOpen_agree F p).mem_nhds (agree_refl F p))
    fun q hq => hF p q hq

/-- An SFT is closed. -/
lemma IsSFT.isClosed [TopologicalSpace A] [DiscreteTopology A] {X : Set (G → A)}
    (hX : IsSFT X) : IsClosed X := by
  obtain ⟨D, P, hDP⟩ := hX
  have : X = ⋂ g : G, (fun x : G → A => fun d : D => x (g * d)) ⁻¹' Pᶜ := by
    ext x; simp [hDP]
  rw [this]
  exact isClosed_iInter fun g => (isClosed_discrete _).preimage
    (continuous_pi fun d => continuous_apply _)

/-- An SFT is shift-invariant. -/
lemma IsSFT.shift_mem {X : Set (G → A)} (hX : IsSFT X) {x : G → A} (hx : x ∈ X) (a : G) :
    shift a x ∈ X := by
  obtain ⟨D, P, hDP⟩ := hX
  rw [hDP] at hx ⊢
  intro g
  simpa [shift, mul_assoc] using hx (a⁻¹ * g)

end ContractibleSFT
