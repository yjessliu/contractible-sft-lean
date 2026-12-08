import ContractibleSFT.Main

/-!
# Sanity checks on the definitions

The full shift is an SFT (no forbidden patterns), and it is strongly contractible via the
cell-by-cell gluing `h(t, x, y)_a = if t_a = 1 then y_a else x_a`. So the definitions in
`Statement.lean` are not vacuous.
-/

universe u v

namespace ContractibleSFT

variable {G : Type u} [Group G] {A : Type v} [TopologicalSpace A] [DiscreteTopology A]

example : IsSFT (Set.univ : Set (G → A)) := ⟨∅, ∅, fun x => by simp⟩

example : IsStronglyContractible (Set.univ : Set (G → A)) := by
  classical
  refine ⟨glue, ⟨⟨fun _ _ _ _ _ => trivial, ?_, fun a t x y _ _ => glue_shift a t x y⟩,
    fun x _ y _ => ⟨?_, ?_⟩⟩, fun t x _ => ?_⟩
  · refine (continuous_of_local _ fun a => ⟨{a}, fun p q hpq => ?_⟩).continuousOn
    obtain ⟨e1, e2, e3⟩ := hpq a (Finset.mem_singleton_self a)
    simp [glue, e1, e2, e3]
  · funext a; simp [glue, zeroT]
  · funext a; simp [glue, oneT]
  · funext a; simp [glue]

end ContractibleSFT
