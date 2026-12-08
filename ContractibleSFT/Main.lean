import ContractibleSFT.Basic

/-!
# The proof: every contractible SFT is strongly contractible

Given a contraction homotopy `h` of an SFT `X` with finite window `M ∋ 1`:

1. `glue t x y`: take `x` where `t = 0` and `y` where `t = 1` (cell by cell).
2. `marker u`: the time parameter that is `0` at `a` iff `u` restricted to `aN` is the restriction
   of a point of `X` ("globally valid"), and `1` otherwise.
3. `relax s u v`: the natural relaxation of `h`, a map defined on all of `I × A^G × A^G`, equal to
   `u` at time `0̄`, equal to `v` at cells where the time is `1` on the whole window, and equal to
   `h(s, x', y')` at cells where `u, v` agree with points `x', y' ∈ X` on the window.
4. `newH t x y = relax (marker u) u y` with `u = glue t x y`.

Then `newH` is a block map `I × X × X → X` with the right endpoints that fixes the diagonal.
-/

universe u v

namespace ContractibleSFT

variable {G : Type u} [Group G] {A : Type v}

section Construction

variable (X : Set (G → A)) (h : (G → Bool) → (G → A) → (G → A) → (G → A)) (M N : Finset G)

open Classical in
/-- The local rule of the natural relaxation, read at the origin: if `u, v` agree on `M` with
points `x', y'` of `X`, output `h(s, x', y')` at the origin; otherwise output `v` at the origin if
`s ≡ 1` on `M` and `u` at the origin if not. -/
noncomputable def relRule (s : G → Bool) (u v : G → A) : A :=
  if hv : ∃ c : (G → A) × (G → A), c.1 ∈ X ∧ c.2 ∈ X ∧ ∀ m ∈ M, c.1 m = u m ∧ c.2 m = v m then
    h s (Classical.choose hv).1 (Classical.choose hv).2 1
  else if ∀ m ∈ M, s m = true then v 1 else u 1

/-- The natural relaxation: the local rule applied at every cell. -/
noncomputable def relax (s : G → Bool) (u v : G → A) : G → A :=
  fun a => relRule X h M (shift a⁻¹ s) (shift a⁻¹ u) (shift a⁻¹ v)

open Classical in
/-- The validity marker: `0` at `a` iff `u` agrees on `aN` with some point of `X`. -/
noncomputable def marker (u : G → A) : G → Bool :=
  fun a => if ∃ z ∈ X, ∀ n ∈ N, z n = shift a⁻¹ u n then false else true

/-- The naive cell-by-cell gluing. -/
def glue (t : G → Bool) (x y : G → A) : G → A := fun a => if t a then y a else x a

/-- The new homotopy `H(t, x, y) = h̃(τ(u), u, y)` with `u = glue t x y`. -/
noncomputable def newH (t : G → Bool) (x y : G → A) : G → A :=
  relax X h M (marker X N (glue t x y)) (glue t x y) y

/-- The window property of `h` at the origin. -/
def LocalAt : Prop :=
  ∀ t x y t' x' y', x ∈ X → y ∈ X → x' ∈ X → y' ∈ X →
    (∀ m ∈ M, t m = t' m ∧ x m = x' m ∧ y m = y' m) → h t x y 1 = h t' x' y' 1

variable {X h M N}

lemma relRule_eq (hloc : LocalAt X h M) {s : G → Bool} {u v x' y' : G → A} (hx' : x' ∈ X)
    (hy' : y' ∈ X) (hU : ∀ m ∈ M, u m = x' m ∧ v m = y' m) :
    relRule X h M s u v = h s x' y' 1 := by
  have hv : ∃ c : (G → A) × (G → A), c.1 ∈ X ∧ c.2 ∈ X ∧ ∀ m ∈ M, c.1 m = u m ∧ c.2 m = v m :=
    ⟨(x', y'), hx', hy', fun m hm => ⟨(hU m hm).1.symm, (hU m hm).2.symm⟩⟩
  rw [relRule, dite_eq_left hv]
  obtain ⟨h1, h2, h3⟩ := Classical.choose_spec hv
  exact hloc _ _ _ _ _ _ h1 h2 hx' hy' fun m hm =>
    ⟨rfl, (h3 m hm).1.trans (hU m hm).1, (h3 m hm).2.trans (hU m hm).2⟩

/-- **Key property of the relaxation.** Where `u, v` agree on `aM` with points `x', y'` of `X`,
the relaxation equals `h(s, x', y')`. -/
lemma relax_eq (hloc : LocalAt X h M) (hXs : ∀ x ∈ X, ∀ a : G, shift a x ∈ X)
    (hequiv : ∀ (a : G) t x y, x ∈ X → y ∈ X →
      h (shift a t) (shift a x) (shift a y) = shift a (h t x y))
    {s : G → Bool} {u v x' y' : G → A} {a : G} (hx' : x' ∈ X) (hy' : y' ∈ X)
    (hU : ∀ m ∈ M, u (a * m) = x' (a * m) ∧ v (a * m) = y' (a * m)) :
    relax X h M s u v a = h s x' y' a := by
  unfold relax
  rw [relRule_eq (x' := shift a⁻¹ x') (y' := shift a⁻¹ y') hloc (hXs _ hx' _) (hXs _ hy' _)
    (fun m hm => by simpa using hU m hm), hequiv _ _ _ _ hx' hy']
  simp

lemma relax_zero (hM1 : (1 : G) ∈ M)
    (hend : ∀ x ∈ X, ∀ y ∈ X, h zeroT x y = x ∧ h oneT x y = y) (u v : G → A) :
    relax X h M zeroT u v = u := by
  funext a
  have hs : shift a⁻¹ (zeroT : G → Bool) = zeroT := rfl
  unfold relax relRule
  rw [hs]
  split_ifs with hv hall
  · obtain ⟨h1, h2, h3⟩ := Classical.choose_spec hv
    rw [(hend _ h1 _ h2).1, (h3 1 hM1).1]; simp
  · exact absurd (hall 1 hM1) (by simp [zeroT])
  · simp

lemma relax_of_one (hloc : LocalAt X h M) (hM1 : (1 : G) ∈ M)
    (hend : ∀ x ∈ X, ∀ y ∈ X, h zeroT x y = x ∧ h oneT x y = y) {s : G → Bool} {u v : G → A}
    {a : G} (hs : ∀ m ∈ M, s (a * m) = true) : relax X h M s u v a = v a := by
  unfold relax relRule
  split_ifs with hv hall
  · obtain ⟨h1, h2, h3⟩ := Classical.choose_spec hv
    rw [hloc _ _ _ oneT _ _ h1 h2 h1 h2 (fun m hm => ⟨by simp [hs m hm, oneT], rfl, rfl⟩),
      (hend _ h1 _ h2).2, (h3 1 hM1).2]
    simp
  · simp
  · exact absurd (fun m hm => by simpa using hs m hm) hall

lemma relRule_local (hloc : LocalAt X h M) (hM1 : (1 : G) ∈ M) {s s' : G → Bool}
    {u u' v v' : G → A} (hA : ∀ m ∈ M, s m = s' m ∧ u m = u' m ∧ v m = v' m) :
    relRule X h M s u v = relRule X h M s' u' v' := by
  by_cases hv : ∃ c : (G → A) × (G → A), c.1 ∈ X ∧ c.2 ∈ X ∧ ∀ m ∈ M, c.1 m = u m ∧ c.2 m = v m
  · obtain ⟨c, h1, h2, h3⟩ := hv
    rw [relRule_eq (x' := c.1) (y' := c.2) hloc h1 h2
        (fun m hm => ⟨(h3 m hm).1.symm, (h3 m hm).2.symm⟩),
      relRule_eq (x' := c.1) (y' := c.2) hloc h1 h2
        (fun m hm => ⟨(hA m hm).2.1.symm.trans (h3 m hm).1.symm,
          (hA m hm).2.2.symm.trans (h3 m hm).2.symm⟩)]
    exact hloc _ _ _ _ _ _ h1 h2 h1 h2 fun m hm => ⟨(hA m hm).1, rfl, rfl⟩
  · have hv' : ¬ ∃ c : (G → A) × (G → A), c.1 ∈ X ∧ c.2 ∈ X ∧
        ∀ m ∈ M, c.1 m = u' m ∧ c.2 m = v' m := fun ⟨c, h1, h2, h3⟩ =>
      hv ⟨c, h1, h2, fun m hm => ⟨(h3 m hm).1.trans (hA m hm).2.1.symm,
        (h3 m hm).2.trans (hA m hm).2.2.symm⟩⟩
    have hiff : (∀ m ∈ M, s m = true) ↔ (∀ m ∈ M, s' m = true) :=
      ⟨fun H m hm => by rw [← (hA m hm).1]; exact H m hm,
        fun H m hm => by rw [(hA m hm).1]; exact H m hm⟩
    obtain ⟨_, hu1, hv1⟩ := hA 1 hM1
    unfold relRule
    rw [dite_eq_right hv, dite_eq_right hv']
    by_cases hs : ∀ m ∈ M, s m = true
    · rw [ite_eq_left hs, ite_eq_left (hiff.1 hs), hv1]
    · rw [ite_eq_right hs, ite_eq_right (mt hiff.2 hs), hu1]

lemma marker_of_mem (hXs : ∀ x ∈ X, ∀ a : G, shift a x ∈ X) {x : G → A} (hx : x ∈ X) :
    marker X N x = zeroT := by
  funext a
  unfold marker
  rw [ite_eq_left ⟨shift a⁻¹ x, hXs _ hx _, fun n _ => rfl⟩]
  rfl

lemma marker_false {u : G → A} {b : G} (hb : marker X N u b = false) :
    ∃ z ∈ X, ∀ n ∈ N, z n = u (b * n) := by
  unfold marker at hb
  split_ifs at hb with hc
  obtain ⟨z, hz, hzn⟩ := hc
  exact ⟨z, hz, fun n hn => by simpa using hzn n hn⟩

lemma marker_local {u u' : G → A} {b : G} (hU : ∀ n ∈ N, u (b * n) = u' (b * n)) :
    marker X N u b = marker X N u' b := by
  have hiff : (∃ z ∈ X, ∀ n ∈ N, z n = shift b⁻¹ u n) ↔
      (∃ z ∈ X, ∀ n ∈ N, z n = shift b⁻¹ u' n) := by
    simp only [shift_apply, inv_inv]
    exact ⟨fun ⟨z, hz, hn⟩ => ⟨z, hz, fun n hm => (hn n hm).trans (hU n hm)⟩,
      fun ⟨z, hz, hn⟩ => ⟨z, hz, fun n hm => (hn n hm).trans (hU n hm).symm⟩⟩
  unfold marker
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (hiff.1 h1) h2
  · exact absurd (hiff.2 h2) h1
  · rfl

lemma glue_shift (b : G) (t : G → Bool) (x y : G → A) :
    glue (shift b t) (shift b x) (shift b y) = shift b (glue t x y) := rfl

lemma marker_shift (b : G) (u : G → A) : marker X N (shift b u) = shift b (marker X N u) := by
  funext a
  have hab : shift a⁻¹ (shift b u) = shift (b⁻¹ * a)⁻¹ u := by
    rw [shift_shift]; congr 1; group
  rw [shift_apply]
  unfold marker
  rw [hab]

lemma relax_shift (b : G) (s : G → Bool) (u v : G → A) :
    relax X h M (shift b s) (shift b u) (shift b v) = shift b (relax X h M s u v) := by
  funext a
  have hab : a⁻¹ * b = (b⁻¹ * a)⁻¹ := by group
  show relRule X h M (shift a⁻¹ (shift b s)) (shift a⁻¹ (shift b u)) (shift a⁻¹ (shift b v)) =
    relRule X h M (shift (b⁻¹ * a)⁻¹ s) (shift (b⁻¹ * a)⁻¹ u) (shift (b⁻¹ * a)⁻¹ v)
  rw [shift_shift, shift_shift, shift_shift, hab]

lemma newH_shift (b : G) (t : G → Bool) (x y : G → A) :
    newH X h M N (shift b t) (shift b x) (shift b y) = shift b (newH X h M N t x y) := by
  unfold newH
  rw [glue_shift, marker_shift, relax_shift]

end Construction

/-- **Main theorem.** On every group, every contractible SFT is strongly contractible. -/
theorem mainClaim : MainClaim.{u, v} := by
  classical
  intro G _ A _ _ _ X hSFT hcontr
  obtain ⟨h, ⟨hmaps, hcont, hequiv⟩, hend⟩ := hcontr
  have hXs : ∀ x ∈ X, ∀ a : G, shift a x ∈ X := fun x hx a => hSFT.shift_mem hx a
  -- the finite window of `h`
  have hXc := hSFT.isClosed
  have hK : IsCompact ((Set.univ : Set (G → Bool)) ×ˢ X ×ˢ X) :=
    isCompact_univ.prod (hXc.isCompact.prod hXc.isCompact)
  obtain ⟨F, hF⟩ := exists_window hK
    (f := fun p => h p.1 p.2.1 p.2.2 1) ((continuous_apply 1).comp_continuousOn hcont)
  set M : Finset G := insert 1 F with hMdef
  have hM1 : (1 : G) ∈ M := Finset.mem_insert_self _ _
  have hloc : LocalAt X h M := fun t x y t' x' y' hx hy hx' hy' hag =>
    hF (t, x, y) ⟨trivial, hx, hy⟩ (t', x', y') ⟨trivial, hx', hy'⟩
      fun i hi => hag i (Finset.mem_insert_of_mem hi)
  -- the SFT data and the validity window `N = (DM)⁻¹(DM)`
  obtain ⟨D, P, hDP⟩ := hSFT
  set E : Finset G := Finset.image₂ (· * ·) D M with hEdef
  set N : Finset G := Finset.image₂ (fun e e' => e⁻¹ * e') E E with hNdef
  -- endpoints and diagonal
  have hdiag : ∀ t, ∀ x ∈ X, newH X h M N t x x = x := by
    intro t x hx
    have hg : glue t x x = x := by funext a; simp [glue]
    unfold newH
    rw [hg, marker_of_mem hXs hx, relax_zero hM1 hend]
  have hzero : ∀ x ∈ X, ∀ y ∈ X, newH X h M N zeroT x y = x := by
    intro x hx y hy
    have hg : glue zeroT x y = x := by funext a; simp [glue, zeroT]
    unfold newH
    rw [hg, marker_of_mem hXs hx, relax_zero hM1 hend]
  have hone : ∀ x ∈ X, ∀ y ∈ X, newH X h M N oneT x y = y := by
    intro x hx y hy
    have hg : glue oneT x y = y := by funext a; simp [glue, oneT]
    unfold newH
    rw [hg, marker_of_mem hXs hy, relax_zero hM1 hend]
  -- `newH` lands in `X`
  have hmem : ∀ t, ∀ x ∈ X, ∀ y ∈ X, newH X h M N t x y ∈ X := by
    intro t x hx y hy
    rw [hDP]
    intro g
    by_cases hA : ∀ d ∈ D, ∀ m ∈ M, marker X N (glue t x y) (g * d * m) = true
    · -- Case A: the marker is `1` on all of `gDM`, so the output is `y` on `gD`
      have : (fun d : D => newH X h M N t x y (g * d)) = fun d : D => y (g * d) :=
        funext fun d => relax_of_one hloc hM1 hend fun m hm => hA d d.2 m hm
      rw [this]
      exact (hDP y).1 hy g
    · -- Case B: the marker is `0` somewhere on `gDM`, so the glued configuration is valid on `gDM`
      push Not at hA
      obtain ⟨d0, hd0, m0, hm0, hs⟩ := hA
      have hs' : marker X N (glue t x y) (g * d0 * m0) = false := by simpa using hs
      obtain ⟨z, hz, hzn⟩ := marker_false hs'
      set b := g * d0 * m0 with hb
      have hz' : shift b z ∈ X := hXs _ hz _
      have hagree : ∀ d ∈ D, ∀ m ∈ M, glue t x y (g * d * m) = shift b z (g * d * m) := by
        intro d hd m hm
        have hn : (d0 * m0)⁻¹ * (d * m) ∈ N :=
          Finset.mem_image₂_of_mem (Finset.mem_image₂_of_mem hd0 hm0)
            (Finset.mem_image₂_of_mem hd hm)
        have key : b * ((d0 * m0)⁻¹ * (d * m)) = g * d * m := by rw [hb]; group
        rw [← key, ← hzn _ hn]
        simp
      have : (fun d : D => newH X h M N t x y (g * d)) =
          fun d : D => h (marker X N (glue t x y)) (shift b z) y (g * d) :=
        funext fun d => relax_eq hloc hXs hequiv hz' hy fun m hm => ⟨hagree d d.2 m hm, rfl⟩
      rw [this]
      exact (hDP _).1 (hmaps _ _ _ hz' hy) g
  -- continuity
  have hcontH : Continuous (fun p : (G → Bool) × (G → A) × (G → A) =>
      newH X h M N p.1 p.2.1 p.2.2) := by
    set W : Finset G := M ∪ Finset.image₂ (· * ·) M N with hW
    -- the value at the origin depends only on the window `W`
    have h1 : ∀ p q : (G → Bool) × (G → A) × (G → A), Agree W p q →
        newH X h M N p.1 p.2.1 p.2.2 1 = newH X h M N q.1 q.2.1 q.2.2 1 := by
      intro p q hpq
      have hglue : ∀ i ∈ W, glue p.1 p.2.1 p.2.2 i = glue q.1 q.2.1 q.2.2 i := by
        intro i hi
        obtain ⟨e1, e2, e3⟩ := hpq i hi
        simp [glue, e1, e2, e3]
      unfold newH relax
      refine relRule_local hloc hM1 fun m hm => ⟨?_, ?_, ?_⟩
      · simp only [inv_one, shift_apply, one_mul]
        exact marker_local fun n hn =>
          hglue _ (Finset.mem_union_right _ (Finset.mem_image₂_of_mem hm hn))
      · simpa using hglue m (Finset.mem_union_left _ hm)
      · simpa using (hpq m (Finset.mem_union_left _ hm)).2.2
    refine continuous_of_local _ fun a => ⟨W.image (a * ·), fun p q hpq => ?_⟩
    have hsa : ∀ r : (G → Bool) × (G → A) × (G → A), newH X h M N r.1 r.2.1 r.2.2 a =
        newH X h M N (shift a⁻¹ r.1) (shift a⁻¹ r.2.1) (shift a⁻¹ r.2.2) 1 := by
      intro r; rw [newH_shift]; simp
    rw [hsa p, hsa q]
    refine (h1 (shift a⁻¹ p.1, shift a⁻¹ p.2.1, shift a⁻¹ p.2.2)
      (shift a⁻¹ q.1, shift a⁻¹ q.2.1, shift a⁻¹ q.2.2) fun i hi => ?_).symm
    simpa using hpq (a * i) (Finset.mem_image_of_mem _ hi)
  refine ⟨newH X h M N, ⟨⟨fun t x y hx hy => hmem t x hx y hy, hcontH.continuousOn,
    fun a t x y _ _ => newH_shift a t x y⟩, fun x hx y hy => ⟨hzero x hx y hy, hone x hx y hy⟩⟩,
    hdiag⟩

end ContractibleSFT
