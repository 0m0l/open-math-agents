import OMAStatements.S_arxiv_1805_04219

open OMA.S_arxiv_1805_04219

universe u v
variable {L : Type v} {X : Type u} [Lattice L] [BoundedOrder L]

private def ball (d : Ultra L X) (a : L) : Setoid X where
  r x y := d.dist x y ≤ a
  iseqv := ⟨fun x => (d.zero_iff x x).2 rfl ▸ bot_le,
    fun {x y} h => (d.symm x y) ▸ h,
    fun {x y z} hxy hyz => (d.triangle x y z).trans (sup_le hxy hyz)⟩

private def toFamily (d : Ultra L X) : EqFamily L X where
  rel := ball d
  meet_rel a b := by
    apply Setoid.ext
    intro x y
    exact le_inf_iff
  bot_rel := by
    apply Setoid.ext
    intro x y
    change d.dist x y ≤ ⊥ ↔ x = y
    rw [le_bot_iff, d.zero_iff]
  top_rel := by
    apply Setoid.ext
    intro x y
    change d.dist x y ≤ ⊤ ↔ True
    exact iff_true_intro le_top

private theorem relMono (f : EqFamily L X) {a b : L} (hab : a ≤ b) :
    f.rel a ≤ f.rel b := by
  have h := f.meet_rel a b
  rw [inf_eq_left.2 hab] at h
  exact h.le.trans inf_le_right

private theorem relInf (f : EqFamily L X) (x y : X) (s : Finset L)
    (hs : ∀ a ∈ s, f.rel a x y) : f.rel (s.inf id) x y := by
  refine Finset.inf_induction (p := fun a => f.rel a x y) ?_ ?_ hs
  · rw [f.top_rel]
    trivial
  · intro a ha b hb
    rw [f.meet_rel]
    exact ⟨ha, hb⟩

variable [Finite L]

private noncomputable def distance (f : EqFamily L X) (x y : X) : L := by
  classical
  letI := Fintype.ofFinite L
  exact (Finset.univ.filter (fun a => f.rel a x y)).inf id

private theorem relDistance (f : EqFamily L X) (a : L) (x y : X) :
    f.rel a x y ↔ distance f x y ≤ a := by
  classical
  let := Fintype.ofFinite L
  refine ⟨fun h => Finset.inf_le (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h⟩), ?_⟩
  intro h
  exact relMono f h (relInf f x y _ (fun b hb => (Finset.mem_filter.mp hb).2))

private noncomputable def fromFamily (f : EqFamily L X) : Ultra L X where
  dist := distance f
  zero_iff x y := by
    rw [← le_bot_iff, ← relDistance, f.bot_rel]
    rfl
  symm x y := by
    apply le_antisymm
    · exact (relDistance f _ _ _).mp ((f.rel _).symm ((relDistance f _ _ _).mpr le_rfl))
    · exact (relDistance f _ _ _).mp ((f.rel _).symm ((relDistance f _ _ _).mpr le_rfl))
  triangle x y z := by
    apply (relDistance f _ _ _).mp
    exact (f.rel _).trans ((relDistance f _ _ _).mpr le_sup_left)
      ((relDistance f _ _ _).mpr le_sup_right)

private noncomputable def correspondence : Ultra L X ≃ EqFamily L X where
  toFun := toFamily
  invFun := fromFamily
  left_inv d := by
    suffices ∀ a b : Ultra L X, a.dist = b.dist → a = b by
      apply this
      funext x y
      change distance (toFamily d) x y = d.dist x y
      exact le_antisymm ((relDistance (toFamily d) _ _ _).mp le_rfl)
        ((relDistance (toFamily d) _ _ _).mpr le_rfl)
    intro a b h
    cases a
    cases b
    cases h
    rfl
  right_inv f := by
    suffices ∀ a b : EqFamily L X, a.rel = b.rel → a = b by
      apply this
      funext a
      apply Setoid.ext
      intro x y
      exact (relDistance f a x y).symm
    intro a b h
    cases a
    cases b
    cases h
    rfl

theorem OMA.solution : type_of% @OMA.S_arxiv_1805_04219.main := by
  intro L _ _ _
  refine ⟨fun _ => correspondence, fun _ _ _ _ _ => Iff.rfl, ?_⟩
  intro X Y d d' S f
  change (∀ x y : S, d'.dist (f x) (f y) = d.dist x y) ↔
    Function.Injective f ∧ ∀ a (x y : S), d.dist x y ≤ a ↔ d'.dist (f x) (f y) ≤ a
  constructor
  · intro h
    refine ⟨?_, fun a x y => by rw [h x y]⟩
    intro x y hxy
    apply Subtype.ext
    apply (d.zero_iff x y).mp
    rw [← h x y]
    exact (d'.zero_iff (f x) (f y)).mpr hxy
  · rintro ⟨_, h⟩ x y
    exact le_antisymm ((h _ x y).mp le_rfl) ((h _ x y).mpr le_rfl)
