import OMAStatements.S_mo_17179
import Mathlib

/-!
Trivializations give free transitive actions on fibers. The inverse sends a point to the translate of a local section determined by the ratio of its group coordinate to that of the mapped section.
-/

open OMA.S_mo_17179 in
theorem OMA.solution : type_of% @OMA.S_mo_17179.main := by
  intro G P Q B _ _ _ _ _ _ _ _ p q hp hq f hf hb hg
  have act (X : Type) [TopologicalSpace X] [MulAction G X] (r : X → B)
      (h : IsPrincipalBundle G r) (x y : X) (he : r x = r y) :
      ∃! g : G, g • x = y := by
    obtain ⟨U, _, hu, e, h1, h2⟩ := h.2.2 (r y)
    let a : r ⁻¹' U := ⟨x, show r x ∈ U from he.symm ▸ hu⟩
    let b : r ⁻¹' U := ⟨y, hu⟩
    have eq : (e a).1 = (e b).1 := Subtype.ext ((h1 a).trans (he.trans (h1 b).symm))
    have step (g : G) : g • x = y ↔ g * (e a).2 = (e b).2 := by
      have hm : g • a.val ∈ r ⁻¹' U := by
        change r (g • a.val) ∈ U
        rw [h.2.1]
        exact a.property
      change g • a.val = b.val ↔ _
      rw [← Subtype.mk.injEq (g • a.val) hm b.val b.property, ← e.injective.eq_iff,
        h2 g a hm, Prod.mk.injEq, eq]
      exact and_iff_right rfl
    simp_rw [step, ← eq_mul_inv_iff_mul_eq]
    exact existsUnique_eq
  have inj : Function.Injective f := by
    intro x y he
    obtain ⟨g,eg,_⟩ := act P p hp x y (by rw [← hb, ← hb, he])
    have h := act Q q hq (f x) (f x) rfl
    have ge : g = 1 := h.unique (by rw [← hg, eg, he]) (one_smul _ _)
    rwa [ge, one_smul] at eg
  have loc (z : Q) : ∃ W : Set Q, IsOpen W ∧ z ∈ W ∧
      ∃ l : W → P, Continuous l ∧ ∀ y, f (l y) = y.val := by
    obtain ⟨U, hu, zu, e, e1, e2⟩ := hp.2.2 (q z)
    obtain ⟨V, hv, zv, d, d1, d2⟩ := hq.2.2 (q z)
    let W := q ⁻¹' (U ∩ V)
    let a : W → U := fun y => ⟨q y, y.property.1⟩
    let b : W → ↥(q ⁻¹' V) := fun y => ⟨y, y.property.2⟩
    let s (y : W) := e.symm (a y,1)
    have ps (y : W) : p (s y) = q y := by
      rw [← e1, show s y = e.symm (a y,1) from rfl, e.apply_symm_apply]
    let c : W → ↥(q ⁻¹' V) := fun y =>
      ⟨f (s y), by change q (f (s y)) ∈ V; rw [hb, ps]; exact y.property.2⟩
    let g (y : W) := (d (b y)).2 * (d (c y)).2⁻¹
    let l (y : W) := e.symm (a y,g y)
    refine ⟨W,(hu.inter hv).preimage hq.1,⟨zu,zv⟩,fun y => (l y).val,?_,?_⟩
    · have hq' := hq.1
      unfold l g c s a b
      fun_prop
    intro y
    have hl : (l y).val = g y • (s y).val := by
      have hm : g y • (s y).val ∈ p ⁻¹' U := by
        change p _ ∈ U
        rw [hp.2.1, ps]
        exact y.property.1
      suffices l y = (⟨_,hm⟩ : ↥(p ⁻¹' U)) from congrArg Subtype.val this
      apply e.injective
      rw [e2]
      simp [l,s]
    change f (l y).val = y.val
    rw [hl,hg]
    have hm : g y • (c y).val ∈ q ⁻¹' V := by
      change q _ ∈ V
      rw [hq.2.1]
      exact (c y).property
    suffices (⟨_,hm⟩ : ↥(q ⁻¹' V)) = b y from congrArg Subtype.val this
    apply d.injective
    rw [d2]
    apply Prod.ext
    · apply Subtype.ext
      change (d (c y)).1.val = (d (b y)).1.val
      rw [d1,d1]
      exact (hb _).trans (ps y)
    exact inv_mul_cancel_right _ _
  have sur : Function.Surjective f := by
    intro z
    obtain ⟨_,_,hz,l,_,hl⟩ := loc z
    exact ⟨l ⟨z,hz⟩, hl _⟩
  let E := Equiv.ofBijective f ⟨inj,sur⟩
  refine ⟨⟨E,hf,?_⟩,fun _ => rfl⟩
  apply continuous_iff_continuousAt.mpr
  intro z
  obtain ⟨W,hw,hz,l,cl,hl⟩ := loc z
  suffices ContinuousOn E.symm W from this.continuousAt (hw.mem_nhds hz)
  rw [continuousOn_iff_continuous_domRestrict]
  have h : W.domRestrict E.symm = l := by
    funext y
    exact E.injective ((E.apply_symm_apply y.val).trans (hl y).symm)
  rw [h]
  exact cl
