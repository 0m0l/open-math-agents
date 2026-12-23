import OMAStatements.S_mo_287708

open CategoryTheory AlgebraicTopology Set
open scoped ContDiff Manifold Topology Topology.Homotopy unitInterval

namespace OMA.P_mo_287708

open OMA.S_mo_287708

noncomputable section

lemma invariants_of_homotopy {X : Type} [TopologicalSpace X] {f g : C(X, X)}
    (H : f.Homotopy g) : SameInvariants f g := by
  have H' : TopCat.Homotopy (TopCat.ofHom f) (TopCat.ofHom g) := H
  refine ⟨fun x => ⟨H.evalAt x, fun n q => ?_⟩,
    fun R n => H'.congr_homologyMap_singularChainComplexFunctor R n,
    fun R n => (((preadditiveYoneda (C := AddCommGrpCat)).obj R).mapHomotopy
      (H'.singularChainComplexFunctorObjMap (AddCommGrpCat.of ℤ)).op).homologyMap_eq n⟩
  refine ⟨H.toContinuousMap.comp ((ContinuousMap.id I).prodMap q.val),
    fun _ => H.apply_zero _, fun _ => H.apply_one _, fun t y hy => ?_⟩
  change H (t, q.val y) = H (t, x)
  rw [q.property y hy]

abbrev Deck := Multiplicative ℤ × Multiplicative ℤ
abbrev Plane := ℝ × ℝ

instance : MulAction Deck Plane where
  smul g x := (g.1.toAdd * (2 * Real.pi) + x.1, g.2.toAdd * (2 * Real.pi) + x.2)
  one_smul x := Prod.ext (by change ((0 : ℤ) : ℝ) * _ + x.1 = x.1; simp)
    (by change ((0 : ℤ) : ℝ) * _ + x.2 = x.2; simp)
  mul_smul g h x := Prod.ext
    (by change ((g.1.toAdd + h.1.toAdd : ℤ) : ℝ) * (2 * Real.pi) + x.1 =
          g.1.toAdd * (2 * Real.pi) + (h.1.toAdd * (2 * Real.pi) + x.1)
        push_cast; ring)
    (by change ((g.2.toAdd + h.2.toAdd : ℤ) : ℝ) * (2 * Real.pi) + x.2 =
          g.2.toAdd * (2 * Real.pi) + (h.2.toAdd * (2 * Real.pi) + x.2)
        push_cast; ring)

def covering : Plane → Circle × Circle := Prod.map Circle.exp Circle.exp

lemma covering_isQuotient : IsQuotientCoveringMap covering Deck := by
  have h := Circle.isAddQuotientCoveringMap_exp
  refine ⟨(h.isOpenQuotientMap.prodMap h.isOpenQuotientMap).isQuotientMap,
    ⟨fun g => ?_⟩, fun {x y} => ?_, fun x => ?_⟩
  · change Continuous fun x : Plane => (_ + x.1, _ + x.2)
    fun_prop
  · simp only [covering, Prod.map, Prod.ext_iff, Circle.exp_eq_exp]
    constructor
    · rintro ⟨⟨k, hk⟩, l, hl⟩
      exact ⟨(.ofAdd k, .ofAdd l), Prod.ext ((add_comm _ _).trans hk.symm)
        ((add_comm _ _).trans hl.symm)⟩
    · rintro ⟨g, rfl⟩
      exact ⟨⟨g.1.toAdd, add_comm _ _⟩, g.2.toAdd, add_comm _ _⟩
  · obtain ⟨A, hA, hdA⟩ := h.disjoint x.1
    obtain ⟨B, hB, hdB⟩ := h.disjoint x.2
    refine ⟨A ×ˢ B, prod_mem_nhds hA hB, fun g ⟨_, ⟨y, hy, rfl⟩, hz⟩ => ?_⟩
    have a := hdA ⟨_, AddSubgroup.intCast_mul_mem_zmultiples _ g.1.toAdd⟩
      ⟨_, ⟨y.1, hy.1, rfl⟩, hz.1⟩
    have b := hdB ⟨_, AddSubgroup.intCast_mul_mem_zmultiples _ g.2.toAdd⟩
      ⟨_, ⟨y.2, hy.2, rfl⟩, hz.2⟩
    simp [Real.pi_ne_zero] at a b
    exact Prod.ext a b

abbrev circleModel := 𝓡 1

def reflect : Equiv.Perm Circle := Equiv.inv Circle

def halfTurn : Equiv.Perm Circle := MulAction.toPerm (Circle.exp Real.pi)

lemma reflect_commutes : Commute reflect halfTurn := by
  refine Equiv.ext fun z => ?_
  change (Circle.exp Real.pi * z)⁻¹ = Circle.exp Real.pi * z⁻¹
  have : (Circle.exp Real.pi)⁻¹ = Circle.exp Real.pi := by
    rw [← Circle.exp_neg]
    exact Circle.exp_eq_exp.mpr ⟨-1, by push_cast; ring⟩
  rw [mul_inv, this]

def actionA : Deck →* Equiv.Perm Circle := (zpowersHom _ reflect).comp (MonoidHom.fst _ _)

def actionB : Deck →* Equiv.Perm Circle :=
  (zpowersHom _ reflect).noncommCoprod (zpowersHom _ halfTurn)
    fun _ _ => reflect_commutes.zpow_zpow _ _

def diffeos : Subgroup (Equiv.Perm Circle) where
  carrier := {f | ContMDiff circleModel circleModel ∞ f ∧ ContMDiff circleModel circleModel ∞ f.symm}
  mul_mem' a b := ⟨a.1.comp b.1, b.2.comp a.2⟩
  one_mem' := ⟨contMDiff_id, contMDiff_id⟩
  inv_mem' a := a.symm

lemma reflect_mem : reflect ∈ diffeos :=
  ⟨contMDiff_inv circleModel ∞, contMDiff_inv circleModel ∞⟩

lemma halfTurn_mem : halfTurn ∈ diffeos :=
  ⟨contMDiff_mul_left, contMDiff_mul_left⟩

lemma actionA_smooth : Smooth circleModel actionA :=
  fun _ => (zpow_mem reflect_mem _).1

lemma actionB_smooth : Smooth circleModel actionB :=
  fun _ => (mul_mem (zpow_mem reflect_mem _) (zpow_mem halfTurn_mem _)).1

lemma actions_same : SameActionInvariants actionA actionB actionA_smooth actionB_smooth := by
  intro g
  apply invariants_of_homotopy
  let a : ℝ := (g.2.toAdd : ℤ) * Real.pi
  let r : C(Circle, Circle) := ⟨actionA g, (actionA_smooth g).continuous⟩
  refine ⟨⟨fun z => r (Circle.exp (z.1 * a) * z.2), by fun_prop⟩, fun x => ?_, fun x => ?_⟩
  · change r (Circle.exp (0 * a) * x) = r x
    simp
  · change r (Circle.exp (1 * a) * x) = r ((halfTurn ^ g.2.toAdd) x)
    rw [one_mul, Circle.exp_intCast_mul]
    exact congrArg (fun e : Equiv.Perm Circle => r (e x))
      (map_zpow (MulAction.toPermHom Circle Circle) _ _)

lemma no_equivariant_section (f : C(Plane, Circle))
    (hx : ∀ y : ℝ, f (2 * Real.pi, y) = (f (0, y))⁻¹)
    (hy : ∀ x : ℝ, f (x, 2 * Real.pi) = Circle.exp Real.pi * f (x, 0)) : False := by
  obtain ⟨a, ha⟩ := Circle.exp_surjective (f (0, 0))
  obtain ⟨l, ⟨_, hl⟩, _⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    f (0, 0) a ha
  have hl' (z : Plane) : Circle.exp (l z) = f z := congrFun hl z
  let A (y : ℝ) := l (2 * Real.pi, y) + l (0, y)
  let B (x : ℝ) := l (x, 2 * Real.pi) - l (x, 0)
  have ha (y : ℝ) : Circle.exp (A y) = 1 := by
    simp only [A, Circle.exp_add, hl', hx, inv_mul_cancel]
  have hb (x : ℝ) : Circle.exp (B x) = Circle.exp Real.pi := by
    simp only [B, Circle.exp_sub, hl', hy, mul_div_cancel_right]
  have hA := Circle.isCoveringMap_exp.const_of_comp (g := A) (by fun_prop)
    (fun y z => (ha y).trans (ha z).symm) 0 (2 * Real.pi)
  have hB := Circle.isCoveringMap_exp.const_of_comp (g := B) (by fun_prop)
    (fun y z => (hb y).trans (hb z).symm) 0 (2 * Real.pi)
  have hBzero : B 0 = 0 := by dsimp only [A, B] at hA hB ⊢; linarith
  exact Circle.exp_pi_ne_one (by simpa [hBzero] using (hb 0).symm)

def deckX : Deck := (.ofAdd 1, 1)
def deckY : Deck := (1, .ofAdd 1)

lemma no_equivalence : ¬ Equivalent (U := Plane) actionA actionB := by
  rintro ⟨F, _, hF, _⟩
  let f : C(Plane, Circle) := ⟨fun z => F (z, 1), by fun_prop⟩
  have eqv (g : Deck) (z : Plane) : f (g • z) = actionB g (f z) := by
    have h : actionA g 1 = 1 := Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self
      (f := reflect) (inv_one (G := Circle)) _
    change F (g • z, 1) = actionB g (F (z, 1))
    rw [← hF g z 1, h]
  apply no_equivariant_section f
  · intro y
    have ha : deckX • ((0 : ℝ), y) = (2 * Real.pi, y) := by
      change ((1 : ℤ) * (2 * Real.pi) + (0 : ℝ), (0 : ℤ) * (2 * Real.pi) + y) = _
      simp
    have hb : actionB deckX = reflect := by
      change reflect ^ (1 : ℤ) * halfTurn ^ (0 : ℤ) = _
      simp
    rw [← ha, eqv, hb]
    rfl
  · intro x
    have ha : deckY • (x, (0 : ℝ)) = (x, 2 * Real.pi) := by
      change ((0 : ℤ) * (2 * Real.pi) + x, (1 : ℤ) * (2 * Real.pi) + (0 : ℝ)) = _
      simp
    have hb : actionB deckY = halfTurn := by
      change reflect ^ (0 : ℤ) * halfTurn ^ (1 : ℤ) = _
      simp
    rw [← ha, eqv, hb]
    rfl

end
end OMA.P_mo_287708

open OMA.P_mo_287708 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_287708.main) := by
  intro h
  exact no_equivalence ((h (circleModel.prod circleModel) circleModel covering
    covering_isQuotient).2 actionA actionB actionA_smooth actionB_smooth actions_same)
