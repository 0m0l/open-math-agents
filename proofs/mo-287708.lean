import OMAStatements.S_mo_287708

open CategoryTheory AlgebraicTopology Set
open scoped ContDiff Manifold Topology Topology.Homotopy unitInterval

namespace OMA.P_mo_287708

open OMA.S_mo_287708

noncomputable section

lemma invariants_of_homotopy {X : Type} [TopologicalSpace X] {f g : C(X, X)}
    (H : f.Homotopy g) : SameInvariants f g := by
  have H' : TopCat.Homotopy (TopCat.ofHom f) (TopCat.ofHom g) := H
  refine ⟨?_, ?_, ?_⟩
  · intro x
    refine ⟨⟨⟨fun t => H (t, x), H.continuous.comp
      (continuous_id.prodMk continuous_const)⟩, H.apply_zero x, H.apply_one x⟩, ?_⟩
    intro n q
    let Q : C((Fin n → I), X) := q.val
    refine ⟨⟨fun z => H (z.1, Q z.2), H.continuous.comp
      (continuous_fst.prodMk (Q.continuous.comp continuous_snd))⟩,
      fun y => H.apply_zero _, fun y => H.apply_one _, ?_⟩
    intro t y hy
    change H (t, Q y) = H (t, x)
    rw [q.property y hy]
  · intro R n
    exact H'.congr_homologyMap_singularChainComplexFunctor R n
  · intro R n
    exact (((preadditiveYoneda (C := AddCommGrpCat)).obj R).mapHomotopy
      (H'.singularChainComplexFunctorObjMap (AddCommGrpCat.of ℤ)).op).homologyMap_eq n

abbrev Lattice := AddSubgroup.zmultiples (2 * Real.pi)
abbrev Deck := Multiplicative (Lattice × Lattice)
abbrev Plane := ℝ × ℝ

instance planeAddAction : AddAction (Lattice × Lattice) Plane where
  vadd g x := (g.1 +ᵥ x.1, g.2 +ᵥ x.2)
  zero_vadd x := Prod.ext (zero_vadd Lattice x.1) (zero_vadd Lattice x.2)
  add_vadd g h x := Prod.ext (add_vadd g.1 h.1 x.1) (add_vadd g.2 h.2 x.2)

def covering : Plane → Circle × Circle := Prod.map Circle.exp Circle.exp

lemma covering_isQuotient : IsQuotientCoveringMap covering Deck := by
  apply IsAddQuotientCoveringMap.toMultiplicative
  let h := Circle.isAddQuotientCoveringMap_exp
  refine ⟨(h.isOpenQuotientMap.prodMap h.isOpenQuotientMap).isQuotientMap, ⟨?_⟩, ?_, ?_⟩
  · intro g
    change Continuous (fun x : Plane => ((g.1 : ℝ) + x.1, (g.2 : ℝ) + x.2))
    fun_prop
  · intro x y
    change (Circle.exp x.1, Circle.exp x.2) = (Circle.exp y.1, Circle.exp y.2) ↔ _
    constructor
    · intro he
      obtain ⟨k, hk⟩ := h.apply_eq_iff_mem_orbit.mp (congrArg Prod.fst he)
      obtain ⟨l, hl⟩ := h.apply_eq_iff_mem_orbit.mp (congrArg Prod.snd he)
      exact ⟨(k, l), Prod.ext hk hl⟩
    · rintro ⟨⟨k, l⟩, rfl⟩
      exact Prod.ext (h.map_vadd k) (h.map_vadd l)
  · intro x
    obtain ⟨A, hA, hdA⟩ := h.disjoint x.1
    obtain ⟨B, hB, hdB⟩ := h.disjoint x.2
    refine ⟨A ×ˢ B, prod_mem_nhds hA hB, fun g hg => ?_⟩
    obtain ⟨_, ⟨y, hy, rfl⟩, hz⟩ := hg
    exact Prod.ext (hdA g.1 ⟨_, ⟨y.1, hy.1, rfl⟩, hz.1⟩)
      (hdB g.2 ⟨_, ⟨y.2, hy.2, rfl⟩, hz.2⟩)

def latticeLift (n : ℤ) : Lattice :=
  ⟨(n : ℝ) * (2 * Real.pi), AddSubgroup.intCast_mul_mem_zmultiples _ _⟩

def intToLattice : ℤ →+ Lattice where
  toFun := latticeLift
  map_zero' := by ext; simp [latticeLift]
  map_add' n m := by ext; simp [latticeLift, add_mul]

def latticeIndex : Lattice ≃+ ℤ :=
  (AddEquiv.ofBijective intToLattice (by
    constructor
    · intro a b h
      have he := congrArg Subtype.val h
      change (a : ℝ) * (2 * Real.pi) = (b : ℝ) * (2 * Real.pi) at he
      exact_mod_cast (mul_right_cancel₀ (by positivity : (2 * Real.pi) ≠ 0) he)
    · rintro ⟨a, ha⟩
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp ha
      exact ⟨k, Subtype.ext (by simpa [intToLattice, latticeLift, zsmul_eq_mul] using hk)⟩)).symm

lemma latticeIndex_lift (n : ℤ) : latticeIndex (latticeLift n) = n :=
  latticeIndex.apply_symm_apply n

abbrev circleModel := 𝓡 1

def reflect : Equiv.Perm Circle :=
  ⟨Inv.inv, Inv.inv, inv_inv, inv_inv⟩

def halfTurn : Equiv.Perm Circle := Equiv.mulLeft (Circle.exp Real.pi)

lemma halfTurn_inverse_scalar : (Circle.exp Real.pi)⁻¹ = Circle.exp Real.pi := by
  rw [← Circle.exp_neg]
  exact Circle.exp_eq_exp.mpr ⟨-1, by push_cast; ring⟩

lemma reflect_commutes : Commute reflect halfTurn := by
  change reflect * halfTurn = halfTurn * reflect
  apply Equiv.ext
  intro z
  change (Circle.exp Real.pi * z)⁻¹ = Circle.exp Real.pi * z⁻¹
  rw [mul_inv_rev, halfTurn_inverse_scalar, mul_comm]

def actionA : Deck →* Equiv.Perm Circle where
  toFun g := reflect ^ latticeIndex g.toAdd.1
  map_one' := by change reflect ^ latticeIndex 0 = 1; simp
  map_mul' g h := by
    change reflect ^ latticeIndex (g.toAdd.1 + h.toAdd.1) = _
    rw [map_add, zpow_add]

def actionB : Deck →* Equiv.Perm Circle where
  toFun g := reflect ^ latticeIndex g.toAdd.1 * halfTurn ^ latticeIndex g.toAdd.2
  map_one' := by change reflect ^ latticeIndex 0 * halfTurn ^ latticeIndex 0 = 1; simp
  map_mul' g h := by
    change reflect ^ latticeIndex (g.toAdd.1 + h.toAdd.1) *
      halfTurn ^ latticeIndex (g.toAdd.2 + h.toAdd.2) =
      (reflect ^ latticeIndex g.toAdd.1 * halfTurn ^ latticeIndex g.toAdd.2) *
      (reflect ^ latticeIndex h.toAdd.1 * halfTurn ^ latticeIndex h.toAdd.2)
    simp only [map_add, zpow_add]
    exact (reflect_commutes.zpow_zpow _ _).mul_mul_mul_comm _ _

lemma smooth_perm_mul {f g : Equiv.Perm Circle}
    (hf : ContMDiff circleModel circleModel ∞ (f : Circle → Circle))
    (hg : ContMDiff circleModel circleModel ∞ (g : Circle → Circle)) :
    ContMDiff circleModel circleModel ∞ ((f * g : Equiv.Perm Circle) : Circle → Circle) :=
  hf.comp hg

lemma smooth_perm_pow {f : Equiv.Perm Circle}
    (hf : ContMDiff circleModel circleModel ∞ (f : Circle → Circle)) (n : ℕ) :
    ContMDiff circleModel circleModel ∞ ((f ^ n : Equiv.Perm Circle) : Circle → Circle) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact (contMDiff_id : ContMDiff circleModel circleModel ∞ (id : Circle → Circle))
  | succ n ih => rw [pow_succ]; exact smooth_perm_mul ih hf

lemma smooth_perm_zpow {f : Equiv.Perm Circle}
    (hf : ContMDiff circleModel circleModel ∞ (f : Circle → Circle))
    (hi : ContMDiff circleModel circleModel ∞ ((f⁻¹ : Equiv.Perm Circle) : Circle → Circle))
    (n : ℤ) : ContMDiff circleModel circleModel ∞ ((f ^ n : Equiv.Perm Circle) : Circle → Circle) := by
  cases n with
  | ofNat n => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using smooth_perm_pow hf n
  | negSucc n => simpa only [zpow_negSucc, inv_pow] using smooth_perm_pow hi (n + 1)

lemma reflect_smooth (n : ℤ) :
    ContMDiff circleModel circleModel ∞ ((reflect ^ n : Equiv.Perm Circle) : Circle → Circle) :=
  smooth_perm_zpow (f := reflect) (contMDiff_inv circleModel ∞)
    (contMDiff_inv circleModel ∞) n

lemma halfTurn_pow (n : ℤ) (x : Circle) :
    (halfTurn ^ n : Equiv.Perm Circle) x = Circle.exp ((n : ℝ) * Real.pi) * x := by
  rw [Circle.exp_intCast_mul]
  let rep : Circle →* Equiv.Perm Circle :=
    ⟨⟨Equiv.mulLeft, Equiv.ext (fun z => one_mul z)⟩,
      fun a b => Equiv.ext (fun z => mul_assoc a b z)⟩
  exact congrArg (fun e : Equiv.Perm Circle => e x) (map_zpow rep (Circle.exp Real.pi) n).symm

lemma actionA_smooth : Smooth circleModel actionA :=
  fun g => reflect_smooth (latticeIndex g.toAdd.1)

lemma actionB_smooth : Smooth circleModel actionB := by
  intro g
  refine smooth_perm_mul (reflect_smooth _) ?_
  convert (contMDiff_const.mul contMDiff_id :
    ContMDiff circleModel circleModel ∞ (fun x : Circle =>
      Circle.exp ((latticeIndex g.toAdd.2 : ℤ) * Real.pi) * x)) using 1
  exact funext (halfTurn_pow _)

lemma actions_same : SameActionInvariants actionA actionB actionA_smooth actionB_smooth := by
  intro g
  apply invariants_of_homotopy
  let a : ℝ := (latticeIndex g.toAdd.2 : ℤ) * Real.pi
  let r : C(Circle, Circle) := ⟨actionA g, (actionA_smooth g).continuous⟩
  refine ⟨⟨fun z => r (Circle.exp ((z.1 : ℝ) * a) * z.2), ?_⟩, ?_, ?_⟩
  · exact r.continuous.comp (continuous_mul.comp
      ((Circle.exp.continuous.comp (continuous_subtype_val.comp continuous_fst |>.mul
        continuous_const)).prodMk continuous_snd))
  · intro x
    change r (Circle.exp ((0 : ℝ) * a) * x) = _
    simp [r]
  · intro x
    change r (Circle.exp ((1 : ℝ) * a) * x) = actionB g x
    rw [one_mul]
    change (reflect ^ latticeIndex g.toAdd.1 : Equiv.Perm Circle)
      (Circle.exp a * x) =
      (reflect ^ latticeIndex g.toAdd.1 : Equiv.Perm Circle)
        ((halfTurn ^ latticeIndex g.toAdd.2 : Equiv.Perm Circle) x)
    rw [halfTurn_pow]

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
    dsimp only [A]
    rw [Circle.exp_add, hl', hl', hx, inv_mul_cancel]
  have hb (x : ℝ) : Circle.exp (B x) = Circle.exp Real.pi := by
    dsimp only [B]
    rw [sub_eq_add_neg, Circle.exp_add, Circle.exp_neg, hl', hl', hy, mul_inv_cancel_right]
  have hA := Circle.isCoveringMap_exp.const_of_comp (g := A)
    ((l.continuous.comp (continuous_const.prodMk continuous_id)).add
      (l.continuous.comp (continuous_const.prodMk continuous_id)))
    (fun y z => (ha y).trans (ha z).symm) 0 (2 * Real.pi)
  have hB := Circle.isCoveringMap_exp.const_of_comp (g := B)
    ((l.continuous.comp (continuous_id.prodMk continuous_const)).sub
      (l.continuous.comp (continuous_id.prodMk continuous_const)))
    (fun y z => (hb y).trans (hb z).symm) 0 (2 * Real.pi)
  have hBzero : B 0 = 0 := by dsimp only [A, B] at hA hB ⊢; linarith
  exact Circle.exp_pi_ne_one (by simpa [hBzero, Circle.exp_zero] using (hb 0).symm)

def deckX : Deck := Multiplicative.ofAdd (latticeLift 1, 0)
def deckY : Deck := Multiplicative.ofAdd (0, latticeLift 1)

lemma no_equivalence : ¬ Equivalent (U := Plane) actionA actionB := by
  rintro ⟨F, _, hF, _⟩
  let f : C(Plane, Circle) := ⟨fun z => F (z, 1),
    F.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have eqv (g : Deck) (z : Plane) : f (g • z) = actionB g (f z) := by
    have h : actionA g 1 = 1 := Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self
      (f := reflect) (inv_one (G := Circle)) _
    change F (g • z, 1) = actionB g (F (z, 1))
    have he := hF g z 1
    rwa [h] at he
  have hx (y : ℝ) : f (2 * Real.pi, y) = (f (0, y))⁻¹ := by
    have ha : deckX • ((0 : ℝ), y) = (2 * Real.pi, y) := by
      change ((1 : ℤ) * (2 * Real.pi) + (0 : ℝ), (0 : ℝ) + y) = _
      simp
    have hb : actionB deckX = reflect := by
      change reflect ^ latticeIndex (latticeLift 1) * halfTurn ^ latticeIndex 0 = reflect
      simp [latticeIndex_lift]
    change f (2 * Real.pi, y) = reflect (f (0, y))
    simpa only [ha, hb] using eqv deckX (0, y)
  have hy (x : ℝ) : f (x, 2 * Real.pi) = Circle.exp Real.pi * f (x, 0) := by
    have ha : deckY • (x, (0 : ℝ)) = (x, 2 * Real.pi) := by
      change ((0 : ℝ) + x, (1 : ℤ) * (2 * Real.pi) + (0 : ℝ)) = _
      simp
    have hb : actionB deckY = halfTurn := by
      change reflect ^ latticeIndex 0 * halfTurn ^ latticeIndex (latticeLift 1) = halfTurn
      simp [latticeIndex_lift]
    change f (x, 2 * Real.pi) = halfTurn (f (x, 0))
    simpa only [ha, hb] using eqv deckY (x, 0)
  exact no_equivariant_section f hx hy

end
end OMA.P_mo_287708

open OMA.P_mo_287708 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_287708.main) := by
  intro h
  exact no_equivalence ((h (circleModel.prod circleModel) circleModel covering
    covering_isQuotient).2 actionA actionB actionA_smooth actionB_smooth actions_same)
