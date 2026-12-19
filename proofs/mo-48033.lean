import OMAStatements.S_mo_48033

/-
Crux. For every vector space U over the field K of two elements and every
X, Y, J : U →ₗ[K] U, if J is injective, J ∘ₗ X = X ∘ₗ J,
J ∘ₗ Y = Y ∘ₗ J, and X ∘ₗ Y ≠ 0, then
J ∘ₗ (X + Y + X ∘ₗ Y) ≠ (X + Y) ∘ₗ J.
In the counterexample U is the tensor square of the regular square-zero
module with basis e, f and action N e = f, N f = 0. The maps X and Y
apply N on the first and second factors, respectively.
-/

open CategoryTheory MonoidalCategory OMA.S_mo_48033
open scoped TensorProduct

namespace OMA.Counter48033

universe u

private abbrev K := ULift.{u} (ZMod 2)
private abbrev Q (c : K.{u}) := QuadraticAlgebra K.{u} 0 c

private abbrev q (c : K.{u}) : Q c := QuadraticAlgebra.omega

private theorem q_mul (c : K.{u}) : q c * q c = c • q c := by
  simpa only [zero_smul, zero_add] using
    (QuadraticAlgebra.omega_mul_omega_eq_add (R := K.{u}) (a := 0) (b := c))

private theorem add_self_char_two {M : Type u} [AddCommGroup M] [Module K.{u} M]
    (x : M) : x + x = 0 := by
  rw [← two_smul K.{u}, CharP.ofNat_eq_zero (R := K.{u}) (p := 2), zero_smul]

private def eps (c : K.{u}) : Q c →ₐ[K.{u}] K.{u} :=
  QuadraticAlgebra.lift ⟨0, by simp⟩

@[simp] private theorem eps_q (c : K.{u}) : eps c (q c) = 0 := by
  simp [eps, q]

private noncomputable def delta (c : K.{u}) : Q c →ₐ[K.{u}] (Q c ⊗[K.{u}] Q c) :=
  QuadraticAlgebra.lift ⟨q c ⊗ₜ[K.{u}] 1 + 1 ⊗ₜ[K.{u}] q c, by
    let L : Q c ⊗[K.{u}] Q c := q c ⊗ₜ[K.{u}] 1
    let R : Q c ⊗[K.{u}] Q c := 1 ⊗ₜ[K.{u}] q c
    have hL : L * L = c • L := by
      simp [L, Algebra.TensorProduct.tmul_mul_tmul, q_mul, TensorProduct.smul_tmul']
    have hR : R * R = c • R := by
      simp [R, Algebra.TensorProduct.tmul_mul_tmul, q_mul, TensorProduct.tmul_smul]
    change (L + R) * (L + R) = 0 • 1 + c • (L + R)
    calc
      (L + R) * (L + R) = L * L + R * R + (L * R + L * R) := by ring
      _ = 0 • 1 + c • (L + R) := by
        rw [add_self_char_two, hL, hR, smul_add, zero_smul, zero_add, add_zero]⟩

@[simp] private theorem delta_q (c : K.{u}) :
    delta c (q c) = q c ⊗ₜ[K.{u}] 1 + 1 ⊗ₜ[K.{u}] q c := by
  change (0 : K.{u}) • (1 : Q c ⊗[K.{u}] Q c) +
    (1 : K.{u}) • (q c ⊗ₜ[K.{u}] 1 + 1 ⊗ₜ[K.{u}] q c) = _
  rw [zero_smul, zero_add, one_smul]

private noncomputable instance (c : K.{u}) : Bialgebra K.{u} (Q c) :=
  Bialgebra.ofAlgHom (delta c) (eps c)
    (by
      apply QuadraticAlgebra.algHom_ext
      simp [Algebra.TensorProduct.one_def, TensorProduct.add_tmul, TensorProduct.tmul_add, add_assoc])
    (by
      apply QuadraticAlgebra.algHom_ext
      simp)
    (by
      apply QuadraticAlgebra.algHom_ext
      simp)

private noncomputable instance (c : K.{u}) : HopfAlgebra K.{u} (Q c) :=
  HopfAlgebra.ofAlgHom (.id K.{u} (Q c))
    (by
      apply QuadraticAlgebra.algHom_ext
      change (Algebra.TensorProduct.lift (AlgHom.id K.{u} (Q c)) (AlgHom.id K.{u} (Q c))
          (fun x y => Commute.all x y) : Q c ⊗[K.{u}] Q c →ₐ[K.{u}] Q c) (delta c (q c)) =
        algebraMap K.{u} (Q c) (eps c (q c))
      rw [delta_q, eps_q, map_add, map_zero]
      change q c * 1 + 1 * q c = 0
      rw [mul_one, one_mul, add_self_char_two])
    (by
      apply QuadraticAlgebra.algHom_ext
      change (Algebra.TensorProduct.lift (AlgHom.id K.{u} (Q c)) (AlgHom.id K.{u} (Q c))
          (fun x y => Commute.all x y) : Q c ⊗[K.{u}] Q c →ₐ[K.{u}] Q c) (delta c (q c)) =
        algebraMap K.{u} (Q c) (eps c (q c))
      rw [delta_q, eps_q, map_add, map_zero]
      change q c * 1 + 1 * q c = 0
      rw [mul_one, one_mul, add_self_char_two])

private noncomputable abbrev group (c : K.{u}) : CommHopfAlgCat.{u} K.{u} :=
  CommHopfAlgCat.of K.{u} (Q c)

@[simp] private theorem comul_q (c : K.{u}) :
    Coalgebra.comul (R := K.{u}) (A := Q c) (q c) = q c ⊗ₜ[K.{u}] 1 + 1 ⊗ₜ[K.{u}] q c :=
  delta_q c

@[simp] private theorem counit_q (c : K.{u}) :
    Coalgebra.counit (R := K.{u}) (A := Q c) (q c) = 0 :=
  eps_q c

private theorem q_ne_zero (c : K.{u}) : q c ≠ 0 := by
  intro h
  exact one_ne_zero (congrArg QuadraticAlgebra.im h)

private theorem groups_distinct : ¬ Nonempty (group.{u} 0 ≅ group.{u} 1) := by
  rintro ⟨i⟩
  let f := CommHopfAlgCat.ofIso i
  let z : Q 1 := f (q 0)
  have hz : z * z = 0 := by
    change f (q 0) * f (q 0) = 0
    rw [← map_mul, q_mul, zero_smul, map_zero]
  have hre : z.re = 0 := by
    have h := congrArg QuadraticAlgebra.re hz
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_zero, zero_mul, add_zero] at h
    exact (mul_eq_zero.mp h).elim id id
  have him : z.im = 0 := by
    have h := congrArg QuadraticAlgebra.im hz
    simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_zero, hre, zero_mul, mul_zero,
      add_zero, one_mul, zero_add] at h
    exact (mul_eq_zero.mp h).elim id id
  have hz0 : z = 0 := QuadraticAlgebra.ext hre him
  exact q_ne_zero 0 (f.injective (hz0.trans (map_zero f).symm))

private def coord (c : K.{u}) : Q c →ₗ[K.{u}] K.{u} where
  toFun := QuadraticAlgebra.im
  map_add' := QuadraticAlgebra.im_add
  map_smul' := QuadraticAlgebra.im_smul

@[simp] private theorem coord_q (c : K.{u}) : coord c (q c) = 1 := rfl

@[simp] private theorem coord_one (c : K.{u}) : coord c 1 = 0 := rfl

private noncomputable def extract {U W : Type u} [AddCommGroup U] [Module K.{u} U]
    [AddCommGroup W] [Module K.{u} W] (p : W →ₗ[K.{u}] K.{u}) : U ⊗[K.{u}] W →ₗ[K.{u}] U :=
  (TensorProduct.rid K.{u} U).toLinearMap ∘ₗ p.lTensor U

@[simp] private theorem extract_tmul {U W : Type u} [AddCommGroup U] [Module K.{u} U]
    [AddCommGroup W] [Module K.{u} W] (p : W →ₗ[K.{u}] K.{u}) (v : U) (w : W) :
    extract p (v ⊗ₜ[K.{u}] w) = p w • v := by simp [extract]

private theorem decompose {U : Type u} [AddCommGroup U] [Module K.{u} U] {c : K.{u}}
    (t : U ⊗[K.{u}] Q c) :
    t = extract (eps c).toLinearMap t ⊗ₜ[K.{u}] (1 : Q c) + extract (coord c) t ⊗ₜ[K.{u}] q c := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul v a =>
    have ha : a = (eps c a) • (1 : Q c) + coord c a • q c := by
      have he : eps c a = a.re := by simp [eps, smul_eq_mul]
      rw [he]
      change a = a.re • (1 : Q c) + a.im • q c
      rw [← Algebra.algebraMap_eq_smul_one, ← QuadraticAlgebra.mk_eq_add_smul_omega]
    conv_lhs => rw [ha]
    simp only [TensorProduct.tmul_add, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
      extract_tmul, AlgHom.toLinearMap_apply]
  | add t s ht hs =>
    simp only [map_add, TensorProduct.add_tmul]
    rw [add_add_add_comm, ← ht, ← hs]

private noncomputable def coactFrom {U : Type u} [AddCommGroup U] [Module K.{u} U]
    (c : K.{u}) (N : U →ₗ[K.{u}] U) : U →ₗ[K.{u}] U ⊗[K.{u}] Q c :=
  (TensorProduct.mk K.{u} U (Q c)).flip 1 +
    (TensorProduct.mk K.{u} U (Q c)).flip (q c) ∘ₗ N

@[simp] private theorem coactFrom_apply {U : Type u} [AddCommGroup U] [Module K.{u} U]
    (c : K.{u}) (N : U →ₗ[K.{u}] U) (v : U) :
    coactFrom c N v = v ⊗ₜ[K.{u}] (1 : Q c) + N v ⊗ₜ[K.{u}] q c := rfl

private theorem coassoc_iff {U : Type u} [AddCommGroup U] [Module K.{u} U]
    (c : K.{u}) (N : U →ₗ[K.{u}] U) :
    (TensorProduct.assoc K.{u} U (Q c) (Q c)).toLinearMap ∘ₗ
        (coactFrom c N).rTensor (Q c) ∘ₗ coactFrom c N =
      (Coalgebra.comul (R := K.{u}) (A := Q c)).lTensor U ∘ₗ coactFrom c N
      ↔ N ∘ₗ N = 0 := by
  let T := U ⊗[K.{u}] (Q c ⊗[K.{u}] Q c)
  let left : U →ₗ[K.{u}] T := (TensorProduct.assoc K.{u} U (Q c) (Q c)).toLinearMap ∘ₗ
    (coactFrom c N).rTensor (Q c) ∘ₗ coactFrom c N
  let right : U →ₗ[K.{u}] T :=
    (Coalgebra.comul (R := K.{u}) (A := Q c)).lTensor U ∘ₗ coactFrom c N
  let extra (v : U) : T := N (N v) ⊗ₜ[K.{u}] (q c ⊗ₜ[K.{u}] q c)
  change left = right ↔ _
  have h (v : U) : left v = right v + extra v := by
    change (TensorProduct.assoc K.{u} U (Q c) (Q c))
        ((coactFrom c N).rTensor (Q c) (coactFrom c N v)) =
      (show T from (Coalgebra.comul (R := K.{u}) (A := Q c)).lTensor U (coactFrom c N v)) +
        (show T from N (N v) ⊗ₜ[K.{u}] (q c ⊗ₜ[K.{u}] q c))
    simp only [coactFrom_apply, map_add, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
      TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.assoc_tmul, comul_q,
      Bialgebra.comul_one, Algebra.TensorProduct.one_def]
    abel
  constructor
  · intro eq
    apply LinearMap.ext
    intro v
    have hz : extra v = 0 := by
      apply add_left_cancel (a := right v)
      rw [← h, eq, add_zero]
    let p : Q c ⊗[K.{u}] Q c →ₗ[K.{u}] K.{u} := extract (coord c) ∘ₗ (coord c).rTensor (Q c)
    have hp : p (q c ⊗ₜ[K.{u}] q c) = 1 := by
      change extract (coord c) ((coord c).rTensor (Q c) (q c ⊗ₜ[K.{u}] q c)) = 1
      rw [LinearMap.rTensor_tmul, extract_tmul, coord_q, one_smul]
    have hv := congrArg (extract (U := U) p) hz
    change extract p (N (N v) ⊗ₜ[K.{u}] (q c ⊗ₜ[K.{u}] q c)) = extract p 0 at hv
    rw [extract_tmul, hp, one_smul, map_zero] at hv
    exact hv
  · intro hz
    apply LinearMap.ext
    intro v
    have hv : N (N v) = 0 := LinearMap.congr_fun hz v
    rw [h]
    change right v + (N (N v) ⊗ₜ[K.{u}] (q c ⊗ₜ[K.{u}] q c)) = right v
    rw [hv, TensorProduct.zero_tmul, add_zero]

private noncomputable def act {c : K.{u}} (V : RationalRep (group.{u} c)) : V.V →ₗ[K.{u}] V.V :=
  extract (coord c) ∘ₗ V.coact

private theorem coact_eq {c : K.{u}} (V : RationalRep (group.{u} c)) :
    V.coact = coactFrom c (act V) := by
  apply LinearMap.ext
  intro v
  have hv : extract (eps c).toLinearMap (V.coact v) = v :=
    LinearMap.congr_fun V.counit v
  rw [coactFrom_apply]
  simpa only [hv, act, LinearMap.comp_apply] using decompose (V.coact v)

private theorem act_square {c : K.{u}} (V : RationalRep (group.{u} c)) :
    act V ∘ₗ act V = 0 := by
  apply (coassoc_iff c (act V)).mp
  rw [← coact_eq V]
  exact V.coassoc

private noncomputable abbrev mkRep (c : K.{u}) (V : ModuleCat.{u} K.{u}) (hV : Module.Finite K.{u} V)
    (N : V →ₗ[K.{u}] V) (hN : N ∘ₗ N = 0) : RationalRep (group.{u} c) where
  V := V
  finite := hV
  coact := coactFrom c N
  coassoc := (coassoc_iff c N).mpr hN
  counit := by
    apply LinearMap.ext
    intro v
    change ((TensorProduct.rid K.{u} V).toLinearMap ∘ₗ
      (Coalgebra.counit (R := K.{u}) (A := Q c)).lTensor V ∘ₗ coactFrom c N) v = v
    simp only [LinearMap.comp_apply, coactFrom_apply, map_add, LinearMap.lTensor_tmul,
      counit_q, Bialgebra.counit_one, LinearEquiv.coe_coe, TensorProduct.rid_tmul,
      one_smul, zero_smul, add_zero]

@[simp] private theorem act_mkRep (c : K.{u}) (V : ModuleCat.{u} K.{u}) (hV : Module.Finite K.{u} V)
    (N : V →ₗ[K.{u}] V) (hN : N ∘ₗ N = 0) : act (mkRep c V hV N hN) = N := by
  apply LinearMap.ext
  intro v
  change extract (coord c) (coactFrom c N v) = N v
  simp

private theorem intertwines {c : K.{u}} {V W : RationalRep (group.{u} c)} (f : V.V →ₗ[K.{u}] W.V) :
    f.rTensor (group.{u} c) ∘ₗ V.coact = W.coact ∘ₗ f ↔
      f ∘ₗ act V = act W ∘ₗ f := by
  constructor
  · intro h
    apply LinearMap.ext
    intro v
    have hv := LinearMap.congr_fun h v
    have hz : f (act V v) = act W (f v) := by
      simp only [LinearMap.comp_apply] at hv
      rw [coact_eq V, coact_eq W] at hv
      simpa using congrArg (extract (U := W.V) (coord c)) hv
    exact hz
  · intro h
    apply LinearMap.ext
    intro v
    have hv : f (act V v) = act W (f v) := LinearMap.congr_fun h v
    simp only [LinearMap.comp_apply, coact_eq V, coact_eq W, coactFrom_apply, map_add,
      LinearMap.rTensor_tmul, hv]

private noncomputable abbrev switchObj (d : K.{u}) {c : K.{u}} (V : RationalRep (group.{u} c)) :
    RationalRep (group.{u} d) :=
  mkRep d V.V V.finite (act V) (act_square V)

private theorem switch_intertwines {c d : K.{u}} {V W : RationalRep (group.{u} c)} (f : V ⟶ W) :
    (f.val.hom).rTensor (group.{u} d) ∘ₗ (switchObj d V).coact =
      (switchObj d W).coact ∘ₗ f.val.hom := by
  apply (intertwines (V := switchObj d V) (W := switchObj d W) f.val.hom).mpr
  rw [act_mkRep, act_mkRep]
  exact (intertwines (V := V) (W := W) f.val.hom).mp f.property

private noncomputable abbrev switch (c d : K.{u}) : RationalRep (group.{u} c) ⥤ RationalRep (group.{u} d) where
  obj V := switchObj d V
  map f := ⟨f.val, switch_intertwines f⟩
  map_id _ := Subtype.ext rfl
  map_comp _ _ := Subtype.ext rfl

@[simp] private theorem act_switch {c d : K.{u}} (V : RationalRep (group.{u} c)) :
    act ((switch c d).obj V) = act V :=
  act_mkRep d V.V V.finite (act V) (act_square V)

private noncomputable def backIso {c d : K.{u}} (V : RationalRep (group.{u} c)) :
    V ≅ (switch d c).obj ((switch c d).obj V) :=
  liftRepIso (Iso.refl V.V) (by
    change LinearMap.id.rTensor (group.{u} c) ∘ₗ V.coact =
      coactFrom c (act ((switch c d).obj V)) ∘ₗ LinearMap.id
    rw [LinearMap.rTensor_id, LinearMap.id_comp, LinearMap.comp_id, act_switch, coact_eq V])

private noncomputable abbrev equiv : RationalRep (group.{u} 0) ≌ RationalRep (group.{u} 1) :=
  CategoryTheory.Equivalence.mk (switch 0 1) (switch 1 0)
    (NatIso.ofComponents (fun V => backIso (d := 1) V) (by
      intro V W f
      apply Subtype.ext
      exact (Category.comp_id f.val).trans (Category.id_comp f.val).symm))
    (NatIso.ofComponents (fun V => (backIso (d := 0) V).symm) (by
      intro V W f
      apply Subtype.ext
      exact (Category.comp_id f.val).trans (Category.id_comp f.val).symm))

private theorem trivial_preserved :
    Nonempty (equiv.functor.obj (trivial (group.{u} 0)) ≅ trivial (group.{u} 1)) := by
  refine ⟨liftRepIso (Iso.refl (ModuleCat.of K.{u} K.{u})) ?_⟩
  refine (intertwines (c := 1) _).mpr ?_
  have h (c : K.{u}) : act (trivial (group.{u} c)) = 0 := by
    apply LinearMap.ext
    intro v
    change extract (coord c) (v ⊗ₜ[K.{u}] (1 : Q c)) = 0
    simp
  change LinearMap.id ∘ₗ act ((switch 0 1).obj (trivial (group.{u} 0))) =
    act (trivial (group.{u} 1)) ∘ₗ LinearMap.id
  rw [LinearMap.id_comp, LinearMap.comp_id, act_switch, h, h] <;> rfl

private theorem group_unipotent : ProUnipotent (group.{u} 0) := by
  intro V hV
  let := hV
  obtain ⟨v, hv⟩ := exists_ne (0 : V.V)
  have hfixed (w : V.V) (hw : act V w = 0) : V.coact w = w ⊗ₜ[K.{u}] (1 : group.{u} 0) := by
    rw [coact_eq V, coactFrom_apply, hw, TensorProduct.zero_tmul, add_zero]
  by_cases hn : act V v = 0
  · exact ⟨v, hv, hfixed v hn⟩
  · exact ⟨act V v, hn, hfixed _ (LinearMap.congr_fun (act_square V) v)⟩

private theorem no_tensorator {U : Type u} [AddCommGroup U] [Module K.{u} U]
    (X Y J : U →ₗ[K.{u}] U) (hJ : Function.Injective J)
    (hX : J ∘ₗ X = X ∘ₗ J) (hY : J ∘ₗ Y = Y ∘ₗ J) (hXY : X ∘ₗ Y ≠ 0) :
    J ∘ₗ (X + Y + X ∘ₗ Y) ≠ (X + Y) ∘ₗ J := by
  intro h
  apply hXY
  apply LinearMap.ext
  intro v
  have hx : J (X v) = X (J v) := LinearMap.congr_fun hX v
  have hy : J (Y v) = Y (J v) := LinearMap.congr_fun hY v
  have hv := LinearMap.congr_fun h v
  simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add, hx, hy] at hv
  apply hJ
  rw [LinearMap.zero_apply, map_zero]
  exact add_left_cancel (hv.trans (add_zero _).symm)

@[simp] private theorem combine_tmul {c : K.{u}} (V W : ModuleCat.{u} K.{u})
    (v : V) (w : W) (a b : Q c) :
    combine (Q c) V W ((v ⊗ₜ[K.{u}] a) ⊗ₜ[K.{u}] (w ⊗ₜ[K.{u}] b)) =
      (v ⊗ₜ[K.{u}] w) ⊗ₜ[K.{u}] (a * b) := by simp [combine]

private theorem act_tensor {c : K.{u}} (V W : RationalRep (group.{u} c)) :
    act (c := c) (tensorRep V W) = (act V).rTensor W.V + (act W).lTensor V.V +
      c • TensorProduct.map (act V) (act W) := by
  change extract (coord c) ∘ₗ combine (Q c) V.V W.V ∘ₗ
    TensorProduct.map V.coact W.coact = _
  apply TensorProduct.ext'
  intro v w
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, coact_eq V, coact_eq W,
    coactFrom_apply, TensorProduct.add_tmul, TensorProduct.tmul_add, map_add,
    combine_tmul, one_mul, mul_one, q_mul, extract_tmul, coord_one, coord_q,
    LinearMap.map_smul, smul_eq_mul, zero_smul, one_smul, zero_add, add_zero, LinearMap.add_apply,
    LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, LinearMap.smul_apply]
  abel

private abbrev M := ModuleCat.of K.{u} (K.{u} × K.{u})

private def N : M.{u} →ₗ[K.{u}] M.{u} := (LinearMap.inr K.{u} K.{u} K.{u}) ∘ₗ (LinearMap.fst K.{u} K.{u} K.{u})

private theorem N_sq : N.{u} ∘ₗ N.{u} = 0 := by
  apply LinearMap.ext
  intro v
  rfl

private noncomputable abbrev reg : RationalRep (group.{u} 0) :=
  mkRep 0 M.{u} (inferInstanceAs (Module.Finite K.{u} (K.{u} × K.{u}))) N.{u} N_sq

private noncomputable def nEnd : reg.{u} ⟶ reg.{u} :=
  ⟨ModuleCat.ofHom N.{u}, by
    refine (intertwines (V := reg.{u}) (W := reg.{u}) N.{u}).mpr ?_
    rw [act_mkRep]⟩

private theorem not_braided : ¬ Nonempty (equiv.{u}).functor.Braided := by
  rintro ⟨b⟩
  letI : (equiv.{u}).functor.Braided := b
  let F := (equiv.{u}).functor
  let A := F.obj reg.{u} ⊗ F.obj reg.{u}
  let B := F.obj (reg.{u} ⊗ reg.{u})
  let i : A ≅ B := Functor.Monoidal.μIso (equiv.{u}).functor reg.{u} reg.{u}
  let J : (M.{u} ⊗[K.{u}] M.{u}) →ₗ[K.{u}] (M.{u} ⊗[K.{u}] M.{u}) := i.hom.val.hom
  have hj : Function.Injective J := by
    have hi : i.inv.val.hom ∘ₗ J = LinearMap.id :=
      congrArg (fun f : A ⟶ A => f.val.hom) i.hom_inv_id
    exact Function.LeftInverse.injective (fun v => LinearMap.congr_fun hi v)
  let X := N.rTensor M.{u}
  let Y := N.lTensor M.{u}
  have hx : J ∘ₗ X = X ∘ₗ J :=
    congrArg (fun f : A ⟶ B => f.val.hom)
      (Functor.LaxMonoidal.μ_natural (equiv.{u}).functor nEnd.{u} (𝟙 reg.{u}))
  have hy : J ∘ₗ Y = Y ∘ₗ J :=
    congrArg (fun f : A ⟶ B => f.val.hom)
      (Functor.LaxMonoidal.μ_natural (equiv.{u}).functor (𝟙 reg.{u}) nEnd.{u})
  have hxy : X ∘ₗ Y ≠ 0 := by
    intro hz
    let v : M.{u} := (1, 0)
    let p : M.{u} ⊗[K.{u}] M.{u} →ₗ[K.{u}] K.{u} := extract (LinearMap.snd K.{u} K.{u} K.{u}) ∘ₗ
      (LinearMap.snd K.{u} K.{u} K.{u}).rTensor M.{u}
    have hp := congrArg p (LinearMap.congr_fun hz (v ⊗ₜ[K.{u}] v))
    change p ((X ∘ₗ Y) (v ⊗ₜ[K.{u}] v)) = p 0 at hp
    have hone : p ((X ∘ₗ Y) (v ⊗ₜ[K.{u}] v)) = 1 := by
      change extract (LinearMap.snd K.{u} K.{u} K.{u})
        ((LinearMap.snd K.{u} K.{u} K.{u}).rTensor M.{u}
          (((0, 1) : M.{u}) ⊗ₜ[K.{u}] ((0, 1) : M.{u}))) = 1
      rw [LinearMap.rTensor_tmul, extract_tmul]
      exact one_smul K.{u} (1 : K.{u})
    exact one_ne_zero (hone.symm.trans (hp.trans (map_zero p)))
  have hmap : TensorProduct.map N.{u} N.{u} = X ∘ₗ Y := by
    apply TensorProduct.ext'
    intro v w
    rfl
  apply no_tensorator X Y J hj hx hy hxy
  have h := (intertwines (V := A) (W := B) i.hom.val.hom).mp i.hom.property
  change J ∘ₗ act (tensorRep ((switch 0 1).obj reg.{u}) ((switch 0 1).obj reg.{u})) =
    act ((switch 0 1).obj (tensorRep reg.{u} reg.{u})) ∘ₗ J at h
  simp only [act_switch, act_tensor, act_mkRep, hmap] at h
  change J ∘ₗ (X + Y + (1 : K.{u}) • (X ∘ₗ Y)) =
    (X + Y + (0 : K.{u}) • (X ∘ₗ Y)) ∘ₗ J at h
  rw [one_smul, zero_smul, add_zero] at h
  exact h

end OMA.Counter48033

open OMA.Counter48033 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_48033.main) := by
  intro h
  exact groups_distinct (@h K inferInstance (group 0) (group 1)
    equiv trivial_preserved not_braided group_unipotent)
