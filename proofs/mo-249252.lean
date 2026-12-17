import OMAStatements.S_mo_249252
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.WithConv
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace OMA.S_mo_249252_Proof

open CategoryTheory CategoryTheory.Abelian

/- The first six coordinates represent the basis $1,x,y,z,p,q$ of an algebra $B$.
Its nonzero products among the last five basis vectors are $x^2=zx=p$ and
$yx=y^2=z^2=q$. The other six coordinates represent the dual basis.
The algebra below is the trivial extension $B \ltimes B^*$. -/
private abbrev A := WithConv (Fin 12 → ℚ)

private def unit : A := .toConv ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def mul (a b : A) : A :=
  let c := a.ofConv
  let d := b.ofConv
  .toConv ![
    c 0 * d 0,
    c 0 * d 1 + c 1 * d 0,
    c 0 * d 2 + c 2 * d 0,
    c 0 * d 3 + c 3 * d 0,
    c 0 * d 4 + c 4 * d 0 + (c 1 + c 3) * d 1,
    c 0 * d 5 + c 5 * d 0 + c 2 * (d 1 + d 2) + c 3 * d 3,
    c 0 * d 6 + c 1 * d 7 + c 2 * d 8 + c 3 * d 9 + c 4 * d 10 + c 5 * d 11 +
      (c 6 * d 0 + c 7 * d 1 + c 8 * d 2 + c 9 * d 3 + c 10 * d 4 + c 11 * d 5),
    c 0 * d 7 + c 1 * d 10 + c 7 * d 0 + c 10 * (d 1 + d 3) + c 11 * d 2,
    c 0 * d 8 + (c 1 + c 2) * d 11 + c 8 * d 0 + c 11 * d 2,
    c 0 * d 9 + c 1 * d 10 + c 3 * d 11 + c 9 * d 0 + c 11 * d 3,
    c 0 * d 10 + c 10 * d 0,
    c 0 * d 11 + c 11 * d 0]

private instance : Ring A where
  __ := (inferInstance : AddCommGroup A)
  one := unit
  mul := mul
  mul_assoc a b c := by
    apply WithConv.ofConv_injective
    funext i
    change (mul (mul a b) c).ofConv i = (mul a (mul b c)).ofConv i
    fin_cases i <;> simp [mul] <;> ring
  one_mul a := by
    apply WithConv.ofConv_injective
    funext i
    change (mul unit a).ofConv i = a.ofConv i
    fin_cases i <;> simp [mul, unit]
  mul_one a := by
    apply WithConv.ofConv_injective
    funext i
    change (mul a unit).ofConv i = a.ofConv i
    fin_cases i <;> simp [mul, unit]
  zero_mul a := by
    apply WithConv.ofConv_injective
    funext i
    change (mul 0 a).ofConv i = 0
    fin_cases i <;> simp [mul]
  mul_zero a := by
    apply WithConv.ofConv_injective
    funext i
    change (mul a 0).ofConv i = 0
    fin_cases i <;> simp [mul]
  left_distrib a b c := by
    apply WithConv.ofConv_injective
    funext i
    change (mul a (b + c)).ofConv i = ((mul a b) + (mul a c)).ofConv i
    fin_cases i <;> simp [mul, Pi.add_apply] <;> ring
  right_distrib a b c := by
    apply WithConv.ofConv_injective
    funext i
    change (mul (a + b) c).ofConv i = ((mul a c) + (mul b c)).ofConv i
    fin_cases i <;> simp [mul, Pi.add_apply] <;> ring

private lemma mul_eq (a b : A) : a * b = mul a b := rfl
private lemma one_eq : (1 : A) = unit := rfl

private instance : Algebra ℚ A :=
  Algebra.ofModule
    (by
      intro c a b
      apply WithConv.ofConv_injective
      funext i
      fin_cases i <;> simp [mul_eq, mul, Pi.smul_apply, smul_eq_mul] <;> ring)
    (by
      intro c a b
      apply WithConv.ofConv_injective
      funext i
      fin_cases i <;> simp [mul_eq, mul, Pi.smul_apply, smul_eq_mul] <;> ring)

private instance : Module.Finite ℚ A :=
  Module.Finite.of_surjective (WithConv.linearEquiv ℚ (Fin 12 → ℚ)).symm.toLinearMap
    (WithConv.linearEquiv ℚ (Fin 12 → ℚ)).symm.surjective

private lemma nilpotent_of_scalar_zero {a : A} (ha : a.ofConv 0 = 0) : IsNilpotent a := by
  refine ⟨6, ?_⟩
  have hc : ∀ i : Fin 6, (a ^ 3).ofConv (Fin.castLE (by decide : 6 ≤ 12) i) = 0 := by
    intro i
    fin_cases i <;> simp [pow_succ, one_eq, mul_eq, mul, unit, ha]
  have h0 : (a ^ 3).ofConv 0 = 0 := hc 0
  have h1 : (a ^ 3).ofConv 1 = 0 := hc 1
  have h2 : (a ^ 3).ofConv 2 = 0 := hc 2
  have h3 : (a ^ 3).ofConv 3 = 0 := hc 3
  have h4 : (a ^ 3).ofConv 4 = 0 := hc 4
  have h5 : (a ^ 3).ofConv 5 = 0 := hc 5
  rw [show (6 : ℕ) = 3 + 3 by decide, pow_add]
  apply WithConv.ofConv_injective
  funext i
  fin_cases i <;> simp [mul_eq, mul, h0, h1, h2, h3, h4, h5]

private lemma scalar_algebraMap (c : ℚ) : (algebraMap ℚ A c).ofConv 0 = c := by
  rw [Algebra.algebraMap_eq_smul_one, WithConv.ofConv_smul, one_eq]
  simp [unit]

private lemma isUnit_of_scalar_ne_zero {a : A} (ha : a.ofConv 0 ≠ 0) : IsUnit a := by
  let c := algebraMap ℚ A (a.ofConv 0)
  have hc : IsUnit c := (isUnit_iff_ne_zero.mpr ha).map (algebraMap ℚ A)
  have hn : IsNilpotent (a - c) := nilpotent_of_scalar_zero (by
    simp [c, Pi.sub_apply, scalar_algebraMap])
  have hcomm : Commute (a - c) c := (Algebra.commutes (a.ofConv 0) (a - c)).symm
  simpa only [add_sub_cancel] using hn.isUnit_add_left_of_commute hc hcomm

private instance : IsLocalRing A where
  isUnit_or_isUnit_of_add_one {a b} h := by
    by_cases ha : a.ofConv 0 = 0
    · have h₀ := congrArg (fun c : A => c.ofConv 0) h
      have hb : b.ofConv 0 = 1 := by simpa [Pi.add_apply, one_eq, unit, ha] using h₀
      exact Or.inr (isUnit_of_scalar_ne_zero (hb.trans_ne one_ne_zero))
    · exact Or.inl (isUnit_of_scalar_ne_zero ha)

private def basisVector (i : Fin 12) : A := .toConv (Pi.single i 1)

private lemma sum_basisVector (a : A) :
    (∑ i : Fin 12, a.ofConv i • basisVector i) = a := by
  apply WithConv.ofConv_injective
  funext j
  simp [basisVector, WithConv.ofConv_sum, Finset.sum_apply, Pi.smul_apply, Pi.single_apply,
    smul_eq_mul, mul_ite]

private lemma dual_coord (i : Fin 12) (a : A) :
    (basisVector i * a).ofConv 6 = a.ofConv (i + 6) := by
  fin_cases i <;> simp [mul_eq, mul, basisVector]

private lemma pairing_ext {a b : A}
    (h : ∀ c : A, (c * a).ofConv 6 = (c * b).ofConv 6) : a = b := by
  apply WithConv.ofConv_injective
  funext i
  have hi := h (basisVector (i + 6))
  rw [dual_coord, dual_coord, add_assoc] at hi
  simpa using hi

/-- The coefficient of the dual of the unit gives a nondegenerate pairing,
so a linear extension of this coefficient determines a module-linear extension. -/
private lemma selfInjective : Module.Injective A A where
  out X Y _ _ _ _ f hf g := by
    let : Module ℚ X := Module.compHom X (algebraMap ℚ A)
    let : Module ℚ Y := Module.compHom Y (algebraMap ℚ A)
    let : IsScalarTower ℚ A X := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    let : IsScalarTower ℚ A Y := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    obtain ⟨l, hl⟩ := (f.restrictScalars ℚ).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr hf)
    let trace : A →ₗ[ℚ] ℚ :=
      (LinearMap.proj 6).comp (WithConv.linearEquiv ℚ (Fin 12 → ℚ)).toLinearMap
    let h : Y →ₗ[ℚ] ℚ := trace.comp ((g.restrictScalars ℚ).comp l)
    have h_ext (x : X) : h (f x) = (g x).ofConv 6 := by
      have hlx : l (f x) = x := DFunLike.congr_fun hl x
      change trace (g (l (f x))) = _
      rw [hlx]
      rfl
    let F (y : Y) : A := .toConv (fun i => h (basisVector (i + 6) • y))
    have h_pair (a : A) (y : Y) : (a * F y).ofConv 6 = h (a • y) := by
      calc
        (a * F y).ofConv 6 = ∑ i : Fin 12, a.ofConv i * h (basisVector i • y) := by
          simp [mul_eq, mul, F, Fin.sum_univ_succ]
          ring
        _ = h ((∑ i : Fin 12, a.ofConv i • basisVector i) • y) := by
          rw [Finset.sum_smul, map_sum]
          simp only [smul_assoc, map_smul, smul_eq_mul]
        _ = h (a • y) := by rw [sum_basisVector]
    refine ⟨{ toFun := F, map_add' := ?_, map_smul' := ?_ }, ?_⟩
    · intro y z
      apply WithConv.ofConv_injective
      funext i
      simp [F, Pi.add_apply, smul_add]
    · intro r y
      apply pairing_ext
      intro a
      change (a * F (r • y)).ofConv 6 = (a * (r * F y)).ofConv 6
      rw [← mul_assoc, h_pair, h_pair, mul_smul]
    · intro x
      apply pairing_ext
      intro a
      change (a * F (f x)).ofConv 6 = (a * g x).ofConv 6
      rw [h_pair, ← f.map_smul, h_ext, g.map_smul]
      rfl

private def x : A := .toConv ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def xSubZ : A := .toConv ![0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0]
private def dualQ : A := .toConv ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

private abbrev J : Submodule A A := LinearMap.range (LinearMap.mulRight A x)
private abbrev M := A ⧸ J

private lemma mem_J {a : A} : a ∈ J ↔
    a.ofConv 0 = 0 ∧ a.ofConv 2 = 0 ∧ a.ofConv 3 = 0 ∧ a.ofConv 8 = 0 ∧
    a.ofConv 9 = 0 ∧ a.ofConv 10 = 0 ∧ a.ofConv 11 = 0 := by
  change (∃ b : A, b * x = a) ↔ _
  constructor
  · rintro ⟨b, rfl⟩
    simp [mul_eq, mul, x]
  · rintro ⟨h0, h2, h3, h8, h9, h10, h11⟩
    refine ⟨.toConv ![a.ofConv 1, a.ofConv 4, a.ofConv 5, 0, 0, 0, 0, a.ofConv 6, 0, 0,
      a.ofConv 7, 0], ?_⟩
    apply WithConv.ofConv_injective
    funext i
    fin_cases i <;> simp [mul_eq, mul, x, h0, h2, h3, h8, h9, h10, h11]

private lemma mkQ_zero {a : A} : J.mkQ a = 0 ↔ a ∈ J := by
  rw [← LinearMap.mem_ker, Submodule.ker_mkQ]

private instance : Module.Finite A M := Module.Finite.of_surjective J.mkQ J.mkQ_surjective

private def xInJ : J := ⟨x, ⟨1, by simp⟩⟩

private lemma xSubZ_mul_x : xSubZ * x = 0 := by
  apply WithConv.ofConv_injective
  funext i
  fin_cases i <;> simp [mul_eq, mul, xSubZ, x]

private lemma dualQ_mul_x : dualQ * x = 0 := by
  apply WithConv.ofConv_injective
  funext i
  fin_cases i <;> simp [mul_eq, mul, dualQ, x]

/-- The common kernel of the actions of $x-z$ and $q^*$ on $A/Ax$
is contained in the image of the action of $x$. -/
private lemma exists_smul_of_annihilated {m : M}
    (hv : xSubZ • m = 0) (hw : dualQ • m = 0) : ∃ n : M, x • n = m := by
  obtain ⟨a, rfl⟩ := J.mkQ_surjective m
  rw [← map_smul] at hv hw
  change J.mkQ (xSubZ * a) = 0 at hv
  change J.mkQ (dualQ * a) = 0 at hw
  obtain ⟨_, _, hv3, hv8, hv9, _, _⟩ := mem_J.mp (mkQ_zero.mp hv)
  obtain ⟨_, _, _, hw8, hw9, _, _⟩ := mem_J.mp (mkQ_zero.mp hw)
  have h0 : a.ofConv 0 = 0 := by simpa [mul_eq, mul, xSubZ] using hv3
  have h11 : a.ofConv 11 = 0 := by simpa [mul_eq, mul, xSubZ] using hv8
  have h10 : a.ofConv 10 = 0 := by simpa [mul_eq, mul, xSubZ, h11] using hv9
  have h2 : a.ofConv 2 = 0 := by simpa [mul_eq, mul, dualQ] using hw8
  have h3 : a.ofConv 3 = 0 := by simpa [mul_eq, mul, dualQ] using hw9
  let b : A := .toConv ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, a.ofConv 9, a.ofConv 8]
  refine ⟨J.mkQ b, ?_⟩
  rw [← map_smul, ← sub_eq_zero, ← map_sub, mkQ_zero, mem_J]
  change ((x * b - a).ofConv 0 = 0 ∧ _)
  simp [mul_eq, mul, x, b, Pi.sub_apply, h0, h2, h3, h10, h11]

/-- Every homomorphism from the left ideal $Ax$ to $A/Ax$ extends to $A$. -/
private lemma extends_to_A (f : J →ₗ[A] M) : ∃ g : A →ₗ[A] M, g.comp J.subtype = f := by
  have hann (a : A) (ha : a * x = 0) : a • f xInJ = 0 := by
    have hz : a • xInJ = 0 := Subtype.ext ha
    rw [← map_smul, hz, map_zero]
  obtain ⟨m, hm⟩ := exists_smul_of_annihilated (hann xSubZ xSubZ_mul_x) (hann dualQ dualQ_mul_x)
  refine ⟨LinearMap.toSpanSingleton A M m, ?_⟩
  ext j
  obtain ⟨a, ha⟩ : ∃ a : A, a * x = j.val := j.property
  have hj : a • xInJ = j := Subtype.ext ha
  change j.val • m = f j
  rw [← hj, map_smul, ← hm]
  exact mul_smul a x m

private lemma not_projective : ¬ Module.Projective A M := by
  intro h
  obtain ⟨s, hs⟩ := J.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr J.mkQ_surjective)
  let m := J.mkQ 1
  have hproj : J.mkQ (s m) = m := DFunLike.congr_fun hs m
  have hJ : s m - 1 ∈ J := mkQ_zero.mp (by rw [map_sub, hproj, sub_self])
  have h0 : (s m).ofConv 0 = 1 := by
    simpa [one_eq, unit, Pi.sub_apply, sub_eq_zero] using (mem_J.mp hJ).1
  have hx : x • m = 0 := by
    rw [← map_smul, smul_eq_mul, mul_one, mkQ_zero]
    exact xInJ.property
  have hz : x * s m = 0 := by rw [← smul_eq_mul, ← map_smul, hx, map_zero]
  have h1 := congrArg (fun a : A => a.ofConv 1) hz
  simp [mul_eq, mul, x, h0] at h1

private abbrev S : ShortComplex (ModuleCat A) :=
  ModuleCat.shortComplexOfCompEqZero J.subtype J.mkQ (by
    ext j
    exact mkQ_zero.mpr j.property)

private lemma shortExact : S.ShortExact :=
  ModuleCat.shortComplex_shortExact S
    (fun a => by
      change J.mkQ a = 0 ↔ ∃ j : J, j.val = a
      rw [mkQ_zero]
      exact ⟨fun h => ⟨⟨a, h⟩, rfl⟩, fun ⟨j, h⟩ => h ▸ j.property⟩)
    Subtype.val_injective J.mkQ_surjective

private lemma selfExt :
    letI : HasExt.{0} (ModuleCat.{0} A) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} A)
    Subsingleton (Ext.{0} (ModuleCat.of A M) (ModuleCat.of A M) 1) := by
  let : HasExt.{0} (ModuleCat.{0} A) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} A)
  apply subsingleton_of_forall_eq 0
  intro e
  have hzero : (Ext.mk₀ S.g).comp e (zero_add 1) = 0 :=
    Ext.eq_zero_of_projective (n := 0) _
  obtain ⟨y, rfl⟩ := Ext.contravariant_sequence_exact₃ (Y := ModuleCat.of A M)
    shortExact e hzero (n₀ := 0) (add_zero 1)
  obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective S.X₁ (ModuleCat.of A M)).surjective y
  obtain ⟨g, hg⟩ := extends_to_A f.hom
  have hf : S.f ≫ ModuleCat.ofHom g = f := ModuleCat.hom_injective hg
  rw [← hf, ← Ext.mk₀_comp_mk₀, shortExact.extClass_comp_assoc]

end OMA.S_mo_249252_Proof

open OMA.S_mo_249252_Proof in
theorem OMA.solution : type_of% @OMA.S_mo_249252.main := by
  exact ⟨ℚ, inferInstance, A, inferInstance, inferInstance, inferInstance, inferInstance,
    selfInjective, M, inferInstance, inferInstance, inferInstance, not_projective, selfExt⟩
