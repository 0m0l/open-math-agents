import OMAStatements.S_mo_403667
import Mathlib

open TensorProduct

namespace OMA_mo_403667_proof

section ParityAndSkewDual

private noncomputable def parityAlg (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] :
    ExteriorAlgebra S (KaehlerDifferential R S) →ₐ[S] ExteriorAlgebra S (KaehlerDifferential R S) :=
  ExteriorAlgebra.lift S ⟨-ExteriorAlgebra.ι S, fun m => by change (-ExteriorAlgebra.ι S m) * (-ExteriorAlgebra.ι S m) = 0; rw [neg_mul_neg, ExteriorAlgebra.ι_sq_zero]⟩

private lemma parityAlg_ι {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (m : KaehlerDifferential R S) :
    parityAlg R S (ExteriorAlgebra.ι S m) = -ExteriorAlgebra.ι S m := by
  simp [parityAlg]

private lemma parityAlg_algebraMap {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (s : S) :
    parityAlg R S (algebraMap S _ s) = algebraMap S _ s :=
  (parityAlg R S).commutes s

private lemma parityAlg_involutive {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (x : ExteriorAlgebra S (KaehlerDifferential R S)) :
    parityAlg R S (parityAlg R S x) = x := by
  have hcomp : (parityAlg R S).comp (parityAlg R S) = AlgHom.id S _ := by
    apply ExteriorAlgebra.hom_ext
    ext m
    simp [parityAlg_ι]
  exact congrArg (fun f => f x) hcomp

private lemma ι_mul_ι_anticomm {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (a b : KaehlerDifferential R S) :
    ExteriorAlgebra.ι S a * ExteriorAlgebra.ι S b +
      ExteriorAlgebra.ι S b * ExteriorAlgebra.ι S a = 0 := by
  have h := ExteriorAlgebra.ι_sq_zero (R := S) (a + b)
  rw [map_add, mul_add, add_mul, add_mul, ExteriorAlgebra.ι_sq_zero, ExteriorAlgebra.ι_sq_zero,
    zero_add, add_zero] at h
  rw [add_comm] at h
  exact h

private lemma ι_mul_parity_comm {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (a : KaehlerDifferential R S) (y : ExteriorAlgebra S (KaehlerDifferential R S)) :
    ExteriorAlgebra.ι S a * y = parityAlg R S y * ExteriorAlgebra.ι S a := by
  induction y using ExteriorAlgebra.induction with
  | algebraMap s =>
    rw [parityAlg_algebraMap, Algebra.commutes]
  | ι m =>
    rw [parityAlg_ι, neg_mul]
    exact eq_neg_of_add_eq_zero_left (ι_mul_ι_anticomm a m)
  | mul x y ihx ihy =>
    rw [← mul_assoc, ihx, mul_assoc, ihy, ← mul_assoc, map_mul]
  | add x y ihx ihy =>
    rw [mul_add, ihx, ihy, map_add, add_mul]

private lemma ι_mul_ι_mul_comm {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (a b c : KaehlerDifferential R S) :
    ExteriorAlgebra.ι S a * (ExteriorAlgebra.ι S b * ExteriorAlgebra.ι S c) =
      (ExteriorAlgebra.ι S b * ExteriorAlgebra.ι S c) * ExteriorAlgebra.ι S a := by
  rw [ι_mul_parity_comm, map_mul, parityAlg_ι, parityAlg_ι, neg_mul_neg]

private structure SkewDual (A : Type u) [Ring A] (α : A →+* A) where
  fst : A
  snd : A

private lemma SkewDual.ext {A : Type u} [Ring A] {α : A →+* A} {x y : SkewDual A α}
    (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y := by
  cases x; cases y; congr

private instance {A : Type u} [Ring A] {α : A →+* A} : Zero (SkewDual A α) := ⟨⟨0, 0⟩⟩
private instance {A : Type u} [Ring A] {α : A →+* A} : One (SkewDual A α) := ⟨⟨1, 0⟩⟩
private instance {A : Type u} [Ring A] {α : A →+* A} : Add (SkewDual A α) :=
  ⟨fun x y => ⟨x.fst + y.fst, x.snd + y.snd⟩⟩
private instance {A : Type u} [Ring A] {α : A →+* A} : Neg (SkewDual A α) :=
  ⟨fun x => ⟨-x.fst, -x.snd⟩⟩
private instance {A : Type u} [Ring A] {α : A →+* A} : Sub (SkewDual A α) :=
  ⟨fun x y => ⟨x.fst - y.fst, x.snd - y.snd⟩⟩
private instance {A : Type u} [Ring A] {α : A →+* A} : Mul (SkewDual A α) :=
  ⟨fun x y => ⟨x.fst * y.fst, α x.fst * y.snd + x.snd * y.fst⟩⟩
private instance {A : Type u} [Ring A] {α : A →+* A} : SMul ℕ (SkewDual A α) :=
  ⟨fun n x => ⟨n • x.fst, n • x.snd⟩⟩
private instance {A : Type u} [Ring A] {α : A →+* A} : SMul ℤ (SkewDual A α) :=
  ⟨fun n x => ⟨n • x.fst, n • x.snd⟩⟩
private instance {A : Type u} [Ring A] {α : A →+* A} : NatCast (SkewDual A α) :=
  ⟨fun n => ⟨n, 0⟩⟩
private instance {A : Type u} [Ring A] {α : A →+* A} : IntCast (SkewDual A α) :=
  ⟨fun n => ⟨n, 0⟩⟩

private instance instRingSkewDual {A : Type u} [Ring A] {α : A →+* A} : Ring (SkewDual A α) where
  add_assoc _ _ _ := SkewDual.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := SkewDual.ext (zero_add _) (zero_add _)
  add_zero _ := SkewDual.ext (add_zero _) (add_zero _)
  nsmul n x := n • x
  nsmul_zero _ := SkewDual.ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ _ _ := SkewDual.ext (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul n x := n • x
  zsmul_zero' _ := SkewDual.ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n x := SkewDual.ext (SubNegMonoid.zsmul_succ' n x.fst) (SubNegMonoid.zsmul_succ' n x.snd)
  zsmul_neg' n x := SkewDual.ext (SubNegMonoid.zsmul_neg' n x.fst) (SubNegMonoid.zsmul_neg' n x.snd)
  sub_eq_add_neg _ _ := SkewDual.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  neg_add_cancel _ := SkewDual.ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := SkewDual.ext (add_comm _ _) (add_comm _ _)
  left_distrib a b c := SkewDual.ext (mul_add _ _ _) (by
    change α a.fst * (b.snd + c.snd) + a.snd * (b.fst + c.fst) =
      (α a.fst * b.snd + a.snd * b.fst) + (α a.fst * c.snd + a.snd * c.fst)
    rw [mul_add, mul_add]; abel)
  right_distrib a b c := SkewDual.ext (add_mul _ _ _) (by
    change α (a.fst + b.fst) * c.snd + (a.snd + b.snd) * c.fst =
      (α a.fst * c.snd + a.snd * c.fst) + (α b.fst * c.snd + b.snd * c.fst)
    rw [map_add, add_mul, add_mul]; abel)
  zero_mul a := SkewDual.ext (zero_mul _) (by change α 0 * a.snd + 0 * a.fst = 0; simp)
  mul_zero a := SkewDual.ext (mul_zero _) (by change α a.fst * 0 + a.snd * 0 = 0; simp)
  mul_assoc a b c := SkewDual.ext (mul_assoc _ _ _) (by
    change α (a.fst * b.fst) * c.snd + (α a.fst * b.snd + a.snd * b.fst) * c.fst =
      α a.fst * (α b.fst * c.snd + b.snd * c.fst) + a.snd * (b.fst * c.fst)
    rw [map_mul, mul_add, add_mul, mul_assoc, mul_assoc, mul_assoc]; abel)
  one_mul a := SkewDual.ext (one_mul _) (by change α 1 * a.snd + 0 * a.fst = a.snd; simp)
  mul_one a := SkewDual.ext (mul_one _) (by change α a.fst * 0 + a.snd * 1 = a.snd; simp)
  natCast_zero := SkewDual.ext Nat.cast_zero rfl
  natCast_succ n := SkewDual.ext (Nat.cast_succ n) (add_zero 0).symm
  intCast_ofNat n := SkewDual.ext (Int.cast_natCast n) rfl
  intCast_negSucc n := SkewDual.ext (Int.cast_negSucc n) neg_zero.symm

private noncomputable def d1Pre (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] :
    (S →₀ S) →ₗ[R] ExteriorAlgebra S (KaehlerDifferential R S) :=
  Finsupp.lsum R fun b : S =>
    (LinearMap.mulRight R (ExteriorAlgebra.ι S (KaehlerDifferential.D R S b))).comp
      (((ExteriorAlgebra.ι S (M := KaehlerDifferential R S)).restrictScalars R).comp
        (KaehlerDifferential.D R S).toLinearMap)

private lemma d1Pre_single {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] (b a : S) :
    d1Pre R S (Finsupp.single b a) =
      ExteriorAlgebra.ι S (KaehlerDifferential.D R S a) *
        ExteriorAlgebra.ι S (KaehlerDifferential.D R S b) := by
  simp [d1Pre]

private lemma d1Pre_smul {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (c : S) (y : S →₀ S) :
    d1Pre R S (c • y) =
      ExteriorAlgebra.ι S (KaehlerDifferential.D R S c) *
        ExteriorAlgebra.ι S (Finsupp.linearCombination S (KaehlerDifferential.D R S) y) +
      c • d1Pre R S y := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add y₁ y₂ h1 h2 =>
    rw [smul_add, map_add, map_add, map_add, map_add, mul_add, smul_add, h1, h2]; abel
  | single b a =>
    rw [Finsupp.smul_single, smul_eq_mul, d1Pre_single, d1Pre_single,
      Finsupp.linearCombination_single, Derivation.leibniz, map_add, map_smul, map_smul,
      add_mul, smul_mul_assoc, smul_mul_assoc, map_smul, mul_smul_comm]
    abel

private lemma d1Pre_ker {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] :
    (KaehlerDifferential.kerTotal R S).restrictScalars R ≤ LinearMap.ker (d1Pre R S) := by
  intro x hx
  rw [LinearMap.mem_ker]
  change x ∈ KaehlerDifferential.kerTotal R S at hx
  unfold KaehlerDifferential.kerTotal at hx
  induction hx using Submodule.span_induction with
  | mem g hg =>
    rcases hg with (⟨⟨a, b⟩, rfl⟩ | ⟨⟨a, b⟩, rfl⟩) | ⟨r, rfl⟩
    · simp [map_sub, map_add, d1Pre_single, (KaehlerDifferential.D R S).map_add]
    · simp only [map_sub, map_add, d1Pre_single, Derivation.map_one_eq_zero, map_zero, zero_mul, sub_zero]
      rw [ι_mul_ι_anticomm (KaehlerDifferential.D R S a) (KaehlerDifferential.D R S b)]
    · simp [d1Pre_single, Derivation.map_algebraMap]
  | zero => simp
  | add x y _ _ ihx ihy => rw [map_add, ihx, ihy, add_zero]
  | smul c x hx ih =>
    have hlin0 : Finsupp.linearCombination S (KaehlerDifferential.D R S) x = 0 := by
      rw [← LinearMap.mem_ker, KaehlerDifferential.kerTotal_eq]; exact hx
    rw [d1Pre_smul c x, hlin0, map_zero, mul_zero, zero_add, ih, smul_zero]

private noncomputable def d1Map (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] :
    KaehlerDifferential R S →ₗ[R] ExteriorAlgebra S (KaehlerDifferential R S) :=
  (((KaehlerDifferential.kerTotal R S).restrictScalars R).liftQ (d1Pre R S) d1Pre_ker).comp
    ((KaehlerDifferential.quotKerTotalEquiv R S).symm.restrictScalars R).toLinearMap

private lemma d1Lift_mk {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] (y : S →₀ S) :
    ((KaehlerDifferential.kerTotal R S).restrictScalars R).liftQ (d1Pre R S) d1Pre_ker
      (Submodule.Quotient.mk (p := KaehlerDifferential.kerTotal R S) y) = d1Pre R S y := rfl

private lemma d1Map_smul_D {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] (a b : S) :
    d1Map R S (a • KaehlerDifferential.D R S b) =
      ExteriorAlgebra.ι S (KaehlerDifferential.D R S a) *
        ExteriorAlgebra.ι S (KaehlerDifferential.D R S b) := by
  have heq : (KaehlerDifferential.quotKerTotalEquiv R S).symm (a • KaehlerDifferential.D R S b) =
      Submodule.Quotient.mk (Finsupp.single b a) := by
    apply (KaehlerDifferential.quotKerTotalEquiv R S).injective
    rw [LinearEquiv.apply_symm_apply]
    simp [KaehlerDifferential.quotKerTotalEquiv]
  change (Submodule.liftQ _ (d1Pre R S) d1Pre_ker)
    ((KaehlerDifferential.quotKerTotalEquiv R S).symm (a • KaehlerDifferential.D R S b)) = _
  rw [heq, d1Lift_mk, d1Pre_single]

private lemma d1Map_D {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] (b : S) :
    d1Map R S (KaehlerDifferential.D R S b) = 0 := by
  have := d1Map_smul_D (R := R) (S := S) 1 b
  simpa [Derivation.map_one_eq_zero] using this

private lemma d1Map_smul {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (s : S) (ω : KaehlerDifferential R S) :
    d1Map R S (s • ω) =
      ExteriorAlgebra.ι S (KaehlerDifferential.D R S s) * ExteriorAlgebra.ι S ω +
        s • d1Map R S ω := by
  obtain ⟨y, hy⟩ := Submodule.mkQ_surjective (KaehlerDifferential.kerTotal R S)
    ((KaehlerDifferential.quotKerTotalEquiv R S).symm ω)
  have hω : ω = Finsupp.linearCombination S (KaehlerDifferential.D R S) y := by
    have := congrArg (KaehlerDifferential.quotKerTotalEquiv R S) hy
    rw [LinearEquiv.apply_symm_apply] at this
    simpa [KaehlerDifferential.quotKerTotalEquiv] using this.symm
  have hsω : (KaehlerDifferential.quotKerTotalEquiv R S).symm (s • ω) =
      Submodule.Quotient.mk (s • y) := by
    rw [map_smul, ← hy]; rfl
  change (Submodule.liftQ _ (d1Pre R S) d1Pre_ker)
      ((KaehlerDifferential.quotKerTotalEquiv R S).symm (s • ω)) =
    ExteriorAlgebra.ι S (KaehlerDifferential.D R S s) * ExteriorAlgebra.ι S ω +
      s • (Submodule.liftQ _ (d1Pre R S) d1Pre_ker)
        ((KaehlerDifferential.quotKerTotalEquiv R S).symm ω)
  rw [hsω, ← hy, Submodule.mkQ_apply, d1Lift_mk, d1Lift_mk, d1Pre_smul, hω]

private lemma d1Map_comm_ι {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (ω η : KaehlerDifferential R S) :
    ExteriorAlgebra.ι S η * d1Map R S ω = d1Map R S ω * ExteriorAlgebra.ι S η := by
  have hspan : ω ∈ Submodule.span S (Set.range (KaehlerDifferential.D R S)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  induction hspan using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨b, rfl⟩ := hy
    simp [d1Map_D]
  | zero => simp
  | add x y _ _ ihx ihy => rw [map_add, mul_add, add_mul, ihx, ihy]
  | smul s x _ ih =>
    rw [d1Map_smul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, ih,
      ι_mul_ι_mul_comm]

private noncomputable def skewPhiS (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] :
    S →+* SkewDual (ExteriorAlgebra S (KaehlerDifferential R S)) (parityAlg R S).toRingHom where
  toFun s := ⟨algebraMap S _ s, ExteriorAlgebra.ι S (KaehlerDifferential.D R S s)⟩
  map_one' := SkewDual.ext (map_one _) (by change ExteriorAlgebra.ι S (KaehlerDifferential.D R S 1) = 0; simp [Derivation.map_one_eq_zero])
  map_mul' s t := SkewDual.ext (map_mul _ _ _) (by
    change ExteriorAlgebra.ι S (KaehlerDifferential.D R S (s * t)) =
      parityAlg R S (algebraMap S _ s) * ExteriorAlgebra.ι S (KaehlerDifferential.D R S t) +
        ExteriorAlgebra.ι S (KaehlerDifferential.D R S s) * algebraMap S _ t
    rw [parityAlg_algebraMap, ← Algebra.commutes t (ExteriorAlgebra.ι S _),
      Derivation.leibniz, map_add, map_smul, map_smul, Algebra.smul_def, Algebra.smul_def])
  map_zero' := SkewDual.ext (map_zero _) (by change ExteriorAlgebra.ι S (KaehlerDifferential.D R S 0) = 0; simp)
  map_add' s t := SkewDual.ext (map_add _ _ _) (by
    change ExteriorAlgebra.ι S (KaehlerDifferential.D R S (s + t)) =
      ExteriorAlgebra.ι S (KaehlerDifferential.D R S s) + ExteriorAlgebra.ι S (KaehlerDifferential.D R S t)
    simp [(KaehlerDifferential.D R S).map_add])

private noncomputable def skewDualAlg (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] :
    Algebra S (SkewDual (ExteriorAlgebra S (KaehlerDifferential R S)) (parityAlg R S).toRingHom) :=
  let A := ExteriorAlgebra S (KaehlerDifferential R S)
  let φS := skewPhiS R S
  { smul := fun s x => φS s * x
    algebraMap := φS
    commutes' := fun s x => SkewDual.ext (Algebra.commutes s x.fst) (by
      change parityAlg R S (algebraMap S A s) * x.snd +
          ExteriorAlgebra.ι S (KaehlerDifferential.D R S s) * x.fst =
        parityAlg R S x.fst * ExteriorAlgebra.ι S (KaehlerDifferential.D R S s) +
          x.snd * algebraMap S A s
      rw [parityAlg_algebraMap, ← Algebra.commutes s x.snd, ι_mul_parity_comm, add_comm])
    smul_def' := fun _ _ => rfl }

private noncomputable def deRhamLift (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] :
    ExteriorAlgebra S (KaehlerDifferential R S) →+*
      SkewDual (ExteriorAlgebra S (KaehlerDifferential R S)) (parityAlg R S).toRingHom :=
  let A := ExteriorAlgebra S (KaehlerDifferential R S)
  let α : A →+* A := (parityAlg R S).toRingHom
  letI : Algebra S (SkewDual A α) := skewDualAlg R S
  let φ1 : KaehlerDifferential R S →ₗ[S] SkewDual A α :=
    { toFun := fun ω => ⟨ExteriorAlgebra.ι S ω, d1Map R S ω⟩
      map_add' := fun _ _ => SkewDual.ext (map_add _ _ _) (map_add _ _ _)
      map_smul' := fun s ω => SkewDual.ext (by
        change ExteriorAlgebra.ι S (s • ω) = algebraMap S A s * ExteriorAlgebra.ι S ω
        rw [map_smul, Algebra.smul_def]) (by
        change d1Map R S (s • ω) =
          parityAlg R S (algebraMap S A s) * d1Map R S ω +
            ExteriorAlgebra.ι S (KaehlerDifferential.D R S s) * ExteriorAlgebra.ι S ω
        rw [parityAlg_algebraMap, d1Map_smul, ← Algebra.smul_def, add_comm]) }
  have hsq : ∀ ω : KaehlerDifferential R S, φ1 ω * φ1 ω = 0 := fun ω =>
    SkewDual.ext (ExteriorAlgebra.ι_sq_zero ω) (by
      change parityAlg R S (ExteriorAlgebra.ι S ω) * d1Map R S ω +
          d1Map R S ω * ExteriorAlgebra.ι S ω = 0
      rw [parityAlg_ι, neg_mul, d1Map_comm_ι, neg_add_cancel])
  (ExteriorAlgebra.lift S ⟨φ1, hsq⟩).toRingHom

private lemma deRhamLift_algebraMap {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] (s : S) :
    deRhamLift R S (algebraMap S _ s) = skewPhiS R S s := by
  letI := skewDualAlg R S
  exact AlgHom.commutes _ s

private lemma deRhamLift_ι {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (ω : KaehlerDifferential R S) :
    deRhamLift R S (ExteriorAlgebra.ι S ω) = ⟨ExteriorAlgebra.ι S ω, d1Map R S ω⟩ := by
  letI := skewDualAlg R S
  exact ExteriorAlgebra.lift_ι_apply (R := S) _ _ _

private lemma deRhamLift_fst {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (x : ExteriorAlgebra S (KaehlerDifferential R S)) :
    (deRhamLift R S x).fst = x := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap s => rw [deRhamLift_algebraMap]; rfl
  | ι m => rw [deRhamLift_ι]
  | mul x y ihx ihy =>
    rw [map_mul]
    change (deRhamLift R S x).fst * (deRhamLift R S y).fst = x * y
    rw [ihx, ihy]
  | add x y ihx ihy =>
    rw [map_add]
    change (deRhamLift R S x).fst + (deRhamLift R S y).fst = x + y
    rw [ihx, ihy]

private noncomputable def deRhamDiff (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] :
    ExteriorAlgebra S (KaehlerDifferential R S) →ₗ[R]
      ExteriorAlgebra S (KaehlerDifferential R S) where
  toFun x := (deRhamLift R S x).snd
  map_add' x y := congrArg SkewDual.snd (map_add (deRhamLift R S) x y)
  map_smul' r x := by
    rw [Algebra.smul_def,
      show algebraMap R (ExteriorAlgebra S (KaehlerDifferential R S)) r =
        algebraMap S _ (algebraMap R S r) from IsScalarTower.algebraMap_apply R S _ r,
      map_mul, deRhamLift_algebraMap]
    change parityAlg R S (algebraMap S _ (algebraMap R S r)) * (deRhamLift R S x).snd +
        ExteriorAlgebra.ι S (KaehlerDifferential.D R S (algebraMap R S r)) * (deRhamLift R S x).fst =
      r • (deRhamLift R S x).snd
    rw [parityAlg_algebraMap, Derivation.map_algebraMap, map_zero, zero_mul, add_zero,
      ← Algebra.smul_def, algebraMap_smul]

private lemma deRhamDiff_algebraMap {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] (s : S) :
    deRhamDiff R S (algebraMap S _ s) = ExteriorAlgebra.ι S (KaehlerDifferential.D R S s) := by
  change (deRhamLift R S (algebraMap S _ s)).snd = _
  rw [deRhamLift_algebraMap]; rfl

private lemma deRhamDiff_ι {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (ω : KaehlerDifferential R S) :
    deRhamDiff R S (ExteriorAlgebra.ι S ω) = d1Map R S ω := by
  change (deRhamLift R S (ExteriorAlgebra.ι S ω)).snd = _
  rw [deRhamLift_ι]

private lemma deRhamDiff_mul {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (x y : ExteriorAlgebra S (KaehlerDifferential R S)) :
    deRhamDiff R S (x * y) = deRhamDiff R S x * y + parityAlg R S x * deRhamDiff R S y := by
  change (deRhamLift R S (x * y)).snd = _
  rw [map_mul]
  change parityAlg R S (deRhamLift R S x).fst * (deRhamLift R S y).snd +
      (deRhamLift R S x).snd * (deRhamLift R S y).fst = _
  rw [deRhamLift_fst, deRhamLift_fst, add_comm]
  rfl

private lemma deRhamDiff_parity {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (x : ExteriorAlgebra S (KaehlerDifferential R S)) :
    deRhamDiff R S (parityAlg R S x) = -parityAlg R S (deRhamDiff R S x) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap s =>
    rw [parityAlg_algebraMap, deRhamDiff_algebraMap, parityAlg_ι, neg_neg]
  | ι ω =>
    rw [parityAlg_ι, map_neg, deRhamDiff_ι]
    have hpar_d1 : parityAlg R S (d1Map R S ω) = d1Map R S ω := by
      have hspan : ω ∈ Submodule.span S (Set.range (KaehlerDifferential.D R S)) := by
        rw [KaehlerDifferential.span_range_derivation]; trivial
      induction hspan using Submodule.span_induction with
      | mem y hy => obtain ⟨b, rfl⟩ := hy; simp [d1Map_D]
      | zero => simp
      | add a b _ _ iha ihb => rw [map_add, map_add, iha, ihb]
      | smul s a _ ih =>
        rw [d1Map_smul, map_add, map_mul, parityAlg_ι, parityAlg_ι, neg_mul_neg,
          map_smul, ih]
    rw [hpar_d1]
  | mul x y ihx ihy =>
    rw [map_mul, deRhamDiff_mul, deRhamDiff_mul, map_add, map_mul, map_mul, ihx, ihy,
      parityAlg_involutive]
    simp only [neg_mul, mul_neg, neg_add_rev]
    abel
  | add x y ihx ihy =>
    rw [map_add, map_add, map_add, map_add, ihx, ihy]; abel

private lemma deRhamDiff_sq {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (x : ExteriorAlgebra S (KaehlerDifferential R S)) :
    deRhamDiff R S (deRhamDiff R S x) = 0 := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap s =>
    rw [deRhamDiff_algebraMap, deRhamDiff_ι, d1Map_D]
  | ι ω =>
    rw [deRhamDiff_ι]
    have hspan : ω ∈ Submodule.span S (Set.range (KaehlerDifferential.D R S)) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    induction hspan using Submodule.span_induction with
    | mem y hy => obtain ⟨b, rfl⟩ := hy; simp [d1Map_D]
    | zero => simp
    | add a b _ _ iha ihb => rw [map_add, map_add, iha, ihb, add_zero]
    | smul s a _ ih =>
      rw [d1Map_smul, map_add, deRhamDiff_mul, deRhamDiff_ι, d1Map_D, zero_mul, zero_add,
        Algebra.smul_def, deRhamDiff_mul, deRhamDiff_algebraMap, parityAlg_algebraMap,
        ih, mul_zero, add_zero, parityAlg_ι, neg_mul, deRhamDiff_ι, neg_add_cancel]
  | mul x y ihx ihy =>
    rw [deRhamDiff_mul, map_add, deRhamDiff_mul, deRhamDiff_mul, ihx, ihy,
      zero_mul, zero_add, mul_zero, add_zero, deRhamDiff_parity, neg_mul, add_neg_cancel]
  | add x y ihx ihy =>
    rw [map_add, map_add, ihx, ihy, add_zero]

private lemma deg_mul {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] {i j : ℕ}
    {x y : ExteriorAlgebra S (KaehlerDifferential R S)}
    (hx : x ∈ Submodule.span S (Set.range (ExteriorAlgebra.ιMulti S (M := KaehlerDifferential R S) i)))
    (hy : y ∈ Submodule.span S (Set.range (ExteriorAlgebra.ιMulti S (M := KaehlerDifferential R S) j))) :
    x * y ∈ Submodule.span S (Set.range (ExteriorAlgebra.ιMulti S (M := KaehlerDifferential R S) (i + j))) := by
  induction hx using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨f, rfl⟩ := ha
    induction hy using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨g, rfl⟩ := hb
      refine Submodule.subset_span ⟨Fin.append f g, ?_⟩
      simp only [ExteriorAlgebra.ιMulti_apply]
      rw [← List.prod_append]
      congr 1
      apply List.ext_getElem
      · simp
      · intro k hk1 hk2
        simp only [List.getElem_ofFn, List.getElem_append]
        by_cases hk : k < i
        · simp only [hk, ↓reduceDIte, List.length_ofFn]
          exact congrArg (ExteriorAlgebra.ι S) (by
            have h1 : (⟨k, by simp at hk1; exact hk1⟩ : Fin (i + j)) = Fin.castAdd j ⟨k, hk⟩ := rfl
            rw [h1, Fin.append_left])
        · simp only [hk, ↓reduceDIte, List.length_ofFn]
          exact congrArg (ExteriorAlgebra.ι S) (by
            have hk' : k - i < j := by simp at hk1; omega
            have h1 : (⟨k, by simp at hk1; exact hk1⟩ : Fin (i + j)) = Fin.natAdd i ⟨k - i, hk'⟩ := Fin.ext (by dsimp; omega)
            rw [h1, Fin.append_right])
    | zero => simp
    | add b₁ b₂ _ _ ih1 ih2 => rw [mul_add]; exact Submodule.add_mem _ ih1 ih2
    | smul s b _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ s ih
  | zero => simp
  | add a₁ a₂ _ _ ih1 ih2 => rw [add_mul]; exact Submodule.add_mem _ ih1 ih2
  | smul s a _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ s ih

private lemma deRhamDiff_deg {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (n : ℕ) (x : ExteriorAlgebra S (KaehlerDifferential R S))
    (hx : x ∈ Submodule.span S (Set.range (ExteriorAlgebra.ιMulti S (M := KaehlerDifferential R S) n))) :
    deRhamDiff R S x ∈
      Submodule.span S (Set.range (ExteriorAlgebra.ιMulti S (M := KaehlerDifferential R S) (n + 1))) := by
  have hι_mem : ∀ ω : KaehlerDifferential R S,
      ExteriorAlgebra.ι S ω ∈
        Submodule.span S (Set.range (ExteriorAlgebra.ιMulti S (M := KaehlerDifferential R S) 1)) :=
    fun ω => Submodule.subset_span ⟨fun _ => ω, by simp [ExteriorAlgebra.ιMulti_apply]⟩
  have hd1_mem : ∀ ω : KaehlerDifferential R S,
      d1Map R S ω ∈
        Submodule.span S (Set.range (ExteriorAlgebra.ιMulti S (M := KaehlerDifferential R S) 2)) := by
    intro ω
    have hspan : ω ∈ Submodule.span S (Set.range (KaehlerDifferential.D R S)) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    induction hspan using Submodule.span_induction with
    | mem y hy => obtain ⟨b, rfl⟩ := hy; simp [d1Map_D]
    | zero => simp
    | add a b _ _ iha ihb => rw [map_add]; exact Submodule.add_mem _ iha ihb
    | smul s a _ ih =>
      rw [d1Map_smul]
      exact Submodule.add_mem _
        (deg_mul (i := 1) (j := 1) (hι_mem (KaehlerDifferential.D R S s)) (hι_mem a))
        (Submodule.smul_mem _ s ih)
  have hprod_mem : ∀ (k : ℕ) (f : Fin k → KaehlerDifferential R S),
      deRhamDiff R S (ExteriorAlgebra.ιMulti S k f) ∈
        Submodule.span S (Set.range (ExteriorAlgebra.ιMulti S (M := KaehlerDifferential R S) (k + 1))) := by
    intro k
    induction k with
    | zero =>
      intro f
      rw [ExteriorAlgebra.ιMulti_apply, List.ofFn_zero, List.prod_nil,
        show (1 : ExteriorAlgebra S (KaehlerDifferential R S)) = algebraMap S _ 1 from (map_one _).symm,
        deRhamDiff_algebraMap, Derivation.map_one_eq_zero, map_zero]
      exact Submodule.zero_mem _
    | succ k ih =>
      intro f
      have hsplit : ExteriorAlgebra.ιMulti S (k + 1) f =
          ExteriorAlgebra.ι S (f 0) * ExteriorAlgebra.ιMulti S k (fun i => f i.succ) := by
        rw [ExteriorAlgebra.ιMulti_apply, List.ofFn_succ, List.prod_cons, ExteriorAlgebra.ιMulti_apply]
      rw [hsplit, deRhamDiff_mul, deRhamDiff_ι, parityAlg_ι]
      have h1 : d1Map R S (f 0) * ExteriorAlgebra.ιMulti S k (fun i => f i.succ) ∈
          Submodule.span S (Set.range (ExteriorAlgebra.ιMulti S (M := KaehlerDifferential R S) (k + 2))) := by
        have := deg_mul (hd1_mem (f 0)) (Submodule.subset_span ⟨fun i => f i.succ, rfl⟩)
        rwa [show 2 + k = k + 2 by omega] at this
      have h2 : (-ExteriorAlgebra.ι S (f 0)) * deRhamDiff R S (ExteriorAlgebra.ιMulti S k (fun i => f i.succ)) ∈
          Submodule.span S (Set.range (ExteriorAlgebra.ιMulti S (M := KaehlerDifferential R S) (k + 2))) := by
        have := deg_mul (Submodule.neg_mem _ (hι_mem (f 0))) (ih (fun i => f i.succ))
        rwa [show 1 + (k + 1) = k + 2 by omega] at this
      exact Submodule.add_mem _ h1 h2
  induction hx using Submodule.span_induction with
  | mem a ha => obtain ⟨f, rfl⟩ := ha; exact hprod_mem n f
  | zero => simp
  | add a b _ _ iha ihb => rw [map_add]; exact Submodule.add_mem _ iha ihb
  | smul s a ha ih =>
    rw [Algebra.smul_def, deRhamDiff_mul, deRhamDiff_algebraMap, parityAlg_algebraMap,
      ← Algebra.smul_def]
    have h1 := deg_mul (hι_mem (KaehlerDifferential.D R S s)) ha
    rw [show 1 + n = n + 1 by omega] at h1
    exact Submodule.add_mem _ h1 (Submodule.smul_mem _ s ih)

end ParityAndSkewDual

section BaseChangeAndPushouts

private lemma isPushout_localization (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (M : Submonoid R) :
    Algebra.IsPushout R (Localization M) S (Localization (Algebra.algebraMapSubmonoid S M)) :=
  (Algebra.isPushout_of_isLocalization M (Localization M) S (Localization (Algebra.algebraMapSubmonoid S M))).symm

private lemma isPushout_quotient (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (I : Ideal R) :
    Algebra.IsPushout R (R ⧸ I) S (S ⧸ I.map (algebraMap R S)) := by
  let R' := R ⧸ I
  let J := I.map (algebraMap R S)
  let S' := S ⧸ J
  let f_fwd : R' ⊗[R] S →ₐ[R'] S' :=
    Algebra.TensorProduct.lift (Algebra.ofId R' S')
      (IsScalarTower.toAlgHom R S S') (fun _ _ => mul_comm _ _)
  let g_inv : S' →+* R' ⊗[R] S :=
    Ideal.Quotient.lift J
      (Algebra.TensorProduct.includeRight (R := R) (A := R') (B := S)).toRingHom fun s hs => by
        induction hs using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨r, hr, rfl⟩ := hy
          change (1 : R') ⊗ₜ[R] algebraMap R S r = 0
          rw [show algebraMap R S r = r • (1 : S) from by simp [Algebra.smul_def],
            tmul_smul, TensorProduct.smul_tmul',
            show r • (1 : R') = algebraMap R R' r from by simp [Algebra.smul_def]]
          have hr0 : algebraMap R R' r = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hr
          rw [hr0, zero_tmul]
        | zero => simp
        | add a b _ _ iha ihb => rw [map_add, iha, ihb, add_zero]
        | smul c a _ ih =>
          change (Algebra.TensorProduct.includeRight (R := R) (A := R') (B := S)) (c * a) = 0
          rw [map_mul]
          change _ * (Algebra.TensorProduct.includeRight (R := R) (A := R') (B := S)).toRingHom a = 0
          rw [ih, mul_zero]
  have hleft : ∀ x : R' ⊗[R] S, g_inv (f_fwd x) = x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y ihx ihy => rw [map_add, map_add, ihx, ihy]
    | tmul r' s =>
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r'
      change g_inv (f_fwd (algebraMap R R' r ⊗ₜ[R] s)) = algebraMap R R' r ⊗ₜ[R] s
      have : f_fwd (algebraMap R R' r ⊗ₜ[R] s) =
          Ideal.Quotient.mk J (algebraMap R S r * s) := by
        change algebraMap R' S' (algebraMap R R' r) * algebraMap S S' s =
          Ideal.Quotient.mk J (algebraMap R S r * s)
        rw [← IsScalarTower.algebraMap_apply R R' S', IsScalarTower.algebraMap_apply R S S', ← map_mul]
        rfl
      rw [this, Ideal.Quotient.lift_mk]
      change (1 : R') ⊗ₜ[R] (algebraMap R S r * s) = algebraMap R R' r ⊗ₜ[R] s
      rw [show algebraMap R S r * s = r • s from (Algebra.smul_def r s).symm, tmul_smul,
        TensorProduct.smul_tmul',
        show r • (1 : R') = algebraMap R R' r from by simp [Algebra.smul_def]]
  have hright : ∀ y : S', f_fwd (g_inv y) = y := by
    intro y
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
    change f_fwd (1 ⊗ₜ[R] s) = Ideal.Quotient.mk J s
    change algebraMap R' S' 1 * algebraMap S S' s = Ideal.Quotient.mk J s
    rw [map_one, one_mul]; rfl
  let e : (R' ⊗[R] S) ≃ₐ[R'] S' := AlgEquiv.ofBijective f_fwd
    ⟨Function.LeftInverse.injective hleft, Function.RightInverse.surjective hright⟩
  exact ⟨IsBaseChange.of_equiv e.toLinearEquiv fun s => by
    change algebraMap R' S' 1 * algebraMap S S' s = algebraMap S S' s
    rw [map_one, one_mul]⟩

end BaseChangeAndPushouts

set_option maxHeartbeats 800000 in
theorem main_proof (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] :
    let dR (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] :=
      ExteriorAlgebra B (KaehlerDifferential A B)
    let deg (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] (n : ℕ) : Submodule B (dR A B) :=
      Submodule.span B (Set.range (ExteriorAlgebra.ιMulti B (M := KaehlerDifferential A B) n))
    let parity (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] : dR A B →ₐ[B] dR A B :=
      ExteriorAlgebra.lift B ⟨-ExteriorAlgebra.ι B, fun m => by change (-ExteriorAlgebra.ι B m) * (-ExteriorAlgebra.ι B m) = 0; rw [neg_mul_neg, ExteriorAlgebra.ι_sq_zero]⟩
    (∃ d : dR R S →ₗ[R] dR R S,
      (∀ s : S, d (algebraMap S (dR R S) s) = ExteriorAlgebra.ι S (KaehlerDifferential.D R S s)) ∧
      (∀ s t : S, d (ExteriorAlgebra.ι S (s • KaehlerDifferential.D R S t)) =
        ExteriorAlgebra.ι S (KaehlerDifferential.D R S s) *
          ExteriorAlgebra.ι S (KaehlerDifferential.D R S t)) ∧
      (∀ x y : dR R S, d (x * y) = d x * y + parity R S x * d y) ∧
      (∀ x : dR R S, d (d x) = 0) ∧
      (∀ (n : ℕ) (x : dR R S), x ∈ deg R S n → d x ∈ deg R S (n + 1)) ∧
      (∀ (R' S' : Type u) [CommRing R'] [CommRing S'] [Algebra R R'] [Algebra R' S'] [Algebra S S']
        [Algebra R S'] [IsScalarTower R R' S'] [IsScalarTower R S S'] [Algebra.IsPushout R R' S S']
        (d' : dR R' S' →ₗ[R'] dR R' S'),
        (∀ s' : S', d' (algebraMap S' (dR R' S') s') =
          ExteriorAlgebra.ι S' (KaehlerDifferential.D R' S' s')) →
        (∀ s' t' : S', d' (ExteriorAlgebra.ι S' (s' • KaehlerDifferential.D R' S' t')) =
          ExteriorAlgebra.ι S' (KaehlerDifferential.D R' S' s') *
            ExteriorAlgebra.ι S' (KaehlerDifferential.D R' S' t')) →
        (∀ x y : dR R' S', d' (x * y) = d' x * y + parity R' S' x * d' y) →
        ∃ e : (R' ⊗[R] dR R S) ≃ₐ[R'] dR R' S',
          (∀ (r' : R') (s : S),
            e (r' ⊗ₜ[R] algebraMap S (dR R S) s) =
              r' • algebraMap S' (dR R' S') (algebraMap S S' s)) ∧
          (∀ (r' : R') (s : S),
            e (r' ⊗ₜ[R] ExteriorAlgebra.ι S (KaehlerDifferential.D R S s)) =
              r' • ExteriorAlgebra.ι S' (KaehlerDifferential.D R' S' (algebraMap S S' s))) ∧
          (∀ (r' : R') (x : dR R S), d' (e (r' ⊗ₜ[R] x)) = e (r' ⊗ₜ[R] d x)) ∧
          (∀ (n : ℕ) (x : dR R S), x ∈ deg R S n → e (1 ⊗ₜ[R] x) ∈ deg R' S' n) ∧
          (∀ (n : ℕ) (y : dR R' S'), y ∈ deg R' S' n →
            ∃ z : R' ⊗[R] dR R S, e z = y ∧
              z ∈ LinearMap.range (LinearMap.lTensor R' ((deg R S n).subtype.restrictScalars R))))) ∧
    (∀ (M : Submonoid R),
      Algebra.IsPushout R (Localization M) S (Localization (Algebra.algebraMapSubmonoid S M))) ∧
    (∀ (I : Ideal R),
      Algebra.IsPushout R (R ⧸ I) S (S ⧸ I.map (algebraMap R S))) := by
  intro dR deg parity
  refine ⟨⟨deRhamDiff R S, deRhamDiff_algebraMap,
    fun s t => by rw [deRhamDiff_ι, d1Map_smul_D],
    deRhamDiff_mul, deRhamDiff_sq, deRhamDiff_deg, ?_⟩,
    isPushout_localization R S, isPushout_quotient R S⟩
  intro R' S' _ _ _ _ _ _ _ _ hpush d' hd'_alg hd'_ι hd'_mul
  have : Algebra.IsPushout R R' S S' := hpush
  -- Forward map R' ⊗[R] dR R S →ₐ[R'] dR R' S'
  let mapK : KaehlerDifferential R S →ₗ[S] KaehlerDifferential R' S' :=
    KaehlerDifferential.map R R' S S'
  letI algS_dR' : Algebra S (dR R' S') :=
    { smul := fun s x => algebraMap S' (dR R' S') (algebraMap S S' s) * x
      algebraMap := (algebraMap S' (dR R' S')).comp (algebraMap S S')
      commutes' := fun s x => Algebra.commutes (algebraMap S S' s) x
      smul_def' := fun _ _ => rfl }
  letI : IsScalarTower R S (dR R' S') := IsScalarTower.of_algebraMap_eq fun r => by
    change algebraMap R (dR R' S') r = algebraMap S' (dR R' S') (algebraMap S S' (algebraMap R S r))
    rw [← IsScalarTower.algebraMap_apply R S S', ← IsScalarTower.algebraMap_apply R S' (dR R' S')]
  let φ_fwd : KaehlerDifferential R S →ₗ[S] dR R' S' :=
    { toFun := fun ω => ExteriorAlgebra.ι S' (mapK ω)
      map_add' := fun a b => by rw [map_add, map_add]
      map_smul' := fun s ω => by
        change ExteriorAlgebra.ι S' (mapK (s • ω)) =
          algebraMap S' (dR R' S') (algebraMap S S' s) * ExteriorAlgebra.ι S' (mapK ω)
        rw [LinearMap.map_smul mapK s ω,
          show s • mapK ω = algebraMap S S' s • mapK ω from (IsScalarTower.algebraMap_smul S' s _).symm,
          LinearMap.map_smul, Algebra.smul_def] }
  let mapDR_S := ExteriorAlgebra.lift S ⟨φ_fwd, fun ω => ExteriorAlgebra.ι_sq_zero (mapK ω)⟩
  let mapDR : dR R S →ₐ[R] dR R' S' :=
    { toRingHom := mapDR_S.toRingHom
      commutes' := fun r => by
        rw [show algebraMap R (dR R S) r = algebraMap S (dR R S) (algebraMap R S r) from
          IsScalarTower.algebraMap_apply R S (dR R S) r]
        change mapDR_S (algebraMap S _ (algebraMap R S r)) = algebraMap R (dR R' S') r
        rw [AlgHom.commutes]
        change algebraMap S' (dR R' S') (algebraMap S S' (algebraMap R S r)) = _
        rw [← IsScalarTower.algebraMap_apply R S S', ← IsScalarTower.algebraMap_apply R S' (dR R' S')] }
  have hmapDR_alg : ∀ s : S, mapDR (algebraMap S _ s) = algebraMap S' _ (algebraMap S S' s) :=
    fun s => AlgHom.commutes mapDR_S s
  have hmapDR_ι : ∀ ω : KaehlerDifferential R S,
      mapDR (ExteriorAlgebra.ι S ω) = ExteriorAlgebra.ι S' (mapK ω) := fun ω =>
    ExteriorAlgebra.lift_ι_apply S φ_fwd (fun ω => ExteriorAlgebra.ι_sq_zero (mapK ω)) ω
  let efwd : (R' ⊗[R] dR R S) →ₐ[R'] dR R' S' :=
    Algebra.TensorProduct.lift (Algebra.ofId R' (dR R' S')) mapDR fun r' x => by
      change Commute (algebraMap R' (dR R' S') r') (mapDR x)
      rw [IsScalarTower.algebraMap_apply R' S' (dR R' S') r']
      exact Algebra.commutes (algebraMap R' S' r') (mapDR x)
  -- Inverse map dR R' S' →ₐ[R'] R' ⊗[R] dR R S
  let baseEq : (R' ⊗[R] S) ≃ₐ[R'] S' := Algebra.IsPushout.equiv R R' S S'
  let s'ToT : S' →ₐ[R'] R' ⊗[R] dR R S :=
    (Algebra.TensorProduct.map (AlgHom.id R' R')
      ((IsScalarTower.toAlgHom R S (dR R S)))).comp baseEq.symm.toAlgHom
  have hs'ToT_cent : ∀ (s' : S') (z : R' ⊗[R] dR R S), s'ToT s' * z = z * s'ToT s' := by
    intro s' z
    obtain ⟨t, rfl⟩ := baseEq.surjective s'
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t₁ t₂ h1 h2 => rw [map_add, map_add, add_mul, mul_add, h1, h2]
    | tmul r' s =>
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add z₁ z₂ h1 h2 => rw [mul_add, add_mul, h1, h2]
      | tmul r₂ x =>
        simp only [s'ToT, AlgHom.comp_apply]
        rw [show (baseEq.symm.toAlgHom (baseEq (r' ⊗ₜ[R] s))) = r' ⊗ₜ[R] s from baseEq.symm_apply_apply _]
        change (r' ⊗ₜ[R] algebraMap S (dR R S) s) * (r₂ ⊗ₜ[R] x) =
          (r₂ ⊗ₜ[R] x) * (r' ⊗ₜ[R] algebraMap S (dR R S) s)
        simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_comm r' r₂, Algebra.commutes s x]
  letI : Algebra S' (R' ⊗[R] dR R S) :=
    { smul := fun s' z => s'ToT s' * z
      algebraMap := s'ToT.toRingHom
      commutes' := hs'ToT_cent
      smul_def' := fun _ _ => rfl }
  let kaehlerEq : (R' ⊗[R] KaehlerDifferential R S) ≃ₗ[R'] KaehlerDifferential R' S' :=
    KaehlerDifferential.tensorKaehlerEquivBase R R' S S'
  let ψ_raw : (R' ⊗[R] KaehlerDifferential R S) →ₗ[R'] (R' ⊗[R] dR R S) :=
    LinearMap.baseChange R' ((ExteriorAlgebra.ι S (M := KaehlerDifferential R S)).restrictScalars R)
  have hψ_sq : ∀ t : R' ⊗[R] KaehlerDifferential R S, ψ_raw t * ψ_raw t = 0 := by
    have hanti : ∀ t₁ t₂ : R' ⊗[R] KaehlerDifferential R S,
        ψ_raw t₁ * ψ_raw t₂ + ψ_raw t₂ * ψ_raw t₁ = 0 := by
      intro t₁ t₂
      induction t₁ using TensorProduct.induction_on with
      | zero => simp
      | add a b iha ihb => rw [map_add, add_mul, mul_add]; calc
          _ = (ψ_raw a * ψ_raw t₂ + ψ_raw t₂ * ψ_raw a) +
              (ψ_raw b * ψ_raw t₂ + ψ_raw t₂ * ψ_raw b) := by abel
          _ = 0 := by rw [iha, ihb, add_zero]
      | tmul r₁ ω₁ =>
        induction t₂ using TensorProduct.induction_on with
        | zero => simp
        | add a b iha ihb => rw [map_add, mul_add, add_mul]; calc
            _ = (ψ_raw (r₁ ⊗ₜ ω₁) * ψ_raw a + ψ_raw a * ψ_raw (r₁ ⊗ₜ ω₁)) +
                (ψ_raw (r₁ ⊗ₜ ω₁) * ψ_raw b + ψ_raw b * ψ_raw (r₁ ⊗ₜ ω₁)) := by abel
            _ = 0 := by rw [iha, ihb, add_zero]
        | tmul r₂ ω₂ =>
          simp only [ψ_raw, LinearMap.baseChange_tmul]
          change (r₁ ⊗ₜ[R] ExteriorAlgebra.ι S ω₁) * (r₂ ⊗ₜ[R] ExteriorAlgebra.ι S ω₂) +
              (r₂ ⊗ₜ[R] ExteriorAlgebra.ι S ω₂) * (r₁ ⊗ₜ[R] ExteriorAlgebra.ι S ω₁) = 0
          simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_comm r₂ r₁]
          rw [← TensorProduct.tmul_add, ι_mul_ι_anticomm, TensorProduct.tmul_zero]
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b iha ihb =>
      rw [map_add, mul_add, add_mul, add_mul, iha, ihb, zero_add, add_zero]
      rw [add_comm]; exact hanti a b
    | tmul r' ω =>
      simp only [ψ_raw, LinearMap.baseChange_tmul]
      change (r' ⊗ₜ[R] ExteriorAlgebra.ι S ω) * (r' ⊗ₜ[R] ExteriorAlgebra.ι S ω) = 0
      simp [Algebra.TensorProduct.tmul_mul_tmul]
  let ψ : KaehlerDifferential R' S' →ₗ[S'] (R' ⊗[R] dR R S) :=
    { toFun := fun ω' => ψ_raw (kaehlerEq.symm ω')
      map_add' := fun a b => by rw [map_add, map_add]
      map_smul' := fun s' ω' => by
        obtain ⟨t, rfl⟩ := baseEq.surjective s'
        obtain ⟨u, rfl⟩ := kaehlerEq.surjective ω'
        have hgoal : ψ_raw (kaehlerEq.symm (baseEq t • kaehlerEq u)) = s'ToT (baseEq t) * ψ_raw u := by
          induction t using TensorProduct.induction_on with
          | zero => simp
          | add t₁ t₂ h1 h2 => rw [map_add, add_smul, map_add, map_add, map_add, add_mul, h1, h2]
          | tmul r' s =>
            induction u using TensorProduct.induction_on with
            | zero => simp
            | add u₁ u₂ h1 h2 => rw [map_add, smul_add, map_add, map_add, map_add, mul_add, h1, h2]
            | tmul r₂ ω =>
              have hsymm : kaehlerEq.symm (baseEq (r' ⊗ₜ[R] s) • kaehlerEq (r₂ ⊗ₜ[R] ω)) =
                  (r' * r₂) ⊗ₜ[R] (s • ω) := by
                apply kaehlerEq.injective
                rw [LinearEquiv.apply_symm_apply]
                change baseEq (r' ⊗ₜ[R] s) • kaehlerEq (r₂ ⊗ₜ[R] ω) =
                  kaehlerEq ((r' * r₂) ⊗ₜ[R] (s • ω))
                have hbase : baseEq (r' ⊗ₜ[R] s) = algebraMap R' S' r' * algebraMap S S' s := by
                  simp [baseEq, Algebra.IsPushout.equiv_tmul]
                rw [hbase, mul_smul]
                simp only [kaehlerEq, KaehlerDifferential.tensorKaehlerEquivBase_tmul]
                rw [show r₂ • (KaehlerDifferential.map R R' S S') ω =
                    algebraMap R' S' r₂ • (KaehlerDifferential.map R R' S S') ω from
                    (IsScalarTower.algebraMap_smul S' r₂ _).symm,
                  ← mul_smul, ← mul_smul,
                  show algebraMap R' S' r' * algebraMap S S' s * algebraMap R' S' r₂ =
                    algebraMap R' S' (r' * r₂) * algebraMap S S' s by rw [map_mul]; ring,
                  mul_smul, IsScalarTower.algebraMap_smul, LinearMap.map_smul,
                  IsScalarTower.algebraMap_smul]
              rw [hsymm]
              simp only [ψ_raw, LinearMap.baseChange_tmul]
              change ((r' * r₂) ⊗ₜ[R] ExteriorAlgebra.ι S (s • ω)) =
                (Algebra.TensorProduct.map (AlgHom.id R' R') (IsScalarTower.toAlgHom R S (dR R S)))
                  (baseEq.symm (baseEq (r' ⊗ₜ[R] s))) * (r₂ ⊗ₜ[R] ExteriorAlgebra.ι S ω)
              rw [baseEq.symm_apply_apply]
              change ((r' * r₂) ⊗ₜ[R] ExteriorAlgebra.ι S (s • ω)) =
                (r' ⊗ₜ[R] algebraMap S (dR R S) s) * (r₂ ⊗ₜ[R] ExteriorAlgebra.ι S ω)
              simp [Algebra.TensorProduct.tmul_mul_tmul, map_smul, Algebra.smul_def]; rfl
        rw [show (RingHom.id S') (baseEq t) • ψ_raw (kaehlerEq.symm (kaehlerEq u)) =
            s'ToT (baseEq t) * ψ_raw u from by rw [LinearEquiv.symm_apply_apply]; rfl]
        exact hgoal }
  let einv_S' := ExteriorAlgebra.lift S' ⟨ψ, fun ω' => hψ_sq (kaehlerEq.symm ω')⟩
  let einv : dR R' S' →ₐ[R'] (R' ⊗[R] dR R S) :=
    { toRingHom := einv_S'.toRingHom
      commutes' := fun r' => by
        rw [show algebraMap R' (dR R' S') r' = algebraMap S' (dR R' S') (algebraMap R' S' r') from
          IsScalarTower.algebraMap_apply R' S' (dR R' S') r']
        change einv_S' (algebraMap S' _ (algebraMap R' S' r')) = algebraMap R' (R' ⊗[R] dR R S) r'
        rw [AlgHom.commutes]
        change s'ToT (algebraMap R' S' r') = r' ⊗ₜ[R] 1
        have hb : baseEq.symm (algebraMap R' S' r') = r' ⊗ₜ[R] 1 :=
          Algebra.IsPushout.equiv_symm_algebraMap_left R R' S S' r'
        simp [s'ToT] }
  have heinv_alg : ∀ s' : S', einv (algebraMap S' (dR R' S') s') = s'ToT s' :=
    fun s' => AlgHom.commutes einv_S' s'
  have heinv_ι : ∀ ω' : KaehlerDifferential R' S',
      einv (ExteriorAlgebra.ι S' ω') = ψ_raw (kaehlerEq.symm ω') :=
    fun ω' => ExteriorAlgebra.lift_ι_apply S' ψ (fun ω' => hψ_sq (kaehlerEq.symm ω')) ω'
  have hef_alg : ∀ (r' : R') (s : S),
      efwd (r' ⊗ₜ[R] algebraMap S (dR R S) s) = r' • algebraMap S' (dR R' S') (algebraMap S S' s) := by
    intro r' s
    change algebraMap R' (dR R' S') r' * mapDR (algebraMap S (dR R S) s) = _
    rw [hmapDR_alg, ← Algebra.smul_def]
  have hef_ι : ∀ (r' : R') (s : S),
      efwd (r' ⊗ₜ[R] ExteriorAlgebra.ι S (KaehlerDifferential.D R S s)) =
        r' • ExteriorAlgebra.ι S' (KaehlerDifferential.D R' S' (algebraMap S S' s)) := by
    intro r' s
    change algebraMap R' (dR R' S') r' * mapDR (ExteriorAlgebra.ι S (KaehlerDifferential.D R S s)) = _
    rw [hmapDR_ι, ← Algebra.smul_def]
    congr 2
    exact KaehlerDifferential.map_D R R' S S' s
  have hleft : ∀ z : R' ⊗[R] dR R S, einv (efwd z) = z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b iha ihb => rw [map_add, map_add, iha, ihb]
    | tmul r' x =>
      rw [show r' ⊗ₜ[R] x = r' • (1 ⊗ₜ[R] x) from by simp [TensorProduct.smul_tmul']]
      rw [map_smul, map_smul]; congr 1
      induction x using ExteriorAlgebra.induction with
      | algebraMap s =>
        rw [show efwd (1 ⊗ₜ[R] algebraMap S (dR R S) s) =
            algebraMap S' (dR R' S') (algebraMap S S' s) from by simpa using hef_alg 1 s, heinv_alg]
        have hb : baseEq.symm (algebraMap S S' s) = 1 ⊗ₜ[R] s := by
          apply baseEq.injective
          rw [AlgEquiv.apply_symm_apply]
          simp [baseEq, Algebra.IsPushout.equiv]
        simp [s'ToT, hb]; rfl
      | ι ω =>
        have hspan : ω ∈ Submodule.span S (Set.range (KaehlerDifferential.D R S)) := by
          rw [KaehlerDifferential.span_range_derivation]; trivial
        induction hspan using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨s, rfl⟩ := hy
          rw [show efwd (1 ⊗ₜ[R] ExteriorAlgebra.ι S (KaehlerDifferential.D R S s)) =
              ExteriorAlgebra.ι S' (KaehlerDifferential.D R' S' (algebraMap S S' s)) from by
            simpa using hef_ι 1 s]
          rw [heinv_ι]
          have hk : kaehlerEq.symm (KaehlerDifferential.D R' S' (algebraMap S S' s)) =
              1 ⊗ₜ[R] KaehlerDifferential.D R S s := by
            apply kaehlerEq.injective
            rw [LinearEquiv.apply_symm_apply]
            simp [kaehlerEq, KaehlerDifferential.map_D]
          rw [hk]; rfl
        | zero => simp
        | add a b _ _ iha ihb => simp only [map_add, TensorProduct.tmul_add] at iha ihb ⊢; rw [iha, ihb]
        | smul s a _ iha =>
          have hs_eq : (1 : R') ⊗ₜ[R] ExteriorAlgebra.ι S (s • a) =
              (1 ⊗ₜ[R] algebraMap S (dR R S) s) * (1 ⊗ₜ[R] ExteriorAlgebra.ι S a) := by
            simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, map_smul, Algebra.smul_def]; rfl
          rw [hs_eq, map_mul, map_mul, iha]
          congr 1
          rw [show efwd (1 ⊗ₜ[R] algebraMap S (dR R S) s) =
              algebraMap S' (dR R' S') (algebraMap S S' s) from by simpa using hef_alg 1 s, heinv_alg]
          have hb : baseEq.symm (algebraMap S S' s) = 1 ⊗ₜ[R] s := by
            apply baseEq.injective; rw [AlgEquiv.apply_symm_apply]; simp [baseEq, Algebra.IsPushout.equiv_tmul]
          simp [s'ToT, hb]
      | mul a b iha ihb =>
        rw [show (1 : R') ⊗ₜ[R] (a * b) = (1 ⊗ₜ[R] a) * (1 ⊗ₜ[R] b) from by
          simp [Algebra.TensorProduct.tmul_mul_tmul], map_mul, map_mul, iha, ihb]
      | add a b iha ihb =>
        rw [TensorProduct.tmul_add, map_add, map_add, iha, ihb]
  have hright : ∀ y : dR R' S', efwd (einv y) = y := by
    have hcomp : efwd.comp einv = AlgHom.id R' (dR R' S') := by
      have hs' : ∀ s' : S', efwd (einv (algebraMap S' (dR R' S') s')) = algebraMap S' (dR R' S') s' := by
        intro s'
        obtain ⟨t, rfl⟩ := baseEq.surjective s'
        induction t using TensorProduct.induction_on with
        | zero => simp
        | add a b iha ihb => rw [map_add, map_add, map_add, map_add, iha, ihb]
        | tmul r' s =>
          rw [heinv_alg]
          have hsT : s'ToT (baseEq (r' ⊗ₜ[R] s)) = r' ⊗ₜ[R] algebraMap S (dR R S) s := by
            simp only [s'ToT, AlgHom.comp_apply]
            change (Algebra.TensorProduct.map (AlgHom.id R' R') (IsScalarTower.toAlgHom R S (dR R S)))
              (baseEq.symm (baseEq (r' ⊗ₜ[R] s))) = _
            rw [baseEq.symm_apply_apply]; rfl
          rw [hsT, hef_alg, show baseEq (r' ⊗ₜ[R] s) = algebraMap R' S' r' * algebraMap S S' s from
            Algebra.IsPushout.equiv_tmul R R' S S' r' s,
            map_mul, Algebra.smul_def, ← IsScalarTower.algebraMap_apply R' S' (dR R' S')]
      apply AlgHom.ext; intro y
      induction y using ExteriorAlgebra.induction with
      | algebraMap s' => exact hs' s'
      | ι ω' =>
        obtain ⟨u, rfl⟩ := kaehlerEq.surjective ω'
        induction u using TensorProduct.induction_on with
        | zero => simp
        | add a b iha ihb => rw [map_add, map_add, map_add, map_add, iha, ihb]
        | tmul r' ω =>
          change efwd (einv (ExteriorAlgebra.ι S' (kaehlerEq (r' ⊗ₜ[R] ω)))) =
            ExteriorAlgebra.ι S' (kaehlerEq (r' ⊗ₜ[R] ω))
          rw [heinv_ι, LinearEquiv.symm_apply_apply]
          simp only [ψ_raw, LinearMap.baseChange_tmul]
          change efwd (r' ⊗ₜ[R] ExteriorAlgebra.ι S ω) = _
          rw [show efwd (r' ⊗ₜ[R] ExteriorAlgebra.ι S ω) =
              algebraMap R' (dR R' S') r' * mapDR (ExteriorAlgebra.ι S ω) from rfl,
            hmapDR_ι, ← Algebra.smul_def]
          simp [kaehlerEq, KaehlerDifferential.tensorKaehlerEquivBase_tmul, mapK]
      | mul a b iha ihb => rw [map_mul, map_mul, iha, ihb]
      | add a b iha ihb => rw [map_add, map_add, iha, ihb]
    exact AlgHom.congr_fun hcomp
  let e : (R' ⊗[R] dR R S) ≃ₐ[R'] dR R' S' :=
    AlgEquiv.ofAlgHom efwd einv (AlgHom.ext hright) (AlgHom.ext hleft)
  -- Commutativity with differential d' (e (r' ⊗ₜ x)) = e (r' ⊗ₜ d x)
  have hd_comm : ∀ (r' : R') (x : dR R S), d' (e (r' ⊗ₜ[R] x)) = e (r' ⊗ₜ[R] deRhamDiff R S x) := by
    intro r' x
    rw [show r' ⊗ₜ[R] x = r' • (1 ⊗ₜ[R] x) from by simp [TensorProduct.smul_tmul'],
      show r' ⊗ₜ[R] deRhamDiff R S x = r' • (1 ⊗ₜ[R] deRhamDiff R S x) from by
        simp [TensorProduct.smul_tmul'],
      map_smul, map_smul, map_smul]
    congr 1
    induction x using ExteriorAlgebra.induction with
    | algebraMap s =>
      rw [deRhamDiff_algebraMap]
      rw [show e (1 ⊗ₜ[R] algebraMap S (dR R S) s) =
          algebraMap S' (dR R' S') (algebraMap S S' s) from by simpa [e] using hef_alg 1 s]
      rw [hd'_alg, show e (1 ⊗ₜ[R] ExteriorAlgebra.ι S (KaehlerDifferential.D R S s)) =
          ExteriorAlgebra.ι S' (KaehlerDifferential.D R' S' (algebraMap S S' s)) from by
        simpa [e] using hef_ι 1 s]
    | ι ω =>
      have hspan : ω ∈ Submodule.span S (Set.range (KaehlerDifferential.D R S)) := by
        rw [KaehlerDifferential.span_range_derivation]; trivial
      induction hspan using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨s, rfl⟩ := hy
        rw [deRhamDiff_ι, d1Map_D, TensorProduct.tmul_zero, map_zero]
        rw [show e (1 ⊗ₜ[R] ExteriorAlgebra.ι S (KaehlerDifferential.D R S s)) =
            ExteriorAlgebra.ι S' (KaehlerDifferential.D R' S' (algebraMap S S' s)) from by
          simpa [e] using hef_ι 1 s]
        have := hd'_ι 1 (algebraMap S S' s)
        simpa [Derivation.map_one_eq_zero] using this
      | zero => simp
      | add a b _ _ iha ihb =>
        simp only [map_add, TensorProduct.tmul_add] at iha ihb ⊢; rw [iha, ihb]
      | smul s a _ iha =>
        have hdecomp : (1 : R') ⊗ₜ[R] ExteriorAlgebra.ι S (s • a) =
            (1 ⊗ₜ[R] algebraMap S (dR R S) s) * (1 ⊗ₜ[R] ExteriorAlgebra.ι S a) := by
          simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, map_smul, Algebra.smul_def]; rfl
        have hdiff_sa : deRhamDiff R S (ExteriorAlgebra.ι S (s • a)) =
            deRhamDiff R S (algebraMap S (dR R S) s) * ExteriorAlgebra.ι S a +
              algebraMap S (dR R S) s * deRhamDiff R S (ExteriorAlgebra.ι S a) := by
          rw [show ExteriorAlgebra.ι S (s • a) = algebraMap S (dR R S) s * ExteriorAlgebra.ι S a by
            rw [map_smul, Algebra.smul_def], deRhamDiff_mul, parityAlg_algebraMap]
        rw [hdecomp, map_mul, hd'_mul, hdiff_sa, TensorProduct.tmul_add, map_add,
          show e (1 ⊗ₜ[R] algebraMap S (dR R S) s) =
              algebraMap S' (dR R' S') (algebraMap S S' s) from by simpa [e] using hef_alg 1 s,
          hd'_alg, (parity R' S').commutes _, iha]
        have h1 : e (1 ⊗ₜ[R] (deRhamDiff R S (algebraMap S _ s) * ExteriorAlgebra.ι S a)) =
            ExteriorAlgebra.ι S' (KaehlerDifferential.D R' S' (algebraMap S S' s)) *
              e (1 ⊗ₜ[R] ExteriorAlgebra.ι S a) := by
          rw [show (1 : R') ⊗ₜ[R] (deRhamDiff R S (algebraMap S _ s) * ExteriorAlgebra.ι S a) =
              (1 ⊗ₜ[R] deRhamDiff R S (algebraMap S _ s)) * (1 ⊗ₜ[R] ExteriorAlgebra.ι S a) by
            simp [Algebra.TensorProduct.tmul_mul_tmul], map_mul, deRhamDiff_algebraMap]
          congr 1; simpa [e] using hef_ι 1 s
        have h2 : e (1 ⊗ₜ[R] (algebraMap S _ s * deRhamDiff R S (ExteriorAlgebra.ι S a))) =
            algebraMap S' _ (algebraMap S S' s) * e (1 ⊗ₜ[R] deRhamDiff R S (ExteriorAlgebra.ι S a)) := by
          rw [show (1 : R') ⊗ₜ[R] (algebraMap S _ s * deRhamDiff R S (ExteriorAlgebra.ι S a)) =
              (1 ⊗ₜ[R] algebraMap S _ s) * (1 ⊗ₜ[R] deRhamDiff R S (ExteriorAlgebra.ι S a)) by
            simp [Algebra.TensorProduct.tmul_mul_tmul], map_mul]
          congr 1; simpa [e] using hef_alg 1 s
        rw [h1, h2]
    | mul a b iha ihb =>
      have hpar : e (1 ⊗ₜ[R] parityAlg R S a) = parity R' S' (e (1 ⊗ₜ[R] a)) := by
        clear iha ihb
        induction a using ExteriorAlgebra.induction with
        | algebraMap s =>
          rw [parityAlg_algebraMap]
          have := hef_alg 1 s; simp only [one_smul] at this
          change e (1 ⊗ₜ[R] algebraMap S _ s) = parity R' S' (e (1 ⊗ₜ[R] algebraMap S _ s))
          rw [show e (1 ⊗ₜ[R] algebraMap S _ s) = algebraMap S' _ (algebraMap S S' s) from this]
          exact ((parity R' S').commutes _).symm
        | ι ω =>
          rw [parityAlg_ι, TensorProduct.tmul_neg, map_neg]
          change -e (1 ⊗ₜ[R] ExteriorAlgebra.ι S ω) = parity R' S' (e (1 ⊗ₜ[R] ExteriorAlgebra.ι S ω))
          have h1 : e (1 ⊗ₜ[R] ExteriorAlgebra.ι S ω) = ExteriorAlgebra.ι S' (mapK ω) := by
            change efwd (1 ⊗ₜ[R] ExteriorAlgebra.ι S ω) = _
            change algebraMap R' _ 1 * mapDR (ExteriorAlgebra.ι S ω) = _
            rw [map_one, one_mul, hmapDR_ι]
          rw [h1]
          exact (ExteriorAlgebra.lift_ι_apply S' (-ExteriorAlgebra.ι S') _ (mapK ω)).symm
        | mul u v ihu ihv =>
          rw [map_mul, show (1 : R') ⊗ₜ[R] (parityAlg R S u * parityAlg R S v) =
              (1 ⊗ₜ[R] parityAlg R S u) * (1 ⊗ₜ[R] parityAlg R S v) by
            simp [Algebra.TensorProduct.tmul_mul_tmul], map_mul, ihu, ihv,
            show (1 : R') ⊗ₜ[R] (u * v) = (1 ⊗ₜ[R] u) * (1 ⊗ₜ[R] v) by
              simp [Algebra.TensorProduct.tmul_mul_tmul], map_mul, map_mul]
        | add u v ihu ihv =>
          rw [map_add, TensorProduct.tmul_add, map_add, ihu, ihv, TensorProduct.tmul_add, map_add, map_add]
      rw [show (1 : R') ⊗ₜ[R] (a * b) = (1 ⊗ₜ[R] a) * (1 ⊗ₜ[R] b) by
        simp [Algebra.TensorProduct.tmul_mul_tmul], map_mul, hd'_mul, iha, ihb,
        deRhamDiff_mul, TensorProduct.tmul_add, map_add,
        show (1 : R') ⊗ₜ[R] (deRhamDiff R S a * b) =
            (1 ⊗ₜ[R] deRhamDiff R S a) * (1 ⊗ₜ[R] b) by
          simp [Algebra.TensorProduct.tmul_mul_tmul],
        show (1 : R') ⊗ₜ[R] (parityAlg R S a * deRhamDiff R S b) =
            (1 ⊗ₜ[R] parityAlg R S a) * (1 ⊗ₜ[R] deRhamDiff R S b) by
          simp [Algebra.TensorProduct.tmul_mul_tmul],
        map_mul, map_mul, hpar]
    | add a b iha ihb =>
      rw [TensorProduct.tmul_add, map_add, map_add, iha, ihb, map_add, TensorProduct.tmul_add, map_add]
  -- Degree preservation forward and backward
  have hdeg_fwd : ∀ (n : ℕ) (x : dR R S), x ∈ deg R S n → e (1 ⊗ₜ[R] x) ∈ deg R' S' n := by
    intro n x hx
    induction hx using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨f, rfl⟩ := ha
      refine Submodule.subset_span ⟨fun i => mapK (f i), ?_⟩
      simp only [ExteriorAlgebra.ιMulti_apply]
      change ExteriorAlgebra.ιMulti S' n (fun i => mapK (f i)) = _
      have hlist : ∀ (l : List (KaehlerDifferential R S)),
          e (1 ⊗ₜ[R] (l.map (ExteriorAlgebra.ι S)).prod) =
            (l.map (fun ω => ExteriorAlgebra.ι S' (mapK ω))).prod := by
        intro l
        induction l with
        | nil => simp [Algebra.TensorProduct.one_def]
        | cons ω ws ihw =>
          simp only [List.map_cons, List.prod_cons]
          rw [show (1 : R') ⊗ₜ[R] (ExteriorAlgebra.ι S ω * (ws.map (ExteriorAlgebra.ι S)).prod) =
              (1 ⊗ₜ[R] ExteriorAlgebra.ι S ω) * (1 ⊗ₜ[R] (ws.map (ExteriorAlgebra.ι S)).prod) by
            simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one], map_mul, ihw]
          congr 1
          change algebraMap R' _ 1 * mapDR (ExteriorAlgebra.ι S ω) = _
          rw [map_one, one_mul, hmapDR_ι]
      rw [show (List.ofFn fun i => ExteriorAlgebra.ι S (f i)) =
          (List.ofFn f).map (ExteriorAlgebra.ι S) by rw [List.map_ofFn]; rfl,
        hlist (List.ofFn f)]
      simp only [ExteriorAlgebra.ιMulti_apply, List.map_ofFn]
      rfl
    | zero => simp
    | add a b _ _ iha ihb =>
      rw [TensorProduct.tmul_add, map_add]; exact Submodule.add_mem _ iha ihb
    | smul s a _ ih =>
      rw [Algebra.smul_def, show (1 : R') ⊗ₜ[R] (algebraMap S _ s * a) =
          (1 ⊗ₜ[R] algebraMap S _ s) * (1 ⊗ₜ[R] a) by
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul], map_mul,
        show e (1 ⊗ₜ[R] algebraMap S _ s) = algebraMap S' _ (algebraMap S S' s) by
          simpa [e] using hef_alg 1 s, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ ih
  have hdeg_bwd : ∀ (n : ℕ) (y : dR R' S'), y ∈ deg R' S' n →
      ∃ z : R' ⊗[R] dR R S, e z = y ∧
        z ∈ LinearMap.range (LinearMap.lTensor R' ((deg R S n).subtype.restrictScalars R)) := by
    intro n y hy
    let T (k : ℕ) := LinearMap.range (LinearMap.lTensor R' ((deg R S k).subtype.restrictScalars R))
    have htmul_mem : ∀ (k : ℕ) (r' : R') (x : dR R S), x ∈ deg R S k → r' ⊗ₜ[R] x ∈ T k :=
      fun k r' x hx => ⟨r' ⊗ₜ[R] ⟨x, hx⟩, rfl⟩
    have hT_mul : ∀ {i j : ℕ} {a b : R' ⊗[R] dR R S}, a ∈ T i → b ∈ T j → a * b ∈ T (i + j) := by
      rintro i j a b ⟨ua, rfl⟩ ⟨ub, rfl⟩
      induction ua using TensorProduct.induction_on with
      | zero => simp
      | add x y ihx ihy => rw [map_add, add_mul]; exact Submodule.add_mem _ ihx ihy
      | tmul r₁ x =>
        induction ub using TensorProduct.induction_on with
        | zero => simp
        | add x y ihx ihy => rw [map_add, mul_add]; exact Submodule.add_mem _ ihx ihy
        | tmul r₂ y =>
          change (r₁ ⊗ₜ[R] x.1) * (r₂ ⊗ₜ[R] y.1) ∈ T (i + j)
          rw [Algebra.TensorProduct.tmul_mul_tmul]
          exact htmul_mem (i + j) _ _ (deg_mul x.2 y.2)
    have hT_smul_s' : ∀ (k : ℕ) (s' : S') {a : R' ⊗[R] dR R S}, a ∈ T k → einv (algebraMap S' _ s') * a ∈ T k := by
      intro k s' a ha
      obtain ⟨t, rfl⟩ := baseEq.surjective s'
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add t₁ t₂ h1 h2 => rw [map_add, map_add, map_add, add_mul]; exact Submodule.add_mem _ h1 h2
      | tmul r' s =>
        have hs0 : einv (algebraMap S' _ (baseEq (r' ⊗ₜ[R] s))) ∈ T 0 := by
          have : einv (algebraMap S' _ (baseEq (r' ⊗ₜ[R] s))) = r' ⊗ₜ[R] algebraMap S (dR R S) s := by
            rw [heinv_alg]
            simp only [s'ToT, AlgHom.comp_apply]
            change (Algebra.TensorProduct.map (AlgHom.id R' R') (IsScalarTower.toAlgHom R S (dR R S)))
              (baseEq.symm (baseEq (r' ⊗ₜ[R] s))) = _
            rw [baseEq.symm_apply_apply]; rfl
          rw [this]
          exact htmul_mem 0 r' _ (by
            have h1 : (1 : dR R S) ∈ deg R S 0 :=
              Submodule.subset_span ⟨Fin.elim0, by simp [ExteriorAlgebra.ιMulti_apply]⟩
            simpa [Algebra.smul_def] using Submodule.smul_mem _ s h1)
        have := hT_mul hs0 ha
        rwa [zero_add] at this
    have hT_ι : ∀ ω' : KaehlerDifferential R' S', einv (ExteriorAlgebra.ι S' ω') ∈ T 1 := by
      intro ω'
      obtain ⟨u, rfl⟩ := kaehlerEq.surjective ω'
      induction u using TensorProduct.induction_on with
      | zero => simp
      | add u₁ u₂ h1 h2 => rw [map_add, map_add, map_add]; exact Submodule.add_mem _ h1 h2
      | tmul r' ω =>
        rw [heinv_ι, LinearEquiv.symm_apply_apply]
        simp only [ψ_raw, LinearMap.baseChange_tmul]
        exact htmul_mem 1 r' _ (Submodule.subset_span ⟨fun _ => ω, by simp [ExteriorAlgebra.ιMulti_apply]⟩)
    refine ⟨einv y, hright y, ?_⟩
    induction hy using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨f, rfl⟩ := ha
      have hprod : ∀ (k : ℕ) (g : Fin k → KaehlerDifferential R' S'),
          einv (ExteriorAlgebra.ιMulti S' k g) ∈ T k := by
        intro k
        induction k with
        | zero =>
          intro g
          simp only [ExteriorAlgebra.ιMulti_apply, List.ofFn_zero, List.prod_nil, map_one]
          exact htmul_mem 0 1 1 (Submodule.subset_span ⟨Fin.elim0, by simp [ExteriorAlgebra.ιMulti_apply]⟩)
        | succ k ih =>
          intro g
          have hsp : ExteriorAlgebra.ιMulti S' (k + 1) g =
              ExteriorAlgebra.ι S' (g 0) * ExteriorAlgebra.ιMulti S' k (fun i => g i.succ) := by
            rw [ExteriorAlgebra.ιMulti_apply, List.ofFn_succ, List.prod_cons, ExteriorAlgebra.ιMulti_apply]
          rw [hsp, map_mul]
          have := hT_mul (hT_ι (g 0)) (ih (fun i => g i.succ))
          rwa [show 1 + k = k + 1 by omega] at this
      exact hprod n f
    | zero => simp
    | add a b _ _ iha ihb => rw [map_add]; exact Submodule.add_mem _ iha ihb
    | smul s' a _ iha =>
      rw [Algebra.smul_def, map_mul]
      exact hT_smul_s' n s' iha
  exact ⟨e, hef_alg, hef_ι, hd_comm, hdeg_fwd, hdeg_bwd⟩

end OMA_mo_403667_proof

theorem OMA.solution : type_of% @OMA.S_mo_403667.main :=
  fun R S => OMA_mo_403667_proof.main_proof R S
