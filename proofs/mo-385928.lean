import OMAStatements.S_mo_385928

open scoped TensorProduct
open OMA.S_mo_385928 Polynomial TrivSqZeroExt Module
open Algebra.TensorProduct

namespace OMA.P_mo_385928

noncomputable section

abbrev K := DualNumber ℤ
def p : ℤ[X] := X * (X - 2)
abbrev A := AdjoinRoot p
def q : A[X] := 2 * X
abbrev B := AdjoinRoot q

def dualMap {R S : Type} [CommRing R] [CommRing S]
    (f : R →ₐ[ℤ] S) : DualNumber R →ₐ[ℤ] DualNumber S :=
  DualNumber.lift ⟨⟨(inlAlgHom ℤ S S).comp f, DualNumber.eps⟩,
    DualNumber.eps_mul_eps, fun _ => Commute.all _ _⟩

lemma dualMap_fst {R S : Type} [CommRing R] [CommRing S]
    (f : R →ₐ[ℤ] S) (z : DualNumber R) :
    (dualMap f z).fst = f z.fst := by
  simp [dualMap, DualNumber.lift_apply_apply]

lemma dualMap_snd {R S : Type} [CommRing R] [CommRing S]
    (f : R →ₐ[ℤ] S) (z : DualNumber R) :
    (dualMap f z).snd = f z.snd := by
  simp [dualMap, DualNumber.lift_apply_apply]

variable (R : Type) [CommRing R]

def toDual : R ⊗[ℤ] K →ₐ[ℤ] DualNumber R :=
  Algebra.TensorProduct.lift (inlAlgHom ℤ R R) (dualMap (Algebra.ofId ℤ R))
    (fun _ _ => Commute.all _ _)

def fromDual : DualNumber R →ₐ[ℤ] R ⊗[ℤ] K :=
  DualNumber.lift ⟨⟨includeLeft, (1 : R) ⊗ₜ[ℤ] (DualNumber.eps : K)⟩,
    by simp [tmul_mul_tmul, DualNumber.eps_mul_eps], fun _ => Commute.all _ _⟩

lemma toDual_left (r : R) : toDual R (r ⊗ₜ[ℤ] (1 : K)) = inl r := by
  simp [toDual]

lemma toDual_eps : toDual R ((1 : R) ⊗ₜ[ℤ] (DualNumber.eps : K)) = DualNumber.eps := by
  simp [toDual, dualMap]

lemma fromDual_left (r : R) : fromDual R (inl r) = r ⊗ₜ[ℤ] (1 : K) := by
  simp [fromDual]

lemma fromDual_eps : fromDual R DualNumber.eps = (1 : R) ⊗ₜ[ℤ] (DualNumber.eps : K) := by
  simp [fromDual]

def tensorDual : R ⊗[ℤ] K ≃ₐ[ℤ] DualNumber R :=
  AlgEquiv.ofAlgHom (toDual R) (fromDual R)
    (by
      apply DualNumber.algHom_ext'
      · apply AlgHom.ext
        intro r
        change toDual R (fromDual R (inl r)) = inl r
        rw [fromDual_left, toDual_left]
      · apply LinearMap.ext
        intro r
        change toDual R (fromDual R (r • (DualNumber.eps : DualNumber R))) =
          r • (DualNumber.eps : DualNumber R)
        rw [← inl_mul_eq_smul, map_mul, map_mul, fromDual_left, fromDual_eps,
          toDual_left, toDual_eps])
    (by
      apply Algebra.TensorProduct.ext
      · apply AlgHom.ext
        intro r
        change fromDual R (toDual R (r ⊗ₜ[ℤ] (1 : K))) = r ⊗ₜ[ℤ] (1 : K)
        rw [toDual_left, fromDual_left]
      · apply DualNumber.algHom_ext
        change fromDual R (toDual R ((1 : R) ⊗ₜ[ℤ] (DualNumber.eps : K))) = _
        rw [toDual_eps, fromDual_eps]
        rfl)

lemma toDual_natural {S : Type} [CommRing S] (f : R →ₐ[ℤ] S) :
    (toDual S).comp (Algebra.TensorProduct.map f (AlgHom.id ℤ K)) =
      (dualMap f).comp (toDual R) := by
  apply Algebra.TensorProduct.ext
  · apply AlgHom.ext
    intro r
    change toDual S ((Algebra.TensorProduct.map f (AlgHom.id ℤ K)) (r ⊗ₜ[ℤ] (1 : K))) =
      dualMap f (toDual R (r ⊗ₜ[ℤ] (1 : K)))
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, toDual_left, toDual_left]
    simp [dualMap]
  · apply DualNumber.algHom_ext
    simp [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, toDual_eps, dualMap]

variable {R}

-- The scalar coordinate a satisfies a(a - 2) = 0, so a - 1 has square one.
-- This removes the factor a - 1 from the equation for the other coordinate.
lemma root_pair (z : DualNumber R) :
    p.eval₂ (algebraMap ℤ (DualNumber R)) z = 0 ↔
      z.fst * (z.fst - 2) = 0 ∧ (2 : R) * z.snd = 0 := by
  have he : p.eval₂ (algebraMap ℤ (DualNumber R)) z = z * (z - 2) := by
    simp [p]
  have hfst : (2 : DualNumber R).fst = 2 := rfl
  have hsnd : (2 : DualNumber R).snd = 0 := rfl
  have hs : (z * (z - 2)).snd = (z.fst - 1) * (2 * z.snd) := by
    simp only [DualNumber.snd_mul, fst_sub, snd_sub, hfst, hsnd, sub_zero]
    ring
  rw [he]
  constructor
  · intro hz
    have hf : z.fst * (z.fst - 2) = 0 := by
      simpa only [fst_mul, fst_sub, fst_zero, hfst] using
        congrArg (TrivSqZeroExt.fst : DualNumber R → R) hz
    have hg : (z.fst - 1) * (2 * z.snd) = 0 := by
      simpa only [hs, snd_zero] using congrArg (TrivSqZeroExt.snd : DualNumber R → R) hz
    exact ⟨hf, by linear_combination (z.fst - 1) * hg - (2 * z.snd) * hf⟩
  · rintro ⟨hf, hg⟩
    apply TrivSqZeroExt.ext
    · simpa only [fst_mul, fst_sub, fst_zero, hfst] using hf
    · simp [hs, hg]

lemma p_root : (AdjoinRoot.root p) * (AdjoinRoot.root p - 2) = 0 := by
  have h : ((X : ℤ[X]) * (X - 2)).eval₂ (AdjoinRoot.of p) (AdjoinRoot.root p) = 0 :=
    AdjoinRoot.eval₂_root p
  rw [eval₂_mul, eval₂_X, eval₂_sub, eval₂_X, eval₂_ofNat] at h
  exact h

lemma q_root : (2 : B) * AdjoinRoot.root q = 0 := by
  have h : ((2 : A[X]) * X).eval₂ (AdjoinRoot.of q) (AdjoinRoot.root q) = 0 :=
    AdjoinRoot.eval₂_root q
  rw [eval₂_mul, eval₂_X, eval₂_ofNat] at h
  exact h

def toB {R : Type} [CommRing R] (a b : R)
    (ha : a * (a - 2) = 0) (hb : 2 * b = 0) : B →ₐ[ℤ] R :=
  AdjoinRoot.liftAlgHom q
    (AdjoinRoot.liftAlgHom p (Algebra.ofId ℤ R) a (by simpa [p] using ha))
    b (by simpa only [q, eval₂_mul, eval₂_ofNat, eval₂_X] using hb)

lemma toB_x (a b : R) (ha hb) :
    toB a b ha hb (AdjoinRoot.of q (AdjoinRoot.root p)) = a := by
  simp [toB]

lemma toB_y (a b : R) (ha hb) : toB a b ha hb (AdjoinRoot.root q) = b := by
  simp [toB]

def universalDual : A →ₐ[ℤ] DualNumber B :=
  AdjoinRoot.liftAlgHom p (Algebra.ofId ℤ (DualNumber B))
    (inl (AdjoinRoot.of q (AdjoinRoot.root p)) + inr (AdjoinRoot.root q)) (by
      change p.eval₂ (algebraMap ℤ (DualNumber B)) _ = 0
      apply (root_pair _).mpr
      refine ⟨?_, ?_⟩
      · simpa only [map_zero, map_mul, map_sub, map_ofNat, fst_add, fst_inl, fst_inr,
          add_zero] using congrArg (AdjoinRoot.of q) p_root
      · simpa using q_root)

def universal : A →ₐ[ℤ] B ⊗[ℤ] K := (fromDual B).comp universalDual

lemma universal_fst : (toDual B (universal (AdjoinRoot.root p))).fst =
    AdjoinRoot.of q (AdjoinRoot.root p) := by
  change ((tensorDual B) ((tensorDual B).symm (universalDual (AdjoinRoot.root p)))).fst = _
  simp [universalDual]

lemma universal_snd : (toDual B (universal (AdjoinRoot.root p))).snd =
    AdjoinRoot.root q := by
  change ((tensorDual B) ((tensorDual B).symm (universalDual (AdjoinRoot.root p)))).snd = _
  simp [universalDual]

lemma comparison_fst (f : B →ₐ[ℤ] R) :
    (toDual R ((Algebra.TensorProduct.map f (AlgHom.id ℤ K)) (universal (AdjoinRoot.root p)))).fst =
      f (AdjoinRoot.of q (AdjoinRoot.root p)) := by
  refine (congrArg (TrivSqZeroExt.fst : DualNumber R → R)
    (AlgHom.congr_fun (toDual_natural B f) (universal (AdjoinRoot.root p)))).trans ?_
  exact (dualMap_fst (R := B) f (toDual B (universal (AdjoinRoot.root p)))).trans
    (congrArg f universal_fst)

lemma comparison_snd (f : B →ₐ[ℤ] R) :
    (toDual R ((Algebra.TensorProduct.map f (AlgHom.id ℤ K)) (universal (AdjoinRoot.root p)))).snd =
      f (AdjoinRoot.root q) := by
  refine (congrArg (TrivSqZeroExt.snd : DualNumber R → R)
    (AlgHom.congr_fun (toDual_natural B f) (universal (AdjoinRoot.root p)))).trans ?_
  exact (dualMap_snd (R := B) f (toDual B (universal (AdjoinRoot.root p)))).trans
    (congrArg f universal_snd)

lemma represents : Represents ℤ A K B universal := by
  intro R _ rAlg
  have hAlg : rAlg = Ring.toIntAlgebra R := Subsingleton.elim _ _
  subst rAlg
  constructor
  · intro f g h
    have hr := AlgHom.congr_fun h (AdjoinRoot.root p)
    have hfst := congrArg (fun z : R ⊗[ℤ] K => (toDual R z).fst) hr
    have hsnd := congrArg (fun z : R ⊗[ℤ] K => (toDual R z).snd) hr
    apply AdjoinRoot.algHom_ext'
    · apply AdjoinRoot.algHom_ext
      simpa only [AlgHom.comp_apply, AdjoinRoot.coe_ofAlgHom, comparison_fst] using hfst
    · simpa only [AlgHom.comp_apply, comparison_snd] using hsnd
  · intro g
    let z := toDual R (g (AdjoinRoot.root p))
    have hz : p.eval₂ (algebraMap ℤ (DualNumber R)) z = 0 := by
      exact AdjoinRoot.aeval_algHom_eq_zero p ((toDual R).comp g)
    obtain ⟨ha, hb⟩ := (root_pair z).mp hz
    refine ⟨toB z.fst z.snd ha hb, AdjoinRoot.algHom_ext ?_⟩
    apply (tensorDual R).injective
    apply TrivSqZeroExt.ext
    · exact (comparison_fst _).trans (toB_x _ _ _ _)
    · exact (comparison_snd _).trans (toB_y _ _ _ _)

lemma derivation_A_zero (d : Derivation ℤ A A) : d = 0 := by
  let x := AdjoinRoot.root p
  have hx : x * (x - 2) = 0 := p_root
  have hd : (x - 1) * (2 * d x) = 0 := by
    have h := congrArg d hx
    have hd2 : d (2 : A) = 0 := d.map_natCast 2
    simp [Derivation.map_sub, smul_eq_mul, hd2] at h
    linear_combination h
  have h2 : (2 : A) * d x = 0 := by
    linear_combination (x - 1) * hd - (2 * d x) * hx
  have hp : p.Monic := by
    simpa [p] using monic_X.mul (monic_X_sub_C (2 : ℤ))
  let : Module.Free ℤ A := hp.free_adjoinRoot
  have hsmul : (2 : ℤ) • d x = 0 := by
    simpa [Algebra.smul_def] using h2
  have hdx : d x = 0 := (smul_eq_zero.mp hsmul).resolve_left (by norm_num)
  ext a
  obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective a
  change d (AdjoinRoot.mk p f) = 0
  rw [← AdjoinRoot.aeval_eq, d.map_aeval, show d (AdjoinRoot.root p) = 0 from hdx, smul_zero]

def AtoMod : A →ₐ[ℤ] ZMod 2 :=
  AdjoinRoot.liftAlgHom p (Algebra.ofId ℤ (ZMod 2)) 0 (by simp [p])

lemma y_ne_zero : AdjoinRoot.root q ≠ 0 := by
  let hom : B →ₐ[ℤ] (ZMod 2)[X] := AdjoinRoot.liftAlgHom q
    ((Algebra.ofId (ZMod 2) (ZMod 2)[X]).restrictScalars ℤ |>.comp AtoMod)
    X (by simp only [q, eval₂_mul, eval₂_ofNat, eval₂_X,
      CharP.ofNat_eq_zero (ZMod 2)[X] 2, zero_mul])
  intro h
  have he : hom (AdjoinRoot.root q) = X := by simp [hom]
  rw [h, map_zero] at he
  exact X_ne_zero he.symm

-- This derivation preserves the ideal generated by 2X and sends X to X.
def euler : Derivation A A[X] A[X] :=
  (X : A[X]) • (Polynomial.derivative' : Derivation A A[X] A[X])

lemma euler_descends (f : A[X]) (hf : AdjoinRoot.mkₐ q f = 0) :
    AdjoinRoot.mkₐ q (euler f) = 0 := by
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_eq_zero.mp hf
  have hq : AdjoinRoot.mkₐ q q = 0 := AdjoinRoot.mk_eq_zero.mpr dvd_rfl
  have he : euler q = q := by
    change X * derivative q = q
    simp only [q, derivative_mul, derivative_ofNat, derivative_X, zero_mul, zero_add, mul_one]
    exact mul_comm _ _
  rw [euler.leibniz, smul_eq_mul, smul_eq_mul, he, map_add, map_mul, map_mul, hq]
  simp

lemma mkq_surjective : Function.Surjective (AdjoinRoot.mkₐ q) :=
  AdjoinRoot.mk_surjective

def derivationB : Derivation ℤ B B :=
  (euler.liftOfSurjective (f := AdjoinRoot.mkₐ q) mkq_surjective
    euler_descends).restrictScalars ℤ

lemma derivationB_y : derivationB (AdjoinRoot.root q) = AdjoinRoot.root q := by
  change euler.liftOfSurjective (f := AdjoinRoot.mkₐ q) mkq_surjective
    euler_descends (AdjoinRoot.mkₐ q X) = AdjoinRoot.mkₐ q X
  rw [Derivation.liftOfSurjective_apply]
  congr 1
  change X * derivative (X : A[X]) = X
  rw [derivative_X, mul_one]

def dualBasis : Basis (Fin 2) ℤ K :=
  (Basis.finTwoProd ℤ).map
    { toFun := fun r => (r.1, r.2)
      invFun := fun r => (r.fst, r.snd)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

end

end OMA.P_mo_385928

open OMA.P_mo_385928 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_385928.main) := by
  intro h
  let : Module.Free ℤ K := Module.Free.of_basis dualBasis
  let : Module.Finite ℤ K := Module.Finite.of_basis dualBasis
  obtain ⟨e⟩ := h ℤ A K B universal represents
  let : Subsingleton (Module.Dual A (Ω[A⁄ℤ])) :=
    ⟨fun f g => (KaehlerDifferential.linearMapEquivDerivation (R := ℤ) (S := A) (M := A)).injective
      ((derivation_A_zero _).trans (derivation_A_zero _).symm)⟩
  have he := e.injective (Subsingleton.elim (e derivationB.liftKaehlerDifferential) (e 0))
  have hd : derivationB = 0 := by
    apply Derivation.ext
    intro b
    have hb := LinearMap.congr_fun he (KaehlerDifferential.D ℤ B b)
    simpa using hb
  exact y_ne_zero (by simpa [derivationB_y] using Derivation.congr_fun hd (AdjoinRoot.root q))
