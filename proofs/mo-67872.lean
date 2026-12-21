import OMAStatements.S_mo_67872

open scoped TensorProduct
open OMA.S_mo_67872

namespace OMA.P_mo_67872

section Scalars

variable (p N : ℕ) [Fact p.Prime] [Fact (¬ p ∣ N)]

lemma baseInjective : Function.Injective (algebraMap (Base N) ℚ_[p]) := by
  apply IsLocalization.injective_of_map_algebraMap_zero (M := Submonoid.powers (N : ℤ))
  intro z hz
  have h : (z : ℚ_[p]) = 0 := by simpa using hz
  have hz' : z = 0 := Int.cast_eq_zero.mp h
  simp [hz']

lemma awayInjective : Function.Injective (awayToField p N) := by
  apply IsLocalization.injective_of_map_algebraMap_zero
    (M := Submonoid.powers ((p : ℤ) * (N : ℤ))) (f := (awayToField p N).toRingHom)
  intro z hz
  have h : (z : ℚ_[p]) = 0 := by simpa using hz
  have hz' : z = 0 := Int.cast_eq_zero.mp h
  simp [hz']

lemma padicInjective : Function.Injective (padicToField p N) :=
  IsFractionRing.injective ℤ_[p] ℚ_[p]

/-- A fraction with denominator a power of pN lies in the base ring if it is p-adically integral. -/
lemma patchScalars (s : Away p N) (t : ℤ_[p]) (h : awayToField p N s = padicToField p N t) :
    ∃ r : Base N, algebraMap (Base N) (Away p N) r = s ∧ algebraMap (Base N) ℤ_[p] r = t := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hN : N ≠ 0 := fun hN => (Fact.out : ¬ p ∣ N) (hN ▸ dvd_zero p)
  have hNnorm : ‖(N : ℚ_[p])‖ = 1 :=
    Padic.norm_natCast_eq_one_iff.mpr
      ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr (Fact.out : ¬ p ∣ N))
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj ((p : ℤ) * (N : ℤ)) s
  have haK : awayToField p N s * ((p : ℚ_[p]) * (N : ℚ_[p])) ^ n = (a : ℚ_[p]) := by
    simpa using congrArg (awayToField p N) ha
  have ht : ‖padicToField p N t‖ ≤ 1 := PadicInt.norm_le_one t
  have hd : (p : ℤ) ^ n ∣ a := by
    apply (Padic.norm_int_le_pow_iff_dvd a n).mp
    rw [← haK, h, norm_mul, mul_pow, norm_mul, Padic.norm_p_pow,
      norm_pow (N : ℚ_[p]), hNnorm, one_pow, mul_one]
    exact mul_le_of_le_one_left (by positivity) ht
  obtain ⟨b, hb⟩ := hd
  let r : Base N := algebraMap ℤ (Base N) b * IsLocalization.Away.invSelf (N : ℤ) ^ n
  have hr : r * algebraMap ℤ (Base N) (N : ℤ) ^ n = algebraMap ℤ (Base N) b := by
    dsimp [r]
    rw [mul_assoc, ← mul_pow, mul_comm
      (IsLocalization.Away.invSelf (N : ℤ) : (Base N)), IsLocalization.Away.mul_invSelf, one_pow,
      mul_one]
  have hrK : algebraMap (Base N) ℚ_[p] r * (N : ℚ_[p]) ^ n = (b : ℚ_[p]) := by
    simpa using congrArg (algebraMap (Base N) ℚ_[p]) hr
  have hrS : awayToField p N (algebraMap (Base N) (Away p N) r) = awayToField p N s := by
    rw [(awayToField p N).commutes]
    apply mul_right_cancel₀ (b := ((p : ℚ_[p]) * (N : ℚ_[p])) ^ n) (by simp [hp, hN])
    rw [haK, hb, Int.cast_mul, Int.cast_pow, Int.cast_natCast, mul_pow]
    rw [mul_left_comm, hrK]
  refine ⟨r, awayInjective p N hrS, padicInjective p N ?_⟩
  calc
    padicToField p N (algebraMap (Base N) ℤ_[p] r) = algebraMap (Base N) ℚ_[p] r := (padicToField p N).commutes r
    _ = awayToField p N s := by simpa only [(awayToField p N).commutes] using hrS
    _ = padicToField p N t := h

lemma baseAwayInjective : Function.Injective (algebraMap (Base N) (Away p N)) := by
  intro x y h
  apply baseInjective p N
  simpa only [(awayToField p N).commutes] using congrArg (awayToField p N) h

end Scalars

section Coordinates

variable {R S K M ι : Type} [CommRing R] [CommRing S] [CommRing K]
  [Algebra R S] [Algebra R K] [AddCommGroup M] [Module R M]

lemma compare_tmul (φ : S →ₐ[R] K) (s : S) (m : M) :
    TensorProduct.map φ.toLinearMap (LinearMap.id (R := R) (M := M)) (s ⊗ₜ m) =
      φ s ⊗ₜ m := rfl

lemma repr_compare (b : Module.Basis ι R M) (φ : S →ₐ[R] K) (x : S ⊗[R] M) (i : ι) :
    (b.baseChange K).repr (TensorProduct.map φ.toLinearMap (LinearMap.id (R := R)) x) i =
      φ ((b.baseChange S).repr x i) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul s m => simp
  | add x y hx hy => simp [hx, hy]

lemma pureInjective (b : Module.Basis ι R M) (h : Function.Injective (algebraMap R S)) :
    Function.Injective (fun m : M => (1 ⊗ₜ m : S ⊗[R] M)) := by
  intro m n he
  apply b.repr.injective
  ext i
  apply h
  simpa [Algebra.algebraMap_eq_smul_one] using
    congrArg (fun x => (b.baseChange S).repr x i) he

end Coordinates

section PatchElement

variable (p N : ℕ) [Fact p.Prime] [Fact (¬ p ∣ N)]
variable {M ι : Type} [AddCommGroup M] [Module (Base N) M] [Fintype ι]

/-- Patch the coefficients of an element in a basis over the base ring. -/
lemma patchElement (b : Module.Basis ι (Base N) M)
    (s : Away p N ⊗[Base N] M) (t : ℤ_[p] ⊗[Base N] M)
    (h : TensorProduct.map (awayToField p N).toLinearMap (LinearMap.id (R := Base N)) s =
      TensorProduct.map (padicToField p N).toLinearMap (LinearMap.id (R := Base N)) t) :
    ∃ m : M, (1 ⊗ₜ m : Away p N ⊗[Base N] M) = s ∧
      (1 ⊗ₜ m : ℤ_[p] ⊗[Base N] M) = t := by
  classical
  have hc (i : ι) : awayToField p N ((b.baseChange (Away p N)).repr s i) =
      padicToField p N ((b.baseChange ℤ_[p]).repr t i) := by
    simpa only [repr_compare] using
      congrArg (fun x => (b.baseChange ℚ_[p]).repr x i) h
  choose c hcS hcT using fun i => patchScalars p N _ _ (hc i)
  let m : M := ∑ i, c i • b i
  have hm (i : ι) : b.repr m i = c i := by
    exact congrFun (b.repr_sum_self c) i
  refine ⟨m, (b.baseChange (Away p N)).repr.injective ?_,
    (b.baseChange ℤ_[p]).repr.injective ?_⟩ <;>
      ext i <;> simp [hm, ← Algebra.algebraMap_eq_smul_one, hcS, hcT]

end PatchElement

section CompareEquivs

variable {R S K M P : Type} [CommRing R] [CommRing S] [CommRing K]
  [Algebra R S] [Algebra R K]
  [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P]

noncomputable def compare (φ : S →ₐ[R] K) (M : Type) [AddCommGroup M] [Module R M] :
    S ⊗[R] M →ₗ[R] K ⊗[R] M :=
  TensorProduct.map φ.toLinearMap LinearMap.id

lemma compare_smul (φ : S →ₐ[R] K) (s : S) (x : S ⊗[R] M) :
    compare φ M (s • x) = φ s • compare φ M x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul t m => simp [compare, TensorProduct.smul_tmul']
  | add x y hx hy => simp [smul_add, hx, hy]

/-- Extend a local linear map to the common field. -/
noncomputable def enlarge (φ : S →ₐ[R] K) (f : S ⊗[R] M →ₗ[S] S ⊗[R] P) :
    K ⊗[R] M →ₗ[K] K ⊗[R] P :=
  ((compare φ P).comp ((f.restrictScalars R).comp (TensorProduct.mk R S M 1))).liftBaseChange K

lemma enlarge_tmul (φ : S →ₐ[R] K) (f : S ⊗[R] M →ₗ[S] S ⊗[R] P) (k : K) (m : M) :
    enlarge φ f (k ⊗ₜ m) = k • compare φ P (f (1 ⊗ₜ m)) := rfl

lemma enlarge_compare (φ : S →ₐ[R] K) (f : S ⊗[R] M →ₗ[S] S ⊗[R] P) (x : S ⊗[R] M) :
    enlarge φ f (compare φ M x) = compare φ P (f x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul s m =>
    change enlarge φ f (TensorProduct.map φ.toLinearMap LinearMap.id (s ⊗ₜ m)) = _
    rw [compare_tmul, enlarge_tmul, ← compare_smul, ← map_smul]
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  | add x y hx hy => simp [hx, hy]

lemma enlarge_injective (φ : S →ₐ[R] K) (e : S ⊗[R] M ≃ₗ[S] S ⊗[R] P) :
    Function.Injective (enlarge φ e.toLinearMap) := by
  apply Function.LeftInverse.injective (g := enlarge φ e.symm.toLinearMap)
  have hcomp : (enlarge φ e.symm.toLinearMap).comp (enlarge φ e.toLinearMap) =
      LinearMap.id := by
    apply LinearMap.restrictScalars_injective R
    apply TensorProduct.ext'
    intro k m
    change enlarge φ e.symm.toLinearMap (enlarge φ e.toLinearMap (k ⊗ₜ m)) = k ⊗ₜ m
    rw [enlarge_tmul, map_smul, enlarge_compare]
    change k • compare φ M (e.symm (e (1 ⊗ₜ m))) = k ⊗ₜ m
    rw [LinearEquiv.symm_apply_apply]
    simp [compare, TensorProduct.smul_tmul']
  exact fun x => LinearMap.congr_fun hcomp x

end CompareEquivs

section Descend

variable (p N : ℕ) [Fact p.Prime] [Fact (¬ p ∣ N)]
variable {A B : Type} [CommRing A] [CommRing B]
  [HopfAlgebra (Base N) A] [HopfAlgebra (Base N) B]

lemma agree_symm
    (eU : (Away p N ⊗[Base N] A) ≃ₐc[Away p N] (Away p N ⊗[Base N] B))
    (eP : (ℤ_[p] ⊗[Base N] A) ≃ₐc[ℤ_[p]] (ℤ_[p] ⊗[Base N] B))
    (h : Agree p N eU eP) : Agree p N eU.symm eP.symm := by
  let fU := eU.toAlgEquiv.toLinearEquiv
  let fP := eP.toAlgEquiv.toLinearEquiv
  have he : enlarge (awayToField p N) fU.toLinearMap =
      enlarge (padicToField p N) fP.toLinearMap := by
    apply LinearMap.restrictScalars_injective (Base N)
    apply TensorProduct.ext'
    intro k a
    change enlarge (awayToField p N) fU.toLinearMap (k ⊗ₜ a) =
      enlarge (padicToField p N) fP.toLinearMap (k ⊗ₜ a)
    rw [enlarge_tmul, enlarge_tmul]
    exact congrArg (k • ·) (h a)
  intro b
  change compare (awayToField p N) A (fU.symm (1 ⊗ₜ b)) =
    compare (padicToField p N) A (fP.symm (1 ⊗ₜ b))
  apply enlarge_injective (awayToField p N) fU
  conv_rhs => rw [he]
  rw [enlarge_compare, enlarge_compare]
  change compare (awayToField p N) B (fU (fU.symm (1 ⊗ₜ b))) =
    compare (padicToField p N) B (fP (fP.symm (1 ⊗ₜ b)))
  simp [compare]

lemma descendAlgHom [Module.Free (Base N) B] [Module.Finite (Base N) B]
    (eU : (Away p N ⊗[Base N] A) ≃ₐc[Away p N] (Away p N ⊗[Base N] B))
    (eP : (ℤ_[p] ⊗[Base N] A) ≃ₐc[ℤ_[p]] (ℤ_[p] ⊗[Base N] B))
    (h : Agree p N eU eP) :
    ∃ f : A →ₐ[Base N] B,
      (∀ a : A, (1 ⊗ₜ f a : Away p N ⊗[Base N] B) = eU (1 ⊗ₜ a)) ∧
      (∀ a : A, (1 ⊗ₜ f a : ℤ_[p] ⊗[Base N] B) = eP (1 ⊗ₜ a)) := by
  classical
  let b := Module.Free.chooseBasis (Base N) B
  choose f hfU hfP using fun a => patchElement p N b _ _ (h a)
  have hi := pureInjective b (baseAwayInjective p N)
  let jA : A →ₐ[Base N] Away p N ⊗[Base N] A := Algebra.TensorProduct.includeRight
  let jB : B →ₐ[Base N] Away p N ⊗[Base N] B := Algebra.TensorProduct.includeRight
  have hl (a : A) : jB (f a) = eU (jA a) := hfU a
  let g : A →ₐ[Base N] B :=
    { toFun := f
      map_zero' := by
        apply hi
        change jB (f 0) = jB 0
        simp [hl]
      map_one' := by
        apply hi
        change jB (f 1) = jB 1
        rw [hl]
        calc
          eU (jA 1) = eU 1 := congrArg (fun x => eU x) jA.map_one'
          _ = 1 := map_one eU
          _ = jB 1 := jB.map_one'.symm
      map_add' := by
        intro x y
        apply hi
        change jB (f (x + y)) = jB (f x + f y)
        simp [hl]
      map_mul' := by
        intro x y
        apply hi
        change jB (f (x * y)) = jB (f x * f y)
        simp [hl]
      commutes' := by
        intro r
        apply hi
        change jB (f (algebraMap (Base N) A r)) = jB (algebraMap (Base N) B r)
        rw [hl, jA.commutes, jB.commutes,
          IsScalarTower.algebraMap_apply (Base N) (Away p N) (Away p N ⊗[Base N] A),
          IsScalarTower.algebraMap_apply (Base N) (Away p N) (Away p N ⊗[Base N] B)]
        exact eU.toAlgEquiv.commutes _ }
  exact ⟨g, hfU, hfP⟩

end Descend

section Coalgebra

open Bialgebra

variable {R S A B : Type} [CommRing R] [CommRing S] [Algebra R S]
  [CommRing A] [CommRing B]

noncomputable def doubleMap (S : Type) [CommRing S] [Algebra R S]
    (A : Type) [CommRing A] [Algebra R A] :
    A ⊗[R] A →+* (S ⊗[R] A) ⊗[S] (S ⊗[R] A) :=
  Algebra.TensorProduct.mapRingHom (algebraMap R S)
    (Algebra.TensorProduct.includeRight (R := R) (A := S) (B := A)).toRingHom
    (Algebra.TensorProduct.includeRight (R := R) (A := S) (B := A)).toRingHom
    (by ext; simp [← IsScalarTower.algebraMap_eq])
    (by ext; simp [← IsScalarTower.algebraMap_eq])

section AlgebraMaps

variable [Algebra R A] [Algebra R B]

lemma double_tmul (a b : A) :
    doubleMap (R := R) S A (a ⊗ₜ b) =
      (1 ⊗ₜ a : S ⊗[R] A) ⊗ₜ[S] (1 ⊗ₜ b : S ⊗[R] A) :=
  Algebra.TensorProduct.mapRingHom_tmul _ _ _ _ _ _ _

lemma double_coeff {ι : Type} (b : Module.Basis ι R B) (x : B ⊗[R] B) (i : ι × ι) :
    ((b.baseChange S).tensorProduct (b.baseChange S)).repr (doubleMap (R := R) S B x) i =
      algebraMap R S ((b.tensorProduct b).repr x i) := by
  obtain ⟨i, j⟩ := i
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul m n =>
    simp [double_tmul, ← Algebra.algebraMap_eq_smul_one, smul_eq_mul]
  | add x y hx hy => simp [hx, hy]

lemma double_injective {ι : Type} (b : Module.Basis ι R B)
    (h : Function.Injective (algebraMap R S)) :
    Function.Injective (doubleMap (R := R) S B) := by
  intro x y he
  apply (b.tensorProduct b).repr.injective
  ext i
  apply h
  simpa only [double_coeff] using
    congrArg (fun z => ((b.baseChange S).tensorProduct (b.baseChange S)).repr z i) he

lemma double_natural (f : A →ₐ[R] B) (e : S ⊗[R] A →ₐ[S] S ⊗[R] B)
    (h : ∀ a : A, (1 ⊗ₜ f a : S ⊗[R] B) = e (1 ⊗ₜ a)) (x : A ⊗[R] A) :
    doubleMap (R := R) S B (Algebra.TensorProduct.map f f x) =
      Algebra.TensorProduct.map e e (doubleMap (R := R) S A x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul m n => simp [double_tmul, h]
  | add x y hx hy => simp [hx, hy]

end AlgebraMaps

variable [Bialgebra R A] [Bialgebra R B]

lemma double_comul (a : A) :
    doubleMap (R := R) S A (comulAlgHom R A a) =
      comulAlgHom S (S ⊗[R] A) (1 ⊗ₜ a) := by
  exact (RingHom.congr_fun (Bialgebra.comul_includeRight (R := R) (A := S) (B := A)) a).symm

lemma base_counit (a : A) :
    algebraMap R S (counitAlgHom R A a) = counitAlgHom S (S ⊗[R] A) (1 ⊗ₜ a) :=
  (AlgHom.congr_fun
    (Bialgebra.counitAlgHom_comp_includeRight (R := R) (A := S) (B := A)) a).symm

/-- The counit and comultiplication identities can be tested after injective base change. -/
lemma descendCoalgebra {ι : Type} (b : Module.Basis ι R B)
    (hi : Function.Injective (algebraMap R S)) (f : A ≃ₐ[R] B)
    (e : (S ⊗[R] A) ≃ₐc[S] (S ⊗[R] B))
    (h : ∀ a : A, (1 ⊗ₜ f a : S ⊗[R] B) = e (1 ⊗ₜ a)) :
    ∃ g : A ≃ₐc[R] B, ∀ a, g a = f a := by
  refine ⟨BialgEquiv.ofAlgEquiv f ?_ ?_, fun _ => rfl⟩
  · apply AlgHom.ext
    intro a
    apply hi
    change algebraMap R S (counitAlgHom R B (f a)) = algebraMap R S (counitAlgHom R A a)
    rw [base_counit, base_counit, h]
    exact AlgHom.congr_fun (BialgHomClass.counitAlgHom_comp e) (1 ⊗ₜ a)
  · apply AlgHom.ext
    intro a
    simp only [AlgHom.comp_apply]
    apply double_injective (S := S) b hi
    rw [double_natural f.toAlgHom e.toAlgEquiv.toAlgHom h, double_comul, double_comul]
    calc
      _ = comulAlgHom S (S ⊗[R] B) (e (1 ⊗ₜ a)) :=
        AlgHom.congr_fun (BialgHomClass.map_comp_comulAlgHom e) (1 ⊗ₜ a)
      _ = _ := congrArg (comulAlgHom S (S ⊗[R] B)) (h a).symm

end Coalgebra

end OMA.P_mo_67872

open OMA.P_mo_67872 in
theorem OMA.solution : type_of% @OMA.S_mo_67872.main := by
  intro p N hp hpN A B hA hB hHA hHB hFA hMA hFB hMB eU eP h
  obtain ⟨f, hfU, hfP⟩ := descendAlgHom p N eU eP h
  obtain ⟨g, hgU, _⟩ := descendAlgHom p N eU.symm eP.symm (agree_symm p N eU eP h)
  have hiA := pureInjective (Module.Free.chooseBasis (Base N) A) (baseAwayInjective p N)
  have hiB := pureInjective (Module.Free.chooseBasis (Base N) B) (baseAwayInjective p N)
  let fIso : A ≃ₐ[Base N] B :=
    { f with
      invFun := g
      left_inv := by
        intro a
        apply hiA
        change (1 ⊗ₜ g (f a) : Away p N ⊗[Base N] A) = 1 ⊗ₜ a
        rw [hgU, hfU, BialgEquiv.symm_apply_apply]
      right_inv := by
        intro b
        apply hiB
        change (1 ⊗ₜ f (g b) : Away p N ⊗[Base N] B) = 1 ⊗ₜ b
        rw [hfU, hgU, BialgEquiv.apply_symm_apply] }
  obtain ⟨e, he⟩ := descendCoalgebra (Module.Free.chooseBasis (Base N) B)
    (baseAwayInjective p N) fIso eU hfU
  refine ⟨e, ⟨?_, ?_⟩, ?_⟩
  · intro a
    rw [he]
    exact hfU a
  · intro a
    rw [he]
    exact hfP a
  · intro e' he'
    apply BialgEquiv.ext
    intro a
    exact hiB ((he'.1 a).trans (by rw [he]; exact (hfU a).symm))
