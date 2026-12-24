import OMAStatements.S_mo_360845
import Mathlib

-- Problem: mo-360845
-- Upstream: https://mathoverflow.net/questions/360845
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_360845
open MvPolynomial OMA.S_mo_360845
open KaehlerDifferential
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

theorem rel_eq : coeqRel R S = KaehlerDifferential.kerTotal R S := by
  unfold coeqRel KaehlerDifferential.kerTotal
  apply le_antisymm <;> rw [Submodule.span_le]
  · rintro _ ((⟨⟨a,b⟩, rfl⟩ | ⟨⟨a,b⟩, rfl⟩) | ⟨r,rfl⟩)
    · dsimp only
      rw [show Finsupp.single (a+b) (1:S) - Finsupp.single a 1 - Finsupp.single b 1 =
          -(Finsupp.single a 1 + Finsupp.single b 1 - Finsupp.single (a+b) 1) by abel]
      exact Submodule.neg_mem _ (Submodule.subset_span (Or.inl (Or.inl ⟨(a,b),rfl⟩)))
    · dsimp only
      rw [show Finsupp.single (a*b) (1:S) - a • Finsupp.single b 1 - b • Finsupp.single a 1 =
          -(Finsupp.single b a + Finsupp.single a b - Finsupp.single (a*b) 1) by
            simp only [Finsupp.smul_single, smul_eq_mul, mul_one]; abel]
      exact Submodule.neg_mem _ (Submodule.subset_span (Or.inl (Or.inr ⟨(a,b),rfl⟩)))
    · exact Submodule.subset_span (Or.inr ⟨r,rfl⟩)
  · rintro _ ((⟨⟨a,b⟩, rfl⟩ | ⟨⟨a,b⟩, rfl⟩) | ⟨r,rfl⟩)
    · dsimp only
      rw [show Finsupp.single a (1:S) + Finsupp.single b 1 - Finsupp.single (a+b) 1 =
        -(Finsupp.single (a+b) 1 - Finsupp.single a 1 - Finsupp.single b 1) by abel]
      exact Submodule.neg_mem _ (Submodule.subset_span (Or.inl (Or.inl ⟨(a,b),rfl⟩)))
    · dsimp only
      rw [show Finsupp.single b a + Finsupp.single a b - Finsupp.single (a*b) 1 =
        -(Finsupp.single (a*b) 1 - a • Finsupp.single b 1 - b • Finsupp.single a 1) by
          simp only [Finsupp.smul_single, smul_eq_mul, mul_one]; abel]
      exact Submodule.neg_mem _ (Submodule.subset_span (Or.inl (Or.inr ⟨(a,b),rfl⟩)))
    · exact Submodule.subset_span (Or.inr ⟨r,rfl⟩)

theorem partOne : ∃ e : coeqKaehler R S ≃ₗ[S] KaehlerDifferential R S,
    ∀ a : S, e (Submodule.Quotient.mk (Finsupp.single a (1 : S))) = D R S a := by
  refine ⟨(Submodule.quotEquivOfEq _ _ rel_eq).trans (quotKerTotalEquiv R S), ?_⟩
  intro a
  change (quotKerTotalEquiv R S) (Submodule.Quotient.mk (Finsupp.single a 1)) = _
  simp [quotKerTotalEquiv]

theorem chain {A M : Type} [CommRing A] [Algebra R A] [AddCommGroup M]
    [Module R M] [Module A M] {n : ℕ} (φ : MvPolynomial (Fin n) R →ₐ[R] A)
    (d : Derivation R A M) (p : MvPolynomial (Fin n) R) :
    d (φ p) = ∑ i, φ (pderiv i p) • d (φ (X i)) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C r => simp [← algebraMap_eq, Derivation.map_algebraMap]
  | add p q hp hq => simp [hp, hq, add_smul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    simp only [map_mul, Derivation.leibniz, hp,
      smul_eq_mul, map_add, add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]
    rw [add_right_cancel_iff]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [Pi.single_eq_of_ne hi.symm]
    · simp

theorem jac_id (n : ℕ) :
    polyJacobian (AlgHom.id R (MvPolynomial (Fin n) R)) = LinearMap.id := by
  classical
  apply LinearMap.ext
  intro v
  funext j
  change (∑ i, v i * pderiv j (X i)) = v j
  rw [Finset.sum_eq_single j (fun i _ h => by rw [pderiv_X_of_ne h]; simp) (by simp)]
  simp

theorem jac_comp {n m l : ℕ} (f : MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin m) R)
    (g : MvPolynomial (Fin m) R →ₐ[R] MvPolynomial (Fin l) R) :
    polyJacobian (g.comp f) = (polyJacobian g).comp (polyJacobian f) := by
  classical
  apply LinearMap.ext
  intro v
  funext j
  change (∑ i, g (f (v i)) * pderiv j (g (f (X i)))) =
    ∑ k, g (∑ i, f (v i) * pderiv k (f (X i))) * pderiv j (g (X k))
  simp_rw [chain g (pderiv j) (f (X _)), smul_eq_mul, Finset.mul_sum, map_sum, map_mul, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

theorem left_single {n m k : ℕ} (f : MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin m) R)
    (φ : MvPolynomial (Fin m) R →ₐ[R] S) (v : Fin k → MvPolynomial (Fin k) R) :
    polyMapLeft f (Finsupp.single φ v) = Finsupp.single (φ.comp f) v := by
  simp [polyMapLeft, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

theorem right_single {n m k : ℕ} (f : MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin m) R)
    (φ : MvPolynomial (Fin k) R →ₐ[R] S) (v : Fin n → MvPolynomial (Fin n) R) :
    polyMapRight f (Finsupp.single φ v) = Finsupp.single φ (polyJacobian f v) := by
  simp [polyMapRight, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single]

theorem wedge_single {n : ℕ} (φ : MvPolynomial (Fin n) R →ₐ[R] S)
    (v : Fin n → MvPolynomial (Fin n) R) :
    polyCoendWedge R S n (Finsupp.single φ v) = ∑ i, φ (v i) • D R S (φ (X i)) := by
  unfold polyCoendWedge
  rw [Finsupp.lsum_single]
  rfl

theorem wedge_natural {n m : ℕ} (f : MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin m) R) :
    (polyCoendWedge R S n).comp (polyMapLeft f) =
      (polyCoendWedge R S m).comp (polyMapRight f) := by
  apply Finsupp.lhom_ext
  intro φ v
  simp only [LinearMap.comp_apply, left_single, right_single, wedge_single, AlgHom.comp_apply]
  simp_rw [chain φ (D R S) (f (X _)), Finset.smul_sum, smul_smul]
  change (∑ i, ∑ j, (φ (f (v i)) * φ (pderiv j (f (X i)))) • D R S (φ (X j))) =
    ∑ j, φ (∑ i, f (v i) * pderiv j (f (X i))) • D R S (φ (X j))
  simp_rw [map_sum, map_mul, Finset.sum_smul]
  rw [Finset.sum_comm]

theorem nat_ext {η θ : DerNatTrans R S} (h : η.app = θ.app) : η = θ := by
  cases η
  cases θ
  cases h
  rfl

theorem lift_natural {M N : Type} [AddCommGroup M] [Module R M] [Module S M]
    [IsScalarTower R S M] [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N]
    (f : M →ₗ[S] N) (d : Derivation R S M) :
    (f.compDer d).liftKaehlerDifferential = f.comp d.liftKaehlerDifferential := by
  apply Derivation.liftKaehlerDifferential_unique
  ext a
  simp [Derivation.liftKaehlerDifferential_comp_D]

noncomputable def toNat : KaehlerDifferential R S →ₗ[S] DerNatTrans R S where
  toFun ω :=
    { app := fun _ _ _ _ _ d => d.liftKaehlerDifferential ω
      naturality := fun f d => by rw [lift_natural]; rfl }
  map_add' x y := by
    apply nat_ext
    funext M _ _ _ _ d
    exact map_add d.liftKaehlerDifferential x y
  map_smul' s x := by
    apply nat_ext
    funext M _ _ _ _ d
    exact map_smul d.liftKaehlerDifferential s x

theorem partThree : ∃ e : KaehlerDifferential R S ≃ₗ[S] DerNatTrans R S,
    ∀ (ω : KaehlerDifferential R S)
      (M : Type) [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
      (d : Derivation R S M), (e ω).app M d = d.liftKaehlerDifferential ω := by
  let e : KaehlerDifferential R S ≃ₗ[S] DerNatTrans R S :=
    { toNat with
      invFun := fun η => η.app _ (D R S)
      left_inv := by
        intro ω
        change (D R S).liftKaehlerDifferential ω = ω
        rw [Derivation.liftKaehlerDifferential_D]
        rfl
      right_inv := by
        intro η
        apply nat_ext
        funext M _ _ _ _ d
        change d.liftKaehlerDifferential (η.app _ (D R S)) = η.app M d
        rw [← η.naturality]
        congr 1
        ext a
        simp [Derivation.liftKaehlerDifferential_comp_D] }
  exact ⟨e, fun _ _ _ _ _ _ _ => rfl⟩

end OMA.Aux_mo_360845

namespace OMA.Aux_mo_360845
open MvPolynomial OMA.S_mo_360845 KaehlerDifferential
variable {R S M : Type} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M]
variable (κ : ∀ n : ℕ, PolyProfunctor R S n n →ₗ[R] M)
variable (hκ : ∀ {n m : ℕ} (f : MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin m) R),
    (κ n).comp (polyMapLeft f) = (κ m).comp (polyMapRight f))

noncomputable def pairVal (s a : S) : M :=
  κ 2 (Finsupp.single (aeval ![s,a]) (fun j => X 0 * pderiv j (X 1)))

include hκ

theorem pair_eval {n : ℕ} (φ : MvPolynomial (Fin n) R →ₐ[R] S)
    (c p : MvPolynomial (Fin n) R) :
    pairVal κ (φ c) (φ p) =
      κ n (Finsupp.single φ (fun j => c * pderiv j p)) := by
  let f : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin n) R := aeval ![c,p]
  have he : φ.comp f = aeval ![φ c, φ p] := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [f]
  have h := LinearMap.congr_fun (hκ f)
      (Finsupp.single φ (fun j : Fin 2 => X 0 * pderiv j (X 1)))
  simp only [LinearMap.comp_apply, left_single, right_single, he] at h
  unfold pairVal
  rw [h]
  congr 2
  funext j
  change (∑ i : Fin 2, f (X 0 * pderiv i (X 1)) * pderiv j (f (X i))) = _
  simp [Fin.sum_univ_two, f]

theorem pair_add_left (s t a : S) :
    pairVal κ (s+t) a = pairVal κ s a + pairVal κ t a := by
  let φ : MvPolynomial (Fin 3) R →ₐ[R] S := aeval ![s,t,a]
  have h := pair_eval κ hκ φ (X 0 + X 1) (X 2)
  have h₁ := pair_eval κ hκ φ (X 0) (X 2)
  have h₂ := pair_eval κ hκ φ (X 1) (X 2)
  simp [φ] at h h₁ h₂
  rw [h,h₁,h₂, ← map_add, ← Finsupp.single_add]
  congr 2
  funext j
  simp [add_mul]

theorem pair_smul_left (r : R) (s a : S) :
    pairVal κ (r • s) a = r • pairVal κ s a := by
  let φ : MvPolynomial (Fin 2) R →ₐ[R] S := aeval ![s,a]
  have h := pair_eval κ hκ φ (C r * X 0) (X 1)
  have h₁ := pair_eval κ hκ φ (X 0) (X 1)
  simp [φ, ← Algebra.smul_def] at h h₁
  rw [h,h₁, ← map_smul, Finsupp.smul_single]
  congr 2
  funext j
  simp [Algebra.smul_def, mul_assoc]

theorem pair_add_right (s a b : S) :
    pairVal κ s (a+b) = pairVal κ s a + pairVal κ s b := by
  let φ : MvPolynomial (Fin 3) R →ₐ[R] S := aeval ![s,a,b]
  have h := pair_eval κ hκ φ (X 0) (X 1 + X 2)
  have h₁ := pair_eval κ hκ φ (X 0) (X 1)
  have h₂ := pair_eval κ hκ φ (X 0) (X 2)
  simp [φ] at h h₁ h₂
  rw [h,h₁,h₂, ← map_add, ← Finsupp.single_add]
  congr 2
  funext j
  simp [mul_add]

theorem pair_mul_right (s a b : S) :
    pairVal κ s (a*b) = pairVal κ (s*a) b + pairVal κ (s*b) a := by
  let φ : MvPolynomial (Fin 3) R →ₐ[R] S := aeval ![s,a,b]
  have h := pair_eval κ hκ φ (X 0) (X 1 * X 2)
  have h₁ := pair_eval κ hκ φ (X 0 * X 1) (X 2)
  have h₂ := pair_eval κ hκ φ (X 0 * X 2) (X 1)
  simp [φ] at h h₁ h₂
  rw [h,h₁,h₂, ← map_add, ← Finsupp.single_add]
  congr 2
  funext j
  simp [mul_add, mul_assoc]

theorem pair_const (s : S) (r : R) :
    pairVal κ s (algebraMap R S r) = 0 := by
  let φ : MvPolynomial (Fin 1) R →ₐ[R] S := aeval (fun _ => s)
  have h := pair_eval κ hκ φ (X 0) (C r)
  rw [show (fun j => X 0 * pderiv j (C r) : Fin 1 → MvPolynomial (Fin 1) R) = 0 by
    funext j; simp] at h
  simpa [φ] using h

noncomputable def freeMap : (S →₀ S) →ₗ[R] M :=
  Finsupp.lsum R fun a =>
    { toFun := fun s => pairVal κ s a
      map_add' := fun s t => pair_add_left κ hκ s t a
      map_smul' := fun r s => pair_smul_left κ hκ r s a }

theorem free_single (a s : S) :
    freeMap κ hκ (Finsupp.single a s) = pairVal κ s a := by
  simp [freeMap, Finsupp.lsum_single]

theorem free_kills (x : S →₀ S) (hx : x ∈ KaehlerDifferential.kerTotal R S) :
    freeMap κ hκ x = 0 := by
  unfold KaehlerDifferential.kerTotal at hx
  have h : ∀ s : S, freeMap κ hκ (s • x) = 0 := by
    induction hx using Submodule.span_induction with
    | mem y hy =>
      intro s
      rcases hy with ((⟨⟨a,b⟩,rfl⟩ | ⟨⟨a,b⟩,rfl⟩) | ⟨r,rfl⟩)
      · simp [smul_sub, smul_add, Finsupp.smul_single, smul_eq_mul, free_single,
          pair_add_right κ hκ]
      · dsimp only
        simp only [smul_sub, smul_add, Finsupp.smul_single, map_sub, map_add,
          smul_eq_mul, free_single, mul_one, pair_mul_right κ hκ, sub_self]
      · simp [Finsupp.smul_single, free_single, pair_const κ hκ]
    | zero => simp
    | add y z hy hz hy' hz' => intro s; simp [smul_add, hy' s, hz' s]
    | smul a y hy hy' => intro s; rw [smul_smul, hy']
  simpa using h 1

noncomputable def fromWedge : KaehlerDifferential R S →ₗ[R] M :=
  ((KaehlerDifferential.kerTotal R S).restrictScalars R).liftQ (freeMap κ hκ)
    (fun x hx => free_kills κ hκ x hx) ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv R (KaehlerDifferential.kerTotal R S)).symm.toLinearMap ∘ₗ
    ((quotKerTotalEquiv R S).symm.restrictScalars R).toLinearMap

theorem fromWedge_pair (s a : S) :
    fromWedge κ hκ (s • D R S a) = pairVal κ s a := by
  have eq : quotKerTotalEquiv R S (Submodule.Quotient.mk (Finsupp.single a s)) =
      s • D R S a := by simp [quotKerTotalEquiv]
  rw [← eq]
  simp [fromWedge]
  exact free_single κ hκ a s

omit hκ in
theorem sum_single_pi {n : ℕ} (v : Fin n → MvPolynomial (Fin n) R) :
    (∑ i, fun j => v i * pderiv j (X i)) = v := by
  classical
  funext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    rw [pderiv_X_of_ne hi, mul_zero]
  · simp

theorem fromWedge_spec (n : ℕ) :
    (fromWedge κ hκ).comp (polyCoendWedge R S n) = κ n := by
  classical
  apply Finsupp.lhom_ext
  intro φ v
  simp only [LinearMap.comp_apply, wedge_single, map_sum, fromWedge_pair]
  simp_rw [pair_eval κ hκ]
  rw [← map_sum]
  change κ n (∑ i, (Finsupp.lsingle (R := R) φ) (fun j => v i * pderiv j (X i))) = _
  rw [← map_sum]
  change κ n (Finsupp.single φ (∑ i, fun j => v i * pderiv j (X i))) = _
  rw [sum_single_pi]

theorem partUniversal :
    ∃! u : KaehlerDifferential R S →ₗ[R] M,
      ∀ n, u.comp (polyCoendWedge R S n) = κ n := by
  refine ⟨fromWedge κ hκ, fromWedge_spec κ hκ, ?_⟩
  intro u hu
  apply LinearMap.ext
  intro ω
  obtain ⟨x, rfl⟩ := KaehlerDifferential.linearCombination_surjective R S ω
  have h :
      u.comp ((Finsupp.linearCombination S (D R S)).restrictScalars R) =
      (fromWedge κ hκ).comp ((Finsupp.linearCombination S (D R S)).restrictScalars R) := by
    apply Finsupp.lhom_ext
    intro a s
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      Finsupp.linearCombination_single, fromWedge_pair]
    have hw : polyCoendWedge R S 2 (Finsupp.single (aeval ![s,a])
        (fun j : Fin 2 => X 0 * pderiv j (X 1))) = s • D R S a := by
      rw [wedge_single]
      simp [Fin.sum_univ_two]
    rw [← hw]
    exact LinearMap.congr_fun (hu 2) _
  exact LinearMap.congr_fun h x

end OMA.Aux_mo_360845

open OMA.S_mo_360845 OMA.Aux_mo_360845 MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_360845.main := by
  intro R S _ _ _
  refine ⟨partOne, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, partThree⟩
  · intro n k
    apply Finsupp.lhom_ext
    intro φ v
    rw [left_single]
    simp
  · intro n m l k f g
    apply Finsupp.lhom_ext
    intro φ v
    simp only [LinearMap.comp_apply, left_single]
    rfl
  · intro k n
    apply Finsupp.lhom_ext
    intro φ v
    rw [right_single, jac_id]
    rfl
  · intro k n m l f g
    apply Finsupp.lhom_ext
    intro φ v
    simp only [LinearMap.comp_apply, right_single, jac_comp]
  · intro n₁ n₂ m₁ m₂ f g
    apply Finsupp.lhom_ext
    intro φ v
    simp only [LinearMap.comp_apply, left_single, right_single]
  · intro n m f
    exact wedge_natural f
  · intro M _ _ κ hκ
    exact partUniversal κ hκ
