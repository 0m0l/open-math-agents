import OMAStatements.S_mo_126899

/-!
Purely algebraic proof of the Milnor number upper bound `(d - 1)^n` for isolated complex
hypersurface singularities (both affine and projective charts):
1. Part 2 (projective charts) reduces immediately to Part 1 via `totalDegree (chartEquation F σ) ≤ d`.
2. Translation moves `p` to `0`, and edge cases `n = 0` and `d = 1` are handled directly.
3. Using Mathlib's Rees theorem (`ModuleCat.exists_isRegular_tfae`), associated primes, and Krull's
   height bound, we prove that the `n` partial derivatives form a regular sequence in `LocalRingAt 0`.
4. Every syzygy of a regular sequence is a Koszul syzygy, allowing us to lift `ℂ`-linear independence
   from `LocalRingAt 0 ⧸ J` to `K[x] ⧸ (g_i + t x_i^(d-1))` over `K = FractionRing (Polynomial ℂ)`.
5. A matrix-determinant evaluation at `s = 0` (`s = t⁻¹`) and degree-filtration induction prove that
   the `(d - 1)^n` monomials `{x^α : ∀ i, α i < d - 1}` span `K[x] ⧸ (g_i + t x_i^(d-1))`.
-/

namespace OMA.P_mo_126899

open MvPolynomial Ideal CategoryTheory Abelian RingTheory.Sequence
open OMA.S_mo_126899
open scoped Pointwise BigOperators

/-! ### Section 1: Total degree bounds and reduction of Part 2 to Part 1 -/

lemma totalDegree_eval₂_le {R : Type*} [CommSemiring R] {n m : ℕ}
    (g : Fin m → MvPolynomial (Fin n) R) (hg : ∀ i, (g i).totalDegree ≤ 1)
    (q : MvPolynomial (Fin m) R) :
    (eval₂ C g q).totalDegree ≤ q.totalDegree := by
  rw [eval₂_eq]
  apply totalDegree_finsetSum_le
  intro s hs
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ i ∈ s.support, (g i ^ s i).totalDegree
      ≤ ∑ i ∈ s.support, s i := by
        apply Finset.sum_le_sum
        intro i _
        refine (totalDegree_pow _ _).trans ?_
        simpa using Nat.mul_le_mul_left (s i) (hg i)
    _ = s.degree := by rw [Finsupp.degree]; rfl
    _ ≤ q.totalDegree := le_totalDegree hs

lemma chartEquation_totalDegree_le {n d : ℕ} (F : CoordinateRing (n + 1))
    (σ : Equiv.Perm (Fin (n + 1))) (hF : F.IsHomogeneous d) :
    (chartEquation F σ).totalDegree ≤ d := by
  unfold chartEquation
  rw [coe_eval₂Hom]
  refine (totalDegree_eval₂_le _ ?_ _).trans ?_
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp [totalDegree_X]
  · exact (totalDegree_rename_le _ _).trans hF.totalDegree_le

lemma totalDegree_pderiv_le {n : ℕ} (i : Fin n) (f : CoordinateRing n) :
    (pderiv i f).totalDegree ≤ f.totalDegree - 1 := by
  rw [totalDegree, Finset.sup_le_iff]
  intro s hs
  have hne : coeff s (pderiv i f) ≠ 0 := mem_support_iff.mp hs
  rw [coeff_pderiv] at hne
  have hne' : coeff (s + Finsupp.single i 1) f ≠ 0 := by
    intro h0
    apply hne
    simp [h0]
  have hle : (s + Finsupp.single i 1).degree ≤ f.totalDegree :=
    le_totalDegree (mem_support_iff.mpr hne')
  have hdeg : (s + Finsupp.single i 1).degree = s.degree + 1 := by
    rw [map_add, Finsupp.degree_single]
  change s.degree ≤ f.totalDegree - 1
  omega

/-! ### Section 2: Translation to the origin and edge cases -/

noncomputable def transEquiv {n : ℕ} (p : Fin n → ℂ) : CoordinateRing n ≃ₐ[ℂ] CoordinateRing n :=
  AlgEquiv.ofAlgHom
    (aeval (fun i : Fin n => (X i : CoordinateRing n) + C (p i)))
    (aeval (fun i : Fin n => (X i : CoordinateRing n) - C (p i)))
    (by
      apply algHom_ext
      intro i
      simp)
    (by
      apply algHom_ext
      intro i
      simp)

lemma eval_zero_transEquiv {n : ℕ} (p : Fin n → ℂ) (q : CoordinateRing n) :
    eval 0 (transEquiv p q) = eval p q := by
  induction q using MvPolynomial.induction_on with
  | C c => simp [transEquiv]
  | add q₁ q₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
  | mul_X q i hq =>
    rw [map_mul, map_mul, map_mul, hq]
    simp [transEquiv]

lemma pderiv_transEquiv {n : ℕ} (p : Fin n → ℂ) (i : Fin n) (q : CoordinateRing n) :
    pderiv i (transEquiv p q) = transEquiv p (pderiv i q) := by
  induction q using MvPolynomial.induction_on with
  | C c => simp [transEquiv]
  | add q₁ q₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | mul_X q j hq =>
    have hxj : transEquiv p (X j) = X j + C (p j) := by simp [transEquiv]
    rw [map_mul, hxj, pderiv_mul, pderiv_mul, hq, map_add, map_add, map_mul, map_mul, hxj]
    by_cases hij : j = i <;> simp [pderiv_X, hij]

lemma totalDegree_transEquiv_le {n : ℕ} (p : Fin n → ℂ) (q : CoordinateRing n) :
    (transEquiv p q).totalDegree ≤ q.totalDegree := by
  change (aeval (fun i : Fin n => (X i : CoordinateRing n) + C (p i)) q).totalDegree ≤ q.totalDegree
  rw [aeval_eq_eval₂Hom, coe_eval₂Hom]
  apply totalDegree_eval₂_le
  intro i
  refine (totalDegree_add _ _).trans ?_
  simp [totalDegree_X]

lemma transEquiv_pointIdeal_primeCompl {n : ℕ} (p : Fin n → ℂ) :
    (pointIdeal p).primeCompl.map (transEquiv p).toRingHom.toMonoidHom =
      (pointIdeal 0).primeCompl := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    change eval 0 (transEquiv p x) ≠ 0
    rw [eval_zero_transEquiv]
    exact hx
  · intro hy
    refine ⟨(transEquiv p).symm y, ?_, (transEquiv p).apply_symm_apply y⟩
    change eval p ((transEquiv p).symm y) ≠ 0
    rw [← eval_zero_transEquiv p, (transEquiv p).apply_symm_apply]
    exact hy

noncomputable def localTransEquiv {n : ℕ} (p : Fin n → ℂ) :
    LocalRingAt p ≃ₐ[ℂ] LocalRingAt (n := n) 0 :=
  IsLocalization.algEquivOfAlgEquiv (LocalRingAt p) (LocalRingAt (n := n) 0)
    (transEquiv p) (transEquiv_pointIdeal_primeCompl p)

lemma map_localJacobian_localTransEquiv {n : ℕ} (p : Fin n → ℂ) (f : CoordinateRing n) :
    (localJacobian f p).map (localTransEquiv p).toRingHom =
      localJacobian (transEquiv p f) 0 := by
  unfold localJacobian
  rw [Ideal.map_map]
  have hcomp : (localTransEquiv p).toRingHom.comp (algebraMap (CoordinateRing n) (LocalRingAt p)) =
      (algebraMap (CoordinateRing n) (LocalRingAt 0)).comp (transEquiv p).toRingHom := by
    apply RingHom.ext
    intro x
    change localTransEquiv p (algebraMap (CoordinateRing n) (LocalRingAt p) x) =
      algebraMap (CoordinateRing n) (LocalRingAt 0) (transEquiv p x)
    exact IsLocalization.algEquivOfAlgEquiv_eq (transEquiv_pointIdeal_primeCompl p) x
  rw [hcomp, ← Ideal.map_map, Ideal.map_span]
  congr 2
  ext y
  simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i, pderiv_transEquiv p i f⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i, (pderiv_transEquiv p i f).symm⟩

noncomputable def jacobianQuotTransEquiv {n : ℕ} (p : Fin n → ℂ) (f : CoordinateRing n) :
    (LocalRingAt p ⧸ localJacobian f p) ≃ₗ[ℂ]
      (LocalRingAt (n := n) 0 ⧸ localJacobian (transEquiv p f) 0) :=
  (Ideal.quotientEquivAlg (localJacobian f p) (localJacobian (transEquiv p f) 0)
    (localTransEquiv p) (map_localJacobian_localTransEquiv p f).symm).toLinearEquiv

lemma milnorBound_zero_iff {n d : ℕ} (f : CoordinateRing n) (p : Fin n → ℂ) :
    milnorBound f p d ↔ milnorBound (transEquiv p f) 0 d := by
  have e := jacobianQuotTransEquiv p f
  constructor
  · intro h hf0 hpd hfin
    have hfin' : Module.Finite ℂ (LocalRingAt p ⧸ localJacobian f p) :=
      Module.Finite.equiv e.symm
    have hf0' : eval p f = 0 := by rw [← eval_zero_transEquiv p f]; exact hf0
    have hpd' : ∀ i, eval p (pderiv i f) = 0 := fun i => by
      rw [← eval_zero_transEquiv p, ← pderiv_transEquiv p i f]
      exact hpd i
    rw [← e.finrank_eq]
    exact h hf0' hpd' hfin'
  · intro h hf0 hpd hfin
    have hfin' : Module.Finite ℂ (LocalRingAt 0 ⧸ localJacobian (transEquiv p f) 0) :=
      Module.Finite.equiv e
    have hf0' : eval 0 (transEquiv p f) = 0 := by rw [eval_zero_transEquiv]; exact hf0
    have hpd' : ∀ i, eval 0 (pderiv i (transEquiv p f)) = 0 := fun i => by
      rw [pderiv_transEquiv, eval_zero_transEquiv]
      exact hpd i
    rw [e.finrank_eq]
    exact h hf0' hpd' hfin'

lemma milnorBound_dim_zero (d : ℕ) (f : CoordinateRing 0) :
    milnorBound f 0 d := by
  intro _ _ _
  have hJ : localJacobian f 0 = ⊥ := by
    unfold localJacobian
    have hrange : Set.range (fun i : Fin 0 => pderiv i f) = ∅ := Set.range_eq_empty _
    rw [hrange, Ideal.span_empty, Ideal.map_bot]
  let e1 : CoordinateRing 0 ≃ₐ[ℂ] ℂ := MvPolynomial.isEmptyAlgEquiv ℂ (Fin 0)
  have hxe : ∀ x : CoordinateRing 0, eval 0 x = e1 x := fun x => by
    induction x using MvPolynomial.induction_on with
    | C c => rw [eval_C]; exact (e1.commutes c).symm
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | mul_X _ i _ => exact i.elim0
  have hu : (pointIdeal (n := 0) 0).primeCompl ≤ IsUnit.submonoid (CoordinateRing 0) := by
    intro x hx
    have hx0 : eval 0 x ≠ 0 := hx
    have hne : e1 x ≠ 0 := hxe x ▸ hx0
    exact isUnit_iff_exists_inv.mpr ⟨e1.symm (e1 x)⁻¹, by
      apply e1.injective
      rw [map_mul, e1.apply_symm_apply, mul_inv_cancel₀ hne, map_one]⟩
  let e2 : LocalRingAt (n := 0) 0 ≃ₐ[ℂ] ℂ :=
    ((IsLocalization.atUnits (CoordinateRing 0) (pointIdeal (n := 0) 0).primeCompl
      (S := LocalRingAt (n := 0) 0) hu).symm.restrictScalars ℂ).trans e1
  have e3 : (LocalRingAt (n := 0) 0 ⧸ localJacobian f 0) ≃ₗ[ℂ] ℂ := by
    rw [hJ]
    exact (Submodule.quotEquivOfEqBot ⊥ rfl).trans e2.toLinearEquiv
  rw [e3.finrank_eq, Module.finrank_self, pow_zero]

lemma not_finite_localRingAt_of_pos {n : ℕ} (hn : 0 < n) :
    ¬ Module.Finite ℂ (LocalRingAt (n := n) 0) := by
  intro hfin
  let i0 : Fin n := ⟨0, hn⟩
  let v : ℕ → LocalRingAt (n := n) 0 :=
    fun k => algebraMap (CoordinateRing n) (LocalRingAt 0) ((X i0 : CoordinateRing n) ^ k)
  have hli : LinearIndependent ℂ v := by
    have hinj : Function.Injective (algebraMap (CoordinateRing n) (LocalRingAt (n := n) 0)) :=
      IsLocalization.injective (LocalRingAt (n := n) 0)
        (fun x (hx : x ∈ (pointIdeal (n := n) 0).primeCompl) =>
          mem_nonZeroDivisors_iff_ne_zero.mpr (by
            intro h0
            apply hx
            change eval 0 x = 0
            rw [h0, map_zero]))
    have hli0 : LinearIndependent ℂ (fun k : ℕ => (X i0 : CoordinateRing n) ^ k) := by
      rw [linearIndependent_iff']
      intro s c hc k hk
      have hcoeff := congrArg (MvPolynomial.coeff (Finsupp.single i0 k)) hc
      rw [coeff_sum, coeff_zero] at hcoeff
      simp only [coeff_smul, smul_eq_mul, X_pow_eq_monomial, coeff_monomial] at hcoeff
      rw [Finset.sum_eq_single k] at hcoeff
      · simpa using hcoeff
      · intro j _ hjk
        have hne : Finsupp.single i0 j ≠ Finsupp.single i0 k := by
          intro h
          exact hjk (by simpa using congrArg (fun f => f i0) h)
        simp [hne]
      · intro hk'
        exact (hk' hk).elim
    exact hli0.map' (IsScalarTower.toAlgHom ℂ (CoordinateRing n) (LocalRingAt 0)).toLinearMap
      (LinearMap.ker_eq_bot.mpr hinj)
  let m := Module.finrank ℂ (LocalRingAt (n := n) 0) + 1
  have hli_m : LinearIndependent ℂ (fun k : Fin m => v k.val) :=
    hli.comp Fin.val Fin.val_injective
  have hle := hli_m.fintype_card_le_finrank
  simp [m] at hle

/-! ### Section 3: Regular sequences in `LocalRingAt 0` via Rees's theorem -/

lemma isWeaklyRegular_X_list (n : ℕ) :
    IsWeaklyRegular (CoordinateRing n)
      (List.ofFn (fun i : Fin n => (X i : CoordinateRing n))) := by
  induction n with
  | zero =>
    simp [IsWeaklyRegular.nil]
  | succ n ih =>
    rw [List.ofFn_succ, isWeaklyRegular_cons_iff]
    constructor
    · exact mul_right_injective₀ (X_ne_zero (0 : Fin (n + 1)))
    · let φ : CoordinateRing (n + 1) →ₐ[ℂ] CoordinateRing n :=
        aeval (Fin.cases (0 : CoordinateRing n) (fun i => (X i : CoordinateRing n)))
      have hsurj : Function.Surjective φ := by
        intro q
        refine ⟨rename Fin.succ q, ?_⟩
        induction q using MvPolynomial.induction_on with
        | C c => simp [φ]
        | add a b ha hb => rw [map_add, map_add, ha, hb]
        | mul_X a i ha => rw [map_mul, map_mul, ha]; simp [φ]
      have hker : RingHom.ker φ.toRingHom = Ideal.span {(X 0 : CoordinateRing (n + 1))} := by
        apply le_antisymm
        · intro q hq
          rw [RingHom.mem_ker] at hq
          rw [Ideal.mem_span_singleton]
          refine ⟨∑ s ∈ q.support,
              monomial (s - Finsupp.single 0 1) (coeff s q), ?_⟩
          rw [Finset.mul_sum]
          conv_lhs => rw [q.as_sum]
          refine Finset.sum_congr rfl fun s hs => ?_
          have hs0 : 0 < s 0 := by
            by_contra hle
            have hs0' : s 0 = 0 := Nat.eq_zero_of_not_pos hle
            have hcoeff0 : coeff (s.comapDomain Fin.succ (Fin.succ_injective n).injOn) (φ q) = 0 := by
              change coeff _ (φ.toRingHom q) = 0
              rw [hq, coeff_zero]
            have hφ_eval : ∀ r : CoordinateRing (n + 1),
                coeff (s.comapDomain Fin.succ (Fin.succ_injective n).injOn) (φ r) =
                  coeff s r := by
              intro r
              induction r using MvPolynomial.induction_on' with
              | monomial d c =>
                change coeff (s.comapDomain Fin.succ (Fin.succ_injective n).injOn)
                    (aeval (Fin.cases (motive := fun _ => CoordinateRing n) (0 : CoordinateRing n)
                      (fun i => (X i : CoordinateRing n))) (monomial d c)) = _
                rw [aeval_monomial, algebraMap_eq,
                  Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
                by_cases hd0 : d 0 = 0
                · have hprod : ∏ i : Fin (n + 1),
                      (Fin.cases (motive := fun _ => CoordinateRing n) (0 : CoordinateRing n)
                        (fun j => (X j : CoordinateRing n)) i) ^ d i =
                      monomial (d.comapDomain Fin.succ (Fin.succ_injective n).injOn) 1 := by
                    rw [Fin.prod_univ_succ]
                    simp only [Fin.cases_zero, hd0, pow_zero, one_mul, Fin.cases_succ]
                    rw [monomial_eq, map_one, one_mul, Finsupp.prod_of_support_subset _
                      (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
                    refine Finset.prod_congr rfl fun i _ => ?_
                    simp [Finsupp.comapDomain_apply]
                  rw [hprod, C_mul_monomial, mul_one, coeff_monomial, coeff_monomial]
                  by_cases heq : d = s
                  · subst heq; simp
                  · have hne : d.comapDomain Fin.succ (Fin.succ_injective n).injOn ≠
                        s.comapDomain Fin.succ (Fin.succ_injective n).injOn := by
                      intro h
                      apply heq
                      ext i
                      refine Fin.cases ?_ (fun j => ?_) i
                      · rw [hd0, hs0']
                      · simpa [Finsupp.comapDomain_apply] using congrArg (fun f => f j) h
                    simp [hne, heq]
                · have hprod : ∏ i : Fin (n + 1),
                      (Fin.cases (motive := fun _ => CoordinateRing n) (0 : CoordinateRing n)
                        (fun j => (X j : CoordinateRing n)) i) ^ d i = 0 := by
                    rw [Fin.prod_univ_succ]
                    simp [hd0]
                  have hne : d ≠ s := fun h => hd0 (h ▸ hs0')
                  rw [hprod, mul_zero, coeff_zero, coeff_monomial, if_neg hne]
              | add a b ha hb => simp [map_add, ha, hb]
            rw [hφ_eval q] at hcoeff0
            exact (mem_support_iff.mp hs) hcoeff0
          have hsupp : Finsupp.single (0 : Fin (n + 1)) 1 + (s - Finsupp.single 0 1) = s := by
            ext j
            refine Fin.cases ?_ (fun i => ?_) j
            · simp; omega
            · simp
          rw [X, monomial_mul, one_mul, hsupp]
        · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
          change φ (X 0) = 0
          simp [φ]
      have htop_eq : (X 0 : CoordinateRing (n + 1)) • (⊤ : Ideal (CoordinateRing (n + 1))) =
          RingHom.ker φ.toRingHom := by
        rw [hker, ← Submodule.ideal_span_singleton_smul]
        exact Ideal.mul_top _
      let eQuot : QuotSMulTop (X 0 : CoordinateRing (n + 1)) (CoordinateRing (n + 1)) ≃+*
          CoordinateRing n :=
        (Ideal.quotEquivOfEq htop_eq).trans (RingHom.quotientKerEquivOfSurjective hsurj)
      have heQuot_smul : ∀ (r : CoordinateRing (n + 1))
          (x : QuotSMulTop (X 0 : CoordinateRing (n + 1)) (CoordinateRing (n + 1))),
          eQuot (r • x) = φ r • eQuot x := by
        intro r x
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        change eQuot (Ideal.Quotient.mk _ (r * y)) = φ r * eQuot (Ideal.Quotient.mk _ y)
        rw [map_mul, map_mul]
        rfl
      have hmap : List.map φ.toRingHom (List.ofFn (fun i : Fin n => (X i.succ : CoordinateRing (n + 1)))) =
          List.ofFn (fun i : Fin n => (X i : CoordinateRing n)) := by
        rw [List.map_ofFn]
        congr 1
        ext i
        simp [φ]
      have hcongr := eQuot.toAddEquiv.isWeaklyRegular_congr
        (as := List.ofFn (fun i : Fin n => (X i.succ : CoordinateRing (n + 1))))
        (bs := List.map φ.toRingHom (List.ofFn (fun i : Fin n => (X i.succ : CoordinateRing (n + 1)))))
        (List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun r _ x => heQuot_smul r x))
      rw [hcongr, hmap]
      exact ih

lemma isRegular_X_local (n : ℕ) :
    IsRegular (LocalRingAt (n := n) 0)
      (List.ofFn (fun i : Fin n =>
        algebraMap (CoordinateRing n) (LocalRingAt (n := n) 0) (X i))) := by
  have h1 := (isWeaklyRegular_X_list n).isRegular_of_isLocalization_of_mem
    (LocalRingAt (n := n) 0) (pointIdeal (n := n) 0) (by
      intro r hr
      rw [List.mem_ofFn] at hr
      rcases hr with ⟨i, rfl⟩
      change eval 0 (X i) = 0
      simp)
  rwa [List.map_ofFn] at h1

lemma ringKrullDim_quotient_add_one_le {R : Type*} [CommRing R]
    (p q : Ideal R) [p.IsPrime] [q.IsPrime] (hpq : p < q) :
    ringKrullDim (R ⧸ q) + 1 ≤ ringKrullDim (R ⧸ p) := by
  obtain ⟨x, hxq, hxp⟩ := SetLike.exists_of_lt hpq
  have hx_ne : Ideal.Quotient.mk p x ≠ 0 := by
    rwa [ne_eq, Ideal.Quotient.eq_zero_iff_mem]
  exact ringKrullDim_succ_le_of_surjective (Ideal.Quotient.factor hpq.le)
    (Ideal.Quotient.factor_surjective hpq.le)
    (mem_nonZeroDivisors_iff_ne_zero.mpr hx_ne)
    (Ideal.Quotient.eq_zero_iff_mem.mpr hxq)

lemma depth_le_ringKrullDim_of_isAssociatedPrime {R : Type*} [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] (k : ℕ)
    {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]
    (rs : List R) (hlen : rs.length = k) (hmem : ∀ r ∈ rs, r ∈ IsLocalRing.maximalIdeal R)
    (hreg : IsRegular M rs) {p : Ideal R} (hp : p ∈ associatedPrimes R M) :
    (k : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ p) := by
  induction k generalizing M rs p with
  | zero =>
    have : p.IsPrime := hp.isPrime
    exact ringKrullDim_nonneg_of_nontrivial
  | succ k ih =>
    match rs with
    | [] => simp at hlen
    | x :: rs' =>
      simp only [List.length_cons, Nat.add_left_inj] at hlen
      simp only [List.mem_cons, forall_eq_or_imp] at hmem
      simp only [isRegular_cons_iff] at hreg
      have hp_prime : p.IsPrime := hp.isPrime
      obtain ⟨_, m₀, hm₀⟩ := isAssociatedPrime_iff.mp hp
      have hm₀_ne : m₀ ≠ 0 := by
        intro h0
        apply hp_prime.ne_top
        rw [hm₀, h0]
        ext r
        simp [Submodule.mem_colon_singleton]
      have hx_not_mem : x ∉ p := by
        intro hxp
        rw [hm₀] at hxp
        have hxm : x • m₀ = 0 := by simpa [Submodule.mem_colon_singleton] using hxp
        exact hm₀_ne (hreg.1.right_eq_zero_of_smul hxm)
      let N : Submodule R M :=
        { carrier := { m : M | ∀ a ∈ p, a • m = 0 }
          add_mem' := fun {u v} hu hv a ha => by rw [smul_add, hu a ha, hv a ha, add_zero]
          zero_mem' := fun a _ => smul_zero a
          smul_mem' := fun r {u} hu a ha => by rw [smul_comm, hu a ha, smul_zero] }
      have hm₀_mem : m₀ ∈ N := fun a ha => by
        rw [hm₀] at ha
        simpa [Submodule.mem_colon_singleton] using ha
      have hN_nontriv : Nontrivial N := ⟨⟨⟨m₀, hm₀_mem⟩, 0, fun h => hm₀_ne (congrArg Subtype.val h)⟩⟩
      have hQ_nontriv : Nontrivial (QuotSMulTop x N) := by
        rw [Submodule.Quotient.nontrivial_iff]
        intro htop
        have hle : (⊤ : Submodule R N) ≤ IsLocalRing.maximalIdeal R • (⊤ : Submodule R N) := by
          calc (⊤ : Submodule R N) = x • (⊤ : Submodule R N) := htop.symm
            _ ≤ IsLocalRing.maximalIdeal R • (⊤ : Submodule R N) := by
                rintro n hn
                rw [Submodule.mem_smul_pointwise_iff_exists] at hn
                rcases hn with ⟨y, _, rfl⟩
                exact Submodule.smul_mem_smul hmem.1 (Submodule.mem_top : y ∈ (⊤ : Submodule R N))
        have hbot : (⊤ : Submodule R N) = ⊥ :=
          Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (IsLocalRing.maximalIdeal R) ⊤
            (IsNoetherian.noetherian ⊤) hle (IsLocalRing.maximalIdeal_le_jacobson ⊥)
        obtain ⟨u, v, huv⟩ := hN_nontriv
        have hu : u = 0 := (Submodule.mem_bot R).mp (hbot ▸ Submodule.mem_top)
        have hv : v = 0 := (Submodule.mem_bot R).mp (hbot ▸ Submodule.mem_top)
        exact huv (hu.trans hv.symm)
      let ι : QuotSMulTop x N →ₗ[R] QuotSMulTop x M :=
        Submodule.mapQ (x • (⊤ : Submodule R N)) (x • (⊤ : Submodule R M)) N.subtype (by
          rintro _ ⟨y, _, rfl⟩
          exact ⟨y.1, Submodule.mem_top, rfl⟩)
      have hι_inj : Function.Injective ι := by
        rw [injective_iff_map_eq_zero]
        intro u hu
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ u
        change Submodule.Quotient.mk (y.1 : M) = 0 at hu
        rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_pointwise_iff_exists] at hu
        rcases hu with ⟨m, _, hm⟩
        have hmN : m ∈ N := fun a ha => by
          apply hreg.1
          dsimp only
          rw [smul_zero, smul_comm, hm]
          exact y.2 a ha
        rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_pointwise_iff_exists]
        exact ⟨⟨m, hmN⟩, Submodule.mem_top, Subtype.ext hm⟩
      obtain ⟨q, hqN⟩ := associatedPrimes.nonempty (R := R) (M := QuotSMulTop x N)
      have hqM : q ∈ associatedPrimes R (QuotSMulTop x M) :=
        associatedPrimes.subset_of_injective hι_inj hqN
      have : q.IsPrime := hqM.isPrime
      have hp_le_q : p ≤ q := by
        refine le_trans ?_ hqN.annihilator_le
        intro a ha
        rw [Submodule.mem_annihilator]
        intro u _
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ u
        change Submodule.Quotient.mk (a • y) = 0
        rw [Submodule.Quotient.mk_eq_zero]
        have h0 : a • y = 0 := Subtype.ext (y.2 a ha)
        rw [h0]
        exact Submodule.zero_mem _
      have hx_mem_q : x ∈ q := by
        apply hqN.annihilator_le
        rw [Submodule.mem_annihilator]
        intro u _
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ u
        change Submodule.Quotient.mk (x • y) = 0
        rw [Submodule.Quotient.mk_eq_zero]
        exact ⟨y, Submodule.mem_top, rfl⟩
      have hpq : p < q := lt_of_le_of_ne hp_le_q (fun h => hx_not_mem (h ▸ hx_mem_q))
      have hih := ih rs' hlen hmem.2 hreg.2 hqM
      have hdim := ringKrullDim_quotient_add_one_le p q hpq
      calc ((k + 1 : ℕ) : WithBot ℕ∞) = (k : WithBot ℕ∞) + 1 := by simp [Nat.cast_add]
        _ ≤ ringKrullDim (R ⧸ q) + 1 := add_le_add hih le_rfl
        _ ≤ ringKrullDim (R ⧸ p) := hdim

lemma exists_isRegular_quotSMulTop_of_isRegular {R : Type} [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] (k : ℕ)
    {M : Type} [AddCommGroup M] [Module R M] [Module.Finite R M]
    (rs : List R) (hlen : rs.length = k + 1)
    (hmem : ∀ r ∈ rs, r ∈ IsLocalRing.maximalIdeal R)
    (hreg : IsRegular M rs)
    {g : R} (hg_mem : g ∈ IsLocalRing.maximalIdeal R) (hg_reg : IsSMulRegular M g) :
    ∃ rs' : List R, rs'.length = k ∧
      (∀ r ∈ rs', r ∈ IsLocalRing.maximalIdeal R) ∧ IsRegular (QuotSMulTop g M) rs' := by
  let 𝔪 := IsLocalRing.maximalIdeal R
  have hM_nontriv : Nontrivial M := hreg.nontrivial
  have hlt : 𝔪 • (⊤ : Submodule R M) < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun htop => ?_
    have hbot : (⊤ : Submodule R M) = ⊥ :=
      Submodule.eq_bot_of_le_smul_of_le_jacobson_bot 𝔪 ⊤ (IsNoetherian.noetherian ⊤)
        htop.symm.le (IsLocalRing.maximalIdeal_le_jacobson ⊥)
    obtain ⟨u, v, huv⟩ := hM_nontriv
    have hu : u = 0 := (Submodule.mem_bot R).mp (hbot ▸ Submodule.mem_top)
    have hv : v = 0 := (Submodule.mem_bot R).mp (hbot ▸ Submodule.mem_top)
    exact huv (hu.trans hv.symm)
  have hlt' : 𝔪 • (⊤ : Submodule R (QuotSMulTop g M)) < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun eq => ?_
    absurd congrArg (Submodule.comap (Submodule.mkQ _)) eq
    simpa [Submodule.comap_smul_top_of_surjective 𝔪 _ (Submodule.mkQ_surjective _),
      Submodule.smul_mono_left ((Ideal.span_singleton_le_iff_mem 𝔪).mpr hg_mem),
      ← Submodule.ideal_span_singleton_smul] using hlt.ne
  have h_ext : ∀ i < k + 1,
      Subsingleton (Ext (ModuleCat.of R (Shrink.{0} (R ⧸ 𝔪))) (ModuleCat.of R M) i) :=
    ((ModuleCat.exists_isRegular_tfae 𝔪 (k + 1) (ModuleCat.of R M) hlt).out 3 1 rfl rfl).mp
      ⟨rs, hlen, hmem, hreg⟩
  have h_ext' : ∀ i < k,
      Subsingleton (Ext (ModuleCat.of R (Shrink.{0} (R ⧸ 𝔪)))
        (ModuleCat.of R (QuotSMulTop g M)) i) := by
    intro i hi
    have zero1 := AddCommGrpCat.isZero_of_iff_subsingleton.mpr (h_ext i (by omega))
    have zero2 := AddCommGrpCat.isZero_of_iff_subsingleton.mpr (h_ext (i + 1) (by omega))
    exact AddCommGrpCat.subsingleton_of_isZero <| ShortComplex.Exact.isZero_of_both_zeros
      ((Ext.covariant_sequence_exact₃' (ModuleCat.of R (Shrink.{0} (R ⧸ 𝔪)))
        (show IsSMulRegular (ModuleCat.of R M) g from hg_reg).smulShortComplex_shortExact) i (i + 1) rfl)
      (zero1.eq_zero_of_src _) (zero2.eq_zero_of_tgt _)
  exact ((ModuleCat.exists_isRegular_tfae 𝔪 k (ModuleCat.of R (QuotSMulTop g M)) hlt').out 1 3 rfl rfl).mp h_ext'

lemma mk_mem_maximalIdeal_of_mem {R : Type*} [CommRing R] [IsLocalRing R]
    (I : Ideal R) (hI : I ≤ IsLocalRing.maximalIdeal R)
    [IsLocalRing (R ⧸ I)]
    {x : R} (hx : x ∈ IsLocalRing.maximalIdeal R) :
    Ideal.Quotient.mk I x ∈ IsLocalRing.maximalIdeal (R ⧸ I) := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  rintro ⟨u, hu⟩
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (u⁻¹ : (R ⧸ I)ˣ).val
  have h1 : Ideal.Quotient.mk I (x * y - 1) = 0 := by
    rw [map_sub, map_mul, map_one, ← hu, hy, Units.mul_inv, sub_self]
  have hmem : x * y - 1 ∈ IsLocalRing.maximalIdeal R :=
    hI (Ideal.Quotient.eq_zero_iff_mem.mp h1)
  have hxy : x * y ∈ IsLocalRing.maximalIdeal R := Ideal.mul_mem_right y _ hx
  have h1mem : (1 : R) ∈ IsLocalRing.maximalIdeal R := by
    have := (IsLocalRing.maximalIdeal R).sub_mem hxy hmem
    simp at this
  exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top (Ideal.eq_top_of_isUnit_mem _ h1mem isUnit_one)

lemma ringKrullDim_le_card_of_artinian_quotient {R : Type*} [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R]
    {J p : Ideal R} [p.IsPrime] [IsLocalRing (R ⧸ p)] [IsArtinianRing (R ⧸ J)] (S : Finset (R ⧸ p))
    (hS : (S : Set (R ⧸ p)) ⊆ IsLocalRing.maximalIdeal (R ⧸ p))
    (hJ : J ≤ Ideal.comap (Ideal.Quotient.mk p) (Ideal.span (S : Set (R ⧸ p)))) :
    ringKrullDim (R ⧸ p) ≤ S.card := by
  have h1 : ringKrullDim (R ⧸ p) ≤
      ringKrullDim ((R ⧸ p) ⧸ Ideal.span (S : Set (R ⧸ p))) + S.card := by
    apply ringKrullDim_le_ringKrullDim_quotient_add_card S
    rwa [IsLocalRing.ringJacobson_eq_maximalIdeal]
  let π : R ⧸ J →+* (R ⧸ p) ⧸ Ideal.span (S : Set (R ⧸ p)) :=
    Ideal.Quotient.lift J
      ((Ideal.Quotient.mk (Ideal.span (S : Set (R ⧸ p)))).comp (Ideal.Quotient.mk p))
      (fun r hr => Ideal.Quotient.eq_zero_iff_mem.mpr (hJ hr))
  have hπ_surj : Function.Surjective π := fun z => by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨Ideal.Quotient.mk J r, rfl⟩
  have hArtQ : IsArtinianRing ((R ⧸ p) ⧸ Ideal.span (S : Set (R ⧸ p))) :=
    let _ : Algebra (R ⧸ J) ((R ⧸ p) ⧸ Ideal.span (S : Set (R ⧸ p))) := RingHom.toAlgebra π
    have : Module.Finite (R ⧸ J) ((R ⧸ p) ⧸ Ideal.span (S : Set (R ⧸ p))) :=
      Module.Finite.of_surjective
        { toFun := π
          map_add' := map_add π
          map_smul' := fun r x => by
            rw [RingHom.id_apply, smul_eq_mul, map_mul, Algebra.smul_def, RingHom.algebraMap_toAlgebra] }
        hπ_surj
    isArtinian_of_tower (R ⧸ J) inferInstance
  have h2 : ringKrullDim ((R ⧸ p) ⧸ Ideal.span (S : Set (R ⧸ p))) ≤ 0 :=
    Ring.krullDimLE_iff.mp (isArtinianRing_iff_krullDimLE_zero.mp hArtQ)
  calc ringKrullDim (R ⧸ p)
      ≤ ringKrullDim ((R ⧸ p) ⧸ Ideal.span (S : Set (R ⧸ p))) + (S.card : WithBot ℕ∞) := h1
    _ ≤ 0 + (S.card : WithBot ℕ∞) := add_le_add h2 le_rfl
    _ = (S.card : WithBot ℕ∞) := zero_add _

lemma isRegular_of_finite_quotient {n : ℕ} (g : Fin n → CoordinateRing n)
    (hg0 : ∀ i, eval 0 (g i) = 0)
    (hfin : Module.Finite ℂ (LocalRingAt (n := n) 0 ⧸
      Ideal.map (algebraMap (CoordinateRing n) (LocalRingAt (n := n) 0))
        (Ideal.span (Set.range g)))) :
    IsRegular (LocalRingAt (n := n) 0)
      (List.ofFn (fun i : Fin n => algebraMap (CoordinateRing n) (LocalRingAt (n := n) 0) (g i))) := by
  let R := LocalRingAt (n := n) 0
  let 𝔪 := IsLocalRing.maximalIdeal R
  let a : Fin n → R := fun i => algebraMap (CoordinateRing n) R (g i)
  let L : List R := List.ofFn a
  have ha_mem : ∀ i : Fin n, a i ∈ 𝔪 := fun i => by
    rw [IsLocalization.AtPrime.to_map_mem_maximal_iff R (pointIdeal 0)]
    exact hg0 i
  let J : Ideal R := Ideal.map (algebraMap (CoordinateRing n) R) (Ideal.span (Set.range g))
  have hJ_eq : J = Ideal.span (Set.range a) := by
    dsimp only [J]
    rw [Ideal.map_span]
    congr 1
    ext x
    simp [a]
  have hArtJ : IsArtinianRing (R ⧸ J) := isArtinian_of_tower ℂ inferInstance
  suffices hmain : ∀ k : ℕ, k ≤ n →
      IsRegular R (L.take k) ∧
      ∃ rs : List R, rs.length = n - k ∧ (∀ r ∈ rs, r ∈ 𝔪) ∧
        IsRegular (R ⧸ ofList (L.take k)) rs by
    have htake_n : L.take n = L := List.take_of_length_le (by simp [L])
    simpa [L, htake_n] using (hmain n le_rfl).1
  intro k hk
  induction k with
  | zero =>
    refine ⟨by simp [IsRegular.nil], ?_⟩
    let Lx : List R := List.ofFn (fun i : Fin n => algebraMap (CoordinateRing n) R (X i))
    have hLx_reg : IsRegular R Lx := isRegular_X_local n
    have hLx_mem : ∀ r ∈ Lx, r ∈ 𝔪 := by
      intro r hr
      rw [List.mem_ofFn] at hr
      rcases hr with ⟨i, rfl⟩
      rw [IsLocalization.AtPrime.to_map_mem_maximal_iff R (pointIdeal 0)]
      change eval 0 (X i) = 0
      simp
    have h0 : ofList (L.take 0) = ⊥ := by
      rw [List.take_zero, Ideal.ofList_nil]
    let e0 : R ≃ₗ[R] (R ⧸ ofList (L.take 0)) :=
      (Submodule.quotEquivOfEqBot (ofList (L.take 0)) h0).symm
    exact ⟨Lx, by simp [Lx], hLx_mem, (e0.isRegular_congr Lx).mp hLx_reg⟩
  | succ k ih =>
    obtain ⟨hreg_k, rs, hlen_rs, hmem_rs, hreg_rs⟩ := ih (Nat.le_of_succ_le hk)
    let jk : Fin n := ⟨k, hk⟩
    have htake : L.take (k + 1) = L.take k ++ [a jk] := by
      have hlenL : k < L.length := by simp [L]; omega
      rw [List.take_add_one, List.getElem?_eq_getElem hlenL]
      simp [L, jk]
    have hsmul_reg : IsSMulRegular (R ⧸ ofList (L.take k)) (a jk) := by
      classical
      rw [isSMulRegular_iff_right_eq_zero_of_smul]
      intro x hx
      by_contra hx0
      have hmemU : a jk ∈ ⋃ p ∈ associatedPrimes R (R ⧸ ofList (L.take k)), (p : Set R) := by
        rw [biUnion_associatedPrimes_eq_zero_divisors]
        exact ⟨x, hx0, hx⟩
      rw [Set.mem_iUnion₂] at hmemU
      obtain ⟨p, hp_ass, haj_p⟩ := hmemU
      have hp_prime : p.IsPrime := hp_ass.isPrime
      have hdim_ge : ((n - k : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ p) :=
        depth_le_ringKrullDim_of_isAssociatedPrime (n - k) rs hlen_rs hmem_rs hreg_rs hp_ass
      have htake_le_p : ofList (L.take k) ≤ p := by
        refine le_trans ?_ hp_ass.annihilator_le
        intro r hr
        rw [Submodule.mem_annihilator]
        intro u _
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective u
        change Ideal.Quotient.mk (ofList (L.take k)) (r * y) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mul_mem_right y _ hr
      let S : Finset (R ⧸ p) :=
        (Finset.univ.filter fun i : Fin n => k + 1 ≤ i.val).image
          (fun i => Ideal.Quotient.mk p (a i))
      have hS_card : S.card ≤ n - (k + 1) := by
        refine Finset.card_image_le.trans ?_
        have hsub : (Finset.univ.filter fun i : Fin n => k + 1 ≤ i.val).card = n - (k + 1) := by
          have hbi : Finset.univ.filter (fun i : Fin n => k + 1 ≤ i.val) =
              (Finset.Ico (k + 1) n).attach.image (fun x => ⟨x.1, (Finset.mem_Ico.mp x.2).2⟩) := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Finset.mem_attach, Subtype.exists, Finset.mem_Ico]
            constructor
            · intro hi; exact ⟨i.val, ⟨hi, i.isLt⟩, rfl⟩
            · rintro ⟨m, ⟨hm1, _⟩, rfl⟩; exact hm1
          rw [hbi, Finset.card_image_of_injective]
          · simp [Nat.card_Ico]
          · intro x y h
            exact Subtype.ext (congrArg Fin.val h)
        omega
      have : IsLocalRing (R ⧸ p) := IsLocalRing.of_surjective' (Ideal.Quotient.mk p) Ideal.Quotient.mk_surjective
      have hp_le_max : p ≤ IsLocalRing.maximalIdeal R := IsLocalRing.le_maximalIdeal hp_prime.ne_top
      have hS_max : (S : Set (R ⧸ p)) ⊆ IsLocalRing.maximalIdeal (R ⧸ p) := by
        intro y hy
        rw [Finset.mem_coe, Finset.mem_image] at hy
        rcases hy with ⟨i, _, rfl⟩
        exact mk_mem_maximalIdeal_of_mem p hp_le_max (ha_mem i)
      have hJ_le : J ≤ p ⊔ Ideal.span (Set.range (fun i : {i : Fin n // k + 1 ≤ i.val} => a i.1)) := by
        rw [hJ_eq, Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        by_cases hi1 : i.val < k
        · apply Ideal.mem_sup_left
          apply htake_le_p
          apply Ideal.subset_span
          rw [Set.mem_ofPred_eq, List.mem_iff_getElem]
          exact ⟨i.val, by simp [L, hi1, i.isLt], by simp [L]⟩
        · by_cases hi2 : i.val = k
          · apply Ideal.mem_sup_left
            have : i = jk := Fin.ext hi2
            rwa [this]
          · apply Ideal.mem_sup_right
            apply Ideal.subset_span
            exact ⟨⟨i, by omega⟩, rfl⟩
      have hJ_comap : J ≤ Ideal.comap (Ideal.Quotient.mk p) (Ideal.span (S : Set (R ⧸ p))) := by
        intro r hr
        rw [Ideal.mem_comap]
        have hr' := hJ_le hr
        rw [Submodule.mem_sup] at hr'
        rcases hr' with ⟨u, hu, v, hv, rfl⟩
        rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hu, zero_add]
        have hspan : Ideal.map (Ideal.Quotient.mk p)
            (Ideal.span (Set.range (fun i : {i : Fin n // k + 1 ≤ i.val} => a i.1))) =
            Ideal.span (S : Set (R ⧸ p)) := by
          rw [Ideal.map_span]
          congr 1
          ext y
          simp [S]
        rw [← hspan]
        exact Ideal.mem_map_of_mem _ hv
      have hdim_le : ringKrullDim (R ⧸ p) ≤ S.card :=
        ringKrullDim_le_card_of_artinian_quotient S hS_max hJ_comap
      have hcontra : ((n - k : ℕ) : WithBot ℕ∞) ≤ ((n - (k + 1) : ℕ) : WithBot ℕ∞) := by
        calc ((n - k : ℕ) : WithBot ℕ∞)
            ≤ ringKrullDim (R ⧸ p) := hdim_ge
          _ ≤ (S.card : WithBot ℕ∞) := hdim_le
          _ ≤ ((n - (k + 1) : ℕ) : WithBot ℕ∞) := by exact_mod_cast hS_card
      have hnat : n - k ≤ n - (k + 1) := by exact_mod_cast hcontra
      omega
    have hreg_next : IsRegular R (L.take (k + 1)) := by
      rw [IsLocalRing.isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal]
      · rw [htake, isWeaklyRegular_append_iff]
        refine ⟨hreg_k.toIsWeaklyRegular, ?_⟩
        exact ((Submodule.quotEquivOfEq (ofList (L.take k) • (⊤ : Submodule R R))
          (ofList (L.take k)) (Ideal.mul_top _)).isWeaklyRegular_congr [a jk]).mpr
          ((isWeaklyRegular_singleton_iff _ _).mpr hsmul_reg)
      · intro r hr
        have hrL : r ∈ L := List.mem_of_mem_take hr
        rw [List.mem_ofFn] at hrL
        rcases hrL with ⟨i, rfl⟩
        exact ha_mem i
    refine ⟨hreg_next, ?_⟩
    have hsub : n - k = (n - (k + 1)) + 1 := by omega
    obtain ⟨rs', hlen', hmem', hreg'⟩ := exists_isRegular_quotSMulTop_of_isRegular
      (n - (k + 1)) rs (by omega) hmem_rs hreg_rs (ha_mem jk) hsmul_reg
    have hof_next : ofList (L.take (k + 1)) = ofList (L.take k) ⊔ Ideal.span {a jk} := by
      rw [htake, ofList_append, ofList_singleton]
    have hsub_eq : a jk • (⊤ : Submodule R (R ⧸ ofList (L.take k))) =
        Submodule.map (Submodule.mkQ (ofList (L.take k))) (ofList (L.take k) ⊔ Ideal.span {a jk}) := by
      ext y
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_map]
      constructor
      · rintro ⟨u, _, hu⟩
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective u
        refine ⟨a jk * r, Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨r, rfl⟩), hu⟩
      · rintro ⟨w, hw, hwy⟩
        rw [Submodule.mem_sup] at hw
        rcases hw with ⟨u, hu, v, hv, rfl⟩
        rw [Ideal.mem_span_singleton] at hv
        rcases hv with ⟨r, rfl⟩
        refine ⟨Ideal.Quotient.mk (ofList (L.take k)) r, Submodule.mem_top, ?_⟩
        rw [← hwy]
        change Ideal.Quotient.mk (ofList (L.take k)) (a jk * r) =
          Ideal.Quotient.mk (ofList (L.take k)) (u + a jk * r)
        rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hu, zero_add]
    let eNext : QuotSMulTop (a jk) (R ⧸ ofList (L.take k)) ≃ₗ[R] (R ⧸ ofList (L.take (k + 1))) :=
      (Submodule.quotEquivOfEq _ _ hsub_eq).trans
        ((Submodule.quotientQuotientEquivQuotient (ofList (L.take k))
          (ofList (L.take k) ⊔ Ideal.span {a jk}) le_sup_left).trans
          (Submodule.quotEquivOfEq _ _ hof_next.symm))
    exact ⟨rs', hlen', hmem', (eNext.isRegular_congr rs').mp hreg'⟩

/-! ### Section 4: Koszul syzygy property of a weakly regular sequence -/

lemma koszul_syzygy_of_isWeaklyRegular {R : Type*} [CommRing R] {m : ℕ}
    (a : Fin m → R) (hreg : IsWeaklyRegular R (List.ofFn a))
    (c : Fin m → R) (hsum : ∑ i : Fin m, c i * a i = 0) :
    ∃ b : Fin m → Fin m → R,
      (∀ i j, b i j = -b j i) ∧ (∀ i, b i i = 0) ∧
      ∀ i, c i = ∑ j : Fin m, b i j * a j := by
  induction m with
  | zero =>
    exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ m ih =>
    let a' : Fin m → R := fun i => a i.castSucc
    have hofFn : List.ofFn a = List.ofFn a' ++ [a (Fin.last m)] := by
      rw [List.ofFn_succ', List.concat_eq_append]
    rw [hofFn, isWeaklyRegular_append_iff] at hreg
    have hreg_init : IsWeaklyRegular R (List.ofFn a') := hreg.1
    have hreg_last : IsSMulRegular (R ⧸ ofList (List.ofFn a')) (a (Fin.last m)) :=
      (isWeaklyRegular_singleton_iff _ _).mp
        (((Submodule.quotEquivOfEq (ofList (List.ofFn a') • (⊤ : Submodule R R))
          (ofList (List.ofFn a')) (Ideal.mul_top _)).isWeaklyRegular_congr [a (Fin.last m)]).mp hreg.2)
    have hmem_last : c (Fin.last m) * a (Fin.last m) ∈ ofList (List.ofFn a') := by
      have heq : c (Fin.last m) * a (Fin.last m) = -∑ i : Fin m, c i.castSucc * a' i := by
        rw [Fin.sum_univ_castSucc] at hsum
        exact eq_neg_of_add_eq_zero_right hsum
      rw [heq]
      apply Submodule.neg_mem
      apply Ideal.sum_mem
      intro i _
      apply Ideal.mul_mem_left
      apply Ideal.subset_span
      rw [Set.mem_ofPred_eq, List.mem_ofFn]
      exact ⟨i, rfl⟩
    have hc_last_mem : c (Fin.last m) ∈ ofList (List.ofFn a') := by
      have h0 : a (Fin.last m) • Ideal.Quotient.mk (ofList (List.ofFn a')) (c (Fin.last m)) = 0 := by
        change Ideal.Quotient.mk (ofList (List.ofFn a')) (a (Fin.last m) * c (Fin.last m)) = 0
        rw [mul_comm, Ideal.Quotient.eq_zero_iff_mem]
        exact hmem_last
      have hmk0 : Ideal.Quotient.mk (ofList (List.ofFn a')) (c (Fin.last m)) = 0 :=
        hreg_last.right_eq_zero_of_smul h0
      exact Ideal.Quotient.eq_zero_iff_mem.mp hmk0
    have hspan_eq : ofList (List.ofFn a') = Ideal.span (Set.range a') := by
      unfold ofList
      congr 1
      ext x
      simp [List.mem_ofFn]
    rw [hspan_eq, Ideal.mem_span_range_iff_exists_fun] at hc_last_mem
    obtain ⟨d, hd⟩ := hc_last_mem
    have hsum' : ∑ i : Fin m, (c i.castSucc + d i * a (Fin.last m)) * a' i = 0 := by
      rw [Fin.sum_univ_castSucc] at hsum
      calc ∑ i : Fin m, (c i.castSucc + d i * a (Fin.last m)) * a' i
          = (∑ i : Fin m, c i.castSucc * a' i) +
              (∑ i : Fin m, d i * a' i) * a (Fin.last m) := by
            rw [Finset.sum_mul, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            ring
        _ = (∑ i : Fin m, c i.castSucc * a' i) + c (Fin.last m) * a (Fin.last m) := by
            rw [hd]
        _ = 0 := hsum
    obtain ⟨b', hskew', hdiag', hrep'⟩ := ih a' hreg_init (fun i => c i.castSucc + d i * a (Fin.last m)) hsum'
    let b : Fin (m + 1) → Fin (m + 1) → R :=
      Fin.lastCases
        (Fin.lastCases 0 d)
        (fun i => Fin.lastCases (-d i) (fun j => b' i j))
    refine ⟨b, ?_, ?_, ?_⟩
    · intro i j
      refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp [b]
      · simp [b]
      · simp [b]
      · simp [b, hskew' i' j']
    · intro i
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · simp [b]
      · simp [b, hdiag' i']
    · intro i
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · rw [Fin.sum_univ_castSucc]
        simp [b, a', hd]
      · rw [Fin.sum_univ_castSucc]
        have hi := hrep' i'
        simp only [b, Fin.lastCases_castSucc, Fin.lastCases_last]
        linear_combination hi

/-! ### Section 5: Specialization from `LocalRingAt 0 ⧸ J` to `K[x] ⧸ (h_i)` -/

lemma skew_sum_eq_zero {R : Type*} [CommRing R] [Invertible (2 : R)] {n : ℕ}
    (b : Fin n → Fin n → R) (hskew : ∀ i j, b i j = -b j i) (v : Fin n → R) :
    ∑ i : Fin n, ∑ j : Fin n, b i j * v j * v i = 0 := by
  have h2 : (2 : R) * (∑ i : Fin n, ∑ j : Fin n, b i j * v j * v i) = 0 := by
    rw [two_mul]
    conv_lhs =>
      arg 2
      rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [hskew j i]
    ring
  have h := congrArg (fun x => ⅟(2 : R) * x) h2
  simpa [← mul_assoc] using h

lemma sum_sub_mul_eq {A : Type*} [CommRing A] {n : ℕ}
    (Q C G : Fin n → A) (hC : ∑ i : Fin n, C i * G i = 0) :
    ∑ i : Fin n, (Q i - C i) * G i = ∑ i : Fin n, Q i * G i := by
  have h1 : ∑ i : Fin n, (Q i - C i) * G i =
      (∑ i : Fin n, Q i * G i) - ∑ i : Fin n, C i * G i := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [h1, hC, sub_zero]

lemma surjective_coord_to_localQuot {n : ℕ} (J : Ideal (LocalRingAt (n := n) 0))
    (hJ_le : J ≤ IsLocalRing.maximalIdeal (LocalRingAt (n := n) 0))
    (hfin : Module.Finite ℂ (LocalRingAt (n := n) 0 ⧸ J)) :
    Function.Surjective
      ((Ideal.Quotient.mk J).comp (algebraMap (CoordinateRing n) (LocalRingAt (n := n) 0))) := by
  let R := LocalRingAt (n := n) 0
  have hArt : IsArtinianRing (R ⧸ J) := isArtinian_of_tower ℂ inferInstance
  have : Nontrivial (R ⧸ J) :=
    Ideal.Quotient.nontrivial_iff.mpr
      (ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal R).ne_top hJ_le)
  have : IsLocalRing (R ⧸ J) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  have hnil : IsNilpotent (IsLocalRing.maximalIdeal (R ⧸ J)) :=
    (isArtinianRing_iff_isNilpotent_maximalIdeal (R ⧸ J)).mp hArt
  obtain ⟨M, hM⟩ := hnil
  intro z
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨⟨a, s⟩, hr⟩ := IsLocalization.surj (pointIdeal (n := n) 0).primeCompl r
  have hs0 : eval 0 s.1 ≠ 0 := s.2
  let c : ℂ := eval 0 s.1
  let m : CoordinateRing n := C c⁻¹ * (C c - s.1)
  have hm0 : eval 0 m = 0 := by
    simp [m, c]
  have hm_max : algebraMap (CoordinateRing n) R m ∈ IsLocalRing.maximalIdeal R := by
    rw [IsLocalization.AtPrime.to_map_mem_maximal_iff R (pointIdeal 0)]
    exact hm0
  have hm_pow : (Ideal.Quotient.mk J (algebraMap (CoordinateRing n) R m)) ^ M = 0 := by
    have hmem : Ideal.Quotient.mk J (algebraMap (CoordinateRing n) R m) ∈
        IsLocalRing.maximalIdeal (R ⧸ J) :=
      mk_mem_maximalIdeal_of_mem J hJ_le hm_max
    have hpow_mem : (Ideal.Quotient.mk J (algebraMap (CoordinateRing n) R m)) ^ M ∈
        (IsLocalRing.maximalIdeal (R ⧸ J)) ^ M := Ideal.pow_mem_pow hmem M
    rw [hM] at hpow_mem
    exact hpow_mem
  let q : CoordinateRing n := a * C c⁻¹ * ∑ k ∈ Finset.range M, m ^ k
  refine ⟨q, ?_⟩
  have hs_eq : C c⁻¹ * s.1 = 1 - m := by
    simp only [m]
    rw [mul_sub, ← map_mul, inv_mul_cancel₀ hs0, map_one]
    ring
  have hprod : s.1 * (C c⁻¹ * ∑ k ∈ Finset.range M, m ^ k) = 1 - m ^ M := by
    calc s.1 * (C c⁻¹ * ∑ k ∈ Finset.range M, m ^ k)
        = (C c⁻¹ * s.1) * ∑ k ∈ Finset.range M, m ^ k := by ring
      _ = (1 - m) * ∑ k ∈ Finset.range M, m ^ k := by rw [hs_eq]
      _ = 1 - m ^ M := by
          rw [mul_comm]
          exact geom_sum_mul_neg m M
  have hr_eq : Ideal.Quotient.mk J r * Ideal.Quotient.mk J (algebraMap (CoordinateRing n) R s.1) =
      Ideal.Quotient.mk J (algebraMap (CoordinateRing n) R a) := by
    rw [← map_mul, hr]
  have hunit : Ideal.Quotient.mk J (algebraMap (CoordinateRing n) R s.1) *
      Ideal.Quotient.mk J (algebraMap (CoordinateRing n) R (C c⁻¹ * ∑ k ∈ Finset.range M, m ^ k)) = 1 := by
    rw [← map_mul, ← map_mul, hprod, map_sub, map_one, map_pow, map_sub, map_one, map_pow, hm_pow, sub_zero]
  calc Ideal.Quotient.mk J (algebraMap (CoordinateRing n) R q)
      = Ideal.Quotient.mk J (algebraMap (CoordinateRing n) R a) *
          Ideal.Quotient.mk J (algebraMap (CoordinateRing n) R (C c⁻¹ * ∑ k ∈ Finset.range M, m ^ k)) := by
        simp only [q, mul_assoc, map_mul]
    _ = (Ideal.Quotient.mk J r * Ideal.Quotient.mk J (algebraMap (CoordinateRing n) R s.1)) *
          Ideal.Quotient.mk J (algebraMap (CoordinateRing n) R (C c⁻¹ * ∑ k ∈ Finset.range M, m ^ k)) := by
        rw [hr_eq]
    _ = Ideal.Quotient.mk J r *
          (Ideal.Quotient.mk J (algebraMap (CoordinateRing n) R s.1) *
            Ideal.Quotient.mk J (algebraMap (CoordinateRing n) R (C c⁻¹ * ∑ k ∈ Finset.range M, m ^ k))) := by
        rw [mul_assoc]
    _ = Ideal.Quotient.mk J r := by rw [hunit, mul_one]

abbrev PolyT := Polynomial ℂ
abbrev RatK := FractionRing PolyT

noncomputable def liftPolyTtoLocal {n : ℕ} :
    MvPolynomial (Fin n) PolyT →+* Polynomial (LocalRingAt (n := n) 0) :=
  MvPolynomial.eval₂Hom
    (Polynomial.mapRingHom (algebraMap ℂ (LocalRingAt (n := n) 0)))
    (fun i => Polynomial.C (algebraMap (CoordinateRing n) (LocalRingAt (n := n) 0) (X i)))

lemma liftPolyTtoLocal_map_C {n : ℕ} (q : CoordinateRing n) :
    liftPolyTtoLocal (MvPolynomial.map Polynomial.C q) =
      Polynomial.C (algebraMap (CoordinateRing n) (LocalRingAt (n := n) 0) q) := by
  induction q using MvPolynomial.induction_on with
  | C c =>
    simp only [map_C, liftPolyTtoLocal, eval₂Hom_C, Polynomial.coe_mapRingHom, Polynomial.map_C]
    rfl
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | mul_X a i ha =>
    rw [map_mul, map_mul, ha, map_mul, map_mul, map_X]
    simp [liftPolyTtoLocal]

lemma liftPolyTtoLocal_C_mul_map_C {n : ℕ} (α : PolyT) (q : CoordinateRing n) :
    liftPolyTtoLocal (MvPolynomial.C α * MvPolynomial.map Polynomial.C q) =
      Polynomial.map (algebraMap ℂ (LocalRingAt (n := n) 0)) α *
        Polynomial.C (algebraMap (CoordinateRing n) (LocalRingAt (n := n) 0) q) := by
  rw [map_mul, liftPolyTtoLocal_map_C]
  simp [liftPolyTtoLocal]

lemma finrank_local_le_finrank_generic {n e : ℕ} (g : Fin n → CoordinateRing n)
    (hg0 : ∀ i, eval 0 (g i) = 0)
    (hfin : Module.Finite ℂ (LocalRingAt (n := n) 0 ⧸
      Ideal.map (algebraMap (CoordinateRing n) (LocalRingAt (n := n) 0))
        (Ideal.span (Set.range g))))
    (hfinK : Module.Finite RatK (MvPolynomial (Fin n) RatK ⧸
      Ideal.span (Set.range fun i : Fin n =>
        MvPolynomial.map (algebraMap ℂ RatK) (g i) +
          MvPolynomial.C (algebraMap PolyT RatK Polynomial.X) * (X i : MvPolynomial (Fin n) RatK) ^ e))) :
    Module.finrank ℂ (LocalRingAt (n := n) 0 ⧸
      Ideal.map (algebraMap (CoordinateRing n) (LocalRingAt (n := n) 0))
        (Ideal.span (Set.range g))) ≤
    Module.finrank RatK (MvPolynomial (Fin n) RatK ⧸
      Ideal.span (Set.range fun i : Fin n =>
        MvPolynomial.map (algebraMap ℂ RatK) (g i) +
          MvPolynomial.C (algebraMap PolyT RatK Polynomial.X) * (X i : MvPolynomial (Fin n) RatK) ^ e)) := by
  let R := LocalRingAt (n := n) 0
  let J : Ideal R := Ideal.map (algebraMap (CoordinateRing n) R) (Ideal.span (Set.range g))
  let tK : RatK := algebraMap PolyT RatK Polynomial.X
  let hK : Fin n → MvPolynomial (Fin n) RatK := fun i =>
    MvPolynomial.map (algebraMap ℂ RatK) (g i) + MvPolynomial.C tK * (X i) ^ e
  let IK : Ideal (MvPolynomial (Fin n) RatK) := Ideal.span (Set.range hK)
  have hJ_le : J ≤ IsLocalRing.maximalIdeal R := by
    dsimp only [J]
    rw [Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    change algebraMap (CoordinateRing n) R (g i) ∈ IsLocalRing.maximalIdeal R
    rw [IsLocalization.AtPrime.to_map_mem_maximal_iff R (pointIdeal 0)]
    exact hg0 i
  have hreg : IsRegular R (List.ofFn fun i : Fin n => algebraMap (CoordinateRing n) R (g i)) :=
    isRegular_of_finite_quotient g hg0 hfin
  have hsurj := surjective_coord_to_localQuot J hJ_le hfin
  let μ := Module.finrank ℂ (R ⧸ J)
  let b : Module.Basis (Fin μ) ℂ (R ⧸ J) := Module.finBasis ℂ (R ⧸ J)
  choose u hu using fun r : Fin μ => hsurj (b r)
  let vK : Fin μ → (MvPolynomial (Fin n) RatK ⧸ IK) :=
    fun r => Ideal.Quotient.mk IK (MvPolynomial.map (algebraMap ℂ RatK) (u r))
  suffices hli : LinearIndependent RatK vK by
    have hle := hli.fintype_card_le_finrank
    simpa [μ] using hle
  rw [Fintype.linearIndependent_iff]
  intro αK hlin
  choose frac hfrac using fun r : Fin μ => IsLocalization.surj (nonZeroDivisors PolyT) (αK r)
  let num : Fin μ → PolyT := fun r => (frac r).1
  let den : Fin μ → nonZeroDivisors PolyT := fun r => (frac r).2
  have hmem : ∑ r : Fin μ, MvPolynomial.C (αK r) * MvPolynomial.map (algebraMap ℂ RatK) (u r) ∈ IK := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum]
    convert hlin using 1
    refine Finset.sum_congr rfl fun r _ => ?_
    change Ideal.Quotient.mkₐ RatK IK (MvPolynomial.C (αK r) * MvPolynomial.map (algebraMap ℂ RatK) (u r)) =
      αK r • Ideal.Quotient.mkₐ RatK IK (MvPolynomial.map (algebraMap ℂ RatK) (u r))
    rw [← MvPolynomial.smul_eq_C_mul, map_smul]
  rw [Ideal.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨PK, hPK⟩ := hmem
  let toK : MvPolynomial (Fin n) PolyT →+* MvPolynomial (Fin n) RatK :=
    MvPolynomial.map (algebraMap PolyT RatK)
  have hclear_poly : ∀ P : MvPolynomial (Fin n) RatK,
      ∃ (d : PolyT) (P₀ : MvPolynomial (Fin n) PolyT),
        d ≠ 0 ∧ MvPolynomial.C (algebraMap PolyT RatK d) * P = toK P₀ := by
    intro P
    induction P using MvPolynomial.induction_on' with
    | monomial s c =>
      obtain ⟨⟨a, d⟩, hcd⟩ := IsLocalization.surj (nonZeroDivisors PolyT) c
      refine ⟨d.1, MvPolynomial.monomial s a, mem_nonZeroDivisors_iff_ne_zero.mp d.2, ?_⟩
      dsimp only [toK]
      rw [C_mul_monomial, map_monomial, mul_comm, hcd]
    | add P₁ P₂ h₁ h₂ =>
      obtain ⟨d₁, Q₁, hd₁, hQ₁⟩ := h₁
      obtain ⟨d₂, Q₂, hd₂, hQ₂⟩ := h₂
      refine ⟨d₁ * d₂, MvPolynomial.C d₂ * Q₁ + MvPolynomial.C d₁ * Q₂, mul_ne_zero hd₁ hd₂, ?_⟩
      rw [map_mul, map_mul, mul_add, map_add, map_mul, map_mul]
      have h1' : MvPolynomial.C (algebraMap PolyT RatK d₁) *
          MvPolynomial.C (algebraMap PolyT RatK d₂) * P₁ =
          toK (MvPolynomial.C d₂) * toK Q₁ := by
        rw [← hQ₁]; simp [toK]; ring
      have h2' : MvPolynomial.C (algebraMap PolyT RatK d₁) *
          MvPolynomial.C (algebraMap PolyT RatK d₂) * P₂ =
          toK (MvPolynomial.C d₁) * toK Q₂ := by
        rw [← hQ₂]; simp [toK]; ring
      rw [h1', h2']
  choose dP P₀ hdP hP₀ using fun i : Fin n => hclear_poly (PK i)
  let D : PolyT := (∏ r : Fin μ, (den r).1) * (∏ i : Fin n, dP i)
  have hD_ne : D ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun r _ => mem_nonZeroDivisors_iff_ne_zero.mp (den r).2)
      (Finset.prod_ne_zero_iff.mpr fun i _ => hdP i)
  let α₀ : Fin μ → PolyT := fun r =>
    num r * ((∏ r' ∈ Finset.univ.erase r, (den r').1) * (∏ i : Fin n, dP i))
  have hα₀ : ∀ r : Fin μ, algebraMap PolyT RatK (α₀ r) = algebraMap PolyT RatK D * αK r := by
    intro r
    have hD_split : D = (den r).1 * ((∏ r' ∈ Finset.univ.erase r, (den r').1) * (∏ i : Fin n, dP i)) := by
      simp only [D]
      rw [← Finset.mul_prod_erase Finset.univ (fun r' => (den r').1) (Finset.mem_univ r), mul_assoc]
    calc algebraMap PolyT RatK (α₀ r)
        = algebraMap PolyT RatK (num r) *
            algebraMap PolyT RatK ((∏ r' ∈ Finset.univ.erase r, (den r').1) * (∏ i : Fin n, dP i)) := by
          simp only [α₀, num, map_mul]
      _ = (αK r * algebraMap PolyT RatK (den r).1) *
            algebraMap PolyT RatK ((∏ r' ∈ Finset.univ.erase r, (den r').1) * (∏ i : Fin n, dP i)) := by
          rw [← hfrac r]
      _ = algebraMap PolyT RatK D * αK r := by
          rw [hD_split]; simp only [map_mul]; ring
  let Q₀ : Fin n → MvPolynomial (Fin n) PolyT := fun i =>
    MvPolynomial.C ((∏ r : Fin μ, (den r).1) * (∏ j ∈ Finset.univ.erase i, dP j)) * P₀ i
  have hQ₀ : ∀ i : Fin n, toK (Q₀ i) = MvPolynomial.C (algebraMap PolyT RatK D) * PK i := by
    intro i
    have hD_split : D = ((∏ r : Fin μ, (den r).1) * (∏ j ∈ Finset.univ.erase i, dP j)) * dP i := by
      simp only [D]
      rw [← Finset.mul_prod_erase Finset.univ dP (Finset.mem_univ i)]
      ring
    calc toK (Q₀ i)
        = MvPolynomial.C (algebraMap PolyT RatK
            ((∏ r : Fin μ, (den r).1) * (∏ j ∈ Finset.univ.erase i, dP j))) * toK (P₀ i) := by
          simp [Q₀, toK]
      _ = MvPolynomial.C (algebraMap PolyT RatK
            ((∏ r : Fin μ, (den r).1) * (∏ j ∈ Finset.univ.erase i, dP j))) *
            (MvPolynomial.C (algebraMap PolyT RatK (dP i)) * PK i) := by
          rw [hP₀ i]
      _ = MvPolynomial.C (algebraMap PolyT RatK D) * PK i := by
          rw [hD_split]; simp only [map_mul]; ring
  let hT : Fin n → MvPolynomial (Fin n) PolyT := fun i =>
    MvPolynomial.map Polynomial.C (g i) + MvPolynomial.C Polynomial.X * (X i) ^ e
  have hT_toK : ∀ i : Fin n, toK (hT i) = hK i := by
    intro i
    simp only [toK, hT, hK, map_add, map_mul, map_pow, map_X, MvPolynomial.map_map, map_C, tK]
    rfl
  have heqT : ∑ r : Fin μ, MvPolynomial.C (α₀ r) * MvPolynomial.map Polynomial.C (u r) =
      ∑ i : Fin n, Q₀ i * hT i := by
    have hinj : Function.Injective toK := MvPolynomial.map_injective _ (IsFractionRing.injective PolyT RatK)
    apply hinj
    rw [map_sum, map_sum]
    have hL : ∑ r : Fin μ, toK (MvPolynomial.C (α₀ r) * MvPolynomial.map Polynomial.C (u r)) =
        MvPolynomial.C (algebraMap PolyT RatK D) *
          ∑ r : Fin μ, MvPolynomial.C (αK r) * MvPolynomial.map (algebraMap ℂ RatK) (u r) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [toK, map_mul, map_C, MvPolynomial.map_map, hα₀ r]
      have hcomp : (algebraMap PolyT RatK).comp Polynomial.C = algebraMap ℂ RatK := rfl
      rw [hcomp, map_mul, mul_assoc]
    have hR : ∑ i : Fin n, toK (Q₀ i * hT i) =
        MvPolynomial.C (algebraMap PolyT RatK D) * ∑ i : Fin n, PK i * hK i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, hQ₀ i, hT_toK i, mul_assoc]
    rw [hL, hR, hPK]
  let G : Fin n → Polynomial R := fun i =>
    Polynomial.C (algebraMap (CoordinateRing n) R (g i)) +
      Polynomial.X * Polynomial.C (algebraMap (CoordinateRing n) R ((X i : CoordinateRing n) ^ e))
  have hG_lift : ∀ i : Fin n, liftPolyTtoLocal (hT i) = G i := by
    intro i
    simp only [hT, G, map_add, map_mul, map_pow, liftPolyTtoLocal_map_C]
    simp only [liftPolyTtoLocal, eval₂Hom_C, Polynomial.coe_mapRingHom, Polynomial.map_X, eval₂Hom_X']
    rw [← map_pow, ← map_pow]
  have hR_eq : ∑ r : Fin μ, Polynomial.map (algebraMap ℂ R) (α₀ r) *
        Polynomial.C (algebraMap (CoordinateRing n) R (u r)) =
      ∑ i : Fin n, liftPolyTtoLocal (Q₀ i) * G i := by
    have h := congrArg liftPolyTtoLocal heqT
    have hL : liftPolyTtoLocal (∑ r : Fin μ, MvPolynomial.C (α₀ r) * MvPolynomial.map Polynomial.C (u r)) =
        ∑ r : Fin μ, Polynomial.map (algebraMap ℂ R) (α₀ r) *
          Polynomial.C (algebraMap (CoordinateRing n) R (u r)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      exact liftPolyTtoLocal_C_mul_map_C (α₀ r) (u r)
    have hR : liftPolyTtoLocal (∑ i : Fin n, Q₀ i * hT i) =
        ∑ i : Fin n, liftPolyTtoLocal (Q₀ i) * G i := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, hG_lift i]
    exact hL.symm.trans (h.trans hR)
  have hα_zero : ∀ r : Fin μ, α₀ r = 0 := by
    have hkey : ∀ (N : ℕ) (α : Fin μ → PolyT) (Q : Fin n → Polynomial R),
        (∑ r : Fin μ, (α r).natDegree) ≤ N →
        (∑ r : Fin μ, Polynomial.map (algebraMap ℂ R) (α r) *
          Polynomial.C (algebraMap (CoordinateRing n) R (u r)) = ∑ i : Fin n, Q i * G i) →
        ∀ r : Fin μ, α r = 0 := by
      intro N
      induction N with
      | zero =>
        intro α Q hdeg hEq
        have hconst : ∀ r : Fin μ, α r = Polynomial.C ((α r).eval 0) := fun r => by
          have hd0 : (α r).natDegree = 0 :=
            Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)).trans hdeg)
          rw [Polynomial.eq_C_of_natDegree_eq_zero hd0]
          simp
        have hev := congrArg (Polynomial.eval 0) hEq
        simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_map,
          Polynomial.eval_C, G, Polynomial.eval_add, Polynomial.eval_X, zero_mul, add_zero] at hev
        have hsum_mem : ∑ r : Fin μ, (α r).eval 0 • b r = 0 := by
          have hJ_mem : ∑ r : Fin μ, algebraMap ℂ R ((α r).eval 0) * algebraMap (CoordinateRing n) R (u r) ∈ J := by
            have hev' : ∑ r : Fin μ, algebraMap ℂ R ((α r).eval 0) * algebraMap (CoordinateRing n) R (u r) =
                ∑ i : Fin n, (Q i).eval 0 * algebraMap (CoordinateRing n) R (g i) := by
              simpa [Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero] using hev
            rw [hev']
            apply Ideal.sum_mem
            intro i _
            apply Ideal.mul_mem_left
            exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨i, rfl⟩)
          have hq0 := Ideal.Quotient.eq_zero_iff_mem.mpr hJ_mem
          rw [map_sum] at hq0
          convert hq0 using 1
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [← hu r]
          change (α r).eval 0 • Ideal.Quotient.mkₐ ℂ J (algebraMap (CoordinateRing n) R (u r)) =
            Ideal.Quotient.mkₐ ℂ J (algebraMap ℂ R ((α r).eval 0) * algebraMap (CoordinateRing n) R (u r))
          rw [← map_smul, Algebra.smul_def]
        have hcoeff0 : ∀ r : Fin μ, (α r).eval 0 = 0 :=
          Fintype.linearIndependent_iff.mp b.linearIndependent _ hsum_mem
        intro r
        rw [hconst r, hcoeff0 r, map_zero]
      | succ N ih =>
        intro α Q hdeg hEq
        by_cases hall : ∀ r : Fin μ, (α r).eval 0 = 0
        · have hev := congrArg (Polynomial.eval 0) hEq
          simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_map,
            Polynomial.eval_C, G, Polynomial.eval_add, Polynomial.eval_X, zero_mul, add_zero] at hev
          have hsyz : ∑ i : Fin n, (Q i).eval 0 * algebraMap (CoordinateRing n) R (g i) = 0 := by
            have hL0 : ∑ r : Fin μ, Polynomial.eval₂ (algebraMap ℂ R) 0 (α r) *
                algebraMap (CoordinateRing n) R (u r) = 0 := by
              refine Finset.sum_eq_zero fun r _ => ?_
              rw [Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero, hall r, map_zero, zero_mul]
            exact hev.symm.trans hL0
          obtain ⟨B, hskew, _, hrep⟩ := koszul_syzygy_of_isWeaklyRegular
            (fun i => algebraMap (CoordinateRing n) R (g i)) hreg.1 (fun i => (Q i).eval 0) hsyz
          let Q' : Fin n → Polynomial R := fun i =>
            Q i - ∑ j : Fin n, Polynomial.C (B i j) * G j
          have hQ'_sum : ∑ i : Fin n, Q' i * G i = ∑ i : Fin n, Q i * G i := by
            have hzero : ∑ i : Fin n, (∑ j : Fin n, Polynomial.C (B i j) * G j) * G i = 0 := by
              have h2 : (2 : Polynomial R) = Polynomial.C (algebraMap ℂ R (2 : ℂ)) := by
                rw [map_ofNat, Polynomial.C_ofNat]
              let _ : Invertible (2 : Polynomial R) :=
                ⟨Polynomial.C (algebraMap ℂ R (2⁻¹ : ℂ)),
                  by rw [h2, ← map_mul, ← map_mul]; norm_num,
                  by rw [h2, ← map_mul, ← map_mul]; norm_num⟩
              have hsk := skew_sum_eq_zero (fun i j => Polynomial.C (B i j))
                (fun i j => by rw [hskew i j, map_neg]) G
              simpa only [Finset.sum_mul] using hsk
            exact sum_sub_mul_eq Q (fun i => ∑ j : Fin n, Polynomial.C (B i j) * G j) G hzero
          have hQ'_0 : ∀ i : Fin n, (Q' i).eval 0 = 0 := fun i => by
            simp only [Q', Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul,
              Polynomial.eval_C, G, Polynomial.eval_add, Polynomial.eval_X, zero_mul, add_zero]
            rw [hrep i, sub_self]
          have hdvd_α : ∀ r : Fin μ, Polynomial.X ∣ α r := fun r =>
            Polynomial.X_dvd_iff.mpr (by simpa [Polynomial.coeff_zero_eq_eval_zero] using hall r)
          have hdvd_Q' : ∀ i : Fin n, Polynomial.X ∣ Q' i := fun i =>
            Polynomial.X_dvd_iff.mpr (by simpa [Polynomial.coeff_zero_eq_eval_zero] using hQ'_0 i)
          choose α' hα' using hdvd_α
          choose Q'' hQ'' using hdvd_Q'
          have hEq' : ∑ r : Fin μ, Polynomial.map (algebraMap ℂ R) (α' r) *
                Polynomial.C (algebraMap (CoordinateRing n) R (u r)) =
              ∑ i : Fin n, Q'' i * G i := by
            have hXeq : Polynomial.X *
                (∑ r : Fin μ, Polynomial.map (algebraMap ℂ R) (α' r) *
                  Polynomial.C (algebraMap (CoordinateRing n) R (u r))) =
                Polynomial.X * (∑ i : Fin n, Q'' i * G i) := by
              rw [Finset.mul_sum, Finset.mul_sum]
              calc ∑ r : Fin μ, Polynomial.X *
                    (Polynomial.map (algebraMap ℂ R) (α' r) * Polynomial.C (algebraMap (CoordinateRing n) R (u r)))
                  = ∑ r : Fin μ, Polynomial.map (algebraMap ℂ R) (α r) *
                      Polynomial.C (algebraMap (CoordinateRing n) R (u r)) := by
                    refine Finset.sum_congr rfl fun r _ => ?_
                    rw [hα' r, Polynomial.map_mul, Polynomial.map_X, mul_assoc]
                _ = ∑ i : Fin n, Q' i * G i := hEq.trans hQ'_sum.symm
                _ = ∑ i : Fin n, Polynomial.X * (Q'' i * G i) := by
                    refine Finset.sum_congr rfl fun i _ => ?_
                    rw [hQ'' i, mul_assoc]
            ext k
            have hk := congrArg (fun p : Polynomial R => p.coeff (k + 1)) hXeq
            simpa [Polynomial.coeff_X_mul] using hk
          by_cases hall' : ∀ r : Fin μ, α' r = 0
          · intro r; rw [hα' r, hall' r, mul_zero]
          · push Not at hall'
            obtain ⟨r₀, hr₀⟩ := hall'
            have hdeg' : ∑ r : Fin μ, (α' r).natDegree ≤ N := by
              have hlt : ∑ r : Fin μ, (α' r).natDegree < ∑ r : Fin μ, (α r).natDegree := by
                refine Finset.sum_lt_sum (fun r _ => ?_) ⟨r₀, Finset.mem_univ r₀, ?_⟩
                · by_cases hr : α' r = 0
                  · simp [hr]
                  · rw [hα' r, Polynomial.natDegree_X_mul hr]; omega
                · rw [hα' r₀, Polynomial.natDegree_X_mul hr₀]; omega
              omega
            have hz' := ih α' Q'' hdeg' hEq'
            intro r; rw [hα' r, hz' r, mul_zero]
        · push Not at hall
          have hev := congrArg (Polynomial.eval 0) hEq
          simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_map,
            Polynomial.eval_C, G, Polynomial.eval_add, Polynomial.eval_X, zero_mul, add_zero] at hev
          have hsum_mem : ∑ r : Fin μ, (α r).eval 0 • b r = 0 := by
            have hJ_mem : ∑ r : Fin μ, algebraMap ℂ R ((α r).eval 0) * algebraMap (CoordinateRing n) R (u r) ∈ J := by
              have hev' : ∑ r : Fin μ, algebraMap ℂ R ((α r).eval 0) * algebraMap (CoordinateRing n) R (u r) =
                  ∑ i : Fin n, (Q i).eval 0 * algebraMap (CoordinateRing n) R (g i) := by
                simpa [Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero] using hev
              rw [hev']
              apply Ideal.sum_mem
              intro i _
              apply Ideal.mul_mem_left
              exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨i, rfl⟩)
            have hq0 := Ideal.Quotient.eq_zero_iff_mem.mpr hJ_mem
            rw [map_sum] at hq0
            convert hq0 using 1
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [← hu r]
            change (α r).eval 0 • Ideal.Quotient.mkₐ ℂ J (algebraMap (CoordinateRing n) R (u r)) =
              Ideal.Quotient.mkₐ ℂ J (algebraMap ℂ R ((α r).eval 0) * algebraMap (CoordinateRing n) R (u r))
            rw [← map_smul, Algebra.smul_def]
          obtain ⟨r₀, hr₀⟩ := hall
          exact (hr₀ (Fintype.linearIndependent_iff.mp b.linearIndependent _ hsum_mem r₀)).elim
    exact hkey (∑ r : Fin μ, (α₀ r).natDegree) α₀ (fun i => liftPolyTtoLocal (Q₀ i)) le_rfl hR_eq
  intro r
  have h0 : algebraMap PolyT RatK D * αK r = 0 := by
    rw [← hα₀ r, hα_zero r, map_zero]
  have hD_K : algebraMap PolyT RatK D ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective PolyT RatK)).mpr hD_ne
  exact (mul_eq_zero.mp h0).resolve_left hD_K

/-! ### Section 6: Matrix-determinant degree reduction and upper bound `≤ e ^ n` -/

noncomputable def evalTInv : PolyT →+* RatK :=
  Polynomial.eval₂RingHom (algebraMap ℂ RatK) (algebraMap PolyT RatK Polynomial.X)⁻¹

lemma evalTInv_injective : Function.Injective evalTInv := by
  let t : RatK := algebraMap PolyT RatK Polynomial.X
  have ht : t ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective PolyT RatK)).mpr Polynomial.X_ne_zero
  rw [injective_iff_map_eq_zero]
  intro P hP
  by_contra hPne
  let d := P.natDegree
  have hsum : evalTInv P = ∑ i ∈ Finset.range (d + 1), algebraMap ℂ RatK (P.coeff i) * t⁻¹ ^ i := by
    rw [evalTInv, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range]
  let Q : PolyT := ∑ i ∈ Finset.range (d + 1), Polynomial.C (P.coeff i) * Polynomial.X ^ (d - i)
  have hQ_K : algebraMap PolyT RatK Q = t ^ d * evalTInv P := by
    rw [hsum, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [map_mul, map_pow]
    have hcomp : algebraMap PolyT RatK (Polynomial.C (P.coeff i)) = algebraMap ℂ RatK (P.coeff i) := rfl
    rw [hcomp]
    have hpow : t ^ d * t⁻¹ ^ i = t ^ (d - i) := by
      rw [inv_pow, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero i ht), ← pow_add, Nat.sub_add_cancel hid]
    calc algebraMap ℂ RatK (P.coeff i) * t ^ (d - i)
        = algebraMap ℂ RatK (P.coeff i) * (t ^ d * t⁻¹ ^ i) := by rw [hpow]
      _ = t ^ d * (algebraMap ℂ RatK (P.coeff i) * t⁻¹ ^ i) := by ring
  rw [hP, mul_zero] at hQ_K
  have hQ0 : Q = 0 := IsFractionRing.injective PolyT RatK (by rwa [map_zero])
  have hcoeff0 := congrArg (fun p : PolyT => p.coeff 0) hQ0
  simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_zero] at hcoeff0
  rw [Finset.sum_eq_single d] at hcoeff0
  · simp only [Nat.sub_self, ↓reduceIte, mul_one] at hcoeff0
    exact hPne (Polynomial.leadingCoeff_eq_zero.mp (by simpa [d] using hcoeff0))
  · intro i hi hid
    have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hne : 0 ≠ d - i := by omega
    simp [hne]
  · intro hd; exact (hd (Finset.mem_range.mpr (Nat.lt_succ_self d))).elim

noncomputable def monFinset (n m : ℕ) : Finset (Fin n →₀ ℕ) :=
  (Finset.univ.image (fun f : Fin n → Fin (m + 1) =>
    Finsupp.equivFunOnFinite.symm (fun i => (f i).val))).filter (fun α => α.degree = m)

lemma mem_monFinset {n m : ℕ} {α : Fin n →₀ ℕ} :
    α ∈ monFinset n m ↔ α.degree = m := by
  simp only [monFinset, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · exact fun h => h.2
  · intro hdeg
    refine ⟨⟨fun i => ⟨α i, ?_⟩, ?_⟩, hdeg⟩
    · have hle : α i ≤ α.degree := by
        rw [Finsupp.degree]
        by_cases hi : i ∈ α.support
        · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
        · simp [Finsupp.notMem_support_iff.mp hi]
      omega
    · ext i; simp

noncomputable def goodFinset (n e : ℕ) : Finset (Fin n →₀ ℕ) :=
  Finset.univ.image (fun f : Fin n → Fin e =>
    Finsupp.equivFunOnFinite.symm (fun i => (f i).val))

lemma mem_goodFinset {n e : ℕ} {α : Fin n →₀ ℕ} :
    α ∈ goodFinset n e ↔ ∀ i : Fin n, α i < e := by
  simp only [goodFinset, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨f, rfl⟩ i
    simp [(f i).isLt]
  · intro hlt
    refine ⟨fun i => ⟨α i, hlt i⟩, ?_⟩
    ext i; simp

lemma card_goodFinset_le (n e : ℕ) : (goodFinset n e).card ≤ e ^ n := by
  refine Finset.card_image_le.trans ?_
  simp

lemma degree_reduction_span {n e : ℕ} (g : Fin n → CoordinateRing n)
    (hg_deg : ∀ i, (g i).totalDegree ≤ e) :
    let tK : RatK := algebraMap PolyT RatK Polynomial.X
    let hK : Fin n → MvPolynomial (Fin n) RatK := fun i =>
      MvPolynomial.map (algebraMap ℂ RatK) (g i) + MvPolynomial.C tK * (X i) ^ e
    let IK : Ideal (MvPolynomial (Fin n) RatK) := Ideal.span (Set.range hK)
    Submodule.span RatK
      (Set.range (fun α : goodFinset n e => Ideal.Quotient.mk IK (monomial α.1 (1 : RatK)))) = ⊤ := by
  intro tK hK IK
  have htK : tK ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective PolyT RatK)).mpr Polynomial.X_ne_zero
  let S : Submodule RatK (MvPolynomial (Fin n) RatK ⧸ IK) :=
    Submodule.span RatK (Set.range (fun α : goodFinset n e => Ideal.Quotient.mk IK (monomial α.1 (1 : RatK))))
  have hhom_step : ∀ (m : ℕ) (P : MvPolynomial (Fin n) RatK), P.IsHomogeneous m →
      ∃ (Q : MvPolynomial (Fin n) RatK),
        (∀ s ∈ Q.support, s.degree < m) ∧
        Ideal.Quotient.mk IK (P - Q) ∈ S := by
    intro m P hP
    let M := monFinset n m
    let colPoly : M → MvPolynomial (Fin n) PolyT := fun α =>
      if h : ∃ i : Fin n, e ≤ α.1 i then
        let i := Classical.choose h
        let β := α.1 - Finsupp.single i e
        monomial β 1 * ((X i) ^ e + MvPolynomial.C Polynomial.X *
          MvPolynomial.map Polynomial.C ((g i).homogeneousComponent e))
      else
        monomial α.1 1
    have hcol_hom : ∀ α : M, (colPoly α).IsHomogeneous m := by
      intro α
      have hαm : α.1.degree = m := mem_monFinset.mp α.2
      dsimp only [colPoly]
      split_ifs with h
      · set i := Classical.choose h
        have hi : e ≤ α.1 i := Classical.choose_spec h
        set β := α.1 - Finsupp.single i e
        have hβdeg : β.degree + e = m := by
          have hadd : β + Finsupp.single i e = α.1 := by
            ext j
            by_cases hj : j = i
            · subst hj; simp [β]; omega
            · simp [β, hj]
          rw [← hαm, ← hadd, map_add, Finsupp.degree_single]
        rw [← hβdeg]
        refine IsHomogeneous.mul (isHomogeneous_monomial 1 rfl) ?_
        refine IsHomogeneous.add (isHomogeneous_X_pow i e) ?_
        exact IsHomogeneous.C_mul
          ((homogeneousComponent_isHomogeneous e (g i)).map Polynomial.C) Polynomial.X
      · exact isHomogeneous_monomial 1 hαm
    have hcol_eval0 : ∀ α : M,
        MvPolynomial.map (Polynomial.evalRingHom 0) (colPoly α) = monomial α.1 (1 : ℂ) := by
      intro α
      dsimp only [colPoly]
      split_ifs with h
      · set i := Classical.choose h
        have hi : e ≤ α.1 i := Classical.choose_spec h
        set β := α.1 - Finsupp.single i e
        simp only [map_mul, map_add, map_monomial, map_C, map_one,
          Polynomial.coe_evalRingHom, Polynomial.eval_X, map_zero, zero_mul, add_zero,
          X_pow_eq_monomial, monomial_mul, mul_one]
        have hadd : β + Finsupp.single i e = α.1 := by
          ext j
          by_cases hj : j = i
          · subst hj; simp [β]; omega
          · simp [β, hj]
        rw [hadd]
      · simp [map_monomial]
    let A : Matrix M M PolyT := fun γ α => coeff γ.1 (colPoly α)
    have hA0 : A.map (Polynomial.evalRingHom 0) = 1 := by
      ext γ α
      change (Polynomial.evalRingHom 0) (coeff γ.1 (colPoly α)) = (1 : Matrix M M ℂ) γ α
      rw [← coeff_map, hcol_eval0 α, coeff_monomial, Matrix.one_apply]
      by_cases hga : α = γ
      · subst hga; simp
      · have hne : α.1 ≠ γ.1 := fun h => hga (Subtype.ext h)
        simp [hne, Ne.symm hga]
    have hdet_ne : A.det ≠ 0 := by
      intro hdet0
      have h0 := congrArg (Polynomial.evalRingHom 0) hdet0
      rw [RingHom.map_det,
        show (Polynomial.evalRingHom 0).mapMatrix A = A.map (Polynomial.evalRingHom 0) from rfl,
        hA0, Matrix.det_one, map_zero] at h0
      exact one_ne_zero h0
    let AK : Matrix M M RatK := A.map evalTInv
    have hAK_det : AK.det ≠ 0 := by
      rw [show AK.det = evalTInv A.det from (RingHom.map_det evalTInv A).symm]
      exact (map_ne_zero_iff evalTInv evalTInv_injective).mpr hdet_ne
    have hAK_unit : IsUnit AK := (Matrix.isUnit_iff_isUnit_det AK).mpr (isUnit_iff_ne_zero.mpr hAK_det)
    let v : M → RatK := fun γ => coeff γ.1 P
    let c : M → RatK := AK⁻¹.mulVec v
    have hc_mul : AK.mulVec c = v := by
      simp only [c, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv AK (isUnit_iff_ne_zero.mpr hAK_det),
        Matrix.one_mulVec]
    have hP_eq : P = ∑ α : M, MvPolynomial.C (c α) * MvPolynomial.map evalTInv (colPoly α) := by
      ext γ
      by_cases hγ : γ.degree = m
      · let γM : M := ⟨γ, mem_monFinset.mpr hγ⟩
        have hmul := congrFun hc_mul γM
        simp only [Matrix.mulVec, dotProduct, AK, A, v] at hmul
        rw [← hmul, coeff_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [coeff_C_mul, coeff_map, mul_comm]
        rfl
      · rw [hP.coeff_eq_zero hγ, coeff_sum]
        refine (Finset.sum_eq_zero fun α _ => ?_).symm
        rw [coeff_C_mul, coeff_map, (hcol_hom α).coeff_eq_zero hγ, map_zero, mul_zero]
    let errTerm : M → MvPolynomial (Fin n) RatK := fun α =>
      if h : ∃ i : Fin n, e ≤ α.1 i then
        let i := Classical.choose h
        let β := α.1 - Finsupp.single i e;
        -(MvPolynomial.C (c α * tK⁻¹) * monomial β 1 *
          MvPolynomial.map (algebraMap ℂ RatK) (g i - (g i).homogeneousComponent e))
      else
        0
    refine ⟨∑ α : M, errTerm α, ?_, ?_⟩
    · intro s hs
      have hmem_ex : ∃ α : M, s ∈ (errTerm α).support := by
        by_contra hall
        push Not at hall
        have hc0 : coeff s (∑ α : M, errTerm α) = 0 := by
          rw [coeff_sum]
          exact Finset.sum_eq_zero fun α _ => notMem_support_iff.mp (hall α)
        exact mem_support_iff.mp hs hc0
      obtain ⟨α, hαs⟩ := hmem_ex
      have hαm : α.1.degree = m := mem_monFinset.mp α.2
      dsimp only [errTerm] at hαs
      split_ifs at hαs with h
      · set i := Classical.choose h
        have hi : e ≤ α.1 i := Classical.choose_spec h
        set β := α.1 - Finsupp.single i e
        have hβdeg : β.degree + e = m := by
          have hadd : β + Finsupp.single i e = α.1 := by
            ext j
            by_cases hj : j = i
            · subst hj; simp [β]; omega
            · simp [β, hj]
          rw [← hαm, ← hadd, map_add, Finsupp.degree_single]
        rw [mem_support_iff, coeff_neg, neg_ne_zero] at hαs
        have hrew : MvPolynomial.C (c α * tK⁻¹) * monomial β (1 : RatK) = monomial β (c α * tK⁻¹) := by
          rw [C_mul_monomial, mul_one]
        rw [hrew, coeff_monomial_mul'] at hαs
        split_ifs at hαs with hβs
        · have hne_g : coeff (s - β) (g i - (g i).homogeneousComponent e) ≠ 0 := by
            intro hc0
            apply hαs
            rw [coeff_map, hc0, map_zero, mul_zero]
          have hdeg_lt : (s - β).degree < e := by
            have hle_e : (s - β).degree ≤ e := by
              have hsupp : s - β ∈ (g i).support := by
                rw [mem_support_iff]
                intro hgi0
                apply hne_g
                rw [coeff_sub, coeff_homogeneousComponent, hgi0]
                split_ifs <;> simp
              exact (le_totalDegree hsupp).trans (hg_deg i)
            have hne_e : (s - β).degree ≠ e := by
              intro heq
              apply hne_g
              rw [coeff_sub, coeff_homogeneousComponent, if_pos heq, sub_self]
            omega
          have hs_eq : β + (s - β) = s := add_tsub_cancel_of_le hβs
          rw [← hs_eq, map_add]
          omega
        · exact (hαs rfl).elim
      · simp at hαs
    · rw [hP_eq, ← Finset.sum_sub_distrib, map_sum]
      refine Submodule.sum_mem S fun α _ => ?_
      dsimp only [colPoly, errTerm]
      split_ifs with h
      · set i := Classical.choose h
        set β := α.1 - Finsupp.single i e
        have hsub : MvPolynomial.C (c α) * MvPolynomial.map evalTInv
              (monomial β 1 * ((X i) ^ e + MvPolynomial.C Polynomial.X *
                MvPolynomial.map Polynomial.C ((g i).homogeneousComponent e))) -
            -(MvPolynomial.C (c α * tK⁻¹) * monomial β 1 *
              MvPolynomial.map (algebraMap ℂ RatK) (g i - (g i).homogeneousComponent e)) =
            (MvPolynomial.C (c α * tK⁻¹) * monomial β 1) * hK i := by
          have hcomp1 : evalTInv.comp Polynomial.C = algebraMap ℂ RatK := by
            ext z; simp [evalTInv]
          have hX : evalTInv Polynomial.X = tK⁻¹ := by
            simp [evalTInv, tK]
          simp only [map_mul, map_add, map_pow, map_X, map_monomial, map_C, map_one,
            MvPolynomial.map_map, hcomp1, hX, map_sub, hK]
          set pC := (MvPolynomial.C (c α) : MvPolynomial (Fin n) RatK)
          set pT := (MvPolynomial.C tK : MvPolynomial (Fin n) RatK)
          set pTinv := (MvPolynomial.C tK⁻¹ : MvPolynomial (Fin n) RatK)
          set pM := (monomial β (1 : RatK) : MvPolynomial (Fin n) RatK)
          set pX := ((X i : MvPolynomial (Fin n) RatK) ^ e)
          set pG := MvPolynomial.map (algebraMap ℂ RatK) (g i)
          set pGe := MvPolynomial.map (algebraMap ℂ RatK) ((g i).homogeneousComponent e)
          have htinv : pTinv * pT = 1 := by
            dsimp only [pTinv, pT]
            rw [← map_mul, inv_mul_cancel₀ htK, map_one]
          linear_combination -(pC * pM * pX) * htinv
        rw [hsub]
        have hmem_IK : (MvPolynomial.C (c α * tK⁻¹) * monomial β 1) * hK i ∈ IK :=
          Ideal.mul_mem_left IK _ (Ideal.subset_span ⟨i, rfl⟩)
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem_IK]
        exact S.zero_mem
      · push Not at h
        have hgood : α.1 ∈ goodFinset n e := mem_goodFinset.mpr h
        simp only [sub_zero, map_monomial, map_one]
        change Ideal.Quotient.mkₐ RatK IK (MvPolynomial.C (c α) * monomial α.1 1) ∈ S
        rw [← MvPolynomial.smul_eq_C_mul, map_smul]
        exact S.smul_mem (c α) (Submodule.subset_span ⟨⟨α.1, hgood⟩, rfl⟩)
  have hall_poly : ∀ (k : ℕ) (P : MvPolynomial (Fin n) RatK),
      (∀ s ∈ P.support, s.degree ≤ k) → Ideal.Quotient.mk IK P ∈ S := by
    intro k
    induction k with
    | zero =>
      intro P hP
      have hhom : P.IsHomogeneous 0 := fun s hs => by
        change (Finsupp.weight (fun _ => 1)) s = 0
        rw [← Finsupp.degree_eq_weight_one]
        exact Nat.eq_zero_of_le_zero (hP s (mem_support_iff.mpr hs))
      obtain ⟨Q, hQ, hPQ⟩ := hhom_step 0 P hhom
      have hQ0 : Q = 0 := by
        ext s
        by_contra hs
        exact Nat.not_lt_zero s.degree (hQ s (mem_support_iff.mpr hs))
      simpa [hQ0] using hPQ
    | succ k ih =>
      intro P hP
      let Pm := P.homogeneousComponent (k + 1)
      obtain ⟨Q, hQ, hPmQ⟩ := hhom_step (k + 1) Pm (homogeneousComponent_isHomogeneous (k + 1) P)
      let R' := P - Pm + Q
      have hR'_deg : ∀ s ∈ R'.support, s.degree ≤ k := by
        intro s hs
        by_cases hsQ : s ∈ Q.support
        · exact Nat.lt_succ_iff.mp (hQ s hsQ)
        · have hsP : s ∈ (P - Pm).support := by
            rw [mem_support_iff] at hs ⊢
            rw [coeff_add, notMem_support_iff.mp hsQ, add_zero] at hs
            exact hs
          have hne_k1 : s.degree ≠ k + 1 := by
            intro hdeg
            apply mem_support_iff.mp hsP
            rw [coeff_sub, coeff_homogeneousComponent, if_pos hdeg, sub_self]
          have hmemP : s ∈ P.support := by
            rw [mem_support_iff]
            intro hc0
            apply mem_support_iff.mp hsP
            rw [coeff_sub, coeff_homogeneousComponent, hc0]
            split_ifs <;> simp
          have hle := hP s hmemP
          omega
      have hR'_mem : Ideal.Quotient.mk IK R' ∈ S := ih R' hR'_deg
      have hdecomp : P = R' + (Pm - Q) := by simp [R']
      rw [hdecomp, map_add]
      exact S.add_mem hR'_mem hPmQ
  rw [eq_top_iff]
  intro z _
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact hall_poly P.totalDegree P (fun s hs => le_totalDegree hs)

lemma finrank_generic_le {n e : ℕ} (g : Fin n → CoordinateRing n)
    (hg_deg : ∀ i, (g i).totalDegree ≤ e) :
    let tK : RatK := algebraMap PolyT RatK Polynomial.X
    let hK : Fin n → MvPolynomial (Fin n) RatK := fun i =>
      MvPolynomial.map (algebraMap ℂ RatK) (g i) + MvPolynomial.C tK * (X i) ^ e
    let IK : Ideal (MvPolynomial (Fin n) RatK) := Ideal.span (Set.range hK)
    Module.Finite RatK (MvPolynomial (Fin n) RatK ⧸ IK) ∧
      Module.finrank RatK (MvPolynomial (Fin n) RatK ⧸ IK) ≤ e ^ n := by
  intro tK hK IK
  have hspan := degree_reduction_span g hg_deg
  have hfin : Module.Finite RatK (MvPolynomial (Fin n) RatK ⧸ IK) :=
    Module.Finite.of_fg_top (by
      rw [← hspan]
      exact Submodule.fg_span (Set.finite_range _))
  refine ⟨hfin, ?_⟩
  have hle : Module.finrank RatK (MvPolynomial (Fin n) RatK ⧸ IK) ≤
      Fintype.card (goodFinset n e) :=
    finrank_le_of_span_eq_top hspan
  rw [Fintype.card_coe] at hle
  exact hle.trans (card_goodFinset_le n e)

/-! ### Section 7: Assembly of Part 1 and Part 2 -/

lemma part1_at_zero {n d : ℕ} (f : CoordinateRing n) (hf_deg : f.totalDegree ≤ d) :
    milnorBound f 0 d := by
  cases n with
  | zero => exact milnorBound_dim_zero d f
  | succ n =>
    intro _ hpd hfin
    by_cases hd1 : d ≤ 1
    · have hJ_bot : localJacobian f 0 = ⊥ := by
        unfold localJacobian
        have hzero : ∀ i : Fin (n + 1), pderiv i f = 0 := fun i => by
          have htd : (pderiv i f).totalDegree = 0 :=
            Nat.eq_zero_of_le_zero ((totalDegree_pderiv_le i f).trans (by omega))
          have hC := totalDegree_eq_zero_iff_eq_C.mp htd
          have h0 := hpd i
          rw [hC, eval_C] at h0
          rw [hC, h0, map_zero]
        rw [Ideal.map_eq_bot_iff_le_ker]
        rw [Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        dsimp only
        rw [hzero i]
        exact Ideal.zero_mem _
      have hfin0 : Module.Finite ℂ (LocalRingAt (n := n + 1) 0) := by
        have : Module.Finite ℂ (LocalRingAt (n := n + 1) 0 ⧸ (⊥ : Ideal (LocalRingAt (n := n + 1) 0))) := by
          rwa [hJ_bot] at hfin
        exact Module.Finite.equiv
          ((Submodule.quotEquivOfEqBot
            (⊥ : Submodule (LocalRingAt (n := n + 1) 0) (LocalRingAt (n := n + 1) 0)) rfl).restrictScalars ℂ)
      exact (not_finite_localRingAt_of_pos (Nat.succ_pos n) hfin0).elim
    · let g : Fin (n + 1) → CoordinateRing (n + 1) := fun i => pderiv i f
      have hg_deg : ∀ i, (g i).totalDegree ≤ d - 1 := fun i =>
        (totalDegree_pderiv_le i f).trans (Nat.sub_le_sub_right hf_deg 1)
      obtain ⟨hfinK, hrankK⟩ := finrank_generic_le g hg_deg
      exact (finrank_local_le_finrank_generic g hpd hfin hfinK).trans hrankK

lemma part1 (n d : ℕ) (f : CoordinateRing n) (p : Fin n → ℂ)
    (_ : 0 < d) (hf_deg : f.totalDegree ≤ d) :
    milnorBound f p d := by
  rw [milnorBound_zero_iff]
  exact part1_at_zero (transEquiv p f) ((totalDegree_transEquiv_le p f).trans hf_deg)

end OMA.P_mo_126899

theorem OMA.solution : type_of% @OMA.S_mo_126899.main :=
  ⟨OMA.P_mo_126899.part1,
    fun n d F σ p hd _ hF =>
      OMA.P_mo_126899.part1 n d _ p hd (OMA.P_mo_126899.chartEquation_totalDegree_le F σ hF)⟩
