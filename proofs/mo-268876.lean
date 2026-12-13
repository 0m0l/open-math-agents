import OMAStatements.S_mo_268876

/- Crux (Picard–Vessiot fixed field).
For every type K with Field K, Algebra Base K and Differential K, every
A : Matrix (Fin 3) (Fin 3) Base, every Y : Matrix (Fin 3) (Fin 3) K,
and every x : K, if IsPicardVessiot A Y and
  ∀ σ : K ≃ₐ[Base] K, (∀ y : K, σ (y′) = (σ y)′) → σ x = x,
then ∃ a : Base, algebraMap Base K a = x.
-/

namespace OMA.S_mo_268876

open scoped Differential TensorProduct
open Algebra.TensorProduct

noncomputable section

private abbrev Jet (R : Type*) [CommRing R] := TrivSqZeroExt R R

private def jetHom {K S : Type*} [CommRing K] [Differential K] [CommRing S]
    (f : K →+* S) : K →+* Jet S where
  toFun a := ⟨f a, f a′⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' x y := by
    ext
    · exact map_add f _ _
    · change f ((x + y)′) = f x′ + f y′
      simp
  map_mul' x y := by
    ext
    · exact map_mul f _ _
    · change f ((x * y)′) = f x * f y′ + f x′ * f y
      simp [Derivation.leibniz, mul_comm]

variable {F K : Type*} [Field F] [Field K] [Algebra F K] [Differential K]

private abbrev leftInj : K →ₐ[F] K ⊗[F] K := includeLeft
private abbrev rightInj : K →ₐ[F] K ⊗[F] K := includeRight

private def tensorJet
    (hd : ∀ a : F, ∃ b : F, (algebraMap F K a)′ = algebraMap F K b) :
    K ⊗[F] K →+* Jet (K ⊗[F] K) := by
  let l := jetHom (leftInj (F := F) (K := K)).toRingHom
  let r := jetHom (rightInj (F := F) (K := K)).toRingHom
  let aD : Algebra F (Jet (K ⊗[F] K)) := (l.comp (algebraMap F K)).toAlgebra
  letI := aD
  letI : SMul F (Jet (K ⊗[F] K)) := aD.toSMul
  letI : SMul F F := (inferInstance : Algebra F F).toSMul
  letI : IsScalarTower F F (Jet (K ⊗[F] K)) :=
    IsScalarTower.of_algebraMap_eq (R := F) (S := F) (A := Jet (K ⊗[F] K)) fun a => by
      simp only [Algebra.algebraMap_self, RingHom.id_apply]
  let l' : K →ₐ[F] Jet (K ⊗[F] K) := ⟨l, fun _ => rfl⟩
  let r' : K →ₐ[F] Jet (K ⊗[F] K) := ⟨r, fun a => by
    obtain ⟨b, hb⟩ := hd a
    change r (algebraMap F K a) = l (algebraMap F K a)
    ext
    · exact (rightInj (F := F)).commutes a |>.trans ((leftInj (F := F)).commutes a).symm
    · change rightInj ((algebraMap F K a)′) = leftInj ((algebraMap F K a)′)
      rw [hb, AlgHom.commutes, AlgHom.commutes]⟩
  exact (Algebra.TensorProduct.lift (R := F) (S := F) l' r' (fun _ _ => mul_comm _ _)).toRingHom

private theorem tensorJet_tmul
    (hd : ∀ a : F, ∃ b : F, (algebraMap F K a)′ = algebraMap F K b) (x y : K) :
    tensorJet hd (x ⊗ₜ[F] y) = jetHom (leftInj (F := F)).toRingHom x *
      jetHom (rightInj (F := F)).toRingHom y := rfl

private theorem tensorJet_fst
    (hd : ∀ a : F, ∃ b : F, (algebraMap F K a)′ = algebraMap F K b) (z : K ⊗[F] K) :
    (tensorJet hd z).fst = z := by
  induction z with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | tmul x y =>
    rw [tensorJet_tmul, TrivSqZeroExt.fst_mul]
    change (x ⊗ₜ[F] 1) * (1 ⊗ₜ[F] y) = x ⊗ₜ[F] y
    simp [Algebra.TensorProduct.tmul_mul_tmul]

private def tensorDerivation
    (hd : ∀ a : F, ∃ b : F, (algebraMap F K a)′ = algebraMap F K b) :
    Derivation ℤ (K ⊗[F] K) (K ⊗[F] K) :=
  Derivation.mk' ((TrivSqZeroExt.sndHom (K ⊗[F] K) (K ⊗[F] K)).toAddMonoidHom.comp
    (tensorJet hd).toAddMonoidHom).toIntLinearMap
    (by
      intro x y
      change (tensorJet hd (x * y)).snd = x * (tensorJet hd y).snd + y * (tensorJet hd x).snd
      rw [map_mul, TrivSqZeroExt.snd_mul]
      simp [tensorJet_fst, smul_eq_mul, mul_comm])

private theorem tensorDerivation_tmul
    (hd : ∀ a : F, ∃ b : F, (algebraMap F K a)′ = algebraMap F K b) (x y : K) :
    tensorDerivation hd (x ⊗ₜ[F] y) = x′ ⊗ₜ[F] y + x ⊗ₜ[F] y′ := by
  change (tensorJet hd (x ⊗ₜ[F] y)).snd = _
  rw [tensorJet_tmul, TrivSqZeroExt.snd_mul]
  change (x ⊗ₜ[F] (1 : K)) * (1 ⊗ₜ[F] y′) + (x′ ⊗ₜ[F] (1 : K)) * (1 ⊗ₜ[F] y) = _
  simp [Algebra.TensorProduct.tmul_mul_tmul, add_comm]

end

end OMA.S_mo_268876


namespace OMA.S_mo_268876

open scoped Differential
open MvPolynomial

noncomputable section

private def coeffDeriv {ι K : Type*} [CommRing K] [Differential K]
    (p : MvPolynomial ι K) : MvPolynomial ι K :=
  AddMonoidAlgebra.map (Differential.deriv.toLinearMap.toAddMonoidHom) p

private theorem coeff_coeffDeriv {ι K : Type*} [CommRing K] [Differential K]
    (m : ι →₀ ℕ) (p : MvPolynomial ι K) : coeff m (coeffDeriv p) = (coeff m p)′ := rfl

private theorem eval₂_deriv_of_constants {ι K L : Type*}
    [CommRing K] [CommRing L] [Differential K] [Differential L]
    (f : K →+* L) (hf : ∀ x : K, (f x)′ = f x′)
    (v : ι → L) (hv : ∀ i, (v i)′ = 0) (p : MvPolynomial ι K) :
    (eval₂ f v p)′ = eval₂ f v (coeffDeriv p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
    have hC : coeffDeriv (C (σ := ι) a) = C a′ := by
      ext m
      by_cases h : m = 0 <;> simp [coeff_coeffDeriv, coeff_C, eq_comm, h]
    rw [hC, eval₂_C, eval₂_C, hf]
  | add p q hp hq =>
    have hadd : coeffDeriv (p + q) = coeffDeriv p + coeffDeriv q := by
      ext m
      simp [coeff_coeffDeriv, coeff_add]
    rw [hadd]
    simp [hp, hq]
  | mul_X p i hp =>
    have hmul : coeffDeriv (p * X i) = coeffDeriv p * X i := by
      ext m
      by_cases h : i ∈ m.support <;> simp [coeff_coeffDeriv, coeff_mul_X', h]
    rw [hmul]
    simp [Derivation.leibniz, hv, hp, mul_comm]

private theorem stable_ideal_constants {ι k K : Type*} [Field k] [Field K]
    [Algebra k K] [Differential K]
    (hconst : ∀ x : K, x′ = 0 → ∃ c : k, algebraMap k K c = x)
    (I : Ideal (MvPolynomial ι K)) (hI : ∀ p ∈ I, coeffDeriv p ∈ I) :
    I ≤ Ideal.span (MvPolynomial.map (algebraMap k K) ''
      {q : MvPolynomial ι k | MvPolynomial.map (algebraMap k K) q ∈ I}) := by
  classical
  let J : Ideal (MvPolynomial ι K) := Ideal.span (MvPolynomial.map (algebraMap k K) ''
      {q : MvPolynomial ι k | MvPolynomial.map (algebraMap k K) q ∈ I})
  suffices ∀ (s : Finset (ι →₀ ℕ)) (p : MvPolynomial ι K), p ∈ I →
      p.support ⊆ s → p ∈ J from fun p hp => this p.support p hp (Finset.Subset.refl _)
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro p hp hps
    by_cases h0 : p = 0
    · simpa [h0] using J.zero_mem
    let P := fun n => ∃ g : MvPolynomial ι K, g ∈ I ∧ g ≠ 0 ∧ g.support ⊆ s ∧
      g.support.card = n
    have hex : ∃ n, P n := ⟨p.support.card, p, hp, h0, hps, rfl⟩
    obtain ⟨g, hg, hg0, hgs, hgc⟩ := Nat.find_spec hex
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr
      (fun h => hg0 (support_eq_empty.mp h))
    let u := C ((coeff i g)⁻¹) * g
    have hu : u ∈ I := I.mul_mem_left _ hg
    have hci : coeff i u = 1 := by
      simp [u, coeff_C_mul, mem_support_iff.mp hi]
    have hus : u.support ⊆ g.support := by
      intro m hm
      have hn := mem_support_iff.mp hm
      simp only [u, coeff_C_mul, mul_ne_zero_iff] at hn
      exact mem_support_iff.mpr hn.2
    have hd : coeffDeriv u = 0 := by
      by_contra hd0
      have hds : (coeffDeriv u).support ⊆ g.support.erase i := by
        intro m hm
        rw [mem_support_iff, coeff_coeffDeriv] at hm
        refine Finset.mem_erase.mpr ⟨?_, hus (mem_support_iff.mpr fun he => hm (by simp [he]))⟩
        rintro rfl
        exact hm (by simp [hci])
      have hlt : (coeffDeriv u).support.card < Nat.find hex := by
        rw [← hgc]
        exact Finset.card_lt_card (hds.trans_ssubset (Finset.erase_ssubset hi))
      exact (Nat.not_lt_of_ge (Nat.find_min' hex
        ⟨_, hI u hu, hd0, hds.trans ((Finset.erase_subset _ _).trans hgs), rfl⟩)) hlt
    have hj : u ∈ J := by
      have hc (m : ι →₀ ℕ) : ∃ c : k, algebraMap k K c = coeff m u :=
        hconst _ (by rw [← coeff_coeffDeriv, hd, coeff_zero])
      choose c hc using hc
      let q : MvPolynomial ι k := ∑ m ∈ u.support, monomial m (c m)
      have he : MvPolynomial.map (algebraMap k K) q = u := by
        simpa [q, hc] using u.as_sum.symm
      exact Ideal.subset_span ⟨q, by simpa only [Set.mem_setOf_eq, he] using hu, he⟩
    let p₁ := p - C (coeff i p) * u
    have hp₁ : p₁ ∈ I := I.sub_mem hp (I.mul_mem_left _ hu)
    have hp₁s : p₁.support ⊆ s.erase i := by
      intro m hm
      rw [mem_support_iff] at hm
      refine Finset.mem_erase.mpr ⟨?_, ?_⟩
      · rintro rfl
        exact hm (by simp [p₁, coeff_C_mul, hci])
      · by_contra hs
        have ha := notMem_support_iff.mp (fun h => hs (hps h))
        have hb := notMem_support_iff.mp (fun h => hs (hgs (hus h)))
        exact hm (by simp [p₁, coeff_C_mul, ha, hb])
    have hp₁j := ih _ (Finset.erase_ssubset (hgs hi)) p₁ hp₁ hp₁s
    simpa [p₁] using J.add_mem hp₁j (J.mul_mem_left (C (coeff i p)) hj)

end

end OMA.S_mo_268876


namespace OMA.S_mo_268876

open scoped TensorProduct
open Algebra.TensorProduct Polynomial

noncomputable section

private theorem tensor_powers {F K : Type*} [Field F] [Field K] [Algebra F K]
    (x : K) (n : ℕ) (h : LinearIndependent F fun i : Fin n => x ^ i.val) :
    LinearIndependent K fun i : Fin n => ((1 : K) ⊗ₜ[F] x) ^ i.val := by
  convert Module.Flat.linearIndependent_one_tmul (S := K) h using 1
  funext i
  rw [Algebra.TensorProduct.tmul_pow, one_pow]

private theorem tensor_difference_not_nilpotent {F K : Type*} [Field F] [Field K]
    [CharZero F] [Algebra F K] (x : K)
    (hx : IsNilpotent ((1 : K) ⊗ₜ[F] x - x ⊗ₜ[F] (1 : K))) :
    x ∈ Set.range (algebraMap F K) := by
  classical
  let z : K ⊗[F] K := (1 : K) ⊗ₜ[F] x
  obtain ⟨n, hn⟩ := hx
  let p : K[X] := (X - C x)^n
  have hp : aeval z p = 0 := by
    simpa [p, z, Algebra.TensorProduct.algebraMap_apply] using hn
  have hpm : p.Monic := (monic_X_sub_C x).pow _
  have ha : IsIntegral F x := by
    by_contra hx'
    have ht : Transcendental F x := fun h => hx' h.isIntegral
    have hi := (Polynomial.basisMonomials F).linearIndependent.map'
      (Polynomial.aeval x : F[X] →ₐ[F] K).toLinearMap (LinearMap.ker_eq_bot.mpr (transcendental_iff_injective.mp ht))
    have hip : LinearIndependent F (fun i : ℕ => x ^ i) := by
      simpa [Function.comp_def, Polynomial.coe_basisMonomials, aeval_monomial] using hi
    have hib := tensor_powers x (p.natDegree + 1)
      (hip.comp Fin.val Fin.val_injective)
    have hsum : ∑ i : Fin (p.natDegree + 1), p.coeff i • z ^ i.val = 0 := by
      simpa only [Polynomial.aeval_eq_sum_range, Finset.sum_range] using hp
    have hc := Fintype.linearIndependent_iff.mp hib (fun i => p.coeff i) hsum
      ⟨p.natDegree, Nat.lt_succ_self _⟩
    exact one_ne_zero (hpm.symm.trans hc)
  let q := (minpoly F x).map (algebraMap F K)
  have hq : aeval z q = 0 := by
    have h : (aeval z : K[X] →ₐ[K] (K ⊗[F] K)).toRingHom.comp (Polynomial.mapRingHom (algebraMap F K)) =
        (includeRight : K →ₐ[F] (K ⊗[F] K)).toRingHom.comp (aeval x : F[X] →ₐ[F] K).toRingHom := by
      apply Polynomial.ringHom_ext
      · intro r
        change (aeval z) (Polynomial.map (algebraMap F K) (C r)) = (includeRight : K →ₐ[F] _) (aeval x (C r))
        simp [← IsScalarTower.algebraMap_apply]
      · simp [z]
    simpa [q] using DFunLike.congr_fun h (minpoly F x)
  have hqm : q.Monic := (minpoly.monic ha).map _
  have hqn : q.natDegree = (minpoly F x).natDegree := by
    simp [q]
  have hm : minpoly K z = q := by
    refine minpoly.eq_of_linearIndependent _ _ hqm hq (minpoly F x).natDegree ?_ ?_
    · rw [degree_eq_natDegree hqm.ne_zero, hqn]
    · exact tensor_powers x _ (linearIndependent_pow x)
  have hsq : Squarefree q := ((minpoly.irreducible ha).separable.map).squarefree
  have hd : q ∣ p := hm ▸ minpoly.dvd _ _ hp
  have hd' : q ∣ X - C x := hsq.isRadical _ _ hd
  have hdeg := (natDegree_le_of_dvd hd' (X_sub_C_ne_zero x))
  rw [hqn, natDegree_X_sub_C] at hdeg
  exact (minpoly.natDegree_eq_one_iff (A := F) (x := x)).mp (le_antisymm hdeg (minpoly.natDegree_pos ha))

end

end OMA.S_mo_268876


namespace OMA.S_mo_268876

open scoped Differential
open Matrix MvPolynomial

noncomputable section

private theorem matrix_deriv_mul {R ι : Type*} [CommRing R] [Differential R]
    [Fintype ι] (A B : Matrix ι ι R) :
    (A * B).map Differential.deriv = A.map Differential.deriv * B +
      A * B.map Differential.deriv := by
  ext i j
  simp [Matrix.mul_apply, Derivation.leibniz, Finset.sum_add_distrib, mul_comm, add_comm]

private theorem ring_hopfian {R : Type*} [CommRing R] [IsNoetherianRing R]
    (f : R →+* R) (hf : Function.Surjective f) : Function.Injective f := by
  rw [RingHom.injective_iff_ker_eq_bot]
  refine le_antisymm (fun x hx => Ideal.mem_bot.mpr ?_) bot_le
  let k : ℕ →o Ideal R :=
    ⟨fun n => RingHom.ker (f ^ n), monotone_nat_of_le_succ fun n y hy => by
      change (f ^ (n + 1)) y = 0
      rw [pow_succ']
      change f ((f ^ n) y) = 0
      rw [RingHom.mem_ker.mp hy, map_zero]⟩
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr (inferInstance : IsNoetherianRing R) k
  obtain ⟨y, hy⟩ := (hf.iterate n) x
  have hy' : (f ^ n) y = x := hy
  have h : y ∈ k (n + 1) := by
    change (f ^ (n + 1)) y = 0
    rw [pow_succ']
    change f ((f ^ n) y) = 0
    rw [hy', RingHom.mem_ker.mp hx]
  have hm : k (n + 1) = k n := (hn _ (Nat.le_succ _)).symm
  rw [hm] at h
  exact hy'.symm.trans (RingHom.mem_ker.mp h)

private abbrev flatMatrix {ι R : Type*} (Y : Matrix ι ι R) (i : ι × ι) : R := Y i.1 i.2

private theorem aeval_mul_matrix_range {F K ι : Type*} [Field F] [Field K] [Algebra F K]
    [Fintype ι] (Y : Matrix ι ι K) (C₀ : Matrix ι ι F) :
    (aeval (R := F) (flatMatrix (Y * C₀.map (algebraMap F K)))).range ≤
      (aeval (R := F) (flatMatrix Y)).range := by
  rw [aeval_range]
  apply Algebra.adjoin_le
  rintro _ ⟨⟨i, j⟩, rfl⟩
  let R := (aeval (R := F) (flatMatrix Y)).range
  change (∑ k, Y i k * algebraMap F K (C₀ k j)) ∈ R
  exact Subalgebra.sum_mem R fun k _ =>
    R.mul_mem ⟨X (i, k), aeval_X _ _⟩ (R.algebraMap_mem _)

private theorem specialize_solution_matrix {F K ι : Type*} [Field F] [Field K]
    [Algebra F K] [Differential K] [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι F} {Y : Matrix ι ι K}
    (hd : ∀ a : F, ∃ b : F, (algebraMap F K a)′ = algebraMap F K b)
    (hY : Y.map Differential.deriv = A.map (algebraMap F K) * Y)
    (hgen : IntermediateField.adjoin F (Set.range (flatMatrix Y)) = ⊤)
    (C₀ : Matrix ι ι F) (hC : IsUnit C₀.det)
    (hcd : ∀ i j, (algebraMap F K (C₀ i j))′ = 0)
    (hrel : ∀ P : MvPolynomial (ι × ι) F, aeval (flatMatrix Y) P = 0 →
      aeval (flatMatrix (Y * C₀.map (algebraMap F K))) P = 0) :
    ∃ σ : K ≃ₐ[F] K, (∀ x : K, σ x′ = (σ x)′) ∧
      Y.map σ = Y * C₀.map (algebraMap F K) := by
  classical
  let W := Y * C₀.map (algebraMap F K)
  let e : MvPolynomial (ι × ι) F →ₐ[F] K := aeval (flatMatrix Y)
  let e' : MvPolynomial (ι × ι) F →ₐ[F] K := aeval (flatMatrix W)
  have hback : W * C₀⁻¹.map (algebraMap F K) = Y := by
    simp [W, Matrix.mul_assoc, ← Matrix.map_mul, Matrix.mul_nonsing_inv _ hC]
  have hrange : e'.range = e.range := by
    apply le_antisymm (aeval_mul_matrix_range Y C₀)
    simpa only [hback] using aeval_mul_matrix_range W C₀⁻¹
  let ee : MvPolynomial (ι × ι) F →ₐ[F] e.range :=
    e'.codRestrict e.range (fun p => hrange ▸ e'.mem_range_self p)
  have hsurj : Function.Surjective ee := by
    rintro ⟨x, hx⟩
    rw [← hrange] at hx
    obtain ⟨p, hp⟩ := hx
    exact ⟨p, Subtype.ext hp⟩
  have hker : RingHom.ker e.rangeRestrict.toRingHom ≤ RingHom.ker ee.toRingHom := by
    intro p hp
    apply Subtype.ext
    exact hrel p (congr_arg Subtype.val (RingHom.mem_ker.mp hp))
  let g := AlgHom.liftOfSurjective _ e.rangeRestrict_surjective ee hker
  have hgs := AlgHom.liftOfSurjective_surjective _ e.rangeRestrict_surjective ee hker hsurj
  letI : IsNoetherianRing e.range := isNoetherianRing_of_surjective _ _ _
    e.rangeRestrict_surjective
  have hgi : Function.Injective g := ring_hopfian g.toRingHom hgs
  letI : IsFractionRing e.range K := IsFractionRing.of_field _ _ (fun x => by
    have hx : x ∈ IntermediateField.adjoin F (Set.range (flatMatrix Y)) := by simp [hgen]
    obtain ⟨p, hp, q, hq, he⟩ := IntermediateField.mem_adjoin_iff_div.mp hx
    rw [← aeval_range] at hp hq
    exact ⟨⟨p, hp⟩, ⟨q, hq⟩, he⟩)
  let j := e.range.val.comp g
  let s : K →ₐ[F] K := IsFractionRing.liftAlgHom (g := j) (Subtype.val_injective.comp hgi)
  have hs (u : e.range) : s (u : K) = (g u : K) := by
    exact IsFractionRing.lift_algebraMap (Subtype.val_injective.comp hgi) u
  have hsw (i j : ι) : s (Y i j) = W i j := by
    simpa [e, ee, e', g, flatMatrix] using hs (e.rangeRestrict (X (i, j)))
  have hss : Function.Surjective s := by
    intro x
    have hx : x ∈ IntermediateField.adjoin F (Set.range (flatMatrix Y)) := by simp [hgen]
    obtain ⟨p, hp, q, hq, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hx
    rw [← aeval_range] at hp hq
    obtain ⟨u, hu⟩ := hgs ⟨p, hp⟩
    obtain ⟨v, hv⟩ := hgs ⟨q, hq⟩
    change g u = ⟨p, hp⟩ at hu
    change g v = ⟨q, hq⟩ at hv
    exact ⟨(u : K) / v, by simp [map_div₀, hs, hu, hv]⟩
  let σ := AlgEquiv.ofBijective s ⟨s.injective, hss⟩
  have hσ : Y.map σ = W := by ext i j; exact hsw i j
  refine ⟨σ, ?_, hσ⟩
  intro x
  have hx : x ∈ IntermediateField.adjoin F (Set.range (flatMatrix Y)) := by simp [hgen]
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨⟨i, j⟩, rfl⟩ := hx
    have hW : W.map Differential.deriv = A.map (algebraMap F K) * W := by
      have hc : ((C₀.map (algebraMap F K)).map Differential.deriv : Matrix ι ι K) = 0 := by
        apply Matrix.ext
        intro i j
        exact hcd i j
      rw [show W = Y * C₀.map (algebraMap F K) from rfl, matrix_deriv_mul, hY, hc]
      simp only [Matrix.mul_zero, add_zero, Matrix.mul_assoc, W]
    have he : (Y.map Differential.deriv).map σ = W.map Differential.deriv := by
      rw [hY, hW, Matrix.map_mul, hσ]
      congr 1
      ext i j
      exact σ.commutes (A i j)
    change σ (Differential.deriv (Y i j)) = Differential.deriv (s (Y i j))
    rw [hsw]
    exact congr_fun (congr_fun he i) j
  | algebraMap x =>
    obtain ⟨b, hb⟩ := hd x
    simp only [hb, AlgEquiv.commutes]
  | add a b _ _ ha hb => simp [ha, hb]
  | inv a _ ha => simp [Derivation.leibniz_inv, ha]
  | mul a b _ _ ha hb => simp [Derivation.leibniz, ha, hb]

end

end OMA.S_mo_268876

namespace OMA.S_mo_268876

open scoped Differential TensorProduct
open Algebra.TensorProduct MvPolynomial Matrix

noncomputable section

private def variableMatrix (ι R : Type*) [CommRing R] :
    Matrix ι ι (MvPolynomial (ι × ι) R) := Matrix.of fun i j => X (i, j)

private def solutionSubstitution {F K ι : Type*} [Field F] [Field K] [Algebra F K]
    [Fintype ι] (Y : Matrix ι ι K) :
    MvPolynomial (ι × ι) F →+* MvPolynomial (ι × ι) K :=
  eval₂Hom (C.comp (algebraMap F K))
    (flatMatrix (Y.map C * variableMatrix ι K))

private theorem eval_solutionSubstitution {F K R ι : Type*} [Field F] [Field K] [Algebra F K]
    [CommRing R] [Fintype ι] (Y : Matrix ι ι K) (f : K →+* R) (Z : Matrix ι ι R)
    (p : MvPolynomial (ι × ι) F) :
    eval₂ f (flatMatrix Z) (solutionSubstitution Y p) =
      eval₂ (f.comp (algebraMap F K)) (flatMatrix (Y.map f * Z)) p := by
  let e := eval₂Hom f (flatMatrix Z)
  have h : e.comp (solutionSubstitution Y) =
      eval₂Hom (f.comp (algebraMap F K)) (flatMatrix (Y.map f * Z)) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [e, solutionSubstitution]
    · rintro ⟨i, j⟩
      simp [e, solutionSubstitution, variableMatrix, flatMatrix, Matrix.mul_apply, map_sum]
  exact DFunLike.congr_fun h p

private theorem eval_det_variables {K R ι : Type*} [CommRing K] [CommRing R] [Fintype ι]
    [DecidableEq ι] (f : K →+* R) (Z : Matrix ι ι R) :
    eval₂ f (flatMatrix Z) (variableMatrix ι K).det = Z.det := by
  rw [show eval₂ f (flatMatrix Z) (variableMatrix ι K).det =
    (eval₂Hom f (flatMatrix Z)) (variableMatrix ι K).det from rfl, RingHom.map_det]
  congr 1
  ext i j
  simp [variableMatrix, flatMatrix]

private theorem pv_fixed_field {k F K ι : Type*} [Field k] [IsAlgClosed k] [Field F]
    [CharZero F] [Field K] [Algebra k F] [Algebra F K] [Algebra k K] [IsScalarTower k F K]
    [Differential K] [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι F} {Y : Matrix ι ι K}
    (hd : ∀ a : F, ∃ b : F, (algebraMap F K a)′ = algebraMap F K b)
    (hc : ∀ x : K, x′ = 0 ↔ ∃ c : k, algebraMap k K c = x)
    (hdet : Y.det ≠ 0)
    (hY : Y.map Differential.deriv = A.map (algebraMap F K) * Y)
    (hgen : IntermediateField.adjoin F (Set.range (flatMatrix Y)) = ⊤)
    (x : K) (hfix : ∀ σ : K ≃ₐ[F] K, (∀ y : K, σ y′ = (σ y)′) → σ x = x) :
    x ∈ Set.range (algebraMap F K) := by
  classical
  let T := K ⊗[F] K
  let il : K →ₐ[F] T := leftInj
  let ir : K →ₐ[F] T := rightInj
  letI : Differential T := ⟨tensorDerivation hd⟩
  have dl (a : K) : (il a)′ = il a′ := by
    change tensorDerivation hd (a ⊗ₜ[F] 1) = a′ ⊗ₜ[F] 1
    rw [tensorDerivation_tmul]
    simp
  have dr (a : K) : (ir a)′ = ir a′ := by
    change tensorDerivation hd (1 ⊗ₜ[F] a) = 1 ⊗ₜ[F] a′
    rw [tensorDerivation_tmul]
    simp
  let L := Y.map il
  let R := Y.map ir
  let Li := Y⁻¹.map il
  let Z := Li * R
  let B := A.map (algebraMap F T)
  have hdL : L.map Differential.deriv = B * L := by
    calc
      _ = (Y.map Differential.deriv).map il := by ext i j; exact dl _
      _ = _ := by rw [hY, Matrix.map_mul]; congr 1
  have hdR : R.map Differential.deriv = B * R := by
    calc
      _ = (Y.map Differential.deriv).map ir := by ext i j; exact dr _
      _ = _ := by rw [hY, Matrix.map_mul]; congr 1; ext i j; exact ir.commutes _
  have huY : IsUnit Y.det := isUnit_iff_ne_zero.mpr hdet
  have hLi : Li * L = 1 := by
    rw [show Li * L = (Y⁻¹ * Y).map il from (Matrix.map_mul (f := il)).symm,
      Matrix.nonsing_inv_mul _ huY, Matrix.map_one il (map_zero il) (map_one il)]
  have hLR : L * Z = R := by
    change L * (Li * R) = R
    rw [← Matrix.mul_assoc, show L * Li = (Y * Y⁻¹).map il from (Matrix.map_mul (f := il)).symm,
      Matrix.mul_nonsing_inv _ huY, Matrix.map_one il (map_zero il) (map_one il), Matrix.one_mul]
  have hZD : Z.map Differential.deriv = 0 := by
    have hh := congrArg (fun M : Matrix ι ι T => M.map Differential.deriv) hLR
    rw [matrix_deriv_mul, hdL, hdR, Matrix.mul_assoc, hLR, add_eq_left] at hh
    simpa [← Matrix.mul_assoc, hLi] using congrArg (Li * ·) hh
  have hZu : IsUnit Z.det := by
    change IsUnit (Li * R).det
    rw [Matrix.det_mul,
      ← show il (Y⁻¹).det = Li.det from il.map_det _,
      ← show ir Y.det = R.det from ir.map_det _]
    exact ((Y.isUnit_nonsing_inv_det huY).map il.toMonoidHom).mul (huY.map ir.toMonoidHom)
  let e := eval₂Hom il.toRingHom (flatMatrix Z)
  let I := RingHom.ker e
  have hI (P : MvPolynomial (ι × ι) K) (hP : P ∈ I) : coeffDeriv P ∈ I := by
    change e P = 0 at hP
    change eval₂ il.toRingHom (flatMatrix Z) (coeffDeriv P) = 0
    rw [← eval₂_deriv_of_constants il.toRingHom dl (flatMatrix Z)
      (fun ⟨i, j⟩ => congr_fun (congr_fun hZD i) j) P]
    change (e P)′ = 0
    simp [hP]
  let c := MvPolynomial.map (σ := ι × ι) (algebraMap k K)
  let I₀ := I.comap c
  let V := MvPolynomial.zeroLocus k I₀
  let atV (v : ι × ι → k) := eval₂Hom (RingHom.id K) (fun i => algebraMap k K (v i))
  have hAtC (v : ι × ι → k) (P : MvPolynomial (ι × ι) k) :
      atV v (c P) = algebraMap k K (aeval v P) := by
    have h : (atV v).comp c = (algebraMap k K).comp (aeval v).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp [atV, c]
      · intro i
        simp [atV, c]
    exact DFunLike.congr_fun h P
  have hV (v : ι × ι → k) (hv : v ∈ V) : I ≤ RingHom.ker (atV v) := by
    apply (stable_ideal_constants (fun a ha => (hc a).mp ha) I hI).trans
    apply Ideal.span_le.mpr
    rintro P ⟨Q, hQ, rfl⟩
    change atV v (c Q) = 0
    rw [hAtC, show aeval v Q = 0 from hv Q hQ, map_zero]
  let J := MvPolynomial.vanishingIdeal K ((fun v i => algebraMap k K (v i)) '' V)
  have hJ (P : MvPolynomial (ι × ι) K) (hP : P ∈ J) : coeffDeriv P ∈ J := by
    rintro _ ⟨v, hv, rfl⟩
    have hpv : atV v P = 0 := hP _ ⟨v, hv, rfl⟩
    change eval₂ (RingHom.id K) (fun i => algebraMap k K (v i)) (coeffDeriv P) = 0
    rw [← eval₂_deriv_of_constants (RingHom.id K) (fun _ => rfl)
      (fun i => algebraMap k K (v i)) (fun i => (hc _).mpr ⟨v i, rfl⟩)]
    change (atV v P)′ = 0
    rw [hpv, map_zero]
  have hJI : J ≤ I.radical := by
    apply (stable_ideal_constants (fun a ha => (hc a).mp ha) J hJ).trans
    apply Ideal.span_le.mpr
    rintro P ⟨Q, hQ, rfl⟩
    have hh : Q ∈ MvPolynomial.vanishingIdeal k V := by
      intro v hv
      have h : atV v (c Q) = 0 := hQ _ ⟨v, hv, rfl⟩
      rw [hAtC] at h
      exact (algebraMap k K).injective (h.trans (map_zero _).symm)
    rw [show MvPolynomial.vanishingIdeal k V = I₀.radical from
      MvPolynomial.vanishingIdeal_zeroLocus_eq_radical _] at hh
    obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hh
    exact Ideal.mem_radical_iff.mpr ⟨n, by
      change c (Q ^ n) ∈ I at hn
      simpa only [map_pow] using hn⟩
  let E : MvPolynomial (ι × ι) F →ₐ[F] K := aeval (flatMatrix Y)
  have hE (P : MvPolynomial (ι × ι) F) :
      e (solutionSubstitution Y P) = ir (E P) := by
    rw [show e (solutionSubstitution Y P) = eval₂ il.toRingHom (flatMatrix Z)
        (solutionSubstitution Y P) from rfl, eval_solutionSubstitution]
    rw [show Y.map il.toRingHom * Z = R from hLR]
    have heq : il.toRingHom.comp (algebraMap F K) =
        ir.toRingHom.comp (algebraMap F K) := by
      ext a; exact (il.commutes a).trans (ir.commutes a).symm
    rw [heq]
    exact (eval₂_comp_left ir.toRingHom (algebraMap F K) (flatMatrix Y) P).symm
  have hx : x ∈ IntermediateField.adjoin F (Set.range (flatMatrix Y)) := by simp [hgen]
  obtain ⟨a, ha, b, hb, hxab⟩ := IntermediateField.mem_adjoin_iff_div.mp hx
  rw [← aeval_range] at ha hb
  obtain ⟨P, rfl⟩ := ha
  obtain ⟨Q, rfl⟩ := hb
  by_cases hnz : E Q = 0
  · exact ⟨0, by simpa [E, hnz] using hxab.symm⟩
  have hxq : E P = x * E Q := ((div_eq_iff hnz).mp hxab.symm)
  let sep := solutionSubstitution Y P - C x * solutionSubstitution Y Q
  let d : MvPolynomial (ι × ι) K := (variableMatrix ι K).det
  have hsep : d * sep ∈ J := by
    rintro _ ⟨v, hv, rfl⟩
    let Cv : Matrix ι ι F := Matrix.of fun i j => algebraMap k F (v (i, j))
    let W := Y * Cv.map (algebraMap F K)
    have hcv : ∀ ij, algebraMap k K (v ij) =
        Cv.map (algebraMap F K) ij.1 ij.2 := by
      rintro ⟨i, j⟩
      exact IsScalarTower.algebraMap_apply k F K _
    have hde : atV v d = (Cv.map (algebraMap F K)).det := by
      exact (congrArg (fun w => eval₂ (RingHom.id K) w d) (funext hcv)).trans
        (eval_det_variables _ _)
    have hev (U : MvPolynomial (ι × ι) F) :
        atV v (solutionSubstitution Y U) = aeval (flatMatrix W) U := by
      change eval₂ (RingHom.id K) _ _ = _
      rw [show (fun i => algebraMap k K (v i)) = flatMatrix (Cv.map (algebraMap F K)) from
        funext hcv, eval_solutionSubstitution]
      simp [W, aeval_def]
    change atV v (d * sep) = 0
    rw [map_mul]
    by_cases hzd : atV v d = 0
    · simp [hzd]
    have hz' : Cv.det ≠ 0 := by
      intro he
      have hmap : algebraMap F K Cv.det = (Cv.map (algebraMap F K)).det :=
        (algebraMap F K).map_det Cv
      exact hzd (hde.trans (hmap.symm.trans (he ▸ map_zero _)))
    obtain ⟨σ, hσ, hW⟩ := specialize_solution_matrix hd hY hgen Cv
      (isUnit_iff_ne_zero.mpr hz') (fun i j => (hc _).mpr ⟨v (i,j), hcv (i, j)⟩)
      (fun U hU => by
        rw [← hev]
        apply hV v hv
        change e (solutionSubstitution Y U) = 0
        rw [hE]
        rw [show E U = 0 from hU, map_zero])
    have hw (U : MvPolynomial (ι × ι) F) : aeval (flatMatrix W) U = σ (E U) := by
      have heqw : (aeval (flatMatrix W) : MvPolynomial (ι × ι) F →ₐ[F] K) =
          σ.toAlgHom.comp E := by
        ext ij
        change aeval (flatMatrix W) (X ij) = σ (E (X ij))
        rw [show E (X ij) = flatMatrix Y ij from aeval_X _ _, aeval_X]
        exact (congr_fun (congr_fun hW ij.1) ij.2).symm
      exact DFunLike.congr_fun heqw U
    have hzero : atV v sep = 0 := by
      change atV v (solutionSubstitution Y P - C x * solutionSubstitution Y Q) = 0
      rw [map_sub, map_mul, hev, hev, hw, hw, hxq, map_mul, hfix σ hσ]
      rw [show atV v (C x) = x from eval₂Hom_C _ _ _, sub_self]
    rw [hzero, mul_zero]
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp (hJI hsep)
  change e ((d * sep)^n) = 0 at hn
  have hed : e d = Z.det := eval_det_variables _ _
  have hs : e sep = ir (E Q) * (ir x - il x) := by
    change e (solutionSubstitution Y P - C x * solutionSubstitution Y Q) = _
    rw [map_sub, map_mul, hE, hE, hxq, map_mul]
    rw [show e (C x) = il x from eval₂Hom_C _ _ _]
    ring
  rw [map_pow, map_mul, hed, hs, ← mul_assoc, mul_pow] at hn
  have hu : IsUnit (Z.det * ir (E Q)) := hZu.mul ((isUnit_iff_ne_zero.mpr hnz).map ir.toMonoidHom)
  obtain ⟨u, hu⟩ := hu.pow n
  rw [← hu] at hn
  have hn' : (ir x - il x)^n = 0 := by
    simpa [← mul_assoc] using congrArg (fun a : T => (↑u⁻¹ : T) * a) hn
  exact tensor_difference_not_nilpotent x ⟨n, hn'⟩

end

end OMA.S_mo_268876
namespace OMA.S_mo_268876

open scoped Differential
open Matrix

noncomputable section

private theorem base_fixed_field {K : Type*} [Field K] [Algebra Base K] [Differential K]
    {A : Matrix (Fin 3) (Fin 3) Base} {Y : Matrix (Fin 3) (Fin 3) K}
    (h : IsPicardVessiot A Y) (x : K)
    (hx : ∀ σ : K ≃ₐ[Base] K, (∀ y : K, σ y′ = (σ y)′) → σ x = x) :
    ∃ b : Base, algebraMap Base K b = x := by
  letI : Algebra ℂ K := ((algebraMap Base K).comp (algebraMap ℂ Base)).toAlgebra
  letI : IsScalarTower ℂ Base K := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨hd, hc, hy, he, hg⟩ := h
  exact pv_fixed_field (k := ℂ) (fun a => ⟨rationalDeriv a, hd a⟩)
    (by simpa only [IsScalarTower.algebraMap_apply ℂ Base K, RatFunc.algebraMap_eq_C] using hc)
    hy he hg x hx

private def restrictDifferential {F K : Type*} [Field F] [Field K] [Algebra F K]
    [Differential K] (D : F → F)
    (hd : ∀ a : F, (algebraMap F K a)′ = algebraMap F K (D a)) :
    Differential F := by
  let f := algebraMap F K
  let d : F →+ F :=
    { toFun := D
      map_zero' := f.injective (by rw [← hd, map_zero, map_zero])
      map_add' := fun a b => f.injective (by rw [← hd, map_add, map_add, map_add, hd, hd]) }
  exact ⟨Derivation.mk' d.toIntLinearMap (fun a b => f.injective (by
    change f (D (a * b)) = f (a * D b + b * D a)
    rw [← hd, map_mul, Derivation.leibniz, map_add, map_mul, map_mul, hd, hd, smul_eq_mul,
      smul_eq_mul]))⟩

private theorem rationalDeriv_X : rationalDeriv (RatFunc.X : Base) = 1 := by
  simp [rationalDeriv, RatFunc.num_X, RatFunc.denom_X]

private theorem descended_form {K : Type*} [Field K] [Algebra Base K] [Differential K]
    {A : Matrix (Fin 3) (Fin 3) Base} {Y : Matrix (Fin 3) (Fin 3) K}
    (h : IsPicardVessiot A Y) (hg : GaloisInScalarSpecialOrthogonal Y) :
    ∃ (H : Matrix (Fin 3) (Fin 3) Base) (l : Base),
      H.transpose = H ∧ H.det ≠ 0 ∧
      H.map rationalDeriv = A * H + H * A.transpose - l • H := by
  classical
  let f := algebraMap Base K
  let S := Y * Y.transpose
  have hSdet : S.det ≠ 0 := by
    change (Y * Y.transpose).det ≠ 0
    rw [Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero h.2.2.1 h.2.2.1
  have hSs : S.transpose = S := by simp [S]
  have hSd : S.map Differential.deriv = A.map f * S + S * (A.map f).transpose := by
    change (Y * Y.transpose).map Differential.deriv = _
    have ht : Y.transpose.map Differential.deriv = (Y.map Differential.deriv).transpose := rfl
    rw [matrix_deriv_mul, ht, h.2.2.2.1, Matrix.transpose_mul]
    simp [S, f, Matrix.mul_assoc]
  have hscale (σ : K ≃ₐ[Base] K) (hσ : ∀ y : K, σ y′ = (σ y)′) :
      ∃ c : K, c ≠ 0 ∧ S.map σ = c • S := by
    obtain ⟨c, R, hR, _, hY⟩ := hg σ hσ
    let g := f.comp (RatFunc.C : ℂ →+* Base)
    have hRR : R * R.transpose = 1 := (mul_eq_one_comm.mp hR)
    have hc : g (c : ℂ) ≠ 0 := (map_ne_zero g).mpr (Units.ne_zero c)
    refine ⟨g (c : ℂ) * g (c : ℂ), mul_ne_zero hc hc, ?_⟩
    have hmap : (((c : ℂ) • R).map g) = g (c : ℂ) • R.map g := by
      ext i j
      exact map_mul g _ _
    have hQ : R.map g * (R.map g).transpose = 1 := by
      change R.map g * R.transpose.map g = 1
      rw [← Matrix.map_mul, hRR, Matrix.map_one g (map_zero g) (map_one g)]
    change (Y * Y.transpose).map σ = _
    rw [Matrix.map_mul, show Y.transpose.map σ = (Y.map σ).transpose from rfl]
    rw [show Y.map σ = Y * ((c : ℂ) • R).map g from hY, hmap, Matrix.transpose_mul,
      Matrix.transpose_smul]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, smul_eq_mul]
    rw [Matrix.mul_assoc Y, ← Matrix.mul_assoc (R.map g), hQ, Matrix.one_mul]
  obtain ⟨i₀, j₀, hs⟩ : ∃ i j, S i j ≠ 0 := by
    by_contra hn
    push Not at hn
    exact hSdet (by rw [show S = 0 from Matrix.ext hn, Matrix.det_zero])
  let s := S i₀ j₀
  have hfixed (i j : Fin 3) : ∃ b : Base, f b = S i j / s := by
    apply base_fixed_field h
    intro σ hσ
    obtain ⟨c, hc, hform⟩ := hscale σ hσ
    have he (i j) : σ (S i j) = c * S i j := congr_fun (congr_fun hform i) j
    rw [map_div₀, he, show σ s = c * s from he i₀ j₀, mul_div_mul_left _ _ hc]
  choose H hH using hfixed
  let Hm : Matrix (Fin 3) (Fin 3) Base := Matrix.of H
  let B : Matrix (Fin 3) (Fin 3) Base := A * Hm + Hm * A.transpose
  have hsH : S = s • Hm.map f := by
    apply Matrix.ext
    intro i j
    change S i j = s * f (H i j)
    rw [hH]
    field_simp [show s ≠ 0 from hs]
  have hsymm : Hm.transpose = Hm := by
    apply Matrix.ext
    intro i j
    apply f.injective
    change f (H j i) = f (H i j)
    rw [hH, hH, show S j i = S i j from congr_fun (congr_fun hSs i) j]
  have hdet : Hm.det ≠ 0 := by
    intro hzero
    have he : f Hm.det = (Hm.map f).det := f.map_det _
    apply hSdet
    rw [hsH, Matrix.det_smul, ← he, hzero, map_zero, mul_zero]
  have hBH : S.map Differential.deriv = s • B.map f := by
    rw [hSd, hsH, mul_smul_comm, smul_mul_assoc, ← smul_add]
    congr 1
    apply Matrix.ext
    intro i j
    simp [B, Matrix.mul_apply, map_sum, f]
  have hdentry (i j : Fin 3) :
      s′ * f (H i j) + s * f (rationalDeriv (H i j)) = s * f (B i j) := by
    have he := congr_fun (congr_fun hBH i) j
    change (S i j)′ = s * f (B i j) at he
    rw [show S i j = s * f (H i j) from congr_fun (congr_fun hsH i) j,
      Derivation.leibniz, h.1, smul_eq_mul, smul_eq_mul] at he
    linear_combination he
  have hsp : s′ = s * f (B i₀ j₀) := by
    have he := congr_fun (congr_fun hBH i₀) j₀
    exact he
  refine ⟨Hm, B i₀ j₀, hsymm, hdet, ?_⟩
  apply Matrix.ext
  intro i j
  apply f.injective
  change f (rationalDeriv (H i j)) = f (B i j - B i₀ j₀ * H i j)
  rw [map_sub, map_mul]
  apply mul_left_cancel₀ (show s ≠ 0 from hs)
  have he := hdentry i j
  rw [hsp] at he
  linear_combination he

end

end OMA.S_mo_268876
namespace OMA.S_mo_268876

open MvPolynomial

noncomputable section

private theorem origin_height {k ι : Type*} [Field k] [Fintype ι] :
    (Fintype.card ι : ℕ∞) ≤ (RingHom.ker (eval (0 : ι → k))).height := by
  classical
  let rank := Fintype.equivFin ι
  let e (n : ℕ) : MvPolynomial ι k →+* MvPolynomial ι k :=
    eval₂Hom C (fun i => if (rank i).val < n then 0 else X i)
  let p (n : ℕ) := RingHom.ker (e n)
  have hp (n : ℕ) : (p n).IsPrime := RingHom.ker_isPrime (e n)
  have step (n : ℕ) : p n ≤ p (n + 1) := by
    have hX (j : ℕ) (i : ι) : e j (X i) = if (rank i).val < j then 0 else X i :=
      eval₂_X _ _ _
    have he : (e (n + 1)).comp (e n) = e (n + 1) := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp [e]
      · intro i
        change e (n + 1) (e n (X i)) = e (n + 1) (X i)
        rw [hX n]
        by_cases hi : (rank i).val < n
        · have hi' : (rank i).val < n + 1 := by omega
          rw [if_pos hi, map_zero, hX (n + 1), if_pos hi']
        · rw [if_neg hi]
    intro f hf
    change e n f = 0 at hf
    change e (n + 1) f = 0
    rw [← DFunLike.congr_fun he f]
    simp [hf]
  have strict (n : ℕ) (hn : n < Fintype.card ι) : p n < p (n + 1) := by
    refine lt_of_le_not_ge (step n) fun h => ?_
    let i := rank.symm ⟨n, hn⟩
    have hi : (rank i).val = n := by simp [i]
    have hz : X i ∈ p (n + 1) := by
      change e (n + 1) (X i) = 0
      simp [e, hi]
    have hf := h hz
    change e n (X i) = 0 at hf
    simpa [e, hi] using hf
  have lower (n : ℕ) (hn : n ≤ Fintype.card ι) : (n : ℕ∞) ≤ (p n).height := by
    induction n with
    | zero => simp
    | succ n ih =>
      letI := hp n
      letI := hp (n + 1)
      rw [Nat.cast_succ]
      exact (add_le_add_left (ih (by omega)) 1).trans
        (Ideal.height_add_one_le_of_lt_of_isPrime (strict n (by omega)))
  have htop : e (Fintype.card ι) = C.comp (eval (0 : ι → k)) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [e]
    · intro i
      simp [e, (rank i).isLt]
  have ht : p (Fintype.card ι) = RingHom.ker (eval (0 : ι → k)) := by
    ext f
    change e (Fintype.card ι) f = 0 ↔ eval (0 : ι → k) f = 0
    rw [htop, RingHom.comp_apply]
    constructor
    · intro h
      apply C_injective (σ := ι)
      simpa using h
    · intro h
      rw [h, map_zero]
  exact ht ▸ lower _ le_rfl

private theorem polynomial_common_zero {k ι κ : Type*} [Field k] [IsAlgClosed k]
    [Fintype ι] [Fintype κ] (hcard : Fintype.card κ < Fintype.card ι)
    (P : κ → MvPolynomial ι k) (hP : ∀ i, eval 0 (P i) = 0) :
    ∃ v : ι → k, v ≠ 0 ∧ ∀ i, eval v (P i) = 0 := by
  classical
  let s := Finset.univ.image P
  let I := Ideal.span (↑s : Set (MvPolynomial ι k))
  let m := RingHom.ker (eval (0 : ι → k))
  have hm : m.IsPrime := RingHom.ker_isPrime _
  have hz (v : ι → k) : v ∈ zeroLocus k I ↔ ∀ i, eval v (P i) = 0 := by
    change (I ≤ RingHom.ker (eval v)) ↔ _
    rw [show I = Ideal.span (↑s : Set (MvPolynomial ι k)) from rfl, Ideal.span_le]
    simp [s, Set.subset_def, RingHom.mem_ker]
  by_contra h
  have hv : zeroLocus k I = {0} := by
    ext v
    rw [hz, Set.mem_singleton_iff]
    exact ⟨fun hv => by_contra fun hn => h ⟨v, hn, hv⟩, fun he => he.symm ▸ hP⟩
  have hir : I.radical = m := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := k) I, hv]
    ext f
    simp [m, vanishingIdeal, RingHom.mem_ker]
  have hmin : m ∈ I.minimalPrimes := by
    refine ⟨⟨hm, hir ▸ Ideal.le_radical⟩, ?_⟩
    rintro q ⟨hq, hIq⟩ hqm
    exact hir ▸ hq.radical_le_iff.mpr hIq
  have hb := (Ideal.height_le_card_of_mem_minimalPrimes_span_finset hmin).trans
    (show (s.card : ℕ∞) ≤ Fintype.card κ by exact_mod_cast Finset.card_image_le)
  exact (not_le_of_gt hcard) (by exact_mod_cast (origin_height (k := k) (ι := ι)).trans hb)

end

end OMA.S_mo_268876
namespace OMA.S_mo_268876

noncomputable section

private theorem ternary_polynomial_zero (a : Fin 3 → Fin 3 → Polynomial ℂ) :
    ∃ x : Fin 3 → Polynomial ℂ, x ≠ 0 ∧ ∑ i, ∑ j, x i * a i j * x j = 0 := by
  classical
  let D := Finset.univ.sup (fun i : Fin 3 => Finset.univ.sup fun j : Fin 3 => (a i j).natDegree)
  have hD i j : (a i j).natDegree ≤ D :=
    (Finset.le_sup (f := fun j => (a i j).natDegree) (Finset.mem_univ j)).trans
      (Finset.le_sup (f := fun i => Finset.univ.sup fun j => (a i j).natDegree)
        (Finset.mem_univ i))
  let ι := Fin 3 × Fin (D + 1)
  let R := MvPolynomial ι ℂ
  let c : ℂ →+* R := MvPolynomial.C
  let u (i : Fin 3) : Polynomial R :=
    ∑ n : Fin (D + 1), Polynomial.monomial n.val (MvPolynomial.X (i, n))
  let P := ∑ i, ∑ j, u i * (a i j).map c * u j
  have hu i : (u i).natDegree ≤ D := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro n _
    exact (Polynomial.natDegree_monomial_le _).trans (Nat.le_of_lt_succ n.isLt)
  have hp : P.natDegree ≤ 3 * D := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i _
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j _
    have h₁ := Polynomial.natDegree_mul_le (p := u i * (a i j).map c) (q := u j)
    have h₂ := Polynomial.natDegree_mul_le (p := u i) (q := (a i j).map c)
    have h₃ := Polynomial.natDegree_map_le (p := a i j) (f := c)
    have h₄ := hD i j
    have h₅ := hu i
    have h₆ := hu j
    omega
  let Q (n : Fin (3 * D + 1)) := P.coeff n.val
  let em (v : ι → ℂ) := Polynomial.mapRingHom (MvPolynomial.eval v)
  have hum (v : ι → ℂ) (i : Fin 3) :
      em v (u i) = ∑ n : Fin (D + 1), Polynomial.monomial n.val (v (i, n)) := by
    simp [em, u, Polynomial.map_monomial]
  have hmc (v : ι → ℂ) (p : Polynomial ℂ) : em v (p.map c) = p := by
    change (p.map c).map (MvPolynomial.eval v) = p
    rw [Polynomial.map_map, show (MvPolynomial.eval v).comp c = RingHom.id ℂ by
      ext z; exact MvPolynomial.eval_C (f := v) z, Polynomial.map_id]
  have hp0 : em 0 P = 0 := by
    simp only [P, map_sum, map_mul, hum, Pi.zero_apply, Polynomial.monomial_zero_right,
      Finset.sum_const_zero, zero_mul, mul_zero]
  obtain ⟨v, hv, hQ⟩ := polynomial_common_zero (k := ℂ) (ι := ι)
    (by simp [ι]; omega) Q (fun n => by
      have h := congr_arg (fun p : Polynomial ℂ => p.coeff n.val) hp0
      simpa only [em, Polynomial.coe_mapRingHom, Polynomial.coeff_map, Polynomial.coeff_zero] using h)
  have hpv : em v P = 0 := by
    apply Polynomial.ext
    intro n
    rw [Polynomial.coeff_zero]
    simp only [em, Polynomial.coe_mapRingHom, Polynomial.coeff_map]
    by_cases hn : n < 3 * D + 1
    · exact hQ ⟨n, hn⟩
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n), map_zero]
  let x (i : Fin 3) := em v (u i)
  refine ⟨x, ?_, ?_⟩
  · intro hx
    apply hv
    funext ij
    obtain ⟨i, n⟩ := ij
    have hcoeff := congr_arg (fun p : Polynomial ℂ => p.coeff n.val) (congr_fun hx i)
    change (em v (u i)).coeff n.val = (0 : Polynomial ℂ).coeff n.val at hcoeff
    rw [hum, Polynomial.coeff_zero, Polynomial.finsetSum_coeff, Finset.sum_eq_single n] at hcoeff
    · simpa using hcoeff
    · intro m _ hmn
      simp [Polynomial.coeff_monomial, show (m : ℕ) ≠ n from fun he => hmn (Fin.ext he),
        show (n : ℕ) ≠ m from fun he => hmn (Fin.ext he.symm)]
    · simp
  · simpa only [P, map_sum, map_mul, hmc, x] using hpv

private theorem ternary_rational_zero (H : Matrix (Fin 3) (Fin 3) Base) :
    ∃ x : Fin 3 → Base, x ≠ 0 ∧ ∑ i, ∑ j, x i * H i j * x j = 0 := by
  classical
  let f := algebraMap (Polynomial ℂ) Base
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite
    (S := Base) (nonZeroDivisors (Polynomial ℂ)) (fun ij : Fin 3 × Fin 3 => H ij.1 ij.2)
  choose a ha using hd
  have he i j : f (a (i, j)) = f d * H i j := by simpa only [Algebra.smul_def] using ha (i, j)
  have hd0 : f d ≠ 0 := by
    intro hz
    exact nonZeroDivisors.ne_zero d.property
      ((IsFractionRing.injective (Polynomial ℂ) Base) (hz.trans (map_zero f).symm))
  obtain ⟨x, hx, hz⟩ := ternary_polynomial_zero (fun i j => a (i, j))
  refine ⟨fun i => f (x i), ?_, ?_⟩
  · intro h
    exact hx (funext fun i => (IsFractionRing.injective (Polynomial ℂ) Base) ((congr_fun h i).trans (map_zero f).symm))
  · have h := congr_arg f hz
    simp only [map_sum, map_mul, map_zero, he] at h
    have h' : f d * (∑ i, ∑ j, f (x i) * H i j * f (x j)) = 0 := by
      simp only [Finset.mul_sum]
      convert h using 1
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    exact (mul_eq_zero.mp h').resolve_left hd0

end

end OMA.S_mo_268876
namespace OMA.S_mo_268876

open Matrix
open scoped Matrix

noncomputable section

private def splitForm {F : Type*} [Ring F] : Matrix (Fin 3) (Fin 3) F :=
  !![0, 0, -2; 0, 1, 0; -2, 0, 0]

private theorem split_form_of_isotropic {F : Type*} [Field F] [CharZero F]
    (H : Matrix (Fin 3) (Fin 3) F) (hS : H.transpose = H) (hD : H.det ≠ 0)
    (u : Fin 3 → F) (hu : u ≠ 0) (huu : ∑ i, ∑ j, u i * H i j * u j = 0) :
    ∃ (R : Matrix (Fin 3) (Fin 3) F) (d : F), R.det ≠ 0 ∧ d ≠ 0 ∧
      R * H * R.transpose = d • splitForm := by
  let B (x y : Fin 3 → F) := (H *ᵥ x) ⬝ᵥ y
  have hsym x y : B x y = B y x := by
    change (H *ᵥ x) ⬝ᵥ y = (H *ᵥ y) ⬝ᵥ x
    rw [dotProduct_comm (H *ᵥ x), dotProduct_mulVec,
      ← show y ᵥ* H = H *ᵥ y by rw [← vecMul_transpose, hS]]
  have hBuu : B u u = 0 := by
    change (H *ᵥ u) ⬝ᵥ u = 0
    rw [dotProduct_comm]
    simpa only [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc] using huu
  obtain ⟨i, hi⟩ : ∃ i, (H *ᵥ u) i ≠ 0 := by
    by_contra h
    push Not at h
    exact hu (Matrix.eq_zero_of_mulVec_eq_zero hD (funext h))
  let z : Fin 3 → F := Pi.single i (((H *ᵥ u) i)⁻¹)
  have huz : B u z = 1 := by
    change (H *ᵥ u) ⬝ᵥ Pi.single i _ = 1
    rw [dotProduct_single, mul_inv_cancel₀ hi]
  let v := z - (B z z / 2) • u
  have huv : B u v = 1 := by
    change (H *ᵥ u) ⬝ᵥ (z - (B z z / 2) • u) = 1
    rw [dotProduct_sub, dotProduct_smul, show (H *ᵥ u) ⬝ᵥ z = 1 from huz,
      show (H *ᵥ u) ⬝ᵥ u = 0 from hBuu, smul_zero, sub_zero]
  have hvu := (hsym v u).trans huv
  have hvv : B v v = 0 := by
    have hl (x : Fin 3 → F) : B x v = B x z - (B z z / 2) * B x u := by
      change (H *ᵥ x) ⬝ᵥ (z - _) = _
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
    rw [hl, hsym v z, hl, hsym z u, huz, hvu]
    ring
  let e := (H *ᵥ u) ⨯₃ (H *ᵥ v)
  have hue : B u e = 0 := dot_self_cross _ _
  have hve : B v e = 0 := dot_cross_self _ _
  have heu := (hsym e u).trans hue
  have hev := (hsym e v).trans hve
  let M : Matrix (Fin 3) (Fin 3) F := ![u, e, v]
  have hm : M.det = 1 := by
    change Matrix.det ![u, e, v] = 1
    rw [← triple_product_eq_det, triple_product_permutation]
    change (H *ᵥ u) ⨯₃ (H *ᵥ v) ⬝ᵥ (v ⨯₃ u) = 1
    rw [cross_dot_cross]
    change B u v * B v u - B u u * B v v = 1
    simp [huv, hvu, hBuu, hvv]
  let d := B e e
  have hM (i j : Fin 3) : (M * H * M.transpose) i j = B (M i) (M j) := by
    change ((M i : Fin 3 → F) ᵥ* H) ⬝ᵥ (M j) = (H *ᵥ (M i)) ⬝ᵥ (M j)
    have he (x : Fin 3 → F) : x ᵥ* H = H *ᵥ x := by rw [← vecMul_transpose, hS]
    exact congrArg (fun row => row ⬝ᵥ (M j)) (he (M i))
  have hgram : M * H * M.transpose = !![0, 0, 1; 0, d, 0; 1, 0, 0] := by
    ext i j
    rw [hM]
    fin_cases i <;> fin_cases j <;> simp [M, hBuu, hue, huv, heu, d, hev, hvu, hve, hvv]
  have hdn : d ≠ 0 := by
    intro hz
    have hh := congr_arg Matrix.det hgram
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hm, one_mul, mul_one] at hh
    apply hD
    rw [hh, hz]
    simp [Matrix.det_fin_three]
  let E : Matrix (Fin 3) (Fin 3) F := !![1, 0, 0; 0, 1, 0; 0, 0, -2 * d]
  refine ⟨E * M, d, ?_, hdn, ?_⟩
  · rw [Matrix.det_mul, hm, mul_one]
    simp [E, Matrix.det_fin_three, hdn]
  · calc
      (E * M) * H * (E * M).transpose = E * (M * H * M.transpose) * E.transpose := by
        rw [Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [hgram]
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [E, splitForm, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

end

end OMA.S_mo_268876
namespace OMA.S_mo_268876

open scoped Differential Matrix
open Matrix

noncomputable section

private def squareConnection {F : Type*} [Ring F] (B : Matrix (Fin 2) (Fin 2) F) :
    Matrix (Fin 3) (Fin 3) F :=
  !![2 * B 0 0, 2 * B 0 1, 0;
     B 1 0, B 0 0 + B 1 1, B 0 1;
     0, 2 * B 1 0, 2 * B 1 1]

private def squareChange {F : Type*} [Ring F] (R : Matrix (Fin 2) (Fin 2) F) :
    Matrix (Fin 3) (Fin 3) F :=
  !![R 0 0 ^ 2, 2 * R 0 0 * R 0 1, R 0 1 ^ 2;
     R 0 0 * R 1 0, R 0 0 * R 1 1 + R 0 1 * R 1 0, R 0 1 * R 1 1;
     R 1 0 ^ 2, 2 * R 1 0 * R 1 1, R 1 1 ^ 2]

private theorem squareChange_det {F : Type*} [CommRing F] (R : Matrix (Fin 2) (Fin 2) F) :
    (squareChange R).det = R.det ^ 3 := by
  simp [squareChange, Matrix.det_fin_two, Matrix.det_fin_three]
  ring

private theorem squareChange_deriv {F : Type*} [CommRing F] [Differential F]
    {A B R : Matrix (Fin 2) (Fin 2) F} (h : R.map Differential.deriv + R * A = B * R) :
    (squareChange R).map Differential.deriv + squareChange R * squareConnection A =
      squareConnection B * squareChange R := by
  have he (i j : Fin 2) : (R i j)′ = (B * R) i j - (R * A) i j := by
    exact (eq_sub_iff_add_eq.mpr (congr_fun (congr_fun h i) j))
  have h2 : (2 : F)′ = 0 := Differential.deriv.map_natCast 2
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [squareChange, squareConnection, Matrix.mul_apply, Fin.sum_univ_three, h2,
      Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, he, Fin.sum_univ_two] <;> ring

private theorem splitForm_lift {F : Type*} [Field F] [CharZero F]
    {B : Matrix (Fin 3) (Fin 3) F} {t : F}
    (h : B * splitForm + splitForm * B.transpose = t • splitForm) :
    ∃ C : Matrix (Fin 2) (Fin 2) F, B = squareConnection C := by
  have he (i j : Fin 3) := congr_fun (congr_fun h i) j
  have h₀₀ := he 0 0
  have h₀₁ := he 0 1
  have h₀₂ := he 0 2
  have h₁₁ := he 1 1
  have h₁₂ := he 1 2
  have h₂₂ := he 2 2
  simp [splitForm, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
    at h₀₀ h₀₁ h₀₂ h₁₁ h₁₂ h₂₂
  refine ⟨!![B 0 0 / 2, B 1 2; B 1 0, B 2 2 / 2], ?_⟩
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [squareConnection]
  · ring
  · linear_combination h₀₁
  · linear_combination -h₀₀ / 4
  · linear_combination h₁₁ / 2 + h₀₂ / 4
  · linear_combination -h₂₂ / 4
  · linear_combination h₁₂
  · ring

private def secondCompanion {F : Type*} [Ring F] (p q : F) : Matrix (Fin 2) (Fin 2) F :=
  !![0, 1; -q, -p]

private theorem second_order_cyclic {F : Type*} [Field F] [Differential F] {x : F} (hx : x′ = 1)
    (A : Matrix (Fin 2) (Fin 2) F) :
    ∃ (R : Matrix (Fin 2) (Fin 2) F) (p q : F), R.det ≠ 0 ∧
      R.map Differential.deriv + R * A = secondCompanion p q * R := by
  let R (u v : F) : Matrix (Fin 2) (Fin 2) F :=
    !![u, v; u′ + u * A 0 0 + v * A 1 0, v′ + u * A 0 1 + v * A 1 1]
  obtain ⟨u, v, hr⟩ : ∃ u v, (R u v).det ≠ 0 := by
    by_cases hab : A 0 1 = 0
    · by_cases hba : A 1 0 = 0
      · by_cases hdiag : A 1 1 = A 0 0
        · refine ⟨1, x, ?_⟩
          simp [R, Matrix.det_fin_two, hdiag, hab, hba, hx]
        · exact ⟨1, 1, by simpa [R, Matrix.det_fin_two, hab, hba] using sub_ne_zero.mpr hdiag⟩
      · exact ⟨0, 1, by simp [R, Matrix.det_fin_two, hba]⟩
    · exact ⟨1, 0, by simp [R, Matrix.det_fin_two, hab]⟩
  let M := R u v
  let A' := M.map Differential.deriv + M * A
  let B := A' * M⁻¹
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hr
  have hBM : B * M = A' := by
    simp [B, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hunit]
  have hrow (j : Fin 2) : A' 0 j = M 1 j := by
    fin_cases j <;> simp [A', M, R, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, add_assoc]
  have hrow' (j : Fin 2) : B 0 j = (1 : Matrix (Fin 2) (Fin 2) F) 1 j := by
    rw [show B 0 j = (A' 0 ᵥ* M⁻¹) j from rfl]
    rw [show A' 0 = M 1 from funext hrow]
    exact congr_fun (congr_fun (Matrix.mul_nonsing_inv _ hunit) 1) j
  have hB : B = secondCompanion (-B 1 1) (-B 1 0) := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [secondCompanion, hrow']
  exact ⟨M, -B 1 1, -B 1 0, hr, hBM.symm.trans (congrArg (· * M) hB)⟩

private theorem differential_two {F : Type*} [CommRing F] [Differential F] :
    (2 : F)′ = 0 := Differential.deriv.map_natCast 2

private theorem square_to_scalar [Differential Base]
    (hD : ∀ x : Base, x′ = rationalDeriv x) (p q : Base) :
    ∃ R : Matrix (Fin 3) (Fin 3) Base, R.det ≠ 0 ∧
      R.map Differential.deriv + R * squareConnection (secondCompanion p q) =
        symmetricSquare p q * R := by
  let R : Matrix (Fin 3) (Fin 3) Base := !![1, 0, 0; 0, 2, 0; -2 * q, -2 * p, 2]
  have hdet : R.det = 4 := by
    simp [R, Matrix.det_fin_three]
    norm_num
  have h2 : (2 : Base)′ = 0 := differential_two
  refine ⟨R, by rw [hdet]; norm_num, ?_⟩
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [R, squareConnection, secondCompanion, symmetricSquare, companion, Matrix.mul_apply,
      Fin.sum_univ_three, Derivation.leibniz, smul_eq_mul, ← hD, h2] <;> ring

end

end OMA.S_mo_268876
namespace OMA.S_mo_268876

open scoped Differential Matrix
open Matrix

noncomputable section

private theorem matrix_deriv_smul {F ι : Type*} [CommRing F] [Differential F]
    (s : F) (R : Matrix ι ι F) :
    (s • R).map Differential.deriv = s′ • R + s • R.map Differential.deriv := by
  ext i j
  simp [Derivation.leibniz, smul_eq_mul, mul_comm, add_comm]

private theorem conformal_in_split_frame {F : Type*} [Field F] [CharZero F] [Differential F]
    {A H R : Matrix (Fin 3) (Fin 3) F} {l d : F}
    (hH : H.map Differential.deriv = A * H + H * A.transpose - l • H)
    (hR : R.det ≠ 0) (hd : d ≠ 0) (hQ : R * H * R.transpose = d • splitForm) :
    ∃ B : Matrix (Fin 3) (Fin 3) F, ∃ t : F,
      R.map Differential.deriv + R * A = B * R ∧
      B * splitForm + splitForm * B.transpose = t • splitForm := by
  let B := (R.map Differential.deriv + R * A) * R⁻¹
  let Q := R * H * R.transpose
  have hBR : B * R = R.map Differential.deriv + R * A := by
    simp [B, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hR)]
  have hrT : R.transpose * B.transpose =
      (R.map Differential.deriv).transpose + A.transpose * R.transpose := by
    have h := congr_arg Matrix.transpose hBR
    simpa only [Matrix.transpose_mul, Matrix.transpose_add] using h
  have hqd : Q.map Differential.deriv = B * Q + Q * B.transpose - l • Q := by
    calc
      _ = (R.map Differential.deriv * H + R * H.map Differential.deriv) * R.transpose +
          (R * H) * (R.map Differential.deriv).transpose := by
        change (R * H * R.transpose).map Differential.deriv = _
        rw [matrix_deriv_mul, matrix_deriv_mul]
        rfl
      _ = (B * R) * H * R.transpose + (R * H) * (R.transpose * B.transpose) - l • Q := by
        rw [hH, hBR, hrT]
        simp only [Q, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
          smul_mul_assoc, mul_smul_comm, Matrix.mul_assoc]
        abel
      _ = _ := by simp only [Q, Matrix.mul_assoc]
  have hJ : (splitForm : Matrix (Fin 3) (Fin 3) F).map Differential.deriv = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [splitForm, show (2 : F) = 1 + 1 by ring]
  change (R * H * R.transpose).map Differential.deriv = _ at hqd
  rw [hQ, matrix_deriv_smul, hJ, smul_zero, add_zero] at hqd
  change d′ • splitForm = B * Q + Q * B.transpose - l • Q at hqd
  change Q = d • splitForm at hQ
  rw [hQ, mul_smul_comm, smul_mul_assoc, ← smul_add, smul_smul] at hqd
  refine ⟨B, (d′ + l * d) / d, hBR.symm, ?_⟩
  apply Matrix.ext
  intro i j
  have he := congr_fun (congr_fun hqd i) j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at he ⊢
  field_simp [hd]
  linear_combination -he

private theorem chain_forward {F ι : Type*} [CommRing F] [Differential F] [Fintype ι]
    {A B C R S : Matrix ι ι F}
    (hR : R.map Differential.deriv + R * A = B * R)
    (hS : S.map Differential.deriv + S * B = C * S) :
    (S * R).map Differential.deriv + (S * R) * A = C * (S * R) := by
  rw [matrix_deriv_mul, add_assoc, Matrix.mul_assoc S R A, ← Matrix.mul_add,
    hR, ← Matrix.mul_assoc S B R, ← Matrix.add_mul, hS, Matrix.mul_assoc]

private theorem forward_gauge [Differential Base] (hD : ∀ x : Base, x′ = rationalDeriv x)
    {A B R : Matrix (Fin 3) (Fin 3) Base}
    (hR : R.det ≠ 0) (hf : R.map Differential.deriv + R * A = B * R) :
    GaugeEquivalent A B := by
  have hu : IsUnit R.det := isUnit_iff_ne_zero.mpr hR
  have hi : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul _ hu
  have hj : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv _ hu
  refine ⟨R⁻¹, (isUnit_iff_ne_zero.mp (Matrix.isUnit_nonsing_inv_det _ hu)), ?_⟩
  have hDmap : (R⁻¹).map rationalDeriv = (R⁻¹).map Differential.deriv := by
    ext i j
    exact (hD _).symm
  rw [hDmap]
  have hd := congr_arg (fun M : Matrix (Fin 3) (Fin 3) Base => M.map Differential.deriv) hi
  have ho : (1 : Matrix (Fin 3) (Fin 3) Base).map Differential.deriv = 0 := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  rw [matrix_deriv_mul, ho] at hd
  have hU := (Matrix.isUnit_iff_isUnit_det R).mpr hu
  apply hU.mul_right_injective
  apply hU.mul_left_injective
  have hleft : R * (R⁻¹).map Differential.deriv * R + R.map Differential.deriv = 0 := by
    have he := congr_arg (R * ·) hd
    simpa only [Matrix.mul_add, Matrix.mul_zero, ← Matrix.mul_assoc R, hj, Matrix.one_mul] using he
  change (R * ((R⁻¹).map Differential.deriv + R⁻¹ * B)) * R = (R * (A * R⁻¹)) * R
  rw [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc R R⁻¹ B, hj, Matrix.one_mul,
    ← hf, ← add_assoc, hleft, zero_add, ← Matrix.mul_assoc R A R⁻¹, Matrix.mul_assoc (R * A), hi, Matrix.mul_one]

end

end OMA.S_mo_268876
open scoped Differential

open OMA.S_mo_268876 in
theorem OMA.solution : type_of% @OMA.S_mo_268876.main := by
  intro K _ _ _ a₃ a₂ a₁ a₀ _ ⟨Y, hPV, hGal⟩
  let A := companion (a₂ / a₃) (a₁ / a₃) (a₀ / a₃)
  letI : Differential Base := restrictDifferential rationalDeriv hPV.1
  have hD (x : Base) : x′ = rationalDeriv x := rfl
  obtain ⟨H, l, hHs, hHd, hH⟩ := descended_form hPV hGal
  obtain ⟨u, hu, huu⟩ := ternary_rational_zero H
  obtain ⟨R, d, hR, hd, hQ⟩ := split_form_of_isotropic H hHs hHd u hu huu
  have hH' : H.map Differential.deriv = A * H + H * A.transpose - l • H := hH
  obtain ⟨B, t, hBR, hB⟩ := conformal_in_split_frame hH' hR hd hQ
  obtain ⟨C, hC⟩ := splitForm_lift hB
  rw [hC] at hBR
  have hX : (RatFunc.X : Base)′ = 1 := rationalDeriv_X
  obtain ⟨T, p, q, hT, hTC⟩ := second_order_cyclic hX C
  obtain ⟨U, hU, hUC⟩ := square_to_scalar hD p q
  have hdet : (U * (squareChange T * R)).det ≠ 0 := by
    rw [Matrix.det_mul, Matrix.det_mul, squareChange_det]
    exact mul_ne_zero hU (mul_ne_zero (pow_ne_zero _ hT) hR)
  exact ⟨p, q, forward_gauge hD hdet (chain_forward
    (chain_forward hBR (squareChange_deriv hTC)) hUC)⟩
