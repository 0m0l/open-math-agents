import OMAStatements.S_mo_249512

open OMA.S_mo_249512

namespace OMA.P_mo_249512

lemma perfectRing_of_finite_or_algClosed (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p]
    (hk : Finite k ∨ IsAlgClosed k) : PerfectRing k p := by
  rcases hk with hfin | halg
  · have : Finite k := hfin
    exact inferInstance
  · have : IsAlgClosed k := halg
    refine PerfectRing.ofSurjective k p (fun c => ?_)
    have hdeg : (Polynomial.X ^ p - Polynomial.C c : Polynomial k).degree ≠ 0 := by
      rw [Polynomial.degree_sub_eq_left_of_degree_lt]
      · rw [Polynomial.degree_X_pow]
        exact_mod_cast (Fact.out : p.Prime).ne_zero
      · rw [Polynomial.degree_X_pow]
        calc Polynomial.degree (Polynomial.C c) ≤ 0 := Polynomial.degree_C_le
          _ < (p : WithBot ℕ) := by exact_mod_cast (Fact.out : p.Prime).pos
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_root (Polynomial.X ^ p - Polynomial.C c) hdeg
    refine ⟨a, ?_⟩
    rw [frobenius_def]
    simp only [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at ha
    exact ha

lemma finrank_comp_of_ringHom {A B C : Type*} [Field A] [Field B] [Field C]
    (f : A →+* B) (g : B →+* C)
    (hfin : @Module.Finite A C _ _ (g.comp f).toAlgebra.toModule) :
    letI := f.toAlgebra
    letI := g.toAlgebra
    letI := (g.comp f).toAlgebra
    Module.Finite A B ∧ Module.Finite B C ∧
    Module.finrank A B * Module.finrank B C = Module.finrank A C := by
  let : Algebra A B := f.toAlgebra
  let : Algebra B C := g.toAlgebra
  let : Algebra A C := (g.comp f).toAlgebra
  have : Module.Finite A C := hfin
  have : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hBC : Module.Finite B C := Module.Finite.of_restrictScalars_finite A B C
  have hAB : Module.Finite A B :=
    Module.Finite.of_injective (IsScalarTower.toAlgHom A B C).toLinearMap (algebraMap B C).injective
  exact ⟨hAB, hBC, Module.finrank_mul_finrank A B C⟩

lemma purelyInsep_comp_of_ringHom {A B C : Type*} [Field A] [Field B] [Field C]
    (f : A →+* B) (g : B →+* C)
    (hpi : @IsPurelyInseparable A C _ _ (g.comp f).toAlgebra) :
    letI := f.toAlgebra
    letI := g.toAlgebra
    IsPurelyInseparable A B ∧ IsPurelyInseparable B C := by
  let : Algebra A B := f.toAlgebra
  let : Algebra B C := g.toAlgebra
  let : Algebra A C := (g.comp f).toAlgebra
  have : IsPurelyInseparable A C := hpi
  have : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact ⟨IsPurelyInseparable.tower_bot A B C, IsPurelyInseparable.tower_top A B C⟩

lemma pow_finrank_mem_range {F E : Type*} [Field F] [Field E] [Algebra F E]
    (p : ℕ) [Fact p.Prime] [CharP F p] [IsPurelyInseparable F E] [Module.Finite F E]
    {r : ℕ} (hr : Module.finrank F E = p ^ r) (x : E) :
    x ^ (p ^ r) ∈ (algebraMap F E).range := by
  obtain ⟨m, y, hmin⟩ := IsPurelyInseparable.minpoly_eq_X_pow_sub_C F p x
  have hint : IsIntegral F x := IsPurelyInseparable.isIntegral' F x
  have hfin_x : Module.finrank F (IntermediateField.adjoin F ({x} : Set E)) = p ^ m := by
    rw [IntermediateField.adjoin.finrank hint, hmin, Polynomial.natDegree_sub_C,
      Polynomial.natDegree_X_pow]
  have hle_pow : p ^ m ≤ p ^ r := by
    rw [← hr, ← Module.finrank_mul_finrank F (IntermediateField.adjoin F ({x} : Set E)) E, hfin_x]
    exact Nat.le_mul_of_pos_right _ Module.finrank_pos
  have hmr : m ≤ r := (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp hle_pow
  have hroot : x ^ (p ^ m) = algebraMap F E y := by
    have h0 := minpoly.aeval F x
    rw [hmin] at h0
    simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero] at h0
    exact h0
  refine ⟨y ^ (p ^ (r - m)), ?_⟩
  rw [map_pow, ← hroot, ← pow_mul, ← pow_add, Nat.add_sub_cancel' hmr]

noncomputable def polyPhi (k : Type*) [Field k] (q : ℕ) :
    MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 2) k :=
  MvPolynomial.aeval (fun i : Fin 2 => (MvPolynomial.X i : MvPolynomial (Fin 2) k) ^ q)

lemma polyPhi_monomial (k : Type*) [Field k] (q : ℕ) (s : Fin 2 →₀ ℕ) (c : k) :
    polyPhi k q (MvPolynomial.monomial s c) = MvPolynomial.monomial (q • s) c := by
  rw [polyPhi, MvPolynomial.aeval_monomial, MvPolynomial.monomial_eq, MvPolynomial.algebraMap_eq]
  congr 1
  rw [Finsupp.prod_of_support_subset (q • s) (Finsupp.support_smul (b := q) (g := s)) _ (by simp)]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Finsupp.smul_apply, smul_eq_mul, ← pow_mul]

lemma polyPhi_coeff_smul (k : Type*) [Field k] (q : ℕ) (hq : 0 < q)
    (f : MvPolynomial (Fin 2) k) (s : Fin 2 →₀ ℕ) :
    (polyPhi k q f).coeff (q • s) = f.coeff s := by
  induction f using MvPolynomial.induction_on' with
  | monomial t c =>
    rw [polyPhi_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    have hinj : q • t = q • s ↔ t = s := by
      constructor
      · intro h
        ext i
        have hi := DFunLike.congr_fun h i
        simp only [Finsupp.smul_apply, smul_eq_mul] at hi
        exact Nat.eq_of_mul_eq_mul_left hq hi
      · rintro rfl; rfl
    simp [hinj]
  | add f g hf hg =>
    simp [map_add, MvPolynomial.coeff_add, hf, hg]

lemma polyPhi_coeff_eq_zero_of_not_dvd (k : Type*) [Field k] (q : ℕ)
    (f : MvPolynomial (Fin 2) k) (d : Fin 2 →₀ ℕ) (h : ∃ i, ¬ q ∣ d i) :
    (polyPhi k q f).coeff d = 0 := by
  induction f using MvPolynomial.induction_on' with
  | monomial t c =>
    rw [polyPhi_monomial, MvPolynomial.coeff_monomial]
    rw [if_neg]
    intro heq
    obtain ⟨i, hi⟩ := h
    apply hi
    rw [← heq]
    exact dvd_mul_right q (t i)
  | add f g hf hg =>
    simp [map_add, MvPolynomial.coeff_add, hf, hg]

lemma polyPhi_injective (k : Type*) [Field k] (q : ℕ) (hq : 0 < q) :
    Function.Injective (polyPhi k q) := by
  intro f g hfg
  ext s
  rw [← polyPhi_coeff_smul k q hq f s, ← polyPhi_coeff_smul k q hq g s, hfg]

lemma polyPhi_map_iterateFrobenius (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p]
    (r : ℕ) (f : MvPolynomial (Fin 2) k) :
    polyPhi k (p ^ r) (MvPolynomial.map (iterateFrobenius k p r) f) = f ^ (p ^ r) := by
  have h1 : (polyPhi k (p ^ r)).toRingHom.comp (MvPolynomial.map (iterateFrobenius k p r)) =
      iterateFrobenius (MvPolynomial (Fin 2) k) p r := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [polyPhi, iterateFrobenius_def]
    · intro i
      simp [polyPhi, iterateFrobenius_def]
  exact DFunLike.congr_fun h1 f

noncomputable def p2Phi (k : Type*) [Field k] (q : ℕ) (hq : 0 < q) :
    P2FunctionField k →ₐ[k] P2FunctionField k :=
  IsFractionRing.liftAlgHom
    (g := (IsScalarTower.toAlgHom k (MvPolynomial (Fin 2) k) (P2FunctionField k)).comp (polyPhi k q))
    ((IsFractionRing.injective (MvPolynomial (Fin 2) k) (P2FunctionField k)).comp
      (polyPhi_injective k q hq))

lemma p2Phi_algebraMap (k : Type*) [Field k] (q : ℕ) (hq : 0 < q) (f : MvPolynomial (Fin 2) k) :
    p2Phi k q hq (algebraMap (MvPolynomial (Fin 2) k) (P2FunctionField k) f) =
      algebraMap (MvPolynomial (Fin 2) k) (P2FunctionField k) (polyPhi k q f) :=
  IsFractionRing.lift_algebraMap
    (g := ((IsScalarTower.toAlgHom k (MvPolynomial (Fin 2) k) (P2FunctionField k)).comp (polyPhi k q)).toRingHom)
    ((IsFractionRing.injective (MvPolynomial (Fin 2) k) (P2FunctionField k)).comp
      (polyPhi_injective k q hq)) f

lemma p2Phi_pow_mem_range (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] (r : ℕ)
    (x : P2FunctionField k) :
    x ^ (p ^ r) ∈ (p2Phi k (p ^ r) (pow_pos (Fact.out : p.Prime).pos r)).toRingHom.range := by
  have hq : 0 < p ^ r := pow_pos (Fact.out : p.Prime).pos r
  obtain ⟨⟨f, s⟩, hfs⟩ := IsLocalization.surj (nonZeroDivisors (MvPolynomial (Fin 2) k)) x
  have hs0 : (s : MvPolynomial (Fin 2) k) ≠ 0 := nonZeroDivisors.coe_ne_zero s
  refine ⟨algebraMap (MvPolynomial (Fin 2) k) (P2FunctionField k)
      (MvPolynomial.map (iterateFrobenius k p r) f) /
      algebraMap (MvPolynomial (Fin 2) k) (P2FunctionField k)
      (MvPolynomial.map (iterateFrobenius k p r) (s : MvPolynomial (Fin 2) k)), ?_⟩
  change p2Phi k (p ^ r) hq _ = _
  rw [map_div₀, p2Phi_algebraMap, p2Phi_algebraMap, polyPhi_map_iterateFrobenius,
    polyPhi_map_iterateFrobenius, map_pow, map_pow, ← div_pow]
  congr 1
  have hs_ne : algebraMap (MvPolynomial (Fin 2) k) (P2FunctionField k) (s : MvPolynomial (Fin 2) k) ≠ 0 := by
    intro h
    exact hs0 (IsFractionRing.injective (MvPolynomial (Fin 2) k) (P2FunctionField k) (by rw [h, map_zero]))
  exact ((eq_div_iff hs_ne).mpr hfs).symm

lemma p2Phi_isPurelyInseparable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] (r : ℕ) :
    @IsPurelyInseparable (P2FunctionField k) (P2FunctionField k) _ _
      (p2Phi k (p ^ r) (pow_pos (Fact.out : p.Prime).pos r)).toRingHom.toAlgebra := by
  let : Algebra (P2FunctionField k) (P2FunctionField k) :=
    (p2Phi k (p ^ r) (pow_pos (Fact.out : p.Prime).pos r)).toRingHom.toAlgebra
  have : CharP (P2FunctionField k) p := charP_of_injective_algebraMap (algebraMap k _).injective p
  rw [isPurelyInseparable_iff_pow_mem (P2FunctionField k) p]
  intro x
  exact ⟨r, p2Phi_pow_mem_range p k r x⟩

noncomputable def p2PhiBasisVec (k : Type*) [Field k] (q : ℕ) (ij : Fin q × Fin q) :
    P2FunctionField k :=
  algebraMap (MvPolynomial (Fin 2) k) (P2FunctionField k)
    (MvPolynomial.X 0 ^ (ij.1 : ℕ) * MvPolynomial.X 1 ^ (ij.2 : ℕ))

lemma p2Phi_basis_aux (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] (r : ℕ)
    (E : Type*) [Field E] (e : P2FunctionField k ≃+* E) :
    letI : Algebra (P2FunctionField k) E :=
      (e.toRingHom.comp (p2Phi k (p ^ r) (pow_pos (Fact.out : p.Prime).pos r)).toRingHom).toAlgebra
    Module.Finite (P2FunctionField k) E ∧
    Module.finrank (P2FunctionField k) E = p ^ (2 * r) := by
  let q := p ^ r
  have hq : 0 < q := pow_pos (Fact.out : p.Prime).pos r
  let : Algebra (P2FunctionField k) E :=
    (e.toRingHom.comp (p2Phi k q hq).toRingHom).toAlgebra
  let bvec : Fin q × Fin q → E := fun ij => e (p2PhiBasisVec k q ij)
  have hsmul : ∀ (a : P2FunctionField k) (y : E), a • y = e (p2Phi k q hq a) * y :=
    fun _ _ => rfl
  have hli : LinearIndependent (P2FunctionField k) bvec := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hrep : ∀ ij : Fin q × Fin q,
        ∃ (num : MvPolynomial (Fin 2) k) (den : nonZeroDivisors (MvPolynomial (Fin 2) k)),
          g ij * algebraMap (MvPolynomial (Fin 2) k) (P2FunctionField k) den =
            algebraMap (MvPolynomial (Fin 2) k) (P2FunctionField k) num := by
      intro ij
      obtain ⟨⟨num, den⟩, h⟩ := IsLocalization.surj (nonZeroDivisors (MvPolynomial (Fin 2) k)) (g ij)
      exact ⟨num, den, h⟩
    choose num den hden using hrep
    let D : MvPolynomial (Fin 2) k := ∏ ij : Fin q × Fin q, (den ij : MvPolynomial (Fin 2) k)
    have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun ij _ => nonZeroDivisors.coe_ne_zero (den ij)
    let f : Fin q × Fin q → MvPolynomial (Fin 2) k := fun ij =>
      num ij * ∏ kl ∈ Finset.univ.erase ij, (den kl : MvPolynomial (Fin 2) k)
    have hDf : ∀ ij, g ij * algebraMap (MvPolynomial (Fin 2) k) (P2FunctionField k) D =
        algebraMap (MvPolynomial (Fin 2) k) (P2FunctionField k) (f ij) := by
      intro ij
      have hDsplit : D = (den ij : MvPolynomial (Fin 2) k) *
          ∏ kl ∈ Finset.univ.erase ij, (den kl : MvPolynomial (Fin 2) k) := by
        exact (Finset.mul_prod_erase Finset.univ (fun kl => (den kl : MvPolynomial (Fin 2) k))
          (Finset.mem_univ ij)).symm
      rw [hDsplit, map_mul, ← mul_assoc, hden ij, ← map_mul]
    have hsum0 : ∑ ij : Fin q × Fin q,
        polyPhi k q (f ij) * (MvPolynomial.X 0 ^ (ij.1 : ℕ) * MvPolynomial.X 1 ^ (ij.2 : ℕ)) = 0 := by
      apply IsFractionRing.injective (MvPolynomial (Fin 2) k) (P2FunctionField k)
      apply e.injective
      rw [map_zero, map_zero, map_sum, map_sum]
      have hmul0 : e (p2Phi k q hq (algebraMap (MvPolynomial (Fin 2) k) (P2FunctionField k) D)) *
          (∑ ij : Fin q × Fin q, g ij • bvec ij) = 0 := by
        rw [hg, mul_zero]
      rw [Finset.mul_sum] at hmul0
      rw [← hmul0]
      refine Finset.sum_congr rfl fun ij _ => ?_
      rw [hsmul, map_mul, ← p2Phi_algebraMap, ← hDf ij, map_mul, map_mul, map_mul,
        mul_comm (e (p2Phi k q hq (g ij))), mul_assoc]
      rfl
    intro ij0
    have hf0 : f ij0 = 0 := by
      ext s
      rw [MvPolynomial.coeff_zero]
      let evec : Fin q × Fin q → (Fin 2 →₀ ℕ) := fun ij =>
        Finsupp.single 0 (ij.1 : ℕ) + Finsupp.single 1 (ij.2 : ℕ)
      let d : Fin 2 →₀ ℕ := q • s + evec ij0
      have hcd : (∑ ij : Fin q × Fin q,
          polyPhi k q (f ij) * (MvPolynomial.X 0 ^ (ij.1 : ℕ) * MvPolynomial.X 1 ^ (ij.2 : ℕ))).coeff d = 0 := by
        rw [hsum0, MvPolynomial.coeff_zero]
      rw [MvPolynomial.coeff_sum] at hcd
      have hterm : ∀ ij : Fin q × Fin q,
          (polyPhi k q (f ij) * (MvPolynomial.X 0 ^ (ij.1 : ℕ) * MvPolynomial.X 1 ^ (ij.2 : ℕ))).coeff d =
            if ij = ij0 then (f ij0).coeff s else 0 := by
        intro ij
        have hmon : (MvPolynomial.X 0 ^ (ij.1 : ℕ) * MvPolynomial.X 1 ^ (ij.2 : ℕ) : MvPolynomial (Fin 2) k) =
            MvPolynomial.monomial (evec ij) 1 := by
          simp [evec, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul]
        rw [hmon, MvPolynomial.coeff_mul_monomial']
        by_cases hij : ij = ij0
        · subst hij
          rw [if_pos, if_pos rfl]
          · have hsub : d - evec ij = q • s := by
              ext i
              simp [d]
            rw [hsub, polyPhi_coeff_smul k q hq, mul_one]
          · intro i
            simp [d]
        · rw [if_neg hij]
          split_ifs with hle
          · simp only [mul_one]
            apply polyPhi_coeff_eq_zero_of_not_dvd
            by_contra hall
            push_neg at hall
            apply hij
            have h0 : q ∣ (d - evec ij) 0 := hall 0
            have h1 : q ∣ (d - evec ij) 1 := hall 1
            have h0' : (d 0) % q = (evec ij 0) % q := by
              have hle0 : evec ij 0 ≤ d 0 := hle 0
              obtain ⟨t, ht⟩ := h0
              simp only [Finsupp.tsub_apply] at ht
              have : d 0 = evec ij 0 + q * t := by omega
              rw [this, Nat.add_mul_mod_self_left]
            have h1' : (d 1) % q = (evec ij 1) % q := by
              have hle1 : evec ij 1 ≤ d 1 := hle 1
              obtain ⟨t, ht⟩ := h1
              simp only [Finsupp.tsub_apply] at ht
              have : d 1 = evec ij 1 + q * t := by omega
              rw [this, Nat.add_mul_mod_self_left]
            have he0 : ∀ pair : Fin q × Fin q, evec pair 0 = (pair.1 : ℕ) := fun pair => by simp [evec]
            have he1 : ∀ pair : Fin q × Fin q, evec pair 1 = (pair.2 : ℕ) := fun pair => by simp [evec]
            have hd0 : d 0 % q = (ij0.1 : ℕ) := by
              simp [d, he0, Nat.mod_eq_of_lt ij0.1.isLt]
            have hd1 : d 1 % q = (ij0.2 : ℕ) := by
              simp [d, he1, Nat.mod_eq_of_lt ij0.2.isLt]
            have hval1 : (ij.1 : ℕ) = (ij0.1 : ℕ) := by
              rw [← hd0, h0', he0, Nat.mod_eq_of_lt ij.1.isLt]
            have hval2 : (ij.2 : ℕ) = (ij0.2 : ℕ) := by
              rw [← hd1, h1', he1, Nat.mod_eq_of_lt ij.2.isLt]
            exact Prod.ext (Fin.ext hval1) (Fin.ext hval2)
          · rfl
      simp_rw [hterm] at hcd
      simpa using hcd
    have hD_alg : algebraMap (MvPolynomial (Fin 2) k) (P2FunctionField k) D ≠ 0 := by
      intro h
      exact hD0 (IsFractionRing.injective (MvPolynomial (Fin 2) k) (P2FunctionField k) (by rw [h, map_zero]))
    have hmul : g ij0 * algebraMap (MvPolynomial (Fin 2) k) (P2FunctionField k) D = 0 := by
      rw [hDf ij0, hf0, map_zero]
    exact (mul_eq_zero.mp hmul).resolve_right hD_alg
  have hspan : Submodule.span (P2FunctionField k) (Set.range bvec) = ⊤ := by
    have hpoly : ∀ f : MvPolynomial (Fin 2) k,
        e (algebraMap (MvPolynomial (Fin 2) k) (P2FunctionField k) f) ∈
          Submodule.span (P2FunctionField k) (Set.range bvec) := by
      intro f
      induction f using MvPolynomial.induction_on' with
      | monomial s c =>
        let i : Fin q := ⟨s 0 % q, Nat.mod_lt _ hq⟩
        let j : Fin q := ⟨s 1 % q, Nat.mod_lt _ hq⟩
        let t : Fin 2 →₀ ℕ := Finsupp.single 0 (s 0 / q) + Finsupp.single 1 (s 1 / q)
        let g : MvPolynomial (Fin 2) k := MvPolynomial.monomial t c
        have hmon : MvPolynomial.monomial s c =
            polyPhi k q g * (MvPolynomial.X 0 ^ (i : ℕ) * MvPolynomial.X 1 ^ (j : ℕ)) := by
          rw [polyPhi_monomial]
          have hX : (MvPolynomial.X 0 ^ (i : ℕ) * MvPolynomial.X 1 ^ (j : ℕ) : MvPolynomial (Fin 2) k) =
              MvPolynomial.monomial (Finsupp.single 0 (i : ℕ) + Finsupp.single 1 (j : ℕ)) 1 := by
            simp [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul]
          rw [hX, MvPolynomial.monomial_mul, mul_one]
          refine congrArg (fun u => MvPolynomial.monomial u c) ?_
          ext a
          fin_cases a
          · simp [t, i, Nat.div_add_mod]
          · simp [t, j, Nat.div_add_mod]
        rw [hmon, map_mul, map_mul, ← p2Phi_algebraMap]
        have hmem : (algebraMap (MvPolynomial (Fin 2) k) (P2FunctionField k) g) • bvec (i, j) ∈
            Submodule.span (P2FunctionField k) (Set.range bvec) :=
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, j), rfl⟩)
        rw [hsmul] at hmem
        exact hmem
      | add f1 f2 h1 h2 =>
        rw [map_add, map_add]
        exact Submodule.add_mem _ h1 h2
    rw [eq_top_iff]
    intro y _
    obtain ⟨x, rfl⟩ := e.surjective y
    obtain ⟨⟨f, s⟩, hfs⟩ := IsLocalization.surj (nonZeroDivisors (MvPolynomial (Fin 2) k)) x
    have hs0 : (s : MvPolynomial (Fin 2) k) ≠ 0 := nonZeroDivisors.coe_ne_zero s
    have hs_alg : algebraMap (MvPolynomial (Fin 2) k) (P2FunctionField k) (s : MvPolynomial (Fin 2) k) ≠ 0 := by
      intro h
      exact hs0 (IsFractionRing.injective (MvPolynomial (Fin 2) k) (P2FunctionField k) (by rw [h, map_zero]))
    have hx_eq : e x = (algebraMap (MvPolynomial (Fin 2) k) (P2FunctionField k)
        (MvPolynomial.map (iterateFrobenius k p r) (s : MvPolynomial (Fin 2) k)))⁻¹ •
        e (algebraMap (MvPolynomial (Fin 2) k) (P2FunctionField k) (f * (s : MvPolynomial (Fin 2) k) ^ (q - 1))) := by
      rw [hsmul, ← map_mul]
      congr 1
      rw [map_inv₀, p2Phi_algebraMap, polyPhi_map_iterateFrobenius, map_pow, map_mul, map_pow]
      have hq1 : (algebraMap (MvPolynomial (Fin 2) k) (P2FunctionField k) s) ^ q =
          algebraMap (MvPolynomial (Fin 2) k) (P2FunctionField k) s *
          (algebraMap (MvPolynomial (Fin 2) k) (P2FunctionField k) s) ^ (q - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hq]
      have hx_div : x = algebraMap (MvPolynomial (Fin 2) k) (P2FunctionField k) f /
          algebraMap (MvPolynomial (Fin 2) k) (P2FunctionField k) s :=
        (eq_div_iff hs_alg).mpr hfs
      rw [hx_div, hq1]
      have hpow_ne : (algebraMap (MvPolynomial (Fin 2) k) (P2FunctionField k) s) ^ (q - 1) ≠ 0 :=
        pow_ne_zero _ hs_alg
      field_simp [hs_alg, hpow_ne]
    rw [hx_eq]
    exact Submodule.smul_mem _ _ (hpoly _)
  let b : Module.Basis (Fin q × Fin q) (P2FunctionField k) E :=
    Module.Basis.mk hli (le_of_eq hspan.symm)
  refine ⟨Module.Finite.of_basis b, ?_⟩
  rw [Module.finrank_eq_card_basis b, Fintype.card_prod, Fintype.card_fin, ← pow_add, two_mul]

lemma p2Phi_finite_and_finrank (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] (r : ℕ) :
    @Module.Finite (P2FunctionField k) (P2FunctionField k) _ _
      (p2Phi k (p ^ r) (pow_pos (Fact.out : p.Prime).pos r)).toRingHom.toAlgebra.toModule ∧
    @Module.finrank (P2FunctionField k) (P2FunctionField k) _ _
      (p2Phi k (p ^ r) (pow_pos (Fact.out : p.Prime).pos r)).toRingHom.toAlgebra.toModule = p ^ (2 * r) :=
  p2Phi_basis_aux p k r (P2FunctionField k) (RingEquiv.refl (P2FunctionField k))

noncomputable def p2Tau (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p]
    [PerfectRing k p] (r : ℕ) :
    P2FunctionField k ≃+* P2FunctionField k :=
  IsLocalization.ringEquivOfRingEquiv
    (M := nonZeroDivisors (MvPolynomial (Fin 2) k))
    (T := nonZeroDivisors (MvPolynomial (Fin 2) k))
    (P2FunctionField k) (P2FunctionField k)
    (MvPolynomial.mapEquiv (Fin 2) (iterateFrobeniusEquiv k p r).symm)
    (by
      ext x
      simp only [Submonoid.mem_map, mem_nonZeroDivisors_iff_ne_zero]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact (MvPolynomial.mapEquiv (Fin 2) (iterateFrobeniusEquiv k p r).symm).map_ne_zero_iff.mpr hy
      · intro hx
        refine ⟨(MvPolynomial.mapEquiv (Fin 2) (iterateFrobeniusEquiv k p r).symm).symm x, ?_, ?_⟩
        · exact (MvPolynomial.mapEquiv (Fin 2) (iterateFrobeniusEquiv k p r).symm).symm.map_ne_zero_iff.mpr hx
        · exact (MvPolynomial.mapEquiv (Fin 2) (iterateFrobeniusEquiv k p r).symm).apply_symm_apply x)

lemma p2Tau_algebraMap_k (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p]
    [PerfectRing k p] (r : ℕ) (c : k) :
    p2Tau p k r (algebraMap k (P2FunctionField k) c) =
      algebraMap k (P2FunctionField k) ((iterateFrobeniusEquiv k p r).symm c) := by
  rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin 2) k) (P2FunctionField k),
    IsScalarTower.algebraMap_apply k (MvPolynomial (Fin 2) k) (P2FunctionField k)]
  rw [p2Tau, IsLocalization.ringEquivOfRingEquiv_eq]
  simp [MvPolynomial.algebraMap_eq]

lemma p2Tau_pow_eq_p2Phi (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p]
    [PerfectRing k p] (r : ℕ) (x : P2FunctionField k) :
    p2Tau p k r (x ^ (p ^ r)) = p2Phi k (p ^ r) (pow_pos (Fact.out : p.Prime).pos r) x := by
  have hq : 0 < p ^ r := pow_pos (Fact.out : p.Prime).pos r
  have : CharP (P2FunctionField k) p := charP_of_injective_algebraMap (algebraMap k _).injective p
  have hhom : (p2Tau p k r).toRingHom.comp (iterateFrobenius (P2FunctionField k) p r) =
      (p2Phi k (p ^ r) hq).toRingHom := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial (Fin 2) k))
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, iterateFrobenius_def, MvPolynomial.C_eq_algebraMap,
        ← IsScalarTower.algebraMap_apply, ← map_pow]
      change p2Tau p k r (algebraMap k (P2FunctionField k) (c ^ p ^ r)) =
        p2Phi k (p ^ r) hq (algebraMap k (P2FunctionField k) c)
      rw [p2Tau_algebraMap_k, AlgHom.commutes]
      congr 1
      exact (iterateFrobeniusEquiv k p r).symm_apply_apply c
    · intro i
      simp only [RingHom.comp_apply, iterateFrobenius_def, ← map_pow]
      change p2Tau p k r (algebraMap (MvPolynomial (Fin 2) k) (P2FunctionField k) (MvPolynomial.X i ^ p ^ r)) =
        p2Phi k (p ^ r) hq (algebraMap (MvPolynomial (Fin 2) k) (P2FunctionField k) (MvPolynomial.X i))
      rw [p2Phi_algebraMap]
      dsimp only [p2Tau]
      rw [IsLocalization.ringEquivOfRingEquiv_eq]
      simp [polyPhi]
  exact DFunLike.congr_fun hhom x

lemma p2Phi_eq_pow_p2Tau (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p]
    [PerfectRing k p] (r : ℕ) (x : P2FunctionField k) :
    p2Phi k (p ^ r) (pow_pos (Fact.out : p.Prime).pos r) x = (p2Tau p k r x) ^ (p ^ r) := by
  rw [← p2Tau_pow_eq_p2Phi p k r x, map_pow]

lemma exists_psi_of_phi (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p]
    [PerfectRing k p] (K : Type*) [Field K] [Algebra k K]
    (φ : PurelyInsepDomMap k K (P2FunctionField k)) :
    ∃ ψ : PurelyInsepDomMap k (P2FunctionField k) K, ψ.deg = φ.deg := by
  have : CharP (P2FunctionField k) p := charP_of_injective_algebraMap (algebraMap k _).injective p
  let : Algebra (P2FunctionField k) K := φ.comap.toRingHom.toAlgebra
  have : Module.Finite (P2FunctionField k) K := φ.finite
  have : IsPurelyInseparable (P2FunctionField k) K := φ.purelyInsep
  obtain ⟨r, hr⟩ := IsPurelyInseparable.finrank_eq_pow (P2FunctionField k) K p
  have hpow : ∀ a : K, ∃ b : P2FunctionField k, φ.comap b = a ^ (p ^ r) :=
    fun a => pow_finrank_mem_range p hr a
  choose g hg using hpow
  have hφ_inj : Function.Injective φ.comap := φ.comap.toRingHom.injective
  let hg_hom : K →+* P2FunctionField k :=
    { toFun := g
      map_one' := hφ_inj (by rw [hg, one_pow, map_one])
      map_mul' := fun a b => hφ_inj (by rw [map_mul, hg, hg, hg, mul_pow])
      map_zero' := hφ_inj (by rw [hg, zero_pow (pow_ne_zero r (Fact.out : p.Prime).ne_zero), map_zero])
      map_add' := fun a b => hφ_inj (by
        have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
        rw [map_add, hg, hg, hg, add_pow_char_pow]) }
  let ψ_ring : K →+* P2FunctionField k := (p2Tau p k r).toRingHom.comp hg_hom
  have hψ_k : ∀ c : k, ψ_ring (algebraMap k K c) = algebraMap k (P2FunctionField k) c := by
    intro c
    have hgc : g (algebraMap k K c) = algebraMap k (P2FunctionField k) (c ^ (p ^ r)) := by
      apply hφ_inj
      rw [hg, ← map_pow, AlgHom.commutes]
    change p2Tau p k r (g (algebraMap k K c)) = algebraMap k (P2FunctionField k) c
    rw [hgc, p2Tau_algebraMap_k]
    congr 1
    exact (iterateFrobeniusEquiv k p r).symm_apply_apply c
  let ψ_alg : K →ₐ[k] P2FunctionField k :=
    { toRingHom := ψ_ring
      commutes' := hψ_k }
  have hq : 0 < p ^ r := pow_pos (Fact.out : p.Prime).pos r
  have hcomp : ψ_alg.toRingHom.comp φ.comap.toRingHom = (p2Phi k (p ^ r) hq).toRingHom := by
    ext x
    change p2Tau p k r (g (φ.comap x)) = p2Phi k (p ^ r) hq x
    have hgx : g (φ.comap x) = x ^ (p ^ r) := hφ_inj (by rw [hg, map_pow])
    rw [hgx, p2Tau_pow_eq_p2Phi]
  have hfin_phi := p2Phi_finite_and_finrank p k r
  have hpi_phi := p2Phi_isPurelyInseparable p k r
  have hfin_comp : @Module.Finite (P2FunctionField k) (P2FunctionField k) _ _
      (ψ_alg.toRingHom.comp φ.comap.toRingHom).toAlgebra.toModule := by
    rw [hcomp]; exact hfin_phi.1
  have hpi_comp : @IsPurelyInseparable (P2FunctionField k) (P2FunctionField k) _ _
      (ψ_alg.toRingHom.comp φ.comap.toRingHom).toAlgebra := by
    rw [hcomp]; exact hpi_phi
  have htower_fin := finrank_comp_of_ringHom φ.comap.toRingHom ψ_alg.toRingHom hfin_comp
  have htower_pi := purelyInsep_comp_of_ringHom φ.comap.toRingHom ψ_alg.toRingHom hpi_comp
  refine ⟨⟨ψ_alg, htower_fin.2.1, htower_pi.2⟩, ?_⟩
  have hmul : φ.deg * (@Module.finrank K (P2FunctionField k) _ _ ψ_alg.toRingHom.toAlgebra.toModule) =
      p ^ (2 * r) := by
    have h1 := htower_fin.2.2
    have h2 : @Module.finrank (P2FunctionField k) (P2FunctionField k) _ _
        (ψ_alg.toRingHom.comp φ.comap.toRingHom).toAlgebra.toModule = p ^ (2 * r) := by
      rw [hcomp]; exact hfin_phi.2
    rw [h2] at h1
    exact h1
  change @Module.finrank K (P2FunctionField k) _ _ ψ_alg.toRingHom.toAlgebra.toModule = φ.deg
  have hφdeg : φ.deg = p ^ r := hr
  rw [hφdeg] at hmul ⊢
  have hmul' : p ^ r * (@Module.finrank K (P2FunctionField k) _ _ ψ_alg.toRingHom.toAlgebra.toModule) =
      p ^ r * p ^ r := by
    rw [hmul, two_mul, pow_add]
  exact Nat.eq_of_mul_eq_mul_left hq hmul'

lemma exists_phi_of_psi (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p]
    [PerfectRing k p] (K : Type*) [Field K] [Algebra k K]
    (ψ : PurelyInsepDomMap k (P2FunctionField k) K) :
    ∃ φ : PurelyInsepDomMap k K (P2FunctionField k), φ.deg = ψ.deg := by
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  let : Algebra K (P2FunctionField k) := ψ.comap.toRingHom.toAlgebra
  have : Module.Finite K (P2FunctionField k) := ψ.finite
  have : IsPurelyInseparable K (P2FunctionField k) := ψ.purelyInsep
  obtain ⟨r, hr⟩ := IsPurelyInseparable.finrank_eq_pow K (P2FunctionField k) p
  have hq : 0 < p ^ r := pow_pos (Fact.out : p.Prime).pos r
  have hpow : ∀ x : P2FunctionField k, ∃ y : K, ψ.comap y = p2Phi k (p ^ r) hq x := by
    intro x
    rw [p2Phi_eq_pow_p2Tau p k r x]
    exact pow_finrank_mem_range p hr (p2Tau p k r x)
  choose g hg using hpow
  have hψ_inj : Function.Injective ψ.comap := ψ.comap.toRingHom.injective
  let φ_alg : P2FunctionField k →ₐ[k] K :=
    { toFun := g
      map_one' := hψ_inj (by rw [hg, map_one, map_one])
      map_mul' := fun a b => hψ_inj (by rw [map_mul, hg, hg, hg, map_mul])
      map_zero' := hψ_inj (by rw [hg, map_zero, map_zero])
      map_add' := fun a b => hψ_inj (by rw [map_add, hg, hg, hg, map_add])
      commutes' := fun c => hψ_inj (by rw [hg, AlgHom.commutes, AlgHom.commutes]) }
  have hcomp : ψ.comap.toRingHom.comp φ_alg.toRingHom = (p2Phi k (p ^ r) hq).toRingHom := by
    ext x
    exact hg x
  have hfin_phi := p2Phi_finite_and_finrank p k r
  have hpi_phi := p2Phi_isPurelyInseparable p k r
  have hfin_comp : @Module.Finite (P2FunctionField k) (P2FunctionField k) _ _
      (ψ.comap.toRingHom.comp φ_alg.toRingHom).toAlgebra.toModule := by
    rw [hcomp]; exact hfin_phi.1
  have hpi_comp : @IsPurelyInseparable (P2FunctionField k) (P2FunctionField k) _ _
      (ψ.comap.toRingHom.comp φ_alg.toRingHom).toAlgebra := by
    rw [hcomp]; exact hpi_phi
  have htower_fin := finrank_comp_of_ringHom φ_alg.toRingHom ψ.comap.toRingHom hfin_comp
  have htower_pi := purelyInsep_comp_of_ringHom φ_alg.toRingHom ψ.comap.toRingHom hpi_comp
  refine ⟨⟨φ_alg, htower_fin.1, htower_pi.1⟩, ?_⟩
  have hmul : (@Module.finrank (P2FunctionField k) K _ _ φ_alg.toRingHom.toAlgebra.toModule) * ψ.deg =
      p ^ (2 * r) := by
    have h1 := htower_fin.2.2
    have h2 : @Module.finrank (P2FunctionField k) (P2FunctionField k) _ _
        (ψ.comap.toRingHom.comp φ_alg.toRingHom).toAlgebra.toModule = p ^ (2 * r) := by
      rw [hcomp]; exact hfin_phi.2
    rw [h2] at h1
    exact h1
  change @Module.finrank (P2FunctionField k) K _ _ φ_alg.toRingHom.toAlgebra.toModule = ψ.deg
  have hψdeg : ψ.deg = p ^ r := hr
  rw [hψdeg] at hmul ⊢
  have hmul' : (@Module.finrank (P2FunctionField k) K _ _ φ_alg.toRingHom.toAlgebra.toModule) * p ^ r =
      p ^ r * p ^ r := by
    rw [hmul, two_mul, pow_add]
  exact Nat.eq_of_mul_eq_mul_right hq hmul'

end OMA.P_mo_249512

theorem OMA.solution : type_of% @OMA.S_mo_249512.main := by
  constructor
  · intro p _ k _ _ hk K _ _ _
    have : PerfectRing k p := OMA.P_mo_249512.perfectRing_of_finite_or_algClosed p k hk
    have hdeg : ∀ d : ℕ,
        (∃ φ : PurelyInsepDomMap k K (P2FunctionField k), φ.deg = d) ↔
          (∃ ψ : PurelyInsepDomMap k (P2FunctionField k) K, ψ.deg = d) := by
      intro d
      constructor
      · rintro ⟨φ, rfl⟩
        exact OMA.P_mo_249512.exists_psi_of_phi p k K φ
      · rintro ⟨ψ, rfl⟩
        exact OMA.P_mo_249512.exists_phi_of_psi p k K ψ
    refine ⟨⟨?_, ?_⟩, hdeg⟩
    · rintro ⟨φ⟩
      obtain ⟨ψ, _⟩ := (hdeg φ.deg).mp ⟨φ, rfl⟩
      exact ⟨ψ⟩
    · rintro ⟨ψ⟩
      obtain ⟨φ, _⟩ := (hdeg ψ.deg).mpr ⟨ψ, rfl⟩
      exact ⟨φ⟩
  · intro p _ k _ _
    have hq0 : 0 < p ^ 0 := pow_pos (Fact.out : p.Prime).pos 0
    have hq1 : 0 < p ^ 1 := pow_pos (Fact.out : p.Prime).pos 1
    let φ : PurelyInsepDomMap k (P2FunctionField k) (P2FunctionField k) :=
      ⟨OMA.P_mo_249512.p2Phi k (p ^ 0) hq0,
        (OMA.P_mo_249512.p2Phi_finite_and_finrank p k 0).1,
        OMA.P_mo_249512.p2Phi_isPurelyInseparable p k 0⟩
    let ψ : PurelyInsepDomMap k (P2FunctionField k) (P2FunctionField k) :=
      ⟨OMA.P_mo_249512.p2Phi k (p ^ 1) hq1,
        (OMA.P_mo_249512.p2Phi_finite_and_finrank p k 1).1,
        OMA.P_mo_249512.p2Phi_isPurelyInseparable p k 1⟩
    refine ⟨φ, ψ, ?_⟩
    have hφ : φ.deg = p ^ (2 * 0) := (OMA.P_mo_249512.p2Phi_finite_and_finrank p k 0).2
    have hψ : ψ.deg = p ^ (2 * 1) := (OMA.P_mo_249512.p2Phi_finite_and_finrank p k 1).2
    rw [hφ, hψ]
    have hp : 1 < p := (Fact.out : p.Prime).one_lt
    have hlt : p ^ (2 * 0) < p ^ (2 * 1) := Nat.pow_lt_pow_right hp (by norm_num)
    exact ne_of_lt hlt
