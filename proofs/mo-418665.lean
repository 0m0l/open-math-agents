import OMAStatements.S_mo_418665

open OMA.S_mo_418665 MvPolynomial

namespace OMA.P_mo_418665

universe u

abbrev K : Type u := ULift.{u} (RatFunc ℂ)

noncomputable abbrev t : K := ULift.up RatFunc.X

noncomputable def f : MvPolynomial (Fin 3) K :=
  X 0 ^ 4 + C t * X 1 ^ 4 + C (t ^ 2) * X 2 ^ 4

noncomputable def I : Ideal (MvPolynomial (Fin 3) K) :=
  Ideal.span {f}

lemma t_ne_zero : (t : K.{u}) ≠ 0 := fun h =>
  RatFunc.X_ne_zero (congr_arg ULift.down h)

lemma isComplexCurveFunctionField_K : IsComplexCurveFunctionField K.{u} := by
  refine ⟨t, ?_, ?_⟩
  · have htr : Transcendental ℂ (RatFunc.X : RatFunc ℂ) := by
      apply RatFunc.transcendental_of_ne_C
      rintro ⟨c, hc⟩
      have h1 : (algebraMap (Polynomial ℂ) (RatFunc ℂ)) Polynomial.X =
          (algebraMap (Polynomial ℂ) (RatFunc ℂ)) (Polynomial.C c) := by
        rw [RatFunc.algebraMap_X, RatFunc.algebraMap_C]
        exact hc
      have h2 : Polynomial.X = Polynomial.C c :=
        IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ) h1
      have h3 := congr_arg Polynomial.natDegree h2
      rw [Polynomial.natDegree_X, Polynomial.natDegree_C] at h3
      exact one_ne_zero h3
    have hdown : ∀ q : Polynomial ℂ,
        ULift.down (Polynomial.aeval (t : K.{u}) q) =
          Polynomial.aeval (RatFunc.X : RatFunc ℂ) q := by
      intro q
      induction q using Polynomial.induction_on' with
      | add p₁ p₂ hp₁ hp₂ =>
        rw [map_add, map_add, ← hp₁, ← hp₂]
        rfl
      | monomial n a =>
        rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial]
        rfl
    intro hAlg
    apply htr
    rcases hAlg with ⟨p, hp0, hp⟩
    refine ⟨p, hp0, ?_⟩
    rw [← hdown p, hp]
    rfl
  · have hadj : IntermediateField.adjoin ℂ ({(t : K.{u})} : Set K.{u}) = ⊤ := by
      rw [eq_top_iff]
      intro x _
      obtain ⟨p, q, _, hpq⟩ := IsFractionRing.div_surjective (A := Polynomial ℂ) x.down
      have hpoly : ∀ r : Polynomial ℂ,
          ULift.up (algebraMap (Polynomial ℂ) (RatFunc ℂ) r) ∈
            IntermediateField.adjoin ℂ ({(t : K.{u})} : Set K.{u}) := by
        intro r
        induction r using Polynomial.induction_on' with
        | add p₁ p₂ hp₁ hp₂ =>
          rw [map_add]
          exact add_mem hp₁ hp₂
        | monomial n a =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
          refine mul_mem ?_ (pow_mem ?_ n)
          · have hC : ULift.up (algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C a)) =
                algebraMap ℂ K.{u} a := rfl
            rw [hC]
            exact IntermediateField.algebraMap_mem _ a
          · exact IntermediateField.subset_adjoin _ _ (Set.mem_singleton (t : K.{u}))
      have hx_eq : x = ULift.up (algebraMap (Polynomial ℂ) (RatFunc ℂ) p) /
          ULift.up (algebraMap (Polynomial ℂ) (RatFunc ℂ) q) := by
        apply ULift.ext
        exact hpq.symm
      rw [hx_eq]
      exact div_mem (hpoly p) (hpoly q)
    rw [Module.finite_def, Submodule.fg_def]
    refine ⟨{1}, Set.finite_singleton 1, ?_⟩
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ IntermediateField.adjoin ℂ ({(t : K.{u})} : Set K.{u}) := by
      rw [hadj]
      trivial
    have hsmul : (⟨x, hx⟩ : IntermediateField.adjoin ℂ ({(t : K.{u})} : Set K.{u})) • (1 : K.{u}) = x := by
      change x * 1 = x
      ring
    rw [← hsmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton 1))

lemma isHomogeneous_quartic {F : Type u} [Field F] (a : F) :
    (X 0 ^ 4 + C a * X 1 ^ 4 + C (a ^ 2) * X 2 ^ 4 : MvPolynomial (Fin 3) F).IsHomogeneous 4 := by
  refine IsHomogeneous.add (IsHomogeneous.add ?_ ?_) ?_
  · simpa only [mul_one] using (isHomogeneous_X F (0 : Fin 3)).pow 4
  · simpa only [zero_add, mul_one] using
      (isHomogeneous_C (Fin 3) a).mul ((isHomogeneous_X F (1 : Fin 3)).pow 4)
  · simpa only [zero_add, mul_one] using
      (isHomogeneous_C (Fin 3) (a ^ 2)).mul ((isHomogeneous_X F (2 : Fin 3)).pow 4)

lemma f_isHomogeneous : f.{u}.IsHomogeneous 4 :=
  isHomogeneous_quartic t.{u}

lemma homogeneous_I : homogeneousIdeal I.{u} := by
  unfold homogeneousIdeal I
  let _ : GradedAlgebra (homogeneousSubmodule (Fin 3) K.{u}) := MvPolynomial.gradedAlgebra
  apply Ideal.homogeneous_span
  intro x hx
  rw [Set.mem_singleton_iff] at hx
  subst hx
  exact ⟨4, f_isHomogeneous⟩

abbrev L : Type u := AlgebraicClosure K.{u}

noncomputable abbrev tL : L := algebraMap K L t

noncomputable def fL : MvPolynomial (Fin 3) L :=
  X 0 ^ 4 + C tL * X 1 ^ 4 + C (tL ^ 2) * X 2 ^ 4

lemma map_f_eq_fL : MvPolynomial.map (algebraMap K L) f = fL := by
  simp [f, fL, tL]

lemma baseChange_I_eq : baseChangeIdeal I = Ideal.span {fL} := by
  simp [baseChangeIdeal, I, Ideal.map_span, map_f_eq_fL]

lemma tL_ne_zero : tL ≠ 0 := by
  intro h
  exact t_ne_zero ((algebraMap K L).injective (by simpa [tL] using h))

lemma charZero_K : CharZero K :=
  charZero_of_injective_algebraMap (algebraMap ℂ K).injective

lemma charZero_L : CharZero L := by
  haveI : CharZero K := charZero_K
  exact charZero_of_injective_algebraMap (algebraMap K L).injective

lemma four_ne_zero_L : (4 : L) ≠ 0 := by
  haveI : CharZero L := charZero_L
  norm_num

lemma f_ne_zero : f ≠ 0 := by
  intro h
  have h1 := congr_arg (MvPolynomial.eval ![1, 0, 0]) h
  simp [f] at h1

lemma fL_ne_zero : fL ≠ 0 := by
  intro h
  have h1 := congr_arg (MvPolynomial.eval ![1, 0, 0]) h
  simp [fL] at h1

lemma isPrime_baseChange_I : (baseChangeIdeal I).IsPrime := by
  rw [baseChange_I_eq]
  have hroot : ∃ ζ : L, ζ ^ 4 = -tL := by
    let P0 : Polynomial L := Polynomial.X ^ 4 + Polynomial.C tL
    have hdeg : P0.degree ≠ 0 := by
      have hnd : P0.natDegree = 4 := by
        simp [P0, Polynomial.natDegree_X_pow_add_C]
      intro h0
      have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
      omega
    obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root P0 hdeg
    refine ⟨ζ, ?_⟩
    rw [Polynomial.IsRoot.def] at hζ
    simp only [P0, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C] at hζ
    exact eq_neg_of_add_eq_zero_left hζ
  obtain ⟨ζ, hζ⟩ := hroot
  have hζ0 : ζ ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num)] at hζ
    exact tL_ne_zero (neg_eq_zero.mp hζ.symm)
  let e := MvPolynomial.finSuccEquiv L 2
  let c : MvPolynomial (Fin 2) L := C tL * X 0 ^ 4 + C (tL ^ 2) * X 1 ^ 4
  have hef : e fL = Polynomial.X ^ 4 + Polynomial.C c := by
    have hC : ∀ r : L, e (C r) = Polynomial.C (C r) := fun r => e.commutes r
    change e (X 0 ^ 4 + C tL * X (Fin.succ 0) ^ 4 + C (tL ^ 2) * X (Fin.succ 1) ^ 4) =
      Polynomial.X ^ 4 + Polynomial.C (C tL * X 0 ^ 4 + C (tL ^ 2) * X 1 ^ 4)
    simp only [map_add, map_mul, map_pow, hC, e, MvPolynomial.finSuccEquiv_X_zero,
      MvPolynomial.finSuccEquiv_X_succ]
    ring
  let p : MvPolynomial (Fin 2) L := X 0 - C ζ * X 1
  let P : Ideal (MvPolynomial (Fin 2) L) := Ideal.span {p}
  have hp_irred : Irreducible p := by
    let e1 := MvPolynomial.finSuccEquiv L 1
    have he1p : e1 p = Polynomial.X - Polynomial.C (C ζ * X 0) := by
      have hC1 : ∀ r : L, e1 (C r) = Polynomial.C (C r) := fun r => e1.commutes r
      change e1 (X 0 - C ζ * X (Fin.succ 0)) = Polynomial.X - Polynomial.C (C ζ * X 0)
      simp only [map_sub, map_mul, hC1, e1, MvPolynomial.finSuccEquiv_X_zero,
        MvPolynomial.finSuccEquiv_X_succ]
    have hirr1 : Irreducible (e1 p) := by
      rw [he1p]
      exact Polynomial.irreducible_X_sub_C _
    exact (MulEquiv.irreducible_iff e1).mp hirr1
  have hp_prime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irred
  have hP_prime : P.IsPrime := (Ideal.span_singleton_prime hp_prime.ne_zero).mpr hp_prime
  let q : MvPolynomial (Fin 2) L :=
    C tL * (X 0 ^ 3 + X 0 ^ 2 * (C ζ * X 1) + X 0 * (C ζ * X 1) ^ 2 + (C ζ * X 1) ^ 3)
  have hc_eq : c = p * q := by
    have hCζ : (C (ζ ^ 4) : MvPolynomial (Fin 2) L) = -C tL := by
      rw [hζ, map_neg]
    have hCζ' : (C ζ : MvPolynomial (Fin 2) L) ^ 4 = -C tL := by
      rw [← map_pow, hCζ]
    have hCt2 : (C (tL ^ 2) : MvPolynomial (Fin 2) L) = C tL * C tL := by
      rw [pow_two, map_mul]
    calc
      c = C tL * X 0 ^ 4 + C tL * C tL * X 1 ^ 4 := by
        dsimp only [c]
        rw [hCt2]
      _ = C tL * (X 0 ^ 4 - (C ζ * X 1) ^ 4) := by
        rw [mul_pow, hCζ']
        ring
      _ = p * q := by
        simp only [p, q]
        ring
  have hc_mem : c ∈ P := by
    rw [Ideal.mem_span_singleton]
    exact ⟨q, hc_eq⟩
  have hc_not_mem2 : c ∉ P ^ 2 := by
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    rintro ⟨r, hr⟩
    have hdiv : p * q = p * (p * r) := by
      calc
        p * q = c := hc_eq.symm
        _ = p ^ 2 * r := hr
        _ = p * (p * r) := by ring
    have hq_eq : q = p * r := mul_left_cancel₀ hp_prime.ne_zero hdiv
    have hev := congr_arg (MvPolynomial.eval ![ζ, 1]) hq_eq
    have hp_ev : MvPolynomial.eval ![ζ, 1] p = 0 := by
      simp [p]
    have hq_ev : MvPolynomial.eval ![ζ, 1] q = 4 * tL * ζ ^ 3 := by
      simp [q]
      ring
    rw [hq_ev, map_mul, hp_ev, zero_mul] at hev
    have hne : (4 : L) * tL * ζ ^ 3 ≠ 0 :=
      mul_ne_zero (mul_ne_zero four_ne_zero_L tL_ne_zero) (pow_ne_zero 3 hζ0)
    exact hne hev
  have hmonic : (e fL).Monic := by
    rw [hef]
    exact Polynomial.monic_X_pow_add_C c (by norm_num)
  have hdeg : (e fL).degree = 4 := by
    rw [hef]
    exact Polynomial.degree_X_pow_add_C (by norm_num) c
  have hef_irred : Irreducible (e fL) := by
    apply Polynomial.irreducible_of_eisenstein_criterion hP_prime
    · rw [hmonic.leadingCoeff]
      exact (Ideal.ne_top_iff_one P).mp hP_prime.ne_top
    · intro n hn
      rw [hdeg] at hn
      have hn4 : n < 4 := WithBot.coe_lt_coe.mp hn
      rw [hef, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C]
      have hne4 : n ≠ 4 := by omega
      simp only [hne4, ↓reduceIte, zero_add]
      by_cases h0 : n = 0
      · subst h0
        simpa using hc_mem
      · simp [h0]
    · rw [hdeg]
      decide
    · rw [hef, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C]
      simpa using hc_not_mem2
    · exact hmonic.isPrimitive
  have hfL_irred : Irreducible fL := (MulEquiv.irreducible_iff e).mp hef_irred
  have hfL_prime : Prime fL := UniqueFactorizationMonoid.irreducible_iff_prime.mp hfL_irred
  exact (Ideal.span_singleton_prime hfL_prime.ne_zero).mpr hfL_prime

lemma pderiv_fL (i : Fin 3) :
    pderiv i fL =
      if i = 0 then 4 * X 0 ^ 3
      else if i = 1 then 4 * C tL * X 1 ^ 3
      else 4 * C (tL ^ 2) * X 2 ^ 3 := by
  fin_cases i
  · simp [fL]
  · simp [fL]
    ring
  · simp [fL]
    ring

lemma smooth_I :
    ∀ x : Fin 3 → L, x ≠ 0 → coordZeros (baseChangeIdeal I) x →
      Module.finrank L (jacobianSpan (baseChangeIdeal I) x) + 2 = 3 := by
  intro x hx_ne hx_zero
  rw [baseChange_I_eq] at hx_zero ⊢
  let v : Fin 3 → L := fun i => eval x (pderiv i fL)
  have hspan : jacobianSpan (Ideal.span {fL}) x = Submodule.span L {v} := by
    apply le_antisymm
    · unfold jacobianSpan
      rw [Submodule.span_le]
      rintro _ ⟨g, hg, rfl⟩
      rw [SetLike.mem_coe, Ideal.mem_span_singleton] at hg
      obtain ⟨h, rfl⟩ := hg
      have hfx : eval x fL = 0 := hx_zero fL (Ideal.subset_span (Set.mem_singleton fL))
      have hgrad : (fun i => eval x (pderiv i (fL * h))) = (eval x h) • v := by
        ext i
        simp only [pderiv_mul, map_add, map_mul, hfx, zero_mul, add_zero, Pi.smul_apply,
          smul_eq_mul, v]
        ring
      dsimp only
      rw [hgrad]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v))
    · rw [Submodule.span_le]
      rintro _ rfl
      apply Submodule.subset_span
      exact ⟨fL, Ideal.subset_span (Set.mem_singleton fL), rfl⟩
  have hv_ne : v ≠ 0 := by
    intro hv0
    apply hx_ne
    ext i
    have hvi : v i = 0 := congr_fun hv0 i
    fin_cases i
    · have h0 : 4 * x 0 ^ 3 = 0 := by simpa [v, pderiv_fL] using hvi
      have h0' : x 0 ^ 3 = 0 := (mul_eq_zero.mp h0).resolve_left four_ne_zero_L
      exact eq_zero_of_pow_eq_zero h0'
    · have h1 : 4 * tL * x 1 ^ 3 = 0 := by simpa [v, pderiv_fL] using hvi
      have h1' : x 1 ^ 3 = 0 :=
        (mul_eq_zero.mp h1).resolve_left (mul_ne_zero four_ne_zero_L tL_ne_zero)
      exact eq_zero_of_pow_eq_zero h1'
    · have h2 : 4 * tL ^ 2 * x 2 ^ 3 = 0 := by simpa [v, pderiv_fL] using hvi
      have h2' : x 2 ^ 3 = 0 :=
        (mul_eq_zero.mp h2).resolve_left
          (mul_ne_zero four_ne_zero_L (pow_ne_zero 2 tL_ne_zero))
      exact eq_zero_of_pow_eq_zero h2'
  rw [hspan, finrank_span_singleton hv_ne]

lemma card_tri (m : ℕ) :
    (Finset.filter (fun p : Fin (m + 1) × Fin (m + 1) => p.1.val + p.2.val ≤ m)
      Finset.univ).card = (m + 1) * (m + 2) / 2 := by
  have h1 : (Finset.filter (fun p : Fin (m + 1) × Fin (m + 1) => p.1.val + p.2.val ≤ m)
      Finset.univ).card =
      ∑ a : Fin (m + 1), (Finset.filter (fun b : Fin (m + 1) => a.val + b.val ≤ m)
        Finset.univ).card := by
    rw [← Finset.univ_product_univ, Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.card_filter]
  rw [h1]
  have h2 : ∀ a : Fin (m + 1),
      (Finset.filter (fun b : Fin (m + 1) => a.val + b.val ≤ m) Finset.univ).card =
      m + 1 - a.val := by
    intro a
    have hbij : (Finset.filter (fun b : Fin (m + 1) => a.val + b.val ≤ m) Finset.univ).card =
        (Finset.range (m + 1 - a.val)).card := by
      refine Finset.card_bij (fun b _ => b.val) ?_ ?_ ?_
      · intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        simp only [Finset.mem_range]
        omega
      · intro b₁ _ b₂ _ h
        exact Fin.ext h
      · intro k hk
        simp only [Finset.mem_range] at hk
        refine ⟨⟨k, by omega⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
    rw [hbij, Finset.card_range]
  simp_rw [h2]
  rw [Fin.sum_univ_eq_sum_range (fun a => m + 1 - a)]
  have hsum : ∀ n : ℕ, 2 * ∑ a ∈ Finset.range (n + 1), (n + 1 - a) = (n + 1) * (n + 2) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero]
      have hshift : ∀ a ∈ Finset.range (k + 1), k + 1 + 1 - (a + 1) = k + 1 - a := by
        intro a _
        omega
      rw [Finset.sum_congr rfl hshift, mul_add, ih]
      ring
  exact Nat.eq_div_of_mul_eq_right (by norm_num) (hsum m)

lemma finrank_homogeneousSubmodule_fin3 {F : Type u} [Field F] (m : ℕ) :
    Module.finrank F (homogeneousSubmodule (Fin 3) F m) = (m + 1) * (m + 2) / 2 := by
  let S : Set (Fin 3 →₀ ℕ) := {d | d.degree = m}
  let T := {p : Fin (m + 1) × Fin (m + 1) // p.1.val + p.2.val ≤ m}
  have hdeg_eq : ∀ d : Fin 3 →₀ ℕ, d.degree = d 0 + d 1 + d 2 := by
    intro d
    change d.sum (fun _ n => n) = d 0 + d 1 + d 2
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    simp [Fin.sum_univ_three]
  let eST : S ≃ T :=
    { toFun := fun ⟨d, hd⟩ =>
        have hsum : d 0 + d 1 + d 2 = m := by rw [← hdeg_eq d]; exact hd
        ⟨(⟨d 0, by omega⟩, ⟨d 1, by omega⟩), by dsimp; omega⟩
      invFun := fun ⟨⟨a, b⟩, hab⟩ =>
        ⟨Finsupp.single 0 a.val + Finsupp.single 1 b.val +
          Finsupp.single 2 (m - a.val - b.val), by
          dsimp only at hab
          simp only [S, Set.mem_ofPred_eq]
          rw [hdeg_eq]
          simp only [Finsupp.add_apply, Finsupp.single_apply]
          have h01 : (0 : Fin 3) ≠ 1 := by decide
          have h02 : (0 : Fin 3) ≠ 2 := by decide
          have h12 : (1 : Fin 3) ≠ 2 := by decide
          simp only [↓reduceIte, h01, h02, h12, h01.symm, h02.symm, h12.symm]
          omega⟩
      left_inv := fun ⟨d, hd⟩ => by
        ext i
        have hsum : d 0 + d 1 + d 2 = m := by rw [← hdeg_eq d]; exact hd
        fin_cases i
        · simp
        · simp
        · simp
          omega
      right_inv := fun ⟨⟨a, b⟩, hab⟩ => by
        ext <;> simp }
  let _ : Fintype S := Fintype.ofEquiv T eST.symm
  have heq : homogeneousSubmodule (Fin 3) F m = AddMonoidAlgebra.supported F F S :=
    homogeneousSubmodule_eq_finsupp_supported (σ := Fin 3) (R := F) m
  let e1 : AddMonoidAlgebra.supported F F S ≃ₗ[F] Finsupp.supported F F S :=
    { toFun := fun ⟨x, hx⟩ => ⟨AddMonoidAlgebra.coeffLinearEquiv F x, hx⟩
      invFun := fun ⟨y, hy⟩ => ⟨(AddMonoidAlgebra.coeffLinearEquiv F).symm y, by
        show AddMonoidAlgebra.coeffLinearEquiv F
            ((AddMonoidAlgebra.coeffLinearEquiv F).symm y) ∈ Finsupp.supported F F S
        simpa using hy⟩
      map_add' := fun _ _ => by ext; simp
      map_smul' := fun _ _ => by ext; simp
      left_inv := fun ⟨x, _⟩ => by ext; simp
      right_inv := fun ⟨y, _⟩ => by ext; simp }
  rw [heq]
  rw [(e1.trans (Finsupp.supportedEquivFinsupp S)).finrank_eq]
  rw [Module.finrank_finsupp_self]
  rw [Fintype.card_congr eST]
  rw [Fintype.card_subtype]
  exact card_tri m

lemma homogeneousComponent_mul_of_isHomogeneous {F : Type u} [Field F]
    {p q : MvPolynomial (Fin 3) F} {b k : ℕ}
    (hq : q.IsHomogeneous b) :
    homogeneousComponent (k + b) (p * q) = homogeneousComponent k p * q := by
  conv_lhs => rw [← sum_homogeneousComponent p]
  rw [Finset.sum_mul, map_sum]
  by_cases hk : k ∈ Finset.range (p.totalDegree + 1)
  · rw [Finset.sum_eq_single k]
    · exact homogeneousComponent_eq_self ((homogeneousComponent_isHomogeneous k p).mul hq)
    · intro i _ hik
      rw [homogeneousComponent_of_mem ((homogeneousComponent_isHomogeneous i p).mul hq),
        if_neg (by omega)]
    · intro h
      exact absurd hk h
  · rw [Finset.sum_eq_zero]
    · have hkgt : p.totalDegree < k := by
        simp only [Finset.mem_range, not_lt] at hk
        omega
      rw [homogeneousComponent_eq_zero k p hkgt, zero_mul]
    · intro i hi
      have hik : k + b ≠ i + b := by
        simp only [Finset.mem_range] at hi hk
        omega
      rw [homogeneousComponent_of_mem ((homogeneousComponent_isHomogeneous i p).mul hq),
        if_neg hik]

lemma isHomogeneous_of_mul_isHomogeneous {F : Type u} [Field F]
    {p q : MvPolynomial (Fin 3) F} {a b : ℕ}
    (hq : q.IsHomogeneous b) (hq0 : q ≠ 0) (hpq : (p * q).IsHomogeneous (a + b)) :
    p.IsHomogeneous a := by
  have hcomp : ∀ k ≠ a, homogeneousComponent k p = 0 := by
    intro k hka
    have h1 : homogeneousComponent (k + b) (p * q) = 0 := by
      rw [homogeneousComponent_of_mem hpq, if_neg (by omega)]
    rw [homogeneousComponent_mul_of_isHomogeneous hq] at h1
    exact (mul_eq_zero.mp h1).resolve_right hq0
  have hp_eq : p = homogeneousComponent a p := by
    conv_lhs => rw [← sum_homogeneousComponent p]
    by_cases ha : a ∈ Finset.range (p.totalDegree + 1)
    · rw [Finset.sum_eq_single a]
      · intro k _ hka
        exact hcomp k hka
      · intro h
        exact absurd ha h
    · rw [Finset.sum_eq_zero]
      · have hagt : p.totalDegree < a := by
          simp only [Finset.mem_range, not_lt] at ha
          omega
        rw [homogeneousComponent_eq_zero a p hagt]
      · intro k hk
        have hka : k ≠ a := by
          simp only [Finset.mem_range] at hk ha
          omega
        exact hcomp k hka
  rw [hp_eq]
  exact homogeneousComponent_isHomogeneous a p

lemma hilbert_quartic {F : Type u} [Field F] (g : MvPolynomial (Fin 3) F)
    (hg : g.IsHomogeneous 4) (hg0 : g ≠ 0) :
    ∃ d gen N : ℕ, 0 < d ∧ 2 ≤ gen ∧ ∀ m ≥ N,
      (hilbertFunction (Ideal.span {g}) m : ℤ) = (d : ℤ) * m + 1 - gen := by
  refine ⟨4, 3, 4, by norm_num, by norm_num, ?_⟩
  intro m hm
  let J : Ideal (MvPolynomial (Fin 3) F) := Ideal.span {g}
  let Sm := homogeneousSubmodule (Fin 3) F m
  let Sm4 := homogeneousSubmodule (Fin 3) F (m - 4)
  let π := (Ideal.Quotient.mkₐ F J).toLinearMap
  let φ : Sm →ₗ[F] (MvPolynomial (Fin 3) F ⧸ J) := π.domRestrict Sm
  have _ : FiniteDimensional F Sm := by
    have hfg := homogeneousSubmodule_fg (σ := Fin 3) (R := F) m
    exact Module.finite_def.mpr ((Submodule.fg_top _).mpr hfg)
  have hrange : LinearMap.range φ = Sm.map π := by
    ext y
    simp [φ, Sm, Submodule.mem_map]
  have hrn : Module.finrank F (Sm.map π) + Module.finrank F (LinearMap.ker φ) =
      Module.finrank F Sm := by
    rw [← hrange]
    exact LinearMap.finrank_range_add_finrank_ker φ
  let mulG : Sm4 →ₗ[F] LinearMap.ker φ :=
    { toFun := fun ⟨h, hh⟩ =>
        ⟨⟨h * g, by
          rw [mem_homogeneousSubmodule] at hh ⊢
          have hadd : m - 4 + 4 = m := Nat.sub_add_cancel hm
          rw [← hadd]
          exact hh.mul hg⟩, by
          change Ideal.Quotient.mk J (h * g) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
          exact ⟨h, mul_comm h g⟩⟩
      map_add' := fun ⟨h₁, _⟩ ⟨h₂, _⟩ => Subtype.ext (Subtype.ext (add_mul h₁ h₂ g))
      map_smul' := fun c ⟨h, _⟩ => Subtype.ext (Subtype.ext (smul_mul_assoc c h g)) }
  have hbij : Function.Bijective mulG := by
    constructor
    · intro ⟨h₁, _⟩ ⟨h₂, _⟩ heq
      have h1 : h₁ * g = h₂ * g := congr_arg (fun x => x.1.1) heq
      exact Subtype.ext (mul_right_cancel₀ hg0 h1)
    · rintro ⟨⟨p, hp⟩, hker⟩
      have hker' : Ideal.Quotient.mk J p = 0 := hker
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hker'
      obtain ⟨h, rfl⟩ := hker'
      rw [mem_homogeneousSubmodule] at hp
      have hadd : m - 4 + 4 = m := Nat.sub_add_cancel hm
      have hh : h.IsHomogeneous (m - 4) := by
        apply isHomogeneous_of_mul_isHomogeneous hg hg0
        rw [hadd, mul_comm]
        exact hp
      refine ⟨⟨h, hh⟩, ?_⟩
      exact Subtype.ext (Subtype.ext (mul_comm h g))
  have hker_eq : Module.finrank F (LinearMap.ker φ) = Module.finrank F Sm4 :=
    (LinearEquiv.ofBijective mulG hbij).finrank_eq.symm
  have hhf : hilbertFunction J m + Module.finrank F Sm4 = Module.finrank F Sm := by
    simpa [hilbertFunction, Sm, π, hker_eq] using hrn
  rw [finrank_homogeneousSubmodule_fin3 m, finrank_homogeneousSubmodule_fin3 (m - 4)] at hhf
  have h1 : 2 ∣ (m + 1) * (m + 2) := (Nat.even_mul_succ_self (m + 1)).two_dvd
  have h2 : 2 ∣ (m - 4 + 1) * (m - 4 + 2) := (Nat.even_mul_succ_self (m - 4 + 1)).two_dvd
  have hmul : 2 * hilbertFunction J m + (m - 4 + 1) * (m - 4 + 2) = (m + 1) * (m + 2) := by
    have := congr_arg (2 * ·) hhf
    rw [mul_add, Nat.mul_div_cancel' h2, Nat.mul_div_cancel' h1] at this
    exact this
  have hnat : hilbertFunction J m = 4 * m - 2 := by
    zify [hm] at hmul
    have h4 : (2 : ℤ) * (hilbertFunction J m : ℤ) = 2 * (4 * (m : ℤ) - 2) := by linarith
    have h5 : (hilbertFunction J m : ℤ) = 4 * (m : ℤ) - 2 := by linarith
    omega
  change (hilbertFunction J m : ℤ) = (4 : ℤ) * m + 1 - 3
  omega

lemma hilbert_I :
    ∃ d g N : ℕ, 0 < d ∧ 2 ≤ g ∧ ∀ m ≥ N,
      (hilbertFunction I.{u} m : ℤ) = (d : ℤ) * m + 1 - g :=
  hilbert_quartic f.{u} f_isHomogeneous f_ne_zero

lemma no_poly_sol : ∀ n : ℕ, ∀ a b c : Polynomial ℂ,
    a.natDegree + b.natDegree + c.natDegree = n →
    (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) →
    a ^ 4 + Polynomial.X * b ^ 4 + Polynomial.X ^ 2 * c ^ 4 ≠ 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a b c hdeg hne hzero
    have hX_ne : (Polynomial.X : Polynomial ℂ) ≠ 0 := Polynomial.X_ne_zero
    have ha0 : a.eval 0 = 0 := by
      have h := congr_arg (Polynomial.eval 0) hzero
      simp at h
      exact h
    have hXa : Polynomial.X ∣ a := by
      rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
      exact ha0
    obtain ⟨a', rfl⟩ := hXa
    have hzero1 : Polynomial.X ^ 3 * a' ^ 4 + b ^ 4 + Polynomial.X * c ^ 4 = 0 := by
      apply mul_left_cancel₀ hX_ne
      calc
        Polynomial.X * (Polynomial.X ^ 3 * a' ^ 4 + b ^ 4 + Polynomial.X * c ^ 4)
            = (Polynomial.X * a') ^ 4 + Polynomial.X * b ^ 4 + Polynomial.X ^ 2 * c ^ 4 := by ring
        _ = 0 := hzero
        _ = Polynomial.X * 0 := by ring
    have hb0 : b.eval 0 = 0 := by
      have h := congr_arg (Polynomial.eval 0) hzero1
      simp at h
      exact h
    have hXb : Polynomial.X ∣ b := by
      rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
      exact hb0
    obtain ⟨b', rfl⟩ := hXb
    have hzero2 : Polynomial.X ^ 2 * a' ^ 4 + Polynomial.X ^ 3 * b' ^ 4 + c ^ 4 = 0 := by
      apply mul_left_cancel₀ hX_ne
      calc
        Polynomial.X * (Polynomial.X ^ 2 * a' ^ 4 + Polynomial.X ^ 3 * b' ^ 4 + c ^ 4)
            = Polynomial.X ^ 3 * a' ^ 4 + (Polynomial.X * b') ^ 4 + Polynomial.X * c ^ 4 := by ring
        _ = 0 := hzero1
        _ = Polynomial.X * 0 := by ring
    have hc0 : c.eval 0 = 0 := by
      have h := congr_arg (Polynomial.eval 0) hzero2
      simp at h
      exact h
    have hXc : Polynomial.X ∣ c := by
      rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
      exact hc0
    obtain ⟨c', rfl⟩ := hXc
    have hzero3 : a' ^ 4 + Polynomial.X * b' ^ 4 + Polynomial.X ^ 2 * c' ^ 4 = 0 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hX_ne)
      calc
        Polynomial.X ^ 2 * (a' ^ 4 + Polynomial.X * b' ^ 4 + Polynomial.X ^ 2 * c' ^ 4)
            = Polynomial.X ^ 2 * a' ^ 4 + Polynomial.X ^ 3 * b' ^ 4 +
              (Polynomial.X * c') ^ 4 := by ring
        _ = 0 := hzero2
        _ = Polynomial.X ^ 2 * 0 := by ring
    have hne' : a' ≠ 0 ∨ b' ≠ 0 ∨ c' ≠ 0 := by
      rcases hne with ha | hb | hc
      · exact Or.inl (right_ne_zero_of_mul ha)
      · exact Or.inr (Or.inl (right_ne_zero_of_mul hb))
      · exact Or.inr (Or.inr (right_ne_zero_of_mul hc))
    have hle : ∀ u : Polynomial ℂ, u.natDegree ≤ (Polynomial.X * u).natDegree := by
      intro u
      by_cases hu : u = 0
      · simp [hu]
      · rw [Polynomial.natDegree_X_mul hu]
        omega
    have hlt : a'.natDegree + b'.natDegree + c'.natDegree < n := by
      rw [← hdeg]
      have ha_le := hle a'
      have hb_le := hle b'
      have hc_le := hle c'
      rcases hne' with ha' | hb' | hc'
      · have := Polynomial.natDegree_X_mul ha'
        omega
      · have := Polynomial.natDegree_X_mul hb'
        omega
      · have := Polynomial.natDegree_X_mul hc'
        omega
    exact ih (a'.natDegree + b'.natDegree + c'.natDegree) hlt a' b' c' rfl hne' hzero3

lemma no_rational_point_I : ¬ ∃ x : Fin 3 → K.{u}, x ≠ 0 ∧ coordZeros I.{u} x := by
  rintro ⟨x, hx_ne, hx_zero⟩
  have hfx : eval x f = 0 := hx_zero f (Ideal.subset_span (Set.mem_singleton f))
  have hxeq_up : x 0 ^ 4 + t * x 1 ^ 4 + t ^ 2 * x 2 ^ 4 = 0 := by
    simpa [f] using hfx
  let y : Fin 3 → RatFunc ℂ := fun i => (x i).down
  have hy_ne : y ≠ 0 := by
    intro hy0
    apply hx_ne
    ext i
    exact congr_fun hy0 i
  have hxeq : y 0 ^ 4 + RatFunc.X * y 1 ^ 4 + RatFunc.X ^ 2 * y 2 ^ 4 = 0 := by
    exact congr_arg ULift.down hxeq_up
  obtain ⟨p0, q0, hq0, hx0⟩ := IsFractionRing.div_surjective (A := Polynomial ℂ) (y 0)
  obtain ⟨p1, q1, hq1, hx1⟩ := IsFractionRing.div_surjective (A := Polynomial ℂ) (y 1)
  obtain ⟨p2, q2, hq2, hx2⟩ := IsFractionRing.div_surjective (A := Polynomial ℂ) (y 2)
  have hq0_ne : q0 ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hq0
  have hq1_ne : q1 ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hq1
  have hq2_ne : q2 ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hq2
  let a : Polynomial ℂ := p0 * q1 * q2
  let b : Polynomial ℂ := p1 * q0 * q2
  let c : Polynomial ℂ := p2 * q0 * q1
  let Q : Polynomial ℂ := q0 * q1 * q2
  have hQ_ne : Q ≠ 0 := mul_ne_zero (mul_ne_zero hq0_ne hq1_ne) hq2_ne
  let ι : Polynomial ℂ →+* RatFunc ℂ := algebraMap (Polynomial ℂ) (RatFunc ℂ)
  have hιq0 : ι q0 ≠ 0 := fun h =>
    hq0_ne (IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ) (h.trans (map_zero ι).symm))
  have hιq1 : ι q1 ≠ 0 := fun h =>
    hq1_ne (IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ) (h.trans (map_zero ι).symm))
  have hιq2 : ι q2 ≠ 0 := fun h =>
    hq2_ne (IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ) (h.trans (map_zero ι).symm))
  have hιQ : ι Q ≠ 0 := fun h =>
    hQ_ne (IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ) (h.trans (map_zero ι).symm))
  have ha_eq : ι a = ι Q * y 0 := by
    rw [← hx0]
    change ι (p0 * q1 * q2) = ι (q0 * q1 * q2) * (ι p0 / ι q0)
    simp only [map_mul]
    field_simp [hιq0]
  have hb_eq : ι b = ι Q * y 1 := by
    rw [← hx1]
    change ι (p1 * q0 * q2) = ι (q0 * q1 * q2) * (ι p1 / ι q1)
    simp only [map_mul]
    field_simp [hιq1]
  have hc_eq : ι c = ι Q * y 2 := by
    rw [← hx2]
    change ι (p2 * q0 * q1) = ι (q0 * q1 * q2) * (ι p2 / ι q2)
    simp only [map_mul]
    field_simp [hιq2]
  have hιX : ι Polynomial.X = RatFunc.X := rfl
  have hpoly_zero : a ^ 4 + Polynomial.X * b ^ 4 + Polynomial.X ^ 2 * c ^ 4 = 0 := by
    apply IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ)
    rw [map_zero, map_add, map_add, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow]
    change ι a ^ 4 + ι Polynomial.X * ι b ^ 4 + ι Polynomial.X ^ 2 * ι c ^ 4 = 0
    rw [ha_eq, hb_eq, hc_eq, hιX]
    calc
      (ι Q * y 0) ^ 4 + RatFunc.X * (ι Q * y 1) ^ 4 + RatFunc.X ^ 2 * (ι Q * y 2) ^ 4
          = ι Q ^ 4 * (y 0 ^ 4 + RatFunc.X * y 1 ^ 4 + RatFunc.X ^ 2 * y 2 ^ 4) := by ring
      _ = ι Q ^ 4 * 0 := by rw [hxeq]
      _ = 0 := by ring
  have hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 := by
    by_contra hall
    push Not at hall
    rcases hall with ⟨ha, hb, hc⟩
    apply hy_ne
    ext i
    fin_cases i
    · have : ι Q * y 0 = 0 := by rw [← ha_eq, ha, map_zero]
      exact (mul_eq_zero.mp this).resolve_left hιQ
    · have : ι Q * y 1 = 0 := by rw [← hb_eq, hb, map_zero]
      exact (mul_eq_zero.mp this).resolve_left hιQ
    · have : ι Q * y 2 = 0 := by rw [← hc_eq, hc, map_zero]
      exact (mul_eq_zero.mp this).resolve_left hιQ
  exact no_poly_sol (a.natDegree + b.natDegree + c.natDegree) a b c rfl hne hpoly_zero

end OMA.P_mo_418665

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_418665.main) := by
  intro hmain
  exact OMA.P_mo_418665.no_rational_point_I
    (hmain OMA.P_mo_418665.K OMA.P_mo_418665.isComplexCurveFunctionField_K
      3 OMA.P_mo_418665.I
      OMA.P_mo_418665.homogeneous_I
      OMA.P_mo_418665.isPrime_baseChange_I
      OMA.P_mo_418665.smooth_I
      OMA.P_mo_418665.hilbert_I)
