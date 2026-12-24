import OMAStatements.S_mo_277473
import Mathlib

open OMA.S_mo_277473

private lemma iota0_monomial (R : Type) [CommRing R] (j : ℕ) (c : R) :
    iota0 R (Polynomial.monomial j c) = AddMonoidAlgebra.single (j : ℤ) c := by
  change Polynomial.toLaurent (Polynomial.monomial j c) = _
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.toLaurent_X,
    LaurentPolynomial.T_pow, mul_one, Polynomial.toLaurent_C,
    ← LaurentPolynomial.single_eq_C_mul_T]

private lemma iota1_monomial (R : Type) [CommRing R] (j : ℕ) (c : R) :
    iota1 R (Polynomial.monomial j c) = AddMonoidAlgebra.single (-(j : ℤ)) c := by
  rw [iota1, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
  simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X,
    LaurentPolynomial.T_pow]
  have : (j : ℤ) * (-1) = -(j : ℤ) := by ring
  rw [this, ← LaurentPolynomial.single_eq_C_mul_T]

private lemma coeff_T_mul_eq (R : Type) [CommRing R] (n : ℤ) (x : LaurentPolynomial R) (r : ℤ) :
    ((LaurentPolynomial.T n : LaurentPolynomial R) * x).coeff r = x.coeff (r - n) := by
  have h1 : (LaurentPolynomial.T n : LaurentPolynomial R) * x =
      AddMonoidAlgebra.single n (1 : R) * x := rfl
  rw [h1, AddMonoidAlgebra.coeff_mul]
  change (AddMonoidAlgebra.single n (1 : R)).coeff.sum
    (fun a₁ b₁ => x.coeff.sum fun a₂ b₂ => if a₁ + a₂ = r then b₁ * b₂ else 0) = x.coeff (r - n)
  rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
  simp only [one_mul, Finsupp.sum]
  by_cases hr : r - n ∈ x.coeff.support
  · rw [Finset.sum_eq_single (r - n)]
    · have : n + (r - n) = r := by omega
      simp [this]
    · intro b _ hbr; rw [if_neg (by omega)]
    · intro h; exact absurd hr h
  · rw [Finset.sum_eq_zero]
    · exact (Finsupp.notMem_support_iff.mp hr).symm
    · intro b hb; rw [if_neg (fun heq => hr (by rwa [show r - n = b by omega]))]

private lemma iota0_coeff (R : Type) [CommRing R] (p : Polynomial R) (r : ℤ) :
    (iota0 R p).coeff r = if 0 ≤ r then p.coeff r.toNat else 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq, Polynomial.coeff_add]
    split_ifs <;> simp
  | monomial j c =>
    rw [iota0_monomial, AddMonoidAlgebra.coeff_single, Polynomial.coeff_monomial, Finsupp.single_apply]
    by_cases hr : 0 ≤ r
    · rw [if_pos hr]
      by_cases hjr : j = r.toNat
      · rw [if_pos (by omega), if_pos hjr]
      · rw [if_neg (by omega), if_neg hjr]
    · rw [if_neg hr, if_neg (by omega)]

private lemma iota1_coeff (R : Type) [CommRing R] (q : Polynomial R) (r : ℤ) :
    (iota1 R q).coeff r = if r ≤ 0 then q.coeff (-r).toNat else 0 := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq, Polynomial.coeff_add]
    split_ifs <;> simp
  | monomial j c =>
    rw [iota1_monomial, AddMonoidAlgebra.coeff_single, Polynomial.coeff_monomial, Finsupp.single_apply]
    by_cases hr : r ≤ 0
    · rw [if_pos hr]
      by_cases hjr : j = (-r).toNat
      · rw [if_pos (by omega), if_pos hjr]
      · rw [if_neg (by omega), if_neg hjr]
    · rw [if_neg hr, if_neg (by omega)]

private lemma cechDiff_coeff (R : Type) [CommRing R] (d : ℤ) (p0 p1 : Polynomial R) (r : ℤ) :
    (cechDiff R d (p0, p1)).coeff r =
      (if 0 ≤ r then p0.coeff r.toNat else 0) -
      (if r ≤ d then p1.coeff (d - r).toNat else 0) := by
  change (iota0 R p0 - LaurentPolynomial.T d * iota1 R p1).coeff r = _
  rw [sub_eq_add_neg, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_neg,
    Finsupp.add_apply, Finsupp.neg_apply, ← sub_eq_add_neg, iota0_coeff, coeff_T_mul_eq, iota1_coeff]
  congr 1
  by_cases h : r ≤ d
  · rw [if_pos (by omega), if_pos h]
    congr 1; omega
  · rw [if_neg (by omega), if_neg h]

private lemma mem_range_cechDiff_iff (R : Type) [CommRing R] (e : ℕ) (he : 1 ≤ e) (x : LaurentPolynomial R) :
    x ∈ LinearMap.range (cechDiff R (-(e : ℤ))) ↔
      ∀ r : ℤ, -(e : ℤ) < r → r < 0 → x.coeff r = 0 := by
  constructor
  · rintro ⟨⟨p0, p1⟩, rfl⟩ r hr1 hr2
    rw [cechDiff_coeff, if_neg (by omega), if_neg (by omega), sub_self]
  · intro hx
    let p0 : Polynomial R := x.coeff.sum fun m c =>
      if 0 ≤ m then Polynomial.monomial m.toNat c else 0
    let p1 : Polynomial R := x.coeff.sum fun m c =>
      if m ≤ -(e : ℤ) then Polynomial.monomial (-(e : ℤ) - m).toNat (-c) else 0
    refine ⟨(p0, p1), AddMonoidAlgebra.coeff_injective (Finsupp.ext fun r => ?_)⟩
    rw [cechDiff_coeff]
    have hp0 : ∀ j : ℕ, p0.coeff j = x.coeff (j : ℤ) := by
      intro j
      change (x.coeff.sum fun m c => if 0 ≤ m then Polynomial.monomial m.toNat c else 0).coeff j = _
      rw [Finsupp.sum, Polynomial.finsetSum_coeff]
      by_cases hmem : (j : ℤ) ∈ x.coeff.support
      · rw [Finset.sum_eq_single (j : ℤ)]
        · rw [if_pos (by omega), Polynomial.coeff_monomial, if_pos (by omega)]
        · intro m _ hmj
          split_ifs with hm
          · rw [Polynomial.coeff_monomial, if_neg (by omega)]
          · simp
        · intro h; exact absurd hmem h
      · rw [Finset.sum_eq_zero]
        · exact (Finsupp.notMem_support_iff.mp hmem).symm
        · intro m hm
          split_ifs with hm0
          · have hne : m.toNat ≠ j := fun heq => hmem (by rwa [show (j : ℤ) = m by omega])
            rw [Polynomial.coeff_monomial, if_neg hne]
          · simp
    have hp1 : ∀ j : ℕ, p1.coeff j = -x.coeff (-(e : ℤ) - (j : ℤ)) := by
      intro j
      change (x.coeff.sum fun m c => if m ≤ -(e : ℤ) then Polynomial.monomial (-(e : ℤ) - m).toNat (-c) else 0).coeff j = _
      rw [Finsupp.sum, Polynomial.finsetSum_coeff]
      by_cases hmem : (-(e : ℤ) - (j : ℤ)) ∈ x.coeff.support
      · rw [Finset.sum_eq_single (-(e : ℤ) - (j : ℤ))]
        · rw [if_pos (by omega), Polynomial.coeff_monomial, if_pos (by omega)]
        · intro m _ hmj
          split_ifs with hm
          · rw [Polynomial.coeff_monomial, if_neg (by omega)]
          · simp
        · intro h; exact absurd hmem h
      · rw [Finset.sum_eq_zero]
        · rw [Finsupp.notMem_support_iff.mp hmem, neg_zero]
        · intro m hm
          split_ifs with hm0
          · have hne : (-(e : ℤ) - m).toNat ≠ j := fun heq => hmem (by rwa [show -(e : ℤ) - (j : ℤ) = m by omega])
            rw [Polynomial.coeff_monomial, if_neg hne]
          · simp
    by_cases hr0 : 0 ≤ r
    · rw [if_pos hr0, if_neg (by omega), sub_zero, hp0 r.toNat, Int.toNat_of_nonneg hr0]
    · by_cases hre : r ≤ -(e : ℤ)
      · rw [if_neg hr0, if_pos hre, zero_sub, hp1 (-(e : ℤ) - r).toNat,
          Int.toNat_of_nonneg (by omega)]
        have : -(e : ℤ) - (-(e : ℤ) - r) = r := by omega
        rw [this, neg_neg]
      · rw [if_neg hr0, if_neg hre, sub_self, hx r (by omega) (by omega)]

private lemma h1_twist_neg_equiv (R : Type) [CommRing R] (e : ℕ) (he : 1 ≤ e) :
    Nonempty (H1Twist R (-(e : ℤ)) ≃ₗ[R] (Fin (e - 1) → R)) := by
  let φ : LaurentPolynomial R →ₗ[R] (Fin (e - 1) → R) :=
    { toFun := fun x j => x.coeff (-((j.1 + 1 : ℕ) : ℤ))
      map_add' := fun x y => funext fun j => by rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; rfl
      map_smul' := fun r x => funext fun j => by
        change (r • x).coeff (-((j.1 + 1 : ℕ) : ℤ)) = r * x.coeff (-((j.1 + 1 : ℕ) : ℤ))
        rw [Algebra.smul_def]
        change (LaurentPolynomial.C r * x).coeff _ = r * x.coeff _
        rw [show (LaurentPolynomial.C r : LaurentPolynomial R) = AddMonoidAlgebra.single 0 r by
          rw [LaurentPolynomial.single_eq_C_mul_T, LaurentPolynomial.T_zero, mul_one]]
        rw [AddMonoidAlgebra.coeff_mul]
        change (AddMonoidAlgebra.single 0 r).coeff.sum
          (fun a₁ b₁ => x.coeff.sum fun a₂ b₂ => if a₁ + a₂ = _ then b₁ * b₂ else 0) = _
        rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
        simp only [zero_add, Finsupp.sum]
        by_cases hr : -((j.1 + 1 : ℕ) : ℤ) ∈ x.coeff.support
        · rw [Finset.sum_eq_single (-((j.1 + 1 : ℕ) : ℤ))]
          · simp
          · intro b _ hb; rw [if_neg hb]
          · intro h; exact absurd hr h
        · rw [Finset.sum_eq_zero]
          · rw [Finsupp.notMem_support_iff.mp hr, mul_zero]
          · intro b hb; rw [if_neg (fun h => hr (by rwa [← h]))] }
  have hker : LinearMap.range (cechDiff R (-(e : ℤ))) ≤ LinearMap.ker φ := by
    intro x hx
    rw [LinearMap.mem_ker]
    ext j
    exact (mem_range_cechDiff_iff R e he x).mp hx _ (by omega) (by omega)
  let ψ : H1Twist R (-(e : ℤ)) →ₗ[R] (Fin (e - 1) → R) := Submodule.liftQ _ φ hker
  have hbij : Function.Bijective ψ := by
    constructor
    · intro x y hxy
      induction x using Submodule.Quotient.induction_on with
      | H a =>
        induction y using Submodule.Quotient.induction_on with
        | H b =>
          rw [Submodule.Quotient.eq]
          rw [mem_range_cechDiff_iff R e he]
          intro r hr1 hr2
          have h0 : φ (a - b) = 0 := by
            have : ψ (Submodule.Quotient.mk a) = ψ (Submodule.Quotient.mk b) := hxy
            change φ a = φ b at this
            rw [map_sub, this, sub_self]
          let j : Fin (e - 1) := ⟨(-r).toNat - 1, by omega⟩
          have hj := congrFun h0 j
          change (a - b).coeff (-((j.1 + 1 : ℕ) : ℤ)) = 0 at hj
          have hreq : -((j.1 + 1 : ℕ) : ℤ) = r := by dsimp [j]; omega
          rwa [hreq] at hj
    · intro v
      let x : LaurentPolynomial R := ∑ j : Fin (e - 1),
        AddMonoidAlgebra.single (-((j.1 + 1 : ℕ) : ℤ)) (v j)
      refine ⟨Submodule.Quotient.mk x, funext fun j => ?_⟩
      change (∑ i : Fin (e - 1), AddMonoidAlgebra.single (-((i.1 + 1 : ℕ) : ℤ)) (v i)).coeff
        (-((j.1 + 1 : ℕ) : ℤ)) = v j
      rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      rw [Finset.sum_eq_single j]
      · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_pos rfl]
      · intro i _ hij
        have hne : -((i.1 + 1 : ℕ) : ℤ) ≠ -((j.1 + 1 : ℕ) : ℤ) := fun heq => hij (Fin.ext (by omega))
        rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg hne]
      · intro h; exact absurd (Finset.mem_univ j) h
  exact ⟨LinearEquiv.ofBijective ψ hbij⟩

theorem OMA.solution : type_of% @OMA.S_mo_277473.main := by
  intro k _ e he
  let R := CoeffRing k e
  have hmonic : (univMonic k e).Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff]
    have hdeg : (univMonic k e).natDegree = e := by
      have hsum_deg : (∑ j : Fin e, Polynomial.monomial j.1 (MvPolynomial.X j.castSucc : R)).natDegree < e := by
        have hle : (∑ j : Fin e, Polynomial.monomial j.1 (MvPolynomial.X j.castSucc : R)).natDegree ≤ e - 1 :=
          Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => by
            have := lt_of_le_of_lt (Polynomial.natDegree_monomial_le (a := (MvPolynomial.X j.castSucc : R))) j.2; omega
        omega
      have hX : ((Polynomial.X : Polynomial R) ^ e).natDegree = e := Polynomial.natDegree_X_pow e
      rw [univMonic, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), hX]
    rw [hdeg, univMonic, Polynomial.coeff_add, Polynomial.coeff_X_pow_self, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_zero]
    · simp
    · intro j _; rw [Polynomial.coeff_monomial, if_neg (Nat.ne_of_lt j.2)]
  have hdeg_monic : (univMonic k e).natDegree = e := by
    have hsum_deg : (∑ j : Fin e, Polynomial.monomial j.1 (MvPolynomial.X j.castSucc : R)).natDegree < e := by
      have hle : (∑ j : Fin e, Polynomial.monomial j.1 (MvPolynomial.X j.castSucc : R)).natDegree ≤ e - 1 :=
        Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => by
          have := lt_of_le_of_lt (Polynomial.natDegree_monomial_le (a := (MvPolynomial.X j.castSucc : R))) j.2; omega
      omega
    rw [univMonic, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [Polynomial.natDegree_X_pow]; exact hsum_deg),
      Polynomial.natDegree_X_pow]
  -- Part 6: UnivAlg k e ≃ₗ[R] (Fin e → R) via modByMonic
  let toVec : Polynomial R →ₗ[R] (Fin e → R) :=
    { toFun := fun p j => (p %ₘ univMonic k e).coeff j.1
      map_add' := fun p q => funext fun j => by simp [Polynomial.add_modByMonic]
      map_smul' := fun r p => funext fun j => by
        simp [Polynomial.smul_modByMonic, Polynomial.coeff_smul] }
  have htoVec_ker : (Ideal.span {univMonic k e}).restrictScalars R ≤ LinearMap.ker toVec := by
    intro p hp
    change p ∈ Ideal.span {univMonic k e} at hp
    rw [Ideal.mem_span_singleton] at hp
    obtain ⟨q, rfl⟩ := hp
    rw [LinearMap.mem_ker]; funext j
    have hm0 : (univMonic k e * q) %ₘ univMonic k e = 0 :=
      (Polynomial.modByMonic_eq_zero_iff_dvd hmonic).mpr (dvd_mul_right _ _)
    show ((univMonic k e * q) %ₘ univMonic k e).coeff j.1 = 0
    rw [hm0, Polynomial.coeff_zero]
  let eUniv_fwd : UnivAlg k e →ₗ[R] (Fin e → R) :=
    Submodule.liftQ ((Ideal.span {univMonic k e}).restrictScalars R) toVec htoVec_ker
  have heUniv_bij : Function.Bijective eUniv_fwd := by
    constructor
    · intro x y hxy
      induction x using Submodule.Quotient.induction_on with
      | H p =>
        induction y using Submodule.Quotient.induction_on with
        | H q =>
          rw [Submodule.Quotient.eq]
          rw [Ideal.mem_span_singleton]
          have hmod0 : (p - q) %ₘ univMonic k e = 0 := by
            apply Polynomial.ext; intro j
            by_cases hj : j < e
            · have := congrFun hxy ⟨j, hj⟩
              change (p %ₘ univMonic k e).coeff j = (q %ₘ univMonic k e).coeff j at this
              rw [Polynomial.sub_modByMonic, Polynomial.coeff_sub, this, sub_self]; simp
            · rw [Polynomial.coeff_zero]
              by_cases h0 : (p - q) %ₘ univMonic k e = 0
              · rw [h0]; simp
              · have hlt := Polynomial.degree_modByMonic_lt (p - q) hmonic
                rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree hmonic.ne_zero,
                  hdeg_monic] at hlt
                have hnat : ((p - q) %ₘ univMonic k e).natDegree < e := WithBot.coe_lt_coe.mp hlt
                exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          refine ⟨(p - q) /ₘ univMonic k e, ?_⟩
          have hdiv := Polynomial.modByMonic_add_div (p - q) (univMonic k e)
          rw [hmod0, zero_add] at hdiv
          exact hdiv.symm
    · intro v
      let p : Polynomial R := ∑ j : Fin e, Polynomial.monomial j.1 (v j)
      have hp_deg : p.degree < (univMonic k e).degree := by
        have hlt : p.natDegree < e := by
          have hle : p.natDegree ≤ e - 1 :=
            Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => by
              have := lt_of_le_of_lt (Polynomial.natDegree_monomial_le (a := v j)) j.2; omega
          omega
        by_cases hp0 : p = 0
        · rw [hp0, Polynomial.degree_zero, Polynomial.degree_eq_natDegree hmonic.ne_zero]
          exact WithBot.bot_lt_coe _
        · rw [Polynomial.degree_eq_natDegree hp0, Polynomial.degree_eq_natDegree hmonic.ne_zero, hdeg_monic]
          exact WithBot.coe_lt_coe.mpr hlt
      refine ⟨Submodule.Quotient.mk p, funext fun j => ?_⟩
      change (p %ₘ univMonic k e).coeff j.1 = v j
      rw [Polynomial.modByMonic_eq_self_iff hmonic |>.mpr hp_deg]
      rw [show p = ∑ i : Fin e, Polynomial.monomial i.1 (v i) from rfl, Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; rw [Polynomial.coeff_monomial, if_neg (fun h => hij (Fin.ext h))]
      · intro h; exact absurd (Finset.mem_univ j) h
  let eUniv : UnivAlg k e ≃ₗ[R] (Fin e → R) := LinearEquiv.ofBijective eUniv_fwd heUniv_bij
  obtain ⟨eH1⟩ := h1_twist_neg_equiv R e he
  refine ⟨?_, ?_, ?_, ?_, ⟨eH1⟩, ⟨eUniv⟩, ?_⟩
  · -- Part 1: Gluing identity iota0 (univPoly0) = T^e * iota1 (univPoly1)
    rw [univPoly0, univPoly1, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [iota0_monomial, iota1_monomial, LaurentPolynomial.single_eq_C_mul_T,
      LaurentPolynomial.single_eq_C_mul_T]
    calc LaurentPolynomial.C (MvPolynomial.X j) * LaurentPolynomial.T (j.1 : ℤ)
        = LaurentPolynomial.C (MvPolynomial.X j) *
            LaurentPolynomial.T ((e : ℤ) + -((e - j.1 : ℕ) : ℤ)) := by
          have hj := j.2
          congr 2; omega
      _ = LaurentPolynomial.T (e : ℤ) *
            (LaurentPolynomial.C (MvPolynomial.X j) * LaurentPolynomial.T (-((e - j.1 : ℕ) : ℤ))) := by
          rw [LaurentPolynomial.T_add]; ring
  · -- Part 2: H0Twist R 0 ≃ₗ[R] R
    let f : R →ₗ[R] H0Twist R 0 :=
      { toFun := fun r => ⟨(Polynomial.C r, Polynomial.C r), by
          rw [H0Twist, LinearMap.mem_ker]
          apply AddMonoidAlgebra.coeff_injective; ext s
          rw [cechDiff_coeff]
          by_cases hs0 : s = 0
          · subst hs0; simp
          · by_cases hs : 0 ≤ s
            · rw [if_pos hs, if_neg (by omega), Polynomial.coeff_C, if_neg (by omega), sub_zero]; simp
            · rw [if_neg hs, if_pos (by omega), Polynomial.coeff_C, if_neg (by omega), zero_sub, neg_zero]; simp⟩
        map_add' := fun a b => Subtype.ext (Prod.ext (map_add _ _ _) (map_add _ _ _))
        map_smul' := fun r a => Subtype.ext (Prod.ext (by simp [Polynomial.smul_eq_C_mul])
          (by simp [Polynomial.smul_eq_C_mul])) }
    have hbij : Function.Bijective f := by
      constructor
      · intro a b hab
        have h1 := congrArg (fun x : H0Twist R 0 => x.val.1.coeff 0) hab
        simpa [f] using h1
      · rintro ⟨⟨p0, p1⟩, hp⟩
        rw [H0Twist, LinearMap.mem_ker] at hp
        have hc : ∀ s : ℤ, (cechDiff R 0 (p0, p1)).coeff s = 0 := fun s => by rw [hp]; simp
        have hp0 : p0 = Polynomial.C (p0.coeff 0) := by
          apply Polynomial.ext; intro j
          by_cases hj : j = 0
          · subst hj; simp
          · have := hc (j : ℤ)
            rw [cechDiff_coeff, if_pos (by omega), if_neg (by omega), sub_zero] at this
            simpa [Polynomial.coeff_C, hj] using this
        have hp1 : p1 = Polynomial.C (p0.coeff 0) := by
          apply Polynomial.ext; intro j
          have := hc (-(j : ℤ))
          rw [cechDiff_coeff] at this
          by_cases hj : j = 0
          · subst hj; simp at this; simpa using (sub_eq_zero.mp this).symm
          · rw [if_neg (by omega), if_pos (by omega), zero_sub, neg_eq_zero] at this
            simpa [Polynomial.coeff_C, hj] using this
        exact ⟨p0.coeff 0, Subtype.ext (Prod.ext hp0.symm hp1.symm)⟩
    exact ⟨(LinearEquiv.ofBijective f hbij).symm⟩
  · -- Part 3: H1Twist R 0 is Subsingleton
    refine ⟨fun x y => ?_⟩
    have hsurj : ∀ z : LaurentPolynomial R, z ∈ LinearMap.range (cechDiff R 0) := by
      intro z
      let p0 : Polynomial R := z.coeff.sum fun m c => if 0 ≤ m then Polynomial.monomial m.toNat c else 0
      let p1 : Polynomial R := z.coeff.sum fun m c => if m < 0 then Polynomial.monomial (-m).toNat (-c) else 0
      refine ⟨(p0, p1), AddMonoidAlgebra.coeff_injective (Finsupp.ext fun s => ?_)⟩
      rw [cechDiff_coeff]
      have hp0 : ∀ j : ℕ, p0.coeff j = z.coeff (j : ℤ) := by
        intro j
        change (z.coeff.sum fun m c => if 0 ≤ m then Polynomial.monomial m.toNat c else 0).coeff j = _
        rw [Finsupp.sum, Polynomial.finsetSum_coeff]
        by_cases hmem : (j : ℤ) ∈ z.coeff.support
        · rw [Finset.sum_eq_single (j : ℤ)]
          · rw [if_pos (by omega), Polynomial.coeff_monomial, if_pos (by omega)]
          · intro m _ hmj; split_ifs with hm
            · rw [Polynomial.coeff_monomial, if_neg (by omega)]
            · simp
          · intro h; exact absurd hmem h
        · rw [Finset.sum_eq_zero]
          · exact (Finsupp.notMem_support_iff.mp hmem).symm
          · intro m hm; split_ifs with hm0
            · have hne : m.toNat ≠ j := fun heq => hmem (by rwa [show (j : ℤ) = m by omega])
              rw [Polynomial.coeff_monomial, if_neg hne]
            · simp
      have hp1 : ∀ j : ℕ, 0 < j → p1.coeff j = -z.coeff (-(j : ℤ)) := by
        intro j hj
        change (z.coeff.sum fun m c => if m < 0 then Polynomial.monomial (-m).toNat (-c) else 0).coeff j = _
        rw [Finsupp.sum, Polynomial.finsetSum_coeff]
        by_cases hmem : (-(j : ℤ)) ∈ z.coeff.support
        · rw [Finset.sum_eq_single (-(j : ℤ))]
          · rw [if_pos (by omega), Polynomial.coeff_monomial, if_pos (by omega)]
          · intro m _ hmj; split_ifs with hm
            · rw [Polynomial.coeff_monomial, if_neg (by omega)]
            · simp
          · intro h; exact absurd hmem h
        · rw [Finset.sum_eq_zero]
          · rw [Finsupp.notMem_support_iff.mp hmem, neg_zero]
          · intro m hm; split_ifs with hm0
            · have hne : (-m).toNat ≠ j := fun heq => hmem (by rwa [show -(j : ℤ) = m by omega])
              rw [Polynomial.coeff_monomial, if_neg hne]
            · simp
      have hp1_0 : p1.coeff 0 = 0 := by
        change (z.coeff.sum fun m c => if m < 0 then Polynomial.monomial (-m).toNat (-c) else 0).coeff 0 = 0
        rw [Finsupp.sum, Polynomial.finsetSum_coeff]
        refine Finset.sum_eq_zero fun m _ => ?_
        split_ifs with hm
        · rw [Polynomial.coeff_monomial, if_neg (by omega)]
        · simp
      by_cases hs0 : 0 ≤ s
      · rw [if_pos hs0]
        by_cases hseq : s = 0
        · subst hseq; simp [hp0 0, hp1_0]
        · rw [if_neg (by omega), sub_zero, hp0 s.toNat, Int.toNat_of_nonneg hs0]
      · rw [if_neg hs0, if_pos (by omega), zero_sub, zero_sub]
        rw [hp1 (-s).toNat (by omega), Int.toNat_of_nonneg (by omega), neg_neg, neg_neg]
    induction x using Submodule.Quotient.induction_on with
    | H a =>
      induction y using Submodule.Quotient.induction_on with
      | H b =>
        rw [Submodule.Quotient.eq]; exact hsurj (a - b)
  · -- Part 4: H0Twist R (-e) is Subsingleton
    refine ⟨fun x y => Subtype.ext ?_⟩
    have hzero : ∀ z : H0Twist R (-(e : ℤ)), z.val = (0, 0) := by
      rintro ⟨⟨p0, p1⟩, hp⟩
      rw [H0Twist, LinearMap.mem_ker] at hp
      have hc : ∀ s : ℤ, (cechDiff R (-(e : ℤ)) (p0, p1)).coeff s = 0 := fun s => by rw [hp]; simp
      have hp0 : p0 = 0 := by
        apply Polynomial.ext; intro j
        have := hc (j : ℤ)
        rw [cechDiff_coeff, if_pos (by omega), if_neg (by omega), sub_zero] at this
        simpa using this
      have hp1 : p1 = 0 := by
        apply Polynomial.ext; intro j
        have := hc (-(e : ℤ) - (j : ℤ))
        rw [cechDiff_coeff, if_neg (by omega), if_pos (by omega), zero_sub, neg_eq_zero] at this
        have heq_j : (-(e : ℤ) - (-(e : ℤ) - (j : ℤ))).toNat = j := by omega
        rw [heq_j] at this
        simpa using this
      exact Prod.ext hp0 hp1
    rw [hzero x, hzero y]
  · -- Part 7: Split short exact sequence 0 -> R -> UnivAlg k e -> H1Twist R (-e) -> 0
    let tail : (Fin e → R) →ₗ[R] (Fin (e - 1) → R) :=
      { toFun := fun v j => v ⟨j.1 + 1, by omega⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let liftTail : (Fin (e - 1) → R) →ₗ[R] (Fin e → R) :=
      { toFun := fun w i => if h : 0 < i.1 then w ⟨i.1 - 1, by omega⟩ else 0
        map_add' := fun a b => funext fun i => by dsimp; split_ifs <;> simp
        map_smul' := fun r a => funext fun i => by dsimp; split_ifs <;> simp }
    let π : UnivAlg k e →ₗ[R] H1Twist R (-(e : ℤ)) := eH1.symm.toLinearMap.comp (tail.comp eUniv.toLinearMap)
    let σ : H1Twist R (-(e : ℤ)) →ₗ[R] UnivAlg k e := eUniv.symm.toLinearMap.comp (liftTail.comp eH1.toLinearMap)
    have hconst : ∀ r : R, eUniv (Algebra.linearMap R (UnivAlg k e) r) = fun i => if i.1 = 0 then r else 0 := by
      intro r
      have hdegC : (Polynomial.C r : Polynomial R).degree < (univMonic k e).degree := by
        rw [Polynomial.degree_eq_natDegree hmonic.ne_zero, hdeg_monic]
        exact lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr he)
      funext i
      have happ : eUniv (Algebra.linearMap R (UnivAlg k e) r) = toVec (Polynomial.C r) := rfl
      have hmod : Polynomial.C r %ₘ univMonic k e = Polynomial.C r :=
        (Polynomial.modByMonic_eq_self_iff hmonic).mpr hdegC
      change (toVec (Polynomial.C r)) i = _
      dsimp only [toVec, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hmod, Polynomial.coeff_C]
    refine ⟨π, ?_, ?_, ?_, σ, ?_⟩
    · intro y
      refine ⟨σ y, ?_⟩
      change eH1.symm (tail (eUniv (eUniv.symm (liftTail (eH1 y))))) = y
      rw [eUniv.apply_symm_apply]
      have : tail (liftTail (eH1 y)) = eH1 y := by ext j; simp [tail, liftTail]
      rw [this, eH1.symm_apply_apply]
    · intro x
      constructor
      · intro hx
        have ht0 : tail (eUniv x) = 0 := by
          have := congrArg eH1 hx
          simpa [π] using this
        refine ⟨eUniv x ⟨0, by omega⟩, ?_⟩
        apply eUniv.injective
        rw [hconst]
        funext i
        by_cases hi : i.1 = 0
        · rw [if_pos hi]; exact congrArg (eUniv x) (Fin.ext hi.symm)
        · rw [if_neg hi]
          have := congrFun ht0 ⟨i.1 - 1, by omega⟩
          change eUniv x ⟨i.1 - 1 + 1, _⟩ = 0 at this
          have hfin : (⟨i.1 - 1 + 1, by have := i.2; omega⟩ : Fin e) = i := Fin.ext (by dsimp; omega)
          rw [hfin] at this; exact this.symm
      · rintro ⟨r, rfl⟩
        change eH1.symm (tail (eUniv (Algebra.linearMap R (UnivAlg k e) r))) = 0
        rw [hconst]
        have : tail (fun i : Fin e => if i.1 = 0 then r else 0) = 0 := by ext j; simp [tail]
        rw [this, map_zero]
    · intro a b hab
      have := congrFun (congrArg eUniv hab) ⟨0, by omega⟩
      rw [hconst, hconst] at this
      simpa using this
    · apply LinearMap.ext; intro y
      change eH1.symm (tail (eUniv (eUniv.symm (liftTail (eH1 y))))) = y
      rw [eUniv.apply_symm_apply]
      have : tail (liftTail (eH1 y)) = eH1 y := by ext j; simp [tail, liftTail]
      rw [this, eH1.symm_apply_apply]
