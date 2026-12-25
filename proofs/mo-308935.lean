import OMAStatements.S_mo_308935
import Mathlib

open MvPolynomial OMA.S_mo_308935

/-- If every monomial in F has total degree >= 2, then the ideal (X 0, X 1) in
K[a, b, u, v] / (F) is not principal. -/
private lemma diag_not_principal_of_deg_ge2 {K : Type} [Field K]
    (F : MvPolynomial (Fin 4) K)
    (hF : ∀ d : Fin 4 →₀ ℕ, d.degree < 2 → MvPolynomial.coeff d F = 0)
    (f : MvPolynomial (Fin 4) K ⧸ Ideal.span {F}) :
    diagIdeal K F ≠ Ideal.span {f} := by
  intro heq
  have hmul_lt2 : ∀ h : MvPolynomial (Fin 4) K, ∀ d : Fin 4 →₀ ℕ, d.degree < 2 →
      MvPolynomial.coeff d (h * F) = 0 := by
    intro h d hd
    rw [MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hsum : x.1.degree + x.2.degree = d.degree := by
      rw [← map_add, Finset.HasAntidiagonal.mem_antidiagonal.mp hx]
    rw [hF x.2 (by omega), mul_zero]
  have hdeg1_mul : ∀ (p q : MvPolynomial (Fin 4) K) (i : Fin 4),
      MvPolynomial.coeff 0 q = 0 →
      MvPolynomial.coeff (Finsupp.single i 1) (p * q) =
        MvPolynomial.coeff 0 p * MvPolynomial.coeff (Finsupp.single i 1) q := by
    intro p q i hq0
    rw [MvPolynomial.coeff_mul]
    have hmem : ((0 : Fin 4 →₀ ℕ), Finsupp.single i 1) ∈
        Finset.HasAntidiagonal.antidiagonal (Finsupp.single i 1) := by
      rw [Finset.HasAntidiagonal.mem_antidiagonal, zero_add]
    rw [Finset.sum_eq_single ((0 : Fin 4 →₀ ℕ), Finsupp.single i 1)]
    · intro x hx hne
      have hsum : x.1.degree + x.2.degree = 1 := by
        rw [← map_add, Finset.HasAntidiagonal.mem_antidiagonal.mp hx, Finsupp.degree_single]
      by_cases hx2 : x.2.degree = 0
      · have hx2z : x.2 = 0 := by
          ext j; have : x.2 j ≤ x.2.degree := by
            rw [Finsupp.degree_eq_sum]
            exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
          rw [Finsupp.zero_apply]; omega
        rw [hx2z, hq0, mul_zero]
      · have hx1z : x.1 = 0 := by
          ext j; have : x.1 j ≤ x.1.degree := by
            rw [Finsupp.degree_eq_sum]
            exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
          rw [Finsupp.zero_apply]; omega
        have hx2eq : x.2 = Finsupp.single i 1 := by
          have := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
          rwa [hx1z, zero_add] at this
        exact absurd (Prod.ext hx1z hx2eq) hne
    · intro h; exact absurd hmem h
  -- Lift f and extract constant term 0
  obtain ⟨fl, rfl⟩ := Ideal.Quotient.mk_surjective f
  have hf_mem : Ideal.Quotient.mk (Ideal.span {F}) fl ∈ diagIdeal K F := by
    rw [heq]; exact Ideal.subset_span rfl
  have hf0 : MvPolynomial.coeff 0 fl = 0 := by
    have hev : MvPolynomial.constantCoeff F = 0 := by
      change MvPolynomial.coeff 0 F = 0
      exact hF 0 (by simp)
    have hkill : ∀ q : MvPolynomial (Fin 4) K ⧸ Ideal.span {F},
        q ∈ diagIdeal K F → ∀ ql : MvPolynomial (Fin 4) K,
        Ideal.Quotient.mk (Ideal.span {F}) ql = q →
        MvPolynomial.constantCoeff ql = 0 := by
      intro q hq
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hq
      · rintro _ (rfl | rfl) ql hql
        · have hsub : ql - X 0 ∈ Ideal.span {F} := Ideal.Quotient.eq.mp hql
          obtain ⟨h, hh⟩ := Ideal.mem_span_singleton.mp hsub
          have := congrArg (MvPolynomial.constantCoeff (R := K) (σ := Fin 4)) hh
          rw [map_sub, map_mul, hev, zero_mul, MvPolynomial.constantCoeff_X, sub_zero] at this
          exact this
        · have hsub : ql - X 1 ∈ Ideal.span {F} := Ideal.Quotient.eq.mp hql
          obtain ⟨h, hh⟩ := Ideal.mem_span_singleton.mp hsub
          have := congrArg (MvPolynomial.constantCoeff (R := K) (σ := Fin 4)) hh
          rw [map_sub, map_mul, hev, zero_mul, MvPolynomial.constantCoeff_X, sub_zero] at this
          exact this
      · intro ql hql
        obtain ⟨h, hh⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hql)
        have := congrArg (MvPolynomial.constantCoeff (R := K) (σ := Fin 4)) hh
        rw [map_mul, hev, zero_mul] at this
        exact this
      · intro a b _ _ ha hb ql hql
        obtain ⟨al, rfl⟩ := Ideal.Quotient.mk_surjective a
        obtain ⟨bl, rfl⟩ := Ideal.Quotient.mk_surjective b
        have hsub : ql - (al + bl) ∈ Ideal.span {F} := Ideal.Quotient.eq.mp hql
        obtain ⟨h, hh⟩ := Ideal.mem_span_singleton.mp hsub
        have := congrArg (MvPolynomial.constantCoeff (R := K) (σ := Fin 4)) hh
        rw [map_sub, map_add, map_mul, hev, zero_mul, ha al rfl, hb bl rfl, add_zero, sub_zero] at this
        exact this
      · intro r a _ ha ql hql
        obtain ⟨rl, rfl⟩ := Ideal.Quotient.mk_surjective r
        obtain ⟨al, rfl⟩ := Ideal.Quotient.mk_surjective a
        have hsub : ql - rl * al ∈ Ideal.span {F} := Ideal.Quotient.eq.mp hql
        obtain ⟨h, hh⟩ := Ideal.mem_span_singleton.mp hsub
        have := congrArg (MvPolynomial.constantCoeff (R := K) (σ := Fin 4)) hh
        rw [map_sub, map_mul, map_mul, hev, zero_mul, ha al rfl, mul_zero, sub_zero] at this
        exact this
    exact hkill _ hf_mem fl rfl
  -- Express X 0 and X 1 as multiples of f
  have hX0 : Ideal.Quotient.mk (Ideal.span {F}) (X 0) ∈ Ideal.span {Ideal.Quotient.mk _ fl} := by
    rw [← heq]; exact Ideal.subset_span (Set.mem_insert _ _)
  have hX1 : Ideal.Quotient.mk (Ideal.span {F}) (X 1) ∈ Ideal.span {Ideal.Quotient.mk _ fl} := by
    rw [← heq]; exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  obtain ⟨p, hp⟩ := Ideal.mem_span_singleton.mp hX0
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hX1
  obtain ⟨pl, rfl⟩ := Ideal.Quotient.mk_surjective p
  obtain ⟨ql, rfl⟩ := Ideal.Quotient.mk_surjective q
  obtain ⟨h1, hh1⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hp)
  obtain ⟨h2, hh2⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hq)
  -- hh1 : X 0 - fl * pl = F * h1  (after ring: X 0 = pl * fl + h1 * F)
  have e0 : X (0 : Fin 4) = pl * fl + h1 * F := by linear_combination hh1
  have e1 : X (1 : Fin 4) = ql * fl + h2 * F := by linear_combination hh2
  have c00 := congrArg (MvPolynomial.coeff (Finsupp.single (0 : Fin 4) 1)) e0
  have c01 := congrArg (MvPolynomial.coeff (Finsupp.single (1 : Fin 4) 1)) e0
  have c10 := congrArg (MvPolynomial.coeff (Finsupp.single (0 : Fin 4) 1)) e1
  have c11 := congrArg (MvPolynomial.coeff (Finsupp.single (1 : Fin 4) 1)) e1
  rw [MvPolynomial.coeff_add, hdeg1_mul pl fl 0 hf0, hmul_lt2 h1 _ (by rw [Finsupp.degree_single]; omega), add_zero] at c00
  rw [MvPolynomial.coeff_add, hdeg1_mul pl fl 1 hf0, hmul_lt2 h1 _ (by rw [Finsupp.degree_single]; omega), add_zero] at c01
  rw [MvPolynomial.coeff_add, hdeg1_mul ql fl 0 hf0, hmul_lt2 h2 _ (by rw [Finsupp.degree_single]; omega), add_zero] at c10
  rw [MvPolynomial.coeff_add, hdeg1_mul ql fl 1 hf0, hmul_lt2 h2 _ (by rw [Finsupp.degree_single]; omega), add_zero] at c11
  simp [MvPolynomial.coeff_X] at c00 c01 c10 c11
  have hdet : MvPolynomial.coeff 0 pl * MvPolynomial.coeff (Finsupp.single 0 1) fl *
      (MvPolynomial.coeff 0 ql * MvPolynomial.coeff (Finsupp.single 1 1) fl) =
      MvPolynomial.coeff 0 pl * MvPolynomial.coeff (Finsupp.single 1 1) fl *
      (MvPolynomial.coeff 0 ql * MvPolynomial.coeff (Finsupp.single 0 1) fl) := by ring
  rw [← c00, ← c11, ← c01, ← c10] at hdet
  have h01 : Finsupp.single (0 : Fin 4) 1 ≠ Finsupp.single (1 : Fin 4) 1 := by
    intro h; have := congrArg (fun f : Fin 4 →₀ ℕ => f 0) h; simp at this
  rw [if_neg h01.symm, mul_one, mul_zero] at hdet
  exact one_ne_zero hdet

private lemma coeff_X_mul_X_lt2 {K : Type} [Field K] (i j : Fin 4)
    (d : Fin 4 →₀ ℕ) (hd : d.degree < 2) :
    MvPolynomial.coeff d (X i * X j : MvPolynomial (Fin 4) K) = 0 := by
  rw [show (X i * X j : MvPolynomial (Fin 4) K) =
      MvPolynomial.monomial (Finsupp.single i 1 + Finsupp.single j 1) 1 by
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul],
    MvPolynomial.coeff_monomial, if_neg]
  intro h; subst h; rw [map_add, Finsupp.degree_single, Finsupp.degree_single] at hd; omega

private lemma coeff_X_mul_X_mul_lt2 {K : Type} [Field K] (p : MvPolynomial (Fin 4) K) (i j : Fin 4)
    (d : Fin 4 →₀ ℕ) (hd : d.degree < 2) :
    MvPolynomial.coeff d (p * (X i * X j)) = 0 := by
  rw [MvPolynomial.coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hsum : x.1.degree + x.2.degree = d.degree := by
    rw [← map_add, Finset.HasAntidiagonal.mem_antidiagonal.mp hx]
  rw [coeff_X_mul_X_lt2 i j x.2 (by omega), mul_zero]

theorem OMA.solution : type_of% @OMA.S_mo_308935.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K _
    refine ⟨fun a b u v => by ring, fun f => diag_not_principal_of_deg_ge2 _ ?_ f⟩
    intro d hd
    unfold conifoldPoly
    rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add, coeff_X_mul_X_lt2 0 3 d hd, coeff_X_mul_X_lt2 1 2 d hd,
      coeff_X_mul_X_lt2 0 1 d hd]
    ring
  · intro K _
    refine ⟨fun a b u v => by ring, fun f => diag_not_principal_of_deg_ge2 _ ?_ f⟩
    intro d hd
    unfold cuspProdPoly
    have h1 : MvPolynomial.coeff d (X (1 : Fin 4) ^ 2 : MvPolynomial (Fin 4) K) = 0 := by
      rw [pow_two]; exact coeff_X_mul_X_lt2 1 1 d hd
    have h2 : MvPolynomial.coeff d ((2 : MvPolynomial (Fin 4) K) * X 3 * X 1) = 0 := by
      rw [mul_assoc]; exact coeff_X_mul_X_mul_lt2 2 3 1 d hd
    have h3 : MvPolynomial.coeff d (X (0 : Fin 4) ^ 3 : MvPolynomial (Fin 4) K) = 0 := by
      rw [show (X (0 : Fin 4) : MvPolynomial (Fin 4) K) ^ 3 = X 0 * (X 0 * X 0) by ring]
      exact coeff_X_mul_X_mul_lt2 (X 0) 0 0 d hd
    have h4 : MvPolynomial.coeff d ((3 : MvPolynomial (Fin 4) K) * X 2 ^ 2 * X 0) = 0 := by
      rw [show (3 : MvPolynomial (Fin 4) K) * X 2 ^ 2 * X 0 = (3 * X 2) * (X 2 * X 0) by ring]
      exact coeff_X_mul_X_mul_lt2 (3 * X 2) 2 0 d hd
    have h5 : MvPolynomial.coeff d ((3 : MvPolynomial (Fin 4) K) * X 2 * X 0 ^ 2) = 0 := by
      rw [show (3 : MvPolynomial (Fin 4) K) * X 2 * X 0 ^ 2 = (3 * X 2) * (X 0 * X 0) by ring]
      exact coeff_X_mul_X_mul_lt2 (3 * X 2) 0 0 d hd
    simp only [MvPolynomial.coeff_sub, MvPolynomial.coeff_add, h1, h2, h3, h4, h5]
    ring
  · intro K _ a b hne
    exact ⟨fun h => (mul_eq_zero.mp h).resolve_right hne, fun h => by rw [h, zero_mul]⟩
  · intro c1X c1B DeltaSq h1 h2; linarith
  · intro D c1; constructor <;> intro h <;> linarith
  · intro g; exact ⟨fun h => by omega, fun h => by omega⟩
