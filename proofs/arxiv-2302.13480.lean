import OMAStatements.S_arxiv_2302_13480
import Mathlib

-- Credit: @AbelCz

open OMA.S_arxiv_2302_13480 SkewPolynomial

section aux
variable {K : Type} [Field K] [MulSemiringAction (Multiplicative ℕ) (Polynomial K)]

lemma coeff_C_mul' (a : Polynomial K) (P : Twisted K) (n : ℕ) :
    coeff (SkewPolynomial.C a * P) n = a * coeff P n := by
  induction P using SkewPolynomial.induction with
  | h0 => simp
  | ha m r q _ _ ih =>
    rw [mul_add, coeff_add, coeff_add, ih, C_mul_monomial, coeff_monomial, coeff_monomial]
    split_ifs <;> simp [mul_add]

lemma degreeLE_C_mul (a : Polynomial K) {Q : Twisted K} {d : ℕ} (h : DegreeLE Q d) :
    DegreeLE (SkewPolynomial.C a * Q) d := fun j hj => by
  rw [coeff_C_mul', h j hj, mul_zero]

lemma degreeLE_add {Q R : Twisted K} {d : ℕ} (h : DegreeLE Q d) (h' : DegreeLE R d) :
    DegreeLE (Q + R) d := fun j hj => by
  rw [coeff_add, h j hj, h' j hj, add_zero]

lemma degreeLE_sub {Q R : Twisted K} {d : ℕ} (h : DegreeLE Q d) (h' : DegreeLE R d) :
    DegreeLE (Q - R) d := fun j hj => by
  rw [coeff_sub, h j hj, h' j hj, sub_zero]

end aux

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_13480.main := by
  intro K _ _ J hJ
  classical
  have hex : ∃ d, ∃ Q ∈ J, Q ≠ 0 ∧ DegreeLE Q d := by
    obtain ⟨Q, hQ, hQ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
    refine ⟨Q.support.sup id, Q, hQ, hQ0, fun j hj => ?_⟩
    by_contra hne
    have : j ∈ Q.support := mem_support_iff.2 hne
    have := Finset.le_sup (f := id) this
    simp at this; omega
  set d := Nat.find hex with hd
  obtain ⟨Q0, hQ0J, hQ0ne, hQ0d⟩ := Nat.find_spec hex
  have hmin : ∀ e < d, ∀ Q ∈ J, DegreeLE Q e → Q = 0 := by
    intro e he Q hQ hQe
    by_contra hne
    exact Nat.find_min hex he ⟨Q, hQ, hne, hQe⟩
  -- zero coefficient at d means zero
  have hlc : ∀ Q ∈ J, DegreeLE Q d → coeff Q d = 0 → Q = 0 := by
    intro Q hQ hQd hc
    rcases Nat.eq_zero_or_pos d with h0 | hpos
    · apply SkewPolynomial.ext
      intro j
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · rw [← h0]; exact hc
      · exact hQd j (by omega)
    · apply hmin (d - 1) (by omega) Q hQ
      intro j hj
      by_cases hjd : j = d
      · subst hjd; exact hc
      · exact hQd j (by omega)
  let I : Ideal (Polynomial K) :=
    { carrier := {c | ∃ Q ∈ J, DegreeLE Q d ∧ coeff Q d = c}
      add_mem' := by
        rintro _ _ ⟨Q, hQ, hQd, rfl⟩ ⟨R, hR, hRd, rfl⟩
        exact ⟨Q + R, J.add_mem hQ hR, degreeLE_add hQd hRd, coeff_add _ _ _⟩
      zero_mem' := ⟨0, J.zero_mem, fun j _ => coeff_zero j, coeff_zero d⟩
      smul_mem' := by
        rintro a _ ⟨Q, hQ, hQd, rfl⟩
        exact ⟨SkewPolynomial.C a * Q, J.mul_mem_left _ hQ, degreeLE_C_mul a hQd,
          coeff_C_mul' a Q d⟩ }
  obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal I).principal
  have hgI : g ∈ I := by
    have : g ∈ Submodule.span (Polynomial K) {g} := Submodule.mem_span_singleton_self g
    rw [← hg] at this; exact this
  obtain ⟨P, hPJ, hPd, hPg⟩ := hgI
  have hg0 : g ≠ 0 := by
    intro h0
    have hQ0c : coeff Q0 d ∈ I := ⟨Q0, hQ0J, hQ0d, rfl⟩
    rw [hg, h0] at hQ0c
    simp at hQ0c
    exact hQ0ne (hlc Q0 hQ0J hQ0d hQ0c)
  have hgen : ∀ Q ∈ J, DegreeLE Q d → ∃ a : Polynomial K, Q = SkewPolynomial.C a * P := by
    intro Q hQ hQd
    have hc : coeff Q d ∈ I := ⟨Q, hQ, hQd, rfl⟩
    rw [hg, Submodule.mem_span_singleton] at hc
    obtain ⟨a, ha⟩ := hc
    refine ⟨a, ?_⟩
    have hR : Q - SkewPolynomial.C a * P = 0 := by
      apply hlc
      · exact J.sub_mem hQ (J.mul_mem_left _ hPJ)
      · exact degreeLE_sub hQd (degreeLE_C_mul a hPd)
      · rw [coeff_sub, coeff_C_mul', hPg, ← ha]
        simp [smul_eq_mul]
    exact sub_eq_zero.1 hR
  have hP : IsLowestGenerator J d P := by
    refine ⟨hPJ, ?_, hPd, hmin, hgen⟩
    rw [hPg]; exact hg0
  refine ⟨d, P, hP, ?_⟩
  intro e Q hQ
  obtain ⟨hQJ, hQc, hQd, hQmin, hQgen⟩ := hQ
  have hed : e = d := by
    rcases lt_trichotomy e d with h | h | h
    · exfalso
      have := hmin e h Q hQJ hQd
      rw [this] at hQc; simp at hQc
    · exact h
    · exfalso
      have := hQmin d h P hPJ hPd
      have hPc := hP.2.1
      rw [this] at hPc; simp at hPc
  subst hed
  refine ⟨rfl, ?_⟩
  obtain ⟨a, ha⟩ := hgen Q hQJ hQd
  obtain ⟨b, hb⟩ := hQgen P hPJ hPd
  have hab : a * b = 1 := by
    have h1 := coeff_C_mul' a P d
    rw [← ha] at h1
    have h2 := coeff_C_mul' b Q d
    rw [← hb] at h2
    rw [h2] at h1
    apply mul_right_cancel₀ hQc
    rw [one_mul, mul_assoc]
    exact h1.symm
  obtain ⟨r, hr, hrC⟩ := Polynomial.isUnit_iff.1 (IsUnit.of_mul_eq_one b hab)
  exact ⟨hr.unit, by rw [ha, ← hrC]; rfl⟩
