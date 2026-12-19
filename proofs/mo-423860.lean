import OMAStatements.S_mo_423860
import Mathlib.Algebra.Polynomial.OfFn

open OMA.S_mo_423860
open Mo423860 Polynomial
open scoped BigOperators InnerProductSpace

namespace OMA.P_mo_423860

noncomputable def p {d : ℕ} (u : Exponents d) : Polynomial ℂ :=
  X ^ u.a * (X + 1) ^ u.c

noncomputable def q {d : ℕ} (u : Exponents d) : Polynomial ℂ :=
  X ^ u.b * (X + 1) ^ u.c

lemma deg_p {d : ℕ} (u : Exponents d) : (p u).natDegree ≤ d := by
  have h := u.total
  have hd : ((X + 1 : Polynomial ℂ) ^ u.c).natDegree ≤ u.c := by
    have hdeg : (X + 1 : Polynomial ℂ).natDegree ≤ 1 := by
      simpa using (natDegree_X_add_C (1 : ℂ)).le
    simpa using natDegree_pow_le_of_le u.c hdeg
  exact natDegree_mul_le.trans (by rw [natDegree_X_pow]; omega)

lemma eval_binary {d : ℕ} (u : Exponents d) :
    MvPolynomial.aeval ![(X : Polynomial ℂ), 1] (binary u) = p u := by
  simp [binary, p]

lemma homog_p {d : ℕ} (u : Exponents d) : (p u).homogenize d = binary u := by
  apply homogenize_eq_of_isHomogeneous
  · unfold binary
    have hh := ((MvPolynomial.isHomogeneous_X_pow (R := ℂ) (0 : Fin 2) u.a).mul
      (MvPolynomial.isHomogeneous_X_pow (R := ℂ) (1 : Fin 2) u.b)).mul
      (by simpa using ((MvPolynomial.isHomogeneous_X ℂ (0 : Fin 2)).add
        (MvPolynomial.isHomogeneous_X ℂ (1 : Fin 2))).pow u.c)
    simpa only [u.total] using hh
  · exact eval_binary u

noncomputable def vec {d : ℕ} (u : Exponents d) : EuclideanSpace ℂ (Fin (d+1)) :=
  (EuclideanSpace.equiv (Fin (d+1)) ℂ).symm (toFn (d+1) (p u))

lemma vec_coeff {d : ℕ} (u : Exponents d) (i : Fin (d+1)) :
    vec u i = (p u).coeff i := rfl

lemma indep_iff {d : ℕ} (t : Finset (Exponents d)) :
    LinearIndependent ℂ (fun i : t => vec i.val) ↔
      LinearIndependent ℂ (fun i : t => binary i.val) := by
  classical
  let F : MvPolynomial (Fin 2) ℂ →ₗ[ℂ] EuclideanSpace ℂ (Fin (d+1)) :=
    (EuclideanSpace.equiv (Fin (d+1)) ℂ).symm.toLinearMap.comp
      ((toFn (d+1)).comp (MvPolynomial.aeval ![(X : Polynomial ℂ), 1]).toLinearMap)
  let G : EuclideanSpace ℂ (Fin (d+1)) →ₗ[ℂ] MvPolynomial (Fin 2) ℂ :=
    (homogenizeLM d).comp ((ofFn (d+1)).comp
      (EuclideanSpace.equiv (Fin (d+1)) ℂ).toLinearMap)
  have hF : F ∘ (fun i : t => binary i.val) = fun i : t => vec i.val := by
    funext i
    simp [F, vec, eval_binary]
  have hG : G ∘ (fun i : t => vec i.val) = fun i : t => binary i.val := by
    funext i
    change (ofFn (d+1) ((EuclideanSpace.equiv (Fin (d+1)) ℂ)
      ((EuclideanSpace.equiv (Fin (d+1)) ℂ).symm (toFn (d+1) (p i.val))))).homogenize d = _
    rw [ContinuousLinearEquiv.apply_symm_apply,
      ofFn_comp_toFn_eq_id_of_natDegree_lt (Nat.lt_succ_of_le (deg_p i.val)), homog_p]
  exact ⟨fun h => LinearIndependent.of_comp F (hF.symm ▸ h),
    fun h => LinearIndependent.of_comp G (hG.symm ▸ h)⟩

lemma reflected {d : ℕ} (u : Exponents d) (k : ℕ) (hk : k ≤ d) :
    (p u).coeff k = (q u).coeff (d-k) := by
  have h := u.total
  simp only [p, q, coeff_X_pow_mul', coeff_X_add_one_pow]
  split_ifs with ha hb hb
  · have h₁ : k-u.a ≤ u.c := by omega
    rw [show d-k-u.b = u.c-(k-u.a) by omega, Nat.choose_symm h₁]
  · rw [Nat.choose_eq_zero_of_lt (show u.c < k-u.a by omega)]
    simp
  · rw [Nat.choose_eq_zero_of_lt (show u.c < d-k-u.b by omega)]
    simp
  · rfl

lemma coeff_real {d : ℕ} (u : Exponents d) (k : ℕ) :
    star ((p u).coeff k) = (p u).coeff k := by
  simp only [p, coeff_X_pow_mul', coeff_X_add_one_pow]
  split_ifs <;> simp

lemma gram_entry {d : ℕ} (u v : Exponents d) :
    inner ℂ (vec u) (vec v) = (decorationCount u v : ℂ) := by
  rw [PiLp.inner_apply]
  simp only [vec_coeff, RCLike.inner_apply', starRingEnd_apply, coeff_real]
  rw [Fin.sum_univ_eq_sum_range (fun k => (p u).coeff k * (p v).coeff k)]
  have hsum : (∑ k ∈ Finset.range (d+1), (p u).coeff k * (p v).coeff k) =
      (p u * q v).coeff d := by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply Finset.sum_congr rfl
    intro k hk
    rw [reflected v k (by simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
  rw [hsum]
  unfold p q decorationCount
  rw [mul_mul_mul_comm, ← pow_add, ← pow_add, coeff_X_pow_mul', coeff_X_add_one_pow]
  split_ifs <;> simp

lemma bal_iff {d : ℕ} (t : Finset (Exponents d)) :
    matchingBalance t ≠ 0 ↔ LinearIndependent ℂ (fun i : t => binary i.val) := by
  classical
  rw [← indep_iff, ← Matrix.det_gram_ne_zero_iff_linearIndependent]
  have h : ((matchingBalance t : ℤ) : ℂ) =
      (Matrix.gram ℂ (fun i : t => vec i.val)).det := by
    simp only [matchingBalance, Matrix.det_apply, Matrix.gram_apply, gram_entry,
      Int.cast_sum, Int.cast_mul, Int.cast_prod, Int.cast_natCast, Units.smul_def, zsmul_eq_mul]
  rw [← h]
  exact_mod_cast (Iff.rfl : matchingBalance t ≠ 0 ↔ matchingBalance t ≠ 0)

end OMA.P_mo_423860

open OMA.P_mo_423860

theorem OMA.solution : type_of% @OMA.S_mo_423860.main := by
  classical
  intro d s
  letI : Module.Finite ℂ (Submodule.span ℂ (binary '' (s : Set (Exponents d)))) :=
    Module.Finite.span_of_finite ℂ (s.finite_toSet.image binary)
  have hr (t : Finset (Exponents d)) :
      Set.range (fun i : t => binary i.val) = binary '' (t : Set (Exponents d)) := by
    ext x
    simp
  have hc (t : Finset (Exponents d)) (h : matchingBalance t ≠ 0) :
      Module.finrank ℂ (Submodule.span ℂ (binary '' (t : Set (Exponents d)))) = t.card := by
    rw [← hr, finrank_span_eq_card ((bal_iff t).mp h)]
    simp
  apply le_antisymm
  · obtain ⟨b, hbs, -, hspan, hli⟩ :=
      exists_linearIndepOn_extension (K := ℂ) (v := binary)
        (s := ∅) (t := (s : Set (Exponents d)))
        (by exact linearIndependent_empty_type) (Set.empty_subset _)
    have hbfin : b.Finite := s.finite_toSet.subset hbs
    let t := hbfin.toFinset
    have ht : (t : Set (Exponents d)) = b := hbfin.coe_toFinset
    have hli' : LinearIndependent ℂ (fun i : t => binary i.val) := by
      change LinearIndepOn ℂ binary (t : Set (Exponents d))
      rwa [ht]
    have hn := (bal_iff t).mpr hli'
    have hsub : t ⊆ s := by intro i hi; exact hbs (ht ▸ hi)
    have hs_eq : Submodule.span ℂ (binary '' (t : Set (Exponents d))) =
        Submodule.span ℂ (binary '' (s : Set (Exponents d))) := by
      rw [ht]
      exact le_antisymm (Submodule.span_mono (Set.image_mono hbs)) (Submodule.span_le.mpr hspan)
    rw [← hs_eq, hc t hn]
    exact Finset.le_sup_of_le (Finset.mem_powerset.mpr hsub) (by simp [hn])
  · apply Finset.sup_le
    intro t ht
    split_ifs with h
    · exact Nat.zero_le _
    · rw [← hc t h]
      exact Submodule.finrank_mono (Submodule.span_mono (Set.image_mono (Finset.mem_powerset.mp ht)))
