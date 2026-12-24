import OMAReductions.R_Mathoverflow339137_mathoverflow_339137_R1

-- Step Mathoverflow339137.mathoverflow_339137.R1.H1: hypothesis H1 of reduction Mathoverflow339137.mathoverflow_339137.R1
-- Credit: @qu1r0ra

namespace OMA.KrasnerRanulac

open Polynomial Finset

open OMA.R_Mathoverflow339137_mathoverflow_339137_R1 (coeff_le_one sum_nat rev_facts)

lemma palindrome {N : ℕ} {P Q : ℝ[X]} (hP : P.Monic) (hp0 : P.coeff 0 = 1)
    (hPQ : P * Q = ∑ k ∈ range (N + 1), (X : ℝ[X]) ^ k) : P.reverse = P := by
  obtain ⟨hRm, -, hRdeg, -⟩ := rev_facts hP hp0
  have hmap := congrArg (Polynomial.map (algebraMap ℝ ℂ))
    (show P * Q * (X - 1) = X ^ (N + 1) - 1 by rw [hPQ, geom_sum_mul])
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_one] at hmap
  have hs := separable_X_pow_sub_C (1 : ℂ) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)) one_ne_zero
  rw [C_1] at hs
  have hsep : (P.map (algebraMap ℝ ℂ)).Separable :=
    hs.of_dvd ⟨Q.map (algebraMap ℝ ℂ) * (X - 1), by rw [← mul_assoc, hmap]⟩
  apply map_injective (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective
  refine eq_of_monic_of_dvd_of_natDegree_le (hP.map _) (hRm.map _)
    ((IsAlgClosed.dvd_iff_roots_le_roots hsep.ne_zero (hRm.map _).ne_zero).2 <|
      (Multiset.le_iff_subset (nodup_roots hsep)).2 ?_) (by rw [natDegree_map, natDegree_map, hRdeg])
  intro z hz
  rw [mem_roots_map hP.ne_zero] at hz
  rw [mem_roots_map hRm.ne_zero]
  have h := congrArg (eval z) hmap
  simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_one, eval_map, hz, zero_mul] at h
  have hn : ‖z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one (by linear_combination -h) N.add_one_ne_zero
  have : z ≠ 0 := by rintro rfl; simp at hn
  let _ : Invertible z⁻¹ := invertibleOfNonzero (inv_ne_zero this)
  have key := (eval₂_reverse_eq_zero_iff (algebraMap ℝ ℂ) z⁻¹ P).mpr
    (by rw [← aeval_def, Complex.inv_eq_conj hn, aeval_conj, aeval_def, hz, map_zero])
  rwa [invOf_eq_inv, inv_inv] at key

lemma pq_zero {P Q : ℝ[X]} (hP : P.Monic) (hp : ∀ n, 0 ≤ P.coeff n) (hq : ∀ n, 0 ≤ Q.coeff n)
    (hR : ∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1) (hp0 : P.coeff 0 = 1)
    (hq0 : Q.coeff 0 = 1) (hrev : P.reverse = P) :
    ∀ k, 1 ≤ k → P.coeff k * Q.coeff k = 0 := by
  intro k hk
  rcases Nat.lt_or_ge P.natDegree k with hlt | hkd
  · rw [coeff_eq_zero_of_natDegree_lt hlt, zero_mul]
  have hpal : P.coeff (P.natDegree - k) = P.coeff k := by
    rw [← (rev_facts hP hp0).2.2.2 k hkd, hrev]
  have hsub : ({(P.natDegree, (0 : ℕ)), (P.natDegree - k, k)} : Finset (ℕ × ℕ)) ⊆
      antidiagonal P.natDegree := by
    simp [insert_subset_iff, Nat.sub_add_cancel hkd]
  have hne : ((P.natDegree, (0 : ℕ)) : ℕ × ℕ) ≠ (P.natDegree - k, k) := by
    simp; omega
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun x : ℕ × ℕ => P.coeff x.1 * Q.coeff x.2) (fun x _ _ => mul_nonneg (hp _) (hq _))
  rw [Finset.sum_pair hne, ← coeff_mul] at hle
  simp only [hq0, hP.coeff_natDegree, hpal, one_mul] at hle
  have h0 := mul_nonneg (hp k) (hq k)
  rcases hR P.natDegree with h | h <;> linarith

lemma zo_both {P Q : ℝ[X]} (hp : ∀ n, 0 ≤ P.coeff n) (hq : ∀ n, 0 ≤ Q.coeff n)
    (hp0 : P.coeff 0 = 1) (hq0 : Q.coeff 0 = 1)
    (hR : ∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1)
    (hpq : ∀ k, 1 ≤ k → P.coeff k * Q.coeff k = 0) :
    ∀ n, (P.coeff n = 0 ∨ P.coeff n = 1) ∧ (Q.coeff n = 0 ∨ Q.coeff n = 1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact ⟨Or.inr hp0, Or.inr hq0⟩
    have hmem0 : ((0 : ℕ), k) ∈ antidiagonal k := mem_antidiagonal.mpr (zero_add k)
    have hmem1 : (k, (0 : ℕ)) ∈ (antidiagonal k).erase (0, k) := by
      refine Finset.mem_erase.mpr ⟨?_, mem_antidiagonal.mpr (add_zero k)⟩
      intro h
      have := congrArg Prod.fst h
      simp only at this
      omega
    have hs1 := Finset.add_sum_erase (antidiagonal k)
      (fun x : ℕ × ℕ => P.coeff x.1 * Q.coeff x.2) hmem0
    have hs2 := Finset.add_sum_erase ((antidiagonal k).erase (0, k))
      (fun x : ℕ × ℕ => P.coeff x.1 * Q.coeff x.2) hmem1
    obtain ⟨s, hs⟩ : ∃ s : ℕ,
        ∑ x ∈ ((antidiagonal k).erase (0, k)).erase (k, 0), P.coeff x.1 * Q.coeff x.2 = s := by
      apply sum_nat
      intro x hx
      have hx1 := Finset.mem_erase.mp hx
      have hx2 := Finset.mem_erase.mp hx1.2
      have hx3 := mem_antidiagonal.mp hx2.2
      have ha : x.1 ≠ 0 := fun h0 => hx2.1 (Prod.ext h0 (by show x.2 = k; omega))
      have hb : x.2 ≠ 0 := fun h0 => hx1.1 (Prod.ext (by show x.1 = k; omega) h0)
      rcases (ih x.1 (by omega)).1 with h1 | h1 <;> rcases (ih x.2 (by omega)).2 with h2 | h2
      exacts [⟨0, by simp [h1, h2]⟩, ⟨0, by simp [h1, h2]⟩, ⟨0, by simp [h1, h2]⟩,
        ⟨1, by simp [h1, h2]⟩]
    have hrk := hR k
    rw [coeff_mul, ← hs1, ← hs2, hs] at hrk
    simp only [hp0, hq0, one_mul, mul_one] at hrk
    have hpk := hp k
    have hqk := hq k
    rcases Nat.eq_zero_or_pos s with h0 | hpos
    · subst h0
      simp only [Nat.cast_zero, add_zero] at hrk
      rcases mul_eq_zero.mp (hpq k hk) with h | h
      · rw [h, add_zero] at hrk
        exact ⟨Or.inl h, hrk⟩
      · rw [h, zero_add] at hrk
        exact ⟨hrk, Or.inl h⟩
    · have h1 : (1 : ℝ) ≤ s := by exact_mod_cast hpos
      have hle : Q.coeff k + (P.coeff k + s) ≤ 1 := by rcases hrk with h | h <;> linarith
      exact ⟨Or.inl (by linarith), Or.inl (by linarith)⟩

theorem kr {N : ℕ} {P Q : ℝ[X]} (hP : P.Monic) (hQ : Q.Monic) (hp : ∀ n, 0 ≤ P.coeff n)
    (hq : ∀ n, 0 ≤ Q.coeff n) (hPQ : P * Q = ∑ k ∈ range (N + 1), (X : ℝ[X]) ^ k) :
    ∀ n, P.coeff n = 0 ∨ P.coeff n = 1 := by
  have hR : ∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1 := fun n => by
    rw [hPQ, finsetSum_coeff]
    simp only [coeff_X_pow]
    rw [Finset.sum_ite_eq]
    split_ifs <;> simp
  have hR' : ∀ n, (Q * P).coeff n = 0 ∨ (Q * P).coeff n = 1 := mul_comm P Q ▸ hR
  have hc0 : P.coeff 0 * Q.coeff 0 = 1 := by
    rw [← mul_coeff_zero, hPQ, finsetSum_coeff]
    simp [coeff_X_pow]
  have hp1 := coeff_le_one hQ hp hq hR 0
  have hq1 := coeff_le_one hP hq hp hR' 0
  have hp0 : P.coeff 0 = 1 := le_antisymm hp1 (by nlinarith [hp 0])
  have hq0 : Q.coeff 0 = 1 := le_antisymm hq1 (by nlinarith [hq 0])
  have hrev := palindrome hP hp0 hPQ
  have hpq := pq_zero hP hp hq hR hp0 hq0 hrev
  exact fun n => (zo_both hp hq hp0 hq0 hR hpq n).1

end OMA.KrasnerRanulac

theorem OMA.solution : OMA.R_Mathoverflow339137_mathoverflow_339137_R1.H1 := by
  intro N P Q hP hQ hp hq _ _ hPQ
  exact (OMA.R_Mathoverflow339137_mathoverflow_339137_R1.isZeroOne_iff P).mpr
    (OMA.KrasnerRanulac.kr hP hQ hp hq hPQ)
