import OMAReductions.R_legendre_conjecture_polynomials_over_finite_fields_R1
import Mathlib

open Polynomial

private lemma two_ne_zero_of_odd_card {K : Type} [Field K] [Fintype K]
    (hK : Odd (Fintype.card K)) : (2 : K) ≠ 0 := by
  have hchar : ringChar K ≠ 2 := by
    intro h
    rw [FiniteField.even_card_iff_char_two] at h
    rw [Nat.odd_iff] at hK
    omega
  intro h2
  have hcast : ((2 : ℕ) : K) = 0 := by simpa using h2
  have hdvd : ringChar K ∣ 2 := (ringChar.spec K 2).mp hcast
  have hne1 : ringChar K ≠ 1 := CharP.ringChar_ne_one
  have hle : ringChar K ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  have hpos : 0 < ringChar K := Nat.pos_of_dvd_of_pos hdvd (by decide)
  omega

open Classical in
private lemma card_squares {K : Type} [Field K] [Fintype K]
    (hK : Odd (Fintype.card K)) :
    2 * ((Finset.univ : Finset K).filter IsSquare).card = Fintype.card K + 1 := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero_of_odd_card hK
  let S := (Finset.univ : Finset K).filter IsSquare
  have h0S : (0 : K) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨0, by simp⟩⟩
  have hmaps : ∀ x ∈ (Finset.univ : Finset K).erase 0, x * x ∈ S.erase 0 := by
    intro x hx
    have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
    exact Finset.mem_erase.mpr ⟨mul_ne_zero hx0 hx0,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, rfl⟩⟩⟩
  have hfib := Finset.card_eq_sum_card_fiberwise (f := fun x : K => x * x) hmaps
  have hfib2 : ∀ y ∈ S.erase 0,
      (((Finset.univ : Finset K).erase 0).filter (fun x => x * x = y)).card = 2 := by
    intro y hy
    have hy0 : y ≠ 0 := (Finset.mem_erase.mp hy).1
    obtain ⟨x, hx⟩ := (Finset.mem_filter.mp (Finset.mem_erase.mp hy).2).2
    have hx0 : x ≠ 0 := by
      intro h; rw [h, mul_zero] at hx; exact hy0 hx
    have hne : x ≠ -x := by
      intro h
      have : (2 : K) * x = 0 := by linear_combination h
      exact (mul_ne_zero h2 hx0) this
    have heq : ((Finset.univ : Finset K).erase 0).filter (fun t => t * t = y) = {x, -x} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨_, ht⟩
        have hdiff : (t - x) * (t + x) = 0 := by linear_combination ht - hx.symm
        rcases mul_eq_zero.mp hdiff with h | h
        · left; linear_combination h
        · right; linear_combination h
      · rintro (rfl | rfl)
        · exact ⟨hx0, hx.symm⟩
        · exact ⟨neg_ne_zero.mpr hx0, by rw [neg_mul_neg, hx]⟩
    rw [heq, Finset.card_pair hne]
  rw [Finset.sum_congr rfl hfib2, Finset.sum_const, smul_eq_mul] at hfib
  have hc0 : ((Finset.univ : Finset K).erase 0).card = Fintype.card K - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have hcS : (S.erase 0).card = S.card - 1 := Finset.card_erase_of_mem h0S
  rw [hc0, hcS] at hfib
  have hSpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨0, h0S⟩
  have hKpos : 1 ≤ Fintype.card K := Fintype.card_pos
  change 2 * S.card = Fintype.card K + 1
  omega

open Classical in
private lemma exists_nonsq_one_sub_nonsq {K : Type} [Field K] [Fintype K]
    (hK : Odd (Fintype.card K)) :
    ∃ y : K, ¬ IsSquare y ∧ ¬ IsSquare (1 - y) := by
  let S := (Finset.univ : Finset K).filter IsSquare
  let N := (Finset.univ : Finset K).filter (fun x => ¬ IsSquare x)
  have hS : 2 * S.card = Fintype.card K + 1 := card_squares hK
  have hSN : S.card + N.card = Fintype.card K := by
    simpa [S, N, Finset.card_univ] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset K)) (p := IsSquare)
  have h0S : (0 : K) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨0, by simp⟩⟩
  have h1S : (1 : K) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨1, by simp⟩⟩
  let S' := (S.erase 0).erase 1
  have hS'card : S'.card = S.card - 2 := by
    have h1in : (1 : K) ∈ S.erase 0 := Finset.mem_erase.mpr ⟨one_ne_zero, h1S⟩
    rw [Finset.card_erase_of_mem h1in, Finset.card_erase_of_mem h0S]
    omega
  by_contra h
  push_neg at h
  have hmaps : Set.MapsTo (fun y : K => 1 - y) (N : Set K) (S' : Set K) := by
    intro y hy
    have hyN : ¬ IsSquare y := (Finset.mem_filter.mp hy).2
    have h1y : IsSquare (1 - y) := h y hyN
    have hy0 : y ≠ 0 := by intro e; rw [e] at hyN; exact hyN ⟨0, by simp⟩
    have hy1 : y ≠ 1 := by intro e; rw [e] at hyN; exact hyN ⟨1, by simp⟩
    exact Finset.mem_erase.mpr ⟨by intro e; exact hy0 (by linear_combination -e),
      Finset.mem_erase.mpr ⟨sub_ne_zero.mpr hy1.symm,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1y⟩⟩⟩
  have hinj : Set.InjOn (fun y : K => 1 - y) (N : Set K) := by
    intro a _ b _ hab
    linear_combination -hab
  have hle : N.card ≤ S'.card := Finset.card_le_card_of_injOn _ hmaps hinj
  have h2S : 2 ≤ S.card := by
    have hsub : ({0, 1} : Finset K) ⊆ S := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact h0S
      · rw [Finset.mem_singleton.mp hx]; exact h1S
    simpa [Finset.card_pair (zero_ne_one (α := K))] using Finset.card_le_card hsub
  omega

open Classical in
private lemma exists_b_no_hyp {K : Type} [Field K] [Fintype K]
    (hK : Odd (Fintype.card K)) :
    ∃ b : K, b ≠ 0 ∧ ∀ u v : K, ¬ (u ^ 2 - v ^ 2 = 1 ∧ 2 * u * v = b) := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero_of_odd_card hK
  let S := (Finset.univ : Finset K).filter IsSquare
  have hS : 2 * S.card = Fintype.card K + 1 := card_squares hK
  have h0S : (0 : K) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨0, by simp⟩⟩
  have h1S : (1 : K) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨1, by simp⟩⟩
  let S' := (S.erase 0).erase 1
  have hS'card : S'.card = S.card - 2 := by
    have h1in : (1 : K) ∈ S.erase 0 := Finset.mem_erase.mpr ⟨one_ne_zero, h1S⟩
    rw [Finset.card_erase_of_mem h1in, Finset.card_erase_of_mem h0S]
    omega
  let bad := S'.image (fun z : K => (z - z⁻¹) / 2)
  have hbad : bad.card < ((Finset.univ : Finset K).erase 0).card := by
    have h1 : bad.card ≤ S'.card := Finset.card_image_le
    have h2' : ((Finset.univ : Finset K).erase 0).card = Fintype.card K - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    have h3 : 2 ≤ S.card := by
      have hsub : ({0, 1} : Finset K) ⊆ S := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact h0S
        · rw [Finset.mem_singleton.mp hx]; exact h1S
      simpa [Finset.card_pair (zero_ne_one (α := K))] using Finset.card_le_card hsub
    omega
  obtain ⟨b, hbU, hbNot⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad
  have hb0 : b ≠ 0 := (Finset.mem_erase.mp hbU).1
  refine ⟨b, hb0, ?_⟩
  rintro u v ⟨huv1, huv2⟩
  apply hbNot
  let s := u + v
  let t := u - v
  have hst : s * t = 1 := by
    show (u + v) * (u - v) = 1
    linear_combination huv1
  have hs0 : s ≠ 0 := left_ne_zero_of_mul_eq_one hst
  have ht : t = s⁻¹ := eq_inv_of_mul_eq_one_right hst
  let z := s ^ 2
  have hzS : IsSquare z := ⟨s, by ring⟩
  have hz0 : z ≠ 0 := pow_ne_zero 2 hs0
  have hzb : (z - z⁻¹) / 2 = b := by
    have hzi : z⁻¹ = t ^ 2 := by
      rw [ht, inv_pow]
    rw [hzi]
    show (s ^ 2 - t ^ 2) / 2 = b
    rw [div_eq_iff h2]
    show (u + v) ^ 2 - (u - v) ^ 2 = b * 2
    linear_combination 2 * huv2
  have hz1 : z ≠ 1 := by
    intro e
    rw [e, inv_one, sub_self, zero_div] at hzb
    exact hb0 hzb.symm
  exact Finset.mem_image.mpr ⟨z, Finset.mem_erase.mpr ⟨hz1, Finset.mem_erase.mpr ⟨hz0,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzS⟩⟩⟩, hzb⟩

private lemma quadratic_eq_form {K : Type} [Field K] (p : K[X])
    (hm : p.Monic) (hd : p.natDegree = 2) :
    p = X ^ 2 + C (p.coeff 1) * X + C (p.coeff 0) := by
  ext n
  have hlc : p.coeff 2 = 1 := by rw [← hd]; exact hm.leadingCoeff
  match n with
  | 0 => simp [coeff_X, coeff_C]
  | 1 => simp [coeff_X, coeff_C]
  | 2 => simp [coeff_X, coeff_C, hlc]
  | n + 3 =>
    have hp : p.coeff (n + 3) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    simp [hp, coeff_X, coeff_C]

private lemma irreducible_of_monic_deg_four {K : Type} [Field K] (P : K[X])
    (hm : P.Monic) (hd : P.natDegree = 4)
    (hroot : ∀ α : K, P.eval α ≠ 0)
    (hquad : ∀ a r d s : K, P ≠ (X ^ 2 + C a * X + C r) * (X ^ 2 + C d * X + C s)) :
    Irreducible P := by
  have hP0 : P ≠ 0 := hm.ne_zero
  refine ⟨?_, ?_⟩
  · intro hu
    have := natDegree_eq_zero_of_isUnit hu
    omega
  · intro p q hpq
    have hp0 : p ≠ 0 := left_ne_zero_of_mul (hpq ▸ hP0)
    have hq0 : q ≠ 0 := right_ne_zero_of_mul (hpq ▸ hP0)
    have hdeg : p.natDegree + q.natDegree = 4 := by
      rw [← natDegree_mul hp0 hq0, ← hpq, hd]
    by_cases hpdeg : p.natDegree = 0
    · left
      rw [eq_C_of_natDegree_eq_zero hpdeg]
      exact isUnit_C.mpr (Ne.isUnit (by
        intro h; apply hp0; rw [eq_C_of_natDegree_eq_zero hpdeg, h, map_zero]))
    · by_cases hqdeg : q.natDegree = 0
      · right
        rw [eq_C_of_natDegree_eq_zero hqdeg]
        exact isUnit_C.mpr (Ne.isUnit (by
          intro h; apply hq0; rw [eq_C_of_natDegree_eq_zero hqdeg, h, map_zero]))
      · exfalso
        have hlin : ∀ f : K[X], f.natDegree = 1 → (∃ g, P = f * g) → False := by
          rintro f hf ⟨g, hfg⟩
          have hf0 : f ≠ 0 := by intro h; rw [h] at hf; simp at hf
          have hlc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf0
          let α : K := -(f.coeff 0) / f.leadingCoeff
          have hfeval : f.eval α = 0 := by
            have hf1 : f = C f.leadingCoeff * X + C (f.coeff 0) := by
              ext n
              match n with
              | 0 => simp [coeff_X, coeff_C]
              | 1 => rw [coeff_add, coeff_C_mul, coeff_X_one, mul_one, coeff_C_succ, add_zero, ← hf, coeff_natDegree]
              | n + 2 =>
                have : f.coeff (n + 2) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
                rw [coeff_add, coeff_C_mul, coeff_X, coeff_C]
                simp [this]
            rw [hf1]
            simp only [eval_add, eval_mul, eval_C, eval_X, α]
            field_simp [hlc]
            ring
          apply hroot α
          rw [hfg, eval_mul, hfeval, zero_mul]
        by_cases hp1 : p.natDegree = 1
        · exact hlin p hp1 ⟨q, hpq⟩
        · by_cases hq1 : q.natDegree = 1
          · exact hlin q hq1 ⟨p, by rw [hpq, mul_comm]⟩
          · have hp2 : p.natDegree = 2 := by omega
            have hq2 : q.natDegree = 2 := by omega
            have hplc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp0
            have hqlc : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq0
            have hlcmul : p.leadingCoeff * q.leadingCoeff = 1 := by
              rw [← leadingCoeff_mul, ← hpq, hm.leadingCoeff]
            let p₁ := C p.leadingCoeff⁻¹ * p
            let q₁ := C q.leadingCoeff⁻¹ * q
            have hp₁m : p₁.Monic := by
              rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hplc]
            have hq₁m : q₁.Monic := by
              rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hqlc]
            have hp₁d : p₁.natDegree = 2 := by
              rw [natDegree_C_mul (inv_ne_zero hplc), hp2]
            have hq₁d : q₁.natDegree = 2 := by
              rw [natDegree_C_mul (inv_ne_zero hqlc), hq2]
            have hPeq : P = p₁ * q₁ := by
              calc P = p * q := hpq
                _ = C (p.leadingCoeff⁻¹ * q.leadingCoeff⁻¹) * (p * q) := by
                  have hinv : p.leadingCoeff⁻¹ * q.leadingCoeff⁻¹ = 1 := by
                    rw [← mul_inv, hlcmul, inv_one]
                  rw [hinv, map_one, one_mul]
                _ = p₁ * q₁ := by simp only [p₁, q₁, map_mul]; ring
            rw [quadratic_eq_form p₁ hp₁m hp₁d, quadratic_eq_form q₁ hq₁m hq₁d] at hPeq
            exact hquad (p₁.coeff 1) (p₁.coeff 0) (q₁.coeff 1) (q₁.coeff 0) hPeq

private lemma irreducible_biquadratic {K : Type} [Field K] (c w : K)
    (hw : ¬ IsSquare w) (hcw : ¬ IsSquare (c ^ 2 - w)) :
    Irreducible (X ^ 4 + C (2 * c) * X ^ 2 + C w : K[X]) := by
  let P : K[X] := X ^ 4 + C (2 * c) * X ^ 2 + C w
  have hm : P.Monic := by
    have h1 : (C (2 * c) * X ^ 2 + C w : K[X]).degree < (X ^ 4 : K[X]).degree := by
      rw [degree_X_pow]
      refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
      · exact lt_of_le_of_lt (degree_C_mul_X_pow_le 2 (2 * c)) (by norm_num)
      · exact lt_of_le_of_lt degree_C_le (by norm_num)
    simpa [P, add_assoc] using (monic_X_pow 4).add_of_left h1
  have hd : P.natDegree = 4 := by
    have h1 : (C (2 * c) * X ^ 2 + C w : K[X]).natDegree < (X ^ 4 : K[X]).natDegree := by
      rw [natDegree_X_pow]
      refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt ?_ ?_)
      · exact lt_of_le_of_lt (natDegree_C_mul_X_pow_le (2 * c) 2) (by omega)
      · simp
    simpa [P, add_assoc] using natDegree_add_eq_left_of_natDegree_lt h1
  refine irreducible_of_monic_deg_four P hm hd ?_ ?_
  · intro α hα
    apply hcw
    refine ⟨α ^ 2 + c, ?_⟩
    have hev : α ^ 4 + 2 * c * α ^ 2 + w = 0 := by
      simpa [P, eval_add, eval_mul, eval_pow, eval_C, eval_X] using hα
    linear_combination -hev
  · intro a r d s hEq
    have h3 : P.coeff 3 = ((X ^ 2 + C a * X + C r) * (X ^ 2 + C d * X + C s)).coeff 3 :=
      congrArg (fun f => f.coeff 3) hEq
    have h2 : P.coeff 2 = ((X ^ 2 + C a * X + C r) * (X ^ 2 + C d * X + C s)).coeff 2 :=
      congrArg (fun f => f.coeff 2) hEq
    have h1 : P.coeff 1 = ((X ^ 2 + C a * X + C r) * (X ^ 2 + C d * X + C s)).coeff 1 :=
      congrArg (fun f => f.coeff 1) hEq
    have h0 : P.coeff 0 = ((X ^ 2 + C a * X + C r) * (X ^ 2 + C d * X + C s)).coeff 0 :=
      congrArg (fun f => f.coeff 0) hEq
    have c3 : a + d = 0 := by
      have : (0 : K) = a + d := by
        simpa [P, coeff_add, coeff_mul, Finset.Nat.sum_antidiagonal_succ, coeff_X, coeff_C,
          coeff_X_pow] using h3
      exact this.symm
    have c2 : 2 * c = r + (a * d + s) := by
      simpa [P, coeff_add, coeff_mul, Finset.Nat.sum_antidiagonal_succ, coeff_X, coeff_C,
        coeff_X_pow] using h2
    have c1 : r * d + a * s = 0 := by
      have : (0 : K) = r * d + a * s := by
        simpa [P, coeff_add, coeff_mul, Finset.Nat.sum_antidiagonal_succ, coeff_X, coeff_C,
          coeff_X_pow] using h1
      exact this.symm
    have c0 : w = r * s := by
      simpa [P, coeff_add, coeff_mul, Finset.Nat.sum_antidiagonal_succ, coeff_X, coeff_C,
        coeff_X_pow] using h0
    by_cases ha : a = 0
    · have hd0 : d = 0 := by linear_combination c3 - ha
      apply hcw
      refine ⟨r - c, ?_⟩
      rw [ha, hd0] at c2
      linear_combination -c0 + r * c2
    · have hda : d = -a := by linear_combination c3
      have hsr : s = r := by
        have : a * (s - r) = 0 := by linear_combination c1 - r * hda
        rcases mul_eq_zero.mp this with h | h
        · exact (ha h).elim
        · linear_combination h
      apply hw
      exact ⟨r, by rw [c0, hsr]⟩

private lemma irreducible_quartic_case2 {K : Type} [Field K] (h2 : (2 : K) ≠ 0)
    (hneg1 : ¬ IsSquare (-1 : K)) (b : K) (hb0 : b ≠ 0)
    (hno : ∀ u v : K, ¬ (u ^ 2 - v ^ 2 = 1 ∧ 2 * u * v = b)) :
    Irreducible (X ^ 4 + C (4 * b) * X + C (4 + b ^ 2) : K[X]) := by
  let P : K[X] := X ^ 4 + C (4 * b) * X + C (4 + b ^ 2)
  have hm : P.Monic := by
    have h1 : (C (4 * b) * X + C (4 + b ^ 2) : K[X]).degree < (X ^ 4 : K[X]).degree := by
      rw [degree_X_pow]
      refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
      · exact lt_of_le_of_lt (degree_C_mul_X_le (4 * b)) (by norm_num)
      · exact lt_of_le_of_lt degree_C_le (by norm_num)
    simpa [P, add_assoc] using (monic_X_pow 4).add_of_left h1
  have hd : P.natDegree = 4 := by
    have h1 : (C (4 * b) * X + C (4 + b ^ 2) : K[X]).natDegree < (X ^ 4 : K[X]).natDegree := by
      rw [natDegree_X_pow]
      refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt ?_ ?_)
      · have hcx : (C (4 * b) * X : K[X]).natDegree ≤ 1 :=
          (natDegree_C_mul_le (4 * b) X).trans (by simp)
        exact lt_of_le_of_lt hcx (by decide)
      · simp
    simpa [P, add_assoc] using natDegree_add_eq_left_of_natDegree_lt h1
  have hsum_sq : ∀ x y : K, x ^ 2 + y ^ 2 = 0 → x = 0 ∧ y = 0 := by
    intro x y hxy
    by_cases hy : y = 0
    · rw [hy] at hxy
      exact ⟨by simpa using hxy, hy⟩
    · exfalso
      apply hneg1
      refine ⟨x / y, ?_⟩
      field_simp [hy]
      linear_combination -hxy
  refine irreducible_of_monic_deg_four P hm hd ?_ ?_
  · intro α hα
    have hev : (α ^ 2 - 2) ^ 2 + (2 * α + b) ^ 2 = 0 := by
      have : α ^ 4 + 4 * b * α + (4 + b ^ 2) = 0 := by
        simpa [P, eval_add, eval_mul, eval_pow, eval_C, eval_X] using hα
      linear_combination this
    obtain ⟨h1, h2'⟩ := hsum_sq _ _ hev
    exact hno α (-1) ⟨by linear_combination h1, by linear_combination -h2'⟩
  · intro a r d s hEq
    have h3 : P.coeff 3 = ((X ^ 2 + C a * X + C r) * (X ^ 2 + C d * X + C s)).coeff 3 :=
      congrArg (fun f => f.coeff 3) hEq
    have h2' : P.coeff 2 = ((X ^ 2 + C a * X + C r) * (X ^ 2 + C d * X + C s)).coeff 2 :=
      congrArg (fun f => f.coeff 2) hEq
    have h1 : P.coeff 1 = ((X ^ 2 + C a * X + C r) * (X ^ 2 + C d * X + C s)).coeff 1 :=
      congrArg (fun f => f.coeff 1) hEq
    have h0 : P.coeff 0 = ((X ^ 2 + C a * X + C r) * (X ^ 2 + C d * X + C s)).coeff 0 :=
      congrArg (fun f => f.coeff 0) hEq
    generalize hw0 : (4 + b ^ 2 : K) = w0
    have hPdef : P = X ^ 4 + C (4 * b) * X + C w0 := by simp only [P, hw0]
    rw [hPdef] at h3 h2' h1 h0
    have c3 : a + d = 0 := by
      have : (0 : K) = a + d := by
        simpa [coeff_add, coeff_mul, Finset.Nat.sum_antidiagonal_succ, coeff_X, coeff_C,
          coeff_X_pow] using h3
      exact this.symm
    have c2 : r + (a * d + s) = 0 := by
      have : (0 : K) = r + (a * d + s) := by
        simpa [coeff_add, coeff_mul, Finset.Nat.sum_antidiagonal_succ, coeff_X, coeff_C,
          coeff_X_pow] using h2'
      exact this.symm
    have c1 : 4 * b = r * d + a * s := by
      simpa [coeff_add, coeff_mul, Finset.Nat.sum_antidiagonal_succ, coeff_X, coeff_C,
        coeff_X_pow] using h1
    have c0 : 4 + b ^ 2 = r * s := by
      rw [hw0]
      simpa [coeff_add, coeff_mul, Finset.Nat.sum_antidiagonal_succ, coeff_X, coeff_C,
        coeff_X_pow] using h0
    have hda : d = -a := by linear_combination c3
    have ha0 : a ≠ 0 := by
      intro ha
      have h4b : (4 : K) * b = 0 := by
        rw [hda, ha, neg_zero, mul_zero, zero_mul, add_zero] at c1
        exact c1
      have h4 : (4 : K) ≠ 0 := by
        have : (4 : K) = 2 * 2 := by ring
        rw [this]; exact mul_ne_zero h2 h2
      exact mul_ne_zero h4 hb0 h4b
    have hrs : r + s = a ^ 2 := by linear_combination c2 - a * hda
    have hsr : a * (s - r) = 4 * b := by rw [hda] at c1; linear_combination -c1
    have hfac : (a ^ 2 + 4) * (a ^ 4 - 4 * a ^ 2 - 4 * b ^ 2) = 0 := by
      have h4rs : 4 * (4 + b ^ 2) = (r + s) ^ 2 - (s - r) ^ 2 := by linear_combination 4 * c0
      have hmul : a ^ 2 * (4 * (4 + b ^ 2)) = a ^ 2 * (r + s) ^ 2 - (a * (s - r)) ^ 2 := by
        linear_combination a ^ 2 * h4rs
      rw [hrs, hsr] at hmul
      linear_combination -hmul
    rcases mul_eq_zero.mp hfac with h | h
    · apply hneg1
      refine ⟨a / 2, ?_⟩
      field_simp [h2]
      linear_combination -h
    · apply hno (a / 2) (b / a)
      constructor
      · field_simp [h2, ha0]
        linear_combination h
      · field_simp [h2, ha0]

private lemma irreducible_comp_X_sub_C {K : Type} [Field K] (P : K[X]) (t : K)
    (hP : Irreducible P) : Irreducible (P.comp (X - C t)) := by
  let e : K[X] ≃+* K[X] :=
    { toFun := fun f => f.comp (X - C t)
      invFun := fun f => f.comp (X + C t)
      left_inv := fun f => by
        dsimp only
        rw [comp_assoc, sub_comp, X_comp, C_comp, add_sub_cancel_right, comp_X]
      right_inv := fun f => by
        dsimp only
        rw [comp_assoc, add_comp, X_comp, C_comp, sub_add_cancel, comp_X]
      map_mul' := fun f g => mul_comp f g (X - C t)
      map_add' := fun _ _ => add_comp }
  exact (MulEquiv.irreducible_iff e.toMulEquiv).mpr hP

theorem OMA.solution :
    OMA.R_legendre_conjecture_polynomials_over_finite_fields_R1.H1 := by
  intro K _ _ hK g hg hd
  have h2 : (2 : K) ≠ 0 := two_ne_zero_of_odd_card hK
  have hg_form : g = X ^ 2 + C (g.coeff 1) * X + C (g.coeff 0) := quadratic_eq_form g hg hd
  let t : K := -(g.coeff 1) / 2
  let c : K := g.coeff 0 - (g.coeff 1) ^ 2 / 4
  have hg_shift : (X ^ 2 + C c : K[X]).comp (X - C t) = g := by
    rw [hg_form]
    simp only [add_comp, pow_comp, X_comp, C_comp, t, c]
    have ha1 : -(2 : K) * (-g.coeff 1 / 2) = g.coeff 1 := by field_simp [h2]
    have h4 : (4 : K) ≠ 0 := by
      have : (4 : K) = 2 * 2 := by ring
      rw [this]; exact mul_ne_zero h2 h2
    have ha0 : (-g.coeff 1 / 2) ^ 2 + (g.coeff 0 - g.coeff 1 ^ 2 / 4) = g.coeff 0 := by
      field_simp [h2, h4]; ring
    calc (X - C (-g.coeff 1 / 2) : K[X]) ^ 2 + C (g.coeff 0 - g.coeff 1 ^ 2 / 4)
        = X ^ 2 + C (-(2 : K) * (-g.coeff 1 / 2)) * X +
            C ((-g.coeff 1 / 2) ^ 2 + (g.coeff 0 - g.coeff 1 ^ 2 / 4)) := by
          simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat]
          ring
      _ = X ^ 2 + C (g.coeff 1) * X + C (g.coeff 0) := by rw [ha1, ha0]
  have hmain : ∃ r₀ : K[X], r₀.degree < 2 ∧ Irreducible ((X ^ 2 + C c) ^ 2 + r₀) := by
    by_cases hc : c = 0
    · rw [hc, map_zero, add_zero]
      by_cases hneg1 : IsSquare (-1 : K)
      · obtain ⟨y, hy, _⟩ := exists_nonsq_one_sub_nonsq hK
        have hny : ¬ IsSquare ((0 : K) ^ 2 - y) := by
          intro h
          obtain ⟨i, hi⟩ := hneg1
          obtain ⟨z, hz⟩ := h
          apply hy
          have hi0 : i ≠ 0 := by
            intro e; rw [e, mul_zero] at hi; exact neg_ne_zero.mpr one_ne_zero hi
          refine ⟨z / i, ?_⟩
          rw [div_mul_div_comm, ← hi, ← hz]
          ring
        refine ⟨C y, lt_of_le_of_lt degree_C_le (by decide), ?_⟩
        have hirr := irreducible_biquadratic 0 y hy hny
        have heq : (X ^ 2 : K[X]) ^ 2 + C y = X ^ 4 + C (2 * 0) * X ^ 2 + C y := by
          simp only [mul_zero, map_zero, zero_mul, add_zero]; ring
        rwa [heq]
      · obtain ⟨b, hb0, hno⟩ := exists_b_no_hyp hK
        refine ⟨C (4 * b) * X + C (4 + b ^ 2), ?_, ?_⟩
        · refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
          · exact lt_of_le_of_lt (degree_C_mul_X_le (4 * b)) (by decide)
          · exact lt_of_le_of_lt degree_C_le (by decide)
        · have hirr := irreducible_quartic_case2 h2 hneg1 b hb0 hno
          have heq : (X ^ 2 : K[X]) ^ 2 + (C (4 * b) * X + C (4 + b ^ 2)) =
              X ^ 4 + C (4 * b) * X + C (4 + b ^ 2) := by ring
          rwa [heq]
    · obtain ⟨y, hy, h1y⟩ := exists_nonsq_one_sub_nonsq hK
      let w : K := c ^ 2 * y
      have hw : ¬ IsSquare w := by
        rintro ⟨z, hz⟩
        apply hy
        refine ⟨z / c, ?_⟩
        rw [div_mul_div_comm, ← hz]
        symm
        change c ^ 2 * y / (c * c) = y
        field_simp [hc]
      have hcw : ¬ IsSquare (c ^ 2 - w) := by
        rintro ⟨z, hz⟩
        apply h1y
        refine ⟨z / c, ?_⟩
        rw [div_mul_div_comm, ← hz]
        symm
        change (c ^ 2 - c ^ 2 * y) / (c * c) = 1 - y
        field_simp [hc]
      refine ⟨C (w - c ^ 2), lt_of_le_of_lt degree_C_le (by decide), ?_⟩
      have hirr := irreducible_biquadratic c w hw hcw
      have heq : (X ^ 2 + C c : K[X]) ^ 2 + C (w - c ^ 2) =
          X ^ 4 + C (2 * c) * X ^ 2 + C w := by
        simp only [map_sub, map_mul, map_pow, map_ofNat]
        ring
      rwa [heq]
  obtain ⟨r₀, hr₀deg, hr₀irr⟩ := hmain
  refine ⟨r₀.comp (X - C t), ?_, ?_⟩
  · by_cases hr0 : r₀ = 0
    · rw [hr0, zero_comp, degree_zero]; decide
    · have hlin : (X - C t : K[X]).natDegree = 1 := natDegree_X_sub_C t
      have hdeg_eq : (r₀.comp (X - C t)).degree = r₀.degree := by
        rw [degree_comp (by rw [degree_X_sub_C]; decide), degree_X_sub_C, mul_one]
      rwa [hdeg_eq]
  · have hcomp : ((X ^ 2 + C c) ^ 2 + r₀).comp (X - C t) = g ^ 2 + r₀.comp (X - C t) := by
      rw [add_comp, pow_comp, hg_shift]
    rw [← hcomp]
    exact irreducible_comp_X_sub_C _ t hr₀irr
