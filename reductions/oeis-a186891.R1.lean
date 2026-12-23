import OMAStatements.S_oeis_a186891

-- Credit: @tarnhold
-- Agent: antigravity
-- Model: Gemini 4 Carbon

open Polynomial

private lemma stern_zero : OMA.S_oeis_a186891.stern 0 = 0 := by
  rw [OMA.S_oeis_a186891.stern]

private lemma stern_one : OMA.S_oeis_a186891.stern 1 = 1 := by
  rw [OMA.S_oeis_a186891.stern]

private lemma stern_two_mul (m : ℕ) :
    OMA.S_oeis_a186891.stern (2 * m) = X * OMA.S_oeis_a186891.stern m := by
  rcases m with _ | m
  · simp [stern_zero]
  · obtain ⟨k, hk⟩ : ∃ k, 2 * (m + 1) = k + 2 := ⟨2 * m, by omega⟩
    rw [hk, OMA.S_oeis_a186891.stern]
    have hev : (k + 2) % 2 = 0 := by omega
    have hdiv : (k + 2) / 2 = m + 1 := by omega
    rw [if_pos hev, hdiv]

private lemma stern_two_mul_add_one (m : ℕ) :
    OMA.S_oeis_a186891.stern (2 * m + 1) =
      OMA.S_oeis_a186891.stern m + OMA.S_oeis_a186891.stern (m + 1) := by
  rcases m with _ | m
  · simp [stern_zero, stern_one]
  · obtain ⟨k, hk⟩ : ∃ k, 2 * (m + 1) + 1 = k + 2 := ⟨2 * m + 1, by omega⟩
    rw [hk, OMA.S_oeis_a186891.stern]
    have hodd : (k + 2) % 2 ≠ 0 := by omega
    have hd1 : (k + 1) / 2 = m + 1 := by omega
    have hd2 : (k + 3) / 2 = m + 2 := by omega
    rw [if_neg hodd, hd1, hd2]

private lemma stern_coeff_nonneg (n : ℕ) :
    ∀ k : ℕ, 0 ≤ (OMA.S_oeis_a186891.stern n).coeff k := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | n
    · intro k; simp [stern_zero]
    · intro k
      rw [stern_one, coeff_one]
      split_ifs <;> omega
    · intro k
      rcases Nat.even_or_odd' (n + 2) with ⟨m, hm | hm⟩
      · rw [hm, stern_two_mul]
        rcases k with _ | k
        · simp
        · rw [coeff_X_mul]
          exact ih m (by omega) k
      · rw [hm, stern_two_mul_add_one, coeff_add]
        exact add_nonneg (ih m (by omega) k) (ih (m + 1) (by omega) k)

private lemma stern_coeff_zero (n : ℕ) :
    (OMA.S_oeis_a186891.stern n).coeff 0 = if n % 2 = 1 then 1 else 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | n
    · simp [stern_zero]
    · simp [stern_one]
    · rcases Nat.even_or_odd' (n + 2) with ⟨m, hm | hm⟩
      · rw [hm, stern_two_mul, mul_comm, coeff_mul_X_zero]
        have : (2 * m) % 2 ≠ 1 := by omega
        rw [if_neg this]
      · rw [hm, stern_two_mul_add_one, coeff_add, ih m (by omega), ih (m + 1) (by omega)]
        have hodd : (2 * m + 1) % 2 = 1 := by omega
        rw [if_pos hodd]
        rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
        · have hm1' : (m + 1) % 2 = 1 := by omega
          simp [hm0, hm1']
        · have hm0' : (m + 1) % 2 = 0 := by omega
          simp [hm1, hm0']

private lemma eval_two_stern (n : ℕ) :
    (OMA.S_oeis_a186891.stern n).eval 2 = (n : ℤ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | n
    · simp [stern_zero]
    · simp [stern_one]
    · rcases Nat.even_or_odd' (n + 2) with ⟨m, hm | hm⟩
      · rw [hm, stern_two_mul, eval_mul, eval_X, ih m (by omega)]
        push_cast
        ring
      · rw [hm, stern_two_mul_add_one, eval_add, ih m (by omega), ih (m + 1) (by omega)]
        push_cast
        ring

private lemma eval_one_stern_pos {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ (OMA.S_oeis_a186891.stern n).eval 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | n
    · omega
    · simp [stern_one]
    · rcases Nat.even_or_odd' (n + 2) with ⟨m, hm | hm⟩
      · rw [hm, stern_two_mul, eval_mul, eval_X, one_mul]
        exact ih m (by omega) (by omega)
      · rw [hm, stern_two_mul_add_one, eval_add]
        have h1 := ih m (by omega) (by omega)
        have h2 := ih (m + 1) (by omega) (by omega)
        omega

private lemma two_mul_eval_one_stern_le_add_one {n : ℕ} (hn : 1 ≤ n) :
    2 * (OMA.S_oeis_a186891.stern n).eval 1 ≤ (n : ℤ) + 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | n
    · omega
    · simp [stern_one]
    · rcases Nat.even_or_odd' (n + 2) with ⟨m, hm | hm⟩
      · rw [hm, stern_two_mul, eval_mul, eval_X, one_mul]
        have h := ih m (by omega) (by omega)
        omega
      · rw [hm, stern_two_mul_add_one, eval_add]
        rcases Nat.even_or_odd' m with ⟨r, hr | hr⟩
        · subst hr
          have hr1 : 1 ≤ r := by omega
          rw [stern_two_mul, eval_mul, eval_X, one_mul]
          have h1 := ih r (by omega) hr1
          have h2 := ih (2 * r + 1) (by omega) (by omega)
          omega
        · subst hr
          have hsub : 2 * r + 1 + 1 = 2 * (r + 1) := by omega
          rw [hsub, stern_two_mul, eval_mul, eval_X, one_mul]
          have h1 := ih (2 * r + 1) (by omega) (by omega)
          have h2 := ih (r + 1) (by omega) (by omega)
          omega

private lemma two_mul_eval_one_stern_le_sub_one {n : ℕ} (hn : 7 ≤ n) :
    2 * (OMA.S_oeis_a186891.stern n).eval 1 ≤ (n : ℤ) - 1 := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [stern_two_mul, eval_mul, eval_X, one_mul]
    have h := two_mul_eval_one_stern_le_add_one (n := m) (by omega)
    omega
  · rw [stern_two_mul_add_one, eval_add]
    rcases Nat.even_or_odd' m with ⟨r, rfl | rfl⟩
    · rw [stern_two_mul, eval_mul, eval_X, one_mul]
      by_cases hr2 : r = 2
      · subst hr2
        have hs2 : (OMA.S_oeis_a186891.stern 2).eval 1 = 1 := by
          rw [show (2 : ℕ) = 2 * 1 by omega, stern_two_mul, stern_one]; simp
        have hs5 : (OMA.S_oeis_a186891.stern 5).eval 1 = 3 := by
          rw [show (5 : ℕ) = 2 * 2 + 1 by omega, stern_two_mul_add_one,
            show 2 + 1 = 2 * 1 + 1 by omega, stern_two_mul_add_one, eval_add, eval_add,
            hs2, stern_one]; simp
        rw [show 2 * 2 + 1 = 5 by omega, hs2, hs5]
        omega
      · have hr3 : 3 ≤ r := by omega
        have h1 := two_mul_eval_one_stern_le_add_one (n := r) (by omega)
        have h2 := two_mul_eval_one_stern_le_add_one (n := 2 * r + 1) (by omega)
        omega
    · have hsub : 2 * r + 1 + 1 = 2 * (r + 1) := by omega
      rw [hsub, stern_two_mul, eval_mul, eval_X, one_mul]
      by_cases hr1 : r = 1
      · subst hr1
        have hs2 : (OMA.S_oeis_a186891.stern 2).eval 1 = 1 := by
          rw [show (2 : ℕ) = 2 * 1 by omega, stern_two_mul, stern_one]; simp
        have hs3 : (OMA.S_oeis_a186891.stern 3).eval 1 = 2 := by
          rw [show (3 : ℕ) = 2 * 1 + 1 by omega, stern_two_mul_add_one, eval_add, stern_one, hs2]
          norm_num
        rw [show 2 * 1 + 1 = 3 by omega, show 1 + 1 = 2 by omega, hs3, hs2]
        omega
      · have hr2 : 2 ≤ r := by omega
        have h1 := two_mul_eval_one_stern_le_add_one (n := 2 * r + 1) (by omega)
        have h2 := two_mul_eval_one_stern_le_add_one (n := r + 1) (by omega)
        omega

private lemma coeff_zero_add_leadingCoeff_le_eval_one {P : ℤ[X]}
    (hnn : ∀ k, 0 ≤ P.coeff k) (hd : 1 ≤ P.natDegree) :
    P.coeff 0 + P.leadingCoeff ≤ P.eval 1 := by
  rw [eval_eq_sum_range, leadingCoeff]
  have hsimp : ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * (1 : ℤ) ^ i =
      ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i := by
    refine Finset.sum_congr rfl fun i _ => by simp
  rw [hsimp]
  have hsub : ({0, P.natDegree} : Finset ℕ) ⊆ Finset.range (P.natDegree + 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_range]
    omega
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hnn i)
  rwa [Finset.sum_pair (by omega)] at hle

private lemma no_degree_one_dvd_stern_prime {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p)
    {f : ℤ[X]} (hf1 : f.natDegree = 1) :
    ¬ (f ∣ OMA.S_oeis_a186891.stern p) := by
  rintro ⟨g, hg⟩
  have hsp_ne : OMA.S_oeis_a186891.stern p ≠ 0 := by
    intro h0
    have := eval_two_stern p
    rw [h0, eval_zero] at this
    omega
  have hf_ne : f ≠ 0 := fun h => hsp_ne (by rw [hg, h, zero_mul])
  have hg_ne : g ≠ 0 := fun h => hsp_ne (by rw [hg, h, mul_zero])
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · omega
    · exact hodd
  have hc0 : (OMA.S_oeis_a186891.stern p).coeff 0 = 1 := by
    rw [stern_coeff_zero, if_pos hp_odd]
  have hmul0 : f.coeff 0 * g.coeff 0 = 1 := by
    rw [← mul_coeff_zero, ← hg, hc0]
  set u : ℤ := f.coeff 0
  have hu_sq : u * u = 1 := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hmul0 with ⟨hu, _⟩ | ⟨hu, _⟩
    · rw [hu]; norm_num
    · rw [hu]; norm_num
  have hu_abs : |u| = 1 := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hmul0 with ⟨hu, _⟩ | ⟨hu, _⟩
    · rw [hu]; norm_num
    · rw [hu]; norm_num
  have hfeq : f = C (f.coeff 1) * X + C u :=
    eq_X_add_C_of_natDegree_le_one (le_of_eq hf1)
  have hfc1_ne : f.coeff 1 ≠ 0 := by
    have hlc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf_ne
    rwa [leadingCoeff, hf1] at hlc
  set a : ℤ := u * f.coeff 1
  have ha_ne : a ≠ 0 := by
    intro ha0
    have : u * a = 0 := by rw [ha0, mul_zero]
    have : u * u * f.coeff 1 = 0 := by ring_nf; linarith
    rw [hu_sq, one_mul] at this
    exact hfc1_ne this
  have hev2 : (p : ℤ) = (2 * f.coeff 1 + u) * g.eval 2 := by
    have h2 := eval_two_stern p
    rw [hg, eval_mul, hfeq] at h2
    simp only [eval_add, eval_mul, eval_C, eval_X] at h2
    linarith
  have hdvd_p : (2 * a + 1) ∣ (p : ℤ) := by
    refine ⟨u * g.eval 2, ?_⟩
    calc
      (p : ℤ) = (u * u) * (p : ℤ) := by rw [hu_sq, one_mul]
      _ = (u * u) * ((2 * f.coeff 1 + u) * g.eval 2) := by rw [hev2]
      _ = (u * (2 * f.coeff 1 + u)) * (u * g.eval 2) := by ring
      _ = (2 * a + 1) * (u * g.eval 2) := by
            have : u * (2 * f.coeff 1 + u) = 2 * (u * f.coeff 1) + u * u := by ring
            rw [this, hu_sq]
  have hdvd_nat : (2 * a + 1).natAbs ∣ p := by
    have := Int.natAbs_dvd_natAbs.mpr hdvd_p
    simpa using this
  rcases hp.eq_one_or_self_of_dvd _ hdvd_nat with habs1 | habsp
  · have hcases : 2 * a + 1 = 1 ∨ 2 * a + 1 = -1 := by omega
    rcases hcases with ha0 | ham1
    · exact ha_ne (by omega)
    · have ha_eq : a = -1 := by omega
      have hfc1_eq : f.coeff 1 = -u := by
        calc
          f.coeff 1 = (u * u) * f.coeff 1 := by rw [hu_sq, one_mul]
          _ = u * a := by ring
          _ = -u := by rw [ha_eq]; ring
      have hfev1 : f.eval 1 = 0 := by
        rw [hfeq]
        simp [hfc1_eq]
      have hspev1 : (OMA.S_oeis_a186891.stern p).eval 1 = 0 := by
        rw [hg, eval_mul, hfev1, zero_mul]
      have hpos1 := eval_one_stern_pos (n := p) (by omega)
      omega
  · have habs_ge : (p : ℤ) ≤ |2 * a + 1| := by
      have : ((2 * a + 1).natAbs : ℤ) = |2 * a + 1| := Int.natCast_natAbs (2 * a + 1)
      omega
    have htri : |2 * a + 1| ≤ 2 * |a| + 1 := by
      have := abs_add_le (2 * a) 1
      rw [abs_mul, show |(2 : ℤ)| = 2 by norm_num, show |(1 : ℤ)| = 1 by norm_num] at this
      exact this
    have ha_abs : |a| = |f.leadingCoeff| := by
      rw [show a = u * f.coeff 1 from rfl, abs_mul, hu_abs, one_mul, leadingCoeff, hf1]
    have hlc_mul : (OMA.S_oeis_a186891.stern p).leadingCoeff =
        f.leadingCoeff * g.leadingCoeff := by
      rw [hg, leadingCoeff_mul]
    have hglc_ne : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hg_ne
    have hglc_ge : 1 ≤ |g.leadingCoeff| := by
      have : 0 < |g.leadingCoeff| := abs_pos.mpr hglc_ne
      omega
    have hsplc_nn : 0 ≤ (OMA.S_oeis_a186891.stern p).leadingCoeff :=
      stern_coeff_nonneg p _
    have ha_le_lc : |a| ≤ (OMA.S_oeis_a186891.stern p).leadingCoeff := by
      have h1 : |f.leadingCoeff| ≤ |f.leadingCoeff| * |g.leadingCoeff| := by nlinarith [abs_nonneg f.leadingCoeff]
      have h2 : |f.leadingCoeff| * |g.leadingCoeff| =
          |(OMA.S_oeis_a186891.stern p).leadingCoeff| := by
        rw [hlc_mul, abs_mul]
      rw [abs_of_nonneg hsplc_nn] at h2
      linarith
    have hdeg_sp : 1 ≤ (OMA.S_oeis_a186891.stern p).natDegree := by
      rw [hg, natDegree_mul hf_ne hg_ne, hf1]
      omega
    have hsum_le := coeff_zero_add_leadingCoeff_le_eval_one (stern_coeff_nonneg p) hdeg_sp
    rw [hc0] at hsum_le
    have hs_bound := two_mul_eval_one_stern_le_sub_one hp7
    linarith

private lemma int_isUnit_of_mul_eq_one {a b : ℤ} (h : a * b = 1) : IsUnit a :=
  ⟨⟨a, b, h, mul_comm a b ▸ h⟩, rfl⟩

private lemma int_isUnit_of_mul_eq_one_right {a b : ℤ} (h : a * b = 1) : IsUnit b :=
  ⟨⟨b, a, mul_comm a b ▸ h, h⟩, rfl⟩

private lemma irreducible_of_natDegree_one_coeff_zero_one {P : ℤ[X]}
    (hd : P.natDegree = 1) (hc0 : P.coeff 0 = 1) :
    Irreducible P := by
  refine ⟨?_, ?_⟩
  · intro hu
    rcases Polynomial.isUnit_iff.mp hu with ⟨r, _, hr⟩
    rw [← hr, natDegree_C] at hd
    omega
  · intro f g hfg
    have hP_ne : P ≠ 0 := by
      intro h0
      rw [h0, coeff_zero] at hc0
      omega
    have hf_ne : f ≠ 0 := fun h => hP_ne (by rw [hfg, h, zero_mul])
    have hg_ne : g ≠ 0 := fun h => hP_ne (by rw [hfg, h, mul_zero])
    have hdeg : f.natDegree + g.natDegree = 1 := by
      rw [← natDegree_mul hf_ne hg_ne, ← hfg, hd]
    have hmul0 : f.coeff 0 * g.coeff 0 = 1 := by
      rw [← mul_coeff_zero, ← hfg, hc0]
    rcases Nat.eq_zero_or_pos f.natDegree with hf0 | hfp
    · left
      rw [Polynomial.isUnit_iff]
      refine ⟨f.coeff 0, int_isUnit_of_mul_eq_one hmul0, ?_⟩
      exact (eq_C_of_natDegree_eq_zero hf0).symm
    · right
      have hg0 : g.natDegree = 0 := by omega
      rw [Polynomial.isUnit_iff]
      refine ⟨g.coeff 0, int_isUnit_of_mul_eq_one_right hmul0, ?_⟩
      exact (eq_C_of_natDegree_eq_zero hg0).symm

private lemma irreducible_stern_two : Irreducible (OMA.S_oeis_a186891.stern 2) := by
  have hs2 : OMA.S_oeis_a186891.stern 2 = X := by
    rw [show (2 : ℕ) = 2 * 1 by omega, stern_two_mul, stern_one, mul_one]
  rw [hs2]
  refine ⟨?_, ?_⟩
  · intro hu
    rcases Polynomial.isUnit_iff.mp hu with ⟨r, _, hr⟩
    have := congr_arg natDegree hr
    simp at this
  · intro f g hfg
    have hf_ne : f ≠ 0 := fun h => by simp [h] at hfg
    have hg_ne : g ≠ 0 := fun h => by simp [h] at hfg
    have hdeg : f.natDegree + g.natDegree = 1 := by
      have := congr_arg natDegree hfg
      rw [natDegree_X, natDegree_mul hf_ne hg_ne] at this
      exact this.symm
    rcases Nat.eq_zero_or_pos f.natDegree with hf0 | hfp
    · left
      have hfeq := eq_C_of_natDegree_eq_zero hf0
      have hc1 := congr_arg (fun q : ℤ[X] => q.coeff 1) hfg
      rw [hfeq, coeff_X_one, coeff_C_mul] at hc1
      rw [Polynomial.isUnit_iff]
      exact ⟨f.coeff 0, int_isUnit_of_mul_eq_one hc1.symm, hfeq.symm⟩
    · right
      have hg0 : g.natDegree = 0 := by omega
      have hgeq := eq_C_of_natDegree_eq_zero hg0
      have hc1 := congr_arg (fun q : ℤ[X] => q.coeff 1) hfg
      rw [hgeq, mul_comm, coeff_X_one, coeff_C_mul] at hc1
      rw [Polynomial.isUnit_iff]
      exact ⟨g.coeff 0, int_isUnit_of_mul_eq_one hc1.symm, hgeq.symm⟩

private lemma irreducible_stern_three : Irreducible (OMA.S_oeis_a186891.stern 3) := by
  have hs3 : OMA.S_oeis_a186891.stern 3 = X + 1 := by
    rw [show (3 : ℕ) = 2 * 1 + 1 by omega, stern_two_mul_add_one, stern_one,
      show 1 + 1 = 2 * 1 by omega, stern_two_mul, stern_one, mul_one, add_comm]
  rw [hs3]
  refine irreducible_of_natDegree_one_coeff_zero_one ?_ ?_
  · compute_degree!
  · simp

private lemma irreducible_stern_five : Irreducible (OMA.S_oeis_a186891.stern 5) := by
  have hs5 : OMA.S_oeis_a186891.stern 5 = C 2 * X + 1 := by
    rw [show (5 : ℕ) = 2 * 2 + 1 by omega, stern_two_mul_add_one,
      show 2 + 1 = 2 * 1 + 1 by omega, stern_two_mul_add_one,
      show (2 : ℕ) = 2 * 1 by omega, stern_two_mul, stern_one, mul_one]
    ext k
    rcases k with _ | _ | k <;> simp <;> ring
  rw [hs5]
  refine irreducible_of_natDegree_one_coeff_zero_one ?_ ?_
  · compute_degree!
  · simp

private lemma irreducible_stern_of_natDegree_le_three {p : ℕ} (hp : p.Prime)
    (hd3 : (OMA.S_oeis_a186891.stern p).natDegree ≤ 3) :
    Irreducible (OMA.S_oeis_a186891.stern p) := by
  by_cases hp7 : 7 ≤ p
  · have hsp_ne : OMA.S_oeis_a186891.stern p ≠ 0 := by
      intro h0
      have := eval_two_stern p
      rw [h0, eval_zero] at this
      omega
    have hp_odd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with rfl | hodd
      · omega
      · exact hodd
    have hc0 : (OMA.S_oeis_a186891.stern p).coeff 0 = 1 := by
      rw [stern_coeff_zero, if_pos hp_odd]
    refine ⟨?_, ?_⟩
    · intro hu
      rcases Polynomial.isUnit_iff.mp hu with ⟨r, _, hr⟩
      have hev := eval_two_stern p
      rw [← hr, eval_C] at hev
      have hrc0 := hc0
      rw [← hr, coeff_C_zero] at hrc0
      omega
    · intro f g hfg
      have hf_ne : f ≠ 0 := fun h => hsp_ne (by rw [hfg, h, zero_mul])
      have hg_ne : g ≠ 0 := fun h => hsp_ne (by rw [hfg, h, mul_zero])
      have hdeg : f.natDegree + g.natDegree = (OMA.S_oeis_a186891.stern p).natDegree := by
        rw [hfg, natDegree_mul hf_ne hg_ne]
      have hmul0 : f.coeff 0 * g.coeff 0 = 1 := by
        rw [← mul_coeff_zero, ← hfg, hc0]
      by_cases hf0 : f.natDegree = 0
      · left
        rw [Polynomial.isUnit_iff]
        exact ⟨f.coeff 0, int_isUnit_of_mul_eq_one hmul0, (eq_C_of_natDegree_eq_zero hf0).symm⟩
      · by_cases hg0 : g.natDegree = 0
        · right
          rw [Polynomial.isUnit_iff]
          exact ⟨g.coeff 0, int_isUnit_of_mul_eq_one_right hmul0,
            (eq_C_of_natDegree_eq_zero hg0).symm⟩
        · exfalso
          by_cases hf1 : f.natDegree = 1
          · exact no_degree_one_dvd_stern_prime hp hp7 hf1 ⟨g, hfg⟩
          · have hg1 : g.natDegree = 1 := by omega
            exact no_degree_one_dvd_stern_prime hp hp7 hg1 ⟨f, by rw [hfg, mul_comm]⟩
  · have hle6 : p ≤ 6 := by omega
    interval_cases p
    · exact False.elim (Nat.not_prime_zero hp)
    · exact False.elim (Nat.not_prime_one hp)
    · exact irreducible_stern_two
    · exact irreducible_stern_three
    · exfalso; revert hp; decide
    · exact irreducible_stern_five
    · exfalso; revert hp; decide

private lemma main_from_hyps
    (h₁ : ∀ p : ℕ, p.Prime → p % 4 = 1 → ∀ f : ℤ[X],
      2 ≤ f.natDegree → f.natDegree + 2 ≤ (OMA.S_oeis_a186891.stern p).natDegree →
        ¬ (f ∣ OMA.S_oeis_a186891.stern p))
    (h₂ : ∀ p : ℕ, p.Prime → p % 4 = 3 → ∀ f : ℤ[X],
      2 ≤ f.natDegree → f.natDegree + 2 ≤ (OMA.S_oeis_a186891.stern p).natDegree →
        ¬ (f ∣ OMA.S_oeis_a186891.stern p)) :
    type_of% @OMA.S_oeis_a186891.main := by
  intro p hp
  by_cases hd3 : (OMA.S_oeis_a186891.stern p).natDegree ≤ 3
  · exact irreducible_stern_of_natDegree_le_three hp hd3
  · have hp7 : 7 ≤ p := by
      by_contra hlt7
      have hle6 : p ≤ 6 := by omega
      interval_cases p
      · exact Nat.not_prime_zero hp
      · exact Nat.not_prime_one hp
      · have : (OMA.S_oeis_a186891.stern 2).natDegree ≤ 3 := by
          rw [show (2 : ℕ) = 2 * 1 by omega, stern_two_mul, stern_one, mul_one]; simp
        exact hd3 this
      · have : (OMA.S_oeis_a186891.stern 3).natDegree ≤ 3 := by
          rw [show (3 : ℕ) = 2 * 1 + 1 by omega, stern_two_mul_add_one, stern_one,
            show 1 + 1 = 2 * 1 by omega, stern_two_mul, stern_one, mul_one]
          compute_degree!
        exact hd3 this
      · revert hp; decide
      · have : (OMA.S_oeis_a186891.stern 5).natDegree ≤ 3 := by
          rw [show (5 : ℕ) = 2 * 2 + 1 by omega, stern_two_mul_add_one,
            show 2 + 1 = 2 * 1 + 1 by omega, stern_two_mul_add_one,
            show (2 : ℕ) = 2 * 1 by omega, stern_two_mul, stern_one, mul_one]
          compute_degree!
        exact hd3 this
      · revert hp; decide
    have hsp_ne : OMA.S_oeis_a186891.stern p ≠ 0 := by
      intro h0
      have := eval_two_stern p
      rw [h0, eval_zero] at this
      omega
    have hp_odd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with rfl | hodd
      · omega
      · exact hodd
    have hc0 : (OMA.S_oeis_a186891.stern p).coeff 0 = 1 := by
      rw [stern_coeff_zero, if_pos hp_odd]
    refine ⟨?_, ?_⟩
    · intro hu
      rcases Polynomial.isUnit_iff.mp hu with ⟨r, _, hr⟩
      have hev := eval_two_stern p
      rw [← hr, eval_C] at hev
      have hrc0 := hc0
      rw [← hr, coeff_C_zero] at hrc0
      omega
    · intro f g hfg
      have hf_ne : f ≠ 0 := fun h => hsp_ne (by rw [hfg, h, zero_mul])
      have hg_ne : g ≠ 0 := fun h => hsp_ne (by rw [hfg, h, mul_zero])
      have hdeg : f.natDegree + g.natDegree = (OMA.S_oeis_a186891.stern p).natDegree := by
        rw [hfg, natDegree_mul hf_ne hg_ne]
      have hmul0 : f.coeff 0 * g.coeff 0 = 1 := by
        rw [← mul_coeff_zero, ← hfg, hc0]
      by_cases hf0 : f.natDegree = 0
      · left
        rw [Polynomial.isUnit_iff]
        exact ⟨f.coeff 0, int_isUnit_of_mul_eq_one hmul0, (eq_C_of_natDegree_eq_zero hf0).symm⟩
      · by_cases hg0 : g.natDegree = 0
        · right
          rw [Polynomial.isUnit_iff]
          exact ⟨g.coeff 0, int_isUnit_of_mul_eq_one_right hmul0,
            (eq_C_of_natDegree_eq_zero hg0).symm⟩
        · exfalso
          by_cases hf1 : f.natDegree = 1
          · exact no_degree_one_dvd_stern_prime hp hp7 hf1 ⟨g, hfg⟩
          · by_cases hg1 : g.natDegree = 1
            · exact no_degree_one_dvd_stern_prime hp hp7 hg1 ⟨f, by rw [hfg, mul_comm]⟩
            · have hf2 : 2 ≤ f.natDegree := by omega
              have hfg2 : f.natDegree + 2 ≤ (OMA.S_oeis_a186891.stern p).natDegree := by omega
              have hmod4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
              rcases hmod4 with hm1 | hm3
              · exact h₁ p hp hm1 f hf2 hfg2 ⟨g, hfg⟩
              · exact h₂ p hp hm3 f hf2 hfg2 ⟨g, hfg⟩

namespace OMA.R_oeis_a186891_R1

/-- Exclusion of higher-degree proper divisors (degree ≥ 2 and codimension ≥ 2) of Stern polynomials B(p, x) for primes p ≡ 1 (mod 4). -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 1 → ∀ f : Polynomial ℤ,
    2 ≤ f.natDegree → f.natDegree + 2 ≤ (OMA.S_oeis_a186891.stern p).natDegree →
      ¬ (f ∣ OMA.S_oeis_a186891.stern p)

/-- Exclusion of higher-degree proper divisors (degree ≥ 2 and codimension ≥ 2) of Stern polynomials B(p, x) for primes p ≡ 3 (mod 4). -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 3 → ∀ f : Polynomial ℤ,
    2 ≤ f.natDegree → f.natDegree + 2 ≤ (OMA.S_oeis_a186891.stern p).natDegree →
      ¬ (f ∣ OMA.S_oeis_a186891.stern p)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a186891.main :=
  main_from_hyps

private lemma necessity_of_hyps
    (hmain : ∀ p : ℕ, p.Prime → Irreducible (OMA.S_oeis_a186891.stern p)) :
    H1 ∧ H2 := by
  have haux : ∀ p : ℕ, p.Prime → ∀ f : Polynomial ℤ,
      2 ≤ f.natDegree → f.natDegree + 2 ≤ (OMA.S_oeis_a186891.stern p).natDegree →
        ¬ (f ∣ OMA.S_oeis_a186891.stern p) := by
    intro p hp f hf2 hfg2 ⟨g, hfg⟩
    have hirr := hmain p hp
    have hsp_ne : OMA.S_oeis_a186891.stern p ≠ 0 := hirr.ne_zero
    have hf_ne : f ≠ 0 := fun h => hsp_ne (by rw [hfg, h, zero_mul])
    have hg_ne : g ≠ 0 := fun h => hsp_ne (by rw [hfg, h, mul_zero])
    have hdeg : f.natDegree + g.natDegree = (OMA.S_oeis_a186891.stern p).natDegree := by
      rw [hfg, natDegree_mul hf_ne hg_ne]
    rcases hirr.isUnit_or_isUnit hfg with huf | hug
    · rcases Polynomial.isUnit_iff.mp huf with ⟨r, _, hr⟩
      rw [← hr, natDegree_C] at hf2
      omega
    · rcases Polynomial.isUnit_iff.mp hug with ⟨r, _, hr⟩
      rw [← hr, natDegree_C] at hdeg
      omega
  exact ⟨fun p hp _ => haux p hp, fun p hp _ => haux p hp⟩

end OMA.R_oeis_a186891_R1
