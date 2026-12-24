import OMAReductions.R_oeis_a066919_R1_H1_R1_H2_R1

/-!
For an odd B-smooth divisor N of x^m − 1, all prime powers of N divide
(x^(B!) − 1)m, by Fermat and lifting the exponent. Apply this to the
entire geometric sum. Even at base two, the exponential lower bound
then gives a uniform bound on the number of terms.
-/

private lemma lift_dvd {x a b : ℕ} (hx : 1 ≤ x) (h : a ∣ b) :
    x^a - 1 ∣ x^b - 1 := by
  obtain ⟨k,rfl⟩ := h
  rw [pow_mul, ← geom_sum_mul_of_one_le (show 1 ≤ x^a by exact Nat.one_le_pow _ _ hx)]
  exact Nat.dvd_mul_left _ _

private lemma smooth_part {x m N B : ℕ} (hx : 2 ≤ x) (hm : 0 < m)
    (odd : Odd N) (hn : N ∣ x^m-1)
    (smooth : ∀ q : ℕ, q.Prime → q ∣ N → q ≤ B) :
    N ∣ (x^B.factorial - 1)*m := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro q k hq h
  by_cases hk : k = 0
  · simp [hk]
  have qn := Nat.dvd_of_pow_dvd (show 1 ≤ k by omega) h
  have qo := odd.of_dvd_nat qn
  have qx : ¬ q ∣ x := by
    intro hd
    have d := hd.trans (dvd_pow_self x hm.ne')
    exact hq.not_dvd_one ((Nat.dvd_sub_iff_right (show 1 ≤ x^m by exact Nat.one_le_pow _ _ (by omega)) d).mp (qn.trans hn))
  have cp := (hq.coprime_iff_not_dvd.mpr qx).symm
  have flt : q ∣ x^(q-1) - 1 :=
    Nat.dvd_of_mod_eq_zero (Nat.pow_card_sub_one_sub_one_mod_card hq cp)
  have f : q ∣ x^B.factorial - 1 :=
    flt.trans (lift_dvd (by omega) (Nat.dvd_factorial (Nat.sub_pos_of_lt hq.one_lt)
      ((Nat.sub_le _ _).trans (smooth q hq qn))))
  have dl : q^k ∣ (x^B.factorial)^m - 1^m := by
    rw [one_pow, ← pow_mul]
    exact (h.trans hn).trans (lift_dvd (by omega) (Nat.dvd_mul_left _ _))
  apply pow_dvd_of_le_emultiplicity
  rw [emultiplicity_mul (Nat.prime_iff.mp hq),
    ← Nat.emultiplicity_pow_sub_pow hq qo f (fun d => qx (hq.dvd_of_dvd_pow d)) m]
  exact le_emultiplicity_of_pow_dvd dl

private lemma exp_bound (u : ℕ) (hu : 3 ≤ u) : 2*u+1 ≤ 2^u := by
  induction u, hu using Nat.le_induction with
  | base => decide
  | succ u hu ih => rw [pow_succ]; omega

theorem OMA.solution : OMA.R_oeis_a066919_R1_H1_R1_H2_R1.H1 := by
  intro p e B hp odd smooth
  let S := ∑ i ∈ Finset.range (e+1), p^i
  let F := B.factorial
  have hf : 0 < F := Nat.factorial_pos B
  have hdiv : S ∣ p^(e+1)-1 := ⟨p-1, (geom_sum_mul_of_one_le (by omega) _).symm⟩
  have h1 : 1 < p^F := Nat.one_lt_pow hf.ne' hp
  have upper : S ≤ (p^F-1)*(e+1) :=
    Nat.le_of_dvd (Nat.mul_pos (Nat.sub_pos_of_lt h1) (by omega))
      (smooth_part hp (by omega) odd hdiv smooth)
  have lower : p^e ≤ S := by
    dsimp [S]
    rw [Finset.sum_range_succ]
    omega
  by_contra! h
  change 2*F+1 < e at h
  let u := e-F
  have eu : e = F+u := by dsimp [u]; omega
  have hu : 3 ≤ u := by omega
  have he : e+1 ≤ p^u :=
    le_trans (by omega) ((exp_bound u hu).trans (Nat.pow_le_pow_left hp u))
  have big : (p^F-1)*(e+1) < p^e := by
    calc
      _ < p^F*(e+1) := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      _ ≤ p^F*p^u := Nat.mul_le_mul_left _ he
      _ = p^e := by rw [← pow_add, ← eu]
  exact (not_le_of_gt big) (lower.trans upper)
