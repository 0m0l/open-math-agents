import OMAReductions.R_oeis_a384955_R1_H2_R1

-- Credit: @damred
open OMA.S_oeis_a384955

private def sd (p n : ℕ) := (Nat.digits p n).sum

-- Peel off a fixed number of low digits and bound the rest by the quotient.
private theorem peel (p : ℕ) (hp : 1 < p) (n k : ℕ) :
    sd p n ≤ k * (p - 1) + n / p ^ k := by
  induction k generalizing n with
  | zero => simpa [sd] using Nat.digit_sum_le p n
  | succ k ih =>
    by_cases hz : n = 0
    · simp [sd, hz]
    have h := ih (n / p)
    rw [Nat.div_div_eq_div_mul] at h
    rw [pow_succ', Nat.succ_mul]
    unfold sd at *
    rw [Nat.digits_def' hp (Nat.pos_of_ne_zero hz), List.sum_cons]
    have := Nat.mod_lt n (by omega : 0 < p)
    omega

private theorem sum_bound (n : ℕ) (hn : 25 ≤ n) :
    28 * sd 2 n + 6 * sd 3 n < 3 * n + 7 * sd 5 n + 68 := by
  by_cases h : n < 64
  · have small : ∀ i : Fin 64, 25 ≤ i.val →
        28 * sd 2 i.val + 6 * sd 3 i.val < 3 * i.val + 7 * sd 5 i.val + 68 := by
      decide +kernel
    exact small ⟨n, h⟩ hn
  have b := peel 2 (by decide) n 5
  have c := peel 3 (by decide) n 3
  norm_num at b c
  omega

-- Combine the three bases so that 4, 8 and 9 give equality.
-- A units digit of 5 contributes an extra 52.
private theorem digit_bound (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10) :
    3 * ds.sum + 7 * (ds.map (sd 5)).sum + (if 5 ∈ ds then 52 else 0) ≤
      28 * (ds.map (sd 2)).sum + 6 * (ds.map (sd 3)).sum := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have tab : ∀ i : Fin 10, 3 * i.val + 7 * sd 5 i.val +
        (if i.val = 5 then 52 else 0) ≤ 28 * sd 2 i.val + 6 * sd 3 i.val := by
      decide +kernel
    have e : 3 * d + 7 * sd 5 d + (if d = 5 then 52 else 0) ≤
        28 * sd 2 d + 6 * sd 3 d := tab ⟨d, hd d (by simp)⟩
    have t := ih fun i hi => hd i (by simp [hi])
    simp only [List.sum_cons, List.map_cons, List.mem_cons]
    split_ifs at * <;> first | omega | tauto

-- Legendre's formula applied to the numerator and all denominator factors.
private theorem balance (p : ℕ) (hp : p.Prime) (m : ℕ) (ha : a m ≠ 0) :
    (p - 1) * (a m).factorization p + sd p (Nat.digits 10 m).sum =
      ((Nat.digits 10 m).map (sd p)).sum := by
  have : Fact p.Prime := ⟨hp⟩
  have leg (n : ℕ) : (p - 1) * n.factorial.factorization p + sd p n = n := by
    rw [Nat.factorization_def _ hp, sub_one_mul_padicValNat_factorial]
    exact Nat.sub_add_cancel (Nat.digit_sum_le p n)
  have den (ds : List ℕ) :
      (ds.map Nat.factorial).prod ∣ ds.sum.factorial ∧
      (p - 1) * (ds.map Nat.factorial).prod.factorization p +
        (ds.map (sd p)).sum = ds.sum := by
    induction ds with
    | nil => simp
    | cons d ds ih =>
      have nz := ne_zero_of_dvd_ne_zero (Nat.factorial_ne_zero _) ih.1
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      refine ⟨(Nat.mul_dvd_mul_left _ ih.1).trans
        (Nat.factorial_mul_factorial_dvd_factorial_add d ds.sum), ?_⟩
      rw [Nat.factorization_mul (Nat.factorial_ne_zero d) nz, Finsupp.add_apply, mul_add]
      exact (add_add_add_comm _ _ _ _).trans (congrArg₂ (· + ·) (leg d) ih.2)
  obtain ⟨hd, hv⟩ := den (Nat.digits 10 m)
  have nz := ne_zero_of_dvd_ne_zero (Nat.factorial_ne_zero _) hd
  have eq : (Nat.digits 10 m).sum.factorial =
      a m * ((Nat.digits 10 m).map Nat.factorial).prod := (Nat.div_mul_cancel hd).symm
  have num := leg (Nat.digits 10 m).sum
  rw [eq, Nat.factorization_mul ha nz, Finsupp.add_apply, mul_add] at num
  omega

theorem OMA.solution : OMA.R_oeis_a384955_R1_H2_R1.H1 := by
  intro m hm h5 odd big h9 eq
  have ha : a m ≠ 0 := by rw [eq]; positivity
  have units : 5 ∈ Nat.digits 10 m := by
    have e : m % 10 = 5 := by omega
    rw [Nat.digits_def' (by decide : 1 < 10) hm, e]
    exact List.mem_cons_self
  have v3 : (a m).factorization 3 ≤ 1 := by
    by_contra! h
    have div : 3 ^ 2 ∣ a m :=
      (Nat.prime_three.pow_dvd_iff_le_factorization ha).mpr h
    rw [eq] at div
    have cop : Nat.Coprime (3 ^ 2) 10 := by decide
    exact h9 ((Nat.nine_dvd_iff m).mp ((cop.pow_right _).dvd_of_dvd_mul_left div))
  have v5 : (a m).factorization 2 + 1 ≤ (a m).factorization 5 := by
    apply (show Nat.Prime 5 by decide).pow_dvd_iff_le_factorization ha |>.mp
    generalize (a m).factorization 2 = k at eq ⊢
    rw [eq, pow_succ]
    exact Nat.mul_dvd_mul (pow_dvd_pow_of_dvd (by decide : 5 ∣ 10) k) h5
  have d := digit_bound (Nat.digits 10 m) fun _ hd => Nat.digits_lt_base (by decide) hd
  rw [if_pos units] at d
  have b := balance 2 Nat.prime_two m ha
  have c := balance 3 Nat.prime_three m ha
  have f := balance 5 (by decide) m ha
  have s := sum_bound _ big
  omega
