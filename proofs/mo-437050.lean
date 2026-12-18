import OMAStatements.S_mo_437050

-- Problem: a conjectured formula for A329369 (MathOverflow 437050)
-- Proof idea by codex (channel, 2026-11-29): polynomials G_n with G_0 = 1, G_(2n) = E G_n,
-- G_(2n+1) = J G_n, where E p = p + X p' and J p = -((1+X) E p + X p). Then
-- (k-1)! T(n,k) = (-1)^wt(n) [X^(k-1)] (1+X) G_n, the operators satisfy E J = J E + J + E,
-- which gives the recurrence of a(n) for G_n(-1), and the alternating sum is G_n(-1).

namespace OMA.P437050

open OMA.S_mo_437050 Polynomial

noncomputable def E (p : ℚ[X]) : ℚ[X] := p + X * derivative p

noncomputable def J (p : ℚ[X]) : ℚ[X] := -((1 + X) * E p + X * p)

noncomputable def G : ℕ → ℚ[X]
  | 0 => 1
  | n + 1 => if (n + 1) % 2 = 1 then J (G ((n + 1) / 2)) else E (G ((n + 1) / 2))
decreasing_by all_goals omega

theorem G_odd (s : ℕ) : G (2 * s + 1) = J (G s) := by
  rw [G, if_pos (by omega), show (2 * s + 1) / 2 = s by omega]

theorem G_even (s : ℕ) : G (2 * s) = E (G s) := by
  rcases s with _ | t
  · simp [G, E]
  · rw [show 2 * (t + 1) = (2 * t + 1) + 1 by ring, G, if_neg (by omega),
      show (2 * t + 1 + 1) / 2 = t + 1 by omega]

theorem EJ (p : ℚ[X]) : E (J p) = J (E p) + J p + E p := by
  simp only [E, J, derivative_neg, derivative_add, derivative_mul, derivative_X, derivative_one]
  ring

theorem E_add (p q : ℚ[X]) : E (p + q) = E p + E q := by
  simp only [E, derivative_add]
  ring

theorem wt_odd (s : ℕ) : wt (2 * s + 1) = wt s + 1 := by
  unfold wt
  rw [Nat.digits_def' (by norm_num) (by omega), show (2 * s + 1) % 2 = 1 by omega,
    show (2 * s + 1) / 2 = s by omega]
  simp [add_comm]

theorem wt_even (s : ℕ) : wt (2 * s) = wt s := by
  rcases s with _ | t
  · rfl
  · unfold wt
    rw [Nat.digits_def' (by norm_num) (by omega), show (2 * (t + 1)) % 2 = 0 by omega,
      show (2 * (t + 1)) / 2 = t + 1 by omega]
    simp

theorem T_one (n : ℕ) : T n 1 = 1 := by
  rcases n with _ | n <;> simp [T]

theorem c1 (Q : ℚ[X]) (j : ℕ) : ((1 + X) * Q).coeff (j + 1) = Q.coeff (j + 1) + Q.coeff j := by
  simp [add_mul, coeff_X_mul]

theorem c0 (Q : ℚ[X]) : ((1 + X) * Q).coeff 0 = Q.coeff 0 := by
  simp [add_mul]

theorem cO (R : ℚ[X]) (j : ℕ) : ((1 + X) * (R + X * derivative R)).coeff (j + 1) =
    (j + 2) * R.coeff (j + 1) + (j + 1) * R.coeff j := by
  rw [c1]
  rcases j with _ | j <;> simp [coeff_X_mul, coeff_derivative] <;> ring

theorem cO0 (R : ℚ[X]) : ((1 + X) * (R + X * derivative R)).coeff 0 = R.coeff 0 := by
  rw [c0]; simp

theorem cE (R : ℚ[X]) (j : ℕ) : (R + X * (1 + X) * derivative R).coeff (j + 1) =
    (j + 2) * R.coeff (j + 1) + j * R.coeff j := by
  rw [mul_assoc, coeff_add, coeff_X_mul]
  rcases j with _ | j
  · rw [c0]; simp [coeff_derivative]; ring
  · rw [c1]; simp [coeff_derivative]; ring

theorem cE0 (R : ℚ[X]) : (R + X * (1 + X) * derivative R).coeff 0 = R.coeff 0 := by
  rw [mul_assoc]; simp

theorem idO (p : ℚ[X]) :
    (1 + X) * J p = -((1 + X) * ((1 + X) * p + X * derivative ((1 + X) * p))) := by
  simp only [J, E, derivative_add, derivative_mul, derivative_X, derivative_one]
  ring

theorem idE (p : ℚ[X]) :
    (1 + X) * ((1 + X) * E p) = (1 + X) * p + X * (1 + X) * derivative ((1 + X) * p) := by
  simp only [E, derivative_add, derivative_mul, derivative_X, derivative_one]
  ring

theorem key : ∀ n j : ℕ,
    (j.factorial : ℚ) * T n (j + 1) = (-1) ^ wt n * ((1 + X) * G n).coeff j := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | m
    · intro j
      rcases j with _ | _ | j <;> simp [T, G, wt, coeff_one, coeff_X]
    · have hlt : (m + 1) / 2 < m + 1 := by omega
      have ih' := ih _ hlt
      by_cases hodd : (m + 1) % 2 = 1
      · have hN : m + 1 = 2 * ((m + 1) / 2) + 1 := by omega
        intro j
        rw [hN, G_odd, wt_odd, idO, ← hN]
        rcases j with _ | j
        · have h0 := ih' 0
          rw [T_one] at h0 ⊢
          rw [coeff_neg, cO0, pow_succ]
          linear_combination h0
        · have h0 := ih' j
          have h1 := ih' (j + 1)
          rw [Nat.factorial_succ] at h1
          rw [T, if_pos hodd, coeff_neg, cO, pow_succ, Nat.factorial_succ]
          push_cast at h1 ⊢
          linear_combination ((j : ℚ) + 2) * h1 + ((j : ℚ) + 1) * h0
      · have hN : m + 1 = 2 * ((m + 1) / 2) := by omega
        have hQ := idE (G ((m + 1) / 2))
        intro j
        induction j with
        | zero =>
          have h0 := ih' 0
          rw [T_one] at h0 ⊢
          have e0 : ((1 + X) * G (m + 1)).coeff 0 = ((1 + X) * G ((m + 1) / 2)).coeff 0 := by
            rw [← c0 ((1 + X) * G (m + 1))]
            conv_lhs => rw [hN, G_even, hQ]
            rw [cE0]
          have ew : wt (m + 1) = wt ((m + 1) / 2) := by
            conv_lhs => rw [hN, wt_even]
          rw [e0, ew]
          exact h0
        | succ j ihj =>
          have h0 := ih' j
          have h1 := ih' (j + 1)
          have e1 : ((1 + X) * G (m + 1)).coeff (j + 1) + ((1 + X) * G (m + 1)).coeff j =
              ((j : ℚ) + 2) * ((1 + X) * G ((m + 1) / 2)).coeff (j + 1) +
                (j : ℚ) * ((1 + X) * G ((m + 1) / 2)).coeff j := by
            rw [← c1 ((1 + X) * G (m + 1))]
            conv_lhs => rw [hN, G_even, hQ]
            rw [cE]
          have ew : wt (m + 1) = wt ((m + 1) / 2) := by
            conv_lhs => rw [hN, wt_even]
          rw [ew] at ihj ⊢
          have hT : ((j + 1).factorial : ℚ) * T (m + 1) (j + 2) =
              (j + 2) * (((j + 1).factorial : ℚ) * T ((m + 1) / 2) (j + 2)) +
                (j + 1) * ((j.factorial : ℚ) * T ((m + 1) / 2) (j + 1)) -
                ((j.factorial : ℚ) * T (m + 1) (j + 1) +
                  (j.factorial : ℚ) * T ((m + 1) / 2) (j + 1)) := by
            rw [T, if_neg hodd, Nat.factorial_succ]
            push_cast
            field_simp
          rw [hT, h0, h1, ihj]
          linear_combination -((-1 : ℚ) ^ wt ((m + 1) / 2)) * e1

theorem Erec : ∀ h : ℕ, 1 ≤ h →
    E (G h) = G h + G (h - 2 ^ h.factorization 2) + G (2 * h - 2 ^ h.factorization 2) := by
  intro h
  induction h using Nat.strong_induction_on with
  | _ h ih =>
    intro hh
    rcases Nat.even_or_odd' h with ⟨s, rfl | rfl⟩
    · have hs : 1 ≤ s := by omega
      have hf : (2 * s).factorization 2 = s.factorization 2 + 1 := by
        rw [Nat.factorization_mul (by norm_num) (by omega)]
        simp [Nat.Prime.factorization_self Nat.prime_two, add_comm]
      have hle : 2 ^ s.factorization 2 ≤ s := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd s 2)
      have h1 := ih s (by omega) hs
      rw [hf, pow_succ, G_even s, h1, E_add, E_add, ← G_even, ← G_even, ← G_even, ← h1,
        ← G_even s]
      congr 2 <;> congr 1 <;> omega
    · have hf : (2 * s + 1).factorization 2 = 0 :=
        Nat.factorization_eq_zero_of_not_dvd (by omega)
      rw [hf, pow_zero, show 2 * s + 1 - 1 = 2 * s by omega,
        show 2 * (2 * s + 1) - 1 = 2 * (2 * s) + 1 by omega, G_odd, G_odd, G_even, EJ]
      ring

theorem evalJ (p : ℚ[X]) : (J p).eval (-1) = p.eval (-1) := by
  simp [J, E]

theorem a_eq : ∀ n : ℕ, (a n : ℚ) = (G n).eval (-1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | m
    · simp [a, G]
    · by_cases hodd : (m + 1) % 2 = 1
      · have hN : m + 1 = 2 * ((m + 1) / 2) + 1 := by omega
        rw [a, if_pos hodd, ih _ (by omega)]
        conv_rhs => rw [hN, G_odd, evalJ]
      · have hN : m + 1 = 2 * ((m + 1) / 2) := by omega
        have hh : 1 ≤ (m + 1) / 2 := by omega
        have hpos : 1 ≤ 2 ^ ((m + 1) / 2).factorization 2 := Nat.one_le_two_pow
        rw [a, if_neg hodd]
        push_cast
        rw [ih _ (by omega), ih _ (by omega), ih _ (by omega)]
        conv_rhs => rw [hN, G_even, Erec _ hh]
        rw [eval_add, eval_add, ← hN]

theorem degXD (p : ℚ[X]) : (X * derivative p).natDegree ≤ p.natDegree := by
  by_cases h : p.natDegree = 0
  · rw [derivative_of_natDegree_zero h]; simp
  · have h1 := natDegree_derivative_lt h
    have h2 := natDegree_mul_le (p := (X : ℚ[X])) (q := derivative p)
    rw [natDegree_X] at h2
    omega

theorem deg1X : ((1 : ℚ[X]) + X).natDegree ≤ 1 :=
  natDegree_add_le_of_degree_le (by simp) (by simp)

theorem degE (p : ℚ[X]) : (E p).natDegree ≤ p.natDegree :=
  natDegree_add_le_of_degree_le le_rfl (degXD p)

theorem degJ (p : ℚ[X]) : (J p).natDegree ≤ p.natDegree + 1 := by
  rw [J, natDegree_neg]
  refine natDegree_add_le_of_degree_le ?_ ?_
  · have := natDegree_mul_le (p := (1 : ℚ[X]) + X) (q := E p)
    have := degE p
    have := deg1X
    omega
  · have := natDegree_mul_le (p := (X : ℚ[X])) (q := p)
    rw [natDegree_X] at this
    omega

theorem degG : ∀ n : ℕ, (G n).natDegree ≤ wt n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | m
    · simp [G]
    · have h := ih ((m + 1) / 2) (by omega)
      by_cases hodd : (m + 1) % 2 = 1
      · have hN : m + 1 = 2 * ((m + 1) / 2) + 1 := by omega
        rw [hN, G_odd, wt_odd]
        exact (degJ _).trans (by omega)
      · have hN : m + 1 = 2 * ((m + 1) / 2) := by omega
        rw [hN, G_even, wt_even]
        exact (degE _).trans h

end OMA.P437050

open OMA.S_mo_437050 OMA.P437050 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_437050.main := by
  intro n
  have hdeg : (derivative (X * ((1 + X) * G n))).natDegree < wt n + 2 := by
    have h1 := natDegree_derivative_le (X * ((1 + X) * G n))
    have h2 := natDegree_mul_le (p := (X : ℚ[X])) (q := (1 + X) * G n)
    have h3 := natDegree_mul_le (p := (1 : ℚ[X]) + X) (q := G n)
    have h4 := degG n
    have h5 := deg1X
    rw [natDegree_X] at h2
    omega
  have hev : (derivative (X * ((1 + X) * G n))).eval (-1) = -(G n).eval (-1) := by
    simp [derivative_mul]
  have hI : Finset.Icc 1 (wt n + 2) = Finset.Ico (0 + 1) (wt n + 2 + 1) := by
    ext k; simp
  rw [a_eq, ← neg_neg ((G n).eval (-1)), ← hev, eval_eq_sum_range' hdeg, hI,
    ← Finset.sum_Ico_add' _ 0 (wt n + 2) 1, ← Finset.range_eq_Ico, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < wt n + 2 := Finset.mem_range.mp hi
  have hk := key n i
  have he : wt n + 2 - (i + 1) = wt n + 1 - i := by omega
  rw [he]
  have h1 : (-1 : ℚ) ^ wt n * (-1) ^ (wt n + 1 - i) * (-1) ^ i = -1 := by
    rw [mul_assoc, ← pow_add, ← pow_add, show wt n + (wt n + 1 - i + i) = 2 * wt n + 1 by omega,
      pow_succ, pow_mul]
    simp
  have h2 : (-1 : ℚ) ^ i * (-1) ^ i = 1 := by
    rw [← mul_pow]; simp
  rw [coeff_derivative, coeff_X_mul, Nat.factorial_succ]
  push_cast
  linear_combination -(((i : ℚ) + 1) * (-1) ^ (wt n + 1 - i)) * hk -
    ((i : ℚ) + 1) * ((1 + X) * G n).coeff i *
      ((-1 : ℚ) ^ i * h1 - (-1) ^ wt n * (-1) ^ (wt n + 1 - i) * h2)
