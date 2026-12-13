import OMAStatements.S_oeis_a111018

/- L. Edson Jeffery's conjecture, first proved in #21185 using Lucas's theorem.
The adjacent central binomial identity comes from the shortening in #205325.
We prove the converse as well. Two consecutive central binomial coefficients
detect divisibility of the Catalan number, since their respective multipliers
are n+1 and 4n+2, which cannot both vanish modulo three. -/

private theorem central (n : ℕ) : 3 ∣ n.centralBinom ↔ 2 ∈ Nat.digits 3 n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain rfl | hn := Nat.eq_zero_or_pos n
    · decide
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have step := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 3) (n := 2*n) (k := n)
    rw [Nat.centralBinom_eq_two_mul_choose, step.dvd_iff (dvd_refl 3),
      Nat.digits_def' (by decide : 1 < 3) hn, List.mem_cons]
    by_cases h : n % 3 = 2
    · simp [h, show 2*n % 3 = 1 by omega]
    · rw [show 2*n / 3 = 2*(n/3) by omega, ← Nat.centralBinom_eq_two_mul_choose,
        Nat.prime_three.dvd_mul, ih (n/3) (by omega)]
      rcases (show n % 3 = 0 ∨ n % 3 = 1 by omega) with r | r
      · simp [r, show 2*n % 3 = 0 by omega]
      · norm_num [r, show 2*n % 3 = 2 by omega]

private theorem criterion (n : ℕ) :
    3 ∣ catalan n ↔ 2 ∈ Nat.digits 3 n ∧ 2 ∈ Nat.digits 3 (n+1) := by
  have succ : (n+1).centralBinom = 2*(2*n+1)*catalan n := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n)
    rw [Nat.succ_mul_centralBinom_succ, ← succ_mul_catalan_eq_centralBinom]
    simp only [Nat.succ_eq_add_one]
    ac_rfl
  rw [← central, ← central, succ, ← succ_mul_catalan_eq_centralBinom,
    Nat.prime_three.dvd_mul, Nat.prime_three.dvd_mul]
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a111018.main := by
  constructor
  · exact fun n h k => (criterion n).2 ⟨h, k⟩
  · exact fun n h k => (criterion n).2 ⟨Classical.byContradiction h, Classical.byContradiction k⟩
