import OMAStatements.S_oeis_a380902

-- Credit: @CubeJerry

/-!
# A380902: a counterexample to the prime-factor restriction

The list `[3, 3, 5, P, Q]` consists entirely of primes, and its product equals the
sum of the squares of its entries. Its product is greater than 27. This refutes
the fourth conjunct of the registered statement; the first three conjectures
are not resolved here.

The constants `A380902Core.P` and `A380902Core.Q` are the consecutive terms
`u 54` and `u 55` of `u 0 = u 1 = 1`, `u (n + 2) = 45 * u (n + 1) - u n`.
This recurrence comes from Vieta mutations of the seed `(1, 1, 3, 3, 5)`.
The proof below certifies the explicit integers directly, including primality.
Each unit condition of a certificate is checked by evaluating the power with
`reduce_mod_char` and the coprimality with `norm_num`.

Earlier desk note 60581 proposed Vieta mutations to
investigate infinitude. The present counterexample addresses the separate
restriction on representations whose factors are all prime.

Source: https://oeis.org/A380902.
-/

namespace A380902Pocklington

/-- A partial-factorization primality certificate, expressed through a root of unity whose
order exceeds the square root of the candidate. Unit differences ensure that the same order
is retained after reduction modulo any divisor. -/
theorem prime_of_order_certificate (n F : ℕ) (a : ZMod n)
    (hn : 2 ≤ n) (hF : n < F ^ 2) (ha : a ^ F = 1)
    (hd : ∀ q : ℕ, q.Prime → q ∣ F → IsUnit (a ^ (F / q) - 1)) : n.Prime := by
  have hFpos : 0 < F := by
    by_contra h
    have h0 : F = 0 := Nat.eq_zero_of_not_pos h
    simp [h0] at hF
  have hFsqrt : Nat.sqrt n < F := Nat.sqrt_lt'.mpr hF
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨hn, ?_⟩
  intro m hm hms hmn
  have hmpos : 0 < m := by omega
  let : NeZero m := ⟨Nat.ne_of_gt hmpos⟩
  let : Fact (1 < m) := ⟨hm⟩
  let φ : ZMod n →+* ZMod m := ZMod.castHom hmn (ZMod m)
  let b : ZMod m := φ a
  have hb : b ^ F = 1 := by
    simpa only [b, map_pow, map_one] using congrArg φ ha
  have hbd : ∀ q : ℕ, q.Prime → q ∣ F → b ^ (F / q) ≠ 1 := by
    intro q hq hqF heq
    have hu := (hd q hq hqF).map φ
    have hu' : IsUnit (b ^ (F / q) - 1) := by
      simpa only [b, map_sub, map_pow, map_one] using hu
    exact hu'.ne_zero (sub_eq_zero.mpr heq)
  have hord : orderOf b = F :=
    orderOf_eq_of_pow_and_pow_div_prime hFpos hb hbd
  let u : (ZMod m)ˣ := Units.mkOfMulEqOne b (b ^ (F - 1)) (by
    rw [← pow_succ', Nat.sub_add_cancel hFpos]
    exact hb)
  have hbound : F ≤ Fintype.card (ZMod m)ˣ := calc
    F = orderOf b := hord.symm
    _ = orderOf u := orderOf_injective (Units.coeHom _) Units.val_injective u
    _ ≤ Fintype.card (ZMod m)ˣ := orderOf_le_card_univ
  have hcard := Nat.card_units_zmod_lt_sub_one (show 1 < m by omega)
  omega

end A380902Pocklington

lemma pd {q a : ℕ} (hq : q.Prime) (ha : a.Prime := by norm_num) : q ∣ a ↔ q = a :=
  Nat.prime_dvd_prime_iff_eq hq ha

namespace A380902Certificates

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem prime_24260815981 : Nat.Prime 24260815981 := by
  apply A380902Pocklington.prime_of_order_certificate 24260815981 24260815980 (2 : ZMod 24260815981)
  · norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq hqd
    have hf : 24260815980 = 2 * 2 * 3 * 3 * 3 * 5 * 887 * 50651 := by norm_num
    simp only [hf, hq.dvd_mul, pd hq (a := 2), pd hq (a := 3), pd hq (a := 5), pd hq (a := 887),
      pd hq (a := 50651), or_assoc] at hqd
    rcases hqd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals (reduce_mod_char; exact (ZMod.isUnit_iff_coprime _ _).2 (by norm_num))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem prime_P : Nat.Prime 3975008818510860570063178521896626877423134543956742110665444401955840619438206454686489 := by
  apply A380902Pocklington.prime_of_order_certificate 3975008818510860570063178521896626877423134543956742110665444401955840619438206454686489 408910519881415028672461389376987174686255032 (1585840194018088447872075906219124494085652036757750707094276509138048551170729759498502 : ZMod 3975008818510860570063178521896626877423134543956742110665444401955840619438206454686489)
  · norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq hqd
    have hf : 408910519881415028672461389376987174686255032 = 2 * 2 * 2 * 11 * 19 * 23 * 43 * 107 * 379 * 541 * 3347 * 4789 * 10259 * 31051 * 90989 * 24260815981 := by norm_num
    simp only [hf, hq.dvd_mul, pd hq (a := 2), pd hq (a := 11), pd hq (a := 19), pd hq (a := 23),
      pd hq (a := 43), pd hq (a := 107), pd hq (a := 379), pd hq (a := 541), pd hq (a := 3347),
      pd hq (a := 4789), pd hq (a := 10259), pd hq (a := 31051), pd hq (a := 90989),
      Nat.prime_dvd_prime_iff_eq hq prime_24260815981, or_assoc] at hqd
    rcases hqd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals (reduce_mod_char; exact (ZMod.isUnit_iff_coprime _ _).2 (by norm_num))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem prime_Q : Nat.Prime 178787019639056312114272069094606410564986435927077305481693028686338614052391094299501609 := by
  apply A380902Pocklington.prime_of_order_certificate 178787019639056312114272069094606410564986435927077305481693028686338614052391094299501609 846035865634647694323322614620986464425861661208 (48704101245893275351058420530204799530557347351289843526966450306591679382214623680117544 : ZMod 178787019639056312114272069094606410564986435927077305481693028686338614052391094299501609)
  · norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq hqd
    have hf : 846035865634647694323322614620986464425861661208 = 2 * 2 * 2 * 11 * 19 * 23 * 43 * 107 * 379 * 541 * 3347 * 4789 * 10259 * 31051 * 90989 * 24260815981 * 2069 := by norm_num
    simp only [hf, hq.dvd_mul, pd hq (a := 2), pd hq (a := 11), pd hq (a := 19), pd hq (a := 23),
      pd hq (a := 43), pd hq (a := 107), pd hq (a := 379), pd hq (a := 541), pd hq (a := 3347),
      pd hq (a := 4789), pd hq (a := 10259), pd hq (a := 31051), pd hq (a := 90989),
      Nat.prime_dvd_prime_iff_eq hq prime_24260815981, pd hq (a := 2069), or_assoc] at hqd
    rcases hqd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals (reduce_mod_char; exact (ZMod.isUnit_iff_coprime _ _).2 (by norm_num))

end A380902Certificates

namespace A380902Core

open OMA.S_oeis_a380902

def P : ℕ :=
  3975008818510860570063178521896626877423134543956742110665444401955840619438206454686489

def Q : ℕ :=
  178787019639056312114272069094606410564986435927077305481693028686338614052391094299501609

theorem tuple_represents : represents [3, 3, 5, P, Q] (45 * P * Q) := by
  norm_num [represents, P, Q]

theorem tuple_primes (hP : P.Prime) (hQ : Q.Prime) :
    ∀ p ∈ ([3, 3, 5, P, Q] : List ℕ), p.Prime := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · exact hP
  · exact hQ

theorem product_ne_exceptions : 45 * P * Q ≠ 16 ∧ 45 * P * Q ≠ 27 := by
  norm_num [P, Q]

theorem disproof (hP : P.Prime) (hQ : Q.Prime) :
    ¬ (terms.Infinite ∧
      (∀ n ∈ terms, ¬ Squarefree n) ∧
      (∀ n ∈ terms, squareful n → n = 16 ∨ n = 27) ∧
      (∀ n f, represents f n → (∀ p ∈ f, Nat.Prime p) → n = 16 ∨ n = 27)) := by
  intro h
  have hc := h.2.2.2 (45 * P * Q) [3, 3, 5, P, Q]
    tuple_represents (tuple_primes hP hQ)
  rcases hc with hc | hc
  · exact product_ne_exceptions.1 hc
  · exact product_ne_exceptions.2 hc

end A380902Core

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a380902.main) := by
  exact A380902Core.disproof
    A380902Certificates.prime_P A380902Certificates.prime_Q
