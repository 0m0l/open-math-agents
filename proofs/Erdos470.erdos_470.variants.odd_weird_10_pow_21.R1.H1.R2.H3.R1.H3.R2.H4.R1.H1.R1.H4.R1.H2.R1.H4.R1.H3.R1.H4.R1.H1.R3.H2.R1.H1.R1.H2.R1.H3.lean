import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1

namespace Erdos470Step

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private lemma sigmaPE_eq_sum (p e : ℕ) :
    sigmaPE p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => rw [sigmaPE, Finset.sum_range_succ, ih]

private lemma sum_divisors_prime_pow_eq_sigmaPE {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPE p e := by
  rw [Nat.sum_divisors_prime_pow hp, sigmaPE_eq_sum]

private lemma sigmaPE_succ_eq (p e : ℕ) :
    sigmaPE p (e + 1) = 1 + p * sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih =>
    change sigmaPE p (e + 1) + p ^ (e + 2) = 1 + p * (sigmaPE p e + p ^ (e + 1))
    rw [ih]
    have hpow : p * p ^ (e + 1) = p ^ (e + 2) := by rw [← pow_succ']
    rw [mul_add, hpow]
    ring

private lemma sigmaPE_mono (p : ℕ) {a b : ℕ} (hab : a ≤ b) :
    sigmaPE p a * p ^ b ≤ sigmaPE p b * p ^ a := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih =>
    calc sigmaPE p a * p ^ (m + 1)
        = (sigmaPE p a * p ^ m) * p := by ring
      _ ≤ (sigmaPE p m * p ^ a) * p := Nat.mul_le_mul_right p ih
      _ = (p * sigmaPE p m) * p ^ a := by ring
      _ ≤ sigmaPE p (m + 1) * p ^ a := by
          rw [sigmaPE_succ_eq]
          exact Nat.mul_le_mul_right _ (Nat.le_add_left (p * sigmaPE p m) 1)

private lemma sum_divisors_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  have h1 : (ArithmeticFunction.sigma 1) (a * b) =
      (ArithmeticFunction.sigma 1) a * (ArithmeticFunction.sigma 1) b :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h
  simpa [ArithmeticFunction.sigma_apply] using h1

private lemma coprime_prod_prime_pow {p : ℕ} {l : List (ℕ × ℕ)} (hp : p.Prime)
    (hl : ∀ x ∈ l, x.1.Prime ∧ p < x.1) :
    Nat.Coprime p (l.map fun (q, e) => q ^ e).prod := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.prod_cons]
    have hhd := hl hd (List.mem_cons_self ..)
    have hcop_hd : Nat.Coprime p (hd.1 ^ hd.2) :=
      ((Nat.coprime_primes hp hhd.1).mpr (by omega)).pow_right hd.2
    exact hcop_hd.mul_right (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))

private lemma sum_divisors_eq_prod_sigmaPE : ∀ (l : List (ℕ × ℕ)),
    (∀ x ∈ l, x.1.Prime) → l.Pairwise (fun x y => x.1 < y.1) →
    ∑ d ∈ (l.map fun ((p, e) : ℕ × ℕ) => p ^ e).prod.divisors, d =
      (l.map fun ((p, e) : ℕ × ℕ) => sigmaPE p e).prod
  | [], _, _ => by simp
  | (p, e) :: tl, hprimes, hpw => by
    simp only [List.map_cons, List.prod_cons]
    have hp : p.Prime := hprimes (p, e) (List.mem_cons_self ..)
    have hpw' := List.pairwise_cons.mp hpw
    have htl_primes : ∀ x ∈ tl, x.1.Prime := fun x hx => hprimes x (List.mem_cons_of_mem _ hx)
    have hcop : Nat.Coprime (p ^ e) (tl.map fun (q, k) => q ^ k).prod :=
      (coprime_prod_prime_pow hp fun x hx => ⟨htl_primes x hx, hpw'.1 x hx⟩).pow_left e
    rw [sum_divisors_mul_coprime hcop, sum_divisors_prime_pow_eq_sigmaPE hp e,
      sum_divisors_eq_prod_sigmaPE tl htl_primes hpw'.2]

private lemma propsum {N : ℕ} (hN : 0 < N) :
    ∑ d ∈ N.properDivisors, d + N = ∑ d ∈ N.divisors, d := by
  rw [← Nat.insert_self_properDivisors hN.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
  ring

private lemma def_sig {d : ℕ} (hd0 : 0 < d) (h : d.Deficient) :
    ∑ x ∈ d.divisors, x < 2 * d := by
  have := propsum hd0
  unfold Nat.Deficient at h
  omega

private lemma mem_prop_mul {m k : ℕ} (hm : 0 < m) (hk : 2 ≤ k) :
    m ∈ (m * k).properDivisors := by
  rw [Nat.mem_properDivisors]
  exact ⟨dvd_mul_right m k, by nlinarith⟩

private lemma pow_ge_self {p e : ℕ} (hp : 1 ≤ p) (he : 1 ≤ e) : p ≤ p ^ e := by
  calc p = p ^ 1 := (pow_one p).symm
    _ ≤ p ^ e := Nat.pow_le_pow_right hp he

private lemma core {e11 e67 e5 q1 f1 q2 f2 q3 f3 : ℕ}
    (hq1 : q1.Prime) (hq2 : q2.Prime)
    (h1299 : 1299 ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3)
    (he11 : 2 ≤ e11) (he67 : 1 ≤ e67) (he5 : 1 ≤ e5)
    (hf1 : 1 ≤ f1) (hf2 : 1 ≤ f2) (hf3 : 1 ≤ f3)
    (hn : 3 ^ 2 * 5 ^ 2 * 11 ^ e11 * 67 ^ e67 * 1297 ^ e5 *
      q1 ^ f1 * q2 ^ f2 * q3 ^ f3 < 10 ^ 21)
    (hdef : ∀ d ∈ (3 ^ 2 * 5 ^ 2 * 11 ^ e11 * 67 ^ e67 * 1297 ^ e5 *
      q1 ^ f1 * q2 ^ f2 * q3 ^ f3).properDivisors, d.Deficient) : False := by
  let d0 := 3 ^ 2 * 5 ^ 2 * 11 ^ e11 * 67 ^ e67 * 1297 ^ e5
  let d2 := d0 * q1 ^ f1 * q2 ^ f2
  have g5 : 1297 ≤ 1297 ^ e5 := pow_ge_self (by decide) he5
  have gq1 : q1 ≤ q1 ^ f1 := pow_ge_self (by omega) hf1
  have gq2 : q2 ≤ q2 ^ f2 := pow_ge_self (by omega) hf2
  have gq3 : q3 ≤ q3 ^ f3 := pow_ge_self (by omega) hf3
  have hd0_pos : 0 < d0 := by dsimp [d0]; positivity
  have hd2_pos : 0 < d2 := by
    dsimp [d2]
    exact Nat.mul_pos (Nat.mul_pos hd0_pos (by omega)) (by omega)
  have hk0 : 2 ≤ q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := by
    calc 2 ≤ q1 ^ f1 := by omega
      _ ≤ q1 ^ f1 * q2 ^ f2 := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := Nat.le_mul_of_pos_right _ (by omega)
  have hk2 : 2 ≤ q3 ^ f3 := by omega
  have m0 : d0 ∈ (3 ^ 2 * 5 ^ 2 * 11 ^ e11 * 67 ^ e67 * 1297 ^ e5 *
      q1 ^ f1 * q2 ^ f2 * q3 ^ f3).properDivisors := by
    rw [show 3 ^ 2 * 5 ^ 2 * 11 ^ e11 * 67 ^ e67 * 1297 ^ e5 *
      q1 ^ f1 * q2 ^ f2 * q3 ^ f3 = d0 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3) by dsimp [d0]; ring]
    exact mem_prop_mul hd0_pos hk0
  have m2 : d2 ∈ (3 ^ 2 * 5 ^ 2 * 11 ^ e11 * 67 ^ e67 * 1297 ^ e5 *
      q1 ^ f1 * q2 ^ f2 * q3 ^ f3).properDivisors := by
    rw [show 3 ^ 2 * 5 ^ 2 * 11 ^ e11 * 67 ^ e67 * 1297 ^ e5 *
      q1 ^ f1 * q2 ^ f2 * q3 ^ f3 = d2 * q3 ^ f3 by dsimp [d2, d0]]
    exact mem_prop_mul hd2_pos hk2
  have hsig0 := def_sig hd0_pos (hdef _ m0)
  have hsig2 := def_sig hd2_pos (hdef _ m2)
  have hs0 : ∑ d ∈ d0.divisors, d =
      13 * 31 * sigmaPE 11 e11 * sigmaPE 67 e67 * sigmaPE 1297 e5 := by
    let l0 : List (ℕ × ℕ) := [(3, 2), (5, 2), (11, e11), (67, e67), (1297, e5)]
    have hl0_prod : (l0.map fun (p, e) => p ^ e).prod = d0 := by
      simp only [l0, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, d0]
      ring
    have hl0_pr : ∀ x ∈ l0, x.1.Prime := by
      simp only [l0, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl | rfl) <;> norm_num
    have hl0_pw : l0.Pairwise (fun x y => x.1 < y.1) := by simp [l0]
    have heq := sum_divisors_eq_prod_sigmaPE l0 hl0_pr hl0_pw
    rw [hl0_prod] at heq
    rw [heq]
    simp only [l0, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    rw [show sigmaPE 3 2 = 13 by decide, show sigmaPE 5 2 = 31 by decide]
    ring
  have hs2 : ∑ d ∈ d2.divisors, d =
      13 * 31 * sigmaPE 11 e11 * sigmaPE 67 e67 * sigmaPE 1297 e5 *
        sigmaPE q1 f1 * sigmaPE q2 f2 := by
    let l2 : List (ℕ × ℕ) :=
      [(3, 2), (5, 2), (11, e11), (67, e67), (1297, e5), (q1, f1), (q2, f2)]
    have hl2_prod : (l2.map fun (p, e) => p ^ e).prod = d2 := by
      simp only [l2, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, d2, d0]
      ring
    have hl2_pr : ∀ x ∈ l2, x.1.Prime := by
      simp only [l2, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · exact hq1
      · exact hq2
    have hl2_pw : l2.Pairwise (fun x y => x.1 < y.1) := by simp [l2]; omega
    have heq := sum_divisors_eq_prod_sigmaPE l2 hl2_pr hl2_pw
    rw [hl2_prod] at heq
    rw [heq]
    simp only [l2, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    rw [show sigmaPE 3 2 = 13 by decide, show sigmaPE 5 2 = 31 by decide]
    ring
  rw [hs0] at hsig0
  rw [hs2] at hsig2
  have hK0_pos : 0 < 11 ^ e11 * 67 ^ e67 * 1297 ^ e5 := by positivity
  by_cases h3e11 : 3 ≤ e11
  · have s11 := sigmaPE_mono 11 h3e11
    have s67 := sigmaPE_mono 67 he67
    have s5 := sigmaPE_mono 1297 he5
    rw [show sigmaPE 11 3 = 1464 by decide] at s11
    rw [show sigmaPE 67 1 = 68 by decide] at s67
    rw [show sigmaPE 1297 1 = 1298 by decide] at s5
    have hmul : 13 * 31 * (1464 * 11 ^ e11) * (68 * 67 ^ e67) * (1298 * 1297 ^ e5) ≤
        13 * 31 * (sigmaPE 11 e11 * 11 ^ 3) * (sigmaPE 67 e67 * 67 ^ 1) *
          (sigmaPE 1297 e5 * 1297 ^ 1) := by
      gcongr
    have h1 : 52075053888 * (11 ^ e11 * 67 ^ e67 * 1297 ^ e5) <
        52048156050 * (11 ^ e11 * 67 ^ e67 * 1297 ^ e5) := by
      calc 52075053888 * (11 ^ e11 * 67 ^ e67 * 1297 ^ e5)
          = 13 * 31 * (1464 * 11 ^ e11) * (68 * 67 ^ e67) * (1298 * 1297 ^ e5) := by ring
        _ ≤ 13 * 31 * (sigmaPE 11 e11 * 11 ^ 3) * (sigmaPE 67 e67 * 67 ^ 1) *
              (sigmaPE 1297 e5 * 1297 ^ 1) := hmul
        _ = (13 * 31 * sigmaPE 11 e11 * sigmaPE 67 e67 * sigmaPE 1297 e5) *
              (11 ^ 3 * 67 ^ 1 * 1297 ^ 1) := by ring
        _ < (2 * d0) * (11 ^ 3 * 67 ^ 1 * 1297 ^ 1) :=
            Nat.mul_lt_mul_of_pos_right hsig0 (by norm_num)
        _ = 52048156050 * (11 ^ e11 * 67 ^ e67 * 1297 ^ e5) := by dsimp [d0]; ring
    have h2 : 52048156050 * (11 ^ e11 * 67 ^ e67 * 1297 ^ e5) ≤
        52075053888 * (11 ^ e11 * 67 ^ e67 * 1297 ^ e5) :=
      Nat.mul_le_mul_right _ (by norm_num)
    exact False.elim (Nat.not_lt_of_ge h2 h1)
  by_cases h2e67 : 2 ≤ e67
  · have s11 := sigmaPE_mono 11 he11
    have s67 := sigmaPE_mono 67 h2e67
    have s5 := sigmaPE_mono 1297 he5
    rw [show sigmaPE 11 2 = 133 by decide] at s11
    rw [show sigmaPE 67 2 = 4557 by decide] at s67
    rw [show sigmaPE 1297 1 = 1298 by decide] at s5
    have hmul : 13 * 31 * (133 * 11 ^ e11) * (4557 * 67 ^ e67) * (1298 * 1297 ^ e5) ≤
        13 * 31 * (sigmaPE 11 e11 * 11 ^ 2) * (sigmaPE 67 e67 * 67 ^ 2) *
          (sigmaPE 1297 e5 * 1297 ^ 1) := by
      gcongr
    have h1 : 317037334614 * (11 ^ e11 * 67 ^ e67 * 1297 ^ e5) <
        317020586850 * (11 ^ e11 * 67 ^ e67 * 1297 ^ e5) := by
      calc 317037334614 * (11 ^ e11 * 67 ^ e67 * 1297 ^ e5)
          = 13 * 31 * (133 * 11 ^ e11) * (4557 * 67 ^ e67) * (1298 * 1297 ^ e5) := by ring
        _ ≤ 13 * 31 * (sigmaPE 11 e11 * 11 ^ 2) * (sigmaPE 67 e67 * 67 ^ 2) *
              (sigmaPE 1297 e5 * 1297 ^ 1) := hmul
        _ = (13 * 31 * sigmaPE 11 e11 * sigmaPE 67 e67 * sigmaPE 1297 e5) *
              (11 ^ 2 * 67 ^ 2 * 1297 ^ 1) := by ring
        _ < (2 * d0) * (11 ^ 2 * 67 ^ 2 * 1297 ^ 1) :=
            Nat.mul_lt_mul_of_pos_right hsig0 (by norm_num)
        _ = 317020586850 * (11 ^ e11 * 67 ^ e67 * 1297 ^ e5) := by dsimp [d0]; ring
    have h2 : 317020586850 * (11 ^ e11 * 67 ^ e67 * 1297 ^ e5) ≤
        317037334614 * (11 ^ e11 * 67 ^ e67 * 1297 ^ e5) :=
      Nat.mul_le_mul_right _ (by norm_num)
    exact False.elim (Nat.not_lt_of_ge h2 h1)
  have he11_eq : e11 = 2 := by omega
  have he67_eq : e67 = 1 := by omega
  subst he11_eq he67_eq
  rw [show sigmaPE 11 2 = 133 by decide, show sigmaPE 67 1 = 68 by decide] at hsig2
  have s5 := sigmaPE_mono 1297 he5
  have sf1 := sigmaPE_mono q1 hf1
  have sf2 := sigmaPE_mono q2 hf2
  rw [show sigmaPE 1297 1 = 1298 by decide] at s5
  rw [show sigmaPE q1 1 = q1 + 1 by simp [sigmaPE]; ring] at sf1
  rw [show sigmaPE q2 1 = q2 + 1 by simp [sigmaPE]; ring] at sf2
  have hmul2 :
      13 * 31 * 133 * 68 * (1298 * 1297 ^ e5) * ((q1 + 1) * q1 ^ f1) * ((q2 + 1) * q2 ^ f2) ≤
      13 * 31 * 133 * 68 * (sigmaPE 1297 e5 * 1297 ^ 1) *
        (sigmaPE q1 f1 * q1 ^ 1) * (sigmaPE q2 f2 * q2 ^ 1) := by
    gcongr
  have hK2_pos : 0 < 1297 ^ e5 * q1 ^ f1 * q2 ^ f2 := by
    exact Nat.mul_pos (Nat.mul_pos (by positivity) (by omega)) (by omega)
  have hprod :
      (4730862136 * (q1 + 1) * (q2 + 1)) * (1297 ^ e5 * q1 ^ f1 * q2 ^ f2) <
      (4731650550 * q1 * q2) * (1297 ^ e5 * q1 ^ f1 * q2 ^ f2) := by
    calc (4730862136 * (q1 + 1) * (q2 + 1)) * (1297 ^ e5 * q1 ^ f1 * q2 ^ f2)
        = 13 * 31 * 133 * 68 * (1298 * 1297 ^ e5) *
            ((q1 + 1) * q1 ^ f1) * ((q2 + 1) * q2 ^ f2) := by ring
      _ ≤ 13 * 31 * 133 * 68 * (sigmaPE 1297 e5 * 1297 ^ 1) *
            (sigmaPE q1 f1 * q1 ^ 1) * (sigmaPE q2 f2 * q2 ^ 1) := hmul2
      _ = (13 * 31 * 133 * 68 * sigmaPE 1297 e5 * sigmaPE q1 f1 * sigmaPE q2 f2) *
            (1297 ^ 1 * q1 ^ 1 * q2 ^ 1) := by ring
      _ < (2 * d2) * (1297 ^ 1 * q1 ^ 1 * q2 ^ 1) :=
          Nat.mul_lt_mul_of_pos_right hsig2
            (Nat.mul_pos (Nat.mul_pos (by norm_num) (pow_pos hq1.pos 1)) (pow_pos hq2.pos 1))
      _ = (4731650550 * q1 * q2) * (1297 ^ e5 * q1 ^ f1 * q2 ^ f2) := by
          dsimp [d2, d0]; ring
  have hq12 : 4730862136 * (q1 + 1) * (q2 + 1) < 4731650550 * q1 * q2 :=
    Nat.lt_of_mul_lt_mul_right hprod
  have hlin : 4730862136 * q1 + 4730862136 * q2 + 4730862136 < 788414 * q1 * q2 := by
    have hexp : 4730862136 * (q1 + 1) * (q2 + 1) =
        4730862136 * q1 * q2 + (4730862136 * q1 + 4730862136 * q2 + 4730862136) := by ring
    have hrhs : 4731650550 * q1 * q2 = 4730862136 * q1 * q2 + 788414 * q1 * q2 := by ring
    rw [hexp, hrhs] at hq12
    exact Nat.lt_of_add_lt_add_left hq12
  have hq1_lb : 6001 ≤ q1 := by
    by_contra hlt
    have hle : q1 ≤ 6000 := Nat.le_of_not_lt hlt
    have h1 : 788414 * q1 * q2 ≤ 4730484000 * q2 := by
      calc 788414 * q1 * q2 ≤ 788414 * 6000 * q2 :=
            Nat.mul_le_mul_right q2 (Nat.mul_le_mul_left 788414 hle)
        _ = 4730484000 * q2 := by ring
    have h2 : 4730862136 * q2 < 4730484000 * q2 := by
      have hpos : 4730862136 * q2 < 4730862136 * q1 + 4730862136 * q2 + 4730862136 := by
        rw [show 4730862136 * q1 + 4730862136 * q2 + 4730862136 =
            4730862136 * q2 + (4730862136 * q1 + 4730862136) by ring]
        exact Nat.lt_add_of_pos_right (Nat.add_pos_right _ (by decide))
      exact lt_of_lt_of_le (lt_trans hpos hlin) h1
    have h3 : 4730484000 * q2 ≤ 4730862136 * q2 := Nat.mul_le_mul_right q2 (by norm_num)
    exact Nat.not_lt_of_ge h3 h2
  have hq2_lb : 12001 ≤ q2 := by
    by_contra hlt
    have hle : q2 ≤ 12000 := Nat.le_of_not_lt hlt
    have h1 : 788414 * q1 * q2 ≤ 9460968000 * q1 := by
      calc 788414 * q1 * q2 ≤ 788414 * q1 * 12000 :=
            Nat.mul_le_mul_left (788414 * q1) hle
        _ = 9460968000 * q1 := by ring
    have hq1q2 : q1 < q2 := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) h12
    have h2 : 9461724272 * q1 < 4730862136 * q1 + 4730862136 * q2 + 4730862136 := by
      have hlt1 : 4730862136 * q1 < 4730862136 * q2 := Nat.mul_lt_mul_of_pos_left hq1q2 (by decide)
      calc 9461724272 * q1 = 4730862136 * q1 + 4730862136 * q1 := by ring
        _ < 4730862136 * q1 + 4730862136 * q2 := Nat.add_lt_add_left hlt1 _
        _ < 4730862136 * q1 + 4730862136 * q2 + 4730862136 :=
            Nat.lt_add_of_pos_right (by decide)
    have h3 : 9461724272 * q1 < 9460968000 * q1 :=
      lt_of_lt_of_le (lt_trans h2 hlin) h1
    have h4 : 9460968000 * q1 ≤ 9461724272 * q1 := Nat.mul_le_mul_right q1 (by norm_num)
    exact Nat.not_lt_of_ge h4 h3
  have hq3_lb : 12003 ≤ q3 := Nat.le_trans (by decide : 12003 ≤ 12001 + 2) (Nat.le_trans (Nat.add_le_add_right hq2_lb 2) h23)
  have hm1 : 2365825275 * 6001 ≤ 2365825275 * q1 := Nat.mul_le_mul_left _ hq1_lb
  have hm2 : 2365825275 * 6001 * 12001 ≤ 2365825275 * q1 * q2 := Nat.mul_le_mul hm1 hq2_lb
  have hm3 : 2365825275 * 6001 * 12001 * 12003 ≤ 2365825275 * q1 * q2 * q3 :=
    Nat.mul_le_mul hm2 hq3_lb
  have hp1 : 3 ^ 2 * 5 ^ 2 * 11 ^ 2 * 67 ^ 1 * 1297 ≤
      3 ^ 2 * 5 ^ 2 * 11 ^ 2 * 67 ^ 1 * 1297 ^ e5 :=
    Nat.mul_le_mul_left _ g5
  have hp2 : 3 ^ 2 * 5 ^ 2 * 11 ^ 2 * 67 ^ 1 * 1297 * q1 ≤
      3 ^ 2 * 5 ^ 2 * 11 ^ 2 * 67 ^ 1 * 1297 ^ e5 * q1 ^ f1 :=
    Nat.mul_le_mul hp1 gq1
  have hp3 : 3 ^ 2 * 5 ^ 2 * 11 ^ 2 * 67 ^ 1 * 1297 * q1 * q2 ≤
      3 ^ 2 * 5 ^ 2 * 11 ^ 2 * 67 ^ 1 * 1297 ^ e5 * q1 ^ f1 * q2 ^ f2 :=
    Nat.mul_le_mul hp2 gq2
  have hp4 : 3 ^ 2 * 5 ^ 2 * 11 ^ 2 * 67 ^ 1 * 1297 * q1 * q2 * q3 ≤
      3 ^ 2 * 5 ^ 2 * 11 ^ 2 * 67 ^ 1 * 1297 ^ e5 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 :=
    Nat.mul_le_mul hp3 gq3
  have heq_base : 2365825275 * q1 * q2 * q3 =
      3 ^ 2 * 5 ^ 2 * 11 ^ 2 * 67 ^ 1 * 1297 * q1 * q2 * q3 := by ring
  have h10 : 10 ^ 21 ≤ 2365825275 * 6001 * 12001 * 12003 := by norm_num
  exact Nat.not_lt_of_ge (le_trans h10 (le_trans hm3 (heq_base ▸ hp4))) hn

private lemma box :
    let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
      ∀ xs ys : List (ℕ × ℕ),
        List.Forall₂ (fun s x =>
          x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
        (ys.foldr (fun x rest cutoff =>
          cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
          (fun _ : ℕ => True) next) ∧ ys.length = remaining →
        ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
        let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
        n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
    closes [(3, 2, true), (5, 2, true), (11, 2, false), (67, 1, false), (1297, 1, false)]
      1299 3 (10 ^ 21) := by
  dsimp only
  intro xs ys ⟨hxs, hys, hlen⟩ _ hn _ hdef
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3', e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p5', e5'⟩, xs2, h5, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p11', e11⟩, xs3, h11, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨⟨p67', e67⟩, xs4, h67, hxs4, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs4 with ⟨⟨p1297', e5⟩, xs5, h1297, hxs5, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs5 with rfl
  rcases h3 with ⟨_, rfl, _, he3_eq⟩
  rcases h5 with ⟨_, rfl, _, he5'_eq⟩
  rcases h11 with ⟨_, rfl, he11, _⟩
  rcases h67 with ⟨_, rfl, he67, _⟩
  rcases h1297 with ⟨_, rfl, he5, _⟩
  dsimp only at he3_eq he5'_eq he11 he67 he5 hn hdef
  have he3 : e3 = 2 := (he3_eq rfl).symm
  have he5' : e5' = 2 := (he5'_eq rfl).symm
  subst he3 he5'
  rcases ys with _ | ⟨⟨q1, f1⟩, _ | ⟨⟨q2, f2⟩, _ | ⟨⟨q3, f3⟩, _ | _⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨h1299, _, hq1, _, hf1, h12, _, hq2, _, hf2, h23, _, _, _, hf3, _⟩
  have hn_eq : ((List.map (fun x => x.1 ^ x.2)
      ([(3, 2), (5, 2), (11, e11), (67, e67), (1297, e5)] ++
        [(q1, f1), (q2, f2), (q3, f3)])).prod) =
      3 ^ 2 * 5 ^ 2 * 11 ^ e11 * 67 ^ e67 * 1297 ^ e5 *
        q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := by
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    ring
  rw [hn_eq] at hn hdef
  exact core hq1 hq2 h1299 h12 h23 he11 he67 he5 hf1 hf2 hf3 hn hdef

end Erdos470Step

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1.H3 :=
  Erdos470Step.box
