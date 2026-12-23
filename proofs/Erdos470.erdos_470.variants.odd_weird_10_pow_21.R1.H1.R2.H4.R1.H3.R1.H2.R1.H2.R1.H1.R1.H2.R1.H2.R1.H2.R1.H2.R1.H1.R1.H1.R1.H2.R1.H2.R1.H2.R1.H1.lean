import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1
-- Credit: @survexman

/-!
Join `closed(…,73,6) → closed(…,71,6)`. A first new prime `q₁ ≥ 73` is the hypothesis, so
`q₁ = 71` and `n = D·71^a·p₁^e₁⋯p₅^e₅ < 10²¹` with `D = 3·5·13·19·23·31` and `73 ≤ p₁ < ⋯ < p₅`.
The proper divisor `d = D·71^a·p₁^e₁⋯p₄^e₄` is deficient, which gives
`371589120·∏(pᵢ+1) < 375116430·∏pᵢ` (`i ≤ 4`). With `Π = p₁p₂p₃p₄` and `e₃` the sum of the triple
products, AM-GM (`e₃⁴ ≥ 256·Π³`) forces `Π > 3·10¹⁰`, while `Π⁵ ≤ (Π·p₅)⁴ < (10²¹/(D·71))⁴` forces
`Π < 2·10¹⁰`. No weirdness and no search is needed.
-/

namespace E470K3

private def sigmaPE_u2 (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE_u2 p e + p ^ (e + 1)
private lemma sigmaPE_eq_sum_u2 (p e : ℕ) :
    sigmaPE_u2 p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [sigmaPE_u2]
  | succ e ih => rw [sigmaPE_u2, Finset.sum_range_succ, ih]
private lemma sigmaPE_ge_pow_u2 (p e : ℕ) : p ^ e ≤ sigmaPE_u2 p e := by
  cases e with
  | zero => simp [sigmaPE_u2]
  | succ e => simp only [sigmaPE_u2]; exact Nat.le_add_left _ _
private lemma sum_divisors_prime_pow_eq_sigmaPE_u2 {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPE_u2 p e := by
  rw [Nat.sum_divisors_prime_pow hp, sigmaPE_eq_sum_u2]
private lemma sum_divisors_mul_coprime_u2 {a b : ℕ} (h : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  have h1 : (ArithmeticFunction.sigma 1) (a * b) =
      (ArithmeticFunction.sigma 1) a * (ArithmeticFunction.sigma 1) b :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h
  simpa [ArithmeticFunction.sigma_apply] using h1
private lemma coprime_prod_prime_pow_u2 {p : ℕ} {l : List (ℕ × ℕ)} (hp : p.Prime)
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
private lemma sum_divisors_eq_prod_sigmaPE_u2 : ∀ (l : List (ℕ × ℕ)),
    (∀ x ∈ l, x.1.Prime) → l.Pairwise (fun x y => x.1 < y.1) →
    ∑ d ∈ (l.map fun ((p, e) : ℕ × ℕ) => p ^ e).prod.divisors, d =
      (l.map fun ((p, e) : ℕ × ℕ) => sigmaPE_u2 p e).prod
  | [], _, _ => by simp
  | (p, e) :: tl, hprimes, hpw => by
    simp only [List.map_cons, List.prod_cons]
    have hp : p.Prime := hprimes (p, e) (List.mem_cons_self ..)
    have hpw' := List.pairwise_cons.mp hpw
    have htl_primes : ∀ x ∈ tl, x.1.Prime := fun x hx => hprimes x (List.mem_cons_of_mem _ hx)
    have hcop : Nat.Coprime (p ^ e) (tl.map fun (q, k) => q ^ k).prod :=
      (coprime_prod_prime_pow_u2 hp fun x hx => ⟨htl_primes x hx, hpw'.1 x hx⟩).pow_left e
    rw [sum_divisors_mul_coprime_u2 hcop, sum_divisors_prime_pow_eq_sigmaPE_u2 hp e,
      sum_divisors_eq_prod_sigmaPE_u2 tl htl_primes hpw'.2]

private lemma sPE_mulQ (p e : ℕ) (he : 0 < e) : (p + 1) * p ^ e ≤ p * sigmaPE_u2 p e := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  have h := sigmaPE_ge_pow_u2 p k
  simp only [sigmaPE_u2]
  have : p * p ^ k = p ^ (k + 1) := by rw [pow_succ']
  nlinarith

private lemma pow_ge_self' {p e : ℕ} (hp : 0 < p) (he : 0 < e) : p ≤ p ^ e := by
  calc p = p ^ 1 := (pow_one p).symm
    _ ≤ p ^ e := Nat.pow_le_pow_right hp he

/-- AM-GM for four naturals, in polynomial form. -/
private lemma amgm4 (a b c d : ℕ) : 256 * (a * b * c * d) ≤ (a + b + c + d) ^ 4 := by
  have h1 : 4 * (a * b) ≤ (a + b) ^ 2 := by nlinarith [sq_nonneg ((a : ℤ) - b)]
  have h2 : 4 * (c * d) ≤ (c + d) ^ 2 := by nlinarith [sq_nonneg ((c : ℤ) - d)]
  have h3 : 4 * ((a + b) * (c + d)) ≤ (a + b + c + d) ^ 2 := by
    nlinarith [sq_nonneg (((a : ℤ) + b) - (c + d))]
  calc 256 * (a * b * c * d) = 16 * ((4 * (a * b)) * (4 * (c * d))) := by ring
    _ ≤ 16 * ((a + b) ^ 2 * (c + d) ^ 2) := by gcongr
    _ = (4 * ((a + b) * (c + d))) ^ 2 := by ring
    _ ≤ ((a + b + c + d) ^ 2) ^ 2 := by gcongr
    _ = (a + b + c + d) ^ 4 := by ring

/-- The arithmetic core: four primes cannot be both this small in product and this sparse. -/
private lemma key (p1 p2 p3 p4 p5 : ℕ) (h1 : 73 ≤ p1) (h12 : p1 < p2) (h23 : p2 < p3)
    (h34 : p3 < p4) (h45 : p4 < p5)
    (hsize : 2641665 * 71 * (p1 * p2 * p3 * p4 * p5) < 10 ^ 21)
    (hineq : 371589120 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)) <
      375116430 * (p1 * p2 * p3 * p4)) : False := by
  set P := p1 * p2 * p3 * p4 with hP
  set e3 := p2 * p3 * p4 + p1 * p3 * p4 + p1 * p2 * p4 + p1 * p2 * p3 with he3
  have hexp : P + e3 ≤ (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) := by
    rw [hP, he3]; ring_nf; omega
  have hA : 371589120 * e3 < 3527310 * P := by omega
  have hg : 256 * (P ^ 3) ≤ e3 ^ 4 := by
    have := amgm4 (p2 * p3 * p4) (p1 * p3 * p4) (p1 * p2 * p4) (p1 * p2 * p3)
    calc 256 * P ^ 3 = 256 * ((p2 * p3 * p4) * (p1 * p3 * p4) * (p1 * p2 * p4) * (p1 * p2 * p3)) := by
          rw [hP]; ring
      _ ≤ _ := this
  have hPpos : 0 < P := by
    rw [hP]; exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
  have hB : 371589120 ^ 4 * e3 ^ 4 < 3527310 ^ 4 * P ^ 4 := by
    have := Nat.pow_lt_pow_left hA (by norm_num : (4 : ℕ) ≠ 0)
    calc 371589120 ^ 4 * e3 ^ 4 = (371589120 * e3) ^ 4 := by ring
      _ < (3527310 * P) ^ 4 := this
      _ = _ := by ring
  have hC : 371589120 ^ 4 * 256 * P ^ 3 < 3527310 ^ 4 * P * P ^ 3 := by
    calc 371589120 ^ 4 * 256 * P ^ 3 = 371589120 ^ 4 * (256 * P ^ 3) := by ring
      _ ≤ 371589120 ^ 4 * e3 ^ 4 := Nat.mul_le_mul_left _ hg
      _ < 3527310 ^ 4 * P ^ 4 := hB
      _ = _ := by ring
  have hD : 371589120 ^ 4 * 256 < 3527310 ^ 4 * P :=
    Nat.lt_of_mul_lt_mul_right hC
  have hPlo : 31000000000 ≤ P := by
    by_contra hc
    push Not at hc
    have : 3527310 ^ 4 * P ≤ 3527310 ^ 4 * 31000000000 := Nat.mul_le_mul_left _ hc.le
    norm_num at hD this
    omega
  have hP5 : P ≤ p5 ^ 4 := by
    calc P = p1 * p2 * p3 * p4 := rfl
      _ ≤ p5 * p5 * p5 * p5 := by gcongr <;> omega
      _ = p5 ^ 4 := by ring
  have hS : P * p5 ≤ 5332000000000 := by
    have : p1 * p2 * p3 * p4 * p5 = P * p5 := by rw [hP]
    rw [this] at hsize
    omega
  have hE : P ^ 5 ≤ (P * p5) ^ 4 := by
    calc P ^ 5 = P ^ 4 * P := by ring
      _ ≤ P ^ 4 * p5 ^ 4 := Nat.mul_le_mul_left _ hP5
      _ = (P * p5) ^ 4 := by ring
  have hF : 31000000000 ^ 5 ≤ 5332000000000 ^ 4 :=
    calc 31000000000 ^ 5 ≤ P ^ 5 := Nat.pow_le_pow_left hPlo 5
      _ ≤ (P * p5) ^ 4 := hE
      _ ≤ 5332000000000 ^ 4 := Nat.pow_le_pow_left hS 4
  norm_num at hF

private lemma foldr_facts : ∀ (ys : List (ℕ × ℕ)) (c : ℕ),
    ys.foldr (fun x rest cutoff =>
      cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
      (fun _ : ℕ => True) c →
    ∀ y ∈ ys, c ≤ y.1 ∧ 0 < y.2
  | [], _, _ => by simp
  | (q, a) :: t, c, h => by
    simp only [List.foldr_cons] at h
    obtain ⟨hc, _, _, _, ha, hr⟩ := h
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨hc, ha⟩
    · have h2 := foldr_facts t (q + 2) hr y hy
      exact ⟨by omega, h2.2⟩

/-- The case `q₁ = 71`. -/
private theorem case71 (a : ℕ) (ha : 0 < a) (p1 e1 p2 e2 p3 e3 p4 e4 p5 e5 : ℕ)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (f1 : 0 < e1) (f2 : 0 < e2) (f3 : 0 < e3) (f4 : 0 < e4) (f5 : 0 < e5)
    (h1 : 73 ≤ p1) (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5)
    (n : ℕ) (hn : n = 2641665 * (71 ^ a * (p1 ^ e1 * (p2 ^ e2 * (p3 ^ e3 * (p4 ^ e4 * p5 ^ e5))))))
    (hlt : n < 10 ^ 21) (hD : ∀ d ∈ n.properDivisors, d.Deficient) : False := by
  set Y := 71 ^ a * (p1 ^ e1 * (p2 ^ e2 * (p3 ^ e3 * p4 ^ e4))) with hY
  have g0 := pow_ge_self' (p := 71) (by norm_num) ha
  have g1 := pow_ge_self' (p := p1) (by omega) f1
  have g2 := pow_ge_self' (p := p2) (by omega) f2
  have g3 := pow_ge_self' (p := p3) (by omega) f3
  have g4 := pow_ge_self' (p := p4) (by omega) f4
  have g5 := pow_ge_self' (p := p5) (by omega) f5
  have hYpos : 0 < Y := by
    rw [hY]
    exact Nat.mul_pos (pow_pos (by norm_num) a) (Nat.mul_pos (pow_pos (by omega) e1)
      (Nat.mul_pos (pow_pos (by omega) e2) (Nat.mul_pos (pow_pos (by omega) e3) (pow_pos (by omega) e4))))
  have hn' : n = (2641665 * Y) * p5 ^ e5 := by rw [hn, hY]; ring
  have hdmem : 2641665 * Y ∈ n.properDivisors := by
    rw [Nat.mem_properDivisors]
    refine ⟨⟨p5 ^ e5, hn'⟩, ?_⟩
    rw [hn']
    have : 2 ≤ p5 ^ e5 := by omega
    have : 0 < 2641665 * Y := Nat.mul_pos (by norm_num) hYpos
    nlinarith
  have hdef := hD _ hdmem
  -- σ(d) via the factor list
  have hsig := sum_divisors_eq_prod_sigmaPE_u2
    [(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (31, 1), (71, a), (p1, e1), (p2, e2), (p3, e3),
      (p4, e4)]
    (by
      intro x hx
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | assumption | norm_num)
    (by
      simp only [List.pairwise_cons, List.mem_cons, List.mem_nil_iff, or_false,
        forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff,
        implies_true]
      refine ⟨⟨?_, ?_⟩, ?_⟩ <;> norm_num <;> omega)
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    pow_one] at hsig
  have e3' : sigmaPE_u2 3 1 = 4 := by decide
  have e5' : sigmaPE_u2 5 1 = 6 := by decide
  have e13 : sigmaPE_u2 13 1 = 14 := by decide
  have e19 : sigmaPE_u2 19 1 = 20 := by decide
  have e23 : sigmaPE_u2 23 1 = 24 := by decide
  have e31 : sigmaPE_u2 31 1 = 32 := by decide
  rw [e3', e5', e13, e19, e23, e31] at hsig
  have hdY : 3 * (5 * (13 * (19 * (23 * (31 * (71 ^ a * (p1 ^ e1 * (p2 ^ e2 * (p3 ^ e3 *
      p4 ^ e4))))))))) = 2641665 * Y := by rw [hY]; ring
  rw [hdY] at hsig
  set X := sigmaPE_u2 71 a * (sigmaPE_u2 p1 e1 * (sigmaPE_u2 p2 e2 * (sigmaPE_u2 p3 e3 *
    sigmaPE_u2 p4 e4))) with hX
  have hsig' : ∑ i ∈ (2641665 * Y).divisors, i = 5160960 * X := by
    rw [hsig, hX]; ring
  have hdefX : 5160960 * X < 2 * (2641665 * Y) := by
    have h := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := 2641665 * Y)
    unfold Nat.Deficient at hdef
    omega
  -- ratio bounds
  have r0 := sPE_mulQ 71 a ha
  have r1 := sPE_mulQ p1 e1 f1
  have r2 := sPE_mulQ p2 e2 f2
  have r3 := sPE_mulQ p3 e3 f3
  have r4 := sPE_mulQ p4 e4 f4
  have hR : (72 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1))) * Y ≤
      (71 * (p1 * p2 * p3 * p4)) * X := by
    calc (72 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1))) * Y
        = ((71 + 1) * 71 ^ a) * (((p1 + 1) * p1 ^ e1) * (((p2 + 1) * p2 ^ e2) *
            (((p3 + 1) * p3 ^ e3) * ((p4 + 1) * p4 ^ e4)))) := by rw [hY]; ring
      _ ≤ (71 * sigmaPE_u2 71 a) * ((p1 * sigmaPE_u2 p1 e1) * ((p2 * sigmaPE_u2 p2 e2) *
            ((p3 * sigmaPE_u2 p3 e3) * (p4 * sigmaPE_u2 p4 e4)))) := by gcongr
      _ = _ := by rw [hX]; ring
  have hineq : 371589120 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)) <
      375116430 * (p1 * p2 * p3 * p4) := by
    have hpos : 0 < 71 * (p1 * p2 * p3 * p4) :=
      Nat.mul_pos (by norm_num) (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega))
    have hc : (371589120 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1))) * Y <
        (375116430 * (p1 * p2 * p3 * p4)) * Y := by
      calc (371589120 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1))) * Y
          = 5160960 * ((72 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1))) * Y) := by ring
        _ ≤ 5160960 * ((71 * (p1 * p2 * p3 * p4)) * X) := Nat.mul_le_mul_left _ hR
        _ = (71 * (p1 * p2 * p3 * p4)) * (5160960 * X) := by ring
        _ < (71 * (p1 * p2 * p3 * p4)) * (2 * (2641665 * Y)) :=
            Nat.mul_lt_mul_of_pos_left hdefX hpos
        _ = _ := by ring
    exact Nat.lt_of_mul_lt_mul_right hc
  have hsize : 2641665 * 71 * (p1 * p2 * p3 * p4 * p5) < 10 ^ 21 := by
    have : 71 * (p1 * (p2 * (p3 * (p4 * p5)))) ≤
        71 ^ a * (p1 ^ e1 * (p2 ^ e2 * (p3 ^ e3 * (p4 ^ e4 * p5 ^ e5)))) := by gcongr
    have e : 2641665 * 71 * (p1 * p2 * p3 * p4 * p5) =
        2641665 * (71 * (p1 * (p2 * (p3 * (p4 * p5))))) := by ring
    rw [e]
    rw [hn] at hlt
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ this) hlt
  exact key p1 p2 p3 p4 p5 h1 h12 h23 h34 h45 hsize hineq

theorem core : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h73 xs ys ⟨hxs0, hys, hlen⟩ ⟨hpr, hpw⟩ n hlt hW hD
  rcases ys with _ | ⟨⟨q, a⟩, ys'⟩
  · simp at hlen
  simp only [List.foldr_cons] at hys
  obtain ⟨hq71, hq2, hqp, hqodd, ha, hrest⟩ := hys
  by_cases hq73 : 73 ≤ q
  · exact h73 xs ((q, a) :: ys') ⟨hxs0, ⟨hq73, hq2, hqp, hqodd, ha, hrest⟩, hlen⟩ ⟨hpr, hpw⟩
      hlt hW hD
  have hq : q = 71 := by
    have : q = 71 ∨ q = 72 := by omega
    rcases this with rfl | rfl
    · rfl
    · exact absurd hqp (by norm_num)
  subst hq
  rcases List.forall₂_cons_left_iff.mp hxs0 with ⟨⟨p0, e0⟩, xs1, hs0, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p1, e1⟩, xs2, hs1, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p2, e2⟩, xs3, hs2, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨⟨p3, e3⟩, xs4, hs3, hxs4, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs4 with ⟨⟨p4, e4⟩, xs5, hs4, hxs5, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs5 with ⟨⟨p5, e5⟩, xs6, hs5, hxs6, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs6 with rfl
  rcases hs0 with ⟨_, rfl, _, he0⟩
  obtain rfl : e0 = 1 := (he0 rfl).symm
  rcases hs1 with ⟨_, rfl, _, he1⟩
  obtain rfl : e1 = 1 := (he1 rfl).symm
  rcases hs2 with ⟨_, rfl, _, he2⟩
  obtain rfl : e2 = 1 := (he2 rfl).symm
  rcases hs3 with ⟨_, rfl, _, he3⟩
  obtain rfl : e3 = 1 := (he3 rfl).symm
  rcases hs4 with ⟨_, rfl, _, he4⟩
  obtain rfl : e4 = 1 := (he4 rfl).symm
  rcases hs5 with ⟨_, rfl, _, he5⟩
  obtain rfl : e5 = 1 := (he5 rfl).symm
  have hfacts := foldr_facts ys' (71 + 2) hrest
  have hpw' : ys'.Pairwise (fun x y => x.1 < y.1) :=
    (List.pairwise_cons.mp (List.pairwise_append.mp hpw).2.1).2
  have hlen' : ys'.length = 5 := by simpa using hlen
  have hprs : ∀ y ∈ ys', y.1.Prime := fun y hy =>
    hpr y (List.mem_append_right _ (List.mem_cons_of_mem _ hy))
  obtain ⟨y1, y2, y3, y4, y5, rfl⟩ : ∃ y1 y2 y3 y4 y5 : ℕ × ℕ, ys' = [y1, y2, y3, y4, y5] := by
    match ys', hlen' with
    | [y1, y2, y3, y4, y5], _ => exact ⟨y1, y2, y3, y4, y5, rfl⟩
  obtain ⟨r1, f1⟩ := y1
  obtain ⟨r2, f2⟩ := y2
  obtain ⟨r3, f3⟩ := y3
  obtain ⟨r4, f4⟩ := y4
  obtain ⟨r5, f5⟩ := y5
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at hfacts hprs
  simp only [List.pairwise_cons, List.mem_cons, List.mem_nil_iff, or_false,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff,
    implies_true] at hpw'
  obtain ⟨⟨k1, g1⟩, ⟨k2, g2⟩, ⟨k3, g3⟩, ⟨k4, g4⟩, ⟨k5, g5⟩⟩ := hfacts
  obtain ⟨q1, q2, q3, q4, q5⟩ := hprs
  obtain ⟨⟨l12, -, -, -⟩, ⟨l23, -, -⟩, ⟨l34, -⟩, l45⟩ := hpw'
  refine case71 a ha r1 f1 r2 f2 r3 f3 r4 f4 r5 f5 q1 q2 q3 q4 g1 g2 g3 g4 g5 k1 l12 l23 l34 l45
    n ?_ hlt hD
  simp only [n, List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, pow_one]
  ring

end E470K3

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := E470K3.core
