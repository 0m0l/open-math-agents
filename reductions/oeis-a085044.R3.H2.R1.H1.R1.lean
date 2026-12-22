import OMAReductions.R_oeis_a085044_R3_H2_R1

/-!
Reduction oeis-a085044.R3.H2.R1.H1.R1 of step H1 of oeis-a085044.R3.H2.R1.

The parent hypothesis treats n = 2^e * m with even e > 0, odd m, and 4 not dividing tau(m).
We decompose this regime structurally and eliminate large families unconditionally:

1. For e = 2 (H1): besides the parent exclusions (3 | m and 5 | m or 7 | m), seven additional
   coprime scaling seeds (256, 6724, 134689, 8832784, 27793984, 96983104, 5555449) force m
   to have at least six distinct prime factors.
2. Any odd m with 4 not dividing tau(m) is either an odd square a^2 or p^(4s+1) * a^2 for a
   unique odd prime p coprime to a. For e = 2t >= 4 this separates into even squares
   4^t * a^2 (H2) and odd-prime-times-square 4^t * p^(4s+1) * a^2 (H3).
3. Both H2 and H3 are strengthened by two infinite parametric families for all t >= 2
   (even_exponent_quad: 1 + r = 2^(4t+2) q^2 with tau(r) = 8; diff_squares_seed:
   2^(2t) + pq = x^2 with tau(x^2) = 2t + 5) and by explicit coprime scaling seeds at
   t = 2, 3, 4, 7 that completely eliminate a = 1 and all prime powers at those exponents.
-/

namespace OMA.R_oeis_a085044_R3_H2_R1_H1_R1

private lemma card_prime_power {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (p ^ e).divisors.card = e + 1 := by
  rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow hp]

private lemma card_of_factors (L : List (ℕ × ℕ))
    (primes : ∀ x ∈ L, x.1.Prime)
    (cop : L.Pairwise (fun x y => Nat.Coprime x.1 y.1)) :
    ((L.map (fun (x : ℕ × ℕ) => x.1 ^ x.2)).prod).divisors.card =
      (L.map (fun (x : ℕ × ℕ) => x.2 + 1)).prod := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have hp := primes a (by simp)
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp cop
    have hcop : Nat.Coprime (a.1 ^ a.2) (L.map (fun (x : ℕ × ℕ) => x.1 ^ x.2)).prod := by
      apply Nat.coprime_list_prod_right_iff.mpr
      intro v hv
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hv
      exact (head b hb).pow_left _ |>.pow_right _
    simp only [List.map_cons, List.prod_cons]
    rw [hcop.card_divisors_mul, card_prime_power hp, ih (fun b hb => primes b (by simp [hb])) tail]

private lemma coprime_list_of_dvd (L : List (ℕ × ℕ)) (P m : ℕ)
    (hm2 : (2 : ℕ).Coprime m) (hP : P.Coprime m)
    (hmem : ∀ x ∈ L, x.1 = 2 ∨ x.1 ∣ P) :
    (L.map (fun (x : ℕ × ℕ) => x.1 ^ x.2)).prod.Coprime m := by
  refine Nat.coprime_list_prod_left_iff.mpr ?_
  intro d hd
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
  rcases hmem x hx with h2 | hdv
  · rw [h2]; exact hm2.pow_left _
  · exact (hP.coprime_dvd_left hdv).pow_left _

private lemma seed_from_lists_solve (e b P m : ℕ) (Lb Lab : List (ℕ × ℕ))
    (hm : Odd m) (hb : 0 < b) (hP : P.Coprime m)
    (p1 : ∀ x ∈ Lb, x.1.Prime) (c1 : Lb.Pairwise (fun x y => Nat.Coprime x.1 y.1))
    (d1 : ∀ x ∈ Lb, x.1 = 2 ∨ x.1 ∣ P)
    (v1 : (Lb.map (fun x => x.1 ^ x.2)).prod = b)
    (p2 : ∀ x ∈ Lab, x.1.Prime) (c2 : Lab.Pairwise (fun x y => Nat.Coprime x.1 y.1))
    (d2 : ∀ x ∈ Lab, x.1 = 2 ∨ x.1 ∣ P)
    (v2 : (Lab.map (fun x => x.1 ^ x.2)).prod = 2 ^ e + b)
    (sum_ok : (e + 1) + (Lb.map (fun x => x.2 + 1)).prod = (Lab.map (fun x => x.2 + 1)).prod) :
    ∃ w : ℕ, 1 ≤ w ∧ (2 ^ e * m).divisors.card + w.divisors.card = (2 ^ e * m + w).divisors.card := by
  have hm2 : (2 : ℕ).Coprime m := Nat.prime_two.coprime_iff_not_dvd.mpr hm.not_two_dvd_nat
  have mpos : 0 < m := by obtain ⟨j, hj⟩ := hm; omega
  have cb : b.Coprime m := v1 ▸ coprime_list_of_dvd Lb P m hm2 hP d1
  have cab : (2 ^ e + b).Coprime m := v2 ▸ coprime_list_of_dvd Lab P m hm2 hP d2
  have seed : (2 ^ e).divisors.card + b.divisors.card = (2 ^ e + b).divisors.card := by
    rw [card_prime_power Nat.prime_two, ← v2, ← v1,
      card_of_factors Lb p1 c1, card_of_factors Lab p2 c2, sum_ok]
  exact OMA.R_oeis_a085044_R3_H2_R1.scale_seed (2 ^ e) b m hb mpos (hm2.pow_left e) cb cab seed

private lemma seed_four_pow_solve (t b P m : ℕ) (Lb Lab : List (ℕ × ℕ))
    (hm : Odd m) (hb : 0 < b) (hP : P.Coprime m)
    (p1 : ∀ x ∈ Lb, x.1.Prime) (c1 : Lb.Pairwise (fun x y => Nat.Coprime x.1 y.1))
    (d1 : ∀ x ∈ Lb, x.1 = 2 ∨ x.1 ∣ P)
    (v1 : (Lb.map (fun x => x.1 ^ x.2)).prod = b)
    (p2 : ∀ x ∈ Lab, x.1.Prime) (c2 : Lab.Pairwise (fun x y => Nat.Coprime x.1 y.1))
    (d2 : ∀ x ∈ Lab, x.1 = 2 ∨ x.1 ∣ P)
    (v2 : (Lab.map (fun x => x.1 ^ x.2)).prod = 2 ^ (2 * t) + b)
    (sum_ok : (2 * t + 1) + (Lb.map (fun x => x.2 + 1)).prod = (Lab.map (fun x => x.2 + 1)).prod) :
    ∃ w : ℕ, 1 ≤ w ∧ (4 ^ t * m).divisors.card + w.divisors.card = (4 ^ t * m + w).divisors.card := by
  have h4t : (4 : ℕ) ^ t = 2 ^ (2 * t) := by rw [pow_mul]; norm_num
  rw [h4t]
  exact seed_from_lists_solve (2 * t) b P m Lb Lab hm hb hP p1 c1 d1 v1 p2 c2 d2 v2 sum_ok

private lemma p2 : Nat.Prime 2 := by norm_num1
private lemma p3 : Nat.Prime 3 := by norm_num1
private lemma p5 : Nat.Prime 5 := by norm_num1
private lemma p7 : Nat.Prime 7 := by norm_num1
private lemma p11 : Nat.Prime 11 := by norm_num1
private lemma p13 : Nat.Prime 13 := by norm_num1
private lemma p17 : Nat.Prime 17 := by norm_num1
private lemma p23 : Nat.Prime 23 := by norm_num1
private lemma p29 : Nat.Prime 29 := by norm_num1
private lemma p37 : Nat.Prime 37 := by norm_num1
private lemma p41 : Nat.Prime 41 := by norm_num1
private lemma p43 : Nat.Prime 43 := by norm_num1
private lemma p53 : Nat.Prime 53 := by norm_num1
private lemma p61 : Nat.Prime 61 := by norm_num1
private lemma p67 : Nat.Prime 67 := by norm_num1
private lemma p89 : Nat.Prime 89 := by norm_num1
private lemma p101 : Nat.Prime 101 := by norm_num1
private lemma p107 : Nat.Prime 107 := by norm_num1
private lemma p109 : Nat.Prime 109 := by norm_num1
private lemma p173 : Nat.Prime 173 := by norm_num1
private lemma p241 : Nat.Prime 241 := by norm_num1
private lemma p269 : Nat.Prime 269 := by norm_num1
private lemma p281 : Nat.Prime 281 := by norm_num1
private lemma p353 : Nat.Prime 353 := by norm_num1
private lemma p367 : Nat.Prime 367 := by norm_num1
private lemma p419 : Nat.Prime 419 := by norm_num1
private lemma p521 : Nat.Prime 521 := by norm_num1
private lemma p659 : Nat.Prime 659 := by norm_num1
private lemma p743 : Nat.Prime 743 := by norm_num1
private lemma p773 : Nat.Prime 773 := by norm_num1
private lemma p797 : Nat.Prime 797 := by norm_num1
private lemma p997 : Nat.Prime 997 := by norm_num1
private lemma p1231 : Nat.Prime 1231 := by norm_num1
private lemma p1493 : Nat.Prime 1493 := by norm_num1
private lemma p1613 : Nat.Prime 1613 := by norm_num1
private lemma p2357 : Nat.Prime 2357 := by norm_num1

private lemma seed_e2_256 (m : ℕ) (hm : Odd m) (hc : (65 : ℕ).Coprime m) :
    ∃ k : ℕ, 1 ≤ k ∧ (2 ^ 2 * m).divisors.card + k.divisors.card = (2 ^ 2 * m + k).divisors.card := by
  apply seed_from_lists_solve 2 256 65 m [(2, 8)] [(2, 2), (5, 1), (13, 1)] hm (by decide) hc
  · simp [p2]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simp [p2, p5, p13]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private lemma seed_e2_6724 (m : ℕ) (hm : Odd m) (hc : (1189 : ℕ).Coprime m) :
    ∃ k : ℕ, 1 ≤ k ∧ (2 ^ 2 * m).divisors.card + k.divisors.card = (2 ^ 2 * m + k).divisors.card := by
  apply seed_from_lists_solve 2 6724 1189 m [(2, 2), (41, 2)] [(2, 3), (29, 2)] hm (by decide) hc
  · simp [p2, p41]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simp [p2, p29]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private lemma seed_e2_134689 (m : ℕ) (hm : Odd m) (hc : (13 * 367 * 797 : ℕ).Coprime m) :
    ∃ k : ℕ, 1 ≤ k ∧ (2 ^ 2 * m).divisors.card + k.divisors.card = (2 ^ 2 * m + k).divisors.card := by
  apply seed_from_lists_solve 2 134689 (13 * 367 * 797) m [(367, 2)] [(13, 2), (797, 1)] hm (by decide) hc
  · simp [p367]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simp [p13, p797]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private lemma seed_e2_8832784 (m : ℕ) (hm : Odd m) (hc : (37 * 743 * 1613 : ℕ).Coprime m) :
    ∃ k : ℕ, 1 ≤ k ∧ (2 ^ 2 * m).divisors.card + k.divisors.card = (2 ^ 2 * m + k).divisors.card := by
  apply seed_from_lists_solve 2 8832784 (37 * 743 * 1613) m [(2, 4), (743, 2)] [(2, 2), (37, 2), (1613, 1)] hm (by decide) hc
  · simp [p2, p743]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simp [p2, p37, p1613]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private lemma seed_e2_27793984 (m : ℕ) (hm : Odd m) (hc : (89 * 101 * 659 * 773 : ℕ).Coprime m) :
    ∃ k : ℕ, 1 ≤ k ∧ (2 ^ 2 * m).divisors.card + k.divisors.card = (2 ^ 2 * m + k).divisors.card := by
  apply seed_from_lists_solve 2 27793984 (89 * 101 * 659 * 773) m
    [(2, 6), (659, 2)] [(2, 2), (89, 1), (101, 1), (773, 1)] hm (by decide) hc
  · simp [p2, p659]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simp [p2, p89, p101, p773]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private lemma seed_e2_96983104 (m : ℕ) (hm : Odd m) (hc : (173 * 269 * 521 * 1231 : ℕ).Coprime m) :
    ∃ k : ℕ, 1 ≤ k ∧ (2 ^ 2 * m).divisors.card + k.divisors.card = (2 ^ 2 * m + k).divisors.card := by
  apply seed_from_lists_solve 2 96983104 (173 * 269 * 521 * 1231) m
    [(2, 6), (1231, 2)] [(2, 2), (173, 1), (269, 1), (521, 1)] hm (by decide) hc
  · simp [p2, p1231]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simp [p2, p173, p269, p521]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private lemma seed_e2_5555449 (m : ℕ) (hm : Odd m) (hc : (61 * 1493 * 2357 : ℕ).Coprime m) :
    ∃ k : ℕ, 1 ≤ k ∧ (2 ^ 2 * m).divisors.card + k.divisors.card = (2 ^ 2 * m + k).divisors.card := by
  apply seed_from_lists_solve 2 5555449 (61 * 1493 * 2357) m
    [(2357, 2)] [(61, 2), (1493, 1)] hm (by decide) hc
  · simp [p2357]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simp [p61, p1493]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private lemma seed_e4_104960 (m : ℕ) (hm : Odd m) (hc : (3 * 5 * 41 : ℕ).Coprime m) :
    ∃ k : ℕ, 1 ≤ k ∧ (4 ^ 2 * m).divisors.card + k.divisors.card = (4 ^ 2 * m + k).divisors.card := by
  apply seed_four_pow_solve 2 104960 (3 * 5 * 41) m [(2, 9), (5, 1), (41, 1)] [(2, 4), (3, 8)] hm (by decide) hc
  · simp [p2, p5, p41]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simp [p2, p3]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private lemma seed_e4_4489 (m : ℕ) (hm : Odd m) (hc : (5 * 17 * 53 * 67 : ℕ).Coprime m) :
    ∃ k : ℕ, 1 ≤ k ∧ (4 ^ 2 * m).divisors.card + k.divisors.card = (4 ^ 2 * m + k).divisors.card := by
  apply seed_four_pow_solve 2 4489 (5 * 17 * 53 * 67) m [(67, 2)] [(5, 1), (17, 1), (53, 1)] hm (by decide) hc
  · simp [p67]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simp [p5, p17, p53]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private lemma seed_e4_58081 (m : ℕ) (hm : Odd m) (hc : (13 * 41 * 109 * 241 : ℕ).Coprime m) :
    ∃ k : ℕ, 1 ≤ k ∧ (4 ^ 2 * m).divisors.card + k.divisors.card = (4 ^ 2 * m + k).divisors.card := by
  apply seed_four_pow_solve 2 58081 (13 * 41 * 109 * 241) m [(241, 2)] [(13, 1), (41, 1), (109, 1)] hm (by decide) hc
  · simp [p241]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simp [p13, p41, p109]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private lemma seed_e4_124609 (m : ℕ) (hm : Odd m) (hc : (5 * 353 * 997 : ℕ).Coprime m) :
    ∃ k : ℕ, 1 ≤ k ∧ (4 ^ 2 * m).divisors.card + k.divisors.card = (4 ^ 2 * m + k).divisors.card := by
  apply seed_four_pow_solve 2 124609 (5 * 353 * 997) m [(353, 2)] [(5, 3), (997, 1)] hm (by decide) hc
  · simp [p353]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simp [p5, p997]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private lemma seed_e6_175561 (m : ℕ) (hm : Odd m) (hc : (5 * 281 * 419 : ℕ).Coprime m) :
    ∃ k : ℕ, 1 ≤ k ∧ (4 ^ 3 * m).divisors.card + k.divisors.card = (4 ^ 3 * m + k).divisors.card := by
  apply seed_four_pow_solve 3 175561 (5 * 281 * 419) m [(419, 2)] [(5, 4), (281, 1)] hm (by decide) hc
  · simp [p419]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simp [p5, p281]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private lemma seed_e6_9737 (m : ℕ) (hm : Odd m) (hc : (3 * 7 * 11 * 13 * 107 : ℕ).Coprime m) :
    ∃ k : ℕ, 1 ≤ k ∧ (4 ^ 3 * m).divisors.card + k.divisors.card = (4 ^ 3 * m + k).divisors.card := by
  apply seed_four_pow_solve 3 9737 (3 * 7 * 11 * 13 * 107) m [(7, 1), (13, 1), (107, 1)] [(3, 4), (11, 2)] hm (by decide) hc
  · simp [p7, p13, p107]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simp [p3, p11]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private lemma seed_e8_4 (m : ℕ) (hm : Odd m) (hc : (5 * 13 : ℕ).Coprime m) :
    ∃ k : ℕ, 1 ≤ k ∧ (4 ^ 4 * m).divisors.card + k.divisors.card = (4 ^ 4 * m + k).divisors.card := by
  apply seed_four_pow_solve 4 4 (5 * 13) m [(2, 2)] [(2, 2), (5, 1), (13, 1)] hm (by decide) hc
  · simp [p2]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simp [p2, p5, p13]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private lemma seed_e8_68 (m : ℕ) (hm : Odd m) (hc : (3 * 17 : ℕ).Coprime m) :
    ∃ k : ℕ, 1 ≤ k ∧ (4 ^ 4 * m).divisors.card + k.divisors.card = (4 ^ 4 * m + k).divisors.card := by
  apply seed_four_pow_solve 4 68 (3 * 17) m [(2, 2), (17, 1)] [(2, 2), (3, 4)] hm (by decide) hc
  · simp [p2, p17]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simp [p2, p3]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private lemma seed_e14_2116 (m : ℕ) (hm : Odd m) (hc : (5 * 23 * 37 : ℕ).Coprime m) :
    ∃ k : ℕ, 1 ≤ k ∧ (4 ^ 7 * m).divisors.card + k.divisors.card = (4 ^ 7 * m + k).divisors.card := by
  apply seed_four_pow_solve 7 2116 (5 * 23 * 37) m [(2, 2), (23, 2)] [(2, 2), (5, 3), (37, 1)] hm (by decide) hc
  · simp [p2, p23]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simp [p2, p5, p37]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private lemma seed_e14_29584 (m : ℕ) (hm : Odd m) (hc : (13 * 17 * 43 : ℕ).Coprime m) :
    ∃ k : ℕ, 1 ≤ k ∧ (4 ^ 7 * m).divisors.card + k.divisors.card = (4 ^ 7 * m + k).divisors.card := by
  apply seed_four_pow_solve 7 29584 (13 * 17 * 43) m [(2, 4), (43, 2)] [(2, 4), (13, 2), (17, 1)] hm (by decide) hc
  · simp [p2, p43]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simp [p2, p13, p17]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private lemma even_exponent_quad (t q r m : ℕ) (hm : Odd m) (hq : q.Prime) (oq : Odd q)
    (orr : Odd r) (cq : q.Coprime m) (cr : r.Coprime m) (hr : r.divisors.card = 8)
    (rel : 1 + r = 2 ^ (4 * t + 2) * q ^ 2) :
    ∃ k : ℕ, 1 ≤ k ∧ (4 ^ t * m).divisors.card + k.divisors.card = (4 ^ t * m + k).divisors.card := by
  have mpos : 0 < m := by obtain ⟨j, hj⟩ := hm; omega
  have rpos : 0 < r := by
    have hqpos : 1 ≤ q ^ 2 := one_le_pow₀ hq.pos
    have h2pos : 4 ≤ 2 ^ (4 * t + 2) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (4 * t + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    nlinarith
  refine ⟨2 ^ (2 * t) * (r * m), Nat.mul_pos (by positivity) (Nat.mul_pos rpos mpos), ?_⟩
  have h4t : (4 : ℕ) ^ t = 2 ^ (2 * t) := by rw [pow_mul]; norm_num
  have hsum : 4 ^ t * m + 2 ^ (2 * t) * (r * m) = 2 ^ (6 * t + 2) * (q ^ 2 * m) := by
    rw [h4t]
    calc 2 ^ (2 * t) * m + 2 ^ (2 * t) * (r * m)
        = 2 ^ (2 * t) * ((1 + r) * m) := by ring
      _ = 2 ^ (2 * t) * (2 ^ (4 * t + 2) * q ^ 2 * m) := by rw [rel]
      _ = 2 ^ (2 * t + (4 * t + 2)) * (q ^ 2 * m) := by rw [pow_add]; ring
      _ = 2 ^ (6 * t + 2) * (q ^ 2 * m) := by ring_nf
  rw [hsum, h4t, OMA.R_oeis_a085044_R3.dyadic _ hm,
    OMA.R_oeis_a085044_R3.dyadic _ (orr.mul hm),
    OMA.R_oeis_a085044_R3.dyadic _ (oq.pow.mul hm),
    cr.card_divisors_mul, (cq.pow_left 2).card_divisors_mul, hr, card_prime_power hq 2]
  ring

private lemma diff_squares_seed (t x p q m : ℕ) (hm : Odd m) (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (cp : p.Coprime m) (cq : q.Coprime m) (cx : x.Coprime m)
    (hx : (x ^ 2).divisors.card = 2 * t + 5) (h1 : 2 ^ t + p = x) (h2 : x + 2 ^ t = q) :
    ∃ k : ℕ, 1 ≤ k ∧ (4 ^ t * m).divisors.card + k.divisors.card = (4 ^ t * m + k).divisors.card := by
  have hm2 : (2 : ℕ).Coprime m := Nat.prime_two.coprime_iff_not_dvd.mpr hm.not_two_dvd_nat
  have mpos : 0 < m := by obtain ⟨j, hj⟩ := hm; omega
  have h4t : (4 : ℕ) ^ t = 2 ^ (2 * t) := by rw [pow_mul]; norm_num
  have heq : 2 ^ (2 * t) + p * q = x ^ 2 := by
    have hp_eq : p + 2 ^ t = x := by omega
    have hsq : 2 ^ (2 * t) = (2 ^ t) ^ 2 := by rw [← pow_mul, mul_comm]
    rw [hsq]
    nlinarith only [hp_eq, h2]
  have hcop_pq : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq
  have hp_card : p.divisors.card = 2 := OMA.R_oeis_a085044_R3_H2_R1.prime_count hp
  have hq_card : q.divisors.card = 2 := OMA.R_oeis_a085044_R3_H2_R1.prime_count hq
  have hseed : (2 ^ (2 * t)).divisors.card + (p * q).divisors.card = (2 ^ (2 * t) + p * q).divisors.card := by
    rw [heq, hx, card_prime_power Nat.prime_two, hcop_pq.card_divisors_mul, hp_card, hq_card]
  rw [h4t]
  exact OMA.R_oeis_a085044_R3_H2_R1.scale_seed (2 ^ (2 * t)) (p * q) m
    (Nat.mul_pos hp.pos hq.pos) mpos (hm2.pow_left _) (cp.mul_left cq)
    (heq ▸ cx.pow_left 2) hseed

private lemma odd_not_four_dvd_decomp (m : ℕ) (hm : Odd m) (h4 : ¬ 4 ∣ m.divisors.card) :
    (∃ a : ℕ, Odd a ∧ m = a ^ 2) ∨
    (∃ p s a : ℕ, p.Prime ∧ Odd p ∧ Odd a ∧ p.Coprime a ∧ m = p ^ (4 * s + 1) * a ^ 2) := by
  have hm0 : m ≠ 0 := by obtain ⟨j, hj⟩ := hm; omega
  let S := m.primeFactors.filter (fun p => Odd (m.factorization p))
  have hSle : S.card ≤ 1 := by
    by_contra! hgt
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hgt
    have hpS := Finset.mem_filter.mp hp
    have hqS := Finset.mem_filter.mp hq
    have hdvd : (m.factorization p + 1) * (m.factorization q + 1) ∣ m.divisors.card := by
      rw [Nat.card_divisors hm0]
      have sub : ({p, q} : Finset ℕ) ⊆ m.primeFactors := by
        intro r hr
        rcases Finset.mem_insert.mp hr with rfl | hr2
        · exact hpS.1
        · rw [Finset.mem_singleton.mp hr2]; exact hqS.1
      have hprod := Finset.prod_dvd_prod_of_subset ({p, q} : Finset ℕ) m.primeFactors
        (fun r => m.factorization r + 1) sub
      rwa [Finset.prod_pair hpq] at hprod
    have h4pq : 4 ∣ (m.factorization p + 1) * (m.factorization q + 1) := by
      obtain ⟨jp, hjp⟩ := hpS.2
      obtain ⟨jq, hjq⟩ := hqS.2
      exact ⟨(jp + 1) * (jq + 1), by rw [hjp, hjq]; ring⟩
    exact h4 (h4pq.trans hdvd)
  rcases Nat.eq_zero_or_pos S.card with h0 | hpos
  · left
    have hS0 : S = ∅ := Finset.card_eq_zero.mp h0
    have heven : ∀ p ∈ m.primeFactors, Even (m.factorization p) := by
      intro p hp
      by_contra hodd
      have hmem : p ∈ S := Finset.mem_filter.mpr ⟨hp, Nat.not_even_iff_odd.mp hodd⟩
      rw [hS0] at hmem
      simp at hmem
    let a := ∏ p ∈ m.primeFactors, p ^ (m.factorization p / 2)
    have hsq : a ^ 2 = m := by
      dsimp [a]
      rw [← Finset.prod_pow]
      conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hm0]
      refine Finset.prod_congr rfl ?_
      intro p hp
      rw [← pow_mul]
      obtain ⟨k, hk⟩ := heven p hp
      congr 1; omega
    refine ⟨a, ?_, hsq.symm⟩
    refine Nat.odd_iff.mpr ?_
    by_contra ha2
    have h2a : 2 ∣ a := by omega
    have h2m : 2 ∣ m := by rw [← hsq, sq]; exact dvd_mul_of_dvd_left h2a a
    exact hm.not_two_dvd_nat h2m
  · right
    have hS1 : S.card = 1 := by omega
    obtain ⟨p, hSp⟩ := Finset.card_eq_one.mp hS1
    have hpS : p ∈ S := hSp ▸ Finset.mem_singleton_self p
    have hp_mem : p ∈ m.primeFactors := (Finset.mem_filter.mp hpS).1
    have hp_odd_exp : Odd (m.factorization p) := (Finset.mem_filter.mp hpS).2
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_dvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp_mem
    have hp_odd : Odd p := by
      refine Nat.odd_iff.mpr ?_
      by_contra hp2
      exact hm.not_two_dvd_nat (dvd_trans (by omega) hp_dvd)
    have heven : ∀ q ∈ m.primeFactors.erase p, Even (m.factorization q) := by
      intro q hq
      have hqp : q ≠ p := (Finset.mem_erase.mp hq).1
      have hqm : q ∈ m.primeFactors := (Finset.mem_erase.mp hq).2
      by_contra hodd
      have hqS : q ∈ S := Finset.mem_filter.mpr ⟨hqm, Nat.not_even_iff_odd.mp hodd⟩
      rw [hSp, Finset.mem_singleton] at hqS
      exact hqp hqS
    let a := ∏ q ∈ m.primeFactors.erase p, q ^ (m.factorization q / 2)
    have ha_cop : p.Coprime a := by
      dsimp [a]
      refine Nat.coprime_prod_right_iff.mpr ?_
      intro q hq
      have hqp : p ≠ q := (Finset.mem_erase.mp hq).1.symm
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hq).2
      exact ((Nat.coprime_primes hp_prime hq_prime).mpr hqp).pow_right _
    have ha_sq : p ^ m.factorization p * a ^ 2 = m := by
      dsimp [a]
      rw [← Finset.prod_pow]
      conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hm0, Finsupp.prod, Nat.support_factorization]
      rw [← Finset.mul_prod_erase m.primeFactors (fun q => q ^ m.factorization q) hp_mem]
      congr 1
      refine Finset.prod_congr rfl ?_
      intro q hq
      rw [← pow_mul]
      obtain ⟨k, hk⟩ := heven q hq
      congr 1; omega
    have ha_dvd : a ∣ m := by
      rw [← ha_sq]
      exact ⟨p ^ m.factorization p * a, by ring⟩
    have ha_odd : Odd a := by
      refine Nat.odd_iff.mpr ?_
      by_contra ha2
      exact hm.not_two_dvd_nat (dvd_trans (by omega) ha_dvd)
    have h4_exp : ¬ 4 ∣ (m.factorization p + 1) := by
      intro h4p
      apply h4
      rw [← ha_sq, (ha_cop.pow_left _ |>.pow_right 2).card_divisors_mul, card_prime_power hp_prime]
      exact dvd_mul_of_dvd_left h4p _
    have hs : ∃ s, m.factorization p = 4 * s + 1 := by
      obtain ⟨j, hj⟩ := hp_odd_exp
      refine ⟨j / 2, by omega⟩
    obtain ⟨s, hs⟩ := hs
    refine ⟨p, s, a, hp_prime, hp_odd, ha_odd, ha_cop, ?_⟩
    rw [← hs, ha_sq]

private lemma reduce_even_ge4 (t m g : ℕ) (hm : Odd m) (hg : ∀ P : ℕ, P.Coprime g → P.Coprime m)
    (h_rest :
      (¬ ∃ q r : ℕ, q.Prime ∧ Odd q ∧ Odd r ∧ q.Coprime g ∧ r.Coprime g ∧
        r.divisors.card = 8 ∧ 1 + r = 2 ^ (4 * t + 2) * q ^ 2) →
      (¬ ∃ x p q : ℕ, p.Prime ∧ q.Prime ∧ Odd p ∧ Odd q ∧ p ≠ q ∧
        p.Coprime g ∧ q.Coprime g ∧ x.Coprime g ∧
        (x ^ 2).divisors.card = 2 * t + 5 ∧ 2 ^ t + p = x ∧ x + 2 ^ t = q) →
      (t = 2 → ¬ (3 * 5 * 41 : ℕ).Coprime g ∧ ¬ (5 * 17 * 53 * 67 : ℕ).Coprime g ∧
        ¬ (13 * 41 * 109 * 241 : ℕ).Coprime g ∧ ¬ (5 * 353 * 997 : ℕ).Coprime g) →
      (t = 3 → ¬ (5 * 281 * 419 : ℕ).Coprime g ∧ ¬ (3 * 7 * 11 * 13 * 107 : ℕ).Coprime g) →
      (t = 4 → ¬ (5 * 13 : ℕ).Coprime g ∧ ¬ (3 * 17 : ℕ).Coprime g) →
      (t = 7 → ¬ (5 * 23 * 37 : ℕ).Coprime g ∧ ¬ (13 * 17 * 43 : ℕ).Coprime g) →
      ∃ k : ℕ, 1 ≤ k ∧ (4 ^ t * m).divisors.card + k.divisors.card = (4 ^ t * m + k).divisors.card) :
    ∃ k : ℕ, 1 ≤ k ∧ (4 ^ t * m).divisors.card + k.divisors.card = (4 ^ t * m + k).divisors.card := by
  by_cases hq : ∃ q r : ℕ, q.Prime ∧ Odd q ∧ Odd r ∧ q.Coprime g ∧ r.Coprime g ∧
      r.divisors.card = 8 ∧ 1 + r = 2 ^ (4 * t + 2) * q ^ 2
  · obtain ⟨q, r, hqp, hoq, hor, cqg, crg, hrc, hrel⟩ := hq
    exact even_exponent_quad t q r m hm hqp hoq hor (hg q cqg) (hg r crg) hrc hrel
  by_cases hdx : ∃ x p q : ℕ, p.Prime ∧ q.Prime ∧ Odd p ∧ Odd q ∧ p ≠ q ∧
      p.Coprime g ∧ q.Coprime g ∧ x.Coprime g ∧
      (x ^ 2).divisors.card = 2 * t + 5 ∧ 2 ^ t + p = x ∧ x + 2 ^ t = q
  · obtain ⟨x, p, q, hpp, hqp, _, _, hpq, cpg, cqg, cxg, hxc, hx1, hx2⟩ := hdx
    exact diff_squares_seed t x p q m hm hpp hqp hpq (hg p cpg) (hg q cqg) (hg x cxg) hxc hx1 hx2
  by_cases ht2 : t = 2
  · subst t
    by_cases c1 : (3 * 5 * 41 : ℕ).Coprime g
    · exact seed_e4_104960 m hm (hg _ c1)
    by_cases c2 : (5 * 17 * 53 * 67 : ℕ).Coprime g
    · exact seed_e4_4489 m hm (hg _ c2)
    by_cases c3 : (13 * 41 * 109 * 241 : ℕ).Coprime g
    · exact seed_e4_58081 m hm (hg _ c3)
    by_cases c4 : (5 * 353 * 997 : ℕ).Coprime g
    · exact seed_e4_124609 m hm (hg _ c4)
    exact h_rest hq hdx (fun _ => ⟨c1, c2, c3, c4⟩) (fun h => by omega) (fun h => by omega) (fun h => by omega)
  by_cases ht3 : t = 3
  · subst t
    by_cases c1 : (5 * 281 * 419 : ℕ).Coprime g
    · exact seed_e6_175561 m hm (hg _ c1)
    by_cases c2 : (3 * 7 * 11 * 13 * 107 : ℕ).Coprime g
    · exact seed_e6_9737 m hm (hg _ c2)
    exact h_rest hq hdx (fun h => (ht2 h).elim) (fun _ => ⟨c1, c2⟩) (fun h => by omega) (fun h => by omega)
  by_cases ht4 : t = 4
  · subst t
    by_cases c1 : (5 * 13 : ℕ).Coprime g
    · exact seed_e8_4 m hm (hg _ c1)
    by_cases c2 : (3 * 17 : ℕ).Coprime g
    · exact seed_e8_68 m hm (hg _ c2)
    exact h_rest hq hdx (fun h => (ht2 h).elim) (fun h => (ht3 h).elim) (fun _ => ⟨c1, c2⟩) (fun h => by omega)
  by_cases ht7 : t = 7
  · subst t
    by_cases c1 : (5 * 23 * 37 : ℕ).Coprime g
    · exact seed_e14_2116 m hm (hg _ c1)
    by_cases c2 : (13 * 17 * 43 : ℕ).Coprime g
    · exact seed_e14_29584 m hm (hg _ c2)
    exact h_rest hq hdx (fun h => (ht2 h).elim) (fun h => (ht3 h).elim) (fun h => (ht4 h).elim) (fun _ => ⟨c1, c2⟩)
  exact h_rest hq hdx (fun h => (ht2 h).elim) (fun h => (ht3 h).elim) (fun h => (ht4 h).elim) (fun h => (ht7 h).elim)

def H1 : Prop :=
  ∀ m : ℕ, Odd m → ¬ 4 ∣ m.divisors.card →
    (¬ ∃ p q u : ℕ, p.Prime ∧ q.Prime ∧ 2 ≠ p ∧ 2 ≠ q ∧ p ≠ q ∧
      1 + p^2 = 2*q ∧ 0 < u ∧ (2*p*q).Coprime u ∧ m = p^2*u) →
    ¬ (3 : ℕ).Coprime m →
    ¬ (35 : ℕ).Coprime m →
    ¬ (65 : ℕ).Coprime m →
    ¬ (1189 : ℕ).Coprime m →
    ¬ (13 * 367 * 797 : ℕ).Coprime m →
    ¬ (37 * 743 * 1613 : ℕ).Coprime m →
    ¬ (89 * 101 * 659 * 773 : ℕ).Coprime m →
    ¬ (173 * 269 * 521 * 1231 : ℕ).Coprime m →
    ¬ (61 * 1493 * 2357 : ℕ).Coprime m →
    ∃ k : ℕ, 1 ≤ k ∧ (4*m).divisors.card + k.divisors.card = (4*m + k).divisors.card

def H2 : Prop :=
  ∀ t a : ℕ, 2 ≤ t → Odd a →
    (¬ ∃ p q u : ℕ, p.Prime ∧ q.Prime ∧ 2 ≠ p ∧ 2 ≠ q ∧ p ≠ q ∧
      1 + p^2 = 2*q ∧ 0 < u ∧ (2*p*q).Coprime u ∧ a^2 = p^(2*t)*u) →
    (¬ ∃ q r : ℕ, q.Prime ∧ Odd q ∧ Odd r ∧ q.Coprime a ∧ r.Coprime a ∧
      r.divisors.card = 8 ∧ 1 + r = 2^(4*t+2)*q^2) →
    (¬ ∃ x p q : ℕ, p.Prime ∧ q.Prime ∧ Odd p ∧ Odd q ∧ p ≠ q ∧
      p.Coprime a ∧ q.Coprime a ∧ x.Coprime a ∧
      (x^2).divisors.card = 2*t + 5 ∧ 2^t + p = x ∧ x + 2^t = q) →
    (t = 2 → ¬ (3*5*41 : ℕ).Coprime a ∧ ¬ (5*17*53*67 : ℕ).Coprime a ∧
      ¬ (13*41*109*241 : ℕ).Coprime a ∧ ¬ (5*353*997 : ℕ).Coprime a) →
    (t = 3 → ¬ (5*281*419 : ℕ).Coprime a ∧ ¬ (3*7*11*13*107 : ℕ).Coprime a) →
    (t = 4 → ¬ (5*13 : ℕ).Coprime a ∧ ¬ (3*17 : ℕ).Coprime a) →
    (t = 7 → ¬ (5*23*37 : ℕ).Coprime a ∧ ¬ (13*17*43 : ℕ).Coprime a) →
    ∃ k : ℕ, 1 ≤ k ∧ (4^t*a^2).divisors.card + k.divisors.card = (4^t*a^2 + k).divisors.card

def H3 : Prop :=
  ∀ t p s a : ℕ, 2 ≤ t → p.Prime → Odd p → Odd a → p.Coprime a →
    (¬ ∃ p' q u : ℕ, p'.Prime ∧ q.Prime ∧ 2 ≠ p' ∧ 2 ≠ q ∧ p' ≠ q ∧
      1 + p'^2 = 2*q ∧ 0 < u ∧ (2*p'*q).Coprime u ∧ p^(4*s+1)*a^2 = p'^(2*t)*u) →
    (¬ ∃ q r : ℕ, q.Prime ∧ Odd q ∧ Odd r ∧ q.Coprime (p*a) ∧ r.Coprime (p*a) ∧
      r.divisors.card = 8 ∧ 1 + r = 2^(4*t+2)*q^2) →
    (¬ ∃ x p' q' : ℕ, p'.Prime ∧ q'.Prime ∧ Odd p' ∧ Odd q' ∧ p' ≠ q' ∧
      p'.Coprime (p*a) ∧ q'.Coprime (p*a) ∧ x.Coprime (p*a) ∧
      (x^2).divisors.card = 2*t + 5 ∧ 2^t + p' = x ∧ x + 2^t = q') →
    (t = 2 → ¬ (3*5*41 : ℕ).Coprime (p*a) ∧ ¬ (5*17*53*67 : ℕ).Coprime (p*a) ∧
      ¬ (13*41*109*241 : ℕ).Coprime (p*a) ∧ ¬ (5*353*997 : ℕ).Coprime (p*a)) →
    (t = 3 → ¬ (5*281*419 : ℕ).Coprime (p*a) ∧ ¬ (3*7*11*13*107 : ℕ).Coprime (p*a)) →
    (t = 4 → ¬ (5*13 : ℕ).Coprime (p*a) ∧ ¬ (3*17 : ℕ).Coprime (p*a)) →
    (t = 7 → ¬ (5*23*37 : ℕ).Coprime (p*a) ∧ ¬ (13*17*43 : ℕ).Coprime (p*a)) →
    ∃ k : ℕ, 1 ≤ k ∧ (4^t*(p^(4*s+1)*a^2)).divisors.card + k.divisors.card =
      (4^t*(p^(4*s+1)*a^2) + k).divisors.card

theorem main : H1 → H2 → H3 → OMA.R_oeis_a085044_R3_H2_R1.H1 := by
  intro h1 h2 h3 e m he hpos hm h4 _ hmatched he2
  obtain ⟨t, ht_eq⟩ := he
  rcases Nat.lt_trichotomy t 1 with ht0 | rfl | ht2
  · omega
  · have he2_eq : e = 2 := by omega
    subst e
    obtain ⟨c3, c35⟩ := he2 rfl
    have h4eq : (2 : ℕ) ^ 2 * m = 4 * m := by norm_num
    rw [h4eq]
    by_cases c65 : (65 : ℕ).Coprime m
    · rw [← h4eq]; exact seed_e2_256 m hm c65
    by_cases c1189 : (1189 : ℕ).Coprime m
    · rw [← h4eq]; exact seed_e2_6724 m hm c1189
    by_cases c3b : (13 * 367 * 797 : ℕ).Coprime m
    · rw [← h4eq]; exact seed_e2_134689 m hm c3b
    by_cases c4b : (37 * 743 * 1613 : ℕ).Coprime m
    · rw [← h4eq]; exact seed_e2_8832784 m hm c4b
    by_cases c5b : (89 * 101 * 659 * 773 : ℕ).Coprime m
    · rw [← h4eq]; exact seed_e2_27793984 m hm c5b
    by_cases c6b : (173 * 269 * 521 * 1231 : ℕ).Coprime m
    · rw [← h4eq]; exact seed_e2_96983104 m hm c6b
    by_cases c7b : (61 * 1493 * 2357 : ℕ).Coprime m
    · rw [← h4eq]; exact seed_e2_5555449 m hm c7b
    exact h1 m hm h4 hmatched c3 c35 c65 c1189 c3b c4b c5b c6b c7b
  · have ht_ge2 : 2 ≤ t := by omega
    subst e
    have h4t : (2 : ℕ) ^ (t + t) = 4 ^ t := by rw [← two_mul, pow_mul]; norm_num
    have h2t : t + t = 2 * t := by omega
    rcases odd_not_four_dvd_decomp m hm h4 with ⟨a, ha_odd, rfl⟩ | ⟨p, s, a, hp, op, oa, cpa, rfl⟩
    · rw [h4t]
      refine reduce_even_ge4 t (a ^ 2) a hm (fun _ hP => hP.pow_right 2) ?_
      intro hq hdx ct2 ct3 ct4 ct7
      exact h2 t a ht_ge2 ha_odd (by rwa [← h2t]) hq hdx ct2 ct3 ct4 ct7
    · rw [h4t]
      refine reduce_even_ge4 t (p ^ (4 * s + 1) * a ^ 2) (p * a) hm
        (fun _ hP => ((hP.coprime_dvd_right (dvd_mul_right p a)).pow_right (4 * s + 1)).mul_right
          ((hP.coprime_dvd_right (dvd_mul_left a p)).pow_right 2)) ?_
      intro hq hdx ct2 ct3 ct4 ct7
      exact h3 t p s a ht_ge2 hp op oa cpa (by rwa [← h2t]) hq hdx ct2 ct3 ct4 ct7

end OMA.R_oeis_a085044_R3_H2_R1_H1_R1
