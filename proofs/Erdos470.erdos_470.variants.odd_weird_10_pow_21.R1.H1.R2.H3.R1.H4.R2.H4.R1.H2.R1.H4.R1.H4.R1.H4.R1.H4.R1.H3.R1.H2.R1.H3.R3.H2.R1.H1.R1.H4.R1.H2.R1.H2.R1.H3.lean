import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R3_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1
import Mathlib

/-!
# Erdős 470 with sixth prime 859

Let A be the least product from the six fixed slots. For the last three
primes q < r < s, the proper divisor A*q*r must be deficient. Its divisor
sum forces the harmonic mean of q and r above 4241, so q*r*s is at least
4241 cubed. Already A times this lower bound exceeds the cutoff.

-- Credit: @seionwon
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H1.R2.H4.R1.H1.R1.H1.lean (via LTS Wiki)
-- The multiplicativity argument follows s199.

namespace OddWeirdRw2216

private def D (n : ℕ) := ∑ d ∈ n.divisors, d

private lemma cop_mul {m n : ℕ} (h : m.Coprime n) : D (m*n) = D m * D n := by
  have hm : ArithmeticFunction.sigma 1 (m*n) =
      ArithmeticFunction.sigma 1 m * ArithmeticFunction.sigma 1 n :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h
  simpa [ArithmeticFunction.sigma_apply,D] using hm

private lemma prime_sum {p : ℕ} (h : p.Prime) : D p = p+1 := by
  have hsum : D (p^1) = ∑ i ∈ Finset.range (1+1), p^i := by
    unfold D
    rw [Nat.sum_divisors_prime_pow h]
  simpa [Finset.sum_range_succ, Nat.add_comm] using hsum

private lemma below_twice {N d : ℕ} (h : ∀ t ∈ N.properDivisors, t.Deficient)
    (hd : d ∣ N) (hlt : d < N) : D d < 2*d := by
  have hn : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
  have ht := h d (Nat.mem_properDivisors.mpr ⟨hd,hlt⟩)
  unfold Nat.Deficient at ht
  unfold D
  rw [← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
  omega

-- If the harmonic mean exceeds L, so does the geometric mean.
private lemma triple_bound {q r s L : ℕ} (hqr : q ≤ r) (hrs : r ≤ s)
    (h : L*(q+r) < 2*(q*r)) : L^3 ≤ q*r*s := by
  have hsq : 4*(q*r) ≤ (q+r)*(q+r) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hqr
    rw [hk]
    nlinarith [Nat.zero_le (k*k)]
  have ha : 2*L < q+r := by
    have hh : 2*L*(q+r) < (q+r)*(q+r) := by linarith only [hsq,h]
    exact Nat.lt_of_mul_lt_mul_right hh
  have hprod : L*L ≤ q*r := by
    nlinarith only [Nat.mul_le_mul_left L ha.le, h]
  rw [show L^3 = L*L*L by ring]
  exact Nat.mul_le_mul hprod (by omega)

private def A : ℕ := 3^2 * 7^3 * 11 * 19 * 31 * 859

private lemma prefix_sum : D A = 34344960000 := by
  have h3 : D (3^2) = 13 := by
    unfold D
    rw [Nat.sum_divisors_prime_pow (by decide : Nat.Prime 3)]
    decide
  have h7 : D (7^3) = 400 := by
    unfold D
    rw [Nat.sum_divisors_prime_pow (by decide : Nat.Prime 7)]
    decide
  unfold A
  rw [cop_mul (by decide : Nat.Coprime (3^2 * 7^3 * 11 * 19 * 31) (859)),
    cop_mul (by decide : Nat.Coprime (3^2 * 7^3 * 11 * 19) (31)),
    cop_mul (by decide : Nat.Coprime (3^2 * 7^3 * 11) (19)),
    cop_mul (by decide : Nat.Coprime (3^2 * 7^3) (11)),
    cop_mul (by decide : Nat.Coprime (3^2) (7^3)), h3, h7,
    prime_sum (by decide : Nat.Prime 11), prime_sum (by decide : Nat.Prime 19),
    prime_sum (by decide : Nat.Prime 31), prime_sum (by decide +kernel : Nat.Prime 859)]

private lemma prefix_coprime {q : ℕ} (hq : q.Prime) (hq0 : 859 < q) : A.Coprime q := by
  unfold A
  repeat' first | apply Nat.Coprime.mul_left | apply Nat.Coprime.pow_left
  all_goals exact (hq.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))).symm

private lemma exclude {n q r s : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hq0 : 859 < q) (hq1 : q < r) (hr1 : r < s)
    (dvd : A * q * r * s ∣ n) (hn : 0 < n) (small : n < 10^21)
    (hd : ∀ d ∈ n.properDivisors, d.Deficient) : False := by
  have ha : 0 < A := by decide
  have low := Nat.le_of_dvd hn dvd
  have less : A * q * r < n := by
    have pos := Nat.mul_pos (Nat.mul_pos ha hq.pos) hr.pos
    exact lt_of_lt_of_le (by simpa using Nat.mul_lt_mul_of_pos_left (by omega : 1 < s) pos) low
  have deficit := below_twice hd (dvd_trans (dvd_mul_right _ s) dvd) less
  have cqr : q.Coprime r :=
    (hr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hq.pos hq1)).symm
  rw [cop_mul ((prefix_coprime hr (by omega)).mul_left cqr),
      cop_mul (prefix_coprime hq hq0), prefix_sum, prime_sum hq, prime_sum hr] at deficit
  have key : 4241 * (q+r) < 2 * (q*r) := by
    rw [show A = 17180578107 by decide] at deficit
    nlinarith only [deficit, Nat.zero_le q, Nat.zero_le r]
  have lower := triple_bound hq1.le hr1.le key
  have hbig : 10^21 ≤ A * (4241 ^ 3) := by decide +kernel
  apply small.not_ge
  apply hbig.trans
  refine le_trans (Nat.mul_le_mul_left A lower) ?_
  simpa only [Nat.mul_assoc] using low

end OddWeirdRw2216

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R3_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1.H3 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R3_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1.H3]
  intro xs ys hm _
  obtain ⟨hs, ht, hl⟩ := hm
  rcases xs with _ | ⟨⟨a0,b0⟩, _ | ⟨⟨a1,b1⟩, _ | ⟨⟨a2,b2⟩, _ | ⟨⟨a3,b3⟩, _ | ⟨⟨a4,b4⟩, _ | ⟨⟨a5,b5⟩, ⟨xx,xs⟩⟩⟩⟩⟩⟩⟩ <;> simp at hs
  obtain ⟨⟨-,rfl,hb0,-⟩,⟨-,rfl,hb1⟩,⟨-,rfl,hb2,-⟩,⟨-,rfl,hb3,-⟩,⟨-,rfl,hb4⟩,⟨-,rfl,hb5⟩⟩ := hs
  rcases ys with _ | ⟨⟨q,e⟩, _ | ⟨⟨r,f⟩, _ | ⟨⟨s,g⟩, ⟨yx,ys⟩⟩⟩⟩ <;> simp at hl
  simp only [List.foldr_cons, List.foldr_nil] at ht
  obtain ⟨lq, -, hq, -, he, lr, -, hr, -, hf, ls, -, hs, -, hg, -⟩ := ht
  have heq : (([(3,b0),(7,b1),(11,b2),(19,b3),(31,b4),(859,b5)] ++
      [(q,e),(r,f),(s,g)] : List (ℕ × ℕ)).map fun (a,b) => a^b).prod =
      3^b0 * 7^b1 * 11^b2 * 19^b3 * 31^b4 * 859^b5 * q^e * r^f * s^g := by
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    ring
  rw [heq]
  intro hsmall _ hd
  have hqp := hq.pos
  have hrp := hr.pos
  have hsp := hs.pos
  refine OddWeirdRw2216.exclude hq hr (by omega) (by omega) (s:=s) (by omega) ?_ (by positivity) hsmall hd
  unfold OddWeirdRw2216.A
  repeat' apply Nat.mul_dvd_mul
  · exact pow_dvd_pow _ hb0
  · exact pow_dvd_pow _ hb1
  all_goals
    apply dvd_pow_self
    omega


