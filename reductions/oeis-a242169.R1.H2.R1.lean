import OMAReductions.R_oeis_a242169_R1
import Mathlib

/-!
# Testing the small prime factors of a Franel number

Zhi-Wei Sun proposed the primitive-divisor conjecture. @azmiozgen formalized
it; @julianibarz reduced it to three steps and supplied the telescoping
certificate for Franel's recurrence in PR #131209. The reflection argument
is due to Frazer Jarvis and Helena Verrill. The digit congruence specializes
Lucas's theorem. Additional proofs and this reduction are by @follperson
with OpenAI Codex.

The small-prime test H1 is proved here. The open estimate H2 bounds the
product of the full prime powers from its local tests. The final equivalence
proves that this estimate holds exactly when the parent large-prime claim
holds. The proof also shows every primitive prime at index n > 1 exceeds 2n.
-/
namespace OMA.R_oeis_a242169_R1_H2_R1

namespace FranelLocal
open OMA.S_oeis_a242169

theorem recurrence (j : ℕ) : (j+2)^2 * franel (j+2) =
    (7*j^2+21*j+16)*franel (j+1) + 8*(j+1)^2*franel j := by
  let Pc (n k : ℚ) : ℚ :=
    k ^ 3 * (72 + 272 * n + 402 * n ^ 2 + 290 * n ^ 3 + 102 * n ^ 4 + 14 * n ^ 5) -
    k ^ 4 * (78 + 249 * n + 291 * n ^ 2 + 147 * n ^ 3 + 27 * n ^ 4) +
    k ^ 5 * (30 + 78 * n + 66 * n ^ 2 + 18 * n ^ 3) -
    k ^ 6 * (4 + 8 * n + 4 * n ^ 2)

  let H (n k : ℕ) : ℚ := Pc n k * ((n + 2).choose k : ℚ) ^ 3 / (((n : ℚ) + 1) * ((n : ℚ) + 2)) ^ 3

  have c1 (n k : ℕ) (hk : k ≤ n + 2) :
      ((n + 1).choose k : ℚ) = ((n + 2).choose k : ℚ) * ((n : ℚ) + 2 - k) / ((n : ℚ) + 2) := by
    have h := Nat.choose_mul_succ_eq (n + 1) k
    have h' : ((n + 1).choose k : ℚ) * ((n : ℚ) + 2) = ((n + 2).choose k : ℚ) * ((n : ℚ) + 2 - k) := by
      have : ((n + 1 + 1 - k : ℕ) : ℚ) = (n : ℚ) + 2 - k := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [← this]; exact_mod_cast h
    have : ((n : ℚ) + 2) ≠ 0 := by positivity
    field_simp; linarith

  have c0 (n k : ℕ) (hk : k ≤ n + 2) :
      (n.choose k : ℚ) = ((n + 2).choose k : ℚ) * ((n : ℚ) + 2 - k) * ((n : ℚ) + 1 - k) /
        (((n : ℚ) + 1) * ((n : ℚ) + 2)) := by
    rcases Nat.lt_or_ge (n + 1) k with h | h
    · have hk2 : k = n + 2 := by omega
      subst hk2
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      push_cast; ring
    · have h1 := Nat.choose_mul_succ_eq n k
      have h' : (n.choose k : ℚ) * ((n : ℚ) + 1) = ((n + 1).choose k : ℚ) * ((n : ℚ) + 1 - k) := by
        have : ((n + 1 - k : ℕ) : ℚ) = (n : ℚ) + 1 - k := by
          rw [Nat.cast_sub h]; push_cast; ring
        rw [← this]; exact_mod_cast h1
      rw [c1 n k hk] at h'
      have : ((n : ℚ) + 1) ≠ 0 := by positivity
      have : ((n : ℚ) + 2) ≠ 0 := by positivity
      field_simp at h' ⊢; linear_combination h'

  have cs (n k : ℕ) (hk : k ≤ n + 2) :
      ((n + 2).choose (k + 1) : ℚ) = ((n + 2).choose k : ℚ) * ((n : ℚ) + 2 - k) / ((k : ℚ) + 1) := by
    have h := Nat.choose_succ_right_eq (n + 2) k
    have h' : ((n + 2).choose (k + 1) : ℚ) * ((k : ℚ) + 1) = ((n + 2).choose k : ℚ) * ((n : ℚ) + 2 - k) := by
      have : ((n + 2 - k : ℕ) : ℚ) = (n : ℚ) + 2 - k := by
        rw [Nat.cast_sub hk]; push_cast; ring
      rw [← this]; exact_mod_cast h
    have : ((k : ℚ) + 1) ≠ 0 := by positivity
    field_simp; linarith

  have term (n k : ℕ) (hk : k ≤ n + 2) :
      8 * ((n : ℚ) + 1) ^ 2 * (n.choose k : ℚ) ^ 3 + (7 * (n : ℚ) ^ 2 + 21 * n + 16) * ((n + 1).choose k : ℚ) ^ 3
        - ((n : ℚ) + 2) ^ 2 * ((n + 2).choose k : ℚ) ^ 3 = H n (k + 1) - H n k := by
    unfold H
    rw [cs n k hk, c0 n k hk, c1 n k hk]
    have : ((n : ℚ) + 1) ≠ 0 := by positivity
    have : ((n : ℚ) + 2) ≠ 0 := by positivity
    have : ((k : ℚ) + 1) ≠ 0 := by positivity
    unfold Pc
    push_cast
    field_simp
    ring

  have ext_sum (n e : ℕ) : (franel n : ℚ) = ∑ k ∈ Finset.range (n + 1 + e), ((n.choose k : ℚ)) ^ 3 := by
    induction e with
    | zero => unfold franel; push_cast; rfl
    | succ e ih =>
      rw [← add_assoc, Finset.sum_range_succ, ← ih, Nat.choose_eq_zero_of_lt (by omega)]
      simp

  have frec (n : ℕ) : ((n : ℚ) + 2) ^ 2 * franel (n + 2) =
      (7 * (n : ℚ) ^ 2 + 21 * n + 16) * franel (n + 1) + 8 * ((n : ℚ) + 1) ^ 2 * franel n := by
    have htel := Finset.sum_range_sub (H n) (n + 3)
    have hsum : ∑ k ∈ Finset.range (n + 3), (8 * ((n : ℚ) + 1) ^ 2 * (n.choose k : ℚ) ^ 3
        + (7 * (n : ℚ) ^ 2 + 21 * n + 16) * ((n + 1).choose k : ℚ) ^ 3
        - ((n : ℚ) + 2) ^ 2 * ((n + 2).choose k : ℚ) ^ 3) = H n (n + 3) - H n 0 := by
      rw [← htel]
      exact Finset.sum_congr rfl (fun k hk => term n k (by simp at hk; omega))
    have h0 : H n 0 = 0 := by simp [H, Pc]
    have h3 : H n (n + 3) = 0 := by simp [H]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, h0, h3] at hsum
    rw [ext_sum n 2, ext_sum (n + 1) 1, ext_sum (n + 2) 0]
    rw [show n + 1 + 2 = n + 3 by omega, show n + 1 + 1 + 1 = n + 3 by omega,
      show n + 2 + 1 + 0 = n + 3 by omega]
    linarith

  exact_mod_cast frec j

end FranelLocal

namespace FranelLocal
open Finset OMA.S_oeis_a242169

lemma sum_blocks {R : Type*} [AddCommMonoid R] (f : ℕ → R) (p m : ℕ) :
    ∑ k ∈ range (p*m), f k = ∑ i ∈ range m, ∑ j ∈ range p, f (p*i+j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]

lemma franel_extend (n N : ℕ) (h : n+1 ≤ N) :
    franel n = ∑ k ∈ range N, n.choose k ^ 3 := by
  unfold franel
  apply sum_subset (range_mono h)
  intro k hk hn
  simp only [mem_range, not_lt] at hn
  simp [Nat.choose_eq_zero_of_lt (by omega : n < k)]

theorem franel_lucas {p : ℕ} (hp : p.Prime) (a b : ℕ) (hb : b < p) :
    Nat.ModEq p (franel (p*a+b)) (franel a * franel b) := by
  let : Fact p.Prime := ⟨hp⟩
  apply (ZMod.natCast_eq_natCast_iff _ _ p).mp
  rw [franel_extend (p*a+b) (p*(a+1)) (by nlinarith [hp.pos])]
  push_cast
  rw [sum_blocks]
  have term (i j : ℕ) (hj : j < p) :
      ((p*a+b).choose (p*i+j) : ZMod p) = (b.choose j : ZMod p) * (a.choose i : ZMod p) := by
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (n := p*a+b) (k := p*i+j) (p := p)
    have h' := (ZMod.natCast_eq_natCast_iff _ _ p).mpr h
    simpa [Nat.add_mod, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hj,
      Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hb, Nat.div_eq_of_lt hj, hp.ne_zero] using h'
  calc
    ∑ i ∈ range (a+1), ∑ j ∈ range p,
        (((p*a+b).choose (p*i+j) : ZMod p) ^ 3) =
        ∑ i ∈ range (a+1), ∑ j ∈ range p,
          (a.choose i : ZMod p)^3 * (b.choose j : ZMod p)^3 := by
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro j hj
      rw [term i j (mem_range.mp hj), mul_pow, mul_comm]
    _ = (franel a : ZMod p) * (franel b : ZMod p) := by
      rw [franel_extend b p (by omega)]
      simp only [franel, Nat.cast_sum, Nat.cast_pow]
      rw [sum_mul]
      apply sum_congr rfl
      intro i hi
      rw [mul_sum]

theorem smaller_divisor {p n : ℕ} (hp : p.Prime) (hn : p ≤ n)
    (hd : p ∣ franel n) : ∃ m < n, p ∣ franel m := by
  have h := franel_lucas hp (n/p) (n%p) (Nat.mod_lt _ hp.pos)
  rw [Nat.div_add_mod] at h
  have hd' : p ∣ franel (n/p) * franel (n%p) :=
    (h.dvd_iff (dvd_refl p)).mp hd
  rcases hp.dvd_mul.mp hd' with h | h
  · exact ⟨n/p, Nat.div_lt_self (lt_of_lt_of_le hp.pos hn) hp.one_lt, h⟩
  · exact ⟨n%p, lt_of_lt_of_le (Nat.mod_lt _ hp.pos) hn, h⟩
end FranelLocal

namespace FranelLocal
open OMA.S_oeis_a242169

theorem reflection_from_recurrence
    (rec : ∀ j : ℕ, (j+2)^2 * franel (j+2) =
      (7*j^2 + 21*j + 16) * franel (j+1) + 8*(j+1)^2 * franel j)
    (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : n < p) :
    (franel (p-1) : ZMod p) * franel n =
      (-8 : ZMod p)^n * franel (p-1-n) := by
  let F := fun i : ℕ => (franel i : ZMod p)
  have R (j : ℕ) : ((j : ZMod p)+2)^2 * F (j+2) =
      (7*(j:ZMod p)^2 + 21*j + 16)*F (j+1) + 8*((j:ZMod p)+1)^2*F j := by
    dsimp [F]
    have hz := congrArg (fun t : ℕ => (t : ZMod p)) (rec j)
    push_cast at hz
    exact hz
  have hp0 : (p : ZMod p) = 0 := ZMod.natCast_self p
  have hp := (Fact.out : Nat.Prime p).two_le
  change F (p-1) * F n = (-8 : ZMod p)^n * F (p-1-n)
  induction n using Nat.twoStepInduction with
  | zero => simp [F, franel]
  | one =>
    have h := R (p-2)
    have hc : ((p-2 : ℕ) : ZMod p) = -2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ p),hp0]; norm_num
    rw [hc, show p-2+2=p by omega, show p-2+1=p-1 by omega] at h
    have F1 : F 1 = 2 := by norm_num [F, franel, Finset.sum_range_succ]
    rw [F1, pow_one, show p-1-1 = p-2 by omega]
    linear_combination -h
  | more j h₀ h₁ =>
    have eq₀ := h₀ (by omega)
    have eq₁ := h₁ (by omega)
    let x : ZMod p := j
    let a : ZMod p := 7*x^2 + 21*x + 16
    have direct : (x+2)^2*F (j+2) = a*F (j+1) + 8*(x+1)^2*F j := R j
    have hc : ((p - (j+3) : ℕ) : ZMod p) = -(x+3) := by
      rw [Nat.cast_sub (by omega : j+3 ≤ p),Nat.cast_add,hp0]
      simp [x]
    have reverse := R (p - (j+3))
    rw [hc, show p-(j+3)+2=p-1-j by omega,
      show p-(j+3)+1=p-1-(j+1) by omega,
      show p-(j+3)=p-1-(j+2) by omega] at reverse
    have back : (x+1)^2 * F (p-1-j) = a*F (p-1-(j+1)) +
        8*(x+2)^2*F (p-1-(j+2)) := by
      dsimp [a]
      linear_combination reverse
    have hx : (x+2) ≠ 0 := by
      have hnat : ((j+2 : ℕ) : ZMod p) ≠ 0 := by
        intro hz
        have := Nat.le_of_dvd (by omega : 0 < j+2) ((ZMod.natCast_eq_zero_iff _ p).mp hz)
        omega
      simpa [x] using hnat
    apply mul_left_cancel₀ (pow_ne_zero 2 hx)
    rw [pow_succ] at eq₁
    rw [pow_succ, pow_succ]
    linear_combination F (p-1) * direct + a * eq₁ +
      8*(x+1)^2 * eq₀ + 8*(-8 : ZMod p)^j * back

end FranelLocal

namespace FranelLocal
open OMA.S_oeis_a242169

theorem prime_support {n p : ℕ} (hn : 1 < n) (hp : p.Prime)
    (hd : p ∣ franel n) (hpn : p ≤ 2*n) :
    (p ≤ n ∧ (p ∣ franel (n%p) ∨ p ∣ franel (n/p))) ∨
      (n < p ∧ p ∣ franel (p-1-n)) := by
  rcases le_or_gt p n with h | h
  · left
    refine ⟨h, ?_⟩
    have hl := franel_lucas hp (n/p) (n%p) (Nat.mod_lt _ hp.pos)
    rw [Nat.div_add_mod] at hl
    have hm := (hl.dvd_iff (dvd_refl p)).mp hd
    exact (hp.dvd_mul.mp hm).symm
  · right
    refine ⟨h, ?_⟩
    let : Fact p.Prime := ⟨hp⟩
    have he := reflection_from_recurrence recurrence p n h
    have hz : (franel n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    have h8 : (8 : ZMod p) ≠ 0 := by
      intro hzero
      have hd8 : p ∣ 8 := (ZMod.natCast_eq_zero_iff 8 p).mp hzero
      have hd2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2^3 by norm_num; exact hd8)
      have := Nat.le_of_dvd (by decide : 0 < 2) hd2
      omega
    rw [hz, mul_zero] at he
    have hf := (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero n (neg_ne_zero.mpr h8))
    exact (ZMod.natCast_eq_zero_iff _ _).mp hf

theorem primitive_prime_gt_twice {n p : ℕ} (hn : 1 < n) (hp : p.Prime)
    (hd : p ∣ franel n) (hprimitive : ∀ k < n, ¬ p ∣ franel k) : 2*n < p := by
  by_contra h
  rcases prime_support hn hp hd (by omega) with ⟨hpn, _⟩ | ⟨hpn, hreflection⟩
  · obtain ⟨m, hm, hdiv⟩ := smaller_divisor hp hpn hd
    exact hprimitive m hm hdiv
  · exact hprimitive (p-1-n) (by omega) hreflection

end FranelLocal

namespace FranelSize
open Finset OMA.S_oeis_a242169

/-- Finite power mean, applied to a binomial row. -/
theorem lower_bound (n : ℕ) : 8^n ≤ (n+1)^2 * franel n := by
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg
    (s := Finset.range (n+1)) (f := fun k => (n.choose k : ℝ))
    (p := 3) (by norm_num) (fun _ _ => by positivity)
  norm_num only [show (3:ℝ)-1=2 by norm_num, Real.rpow_ofNat, Finset.card_range] at h
  have hs : (∑ k ∈ range (n+1), (n.choose k : ℝ)) = (2:ℝ)^n := by
    exact_mod_cast Nat.sum_range_choose n
  rw [hs, ← pow_mul] at h
  have he : (2:ℝ)^(n*3) = (8:ℝ)^n := by rw [Nat.mul_comm, pow_mul]; norm_num
  rw [he] at h
  unfold franel
  exact_mod_cast h

/-- A squared Wallis bound, with an entirely algebraic two-step induction. -/
theorem central_even (m : ℕ) : (2*m+1) * m.centralBinom^2 ≤ 16^m := by
  induction m with
  | zero => norm_num [Nat.centralBinom]
  | succ m ih =>
    have hr := Nat.succ_mul_centralBinom_succ m
    have hp :
        (m+1)^2 * ((2*(m+1)+1)*(m+1).centralBinom^2) ≤ (m+1)^2*16^(m+1) := by
      calc
        _ = (2*m+3)*((m+1)*(m+1).centralBinom)^2 := by ring
        _ = (2*m+3)*(2*(2*m+1)*m.centralBinom)^2 := by rw [hr]
        _ = (4*(2*m+3)*(2*m+1))*((2*m+1)*m.centralBinom^2) := by ring
        _ ≤ (4*(2*m+3)*(2*m+1))*16^m := Nat.mul_le_mul_left _ ih
        _ ≤ ((m+1)^2*16)*16^m :=
          Nat.mul_le_mul_right _ (by nlinarith : 4*(2*m+3)*(2*m+1) ≤ (m+1)^2*16)
        _ = _ := by rw [pow_succ]; ring
    exact Nat.le_of_mul_le_mul_left hp (by positivity)

/-- Every binomial row has squared maximum at most `4^n/(n+1)`. -/
theorem central_bound (n : ℕ) : (n+1) * (n.choose (n/2))^2 ≤ 4^n := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · simpa [Nat.centralBinom, pow_mul] using central_even m
  · have hr : (m+1)*((2*m+1).choose m) = (2*m+1)*m.centralBinom := by
      have hh := Nat.choose_mul_succ_eq (2*m) m
      rw [show 2*m+1-m=m+1 by omega] at hh
      simpa only [Nat.centralBinom, mul_comm] using hh.symm
    have hp :
        (m+1)^2*((2*m+2)*((2*m+1).choose m)^2) ≤ (m+1)^2*4^(2*m+1) := by
      calc
        _ = (2*m+2)*((m+1)*((2*m+1).choose m))^2 := by ring
        _ = (2*m+2)*((2*m+1)*m.centralBinom)^2 := by rw [hr]
        _ = ((2*m+2)*(2*m+1))*((2*m+1)*m.centralBinom^2) := by ring
        _ ≤ ((2*m+2)*(2*m+1))*16^m := Nat.mul_le_mul_left _ (central_even m)
        _ ≤ ((m+1)^2*4)*16^m :=
          Nat.mul_le_mul_right _ (by nlinarith : (2*m+2)*(2*m+1) ≤ (m+1)^2*4)
        _ = _ := by
          have he : (4:ℕ)^(2*m+1) = 16^m*4 := by rw [pow_add, pow_mul]; norm_num
          rw [he]; ring
    have hh := Nat.le_of_mul_le_mul_left hp (by positivity)
    simpa [show (2*m+1)/2=m by omega] using hh

/-- Cubes are bounded by the binomial coefficient times the squared row maximum. -/
theorem upper_bound (n : ℕ) : (n+1)*franel n ≤ 8^n := by
  have hf : franel n ≤ (n.choose (n/2))^2 * 2^n := by
    calc
      franel n ≤ ∑ k ∈ range (n+1), (n.choose (n/2))^2 * n.choose k := by
        apply Finset.sum_le_sum
        intro k hk
        have hh := Nat.choose_le_middle k n
        calc
          (n.choose k)^3 = (n.choose k)^2 * n.choose k := by ring
          _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hh 2)
      _ = _ := by rw [← Finset.mul_sum, Nat.sum_range_choose]
  calc
    (n+1)*franel n ≤ (n+1)*((n.choose (n/2))^2*2^n) := Nat.mul_le_mul_left _ hf
    _ = 2^n*((n+1)*(n.choose (n/2))^2) := by ring
    _ ≤ 2^n*4^n := Nat.mul_le_mul_left _ (central_bound n)
    _ = 8^n := by rw [← mul_pow]; norm_num

end FranelSize

open OMA.S_oeis_a242169 Finset

/-- Every small prime divisor is detected at one of two base-p indices
or at a reflected index in the first prime interval. -/
def H1 : Prop := ∀ n : ℕ, 1 < n → ∀ p : ℕ, p.Prime → p ≤ 2*n → p ∣ franel n →
  (p ≤ n ∧ (p ∣ franel (n % p) ∨ p ∣ franel (n / p))) ∨
  (n < p ∧ p ∣ franel (p-1-n))

/-- The entire contribution from the small primes detected by those tests,
including their full multiplicities, is below a binomial threshold. -/
def H2 : Prop := ∀ n : ℕ, 1 < n →
  let primes := (Icc 2 (2*n)).filter fun p => p.Prime ∧
    ((p ≤ n ∧ (p ∣ franel (n % p) ∨ p ∣ franel (n / p))) ∨
     (n < p ∧ p ∣ franel (p-1-n)))
  (n+1)^2 * (∏ p ∈ primes, p ^ (franel n).factorization p) < 8^n

private theorem product_on_support (m : ℕ) (s : Finset ℕ) :
    (∏ p ∈ s, p ^ m.factorization p) =
    ∏ p ∈ m.primeFactors.filter (· ∈ s), p ^ m.factorization p := by
  symm
  apply Finset.prod_subset
  · intro p hp
    exact (mem_filter.mp hp).2
  · intro p hps hp
    have hnot : p ∉ m.primeFactors := fun h => hp (mem_filter.mpr ⟨h,hps⟩)
    have hz : m.factorization p = 0 := Finsupp.notMem_support_iff.mp (by simpa using hnot)
    rw [hz, pow_zero]

private theorem franel_pos (n : ℕ) : 0 < franel n := by
  have h := FranelSize.lower_bound n
  by_contra! hz
  rw [Nat.eq_zero_of_le_zero hz, mul_zero] at h
  exact (Nat.not_le_of_gt (by positivity : 0 < 8^n)) h

theorem main : H1 → H2 → OMA.R_oeis_a242169_R1.H2 := by
  intro localTest bound n hn
  by_contra! noLarge
  let s := (Icc 2 (2*n)).filter fun p => p.Prime ∧
    ((p ≤ n ∧ (p ∣ franel (n % p) ∨ p ∣ franel (n / p))) ∨
     (n < p ∧ p ∣ franel (p-1-n)))
  have all : ∀ p ∈ (franel n).primeFactors, p ∈ s := by
    intro p hp
    have prime := Nat.prime_of_mem_primeFactors hp
    have divides := Nat.dvd_of_mem_primeFactors hp
    have small : p ≤ 2*n := by
      by_contra! large
      exact noLarge p prime large divides
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨prime.two_le,small⟩,prime,localTest n hn p prime small divides⟩
  have hsum : (∏ p ∈ s, p ^ (franel n).factorization p) = franel n := by
    rw [product_on_support, filter_eq_self.mpr all]
    exact (Nat.prod_primeFactors_pow_factorization (franel_pos n).ne').symm
  have h := bound n hn
  change (n+1)^2 * (∏ p ∈ s, p ^ (franel n).factorization p) < 8^n at h
  rw [hsum] at h
  exact (FranelSize.lower_bound n).not_gt h

/-- Conversely, a large prime factor forces precisely the proposed bound.
The binomial threshold loses no cases. -/
theorem large_prime_forces_bound : OMA.R_oeis_a242169_R1.H2 → H2 := by
  intro large n hn
  obtain ⟨q,hq,hlarge,hdiv⟩ := large n hn
  let s := (Icc 2 (2*n)).filter fun p => p.Prime ∧
    ((p ≤ n ∧ (p ∣ franel (n % p) ∨ p ∣ franel (n / p))) ∨
     (n < p ∧ p ∣ franel (p-1-n)))
  let m := franel n
  let t := m.primeFactors.filter (· ∈ s)
  let prod := ∏ p ∈ t, p ^ m.factorization p
  have hqmem : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hq,hdiv,(franel_pos n).ne'⟩
  have hqnot : q ∉ t := by
    intro h
    have hs : q ∈ s := (mem_filter.mp h).2
    exact (not_le_of_gt hlarge) (mem_Icc.mp (mem_filter.mp hs).1).2
  have sub : insert q t ⊆ m.primeFactors := by
    exact insert_subset hqmem (filter_subset _ _)
  have hd : (∏ p ∈ insert q t, p ^ m.factorization p) ∣ m := by
    have hprod := Finset.prod_dvd_prod_of_subset (insert q t) m.primeFactors
      (fun p => p ^ m.factorization p) sub
    rwa [← Nat.prod_primeFactors_pow_factorization (show m≠0 from (franel_pos n).ne')] at hprod
  rw [prod_insert hqnot] at hd
  have hqpos : 0 < m.factorization q := hq.factorization_pos_of_dvd (franel_pos n).ne' hdiv
  have hpow : q ≤ q ^ m.factorization q := by
    simpa using Nat.pow_le_pow_right hq.pos (show 1 ≤ m.factorization q from hqpos)
  have hqp : q * prod ≤ m :=
    (Nat.mul_le_mul_right prod hpow).trans (Nat.le_of_dvd (franel_pos n) hd)
  have prodpos : 0 < prod := Finset.prod_pos fun p hp =>
    pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos _
  have strict : (n+1) * prod < q * prod :=
    Nat.mul_lt_mul_of_pos_right (by omega) prodpos
  change (n+1)^2 * (∏ p ∈ s, p ^ m.factorization p) < 8^n
  rw [product_on_support]
  change (n+1)^2 * prod < 8^n
  calc
    _ = (n+1) * ((n+1) * prod) := by ring
    _ < (n+1) * m := Nat.mul_lt_mul_of_pos_left (strict.trans_le hqp) (by omega)
    _ ≤ 8^n := FranelSize.upper_bound n

theorem local_support : H1 := by
  intro n hn p hp hpn hd
  exact FranelLocal.prime_support hn hp hd hpn

theorem size_criterion : OMA.R_oeis_a242169_R1.H2 ↔ H2 :=
  ⟨large_prime_forces_bound, main local_support⟩

end OMA.R_oeis_a242169_R1_H2_R1

/-! The digit count and its natural-density consequence specialize Lucas’s theorem.
The middle-index divisibility is the forward implication of Corollary 2.5 of
Frazer Jarvis and Helena Verrill. The Lean derivations are by @follperson
and OpenAI Codex. -/


/-! Digit counts derived from the proved Franel Lucas congruence.
Sun proposed the original conjecture; @azmiozgen formalized it, @julianibarz
supplied the parent reduction, and Jarvis–Verrill supplied the reflection
argument. This counting extension uses the existing Lucas proof with credit.
-/
namespace FranelDigitCount
open Finset
open OMA.S_oeis_a242169
open OMA.R_oeis_a242169_R1_H2_R1

/-- Transferable digit-product counting lemma, requiring no primality. -/
theorem count_digits (P : ℕ → Prop) [DecidablePred P] (p : ℕ)
    (hzero : P 0)
    (hdigit : ∀ a r, r < p → (P (p*a+r) ↔ P a ∧ P r)) (k : ℕ) :
    ((range (p^k)).filter P).card = ((range p).filter P).card ^ k := by
  have step (m : ℕ) : ((range (p*m)).filter P).card =
      ((range m).filter P).card * ((range p).filter P).card := by
    have hi (a r : ℕ) (hr : r < p) :
        (if P (p*a+r) then (1:ℕ) else 0) =
          (if P a then 1 else 0) * (if P r then 1 else 0) := by
      simp only [hdigit a r hr]
      by_cases ha : P a <;> by_cases hb : P r <;> simp [ha,hb]
    calc
      _ = ∑ n ∈ range (p*m), if P n then (1:ℕ) else 0 := by simp
      _ = ∑ a ∈ range m, ∑ r ∈ range p,
          (if P a then 1 else 0) * (if P r then 1 else 0) := by
        rw [FranelLocal.sum_blocks]
        apply sum_congr rfl
        intro a ha
        apply sum_congr rfl
        intro r hr
        exact hi a r (mem_range.mp hr)
      _ = _ := by simp_rw [← mul_sum]; rw [← sum_mul]; simp
  induction k with
  | zero => simp [Finset.filter_singleton, hzero]
  | succ k ih => rw [pow_succ, Nat.mul_comm (p^k) p, step, ih, pow_succ]

/-- Exact count of nonzero Franel residues below a prime power. -/
theorem franel_count {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ((range (p^k)).filter (fun n => ¬p ∣ franel n)).card =
      ((range p).filter (fun r => ¬p ∣ franel r)).card ^ k := by
  apply count_digits
  · simpa [franel] using hp.not_dvd_one
  · intro a r hr
    have hl := FranelLocal.franel_lucas hp a r hr
    have hd : p ∣ franel (p*a+r) ↔ p ∣ franel a * franel r :=
      hl.dvd_iff (dvd_refl p)
    rw [hd, hp.dvd_mul, not_or]

end FranelDigitCount

namespace FranelDigitCount
open Finset OMA.S_oeis_a242169

theorem five_digit (r : Fin 5) : 5 ∣ franel r.val ↔ r.val = 2 := by
  fin_cases r <;> decide +kernel

theorem seven_digit (r : Fin 7) : 7 ∣ franel r.val ↔ r.val = 3 := by
  fin_cases r <;> decide +kernel

theorem five_count (k : ℕ) :
    ((range (5^k)).filter (fun n => ¬5 ∣ franel n)).card = 4^k := by
  have h : ((range 5).filter (fun n => ¬5 ∣ franel n)).card = 4 := by decide +kernel
  simpa only [h] using franel_count (p:=5) (by decide) k

theorem seven_count (k : ℕ) :
    ((range (7^k)).filter (fun n => ¬7 ∣ franel n)).card = 6^k := by
  have h : ((range 7).filter (fun n => ¬7 ∣ franel n)).card = 6 := by decide +kernel
  simpa only [h] using franel_count (p:=7) (by decide) k
end FranelDigitCount


/-! Endpoint Franel congruence from Pascal's identity and prime-row divisibility.
This extends the existing Sun/@azmiozgen/@julianibarz reduction and its proved
Lucas/reflection lemmas; the endpoint argument is independent of reflection.
-/
namespace FranelEdge
open Finset OMA.S_oeis_a242169

lemma choose_pred (p : ℕ) (hp : p.Prime) (k : ℕ) (hk : k < p) :
    ((p-1).choose k : ZMod p) = (-1)^k := by
  have aux : ∀ k, k < p → ((p-1).choose k : ZMod p) = (-1)^k := by
    intro k
    induction k with
    | zero => intro hk; simp
    | succ k ih =>
      intro hk
      have hi := ih (by omega)
      have hd := hp.dvd_choose_self (by omega : k+1 ≠ 0) hk
      have hz : (p.choose (k+1) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
      have he := congrArg (fun n : ℕ => (n : ZMod p)) (Nat.choose_succ_succ (p-1) k)
      simp only [Nat.succ_eq_add_one, Nat.sub_add_cancel hp.one_le] at he
      push_cast at he
      rw [hz, hi] at he
      rw [pow_succ]
      linear_combination -he
  exact aux k hk

/-- The last base-p digit always has Franel residue one at an odd prime. -/
theorem endpoint_cast {p : ℕ} (hp : p.Prime) (ho : Odd p) :
    (franel (p-1) : ZMod p) = 1 := by
  have hc (k : ℕ) (hk : k < p) : (((p-1).choose k : ZMod p)^3) = (-1)^k := by
    rw [choose_pred p hp k hk]
    have hs : ((-1:ZMod p)^k)^2 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
    calc (((-1:ZMod p)^k)^3) = (((-1:ZMod p)^k)^2)*((-1)^k) := by ring
         _ = (-1)^k := by rw [hs,one_mul]
  unfold franel
  rw [Nat.sub_add_cancel hp.one_le]
  push_cast
  calc
    (∑ k ∈ range p, ((p-1).choose k : ZMod p)^3) = ∑ k ∈ range p, (-1:ZMod p)^k := by
      apply sum_congr rfl
      intro k hk
      exact hc k (mem_range.mp hk)
    _ = 1 := by
      rw [← Fin.sum_univ_eq_sum_range, Fin.sum_neg_one_pow]
      simp [(Nat.not_even_iff_odd.mpr ho)]

theorem endpoint {p : ℕ} (hp : p.Prime) (ho : Odd p) :
    Nat.ModEq p (franel (p-1)) 1 := by
  exact (ZMod.natCast_eq_natCast_iff _ _ p).mp (by simpa using endpoint_cast hp ho)

end FranelEdge


open Filter Finset
open scoped Topology
namespace FranelFrequency

/-- If a monotone count grows by a factor b<p along powers of p, it has density zero. -/
theorem geometric_count_density (C : ℕ → ℕ) (hmono : Monotone C) (p b : ℕ)
    (hp : 1<p) (hb : b<p) (hcount : ∀ k : ℕ, C (p^k)=b^k) :
    Tendsto (fun N : ℕ => (C N : ℝ)/N) atTop (𝓝 0) := by
  have hlog : Tendsto (Nat.log p) atTop atTop := by
    refine tendsto_atTop.mpr fun k => ?_
    filter_upwards [eventually_ge_atTop (p^k)] with N hN
    exact Nat.le_log_of_pow_le hp hN
  have hr : 0≤(b:ℝ)/p := by positivity
  have hpR : 0<(p:ℝ) := by exact_mod_cast (by omega : 0<p)
  have hr1 : (b:ℝ)/p<1 := (div_lt_one hpR).mpr (by exact_mod_cast hb)
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr1).comp hlog
  have hu : Tendsto (fun N : ℕ => (b:ℝ)*((b:ℝ)/p)^(Nat.log p N)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=(b:ℝ))).mul hlim
  apply squeeze_zero' _ _ hu
  · exact Eventually.of_forall fun n => by positivity
  · filter_upwards [eventually_ge_atTop 1] with N hN
    let k := Nat.log p N
    have hlo : p^k ≤ N := Nat.pow_log_le_self p (by omega)
    have hhi : N<p^(k+1) := (Nat.log_lt_iff_lt_pow hp (by omega)).mp (Nat.lt_succ_self k)
    have hnum : C N≤b^(k+1) := (hmono hhi.le).trans_eq (hcount (k+1))
    calc
      (C N : ℝ)/N ≤ (b:ℝ)^(k+1)/(p:ℝ)^k :=
        div_le_div₀ (by positivity) (by exact_mod_cast hnum) (by positivity) (by exact_mod_cast hlo)
      _ = (b:ℝ)*((b:ℝ)/p)^k := by rw [div_pow,pow_succ]; ring

open OMA.S_oeis_a242169
open OMA.R_oeis_a242169_R1_H2_R1.FranelLocal

theorem divisor_occurs_iff_digit (p : ℕ) (hp : p.Prime) :
    (∃ n, p ∣ franel n) ↔ ∃ r<p, p ∣ franel r := by
  constructor
  · rintro ⟨n,hn⟩
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases h : n<p
      · exact ⟨n,h,hn⟩
      · rcases smaller_divisor hp (by omega : p≤n) hn with ⟨m,hm,hdiv⟩
        exact ih m hm hdiv
  · rintro ⟨r,_,hr⟩
    exact ⟨r,hr⟩
end FranelFrequency


open Filter Finset
open scoped Topology
namespace FranelFrequency
open OMA.S_oeis_a242169 OMA.R_oeis_a242169_R1_H2_R1.FranelLocal

/-- Divisibility at an arbitrary index is decided by its base-p digits. -/
theorem prime_dvd_iff_bad_digit (p n : ℕ) (hp : p.Prime) :
    p ∣ franel n ↔ ∃ r ∈ Nat.digits p n, p ∣ franel r := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h0 : n=0
    · subst n
      simp [franel,hp.not_dvd_one]
    have hn : 0<n := Nat.pos_of_ne_zero h0
    rw [Nat.digits_of_two_le_of_pos hp.two_le hn]
    have hl := franel_lucas hp (n/p) (n%p) (Nat.mod_lt _ hp.pos)
    rw [Nat.div_add_mod] at hl
    rw [hl.dvd_iff (dvd_refl p),hp.dvd_mul,ih (n/p) (Nat.div_lt_self hn hp.one_lt)]
    simp only [List.mem_cons]
    constructor
    · rintro (⟨r,hr,hd⟩ | hd)
      · exact ⟨r,Or.inr hr,hd⟩
      · exact ⟨_,Or.inl rfl,hd⟩
    · rintro ⟨r,hr,hd⟩
      rcases hr with rfl | hr
      · exact Or.inr hd
      · exact Or.inl ⟨r,hr,hd⟩

/-- For a prime that divides even one Franel number, almost every Franel number
is divisible by that prime. -/
theorem density_one_of_occurs (p : ℕ) (hp : p.Prime) (h : ∃ n, p ∣ franel n) :
    Tendsto (fun N : ℕ => (((range N).filter (fun n => p ∣ franel n)).card : ℝ)/N)
      atTop (𝓝 1) := by
  let B (N : ℕ) := ((range N).filter (fun n => ¬p ∣ franel n)).card
  obtain ⟨r,hr,hdiv⟩ := (divisor_occurs_iff_digit p hp).mp h
  have hb : B p < p := by
    have hsub : (range p).filter (fun n => ¬p ∣ franel n) ⊂ range p := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨filter_subset _ _,?_⟩
      intro he
      have hm : r ∈ (range p).filter (fun n => ¬p ∣ franel n) := he.symm ▸ mem_range.mpr hr
      exact (mem_filter.mp hm).2 hdiv
    simpa [B] using Finset.card_lt_card hsub
  have mono : Monotone B := fun a b hab => card_le_card (filter_subset_filter _ (range_mono hab))
  have hz := geometric_count_density B mono p (B p) hp.one_lt hb (FranelDigitCount.franel_count hp)
  have hlim : Tendsto (fun N : ℕ => 1-(B N:ℝ)/N) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub hz
  apply Tendsto.congr' _ hlim
  filter_upwards [eventually_ge_atTop 1] with N hN
  have partition := (range N).card_filter_add_card_filter_not (fun n => p ∣ franel n)
  rw [card_range] at partition
  have hr : (((range N).filter (fun n => p ∣ franel n)).card : ℝ) + (B N : ℝ)=N := by
    exact_mod_cast partition
  field_simp
  linarith

end FranelFrequency

namespace FranelFrequency

/-- The Euler factor in the reflected recurrence at the middle digit. -/
theorem neg_eight_half (p : ℕ) (hp : p.Prime) (hc : p%8=5 ∨ p%8=7) :
    (-8 : ZMod p)^((p-1)/2) = -1 := by
  let : Fact p.Prime := ⟨hp⟩
  have h2 : p≠2 := by omega
  have hsym : legendreSym p (-2) = -1 := by
    rw [legendreSym.at_neg_two h2,ZMod.χ₈'_nat_eq_if_mod_eight]
    split_ifs <;> omega
  have euler := legendreSym.eq_pow p (-2)
  rw [hsym] at euler
  have hneg : (-2:ZMod p)^(p/2) = -1 := by simpa using euler.symm
  have hhalf : (p-1)/2=p/2 := by omega
  rw [hhalf,show (-8:ZMod p)=(-2)^3 by norm_num,←pow_mul,Nat.mul_comm 3,pow_mul,hneg]
  norm_num
end FranelFrequency


open Filter Finset
open scoped Topology
namespace FranelFrequency
open OMA.S_oeis_a242169 OMA.R_oeis_a242169_R1_H2_R1.FranelLocal

/-- The middle digit is a zero Franel residue at every prime congruent to 5 or 7 modulo 8. -/
theorem central_divisor (p : ℕ) (hp : p.Prime) (hc : p%8=5 ∨ p%8=7) :
    p ∣ franel ((p-1)/2) := by
  let : Fact p.Prime := ⟨hp⟩
  have ho : Odd p := hp.odd_of_ne_two (by omega)
  have hs := reflection_from_recurrence recurrence p ((p-1)/2) (by omega)
  have hm : p-1-(p-1)/2=(p-1)/2 := by omega
  rw [FranelEdge.endpoint_cast hp ho,one_mul,hm,neg_eight_half p hp hc,neg_one_mul] at hs
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  have h2 : (2:ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    have := Nat.le_of_dvd (by decide : 0<2) hd
    omega
  apply (mul_eq_zero.mp _).resolve_left h2
  linear_combination hs

theorem density_one_five_or_seven (p : ℕ) (hp : p.Prime) (hc : p%8=5 ∨ p%8=7) :
    Tendsto (fun N : ℕ => (((range N).filter (fun n => p ∣ franel n)).card : ℝ)/N)
      atTop (𝓝 1) :=
  density_one_of_occurs p hp ⟨_,central_divisor p hp hc⟩
end FranelFrequency
