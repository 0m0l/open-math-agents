import OMAReductions.R_oeis_a329107_R1
import Mathlib.Data.Nat.Choose.Lucas

-- Reduction oeis-a329107.R1.H1.R1 of step oeis-a329107.R1.H1
-- Credit: @i-qedaudit

namespace OMA.R_oeis_a329107_R1_H1_R1

open Finset Polynomial OMA.S_oeis_a329107

/-- Adding a central binomial index to itself produces a carry at every place
from d+1 through t whenever p^t divides i+d+1. -/
theorem central_carries (p t i d : ℕ) (hp : p.Prime) (h : p ^ t ∣ i + d + 1) :
    p ^ t ∣ p ^ d * (i + i).choose i := by
  let b := max (Nat.log p (i + i)) t + 1
  have subset : Icc (d + 1) t ⊆
      (Ico 1 b).filter (fun r => p ^ r ≤ i % p ^ r + i % p ^ r) := by
    intro r hr
    obtain ⟨hdr, hrt⟩ := mem_Icc.mp hr
    apply mem_filter.mpr
    refine ⟨mem_Ico.mpr ⟨by omega, by dsimp [b]; omega⟩, ?_⟩
    have hsmall : 2 * (d + 1) ≤ p ^ r := calc
      2 * (d + 1) ≤ 2 * 2 ^ d := by
        have := Nat.lt_two_pow_self (n := d)
        omega
      _ = 2 ^ (d + 1) := by rw [pow_succ]; omega
      _ ≤ p ^ r := (Nat.pow_le_pow_left hp.two_le _).trans (Nat.pow_le_pow_right hp.pos hdr)
    have hmod : (i + (d + 1)) % p ^ r = 0 := by
      apply Nat.mod_eq_zero_of_dvd
      simpa only [Nat.add_assoc] using (pow_dvd_pow p hrt).trans h
    rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : d + 1 < p ^ r)] at hmod
    have hlt := Nat.mod_lt i (pow_pos hp.pos r)
    by_cases hs : i % p ^ r + (d + 1) < p ^ r
    · rw [Nat.mod_eq_of_lt hs] at hmod
      exact (Nat.ne_of_gt (Nat.zero_lt_succ (i % p ^ r + d)) hmod).elim
    · rw [Nat.mod_eq_sub_mod (by omega : p ^ r ≤ i % p ^ r + (d + 1)),
        Nat.mod_eq_of_lt (by omega : i % p ^ r + (d + 1) - p ^ r < p ^ r)] at hmod
      omega
  have hc : p ^ (t - d) ∣ (i + i).choose i := by
    apply (hp.pow_dvd_iff_le_factorization (Nat.choose_pos (by omega)).ne').mpr
    rw [Nat.factorization_choose' hp (show Nat.log p (i + i) < b by dsimp [b]; omega)]
    have hcard := card_le_card subset
    simpa only [Nat.card_Icc, Nat.add_sub_add_right] using hcard
  refine (pow_dvd_pow p (show t ≤ d + (t-d) by omega)).trans ?_
  rw [pow_add]
  exact Nat.mul_dvd_mul_left _ hc

-- uses note #952228
private theorem trinomial_central (k : ℕ) :
    T k 8 1 = ∑ j ∈ range (k + 1),
      (k.choose j : ℤ) * 6 ^ j * ((2 * (k - j)).choose (k - j) : ℤ) := by
  unfold T
  have hpoly : X ^ 2 + C (8 : ℤ) * X + C 1 = C 6 * X + (X + 1) ^ 2 := by
    norm_num only [C_ofNat, C_1]
    ring
  rw [hpoly, add_pow, finsetSum_coeff]
  apply sum_congr rfl
  intro j hj
  have hjk := Nat.le_of_lt_succ (mem_range.mp hj)
  have hterm : (C 6 * X : ℤ[X]) ^ j * ((X + 1) ^ 2) ^ (k - j) * (k.choose j : ℤ[X]) =
      ((X + 1) ^ (2 * (k - j)) * X ^ j) * C ((6 : ℤ) ^ j * (k.choose j : ℤ)) := by
    simp only [mul_pow, ← pow_mul, C_mul, C_pow, C_eq_natCast]
    ring
  rw [hterm, coeff_mul_C, coeff_mul_X_pow', if_pos hjk, coeff_X_add_one_pow]
  ring

private theorem weighted_trinomial_dvd (p t n k : ℕ) (hp : p.Prime) (h6 : p ∣ 6)
    (hn : p ^ t ∣ n) (hk : k < n) :
    (p : ℤ) ^ t ∣ 486 ^ (n - 1 - k) * T k 8 1 := by
  rw [trinomial_central, Finset.mul_sum]
  apply Finset.dvd_sum
  intro j hj
  have hjk := Nat.le_of_lt_succ (mem_range.mp hj)
  let a := n - 1 - k
  let i := k - j
  have heq : i + (a + j) + 1 = n := by dsimp [a, i]; omega
  have hbin := central_carries p t i (a + j) hp (heq.symm ▸ hn)
  have hbases : p ^ (a + j) ∣ (486 : ℕ) ^ a * 6 ^ j := by
    rw [pow_add]
    exact Nat.mul_dvd_mul (pow_dvd_pow_of_dvd (h6.trans (by decide : 6 ∣ 486)) _)
      (pow_dvd_pow_of_dvd h6 _)
  have hnat := hbin.trans (Nat.mul_dvd_mul_right hbases ((i + i).choose i))
  have hint : (p : ℤ) ^ t ∣ (486 ^ a * 6 ^ j) * ((i + i).choose i : ℕ) := by
    exact_mod_cast hnat
  rw [two_mul]
  convert! hint.mul_left (k.choose j : ℤ) using 1
  ring

/-- The entire 2- or 3-primary part of n divides the normalized sum, term by term. -/
theorem small_prime_divides_trinomial_sum (p t n : ℕ) (hp : p.Prime)
    (h6 : p ∣ 6) (hn : p ^ t ∣ n) :
    (p : ℤ) ^ t ∣ ∑ k ∈ range n,
      (840 * (k : ℤ) + 197) * (-1 : ℤ) ^ k * 486 ^ (n - 1 - k) * T k 8 1 * (T k 5 (-5) ^ 2 / 5 ^ k) := by
  apply Finset.dvd_sum
  intro k hk
  have hw := weighted_trinomial_dvd p t n k hp h6 hn (mem_range.mp hk)
  have h := (hw.mul_left ((840 * (k : ℤ) + 197) * (-1 : ℤ) ^ k)).mul_right
    (T k 5 (-5) ^ 2 / 5 ^ k)
  convert! h using 1
  ring

private theorem even_trinomial (m : ℕ) :
    ∃ u : ℤ, T (2*m) 5 (-5) = 5^m*((-1:ℤ)^m * ((2*m).choose m : ℤ) + 5*u) := by
  let c (i : ℕ) := (((X-1 : ℤ[X])^(2*m-i) * ((2*m).choose i : ℤ[X])).coeff (2*m-2*i))
  let f (i : ℕ) : ℤ := if 2*i ≤ 2*m then 5^(2*m-i)*c i else 0
  have expn : T (2*m) 5 (-5) = ∑ i ∈ range (2*m+1), f i := by
    unfold T
    have hp : (X^2+C (5:ℤ)*X+C (-5) : ℤ[X]) = X^2+C 5*(X-1) := by rw [map_neg]; ring
    rw [hp, add_pow, finsetSum_coeff]
    apply sum_congr rfl
    intro i hi
    have term : (X^2)^i*(C (5:ℤ)*(X-1))^(2*m-i)*((2*m).choose i : ℤ[X]) =
        X^(2*i)*(C ((5:ℤ)^(2*m-i))*((X-1)^(2*m-i)*((2*m).choose i : ℤ[X]))) := by
      rw [mul_pow,C_pow]
      ring
    rw [term, coeff_X_pow_mul', coeff_C_mul]
  have hm : m ∈ range (2*m+1) := mem_range.mpr (by omega)
  have shift : ∀ i ∈ (range (2*m+1)).erase m, (5:ℤ)^(m+1) ∣ f i := by
    intro i hi
    have hh := (mem_erase.mp hi).1
    dsimp only [f]
    split_ifs with h
    · exact (pow_dvd_pow 5 (by omega)).mul_right _
    · exact dvd_zero _
  obtain ⟨u,hu⟩ := Finset.dvd_sum shift
  have cm : c m = (-1:ℤ)^m*((2*m).choose m:ℤ) := by
    simp [c, show 2*m-m=m by omega, coeff_zero_eq_eval_zero]
  refine ⟨u, ?_⟩
  rw [expn, ← sum_erase_add _ f hm, hu]
  simp only [f, le_refl, if_true, show 2*m-m=m by omega, cm, pow_succ]
  ring

theorem normalized_even (m : ℕ) :
    ((T (2*m) 5 (-5)^2 / 5^(2*m) : ℤ) : ZMod 5) = ((2*m).choose m : ZMod 5)^2 := by
  obtain ⟨u,hu⟩ := even_trinomial m
  let w := (-1:ℤ)^m*((2*m).choose m:ℤ)+5*u
  have eq : T (2*m) 5 (-5)^2 = 5^(2*m)*w^2 := by
    change T (2*m) 5 (-5) = 5^m*w at hu
    rw [hu, mul_pow, ← pow_mul, Nat.mul_comm 2 m]
  rw [eq, Int.mul_ediv_cancel_left _ (by positivity)]
  dsimp only [w]
  push_cast
  have h5 : (5:ZMod 5)=0 := by decide
  rw [h5]
  simp only [zero_mul, add_zero, mul_pow]
  rw [← pow_mul, Nat.mul_comm m 2, pow_mul, neg_one_sq, one_pow, one_mul]

theorem normalized_odd (m : ℕ) : ((T (2*m+1) 5 (-5)^2 / 5^(2*m+1) : ℤ) : ZMod 5) = 0 := by
  obtain ⟨u,hu⟩ := OMA.R_oeis_a329107_R1.five_pow_dvd_T (2*m+1)
  rw [show 2*m+1-(2*m+1)/2=m+1 by omega] at hu
  have eq : T (2*m+1) 5 (-5)^2 = 5^(2*m+1)*(5*u^2) := by
    rw [hu, mul_pow, ← pow_mul, show (m+1)*2=(2*m+1)+1 by omega, pow_succ]
    ring
  rw [eq, Int.mul_ediv_cancel_left _ (by positivity)]
  push_cast
  rw [show (5:ZMod 5)=0 by decide, zero_mul]

theorem first_trinomial (k : ℕ) : (T k 8 1 : ZMod 5) = (-1:ZMod 5)^k*((2*k).choose k:ZMod 5) := by
  unfold T
  change (Int.castRingHom (ZMod 5)) _ = _
  rw [← coeff_map, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_pow, map_X, map_C, map_C]
  have hquad : (X^2 + C ((Int.castRingHom (ZMod 5)) 8) * X + C ((Int.castRingHom (ZMod 5)) 1) : (ZMod 5)[X]) =
      (X+C (-1:ZMod 5))^2 := by
    have h8 : (Int.castRingHom (ZMod 5)) 8 = -2 := by decide
    rw [h8]
    simp only [map_neg, map_ofNat, map_one]
    ring
  rw [hquad, ← pow_mul, coeff_X_add_C_pow, show 2*k-k=k by omega]

private theorem lucas5 (n k : ℕ) : (n.choose k : ZMod 5) =
    ((n%5).choose (k%5):ZMod 5) * ((n/5).choose (k/5):ZMod 5) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact_mod_cast ((ZMod.intCast_eq_intCast_iff _ _ 5).mpr
    (Choose.choose_modEq_choose_mod_mul_choose_div (p:=5) (n:=n) (k:=k)))

private theorem digit_lucas (a b i j : ℕ) :
    ((5*a+i).choose (5*b+j):ZMod 5) =
      ((i%5).choose (j%5):ZMod 5)*((a+i/5).choose (b+j/5):ZMod 5) := by
  rw [lucas5, show (5*a+i)%5=i%5 by omega, show (5*b+j)%5=j%5 by omega,
    show (5*a+i)/5=a+i/5 by omega, show (5*b+j)/5=b+j/5 by omega]

theorem four_choose_digit (m j : ℕ) (hj : j < 5) :
    let G := fun m : ℕ => ((4*m).choose (2*m):ZMod 5)*((2*m).choose m:ZMod 5)^2
    G (5*m+j) = (if j=0 then 1 else if j=1 then -1 else 0)*G m := by
  dsimp only
  rw [show 4*(5*m+j)=5*(4*m)+4*j by ring, show 2*(5*m+j)=5*(2*m)+2*j by ring,
    digit_lucas (4*m) (2*m) (4*j) (2*j), digit_lucas (2*m) m (2*j) j]
  interval_cases j <;> norm_num [show (4:ℕ).choose 2=6 by decide, show (1:ℕ).choose 3=0 by decide]
  have h : (6:ZMod 5)*2^2 = -1 := by decide
  linear_combination ((4*m).choose (2*m):ZMod 5)*((2*m).choose m:ZMod 5)^2*h

private theorem first_half (F G : ℕ → ZMod 5)
    (heven : ∀ m, F (2*m)=2*G m) (hodd : ∀ m, F (2*m+1)=0)
    (hdigit : ∀ a j, j<5 → G (5*a+j)=(if j=0 then 1 else if j=1 then -1 else 0)*G a) (a : ℕ) :
    (∑ j ∈ range 5, F (10*a+j)) = 0 := by
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [show 10*a+0=2*(5*a+0) by omega,
    show 10*a+1=2*(5*a+0)+1 by omega,
    show 10*a+2=2*(5*a+1) by omega,
    show 10*a+3=2*(5*a+1)+1 by omega,
    show 10*a+4=2*(5*a+2) by omega]
  simp only [hodd, heven, hdigit a 0 (by decide), hdigit a 1 (by decide), hdigit a 2 (by decide)]
  norm_num

private theorem second_half (F G : ℕ → ZMod 5)
    (heven : ∀ m, F (2*m)=2*G m) (hodd : ∀ m, F (2*m+1)=0)
    (hdigit : ∀ a j, j<5 → G (5*a+j)=(if j=0 then 1 else if j=1 then -1 else 0)*G a) (a : ℕ) :
    (∑ j ∈ range 5, F ((10*a+5)+j)) = 0 := by
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [show (10*a+5)+4=2*(5*a+4)+1 by omega,
    show (10*a+5)+3=2*(5*a+4) by omega,
    show (10*a+5)+2=2*(5*a+3)+1 by omega,
    show (10*a+5)+1=2*(5*a+3) by omega,
    show (10*a+5)+0=2*(5*a+2)+1 by omega]
  simp only [hodd, heven, hdigit a 3 (by decide), hdigit a 4 (by decide)]
  norm_num

private theorem five_block (F G : ℕ → ZMod 5)
    (heven : ∀ m, F (2*m)=2*G m) (hodd : ∀ m, F (2*m+1)=0)
    (hdigit : ∀ a j, j<5 → G (5*a+j)=(if j=0 then 1 else if j=1 then -1 else 0)*G a) (t : ℕ) : (∑ j ∈ range 5, F (5*t+j))=0 := by
  have cases : t=2*(t/2) ∨ t=2*(t/2)+1 := by omega
  rcases cases with h | h
  · simpa only [show 5*t=10*(t/2) by omega] using first_half F G heven hodd hdigit (t/2)
  · simpa only [show 5*t=10*(t/2)+5 by omega] using second_half F G heven hodd hdigit (t/2)

/-- At the exceptional prime five the two even contributions in each first half
of a ten-term block cancel by Lucas's theorem. Every other contribution vanishes. -/
theorem five_divides_trinomial_sum (n : ℕ) (hn : 5 ∣ n) :
    (5:ℤ) ∣ ∑ k ∈ range n, (840*(k:ℤ)+197)*(-1:ℤ)^k*486^(n-1-k)*T k 8 1*(T k 5 (-5)^2/5^k) := by
  let F (k : ℕ) : ℤ := (840*(k:ℤ)+197)*(-1:ℤ)^k*486^(n-1-k)*T k 8 1*(T k 5 (-5)^2/5^k)
  let G (m : ℕ) : ZMod 5 := ((4*m).choose (2*m):ZMod 5)*((2*m).choose m:ZMod 5)^2
  have heven : ∀ m, (F (2*m):ZMod 5)=2*G m := by
    intro m
    dsimp only [F, G]
    push_cast
    rw [normalized_even, first_trinomial, show (840:ZMod 5)=0 by decide,
      show (486:ZMod 5)=1 by decide, show (197:ZMod 5)=2 by decide,
      show 2*(2*m)=4*m by omega]
    simp only [pow_mul, neg_one_sq, one_pow, zero_mul, zero_add, mul_one, one_mul]
    ring
  have hodd : ∀ m, (F (2*m+1):ZMod 5)=0 := by
    intro m
    dsimp only [F]
    push_cast
    rw [normalized_odd, mul_zero]
  have h : ∀ t : ℕ, (∑ k ∈ range (5*t), (F k:ZMod 5))=0 := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.mul_succ, sum_range_add, ih,
        five_block (fun k => (F k:ZMod 5)) G heven hodd four_choose_digit, add_zero]
  obtain ⟨t,ht⟩ := hn
  change (5:ℤ) ∣ ∑ k ∈ range n, F k
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
  rw [Int.cast_sum]
  simpa only [← ht] using h t

/-- The first factor of five is proved. Higher powers are the residual case. -/
def H1 : Prop := ∀ n t : ℕ, 0 < n → 2 ≤ t → 5 ^ t ∣ n →
    (5 : ℤ) ^ t ∣ ∑ k ∈ range n,
      (840 * (k : ℤ) + 197) * (-1 : ℤ) ^ k * 486 ^ (n - 1 - k) * T k 8 1 * (T k 5 (-5) ^ 2 / 5 ^ k)

/-- At primes at least seven, both 486 and 5 are units modulo every power of the prime. -/
def H2 : Prop := ∀ n p t : ℕ, 0 < n → p.Prime → 7 ≤ p → p ^ t ∣ n →
    (p : ℤ) ^ t ∣ ∑ k ∈ range n,
      (840 * (k : ℤ) + 197) * (-1 : ℤ) ^ k * 486 ^ (n - 1 - k) * T k 8 1 * (T k 5 (-5) ^ 2 / 5 ^ k)

theorem main : H1 → H2 → OMA.R_oeis_a329107_R1.H1 := by
  intro hfive hlarge n hn
  let S : ℤ := ∑ k ∈ range n,
      (840 * (k : ℤ) + 197) * (-1 : ℤ) ^ k * 486 ^ (n - 1 - k) * T k 8 1 * (T k 5 (-5) ^ 2 / 5 ^ k)
  change (n : ℤ) ∣ S
  rw [Int.natCast_dvd]
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p t hp hpn
  rw [← Int.natCast_dvd, Nat.cast_pow]
  by_cases h6 : p ∣ 6
  · exact small_prime_divides_trinomial_sum p t n hp h6 hpn
  by_cases hp5 : p = 5
  · subst p
    cases t with
    | zero => simp
    | succ j =>
      cases j with
      | zero =>
        change (5:ℤ)^1 ∣ S
        rw [pow_one]
        exact five_divides_trinomial_sum n (by simpa using hpn)
      | succ j => exact hfive n _ hn (by omega) hpn
  apply hlarge n p t hn hp _ hpn
  by_contra! hsmall
  interval_cases p <;> norm_num at *

end OMA.R_oeis_a329107_R1_H1_R1
