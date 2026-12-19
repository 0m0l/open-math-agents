import OMAReductions.R_oeis_a329073_R1

-- Reduction oeis-a329073.R1.H2.R1 of step oeis-a329073.R1.H2
-- Credit: @MK-Henry
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.
--
-- The step asks: every odd m dividing n divides B(n) = sum_{k<n} (40k+27)(-6)^(n-1-k) U_k,
-- U_k = T_k(4,1) T_k(1,-1)^2. This file proves the 3-adic part and the assembly over prime powers.
-- At p = 3 the divisibility holds term by term: completing the square,
--   4^k T_k(4,1) = sum_j C(k,j) (-12)^j 2^k 4^(2(k-j)-k) C(2(k-j),k),
-- and for 3^r | n, k < n, Kummer's theorem gives 3^(r-(n-1-k)-j) | C(2(k-j),k), while
-- (-6)^(n-1-k) and (-12)^j supply the remaining factors (the argument of A328786 for its base primes).
-- What is left: the prime 5 (H1; 5 does not divide 6; the first Cartier functional
-- CT(F^3 H) vanishes mod 5 on the line spanned by F = Lambda - 6, which is invariant under the
-- Cartier step, so the A329105 pole-two certificate should apply) and the primes p >= 7 (H2).
-- Here Lambda = (x-4+1/x)(y-1-1/y)(z-1-1/z) and 6 = 300/50 is the image of the point of a(n)
-- under the involution mu -> 300/mu of the family Lambda = mu.

namespace OMA.R_oeis_a329073_R1_H2_R1

open OMA.S_oeis_a329073 Polynomial


/-! ## Primes dividing the base: termwise divisibility (Kummer carries, as in A328786) -/

private lemma residue_close {m n e k : ℕ} (hm : m∣n) (hn : 0<n) (he : 0<e)
    (hem : e ≤ m) (hk : k+e=n) : k%m=m-e := by
  obtain ⟨q,hq⟩ := hm
  cases q with
  | zero => simp at hq; omega
  | succ q =>
    rw [Nat.mul_succ] at hq
    have H : k = (m-e)+m*q := by omega
    rw [H,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]

private lemma twice_le_pow {p i : ℕ} (hp : 2 ≤ p) : 2*i ≤ p^i := by
  calc
    2*i ≤ 2^i := by
      cases i with
      | zero => simp
      | succ j => have := Nat.lt_pow_self (n:=j) (by decide : 1<2); rw [pow_succ]; omega
    _ ≤ p^i := Nat.pow_le_pow_left hp _

private lemma carries {p r n k j : ℕ} [hp : Fact p.Prime] (hn : p^r∣n) (hk : k<n)
    (hj : 2*j ≤ k) : p^(r-((n-1-k)+j)) ∣ (2*(k-j)).choose k := by
  let l := n-1-k
  let b := Nat.log p (2*(k-j))+r+2
  have hsplit : k+(k-2*j)=2*(k-j) := by omega
  rw [← hsplit,Nat.add_comm k, Nat.pow_dvd_iff_le_padicValNat hp.out.ne_one (Nat.choose_ne_zero (Nat.le_add_left _ _)),
    padicValNat_choose' (b:=b) (by rw [Nat.add_comm,hsplit]; dsimp [b]; omega)]
  have sub : Finset.Ico (l+j+1) (r+1) ⊆
      (Finset.Ico 1 b).filter (fun i => p^i ≤ k%p^i+(k-2*j)%p^i) := by
    intro i hi
    obtain ⟨ha,hb⟩ := Finset.mem_Ico.mp hi
    have hi' : i ≤ r := by omega
    have hnd := (pow_dvd_pow p hi').trans hn
    have hs : 2*(l+j+1) ≤ p^i := (Nat.mul_le_mul_left 2 ha).trans (twice_le_pow hp.out.two_le)
    have he : k+l+1=n := by dsimp [l]; omega
    have he' : k-2*j+(l+1+2*j)=n := by omega
    have h1 := residue_close hnd (by omega : 0<n) (by omega : 0<l+1) (by omega : l+1 ≤ p^i) (by omega : k+(l+1)=n)
    have h2 := residue_close hnd (by omega : 0<n) (by omega : 0<l+1+2*j) (by omega : l+1+2*j ≤ p^i) he'
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Ico.mpr ⟨by omega,by dsimp [b]; omega⟩,?_⟩
    rw [h1,h2]
    omega
  have ht := Finset.card_le_card sub
  rw [Nat.card_Ico] at ht
  dsimp only [l] at ht
  omega

private lemma scaled_coeff (b c : ℤ) (n k : ℕ) :
    (((C b*X+C c:ℤ[X])^n).coeff k) = b^k*c^(n-k)*(n.choose k:ℤ) := by
  rw [add_pow,finsetSum_coeff]
  have hf (j : ℕ) : (C b*X)^j*(C c)^(n-j)*(n.choose j:ℤ[X]) =
      C (b^j*c^(n-j)*(n.choose j:ℤ))*X^j := by
    rw [mul_pow,←C_pow,←C_pow,←C_eq_natCast]; simp only [map_mul]; ring
  simp_rw [hf,coeff_C_mul,coeff_X_pow]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hj
    rw [if_neg (Ne.symm hj), mul_zero]
  · intro hk
    simp only [Finset.mem_range,not_lt] at hk
    simp [Nat.choose_eq_zero_of_lt (by omega : n<k)]

/-- Completing the square: `4^k T_k(b,c) = Σ_j C(k,j) (4c-b^2)^j 2^k b^(2(k-j)-k) C(2(k-j),k)`. -/
lemma square_gen (b c : ℤ) (k : ℕ) : (4:ℤ)^k*T k b c =
    ∑ j ∈ Finset.range (k+1), (k.choose j:ℤ)*(4*c-b^2)^j*2^k*
      b^(2*(k-j)-k)*((2*(k-j)).choose k:ℤ) := by
  let Q : ℤ[X] := X^2+C b*X+C c
  have h : C 4*Q = C (4*c-b^2)+(C 2*X+C b)^2 := by
    dsimp [Q]; simp only [map_sub, map_mul, map_pow, map_ofNat]; ring
  have he : ((C 4*Q)^k).coeff k = (4:ℤ)^k*T k b c := by rw [mul_pow,←C_pow,coeff_C_mul]; rfl
  rw [← he,h,add_pow,finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro j _
  rw [← C_pow,← pow_mul,← C_eq_natCast]
  rw [show C ((4*c-b^2)^j)*(C 2*X+C b)^(2*(k-j))*C (k.choose j:ℤ) =
    C ((k.choose j:ℤ)*(4*c-b^2)^j)*(C 2*X+C b)^(2*(k-j)) by simp only [map_mul]; ring]
  rw [coeff_C_mul,scaled_coeff]
  ring

/-- If `p` divides the base `g` and the discriminant `4c-b^2`, then `p^r` divides
`g^(n-1-k) T_k(b,c)` for `p^r ∣ n`, `k < n`, `p` odd. -/
lemma base_term {p r n k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (b c g : ℤ)
    (hd : (p:ℤ) ∣ 4*c-b^2) (hg : (p:ℤ) ∣ g) (hn : p^r∣n) (hk : k<n) :
    (p:ℤ)^r ∣ g^(n-1-k)*T k b c := by
  haveI : Fact p.Prime := ⟨hp⟩
  have ht : (p:ℤ)^r ∣ (4:ℤ)^k*(g^(n-1-k)*T k b c) := by
    rw [← mul_left_comm, square_gen, Finset.mul_sum]
    apply Finset.dvd_sum
    intro j hj
    have hjk : j ≤ k := by have := Finset.mem_range.mp hj; omega
    by_cases hh : 2*j ≤ k
    · have hc : (p:ℤ)^(r-((n-1-k)+j)) ∣ ((2*(k-j)).choose k:ℤ) := by
        exact_mod_cast carries hn hk hh
      have h1 := pow_dvd_pow_of_dvd hg (n-1-k)
      have h2 := pow_dvd_pow_of_dvd hd j
      have hh := mul_dvd_mul (mul_dvd_mul h1 h2) hc
      rw [←pow_add,←pow_add] at hh
      have hl : r ≤ (n-1-k)+j+(r-((n-1-k)+j)) := by omega
      apply (pow_dvd_pow (p:ℤ) hl).trans
      convert dvd_mul_of_dvd_left hh ((k.choose j:ℤ)*2^k*b^(2*(k-j)-k)) using 1
      ring
    · rw [Nat.choose_eq_zero_of_lt (by omega : 2*(k-j)<k),Nat.cast_zero,mul_zero,mul_zero]
      exact dvd_zero _
  have hc : IsCoprime (p:ℤ) (4:ℤ) := by
    rw [show (4:ℤ) = 2^2 by norm_num]
    apply IsCoprime.pow_right
    rw [Int.isCoprime_iff_gcd_eq_one]
    have := (Nat.coprime_primes hp Nat.prime_two).mpr hp2
    exact_mod_cast this
  exact ((hc.pow_left (m:=r)).pow_right (n:=k)).dvd_of_dvd_mul_left ht

/-- Combine prime powers: an odd `m ∣ n` divides `S` if every odd prime power dividing `n` does. -/
lemma odd_dvd_of_prime_powers (S : ℤ) (n m : ℕ) (hm : Odd m) (hmn : m ∣ n)
    (h : ∀ p r : ℕ, p.Prime → p ≠ 2 → p^r ∣ n → (p:ℤ)^r ∣ S) : (m:ℤ) ∣ S := by
  rw [Int.natCast_dvd]
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p r hp hpr
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  have hpm : p ∣ m := (dvd_pow_self p hr.ne').trans hpr
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr hm) (even_iff_two_dvd.mpr hpm)
  have := h p r hp hp2 (hpr.trans hmn)
  rw [← Int.natCast_dvd]
  exact_mod_cast this

lemma prime_cases {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : p = 3 ∨ p = 5 ∨ 7 ≤ p := by
  have h2 := hp.two_le
  by_contra hc
  push Not at hc
  obtain ⟨h3, h5, h7⟩ := hc
  interval_cases p <;> first | omega | exact absurd hp (by decide)

/-- The 3-adic part: `3 ∣ -6` and `3 ∣ 4·1 - 4^2`, so every term is divisible. -/
theorem three_part (n r : ℕ) (hn : 3^r ∣ n) : (3 : ℤ) ^ r ∣ ∑ k ∈ Finset.range n,
    (40 * (k : ℤ) + 27) * (-6) ^ (n - 1 - k) * U k := by
  apply Finset.dvd_sum
  intro k hk
  have h := base_term (p := 3) (by norm_num) (by norm_num) 4 1 (-6) (by norm_num) (by norm_num) hn
    (Finset.mem_range.mp hk)
  rw [Nat.cast_ofNat] at h
  rw [U]
  exact h.trans (Dvd.intro ((40 * (k : ℤ) + 27) * T k 1 (-1) ^ 2) (by ring))

/-- Integrality of `b(n)` at the prime 5. -/
def H1 : Prop :=
  ∀ n r : ℕ, 5 ^ r ∣ n → (5 : ℤ) ^ r ∣ ∑ k ∈ Finset.range n,
    (40 * (k : ℤ) + 27) * (-6) ^ (n - 1 - k) * U k

/-- Integrality of `b(n)` at the primes `p ≥ 7`. -/
def H2 : Prop :=
  ∀ n p r : ℕ, p.Prime → 7 ≤ p → p ^ r ∣ n → (p : ℤ) ^ r ∣ ∑ k ∈ Finset.range n,
    (40 * (k : ℤ) + 27) * (-6) ^ (n - 1 - k) * U k

theorem main : H1 → H2 → OMA.R_oeis_a329073_R1.H2 := by
  intro h5 h7 n m _ hm hmn
  apply odd_dvd_of_prime_powers _ n m hm hmn
  intro p r hp hp2 hpr
  rcases prime_cases hp hp2 with rfl | rfl | h
  · exact_mod_cast three_part n r hpr
  · exact_mod_cast h5 n r hpr
  · exact h7 n p r hp h hpr

end OMA.R_oeis_a329073_R1_H2_R1
