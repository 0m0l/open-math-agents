import OMAReductions.R_oeis_a327859_R1_H2_R2

/-!
# A327859: strip the first two nonzero digits on the even branch

Following @ilpoli's first-digit reduction, write D for the arithmetic
derivative. When D is odd, the next nonzero digit d has an odd prime
base q and place value B. Then D = 1 + B(d + qt). Every smaller odd
prime square is excluded from the input. If q itself repeats, the
congruence q ∣ 1 + Bd forces d, and q^d must divide the input.
For example if 3 is absent and 5 repeats, q must be 5 and d must be
4, so the input must be divisible by 625. This treats arbitrary
cofactors, with no bound on the number or size of later digits.

H1 covers a simple q and H2 covers a repeated q.
The residual test starts after q, with the input divided by 2 q^d.
-/
namespace OMA.R_oeis_a327859_R1_H2_R2_H1_R1
open OMA.S_oeis_a327859

private noncomputable abbrev P := Nat.nth Nat.Prime

private theorem strip (f k m : ℕ) (hm : 0 < m) (hf : m ≤ f) :
    ∃ j ≥ k, ∃ d t g : ℕ, 0 < d ∧ d < P j ∧ t ≤ g ∧
    m = (∏ i ∈ Finset.Ico k j, P i) * (d + P j * t) ∧
    expAux f k m = P j ^ d * expAux g (j+1) t := by
  induction f generalizing k m with
  | zero => omega
  | succ f ih =>
    rw [expAux, if_neg hm.ne']
    have hp : (P k).Prime := Nat.prime_nth_prime k
    have hl := Nat.div_lt_self hm hp.one_lt
    by_cases h : P k ∣ m
    · obtain ⟨j,hj,d,t,g,hd,hd',ht,he,hv⟩ :=
        ih (k+1) (m / P k) (Nat.div_pos (Nat.le_of_dvd hm h) hp.pos) (by omega)
      refine ⟨j,by omega,d,t,g,hd,hd',ht,?_,?_⟩
      · rw [Finset.prod_eq_prod_Ico_succ_bot (by omega : k < j),mul_assoc,← he,
          Nat.mul_div_cancel' h]
      · change P k ^ (m % P k) * expAux f (k+1) (m / P k) = _
        rw [Nat.mod_eq_zero_of_dvd h,pow_zero,one_mul,hv]
    · refine ⟨k,le_rfl,m % P k,m / P k,f,Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero h),
        Nat.mod_lt _ hp.pos,by omega,?_,rfl⟩
      simp [Nat.mod_add_div]

def H1 : Prop :=
  ∀ n j d t g : ℕ, 447 < n → ¬ Squarefree n → n.factorization 2 = 1 → 0 < j →
    let q := Nat.nth Nat.Prime j
    let B := ∏ i ∈ Finset.range j, Nat.nth Nat.Prime i
    0 < d → d < q → t ≤ g →
    arithDeriv n = 1 + B * (d + q * t) →
    (∀ i : ℕ, 0 < i → i < j → ¬ (Nat.nth Nat.Prime i)^2 ∣ n) →
    ¬ q^2 ∣ n → d = 1 →
    2 * q^d ∣ n → ¬ expAux g (j+1) t ∣ n / (2 * q^d)

def H2 : Prop :=
  ∀ n j d t g : ℕ, 447 < n → ¬ Squarefree n → n.factorization 2 = 1 → 0 < j →
    let q := Nat.nth Nat.Prime j
    let B := ∏ i ∈ Finset.range j, Nat.nth Nat.Prime i
    0 < d → d < q → t ≤ g →
    arithDeriv n = 1 + B * (d + q * t) →
    (∀ i : ℕ, 0 < i → i < j → ¬ (Nat.nth Nat.Prime i)^2 ∣ n) →
    q^2 ∣ n → q ∣ 1 + B*d →
    2 * q^d ∣ n → ¬ expAux g (j+1) t ∣ n / (2 * q^d)

theorem main : H1 → H2 → OMA.R_oeis_a327859_R1_H2_R2.H1 := by
  intro hsimple hrepeated n hn ns h2 ho _ _ ha
  have hl : 1 < arithDeriv n := by
    rw [Nat.squarefree_iff_prime_squarefree] at ns
    push Not at ns
    obtain ⟨p,hp,hs⟩ := ns
    have hd := OMA.R_oeis_a327859_R1_H2_R2.square_divisor_divides_derivative hp
      (show p^2 ∣ n by simpa [pow_two] using hs)
    exact lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd (by omega) hd)
  obtain ⟨f,hf⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : arithDeriv n ≠ 0)
  have he : a n = 2 * expAux f 1 (arithDeriv n / 2) := by
    unfold a primExp
    conv_lhs => arg 1; rw [hf]
    rw [expAux,if_neg (by omega),Nat.nth_prime_zero_eq_two,ho,pow_one]
  obtain ⟨j,hj,d,t,g,hd,hd',ht,hv,hx⟩ :=
    strip f 1 (arithDeriv n / 2) (by omega) (by omega)
  rw [he,hx,← mul_assoc] at ha
  have hab := (dvd_mul_right _ _).trans ha
  let B := ∏ i ∈ Finset.range j, P i
  have eq : arithDeriv n = 1 + B * (d + P j * t) := by
    unfold B
    rw [Finset.range_eq_Ico, Finset.prod_eq_prod_Ico_succ_bot (by omega : 0 < j),
      mul_assoc,← hv, show P 0 = 2 from Nat.nth_prime_zero_eq_two]
    omega
  have low : ∀ i : ℕ, 0 < i → i < j → ¬ (P i)^2 ∣ n := by
    intro i _ hi hsq
    have hdiv := OMA.R_oeis_a327859_R1_H2_R2.square_divisor_divides_derivative
      (Nat.prime_nth_prime i) hsq
    rw [eq] at hdiv
    have hb : P i ∣ B := Finset.dvd_prod_of_mem P (Finset.mem_range.mpr hi)
    exact (Nat.prime_nth_prime i).not_dvd_one
      ((Nat.dvd_add_left (dvd_mul_of_dvd_left hb _)).mp hdiv)
  have high : P j ^ 2 ∣ n → P j ∣ 1 + B * d := by
    intro hsq
    have hdiv := OMA.R_oeis_a327859_R1_H2_R2.square_divisor_divides_derivative
      (Nat.prime_nth_prime j) hsq
    rw [eq,mul_add,← add_assoc] at hdiv
    exact (Nat.dvd_add_left (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)).mp hdiv
  have tail := (Nat.dvd_div_iff_mul_dvd hab).mpr ha
  by_cases hh : P j ^ 2 ∣ n
  · exact hrepeated n j d t g hn ns h2 hj hd hd' ht eq low hh (high hh) hab tail
  have one : d = 1 := by
    by_contra hne
    exact hh ((pow_dvd_pow (P j) (by omega : 2 ≤ d)).trans ((dvd_mul_left _ _).trans hab))
  exact hsimple n j d t g hn ns h2 hj hd hd' ht eq low hh one hab tail

end OMA.R_oeis_a327859_R1_H2_R2_H1_R1
