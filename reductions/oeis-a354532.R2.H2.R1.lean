import OMAReductions.R_oeis_a354532_R2
import Mathlib

/-
# A354532. A character sieve and the semiprime obstruction

Work with M = 2^k - 1. For a prime divisor r of M, cancel r from
2*M+r and inspect the smaller shift 2*(M/r)+1. Only those r
that are no larger than twice the cofactor can witness failure.

The sieve first forces all prime divisors of M above 382 and excludes
seven further prime divisors of k without any upper bound on k.
If M is a product of two primes, any factorization k = p*t with
p,t > 1 forces p=t. The two factors of M then give a single smoothness
question for the larger prime. The remaining case has composite cofactor
after removal of the least prime divisor.
-/

/-- A nontrivial proper divisor of a product of two primes is one of them.
No distinctness assumption on the primes is needed. -/
private theorem semi_divisor {r s d : ℕ} (hr : r.Prime) (hs : s.Prime)
    (hd : d ∣ r*s) (hl : 1 < d) (hu : d < r*s) : d = r ∨ d = s := by
  obtain ⟨q,hq⟩ := hd
  have hq1 : q ≠ 1 := fun h => hu.ne (by rw [hq, h, mul_one])
  have hr' : r ∣ d*q := by rw [← hq]; exact dvd_mul_right _ _
  rcases hr.dvd_mul.mp hr' with h | h
  · have hqs : q ∣ s := by
      apply Nat.dvd_of_mul_dvd_mul_left hr.pos
      rw [hq]
      exact Nat.mul_dvd_mul h (dvd_refl q)
    have hqs' := (hs.eq_one_or_self_of_dvd _ hqs).resolve_left hq1
    rw [hqs'] at hq
    exact Or.inl (Nat.eq_of_mul_eq_mul_right hs.pos hq.symm)
  · have hds : d ∣ s := by
      apply Nat.dvd_of_mul_dvd_mul_left hr.pos
      rw [hq, mul_comm d q]
      exact Nat.mul_dvd_mul h (dvd_refl d)
    exact Or.inr ((hs.eq_one_or_self_of_dvd _ hds).resolve_left hl.ne')

private theorem semi_strict : StrictMono (fun n : ℕ => 2^n-1 : ℕ → ℕ) := by
  intro i j hij
  exact Nat.sub_lt_sub_right (show 0 < 2^i by positivity) (Nat.pow_lt_pow_right (by decide) hij)

/-- Two complementary nontrivial exponents give a product strictly below
the full Mersenne number, since their sum is at most their product. -/
private theorem semi_product {p t : ℕ} (hp : 2 ≤ p) (ht : 2 ≤ t) :
    (2^p-1)*(2^t-1) < 2^(p*t)-1 := by
  have hsum : p+t ≤ p*t := by
    obtain ⟨a,ha⟩ := Nat.le.dest hp
    obtain ⟨b,hb⟩ := Nat.le.dest ht
    rw [← ha, ← hb]
    nlinarith
  have ht' : 1 < 2^t := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) ht
    omega
  calc
    (2^p-1)*(2^t-1) ≤ (2^p-1)*2^t := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ < 2^(p+t)-1 := by
      rw [Nat.sub_mul, one_mul, pow_add]
      exact Nat.sub_lt_sub_left (by
        have : 1 * 2^t ≤ 2^p * 2^t := Nat.mul_le_mul_right (2^t) (show 0 < 2^p by positivity)
        rw [one_mul] at this
        omega) ht'
    _ ≤ 2^(p*t)-1 := semi_strict.monotone hsum

theorem semi (k : ℕ) (hk : 1 < k) (hn : ¬ k.Prime)
    (hs : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2^k-1 = r*s) :
    ∃ p : ℕ, p.Prime ∧ k = p*p ∧ (2^p-1).Prime ∧ ((2^k-1)/(2^p-1)).Prime := by
  obtain ⟨r,s,hr,hs,he⟩ := hs
  obtain ⟨p,hp,t,hk'⟩ := Nat.exists_prime_and_dvd hk.ne'
  have ht : 2 ≤ t := by
    by_contra! h
    interval_cases t
    · simp [hk'] at hk
    · exact hn (by simpa [hk'] using hp)
  have both (i : ℕ) (hi : 1 < i) (hi' : i < k) (hd : i ∣ k) :
      2^i-1 = r ∨ 2^i-1 = s := by
    apply semi_divisor hr hs
    · rw [← he]
      exact Nat.pow_sub_one_dvd_pow_sub_one 2 hd
    · exact semi_strict hi
    · rw [← he]
      exact semi_strict hi'
  have hp' := both p hp.one_lt (by
    rw [hk']
    simpa using Nat.mul_lt_mul_of_pos_left (show 1 < t from ht) hp.pos)
    (by rw [hk']; exact dvd_mul_right _ _)
  have ht' := both t ht (by
    rw [hk',mul_comm]
    simpa using Nat.mul_lt_mul_of_pos_left hp.one_lt (show 0 < t by omega))
    (by rw [hk']; exact dvd_mul_left _ _)
  have hpt : p = t := by
    apply semi_strict.injective
    have hh := semi_product hp.two_le ht
    rw [← hk', he] at hh
    change 2^p-1 = 2^t-1
    rcases hp' with h | h <;> rcases ht' with g | g <;> rewrite [h, g] at hh ⊢
    · rfl
    · exact (lt_irrefl _ hh).elim
    · exact (hh.ne (mul_comm _ _)).elim
    · rfl
  refine ⟨p,hp,by rw [hk',hpt],?_⟩
  rw [he]
  rcases hp' with h | h
  · rw [h, Nat.mul_div_cancel_left _ hr.pos]
    exact ⟨hr,hs⟩
  · rw [h, Nat.mul_div_cancel _ hs.pos]
    exact ⟨hs,hr⟩
namespace OMA.R_oeis_a354532_R2_H2_R1
open OMA.S_oeis_a354532

/-- Sieve the possible exponent and every prime divisor of its Mersenne number. -/
def H1 : Prop :=
  ∀ k : ℕ, k.Coprime 7590 → A354532 k →
    k.Coprime (7590*7*83*37*29*131*179*73) ∧
      ∀ r : ℕ, r.Prime → r ∣ 2^k-1 → 382 < r

/-- The semiprime case. Only one shifted cofactor needs to be considered. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → (p*p).Coprime (7590*7*83*37*29*131*179*73) →
    let Q := 2^p-1
    let R := (2^(p*p)-1)/Q
    Q.Prime → R.Prime → 382 < Q → ¬ Smooth Q (2*R+1)

/-- The case with at least three prime factors counted with multiplicity. -/
def H3 : Prop :=
  ∀ p t : ℕ, p.Prime → p ≤ t → (p*t).Coprime (7590*7*83*37*29*131*179*73) →
    let M := 2^(p*t)-1
    382 < M.minFac → ¬ (M/M.minFac).Prime →
    ∃ r : ℕ, r.Prime ∧ r ∣ M ∧ r ≤ 2*(M/r) ∧ ¬ Smooth r (2*(M/r)+1)

lemma smooth_cofactor {k r : ℕ} (h : A354532 k) (hr : r.Prime) (hd : r ∣ 2^k-1) :
    Smooth r (2*((2^k-1)/r)+1) := by
  intro q hq hdiv
  apply h.2.2 r hr (Dvd.dvd.mul_left hd 2) q hq
  have he : 2*(2^k-1)+r = (2*((2^k-1)/r)+1)*r := by
    rw [add_mul, mul_assoc, Nat.div_mul_cancel hd, one_mul]
  rw [he]
  exact dvd_mul_of_dvd_left hdiv r

theorem main : H1 → H2 → H3 → OMA.R_oeis_a354532_R2.H2 := by
  intro sieve two many k hc h1 ha
  by_contra hn
  have hk : 1 < k := lt_of_le_of_ne ha.1 h1.symm
  obtain ⟨filter,large⟩ := sieve k hc ha
  let M := 2^k-1
  have hm : M ≠ 1 := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ k from hk)
    dsimp [M]
    omega
  have hp := Nat.minFac_prime hm
  have hd := Nat.minFac_dvd M
  by_cases hs : (M/M.minFac).Prime
  · have hs' : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2^k-1 = r*s :=
      ⟨_,_,hp,hs,(Nat.mul_div_cancel' hd).symm⟩
    obtain ⟨p,hp',he,hq,hr⟩ := semi k hk hn hs'
    subst k
    have hdq := Nat.pow_sub_one_dvd_pow_sub_one 2 (dvd_mul_right p p)
    exact two p hp' filter hq hr (large _ hq hdq) (smooth_cofactor ha hq hdq)
  · let p := k.minFac
    have hpp : p.Prime := Nat.minFac_prime h1
    let t := k / p
    have e : k = p*t := (Nat.mul_div_cancel' (Nat.minFac_dvd k)).symm
    have h2 : 2 ≤ t := by
      have hne : t ≠ 1 := by
        intro ht
        rw [ht, mul_one] at e
        exact hn (e.symm ▸ hpp)
      have hpos : 0 ≤ t := Nat.zero_le _
      by_contra! h
      rw [show t = 0 by omega, mul_zero] at e
      omega
    have hdv : t ∣ k := ⟨p,e.trans (Nat.mul_comm p t)⟩
    have hle : p ≤ t := Nat.minFac_le_of_dvd h2 hdv
    have H := many p t hpp hle
    rw [← e] at H
    obtain ⟨r, hr, hd', _, bad⟩ := H filter (large _ hp hd) hs
    exact bad (smooth_cofactor ha hr hd')

end OMA.R_oeis_a354532_R2_H2_R1
