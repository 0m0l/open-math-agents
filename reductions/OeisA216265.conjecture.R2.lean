import FormalConjectures.OEIS.«216265»

/-
Credit: @billylubanski
In (n³-n,n³) a number free of prime factors ≤ n is either prime or
a product of two primes. Every such product is determined by its
smaller factor p, since there is room for just one multiple of p.
Separate a lower-bound sieve from an upper bound on the prime pairs
on the hyperbola q = floor((n³-1)/p).
-/
namespace OMA.R_OeisA216265_conjecture_R2
open Finset

/-- Same checked initial range as the first reduction, for reuse. -/
def H1 : Prop := ∀ n : ℕ, 13 < n → n ≤ 2000 → 0 < OeisA216265.a n

/-- Lower bound for numbers surviving trial division up to n. -/
def H2 : Prop := ∀ n : ℕ, 2000 < n →
  let S := (Ioo (n^3-n) (n^3)).filter fun m => n < m.minFac
  n < 2 * Nat.log 2 n * S.card

/-- Upper bound for prime pairs in the same interval. -/
def H3 : Prop := ∀ n : ℕ, 2000 < n →
  let T := (Ioc n (Nat.sqrt (n^3))).filter fun p =>
    let q := (n^3-1)/p
    p.Prime ∧ q.Prime ∧ p ≤ q ∧ n^3-n < p*q
  2 * Nat.log 2 n * T.card ≤ n

private lemma cofactor_prime {m n : ℕ} (hm : 2 ≤ m) (hr : n < m.minFac)
    (hlim : m < n^3) (hnp : ¬ m.Prime) : (m / m.minFac).Prime := by
  let t := m / m.minFac
  have hmul : m.minFac * t = m := Nat.mul_div_cancel' (Nat.minFac_dvd m)
  have ht : 2 ≤ t := by
    have hlt := (Nat.not_prime_iff_minFac_lt hm).mp hnp
    by_contra! ht
    have := Nat.mul_le_mul_left m.minFac (show t ≤ 1 by omega)
    omega
  change t.Prime
  by_contra hn
  obtain ⟨d, hd, hd2, hdt⟩ := Nat.exists_dvd_of_not_prime2 ht hn
  obtain ⟨e, he⟩ := hd
  have he2 : 2 ≤ e := by
    by_contra! he'
    have := Nat.mul_le_mul_left d (show e ≤ 1 by omega)
    omega
  have hdmin : m.minFac ≤ d := Nat.minFac_le_of_dvd hd2
    ⟨m.minFac*e, hmul.symm.trans (by rw [he]; ring)⟩
  have hemin : m.minFac ≤ e := Nat.minFac_le_of_dvd he2
    ⟨m.minFac*d, hmul.symm.trans (by rw [he]; ring)⟩
  have hc : m.minFac^3 ≤ m := by
    calc
      m.minFac^3 = m.minFac * (m.minFac * m.minFac) := by ring
      _ ≤ m.minFac * (d*e) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hdmin hemin)
      _ = m := by rw [← he, hmul]
  exact (Nat.pow_le_pow_left hr.le 3).not_gt (hc.trans_lt hlim)

theorem main : H1 → H2 → H3 → type_of% @OeisA216265.conjecture := by
  intro h1 h2 h3 n hn
  by_cases hsmall : n ≤ 2000
  · exact h1 n hn hsmall
  have hn' : 2000 < n := by omega
  let S := (Ioo (n^3-n) (n^3)).filter fun m => n < m.minFac
  let T := (Ioc n (Nat.sqrt (n^3))).filter fun p =>
    let q := (n^3-1)/p
    p.Prime ∧ q.Prime ∧ p ≤ q ∧ n^3-n < p*q
  have hs : n < 2 * Nat.log 2 n * S.card := h2 n hn'
  have ht : 2 * Nat.log 2 n * T.card ≤ n := h3 n hn'
  by_contra hzero
  have classify (m : ℕ) (hm : m ∈ S) :
      m.minFac ∈ T ∧ m = m.minFac * ((n^3-1)/m.minFac) := by
    obtain ⟨hi, hr⟩ := mem_filter.mp hm
    obtain ⟨hlo, hhi⟩ := mem_Ioo.mp hi
    have hnp : ¬ m.Prime := by
      intro hp
      apply hzero
      rw [OeisA216265.a, Nat.sub_pos_iff_lt, ← Nat.primesLE_card_eq_primeCounting,
        ← Nat.primesLE_card_eq_primeCounting]
      apply card_lt_card
      refine ⟨Nat.primesLE_mono (Nat.sub_le _ _), ?_⟩
      intro hsub
      exact hlo.not_ge (Nat.mem_primesLE.mp (hsub (Nat.mem_primesLE.mpr ⟨hhi.le,hp⟩))).1
    have hm2 : 2 ≤ m := by
      have := Nat.pow_le_pow_right (show 0 < n by omega) (by decide : 2 ≤ 3)
      have hsq : n+2 ≤ n^2 := by nlinarith
      omega
    let p := m.minFac
    let t := m / p
    have hpt : p * t = m := Nat.mul_div_cancel' (Nat.minFac_dvd m)
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have ht' : t.Prime := cofactor_prime hm2 hr hhi hnp
    have hle : p ≤ t := Nat.minFac_le_of_dvd ht'.two_le ⟨p, by rw [mul_comm,hpt]⟩
    have hq : (n^3-1)/p = t := by
      have hlow : t ≤ (n^3-1)/p := (Nat.le_div_iff_mul_le hp.pos).mpr
        (by rw [mul_comm, hpt]; omega)
      have hupp : (n^3-1)/p < t+1 := (Nat.div_lt_iff_lt_mul hp.pos).mpr
        (by rw [mul_comm, Nat.mul_add, hpt, Nat.mul_one]; change n < p at hr; omega)
      omega
    have hsqrt : p ≤ Nat.sqrt (n^3) :=
      Nat.le_sqrt.mpr ((Nat.mul_le_mul_left p hle).trans (hpt.le.trans hhi.le))
    change p ∈ T ∧ m = p * ((n^3-1)/p)
    refine ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hr,hsqrt⟩, ?_⟩, by rw [hq,hpt]⟩
    exact ⟨hp, hq.symm ▸ ht', by rw [hq]; exact hle, by rw [hq,hpt]; exact hlo⟩
  have hcard : S.card ≤ T.card := by
    apply card_le_card_of_injOn Nat.minFac (fun m hm => (classify m hm).1)
    intro m hm r hr eq
    exact (classify m hm).2.trans (by rw [eq]; exact (classify r hr).2.symm)
  exact hs.not_ge ((Nat.mul_le_mul_left _ hcard).trans ht)

end OMA.R_OeisA216265_conjecture_R2