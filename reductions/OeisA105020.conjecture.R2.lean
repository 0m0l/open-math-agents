import FormalConjectures.OEIS.«105020»

/-!
A cube-root sieve with an exact count for composite complements.
After sieving the shifted primes, every remaining composite is a product
r*s of two primes with r ≤ s. Counting by r, including equality, gives
a sum of prime counts on the linear forms s and n-r*s. A lower sieve
estimate and an upper estimate for this sum are the only open inputs.
Both use the same explicit scale, 3*pi(n)^2 / (4*phi(n)).
The bound is not assumed in the finite range: prime witnesses for every
even integer from 4 through 4096 are certified by the table below.

The row geometry and ordered-pair witness are adapted from the repository
reduction OeisA105020.conjecture.R1. Michael Hiebl posed the sequence problem;
Wesley Ivan Hurt recorded its Goldbach connection in OEIS A228553.
-/
namespace OMA.R_OeisA105020_conjecture_R2

open Finset
open scoped BigOperators

/-- On the sifted set the least factor exceeds the cube root of the fixed even target. -/
theorem sift_iff {n m : ℕ} (hm : 2 ≤ m) :
    (∀ q ∈ (Icc 2 n.sqrt).filter (fun q => q.Prime ∧ q ^ 3 ≤ n), ¬ q ∣ m) ↔
      n < m.minFac ^ 3 := by
  have hpr : m.minFac.Prime := Nat.minFac_prime (by omega)
  constructor
  · intro h
    by_contra! hbad
    have hs : m.minFac ≤ n.sqrt := by
      apply Nat.le_sqrt'.mpr
      exact (Nat.pow_le_pow_right (Nat.minFac_pos m) (by decide : 2 ≤ 3)).trans hbad
    exact h _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.two_le, hs⟩, hpr, hbad⟩) (Nat.minFac_dvd m)
  · intro h q hq hd
    obtain ⟨_, hp, hc⟩ := mem_filter.mp hq
    exact (not_le_of_gt h) ((Nat.pow_le_pow_left (Nat.minFac_le_of_dvd hp.two_le hd) 3).trans hc)

/-- Three prime factors with multiplicity would already put the complement above n. -/
theorem rough_cofactor_prime {n m : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n)
    (hrough : n < m.minFac ^ 3) (hc : ¬ m.Prime) : (m / m.minFac).Prime := by
  let r := m.minFac
  let s := m / r
  change s.Prime
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hrs : r ≤ s := Nat.minFac_le_div (by omega) hc
  have hprod : r * s = m := Nat.mul_div_cancel' (Nat.minFac_dvd m)
  have hs2 : 2 ≤ s := hr.two_le.trans hrs
  have hd : s ∣ m := ⟨r, by rw [← hprod, Nat.mul_comm]⟩
  by_contra hn
  have hq : s.minFac.Prime := Nat.minFac_prime (by omega)
  have hle : r ≤ s.minFac := Nat.minFac_le_of_dvd hq.two_le ((Nat.minFac_dvd s).trans hd)
  have hsq : r ^ 2 ≤ s :=
    (Nat.pow_le_pow_left hle 2).trans (Nat.minFac_sq_le_self (by omega) hn)
  have h3 : r ^ 3 ≤ m := by
    calc
      r ^ 3 = r * r ^ 2 := by ring
      _ ≤ r * s := Nat.mul_le_mul_left r hsq
      _ = m := hprod
  exact (not_le_of_gt hrough) (h3.trans hmn)

theorem least_of_pair {r s : ℕ} (hr : r.Prime) (hs : s.Prime) (hle : r ≤ s) :
    (r * s).minFac = r := by
  have hne : r * s ≠ 1 := by nlinarith [hr.two_le, hs.two_le]
  have hp := Nat.minFac_prime hne
  have hdiv := hp.dvd_mul.mp (Nat.minFac_dvd (r * s))
  rcases hdiv with h | h
  · exact (Nat.prime_dvd_prime_iff_eq hp hr).mp h
  · have he := (Nat.prime_dvd_prime_iff_eq hp hs).mp h
    exact le_antisymm (Nat.minFac_le_of_dvd hr.two_le (dvd_mul_right r s)) (hle.trans_eq he.symm)

/-- Exact switching identity, including prime squares once. The two coordinates of
the inverse are the least prime divisor of the complement and its cofactor. -/
theorem switched_card (n : ℕ) (hn : 4 ≤ n) :
    let small := (Icc 2 n.sqrt).filter fun q => q.Prime ∧ q ^ 3 ≤ n
    let S := (Icc 2 (n-2)).filter fun p => p.Prime ∧ ∀ q ∈ small, ¬ q ∣ n-p
    let R := (Icc 2 n.sqrt).filter fun r => r.Prime ∧ n < r ^ 3
    let F := fun r : ℕ => (Icc r ((n-2)/r)).filter fun s => s.Prime ∧ (n-r*s).Prime
    (S.filter (fun p => ¬ (n-p).Prime)).card = ∑ r ∈ R, (F r).card := by
  intro small S R F
  rw [← card_sigma R F]
  refine card_bij' (fun p _ => ⟨(n-p).minFac, (n-p)/(n-p).minFac⟩)
    (fun z _ => n-z.1*z.2) ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hin, hnot⟩ := mem_filter.mp hp
    obtain ⟨hi, hpr, hav⟩ := mem_filter.mp hin
    obtain ⟨hlo, hup⟩ := mem_Icc.mp hi
    have hm : 2 ≤ n-p := by omega
    have hrough := (sift_iff (n := n) hm).mp hav
    let r := (n-p).minFac
    let s := (n-p)/r
    have hr : r.Prime := Nat.minFac_prime (by omega)
    have hmul : r*s = n-p := Nat.mul_div_cancel' (Nat.minFac_dvd _)
    have hle : r ≤ s := Nat.minFac_le_div (by omega) hnot
    have hs : s.Prime := rough_cofactor_prime hm (Nat.sub_le n p) hrough hnot
    have hrn : r ≤ n.sqrt :=
      Nat.le_sqrt'.mpr ((Nat.minFac_sq_le_self (by omega) hnot).trans (Nat.sub_le n p))
    have hsu : s ≤ (n-2)/r := by
      apply (Nat.le_div_iff_mul_le hr.pos).mpr
      rw [Nat.mul_comm, hmul]
      omega
    have he : n - r*s = p := by omega
    change (⟨r,s⟩ : Σ _ : ℕ, ℕ) ∈ R.sigma F
    rw [mem_sigma]
    change r ∈ R ∧ s ∈ F r
    exact ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hr.two_le, hrn⟩, hr, hrough⟩,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨hle, hsu⟩, hs, by rwa [he]⟩⟩
  · rintro ⟨r,s⟩ h
    obtain ⟨hi, hs⟩ := mem_sigma.mp h
    obtain ⟨_, hr, hrough⟩ := mem_filter.mp hi
    obtain ⟨hb, hsp, hpp⟩ := mem_filter.mp hs
    obtain ⟨hle, hsu⟩ := mem_Icc.mp hb
    have hmul : r*s ≤ n-2 := by
      simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le hr.pos).mp hsu
    have h2 : 2 ≤ r*s := by nlinarith [hr.two_le, hsp.two_le]
    have he : n - (n-r*s) = r*s := by omega
    have hmf := least_of_pair hr hsp hle
    have hav := (sift_iff (n := n) h2).mpr (by rwa [hmf])
    have hnot := Nat.not_prime_mul hr.ne_one hsp.ne_one
    change n-r*s ∈ S.filter (fun p => ¬ (n-p).Prime)
    apply mem_filter.mpr
    refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hpp, ?_⟩, ?_⟩
    · simpa only [he] using hav
    · simpa only [he] using hnot
  · intro p hp
    have hmem := (mem_filter.mp (mem_filter.mp hp).1).1
    have hu := (mem_Icc.mp hmem).2
    change n - (n-p).minFac * ((n-p)/(n-p).minFac) = p
    rw [Nat.mul_div_cancel' (Nat.minFac_dvd _)]
    omega
  · rintro ⟨r,s⟩ h
    obtain ⟨hi, hs⟩ := mem_sigma.mp h
    obtain ⟨_, hr, _⟩ := mem_filter.mp hi
    obtain ⟨hb, hsp, _⟩ := mem_filter.mp hs
    obtain ⟨hle, hsu⟩ := mem_Icc.mp hb
    have hmul : r*s ≤ n-2 := by
      simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le hr.pos).mp hsu
    have he : n - (n-r*s) = r*s := by omega
    change (⟨(n-(n-r*s)).minFac, (n-(n-r*s))/(n-(n-r*s)).minFac⟩ : Σ _ : ℕ, ℕ) = ⟨r,s⟩
    rw [he, least_of_pair hr hsp hle, Nat.mul_div_cancel_left _ hr.pos]

/-- Lower sieve input: primes left by deleting one residue class per small prime.
Units are normalized by the ordinary totient and prime-counting functions. -/
def H1 : Prop := ∀ n : ℕ, 4096 < n → Even n →
  let small := (Icc 2 n.sqrt).filter fun q => q.Prime ∧ q ^ 3 ≤ n
  let S := (Icc 2 (n-2)).filter fun p => p.Prime ∧ ∀ q ∈ small, ¬ q ∣ n-p
  3 * n.primeCounting ^ 2 < 4 * n.totient * S.card

/-- Upper switching input: for each possible smaller factor r, count primes s
for which n-r*s is prime. There are no composite tests in this sum. -/
def H2 : Prop := ∀ n : ℕ, 4096 < n → Even n →
  let R := (Icc 2 n.sqrt).filter fun r => r.Prime ∧ n < r ^ 3
  let F := fun r : ℕ => (Icc r ((n-2)/r)).filter fun s => s.Prime ∧ (n-r*s).Prime
  4 * n.totient * (∑ r ∈ R, (F r).card) ≤ 3 * n.primeCounting ^ 2

theorem large_pair (h₁ : H1) (h₂ : H2) {n : ℕ} (hn : 4096 < n) (he : Even n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q := by
  let small := (Icc 2 n.sqrt).filter fun q => q.Prime ∧ q ^ 3 ≤ n
  let S := (Icc 2 (n-2)).filter fun p => p.Prime ∧ ∀ q ∈ small, ¬ q ∣ n-p
  let R := (Icc 2 n.sqrt).filter fun r => r.Prime ∧ n < r ^ 3
  let F := fun r : ℕ => (Icc r ((n-2)/r)).filter fun s => s.Prime ∧ (n-r*s).Prime
  have hlo : 3 * n.primeCounting ^ 2 < 4 * n.totient * S.card := h₁ n hn he
  have hhi : 4 * n.totient * (∑ r ∈ R, (F r).card) ≤ 3 * n.primeCounting ^ 2 := h₂ n hn he
  have hid : (S.filter (fun p => ¬ (n-p).Prime)).card = ∑ r ∈ R, (F r).card :=
    switched_card n (by omega)
  by_contra! hnone
  have hall : S.filter (fun p => ¬ (n-p).Prime) = S := by
    apply filter_eq_self.mpr
    intro p hp
    obtain ⟨hi, hpr, _⟩ := mem_filter.mp hp
    have hu := (mem_Icc.mp hi).2
    intro hq
    exact hnone p (n-p) hpr hq (by omega)
  rw [hall] at hid
  rw [← hid] at hhi
  omega

/-- A common trial-divisor certificate suffices up to 4096 = 64 squared.
For a large table entry one gcd replaces an independent divisor search. -/
private theorem prime_of_table_test (x : ℕ) (hx : x ≤ 4096)
    (h : (if x ≤ 64 then decide x.Prime else decide (x.Coprime (Nat.factorial 64))) = true) :
    x.Prime := by
  split at h
  · exact of_decide_eq_true h
  · rename_i hlarge
    have hg : Nat.gcd x (Nat.factorial 64) = 1 := of_decide_eq_true h
    by_contra hnot
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < x) hnot
    have hu : x.minFac ≤ 64 := by
      by_contra! hh
      have h' := Nat.pow_le_pow_left (by omega : 65 ≤ x.minFac) 2
      omega
    have hpr : x.minFac.Prime := Nat.minFac_prime (by omega)
    have hd := Nat.dvd_gcd (Nat.minFac_dvd x) (Nat.dvd_factorial (Nat.minFac_pos x) hu)
    rw [hg] at hd
    exact hpr.not_dvd_one hd

private theorem read_block (xs : List ℕ) (start : ℕ)
    (cert :
      let test := fun x : ℕ => if x ≤ 64 then decide x.Prime else decide (x.Coprime (Nat.factorial 64))
      (xs.zipIdx start).all (fun w =>
        decide (w.1 ≤ 2*w.2) && test w.1 && test (2*w.2-w.1)) = true)
    (m : ℕ) (hlo : start ≤ m) (hhi : m < start + xs.length) (hbound : 2*m ≤ 4096) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2*m = p + q := by
  have hidx : m-start < xs.length := by omega
  let p := xs[m-start]'hidx
  have hmem : (p,m) ∈ xs.zipIdx start :=
    List.mk_mem_zipIdx_iff_le_and_getElem?_sub.mpr ⟨hlo, List.getElem?_eq_getElem hidx⟩
  have h := List.all_eq_true.mp cert (p,m) hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hp, ht⟩, hq⟩ := h
  exact ⟨p,2*m-p,prime_of_table_test p (by omega) ht,
    prime_of_table_test (2*m-p) (by omega) hq, by omega⟩

private theorem block_2 (m : ℕ) (hl : 2 ≤ m) (hu : m < 66) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2*m = p + q := by
  apply read_block [2, 3, 3, 3, 5, 3, 3, 5, 3, 3, 5, 3, 5, 7, 3, 3, 5, 7, 3, 5, 3, 3, 5, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 3, 5, 3, 3, 5, 7, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 3, 3, 5, 3, 3, 5, 3, 5, 7, 13, 11, 13, 19, 3] 2 (by decide +kernel) m hl
  · change m < 66
    exact hu
  · omega

private theorem block_66 (m : ℕ) (hl : 66 ≤ m) (hu : m < 130) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2*m = p + q := by
  apply read_block [5, 3, 5, 7, 3, 3, 5, 7, 11, 11, 3, 3, 5, 7, 3, 5, 7, 3, 5, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 11, 11, 3, 3, 5, 3, 3, 5, 7, 11, 11, 13, 3, 5, 7, 23, 11, 13, 3, 5, 3, 3, 5, 3, 5, 7, 3, 3, 5, 7, 11, 11, 3, 5, 7] 66 (by decide +kernel) m hl
  · change m < 130
    exact hu
  · omega

private theorem block_130 (m : ℕ) (hl : 130 ≤ m) (hu : m < 194) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2*m = p + q := by
  apply read_block [3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 3, 5, 3, 3, 5, 7, 11, 11, 3, 5, 7, 19, 11, 13, 31, 3, 5, 3, 3, 5, 3, 5, 7, 13, 11, 13, 19, 3, 5, 7, 3, 5, 7, 29, 11, 3, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 7, 3, 5, 7, 3, 5, 3] 130 (by decide +kernel) m hl
  · change m < 194
    exact hu
  · omega

private theorem block_194 (m : ℕ) (hl : 194 ≤ m) (hu : m < 258) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2*m = p + q := by
  apply read_block [5, 7, 3, 5, 7, 19, 3, 5, 3, 5, 7, 13, 3, 5, 7, 17, 11, 3, 3, 5, 7, 11, 11, 3, 3, 5, 7, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 3, 3, 5, 3, 5, 7, 13, 11, 13, 3, 5, 7, 31, 3, 5, 3, 5, 7, 13, 3, 5, 3, 5, 7, 3, 5] 194 (by decide +kernel) m hl
  · change m < 258
    exact hu
  · omega

private theorem block_258 (m : ℕ) (hl : 258 ≤ m) (hu : m < 322) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2*m = p + q := by
  apply read_block [7, 19, 11, 13, 3, 3, 5, 7, 11, 11, 13, 17, 17, 19, 3, 5, 7, 3, 5, 7, 47, 11, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 3, 5, 7, 17, 11, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 3, 5, 7, 3, 5, 3, 3, 5, 7, 11, 11, 13, 3, 5, 7, 23, 11] 258 (by decide +kernel) m hl
  · change m < 322
    exact hu
  · omega

private theorem block_322 (m : ℕ) (hl : 322 ≤ m) (hu : m < 386) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2*m = p + q := by
  apply read_block [3, 3, 5, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 11, 11, 13, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 7, 17, 11, 3, 5, 7, 19, 3, 5, 7, 17, 11, 3, 5, 7, 19, 3, 5, 7, 3, 5, 7, 3, 5, 3, 5, 7, 13, 3, 5, 7, 3, 5, 3, 5, 7, 13] 322 (by decide +kernel) m hl
  · change m < 386
    exact hu
  · omega

private theorem block_386 (m : ℕ) (hl : 386 ≤ m) (hu : m < 450) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2*m = p + q := by
  apply read_block [3, 5, 3, 5, 7, 13, 11, 13, 19, 3, 5, 7, 23, 11, 3, 5, 7, 19, 11, 13, 3, 3, 5, 7, 11, 11, 3, 3, 5, 3, 3, 5, 7, 11, 11, 3, 5, 7, 19, 11, 13, 31, 3, 5, 3, 3, 5, 3, 5, 7, 13, 11, 13, 19, 3, 5, 3, 3, 5, 3, 5, 7, 13, 11] 386 (by decide +kernel) m hl
  · change m < 450
    exact hu
  · omega

private theorem block_450 (m : ℕ) (hl : 450 ≤ m) (hu : m < 514) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2*m = p + q := by
  apply read_block [13, 19, 17, 19, 31, 3, 5, 3, 5, 7, 13, 3, 5, 7, 17, 11, 3, 5, 7, 19, 3, 5, 3, 5, 7, 3, 5, 7, 3, 5, 7, 43, 11, 13, 31, 3, 5, 3, 5, 7, 3, 5, 7, 3, 5, 7, 73, 3, 5, 7, 3, 5, 7, 23, 11, 13, 3, 5, 3, 5, 7, 3, 3, 5] 450 (by decide +kernel) m hl
  · change m < 514
    exact hu
  · omega

private theorem block_514 (m : ℕ) (hl : 514 ≤ m) (hu : m < 578) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2*m = p + q := by
  apply read_block [7, 11, 11, 3, 3, 5, 7, 3, 5, 7, 17, 11, 3, 3, 5, 7, 11, 11, 3, 3, 5, 7, 3, 5, 7, 17, 11, 13, 23, 17, 19, 3, 5, 3, 3, 5, 3, 5, 7, 3, 5, 7, 3, 5, 7, 31, 3, 5, 7, 3, 5, 7, 3, 5, 7, 29, 11, 13, 41, 17, 19, 41, 23, 3] 514 (by decide +kernel) m hl
  · change m < 578
    exact hu
  · omega

private theorem block_578 (m : ℕ) (hl : 578 ≤ m) (hu : m < 642) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2*m = p + q := by
  apply read_block [3, 5, 7, 11, 11, 3, 5, 7, 19, 3, 5, 7, 17, 11, 3, 5, 7, 3, 5, 7, 3, 5, 7, 31, 3, 5, 7, 17, 11, 13, 3, 5, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 3, 5, 7, 17, 11, 13, 3, 5, 7, 29, 11, 3, 5, 7, 19, 11, 13, 37, 17, 19, 3, 3] 578 (by decide +kernel) m hl
  · change m < 642
    exact hu
  · omega

private theorem block_642 (m : ℕ) (hl : 642 ≤ m) (hu : m < 706) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2*m = p + q := by
  apply read_block [5, 3, 5, 7, 3, 3, 5, 7, 3, 5, 3, 3, 5, 3, 5, 7, 13, 11, 13, 3, 3, 5, 7, 3, 5, 7, 17, 11, 13, 23, 17, 19, 29, 23, 31, 47, 29, 31, 41, 41, 3, 5, 7, 3, 5, 7, 3, 5, 7, 61, 3, 5, 7, 17, 11, 13, 23, 17, 19, 3, 5, 7, 41, 11] 642 (by decide +kernel) m hl
  · change m < 706
    exact hu
  · omega

private theorem block_706 (m : ℕ) (hl : 706 ≤ m) (hu : m < 770) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2*m = p + q := by
  apply read_block [3, 5, 7, 19, 11, 13, 43, 3, 5, 3, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 3, 3, 5, 7, 3, 5, 7, 17, 11, 13, 3, 5, 7, 29, 11, 3, 3, 5, 3, 3, 5, 3, 5, 7, 3, 5, 7, 19, 11, 13, 3, 5, 7, 31, 11, 13, 3, 5, 7, 43, 3, 5, 7] 706 (by decide +kernel) m hl
  · change m < 770
    exact hu
  · omega

private theorem block_770 (m : ℕ) (hl : 770 ≤ m) (hu : m < 834) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2*m = p + q := by
  apply read_block [17, 11, 13, 3, 5, 7, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 3, 5, 7, 13, 3, 5, 3, 5, 7, 13, 11, 13, 19, 3, 5, 3, 5, 7, 3, 3, 5, 3, 5, 7, 3, 3, 5, 7, 3, 5, 7, 17, 11, 3, 5, 7, 19, 11, 13, 31, 17, 19, 31, 3, 5, 7, 3] 770 (by decide +kernel) m hl
  · change m < 834
    exact hu
  · omega

private theorem block_834 (m : ℕ) (hl : 834 ≤ m) (hu : m < 898) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2*m = p + q := by
  apply read_block [5, 3, 3, 5, 7, 11, 11, 13, 17, 17, 19, 23, 23, 31, 3, 5, 3, 3, 5, 7, 11, 11, 3, 5, 7, 19, 11, 13, 3, 3, 5, 7, 11, 11, 3, 5, 7, 19, 3, 5, 7, 3, 5, 7, 3, 5, 7, 3, 5, 7, 47, 11, 13, 41, 17, 19, 3, 5, 7, 3, 5, 3, 3, 5] 834 (by decide +kernel) m hl
  · change m < 898
    exact hu
  · omega

private theorem block_898 (m : ℕ) (hl : 898 ≤ m) (hu : m < 962) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2*m = p + q := by
  apply read_block [7, 11, 11, 13, 3, 5, 7, 23, 11, 3, 5, 7, 19, 11, 13, 3, 5, 7, 31, 3, 5, 7, 17, 11, 13, 23, 17, 3, 5, 7, 67, 11, 13, 31, 3, 5, 7, 3, 5, 3, 3, 5, 3, 3, 5, 7, 11, 11, 3, 5, 7, 19, 11, 13, 3, 5, 7, 3, 5, 7, 3, 5, 7, 43] 898 (by decide +kernel) m hl
  · change m < 962
    exact hu
  · omega

private theorem block_962 (m : ℕ) (hl : 962 ≤ m) (hu : m < 1026) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2*m = p + q := by
  apply read_block [11, 13, 61, 17, 19, 3, 3, 5, 7, 11, 11, 13, 17, 17, 3, 3, 5, 7, 11, 11, 13, 17, 17, 19, 23, 23, 3, 5, 7, 3, 5, 7, 37, 3, 5, 7, 3, 5, 3, 3, 5, 3, 5, 7, 13, 3, 5, 7, 3, 5, 7, 23, 11, 3, 3, 5, 7, 11, 11, 3, 5, 7, 19, 11] 962 (by decide +kernel) m hl
  · change m < 1026
    exact hu
  · omega

private theorem block_1026 (m : ℕ) (hl : 1026 ≤ m) (hu : m < 1090) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2*m = p + q := by
  apply read_block [13, 37, 3, 5, 7, 23, 11, 3, 5, 7, 3, 5, 7, 61, 11, 13, 3, 3, 5, 3, 3, 5, 7, 11, 11, 3, 5, 7, 19, 11, 13, 3, 3, 5, 7, 11, 11, 13, 17, 17, 3, 3, 5, 7, 3, 5, 3, 3, 5, 7, 11, 11, 3, 5, 7, 19, 3, 5, 7, 17, 11, 13, 23, 17] 1026 (by decide +kernel) m hl
  · change m < 1090
    exact hu
  · omega

private theorem block_1090 (m : ℕ) (hl : 1090 ≤ m) (hu : m < 1154) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2*m = p + q := by
  apply read_block [19, 3, 5, 7, 47, 11, 13, 41, 17, 19, 47, 23, 43, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 7, 17, 11, 13, 23, 17, 3, 3, 5, 3, 5, 7, 13, 3, 5, 7, 17, 11, 13, 23, 17, 3, 3, 5, 3, 5, 7, 13, 3, 5, 7, 3, 5, 7, 3, 5, 3, 5, 7, 13] 1090 (by decide +kernel) m hl
  · change m < 1154
    exact hu
  · omega

private theorem block_1154 (m : ℕ) (hl : 1154 ≤ m) (hu : m < 1218) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2*m = p + q := by
  apply read_block [11, 13, 3, 3, 5, 7, 11, 11, 13, 17, 17, 19, 23, 23, 3, 5, 7, 3, 3, 5, 7, 3, 5, 3, 5, 7, 3, 5, 7, 19, 11, 13, 31, 3, 5, 7, 3, 5, 3, 3, 5, 7, 3, 5, 3, 5, 7, 3, 5, 7, 19, 11, 13, 3, 5, 7, 3, 5, 7, 3, 5, 7, 43, 11] 1154 (by decide +kernel) m hl
  · change m < 1218
    exact hu
  · omega

private theorem block_1218 (m : ℕ) (hl : 1218 ≤ m) (hu : m < 1282) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2*m = p + q := by
  apply read_block [13, 61, 3, 5, 3, 5, 7, 3, 5, 7, 19, 11, 13, 3, 5, 7, 31, 3, 5, 7, 3, 5, 3, 5, 7, 13, 11, 13, 19, 17, 19, 31, 23, 29, 31, 3, 5, 7, 53, 11, 13, 41, 17, 19, 3, 5, 7, 53, 11, 3, 5, 7, 19, 3, 5, 3, 5, 7, 3, 3, 5, 7, 3, 5] 1218 (by decide +kernel) m hl
  · change m < 1282
    exact hu
  · omega

private theorem block_1282 (m : ℕ) (hl : 1282 ≤ m) (hu : m < 1346) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2*m = p + q := by
  apply read_block [7, 17, 11, 13, 23, 17, 19, 29, 23, 3, 5, 7, 31, 11, 13, 3, 3, 5, 7, 11, 11, 13, 17, 17, 3, 5, 7, 61, 3, 5, 3, 5, 7, 13, 11, 13, 3, 5, 7, 103, 11, 13, 31, 3, 5, 7, 23, 11, 3, 3, 5, 3, 5, 7, 13, 3, 5, 7, 3, 5, 7, 3, 5, 3] 1282 (by decide +kernel) m hl
  · change m < 1346
    exact hu
  · omega

private theorem block_1346 (m : ℕ) (hl : 1346 ≤ m) (hu : m < 1410) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2*m = p + q := by
  apply read_block [3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 3, 3, 5, 7, 3, 5, 7, 17, 11, 3, 3, 5, 7, 11, 11, 3, 5, 7, 19, 3, 5, 3, 5, 7, 13, 11, 13, 19, 3, 5, 7, 23, 11, 3, 5, 7, 19, 11, 13, 3, 3, 5, 7, 3, 5, 3, 3, 5, 7, 11, 11, 13, 17] 1346 (by decide +kernel) m hl
  · change m < 1410
    exact hu
  · omega

private theorem block_1410 (m : ℕ) (hl : 1410 ≤ m) (hu : m < 1474) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2*m = p + q := by
  apply read_block [17, 3, 5, 7, 31, 11, 13, 31, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 7, 3, 5, 3, 5, 7, 13, 11, 13, 19, 17, 19, 3, 5, 7, 31, 3, 5, 7, 17, 11, 3, 5, 7, 3, 5, 7, 3, 5, 7, 31, 3, 5, 7, 17, 11, 3, 5, 7, 19, 11, 13, 3, 5, 7] 1410 (by decide +kernel) m hl
  · change m < 1474
    exact hu
  · omega

private theorem block_1474 (m : ℕ) (hl : 1474 ≤ m) (hu : m < 1538) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2*m = p + q := by
  apply read_block [31, 11, 13, 37, 3, 5, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 11, 11, 13, 17, 17, 19, 23, 23, 43, 29, 29, 3, 3, 5, 7, 11, 11, 3, 5, 7, 19, 3, 5, 3, 5, 7, 13, 11, 13, 19, 3, 5, 3, 5, 7, 13, 3, 5, 7, 17, 11, 13, 3, 5, 7, 3, 5, 7] 1474 (by decide +kernel) m hl
  · change m < 1538
    exact hu
  · omega

private theorem block_1538 (m : ℕ) (hl : 1538 ≤ m) (hu : m < 1602) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2*m = p + q := by
  apply read_block [53, 11, 13, 3, 5, 3, 5, 7, 3, 5, 7, 19, 11, 13, 37, 17, 19, 31, 3, 5, 7, 29, 11, 3, 3, 5, 7, 11, 11, 13, 17, 17, 3, 5, 7, 37, 11, 13, 31, 17, 19, 37, 23, 41, 43, 3, 5, 3, 3, 5, 7, 11, 11, 13, 3, 5, 7, 3, 5, 3, 5, 7, 13, 11] 1538 (by decide +kernel) m hl
  · change m < 1602
    exact hu
  · omega

private theorem block_1602 (m : ℕ) (hl : 1602 ≤ m) (hu : m < 1666) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2*m = p + q := by
  apply read_block [13, 3, 5, 7, 3, 5, 7, 31, 3, 5, 3, 5, 7, 13, 3, 5, 7, 17, 11, 13, 23, 17, 19, 29, 23, 3, 3, 5, 3, 3, 5, 7, 11, 11, 13, 3, 5, 7, 23, 11, 13, 29, 17, 19, 41, 23, 37, 41, 29, 3, 3, 5, 7, 3, 5, 7, 3, 5, 7, 3, 5, 3, 5, 7] 1602 (by decide +kernel) m hl
  · change m < 1666
    exact hu
  · omega

private theorem block_1666 (m : ℕ) (hl : 1666 ≤ m) (hu : m < 1730) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2*m = p + q := by
  apply read_block [3, 3, 5, 7, 11, 11, 13, 3, 5, 3, 5, 7, 13, 11, 13, 3, 3, 5, 7, 11, 11, 3, 3, 5, 7, 11, 11, 13, 17, 17, 3, 3, 5, 7, 11, 11, 13, 17, 17, 3, 5, 7, 3, 5, 7, 31, 11, 13, 37, 17, 19, 43, 3, 5, 7, 29, 11, 13, 41, 17, 3, 5, 7, 67] 1666 (by decide +kernel) m hl
  · change m < 1730
    exact hu
  · omega

private theorem block_1730 (m : ℕ) (hl : 1730 ≤ m) (hu : m < 1794) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2*m = p + q := by
  apply read_block [3, 5, 3, 3, 5, 3, 3, 5, 7, 11, 11, 13, 17, 17, 19, 23, 23, 3, 5, 7, 31, 3, 5, 7, 17, 11, 13, 3, 5, 7, 3, 5, 7, 59, 11, 3, 3, 5, 3, 5, 7, 3, 3, 5, 7, 3, 5, 7, 17, 11, 3, 3, 5, 7, 11, 11, 13, 3, 5, 7, 23, 11, 3, 3] 1730 (by decide +kernel) m hl
  · change m < 1794
    exact hu
  · omega

private theorem block_1794 (m : ℕ) (hl : 1794 ≤ m) (hu : m < 1858) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2*m = p + q := by
  apply read_block [5, 7, 11, 11, 3, 5, 7, 19, 11, 13, 37, 3, 5, 7, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 7, 3, 5, 7, 3, 5, 7, 29, 11, 13, 41, 17, 3, 5, 7, 31, 11, 13, 3, 3, 5, 3, 5, 7, 13, 11, 13, 19, 3, 5, 7, 3, 5, 3, 5, 7, 13, 3, 5] 1794 (by decide +kernel) m hl
  · change m < 1858
    exact hu
  · omega

private theorem block_1858 (m : ℕ) (hl : 1858 ≤ m) (hu : m < 1922) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2*m = p + q := by
  apply read_block [7, 17, 11, 3, 5, 7, 19, 3, 5, 7, 3, 5, 7, 3, 5, 7, 29, 11, 13, 53, 17, 19, 41, 23, 3, 5, 7, 3, 3, 5, 7, 11, 11, 3, 5, 7, 19, 11, 13, 61, 3, 5, 3, 5, 7, 3, 5, 7, 19, 11, 13, 79, 17, 19, 3, 3, 5, 7, 11, 11, 3, 5, 7, 19] 1858 (by decide +kernel) m hl
  · change m < 1922
    exact hu
  · omega

private theorem block_1922 (m : ℕ) (hl : 1922 ≤ m) (hu : m < 1986) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2*m = p + q := by
  apply read_block [11, 13, 79, 3, 5, 3, 3, 5, 7, 11, 11, 3, 5, 7, 19, 11, 13, 31, 3, 5, 3, 5, 7, 13, 3, 5, 7, 17, 11, 13, 23, 17, 19, 3, 5, 3, 5, 7, 3, 3, 5, 3, 5, 7, 3, 3, 5, 7, 11, 11, 13, 3, 5, 3, 5, 7, 13, 11, 13, 19, 17, 19, 37, 3] 1922 (by decide +kernel) m hl
  · change m < 1986
    exact hu
  · omega

private theorem block_1986 (m : ℕ) (hl : 1986 ≤ m) (hu : m < 2049) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2*m = p + q := by
  apply read_block [5, 7, 29, 11, 13, 53, 17, 19, 41, 23, 3, 5, 7, 31, 11, 13, 3, 3, 5, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 3, 5, 7, 17, 11, 13, 23, 17, 19, 29, 23, 3, 3, 5, 7, 3, 5, 7, 17, 11, 13, 23, 17, 3, 5, 7, 3, 5, 7, 31, 11, 13, 3, 3] 1986 (by decide +kernel) m hl
  · change m < 2049
    exact hu
  · omega

private theorem bounded_half (m : ℕ) (hl : 2 ≤ m) (hu : m < 2049) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2*m = p + q := by
  by_cases h1026 : m < 1026
  · by_cases h514 : m < 514
    · by_cases h258 : m < 258
      · by_cases h130 : m < 130
        · by_cases h66 : m < 66
          · exact block_2 m (by omega) (by omega)
          · exact block_66 m (by omega) (by omega)
        · by_cases h194 : m < 194
          · exact block_130 m (by omega) (by omega)
          · exact block_194 m (by omega) (by omega)
      · by_cases h386 : m < 386
        · by_cases h322 : m < 322
          · exact block_258 m (by omega) (by omega)
          · exact block_322 m (by omega) (by omega)
        · by_cases h450 : m < 450
          · exact block_386 m (by omega) (by omega)
          · exact block_450 m (by omega) (by omega)
    · by_cases h770 : m < 770
      · by_cases h642 : m < 642
        · by_cases h578 : m < 578
          · exact block_514 m (by omega) (by omega)
          · exact block_578 m (by omega) (by omega)
        · by_cases h706 : m < 706
          · exact block_642 m (by omega) (by omega)
          · exact block_706 m (by omega) (by omega)
      · by_cases h898 : m < 898
        · by_cases h834 : m < 834
          · exact block_770 m (by omega) (by omega)
          · exact block_834 m (by omega) (by omega)
        · by_cases h962 : m < 962
          · exact block_898 m (by omega) (by omega)
          · exact block_962 m (by omega) (by omega)
  · by_cases h1538 : m < 1538
    · by_cases h1282 : m < 1282
      · by_cases h1154 : m < 1154
        · by_cases h1090 : m < 1090
          · exact block_1026 m (by omega) (by omega)
          · exact block_1090 m (by omega) (by omega)
        · by_cases h1218 : m < 1218
          · exact block_1154 m (by omega) (by omega)
          · exact block_1218 m (by omega) (by omega)
      · by_cases h1410 : m < 1410
        · by_cases h1346 : m < 1346
          · exact block_1282 m (by omega) (by omega)
          · exact block_1346 m (by omega) (by omega)
        · by_cases h1474 : m < 1474
          · exact block_1410 m (by omega) (by omega)
          · exact block_1474 m (by omega) (by omega)
    · by_cases h1794 : m < 1794
      · by_cases h1666 : m < 1666
        · by_cases h1602 : m < 1602
          · exact block_1538 m (by omega) (by omega)
          · exact block_1602 m (by omega) (by omega)
        · by_cases h1730 : m < 1730
          · exact block_1666 m (by omega) (by omega)
          · exact block_1730 m (by omega) (by omega)
      · by_cases h1922 : m < 1922
        · by_cases h1858 : m < 1858
          · exact block_1794 m (by omega) (by omega)
          · exact block_1858 m (by omega) (by omega)
        · by_cases h1986 : m < 1986
          · exact block_1922 m (by omega) (by omega)
          · exact block_1986 m (by omega) (by omega)

open OeisA105020
open scoped ArithmeticFunction.Omega

lemma triangular_step (c : ℕ) :
    triangularNumber (c + 1) = triangularNumber c + c + 1 := by
  change (c + 1 + 1).choose (1 + 1) = (c + 1).choose 2 + c + 1
  rw [Nat.choose_succ_succ, Nat.choose_one_right]
  change (c + 1) + (c + 1).choose 2 = (c + 1).choose 2 + c + 1
  omega

lemma twice_triangular (c : ℕ) : 2 * triangularNumber c = c * (c + 1) := by
  induction c with
  | zero => decide
  | succ c ih =>
    rw [triangular_step]
    nlinarith

lemma row_index (c t : ℕ) (ht : t ≤ c) :
    antidiagonalIndex (triangularNumber c + t) = c := by
  have h := twice_triangular c
  have lo : 2*c + 1 ≤ Nat.sqrt (8 * (triangularNumber c + t) + 1) := by
    apply Nat.le_sqrt.mpr
    nlinarith
  have hi : Nat.sqrt (8 * (triangularNumber c + t) + 1) < 2*c + 3 := by
    apply Nat.sqrt_lt.mpr
    nlinarith
  unfold antidiagonalIndex
  omega

lemma entry_factors (c t : ℕ) (ht : t ≤ c) :
    a (triangularNumber c + t) = (t + 1) * (2*c + 1 - t) := by
  unfold a
  rw [row_index c t ht]
  simp only [Nat.add_sub_cancel_left]
  have he : 2*c + 1 - t = c + (c - t) + 1 := by omega
  rw [he]
  generalize hz : c - t = z
  have hc : c = t + z := by omega
  subst c
  apply Nat.sub_eq_of_eq_add
  ring

lemma locate_entry (i : ℕ) :
    ∃ c t, t ≤ c ∧ i = triangularNumber c + t := by
  induction i with
  | zero => exact ⟨0, 0, le_rfl, rfl⟩
  | succ i ih =>
    obtain ⟨c, t, ht, rfl⟩ := ih
    by_cases h : t = c
    · exact ⟨c + 1, 0, Nat.zero_le _, by rw [triangular_step]; omega⟩
    · exact ⟨c, t + 1, by omega, by omega⟩

lemma row_witness_of_ordered_primes {c p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≤ q) (hs : 2*c + 2 = p + q) :
    ∃ t, 1 ≤ t ∧ t ≤ c ∧ (a (triangularNumber c + t)).IsSemiprime := by
  have hp2 := hp.two_le
  have ht : p - 1 ≤ c := by omega
  refine ⟨p - 1, by omega, ht, ?_⟩
  rw [entry_factors c (p-1) ht, show p - 1 + 1 = p by omega,
    show 2*c + 1 - (p-1) = q by omega]
  exact hp.mul_isAlmostPrime_two hq

lemma space_for_next_row {c t n : ℕ} (ht : t ≤ c) (ht0 : 0 < t)
    (h : (t + 1) * (2*c + 1 - t) = 2*n + 1) : 2 ≤ t ∧ 2*c ≤ n := by
  have ht2 : 2 ≤ t := by
    by_contra! hbad
    have : t = 1 := by omega
    subst t
    simp at h
    omega
  refine ⟨ht2, ?_⟩
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le ht2
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le ht
  have he : 2 * (2 + u + v) + 1 - (2 + u) = u + 2*v + 3 := by omega
  rw [he] at h
  nlinarith [Nat.zero_le (u*u), Nat.zero_le (u*v)]

/-- Only rows up to n are needed: an interior odd left endpoint leaves room
for a whole row immediately after it. -/
theorem interval_from_rows {n i j : ℕ} (hn : 1 ≤ n) (hi : a i = 2*n+1)
    (hj : j = i+n+1)
    (rows : ∀ c : ℕ, 1 ≤ c → c ≤ n → ∃ t, 1 ≤ t ∧ t ≤ c ∧
      (a (triangularNumber c + t)).IsSemiprime) :
    ∃ k, i < k ∧ k < j ∧ (a k).IsSemiprime := by
  obtain ⟨c, t, ht, rfl⟩ := locate_entry i
  rw [entry_factors c t ht] at hi
  by_cases hzero : t = 0
  · subst t
    simp at hi
    obtain ⟨u, hu, huc, hsemi⟩ := rows c (by omega) (by omega)
    exact ⟨triangularNumber c + u, by omega, by omega, hsemi⟩
  · obtain ⟨ht2, hsize⟩ := space_for_next_row ht (by omega) hi
    obtain ⟨u, hu, huc, hsemi⟩ := rows (c+1) (by omega) (by omega)
    refine ⟨triangularNumber (c+1) + u, ?_, ?_, hsemi⟩ <;>
      rw [triangular_step] <;> omega

private theorem row_from_pair (c : ℕ)
    (h : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2*(c+1) = p+q) :
    ∃ t, 1 ≤ t ∧ t ≤ c ∧ (a (triangularNumber c+t)).IsSemiprime := by
  obtain ⟨p,q,hp,hq,he⟩ := h
  rcases le_total p q with hle | hge
  · exact row_witness_of_ordered_primes hp hq hle (by omega)
  · exact row_witness_of_ordered_primes hq hp hge (by omega)

/-- Unconditional, for all index pairs, not just consecutive row starts. -/
theorem bounded_sequence (n i j : ℕ) (hn : 1 ≤ n) (hbound : n ≤ 2047)
    (hi : a i = 2*n+1) (hj : j = i+n+1) :
    ∃ k, i < k ∧ k < j ∧ (a k).IsSemiprime := by
  apply interval_from_rows hn hi hj
  intro c hc hcn
  exact row_from_pair c (bounded_half (c+1) (by omega) (by omega))

theorem main : H1 → H2 → type_of% @OeisA105020.conjecture := by
  intro h₁ h₂ n i j hn hi _ hj
  apply interval_from_rows hn hi hj
  intro c hc _
  apply row_from_pair
  by_cases h : c+1 ≤ 2048
  · exact bounded_half (c+1) (by omega) (by omega)
  · exact large_pair h₁ h₂ (by omega) ⟨c+1, by omega⟩

end OMA.R_OeisA105020_conjecture_R2
