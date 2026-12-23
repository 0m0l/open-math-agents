import OMAReductions.R_oeis_a340230_R1_H2_R1_H3_R1_H1_R1
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.MaxPowDiv
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic
section

namespace A340230.AnchorClasses

def Rough (p n : ℕ) : Prop := ∀ q : ℕ, q.Prime → q ∣ n → p ≤ q

def Adjacent (p s : ℕ) : Prop := p < s ∧ ∀ t : Fin s, p < t.val → ¬t.val.Prime
instance (p s : ℕ) : Decidable (Adjacent p s) := inferInstanceAs
  (Decidable (p < s ∧ ∀ t : Fin s, p < t.val → ¬t.val.Prime))

def chain (p : ℕ) : List ℕ → Bool
 | [] => true
 | s::ss => decide (Adjacent p s) && chain s ss

/-- If the smallest prime is at least `p`, an exponent `e` consumes a
factor of at least `p^e` from the size budget. -/
def check (good : ℕ → Bool) (budget tau p : ℕ) : List ℕ → Bool
 | [] => (budget < p) && good tau
 | s::ss => good tau && (List.range (Nat.log p budget)).all fun j =>
      check good (budget / p^(j+1)) (tau*(j+2)) s ss

private theorem card_prime_pow (p e : ℕ) (hp : p.Prime) :
    (p^e).divisors.card = e + 1 := by simp [Nat.divisors_prime_pow hp]

theorem check_sound {good : ℕ → Bool} {ps : List ℕ} {p budget tau n : ℕ}
    (hp : 1 < p) (hc : chain p ps = true) (hq : Rough p n)
    (hn : n ≠ 0) (hnB : n ≤ budget) (h : check good budget tau p ps = true) :
    good (tau*n.divisors.card) = true := by
  induction ps generalizing p budget tau n with
  | nil =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hone : n = 1
    · simpa [hone] using h.2
    · have hsmall := hq _ (Nat.minFac_prime hone) (Nat.minFac_dvd n)
      have hlarge := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.minFac_dvd n)
      omega
  | cons s ss ih =>
    simp only [chain, Bool.and_eq_true, decide_eq_true_eq] at hc
    simp only [check, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
    by_cases hone : n = 1
    · simpa [hone] using h.1
    let a := n.minFac
    let e := padicValNat a n
    let r := n.divMaxPow a
    have ha : a.Prime := Nat.minFac_prime hone
    have hpa := hq _ ha (Nat.minFac_dvd n)
    have hre : a^e*r = n := Nat.pow_padicValNat_mul_divMaxPow _ _
    have hnr : r ≠ 0 := by intro z; simp [z] at hre; exact hn hre.symm
    have hnot : ¬ a ∣ r := Nat.not_dvd_divMaxPow ha.one_lt hn
    have hcop := (ha.coprime_iff_not_dvd.mpr hnot).pow_left e
    have ht : n.divisors.card = (e+1)*r.divisors.card := by
      rw [← hre, hcop.card_divisors_mul, card_prime_pow _ _ ha]
    have he : 1 ≤ e := (Nat.pow_dvd_iff_le_padicValNat ha.ne_one hn).mp (by simpa [a] using Nat.minFac_dvd n)
    have hpow : p^e ≤ a^e := Nat.pow_le_pow_left hpa _
    have hbudget : p^e*r ≤ budget := (Nat.mul_le_mul_right r hpow).trans (hre.le.trans hnB)
    have hpr : p^e ≤ budget :=
      (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hnr)).trans hbudget
    have her := Nat.le_log_of_pow_le hp hpr
    have hrough : Rough s r := by
      intro q hqpr hqd
      have hdn : q ∣ n := hre ▸ dvd_mul_of_dvd_right hqd _
      have ha_q : a ≤ q := Nat.minFac_le_of_dvd hqpr.two_le hdn
      have hne : a ≠ q := by rintro rfl; exact hnot hqd
      by_contra! hh
      exact hc.1.2 ⟨q,hh⟩ (lt_of_le_of_lt hpa (lt_of_le_of_ne ha_q hne)) hqpr
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le he
    have hje : j+1 = e := by omega
    have hje2 : j+2 = e+1 := by omega
    rw [ht, ← Nat.mul_assoc, ← hje2]
    apply ih (budget := budget / p^e) (lt_trans hp hc.1.1) hc.2 hrough hnr
    · apply (Nat.le_div_iff_mul_le (pow_pos (Nat.zero_lt_of_lt hp) e)).mpr
      simpa [hje, Nat.mul_comm] using hbudget
    · simpa only [hje] using h.2 j (by omega)

def oddPrimes : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43]
def B : ℕ := 213536830507

def oddCandidate (tau : ℕ) : Bool := decide (
    (128 ∣ tau → tau/64 ∈ [2,4,6,8,10,12,14,16,18,20,24]) ∧
    (192 ∣ tau → tau/32 ∈ [6,12,18,24,30,36,42,48]) ∧
    (192 ∣ tau → tau/64 % 2 = 1 → tau/64 ∈ [3,9,15,21]) ∧
    (96 ∣ tau → tau/32 % 2 = 1 → tau/32 ∈ [3,9,15,21,27,45]))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 5000000 in
theorem odd_anchor {n : ℕ} (hn : n ≠ 0) (hodd : ¬ 2 ∣ n) (hB : n ≤ B) :
    oddCandidate n.divisors.card = true := by
  have hR : Rough 3 n := by
    intro q hp hd
    have h2 := hp.two_le
    by_contra! hh
    have : q = 2 := by omega
    exact hodd (this ▸ hd)
  simpa using (@check_sound oddCandidate oddPrimes 3 B 1 n (by decide) (by decide)
    hR hn hB (by decide))

/-- Cases for a nonsquare odd start, using its odd last term. -/
theorem even_tau_odd_start {q K : ℕ} (hq : q ≠ 0) (ho : ¬2 ∣ q) (hB : q ≤ B)
    (hτ : q.divisors.card = 64*K) (hk : 2 ∣ K) :
    K ∈ [2,4,6,8,10,12,14,16,18,20,24] := by
  have h := odd_anchor hq ho hB
  simp only [oddCandidate, decide_eq_true_eq, hτ] at h
  simpa using h.1 (by omega)

/-- Cases for a nonsquare even start. The offset five is odd and 3 divides K. -/
theorem even_tau_even_start {q K : ℕ} (hq : q ≠ 0) (ho : ¬2 ∣ q) (hB : q ≤ B)
    (hτ : q.divisors.card = 32*K) (hk : 6 ∣ K) :
    K ∈ [6,12,18,24,30,36,42,48] := by
  have h := odd_anchor hq ho hB
  simp only [oddCandidate, decide_eq_true_eq, hτ] at h
  simpa using h.2.1 (by omega)

/-- Cases for odd divisor counts divisible by 3 at an odd start. -/
theorem odd_tau_odd_start {q K : ℕ} (hq : q ≠ 0) (ho : ¬2 ∣ q) (hB : q ≤ B)
    (hτ : q.divisors.card = 64*K) (hk : 3 ∣ K) (hk' : K%2 = 1) :
    K ∈ [3,9,15,21] := by
  have h := odd_anchor hq ho hB
  simp only [oddCandidate, decide_eq_true_eq, hτ] at h
  simpa using h.2.2.1 (by omega) (by simpa using hk')

/-- Cases for odd divisor counts divisible by 3 at an even start. -/
theorem odd_tau_even_start {q K : ℕ} (hq : q ≠ 0) (ho : ¬2 ∣ q) (hB : q ≤ B)
    (hτ : q.divisors.card = 32*K) (hk : 3 ∣ K) (hk' : K%2 = 1) :
    K ∈ [3,9,15,21,27,45] := by
  have h := odd_anchor hq ho hB
  simp only [oddCandidate, decide_eq_true_eq, hτ] at h
  simpa using h.2.2.2 (by omega) (by simpa using hk')

end A340230.AnchorClasses

namespace A340230.AnchorClasses

/-- A number congruent to four modulo eight has three times an odd
cofactor's divisor count. -/
theorem three_dvd_tau_of_four_mod_eight {n : ℕ} (hn : n%8 = 4) :
    3 ∣ n.divisors.card := by
  let r := n/4
  have hnr : 4*r = n := by dsimp [r]; omega
  have hr : ¬2 ∣ r := by dsimp [r]; omega
  have hcop : Nat.Coprime 2 r := Nat.prime_two.coprime_iff_not_dvd.mpr hr
  have hcop4 : Nat.Coprime 4 r := hcop.pow_left 2
  rw [← hnr, hcop4.card_divisors_mul]
  have h4 : (4:ℕ).divisors.card = 3 := by decide
  simp [h4]

theorem three_dvd_tau_start {m K : ℕ} (hm : m%8 ≠ 5)
    (h : ∀ i < 7, (m+i).divisors.card = 2^i * K) : 3 ∣ K := by
  let i := (12 - m%8)%8
  have hres : (m+i)%8 = 4 := by dsimp [i]; omega
  have hi : i < 7 := by dsimp [i]; omega
  have hd := three_dvd_tau_of_four_mod_eight hres
  rw [h _ hi] at hd
  exact (Nat.prime_three.dvd_mul.mp hd).resolve_left (fun hh =>
    (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hh))

theorem square_of_odd_tau {n : ℕ} (hn : n ≠ 0) (hodd : n.divisors.card % 2 = 1) :
    ∃ r : ℕ, n = r*r := by
  have he (p : ℕ) (hp : p ∈ n.primeFactors) :
      n.factorization p / 2 + n.factorization p / 2 = n.factorization p := by
    have hd := Finset.dvd_prod_of_mem (fun q => n.factorization q + 1) hp
    rw [← Nat.card_divisors hn] at hd
    by_contra! h
    have h2 : 2 ∣ n.factorization p + 1 := by omega
    have := dvd_trans h2 hd
    omega
  refine ⟨∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2), ?_⟩
  rw [← Finset.prod_mul_distrib]
  have hf := Nat.prod_factorization_pow_eq_self hn
  simp only [Finsupp.prod, Nat.support_factorization] at hf
  refine hf.symm.trans ?_
  apply Finset.prod_congr rfl
  intro p hp
  rw [← pow_add, he p hp]

theorem square_ne_five_mod_eight (r : ℕ) : (r*r)%8 ≠ 5 := by
  rw [Nat.mul_mod]
  have h : r%8 < 8 := Nat.mod_lt _ (by decide)
  interval_cases (r % 8) <;> decide

/-- The divisor count at the start of a seven-term run belongs to this
specific finite list. -/
theorem classes_of_run {m K : ℕ} (hm : 0 < m) (hB : m+6 ≤ B)
    (h : ∀ i < 7, (m+i).divisors.card = 2^i * K) :
    K ∈ [2,3,4,6,8,9,10,12,14,15,16,18,20,21,24,27,30,36,42,45,48] := by
  have hK (hk : K%2 = 1) : m%8 ≠ 5 := by
    have ht : m.divisors.card = K := by simpa using h 0 (by decide)
    obtain ⟨r, hr⟩ := square_of_odd_tau (by omega : m ≠ 0) (ht ▸ hk)
    rw [hr]
    exact square_ne_five_mod_eight r
  by_cases hodd : m%2 = 1
  · have ho : ¬2 ∣ m+6 := by omega
    have ht : (m+6).divisors.card = 64*K := by simpa using h 6 (by decide)
    by_cases hk : 2 ∣ K
    · have := even_tau_odd_start (by omega) ho hB ht hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
      omega
    · have hk' : K%2 = 1 := by omega
      have := odd_tau_odd_start (by omega) ho hB ht (three_dvd_tau_start (hK hk') h) hk'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
      omega
  · have ho : ¬2 ∣ m+5 := by omega
    have ht : (m+5).divisors.card = 32*K := by simpa using h 5 (by decide)
    have hd := three_dvd_tau_start (by omega : m%8 ≠ 5) h
    by_cases hk : 2 ∣ K
    · have := even_tau_even_start (by omega) ho (by omega) ht (by omega)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
      omega
    · have := odd_tau_even_start (by omega) ho (by omega) ht hd (by omega)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
      omega

end A340230.AnchorClasses
end

section

/-!
Necessary conditions on a seven-term doubling run with prime initial value.
The two progressions and the odd anchor coprimality substantially reduce the
finite search for OEIS A340230(7).
-/

namespace A340230.PrimeStart

def Run (m : ℕ) : Prop :=
  ∀ i < 7, (m+i).divisors.card = 2^i*m.divisors.card

theorem prime_of_two {n : ℕ} (h : n.divisors.card = 2) : n.Prime := by
  have hn : 1 < n := by
    by_contra! hh
    interval_cases n <;> simp_all
  have hne : n ≠ 0 := by omega
  have subset : ({1,n} : Finset ℕ) ⊆ n.divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl <;> simp [hne]
  have eq := Finset.eq_of_subset_of_card_le subset (by simp [h, ne_of_lt hn])
  rw [Nat.prime_def_lt]
  refine ⟨hn, ?_⟩
  intro a ha had
  have mem := Nat.mem_divisors.mpr ⟨had,hne⟩
  rw [←eq] at mem
  simp only [Finset.mem_insert, Finset.mem_singleton] at mem
  omega

private theorem one_of_one {n : ℕ} (h : n.divisors.card = 1) : n = 1 := by
  have hn : n ≠ 0 := by intro f; simp_all
  by_contra f
  have subset : ({1,n} : Finset ℕ) ⊆ n.divisors := by
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · simp [hn]
    · obtain rfl := Finset.mem_singleton.mp hd
      simp [hn]
  have := Finset.card_le_card subset
  simp [h, Ne.symm f] at this

private theorem tau_pow_mul {p e u : ℕ} (hp : Nat.Prime p) (hu : ¬p ∣ u) :
    (p^e*u).divisors.card = (e+1)*u.divisors.card := by
  rw [((hp.coprime_iff_not_dvd.mpr hu).pow_left e).card_divisors_mul,
      Nat.divisors_prime_pow hp]
  simp

private theorem three_dvd_tau_four {n : ℕ} (h : n % 8 = 4) :
    3 ∣ n.divisors.card := by
  have eq : n = 2^2*(n/4) := by omega
  have odd : ¬2 ∣ n / 4 := by omega
  calc
    3 ∣ (2^2*(n/4)).divisors.card := by rw [tau_pow_mul Nat.prime_two odd]; simp
    _ = n.divisors.card := by rw [←eq]

/-- A factor with exact 2-adic valuation two would contribute three to its divisor count. -/
theorem mod_eight {m : ℕ} (hr : Run m) (h : m.divisors.card = 2) : m % 8 = 5 := by
  have ex (i : ℕ) (hi : i < 7) : (m+i)%8 ≠ 4 := by
    intro hv
    have ht := three_dvd_tau_four hv
    rw [hr i hi, h] at ht
    interval_cases i <;> norm_num at ht
  have h0 := ex 0 (by decide)
  have h1 := ex 1 (by decide)
  have h2 := ex 2 (by decide)
  have h3 := ex 3 (by decide)
  have h4 := ex 4 (by decide)
  have h5 := ex 5 (by decide)
  have h6 := ex 6 (by decide)
  omega

/-- The first two required divisor counts give two simultaneous primes. -/
theorem two_primes {m : ℕ} (hr : Run m) (h : m.divisors.card = 2) :
    m.Prime ∧ ((m+1)/2).Prime := by
  refine ⟨prime_of_two h, prime_of_two ?_⟩
  have hm := mod_eight hr h
  have odd : ¬2 ∣ (m+1)/2 := by omega
  have h₁ : (m+1).divisors.card = 4 := by simpa [h] using hr 1 (by decide)
  have eq : 2 ^ 1 * ((m+1)/2) = m+1 := by omega
  have hτ := tau_pow_mul (e:=1) Nat.prime_two odd
  rw [eq, h₁] at hτ
  omega

private theorem not_five (hr : Run 5) : False := by
  have t := hr 2 (by decide)
  exact (by decide : ¬((5+2).divisors.card = 2^2*(5:ℕ).divisors.card)) t

/-- The two primes omit two residue classes modulo three. -/
theorem mod_twenty_four {m : ℕ} (hr : Run m) (h : m.divisors.card = 2) :
    m % 24 = 13 := by
  have hm := mod_eight hr h
  obtain ⟨p,q⟩ := two_primes hr h
  have p3 : ¬ 3 ∣ m := by
    intro hh
    have := (Nat.dvd_prime_two_le p (by decide : 2 ≤ 3)).mp hh
    omega
  have q3 : ¬ 3 ∣ (m+1)/2 := by
    intro hh
    have eq := (Nat.dvd_prime_two_le q (by decide : 2 ≤ 3)).mp hh
    have f : m=5 := by omega
    exact not_five (f ▸ hr)
  omega

/-- The surviving 2-adic exponents of the fourth entry are three and seven. -/
theorem branch_mod_two {m : ℕ} (hr : Run m) (h : m.divisors.card = 2) :
    m % 48 = 37 ∨ m % 768 = 637 := by
  have hm := mod_twenty_four hr h
  obtain ⟨e,u,hu,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n:=m+3) (by omega) 2 (by decide)
  have H := tau_pow_mul (e:=e) Nat.prime_two hu
  have ht : (m+3).divisors.card = 16 := by simpa [h] using hr 3 (by decide)
  rw [←he, ht] at H
  have divides : e+1 ∣ 16 := ⟨u.divisors.card,H⟩
  have bound := Nat.le_of_dvd (by decide : 0 < 16) divides
  have p := (two_primes hr h).1
  have he' : e=0 ∨ e=1 ∨ e=3 ∨ e=7 ∨ e=15 := by
    have : e ≤ 15 := by omega
    interval_cases e <;> first | decide | norm_num at divides
  rcases he' with h0 | h1 | h3 | h7 | h15
  · subst e; norm_num at he; omega
  · subst e; norm_num at he; omega
  · subst e; norm_num at he; omega
  · subst e; norm_num at he; omega
  · subst e
    have uu : u.divisors.card=1 := by omega
    rw [one_of_one uu] at he
    have mm : m=32765 := by norm_num at he; omega
    exact False.elim ((by norm_num : ¬Nat.Prime 32765) (mm ▸ p))

/-- The surviving 3-adic exponents of the third entry are one and three. -/
theorem branch_mod_three {m : ℕ} (hr : Run m) (h : m.divisors.card = 2) :
    m % 9 = 1 ∨ m % 9 = 4 ∨ m % 81 = 25 ∨ m % 81 = 52 := by
  have hm := mod_twenty_four hr h
  obtain ⟨e,u,hu,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n:=m+2) (by omega) 3 (by decide)
  have H := tau_pow_mul (e:=e) Nat.prime_three hu
  have ht : (m+2).divisors.card = 8 := by simpa [h] using hr 2 (by decide)
  rw [←he, ht] at H
  have divides : e+1 ∣ 8 := ⟨u.divisors.card,H⟩
  have bound := Nat.le_of_dvd (by decide : 0 < 8) divides
  have he' : e=0 ∨ e=1 ∨ e=3 ∨ e=7 := by
    have : e ≤ 7 := by omega
    interval_cases e <;> first | decide | norm_num at divides
  rcases he' with h0 | h1 | h3 | h7
  · subst e; norm_num at he; omega
  · subst e; norm_num at he; omega
  · subst e; norm_num at he; omega
  · subst e
    have uu : u.divisors.card=1 := by omega
    rw [one_of_one uu] at he
    have mm : m=2185 := by norm_num at he; omega
    exact False.elim ((by norm_num : ¬Nat.Prime 2185) (mm ▸ (two_primes hr h).1))

/-- A prime square dividing one of the seven entries must divide it to at least the third power. -/
theorem square_implies_cube {m p i : ℕ} (hr : Run m) (h : m.divisors.card = 2)
    (hp : p.Prime) (hi : i < 7) (hs : p^2 ∣ m+i) : p^3 ∣ m+i := by
  obtain ⟨u, he⟩ := hs
  by_contra hcube
  have hu : ¬p ∣ u := by
    rintro ⟨a, rfl⟩
    exact hcube ⟨a, by rw [he]; ring⟩
  have ht := tau_pow_mul (e:=2) hp hu
  rw [←he, hr i hi, h] at ht
  have bad : 3 ∣ 2^i*2 := ⟨_,ht⟩
  interval_cases i <;> norm_num at bad

/-- The largest odd entry has neither 3 nor 5 as a prime factor. -/
theorem last_coprime_thirty {m : ℕ} (hr : Run m) (h : m.divisors.card = 2) :
    (m+6).Coprime 30 := by
  have hm := mod_twenty_four hr h
  have hq := (two_primes hr h).2
  have n5 : ¬5 ∣ m+6 := by
    intro h5
    have hh : 5 ∣ (m+1)/2 := by omega
    have := (Nat.dvd_prime_two_le hq (by decide : 2 ≤ 5)).mp hh
    omega
  have n3 : ¬3 ∣ m+6 := by omega
  have n2 : ¬2 ∣ m+6 := by omega
  have h2 := Nat.prime_two.coprime_iff_not_dvd.mpr n2
  have h3 := Nat.prime_three.coprime_iff_not_dvd.mpr n3
  have h5 := (by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr n5
  exact (h2.mul_left (h3.mul_left h5)).symm

end A340230.PrimeStart


end

section

namespace A340230.FourStart

/-- Once a prime divisor of a number with four divisors is known, its
complement is prime unless the number is the cube of the given prime. -/
theorem four_at_prime {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) (hdiv : p ∣ n)
    (ht : n.divisors.card = 4) : n = p^3 ∨ (n/p).Prime := by
  let e := padicValNat p n
  let r := n.divMaxPow p
  have hmul : p^e*r = n := Nat.pow_padicValNat_mul_divMaxPow _ _
  have hnR : ¬p ∣ r := Nat.not_dvd_divMaxPow hp.one_lt hn
  have hcop := (hp.coprime_iff_not_dvd.mpr hnR).pow_left e
  have hv : (e+1)*r.divisors.card = 4 := by
    rw [← ht, ← hmul, hcop.card_divisors_mul, Nat.divisors_prime_pow hp]; simp
  have he : 1 ≤ e := (Nat.pow_dvd_iff_le_padicValNat hp.ne_one hn).mp (by simpa using hdiv)
  have hde : e+1 ∣ 4 := ⟨r.divisors.card, hv.symm⟩
  have hle := Nat.le_of_dvd (by decide : 0 < 4) hde
  have he3 : e ≤ 3 := by omega
  have hcases : e = 1 ∨ e = 3 := by
    interval_cases e <;> first | decide | norm_num at hde
  rcases hcases with h1 | h3
  · right
    have ht' : r.divisors.card = 2 := by rw [h1] at hv; omega
    have hpn : p*r = n := by simpa [h1] using hmul
    rw [← hpn, Nat.mul_div_cancel_left _ hp.pos]
    exact PrimeStart.prime_of_two ht'
  · left
    have ht' : r.divisors.card = 1 := by rw [h3] at hv; omega
    simpa [h3, (Nat.divisors_card_eq_one_iff r).mp ht'] using hmul.symm

theorem first_two {m : ℕ} (h : ∀ i < 7, (m+i).divisors.card = 2^i*4) :
    m%8 = 5 ∧ m.divisors.card = 4 ∧ ((m+1)/2).divisors.card = 4 := by
  have h8 : m%8 = 5 := by
    by_contra hh
    have := AnchorClasses.three_dvd_tau_start hh h
    omega
  have ho : ¬2 ∣ (m+1)/2 := by omega
  have hc : Nat.Coprime 2 ((m+1)/2) := Nat.prime_two.coprime_iff_not_dvd.mpr ho
  have heq : 2*((m+1)/2) = m+1 := by omega
  have hmul := hc.card_divisors_mul
  rw [heq, h 1 (by decide), show (2:ℕ).divisors.card = 2 by decide] at hmul
  exact ⟨h8, by simpa using h 0 (by decide), by omega⟩

/-- About three quarters of the admissible anchors in this class are multiples
of 15. Both complementary factors in the first two entries must then be prime. -/
theorem anchor_fifteen {m : ℕ} (h15 : 15 ∣ m+6)
    (h : ∀ i < 7, (m+i).divisors.card = 2^i*4) :
    m%120 = 69 ∧ (m/3).Prime ∧ ((m+1)/10).Prime := by
  obtain ⟨h8,h0,h1⟩ := first_two h
  have hm : m % 120 = 69 := by omega
  have h3 := four_at_prime Nat.prime_three (by omega : m≠0) (by omega) h0
  have h5 := four_at_prime (by decide : Nat.Prime 5) (by omega : (m+1)/2≠0) (by omega) h1
  have h5q : ((m+1)/2)/5=(m+1)/10 := by omega
  rw [h5q] at h5
  norm_num at h3 h5
  exact ⟨hm, h3.resolve_left (by omega), h5.resolve_left (by omega)⟩

/-- A test with a finite product of small primes. If a divisor of the product
occurs in n, test whether its complementary prime could avoid the product. -/
def semiprimeTrial (cut mask n : ℕ) : Bool :=
  let g := n.gcd mask
  if g == 1 then true else
    let p := g.minFac
    n == p^3 || n/p ≤ cut || (n/p).gcd mask == 1

theorem semiprimeTrial_sound {cut mask n : ℕ} (hn : n ≠ 0) (ht : n.divisors.card = 4)
    (hmask : ∀ a, Nat.Prime a → a ∣ mask → a ≤ cut) : semiprimeTrial cut mask n = true := by
  let g := n.gcd mask
  by_cases hg : g = 1
  · simp [semiprimeTrial, ← show g = n.gcd mask from rfl, hg]
  have hp : g.minFac.Prime := Nat.minFac_prime hg
  have hd : g.minFac ∣ n := (Nat.minFac_dvd g).trans (Nat.gcd_dvd_left _ _)
  change (if g == 1 then true else n == g.minFac^3 || n/g.minFac ≤ cut ||
      (n/g.minFac).gcd mask == 1) = true
  simp only [beq_iff_eq, if_neg hg, Bool.or_eq_true, decide_eq_true_eq]
  rcases four_at_prime hp hn hd ht with hc | hpr
  · exact Or.inl (Or.inl hc)
  ·
    by_cases small : n/g.minFac ≤ cut
    · exact Or.inl (Or.inr small)
    · right
      exact hpr.coprime_iff_not_dvd.mpr fun hdiv => small (hmask _ hpr hdiv)

end A340230.FourStart
end

section

namespace A340230.StripCounts

/-- Divide out a small prime one copy at a time. The fallback makes the
operation exact even on inputs larger than the finite certification range. -/
def stripPow (p : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, n => p.maxPowDvdDiv n
  | k+1, n =>
    if n % p = 0 then
      let er := stripPow p k (n/p)
      (er.1+1, er.2)
    else (0,n)

theorem stripPow_eq (p k n : ℕ) (hp : 1 < p) (hn : n ≠ 0) :
    stripPow p k n = p.maxPowDvdDiv n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    by_cases hd : n%p=0
    · have d : p∣n := Nat.dvd_of_mod_eq_zero hd
      have eq := Nat.mul_div_cancel' d
      have nz : n/p ≠ 0 := fun h => hn (by simpa [h] using eq.symm)
      rw [stripPow,if_pos hd,ih _ nz]
      exact (eq ▸ Nat.maxPowDvdDiv_base_mul hp nz).symm
    · rw [stripPow,if_neg hd,Nat.maxPowDvdDiv_of_not_dvd (fun dv => hd (Nat.mod_eq_zero_of_dvd dv))]

/-- At each prime, the divisor-count factor must divide the advertised count. -/
def stripList : List ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | [], n, t => some (n,t)
  | p::ps, n, t =>
    let er := stripPow p 48 n
    if t % (er.1+1) = 0 then stripList ps er.2 (t/(er.1+1)) else none

def strip (n t : ℕ) : Option (ℕ × ℕ) := stripList [2,3,5,7] n t

theorem stripList_sound (ps : List ℕ) (n t : ℕ)
    (primes : ∀ p ∈ ps, Nat.Prime p) (hn : n ≠ 0) (ht : n.divisors.card=t) :
    ∃ r t', stripList ps n t = some (r,t') ∧ 0<r ∧ r.divisors.card=t' ∧
      r∣n ∧ ∀ p∈ps, ¬p∣r := by
  induction ps generalizing n t with
  | nil => exact ⟨n,t,rfl,Nat.pos_of_ne_zero hn,ht,dvd_rfl,by simp⟩
  | cons p ps ih =>
    have hp := primes p (by simp)
    let e := padicValNat p n
    let u := n.divMaxPow p
    have hprod : p^e*u = n := Nat.pow_padicValNat_mul_divMaxPow p n
    have ud : u∣n := hprod ▸ dvd_mul_left u _
    have un : u ≠ 0 := fun h => hn (by simpa [h] using hprod.symm)
    have pu : ¬p∣u := Nat.not_dvd_divMaxPow hp.one_lt hn
    have hfactor : (e+1)*u.divisors.card=t := by
      rw [←ht,←hprod,((hp.coprime_iff_not_dvd.mpr pu).pow_left e).card_divisors_mul,
        Nat.divisors_prime_pow hp]
      simp
    have hmod : t % (e+1) = 0 := Nat.mod_eq_zero_of_dvd ⟨_,hfactor.symm⟩
    have hcard : u.divisors.card=t/(e+1) := by
      rw [←hfactor,Nat.mul_div_cancel_left _ (by omega)]
    obtain ⟨r,t',ok,rpos,rt,ru,exclude⟩ := ih u (t/(e+1)) (fun q h => primes q (by simp [h])) un hcard
    refine ⟨r,t',?_,rpos,rt,ru.trans ud,?_⟩
    · simp only [stripList,stripPow_eq p 48 n hp.one_lt hn]
      change (if t%(e+1)=0 then stripList ps u (t/(e+1)) else none)=_
      rwa [if_pos hmod]
    · intro q hq hd
      rcases List.mem_cons.mp hq with rfl | hmem
      · exact pu (hd.trans ru)
      · exact exclude q hmem hd

/-- An exact initial divisor count always survives peeling, and the remaining
integer has no prime divisor below eleven. -/
theorem strip_sound {n t : ℕ} (hn : n≠0) (ht : n.divisors.card=t) :
    ∃ r t', strip n t=some (r,t') ∧ 0<r ∧ r.divisors.card=t' ∧
      (∀ p : ℕ, p.Prime → p∣r → 11≤p) := by
  have primes : ∀ p∈([2,3,5,7] : List ℕ), Nat.Prime p := by decide
  obtain ⟨r,t',h,hr,hc,_,excluded⟩ := stripList_sound _ n t primes hn ht
  refine ⟨r,t',h,hr,hc,?_⟩
  intro p hp hd
  by_contra! small
  have cases : ∀ q : Fin 11, q.val.Prime → q.val ∈ ([2,3,5,7] : List ℕ) := by decide
  exact excluded p (cases ⟨p,small⟩ hp) hd

end A340230.StripCounts
end

section

namespace A340230

/-- The factorization tree indexed by its exact divisor count. Its prime factors increase. -/
inductive DivisorChain : ℕ → ℕ → ℕ → Prop
  | one (lo : ℕ) : DivisorChain lo 1 1
  | step {lo p e t u : ℕ} (prime : p.Prime) (lower : lo ≤ p) (positive : 0 < e)
      (tail : DivisorChain (p+1) t u) :
      DivisorChain lo ((e+1)*t) (p^e*u)

/-- Peeling the entire power of the least prime gives every integer an entry in the tree. -/
theorem divisorChain_of_pos (n lo : ℕ) (hn : n ≠ 0)
    (rough : ∀ p : ℕ, p.Prime → p ∣ n → lo ≤ p) : DivisorChain lo n.divisors.card n := by
  induction n using Nat.strong_induction_on generalizing lo with
  | h n ih =>
    by_cases h1 : n=1
    · subst n
      simpa using DivisorChain.one lo
    let p := n.minFac
    let e := n.factorization p
    let u := n / p^e
    have hp : p.Prime := Nat.minFac_prime h1
    have hpn : p ∣ n := Nat.minFac_dvd n
    have he : 0 < e := hp.factorization_pos_of_dvd hn hpn
    have hu : 0 < u := Nat.ordCompl_pos p hn
    have hnot : ¬p ∣ u := Nat.not_dvd_ordCompl hp hn
    have hm : p^e*u = n := Nat.ordProj_mul_ordCompl_eq_self n p
    have ht : n.divisors.card = (e+1)*u.divisors.card := by
      conv_lhs => rw [←hm]
      rw [((Nat.coprime_ordCompl hp hn).pow_left e).card_divisors_mul, Nat.divisors_prime_pow hp]
      simp [u,e]
    have hlt : u < n := by
      rw [←hm]
      have big : 1 < p^e := hp.one_lt.trans_le (Nat.le_self_pow he.ne' p)
      simpa using Nat.mul_lt_mul_of_pos_right big hu
    have htail (q : ℕ) (hq : q.Prime) (hd : q ∣ u) : p+1 ≤ q := by
      have le : p ≤ q := Nat.minFac_le_of_dvd hq.two_le (hd.trans (Nat.ordCompl_dvd n p))
      have ne : q ≠ p := by rintro rfl; exact hnot hd
      omega
    have c := DivisorChain.step hp (rough p hp hpn) he (ih u hlt (p+1) hu.ne' htail)
    rwa [←ht,hm] at c

/-- A single bound serves arbitrary multiplicative partitions, including 3 times a power of 2. -/
theorem DivisorChain.exponent_bound {lo t n : ℕ} (c : DivisorChain lo t n) :
    ∃ s : ℕ, t ≤ 2^s ∧ lo^s ≤ n := by
  induction c with
  | one => exact ⟨0,by simp,by simp⟩
  | @step lo p e t u hp hlo he tail ih =>
    obtain ⟨s,hd,hs⟩ := ih
    refine ⟨e+s,?_,?_⟩
    · rw [pow_add]
      exact Nat.mul_le_mul Nat.lt_two_pow_self hd
    · rw [pow_add]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left hlo _)
        ((Nat.pow_le_pow_left (by omega : lo ≤ p+1) _).trans hs)

/-- To demand h prime factors it suffices that h-1 factors could not supply t divisors. -/
theorem DivisorChain.rough_power {lo t n h : ℕ} (c : DivisorChain lo t n) (positive : 0 < lo)
    (needed : h = 0 ∨ 2^(h-1) < t) : lo^h ≤ n := by
  obtain ⟨s,ht,hn⟩ := c.exponent_bound
  have hle : h ≤ s := by
    rcases needed with h0 | hneed
    · omega
    · by_contra! hbad
      have rev := Nat.pow_le_pow_right (by decide : 0 < 2) (show s ≤ h-1 by omega)
      omega
  exact (Nat.pow_le_pow_right positive hle).trans hn

/-- A prime divisor of the divisor count forces a prime power in the integer. -/
theorem DivisorChain.forced_power {ℓ lo t n : ℕ} (hℓ : ℓ.Prime) (chain : DivisorChain lo t n)
    (hd : ℓ ∣ t) : ∃ p, p.Prime ∧ p^(ℓ-1) ∣ n := by
  induction chain with
  | one => exact False.elim (hℓ.not_dvd_one hd)
  | @step lo p e t r hp hlo he tail ih =>
    rcases hℓ.dvd_mul.mp hd with h | h
    · have lb := Nat.le_of_dvd (by omega : 0 < e+1) h
      exact ⟨p, hp, dvd_mul_of_dvd_left (pow_dvd_pow p (by omega : ℓ-1 ≤ e)) r⟩
    · obtain ⟨p, hp, hw⟩ := ih h
      exact ⟨p, hp, dvd_mul_of_dvd_right hw _⟩

end A340230
end

section

namespace A340230.PrimePower

/-- The successive distinct prime powers of an integer with 2^k divisors. -/
inductive Chain : ℕ → ℕ → ℕ → Prop
  | one (lo : ℕ) : Chain lo 0 1
  | step {lo p k v u : ℕ} (hp : p.Prime) (hlo : lo ≤ p) (hv : 0 < v)
      (tail : Chain (p+1) k u) :
      Chain lo (v+k) (p ^ (2^v-1) * u)

private theorem eq_one_of_card_one {n : ℕ} (hn : n ≠ 0) (h : n.divisors.card = 1) : n = 1 := by
  by_contra hh
  have hs : ({1,n} : Finset ℕ) ⊆ n.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [Nat.mem_divisors, hn]
  have bound := Finset.card_le_card hs
  simp [Ne.symm hh, h] at bound

/-- Every integer in the specified divisor-count class is represented. -/
theorem chain_of_tau (k n lo : ℕ) (hn : n ≠ 0) (ht : n.divisors.card = 2^k)
    (rough : ∀ p : ℕ, p.Prime → p ∣ n → lo ≤ p) : Chain lo k n := by
  induction k using Nat.strong_induction_on generalizing n lo with
  | h k ih =>
    by_cases hk : k = 0
    · subst k
      have h1 := eq_one_of_card_one hn (by simpa using ht)
      subst n
      exact .one lo
    have hn1 : n ≠ 1 := by
      rintro rfl
      simp at ht
      exact hk (Nat.pow_right_injective (by decide : 2 ≤ 2) (by simpa using ht.symm : 2^k = 2^0))
    let p := n.minFac
    let e := n.factorization p
    let u := n / p^e
    have hp : p.Prime := Nat.minFac_prime hn1
    have hpn : p ∣ n := Nat.minFac_dvd n
    have he : 0 < e := hp.factorization_pos_of_dvd hn hpn
    have hu : 0 < u := Nat.ordCompl_pos p hn
    have hnot : ¬ p ∣ u := Nat.not_dvd_ordCompl hp hn
    have hm : p ^ e * u = n := Nat.ordProj_mul_ordCompl_eq_self n p
    have htau : n.divisors.card = (e+1)*u.divisors.card := by
      conv_lhs => rw [← hm]
      rw [((Nat.coprime_ordCompl hp hn).pow_left e).card_divisors_mul, Nat.divisors_prime_pow hp]
      simp [u,e]
    have hd : e+1 ∣ 2^k := ⟨u.divisors.card, ht.symm.trans htau⟩
    obtain ⟨v,hvk,hv⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
    have hvpos : 0 < v := by
      by_contra! h
      have : v = 0 := by omega
      simp [this] at hv
      omega
    have hchild : u.divisors.card = 2^(k-v) := by
      rw [← Nat.pow_div hvk (by decide : 0 < 2), ← ht, htau, hv,
        Nat.mul_div_cancel_left _ (by positivity)]
    have hrough (q : ℕ) (hq : q.Prime) (hqu : q ∣ u) : p+1 ≤ q := by
      have hl : p ≤ q := Nat.minFac_le_of_dvd hq.two_le (hqu.trans (Nat.ordCompl_dvd n p))
      have hne : q ≠ p := by rintro rfl; exact hnot hqu
      omega
    have tail := ih (k-v) (by omega) u (p+1) hu.ne' hchild hrough
    have chain := Chain.step hp (rough p hp hpn) hvpos tail
    have hk' : v + (k-v) = k := by omega
    have he' : 2^v-1 = e := by omega
    rwa [hk', he', hm] at chain

/-- The exponent sum gives a cheap safe stop in every prime loop. -/
theorem Chain.pow_le {lo k n : ℕ} (c : Chain lo k n) : lo^k ≤ n := by
  induction c with
  | one => simp
  | @step lo p k v u hp hlo hv tail ih =>
    have he : v ≤ 2^v-1 := by have := Nat.lt_two_pow_self (n:=v); omega
    calc
      lo^(v+k) = lo^v * lo^k := by rw [pow_add]
      _ ≤ p^(2^v-1) * (p+1)^k := Nat.mul_le_mul
        ((Nat.pow_le_pow_left hlo _).trans (Nat.pow_le_pow_right hp.pos he))
        (Nat.pow_le_pow_left (by omega) _)
      _ ≤ _ := Nat.mul_le_mul_left _ ih

theorem Chain.zero {lo n : ℕ} (c : Chain lo 0 n) : n = 1 := by
  generalize hk : 0 = k at c
  cases c with
  | one => rfl
  | step hp hlo hv tail => omega

private theorem odd_power_unit {p v : ℕ} (hp : p.Prime) (hlo : 7 ≤ p) (hv : 0 < v) :
    p^(2^v-1) ≡ p [MOD 24] := by
  have hh (q : ℕ) (hq : 2 ≤ q) (hq' : q < p) : p % q ≠ 0 := by
    intro h
    have := (Nat.dvd_prime_two_le hp hq).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  have tab : ∀ s : Fin 24, s.val%2 ≠ 0 → s.val%3 ≠ 0 → s.val^2 % 24 = 1 := by decide +kernel
  have a := tab ⟨p%24, Nat.mod_lt p (by decide)⟩
  have h2 : (p%24)%2 ≠ 0 := by rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 24)]; exact hh 2 (by decide) (by omega)
  have h3 : (p%24)%3 ≠ 0 := by rw [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 24)]; exact hh 3 (by decide) (by omega)
  have hs : p^2 ≡ 1 [MOD 24] := by
    change p^2 % 24 = 1
    rw [Nat.pow_mod]
    exact a h2 h3
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hv)
  have hpos : 0 < 2^v := by positivity
  have e : 2^(v+1)-1 = 2*(2^v-1)+1 := by rw [pow_succ]; omega
  rw [e, pow_succ, pow_mul]
  simpa using (hs.pow (2^v-1)).mul (Nat.ModEq.refl p)

/-- With an odd-prime terminal power, the target residue determines its prime residue. -/
theorem terminal_residue {base p v : ℕ} (hp : p.Prime) (hlo : 7 ≤ p) (hv : 0 < v)
    (hm : (base*p^(2^v-1)) % 24 = 19) : p % 24 = (19*(base%24))%24 := by
  have he := (Nat.ModEq.refl base).mul (odd_power_unit hp hlo hv)
  have h : (base*p)%24 = 19 := Eq.trans (show (base*p)%24 = _ from he.symm) hm
  have tab : ∀ a r : Fin 24, (a.val*r.val)%24 = 19 → r.val = (19*a.val)%24 := by decide +kernel
  apply tab ⟨base%24,Nat.mod_lt _ (by decide)⟩ ⟨p%24,Nat.mod_lt _ (by decide)⟩
  simpa only [← Nat.mul_mod] using h

/-- Walk an arithmetic progression, stopping as soon as its power exceeds the cap. -/
def scan (visit : ℕ → Bool) (cap exp step : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel+1, start =>
    if start^exp ≤ cap then visit start && scan visit cap exp step fuel (start+step) else true

theorem scan_mem (visit : ℕ → Bool) (cap exp step fuel start j : ℕ)
    (hh : scan visit cap exp step fuel start = true) (hj : j < fuel)
    (hu : (start+j*step)^exp ≤ cap) : visit (start+j*step) = true := by
  induction fuel generalizing start j with
  | zero => omega
  | succ fuel ih =>
    have hs : start^exp ≤ cap := (Nat.pow_le_pow_left (Nat.le_add_right _ _) _).trans hu
    simp only [scan, if_pos hs, Bool.and_eq_true] at hh
    cases j with
    | zero => simpa using hh.1
    | succ j =>
      have eq : start+(j+1)*step = (start+step)+j*step := by ring
      rw [eq] at hu ⊢
      exact ih _ j hh.2 (by omega) hu

/-- Check one possible contribution v to the binary logarithm of the divisor count. -/
def inspect (bound : ℕ) (primeOK reject : ℕ → Bool) (recur : ℕ → ℕ → ℕ → Bool)
    (k lo base v : ℕ) : Bool :=
  let ex := 2^v-1
  let remaining := k-v
  let cap := bound/base
  if remaining = 0 then
    let strt := (lo/24)*24 + (19*(base%24))%24
    scan (fun p => decide (p < lo) || !primeOK p || reject (base*p^ex)) cap ex 24 (bound+1) strt
  else
    scan (fun p => !primeOK p || recur remaining (p+1) (base*p^ex))
      cap (ex+remaining) 1 (bound+1) lo

/-- The initial depth is k. Each recursive factor consumes at least one unit. -/
def verify (bound : ℕ) (primeOK reject : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, base => reject base
  | depth+1, k, lo, base =>
    if k = 0 then reject base
    else (List.range k).all fun j => inspect bound primeOK reject
      (verify bound primeOK reject depth) k lo base (j+1)

theorem verify_sound (bound : ℕ) (primeOK reject : ℕ → Bool)
    (prime_ok : ∀ p : ℕ, p.Prime → primeOK p = true) (depth k lo base n : ℕ)
    (hd : k ≤ depth) (hlo : 7 ≤ lo) (hb : 0 < base) (c : Chain lo k n)
    (hbound : base*n ≤ bound) (hmod : (base*n)%24 = 19)
    (checked : verify bound primeOK reject depth k lo base = true) : reject (base*n) = true := by
  induction depth generalizing k lo base n with
  | zero =>
    have hk : k = 0 := by omega
    subst k
    simpa [c.zero,verify] using checked
  | succ depth ih =>
    cases c with
    | one => simpa [verify] using checked
    | @step lo p k v u hp hlp hv tail =>
      have ht : v+k ≠ 0 := by omega
      simp only [verify,if_neg ht,List.all_eq_true,List.mem_range] at checked
      have jlt : v-1 < v+k := by omega
      have hi := checked (v-1) jlt
      rw [show v-1+1 = v by omega] at hi
      let e := 2^v-1
      have he : 0 < e := by
        change 0 < 2^v-1
        have := Nat.lt_two_pow_self (n:=v)
        omega
      have hlower : p^k ≤ u :=
        (Nat.pow_le_pow_left (by omega : p ≤ p+1) k).trans tail.pow_le
      have hcap : p^(e+k) ≤ bound/base := by
        apply (Nat.le_div_iff_mul_le hb).mpr
        rw [pow_add, Nat.mul_comm _ base]
        exact (Nat.mul_le_mul_left base (Nat.mul_le_mul_left _ hlower)).trans hbound
      have pbound : p ≤ bound := (Nat.le_self_pow (by omega : e+k ≠ 0) p).trans
        (hcap.trans (Nat.div_le_self _ _))
      have hrem : v+k-v = k := by omega
      by_cases hk : k=0
      · subst k
        have hu := tail.zero
        subst u
        simp only [Nat.mul_one] at hmod hbound ⊢
        have hr := terminal_residue hp (hlo.trans hlp) hv hmod
        let start := lo/24*24+(19*(base%24))%24
        let j := p/24-lo/24
        have hidx : start+j*24 = p := by
          dsimp [start,j]
          omega
        have hj : j < bound+1 := by dsimp [j]; omega
        simp only [inspect,hrem,ite_true] at hi
        have hh := scan_mem _ _ _ _ _ start j hi hj
          (by simpa only [hidx,Nat.add_zero] using hcap)
        rw [hidx] at hh
        simpa [not_lt.mpr hlp,prime_ok p hp,e] using hh
      · simp only [inspect,hrem,if_neg hk] at hi
        have hidx : lo+(p-lo)*1=p := by omega
        have hh := scan_mem _ _ _ _ _ lo (p-lo) hi (by omega)
          (by simpa only [hidx] using hcap)
        rw [hidx] at hh
        simp only [prime_ok p hp,Bool.not_true,Bool.false_or] at hh
        have hnext :=  ih k (p+1) (base*p^e) u (by omega) (by omega) (Nat.mul_pos hb (pow_pos hp.pos _)) tail
          (by simpa only [Nat.mul_assoc] using hbound) (by simpa only [Nat.mul_assoc] using hmod) hh
        simpa only [Nat.mul_assoc] using hnext

/-- Reduce the prime-start branch to one reflected enumeration and a rejection rule. -/
theorem prime_start_bound (primeOK reject : ℕ → Bool)
    (prime_ok : ∀ p : ℕ, p.Prime → primeOK p = true)
    (checked : verify 213536830506 primeOK reject 7 7 7 1 = true)
    (reject_sound : ∀ m : ℕ, m < 213536830501 → m.Prime → m % 24 = 13 → ((m+1)/2).Prime →
      (m+6).Coprime 30 → (∀ i : ℕ, i < 7 →
        (m+i).divisors.card = 2^i*m.divisors.card) → reject (m+6) = false)
    (m : ℕ) (hp : m.Prime) (hres : m%24=13) (hh : ((m+1)/2).Prime)
    (hc : (m+6).Coprime 30)
    (hrun : ∀ i : ℕ, i < 7 → (m+i).divisors.card = 2^i*m.divisors.card) :
    213536830501 ≤ m := by
  by_contra! small
  have ht : m.divisors.card = 2 := by simp [hp.divisors, ne_of_lt hp.one_lt]
  have htq : (m+6).divisors.card = 2^7 := by
    simpa [ht] using hrun 6 (by decide)
  have rough (p : ℕ) (hprime : p.Prime) (hd : p ∣ m+6) : 7 ≤ p := by
    by_contra! h
    have hh30 : p ∣ 30 := by
      interval_cases p <;> first | decide | norm_num at hprime
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hprime,hd,hh30⟩) hc
  have rep := chain_of_tau 7 (m+6) 7 (by omega) htq rough
  have yes := verify_sound 213536830506 primeOK reject prime_ok 7 7 7 1 (m+6)
    (by decide) (by decide) (by decide) rep (by omega) (by omega) checked
  simp [reject_sound m small hp hres hh hc hrun] at yes

end A340230.PrimePower
end

section

namespace A340230.ExactEnumeration

open PrimePower (scan scan_mem)

/-- Possible factors e+1 consumed from the divisor count when peeling p^e. -/
def divisorChoices (t : ℕ) : List ℕ :=
  (List.range (t+1)).filter fun d => decide (2 ≤ d) && t % d == 0

theorem mem_divisorChoices (d u : ℕ) (hd : 2 ≤ d) (hu : 0 < u) :
    d ∈ divisorChoices (d*u) := by
  apply List.mem_filter.mpr
  have h := Nat.mul_le_mul_left d hu
  refine ⟨List.mem_range.mpr (by omega), ?_⟩
  simp [hd]

/-- Number of prime factors forced by a divisor count t. -/
def needed (t : ℕ) : ℕ := if t ≤ 1 then 0 else (t-1).log2 + 1

theorem needed_bound (t : ℕ) : needed t=0 ∨ 2^(needed t-1)<t := by
  by_cases h : t ≤ 1
  · simp [needed,h]
  · right
    simp only [needed,if_neg h,Nat.add_sub_cancel]
    have := Nat.log2_self_le (show t-1 ≠ 0 by omega)
    omega

private theorem count_pos {lo t n : ℕ} (c : DivisorChain lo t n) : 0 < t := by
  induction c with
  | one => decide
  | step hp hlo he tail ih => exact Nat.mul_pos (by omega) ih

private theorem one_tail {lo t n : ℕ} (c : DivisorChain lo t n) (ht : t=1) : n=1 := by
  cases c with
  | one => rfl
  | @step lo p e t u hp hl he tail =>
    have h := Nat.mul_le_mul_left (e+1) (count_pos tail)
    have : e+1 ≤ (e+1)*t := by simpa using h
    omega

/-- The caller can supply an over-approximation of divisor choices and terminal
prime residue classes. Their completeness is a hypothesis of the soundness theorem. -/
def inspect (bound modulus : ℕ) (primes reject : ℕ → Bool)
    (residues : ℕ → ℕ → List ℕ) (recur : ℕ → ℕ → ℕ → Bool)
    (t lo base d : ℕ) : Bool :=
  let e := d-1
  let rest := t/d
  if rest=1 then
    (residues base e).all fun r =>
      scan (fun p => decide (p<lo) || !primes p || reject (base*p^e))
        (bound/base) e modulus (bound+1) (lo/modulus*modulus+r)
  else
    scan (fun p => !primes p || recur rest (p+1) (base*p^e))
      (bound/base) (e+needed rest) 1 (bound+1) lo

def verify (bound modulus : ℕ) (primes reject : ℕ → Bool) (choices : ℕ → List ℕ)
    (residues : ℕ → ℕ → List ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, t, _, base => decide (t=1) && reject base
  | depth+1, t, lo, base =>
    if t=1 then reject base else (choices t).all fun d =>
      inspect bound modulus primes reject residues
        (verify bound modulus primes reject choices residues depth) t lo base d

theorem verify_sound (bound modulus minPrime : ℕ) (primes reject : ℕ → Bool)
    (choices : ℕ → List ℕ) (residues : ℕ → ℕ → List ℕ) (allowed : ℕ → Prop)
    (choice_ok : ∀ d u : ℕ, 2≤d → 0<u → d ∈ choices (d*u))
    (residue_ok : ∀ base p e : ℕ, minPrime≤p → p.Prime → 0<e →
      allowed (base*p^e) → p%modulus ∈ residues base e)
    (depth lo t n base : ℕ) (hb : 0<base) (hlo : minPrime≤lo)
    (prime_ok : ∀ p : ℕ, p.Prime → p ∣ n → primes p=true)
    (c : DivisorChain lo t n) (hbound : base*n≤bound) (hallow : allowed (base*n))
    (checked : verify bound modulus primes reject choices residues depth t lo base=true) :
    reject (base*n)=true := by
  induction depth generalizing lo t n base with
  | zero =>
    simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at checked
    simpa [one_tail c checked.1] using checked.2
  | succ depth ih =>
    cases c with
    | one => simpa [verify] using checked
    | @step lo p e t u hp hlp he tail =>
      have pd : p ∣ p^e*u := dvd_mul_of_dvd_left (dvd_pow_self p he.ne') _
      have pok := prime_ok p hp pd
      have qok (q : ℕ) (hq : q.Prime) (hd : q ∣ u) : primes q=true :=
        prime_ok q hq (dvd_mul_of_dvd_right hd _)
      have hpos := count_pos tail
      have hne : (e+1)*t ≠ 1 := by
        have h := Nat.mul_le_mul_left (e+1) hpos
        simp only [Nat.mul_one] at h
        omega
      simp only [verify,if_neg hne,List.all_eq_true] at checked
      have choice := checked (e+1) (choice_ok (e+1) t (by omega) hpos)
      have rest : ((e+1)*t)/(e+1)=t := Nat.mul_div_cancel_left _ (by omega)
      have pover : p^(needed t) ≤ u := (Nat.pow_le_pow_left (by omega : p≤p+1) _).trans
        (tail.rough_power (by omega) (needed_bound t))
      have cap : p^(e+needed t) ≤ bound/base := by
        apply (Nat.le_div_iff_mul_le hb).mpr
        rw [pow_add,Nat.mul_comm _ base]
        exact (Nat.mul_le_mul_left base (Nat.mul_le_mul_left _ pover)).trans hbound
      have pb : p ≤ bound := (Nat.le_self_pow (by omega : e+needed t ≠ 0) p).trans
        (cap.trans (Nat.div_le_self _ _))
      by_cases ht : t=1
      · have hu := one_tail tail ht
        subst u
        simp only [Nat.mul_one] at hallow hbound ⊢
        simp only [inspect,rest,Nat.add_sub_cancel] at choice
        rw [if_pos ht, List.all_eq_true] at choice
        have hrow := choice (p%modulus) (residue_ok base p e (hlo.trans hlp) hp he hallow)
        let j := p/modulus-lo/modulus
        let s := lo/modulus*modulus+p%modulus
        have hd : lo/modulus ≤ p/modulus := Nat.div_le_div_right hlp
        have hsum : lo/modulus + j = p/modulus := by dsimp [j]; omega
        have idx : s+j*modulus=p := by
          calc
            _ = p%modulus+(lo/modulus+j)*modulus := by dsimp [s]; ring
            _ = p := by rw [hsum,Nat.mul_comm (p/modulus),Nat.mod_add_div]
        have jbound : j < bound+1 := Nat.lt_succ_of_le
          (((Nat.sub_le (p/modulus) (lo/modulus)).trans (Nat.div_le_self p modulus)).trans pb)
        have hpbound : p^e ≤ bound/base := (Nat.le_div_iff_mul_le hb).mpr (by simpa [Nat.mul_comm] using hbound)
        have hh := scan_mem _ _ _ _ _ s j hrow jbound (by rwa [idx])
        rw [idx] at hh
        simpa [not_lt.mpr hlp,pok] using hh
      · simp only [inspect,rest,if_neg ht,Nat.add_sub_cancel] at choice
        have idx : lo+(p-lo)*1=p := by omega
        have hh := scan_mem _ _ _ _ _ lo (p-lo) choice (by omega) (by rwa [idx])
        rw [idx] at hh
        simp only [pok,Bool.not_true,Bool.false_or] at hh
        have next := ih (p+1) t u (base*p^e) (Nat.mul_pos hb (pow_pos hp.pos _)) (by omega)
          qok tail (by simpa [Nat.mul_assoc] using hbound) (by simpa [Nat.mul_assoc] using hallow) hh
        simpa [Nat.mul_assoc] using next

end A340230.ExactEnumeration
end

section

namespace A340230.FourSieve

open ExactEnumeration

/-- Repeatedly strip a small prime from the input, updating its required divisor count.
A cofactor avoiding the entire primorial has a lower bound for each remaining prime. -/
def viable (lo mask : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | fuel+1, n, t =>
    if t=1 then n==1 else
      let g := n.gcd mask
      if g=1 then decide (lo^needed t ≤ n) else
        let er := StripCounts.stripPow g.minFac 14 n
        t%(er.1+1)==0 && viable lo mask fuel er.2 (t/(er.1+1))

theorem viable_sound {lo mask : ℕ} (lo_pos : 0<lo)
    (covers : ∀ p, Nat.Prime p → p<lo → p∣mask)
    (fuel n t : ℕ) (hn : n≠0) (ht : n.divisors.card=t) : viable lo mask fuel n t=true := by
  induction fuel generalizing n t with
  | zero => rfl
  | succ fuel ih =>
    by_cases h1 : t=1
    · have e := (Nat.divisors_card_eq_one_iff n).mp (ht.trans h1)
      simp [viable,h1,e]
    by_cases hg : n.gcd mask=1
    · have rough (p : ℕ) (hp : p.Prime) (hd : p∣n) : lo≤p := by
        by_contra! small
        have hdiv := Nat.dvd_gcd hd (covers p hp small)
        rw [hg] at hdiv
        exact hp.not_dvd_one hdiv
      have chain := divisorChain_of_pos n lo hn rough
      have lower := chain.rough_power lo_pos (needed_bound _)
      rw [ht] at lower
      simp [viable,h1,hg,lower]
    · let p := (n.gcd mask).minFac
      have hp : p.Prime := Nat.minFac_prime hg
      let e := padicValNat p n
      let u := n.divMaxPow p
      have hm : p^e*u=n := Nat.pow_padicValNat_mul_divMaxPow _ _
      have hu : u≠0 := fun h => hn (by simpa [h] using hm.symm)
      have cop := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_divMaxPow hp.one_lt hn)).pow_left e
      have factor : (e+1)*u.divisors.card=t := by
        rw [←ht,←hm,cop.card_divisors_mul,Nat.divisors_prime_pow hp]; simp [u]
      have div : t%(e+1)=0 := Nat.mod_eq_zero_of_dvd ⟨_,factor.symm⟩
      have rest : u.divisors.card = t/(e+1) := by rw [←factor,Nat.mul_div_cancel_left _ (by omega)]
      have recurse := ih u (t/(e+1)) hu rest
      simpa only [viable,if_neg h1,if_neg hg,←show p=(n.gcd mask).minFac from rfl,
        StripCounts.stripPow_eq p 14 n hp.one_lt hn, ←show e=(p.maxPowDvdDiv n).1 from rfl,
        ←show u=(p.maxPowDvdDiv n).2 from rfl,div,beq_self_eq_true,Bool.true_and] using recurse

end A340230.FourSieve
end

section

namespace A340230.FourTriple

/-- Split off both the maximal prime power and its divisor-count contribution. -/
private theorem peel {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    p^(padicValNat p n) * n.divMaxPow p = n ∧ ¬p ∣ n.divMaxPow p ∧
    (padicValNat p n + 1) * (n.divMaxPow p).divisors.card = n.divisors.card := by
  have hm := Nat.pow_padicValNat_mul_divMaxPow p n
  have hnd := Nat.not_dvd_divMaxPow hp.one_lt hn
  have hc := (hp.coprime_iff_not_dvd.mpr hnd).pow_left (padicValNat p n)
  refine ⟨hm, hnd, ?_⟩
  have eq := hc.card_divisors_mul
  rw [hm, Nat.divisors_prime_pow hp] at eq
  simpa using eq.symm

private theorem exponents {e f c : ℕ} (he : 3 ≤ e) (hf : 2 ≤ f)
    (prod : (e+1)*(f+1)*c=32) :
    (e = 3 ∧ f = 3 ∧ c = 2) ∨ (e = 3 ∧ f = 7 ∧ c = 1) ∨
      (e = 7 ∧ f = 3 ∧ c = 1) := by
  have hc : (e+1)*(f+1) ∣ 32 := ⟨c,prod.symm⟩
  have bound := Nat.le_of_dvd (by decide : 0<32) hc
  have leE := Nat.mul_le_mul_left (e+1) (show 3 ≤ f+1 by omega)
  have leF := Nat.mul_le_mul_right (f+1) (show 4 ≤ e+1 by omega)
  have he' : e ≤ 9 := by omega
  have hf' : f ≤ 7 := by omega
  interval_cases e <;> interval_cases f <;> norm_num at prod ⊢ <;> omega

/-- If 3 divides the last entry exactly once, the central entry has a forced
factor 216 and its remaining factor is a prime different from 2 and 3. -/
theorem center {m : ℕ} (h : ∀ i < 7, (m+i).divisors.card = 2^i*4)
    (h3 : 3 ∣ m+6) (h9 : ¬9 ∣ m+6) :
    (m+6)%216=3 ∧ (m/3).Prime ∧ ((m+3)/216).Prime ∧ ((m+3)/216).Coprime 6 := by
  obtain ⟨h8, hm4, _⟩ := FourStart.first_two h
  have hp3 := FourStart.four_at_prime Nat.prime_three (by omega : m ≠ 0)
    (by omega : 3 ∣ m) hm4
  have hprime : (m/3).Prime := hp3.resolve_left (by norm_num; omega)
  have hnot : ¬3 ∣ m/3 := by
    intro hd
    have hh := hprime.eq_one_or_self_of_dvd 3 hd
    omega
  have hn : m+3 ≠ 0 := by omega
  have ha : 8 ∣ m+3 := by omega
  have hm3 : m=3*(m/3) := by omega
  have hb : 9 ∣ m+3 := by
    let z := m/3
    change m=3*z at hm3
    change ¬3 ∣ z at hnot
    have hnot1 : z%3 ≠ 1 := by
      intro bad
      apply h9
      exact ⟨z/3+1,by omega⟩
    exact ⟨z/3+1,by omega⟩
  let e := padicValNat 2 (m+3)
  let r := (m+3).divMaxPow 2
  obtain ⟨hm, hn2, hc⟩ := peel Nat.prime_two hn
  change 2^e*r=m+3 at hm
  change ¬2 ∣ r at hn2
  change (e+1)*r.divisors.card=(m+3).divisors.card at hc
  have hr : r ≠ 0 := by rintro h0; rw [h0,mul_zero] at hm; omega
  have he : 3 ≤ e := (Nat.pow_dvd_iff_le_padicValNat (by decide : 2≠1) hn).mp ha
  have nine : 9 ∣ r := by
    have hh : 9 ∣ 2^e*r := hm ▸ hb
    exact ((by decide : Nat.Coprime 9 2).pow_right e).dvd_of_dvd_mul_left hh
  let f := padicValNat 3 r
  let u := r.divMaxPow 3
  obtain ⟨hm', hn3, hc'⟩ := peel Nat.prime_three hr
  change 3^f*u=r at hm'
  change ¬3 ∣ u at hn3
  change (f+1)*u.divisors.card=r.divisors.card at hc'
  have hf : 2 ≤ f := (Nat.pow_dvd_iff_le_padicValNat (by decide : 3≠1) hr).mp nine
  have factor : (e+1)*(f+1)*u.divisors.card=32 := by
    rw [Nat.mul_assoc, hc', hc, h 3 (by decide)]
    decide
  rcases exponents he hf factor with ⟨he,hf,ht⟩ | ⟨he,hf,ht⟩ | ⟨he,hf,ht⟩
  · rw [he] at hm
    rw [hf] at hm'
    norm_num at hm hm'
    have hu2 : ¬2 ∣ u := by omega
    have hq : (m+3)/216=u := by omega
    rw [hq]
    exact ⟨by omega, hprime, PrimeStart.prime_of_two ht,
      by rw [show 6=2*3 by decide, Nat.coprime_mul_iff_right]; exact
        ⟨(Nat.prime_two.coprime_iff_not_dvd.mpr hu2).symm,
         (Nat.prime_three.coprime_iff_not_dvd.mpr hn3).symm⟩⟩
  all_goals
    have hu := (Nat.divisors_card_eq_one_iff u).mp ht
    rw [hu, hf] at hm'
    rw [he] at hm
    norm_num at hm hm'
  · have hval : m=17493 := by omega
    rw [hval] at hprime
    exact False.elim ((by norm_num : ¬(17493/3 : ℕ).Prime) hprime)
  · have hval : m=3453 := by omega
    have bad := h 2 (by decide)
    rw [hval] at bad
    rw [show 3453+2=5*691 by decide, (by decide : Nat.Coprime 5 691).card_divisors_mul] at bad
    have h5 : Nat.Prime 5 := by decide
    have h691 : Nat.Prime 691 := by norm_num
    norm_num [h5.divisors,h691.divisors] at bad

/-- When 5 also divides the anchor, there are three simultaneous prime tests. -/
theorem triple {m : ℕ} (h : ∀ i < 7, (m+i).divisors.card = 2^i*4)
    (h15 : 15 ∣ m+6) (h9 : ¬9 ∣ m+6) :
    (m+6)%216=3 ∧ (m/3).Prime ∧ ((m+1)/10).Prime ∧ ((m+3)/216).Prime := by
  obtain ⟨res,hp,hr,_⟩ := center h (by omega) h9
  exact ⟨res,hp,(FourStart.anchor_fifteen h15 h).2.2,hr⟩

/-- A two-residue wheel for the whole class with exactly one factor of 3. -/
theorem residues {m : ℕ} (h : ∀ i < 7, (m+i).divisors.card = 2^i*4)
    (h3 : 3 ∣ m+6) (h9 : ¬9 ∣ m+6) :
    (m+6)%1296 = 219 ∨ (m+6)%1296 = 1083 := by
  obtain ⟨r, _, _, cop⟩ := center h h3 h9
  let p := (m+3)/216
  change p.Coprime 6 at cop
  rw [show 6=2*3 by decide, Nat.coprime_mul_iff_right] at cop
  have h2 := Nat.prime_two.coprime_iff_not_dvd.mp cop.1.symm
  have h3p := Nat.prime_three.coprime_iff_not_dvd.mp cop.2.symm
  have node : m+6=216*p+3 := by dsimp [p]; omega
  have pclass : p%6=1 ∨ p%6=5 := by
    have h2' : ¬2 ∣ p%6 := fun h => h2 (by omega)
    have h3' : ¬3 ∣ p%6 := fun h => h3p (by omega)
    have bound : p%6 < 6 := Nat.mod_lt _ (by decide)
    interval_cases hrem : p%6 <;> omega
  have pj := Nat.mod_add_div p 6
  rcases pclass with a | a
  · left; omega
  · right; omega

/-- If the last entry is a multiple of 9, exactly one factor of 3 occurs
in the central entry. Only two possible odd residual divisor counts remain. -/
theorem nine_center {m : ℕ} (h : ∀ i < 7, (m+i).divisors.card = 2^i*4)
    (h9 : 9 ∣ m+6) :
    (m%16=5 ∧ ((m+3)/24).divisors.card=4) ∨
      (m%256=125 ∧ ((m+3)/384).Prime) := by
  obtain ⟨h8, hm4, _⟩ := FourStart.first_two h
  let n := (m+3)/3
  have hm : 3*n=m+3 := by dsimp [n]; omega
  have h3 : ¬3 ∣ n := by omega
  have hn : n ≠ 0 := by omega
  have ht := (Nat.prime_three.coprime_iff_not_dvd.mpr h3).card_divisors_mul
  rw [hm,h 3 (by decide),show (3 : ℕ).divisors.card = 2 by decide] at ht
  have hn16 : n.divisors.card=16 := by omega
  have h8n : 8 ∣ n := by
    apply (by decide : Nat.Coprime 8 3).dvd_of_dvd_mul_left
    rw [hm]
    omega
  let e := padicValNat 2 n
  let u := n.divMaxPow 2
  obtain ⟨eq,odd,card⟩ := peel Nat.prime_two hn
  change 2^e*u=n at eq
  change ¬2 ∣ u at odd
  change (e+1)*u.divisors.card=n.divisors.card at card
  have he : 3 ≤ e := (Nat.pow_dvd_iff_le_padicValNat (by decide : 2≠1) hn).mp h8n
  rw [hn16] at card
  have le := Nat.le_of_dvd (by decide : 0<16) (show e+1 ∣ 16 from ⟨_,card.symm⟩)
  have cases : (e=3 ∧ u.divisors.card=4) ∨ (e=7 ∧ u.divisors.card=2) ∨
      (e=15 ∧ u.divisors.card=1) := by
    have bound : e ≤ 15 := by omega
    interval_cases e <;> norm_num at card ⊢ <;> omega
  rcases cases with ⟨he,hu⟩ | ⟨he,hu⟩ | ⟨he,hu⟩
  · rw [he] at eq
    norm_num at eq
    left
    exact ⟨by omega,by rwa [show (m+3)/24=u by omega]⟩
  · rw [he] at eq
    norm_num at eq
    right
    exact ⟨by omega,by rw [show (m+3)/384=u by omega]; exact PrimeStart.prime_of_two hu⟩
  · rw [he,(Nat.divisors_card_eq_one_iff u).mp hu] at eq
    norm_num at eq
    have hmval : m=98301 := by omega
    have hh := FourStart.four_at_prime Nat.prime_three
      (by omega : m ≠ 0) (by omega : 3 ∣ m) hm4
    rw [hmval] at hh
    exact False.elim (hh.elim (by norm_num) (by norm_num))

/-- Arithmetic-only guard on the odd final entry, usable before any primality tests. -/
def wheel (q : ℕ) : Bool :=
  if q%3 ≠ 0 then true else
  if q%9 = 0 then q%16 == 11 || q%256 == 131
  else q%1296 == 219 || q%1296 == 1083

theorem wheel_accepts {m : ℕ} (h : ∀ i < 7, (m+i).divisors.card = 2^i*4) :
    wheel (m+6) = true := by
  unfold wheel
  split
  · rfl
  · rename_i h3
    split
    · rename_i h9
      rcases nine_center h (Nat.dvd_of_mod_eq_zero h9) with g | g
      all_goals simp only [Bool.or_eq_true,beq_iff_eq]; omega
    · rename_i h9
      simp only [Bool.or_eq_true,beq_iff_eq]
      exact residues h (by omega) (by omega)

/-- The sole numerical candidate from the three final divisor counts has
at least three factors already visible at its first entry. -/
theorem late_collision : (144152345541 : ℕ).divisors.card ≠ 4 := by
  intro h
  have hp := FourStart.four_at_prime Nat.prime_three
    (by decide : 144152345541 ≠ 0) (by decide : 3 ∣ 144152345541) h
  have hh := hp.resolve_left (by decide)
  have hd : 2521 ∣ (144152345541/3 : ℕ) := ⟨19060207, by decide⟩
  have bad := hh.eq_one_or_self_of_dvd 2521 hd
  rcases bad with h | h <;> norm_num at h

end A340230.FourTriple
end

section

namespace A340230.FourGate

open ExactEnumeration (needed needed_bound)

/-- Product of all primes below 151. -/
def mask : ℕ := 0x3cdb1c541ff9d5f7797f8294987783c20138d445414f5bea

private def thresholds : Array ℕ := #[
  1, 11853911588401, 78502725751, 78502725751, 78502725751, 78502725751, 519885601, 78502725751, 519885601,
  78502725751, 519885601, 78502725751, 519885601, 78502725751, 519885601, 519885601, 519885601, 78502725751,
  519885601, 78502725751, 519885601, 519885601, 519885601, 78502725751, 3442951, 78502725751, 519885601,
  519885601, 519885601, 78502725751, 3442951, 78502725751, 519885601, 519885601, 519885601, 519885601,
  3442951, 78502725751, 519885601, 519885601, 3442951, 78502725751, 3442951, 78502725751, 519885601,
  519885601, 519885601, 78502725751, 3442951, 78502725751, 519885601, 519885601, 519885601, 78502725751,
  3442951, 519885601, 3442951, 519885601, 519885601, 78502725751, 3442951, 78502725751, 519885601,
  519885601, 519885601, 519885601, 3442951, 78502725751, 519885601, 519885601, 3442951, 78502725751,
  3442951, 78502725751, 519885601, 519885601, 519885601, 519885601, 3442951, 78502725751, 3442951,
  519885601, 519885601, 78502725751, 3442951, 519885601, 519885601, 519885601, 3442951, 78502725751,
  3442951, 519885601, 519885601, 519885601, 519885601, 519885601, 3442951, 78502725751, 519885601,
  519885601, 3442951, 78502725751, 3442951, 78502725751, 3442951, 3442951, 519885601, 78502725751,
  3442951, 78502725751, 3442951, 519885601, 3442951, 78502725751, 3442951, 519885601, 519885601,
  519885601, 519885601, 519885601, 22801, 78502725751, 519885601, 519885601, 519885601, 519885601,
  3442951, 78502725751, 3442951]

def threshold (g : ℕ) : ℕ := thresholds[g]?.getD 1

private theorem threshold_eq : ∀ g : Fin 129,
    threshold g = 151^(needed (64/g.val.divisors.card)) := by decide +kernel

private theorem covered : ∀ q : Fin 151, q.val.Prime → q.val ∣ mask := by decide +kernel

/-- A potentially expensive second gcd is reached only when the small-factor
index exists and the cofactor falls below its precomputed lower bound. -/
def possible (n : ℕ) : Bool :=
  let g := n.gcd (mask%n)
  if 128<g then true else
    let r := n/g
    if threshold g≤r then true else r.gcd g != 1

theorem possible_sound {n : ℕ} (hn : n≠0) (ht : n.divisors.card=64) :
    possible n=true := by
  let g := n.gcd (mask%n)
  let r := n/g
  have gn : g∣n := Nat.gcd_dvd_left _ _
  have same : g=n.gcd mask := (Nat.gcd_comm _ _).trans (Nat.gcd_rec n mask).symm
  have nr : g*r=n := Nat.mul_div_cancel' gn
  have rd : r∣n := Nat.div_dvd_of_dvd gn
  have rn : r≠0 := fun h => hn (by simpa [h] using nr.symm)
  change (if 128<g then true else if threshold g≤r then true else r.gcd g != 1)=true
  by_cases big : 128<g
  · simp [big]
  rw [if_neg big]
  by_cases small : threshold g≤r
  · simp [small]
  rw [if_neg small]
  apply bne_iff_ne.mpr
  intro co
  have cop : r.Coprime g := co
  have rough (q : ℕ) (hp : q.Prime) (qr : q∣r) : 151≤q := by
    by_contra! lt
    have qg : q∣g := same ▸ Nat.dvd_gcd (qr.trans rd) (covered ⟨q,lt⟩ hp)
    have h := Nat.dvd_gcd qr qg
    rw [co] at h
    exact hp.not_dvd_one h
  have mult : g.divisors.card*r.divisors.card=64 := by
    rw [←cop.symm.card_divisors_mul,nr,ht]
  have gpos : 0<g.divisors.card := Nat.pos_of_ne_zero fun z => by simp [z] at mult
  have k : 64/g.divisors.card=r.divisors.card := by
    rw [←mult,Nat.mul_div_cancel_left _ gpos]
  have chain := divisorChain_of_pos r 151 rn rough
  have lb := chain.rough_power (by decide) (needed_bound r.divisors.card)
  have th := threshold_eq ⟨g, by omega⟩
  change threshold g = 151^(needed (64/g.divisors.card)) at th
  rw [k] at th
  exact small (th ▸ lb)

end A340230.FourGate
end

section

namespace A340230.PrimePower

theorem scan_mono (f g : ℕ → Bool) (hfg : ∀ p, f p=true → g p=true)
    (cap exp step fuel start : ℕ) (h : scan f cap exp step fuel start=true) :
    scan g cap exp step fuel start=true := by
  induction fuel generalizing start with
  | zero => rfl
  | succ fuel ih =>
    by_cases hs : start^exp ≤ cap
    · simp only [scan,if_pos hs,Bool.and_eq_true] at h ⊢
      exact ⟨hfg start h.1,ih _ h.2⟩
    · simp [scan,hs]

private theorem inspect_mono (bound : ℕ) (primeOK reject : ℕ → Bool)
    (f g : ℕ → ℕ → ℕ → Bool) (hfg : ∀ k l b, f k l b=true → g k l b=true)
    (k lo base v : ℕ) (h : inspect bound primeOK reject f k lo base v = true) :
    inspect bound primeOK reject g k lo base v = true := by
  by_cases hz : k-v=0
  · simpa only [inspect,if_pos hz] using h
  · simp only [inspect,if_neg hz] at h ⊢
    apply scan_mono _ _ _ _ _ _ _ _ h
    intro p hp
    simp only [Bool.or_eq_true] at hp ⊢
    exact hp.imp_right (hfg _ _ _)

def checkedTree (bound : ℕ) (primeOK reject : ℕ → Bool) (known : ℕ → ℕ → ℕ → ℕ → Bool) :
    ℕ → ℕ → ℕ → ℕ → Bool
  | 0, k, lo, base => known 0 k lo base || reject base
  | depth+1, k, lo, base =>
    known (depth+1) k lo base ||
      (if k=0 then reject base else (List.range k).all fun j =>
        inspect bound primeOK reject (checkedTree bound primeOK reject known depth) k lo base (j+1))

theorem checkedTree_sound (bound : ℕ) (primeOK reject : ℕ → Bool) (known : ℕ → ℕ → ℕ → ℕ → Bool)
    (hk : ∀ d k l b, known d k l b=true → verify bound primeOK reject d k l b=true)
    (depth k lo base : ℕ) (h : checkedTree bound primeOK reject known depth k lo base=true) :
    verify bound primeOK reject depth k lo base=true := by
  induction depth generalizing k lo base with
  | zero =>
    simp only [checkedTree,Bool.or_eq_true] at h
    exact h.elim (hk _ _ _ _) id
  | succ depth ih =>
    simp only [checkedTree,Bool.or_eq_true] at h
    rcases h with h | h
    · exact hk _ _ _ _ h
    by_cases hz : k=0
    · simpa only [verify,if_pos hz] using (show reject base=true by simpa [hz] using h)
    · simp only [verify,if_neg hz,List.all_eq_true] at h ⊢
      intro j hj
      exact inspect_mono _ _ _ _ _ ih _ _ _ _ (h j hj)

/-- One packed row represents a depth, remaining weight, prime lower bound and product. -/
def rowCheck (bound : ℕ) (primeOK reject : ℕ → Bool) (row : ℕ) : Bool :=
  verify bound primeOK reject (row%8) (row/8%8) (row/64%32768) (row/2097152)

def RowSpan (ok : ℕ → Bool) (start stop : ℕ) : Prop :=
  ∀ i, start ≤ i → i < stop → ok i=true

/-- Store an arithmetic interval and its proof as an ordinary checked data declaration. -/
structure RowCertificate (ok : ℕ → Bool) (first last : ℕ) : Type where
  checked : RowSpan ok first last

theorem RowSpan.join {ok : ℕ → Bool} {a b c : ℕ} (l : RowSpan ok a b) (r : RowSpan ok b c) :
    RowSpan ok a c := by
  intro i hlo hhi
  by_cases h : i < b
  · exact l i hlo h
  · exact r i (by omega) hhi

def rowBlock (ok : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | n+1, start => ok start && rowBlock ok n (start+1)

theorem rowBlock_sound (ok : ℕ → Bool) (len start : ℕ) (hh : rowBlock ok len start=true) :
    RowSpan ok start (start+len) := by
  induction len generalizing start with
  | zero => intro i h1 h2; omega
  | succ len ih =>
    simp only [rowBlock,Bool.and_eq_true] at hh
    intro i hlo hhi
    by_cases hi : i=start
    · simpa [hi] using hh.1
    · exact ih _ hh.2 i (by omega) (by omega)

def recognizedBy (rowAt indexOf : ℕ → ℕ) (size depth k lo base : ℕ) : Bool :=
  let i := indexOf base
  let row := rowAt i
  decide (i<size) && row%8 == depth && row/8%8 == k &&
    row/64%32768 == lo && row/2097152 == base

theorem recognizedBy_sound (bound : ℕ) (primeOK reject : ℕ → Bool) (rowAt indexOf : ℕ → ℕ)
    (size : ℕ) (hRows : RowSpan (fun i => rowCheck bound primeOK reject (rowAt i)) 0 size)
    (d k l b : ℕ) (hit : recognizedBy rowAt indexOf size d k l b=true) :
    verify bound primeOK reject d k l b=true := by
  simp only [recognizedBy,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hit
  obtain ⟨⟨⟨⟨hi,hd⟩,hk⟩,hl⟩,hb⟩ := hit
  have h := hRows (indexOf b) (by omega) hi
  simpa only [rowCheck,hd,hk,hl,hb] using h

end A340230.PrimePower
end

section

namespace A340230.PrimeFilter

/-- Modular binary exponentiation. The fuel counts exponent bits. -/
def powLoop (modulus : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, acc, _, _ => acc % modulus
  | fuel+1, acc, a, e =>
    if e=0 then acc % modulus else
      powLoop modulus fuel (if e%2=1 then (acc*a)%modulus else acc)
        ((a*a)%modulus) (e/2)

theorem powLoop_eq (n fuel acc a e : ℕ) (limit : e < 2^fuel) :
    powLoop n fuel acc a e = (acc*a^e)%n := by
  induction fuel generalizing acc a e with
  | zero =>
    have he : e = 0 := by simpa using limit
    simp [powLoop,he]
  | succ fuel ih =>
    by_cases hz : e=0
    · simp [powLoop,hz]
    rw [powLoop,if_neg hz]
    have hl : e/2 < 2^fuel := by rw [pow_succ] at limit; omega
    rw [ih _ _ _ hl]
    have hsq : ((a*a)%n)^(e/2) ≡ (a*a)^(e/2) [MOD n] := (Nat.mod_modEq _ _).pow _
    by_cases he : e%2=1
    · rw [if_pos he]
      have hmod := (Nat.mod_modEq (acc*a) n).mul hsq
      have eq : (acc*a)*(a*a)^(e/2) = acc*a^e := by
        calc
          _ = acc*(a^(2*(e/2))*a) := by rw [pow_mul,pow_two]; ring
          _ = _ := by rw [←pow_succ, show 2*(e/2)+1=e by omega]
      rw [eq] at hmod
      exact hmod
    · rw [if_neg he]
      have hmod := (Nat.ModEq.refl acc).mul hsq
      have eq : acc*(a*a)^(e/2) = acc*a^e := by
        rw [←pow_two, ←pow_mul, show 2*(e/2)=e by omega]
      rw [eq] at hmod
      exact hmod

/-- A one-sided Fermat test. Its rejection proves compositeness. -/
def fermatTwo (n : ℕ) : Bool := powLoop n 38 1 2 (n-1) == 1

theorem fermatTwo_prime {p : ℕ} (hp : p.Prime) (h₂ : 2 < p) (hhi : p ≤ 2^38) :
    fermatTwo p = true := by
  have hf : ¬p ∣ 2 := fun h => (not_le_of_gt h₂) (Nat.le_of_dvd (by decide) h)
  have h := Nat.ModEq.pow_totient (hp.coprime_iff_not_dvd.mpr hf).symm
  rw [Nat.totient_prime hp] at h
  change (2^(p-1))%p = 1%p at h
  rw [Nat.mod_eq_of_lt hp.one_lt] at h
  simp [fermatTwo, powLoop_eq p 38 1 2 (p-1) (by omega),h]


/-- Product of the primes through 997. The sole mathematical fact used about
the stored integer is its verified divisibility into 997 factorial. -/
def smallMask : ℕ := 0xbe0f0c31d0243c3e18b15e7eb8fd4a97f3ae4a5a61753efe596658ed204dbc89152cce4f6d45ff31e75e47af0d9ee0769cc2359ed51b3d07670fa3841bfb1ab25c81a32286bc76a00d1099cda6579441ac501c02fc26f0af5f8cc3be08a0bf94463ca1907448cce8674a9e295c0ae0e69e87c82733ac3152cbb92ef1bcbd031323b19855bf71377f659746fb77fab5061f6f26bf8cac3eb81bfac313af73f48414820594f2bbfa1772ed42696

set_option maxRecDepth 4096 in
private theorem smallMask_dvd : smallMask ∣ (997 : ℕ).factorial := by decide +kernel

/-- The trial mask covers the small divisors needed for the factor enumeration.
For a large input, the test may pass composites. This is safe for enumeration. -/
def trialMask : ℕ := 0x924cba6ae99dfa084537facc54948df0c23da044d8cabe0edd75bc6

def possiblePrime (p : ℕ) : Bool :=
  if p ≤ 167 then (0x8820a00a08800228a20208828828208a20a08a28ac).testBit p
  else p.gcd trialMask == 1

private theorem trialMask_dvd : trialMask ∣ (167 : ℕ).factorial := by decide +kernel
private theorem possiblePrime_small : ∀ n : Fin 168,
    n.val.Prime → possiblePrime n.val = true := by decide +kernel

theorem possiblePrime_prime (p : ℕ) (hp : p.Prime) : possiblePrime p = true := by
  by_cases h : p ≤ 167
  · exact possiblePrime_small ⟨p,by omega⟩ hp
  · have hno : ¬p ∣ trialMask := fun d => h (hp.dvd_factorial.mp (d.trans trialMask_dvd))
    simp [possiblePrime,h,hp.coprime_iff_not_dvd.mpr hno]

def viable (m : ℕ) : Bool :=
  let half := (m+1)/2
  (m%48 == 37 || m%768 == 637) &&
  (m%9 == 1 || m%9 == 4 || m%81 == 25 || m%81 == 52) &&
  (decide (m ≤ 1994) || (m*half).gcd smallMask == 1) &&
  fermatTwo m && fermatTwo half

theorem viable_of {m : ℕ} (hm : m.Prime) (hh : ((m+1)/2).Prime) (hu : m ≤ 2^38)
    (h₂ : m%48=37 ∨ m%768=637)
    (h₃ : m%9=1 ∨ m%9=4 ∨ m%81=25 ∨ m%81=52) : viable m = true := by
  have bound : (m+1)/2 ≤ 2^38 := by omega
  have hc : m ≤ 1994 ∨ (m*((m+1)/2)).gcd smallMask=1 := by
    by_cases h : m ≤ 1994
    · exact Or.inl h
    · have cop (p : ℕ) (hp : p.Prime) (big : 997<p) : p.Coprime smallMask :=
        hp.coprime_iff_not_dvd.mpr fun d =>
          (not_le_of_gt big) (hp.dvd_factorial.mp (d.trans smallMask_dvd))
      exact Or.inr (Nat.coprime_mul_iff_left.mpr
        ⟨cop m hm (by omega), cop _ hh (by omega)⟩)
  simp only [viable,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq]
  exact ⟨⟨⟨⟨h₂,by tauto⟩,hc⟩,fermatTwo_prime hm (by omega) hu⟩,
    fermatTwo_prime hh (by omega) bound⟩

end A340230.PrimeFilter
end

section


namespace A340230.PrimeGaps

open PrimePower

private def word0 : Array ℕ := #[0x1001083105001083001001083001001083001001000042, 0x105001001083105001083105001083001001083001083105, 0x83105187001083105001083001083105001001083001083, 0x108310518720928b30d001083001001083001001083001, 0x105001083105001001083105187209001001083105001083, 0x1083105187209001001083105001083105001083001083, 0x108310518720928b00108310518720928b001001083001, 0x83105001083105187209001001083105001083001001083, 0x187209001001083001083105001001083105001083105001, 0x30d00108300100108300108310518720928b30d001083105, 0x8300100108310518720900108310500108310518720928b, 0x1083001083105001083105001083105187001083105001, 0x105187209001083105187001083001083105187001083105, 0x83105001083001083105001001083105187209001001083, 0x108310518720928b001083001001083001083105187001, 0x28b001083105001083001083105187001083001083105187, 0x10500108310518720928b30d38f411001001083105187209, 0x83105001001083105001083105001083105187209001083, 0x1083105001001083105001083105001083105187209001, 0x8310518720900108310518720928b001001083001083105, 0x8310518720928b001001083105001083105001083001001, 0x187001083105187209001083105187001083105001083001, 0x105001083105001083105187001083105187209001083105, 0x83105187001083001083105001083105187001083001083]

private def word1 : Array ℕ := #[0x28b00108310518720900108310518720928b30d001083001, 0x209001001083001001083105187209001001083105187209, 0x108300100108300108310518720928b30d001083105187, 0x30d38f41149300108300100108300108310518720928b30d, 0x8310518720900108310518700108300108310518720928b, 0x20928b30d001083105001083105001083001083105187001, 0x1083105187001083105001083105001083001083105187, 0x20900100108310500108300108310518720928b001083105, 0x187209001001083105187209001083105001001083105187, 0x108310518720928b30d38f411001083105001001083105, 0x105001083105187001083105001083105001083001001083, 0x108310518720928b30d38f411493515001083105001083, 0x105001083105187209001083105187001083105187209001, 0x8300108310518720928b001083105187001083105001083, 0x8310518720928b001083105001001083105001083105001, 0x100108310518720928b30d38f411001083105187209001, 0x20928b001083001001083001083105001001083105001083, 0x49351559761969b71d79f821001083105001001083105187, 0x18700108310500108310500108310518720928b30d38f411, 0x8310518720900108310518720928b30d38f411001083105, 0x108310500108300100108300108310518720928b30d001, 0x108310518720928b001083105001001083001083105187, 0x20928b001083105001083001001083001001083105187209, 0x20928b00108310518700108310518720928b001083105187]

private def word2 : Array ℕ := #[0x1083105187001083105001083001083105001083105187, 0x8300108310518720928b30d001083001083105187001083, 0x187209001083105001001083105001083001001083105001, 0x108310500108310518720928b30d38f411493001083105, 0x8300108310518720928b30d38f411493515597001001083, 0x18720900100108310518720928b001083105187209001001, 0x1083105001083105001083105001083105187001083105, 0x28b00100108300108310500108310518720928b30d38f411, 0x108310518720928b001083105187209001083105187209, 0x18720928b30d00108310518720928b30d38f001083105187, 0x83105187209001001083001001083001083105001083105, 0x30d38f41100108310500108310500108310518720928b001, 0x100108310518720928b30d38f00100108310518720928b, 0x10518700108310500108310518720928b30d38f411493515, 0x83105001083105187001083001001083001083105001083, 0x18720928b30d001083105187209001001083105187209001, 0x8310518720928b001083105001083105187209001083105, 0x108310518720928b001083105187209001001083001001, 0x100108300108310500100108310518720928b30d38f001, 0x10518720928b30d38f411001083105187001083105187209, 0x108300108310518720928b30d38f411493515597001083, 0x100108310518720928b30d38f001083105187001083105, 0x8300100108310518720928b30d38f001083105187001083, 0x18720928b001083001083105001083105001083105187001]

private def word3 : Array ℕ := #[0x10500108310518720928b30d38f411493515001001083105, 0x10518720928b30d001083105001083001083105001001083, 0x1083105001083001083105001001083001083105001083, 0x18720928b30d00108310500108310500108310518720928b, 0x10518700108310518720928b001083105001083001083105, 0x20928b30d38f411493515597619001083001083105001083, 0x10518720900108310518720928b30d38f411001083105187, 0x515001083105001001083105001083001083105187001083, 0x108310518720928b00108310518720928b30d38f411493, 0x28b00108300108310518700108310518720928b30d38f001, 0x8310518720900108310518720928b30d001083105187209, 0x1083001083105001083105001083105187001083001001, 0x1083105001001083001083105187001083105001083001, 0x83001083105187001083105187209001001083105187209, 0x18720928b00108310518720900108310518720928b30d001, 0x10518720928b30d38f001001083001083105001001083105, 0x10518700108310500108300108310518720928b30d001083, 0x108310518720928b30d38f411001083001083105001083, 0x187001083105001083105001083105187209001083105187, 0x28b30d00108310518720928b001083105187209001083105, 0x61969b001001083105001083105001083001083105187209, 0x10518720900100108310518720928b30d38f411493515597, 0x8300108310518720928b30d001083001083105187001083, 0x20928b00108310500108310518720928b001083105187001]

private def word4 : Array ℕ := #[0x18720928b30d38f411493001083105001083001083105187, 0x8310518720928b30d38f001001083105187209001083105, 0x108300108310518720928b30d38f411493515597619001, 0x10518720928b00108300108310500108310518720928b001, 0x515001083105187001083001083105187001083105001083, 0x20928b00100108300100108310518720928b30d38f411493, 0x10518720928b30d38f41149351559761969b001083105187, 0x83105001083001083105001083105001083105001001083, 0x108310518720928b00108300108310518720928b001001, 0x100108310518720928b30d38f001001083105187209001, 0x28b30d38f41149300108310500108310518720928b30d38f, 0x8310518700108310518720928b30d38f001083105187209, 0x10518720928b30d38f411493515001001083001001083001, 0x20900108310500108310518720928b001083105187001083, 0x187209001083105001001083105001083001001083105187, 0x100108310518720900108310518720928b001001083105, 0x8300108310500108310518720928b30d001083105187209, 0x30d38f001083105001083105001083105187001083105001, 0x30d00108300100108310518720928b00108310518720928b, 0x20900108310518700108300108310500108310518720928b, 0x493515001083105001083105001083105187001083105187, 0x10518720900100108310500108310518720928b30d38f411, 0x38f41100108310500108300108310518720928b30d001083, 0x20928b30d00108310518720900100108310518720928b30d]

private def word5 : Array ℕ := #[0x18720928b30d001083105187209001001083001083105187, 0x10518720928b30d38f411001083105187001083001083105, 0x20928b001001083105001083001001083105001083001083, 0x108310518720928b30d38f411493001083001083105187, 0x8310518720928b00108310518720928b30d38f411493515, 0x493515001083105001001083105001083105001083001001, 0x28b30d38f00108310500100108310518720928b30d38f411, 0x10500100108310518720928b001083105001083105187209, 0x108310518720928b30d38f00108310518720928b001083, 0x100108300108310518720928b30d001083105001083001, 0x28b30d38f41149351559700108310518720928b30d38f411, 0x187209001001083105001083105187209001083105187209, 0x105001083105187209001001083105187209001001083105, 0x83105001083105187209001001083105187209001001083, 0x20928b30d38f41149351559761969b71d001083105187001, 0x187001083105187209001001083105187209001083105187, 0x20928b30d38f411001083105187209001083105001083105, 0x18720928b00108310518720928b001083105001083105187, 0x108310500108310518720928b30d38f411001001083105, 0x8310518720928b30d38f411001083105001083105001083, 0x8310500108310518720928b30d001083105187209001001, 0x10518720928b30d38f411493515597001083001001083001, 0x20928b30d38f00108310500108310518720928b001001083, 0x38f411001083105001083105001083105187001083105187]

private def word6 : Array ℕ := #[0x100108310518720928b30d38f00108310518720928b30d, 0x83105187209001083105001083105001001083105001083, 0x108310518720928b00108310518720928b001083105001, 0x41100108300108310500100108310518720928b30d38f411, 0x41149351559700108310518700108310518720928b30d38f, 0x108310500108300100108300108310518720928b30d38f, 0x108310518720928b30d00108300108310518720928b001, 0x20900108310518720928b30d38f41149351559761969b71d, 0x20928b30d00108310518720928b001083105001083105187, 0x10518720928b001083105187209001083105001083105187, 0x209001083105001083105187001083105001083001001083, 0x8310500108310518720928b30d001083001001083105187, 0x1001083105187209001001083105001083001083105001, 0x10518700108310518720928b00108310518720928b30d38f, 0x108310500108300108310518720928b30d38f411001083, 0x108310500108310500108310500100108310518720928b, 0x8310500108310518720928b30d38f41149351559761969b, 0x18720900108310518700108300108310518720928b30d001, 0x30d38f41100108310518720928b001083105187001083105, 0x38f41149351559700108300100108300108310518720928b, 0x108310500108310518720928b00108310518720928b30d, 0x30d00108310500108310500108310518720928b30d38f001, 0x10518720928b30d00108310518720900108310518720928b, 0x18720928b30d38f41149351559761969b71d001083001083]

private def word7 : Array ℕ := #[0x1083105187001083105001083105001083105001083105, 0x8300108310500108310518720928b001001083001083105, 0x108310518720928b30d38f411493515001083105001001, 0x100108310518720928b30d38f411001083001001083105, 0x59761900108300108310500100108310518720928b001083, 0x8310500108310500108310518720928b30d38f411493515, 0x61969b71d79f001083105187209001083105187001083001, 0x20928b30d38f00108310518720928b30d38f411493515597, 0x187209001001083001001083001083105001001083105187, 0x18700108300108310500108310518720928b30d001083105, 0x28b30d38f411493001083105001083105187209001083105, 0x51559761969b71d001083105001001083001083105187209, 0x108310518700108300108310518720928b30d38f411493, 0x105001083105187001083105001083105001083105187209, 0x8310500100108310500108300108310518720928b001083, 0x28b30d38f001001083105187209001001083105001083001, 0x10518720928b30d38f411493001083105001083105187209, 0x8310518720928b30d00108310518720928b001083001083, 0x10500108310518720928b30d38f41149351559761969b001, 0x38f41100108300108310518720928b30d38f411493001083, 0x108300108310500108310518700108310518720928b30d, 0x108310500108310500108310518720928b30d001083105, 0x8310518720928b001083105187209001001083105187209, 0x1083105187209001001083105187209001083105187001]

private def word8 : Array ℕ := #[0x59700108310518720900108310518720928b001083105187, 0x10518700108300100108310518720928b30d38f411493515, 0x20928b30d38f411001083105187001083001083105001083, 0x1001083105001083105001083105187209001083105187, 0x20900100108310518720928b001083105187209001083105, 0x83105187001083105001083105001083105001083105187, 0x1083105001001083105001083105187209001083105001, 0x597001083105187001083105187209001083105001083105, 0x49351500108310500108310518720928b30d38f411493515, 0x18720928b30d38f41100100108310518720928b30d38f411, 0x69b71d001083105187209001083105187001083001083105, 0x8310518700108310518720928b30d38f411493515597619, 0x10518720900100108300108310518720928b30d38f411001, 0x20928b30d38f411001083001083105001001083105001083, 0x38f41100108310518720928b001083105187001083105187, 0x10500108310518720928b30d38f00108310518720928b30d, 0x8310518720900108310500108310518720928b001001083, 0x1083105187209001083105001001083105187209001001, 0x28b30d38f41149351559700108300108310518720928b30d, 0x20900100108310518720928b30d38f001001083105187209, 0x20928b30d38f411493001083105187209001001083105187, 0x28b30d38f001083105187001083001001083001083105187, 0x10518720928b001001083105001083105001083105187209, 0x108300108310518700108310518720928b30d38f001083]

private def word9 : Array ℕ := #[0x10518720928b30d38f41149351559761969b71d001083105, 0x83105001083001083105001001083105187209001001083, 0x18720928b001083001083105001083105187001083105001, 0x108310518720928b001083105187001083105001083105, 0x20900108310518720928b00108310518720928b30d001083, 0x108310518720928b30d38f411493515597001083105187, 0x41149351500100108310500108310518720928b001083105, 0x28b30d38f41100108310518700108310518720928b30d38f, 0x20928b30d001083105001083105187209001083105187209, 0x187001083105187209001083105001001083001083105187, 0x51559761969b71d001083105001083001083105001083105, 0x8310518720928b30d00108310518720928b30d38f411493, 0x10518720900108310518720928b001001083105187209001, 0x28b30d38f41100100108310518720928b30d38f001001083, 0x8310518720928b30d38f411493515597001083105187209, 0x28b30d38f00108310500108310518720928b30d38f411001, 0x8310500108310518720928b30d38f411001083105187209, 0x108310500108300108310518720928b30d38f411001001, 0x105001083105187209001083105187001083105187209001, 0x209001001083105001083001083105187001083105001083, 0x108310500108300108310518720928b001001083105187, 0x18720928b30d00108300108310518720928b001001083105, 0x8310500108300108310518720928b30d38f411001083105, 0x8310518700108300108310518720928b30d38f411493001]

private def word10 : Array ℕ := #[0x18720928b30d001083001083105187001083001083105001, 0x28b00108310518720928b30d001083001083105001083105, 0x38f41149351559761969b71d001001083001083105187209, 0x28b30d38f41149351559700108300108310518720928b30d, 0x8310518720928b001083105001083105001083105187209, 0x8310500108310518720928b30d00108310518720928b001, 0x10500108310518720928b30d38f411001083001001083001, 0x8300108310500108310518700108310518720928b001083, 0x69b71d00108310518720928b00100108310518720928b001, 0x28b30d38f00108310518720928b30d38f411493515597619, 0x20928b30d38f411493515001083105001001083105187209, 0x18720900108310500108310518720928b30d001083105187, 0x18700108300100108310500108310518720928b001083105, 0x515597001083105001083105001083105187209001083105, 0x8310518720928b30d00108310518720928b30d38f411493, 0x108310518720928b001083105187001083001083105001, 0x20900100108310518720900108310518720928b30d38f411, 0x20928b30d38f411493001083105001083001001083105187, 0x108310518720928b30d001083001083105001083105187, 0x28b00108310500108310518720928b30d001083001001083, 0x8310518720928b30d38f411493515597001083105187209, 0x105187209001083105187001083105001083105187209001, 0x10518720928b30d38f41149351559761969b71d001001083, 0x108300108310518720928b001001083105001083001083]

private def word11 : Array ℕ := #[0x59761969b71d79f82100108310500108310518720928b30d, 0x8310518720928b00108310518720928b30d38f411493515, 0x1083001001083105187209001083105001083105187001, 0x18700108310518720900108310518720928b30d38f411493, 0x8310518720900100108310518720928b30d38f001083105, 0x8310518720928b00100108300108310518720928b30d001, 0x18700108310500108310518720928b30d38f001083105001, 0x105187001083105001083001083105187001083001083105, 0x8310500108310518720928b001083105001083105001083, 0x30d38f411001083105187001083105001083105001083001, 0x10518720928b30d38f41149300108300108310518720928b, 0x108310518720900100108310518720928b001083001083, 0x100108310518720928b001083105187209001001083105, 0x71d00108310500108310518720928b30d38f411493001083, 0x8310500108310518720928b30d38f41149351559761969b, 0x10518720928b001083105187209001083105187001083001, 0x20928b30d38f41149351559761969b001001083105001083, 0x18720928b30d38f001001083001083105001001083105187, 0x10518720900108310500100108310518720928b001083105, 0x10518720928b30d38f411493515597001083105187001083, 0x20928b30d38f41100108310500108310518720928b001083, 0x108310518720928b30d001083001083105001083105187, 0x10500108310518700108310518720928b001083001083105, 0x18720928b00108310500108300108310518720928b001083]

private def word12 : Array ℕ := #[0x28b30d38f00100108310518720928b001083105001083105, 0x8300108310518720928b30d38f411493001083105187209, 0x108310518720928b30d38f411001083105187209001001, 0x100108300108310518720928b30d001083001083105187, 0x8310500108310518720928b30d38f411493515001083105, 0x18720900108310500108310500108310518720928b30d001, 0x1001083001001083105187209001001083105001083105, 0x8310500108300100108310518720928b30d38f411493515, 0x20928b30d00108310500108310518720928b001083105001, 0x10500108310518720928b001083105187209001083105187, 0x51559761969b71d79f8218a3001083001083105187001083, 0x8310518720928b30d00108310518720928b30d38f411493, 0x100108310500108300108310500108310518720928b001, 0x38f00108310518720928b00108310500108310518720928b, 0x8310518700108310518720900100108310518720928b30d, 0x18720928b00100108310518720928b30d38f411493515001, 0x20928b30d38f411001083105001083001083105001083105, 0x108300108310500108310518720928b001001083105187, 0x18720928b00108310500108310518700108310518720928b, 0x8310500108310518720928b001083105001083001083105, 0x108300108310518720928b00108310518720928b001001, 0x10518720928b30d38f00108310500108310518720928b30d, 0x411001083105187001083105187209001001083105001083, 0x61969b71d79f82100108310500108310518720928b30d38f]

private def word13 : Array ℕ := #[0x59761969b00100108310518720928b30d38f411493515597, 0x38f41149351500100108310518720928b30d38f411493515, 0x108310518720900100108310500108310518720928b30d, 0x108310518700108300108310500100108310518720928b, 0x20900100108310500108310518720928b30d38f411493515, 0x83105187001083105001083001083105187001083105187, 0x10518720928b30d38f41100108310518720928b001083001, 0x10518720928b30d38f41149300108310518720928b001083, 0x1083001083105187001083105001083105001083001083, 0x100108310518720928b00108310518720928b30d38f001, 0x83001001083105187209001083105187001083105187209, 0x8310518720928b00108310518720928b30d001083105001, 0x108310518700108310518720928b30d38f411493515001, 0x8300100108310518720928b30d38f41149351559761969b, 0x108300100108300108310518720928b30d38f411493001, 0x10518720928b00108310518720900108310518720928b30d, 0x8310518720928b30d38f00108310518720928b001001083, 0x108310518720928b30d38f41149351559761969b001001, 0x18700108310518720928b30d38f411493515001083105187, 0x10518720928b30d001083105001083105001083001083105, 0x8310500108310518720928b001083105187001083001083, 0x108310518720928b30d38f411493001083001083105001, 0x10518720928b00100108310518720928b30d38f411001083, 0x8310518720928b30d001083105001083001083105001083]

private def word14 : Array ℕ := #[0x18700108310518720900108310518720928b30d38f411001, 0x41149351559761969b71d79f001083105187209001083105, 0x108310518720900108310500108310518720928b30d38f, 0x10518720928b30d38f001083105001001083105001083105, 0x69b00108310500108310518720928b001001083105001083, 0x18720900100108310518720928b30d38f411493515597619, 0x10500108310518720928b30d38f001083105187001083105, 0x515597001083105187209001083105001083105187001083, 0x20928b30d38f41149300108310518720928b30d38f411493, 0x1001083105187209001001083105187209001083105187, 0x28b30d38f41149300108310500108300108310518720928b, 0x38f41100108310518720928b001001083001083105187209, 0x10518720900100108310518720900108310518720928b30d, 0x38f00108310518720928b30d38f411493001083001001083, 0x20928b30d38f41149351559761900108310518720928b30d, 0x28b001083001083105001083105187001083001083105187, 0x10518720928b001083105187001083105001083105187209, 0x8310518700108300108310500108310518720928b001083, 0x28b30d38f00100108310518720928b30d38f411493515001, 0x8310518720900108310518720928b30d001083105187209, 0x108310518720928b00108310518720928b001083105001, 0x30d38f41149300108300108310500108310518720928b30d, 0x8310500108310518720928b00108300108310518720928b, 0x108310518720928b30d38f001083105001083105001001]

private def word15 : Array ℕ := #[0x100108310518720928b30d38f411493515001083105187, 0x10518700108310518720928b30d38f41149351559761969b, 0x8310518720928b30d38f411493001083001083105001083, 0x28b30d38f41149351559700108310518720928b001083001, 0x8300108310518720928b30d38f411493001083105187209, 0x18720928b30d38f001001083105187209001083105187001, 0x108310518720928b00108310518720928b001001083105, 0x8310518720928b30d38f41149351559761969b71d79f821, 0x108310500108310518720928b001083105001083001001, 0x1083105001001083001083105001083105187001083105, 0x41149300108300108310518720928b30d38f411493515597, 0x108310500108310518720900108310518720928b30d38f, 0x10500108310500108300108310518720928b30d001083105, 0x8310518720900108310500108310518720928b001001083, 0x20928b30d38f411493001083105001083105187209001001, 0x18720928b30d38f411493515597619001083001083105187, 0x20928b30d38f411493515001083105001001083001083105, 0x8310518720928b30d38f411493515597001001083105187, 0x411493515597001083105001083001001083105001083001, 0x8300108310518700108310500108310518720928b30d38f, 0x18720928b30d38f41149351559761969b71d79f821001001, 0x10518720928b30d38f001083105187001083105001083105, 0x20900100108310518720900100108310518720928b001083, 0x83105187001083001083105187001083105001083105187]

private def word16 : Array ℕ := #[0x10518720928b30d38f41149351500108310518720928b001, 0x59761900108300108310518720928b30d001083105001083, 0x20928b00100108300108310518720928b30d38f411493515, 0x187001083001083105187001083105187209001083105187, 0x10518720928b30d00108300108310518720928b001083105, 0x108310500108310518720928b30d38f001083105001083, 0x1083105187001083105001083105001083001083105187, 0x10500100108310518720928b001083105187209001083105, 0x8310518700108310518720928b30d38f001083105001083, 0x10518720900108310518720928b001083105001083105001, 0x8300108310518720928b30d38f411001083105001001083, 0x108310518720928b001083105001083105001083105001, 0x108310500108310518700108310518720928b30d38f411, 0x10518720928b30d38f411001083105187001083105187209, 0x38f41100108310500108310518720928b30d001083001083, 0x108310518700108310518720900108310518720928b30d, 0x28b00108310500100108310518720928b001083105187209, 0x69b71d79f8218a300108310518720928b001083105187209, 0x10500108300108310518720928b30d38f411493515597619, 0x38f411001083001001083105001083001083105187001083, 0x108310500108310518720928b00108310518720928b30d, 0x28b30d38f411001083001083105001083105001083105187, 0x28b30d38f411493515597001001083001001083105187209, 0x20928b30d001083105001083105001083001083105187209]

private def word17 : Array ℕ := #[0x18720928b30d38f41149351559761969b71d001083105187, 0x8310518720928b001083105001083001083105001083105, 0x108300108310518720928b30d38f411493001083105001, 0x1083105001083105001083105187001083001083105187, 0x8310518720928b30d38f41149351559761969b71d001083, 0x8310518700108310518720928b001083105187209001001, 0x30d38f411493515597001083105187001083105187209001, 0x8300108310518720928b00108310500108310518720928b, 0x61969b00100108310500108300108310518720928b30d001, 0x18720928b30d00108310518720928b30d38f411493515597, 0x10518720928b00100108310518720928b30d38f001083105, 0x8310518720928b30d38f411493001083001083105001083, 0x187001083105001083105001083105001083105187209001, 0x28b30d00108310518720928b001083105187209001083105, 0x8310518720928b30d001083105187209001083105187209, 0x108310518720928b30d00108310518720928b30d38f001, 0x38f00108310500108310518720928b30d001083105187209, 0x8310500108310518700108310500108310518720928b30d, 0x18720928b30d38f41149300108310518720928b30d38f001, 0x83001001083001083105001001083105187209001083105, 0x8310500100108310518720900100108310518720928b001, 0x100108310500108310518720928b30d38f411493515001, 0x20900108310518700108310518720928b30d38f411001083, 0x18720928b30d38f411493515001083105187001083105187]

private def word18 : Array ℕ := #[0x10518720928b30d38f411001083105187209001001083105, 0x38f41100108300100108300108310518720928b30d001083, 0x8310518700108310500108300100108310518720928b30d, 0x30d38f41149351559761969b71d001001083105187209001, 0x38f41149351559761969b71d00108300108310518720928b, 0x38f41100100108310518720900100108310518720928b30d, 0x10518720928b30d38f41100108300108310518720928b30d, 0x8310518720900108310518720928b30d001083105001083, 0x8218a300108310518720928b30d38f411493001083001001, 0x108310518720928b30d38f41149351559761969b71d79f, 0x8300108310518720928b30d001083105001083001083105, 0x108310518720900108310518720928b30d38f411493001, 0x10518720928b30d38f41149351500108310518720928b30d, 0x28b30d38f41149351559761969b71d001001083105001083, 0x108310518720900108310518720928b001083105187209, 0x18720928b30d00108300100108310518720928b30d38f411, 0x8310518720928b30d38f411493515001083105001083105, 0x8310518720928b00100108310518720928b30d38f411001, 0x1083105187001083001083105187001083001083105001, 0x41100108310518720928b001001083105187209001083105, 0x20928b30d00108310518720900108310518720928b30d38f, 0x18720928b30d00108310518720928b30d38f001083105187, 0x83001083105001001083105001083105001083001083105, 0x108310518720928b30d38f41149351559761969b001001]

private def word19 : Array ℕ := #[0x10500108310518720928b30d38f41149351559761969b001, 0x8300108310518720928b30d001083105001083001001083, 0x30d38f00108310518720928b30d00108310518720928b001, 0x10500108300108310518720928b30d00108310518720928b, 0x83105001083105001083001083105001083105187001083, 0x1083001083105187001083001083105187001083105001, 0x18700108310518720928b30d38f00108310518720928b30d, 0x10518700108310518720928b001083001083105001083105, 0x108310518720900100108310518720928b30d38f001083, 0x30d38f411493515597619001083105001083001083105187, 0x10518700108310518720900108310500108310518720928b, 0x20928b30d00108310518720928b001083105001083001083, 0x18720928b30d38f41149351559761969b71d001083105187, 0x38f41149351500108310518720928b30d001083001083105, 0x8310518720928b00108310518700108310518720928b30d, 0x105001083105187209001083105187001083105001083001, 0x8310500108310518720900108310518720928b30d001083, 0x18720928b00108310518720928b001083105187209001001, 0x108310500108310500108310518720928b30d001083105, 0x8310500108310518720900108310518720928b30d38f411, 0x108300108310518720928b30d38f411001083105187001, 0x105187209001001083105187209001083105001001083105, 0x83105187209001083105001083105001083105187001083, 0x108310518720900108310518720928b30d38f411001001]

private def word20 : Array ℕ := #[0x108310518700108310500108300108310518720928b001, 0x10518720928b30d00108310518720928b001083105187209, 0x18720900108310518700108300108310518720928b001083, 0x18720928b30d38f411493001083105001083105001083105, 0x20928b30d38f00108310518720928b30d001083001083105, 0x108310518720900108310518720928b30d001083105187, 0x100108310518720928b001083105187209001083105187, 0x10518720928b00108310500108310518720928b30d38f411, 0x108300100108310518720928b001083105187209001083, 0x108310518700108300108310500108310518720928b001, 0x41149351559761969b71d79f8218a39259a7a29aab001083, 0x18720900100108300100108300108310518720928b30d38f, 0x30d00108310500108310500108310518720928b001083105, 0x8310500108310500108310500108300108310518720928b, 0x51559761969b71d79f8218a3001083105001083105187001, 0x18720928b30d38f41100108310518720928b30d38f411493, 0x10500108310518720928b001001083105001083001083105, 0x8310518720928b30d001083001083105001083105001083, 0x10518720928b00108310518720928b30d38f411493515001, 0x8310518720900108310518720928b30d38f411001001083, 0x8310518720928b30d38f411493515597619001083105001, 0x100108300108310518720928b30d38f411493515597001, 0x8310500108300108310518720928b30d001083001001083, 0x108310518720928b30d38f001083105187001083105001]

private def word21 : Array ℕ := #[0x61969b71d79f8218a39259a7a2900100108310518720928b, 0x8300100108300108310518720928b30d38f411493515597, 0x108310500108310518720928b30d38f411493515597001, 0x30d00108300108310518720928b30d38f411001001083105, 0x38f41149351559761969b00108310500108310518720928b, 0x108310518720928b30d38f41100108310518720928b30d, 0x28b00108310518720900108310500108310518720928b30d, 0x71d00108310518720928b001083105001001083105187209, 0x8310500108310518720928b30d38f41149351559761969b, 0x108310518720928b30d001083105001083105001083001, 0x8300108310518720928b30d38f411493515597001001083, 0x20928b30d38f411493515597619001083105001083105001, 0x10518720928b30d38f411001083105187209001083105187, 0x71d001083105001083105001083105187001083105001083, 0x108300108310518720928b30d38f41149351559761969b, 0x28b30d38f00100108310518720928b00108310518720928b, 0x8310518720928b001083001083105001001083105187209, 0x108300108310500100108310518720928b30d38f411001, 0x18720928b00108310518720928b30d38f411493515597619, 0x51559700108300108310518720928b001083105001083105, 0x30d38f41149351559700108310518720928b30d38f411493, 0x100108310500108310518720928b00108310518720928b, 0x20928b30d38f41149351559761969b00108310518720928b, 0x18720928b001083105001083001083105187001083105187]

private def word22 : Array ℕ := #[0x108310500108310518720928b30d38f411001001083105, 0x10518720928b30d38f411493001083105001083105001083, 0x8310500108310500100108310518720928b30d38f001083, 0x10500108310518720900108310518720928b30d38f411001, 0x597001083105001083105001083105187001083001001083, 0x18720928b30d38f00108310518720928b30d38f411493515, 0x105001083105187209001083105187001083105001083105, 0x20928b30d38f41149351500108310518720928b30d001083, 0x108310518720928b30d38f001083105187001083105187, 0x41149351500100108300108310518720928b001001083105, 0x28b30d38f41100108310518700108310518720928b30d38f, 0x30d38f41149351559761969b71d79f821001083105187209, 0x18720928b30d38f41100108310500100108310518720928b, 0x209001083105187001083105001083105001083001083105, 0x8310518720928b30d38f411001083105187001083105187, 0x28b30d38f001083105187001083001001083001083105001, 0x10518720928b00108310518720928b001001083105187209, 0x108300108310518720928b30d38f411001083105001083, 0x18720928b001083105001001083105001083105001083105, 0x10518720928b30d38f411493001083105187209001083105, 0x8310518720928b30d38f41100108310518720928b001083, 0x100108310518720928b30d38f001001083105001083001, 0x69b71d00108300108310518720928b30d001083105187209, 0x18720900100108310518720928b30d38f411493515597619]

private def word23 : Array ℕ := #[0x30d38f41149351559700100108310518720928b001083105, 0x8310518720928b30d38f00108310500108310518720928b, 0x8310518720928b001001083105187209001083105187001, 0x100108310500108310518720928b30d38f411493515001, 0x10518720928b30d38f41149300108310518720928b30d38f, 0x20928b00108310518720928b001001083105187209001083, 0x10518720900108310518720928b30d38f411001083105187, 0x8310518720900100108310500108310518720928b001083, 0x18720928b30d38f411001083105187209001083105001001, 0x10500108300108310500108310518720928b001001083105, 0x69b00108310518720928b30d38f411493515597001001083, 0x108300100108310518720928b30d38f411493515597619, 0x28b00108310518720928b30d38f001001083105187209001, 0x20928b30d38f411493515001083105187001083105187209, 0x1083105187209001001083001083105001001083105187, 0x18720928b00108310518720928b30d38f411493001083105, 0x10518720928b001083105187001083105187209001083105, 0x30d38f411001083001083105001083105001083105001083, 0x41100108310518720928b00108300100108310518720928b, 0x10500108310518720928b00100108310518720928b30d38f, 0x18720928b00108310518720928b30d38f001001083001083, 0x108310518720928b30d00108310518720928b001083105, 0x8300108310518720928b30d38f411001083105187001083, 0x8310500108310518720928b30d00108310518720928b001]

private def word24 : Array ℕ := #[0x493001083001083105001083105187001083001083105001, 0x20900108310518720928b00108310518720928b30d38f411, 0x30d38f00100108300108310518720928b30d001083105187, 0x61969b71d00108310518720928b00100108310518720928b, 0x8310500108300108310518720928b30d38f411493515597, 0x38f41149300108310518720928b30d38f411493515597001, 0x18720928b30d38f41149351559700108310518720928b30d, 0x10518720928b001083105187001083105187209001083105, 0x108310500108310518720928b001083105187209001083, 0x18700108310500108310518720928b00108310518720928b, 0x10518720928b30d00108310518720928b30d38f001083105, 0x61969b71d79f8218a3001083105001083001083105001083, 0x30d38f41149300108310518720928b30d38f411493515597, 0x51559761969b71d00108310518720900108310518720928b, 0x108310518720928b00108310518720928b30d38f411493, 0x10518720928b30d38f41149351559761969b001001083001, 0x10500108310518720928b30d00108310518720928b001083, 0x8310518700108310518720928b30d38f411493515001083, 0x30d00108310500108310518720928b30d38f411001083001, 0x8300108310518720928b30d38f41100108310518720928b, 0x49351559761969b71d79f821001083105001001083105001, 0x10518720928b30d38f41100108310518720928b30d38f411, 0x38f41100108310500108310518720928b30d38f001001083, 0x20928b30d38f41149351559700100108310518720928b30d]

private def word25 : Array ℕ := #[0x108310518720928b001083105001001083001083105187, 0x10518700108310518720900108310518720928b001083105, 0x18720928b00108310518720928b30d38f001083105001083, 0x18720928b30d001083105187209001083105187001083105, 0x38f41149351559761969b71d79f8218a39259a7001083105, 0x108300108310500100108310500108310518720928b30d, 0x100108300108310518720928b30d00108310518720928b, 0x83105187209001083105001083105187001083001001083, 0x83105001083105001083105001001083105001083105001, 0x30d38f41149351559700108310500108310518720928b001, 0x8310518720900100108310518720900108310518720928b, 0x108310500108310500108310518720928b001083105001, 0xbafc31cb300108310500108310500108310518720928b30d, 0x38f41149351559761969b71d79f8218a39259a7a29aabb2d, 0x8310518720928b30d38f41149300108310518720928b30d, 0x187001083105187209001001083105187209001083105001, 0x20928b00108310518720928b001083105187209001083105, 0x8310518720928b30d001083001083105001001083105187, 0x18720928b00108310518700108310518720928b30d38f001, 0x8310518720928b30d38f411493515001083105001083105, 0x493515001083105001083105187001083105187209001001, 0x28b30d38f41149351500100108310518720928b30d38f411, 0x83105187209001083105187001083105001083105187209, 0x420c400100108310518720928b00108310518720928b001]

private def word (i : ℕ) : ℕ :=
  let j := i/24
  ((if j<13 then (if j<6 then (if j<3 then (if j<1 then word0 else (if j<2 then word1 else word2)) else (if j<4 then word3 else (if j<5 then word4 else word5))) else (if j<9 then (if j<7 then word6 else (if j<8 then word7 else word8)) else (if j<11 then (if j<10 then word9 else word10) else (if j<12 then word11 else word12)))) else (if j<19 then (if j<16 then (if j<14 then word13 else (if j<15 then word14 else word15)) else (if j<17 then word16 else (if j<18 then word17 else word18))) else (if j<22 then (if j<20 then word19 else (if j<21 then word20 else word21)) else (if j<24 then (if j<23 then word22 else word23) else (if j<25 then word24 else word25))))))[i%24]?.getD 0

def gap (n : ℕ) : ℕ := if n<19968 then (word (n/32) >>> (6*(n%32)))%64 else 0

private def linked (n : ℕ) : Bool := gap n == 0 || (!PrimeFilter.possiblePrime n && gap n == gap (n+1)+1)

set_option maxRecDepth 4096 in
private def cert0 : RowCertificate linked 0 128 :=
  ⟨rowBlock_sound linked 128 0 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert128 : RowCertificate linked 128 256 :=
  ⟨rowBlock_sound linked 128 128 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert256 : RowCertificate linked 256 384 :=
  ⟨rowBlock_sound linked 128 256 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert384 : RowCertificate linked 384 512 :=
  ⟨rowBlock_sound linked 128 384 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert512 : RowCertificate linked 512 640 :=
  ⟨rowBlock_sound linked 128 512 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert640 : RowCertificate linked 640 768 :=
  ⟨rowBlock_sound linked 128 640 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert768 : RowCertificate linked 768 896 :=
  ⟨rowBlock_sound linked 128 768 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert896 : RowCertificate linked 896 1024 :=
  ⟨rowBlock_sound linked 128 896 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert1024 : RowCertificate linked 1024 1152 :=
  ⟨rowBlock_sound linked 128 1024 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert1152 : RowCertificate linked 1152 1280 :=
  ⟨rowBlock_sound linked 128 1152 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert1280 : RowCertificate linked 1280 1408 :=
  ⟨rowBlock_sound linked 128 1280 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert1408 : RowCertificate linked 1408 1536 :=
  ⟨rowBlock_sound linked 128 1408 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert1536 : RowCertificate linked 1536 1664 :=
  ⟨rowBlock_sound linked 128 1536 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert1664 : RowCertificate linked 1664 1792 :=
  ⟨rowBlock_sound linked 128 1664 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert1792 : RowCertificate linked 1792 1920 :=
  ⟨rowBlock_sound linked 128 1792 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert1920 : RowCertificate linked 1920 2048 :=
  ⟨rowBlock_sound linked 128 1920 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert2048 : RowCertificate linked 2048 2176 :=
  ⟨rowBlock_sound linked 128 2048 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert2176 : RowCertificate linked 2176 2304 :=
  ⟨rowBlock_sound linked 128 2176 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert2304 : RowCertificate linked 2304 2432 :=
  ⟨rowBlock_sound linked 128 2304 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert2432 : RowCertificate linked 2432 2560 :=
  ⟨rowBlock_sound linked 128 2432 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert2560 : RowCertificate linked 2560 2688 :=
  ⟨rowBlock_sound linked 128 2560 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert2688 : RowCertificate linked 2688 2816 :=
  ⟨rowBlock_sound linked 128 2688 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert2816 : RowCertificate linked 2816 2944 :=
  ⟨rowBlock_sound linked 128 2816 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert2944 : RowCertificate linked 2944 3072 :=
  ⟨rowBlock_sound linked 128 2944 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert3072 : RowCertificate linked 3072 3200 :=
  ⟨rowBlock_sound linked 128 3072 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert3200 : RowCertificate linked 3200 3328 :=
  ⟨rowBlock_sound linked 128 3200 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert3328 : RowCertificate linked 3328 3456 :=
  ⟨rowBlock_sound linked 128 3328 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert3456 : RowCertificate linked 3456 3584 :=
  ⟨rowBlock_sound linked 128 3456 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert3584 : RowCertificate linked 3584 3712 :=
  ⟨rowBlock_sound linked 128 3584 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert3712 : RowCertificate linked 3712 3840 :=
  ⟨rowBlock_sound linked 128 3712 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert3840 : RowCertificate linked 3840 3968 :=
  ⟨rowBlock_sound linked 128 3840 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert3968 : RowCertificate linked 3968 4096 :=
  ⟨rowBlock_sound linked 128 3968 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert4096 : RowCertificate linked 4096 4224 :=
  ⟨rowBlock_sound linked 128 4096 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert4224 : RowCertificate linked 4224 4352 :=
  ⟨rowBlock_sound linked 128 4224 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert4352 : RowCertificate linked 4352 4480 :=
  ⟨rowBlock_sound linked 128 4352 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert4480 : RowCertificate linked 4480 4608 :=
  ⟨rowBlock_sound linked 128 4480 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert4608 : RowCertificate linked 4608 4736 :=
  ⟨rowBlock_sound linked 128 4608 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert4736 : RowCertificate linked 4736 4864 :=
  ⟨rowBlock_sound linked 128 4736 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert4864 : RowCertificate linked 4864 4992 :=
  ⟨rowBlock_sound linked 128 4864 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert4992 : RowCertificate linked 4992 5120 :=
  ⟨rowBlock_sound linked 128 4992 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert5120 : RowCertificate linked 5120 5248 :=
  ⟨rowBlock_sound linked 128 5120 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert5248 : RowCertificate linked 5248 5376 :=
  ⟨rowBlock_sound linked 128 5248 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert5376 : RowCertificate linked 5376 5504 :=
  ⟨rowBlock_sound linked 128 5376 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert5504 : RowCertificate linked 5504 5632 :=
  ⟨rowBlock_sound linked 128 5504 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert5632 : RowCertificate linked 5632 5760 :=
  ⟨rowBlock_sound linked 128 5632 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert5760 : RowCertificate linked 5760 5888 :=
  ⟨rowBlock_sound linked 128 5760 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert5888 : RowCertificate linked 5888 6016 :=
  ⟨rowBlock_sound linked 128 5888 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert6016 : RowCertificate linked 6016 6144 :=
  ⟨rowBlock_sound linked 128 6016 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert6144 : RowCertificate linked 6144 6272 :=
  ⟨rowBlock_sound linked 128 6144 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert6272 : RowCertificate linked 6272 6400 :=
  ⟨rowBlock_sound linked 128 6272 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert6400 : RowCertificate linked 6400 6528 :=
  ⟨rowBlock_sound linked 128 6400 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert6528 : RowCertificate linked 6528 6656 :=
  ⟨rowBlock_sound linked 128 6528 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert6656 : RowCertificate linked 6656 6784 :=
  ⟨rowBlock_sound linked 128 6656 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert6784 : RowCertificate linked 6784 6912 :=
  ⟨rowBlock_sound linked 128 6784 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert6912 : RowCertificate linked 6912 7040 :=
  ⟨rowBlock_sound linked 128 6912 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert7040 : RowCertificate linked 7040 7168 :=
  ⟨rowBlock_sound linked 128 7040 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert7168 : RowCertificate linked 7168 7296 :=
  ⟨rowBlock_sound linked 128 7168 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert7296 : RowCertificate linked 7296 7424 :=
  ⟨rowBlock_sound linked 128 7296 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert7424 : RowCertificate linked 7424 7552 :=
  ⟨rowBlock_sound linked 128 7424 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert7552 : RowCertificate linked 7552 7680 :=
  ⟨rowBlock_sound linked 128 7552 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert7680 : RowCertificate linked 7680 7808 :=
  ⟨rowBlock_sound linked 128 7680 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert7808 : RowCertificate linked 7808 7936 :=
  ⟨rowBlock_sound linked 128 7808 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert7936 : RowCertificate linked 7936 8064 :=
  ⟨rowBlock_sound linked 128 7936 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert8064 : RowCertificate linked 8064 8192 :=
  ⟨rowBlock_sound linked 128 8064 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert8192 : RowCertificate linked 8192 8320 :=
  ⟨rowBlock_sound linked 128 8192 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert8320 : RowCertificate linked 8320 8448 :=
  ⟨rowBlock_sound linked 128 8320 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert8448 : RowCertificate linked 8448 8576 :=
  ⟨rowBlock_sound linked 128 8448 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert8576 : RowCertificate linked 8576 8704 :=
  ⟨rowBlock_sound linked 128 8576 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert8704 : RowCertificate linked 8704 8832 :=
  ⟨rowBlock_sound linked 128 8704 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert8832 : RowCertificate linked 8832 8960 :=
  ⟨rowBlock_sound linked 128 8832 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert8960 : RowCertificate linked 8960 9088 :=
  ⟨rowBlock_sound linked 128 8960 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert9088 : RowCertificate linked 9088 9216 :=
  ⟨rowBlock_sound linked 128 9088 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert9216 : RowCertificate linked 9216 9344 :=
  ⟨rowBlock_sound linked 128 9216 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert9344 : RowCertificate linked 9344 9472 :=
  ⟨rowBlock_sound linked 128 9344 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert9472 : RowCertificate linked 9472 9600 :=
  ⟨rowBlock_sound linked 128 9472 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert9600 : RowCertificate linked 9600 9728 :=
  ⟨rowBlock_sound linked 128 9600 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert9728 : RowCertificate linked 9728 9856 :=
  ⟨rowBlock_sound linked 128 9728 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert9856 : RowCertificate linked 9856 9984 :=
  ⟨rowBlock_sound linked 128 9856 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert9984 : RowCertificate linked 9984 10112 :=
  ⟨rowBlock_sound linked 128 9984 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert10112 : RowCertificate linked 10112 10240 :=
  ⟨rowBlock_sound linked 128 10112 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert10240 : RowCertificate linked 10240 10368 :=
  ⟨rowBlock_sound linked 128 10240 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert10368 : RowCertificate linked 10368 10496 :=
  ⟨rowBlock_sound linked 128 10368 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert10496 : RowCertificate linked 10496 10624 :=
  ⟨rowBlock_sound linked 128 10496 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert10624 : RowCertificate linked 10624 10752 :=
  ⟨rowBlock_sound linked 128 10624 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert10752 : RowCertificate linked 10752 10880 :=
  ⟨rowBlock_sound linked 128 10752 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert10880 : RowCertificate linked 10880 11008 :=
  ⟨rowBlock_sound linked 128 10880 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert11008 : RowCertificate linked 11008 11136 :=
  ⟨rowBlock_sound linked 128 11008 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert11136 : RowCertificate linked 11136 11264 :=
  ⟨rowBlock_sound linked 128 11136 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert11264 : RowCertificate linked 11264 11392 :=
  ⟨rowBlock_sound linked 128 11264 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert11392 : RowCertificate linked 11392 11520 :=
  ⟨rowBlock_sound linked 128 11392 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert11520 : RowCertificate linked 11520 11648 :=
  ⟨rowBlock_sound linked 128 11520 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert11648 : RowCertificate linked 11648 11776 :=
  ⟨rowBlock_sound linked 128 11648 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert11776 : RowCertificate linked 11776 11904 :=
  ⟨rowBlock_sound linked 128 11776 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert11904 : RowCertificate linked 11904 12032 :=
  ⟨rowBlock_sound linked 128 11904 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert12032 : RowCertificate linked 12032 12160 :=
  ⟨rowBlock_sound linked 128 12032 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert12160 : RowCertificate linked 12160 12288 :=
  ⟨rowBlock_sound linked 128 12160 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert12288 : RowCertificate linked 12288 12416 :=
  ⟨rowBlock_sound linked 128 12288 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert12416 : RowCertificate linked 12416 12544 :=
  ⟨rowBlock_sound linked 128 12416 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert12544 : RowCertificate linked 12544 12672 :=
  ⟨rowBlock_sound linked 128 12544 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert12672 : RowCertificate linked 12672 12800 :=
  ⟨rowBlock_sound linked 128 12672 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert12800 : RowCertificate linked 12800 12928 :=
  ⟨rowBlock_sound linked 128 12800 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert12928 : RowCertificate linked 12928 13056 :=
  ⟨rowBlock_sound linked 128 12928 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert13056 : RowCertificate linked 13056 13184 :=
  ⟨rowBlock_sound linked 128 13056 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert13184 : RowCertificate linked 13184 13312 :=
  ⟨rowBlock_sound linked 128 13184 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert13312 : RowCertificate linked 13312 13440 :=
  ⟨rowBlock_sound linked 128 13312 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert13440 : RowCertificate linked 13440 13568 :=
  ⟨rowBlock_sound linked 128 13440 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert13568 : RowCertificate linked 13568 13696 :=
  ⟨rowBlock_sound linked 128 13568 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert13696 : RowCertificate linked 13696 13824 :=
  ⟨rowBlock_sound linked 128 13696 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert13824 : RowCertificate linked 13824 13952 :=
  ⟨rowBlock_sound linked 128 13824 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert13952 : RowCertificate linked 13952 14080 :=
  ⟨rowBlock_sound linked 128 13952 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert14080 : RowCertificate linked 14080 14208 :=
  ⟨rowBlock_sound linked 128 14080 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert14208 : RowCertificate linked 14208 14336 :=
  ⟨rowBlock_sound linked 128 14208 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert14336 : RowCertificate linked 14336 14464 :=
  ⟨rowBlock_sound linked 128 14336 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert14464 : RowCertificate linked 14464 14592 :=
  ⟨rowBlock_sound linked 128 14464 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert14592 : RowCertificate linked 14592 14720 :=
  ⟨rowBlock_sound linked 128 14592 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert14720 : RowCertificate linked 14720 14848 :=
  ⟨rowBlock_sound linked 128 14720 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert14848 : RowCertificate linked 14848 14976 :=
  ⟨rowBlock_sound linked 128 14848 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert14976 : RowCertificate linked 14976 15104 :=
  ⟨rowBlock_sound linked 128 14976 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert15104 : RowCertificate linked 15104 15232 :=
  ⟨rowBlock_sound linked 128 15104 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert15232 : RowCertificate linked 15232 15360 :=
  ⟨rowBlock_sound linked 128 15232 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert15360 : RowCertificate linked 15360 15488 :=
  ⟨rowBlock_sound linked 128 15360 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert15488 : RowCertificate linked 15488 15616 :=
  ⟨rowBlock_sound linked 128 15488 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert15616 : RowCertificate linked 15616 15744 :=
  ⟨rowBlock_sound linked 128 15616 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert15744 : RowCertificate linked 15744 15872 :=
  ⟨rowBlock_sound linked 128 15744 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert15872 : RowCertificate linked 15872 16000 :=
  ⟨rowBlock_sound linked 128 15872 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert16000 : RowCertificate linked 16000 16128 :=
  ⟨rowBlock_sound linked 128 16000 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert16128 : RowCertificate linked 16128 16256 :=
  ⟨rowBlock_sound linked 128 16128 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert16256 : RowCertificate linked 16256 16384 :=
  ⟨rowBlock_sound linked 128 16256 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert16384 : RowCertificate linked 16384 16512 :=
  ⟨rowBlock_sound linked 128 16384 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert16512 : RowCertificate linked 16512 16640 :=
  ⟨rowBlock_sound linked 128 16512 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert16640 : RowCertificate linked 16640 16768 :=
  ⟨rowBlock_sound linked 128 16640 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert16768 : RowCertificate linked 16768 16896 :=
  ⟨rowBlock_sound linked 128 16768 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert16896 : RowCertificate linked 16896 17024 :=
  ⟨rowBlock_sound linked 128 16896 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert17024 : RowCertificate linked 17024 17152 :=
  ⟨rowBlock_sound linked 128 17024 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert17152 : RowCertificate linked 17152 17280 :=
  ⟨rowBlock_sound linked 128 17152 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert17280 : RowCertificate linked 17280 17408 :=
  ⟨rowBlock_sound linked 128 17280 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert17408 : RowCertificate linked 17408 17536 :=
  ⟨rowBlock_sound linked 128 17408 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert17536 : RowCertificate linked 17536 17664 :=
  ⟨rowBlock_sound linked 128 17536 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert17664 : RowCertificate linked 17664 17792 :=
  ⟨rowBlock_sound linked 128 17664 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert17792 : RowCertificate linked 17792 17920 :=
  ⟨rowBlock_sound linked 128 17792 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert17920 : RowCertificate linked 17920 18048 :=
  ⟨rowBlock_sound linked 128 17920 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert18048 : RowCertificate linked 18048 18176 :=
  ⟨rowBlock_sound linked 128 18048 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert18176 : RowCertificate linked 18176 18304 :=
  ⟨rowBlock_sound linked 128 18176 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert18304 : RowCertificate linked 18304 18432 :=
  ⟨rowBlock_sound linked 128 18304 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert18432 : RowCertificate linked 18432 18560 :=
  ⟨rowBlock_sound linked 128 18432 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert18560 : RowCertificate linked 18560 18688 :=
  ⟨rowBlock_sound linked 128 18560 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert18688 : RowCertificate linked 18688 18816 :=
  ⟨rowBlock_sound linked 128 18688 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert18816 : RowCertificate linked 18816 18944 :=
  ⟨rowBlock_sound linked 128 18816 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert18944 : RowCertificate linked 18944 19072 :=
  ⟨rowBlock_sound linked 128 18944 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert19072 : RowCertificate linked 19072 19200 :=
  ⟨rowBlock_sound linked 128 19072 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert19200 : RowCertificate linked 19200 19328 :=
  ⟨rowBlock_sound linked 128 19200 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert19328 : RowCertificate linked 19328 19456 :=
  ⟨rowBlock_sound linked 128 19328 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert19456 : RowCertificate linked 19456 19584 :=
  ⟨rowBlock_sound linked 128 19456 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert19584 : RowCertificate linked 19584 19712 :=
  ⟨rowBlock_sound linked 128 19584 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert19712 : RowCertificate linked 19712 19840 :=
  ⟨rowBlock_sound linked 128 19712 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert19840 : RowCertificate linked 19840 19968 :=
  ⟨rowBlock_sound linked 128 19840 (by decide +kernel)⟩

private theorem table : RowSpan linked 0 19968 :=
  (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join cert0.checked cert128.checked) (RowSpan.join cert256.checked cert384.checked)) (RowSpan.join (RowSpan.join cert512.checked cert640.checked) (RowSpan.join cert768.checked (RowSpan.join cert896.checked cert1024.checked)))) (RowSpan.join (RowSpan.join (RowSpan.join cert1152.checked cert1280.checked) (RowSpan.join cert1408.checked (RowSpan.join cert1536.checked cert1664.checked))) (RowSpan.join (RowSpan.join cert1792.checked cert1920.checked) (RowSpan.join cert2048.checked (RowSpan.join cert2176.checked cert2304.checked))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join cert2432.checked cert2560.checked) (RowSpan.join cert2688.checked (RowSpan.join cert2816.checked cert2944.checked))) (RowSpan.join (RowSpan.join cert3072.checked cert3200.checked) (RowSpan.join cert3328.checked (RowSpan.join cert3456.checked cert3584.checked)))) (RowSpan.join (RowSpan.join (RowSpan.join cert3712.checked cert3840.checked) (RowSpan.join cert3968.checked (RowSpan.join cert4096.checked cert4224.checked))) (RowSpan.join (RowSpan.join cert4352.checked cert4480.checked) (RowSpan.join cert4608.checked (RowSpan.join cert4736.checked cert4864.checked)))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join cert4992.checked cert5120.checked) (RowSpan.join cert5248.checked cert5376.checked)) (RowSpan.join (RowSpan.join cert5504.checked cert5632.checked) (RowSpan.join cert5760.checked (RowSpan.join cert5888.checked cert6016.checked)))) (RowSpan.join (RowSpan.join (RowSpan.join cert6144.checked cert6272.checked) (RowSpan.join cert6400.checked (RowSpan.join cert6528.checked cert6656.checked))) (RowSpan.join (RowSpan.join cert6784.checked cert6912.checked) (RowSpan.join cert7040.checked (RowSpan.join cert7168.checked cert7296.checked))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join cert7424.checked cert7552.checked) (RowSpan.join cert7680.checked (RowSpan.join cert7808.checked cert7936.checked))) (RowSpan.join (RowSpan.join cert8064.checked cert8192.checked) (RowSpan.join cert8320.checked (RowSpan.join cert8448.checked cert8576.checked)))) (RowSpan.join (RowSpan.join (RowSpan.join cert8704.checked cert8832.checked) (RowSpan.join cert8960.checked (RowSpan.join cert9088.checked cert9216.checked))) (RowSpan.join (RowSpan.join cert9344.checked cert9472.checked) (RowSpan.join cert9600.checked (RowSpan.join cert9728.checked cert9856.checked))))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join cert9984.checked cert10112.checked) (RowSpan.join cert10240.checked cert10368.checked)) (RowSpan.join (RowSpan.join cert10496.checked cert10624.checked) (RowSpan.join cert10752.checked (RowSpan.join cert10880.checked cert11008.checked)))) (RowSpan.join (RowSpan.join (RowSpan.join cert11136.checked cert11264.checked) (RowSpan.join cert11392.checked (RowSpan.join cert11520.checked cert11648.checked))) (RowSpan.join (RowSpan.join cert11776.checked cert11904.checked) (RowSpan.join cert12032.checked (RowSpan.join cert12160.checked cert12288.checked))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join cert12416.checked cert12544.checked) (RowSpan.join cert12672.checked (RowSpan.join cert12800.checked cert12928.checked))) (RowSpan.join (RowSpan.join cert13056.checked cert13184.checked) (RowSpan.join cert13312.checked (RowSpan.join cert13440.checked cert13568.checked)))) (RowSpan.join (RowSpan.join (RowSpan.join cert13696.checked cert13824.checked) (RowSpan.join cert13952.checked (RowSpan.join cert14080.checked cert14208.checked))) (RowSpan.join (RowSpan.join cert14336.checked cert14464.checked) (RowSpan.join cert14592.checked (RowSpan.join cert14720.checked cert14848.checked)))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join cert14976.checked cert15104.checked) (RowSpan.join cert15232.checked cert15360.checked)) (RowSpan.join (RowSpan.join cert15488.checked cert15616.checked) (RowSpan.join cert15744.checked (RowSpan.join cert15872.checked cert16000.checked)))) (RowSpan.join (RowSpan.join (RowSpan.join cert16128.checked cert16256.checked) (RowSpan.join cert16384.checked (RowSpan.join cert16512.checked cert16640.checked))) (RowSpan.join (RowSpan.join cert16768.checked cert16896.checked) (RowSpan.join cert17024.checked (RowSpan.join cert17152.checked cert17280.checked))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join cert17408.checked cert17536.checked) (RowSpan.join cert17664.checked (RowSpan.join cert17792.checked cert17920.checked))) (RowSpan.join (RowSpan.join cert18048.checked cert18176.checked) (RowSpan.join cert18304.checked (RowSpan.join cert18432.checked cert18560.checked)))) (RowSpan.join (RowSpan.join (RowSpan.join cert18688.checked cert18816.checked) (RowSpan.join cert18944.checked (RowSpan.join cert19072.checked cert19200.checked))) (RowSpan.join (RowSpan.join cert19328.checked cert19456.checked) (RowSpan.join cert19584.checked (RowSpan.join cert19712.checked cert19840.checked))))))))

private theorem gap_step {n : ℕ} (h : 0<gap n) : PrimeFilter.possiblePrime n=false ∧ gap n=gap (n+1)+1 := by
  have low : n<19968 := by by_contra! hx; simp [gap,not_lt.mpr hx] at h
  have hl := table n (by omega) low
  simpa [linked,Nat.ne_of_gt h] using hl

/-- Skipping a composite interval keeps every possible prime in the enumeration. -/
theorem reach {p : ℕ} (hp : p.Prime) (n : ℕ) (hn : n≤p) : n+gap n≤p := by
  induction h : p-n generalizing n with
  | zero =>
    have he : n=p := by omega
    subst n
    by_cases hz : gap p=0
    · simp [hz]
    · have hc := (gap_step (Nat.pos_of_ne_zero hz)).1
      simp [PrimeFilter.possiblePrime_prime p hp] at hc
  | succ d ih =>
    by_cases hz : gap n=0
    · simpa [hz] using hn
    · have hc := (gap_step (Nat.pos_of_ne_zero hz)).2
      have next := ih (n+1) (by omega) (by omega)
      omega

end A340230.PrimeGaps
end

section

namespace A340230.ExactEnumeration

private def select (key t : ℕ) (xs : List ℕ) : List ℕ := if t=key then xs else divisorChoices t

private theorem select_eq {k : ℕ} {xs : List ℕ} (hc : xs=divisorChoices k) (t : ℕ) : select k t xs=divisorChoices t := by
  unfold select; split <;> simp_all

private theorem list1 : [] = divisorChoices 1 := by decide +kernel

private theorem list2 : [2] = divisorChoices 2 := by decide +kernel

private theorem list3 : [3] = divisorChoices 3 := by decide +kernel

private theorem list4 : [2,4] = divisorChoices 4 := by decide +kernel

private theorem list6 : [2,3,6] = divisorChoices 6 := by decide +kernel

private theorem list8 : [2,4,8] = divisorChoices 8 := by decide +kernel

private theorem list9 : [3,9] = divisorChoices 9 := by decide +kernel

private theorem list12 : [2,3,4,6,12] = divisorChoices 12 := by decide +kernel

private theorem list16 : [2,4,8,16] = divisorChoices 16 := by decide +kernel

private theorem list18 : [2,3,6,9,18] = divisorChoices 18 := by decide +kernel

private theorem list24 : [2,3,4,6,8,12,24] = divisorChoices 24 := by decide +kernel

private theorem list32 : [2,4,8,16,32] = divisorChoices 32 := by decide +kernel

private theorem list36 : [2,3,4,6,9,12,18,36] = divisorChoices 36 := by decide +kernel

private theorem list48 : [2,3,4,6,8,12,16,24,48] = divisorChoices 48 := by decide +kernel

private theorem list64 : [2,4,8,16,32,64] = divisorChoices 64 := by decide +kernel

private theorem list72 : [2,3,4,6,8,9,12,18,24,36,72] = divisorChoices 72 := by decide +kernel

private theorem list96 : [2,3,4,6,8,12,16,24,32,48,96] = divisorChoices 96 := by decide +kernel

private theorem list128 : [2,4,8,16,32,64,128] = divisorChoices 128 := by decide +kernel

private theorem list144 : [2,3,4,6,8,9,12,16,18,24,36,48,72,144] = divisorChoices 144 := by decide +kernel

private theorem list192 : [2,3,4,6,8,12,16,24,32,48,64,96,192] = divisorChoices 192 := by decide +kernel

private theorem list256 : [2,4,8,16,32,64,128,256] = divisorChoices 256 := by decide +kernel

private theorem list288 : [2,3,4,6,8,9,12,16,18,24,32,36,48,72,96,144,288] = divisorChoices 288 := by decide +kernel

private theorem list384 : [2,3,4,6,8,12,16,24,32,48,64,96,128,192,384] = divisorChoices 384 := by decide +kernel

private theorem list512 : [2,4,8,16,32,64,128,256,512] = divisorChoices 512 := by decide +kernel

private theorem list576 : [2,3,4,6,8,9,12,16,18,24,32,36,48,64,72,96,144,192,288,576] = divisorChoices 576 := by decide +kernel

private theorem list768 : [2,3,4,6,8,12,16,24,32,48,64,96,128,192,256,384,768] = divisorChoices 768 := by decide +kernel

private theorem list1152 : [2,3,4,6,8,9,12,16,18,24,32,36,48,64,72,96,128,144,192,288,384,576,1152] = divisorChoices 1152 := by decide +kernel

private theorem list1536 : [2,3,4,6,8,12,16,24,32,48,64,96,128,192,256,384,512,768,1536] = divisorChoices 1536 := by decide +kernel

def fastChoices (t : ℕ) : List ℕ :=
  (if t<64 then (if t<12 then (if t<4 then (if t<2 then select 1 t [] else (if t<3 then select 2 t [2] else select 3 t [3])) else (if t<8 then (if t<6 then select 4 t [2,4] else select 6 t [2,3,6]) else (if t<9 then select 8 t [2,4,8] else select 9 t [3,9]))) else (if t<24 then (if t<16 then select 12 t [2,3,4,6,12] else (if t<18 then select 16 t [2,4,8,16] else select 18 t [2,3,6,9,18])) else (if t<36 then (if t<32 then select 24 t [2,3,4,6,8,12,24] else select 32 t [2,4,8,16,32]) else (if t<48 then select 36 t [2,3,4,6,9,12,18,36] else select 48 t [2,3,4,6,8,12,16,24,48])))) else (if t<288 then (if t<128 then (if t<72 then select 64 t [2,4,8,16,32,64] else (if t<96 then select 72 t [2,3,4,6,8,9,12,18,24,36,72] else select 96 t [2,3,4,6,8,12,16,24,32,48,96])) else (if t<192 then (if t<144 then select 128 t [2,4,8,16,32,64,128] else select 144 t [2,3,4,6,8,9,12,16,18,24,36,48,72,144]) else (if t<256 then select 192 t [2,3,4,6,8,12,16,24,32,48,64,96,192] else select 256 t [2,4,8,16,32,64,128,256]))) else (if t<576 then (if t<384 then select 288 t [2,3,4,6,8,9,12,16,18,24,32,36,48,72,96,144,288] else (if t<512 then select 384 t [2,3,4,6,8,12,16,24,32,48,64,96,128,192,384] else select 512 t [2,4,8,16,32,64,128,256,512])) else (if t<1152 then (if t<768 then select 576 t [2,3,4,6,8,9,12,16,18,24,32,36,48,64,72,96,144,192,288,576] else select 768 t [2,3,4,6,8,12,16,24,32,48,64,96,128,192,256,384,768]) else (if t<1536 then select 1152 t [2,3,4,6,8,9,12,16,18,24,32,36,48,64,72,96,128,144,192,288,384,576,1152] else select 1536 t [2,3,4,6,8,12,16,24,32,48,64,96,128,192,256,384,512,768,1536])))))

theorem fastChoices_eq (t : ℕ) : fastChoices t=divisorChoices t := by
  unfold fastChoices
  exact (if h : t<64 then by rw [if_pos h]; exact (if h : t<12 then by rw [if_pos h]; exact (if h : t<4 then by rw [if_pos h]; exact (if h : t<2 then by rw [if_pos h]; exact select_eq list1 t else by rw [if_neg h]; exact (if h : t<3 then by rw [if_pos h]; exact select_eq list2 t else by rw [if_neg h]; exact select_eq list3 t)) else by rw [if_neg h]; exact (if h : t<8 then by rw [if_pos h]; exact (if h : t<6 then by rw [if_pos h]; exact select_eq list4 t else by rw [if_neg h]; exact select_eq list6 t) else by rw [if_neg h]; exact (if h : t<9 then by rw [if_pos h]; exact select_eq list8 t else by rw [if_neg h]; exact select_eq list9 t))) else by rw [if_neg h]; exact (if h : t<24 then by rw [if_pos h]; exact (if h : t<16 then by rw [if_pos h]; exact select_eq list12 t else by rw [if_neg h]; exact (if h : t<18 then by rw [if_pos h]; exact select_eq list16 t else by rw [if_neg h]; exact select_eq list18 t)) else by rw [if_neg h]; exact (if h : t<36 then by rw [if_pos h]; exact (if h : t<32 then by rw [if_pos h]; exact select_eq list24 t else by rw [if_neg h]; exact select_eq list32 t) else by rw [if_neg h]; exact (if h : t<48 then by rw [if_pos h]; exact select_eq list36 t else by rw [if_neg h]; exact select_eq list48 t)))) else by rw [if_neg h]; exact (if h : t<288 then by rw [if_pos h]; exact (if h : t<128 then by rw [if_pos h]; exact (if h : t<72 then by rw [if_pos h]; exact select_eq list64 t else by rw [if_neg h]; exact (if h : t<96 then by rw [if_pos h]; exact select_eq list72 t else by rw [if_neg h]; exact select_eq list96 t)) else by rw [if_neg h]; exact (if h : t<192 then by rw [if_pos h]; exact (if h : t<144 then by rw [if_pos h]; exact select_eq list128 t else by rw [if_neg h]; exact select_eq list144 t) else by rw [if_neg h]; exact (if h : t<256 then by rw [if_pos h]; exact select_eq list192 t else by rw [if_neg h]; exact select_eq list256 t))) else by rw [if_neg h]; exact (if h : t<576 then by rw [if_pos h]; exact (if h : t<384 then by rw [if_pos h]; exact select_eq list288 t else by rw [if_neg h]; exact (if h : t<512 then by rw [if_pos h]; exact select_eq list384 t else by rw [if_neg h]; exact select_eq list512 t)) else by rw [if_neg h]; exact (if h : t<1152 then by rw [if_pos h]; exact (if h : t<768 then by rw [if_pos h]; exact select_eq list576 t else by rw [if_neg h]; exact select_eq list768 t) else by rw [if_neg h]; exact (if h : t<1536 then by rw [if_pos h]; exact select_eq list1152 t else by rw [if_neg h]; exact select_eq list1536 t)))))

theorem mem_fastChoices (d u : ℕ) (hd : 2 ≤ d) (hu : 0 < u) :
    d ∈ fastChoices (d*u) := fastChoices_eq (d*u) ▸ mem_divisorChoices d u hd hu

end A340230.ExactEnumeration
end

section

namespace A340230.PrimeScan
open ExactEnumeration

/-- The next admissible integer is known to lie at or before the next prime. -/
def walk (yes : ℕ → Bool) (cap e : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel+1, lo =>
    let p := lo+PrimeGaps.gap lo
    if p^e≤cap then yes p && walk yes cap e fuel (p+1) else true

theorem walk_mem (yes : ℕ → Bool) (cap e fuel lo p : ℕ) (hp : p.Prime) (hl : lo≤p)
    (hc : p^e≤cap) (hf : p-lo<fuel) (hh : walk yes cap e fuel lo=true) : yes p=true := by
  induction fuel generalizing lo with
  | zero => omega
  | succ fuel ih =>
    let x := lo+PrimeGaps.gap lo
    have hx : x≤p := PrimeGaps.reach hp lo hl
    have he := (Nat.pow_le_pow_left hx e).trans hc
    change (if x^e≤cap then yes x && walk yes cap e fuel (x+1) else true)=true at hh
    rw [if_pos he,Bool.and_eq_true] at hh
    by_cases hxp : x=p
    · simpa [hxp] using hh.1
    · apply ih (x+1) (by omega) (by dsimp [x] at *; omega) hh.2

private theorem walk_mono (f g : ℕ → Bool) (fg : ∀ p, f p=true → g p=true)
    (cap e fuel lo : ℕ) (h : walk f cap e fuel lo=true) : walk g cap e fuel lo=true := by
  induction fuel generalizing lo with
  | zero => rfl
  | succ fuel ih =>
    let x := lo+PrimeGaps.gap lo
    by_cases hc : x^e≤cap
    · simp only [walk,show (lo+PrimeGaps.gap lo)^e≤cap from hc, if_true,Bool.and_eq_true] at h ⊢
      exact ⟨fg _ h.1, ih _ h.2⟩
    · simp [walk,show ¬(lo+PrimeGaps.gap lo)^e≤cap from hc]

def branch (B : ℕ) (allowed reject : ℕ → Bool) (next : ℕ → ℕ → ℕ → Bool) (t lo b d : ℕ) : Bool :=
  let e := d-1
  let u := t/d
  if u=1 then walk (fun p => let q := b*p^e; !allowed q || reject q) (B/b) e (B+1) lo else
    walk (fun p => next u (p+1) (b*p^e)) (B/b) (e+needed u) (B+1) lo

def tree (B : ℕ) (allowed reject : ℕ → Bool) (known : ℕ → ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, t, lo, b => known 0 t lo b || (decide (t=1) && reject b)
  | depth+1, t, lo, b => known (depth+1) t lo b ||
    (if t=1 then reject b else (fastChoices t).all fun d =>
      branch B allowed reject (tree B allowed reject known depth) t lo b d)

def empty (_ _ _ _ : ℕ) : Bool := false

private theorem count_pos {lo t n : ℕ} (c : DivisorChain lo t n) : 0<t := by
  induction c with
  | one => decide
  | step hp hl he tail ih => exact Nat.mul_pos (by omega) ih

private theorem tail_one {lo t n : ℕ} (c : DivisorChain lo t n) (ht : t=1) : n=1 := by
  cases c with
  | one => rfl
  | @step lo p e t u hp hl he tail =>
    have := count_pos tail
    have := Nat.mul_le_mul_left (e+1) this
    omega

theorem tree_sound (B : ℕ) (allowed reject : ℕ → Bool) (depth t lo n b : ℕ)
    (hb : 0<b) (c : DivisorChain lo t n) (bound : b*n≤B) (valid : allowed (b*n)=true)
    (h : tree B allowed reject empty depth t lo b=true) : reject (b*n)=true := by
  induction depth generalizing t lo n b with
  | zero =>
    simp only [tree,empty,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at h
    simpa [tail_one c h.1] using h.2
  | succ depth ih =>
    cases c with
    | one => simpa [tree,empty] using h
    | @step lo p e t u hp hlp he tail =>
      have ht := count_pos tail
      have hne : (e+1)*t ≠ 1 := by
        have := Nat.mul_le_mul_left (e+1) ht
        omega
      simp only [tree,empty,Bool.false_or,if_neg hne,List.all_eq_true] at h
      have br := h (e+1) (mem_fastChoices (e+1) t (by omega) ht)
      have rest : ((e+1)*t)/(e+1)=t := Nat.mul_div_cancel_left _ (by omega)
      have lowerBound : p^(needed t)≤u := (Nat.pow_le_pow_left (by omega : p≤p+1) _).trans
        (tail.rough_power (by omega) (needed_bound t))
      have cap : p^(e+needed t) ≤ B/b := by
        apply (Nat.le_div_iff_mul_le hb).mpr
        rw [pow_add,Nat.mul_comm _ b]
        exact (Nat.mul_le_mul_left b (Nat.mul_le_mul_left _ lowerBound)).trans bound
      have pb : p ≤ B := (Nat.le_self_pow (by omega : e+needed t ≠ 0) p).trans
        (cap.trans (Nat.div_le_self _ _))
      by_cases hone : t=1
      · have hu := tail_one tail hone
        subst u
        simp only [Nat.mul_one] at bound valid ⊢
        simp only [branch,rest,Nat.add_sub_cancel,if_pos hone] at br
        have last : p^e ≤ B/b := (Nat.le_div_iff_mul_le hb).mpr (by simpa [Nat.mul_comm] using bound)
        have hh := walk_mem _ _ _ _ _ p hp hlp last (by omega) br
        simpa [valid] using hh
      · simp only [branch,rest,Nat.add_sub_cancel,if_neg hone] at br
        have hh := walk_mem _ _ _ _ _ p hp hlp cap (by omega) br
        have next := ih t (p+1) u (b*p^e) (Nat.mul_pos hb (pow_pos hp.pos e)) tail
          (by simpa [Nat.mul_assoc] using bound) (by simpa [Nat.mul_assoc] using valid) hh
        simpa [Nat.mul_assoc] using next

theorem expand (B : ℕ) (allowed reject : ℕ → Bool) (known : ℕ → ℕ → ℕ → ℕ → Bool)
    (hk : ∀ d t lo b, known d t lo b=true → tree B allowed reject empty d t lo b=true)
    (d t lo b : ℕ) (h : tree B allowed reject known d t lo b=true) :
    tree B allowed reject empty d t lo b=true := by
  induction d generalizing t lo b with
  | zero =>
    simp only [tree,Bool.or_eq_true] at h
    simp only [tree,empty,Bool.false_or] at hk ⊢
    exact h.elim (hk _ _ _ _) id
  | succ d ih =>
    simp only [tree,Bool.or_eq_true] at h
    rcases h with hk' | h
    · exact hk _ _ _ _ hk'
    simp only [tree,empty,Bool.false_or]
    by_cases ht : t=1
    · simpa only [if_pos ht] using (show reject b=true by simpa only [if_pos ht] using h)
    · simp only [if_neg ht,List.all_eq_true] at h ⊢
      intro e he
      have hh := h e he
      by_cases hu : t/e=1
      · simpa only [branch,if_pos hu] using hh
      · simp only [branch,if_neg hu] at hh ⊢
        exact walk_mono _ _ (fun p => ih _ _ _) _ _ _ _ hh

end A340230.PrimeScan
end

section

namespace A340230.FourTree

def firstMask : ℕ := 0x10721710415a2da05cbc84fa1b70135b2178303a82df89fd9f39e0effcf072495028a

private theorem first_small : ∀ p : Fin 211, p.val.Prime → p.val∣firstMask := by decide +kernel

private theorem first_sound (n t : ℕ) (hn : n≠0) (ht : n.divisors.card=t) :
    FourSieve.viable 211 firstMask 8 n t=true :=
  FourSieve.viable_sound (by decide) (fun p hp hl => first_small ⟨p,hl⟩ hp) _ _ _ hn ht

def secondMask : ℕ := 0x613a0497aa700632594668d2175f6874157ab081f7d649a3e936c6608f20575cb03949974ef1fb62db814d5fdf2c0d0e2d0abb2b26e8cc08403e32336e4bf96f1ffa1b71d1f4c342dc3812e17d7035b9e93905bff2c1a6de

private theorem second_small : ∀ p : Fin 521, p.val.Prime → p.val∣secondMask := by decide +kernel

private theorem second_sound (n t : ℕ) (hn : n≠0) (ht : n.divisors.card=t) :
    FourSieve.viable 521 secondMask 8 n t=true :=
  FourSieve.viable_sound (by decide) (fun p hp hl => second_small ⟨p,hl⟩ hp) _ _ _ hn ht

def admitted (q : ℕ) : Bool := q%8==3 && FourTriple.wheel q

def reject (q : ℕ) : Bool :=
  !FourGate.possible ((q-1)/2) || !FourGate.possible (q-2) ||
  !(FourSieve.viable 211 firstMask 8 ((q-1)/2) 64) ||
  !(FourSieve.viable 521 secondMask 8 (q-2) 64) ||
  !(FourSieve.viable 521 secondMask 8 ((q-1)/2) 64) ||
  !(FourSieve.viable 521 secondMask 8 (q-3) 32) ||
  !(FourSieve.viable 521 secondMask 8 (q-4) 16) ||
  !(FourSieve.viable 521 secondMask 8 (q-5) 8) ||
  !(FourSieve.viable 521 secondMask 8 (q-6) 4)

theorem reject_false {m : ℕ} (hm : 0 < m) (h8 : m%8=5)
    (h : ∀ i<7, (m+i).divisors.card=2^i*4) : reject (m+6)=false := by
  have h3 : (m+3).divisors.card=32 := by simpa using h 3 (by decide)
  have h4 : (m+4).divisors.card=64 := by simpa using h 4 (by decide)
  have h5 : (m+5).divisors.card=128 := by simpa using h 5 (by decide)
  let u := (m+5)/2
  have h2u : 2*u=m+5 := by dsimp [u]; omega
  have cop : Nat.Coprime 2 u := Nat.prime_two.coprime_iff_not_dvd.mpr (by dsimp [u]; omega)
  have mul := cop.card_divisors_mul
  rw [h2u,h5,show (2:ℕ).divisors.card=2 by decide] at mul
  have hu : u.divisors.card=64 := by omega
  have u0 : u≠0 := by dsimp [u]; omega
  have q1 : (m+6-1)/2=u := by rfl
  have q2 : m+6-2=m+4 := by omega
  have q3 : m+6-3=m+3 := by omega
  have h0 : m.divisors.card=4 := by simpa using h 0 (by decide)
  have h1 : (m+1).divisors.card=8 := by simpa using h 1 (by decide)
  have h2 : (m+2).divisors.card=16 := by simpa using h 2 (by decide)
  have q4 : m+6-4=m+2 := by omega
  have q5 : m+6-5=m+1 := by omega
  have q6 : m+6-6=m := by omega
  simp only [reject,q1,q2,q3,q4,q5,q6,FourGate.possible_sound u0 hu,
    FourGate.possible_sound (by omega : m+4≠0) h4,first_sound u 64 u0 hu,second_sound _ _ (by omega) h4,
    second_sound _ _ (by omega) h3,second_sound _ _ u0 hu,second_sound _ _ (by omega) h2,
    second_sound _ _ (by omega) h1,second_sound m _ (by omega) h0,Bool.not_true,Bool.false_or]

abbrev bound := 213536830506

def subtree (known : ℕ → ℕ → ℕ → ℕ → Bool) := PrimeScan.tree bound admitted reject known

def search : Bool := subtree PrimeScan.empty 9 256 3 1

theorem exclude (checked : search=true) {m : ℕ} (hm : 0 < m) (small : m<213536830501)
    (h8 : m%8=5) (h : ∀ i<7,(m+i).divisors.card=2^i*4) : False := by
  have h6 : (m+6).divisors.card=256 := by simpa using h 6 (by decide)
  have rough (p : ℕ) (hp : p.Prime) (hd : p∣m+6) : 3≤p := by
    have low := hp.two_le
    by_contra! hlt
    have he : p=2 := by omega
    subst p
    omega
  have c := divisorChain_of_pos (m+6) 3 (by omega) rough
  rw [h6] at c
  have allowed : admitted (1*(m+6))=true := by
    simp [admitted,FourTriple.wheel_accepts h,show (m+6)%8=3 by omega]
  have r := PrimeScan.tree_sound bound admitted reject 9 256 3 (m+6) 1 (by decide) c
    (by change 1*(m+6)≤213536830506; omega) allowed checked
  simp [reject_false hm h8 h] at r

end A340230.FourTree
end

section

namespace A340230.FourLeaf

/-! Congruence classes for the last prime of a four-divisor anchor. Inverses
are packed once at the actual moduli, and each accumulator lookup uses its
own residue class. -/

private def inv16 (a : ℕ) : ℕ := (0xf050309070d0b010 >>> (4*(a%16))) % 16
private theorem inverse16 (a : ℕ) (odd : a%2=1) : a*inv16 a%16=1 := by
  have check : ∀ x : Fin 16, x.val%2=1 → x.val*inv16 x.val%16=1 := by decide +kernel
  have h := check ⟨a%16,Nat.mod_lt _ (by decide)⟩
    (by simpa only [Nat.mod_mod_of_dvd a (by decide : 2∣16)] using odd)
  change a%16 * inv16 (a%16) % 16=1 at h
  simpa only [inv16,Nat.mod_mod,Nat.mod_mul_mod] using h

private def inv256 (a : ℕ) : ℕ := (0xff00550033004900c7005d003b0011000f00e500c3005900d700ed00cb0021001f00750053006900e7007d005b0031002f000500e3007900f7000d00eb0041003f0095007300890007009d007b0051004f0025000300990017002d000b0061005f00b5009300a9002700bd009b0071006f0045002300b90037004d002b0081007f00d500b300c9004700dd00bb0091008f0065004300d90057006d004b00a1009f00f500d300e9006700fd00db00b100af0085006300f90077008d006b00c100bf001500f300090087001d00fb00d100cf00a500830019009700ad008b00e100df00350013002900a7003d001b00f100ef00c500a3003900b700cd00ab000100 >>> (8*(a%256))) % 256
private theorem inverse256 (a : ℕ) (odd : a%2=1) : a*inv256 a%256=1 := by
  have check : ∀ x : Fin 256, x.val%2=1 → x.val*inv256 x.val%256=1 := by decide +kernel
  have h := check ⟨a%256,Nat.mod_lt _ (by decide)⟩
    (by simpa only [Nat.mod_mod_of_dvd a (by decide : 2∣256)] using odd)
  change a%256 * inv256 (a%256) % 256=1 at h
  simpa only [inv256,Nat.mod_mod,Nat.mod_mul_mod] using h

private def inv432 (a : ℕ) : ℕ := (0xd78000000818017200000013a009580000003f802aa000000152009b80000008d801a200000004a0011800000093801ba00000018200a7800000051802f200000019a00ad80000009f801ea00000009200238000000a5802020000001ca00b98000000638033a0000001e200bf8000000b1802320000000da00358000000b78024a00000021200cb8000000758002200000022a00d18000000c38027a00000012200478000000c98029200000025a00058000000878006a000000272000b8000000d5802c200000016a0059800000003802da0000002a20017800000099800b20000002ba001d80000000f8030a0000001b2006b800000015803220000002ea00298000000ab800fa000000302002f800000021803520000001fa007d8000000278000a000000332003b8000000bd8014200000034a00418000000338003a000000242008f8000000398005200000001a004d8000000cf8018a00000003200538000000458008200000028a00a180000004b8009a000000062005f800000009801d200000007a0065800000057800ca0000002d200b380000005d800e20000000aa007180000001b8021a0000000c200778000000698011200000031a00c580000006f8012a0000000f2008380000002d8026200000010a008980000007b8015a00000000200 >>> (9*(a%432))) % 512
private theorem inverse432 (a : ℕ) (odd : a%2=1) (th : a%3≠0) : a*inv432 a%432=1 := by
  have check : ∀ x : Fin 432, x.val%2=1 → x.val%3≠0 → x.val*inv432 x.val%432=1 := by decide +kernel
  have h := check ⟨a%432,Nat.mod_lt _ (by decide)⟩
    (by simpa only [Nat.mod_mod_of_dvd a (by decide : 2∣432)] using odd) (by simpa only [Nat.mod_mod_of_dvd a (by decide : 3∣432)] using th)
  change a%432 * inv432 (a%432) % 432=1 at h
  simpa only [inv432,Nat.mod_mod,Nat.mod_mul_mod] using h

private theorem inverse8 (a : ℕ) (odd : a%2=1) : a*(a%8)%8=1 := by
  have check : ∀ x : Fin 8, x.val%2=1 → x.val*x.val%8=1 := by decide
  have h := check ⟨a%8,Nat.mod_lt _ (by decide)⟩
    (by simpa only [Nat.mod_mod_of_dvd a (by decide : 2∣8)] using odd)
  change a%8*(a%8)%8=1 at h
  simpa only [Nat.mod_mul_mod] using h

private theorem solve {a p i d v : ℕ} (unit : a*i%d=1)
    (hit : a*p%d=v) : p%d=i*v%d := by
  calc
    p%d = (i*a)*p%d := by
      rw [Nat.mul_mod (i*a) p, Nat.mul_comm i a, unit, Nat.one_mul, Nat.mod_mod]
    _ = i*(a*p)%d := by rw [Nat.mul_assoc]
    _ = i*((a*p)%d)%d := (Nat.mul_mod_mod _ _ _).symm
    _ = i*v%d := by rw [hit]

/-- Each pair is a modulus and the residue to check. The final prime 3 is
handled separately by the caller. -/
def slots (b : ℕ) : List (ℕ×ℕ) :=
  if b%2=0 then [(1,0)] else
  if b%3≠0 then [(8,3*(b%8)%8)] else
  if b%9=0 then [(16,11*inv16 b%16),(256,131*inv256 b%256)] else
    let i := inv432 (b/3)
    [(432,73*i%432),(432,361*i%432)]

theorem slots_mem {b p : ℕ} (hp : p.Prime) (hne : p≠3)
    (h : FourTree.admitted (b*p)=true) :
    ∃ s∈slots b, 0<s.1 ∧ p%s.1=s.2 := by
  have hw : (b*p%8==3)=true ∧ FourTriple.wheel (b*p)=true := by
    simpa only [FourTree.admitted,Bool.and_eq_true] using h
  have h8 : b*p%8=3 := beq_iff_eq.mp hw.1
  have wheel := hw.2
  by_cases even : b%2=0
  · exact ⟨(1,0),by simp [slots,even],by norm_num,by simp [Nat.mod_one]⟩
  have odd : b%2=1 := by omega
  by_cases nt : b%3≠0
  · refine ⟨(8,3*(b%8)%8),by simp [slots,even,nt],by norm_num,?_⟩
    simpa only [Nat.mul_comm 3] using solve (inverse8 b odd) h8
  have bt : b%3=0 := by omega
  have qt : b*p%3=0 := by rw [Nat.mul_mod,bt]; simp
  simp only [FourTriple.wheel,qt,ne_eq,not_true_eq_false,if_false] at wheel
  by_cases nine : b%9=0
  · have qn : b*p%9=0 := by rw [Nat.mul_mod,nine]; simp
    simp only [qn,if_true,Bool.or_eq_true,beq_iff_eq] at wheel
    rcases wheel with h16 | h256
    · refine ⟨(16,11*inv16 b%16),by simp [slots,even,nt,nine],by norm_num,?_⟩
      simpa only [Nat.mul_comm 11] using solve (inverse16 b odd) h16
    · refine ⟨(256,131*inv256 b%256),by simp [slots,even,nt,nine],by norm_num,?_⟩
      simpa only [Nat.mul_comm 131] using solve (inverse256 b odd) h256
  · let a := b/3
    have fa : 3*a=b := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero bt)
    have ao : a%2=1 := by dsimp [a]; omega
    have at' : a%3≠0 := by dsimp [a]; omega
    have ap : ¬3∣a*p := Nat.prime_three.not_dvd_mul
      (fun hd => at' (Nat.mod_eq_zero_of_dvd hd))
      (fun hd => hne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd).symm)
    have bp : b*p=3*(a*p) := by rw [←Nat.mul_assoc,fa]
    have qn : b*p%9≠0 := by
      rw [bp,show (9:ℕ)=3*3 by decide,Nat.mul_mod_mul_left]
      intro z
      exact ap (Nat.dvd_of_mod_eq_zero (by omega))
    simp only [if_neg qn,Bool.or_eq_true,beq_iff_eq] at wheel
    have qr : b*p%1296 = 3*(a*p%432) := by
      rw [bp,show (1296:ℕ)=3*432 by decide,Nat.mul_mod_mul_left]
    rcases wheel with h219 | h1083
    · refine ⟨(432,73*inv432 a%432),by simp [slots,even,nt,nine,a],by norm_num,?_⟩
      have reduced : a*p%432=73 := by omega
      simpa only [Nat.mul_comm 73] using solve (inverse432 a ao at') reduced
    · refine ⟨(432,361*inv432 a%432),by simp [slots,even,nt,nine,a],by norm_num,?_⟩
      have reduced : a*p%432=361 := by omega
      simpa only [Nat.mul_comm 361] using solve (inverse432 a ao at') reduced

end A340230.FourLeaf
end

section


namespace A340230.FourQuick

/-- Since the central count is 32, its 2-adic valuation is 3 or at least 7. -/
theorem middle {m : ℕ} (r : m%8=5) (cnt : (m+3).divisors.card=32) :
    (m+6)%16=11 ∨ (m+6)%128=3 := by
  let n := m+3
  let e := padicValNat 2 n
  let u := n.divMaxPow 2
  have hn : n≠0 := by dsimp [n]; omega
  have hm : 2^e*u=n := Nat.pow_padicValNat_mul_divMaxPow _ _
  have odd : ¬2 ∣ u := Nat.not_dvd_divMaxPow Nat.prime_two.one_lt hn
  have hc := (Nat.prime_two.coprime_iff_not_dvd.mpr odd).pow_left e
  have eq := hc.card_divisors_mul
  rw [hm, Nat.divisors_prime_pow Nat.prime_two] at eq
  change n.divisors.card=32 at cnt
  have hd : e+1 ∣ 32 := by rw [←cnt,eq]; simp
  have he : 3 ≤ e :=
    (Nat.pow_dvd_iff_le_padicValNat (by decide : 2≠1) hn).mp (by change 8∣m+3; omega)
  by_cases big : 7 ≤ e
  · have v : 2^7 ∣ n :=
      (Nat.pow_dvd_iff_le_padicValNat (by decide : 2≠1) hn).mpr big
    change 128 ∣ m+3 at v
    right; omega
  · have e3 : e=3 := by
      have up : e≤6 := by omega
      interval_cases e <;> first | decide | norm_num at hd
    rw [e3] at hm
    change 8*u=m+3 at hm
    left; omega

def reject (q : ℕ) : Bool :=
  (q%16 != 11 && q%128 != 3) ||
  (q%3 == 0 && !PrimeFilter.possiblePrime ((q-6)/3)) ||
  (q%5 == 0 && !PrimeFilter.possiblePrime ((q-5)/10)) ||
  FourTree.reject q

theorem reject_false {m : ℕ} (hm : 0 < m) (r : m%8=5)
    (counts : ∀ i<7, (m+i).divisors.card=2^i*4) : reject (m+6)=false := by
  obtain ⟨_, h0, h1⟩ := FourStart.first_two counts
  have h16 : ((m+6)%16 != 11 && (m+6)%128 != 3) = false := by
    rcases middle r (counts 3 (by decide)) with h | h <;> simp [h]
  have h3 : ((m+6)%3 == 0 && !PrimeFilter.possiblePrime ((m+6-6)/3)) = false := by
    by_cases h : (m+6)%3=0
    · have hh := FourStart.four_at_prime Nat.prime_three (by omega) (by omega) h0
      have hp : (m/3).Prime := hh.resolve_left (by norm_num; omega)
      simp [PrimeFilter.possiblePrime_prime _ hp]
    · simp [h]
  have h5 : ((m+6)%5 == 0 && !PrimeFilter.possiblePrime ((m+6-5)/10)) = false := by
    by_cases h : (m+6)%5=0
    · have hh := FourStart.four_at_prime (by decide : Nat.Prime 5) (by omega) (by omega) h1
      have hp := hh.resolve_left (by norm_num; omega)
      rw [show (m+6-5)/10 = ((m+1)/2)/5 by omega, PrimeFilter.possiblePrime_prime _ hp]
      simp
    · simp [h]
  simp only [reject,h16,h3,h5,FourTree.reject_false hm r counts,Bool.false_or]

end A340230.FourQuick
namespace A340230.LastFour

def page (i r : ℕ) : List ℕ :=
  (List.range' (256*i+r) 32 8).filter PrimeFilter.possiblePrime

theorem mem_page {p : ℕ} (hp : p.Prime) :
    p ∈ page (p/256) (p%8) := by
  simp only [page, List.mem_filter, PrimeFilter.possiblePrime_prime p hp, and_true]
  apply List.mem_range'.mpr
  exact ⟨(p%256)/8, by omega, by omega⟩

def lane1 (i : ℕ) : List ℕ := (if i<16 then (if i<8 then (if i<4 then (if i<2 then (if i<1 then [17, 41, 73, 89, 97, 113, 137, 193, 233, 241] else [257, 281, 313, 337, 353, 401, 409, 433, 449, 457]) else (if i<3 then [521, 569, 577, 593, 601, 617, 641, 673, 761] else [769, 809, 857, 881, 929, 937, 953, 977, 1009])) else (if i<6 then (if i<5 then [1033, 1049, 1097, 1129, 1153, 1193, 1201, 1217, 1249] else [1289, 1297, 1321, 1361, 1409, 1433, 1481, 1489]) else (if i<7 then [1553, 1601, 1609, 1657, 1697, 1721, 1753, 1777] else [1801, 1873, 1889, 1913, 1993, 2017]))) else (if i<12 then (if i<10 then (if i<9 then [2081, 2089, 2113, 2129, 2137, 2153, 2161, 2273, 2281, 2297] else [2377, 2393, 2417, 2441, 2473, 2521]) else (if i<11 then [2593, 2609, 2617, 2633, 2657, 2689, 2713, 2729, 2753, 2777, 2801] else [2833, 2857, 2897, 2953, 2969, 3001, 3041, 3049])) else (if i<14 then (if i<13 then [3089, 3121, 3137, 3169, 3209, 3217, 3257, 3313] else [3329, 3361, 3433, 3449, 3457, 3529]) else (if i<15 then [3593, 3617, 3673, 3697, 3761, 3769, 3793, 3833] else [3881, 3889, 3929, 4001, 4049, 4057, 4073])))) else (if i<24 then (if i<20 then (if i<18 then (if i<17 then [4129, 4153, 4177, 4201, 4217, 4241, 4273, 4289, 4297, 4337] else [4409, 4441, 4457, 4481, 4513, 4561]) else (if i<19 then [4649, 4657, 4673, 4721, 4729, 4793, 4801, 4817] else [4889, 4937, 4969, 4993, 5009, 5081, 5113])) else (if i<22 then (if i<21 then [5153, 5209, 5233, 5273, 5281, 5297] else [5393, 5417, 5441, 5449, 5521, 5569]) else (if i<23 then [5641, 5657, 5689, 5737, 5801, 5849, 5857, 5881] else [5897, 5953, 6073, 6089, 6113, 6121]))) else (if i<28 then (if i<26 then (if i<25 then [6217, 6257, 6329, 6337, 6353, 6361] else [6449, 6473, 6481, 6521, 6529, 6553, 6569, 6577]) else (if i<27 then [6673, 6689, 6737, 6761, 6793, 6833, 6841, 6857] else [6961, 6977, 7001, 7057, 7121, 7129])) else (if i<30 then (if i<29 then [7177, 7193, 7297, 7321, 7369, 7393, 7417] else [7433, 7457, 7481, 7489, 7529, 7537, 7561, 7577, 7649, 7673]) else (if i<31 then [7681, 7753, 7793, 7817, 7841, 7873] else [7937, 7993, 8009, 8017, 8081, 8089, 8161])))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem lane1_eq : ∀ i : Fin 32, lane1 i = page i 1 := by decide +kernel

def lane3 (i : ℕ) : List ℕ := (if i<16 then (if i<8 then (if i<4 then (if i<2 then (if i<1 then [3, 11, 19, 43, 59, 67, 83, 107, 131, 139, 163, 179, 211, 227, 251] else [283, 307, 331, 347, 379, 419, 443, 467, 491, 499]) else (if i<3 then [523, 547, 563, 571, 587, 619, 643, 659, 683, 691, 739] else [787, 811, 827, 859, 883, 907, 947, 971, 1019])) else (if i<6 then (if i<5 then [1051, 1091, 1123, 1163, 1171, 1187, 1259] else [1283, 1291, 1307, 1427, 1451, 1459, 1483, 1499, 1523, 1531]) else (if i<7 then [1571, 1579, 1619, 1627, 1667, 1699, 1723, 1747, 1787] else [1811, 1867, 1907, 1931, 1979, 1987, 2003, 2011, 2027]))) else (if i<12 then (if i<10 then (if i<9 then [2083, 2099, 2131, 2179, 2203, 2243, 2251, 2267] else [2339, 2347, 2371, 2411, 2459, 2467, 2531, 2539]) else (if i<11 then [2579, 2659, 2683, 2699, 2707, 2731, 2803] else [2819, 2843, 2851, 2939, 2963, 2971, 3011, 3019, 3067])) else (if i<14 then (if i<13 then [3083, 3163, 3187, 3203, 3251, 3259, 3299, 3307, 3323] else [3331, 3347, 3371, 3467, 3491, 3499, 3539, 3547, 3571]) else (if i<15 then [3643, 3659, 3691, 3739, 3779, 3803] else [3851, 3907, 3923, 3931, 3947, 4003, 4019, 4027, 4051, 4091])))) else (if i<24 then (if i<20 then (if i<18 then (if i<17 then [4099, 4139, 4211, 4219, 4243, 4259, 4283, 4339] else [4363, 4451, 4483, 4507, 4523, 4547, 4603]) else (if i<19 then [4643, 4651, 4691, 4723, 4787] else [4931, 4987, 5003, 5011, 5051, 5059, 5099, 5107])) else (if i<22 then (if i<21 then [5147, 5171, 5179, 5227, 5323, 5347] else [5387, 5419, 5443, 5483, 5507, 5531, 5563]) else (if i<23 then [5651, 5659, 5683, 5779, 5827, 5843, 5851, 5867] else [5923, 5939, 5987, 6011, 6043, 6067, 6091, 6131]))) else (if i<28 then (if i<26 then (if i<25 then [6163, 6203, 6211, 6299, 6323, 6379] else [6427, 6451, 6491, 6547, 6563, 6571, 6619]) else (if i<27 then [6659, 6691, 6763, 6779, 6803, 6827, 6883, 6899, 6907] else [6947, 6971, 7019, 7027, 7043])) else (if i<30 then (if i<29 then [7187, 7211, 7219, 7243, 7283, 7307, 7331, 7411] else [7451, 7459, 7499, 7507, 7523, 7547, 7603, 7643]) else (if i<31 then [7691, 7699, 7723, 7867, 7883, 7907] else [7963, 8011, 8059, 8123, 8147, 8171, 8179])))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem lane3_eq : ∀ i : Fin 32, lane3 i = page i 3 := by decide +kernel

def lane5 (i : ℕ) : List ℕ := (if i<16 then (if i<8 then (if i<4 then (if i<2 then (if i<1 then [5, 13, 29, 37, 53, 61, 101, 109, 149, 157, 173, 181, 197, 229] else [269, 277, 293, 317, 349, 373, 389, 397, 421, 461, 509]) else (if i<3 then [541, 557, 613, 653, 661, 677, 701, 709, 733, 757] else [773, 797, 821, 829, 853, 877, 941, 997, 1013, 1021])) else (if i<6 then (if i<5 then [1061, 1069, 1093, 1109, 1117, 1181, 1213, 1229, 1237, 1277] else [1301, 1373, 1381, 1429, 1453, 1493]) else (if i<7 then [1549, 1597, 1613, 1621, 1637, 1669, 1693, 1709, 1733, 1741, 1789] else [1861, 1877, 1901, 1933, 1949, 1973, 1997, 2029]))) else (if i<12 then (if i<10 then (if i<9 then [2053, 2069, 2141, 2213, 2221, 2237, 2269, 2293] else [2309, 2333, 2341, 2357, 2381, 2389, 2437, 2477, 2549, 2557]) else (if i<11 then [2621, 2677, 2693, 2741, 2749, 2789, 2797] else [2837, 2861, 2909, 2917, 2957, 3037, 3061])) else (if i<14 then (if i<13 then [3109, 3181, 3221, 3229, 3253, 3301] else [3373, 3389, 3413, 3461, 3469, 3517, 3533, 3541, 3557, 3581]) else (if i<15 then [3613, 3637, 3677, 3701, 3709, 3733, 3797, 3821] else [3853, 3877, 3917, 3989, 4013, 4021, 4093])))) else (if i<24 then (if i<20 then (if i<18 then (if i<17 then [4133, 4157, 4229, 4253, 4261, 4349] else [4357, 4373, 4397, 4421, 4493, 4517, 4549, 4597]) else (if i<19 then [4621, 4637, 4733, 4789, 4813, 4861] else [4877, 4909, 4933, 4957, 4973, 5021, 5077, 5101])) else (if i<22 then (if i<21 then [5189, 5197, 5237, 5261, 5309, 5333] else [5381, 5413, 5437, 5477, 5501, 5557, 5573, 5581]) else (if i<23 then [5653, 5669, 5693, 5701, 5717, 5741, 5749, 5813, 5821, 5861, 5869] else [5981, 6029, 6037, 6053, 6101, 6133]))) else (if i<28 then (if i<26 then (if i<25 then [6173, 6197, 6221, 6229, 6269, 6277, 6301, 6317, 6373, 6389, 6397] else [6421, 6469, 6581, 6637, 6653]) else (if i<27 then [6661, 6701, 6709, 6733, 6781, 6829, 6869] else [6917, 6949, 6997, 7013, 7069, 7109])) else (if i<30 then (if i<29 then [7213, 7229, 7237, 7253, 7309, 7333, 7349] else [7477, 7517, 7541, 7549, 7573, 7589, 7621, 7669]) else (if i<31 then [7717, 7741, 7757, 7789, 7829, 7853, 7877, 7901, 7933] else [7949, 8053, 8069, 8093, 8101, 8117])))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem lane5_eq : ∀ i : Fin 32, lane5 i = page i 5 := by decide +kernel

def lane7 (i : ℕ) : List ℕ := (if i<16 then (if i<8 then (if i<4 then (if i<2 then (if i<1 then [7, 23, 31, 47, 71, 79, 103, 127, 151, 167, 191, 199, 223, 239] else [263, 271, 311, 359, 367, 383, 431, 439, 463, 479, 487, 503]) else (if i<3 then [599, 607, 631, 647, 719, 727, 743, 751] else [823, 839, 863, 887, 911, 919, 967, 983, 991])) else (if i<6 then (if i<5 then [1031, 1039, 1063, 1087, 1103, 1151, 1223, 1231, 1279] else [1303, 1319, 1327, 1367, 1399, 1423, 1439, 1447, 1471, 1487, 1511]) else (if i<7 then [1543, 1559, 1567, 1583, 1607, 1663, 1759, 1783] else [1823, 1831, 1847, 1871, 1879, 1951, 1999, 2039]))) else (if i<12 then (if i<10 then (if i<9 then [2063, 2087, 2111, 2143, 2207, 2239, 2287] else [2311, 2351, 2383, 2399, 2423, 2447, 2503, 2543, 2551]) else (if i<11 then [2591, 2647, 2663, 2671, 2687, 2711, 2719, 2767, 2791] else [2879, 2887, 2903, 2927, 2999, 3023])) else (if i<14 then (if i<13 then [3079, 3119, 3167, 3191, 3271, 3319] else [3343, 3359, 3391, 3407, 3463, 3511, 3527, 3559, 3583]) else (if i<15 then [3607, 3623, 3631, 3671, 3719, 3727, 3767, 3823] else [3847, 3863, 3911, 3919, 3943, 3967, 4007, 4079])))) else (if i<24 then (if i<20 then (if i<18 then (if i<17 then [4111, 4127, 4159, 4231, 4271, 4327] else [4391, 4423, 4447, 4463, 4519, 4567, 4583, 4591]) else (if i<19 then [4639, 4663, 4679, 4703, 4751, 4759, 4783, 4799, 4831] else [4871, 4903, 4919, 4943, 4951, 4967, 4999, 5023, 5039, 5087, 5119])) else (if i<22 then (if i<21 then [5167, 5231, 5279, 5303, 5351] else [5399, 5407, 5431, 5471, 5479, 5503, 5519, 5527, 5591, 5623]) else (if i<23 then [5639, 5647, 5711, 5743, 5783, 5791, 5807, 5839, 5879] else [5903, 5927, 6007, 6047, 6079, 6143]))) else (if i<28 then (if i<26 then (if i<25 then [6151, 6199, 6247, 6263, 6271, 6287, 6311, 6343, 6359, 6367] else [6551, 6599, 6607]) else (if i<27 then [6679, 6703, 6719, 6791, 6823, 6863, 6871, 6911] else [6959, 6967, 6983, 6991, 7039, 7079, 7103, 7127, 7151, 7159])) else (if i<30 then (if i<29 then [7207, 7247, 7351] else [7487, 7559, 7583, 7591, 7607, 7639]) else (if i<31 then [7687, 7703, 7727, 7759, 7823, 7879, 7919, 7927] else [7951, 8039, 8087, 8111, 8167, 8191])))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem lane7_eq : ∀ i : Fin 32, lane7 i = page i 7 := by decide +kernel

def select (r i : ℕ) := (if r<5 then (if r<3 then lane1 i else lane3 i) else (if r<7 then lane5 i else lane7 i))

theorem select_eq (i : Fin 32) (r : ℕ) (hr : r<8) (ho : r%2=1) :
    select r i = page i r := by
  interval_cases r
  · norm_num at ho
  · exact lane1_eq i
  · norm_num at ho
  · exact lane3_eq i
  · norm_num at ho
  · exact lane5_eq i
  · norm_num at ho
  · exact lane7_eq i

def scan (r lo hi : ℕ) (yes : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel+1, i =>
    (select r i).all (fun p => if p < lo then true else if hi < p then true else yes p) &&
    scan r lo hi yes fuel (i+1)

theorem scan_mem (r lo hi : ℕ) (yes : ℕ → Bool) (fuel i p : ℕ) (hp : p.Prime)
    (hl : lo ≤ p) (hu : p ≤ hi) (hs : hi<8192) (hr : p%8=r) (ho : r%2=1)
    (ha : i ≤ p/256) (hc : p/256 < i+fuel)
    (h : scan r lo hi yes fuel i = true) : yes p=true := by
  induction fuel generalizing i with
  | zero => omega
  | succ fuel ih =>
    simp only [scan, Bool.and_eq_true, List.all_eq_true] at h
    by_cases eq : i=p/256
    · subst i
      have mem := mem_page hp
      rw [hr] at mem
      have el : select r (p/256) = page (p/256) r :=
        select_eq ⟨p/256,by omega⟩ _ (by omega) ho
      simpa only [if_neg (by omega : ¬ p < lo), if_neg (by omega : ¬ hi < p)] using
        h.1 p (el.symm ▸ mem)
    · exact ih (i+1) (by omega) (by omega) h.2
end A340230.LastFour

namespace A340230.FourFast

open ExactEnumeration
open FourTree (bound admitted)
open FourQuick (reject)

/-- A certified prime gap rules out composite representatives on a progression. -/
def ordinarySlot (yes : ℕ → Bool) (cap e lo modulus residue : ℕ) : Bool :=
  PrimePower.scan (fun p => decide (p<lo) || (PrimeGaps.gap p != 0) || yes p)
    cap e modulus (bound+1) (lo/modulus*modulus+residue)

private theorem ordinarySlot_mem (yes : ℕ → Bool) (cap e lo modulus residue p : ℕ)
    (hp : p.Prime) (hl : lo≤p) (hc : p^e≤cap) (pb : p≤bound)
    (_hm : 0 < modulus) (hr : p%modulus=residue)
    (ok : ordinarySlot yes cap e lo modulus residue=true) : yes p=true := by
  let j := p/modulus-lo/modulus
  let s := lo/modulus*modulus+residue
  have hd : lo/modulus≤p/modulus := Nat.div_le_div_right hl
  have hsum : lo/modulus+j=p/modulus := by dsimp [j]; omega
  have idx : s+j*modulus=p := by
    calc
      _ = p%modulus+(lo/modulus+j)*modulus := by dsimp [s]; rw [hr]; ring
      _ = p := by rw [hsum,Nat.mod_add_div' p modulus]
  have jb : j<bound+1 := Nat.lt_succ_of_le ((Nat.sub_le _ _).trans ((Nat.div_le_self _ _).trans pb))
  have walk := PrimePower.scan_mem _ _ _ _ _ s j ok jb (by rwa [idx])
  rw [idx] at walk
  have gap : PrimeGaps.gap p=0 := by have := PrimeGaps.reach hp p le_rfl; omega
  simpa [not_lt.mpr hl,gap] using walk

def checkSlot (yes : ℕ → Bool) (cap lo : ℕ) (s : ℕ×ℕ) : Bool :=
  if s.1=8 ∧ cap<8192 ∧ s.2%2=1 then
    LastFour.scan s.2 lo cap yes (cap/256+1-lo/256) (lo/256)
  else ordinarySlot yes cap 1 lo s.1 s.2

private theorem slot_mem (yes : ℕ → Bool) (cap lo p : ℕ) (s : ℕ×ℕ)
    (hp : p.Prime) (hl : lo≤p) (hc : p≤cap) (pb : p≤bound)
    (hm : 0<s.1) (hr : p%s.1=s.2) (ok : checkSlot yes cap lo s=true) : yes p=true := by
  unfold checkSlot at ok
  split at ok
  · rename_i hit
    rw [hit.1] at hr
    exact LastFour.scan_mem _ _ _ _ _ _ p hp hl hc hit.2.1 hr hit.2.2 (by omega) (by omega) ok
  · exact ordinarySlot_mem yes cap 1 lo s.1 s.2 p hp hl (by simpa using hc) pb hm hr ok

def last (b cap e lo : ℕ) : Bool :=
  let yes := fun p => let q := b*p^e; !admitted q || reject q
  if cap<lo^e then true else if e=1 then
    (decide (3<lo) || decide (cap<3) || yes 3) &&
    (FourLeaf.slots b).all (checkSlot yes cap lo)
  else PrimeScan.walk yes cap e (bound+1) lo

private theorem last_mem (b cap e lo p : ℕ) (hp : p.Prime) (hl : lo≤p)
    (hc : p^e≤cap) (pb : p≤bound) (valid : admitted (b*p^e)=true)
    (h : last b cap e lo=true) : reject (b*p^e)=true := by
  let yes := fun z => !admitted (b*z^e) || reject (b*z^e)
  have room : ¬cap<lo^e := not_lt.mpr ((Nat.pow_le_pow_left hl e).trans hc)
  have find : yes p=true := by
    by_cases e1 : e=1
    · simp only [last,if_neg room,if_pos e1,Bool.and_eq_true,List.all_eq_true] at h
      by_cases h3 : p=3
      · have lecap : 3≤cap := by simpa [e1,h3] using hc
        simpa [h3,not_lt.mpr (show lo≤3 by simpa [h3] using hl),not_lt.mpr lecap,yes] using h.1
      · obtain ⟨s,hs,hm,hr⟩ := FourLeaf.slots_mem hp h3 (by simpa [e1] using valid)
        exact slot_mem yes cap lo p s hp hl (by simpa [e1] using hc) pb hm hr (h.2 s hs)
    · simp only [last,if_neg room,if_neg e1] at h
      exact PrimeScan.walk_mem yes cap e (bound+1) lo p hp hl hc (by omega) h
  simpa [yes,valid] using find

private theorem walk_mono (f g : ℕ → Bool) (fg : ∀ p, f p=true → g p=true)
    (cap e fuel lo : ℕ) (h : PrimeScan.walk f cap e fuel lo=true) : PrimeScan.walk g cap e fuel lo=true := by
  induction fuel generalizing lo with
  | zero => rfl
  | succ fuel ih =>
    let x := lo+PrimeGaps.gap lo
    by_cases hc : x^e≤cap
    · simp only [PrimeScan.walk,show (lo+PrimeGaps.gap lo)^e≤cap from hc, if_true,Bool.and_eq_true] at h ⊢
      exact ⟨fg _ h.1, ih _ h.2⟩
    · simp [PrimeScan.walk,show ¬(lo+PrimeGaps.gap lo)^e≤cap from hc]

def branch (next : ℕ → ℕ → ℕ → Bool) (t lo b d : ℕ) : Bool :=
  let e := d-1
  let u := t/d
  if u=1 then last b (bound/b) e lo else
    PrimeScan.walk (fun p => next u (p+1) (b*p^e)) (bound/b) (e+needed u) (bound+1) lo

def tree (known : ℕ → ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, t, lo, b => known 0 t lo b || (decide (t=1) && reject b)
  | depth+1, t, lo, b => known (depth+1) t lo b ||
    (if t=1 then reject b else (fastChoices t).all fun d =>
      branch (tree known depth) t lo b d)

def empty (_ _ _ _ : ℕ) : Bool := false

private theorem count_pos {lo t n : ℕ} (c : DivisorChain lo t n) : 0<t := by
  induction c with
  | one => decide
  | step hp hl he tail ih => exact Nat.mul_pos (by omega) ih

private theorem tail_one {lo t n : ℕ} (c : DivisorChain lo t n) (ht : t=1) : n=1 := by
  cases c with
  | one => rfl
  | @step lo p e t u hp hl he tail =>
    have := count_pos tail
    have := Nat.mul_le_mul_left (e+1) this
    omega

theorem tree_sound (depth t lo n b : ℕ)
    (hb : 0<b) (c : DivisorChain lo t n) (upper : b*n≤bound) (valid : admitted (b*n)=true)
    (h : tree empty depth t lo b=true) : reject (b*n)=true := by
  induction depth generalizing t lo n b with
  | zero =>
    simp only [tree,empty,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at h
    simpa [tail_one c h.1] using h.2
  | succ depth ih =>
    cases c with
    | one => simpa [tree,empty] using h
    | @step lo p e t u hp hlp he tail =>
      have ht := count_pos tail
      have hne : (e+1)*t ≠ 1 := by
        have := Nat.mul_le_mul_left (e+1) ht
        omega
      simp only [tree,empty,Bool.false_or,if_neg hne,List.all_eq_true] at h
      have br := h (e+1) (mem_fastChoices (e+1) t (by omega) ht)
      have rest : ((e+1)*t)/(e+1)=t := Nat.mul_div_cancel_left _ (by omega)
      have lowerBound : p^(needed t)≤u := (Nat.pow_le_pow_left (by omega : p≤p+1) _).trans
        (tail.rough_power (by omega) (needed_bound t))
      have cap : p^(e+needed t) ≤ bound/b := by
        apply (Nat.le_div_iff_mul_le hb).mpr
        rw [pow_add,Nat.mul_comm _ b]
        exact (Nat.mul_le_mul_left b (Nat.mul_le_mul_left _ lowerBound)).trans upper
      have pb : p ≤ bound := (Nat.le_self_pow (by omega : e+needed t ≠ 0) p).trans
        (cap.trans (Nat.div_le_self _ _))
      by_cases hone : t=1
      · have hu := tail_one tail hone
        subst u
        simp only [Nat.mul_one] at upper valid ⊢
        simp only [branch,rest,Nat.add_sub_cancel,if_pos hone] at br
        have last : p^e ≤ bound/b := (Nat.le_div_iff_mul_le hb).mpr (by simpa [Nat.mul_comm] using upper)
        exact last_mem b _ e lo p hp hlp last pb valid br
      · simp only [branch,rest,Nat.add_sub_cancel,if_neg hone] at br
        have hh := PrimeScan.walk_mem _ _ _ _ _ p hp hlp cap (by omega) br
        have next := ih t (p+1) u (b*p^e) (Nat.mul_pos hb (pow_pos hp.pos e)) tail
          (by simpa [Nat.mul_assoc] using upper) (by simpa [Nat.mul_assoc] using valid) hh
        simpa [Nat.mul_assoc] using next

theorem expand (known : ℕ → ℕ → ℕ → ℕ → Bool)
    (hk : ∀ d t lo b, known d t lo b=true → tree empty d t lo b=true)
    (d t lo b : ℕ) (h : tree known d t lo b=true) :
    tree empty d t lo b=true := by
  induction d generalizing t lo b with
  | zero =>
    simp only [tree,Bool.or_eq_true] at h
    simp only [tree,empty,Bool.false_or] at hk ⊢
    exact h.elim (hk _ _ _ _) id
  | succ d ih =>
    simp only [tree,Bool.or_eq_true] at h
    rcases h with hk' | h
    · exact hk _ _ _ _ hk'
    simp only [tree,empty,Bool.false_or]
    by_cases ht : t=1
    · simpa only [if_pos ht] using (show reject b=true by simpa only [if_pos ht] using h)
    · simp only [if_neg ht,List.all_eq_true] at h ⊢
      intro e he
      have hh := h e he
      by_cases hu : t/e=1
      · simpa only [branch,if_pos hu] using hh
      · simp only [branch,if_neg hu] at hh ⊢
        exact walk_mono _ _ (fun p => ih _ _ _) _ _ _ _ hh


def search := tree empty 9 256 3 1

theorem exclude (checked : search=true) {m : ℕ} (hm : 0 < m) (small : m<213536830501)
    (h8 : m%8=5) (h : ∀ i<7,(m+i).divisors.card=2^i*4) : False := by
  have h6 : (m+6).divisors.card=256 := by simpa using h 6 (by decide)
  have rough (p : ℕ) (hp : p.Prime) (hd : p∣m+6) : 3≤p := by
    have low := hp.two_le
    by_contra! hlt
    have he : p=2 := by omega
    subst p
    omega
  have c := divisorChain_of_pos (m+6) 3 (by omega) rough
  rw [h6] at c
  have allowed : admitted (1*(m+6))=true := by
    simp [FourTree.admitted,FourTriple.wheel_accepts h,show (m+6)%8=3 by omega]
  have r := tree_sound 9 256 3 (m+6) 1 (by decide) c
    (by change 1*(m+6)≤213536830506; omega) allowed checked
  simp [FourQuick.reject_false hm h8 h] at r

end A340230.FourFast
end

section

namespace A340230.FourFront

open PrimePower

/-- Decode the depth, remaining divisor count, lower prime bound and prefix product. -/
def packedCheck (x : ℕ) : Bool :=
  FourFast.tree FourFast.empty (x%16) (x/16%2048) (x/32768%32768) (x/1073741824)

/-- Indexing may miss a row. A hit compares every field of the tree state. -/
def hit (atRow index : ℕ → ℕ) (size d t lo b : ℕ) : Bool :=
  let i := index b
  let x := atRow i
  decide (i<size) && x%16 == d && x/16%2048 == t &&
    x/32768%32768 == lo && x/1073741824 == b

theorem hit_sound (atRow index : ℕ → ℕ) (size : ℕ)
    (cert : RowSpan (fun i => packedCheck (atRow i)) 0 size)
    (d t lo b : ℕ) (h : hit atRow index size d t lo b=true) :
    FourFast.tree FourFast.empty d t lo b=true := by
  simp only [hit,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hi,hd⟩,ht⟩,hl⟩,hb⟩ := h
  have hrow := cert (index b) (by omega) hi
  simpa only [packedCheck,hd,ht,hl,hb] using hrow

end A340230.FourFront
end

section

namespace A340230.FourCertificate
open PrimePower
def atRow (i : ℕ) : ℕ := (if i<2 then (if i<1 then 0x1c0040808 else 0x2c0060808) else (if i<3 then 0x340070808 else (if i<4 then 0xdc0060407 else 0x33a0540070085)))
def index (b : ℕ) : ℕ := (if b<13 then (if b<11 then 0 else 1) else (if b<55 then 2 else (if b<845845 then 3 else 4)))
def rowOK (i : ℕ) := FourFront.packedCheck (atRow i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem chunk0 : RowSpan rowOK 0 1 :=
  rowBlock_sound _ 1 0 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem chunk1 : RowSpan rowOK 1 2 :=
  rowBlock_sound _ 1 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem chunk2 : RowSpan rowOK 2 3 :=
  rowBlock_sound _ 1 2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem chunk3 : RowSpan rowOK 3 4 :=
  rowBlock_sound _ 1 3 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem chunk4 : RowSpan rowOK 4 5 :=
  rowBlock_sound _ 1 4 (by decide +kernel)

def prefixKnown := FourFront.hit atRow index 5
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem prefix_sound : ∀ d t l b, prefixKnown d t l b=true → FourFast.tree FourFast.empty d t l b=true :=
  FourFront.hit_sound atRow index 5 (RowSpan.join (RowSpan.join chunk0 chunk1) (RowSpan.join chunk2 (RowSpan.join chunk3 chunk4)))
end A340230.FourCertificate
end
section

namespace A340230.FourCertificate.C0

open PrimePower

private def rowsAtPart0 : Array ℕ := #[0x1040070407, 0x1540090407, 0x17c00a0407, 0x55c0040408, 0x94c0090206, 0xa6400a0206, 0xc9400c0206, 0xfdc00f0206, 0x14cc0060408, 0x157c0060207, 0x19640070207, 0x21340090207, 0x251c00a0207, 0x2cec00c0207, 0x66440090105, 0x67fc0060207, 0x724c00a0105, 0x78dc0090105, 0x871400a0105, 0x8a5c00c0105, 0xa38400c0105, 0xaba40070207, 0xae7400f0105, 0xb1bc0070106, 0xba7c0100105, 0xce2c00f0105, 0xdc640100105, 0xde940130105, 0xe86c0090106, 0xf6a40150105, 0x102ac0160105, 0x103c400a0106]
private def rowsAtPart1 : Array ℕ := #[0x1070c0130105, 0x1237c0150105, 0x126c40060106, 0x13a7400c0106, 0x15c5c0070106, 0x18c7c00f0106, 0x1a7d40100106, 0x1c78c0090106, 0x1f9dc0130106, 0x1fd2400a0106, 0x2685400c0106, 0x29dec0040107, 0x2d7e40060106, 0x3091c00f0106, 0x33eb40100106, 0x4b17c0070106, 0x4c4b40030208, 0x531740090084, 0x5cddc00a0084, 0x706ac00c0084, 0x7a3140070085, 0x8dbe400f0084, 0x9784c0100084, 0x9fca40090085, 0xa279c0060107, 0xa7ecc0090106, 0xb296c00a0085, 0xb4d840130084, 0xc86540150084, 0xd22bc0160084, 0xd82fc00c0085, 0xe5b8c0180084]
private def rowsAtPart2 : Array ℕ := #[0x1030c401b0084, 0x10c3040070107, 0x11095400f0085, 0x1205fc01e0084, 0x12361c0100085, 0x12a26401f0084, 0x14779c0220084, 0x15bc740130085, 0x1816040150085, 0x1942cc0160085, 0x1b9c5c0180085, 0x1f22b401b0085, 0x22a90c01e0085, 0x4715440060086, 0x7372c40090085, 0x75551c0070086, 0x88705c0090085, 0x8b52a40060086, 0xa12d2c00a0085, 0xbe7b3400a0085, 0xe5f8bc0070086, 0x10661ec0090086, 0x16e4f6400a0086, 0x202450c0090086, 0x50aa8340070045, 0x5dcd3f40090044, 0x82f4b3c00a0044, 0xb4635240090045, 0xe84c96c00c0044, 0xfbd694c00a0045, 0x1bebaabc00c0045]
def rowsAt (i : ℕ) : ℕ :=
  let j := i/32
  (if j<1 then rowsAtPart0 else (if j<2 then rowsAtPart1 else rowsAtPart2))[i%32]?.getD 0
def rowsIx (b : ℕ) : ℕ :=
  (if b<76895 then (if b<11375 then (if b<2125 then (if b<665 then (if b<95 then (if b<85 then 0 else 1) else (if b<343 then 2 else (if b<595 then 3 else 4))) else (if b<1331 then (if b<805 then 5 else (if b<1015 then 6 else 7)) else (if b<1375 then 8 else (if b<1625 then 9 else 10)))) else (if b<7735 then (if b<6545 then (if b<2375 then 11 else (if b<2875 then 12 else 13)) else (if b<6655 then 14 else (if b<7315 then 15 else 16))) else (if b<10465 then (if b<8645 then 17 else (if b<8855 then 18 else 19)) else (if b<10985 then 20 else (if b<11165 then 21 else 22))))) else (if b<20125 then (if b<15785 then (if b<14105 then (if b<11935 then 23 else (if b<13195 then 24 else 25)) else (if b<14245 then 26 else (if b<14875 then 27 else 28))) else (if b<16835 then (if b<16555 then 29 else (if b<16625 then 30 else 31)) else (if b<18655 then 32 else (if b<18865 then 33 else 34)))) else (if b<32585 then (if b<27125 then (if b<22295 then 35 else (if b<25375 then 36 else 37)) else (if b<29155 then 38 else (if b<32375 then 39 else 40))) else (if b<46585 then (if b<39445 then 41 else (if b<42875 then 42 else 43)) else (if b<49735 then 44 else (if b<53165 then 45 else 46)))))) else (if b<356125 then (if b<185185 then (if b<145145 then (if b<95095 then (if b<78125 then 47 else (if b<85085 then 48 else 49)) else (if b<115115 then 50 else (if b<125125 then 51 else 52))) else (if b<166375 then (if b<155155 then 53 else (if b<163625 then 54 else 55)) else (if b<171955 then 56 else (if b<182875 then 57 else 58)))) else (if b<274625 then (if b<221375 then (if b<205205 then 59 else (if b<215215 then 60 else 61)) else (if b<235235 then 62 else (if b<265265 then 63 else 64))) else (if b<298375 then (if b<279125 then 65 else (if b<295295 then 66 else 67)) else (if b<305305 then 68 else (if b<335335 then 69 else 70))))) else (if b<3120845 then (if b<1164625 then (if b<452375 then (if b<394625 then 71 else (if b<413875 then 72 else 73)) else (if b<510125 then 74 else (if b<567875 then 75 else 76))) else (if b<2235415 then (if b<1891505 then 77 else (if b<1922375 then 78 else 79)) else (if b<2282665 then 80 else (if b<2640715 then 81 else 82)))) else (if b<24589565 then (if b<6001625 then (if b<3767855 then 83 else (if b<4298875 then 84 else 85)) else (if b<8425795 then 86 else (if b<21146125 then 87 else 88))) else (if b<60895835 then (if b<34329295 then 89 else (if b<47287625 then 90 else 91)) else (if b<66017875 then 92 else (if b<117107375 then 93 else 94)))))))
def rowsOK (i : ℕ) := FourFront.packedCheck (rowsAt i)
def rowsKnown := FourFront.hit rowsAt rowsIx 95
def baseKnown (d t lo b : ℕ) := rowsKnown d t lo b || prefixKnown d t lo b

end A340230.FourCertificate.C0
end

section
namespace A340230.FourCertificate.C0.Split014
open PrimePower
private def childAtPart0 : Array ℕ := #[0x7970c00a0084, 0x9301c00c0084, 0xb95b400f0084, 0xc623c0100084, 0xec7d40130084, 0x1060e40150084, 0x112d6c0160084, 0x12c67c0180084, 0x152c1401b0084, 0x1791ac01e0084, 0x185e3401f0084, 0x1ac3cc0220084, 0x1c5cdc0240084, 0x1d29640250084, 0xab3ffec00a0044, 0x12fc69dc00c0044, 0x260ecc5400f0044, 0x2e7cc33c0100044]
def childAt (i : ℕ) : ℕ :=
  let j := i/32
  childAtPart0[i%32]?.getD 0
def childIx (b : ℕ) : ℕ := (if b<386155 then (if b<242165 then (if b<189805 then (if b<150535 then 0 else 1) else (if b<202895 then 2 else 3)) else (if b<281435 then (if b<268345 then 4 else 5) else (if b<307615 then 6 else (if b<346885 then 7 else 8)))) else (if b<477785 then (if b<438515 then (if b<399245 then 9 else 10) else (if b<464695 then 11 else 12)) else (if b<79633015 then (if b<44892155 then 13 else 14) else (if b<159626005 then 15 else (if b<194982095 then 16 else 17)))))
def childOK (i : ℕ) := FourFront.packedCheck (childAt i)
def childKnown := FourFront.hit childAt childIx 18
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child000 : RowCertificate childOK 0 1 :=
  ⟨rowBlock_sound childOK 1 0 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child001 : RowCertificate childOK 1 2 :=
  ⟨rowBlock_sound childOK 1 1 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child002 : RowCertificate childOK 2 3 :=
  ⟨rowBlock_sound childOK 1 2 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child003 : RowCertificate childOK 3 4 :=
  ⟨rowBlock_sound childOK 1 3 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child004 : RowCertificate childOK 4 5 :=
  ⟨rowBlock_sound childOK 1 4 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child005 : RowCertificate childOK 5 6 :=
  ⟨rowBlock_sound childOK 1 5 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child006 : RowCertificate childOK 6 7 :=
  ⟨rowBlock_sound childOK 1 6 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child007 : RowCertificate childOK 7 8 :=
  ⟨rowBlock_sound childOK 1 7 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child008 : RowCertificate childOK 8 9 :=
  ⟨rowBlock_sound childOK 1 8 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child009 : RowCertificate childOK 9 10 :=
  ⟨rowBlock_sound childOK 1 9 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child010 : RowCertificate childOK 10 11 :=
  ⟨rowBlock_sound childOK 1 10 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child011 : RowCertificate childOK 11 12 :=
  ⟨rowBlock_sound childOK 1 11 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child012 : RowCertificate childOK 12 13 :=
  ⟨rowBlock_sound childOK 1 12 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child013 : RowCertificate childOK 13 14 :=
  ⟨rowBlock_sound childOK 1 13 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child014 : RowCertificate childOK 14 15 :=
  ⟨rowBlock_sound childOK 1 14 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child015 : RowCertificate childOK 15 16 :=
  ⟨rowBlock_sound childOK 1 15 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child016 : RowCertificate childOK 16 17 :=
  ⟨rowBlock_sound childOK 1 16 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child017 : RowCertificate childOK 17 18 :=
  ⟨rowBlock_sound childOK 1 17 (by decide +kernel)⟩
private theorem allChildren : RowSpan childOK 0 18 := (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join child000.checked child001.checked) (RowSpan.join child002.checked child003.checked)) (RowSpan.join (RowSpan.join child004.checked child005.checked) (RowSpan.join child006.checked (RowSpan.join child007.checked child008.checked)))) (RowSpan.join (RowSpan.join (RowSpan.join child009.checked child010.checked) (RowSpan.join child011.checked child012.checked)) (RowSpan.join (RowSpan.join child013.checked child014.checked) (RowSpan.join child015.checked (RowSpan.join child016.checked child017.checked)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem parentChecked : FourFast.tree childKnown 5 16 18 6545=true := by decide +kernel
theorem checked : rowsOK 14=true := FourFast.expand childKnown (FourFront.hit_sound childAt childIx 18 allChildren) 5 16 18 6545 parentChecked
end A340230.FourCertificate.C0.Split014
end

section
namespace A340230.FourCertificate.C0.Split009
open PrimePower
private def childAtPart0 : Array ℕ := #[0x1174c0070106, 0x16d3c0090106, 0x1983400a0106, 0x1ee2400c0106, 0x26f0c00f0106, 0x29a040100106, 0x31aec0130106, 0x370dc0150106, 0x39bd40160106, 0xb8612c0070086, 0x19c50bc0090086, 0x23fa15400a0086, 0x3fd186400c0086]
def childAt (i : ℕ) : ℕ :=
  let j := i/32
  childAtPart0[i%32]?.getD 0
def childIx (b : ℕ) : ℕ := (if b<50875 then (if b<31625 then (if b<23375 then 0 else (if b<26125 then 1 else 2)) else (if b<39875 then 3 else (if b<42625 then 4 else 5))) else (if b<3020875 then (if b<56375 then 6 else (if b<59125 then 7 else 8)) else (if b<9431125 then (if b<6755375 then 9 else 10) else (if b<16729625 then 11 else 12))))
def childOK (i : ℕ) := FourFront.packedCheck (childAt i)
def childKnown := FourFront.hit childAt childIx 13
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child000 : RowCertificate childOK 0 1 :=
  ⟨rowBlock_sound childOK 1 0 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child001 : RowCertificate childOK 1 2 :=
  ⟨rowBlock_sound childOK 1 1 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child002 : RowCertificate childOK 2 3 :=
  ⟨rowBlock_sound childOK 1 2 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child003 : RowCertificate childOK 3 4 :=
  ⟨rowBlock_sound childOK 1 3 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child004 : RowCertificate childOK 4 5 :=
  ⟨rowBlock_sound childOK 1 4 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child005 : RowCertificate childOK 5 6 :=
  ⟨rowBlock_sound childOK 1 5 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child006 : RowCertificate childOK 6 7 :=
  ⟨rowBlock_sound childOK 1 6 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child007 : RowCertificate childOK 7 8 :=
  ⟨rowBlock_sound childOK 1 7 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child008 : RowCertificate childOK 8 9 :=
  ⟨rowBlock_sound childOK 1 8 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child009 : RowCertificate childOK 9 10 :=
  ⟨rowBlock_sound childOK 1 9 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child010 : RowCertificate childOK 10 11 :=
  ⟨rowBlock_sound childOK 1 10 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child011 : RowCertificate childOK 11 12 :=
  ⟨rowBlock_sound childOK 1 11 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child012 : RowCertificate childOK 12 13 :=
  ⟨rowBlock_sound childOK 1 12 (by decide +kernel)⟩
private theorem allChildren : RowSpan childOK 0 13 := (RowSpan.join (RowSpan.join (RowSpan.join child000.checked (RowSpan.join child001.checked child002.checked)) (RowSpan.join child003.checked (RowSpan.join child004.checked child005.checked))) (RowSpan.join (RowSpan.join child006.checked (RowSpan.join child007.checked child008.checked)) (RowSpan.join (RowSpan.join child009.checked child010.checked) (RowSpan.join child011.checked child012.checked))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem parentChecked : FourFast.tree childKnown 7 32 12 1375=true := by decide +kernel
theorem checked : rowsOK 9=true := FourFast.expand childKnown (FourFront.hit_sound childAt childIx 13 allChildren) 7 32 12 1375 parentChecked
end A340230.FourCertificate.C0.Split009
end

section

namespace A340230.FourCertificate.C0

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB000 : RowCertificate rowsOK 0 4 :=
  ⟨rowBlock_sound rowsOK 4 0 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB001 : RowCertificate rowsOK 4 5 :=
  ⟨rowBlock_sound rowsOK 1 4 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB002 : RowCertificate rowsOK 5 9 :=
  ⟨rowBlock_sound rowsOK 4 5 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB003 : RowCertificate rowsOK 9 10 :=
  ⟨fun j a h => by
    have he : j=9 := by omega
    rw [he]
    exact Split009.checked⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB004 : RowCertificate rowsOK 10 14 :=
  ⟨rowBlock_sound rowsOK 4 10 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB005 : RowCertificate rowsOK 14 15 :=
  ⟨fun j a h => by
    have he : j=14 := by omega
    rw [he]
    exact Split014.checked⟩
theorem rowsSpan000 : RowSpan rowsOK 0 15 := (RowSpan.join (RowSpan.join rowsB000.checked (RowSpan.join rowsB001.checked rowsB002.checked)) (RowSpan.join rowsB003.checked (RowSpan.join rowsB004.checked rowsB005.checked)))

end A340230.FourCertificate.C0
end

section
namespace A340230.FourCertificate.C0.Split017
open PrimePower
private def childAtPart0 : Array ℕ := #[0x8f85400a0084, 0xadbc400c0084, 0xdb0ec00f0084, 0xea2a40100084, 0x1177cc0130084, 0x135b3c0150084, 0x144cf40160084, 0x1630640180084, 0x19058c01b0084, 0x1bdab401e0084, 0x1ccc6c01f0084, 0x1fa1940220084, 0x2185040240084, 0xca62e7400a0044, 0x1670200400c0044, 0x2cfa374c00f0044]
def childAt (i : ℕ) : ℕ :=
  let j := i/32
  childAtPart0[i%32]?.getD 0
def childIx (b : ℕ) : ℕ := (if b<409955 then (if b<286195 then (if b<224315 then (if b<177905 then 0 else 1) else (if b<239785 then 2 else 3)) else (if b<332605 then (if b<317135 then 4 else 5) else (if b<363545 then 6 else 7))) else (if b<549185 then (if b<471835 then (if b<456365 then 8 else 9) else (if b<518245 then 10 else 11)) else (if b<94111745 then (if b<53054365 then 12 else 13) else (if b<188648915 then 14 else 15))))
def childOK (i : ℕ) := FourFront.packedCheck (childAt i)
def childKnown := FourFront.hit childAt childIx 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child000 : RowCertificate childOK 0 1 :=
  ⟨rowBlock_sound childOK 1 0 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child001 : RowCertificate childOK 1 2 :=
  ⟨rowBlock_sound childOK 1 1 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child002 : RowCertificate childOK 2 3 :=
  ⟨rowBlock_sound childOK 1 2 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child003 : RowCertificate childOK 3 4 :=
  ⟨rowBlock_sound childOK 1 3 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child004 : RowCertificate childOK 4 5 :=
  ⟨rowBlock_sound childOK 1 4 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child005 : RowCertificate childOK 5 6 :=
  ⟨rowBlock_sound childOK 1 5 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child006 : RowCertificate childOK 6 7 :=
  ⟨rowBlock_sound childOK 1 6 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child007 : RowCertificate childOK 7 8 :=
  ⟨rowBlock_sound childOK 1 7 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child008 : RowCertificate childOK 8 9 :=
  ⟨rowBlock_sound childOK 1 8 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child009 : RowCertificate childOK 9 10 :=
  ⟨rowBlock_sound childOK 1 9 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child010 : RowCertificate childOK 10 11 :=
  ⟨rowBlock_sound childOK 1 10 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child011 : RowCertificate childOK 11 12 :=
  ⟨rowBlock_sound childOK 1 11 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child012 : RowCertificate childOK 12 13 :=
  ⟨rowBlock_sound childOK 1 12 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child013 : RowCertificate childOK 13 14 :=
  ⟨rowBlock_sound childOK 1 13 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child014 : RowCertificate childOK 14 15 :=
  ⟨rowBlock_sound childOK 1 14 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child015 : RowCertificate childOK 15 16 :=
  ⟨rowBlock_sound childOK 1 15 (by decide +kernel)⟩
private theorem allChildren : RowSpan childOK 0 16 := (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join child000.checked child001.checked) (RowSpan.join child002.checked child003.checked)) (RowSpan.join (RowSpan.join child004.checked child005.checked) (RowSpan.join child006.checked child007.checked))) (RowSpan.join (RowSpan.join (RowSpan.join child008.checked child009.checked) (RowSpan.join child010.checked child011.checked)) (RowSpan.join (RowSpan.join child012.checked child013.checked) (RowSpan.join child014.checked child015.checked))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem parentChecked : FourFast.tree childKnown 5 16 18 7735=true := by decide +kernel
theorem checked : rowsOK 17=true := FourFast.expand childKnown (FourFront.hit_sound childAt childIx 16 allChildren) 5 16 18 7735 parentChecked
end A340230.FourCertificate.C0.Split017
end

section
namespace A340230.FourCertificate.C0.Split016
open PrimePower
private def childAtPart0 : Array ℕ := #[0xa44d400c0084, 0xcf29c00f0084, 0xdd7340100084, 0x1084fc0130084, 0x124e2c0150084, 0x1332c40160084, 0x14fbf40180084, 0x17a9bc01b0084, 0x1a578401e0084, 0x1b3c1c01f0084, 0x1de9e40220084, 0x1fb3140240084, 0x2097ac0250084, 0x15383a1400c0044, 0x2a89027c00f0044, 0x33f4da340100044]
def childAt (i : ℕ) : ℕ :=
  let j := i/32
  childAtPart0[i%32]?.getD 0
def childIx (b : ℕ) : ℕ := (if b<431585 then (if b<299915 then (if b<226765 then (if b<212135 then 0 else 1) else (if b<270655 then 2 else 3)) else (if b<343805 then (if b<314545 then 4 else 5) else (if b<387695 then 6 else 7))) else (if b<533995 then (if b<490105 then (if b<446215 then 8 else 9) else (if b<519365 then 10 else 11)) else (if b<178405535 then (if b<89001605 then 12 else 13) else (if b<217921165 then 14 else 15))))
def childOK (i : ℕ) := FourFront.packedCheck (childAt i)
def childKnown := FourFront.hit childAt childIx 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child000 : RowCertificate childOK 0 1 :=
  ⟨rowBlock_sound childOK 1 0 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child001 : RowCertificate childOK 1 2 :=
  ⟨rowBlock_sound childOK 1 1 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child002 : RowCertificate childOK 2 3 :=
  ⟨rowBlock_sound childOK 1 2 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child003 : RowCertificate childOK 3 4 :=
  ⟨rowBlock_sound childOK 1 3 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child004 : RowCertificate childOK 4 5 :=
  ⟨rowBlock_sound childOK 1 4 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child005 : RowCertificate childOK 5 6 :=
  ⟨rowBlock_sound childOK 1 5 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child006 : RowCertificate childOK 6 7 :=
  ⟨rowBlock_sound childOK 1 6 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child007 : RowCertificate childOK 7 8 :=
  ⟨rowBlock_sound childOK 1 7 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child008 : RowCertificate childOK 8 9 :=
  ⟨rowBlock_sound childOK 1 8 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child009 : RowCertificate childOK 9 10 :=
  ⟨rowBlock_sound childOK 1 9 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child010 : RowCertificate childOK 10 11 :=
  ⟨rowBlock_sound childOK 1 10 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child011 : RowCertificate childOK 11 12 :=
  ⟨rowBlock_sound childOK 1 11 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child012 : RowCertificate childOK 12 13 :=
  ⟨rowBlock_sound childOK 1 12 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child013 : RowCertificate childOK 13 14 :=
  ⟨rowBlock_sound childOK 1 13 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child014 : RowCertificate childOK 14 15 :=
  ⟨rowBlock_sound childOK 1 14 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child015 : RowCertificate childOK 15 16 :=
  ⟨rowBlock_sound childOK 1 15 (by decide +kernel)⟩
private theorem allChildren : RowSpan childOK 0 16 := (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join child000.checked child001.checked) (RowSpan.join child002.checked child003.checked)) (RowSpan.join (RowSpan.join child004.checked child005.checked) (RowSpan.join child006.checked child007.checked))) (RowSpan.join (RowSpan.join (RowSpan.join child008.checked child009.checked) (RowSpan.join child010.checked child011.checked)) (RowSpan.join (RowSpan.join child012.checked child013.checked) (RowSpan.join child014.checked child015.checked))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem parentChecked : FourFast.tree childKnown 5 16 20 7315=true := by decide +kernel
theorem checked : rowsOK 16=true := FourFast.expand childKnown (FourFront.hit_sound childAt childIx 16 allChildren) 5 16 20 7315 parentChecked
end A340230.FourCertificate.C0.Split016
end

section

namespace A340230.FourCertificate.C0

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB006 : RowCertificate rowsOK 15 16 :=
  ⟨rowBlock_sound rowsOK 1 15 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB007 : RowCertificate rowsOK 16 17 :=
  ⟨fun j a h => by
    have he : j=16 := by omega
    rw [he]
    exact Split016.checked⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB008 : RowCertificate rowsOK 17 18 :=
  ⟨fun j a h => by
    have he : j=17 := by omega
    rw [he]
    exact Split017.checked⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB009 : RowCertificate rowsOK 18 19 :=
  ⟨rowBlock_sound rowsOK 1 18 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB010 : RowCertificate rowsOK 19 22 :=
  ⟨rowBlock_sound rowsOK 3 19 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB011 : RowCertificate rowsOK 22 23 :=
  ⟨rowBlock_sound rowsOK 1 22 (by decide +kernel)⟩
theorem rowsSpan001 : RowSpan rowsOK 15 23 := (RowSpan.join (RowSpan.join rowsB006.checked (RowSpan.join rowsB007.checked rowsB008.checked)) (RowSpan.join rowsB009.checked (RowSpan.join rowsB010.checked rowsB011.checked)))

end A340230.FourCertificate.C0
end

section
namespace A340230.FourCertificate.C0.Split034
open PrimePower
private def childAtPart0 : Array ℕ := #[0xef7f40070085, 0x1393040090085, 0x15e08c00a0085, 0x1a7b9c00c0085, 0x21643400f0085, 0x23b1bc0100085, 0x2a9a540130085, 0x2f35640150085, 0x3182ec0160085, 0x361dfc0180085, 0x3d069401b0085, 0x9e1b0140070045, 0x1618f7840090045, 0x1ed9a56c00a0045, 0x36b96d5c00c0045]
def childAt (i : ℕ) : ℕ :=
  let j := i/32
  childAtPart0[i%32]?.getD 0
def childIx (b : ℕ) : ℕ := (if b<773465 then (if b<433895 then (if b<320705 then 0 else (if b<358435 then 1 else 2)) else (if b<584815 then (if b<547085 then 3 else 4) else (if b<698005 then 5 else 6))) else (if b<41446405 then (if b<886655 then (if b<811195 then 7 else 8) else (if b<999845 then 9 else 10)) else (if b<129395035 then (if b<92683745 then 11 else 12) else (if b<229530455 then 13 else 14))))
def childOK (i : ℕ) := FourFront.packedCheck (childAt i)
def childKnown := FourFront.hit childAt childIx 15
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child000 : RowCertificate childOK 0 1 :=
  ⟨rowBlock_sound childOK 1 0 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child001 : RowCertificate childOK 1 2 :=
  ⟨rowBlock_sound childOK 1 1 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child002 : RowCertificate childOK 2 3 :=
  ⟨rowBlock_sound childOK 1 2 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child003 : RowCertificate childOK 3 4 :=
  ⟨rowBlock_sound childOK 1 3 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child004 : RowCertificate childOK 4 5 :=
  ⟨rowBlock_sound childOK 1 4 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child005 : RowCertificate childOK 5 6 :=
  ⟨rowBlock_sound childOK 1 5 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child006 : RowCertificate childOK 6 7 :=
  ⟨rowBlock_sound childOK 1 6 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child007 : RowCertificate childOK 7 8 :=
  ⟨rowBlock_sound childOK 1 7 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child008 : RowCertificate childOK 8 9 :=
  ⟨rowBlock_sound childOK 1 8 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child009 : RowCertificate childOK 9 10 :=
  ⟨rowBlock_sound childOK 1 9 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child010 : RowCertificate childOK 10 11 :=
  ⟨rowBlock_sound childOK 1 10 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child011 : RowCertificate childOK 11 12 :=
  ⟨rowBlock_sound childOK 1 11 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child012 : RowCertificate childOK 12 13 :=
  ⟨rowBlock_sound childOK 1 12 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child013 : RowCertificate childOK 13 14 :=
  ⟨rowBlock_sound childOK 1 13 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child014 : RowCertificate childOK 14 15 :=
  ⟨rowBlock_sound childOK 1 14 (by decide +kernel)⟩
private theorem allChildren : RowSpan childOK 0 15 := (RowSpan.join (RowSpan.join (RowSpan.join child000.checked (RowSpan.join child001.checked child002.checked)) (RowSpan.join (RowSpan.join child003.checked child004.checked) (RowSpan.join child005.checked child006.checked))) (RowSpan.join (RowSpan.join (RowSpan.join child007.checked child008.checked) (RowSpan.join child009.checked child010.checked)) (RowSpan.join (RowSpan.join child011.checked child012.checked) (RowSpan.join child013.checked child014.checked))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem parentChecked : FourFast.tree childKnown 6 16 12 18865=true := by decide +kernel
theorem checked : rowsOK 34=true := FourFast.expand childKnown (FourFront.hit_sound childAt childIx 15 allChildren) 6 16 12 18865 parentChecked
end A340230.FourCertificate.C0.Split034
end

section
namespace A340230.FourCertificate.C0.Split023
open PrimePower
private def childAtPart0 : Array ℕ := #[0xbcd7c0090085, 0xd30f400a0085, 0xff7e400c0085, 0x14224c00f0085, 0x1585c40100085, 0x19b02c0130085, 0x1c771c0150085, 0x1dda940160085, 0x20a1840180085, 0x24cbec01b0085, 0x28f65401e0085, 0x2a59cc01f0085, 0xd52f8fc0090045, 0x129a081400a0045, 0x20ff3e2400c0045]
def childAt (i : ℕ) : ℕ :=
  let j := i/32
  childAtPart0[i%32]?.getD 0
def childIx (b : ℕ) : ℕ := (if b<489125 then (if b<329875 then (if b<216125 then 0 else (if b<261625 then 1 else 2)) else (if b<420875 then (if b<352625 then 3 else 4) else (if b<466375 then 5 else 6))) else (if b<693875 then (if b<602875 then (if b<534625 then 7 else 8) else (if b<671125 then 9 else 10)) else (if b<78021125 then (if b<55885375 then 11 else 12) else (if b<138399625 then 13 else 14))))
def childOK (i : ℕ) := FourFront.packedCheck (childAt i)
def childKnown := FourFront.hit childAt childIx 15
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child000 : RowCertificate childOK 0 1 :=
  ⟨rowBlock_sound childOK 1 0 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child001 : RowCertificate childOK 1 2 :=
  ⟨rowBlock_sound childOK 1 1 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child002 : RowCertificate childOK 2 3 :=
  ⟨rowBlock_sound childOK 1 2 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child003 : RowCertificate childOK 3 4 :=
  ⟨rowBlock_sound childOK 1 3 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child004 : RowCertificate childOK 4 5 :=
  ⟨rowBlock_sound childOK 1 4 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child005 : RowCertificate childOK 5 6 :=
  ⟨rowBlock_sound childOK 1 5 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child006 : RowCertificate childOK 6 7 :=
  ⟨rowBlock_sound childOK 1 6 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child007 : RowCertificate childOK 7 8 :=
  ⟨rowBlock_sound childOK 1 7 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child008 : RowCertificate childOK 8 9 :=
  ⟨rowBlock_sound childOK 1 8 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child009 : RowCertificate childOK 9 10 :=
  ⟨rowBlock_sound childOK 1 9 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child010 : RowCertificate childOK 10 11 :=
  ⟨rowBlock_sound childOK 1 10 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child011 : RowCertificate childOK 11 12 :=
  ⟨rowBlock_sound childOK 1 11 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child012 : RowCertificate childOK 12 13 :=
  ⟨rowBlock_sound childOK 1 12 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child013 : RowCertificate childOK 13 14 :=
  ⟨rowBlock_sound childOK 1 13 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child014 : RowCertificate childOK 14 15 :=
  ⟨rowBlock_sound childOK 1 14 (by decide +kernel)⟩
private theorem allChildren : RowSpan childOK 0 15 := (RowSpan.join (RowSpan.join (RowSpan.join child000.checked (RowSpan.join child001.checked child002.checked)) (RowSpan.join (RowSpan.join child003.checked child004.checked) (RowSpan.join child005.checked child006.checked))) (RowSpan.join (RowSpan.join (RowSpan.join child007.checked child008.checked) (RowSpan.join child009.checked child010.checked)) (RowSpan.join (RowSpan.join child011.checked child012.checked) (RowSpan.join child013.checked child014.checked))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem parentChecked : FourFast.tree childKnown 6 16 14 11375=true := by decide +kernel
theorem checked : rowsOK 23=true := FourFast.expand childKnown (FourFront.hit_sound childAt childIx 15 allChildren) 6 16 14 11375 parentChecked
end A340230.FourCertificate.C0.Split023
end

section

namespace A340230.FourCertificate.C0

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB012 : RowCertificate rowsOK 23 24 :=
  ⟨fun j a h => by
    have he : j=23 := by omega
    rw [he]
    exact Split023.checked⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB013 : RowCertificate rowsOK 24 28 :=
  ⟨rowBlock_sound rowsOK 4 24 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB014 : RowCertificate rowsOK 28 31 :=
  ⟨rowBlock_sound rowsOK 3 28 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB015 : RowCertificate rowsOK 31 34 :=
  ⟨rowBlock_sound rowsOK 3 31 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB016 : RowCertificate rowsOK 34 35 :=
  ⟨fun j a h => by
    have he : j=34 := by omega
    rw [he]
    exact Split034.checked⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB017 : RowCertificate rowsOK 35 39 :=
  ⟨rowBlock_sound rowsOK 4 35 (by decide +kernel)⟩
theorem rowsSpan002 : RowSpan rowsOK 23 39 := (RowSpan.join (RowSpan.join rowsB012.checked (RowSpan.join rowsB013.checked rowsB014.checked)) (RowSpan.join rowsB015.checked (RowSpan.join rowsB016.checked rowsB017.checked)))

end A340230.FourCertificate.C0
end

section
namespace A340230.FourCertificate.C0.Split050
open PrimePower
private def childAtPart0 : Array ℕ := #[0x857ec400c0043, 0xa851ec00f0043, 0xb3eda40100043, 0xd6c0cc0130043, 0xedf83c0150043, 0xf993f40160043, 0x110cb640180043, 0x1339e8c01b0043, 0x15671b401e0043, 0x1620d6c01f0043, 0x184e0940220043, 0x19c18040240043, 0x1a7b3bc0250043, 0x1ca86e40280043, 0x1e1be5402a0043, 0x204917c02d0043, 0x233005c0310043, 0x24a37cc0330043, 0x255d3840340043, 0x26d0af40360043, 0x278a6ac0370043, 0x28fde1c0390043, 0x2e120240400043, 0x113daf30400c0023, 0x228f5204c00f0023, 0x2a36f14a40100023, 0x47c6d02ec0130023]
def childAt (i : ℕ) : ℕ :=
  let j := i/32
  childAtPart0[i%32]?.getD 0
def childIx (b : ℕ) : ℕ := (if b<7512505 then (if b<4469465 then (if b<3518515 then (if b<2757755 then 0 else (if b<2947945 then 1 else 2)) else (if b<3898895 then 3 else (if b<4089085 then 4 else 5))) else (if b<5800795 then (if b<5040035 then 6 else (if b<5610605 then 7 else 8)) else (if b<6751745 then (if b<6371365 then 9 else 10) else (if b<6941935 then 11 else 12)))) else (if b<10365355 then (if b<9224215 then (if b<7892885 then 13 else (if b<8463455 then 14 else 15)) else (if b<9794785 then (if b<9604595 then 16 else 17) else (if b<10175165 then 18 else 19))) else (if b<1157020865 then (if b<10745735 then 20 else (if b<12077065 then 21 else 22)) else (if b<2832975145 then (if b<2319271955 then 23 else 24) else (if b<4816847035 then 25 else 26)))))
def childOK (i : ℕ) := FourFront.packedCheck (childAt i)
def childKnown := FourFront.hit childAt childIx 27
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child000 : RowCertificate childOK 0 1 :=
  ⟨rowBlock_sound childOK 1 0 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child001 : RowCertificate childOK 1 2 :=
  ⟨rowBlock_sound childOK 1 1 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child002 : RowCertificate childOK 2 3 :=
  ⟨rowBlock_sound childOK 1 2 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child003 : RowCertificate childOK 3 4 :=
  ⟨rowBlock_sound childOK 1 3 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child004 : RowCertificate childOK 4 5 :=
  ⟨rowBlock_sound childOK 1 4 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child005 : RowCertificate childOK 5 6 :=
  ⟨rowBlock_sound childOK 1 5 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child006 : RowCertificate childOK 6 7 :=
  ⟨rowBlock_sound childOK 1 6 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child007 : RowCertificate childOK 7 8 :=
  ⟨rowBlock_sound childOK 1 7 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child008 : RowCertificate childOK 8 9 :=
  ⟨rowBlock_sound childOK 1 8 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child009 : RowCertificate childOK 9 10 :=
  ⟨rowBlock_sound childOK 1 9 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child010 : RowCertificate childOK 10 11 :=
  ⟨rowBlock_sound childOK 1 10 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child011 : RowCertificate childOK 11 12 :=
  ⟨rowBlock_sound childOK 1 11 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child012 : RowCertificate childOK 12 13 :=
  ⟨rowBlock_sound childOK 1 12 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child013 : RowCertificate childOK 13 14 :=
  ⟨rowBlock_sound childOK 1 13 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child014 : RowCertificate childOK 14 15 :=
  ⟨rowBlock_sound childOK 1 14 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child015 : RowCertificate childOK 15 16 :=
  ⟨rowBlock_sound childOK 1 15 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child016 : RowCertificate childOK 16 17 :=
  ⟨rowBlock_sound childOK 1 16 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child017 : RowCertificate childOK 17 18 :=
  ⟨rowBlock_sound childOK 1 17 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child018 : RowCertificate childOK 18 19 :=
  ⟨rowBlock_sound childOK 1 18 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child019 : RowCertificate childOK 19 20 :=
  ⟨rowBlock_sound childOK 1 19 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child020 : RowCertificate childOK 20 21 :=
  ⟨rowBlock_sound childOK 1 20 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child021 : RowCertificate childOK 21 22 :=
  ⟨rowBlock_sound childOK 1 21 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child022 : RowCertificate childOK 22 23 :=
  ⟨rowBlock_sound childOK 1 22 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child023 : RowCertificate childOK 23 24 :=
  ⟨rowBlock_sound childOK 1 23 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child024 : RowCertificate childOK 24 25 :=
  ⟨rowBlock_sound childOK 1 24 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child025 : RowCertificate childOK 25 26 :=
  ⟨rowBlock_sound childOK 1 25 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child026 : RowCertificate childOK 26 27 :=
  ⟨rowBlock_sound childOK 1 26 (by decide +kernel)⟩
private theorem allChildren : RowSpan childOK 0 27 := (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join child000.checked (RowSpan.join child001.checked child002.checked)) (RowSpan.join child003.checked (RowSpan.join child004.checked child005.checked))) (RowSpan.join (RowSpan.join child006.checked (RowSpan.join child007.checked child008.checked)) (RowSpan.join (RowSpan.join child009.checked child010.checked) (RowSpan.join child011.checked child012.checked)))) (RowSpan.join (RowSpan.join (RowSpan.join child013.checked (RowSpan.join child014.checked child015.checked)) (RowSpan.join (RowSpan.join child016.checked child017.checked) (RowSpan.join child018.checked child019.checked))) (RowSpan.join (RowSpan.join child020.checked (RowSpan.join child021.checked child022.checked)) (RowSpan.join (RowSpan.join child023.checked child024.checked) (RowSpan.join child025.checked child026.checked)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem parentChecked : FourFast.tree childKnown 4 8 20 95095=true := by decide +kernel
theorem checked : rowsOK 50=true := FourFast.expand childKnown (FourFront.hit_sound childAt childIx 27 allChildren) 4 8 20 95095 parentChecked
end A340230.FourCertificate.C0.Split050
end

section
namespace A340230.FourCertificate.C0.Split049
open PrimePower
private def childAtPart0 : Array ℕ := #[0x62ab9c00a0043, 0x77716c00c0043, 0x969a2400f0043, 0xa0fd0c0100043, 0xc025c40130043, 0xd4eb940150043, 0xdf4e7c0160043, 0xf4144c0180043, 0x1133d0401b0043, 0x13265bc01e0043, 0x13cc8a401f0043, 0x15bf15c0220043, 0x170b72c0240043, 0x17b1a140250043, 0x19a42cc0280043, 0x1af089c02a0043, 0x1ce315402d0043, 0x1f7bcf40310043, 0x20c82c40330043, 0x216e5ac0340043, 0x22bab7c0360043, 0x2360e640370043, 0x24ad4340390043, 0x293888c0400043, 0x2a84e5c0420043, 0x8b23fefc00a0023, 0xf6d1602c00c0023, 0x1eec0604400f0023, 0x25c55ea0c0100023, 0x40389f5240130023]
def childAt (i : ℕ) : ℕ :=
  let j := i/32
  childAtPart0[i%32]?.getD 0
def childIx (b : ℕ) : ℕ := (if b<7062055 then (if b<3998995 then (if b<2637635 then (if b<1956955 then 0 else (if b<2467465 then 1 else 2)) else (if b<3488485 then (if b<3148145 then 3 else 4) else (if b<3658655 then 5 else 6))) else (if b<5700695 then (if b<5020015 then (if b<4509505 then 7 else 8) else (if b<5190185 then 9 else 10)) else (if b<6211205 then (if b<6041035 then 11 else 12) else (if b<6721715 then 13 else 14)))) else (if b<9614605 then (if b<8593585 then (if b<7572565 then 15 else (if b<8253245 then 16 else 17)) else (if b<9104095 then (if b<8763755 then 18 else 19) else (if b<9274265 then 20 else 21))) else (if b<1035229195 then (if b<11146135 then (if b<10805795 then 22 else 23) else (if b<583598015 then 24 else 25)) else (if b<2534767235 then (if b<2075138065 then 26 else 27) else (if b<4309810505 then 28 else 29)))))
def childOK (i : ℕ) := FourFront.packedCheck (childAt i)
def childKnown := FourFront.hit childAt childIx 30
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child000 : RowCertificate childOK 0 1 :=
  ⟨rowBlock_sound childOK 1 0 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child001 : RowCertificate childOK 1 2 :=
  ⟨rowBlock_sound childOK 1 1 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child002 : RowCertificate childOK 2 3 :=
  ⟨rowBlock_sound childOK 1 2 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child003 : RowCertificate childOK 3 4 :=
  ⟨rowBlock_sound childOK 1 3 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child004 : RowCertificate childOK 4 5 :=
  ⟨rowBlock_sound childOK 1 4 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child005 : RowCertificate childOK 5 6 :=
  ⟨rowBlock_sound childOK 1 5 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child006 : RowCertificate childOK 6 7 :=
  ⟨rowBlock_sound childOK 1 6 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child007 : RowCertificate childOK 7 8 :=
  ⟨rowBlock_sound childOK 1 7 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child008 : RowCertificate childOK 8 9 :=
  ⟨rowBlock_sound childOK 1 8 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child009 : RowCertificate childOK 9 10 :=
  ⟨rowBlock_sound childOK 1 9 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child010 : RowCertificate childOK 10 11 :=
  ⟨rowBlock_sound childOK 1 10 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child011 : RowCertificate childOK 11 12 :=
  ⟨rowBlock_sound childOK 1 11 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child012 : RowCertificate childOK 12 13 :=
  ⟨rowBlock_sound childOK 1 12 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child013 : RowCertificate childOK 13 14 :=
  ⟨rowBlock_sound childOK 1 13 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child014 : RowCertificate childOK 14 15 :=
  ⟨rowBlock_sound childOK 1 14 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child015 : RowCertificate childOK 15 16 :=
  ⟨rowBlock_sound childOK 1 15 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child016 : RowCertificate childOK 16 17 :=
  ⟨rowBlock_sound childOK 1 16 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child017 : RowCertificate childOK 17 18 :=
  ⟨rowBlock_sound childOK 1 17 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child018 : RowCertificate childOK 18 19 :=
  ⟨rowBlock_sound childOK 1 18 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child019 : RowCertificate childOK 19 20 :=
  ⟨rowBlock_sound childOK 1 19 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child020 : RowCertificate childOK 20 21 :=
  ⟨rowBlock_sound childOK 1 20 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child021 : RowCertificate childOK 21 22 :=
  ⟨rowBlock_sound childOK 1 21 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child022 : RowCertificate childOK 22 23 :=
  ⟨rowBlock_sound childOK 1 22 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child023 : RowCertificate childOK 23 24 :=
  ⟨rowBlock_sound childOK 1 23 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child024 : RowCertificate childOK 24 25 :=
  ⟨rowBlock_sound childOK 1 24 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child025 : RowCertificate childOK 25 26 :=
  ⟨rowBlock_sound childOK 1 25 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child026 : RowCertificate childOK 26 27 :=
  ⟨rowBlock_sound childOK 1 26 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child027 : RowCertificate childOK 27 28 :=
  ⟨rowBlock_sound childOK 1 27 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child028 : RowCertificate childOK 28 29 :=
  ⟨rowBlock_sound childOK 1 28 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child029 : RowCertificate childOK 29 30 :=
  ⟨rowBlock_sound childOK 1 29 (by decide +kernel)⟩
private theorem allChildren : RowSpan childOK 0 30 := (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join child000.checked (RowSpan.join child001.checked child002.checked)) (RowSpan.join (RowSpan.join child003.checked child004.checked) (RowSpan.join child005.checked child006.checked))) (RowSpan.join (RowSpan.join (RowSpan.join child007.checked child008.checked) (RowSpan.join child009.checked child010.checked)) (RowSpan.join (RowSpan.join child011.checked child012.checked) (RowSpan.join child013.checked child014.checked)))) (RowSpan.join (RowSpan.join (RowSpan.join child015.checked (RowSpan.join child016.checked child017.checked)) (RowSpan.join (RowSpan.join child018.checked child019.checked) (RowSpan.join child020.checked child021.checked))) (RowSpan.join (RowSpan.join (RowSpan.join child022.checked child023.checked) (RowSpan.join child024.checked child025.checked)) (RowSpan.join (RowSpan.join child026.checked child027.checked) (RowSpan.join child028.checked child029.checked)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem parentChecked : FourFast.tree childKnown 4 8 18 85085=true := by decide +kernel
theorem checked : rowsOK 49=true := FourFast.expand childKnown (FourFront.hit_sound childAt childIx 30 allChildren) 4 8 18 85085 parentChecked
end A340230.FourCertificate.C0.Split049
end

section

namespace A340230.FourCertificate.C0

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB018 : RowCertificate rowsOK 39 43 :=
  ⟨rowBlock_sound rowsOK 4 39 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB019 : RowCertificate rowsOK 43 44 :=
  ⟨rowBlock_sound rowsOK 1 43 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB020 : RowCertificate rowsOK 44 49 :=
  ⟨rowBlock_sound rowsOK 5 44 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB021 : RowCertificate rowsOK 49 50 :=
  ⟨fun j a h => by
    have he : j=49 := by omega
    rw [he]
    exact Split049.checked⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB022 : RowCertificate rowsOK 50 51 :=
  ⟨fun j a h => by
    have he : j=50 := by omega
    rw [he]
    exact Split050.checked⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB023 : RowCertificate rowsOK 51 52 :=
  ⟨rowBlock_sound rowsOK 1 51 (by decide +kernel)⟩
theorem rowsSpan003 : RowSpan rowsOK 39 52 := (RowSpan.join (RowSpan.join rowsB018.checked (RowSpan.join rowsB019.checked rowsB020.checked)) (RowSpan.join rowsB021.checked (RowSpan.join rowsB022.checked rowsB023.checked)))

end A340230.FourCertificate.C0
end

section
namespace A340230.FourCertificate.C0.Split052
open PrimePower
private def childAtPart0 : Array ℕ := #[0x81d4540090044, 0x911a7c00a0044, 0xafa6cc00c0044, 0xdd794400f0044, 0xecbf6c0100044, 0x11a91e40130044, 0x1391e340150044, 0x148645c0160044, 0x166f0ac0180044, 0x194c32401b0044, 0x1c2959c01e0044, 0x1d1dbc401f0044, 0x1ffae3c0220044, 0x21e3a8c0240044, 0x22d80b40250044, 0x25b532c0280044, 0x279df7c02a0044, 0x2a7b1f402d0044, 0x2e4ca940310044, 0x30356e40330044, 0x3129d0c0340044, 0x331295c0360044, 0x3406f840370044, 0x35efbd40390044, 0x9290b2d40090024, 0xcc9e58dc00a0024, 0x16af7ab8c00c0024, 0x2d793606400f0024, 0x378ba946c0100024]
def childAt (i : ℕ) : ℕ :=
  let j := i/32
  childAtPart0[i%32]?.getD 0
def childIx (b : ℕ) : ℕ := (if b<9134125 then (if b<5380375 then (if b<3628625 then (if b<2377375 then 0 else (if b<2877875 then 1 else 2)) else (if b<4629625 then (if b<3878875 then 3 else 4) else (if b<5130125 then 5 else 6))) else (if b<7382375 then (if b<5880875 then 7 else (if b<6631625 then 8 else 9)) else (if b<8383375 then (if b<7632625 then 10 else 11) else (if b<8883875 then 12 else 13)))) else (if b<13388375 then (if b<11136125 then (if b<9884875 then 14 else (if b<10385375 then 15 else 16)) else (if b<12637625 then (if b<12137125 then 17 else 18) else (if b<12887875 then 19 else 20))) else (if b<858232375 then (if b<14139125 then (if b<13638625 then 21 else 22) else (if b<614739125 then 23 else 24)) else (if b<3051673625 then (if b<1522395875 then 25 else 26) else (if b<3727598875 then 27 else 28)))))
def childOK (i : ℕ) := FourFront.packedCheck (childAt i)
def childKnown := FourFront.hit childAt childIx 29
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child000 : RowCertificate childOK 0 1 :=
  ⟨rowBlock_sound childOK 1 0 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child001 : RowCertificate childOK 1 2 :=
  ⟨rowBlock_sound childOK 1 1 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child002 : RowCertificate childOK 2 3 :=
  ⟨rowBlock_sound childOK 1 2 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child003 : RowCertificate childOK 3 4 :=
  ⟨rowBlock_sound childOK 1 3 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child004 : RowCertificate childOK 4 5 :=
  ⟨rowBlock_sound childOK 1 4 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child005 : RowCertificate childOK 5 6 :=
  ⟨rowBlock_sound childOK 1 5 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child006 : RowCertificate childOK 6 7 :=
  ⟨rowBlock_sound childOK 1 6 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child007 : RowCertificate childOK 7 8 :=
  ⟨rowBlock_sound childOK 1 7 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child008 : RowCertificate childOK 8 9 :=
  ⟨rowBlock_sound childOK 1 8 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child009 : RowCertificate childOK 9 10 :=
  ⟨rowBlock_sound childOK 1 9 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child010 : RowCertificate childOK 10 11 :=
  ⟨rowBlock_sound childOK 1 10 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child011 : RowCertificate childOK 11 12 :=
  ⟨rowBlock_sound childOK 1 11 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child012 : RowCertificate childOK 12 13 :=
  ⟨rowBlock_sound childOK 1 12 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child013 : RowCertificate childOK 13 14 :=
  ⟨rowBlock_sound childOK 1 13 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child014 : RowCertificate childOK 14 15 :=
  ⟨rowBlock_sound childOK 1 14 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child015 : RowCertificate childOK 15 16 :=
  ⟨rowBlock_sound childOK 1 15 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child016 : RowCertificate childOK 16 17 :=
  ⟨rowBlock_sound childOK 1 16 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child017 : RowCertificate childOK 17 18 :=
  ⟨rowBlock_sound childOK 1 17 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child018 : RowCertificate childOK 18 19 :=
  ⟨rowBlock_sound childOK 1 18 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child019 : RowCertificate childOK 19 20 :=
  ⟨rowBlock_sound childOK 1 19 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child020 : RowCertificate childOK 20 21 :=
  ⟨rowBlock_sound childOK 1 20 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child021 : RowCertificate childOK 21 22 :=
  ⟨rowBlock_sound childOK 1 21 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child022 : RowCertificate childOK 22 23 :=
  ⟨rowBlock_sound childOK 1 22 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child023 : RowCertificate childOK 23 24 :=
  ⟨rowBlock_sound childOK 1 23 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child024 : RowCertificate childOK 24 25 :=
  ⟨rowBlock_sound childOK 1 24 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child025 : RowCertificate childOK 25 26 :=
  ⟨rowBlock_sound childOK 1 25 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child026 : RowCertificate childOK 26 27 :=
  ⟨rowBlock_sound childOK 1 26 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child027 : RowCertificate childOK 27 28 :=
  ⟨rowBlock_sound childOK 1 27 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def child028 : RowCertificate childOK 28 29 :=
  ⟨rowBlock_sound childOK 1 28 (by decide +kernel)⟩
private theorem allChildren : RowSpan childOK 0 29 := (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join child000.checked (RowSpan.join child001.checked child002.checked)) (RowSpan.join (RowSpan.join child003.checked child004.checked) (RowSpan.join child005.checked child006.checked))) (RowSpan.join (RowSpan.join child007.checked (RowSpan.join child008.checked child009.checked)) (RowSpan.join (RowSpan.join child010.checked child011.checked) (RowSpan.join child012.checked child013.checked)))) (RowSpan.join (RowSpan.join (RowSpan.join child014.checked (RowSpan.join child015.checked child016.checked)) (RowSpan.join (RowSpan.join child017.checked child018.checked) (RowSpan.join child019.checked child020.checked))) (RowSpan.join (RowSpan.join (RowSpan.join child021.checked child022.checked) (RowSpan.join child023.checked child024.checked)) (RowSpan.join (RowSpan.join child025.checked child026.checked) (RowSpan.join child027.checked child028.checked)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem parentChecked : FourFast.tree childKnown 5 8 14 125125=true := by decide +kernel
theorem checked : rowsOK 52=true := FourFast.expand childKnown (FourFront.hit_sound childAt childIx 29 allChildren) 5 8 14 125125 parentChecked
end A340230.FourCertificate.C0.Split052
end

section

namespace A340230.FourCertificate.C0

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB024 : RowCertificate rowsOK 52 53 :=
  ⟨fun j a h => by
    have he : j=52 := by omega
    rw [he]
    exact Split052.checked⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB025 : RowCertificate rowsOK 53 55 :=
  ⟨rowBlock_sound rowsOK 2 53 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB026 : RowCertificate rowsOK 55 58 :=
  ⟨rowBlock_sound rowsOK 3 55 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB027 : RowCertificate rowsOK 58 62 :=
  ⟨rowBlock_sound rowsOK 4 58 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB028 : RowCertificate rowsOK 62 77 :=
  ⟨rowBlock_sound rowsOK 15 62 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB029 : RowCertificate rowsOK 77 95 :=
  ⟨rowBlock_sound rowsOK 18 77 (by decide +kernel)⟩
theorem rowsSpan004 : RowSpan rowsOK 52 95 := (RowSpan.join (RowSpan.join rowsB024.checked (RowSpan.join rowsB025.checked rowsB026.checked)) (RowSpan.join rowsB027.checked (RowSpan.join rowsB028.checked rowsB029.checked)))

end A340230.FourCertificate.C0
end

section

namespace A340230.FourCertificate.C0

open PrimePower

private theorem rowsAll : RowSpan rowsOK 0 95 := (RowSpan.join (RowSpan.join rowsSpan000 rowsSpan001) (RowSpan.join rowsSpan002 (RowSpan.join rowsSpan003 rowsSpan004)))
theorem rowsKnown_sound : ∀ d t lo b, rowsKnown d t lo b=true → FourFast.tree FourFast.empty d t lo b=true :=
  FourFront.hit_sound rowsAt rowsIx 95 rowsAll
theorem baseKnown_sound (d t lo b : ℕ) (h : baseKnown d t lo b=true) : FourFast.tree FourFast.empty d t lo b=true := by
  rw [baseKnown,Bool.or_eq_true] at h
  exact h.elim (rowsKnown_sound d t lo b) (prefix_sound d t lo b)

end A340230.FourCertificate.C0
end

section

namespace A340230.FourCertificate.C0

open PrimePower

private def headAtPart0 : Array ℕ := #[0x140030808, 0x1c0040808, 0x2c0060808, 0x340070808, 0x440090808, 0x4c00a0808, 0x5c00c0808, 0x1f40030408, 0x55c0040408, 0x14cc0060408, 0x22540070408, 0x4cc40090408, 0x4c4b40030208, 0x3243dc0040208]
def headAt (i : ℕ) : ℕ :=
  let j := i/32
  headAtPart0[i%32]?.getD 0
def headIx (b : ℕ) : ℕ :=
  (if b<125 then (if b<13 then (if b<7 then 0 else (if b<11 then 1 else 2)) else (if b<19 then (if b<17 then 3 else 4) else (if b<23 then 5 else 6))) else (if b<2197 then (if b<343 then 7 else (if b<1331 then 8 else 9)) else (if b<78125 then (if b<4913 then 10 else 11) else (if b<823543 then 12 else 13))))
def headOK (i : ℕ) := FourFast.tree baseKnown ((headAt i)%16) ((headAt i)/16%2048) ((headAt i)/32768%32768) ((headAt i)/1073741824)
def headKnown := FourFront.hit headAt headIx 14

end A340230.FourCertificate.C0
end

section

namespace A340230.FourCertificate.C0

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def headB000 : RowCertificate headOK 0 1 :=
  ⟨rowBlock_sound headOK 1 0 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def headB001 : RowCertificate headOK 1 2 :=
  ⟨rowBlock_sound headOK 1 1 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def headB002 : RowCertificate headOK 2 3 :=
  ⟨rowBlock_sound headOK 1 2 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def headB003 : RowCertificate headOK 3 4 :=
  ⟨rowBlock_sound headOK 1 3 (by decide +kernel)⟩
theorem headSpan000 : RowSpan headOK 0 4 := (RowSpan.join (RowSpan.join headB000.checked headB001.checked) (RowSpan.join headB002.checked headB003.checked))

end A340230.FourCertificate.C0
end

section

namespace A340230.FourCertificate.C0

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def headB004 : RowCertificate headOK 4 5 :=
  ⟨rowBlock_sound headOK 1 4 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def headB005 : RowCertificate headOK 5 6 :=
  ⟨rowBlock_sound headOK 1 5 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def headB006 : RowCertificate headOK 6 7 :=
  ⟨rowBlock_sound headOK 1 6 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def headB007 : RowCertificate headOK 7 8 :=
  ⟨rowBlock_sound headOK 1 7 (by decide +kernel)⟩
theorem headSpan001 : RowSpan headOK 4 8 := (RowSpan.join (RowSpan.join headB004.checked headB005.checked) (RowSpan.join headB006.checked headB007.checked))

end A340230.FourCertificate.C0
end

section

namespace A340230.FourCertificate.C0

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def headB008 : RowCertificate headOK 8 9 :=
  ⟨rowBlock_sound headOK 1 8 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def headB009 : RowCertificate headOK 9 10 :=
  ⟨rowBlock_sound headOK 1 9 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def headB010 : RowCertificate headOK 10 11 :=
  ⟨rowBlock_sound headOK 1 10 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def headB011 : RowCertificate headOK 11 12 :=
  ⟨rowBlock_sound headOK 1 11 (by decide +kernel)⟩
theorem headSpan002 : RowSpan headOK 8 12 := (RowSpan.join (RowSpan.join headB008.checked headB009.checked) (RowSpan.join headB010.checked headB011.checked))

end A340230.FourCertificate.C0
end

section

namespace A340230.FourCertificate.C0

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def headB012 : RowCertificate headOK 12 13 :=
  ⟨rowBlock_sound headOK 1 12 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def headB013 : RowCertificate headOK 13 14 :=
  ⟨rowBlock_sound headOK 1 13 (by decide +kernel)⟩
theorem headSpan003 : RowSpan headOK 12 14 := (RowSpan.join headB012.checked headB013.checked)

end A340230.FourCertificate.C0
end

section

namespace A340230.FourCertificate.C0

open PrimePower

private theorem headAll : RowSpan headOK 0 14 := (RowSpan.join (RowSpan.join headSpan000 headSpan001) (RowSpan.join headSpan002 headSpan003))
theorem headKnown_sound : ∀ d t lo b, headKnown d t lo b=true → FourFast.tree FourFast.empty d t lo b=true :=
  FourFront.hit_sound headAt headIx 14 (fun i a h => FourFast.expand baseKnown baseKnown_sound _ _ _ _ (headAll i a h))
theorem head5 : FourFast.tree FourFast.empty 8 128 6 5=true :=
  headKnown_sound _ _ _ _ (by decide +kernel)
theorem head7 : FourFast.tree FourFast.empty 8 128 8 7=true :=
  headKnown_sound _ _ _ _ (by decide +kernel)
theorem head11 : FourFast.tree FourFast.empty 8 128 12 11=true :=
  headKnown_sound _ _ _ _ (by decide +kernel)
theorem head13 : FourFast.tree FourFast.empty 8 128 14 13=true :=
  headKnown_sound _ _ _ _ (by decide +kernel)
theorem head17 : FourFast.tree FourFast.empty 8 128 18 17=true :=
  headKnown_sound _ _ _ _ (by decide +kernel)
theorem head19 : FourFast.tree FourFast.empty 8 128 20 19=true :=
  headKnown_sound _ _ _ _ (by decide +kernel)
theorem head23 : FourFast.tree FourFast.empty 8 128 24 23=true :=
  headKnown_sound _ _ _ _ (by decide +kernel)
theorem head125 : FourFast.tree FourFast.empty 8 64 6 125=true :=
  headKnown_sound _ _ _ _ (by decide +kernel)
theorem head343 : FourFast.tree FourFast.empty 8 64 8 343=true :=
  headKnown_sound _ _ _ _ (by decide +kernel)
theorem head1331 : FourFast.tree FourFast.empty 8 64 12 1331=true :=
  headKnown_sound _ _ _ _ (by decide +kernel)
theorem head2197 : FourFast.tree FourFast.empty 8 64 14 2197=true :=
  headKnown_sound _ _ _ _ (by decide +kernel)
theorem head4913 : FourFast.tree FourFast.empty 8 64 18 4913=true :=
  headKnown_sound _ _ _ _ (by decide +kernel)
theorem head78125 : FourFast.tree FourFast.empty 8 32 6 78125=true :=
  headKnown_sound _ _ _ _ (by decide +kernel)
theorem head823543 : FourFast.tree FourFast.empty 8 32 8 823543=true :=
  headKnown_sound _ _ _ _ (by decide +kernel)

end A340230.FourCertificate.C0
end


namespace A340230.FourPackaging

open OMA.S_oeis_a340230

private theorem common {m : ℕ} (small : m < 213536830501) (r : m % 8 = 5)
    (k : m.divisors.card = 4) (g : Good 7 m) :
    (m + 6).divisors.card = 256 ∧ FourTree.admitted (m + 6) = true ∧
      FourQuick.reject (m + 6) = false ∧ m + 6 ≤ FourTree.bound := by
  have h : ∀ i < 7, (m + i).divisors.card = 2^i * 4 := by
    intro i hi
    simpa only [k] using g i hi
  refine ⟨by simpa using h 6 (by decide), ?_, FourQuick.reject_false (by omega) r h, ?_⟩
  · simp [FourTree.admitted, FourTriple.wheel_accepts h, show (m+6)%8 = 3 by omega]
  · change m+6 ≤ 213536830506
    omega

theorem high_three_exponents {m : ℕ} (small : m < 213536830501) (r : m % 8 = 5)
    (k : m.divisors.card = 4) (g : Good 7 m) (high : 1 < (m+6).factorization 3) :
    (m+6).factorization 3 ∈ [3,7,15] := by
  let n := m+6
  let e := n.factorization 3
  let u := n / 3^e
  have hn : n ≠ 0 := by dsimp [n]; omega
  have hp : Nat.Prime 3 := by decide
  have hm : 3^e*u=n := Nat.ordProj_mul_ordCompl_eq_self n 3
  have hc := (common small r k g).1
  change n.divisors.card = 256 at hc
  have cp : Nat.Coprime 3 u := Nat.coprime_ordCompl hp hn
  have mult := (cp.pow_left e).card_divisors_mul
  rw [hm, hc, Nat.divisors_prime_pow hp] at mult
  simp at mult
  have hd : e+1 ∣ 256 := ⟨_,mult⟩
  have hu : 0<u := Nat.ordCompl_pos 3 hn
  have bound := (Nat.le_mul_of_pos_right (3^e) hu).trans hm.le
  have he : e < 24 := by
    by_contra! h
    have absurd := (Nat.pow_le_pow_right (by decide : 0<3) h).trans bound
    change 3^24 ≤ m+6 at absurd
    norm_num at absurd
    omega
  have check : ∀ a : Fin 24, 1<a.val → a.val+1 ∣ 256 → a.val ∈ [3,7,15] := by decide
  exact check ⟨e,he⟩ high hd

theorem prime_to_three {m : ℕ} (small : m < 213536830501) (r : m % 8 = 5)
    (k : m.divisors.card = 4) (g : Good 7 m) (hd : ¬3 ∣ m+6)
    (checked : FourFast.tree FourFast.empty 9 256 5 1 = true) : False := by
  obtain ⟨hCount, allowed, fail, upper⟩ := common small r k g
  have chain := divisorChain_of_pos (m+6) 5 (by omega) (by
    intro p hp hpn
    have lo := hp.two_le
    by_contra! tooSmall
    interval_cases p <;> norm_num at *
    all_goals omega)
  rw [hCount] at chain
  have no := FourFast.tree_sound 9 256 5 (m+6) 1 (by decide) chain
    (by simpa using upper) (by simpa using allowed) checked
  simp [fail] at no

private theorem peel {m e t : ℕ} (small : m < 213536830501) (r : m % 8 = 5)
    (k : m.divisors.card = 4) (g : Good 7 m) (he : (m+6).factorization 3 = e)
    (hprod : (e+1)*t = 256)
    (checked : FourFast.tree FourFast.empty 8 t 4 (3^e) = true) : False := by
  obtain ⟨hCount, allowed, fail, upper⟩ := common small r k g
  let n := m+6
  let u := n / 3^e
  have hn : n ≠ 0 := by dsimp [n]; omega
  have hp : Nat.Prime 3 := by decide
  have hm : 3^e*u=n := by simpa [u,n,he] using Nat.ordProj_mul_ordCompl_eq_self n 3
  have hnot : ¬3 ∣ u := by
    have h := Nat.not_dvd_ordCompl hp hn
    change ¬3 ∣ n / 3 ^ n.factorization 3 at h
    simpa only [u,n,he] using h
  have hcop : Nat.Coprime 3 u := hp.coprime_iff_not_dvd.mpr hnot
  have mult := (hcop.pow_left e).card_divisors_mul
  rw [hm, Nat.divisors_prime_pow hp] at mult
  have cnt : u.divisors.card=t := by
    have h := hCount
    change n.divisors.card=256 at h
    simp at mult
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0<e+1) (mult.symm.trans (h.trans hprod.symm))
  have chain := divisorChain_of_pos u 4 (by intro hu; simp [hu] at hm) (by
    intro p hp' hd
    have lo := hp'.two_le
    by_contra! low
    have hu : p ∣ n := hm ▸ dvd_mul_of_dvd_right hd _
    change p ∣ m+6 at hu
    interval_cases p <;> omega)
  rw [cnt] at chain
  have no := FourFast.tree_sound 8 t 4 u (3^e) (by positivity) chain
    (by simpa only [hm,n] using upper) (by simpa only [hm,n] using allowed) checked
  rw [hm] at no
  change FourQuick.reject (m+6) = true at no
  simp [fail] at no

theorem three_once {m : ℕ} (small : m < 213536830501) (r : m % 8 = 5)
    (k : m.divisors.card = 4) (g : Good 7 m) (he : (m+6).factorization 3 = 1)
    (ch : FourFast.tree FourFast.empty 8 128 4 3 = true) : False :=
  peel (t := 128) small r k g he (by decide) (by simpa using ch)

theorem three_high {m : ℕ} (small : m < 213536830501) (r : m % 8 = 5)
    (k : m.divisors.card = 4) (g : Good 7 m)
    (he : (m+6).factorization 3 ∈ [3,7,15])
    (c3 : FourFast.tree FourFast.empty 8 64 4 27 = true)
    (c7 : FourFast.tree FourFast.empty 8 32 4 2187 = true)
    (c15 : FourFast.tree FourFast.empty 8 16 4 14348907 = true) : False := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with h | h | h
  · exact peel (t := 64) small r k g h (by decide) c3
  · exact peel (t := 32) small r k g h (by decide) c7
  · exact peel (t := 16) small r k g h (by decide) c15

end A340230.FourPackaging

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem OMA.solution : OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro m he hm r k g
  by_contra! small
  apply A340230.FourPackaging.prime_to_three small r k g he
  exact A340230.FourFast.expand _ A340230.FourCertificate.C0.headKnown_sound
    9 256 5 1 (by decide +kernel)
