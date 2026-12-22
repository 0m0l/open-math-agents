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

def gap (n : ℕ) : ℕ :=
  if n<1024 then (0x4200100108310500108300108310518720928b00108310500108310518700108310500108310500108300108310518720928b30d00108310500108310500108300108310518700108310518720900108310518700108300108310518720928b30d38f41149300108300100108300108310518720928b30d00108300100108300108310518720928b30d00108310518720900100108300100108310518720900100108310518720928b00108310518720900108310518720928b30d00108300108310518700108300108310500108310518700108300108310500108310500108310518700108310518720900108310518700108310518720900108310518700108310500108300108310518720928b00100108310500108310500108300100108310518720900108310518720928b00100108300108310500108310500100108310500108310500108310518720900108310500100108310500108310500108310518720900108310500108310518720928b30d38f41100100108310518720928b00108310500108300108310518700108300108310518700108310518720928b00108300100108300108310518700108310500108300108310500100108310518720900100108310518720900108310518700108300108310518700108310500108300108310500108310500108310518700108310500108300100108310518720900108310500108310518720928b30d00108300100108300108310518720928b30d00108310518720900100108300108310500100108310500108310500108310500108310518720900100108310500108300100108300108310518720928b00108310518720928b00100108300100108310518720900100108310500108310500108300108310500108310500100108310518720900100108310500108300108310518720928b30d001083001001083001001083001083105187001083105001083001083105001001083001083105001001083105001083105001083001001083001083105001001083105001083001001083001001083001001000042 >>> (6*n))%64 else 0

private def linked (n : ℕ) : Bool :=
  gap n == 0 || (!PrimeFilter.possiblePrime n && gap n == gap (n+1)+1)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem table : RowSpan linked 0 1024 :=
  rowBlock_sound _ 1024 0 (by decide +kernel)

private theorem gap_step {n : ℕ} (h : 0<gap n) : PrimeFilter.possiblePrime n=false ∧ gap n=gap (n+1)+1 := by
  have low : n<1024 := by by_contra! hx; simp [gap,not_lt.mpr hx] at h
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

namespace A340230.FourCompactGate

/-- A small table of exponents is enough to recover all 129 divisor bounds. -/
def floorAt (g : ℕ) : ℕ :=
  if (0x3cf8840cf8e63c33c69c70cf1c75d540 : ℕ).testBit g then 519885601 else
  if (0x820228a20208828828228a20a28a2abc : ℕ).testBit g then 78502725751 else
  if (0x140055351051141441141051041000000 : ℕ).testBit g then 3442951 else
  if (0x1 : ℕ).testBit g then 1 else
  if (0x2 : ℕ).testBit g then 11853911588401 else
  22801

def possible (n : ℕ) : Bool :=
  let g := n.gcd FourGate.mask
  if g=1 then decide (11853911588401≤n)
  else if 128<g then true else
    let r := n/g
    if floorAt g≤r then true else r.gcd g != 1
private theorem floors : ∀ g : Fin 129, floorAt g.val = FourGate.threshold g.val := by decide +kernel

theorem possible_eq (n : ℕ) : possible n=FourGate.possible n := by
  let g := n.gcd FourGate.mask
  have gcd_eq : n.gcd (FourGate.mask%n)=g :=
    (Nat.gcd_comm _ _).trans (Nat.gcd_rec n FourGate.mask).symm
  rw [possible,FourGate.possible,gcd_eq]
  change (if g=1 then decide (11853911588401≤n) else
    if 128<g then true else if floorAt g≤n/g then true else (n/g).gcd g != 1) =
    (if 128<g then true else if FourGate.threshold g≤n/g then true else (n/g).gcd g != 1)
  by_cases one : g=1
  · simp only [if_pos one]
    have entry : FourGate.threshold 1=11853911588401 := by decide +kernel
    simp [one,entry]
  · simp only [if_neg one]
    by_cases large : 128<g
    · simp [large]
    · rw [floors ⟨g,by omega⟩]

end A340230.FourCompactGate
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

def failsFive (q : ℕ) : Bool :=
  q%5 == 0 && !PrimeFilter.possiblePrime ((q-5)/10)

theorem passesFive {m : ℕ} (h : ∀ i < 7, (m+i).divisors.card = 2^i*4) :
    failsFive (m+6)=false := by
  obtain ⟨r,_,h1⟩ := FourStart.first_two h
  unfold failsFive
  by_cases five : (m+6)%5=0
  · have hh := FourStart.four_at_prime (by decide : Nat.Prime 5) (by omega) (by omega) h1
    have hp := hh.resolve_left (by norm_num; omega)
    rw [show (m+6-5)/10 = ((m+1)/2)/5 by omega, PrimeFilter.possiblePrime_prime _ hp]
    simp
  · simp [five]

def twinComposite (q : ℕ) : Bool :=
  if q%3=0 ∧ q%9≠0 then
    !PrimeFilter.possiblePrime ((q-6)/3) || !PrimeFilter.possiblePrime ((q-3)/216)
  else false

theorem twinFalse {m : ℕ} (h : ∀ i < 7, (m+i).divisors.card = 2^i*4) :
    twinComposite (m+6) = false := by
  unfold twinComposite
  split
  · rename_i hm
    obtain ⟨_,a,b,_⟩ := FourTriple.center h (by omega) (by omega)
    have e : m+6-3 = m+3 := by omega
    rw [Nat.add_sub_cancel, e, PrimeFilter.possiblePrime_prime _ a,
        PrimeFilter.possiblePrime_prime _ b]
    rfl
  · rfl

def reject (q : ℕ) : Bool :=
  twinComposite q || failsFive q || !FourCompactGate.possible ((q-1)/2) || !FourCompactGate.possible (q-2) ||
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
  simp only [reject,FourCompactGate.possible_eq,twinFalse h,passesFive h,q1,q2,q3,q4,q5,q6,FourGate.possible_sound u0 hu,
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

namespace A340230.FastOnce

open FourTree (bound admitted reject)

def inv144 (x : ℕ) : ℕ := (0x8f0000007300290000000d000b0000007f00350000001900170000008b004100000025002300000007004d00000031002f0000001300590000003d003b0000001f00650000004900470000002b007100000055005300000037007d00000061005f0000004300890000006d006b0000004f00050000007900770000005b001100000085008300000067001d0000000100 >>> (8*(x%144)))%256

theorem inverse (a : ℕ) (odd : a%2=1) (nt : a%3≠0) :
    a*inv144 a%144=1 := by
  have check : ∀ x : Fin 144, x.val%2=1 → x.val%3≠0 → x.val*inv144 x.val%144=1 := by decide +kernel
  have h := check ⟨a%144,Nat.mod_lt _ (by decide)⟩
    (by simpa only [Nat.mod_mod_of_dvd a (by decide : 2∣144)] using odd)
    (by simpa only [Nat.mod_mod_of_dvd a (by decide : 3∣144)] using nt)
  change a%144 * inv144 (a%144) % 144=1 at h
  simpa only [inv144,Nat.mod_mod,Nat.mod_mul_mod] using h

def lane (b : ℕ) := 73 * inv144 (b/3) % 144

theorem mem {b p : ℕ} (hp : p.Prime) (hp3 : 3<p) (ht : b%9=3 ∨ b%9=6)
    (h : admitted (b*p)=true) : p%144=lane b ∧ b*p%1296≠651 := by
  simp only [admitted,Bool.and_eq_true,beq_iff_eq] at h
  have bo : b%2=1 := by
    by_contra hbo
    have hz : b%2=0 := by omega
    have he : (b*p)%2=0 := by rw [Nat.mul_mod,hz]; simp
    omega
  have bt : b%3=0 := by omega
  let a := b/3
  have fa : 3*a=b := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero bt)
  have ao : a%2=1 := by dsimp [a]; omega
  have nt : a%3≠0 := by dsimp [a]; omega
  have ap : ¬3∣a*p := Nat.prime_three.not_dvd_mul
    (fun hd => nt (Nat.mod_eq_zero_of_dvd hd))
    (fun hd => by have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd; omega)
  have bp : b*p=3*(a*p) := by rw [←Nat.mul_assoc,fa]
  have qt : b*p%3=0 := by omega
  have qn : b*p%9≠0 := by
    rw [bp,show (9:ℕ)=3*3 by decide,Nat.mul_mod_mul_left]
    intro z
    exact ap (Nat.dvd_of_mod_eq_zero (by omega))
  have w := h.2
  simp only [FourTriple.wheel,qt,ne_eq,not_true_eq_false,if_false,if_neg qn,
    Bool.or_eq_true,beq_iff_eq] at w
  have hit : a*p%144=73 := by omega
  refine ⟨?_, by omega⟩
  let i := inv144 a
  have unit : a*i%144=1 := inverse a ao nt
  change p%144=73*i%144
  calc
    p%144 = (i*a)*p%144 := by
      rw [Nat.mul_mod (i*a) p, Nat.mul_comm i a, unit, Nat.one_mul, Nat.mod_mod]
    _ = i*(a*p)%144 := by rw [Nat.mul_assoc]
    _ = i*((a*p)%144)%144 := (Nat.mul_mod_mod _ _ _).symm
    _ = 73*i%144 := by rw [hit,Nat.mul_comm]

def visit (b p : ℕ) : Bool :=
  (b*p%1296==651) || !PrimeFilter.possiblePrime p || reject (b*p)

def first (lo r : ℕ) := lo+((r+144-lo%144)%144)

def scan (b cap : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, p => if p>cap then true else visit b p && scan b cap k (p+144)

theorem scan_mem (b cap k p x : ℕ) (h : scan b cap k x=true)
    (hu : p≤cap) (hl : x≤p) (hi : p<x+144*k) (hr : x%144=p%144) :
    visit b p=true := by
  induction k generalizing x with
  | zero => omega
  | succ k ih =>
    simp only [scan,if_neg (by omega : ¬x>cap),Bool.and_eq_true] at h
    by_cases eq : x=p
    · simpa only [eq] using h.1
    · exact ih _ h.2 (by omega) (by omega) (by omega)

def last (b cap e lo : ℕ) : Bool :=
  if e=1 ∧ lo>3 ∧ (b%9=3 ∨ b%9=6) then
    scan b cap (bound+1) (first lo (lane b))
  else
    PrimeScan.walk (fun p => !admitted (b*p^e) || reject (b*p^e)) cap e (bound+1) lo

theorem last_mem (b cap e lo p : ℕ) (hp : p.Prime) (hl : lo≤p)
    (hc : p^e≤cap) (pb : p≤bound)
    (valid : admitted (b*p^e)=true) (h : last b cap e lo=true) : reject (b*p^e)=true := by
  unfold last at h
  split at h
  · rename_i hot
    rcases hot with ⟨rfl,hlo,ht⟩
    simp only [pow_one] at hc valid ⊢
    obtain ⟨hr,hw⟩ := mem hp (by omega) ht valid
    have hs : first lo (lane b) ≤ p ∧ first lo (lane b)%144=p%144 := by
      unfold first
      omega
    have r := scan_mem b cap (bound+1) p _ h hc hs.1 (by omega) hs.2
    simpa [visit,hw,PrimeFilter.possiblePrime_prime p hp] using r
  · have r := PrimeScan.walk_mem _ cap e (bound+1) lo p hp hl hc (by omega) h
    simpa [valid] using r

end A340230.FastOnce

namespace A340230.FourFast
open ExactEnumeration
open FourTree (bound admitted reject)
open FastOnce (last last_mem)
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

def descend (f : ℕ → ℕ → ℕ → Bool) (t lo b : ℕ) : Bool :=
  if t=2 then last b (bound/b) 1 lo
  else if t=1 then reject b else (fastChoices t).all (branch f t lo b)

theorem descend_eq (f : ℕ → ℕ → ℕ → Bool) (t lo b : ℕ) :
    descend f t lo b =
      (if t=1 then reject b else (fastChoices t).all fun d => branch f t lo b d) := by
  by_cases ht : t=2
  · subst t
    simp [descend,show fastChoices 2=[2] by decide,branch]
  · simp only [descend,if_neg ht]

def tree (known : ℕ → ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, t, lo, b => known 0 t lo b || (decide (t=1) && reject b)
  | depth+1, t, lo, b => known (depth+1) t lo b ||
    descend (tree known depth) t lo b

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
    | one => simpa [tree,descend_eq,empty] using h
    | @step lo p e t u hp hlp he tail =>
      have ht := count_pos tail
      have hne : (e+1)*t ≠ 1 := by
        have := Nat.mul_le_mul_left (e+1) ht
        omega
      simp only [tree,descend_eq,empty,Bool.false_or,if_neg hne,List.all_eq_true] at h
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
    simp only [tree,descend_eq,Bool.or_eq_true] at h
    rcases h with hk' | h
    · exact hk _ _ _ _ hk'
    simp only [tree,descend_eq,empty,Bool.false_or]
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
  simp [FourTree.reject_false hm h8 h] at r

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


namespace A340230.FourFront
open PrimePower
def compactCert (atRow : ℕ → ℕ) (lo len : ℕ)
    (ok : rowBlock (fun i => packedCheck (atRow i)) len lo=true) :
    RowCertificate (fun i => packedCheck (atRow i)) lo (lo+len) :=
  ⟨rowBlock_sound _ _ _ ok⟩
end A340230.FourFront
namespace A340230.FourCertificate

open PrimePower

def atRow (i : ℕ) : ℕ :=
  #[0xce0040150085, 0x400000000000020022, 0xb780040450043, 0x400000000000020022, 0x400000000000020022, 0x400000000000020022, 0x400000000000020022, 0x33c00c00a0044, 0x400000000000020022, 0x4350600c00c0023, 0x574f200c00f0023, 0x400000000000020022, 0xa960140360043, 0x400000000000020022, 0x400000000000020022, 0x400000000000020022, 0x400000000000020022, 0xb601c0240085, 0x400000000000020022, 0x400000000000020022, 0x400000000000020022, 0x153801c0520044, 0x400000000000020022, 0x1620240070085, 0x400000000000020022, 0x400000000000020022, 0x400000000000020022, 0x400000000000020022, 0x400000000000020022, 0x400000000000020022, 0x11e02c0240085, 0x8da02c0150044, 0x400000000000020022, 0x400000000000020022, 0x400000000000020022, 0x53c3003400c0024, 0x400000000000020022, 0x400000000000020022, 0x400000000000020022, 0x400000000000020022, 0x400000000000020022, 0x400000000000020022, 0x400000000000020022, 0xa5e04c05b0043, 0x400000000000020022, 0x254e404c1330022, 0x400000000000020022, 0x400000000000020022, 0x400000000000020022, 0x400000000000020022, 0x400000000000020022, 0x400000000000020022, 0xb2005c0330044, 0x400000000000020022, 0x5b40640150043, 0x400000000000020022, 0x400000000000020022, 0x400000000000020022, 0xa61207400f0044, 0x400000000000020022, 0x400000000000020022, 0xca407c04c0043, 0x22a0c07c11d0022, 0x400000000000020022, 0x11880840570043, 0x400000000000020022, 0x400000000000020022, 0x400000000000020022, 0x400000000000020022, 0x400000000000020022, 0x400000000000020022, 0x214a00941120022, 0x400000000000020022, 0x9c0070407, 0x3609c0100084, 0x400000000000020022, 0x400000000000020022, 0x9fe0ac0330043, 0x400000000000020022, 0x400000000000020022, 0x400000000000020022, 0x400000000000020022, 0x340bc00a0084, 0x400000000000020022, 0x400000000000020022, 0xeecc0bc00c0045, 0x400000000000020022, 0x400000000000020022, 0x400000000000020022, 0x400000000000020022, 0x1e9c80c40fc0022, 0xcc0090407, 0x60cc01e0105, 0xd80cc0160085, 0x400000000000020022, 0x400000000000020022, 0x400000000000020022, 0x400000000000020022, 0x400000000000020022, 0x400000000000020022][i]?.getD 0
private def offsetWordPart0 : Array ℕ := #[0x240021001c00160010000b00070000, 0x3d0038003700360032002e002a0027, 0x52004f004d004d004900450042003f, 0x7700750071006b00630060005b0057, 0x9900930091008e008b00880084007f, 0xb500b400ae00a800a5009d009b009a, 0xd700d000cc00c900c800c400be00bb, 0xf000ec00e800e400df00da00da00d7, 0x1060105010000fe00fc00f800f500f2, 0x12e01280123011c01160111010d0109, 0x1450142013c01390138013501340130, 0x1650161015d015901570152014e0149, 0x18501820180017c0178017201710169, 0x1a401a1019c019801930191018f0188, 0x1c601c201bb01b601b001ae01ac01a8, 0x1e101dd01d801d601d401d101ce01c8, 0x1fb01f301ef01ed01ec01e901e601e4, 0x2140212020f020902050204020101fe, 0x231022d022702250222021c021b0217, 0x24e024902440240023f023d02390234, 0x274026f026d0267025f025e02560251, 0x2990295028d02870282027e027b0278, 0x2b802b602af02ad02a902a502a0029d, 0x2da02d502d302d002ce02c902c502c0, 0x2fd02f902f402f002eb02e702e302df, 0x3150313030f030e030d030803070301, 0x3350330032d032a03250321031d031a, 0x34e034b03470343033f033c033a0336, 0x3650364035f035c035a035903570351, 0x382037c037a037603750372036e0368, 0x39c0399039503940390038c03850384, 0x3c903c203be03ba03b403ae03a603a2]
private def offsetWordPart1 : Array ℕ := #[0x3ef03e903e303df03da03d703d303ce, 0x40c040904070402040003fc03f903f4, 0x42d042b04270422041c041a04130410, 0x4560452044d04480443043c04380433, 0x47a04750471046e046a0466045f045b, 0x4920490048d048c048804860483047e, 0x4b404af04a804a4049e049c04990493, 0x4d004cd04c904c304c104bf04bb04b7, 0x4f204ee04ea04e704e304de04da04d6, 0x510050e05090504050004fa04f904f6, 0x5330531052e052a0524051f051b0512, 0x553054f054905440542053e053c0537, 0x56f056b05670560055d055905550553, 0x5960593058e0587057d057705730570, 0x5ab05a905a605a305a1059c059a0597, 0x5d005cb05c605c205bd05b905b605b1, 0x5eb05e805e305e205df05dc05d605d4, 0x60a0606060105fc05fa05f705f405f0, 0x6250621061d061906140611060e060b, 0x6480641063e063c06370630062c0628, 0x6640660065d0657065406520650064b, 0x67c067806760670066b066b06680665, 0x6940691068f068d068a068706850681, 0x6a906a706a606a406a2069e069b0698, 0x6c606c306c006bd06b806b606b006ae, 0x6e706e206dd06d906d706d306d006cd, 0x70b07090705070006fe06f806f306ed, 0x72f072a07260722071c07180713070e, 0x756074e074a07450740073d07390735, 0x77b077907750770076a0763075c0759, 0x791078e078d078b078907870784077e, 0x7ae07aa07a407a0079a079807960793]
private def offsetWordPart2 : Array ℕ := #[0x7c407c107bd07ba07b707b407b307b1, 0x7e507e207dd07d907d407cf07cd07cb, 0x7fd07fc07fa07f407f107ee07ea07e6, 0x819081908150811080e080a08050802, 0x835083308310831082c0825081f081b, 0x85608520850084d084a08470841083c, 0x873086f086b086708640862085e0859, 0x88c0889088508830881087e08790876, 0x8a808a508a508a1089b089808940890, 0x8be08bc08b808b508b308b208ae08aa, 0x8dc08d608d208ce08cc08c908c408c1, 0x8fd08f808f508f308ed08e708e308e0, 0x9170912090d090a0906090409020901, 0x9350932092e092b09270923091d0919, 0x94d094b0947094409420941093e093b, 0x96a096709630962095b095809530952, 0x987098509830980097c09780973096e, 0x9a3099f099d099b09960992098c0987, 0x9b609b509b209b009ad09aa09a909a6, 0x9cc09c909c809c809c609c209bd09ba, 0x9ed09e909e709e109de09d709d609d0, 0xa040a020a0109fd09f909f709f509f0, 0xa220a220a1e0a1a0a150a100a0c0a09, 0xa3a0a360a310a2c0a2b0a290a280a25, 0xa540a520a4f0a4c0a480a430a420a3f, 0xa720a700a6b0a6a0a680a650a5e0a5b, 0xa930a900a8d0a870a820a7d0a790a78, 0xaaf0aab0aab0aa80aa50a9f0a9c0a97, 0xac00abf0abc0aba0ab90ab80ab50ab0, 0xada0ad80ad40ad20ad20ad10ac90ac5, 0xaf80af40af40aef0ae90ae70ae30adf, 0xb190b140b100b0a0b060b000afd0afd]
private def offsetWordPart3 : Array ℕ := #[0xb330b300b2e0b280b270b230b210b1d, 0xb500b4c0b4a0b470b410b3e0b3a0b38, 0xb6c0b670b610b5e0b5b0b570b550b52, 0xb8a0b880b860b810b7e0b7a0b760b71, 0xba80ba70ba50b9f0b9d0b9a0b940b8f, 0xbc70bc60bc40bbf0bb90bb30baf0bac, 0xbe50be20bdd0bd70bd40bd10bcc0bcb, 0xc0b0c050c020bfd0bf60bf40bee0bec, 0xc1c0c170c150c140c130c120c100c0b, 0xc380c330c2e0c2d0c290c240c200c1f, 0xc560c510c4b0c480c450c400c3d0c3b, 0xc740c710c690c670c630c610c5d0c59, 0xc930c8d0c8a0c870c820c7f0c7b0c78, 0xcb50cb00caf0cab0ca70ca40c9e0c98, 0xcd50cd10ccc0cc70cc70cc10cbc0cba, 0xcf40cf00cee0ce60ce10cdd0cdb0cd7, 0xd0d0d0a0d040d010cfd0cfa0cf60cf6, 0xd300d290d260d220d1e0d1a0d150d12, 0xd580d510d4d0d4b0d450d3e0d390d35, 0xd6f0d6c0d680d650d610d600d5d0d5b, 0xd870d840d810d7e0d770d750d720d71, 0xdaa0da60da30d9f0d9c0d980d920d8e, 0xdcd0dc80dc40dc10dc00dba0db30dad, 0xdeb0de60de20dde0ddb0dd50dd00dd0, 0xe040e020dff0dfc0df70df40df20ded, 0xe240e1f0e1b0e150e100e0d0e0b0e06, 0xe450e3f0e3d0e380e340e2e0e2b0e2a, 0xe5c0e5b0e560e540e510e510e4c0e4b, 0xe7a0e770e720e6e0e6c0e670e640e63, 0xe950e8f0e8b0e880e860e800e7f0e7c, 0xeb40eaf0eac0ea80ea30ea20e9e0e99, 0xece0ecc0ec80ec50ec10ebe0eba0eb6]
private def offsetWordPart4 : Array ℕ := #[0xed1]
def offsetWord (i : ℕ) : ℕ :=
  let j := i/32
  (if j<2 then (if j<1 then offsetWordPart0 else offsetWordPart1) else (if j<3 then offsetWordPart2 else (if j<4 then offsetWordPart3 else offsetWordPart4)))[i%32]?.getD 0
private def offset (k : ℕ) := (offsetWord (k/8) >>> (16*(k%8)))%65536
private def seek (b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 3793
  | fuel+1, i => if atRow i/1073741824=b then i else seek b fuel (i+1)
def index (b : ℕ) : ℕ :=
  let k := b/2%1024
  seek b (offset (k+1)-offset k) (offset k)
def rowOK (i : ℕ) := FourFront.packedCheck (atRow i)
def known := FourFront.hit atRow index 3793

end A340230.FourCertificate
end

section

namespace A340230.FourCertificate

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b000 : RowCertificate rowOK 0 16 :=
  ⟨rowBlock_sound rowOK 16 0 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b001 : RowCertificate rowOK 16 17 :=
  ⟨rowBlock_sound rowOK 1 16 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b002 : RowCertificate rowOK 17 29 :=
  ⟨rowBlock_sound rowOK 12 17 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b003 : RowCertificate rowOK 29 50 :=
  ⟨rowBlock_sound rowOK 21 29 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b004 : RowCertificate rowOK 50 51 :=
  ⟨rowBlock_sound rowOK 1 50 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b005 : RowCertificate rowOK 51 67 :=
  ⟨rowBlock_sound rowOK 16 51 (by decide +kernel)⟩
theorem group000 : RowSpan rowOK 0 67 := (RowSpan.join (RowSpan.join b000.checked (RowSpan.join b001.checked b002.checked)) (RowSpan.join b003.checked (RowSpan.join b004.checked b005.checked)))

end A340230.FourCertificate
end

section

namespace A340230.FourCertificate

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b006 : RowCertificate rowOK 67 74 :=
  ⟨rowBlock_sound rowOK 7 67 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b007 : RowCertificate rowOK 74 79 :=
  ⟨rowBlock_sound rowOK 5 74 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b008 : RowCertificate rowOK 79 82 :=
  ⟨rowBlock_sound rowOK 3 79 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b009 : RowCertificate rowOK 82 83 :=
  ⟨rowBlock_sound rowOK 1 82 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b010 : RowCertificate rowOK 83 99 :=
  ⟨rowBlock_sound rowOK 16 83 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b011 : RowCertificate rowOK 99 100 :=
  ⟨rowBlock_sound rowOK 1 99 (by decide +kernel)⟩
theorem group001 : RowSpan rowOK 67 100 := (RowSpan.join (RowSpan.join b006.checked (RowSpan.join b007.checked b008.checked)) (RowSpan.join b009.checked (RowSpan.join b010.checked b011.checked)))

end A340230.FourCertificate
end

section

namespace A340230.FourCertificate

open PrimePower

def prefixKnown := FourFront.hit atRow index 100
theorem prefix_sound : ∀ d t l b, prefixKnown d t l b=true → FourFast.tree FourFast.empty d t l b=true :=
  FourFront.hit_sound atRow index 100 (RowSpan.join group000 group001)

end A340230.FourCertificate
end

section

namespace A340230.FourCertificate.C1

open PrimePower

private def rowsAtPart0 : Array ℕ := #[0x308040160084, 0xbf00401e0084, 0xd580401b0085, 0xa29c8040540022, 0x3f00c00c0084, 0x7a880c00c0085, 0x4d8140130084, 0x7b70140340043, 0xe7b8140570043, 0xa42c481400c0024, 0x6c81c0130084, 0x53901c01e0043, 0x5d681c01b0044, 0x3d82400a0084, 0x63782402a0043, 0xd3082404b0043, 0x1d2698240f00022, 0x83502c01e0043, 0x350340180084, 0x2768340160043, 0xad783401b0044, 0xf03c0150106, 0xca83c0280085, 0x51903c02d0043, 0x11aa83c0400043, 0x1bcfd83c0e50022, 0x1da5103c0070024, 0x37ce183c00a0024, 0x3388440160043, 0x5c8cf04400a0024, 0x39984c0160043, 0x15a584c0090044]
private def rowsAtPart1 : Array ℕ := #[0x625884c0330022, 0x6f05401b0084, 0x1b905400c0043, 0x359b85400c0044, 0x585c00f0105, 0x7d85c0150084, 0x45b85c0160043, 0x69d05c0280043, 0xdf2d05c0130044, 0xfa3f05c0810022, 0x2ecca85c1810022, 0xad06401e0084, 0x24686400c0043, 0x4bc8640160044, 0x4cec8640280022, 0x4e906c0150043, 0x5b5d86c0090045, 0xbcaf186c0100023, 0x2368740090044, 0x92f8740240043, 0xf298740370043, 0xc87c0180105, 0xb787c0220084, 0x48840090105, 0x828840220084, 0x4d10840130044, 0xcd08840360043, 0x21e88c0130043, 0x4c109402a0043, 0x121589404c0043, 0x4c89c00a0085, 0x33309c00c0043]
private def rowsAtPart2 : Array ℕ := #[0x106989c04b0044, 0x638e89c00c0044, 0xf1ff89c0070024, 0xc535689c00f0023, 0x88a401b0105, 0x4b10a401b0043, 0xf268a402d0044, 0xb9fb0a40600022, 0x8ac0130206, 0x68ac00f0105, 0xca08b40310044, 0x151e18b40ae0022, 0x70bc0130105, 0x550bc00f0084, 0xb290bc04b0043, 0x159e8bc0400044, 0xf6ba28bc0150023, 0x8c40090206, 0x428c401e0084, 0x950c40130085, 0x8ab0c40220043, 0x9488c40160044, 0xc908c40400043, 0xd8cc0130106, 0x14f10cc0310044, 0x82308cc00c0044, 0x328d400f0084, 0x11d58d40450044, 0x281ae8d414a0022, 0xb0dc0060106, 0x82a0dc0370043, 0xe400a0407]
private def rowsAtPart3 : Array ℕ := #[0x2d0e40070106, 0x1c68e40100043, 0xa278e40250043, 0xf4f8e40460044, 0x14700e404f0044, 0x91818e400c0044, 0x6aa8ec02d0043, 0x10fa8ec02a0044, 0x48f9d0ec00a0024, 0x2888f400c0044, 0x11b58f405a0043, 0x738fc00c0085, 0x8a0fc00f0085, 0x1ae8fc00a0043, 0x9ae0fc0070044, 0x1119d8fc08d0022, 0xd1040070106, 0x9a61040370043, 0x644b1040340022, 0x510c00a0105, 0x32490c0070086, 0x3ab90c0090044, 0xa7010c0340043, 0xe2110c02a0044, 0x11400c0407, 0x5b9140180084, 0x4411140160043, 0xf541140240044, 0x19951140090044, 0x22c11c00f0043, 0x496491c00a0044, 0x2416a91c1290022]
private def rowsAtPart4 : Array ℕ := #[0x4b9240220084, 0x792c0180105, 0x5a12c0160084, 0x42912c0180043, 0xe9e92c0390043, 0xbf7492c00c0045, 0x7d21340240044, 0x9761340280043, 0xc209340450043, 0x397313401e0022, 0x22bfe93411e0022, 0xab93c01b0084, 0x16e93c0070044, 0x5f193c0240043, 0xc1893c0330043, 0x52d913c00c0044, 0x6b7513c00f0044, 0x4111440240043, 0x15169440520043, 0x2c3e514416c0022, 0xb83591440100023, 0xd614c0250084, 0x3a794c0090085, 0x40914c0100044, 0x8f514c0360043, 0x240714c0130022, 0x111540090106, 0x501540240084, 0x939540100085, 0x5259540130043, 0x9561540520043, 0x14001540540043]
private def rowsAtPart5 : Array ℕ := #[0xe2b81540100044, 0x4815c0130084, 0x102915c0280044, 0xbbed95c0610022, 0x7a216401e0043, 0x7b96c01e0084, 0x93e16c0240044, 0xefc16c05a0043, 0x153d416c0af0022, 0x2990d1741560022, 0x1317c00a0106, 0x2817c00c0084, 0x4df97c00c0085, 0x6b817c01f0044, 0xe1a17c0370043, 0x98400f0206, 0xa718401f0084, 0x8631840150044, 0x2a498c00a0043, 0x91e18c0340043, 0x111d98c0570043, 0x911598c04b0022, 0x283a118c14b0022, 0x11699400a0043, 0x5fa99c01e0043, 0x110d99c0420044, 0x23b719c00a0044, 0xcada99c0100044, 0x1176399c00f0044, 0xa9a40180105, 0x691a40150085, 0x7e1a40160084]
private def rowsAtPart6 : Array ℕ := #[0x41a1a400a0044, 0x171d9a40390044, 0x7ba99a40400022, 0x3a91ac0130043, 0x8fe1ac04f0043, 0xfc29ac0250044, 0x13a81ac04c0044, 0x1c0e29ac0e70022, 0x69b40150105, 0x591b40280084, 0x3a11b40150043, 0xde21b40450043, 0x12651b40540044, 0x1b6b1b40400044, 0x113901b408e0022, 0x188de1b400a0023, 0x8b7649b40100023, 0xb989bc0420043, 0xc019bc0370044, 0x10849bc0520043, 0x258c91bc1350022, 0x7d9c40040086, 0x1ab769c40dc0022, 0x9cc00a0206, 0x171cc00c0106, 0x1ef9cc0070085, 0x2f0af9cc1830022, 0xd249d404f0043, 0x50d19d402a0022, 0xa19dc01e0084, 0x3791dc00f0043, 0x8ce1dc02d0043]
private def rowsAtPart7 : Array ℕ := #[0xc161dc0240044, 0x39e400a0105, 0x5d9e402a0084, 0x130e9e40450043, 0x2f1f9e40040086, 0xe8b81e40780022, 0x2db439e41780022, 0xa9ec00f0106, 0x7249ec00a0085, 0x8be1ec0250043, 0x3b659ec01f0022, 0xcd1f40220084, 0x3611f401e0043, 0x7919f40130044, 0xa259f40180044, 0x128e1f40370044, 0xdefd79f40100023, 0x114b1fc04f0044, 0x15ce1fc0330044, 0x1346a9fc00f0044, 0x8a620404c0043, 0x10a5a040460043, 0x48420c0150044, 0xb48a0c0630043, 0x16b32a0c0bb0022, 0xb4a1401e0084, 0x8962140310043, 0x164c2140370044, 0xf438a1400f0045, 0x621c00c0105, 0xd1121c0330043, 0x86a240330084]
private def rowsAtPart8 : Array ℕ := #[0xbb2240250085, 0x1085a240540043, 0xa2c0100206, 0x150a2c0220085, 0x9b1fa2c0100044, 0xa87422c0570022, 0x76a3402d0084, 0x427a340150043, 0x138923404c0043, 0x2b1ea340070045, 0x4d4f2340090045, 0x6ea3c02a0084, 0x6ca23c0220043, 0xd8ea3c05b0043, 0xe8623c0240044, 0x1d24400f0106, 0x9b24402d0084, 0x3112440100043, 0x930824404c0022, 0x5ea4c0240084, 0x30924c01b0043, 0x9cda4c02d0044, 0x83a540160084, 0x317a540090085, 0x36a2540100044, 0x614a540180043, 0xe0ca540330043, 0x12aeea5409a0022, 0x4ea5c01e0084, 0xb025c0130085, 0xec25c0180085, 0x1188a5c0340044]
private def rowsAtPart9 : Array ℕ := #[0x27027a5c1410022, 0x69c7725c00c0023, 0x46a6401b0084, 0xaf0a640600043, 0x1c2d52640e80022, 0x1f26c0100106, 0x3ea6c0180084, 0x5ca6c00c0085, 0xc8ca6c0310043, 0x3080e26c18f0022, 0x62fdba6c00c0024, 0x36a740150084, 0x982740180084, 0x83627402a0043, 0x68302740360022, 0x83422740100044, 0x8b6127400c0044, 0x25abba741360022, 0x790a7c0330043, 0x26a8400f0084, 0x36ea840150043, 0x51a28400a0085, 0x10016a840840022, 0xac8a8c0370043, 0xb8ba8c02a0043, 0xf1728c0450044, 0xa52940150085, 0x8b3a940280044, 0x163ca940340044, 0x197fd2940d20022, 0x8ca9c00a0106, 0x491a9c01f0043]
private def rowsAtPart10 : Array ℕ := #[0x150129c04c0043, 0xeaaaa9c0790022, 0x2b12a40180043, 0x5902a40160043, 0x8062a40220043, 0x975aa40390043, 0x1005aa405b0043, 0x3122ac0150043, 0xa0b2ac01e0044, 0xaa8aac02d0043, 0xdb4aac0220044, 0x182912ac0c70022, 0x7f62b40460043, 0xc792b404b0043, 0xedabc01e0085, 0x27ec2bc0150022, 0x4ac400f0105, 0x2912c400f0043, 0x10832c40310044, 0x56bcac400a0044, 0x1c6f2cc0460044, 0xbfd2acc0630022, 0x2b25e2cc1630022, 0x742d40340084, 0x4f72d400c0044, 0x5eead400f0044, 0xdfd2d40400044, 0x12802d400a0022, 0x32dc0100105, 0x302dc00c0084, 0x2792dc00a0044, 0xb99badc00f0044]
private def rowsAtPart11 : Array ℕ := #[0x157b92dc0b10022, 0x912e401b0084, 0xa3c2e40330043, 0x1c482e40420044, 0x202ec0070106, 0x90aec02a0084, 0xcdeaec0400043, 0x1ef9faec0ff0022, 0x14a92f40330044, 0x1424d2f40a60022, 0x27f8eaf40090024, 0x2592fc0150043, 0x689afc0180043, 0x7ae2fc01e0044, 0x1223afc05a0043, 0x530400c0105, 0x83040160105, 0x1da33b040f40022, 0xc66e030400f0024, 0xc330c0150085, 0xa48b0c0280044, 0xb83b0c02d0043, 0x905b1401b0044, 0xa40b1405a0043, 0xc823140540043, 0x7f8eb140420022, 0x2721a3141420022, 0x70731c0090086, 0xaa1b1c0400043, 0x67fb2401e0044, 0xa30b240340043, 0x11fbb240460043]
private def rowsAtPart12 : Array ℕ := #[0xda532c0520043, 0x6a22b2c0370022, 0x9b340160105, 0x408b3400f0043, 0x9833340400043, 0x1af5bb340de0022, 0x121833c0460044, 0x43440150105, 0x5834400c0084, 0x8b3440160084, 0xa1b4402a0084, 0x803b440360043, 0xab8b4400c0085, 0xd7e3440310043, 0x2474234412c0022, 0x3b4c00c0105, 0x30b4c00a0085, 0x20934c00c0043, 0x3f5ab4c00c0044, 0x199efb4c0d30022, 0x91b5400f0085, 0xa00b540390043, 0x1037c2b5400f0024, 0x20b5c00f0084, 0x89b5c0280084, 0x45135c00a0085, 0x74e35c01f0043, 0x231d635c1210022, 0x25f28b5c00a0023, 0xccb640160085, 0x504b640220043, 0x7463640400043]
private def rowsAtPart13 : Array ℕ := #[0x9f0b6402a0043, 0xbc93640360044, 0x13d7b640310044, 0x6f36c00f0084, 0x32436c0100043, 0x9e8b6c0570043, 0x11e836c05b0043, 0x2c9bcb6c16f0022, 0xd03740240084, 0x3853740180043, 0xf35b740400043, 0x110e3740280044, 0x29deb740160022, 0xad37c0160085, 0x80037c0180044, 0x86937c02a0043, 0xafd37c0280043, 0x11d837c04b0043, 0x37b8400a0084, 0xb0bb840370043, 0x22923840070045, 0xc1c53840640022, 0x8e38c0250084, 0xc11b8c01e0044, 0x402b940100043, 0x96cb940040107, 0x639c0090106, 0x94b9c0240084, 0xf5ba401f0085, 0x7063a40240043, 0x89fba40070086, 0x7efeba400f0044]
private def rowsAtPart14 : Array ℕ := #[0x6e3ac0160085, 0x84bac0150084, 0x1a93ac00f0043, 0x6fe3ac0280043, 0xaaf3ac0310044, 0x1acc3ac0420044, 0x381fbac00a0044, 0x7bb400f0105, 0x87c3b401f0043, 0x29bbc0130084, 0x9d3bc0150084, 0x998bbc0310043, 0xb713bc01b0044, 0xb68e2bbc00f0023, 0x6e63c401b0044, 0x990bc40540043, 0x10f2bc40420043, 0x1719bc40360044, 0x12ed3bc409c0022, 0x783cc0150084, 0xe74bcc0610043, 0x57b193cc00a0024, 0x980bd40250044, 0x1c6ba3d40ea0022, 0xbdc00c0206, 0x3ef3dc0180043, 0x978bdc0360043, 0xcabbdc00c0085, 0xcf53dc0570043, 0x11967bdc0090023, 0xb43e40180084, 0x6fabe40150044]
private def rowsAtPart15 : Array ℕ := #[0x2f383be400a0024, 0x2e3ec0150084, 0x80bec0180084, 0x973ec01e0085, 0x5fb3ec0160043, 0x6f2bec02a0043, 0xebdbec04b0043, 0xfbf40160106, 0x3cbf400f0084, 0xeb5bf40390044, 0x3fc0090206, 0x93fc0150105, 0x331bfc00f0044, 0xd72bfc0280044, 0x56a93fc02d0022, 0x6bee3fc00a0045, 0x24934bfc12d0022, 0x7f4040250084, 0x15140400c0043, 0xabc0c0220085, 0xbac0c01f0084, 0xcb40c01b0084, 0x876c0c0390043, 0x2e11b40c17b0022, 0x64c140090106, 0xdfc140180085, 0x106e4140400043, 0x413d4140220022, 0x6741c01b0084, 0x9bc1c0100085, 0xffd41c0600043, 0x19fac1c0400044]
private def rowsAtPart16 : Array ℕ := #[0x1867641c0c90022, 0x37a4240090044, 0xd923c240700022, 0x104f7c2400f0044, 0xa242c01b0084, 0x577c2c0250043, 0x21e5cc2c1170022, 0xe243401e0084, 0x2f9c3400c0043, 0x6764340250043, 0x5c9843400c0044, 0x1710a4340be0022, 0x843c0100105, 0x7bc3c0240084, 0x3f843c01b0043, 0xe6dc3c0520043, 0x217c4400a0044, 0x1234c4402d0044, 0x166544400c0022, 0x2b8e5c4400c0023, 0x971c4c0250043, 0x51b45401f0043, 0xae4bc5405a0022, 0x2a0d745415a0022, 0x178845c0370044, 0x53c640160084, 0x1f7c640090085, 0x81ec640310043, 0x8f0c640330043, 0xc6d4640250044, 0x9a784c6400f0023, 0x7146c0130084]
private def rowsAtPart17 : Array ℕ := #[0x63e46c0370043, 0x10e846c0600043, 0x98dfc6c04f0022, 0x47400a0206, 0x7fc7401f0084, 0xe14740070085, 0x1de18c740f60022, 0x3bc7c01b0084, 0x77c7c0130084, 0x130c647c09d0022, 0x1104840240084, 0x7614840220044, 0x275ff4841440022, 0x58c8c00f0084, 0x61e48c0180044, 0x449400a0105, 0x195d49404b0044, 0x99dc49400c0044, 0xc79049400f0044, 0x75c9c0160084, 0x642c9c00f0044, 0x8b8c9c0220044, 0x6e07c9c0390022, 0xd684a405a0043, 0x11eb4a402a0044, 0x3ed04ca40090024, 0x74cac0220084, 0x4c34ac0180043, 0x1d93cac0450044, 0x105ee4ac0870022, 0xb55494ac0130023, 0x3cb40130105]
private def rowsAtPart18 : Array ℕ := #[0x10a4b401b0085, 0x4efcb400f0044, 0x60b4b400a0085, 0x765cb40250043, 0x1b4bc0060106, 0x5ee4bc0220043, 0xdedcbc0360044, 0x130e4bc0570044, 0x5e64c40340043, 0xa694c40460043, 0xde5cc404f0043, 0x27ccc00a0084, 0x888ccc04b0043, 0xb67ccc0220044, 0xf4d4cc04c0043, 0x10884cc0400044, 0x46cd40070106, 0x814d40310084, 0x5d64d401e0043, 0x880cd40240043, 0x44cdc01f0084, 0x4544dc0090085, 0x99d4dc0180044, 0x2dc3ce40180022, 0x7cec0150105, 0x694ec0280084, 0xee24ec0360043, 0x10684ec0450043, 0xa4d19cec0100023, 0x2ccf400c0084, 0x614f40250084, 0x704f40150084]
private def rowsAtPart19 : Array ℕ := #[0x5eacf40280043, 0x594fc0220084, 0x722c64fc00f0023, 0x5150401f0084, 0x46b50401e0043, 0x51dd040090085, 0x11f45040520044, 0x15d90d040b40022, 0x2bf50c00a0085, 0xb03e50c05b0022, 0x415140070085, 0x52d5140180044, 0x4d1c0180105, 0x3951c0160084, 0xfc51c01b0085, 0x3ea51c00c0044, 0x58e51c0310043, 0xd8dd1c0450043, 0x79d5d1c00c0045, 0x14824d1c0a90022, 0x315240130084, 0x74d2400f0085, 0x16c52400a0043, 0xc6152402d0043, 0x4e92d2400a0044, 0x2952c0100084, 0xec52c0250084, 0x96ce7d2c00f0023, 0x8a5340240084, 0x46fd3401b0043, 0x6b15340100044, 0x9c4d3400f0085]
private def rowsAtPart20 : Array ℕ := #[0xa6253401f0044, 0x10205340520043, 0x15d6d3404f0043, 0x7e453c01f0043, 0x856653c0450022, 0x9e5440090106, 0x2f054400f0043, 0x56654401f0043, 0x77354402d0043, 0xbd54c0180085, 0x8cbd4c0160044, 0xd5dd4c04c0043, 0x11d4cd4c0930022, 0x6a55401f0084, 0x89d540180084, 0x5565540150044, 0xcd175d540100024, 0x41355c0130044, 0x9e055c0240043, 0xad7d5c0360043, 0x1b53355c0e10022, 0x56400c0206, 0x7f0d6401f0044, 0x17525640450044, 0x107e0d640880022, 0x5256c0250084, 0x53e56c01b0043, 0x1355d6c0460043, 0x4a57400f0085, 0x7e0d7402d0043, 0x9cfd7400a0086, 0x76d7c01f0084]
private def rowsAtPart21 : Array ℕ := #[0x7d8d7c0450043, 0xfd857c05a0043, 0x2e50057c17d0022, 0x5265840160043, 0x7d0d840280043, 0xcbcd8401e0044, 0xd25d840330044, 0x45225840240022, 0x858c0130105, 0x66d8c01e0084, 0x8c58c0220084, 0x186558c0390044, 0x5940090206, 0x5ed940130085, 0xe5d940240084, 0x75f59401b0043, 0xdd08d940720022, 0x2cf945941720022, 0x38f53d9400c0023, 0x29859c0100043, 0xd0dd9c0370043, 0xb5a40100106, 0x655a40130084, 0xdd7da40360043, 0xfb05a40420043, 0x174ef5a40c00022, 0x31dac0090084, 0x59bdac0220043, 0x645b40100084, 0xcf5db40420043, 0x25bc00c0105, 0x89f5bc0340043]
private def rowsAtPart22 : Array ℕ := #[0x144fdbc04f0043, 0x31325c40090045, 0x1183ce5c40130023, 0xaddcc02a0084, 0xba2dcc0460043, 0xf885cc04f0043, 0x164cdcc0420044, 0x2eb45cc00a0044, 0x9dd40130105, 0x48dd400a0084, 0x87dd401b0085, 0x780dd40420043, 0xd4094dd400f0023, 0x6db5dc01b0043, 0xe53ddc0340043, 0x28f505dc1510022, 0xd95e40240084, 0x3bfde40130043, 0xcc5de40700043, 0x86eea5e400f0023, 0x1df5ec0090044, 0x134ab5ec09f0022, 0x9c5f401f0085, 0x904df402d0043, 0xd535f40340043, 0x8758df40460022, 0x758dfc02a0043, 0x4a66040180043, 0xeeee040250044, 0xf506040570043, 0x4fe0c0150084, 0x7ce0c0100085]
private def rowsAtPart23 : Array ℕ := #[0x10ec60c0540043, 0x461400c0105, 0x5de1c00f0084, 0xe4e1c0030107, 0x738e1c0250043, 0xd2b61c01f0044, 0xed1fd61c0130023, 0x55e240150084, 0x76e240100084, 0x118e2401e0085, 0x4866240280043, 0x24f0c6241300022, 0x6462c02d0084, 0x44aee2c00a0045, 0x5c63401b0084, 0xe4e6340600043, 0xf46763407e0022, 0x63c00a0206, 0xb2e3c01f0084, 0x46e63c0130043, 0x4714e3c0250022, 0x3fa8ae3c00c0023, 0x8fe440180084, 0x710e4401e0043, 0x28336440090044, 0x8de4c0130084, 0xad64c02d0084, 0x951e4c0220043, 0x15e364c0360044, 0xdefb64c0730022, 0xf2616e4c0100024, 0x3c6540100084]
private def rowsAtPart24 : Array ℕ := #[0xb4f65404c0043, 0xc55e540340043, 0x2243465411a0022, 0x10de5c0220085, 0xc4de5c0460043, 0x1346e5c04b0043, 0x3e640060207, 0xd8e640220084, 0x9cfe640420043, 0xef066404c0043, 0x2bc1ae641680022, 0xd866c0280084, 0x751e6c0160044, 0xc7266c0390044, 0x1336e6c02d0044, 0x1c3ce6c00f0022, 0x20ec866c10f0022, 0x3ba1b66c00a0023, 0x5e740100105, 0xa4e740160084, 0xb9e740130085, 0x12267c01f0085, 0x1ece7c00c0043, 0x42e67c0250043, 0x5ee840100084, 0x468c0160105, 0x6d68c0310084, 0x4f068c01e0043, 0x731e8c0240043, 0xec868c0540043, 0x424ae68c0090024, 0x5ae940100084]
private def rowsAtPart25 : Array ℕ := #[0x99e940280084, 0x5516940240043, 0x9d46940310043, 0xc15e9406a0043, 0x9eb76940520022, 0xf0e396940100023, 0x40e69c0150043, 0x65769c0100044, 0x9bde8e9c0100023, 0x466a400c0084, 0x556a40090085, 0x98ea40250084, 0xf196a404b0043, 0x4b3bb6a400c0023, 0x54eac0100084, 0xaf76ac0420043, 0x27bd6eac1470022, 0x6b40070206, 0x2526b40100043, 0x6a0eb40220043, 0xb586b40340044, 0x71ebc0330084, 0x44febc0100043, 0xdfaebc0540043, 0x1511ebc0340044, 0x313bd6bc1950022, 0x86c400c0106, 0x2666aec413c0022, 0x6cc00f0206, 0x54decc0150043, 0x1e76d40060086, 0x3d66d40220043]
private def rowsAtPart26 : Array ℕ := #[0x64c6d40130044, 0x2fe516d418a0022, 0x1090576d40130023, 0x6edc0160105, 0x51edc0180084, 0x9b6dc01b0084, 0x3ce6dc0160043, 0x678edc0390043, 0x5e736dc0310022, 0x81732edc00c0024, 0xa7e6eedc00f0024, 0xaee40150105, 0x3c66e400f0044, 0x7f8dee400a0045, 0x1a3ac6e40d80022, 0x50eec0090085, 0xe9eec01f0084, 0xef400f0206, 0x56f401b0105, 0x318ef40130043, 0x3b66f40100043, 0x10a1ef404c0044, 0x23b92ef41260022, 0x66fc0070207, 0x40efc0100084, 0x658efc01b0043, 0x7fcefc0130044, 0xec16fc0630043, 0x18e406fc0cd0022, 0x4f70400f0084, 0x61c7040250043, 0x133c7040390044]
private def rowsAtPart27 : Array ℕ := #[0x1c067040450044, 0x2d3797041740022, 0x12870c01e0085, 0x648f0c0240043, 0xb9df0c0310043, 0x339b70c01b0022, 0x100f140220084, 0x91ff140370043, 0xb95f1402d0044, 0x14b9f1404b0043, 0x4c971c0130043, 0xbc271c04f0043, 0x19b471c04c0044, 0x72f2401e0084, 0x55ef2401b0043, 0xe307240370044, 0x13857240520043, 0x1e2f7240100022, 0x606cf240090045, 0x37e72c01f0043, 0x80172c0280043, 0xa42f2c0450043, 0x3847f2c0090044, 0x8f340180105, 0x4373400c0084, 0x620f340360043, 0xf26f3405b0043, 0xe243f3400c0045, 0x6273c0180084, 0x546f3c0100044, 0xd4673c0420043, 0x1fb4ef3c1050022]
private def rowsAtPart28 : Array ℕ := #[0x9b8eb73c00c0024, 0x7440100206, 0x5a74400a0085, 0x92474402a0044, 0xb65f440640043, 0xfe8f4404f0043, 0x136574404b0044, 0x49a167440040046, 0x4af4c0160084, 0x608f4c01f0043, 0x743f4c0310043, 0x11b974c0450043, 0x1238f4c0420043, 0x869e74c00a0045, 0x2933574c1530022, 0x6f5400a0106, 0x4a75400c0084, 0x90cf5400c0085, 0xc7a75401f0044, 0x15fff540070045, 0x1e5e2f540fa0022, 0x3af5c00c0085, 0x5f640130105, 0x3467640130043, 0xb76c0160105, 0x5f76c00a0085, 0xb3df6c0400043, 0x1236f6c0360044, 0x21d29f6c0090024, 0x22f740100084, 0xc7f740250084, 0x315aff741960022]
private def rowsAtPart29 : Array ℕ := #[0x6261c77400c0023, 0x7f9b077400f0023, 0x47f7c0090106, 0x4f77c0100085, 0x2c577c0130043, 0x4b477c00c0044, 0xb2df7c0390043, 0x477840150084, 0x13ef840220085, 0xabcf8402a0043, 0xe6df840420044, 0xfb7f840390043, 0x1e3878400a0044, 0xb643f8400c0044, 0x78c00c0206, 0x5c8f8c0330043, 0x80a78c0250044, 0x10db878c08b0022, 0x2f9400f0105, 0x6479400a0106, 0xdc07940460043, 0xc579c01f0084, 0xb0df9c0610043, 0x1a59ef9c0d90022, 0x887ac0060085, 0x2fe7ac00c0044, 0x447b40090085, 0x5a0fb40180043, 0x787bc0180085, 0xa57bc0280084, 0x3c07bc00f0043, 0x598fbc0160044]
private def rowsAtPart30 : Array ℕ := #[0xe2e07bc0750022, 0x103003fbc0100023, 0xc47c40220084, 0x62e7c401f0043, 0x201bffc400a0023, 0xc27cc0240084, 0x2de7cc00f0043, 0xd53fcc0060045, 0xd887cc0390043, 0x16ac7cc0520043, 0x17ac6fcc0c30022, 0x1327d401f0085, 0x26d7d400f0043, 0xa387d40280043, 0xb737d40390043, 0x11317d40330044, 0x1348fd40090086, 0xcd747d406a0022, 0xdf7dc0250084, 0x2ce7dc0070044, 0xacdfdc02a0044, 0xe15fdc0460043, 0x12cd7dc04f0043, 0x6fe40100105, 0xc357e40520043, 0xe76fe40220044, 0x1655afe40b80022, 0x6aa5bfe40100023, 0x4fec0100105, 0x2be7ec0100043, 0x3e2fec00a0044, 0xd687ec0340044]
private def rowsAtPart31 : Array ℕ := #[0x17a97ec0460044, 0x1a1f7ec0060045, 0x123ab7ec00f0044, 0x2aa93fec15f0022, 0x137f40060106, 0x407f40130084, 0x6d7f400c0085, 0x8747f40330043, 0x66bfff400a0044, 0x1fd417f41060022, 0xffc0100206, 0x387fc00f0084, 0x5397fc0060086, 0xf3c3ffc0100044]
def rowsAt (i : ℕ) : ℕ :=
  let j := i/32
  (if j<16 then (if j<8 then (if j<4 then (if j<2 then (if j<1 then rowsAtPart0 else rowsAtPart1) else (if j<3 then rowsAtPart2 else rowsAtPart3)) else (if j<6 then (if j<5 then rowsAtPart4 else rowsAtPart5) else (if j<7 then rowsAtPart6 else rowsAtPart7))) else (if j<12 then (if j<10 then (if j<9 then rowsAtPart8 else rowsAtPart9) else (if j<11 then rowsAtPart10 else rowsAtPart11)) else (if j<14 then (if j<13 then rowsAtPart12 else rowsAtPart13) else (if j<15 then rowsAtPart14 else rowsAtPart15)))) else (if j<24 then (if j<20 then (if j<18 then (if j<17 then rowsAtPart16 else rowsAtPart17) else (if j<19 then rowsAtPart18 else rowsAtPart19)) else (if j<22 then (if j<21 then rowsAtPart20 else rowsAtPart21) else (if j<23 then rowsAtPart22 else rowsAtPart23))) else (if j<28 then (if j<26 then (if j<25 then rowsAtPart24 else rowsAtPart25) else (if j<27 then rowsAtPart26 else rowsAtPart27)) else (if j<30 then (if j<29 then rowsAtPart28 else rowsAtPart29) else (if j<31 then rowsAtPart30 else rowsAtPart31)))))[i%32]?.getD 0
private def rowsOffsetWordPart0 : Array ℕ := #[0x1500120011000d000a000600040000, 0x350032002f002b00240021001e001c, 0x4c004a00480044003e003c003b0037, 0x6b00690066005f005d005a00570051, 0x8b008600810080007d007800730070, 0xaa00a900a500a400a1009a00950091, 0xd100c800c300bd00b800b700b200af, 0xf100eb00e700e100dd00db00d700d5, 0x10b0106010200ff00fd00f900f600f4, 0x132012b01250122011c01160113010f, 0x14e014c01470142013e013a01370133, 0x16b016801640161015c015701540150, 0x18601820180017d017b01760173016f, 0x1ad01a801a3019d01970194018f0187, 0x1c901c701c001bc01ba01b801b601b2, 0x1ea01e701e101de01d801d601d301ce, 0x20c02070204020101fc01f801f301f1, 0x2270223021f02190218021502140210, 0x244023f023a02370233022f022d022a, 0x261025d0258025702540250024b0248, 0x283027c02790274026c026a02680263, 0x29f029c029902950291028d02890285, 0x2be02bc02ba02b502b302ac02a802a3, 0x2da02d602d402d002cd02c802c302c1, 0x2f102ee02ec02e702e202e102de02db, 0x3150312030b0306030302ff02f902f6, 0x3350331032e03290326031f03190318, 0x3570351034f034b0343033e033c033a, 0x37c03770373036d036a03660362035d, 0x3a2039d039803960395038f03880381, 0x3bc03ba03b803b803b503b203ae03a7, 0x3ea03e403dc03d703d203cb03c503c2]
private def rowsOffsetWordPart1 : Array ℕ := #[0x3ee]
def rowsOffsetWord (i : ℕ) : ℕ :=
  let j := i/32
  (if j<1 then rowsOffsetWordPart0 else rowsOffsetWordPart1)[i%32]?.getD 0
private def rowsOff (k : ℕ) := (rowsOffsetWord (k/8) >>> (16*(k%8)))%65536
private def rowsSeek (b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1006
  | fuel+1, i => if rowsAt i/1073741824=b then i else rowsSeek b fuel (i+1)
def rowsIx (b : ℕ) : ℕ :=
  let k := b/2%256
  rowsSeek b (rowsOff (k+1)-rowsOff k) (rowsOff k)
def rowsOK (i : ℕ) := FourFront.packedCheck (rowsAt i)
def rowsKnown := FourFront.hit rowsAt rowsIx 1006
def baseKnown (d t lo b : ℕ) := rowsKnown d t lo b || prefixKnown d t lo b

end A340230.FourCertificate.C1
end

section

namespace A340230.FourCertificate.C1

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB000 : RowCertificate rowsOK 0 4 :=
  FourFront.compactCert rowsAt 0 4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB001 : RowCertificate rowsOK 4 5 :=
  FourFront.compactCert rowsAt 4 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB002 : RowCertificate rowsOK 5 12 :=
  FourFront.compactCert rowsAt 5 7 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB003 : RowCertificate rowsOK 12 13 :=
  FourFront.compactCert rowsAt 12 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB004 : RowCertificate rowsOK 13 14 :=
  FourFront.compactCert rowsAt 13 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB005 : RowCertificate rowsOK 14 19 :=
  FourFront.compactCert rowsAt 14 5 (by decide +kernel)
theorem rowsSpan000 : RowSpan rowsOK 0 19 := (RowSpan.join (RowSpan.join rowsB000.checked (RowSpan.join rowsB001.checked rowsB002.checked)) (RowSpan.join rowsB003.checked (RowSpan.join rowsB004.checked rowsB005.checked)))

end A340230.FourCertificate.C1
end

section

namespace A340230.FourCertificate.C1

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB006 : RowCertificate rowsOK 19 28 :=
  FourFront.compactCert rowsAt 19 9 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB007 : RowCertificate rowsOK 28 34 :=
  FourFront.compactCert rowsAt 28 6 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB008 : RowCertificate rowsOK 34 36 :=
  FourFront.compactCert rowsAt 34 2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB009 : RowCertificate rowsOK 36 44 :=
  FourFront.compactCert rowsAt 36 8 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB010 : RowCertificate rowsOK 44 47 :=
  FourFront.compactCert rowsAt 44 3 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB011 : RowCertificate rowsOK 47 50 :=
  FourFront.compactCert rowsAt 47 3 (by decide +kernel)
theorem rowsSpan001 : RowSpan rowsOK 19 50 := (RowSpan.join (RowSpan.join rowsB006.checked (RowSpan.join rowsB007.checked rowsB008.checked)) (RowSpan.join rowsB009.checked (RowSpan.join rowsB010.checked rowsB011.checked)))

end A340230.FourCertificate.C1
end

section

namespace A340230.FourCertificate.C1

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB012 : RowCertificate rowsOK 50 55 :=
  FourFront.compactCert rowsAt 50 5 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB013 : RowCertificate rowsOK 55 56 :=
  FourFront.compactCert rowsAt 55 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB014 : RowCertificate rowsOK 56 60 :=
  FourFront.compactCert rowsAt 56 4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB015 : RowCertificate rowsOK 60 62 :=
  FourFront.compactCert rowsAt 60 2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB016 : RowCertificate rowsOK 62 63 :=
  FourFront.compactCert rowsAt 62 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB017 : RowCertificate rowsOK 63 73 :=
  FourFront.compactCert rowsAt 63 10 (by decide +kernel)
theorem rowsSpan002 : RowSpan rowsOK 50 73 := (RowSpan.join (RowSpan.join rowsB012.checked (RowSpan.join rowsB013.checked rowsB014.checked)) (RowSpan.join rowsB015.checked (RowSpan.join rowsB016.checked rowsB017.checked)))

end A340230.FourCertificate.C1
end

section

namespace A340230.FourCertificate.C1

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB018 : RowCertificate rowsOK 73 78 :=
  FourFront.compactCert rowsAt 73 5 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB019 : RowCertificate rowsOK 78 84 :=
  FourFront.compactCert rowsAt 78 6 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB020 : RowCertificate rowsOK 84 90 :=
  FourFront.compactCert rowsAt 84 6 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB021 : RowCertificate rowsOK 90 91 :=
  FourFront.compactCert rowsAt 90 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB022 : RowCertificate rowsOK 91 93 :=
  FourFront.compactCert rowsAt 91 2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB023 : RowCertificate rowsOK 93 94 :=
  FourFront.compactCert rowsAt 93 1 (by decide +kernel)
theorem rowsSpan003 : RowSpan rowsOK 73 94 := (RowSpan.join (RowSpan.join rowsB018.checked (RowSpan.join rowsB019.checked rowsB020.checked)) (RowSpan.join rowsB021.checked (RowSpan.join rowsB022.checked rowsB023.checked)))

end A340230.FourCertificate.C1
end

section

namespace A340230.FourCertificate.C1

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB024 : RowCertificate rowsOK 94 98 :=
  FourFront.compactCert rowsAt 94 4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB025 : RowCertificate rowsOK 98 107 :=
  FourFront.compactCert rowsAt 98 9 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB026 : RowCertificate rowsOK 107 109 :=
  FourFront.compactCert rowsAt 107 2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB027 : RowCertificate rowsOK 109 110 :=
  FourFront.compactCert rowsAt 109 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB028 : RowCertificate rowsOK 110 112 :=
  FourFront.compactCert rowsAt 110 2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB029 : RowCertificate rowsOK 112 115 :=
  FourFront.compactCert rowsAt 112 3 (by decide +kernel)
theorem rowsSpan004 : RowSpan rowsOK 94 115 := (RowSpan.join (RowSpan.join rowsB024.checked (RowSpan.join rowsB025.checked rowsB026.checked)) (RowSpan.join rowsB027.checked (RowSpan.join rowsB028.checked rowsB029.checked)))

end A340230.FourCertificate.C1
end

section

namespace A340230.FourCertificate.C1

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB030 : RowCertificate rowsOK 115 116 :=
  FourFront.compactCert rowsAt 115 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB031 : RowCertificate rowsOK 116 122 :=
  FourFront.compactCert rowsAt 116 6 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB032 : RowCertificate rowsOK 122 125 :=
  FourFront.compactCert rowsAt 122 3 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB033 : RowCertificate rowsOK 125 130 :=
  FourFront.compactCert rowsAt 125 5 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB034 : RowCertificate rowsOK 130 140 :=
  FourFront.compactCert rowsAt 130 10 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB035 : RowCertificate rowsOK 140 141 :=
  FourFront.compactCert rowsAt 140 1 (by decide +kernel)
theorem rowsSpan005 : RowSpan rowsOK 115 141 := (RowSpan.join (RowSpan.join rowsB030.checked (RowSpan.join rowsB031.checked rowsB032.checked)) (RowSpan.join rowsB033.checked (RowSpan.join rowsB034.checked rowsB035.checked)))

end A340230.FourCertificate.C1
end

section

namespace A340230.FourCertificate.C1

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB036 : RowCertificate rowsOK 141 154 :=
  FourFront.compactCert rowsAt 141 13 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB037 : RowCertificate rowsOK 154 161 :=
  FourFront.compactCert rowsAt 154 7 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB038 : RowCertificate rowsOK 161 171 :=
  FourFront.compactCert rowsAt 161 10 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB039 : RowCertificate rowsOK 171 172 :=
  FourFront.compactCert rowsAt 171 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB040 : RowCertificate rowsOK 172 183 :=
  FourFront.compactCert rowsAt 172 11 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB041 : RowCertificate rowsOK 183 184 :=
  FourFront.compactCert rowsAt 183 1 (by decide +kernel)
theorem rowsSpan006 : RowSpan rowsOK 141 184 := (RowSpan.join (RowSpan.join rowsB036.checked (RowSpan.join rowsB037.checked rowsB038.checked)) (RowSpan.join rowsB039.checked (RowSpan.join rowsB040.checked rowsB041.checked)))

end A340230.FourCertificate.C1
end

section

namespace A340230.FourCertificate.C1

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB042 : RowCertificate rowsOK 184 195 :=
  FourFront.compactCert rowsAt 184 11 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB043 : RowCertificate rowsOK 195 213 :=
  FourFront.compactCert rowsAt 195 18 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB044 : RowCertificate rowsOK 213 214 :=
  FourFront.compactCert rowsAt 213 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB045 : RowCertificate rowsOK 214 225 :=
  FourFront.compactCert rowsAt 214 11 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB046 : RowCertificate rowsOK 225 226 :=
  FourFront.compactCert rowsAt 225 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB047 : RowCertificate rowsOK 226 246 :=
  FourFront.compactCert rowsAt 226 20 (by decide +kernel)
theorem rowsSpan007 : RowSpan rowsOK 184 246 := (RowSpan.join (RowSpan.join rowsB042.checked (RowSpan.join rowsB043.checked rowsB044.checked)) (RowSpan.join rowsB045.checked (RowSpan.join rowsB046.checked rowsB047.checked)))

end A340230.FourCertificate.C1
end

section

namespace A340230.FourCertificate.C1

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB048 : RowCertificate rowsOK 246 263 :=
  FourFront.compactCert rowsAt 246 17 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB049 : RowCertificate rowsOK 263 275 :=
  FourFront.compactCert rowsAt 263 12 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB050 : RowCertificate rowsOK 275 281 :=
  FourFront.compactCert rowsAt 275 6 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB051 : RowCertificate rowsOK 281 294 :=
  FourFront.compactCert rowsAt 281 13 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB052 : RowCertificate rowsOK 294 299 :=
  FourFront.compactCert rowsAt 294 5 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB053 : RowCertificate rowsOK 299 307 :=
  FourFront.compactCert rowsAt 299 8 (by decide +kernel)
theorem rowsSpan008 : RowSpan rowsOK 246 307 := (RowSpan.join (RowSpan.join rowsB048.checked (RowSpan.join rowsB049.checked rowsB050.checked)) (RowSpan.join rowsB051.checked (RowSpan.join rowsB052.checked rowsB053.checked)))

end A340230.FourCertificate.C1
end

section

namespace A340230.FourCertificate.C1

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB054 : RowCertificate rowsOK 307 308 :=
  FourFront.compactCert rowsAt 307 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB055 : RowCertificate rowsOK 308 322 :=
  FourFront.compactCert rowsAt 308 14 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB056 : RowCertificate rowsOK 322 327 :=
  FourFront.compactCert rowsAt 322 5 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB057 : RowCertificate rowsOK 327 336 :=
  FourFront.compactCert rowsAt 327 9 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB058 : RowCertificate rowsOK 336 337 :=
  FourFront.compactCert rowsAt 336 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB059 : RowCertificate rowsOK 337 345 :=
  FourFront.compactCert rowsAt 337 8 (by decide +kernel)
theorem rowsSpan009 : RowSpan rowsOK 307 345 := (RowSpan.join (RowSpan.join rowsB054.checked (RowSpan.join rowsB055.checked rowsB056.checked)) (RowSpan.join rowsB057.checked (RowSpan.join rowsB058.checked rowsB059.checked)))

end A340230.FourCertificate.C1
end

section

namespace A340230.FourCertificate.C1

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB060 : RowCertificate rowsOK 345 348 :=
  FourFront.compactCert rowsAt 345 3 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB061 : RowCertificate rowsOK 348 349 :=
  FourFront.compactCert rowsAt 348 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB062 : RowCertificate rowsOK 349 350 :=
  FourFront.compactCert rowsAt 349 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB063 : RowCertificate rowsOK 350 358 :=
  FourFront.compactCert rowsAt 350 8 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB064 : RowCertificate rowsOK 358 367 :=
  FourFront.compactCert rowsAt 358 9 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB065 : RowCertificate rowsOK 367 375 :=
  FourFront.compactCert rowsAt 367 8 (by decide +kernel)
theorem rowsSpan010 : RowSpan rowsOK 345 375 := (RowSpan.join (RowSpan.join rowsB060.checked (RowSpan.join rowsB061.checked rowsB062.checked)) (RowSpan.join rowsB063.checked (RowSpan.join rowsB064.checked rowsB065.checked)))

end A340230.FourCertificate.C1
end

section

namespace A340230.FourCertificate.C1

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB066 : RowCertificate rowsOK 375 392 :=
  FourFront.compactCert rowsAt 375 17 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB067 : RowCertificate rowsOK 392 399 :=
  FourFront.compactCert rowsAt 392 7 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB068 : RowCertificate rowsOK 399 400 :=
  FourFront.compactCert rowsAt 399 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB069 : RowCertificate rowsOK 400 401 :=
  FourFront.compactCert rowsAt 400 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB070 : RowCertificate rowsOK 401 404 :=
  FourFront.compactCert rowsAt 401 3 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB071 : RowCertificate rowsOK 404 407 :=
  FourFront.compactCert rowsAt 404 3 (by decide +kernel)
theorem rowsSpan011 : RowSpan rowsOK 375 407 := (RowSpan.join (RowSpan.join rowsB066.checked (RowSpan.join rowsB067.checked rowsB068.checked)) (RowSpan.join rowsB069.checked (RowSpan.join rowsB070.checked rowsB071.checked)))

end A340230.FourCertificate.C1
end

section

namespace A340230.FourCertificate.C1

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB072 : RowCertificate rowsOK 407 408 :=
  FourFront.compactCert rowsAt 407 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB073 : RowCertificate rowsOK 408 420 :=
  FourFront.compactCert rowsAt 408 12 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB074 : RowCertificate rowsOK 420 430 :=
  FourFront.compactCert rowsAt 420 10 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB075 : RowCertificate rowsOK 430 434 :=
  FourFront.compactCert rowsAt 430 4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB076 : RowCertificate rowsOK 434 435 :=
  FourFront.compactCert rowsAt 434 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB077 : RowCertificate rowsOK 435 442 :=
  FourFront.compactCert rowsAt 435 7 (by decide +kernel)
theorem rowsSpan012 : RowSpan rowsOK 407 442 := (RowSpan.join (RowSpan.join rowsB072.checked (RowSpan.join rowsB073.checked rowsB074.checked)) (RowSpan.join rowsB075.checked (RowSpan.join rowsB076.checked rowsB077.checked)))

end A340230.FourCertificate.C1
end

section

namespace A340230.FourCertificate.C1

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB078 : RowCertificate rowsOK 442 443 :=
  FourFront.compactCert rowsAt 442 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB079 : RowCertificate rowsOK 443 450 :=
  FourFront.compactCert rowsAt 443 7 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB080 : RowCertificate rowsOK 450 452 :=
  FourFront.compactCert rowsAt 450 2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB081 : RowCertificate rowsOK 452 457 :=
  FourFront.compactCert rowsAt 452 5 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB082 : RowCertificate rowsOK 457 458 :=
  FourFront.compactCert rowsAt 457 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB083 : RowCertificate rowsOK 458 477 :=
  FourFront.compactCert rowsAt 458 19 (by decide +kernel)
theorem rowsSpan013 : RowSpan rowsOK 442 477 := (RowSpan.join (RowSpan.join rowsB078.checked (RowSpan.join rowsB079.checked rowsB080.checked)) (RowSpan.join rowsB081.checked (RowSpan.join rowsB082.checked rowsB083.checked)))

end A340230.FourCertificate.C1
end

section

namespace A340230.FourCertificate.C1

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB084 : RowCertificate rowsOK 477 482 :=
  FourFront.compactCert rowsAt 477 5 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB085 : RowCertificate rowsOK 482 488 :=
  FourFront.compactCert rowsAt 482 6 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB086 : RowCertificate rowsOK 488 490 :=
  FourFront.compactCert rowsAt 488 2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB087 : RowCertificate rowsOK 490 491 :=
  FourFront.compactCert rowsAt 490 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB088 : RowCertificate rowsOK 491 498 :=
  FourFront.compactCert rowsAt 491 7 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB089 : RowCertificate rowsOK 498 499 :=
  FourFront.compactCert rowsAt 498 1 (by decide +kernel)
theorem rowsSpan014 : RowSpan rowsOK 477 499 := (RowSpan.join (RowSpan.join rowsB084.checked (RowSpan.join rowsB085.checked rowsB086.checked)) (RowSpan.join rowsB087.checked (RowSpan.join rowsB088.checked rowsB089.checked)))

end A340230.FourCertificate.C1
end

section

namespace A340230.FourCertificate.C1

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB090 : RowCertificate rowsOK 499 513 :=
  FourFront.compactCert rowsAt 499 14 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB091 : RowCertificate rowsOK 513 520 :=
  FourFront.compactCert rowsAt 513 7 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB092 : RowCertificate rowsOK 520 526 :=
  FourFront.compactCert rowsAt 520 6 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB093 : RowCertificate rowsOK 526 528 :=
  FourFront.compactCert rowsAt 526 2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB094 : RowCertificate rowsOK 528 530 :=
  FourFront.compactCert rowsAt 528 2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB095 : RowCertificate rowsOK 530 538 :=
  FourFront.compactCert rowsAt 530 8 (by decide +kernel)
theorem rowsSpan015 : RowSpan rowsOK 499 538 := (RowSpan.join (RowSpan.join rowsB090.checked (RowSpan.join rowsB091.checked rowsB092.checked)) (RowSpan.join rowsB093.checked (RowSpan.join rowsB094.checked rowsB095.checked)))

end A340230.FourCertificate.C1
end

section

namespace A340230.FourCertificate.C1

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB096 : RowCertificate rowsOK 538 547 :=
  FourFront.compactCert rowsAt 538 9 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB097 : RowCertificate rowsOK 547 549 :=
  FourFront.compactCert rowsAt 547 2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB098 : RowCertificate rowsOK 549 555 :=
  FourFront.compactCert rowsAt 549 6 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB099 : RowCertificate rowsOK 555 559 :=
  FourFront.compactCert rowsAt 555 4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB100 : RowCertificate rowsOK 559 560 :=
  FourFront.compactCert rowsAt 559 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB101 : RowCertificate rowsOK 560 575 :=
  FourFront.compactCert rowsAt 560 15 (by decide +kernel)
theorem rowsSpan016 : RowSpan rowsOK 538 575 := (RowSpan.join (RowSpan.join rowsB096.checked (RowSpan.join rowsB097.checked rowsB098.checked)) (RowSpan.join rowsB099.checked (RowSpan.join rowsB100.checked rowsB101.checked)))

end A340230.FourCertificate.C1
end

section

namespace A340230.FourCertificate.C1

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB102 : RowCertificate rowsOK 575 580 :=
  FourFront.compactCert rowsAt 575 5 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB103 : RowCertificate rowsOK 580 587 :=
  FourFront.compactCert rowsAt 580 7 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB104 : RowCertificate rowsOK 587 588 :=
  FourFront.compactCert rowsAt 587 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB105 : RowCertificate rowsOK 588 605 :=
  FourFront.compactCert rowsAt 588 17 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB106 : RowCertificate rowsOK 605 606 :=
  FourFront.compactCert rowsAt 605 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB107 : RowCertificate rowsOK 606 618 :=
  FourFront.compactCert rowsAt 606 12 (by decide +kernel)
theorem rowsSpan017 : RowSpan rowsOK 575 618 := (RowSpan.join (RowSpan.join rowsB102.checked (RowSpan.join rowsB103.checked rowsB104.checked)) (RowSpan.join rowsB105.checked (RowSpan.join rowsB106.checked rowsB107.checked)))

end A340230.FourCertificate.C1
end

section

namespace A340230.FourCertificate.C1

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB108 : RowCertificate rowsOK 618 619 :=
  FourFront.compactCert rowsAt 618 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB109 : RowCertificate rowsOK 619 623 :=
  FourFront.compactCert rowsAt 619 4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB110 : RowCertificate rowsOK 623 628 :=
  FourFront.compactCert rowsAt 623 5 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB111 : RowCertificate rowsOK 628 629 :=
  FourFront.compactCert rowsAt 628 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB112 : RowCertificate rowsOK 629 630 :=
  FourFront.compactCert rowsAt 629 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB113 : RowCertificate rowsOK 630 631 :=
  FourFront.compactCert rowsAt 630 1 (by decide +kernel)
theorem rowsSpan018 : RowSpan rowsOK 618 631 := (RowSpan.join (RowSpan.join rowsB108.checked (RowSpan.join rowsB109.checked rowsB110.checked)) (RowSpan.join rowsB111.checked (RowSpan.join rowsB112.checked rowsB113.checked)))

end A340230.FourCertificate.C1
end

section

namespace A340230.FourCertificate.C1

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB114 : RowCertificate rowsOK 631 633 :=
  FourFront.compactCert rowsAt 631 2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB115 : RowCertificate rowsOK 633 634 :=
  FourFront.compactCert rowsAt 633 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB116 : RowCertificate rowsOK 634 646 :=
  FourFront.compactCert rowsAt 634 12 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB117 : RowCertificate rowsOK 646 654 :=
  FourFront.compactCert rowsAt 646 8 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB118 : RowCertificate rowsOK 654 662 :=
  FourFront.compactCert rowsAt 654 8 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB119 : RowCertificate rowsOK 662 668 :=
  FourFront.compactCert rowsAt 662 6 (by decide +kernel)
theorem rowsSpan019 : RowSpan rowsOK 631 668 := (RowSpan.join (RowSpan.join rowsB114.checked (RowSpan.join rowsB115.checked rowsB116.checked)) (RowSpan.join rowsB117.checked (RowSpan.join rowsB118.checked rowsB119.checked)))

end A340230.FourCertificate.C1
end

section

namespace A340230.FourCertificate.C1

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB120 : RowCertificate rowsOK 668 675 :=
  FourFront.compactCert rowsAt 668 7 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB121 : RowCertificate rowsOK 675 684 :=
  FourFront.compactCert rowsAt 675 9 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB122 : RowCertificate rowsOK 684 685 :=
  FourFront.compactCert rowsAt 684 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB123 : RowCertificate rowsOK 685 692 :=
  FourFront.compactCert rowsAt 685 7 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB124 : RowCertificate rowsOK 692 698 :=
  FourFront.compactCert rowsAt 692 6 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB125 : RowCertificate rowsOK 698 699 :=
  FourFront.compactCert rowsAt 698 1 (by decide +kernel)
theorem rowsSpan020 : RowSpan rowsOK 668 699 := (RowSpan.join (RowSpan.join rowsB120.checked (RowSpan.join rowsB121.checked rowsB122.checked)) (RowSpan.join rowsB123.checked (RowSpan.join rowsB124.checked rowsB125.checked)))

end A340230.FourCertificate.C1
end

section

namespace A340230.FourCertificate.C1

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB126 : RowCertificate rowsOK 699 702 :=
  FourFront.compactCert rowsAt 699 3 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB127 : RowCertificate rowsOK 702 703 :=
  FourFront.compactCert rowsAt 702 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB128 : RowCertificate rowsOK 703 713 :=
  FourFront.compactCert rowsAt 703 10 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB129 : RowCertificate rowsOK 713 714 :=
  FourFront.compactCert rowsAt 713 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB130 : RowCertificate rowsOK 714 724 :=
  FourFront.compactCert rowsAt 714 10 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB131 : RowCertificate rowsOK 724 725 :=
  FourFront.compactCert rowsAt 724 1 (by decide +kernel)
theorem rowsSpan021 : RowSpan rowsOK 699 725 := (RowSpan.join (RowSpan.join rowsB126.checked (RowSpan.join rowsB127.checked rowsB128.checked)) (RowSpan.join rowsB129.checked (RowSpan.join rowsB130.checked rowsB131.checked)))

end A340230.FourCertificate.C1
end

section

namespace A340230.FourCertificate.C1

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB132 : RowCertificate rowsOK 725 735 :=
  FourFront.compactCert rowsAt 725 10 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB133 : RowCertificate rowsOK 735 737 :=
  FourFront.compactCert rowsAt 735 2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB134 : RowCertificate rowsOK 737 738 :=
  FourFront.compactCert rowsAt 737 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB135 : RowCertificate rowsOK 738 743 :=
  FourFront.compactCert rowsAt 738 5 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB136 : RowCertificate rowsOK 743 753 :=
  FourFront.compactCert rowsAt 743 10 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB137 : RowCertificate rowsOK 753 760 :=
  FourFront.compactCert rowsAt 753 7 (by decide +kernel)
theorem rowsSpan022 : RowSpan rowsOK 725 760 := (RowSpan.join (RowSpan.join rowsB132.checked (RowSpan.join rowsB133.checked rowsB134.checked)) (RowSpan.join rowsB135.checked (RowSpan.join rowsB136.checked rowsB137.checked)))

end A340230.FourCertificate.C1
end

section

namespace A340230.FourCertificate.C1

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB138 : RowCertificate rowsOK 760 767 :=
  FourFront.compactCert rowsAt 760 7 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB139 : RowCertificate rowsOK 767 780 :=
  FourFront.compactCert rowsAt 767 13 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB140 : RowCertificate rowsOK 780 790 :=
  FourFront.compactCert rowsAt 780 10 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB141 : RowCertificate rowsOK 790 792 :=
  FourFront.compactCert rowsAt 790 2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB142 : RowCertificate rowsOK 792 799 :=
  FourFront.compactCert rowsAt 792 7 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB143 : RowCertificate rowsOK 799 807 :=
  FourFront.compactCert rowsAt 799 8 (by decide +kernel)
theorem rowsSpan023 : RowSpan rowsOK 760 807 := (RowSpan.join (RowSpan.join rowsB138.checked (RowSpan.join rowsB139.checked rowsB140.checked)) (RowSpan.join rowsB141.checked (RowSpan.join rowsB142.checked rowsB143.checked)))

end A340230.FourCertificate.C1
end

section

namespace A340230.FourCertificate.C1

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB144 : RowCertificate rowsOK 807 809 :=
  FourFront.compactCert rowsAt 807 2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB145 : RowCertificate rowsOK 809 810 :=
  FourFront.compactCert rowsAt 809 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB146 : RowCertificate rowsOK 810 811 :=
  FourFront.compactCert rowsAt 810 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB147 : RowCertificate rowsOK 811 817 :=
  FourFront.compactCert rowsAt 811 6 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB148 : RowCertificate rowsOK 817 818 :=
  FourFront.compactCert rowsAt 817 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB149 : RowCertificate rowsOK 818 822 :=
  FourFront.compactCert rowsAt 818 4 (by decide +kernel)
theorem rowsSpan024 : RowSpan rowsOK 807 822 := (RowSpan.join (RowSpan.join rowsB144.checked (RowSpan.join rowsB145.checked rowsB146.checked)) (RowSpan.join rowsB147.checked (RowSpan.join rowsB148.checked rowsB149.checked)))

end A340230.FourCertificate.C1
end

section

namespace A340230.FourCertificate.C1

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB150 : RowCertificate rowsOK 822 830 :=
  FourFront.compactCert rowsAt 822 8 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB151 : RowCertificate rowsOK 830 838 :=
  FourFront.compactCert rowsAt 830 8 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB152 : RowCertificate rowsOK 838 847 :=
  FourFront.compactCert rowsAt 838 9 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB153 : RowCertificate rowsOK 847 848 :=
  FourFront.compactCert rowsAt 847 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB154 : RowCertificate rowsOK 848 856 :=
  FourFront.compactCert rowsAt 848 8 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB155 : RowCertificate rowsOK 856 861 :=
  FourFront.compactCert rowsAt 856 5 (by decide +kernel)
theorem rowsSpan025 : RowSpan rowsOK 822 861 := (RowSpan.join (RowSpan.join rowsB150.checked (RowSpan.join rowsB151.checked rowsB152.checked)) (RowSpan.join rowsB153.checked (RowSpan.join rowsB154.checked rowsB155.checked)))

end A340230.FourCertificate.C1
end

section

namespace A340230.FourCertificate.C1

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB156 : RowCertificate rowsOK 861 872 :=
  FourFront.compactCert rowsAt 861 11 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB157 : RowCertificate rowsOK 872 883 :=
  FourFront.compactCert rowsAt 872 11 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB158 : RowCertificate rowsOK 883 888 :=
  FourFront.compactCert rowsAt 883 5 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB159 : RowCertificate rowsOK 888 889 :=
  FourFront.compactCert rowsAt 888 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB160 : RowCertificate rowsOK 889 898 :=
  FourFront.compactCert rowsAt 889 9 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB161 : RowCertificate rowsOK 898 904 :=
  FourFront.compactCert rowsAt 898 6 (by decide +kernel)
theorem rowsSpan026 : RowSpan rowsOK 861 904 := (RowSpan.join (RowSpan.join rowsB156.checked (RowSpan.join rowsB157.checked rowsB158.checked)) (RowSpan.join rowsB159.checked (RowSpan.join rowsB160.checked rowsB161.checked)))

end A340230.FourCertificate.C1
end

section

namespace A340230.FourCertificate.C1

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB162 : RowCertificate rowsOK 904 911 :=
  FourFront.compactCert rowsAt 904 7 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB163 : RowCertificate rowsOK 911 912 :=
  FourFront.compactCert rowsAt 911 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB164 : RowCertificate rowsOK 912 917 :=
  FourFront.compactCert rowsAt 912 5 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB165 : RowCertificate rowsOK 917 918 :=
  FourFront.compactCert rowsAt 917 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB166 : RowCertificate rowsOK 918 921 :=
  FourFront.compactCert rowsAt 918 3 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB167 : RowCertificate rowsOK 921 925 :=
  FourFront.compactCert rowsAt 921 4 (by decide +kernel)
theorem rowsSpan027 : RowSpan rowsOK 904 925 := (RowSpan.join (RowSpan.join rowsB162.checked (RowSpan.join rowsB163.checked rowsB164.checked)) (RowSpan.join rowsB165.checked (RowSpan.join rowsB166.checked rowsB167.checked)))

end A340230.FourCertificate.C1
end

section

namespace A340230.FourCertificate.C1

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB168 : RowCertificate rowsOK 925 926 :=
  FourFront.compactCert rowsAt 925 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB169 : RowCertificate rowsOK 926 932 :=
  FourFront.compactCert rowsAt 926 6 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB170 : RowCertificate rowsOK 932 935 :=
  FourFront.compactCert rowsAt 932 3 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB171 : RowCertificate rowsOK 935 946 :=
  FourFront.compactCert rowsAt 935 11 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB172 : RowCertificate rowsOK 946 947 :=
  FourFront.compactCert rowsAt 946 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB173 : RowCertificate rowsOK 947 952 :=
  FourFront.compactCert rowsAt 947 5 (by decide +kernel)
theorem rowsSpan028 : RowSpan rowsOK 925 952 := (RowSpan.join (RowSpan.join rowsB168.checked (RowSpan.join rowsB169.checked rowsB170.checked)) (RowSpan.join rowsB171.checked (RowSpan.join rowsB172.checked rowsB173.checked)))

end A340230.FourCertificate.C1
end

section

namespace A340230.FourCertificate.C1

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB174 : RowCertificate rowsOK 952 953 :=
  FourFront.compactCert rowsAt 952 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB175 : RowCertificate rowsOK 953 954 :=
  FourFront.compactCert rowsAt 953 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB176 : RowCertificate rowsOK 954 955 :=
  FourFront.compactCert rowsAt 954 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB177 : RowCertificate rowsOK 955 963 :=
  FourFront.compactCert rowsAt 955 8 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB178 : RowCertificate rowsOK 963 972 :=
  FourFront.compactCert rowsAt 963 9 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB179 : RowCertificate rowsOK 972 979 :=
  FourFront.compactCert rowsAt 972 7 (by decide +kernel)
theorem rowsSpan029 : RowSpan rowsOK 952 979 := (RowSpan.join (RowSpan.join rowsB174.checked (RowSpan.join rowsB175.checked rowsB176.checked)) (RowSpan.join rowsB177.checked (RowSpan.join rowsB178.checked rowsB179.checked)))

end A340230.FourCertificate.C1
end

section

namespace A340230.FourCertificate.C1

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB180 : RowCertificate rowsOK 979 988 :=
  FourFront.compactCert rowsAt 979 9 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB181 : RowCertificate rowsOK 988 990 :=
  FourFront.compactCert rowsAt 988 2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB182 : RowCertificate rowsOK 990 996 :=
  FourFront.compactCert rowsAt 990 6 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB183 : RowCertificate rowsOK 996 997 :=
  FourFront.compactCert rowsAt 996 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB184 : RowCertificate rowsOK 997 998 :=
  FourFront.compactCert rowsAt 997 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB185 : RowCertificate rowsOK 998 1003 :=
  FourFront.compactCert rowsAt 998 5 (by decide +kernel)
theorem rowsSpan030 : RowSpan rowsOK 979 1003 := (RowSpan.join (RowSpan.join rowsB180.checked (RowSpan.join rowsB181.checked rowsB182.checked)) (RowSpan.join rowsB183.checked (RowSpan.join rowsB184.checked rowsB185.checked)))

end A340230.FourCertificate.C1
end

section

namespace A340230.FourCertificate.C1

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB186 : RowCertificate rowsOK 1003 1004 :=
  FourFront.compactCert rowsAt 1003 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB187 : RowCertificate rowsOK 1004 1006 :=
  FourFront.compactCert rowsAt 1004 2 (by decide +kernel)
theorem rowsSpan031 : RowSpan rowsOK 1003 1006 := (RowSpan.join rowsB186.checked rowsB187.checked)

end A340230.FourCertificate.C1
end

section

namespace A340230.FourCertificate.C1

open PrimePower

private theorem rowsAll : RowSpan rowsOK 0 1006 := (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rowsSpan000 rowsSpan001) (RowSpan.join rowsSpan002 rowsSpan003)) (RowSpan.join (RowSpan.join rowsSpan004 rowsSpan005) (RowSpan.join rowsSpan006 rowsSpan007))) (RowSpan.join (RowSpan.join (RowSpan.join rowsSpan008 rowsSpan009) (RowSpan.join rowsSpan010 rowsSpan011)) (RowSpan.join (RowSpan.join rowsSpan012 rowsSpan013) (RowSpan.join rowsSpan014 rowsSpan015)))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rowsSpan016 rowsSpan017) (RowSpan.join rowsSpan018 rowsSpan019)) (RowSpan.join (RowSpan.join rowsSpan020 rowsSpan021) (RowSpan.join rowsSpan022 rowsSpan023))) (RowSpan.join (RowSpan.join (RowSpan.join rowsSpan024 rowsSpan025) (RowSpan.join rowsSpan026 rowsSpan027)) (RowSpan.join (RowSpan.join rowsSpan028 rowsSpan029) (RowSpan.join rowsSpan030 rowsSpan031)))))
theorem rowsKnown_sound : ∀ d t lo b, rowsKnown d t lo b=true → FourFast.tree FourFast.empty d t lo b=true :=
  FourFront.hit_sound rowsAt rowsIx 1006 rowsAll
theorem baseKnown_sound (d t lo b : ℕ) (h : baseKnown d t lo b=true) : FourFast.tree FourFast.empty d t lo b=true := by
  rw [baseKnown,Bool.or_eq_true] at h
  exact h.elim (rowsKnown_sound d t lo b) (prefix_sound d t lo b)

end A340230.FourCertificate.C1
end

section

namespace A340230.FourCertificate.C1

open PrimePower

private def midAtPart0 : Array ℕ := #[0x540040407, 0x840060407, 0x2940060206, 0x30c0070206, 0x10140040207, 0x15540070105, 0x1be40090105, 0x1f2c00a0105, 0x29040040106, 0x40740060106, 0x4c2c0070106, 0x50640040106, 0xea9c0070084, 0x132cc0090084, 0x156e400a0084, 0x19f1400c0084]
def midAt (i : ℕ) : ℕ :=
  midAtPart0[i%32]?.getD 0
def midIx (b : ℕ) : ℕ :=
  (if b<2625 then (if b<1029 then (if b<165 then (if b<33 then 0 else 1) else (if b<195 then 2 else 3)) else (if b<1785 then (if b<1365 then 4 else 5) else (if b<1995 then 6 else 7))) else (if b<15015 then (if b<4875 then (if b<4125 then 8 else 9) else (if b<5145 then 10 else 11)) else (if b<21945 then (if b<19635 then 12 else 13) else (if b<26565 then 14 else 15))))
def midOK (i : ℕ) := FourFast.tree baseKnown ((midAt i)%16) ((midAt i)/16%2048) ((midAt i)/32768%32768) ((midAt i)/1073741824)
def midKnown := FourFront.hit midAt midIx 16
def stackKnown (d t lo b : ℕ) := midKnown d t lo b || baseKnown d t lo b

end A340230.FourCertificate.C1
end

section

namespace A340230.FourCertificate.C1

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def midB000 : RowCertificate midOK 0 1 :=
  ⟨rowBlock_sound midOK 1 0 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def midB001 : RowCertificate midOK 1 2 :=
  ⟨rowBlock_sound midOK 1 1 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def midB002 : RowCertificate midOK 2 3 :=
  ⟨rowBlock_sound midOK 1 2 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def midB003 : RowCertificate midOK 3 4 :=
  ⟨rowBlock_sound midOK 1 3 (by decide +kernel)⟩
theorem midSpan000 : RowSpan midOK 0 4 := (RowSpan.join (RowSpan.join midB000.checked midB001.checked) (RowSpan.join midB002.checked midB003.checked))

end A340230.FourCertificate.C1
end

section

namespace A340230.FourCertificate.C1

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def midB004 : RowCertificate midOK 4 5 :=
  ⟨rowBlock_sound midOK 1 4 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def midB005 : RowCertificate midOK 5 6 :=
  ⟨rowBlock_sound midOK 1 5 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def midB006 : RowCertificate midOK 6 7 :=
  ⟨rowBlock_sound midOK 1 6 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def midB007 : RowCertificate midOK 7 8 :=
  ⟨rowBlock_sound midOK 1 7 (by decide +kernel)⟩
theorem midSpan001 : RowSpan midOK 4 8 := (RowSpan.join (RowSpan.join midB004.checked midB005.checked) (RowSpan.join midB006.checked midB007.checked))

end A340230.FourCertificate.C1
end

section

namespace A340230.FourCertificate.C1

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def midB008 : RowCertificate midOK 8 9 :=
  ⟨rowBlock_sound midOK 1 8 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def midB009 : RowCertificate midOK 9 10 :=
  ⟨rowBlock_sound midOK 1 9 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def midB010 : RowCertificate midOK 10 11 :=
  ⟨rowBlock_sound midOK 1 10 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def midB011 : RowCertificate midOK 11 12 :=
  ⟨rowBlock_sound midOK 1 11 (by decide +kernel)⟩
theorem midSpan002 : RowSpan midOK 8 12 := (RowSpan.join (RowSpan.join midB008.checked midB009.checked) (RowSpan.join midB010.checked midB011.checked))

end A340230.FourCertificate.C1
end

section

namespace A340230.FourCertificate.C1

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def midB012 : RowCertificate midOK 12 13 :=
  ⟨rowBlock_sound midOK 1 12 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def midB013 : RowCertificate midOK 13 14 :=
  ⟨rowBlock_sound midOK 1 13 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def midB014 : RowCertificate midOK 14 15 :=
  ⟨rowBlock_sound midOK 1 14 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def midB015 : RowCertificate midOK 15 16 :=
  ⟨rowBlock_sound midOK 1 15 (by decide +kernel)⟩
theorem midSpan003 : RowSpan midOK 12 16 := (RowSpan.join (RowSpan.join midB012.checked midB013.checked) (RowSpan.join midB014.checked midB015.checked))

end A340230.FourCertificate.C1
end

section

namespace A340230.FourCertificate.C1

open PrimePower

private theorem midAll : RowSpan midOK 0 16 := (RowSpan.join (RowSpan.join midSpan000 midSpan001) (RowSpan.join midSpan002 midSpan003))
theorem midKnown_sound : ∀ d t lo b, midKnown d t lo b=true → FourFast.tree FourFast.empty d t lo b=true :=
  FourFront.hit_sound midAt midIx 16 (fun i a h => FourFast.expand baseKnown baseKnown_sound _ _ _ _ (midAll i a h))
theorem stackKnown_sound (d t lo b : ℕ) (h : stackKnown d t lo b=true) : FourFast.tree FourFast.empty d t lo b=true := by
  rw [stackKnown,Bool.or_eq_true] at h
  exact h.elim (midKnown_sound d t lo b) (baseKnown_sound d t lo b)

end A340230.FourCertificate.C1
end

section

namespace A340230.FourCertificate.C1

open PrimePower

private def headAtPart0 : Array ℕ := #[0xc0020808]
def headAt (i : ℕ) : ℕ :=
  headAtPart0[i%32]?.getD 0
def headIx (_b : ℕ) : ℕ :=
  0
def headOK (i : ℕ) := FourFast.tree stackKnown ((headAt i)%16) ((headAt i)/16%2048) ((headAt i)/32768%32768) ((headAt i)/1073741824)
def headKnown := FourFront.hit headAt headIx 1

end A340230.FourCertificate.C1
end

section

namespace A340230.FourCertificate.C1

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def headB000 : RowCertificate headOK 0 1 :=
  ⟨rowBlock_sound headOK 1 0 (by decide +kernel)⟩
theorem headSpan000 : RowSpan headOK 0 1 := headB000.checked

end A340230.FourCertificate.C1
end

section

namespace A340230.FourCertificate.C1

open PrimePower

private theorem headAll : RowSpan headOK 0 1 := headSpan000
theorem headKnown_sound : ∀ d t lo b, headKnown d t lo b=true → FourFast.tree FourFast.empty d t lo b=true :=
  FourFront.hit_sound headAt headIx 1 (fun i a h => FourFast.expand stackKnown stackKnown_sound _ _ _ _ (headAll i a h))
theorem head3 : FourFast.tree FourFast.empty 8 128 4 3=true :=
  headKnown_sound _ _ _ _ (by decide +kernel)

end A340230.FourCertificate.C1
end


namespace A340230.FourPackaging

open OMA.S_oeis_a340230

private theorem common {m : ℕ} (small : m < 213536830501) (r : m % 8 = 5)
    (k : m.divisors.card = 4) (g : Good 7 m) :
    (m + 6).divisors.card = 256 ∧ FourTree.admitted (m + 6) = true ∧
      FourTree.reject (m + 6) = false ∧ m + 6 ≤ FourTree.bound := by
  have h : ∀ i < 7, (m + i).divisors.card = 2^i * 4 := by
    intro i hi
    simpa only [k] using g i hi
  refine ⟨by simpa using h 6 (by decide), ?_, FourTree.reject_false (by omega) r h, ?_⟩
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
  change FourTree.reject (m+6) = true at no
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
theorem OMA.solution : OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro m he hm r k g
  by_contra! small
  exact A340230.FourPackaging.three_once small r k g he A340230.FourCertificate.C1.head3
