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
  if n<1536 then (0x420c400108310518700108310518720928b00108310518720928b00108310500108300100108300100108310518720900108310518720928b00108310500100108300108310518700108310500108300100108300108310518720928b30d00108310518720900108310518720928b30d38f41100108310518700108310500108310500108310518720928b30d38f41149351559761969b71d79f82100108310500100108310518720928b00108300100108300108310500100108310500108300100108310518720928b30d38f41100108310518720900108310518720928b00108310500100108310500108310500108300108310518720928b00108310518700108310500108310500108310518720900108310518700108310518720900100108310518720928b30d38f41149351500108310500108310500108310518700108310500108310500108300100108300108310518720928b30d38f41100108310500100108310518720900100108310518720900108310500100108310518720900100108310500108300108310518720928b00108310500108310518700108310500108310500108300108310518720928b30d00108310500108310500108300108310518700108310518720900108310518700108300108310518720928b30d38f41149300108300100108300108310518720928b30d00108300100108300108310518720928b30d00108310518720900100108300100108310518720900100108310518720928b00108310518720900108310518720928b30d00108300108310518700108300108310500108310518700108300108310500108310500108310518700108310518720900108310518700108310518720900108310518700108310500108300108310518720928b00100108310500108310500108300100108310518720900108310518720928b00100108300108310500108310500100108310500108310500108310518720900108310500100108310500108310500108310518720900108310500108310518720928b30d38f41100100108310518720928b00108310500108300108310518700108300108310518700108310518720928b00108300100108300108310518700108310500108300108310500100108310518720900100108310518720900108310518700108300108310518700108310500108300108310500108310500108310518700108310500108300100108310518720900108310500108310518720928b30d00108300100108300108310518720928b30d00108310518720900100108300108310500100108310500108310500108310500108310518720900100108310500108300100108300108310518720928b00108310518720928b00100108300100108310518720900100108310500108310500108300108310500108310500100108310518720900100108310500108300108310518720928b30d001083001001083001001083001083105187001083105001083001083105001001083001083105001001083105001083105001083001001083001083105001001083105001083001001083001001083001001000042 >>> (6*n))%64 else 0

private def linked (n : ℕ) : Bool :=
  gap n == 0 || (!PrimeFilter.possiblePrime n && gap n == gap (n+1)+1)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem table : RowSpan linked 0 1536 :=
  rowBlock_sound _ 1536 0 (by decide +kernel)

private theorem gap_step {n : ℕ} (h : 0<gap n) : PrimeFilter.possiblePrime n=false ∧ gap n=gap (n+1)+1 := by
  have low : n<1536 := by by_contra! hx; simp [gap,not_lt.mpr hx] at h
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
namespace A340230.Gate64

open ExactEnumeration

/-- The primes below 281 and their largest powers below 385. -/
def small : ℕ := 0x91e4ae8ce14903e8cd93b38ce759a5325611594f4e9b5eb93ef1140b93f096d336d0880f5d108c422ddd60f5e533d6
def powers : ℕ := 0x4dd72537567054ae7e96a2e3eb58967591876bf8f7b1b78a6f11bd7865e7f90213b8276ee1f7d5ac9b92c7fb35e243aa3f72f700
def mask : ℕ := powers*small

private theorem covered : ∀ p : Fin 281, p.val.Prime → p.val ∣ small := by decide +kernel
private theorem enough : ∀ x : Fin 385, x.val ∣ mask → x.val ∣ powers := by decide +kernel
private theorem primes : ∀ p : Fin 385, p.val.Prime → p.val ∣ mask → p.val < 281 := by decide +kernel

theorem lower {n t : ℕ} (hn : 0 < n) (count : n.divisors.card=t)
    (short : n.gcd mask < 385) :
    (n.gcd mask).divisors.card ∣ t ∧
    (n.gcd mask) * 281^(needed (t/(n.gcd mask).divisors.card)) ≤ n := by
  let g := n.gcd mask
  let r := n / g
  have dg : g ∣ n := Nat.gcd_dvd_left _ _
  have mg : g ∣ mask := Nat.gcd_dvd_right _ _
  have decomp : g*r=n := Nat.mul_div_cancel' dg
  have gn : 0<g := Nat.pos_of_dvd_of_pos dg hn
  have rn : r≠0 := by intro h; simp [h] at decomp; omega
  have rough (p : ℕ) (prime : p.Prime) (pr : p∣r) : 281≤p := by
    by_contra! h
    have dm : g*p ∣ mask := mul_dvd_mul (enough ⟨g,short⟩ mg) (covered ⟨p,h⟩ prime)
    have dn : g*p ∣ n := decomp ▸ mul_dvd_mul_left g pr
    have le := Nat.le_of_dvd gn (Nat.dvd_gcd dn dm)
    have gt := Nat.mul_lt_mul_of_pos_left prime.one_lt gn
    omega
  have co : g.Coprime r := by
    change g.gcd r = 1
    by_contra bad
    let p := (g.gcd r).minFac
    have hp := Nat.minFac_prime bad
    have pg : p ∣ g := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left g r)
    have pr : p ∣ r := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right g r)
    have hi := Nat.le_of_dvd gn pg
    exact (not_lt.mpr (rough p hp pr)) (primes ⟨p,lt_of_le_of_lt hi short⟩ hp (pg.trans mg))
  have num : g.divisors.card*r.divisors.card=t := by rw [←co.card_divisors_mul,decomp,count]
  have pos : 0<g.divisors.card := by exact Finset.card_pos.mpr ⟨1,by simp [gn.ne']⟩
  have eq : t/g.divisors.card=r.divisors.card := by rw [←num,Nat.mul_div_cancel_left _ pos]
  have chain := divisorChain_of_pos r 281 rn rough
  have lo := chain.rough_power (by decide) (needed_bound r.divisors.card)
  refine ⟨⟨_,num.symm⟩,?_⟩
  change g*281^(needed (t/g.divisors.card))≤n
  rw [eq,←decomp]
  exact Nat.mul_le_mul_left g lo

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem oddBound : ∀ x : Fin 385, x.val%2=1 → x.val%3≠0 →
    x.val.divisors.card ∣ 64 → 213536830506 < x.val*281^(needed (64/x.val.divisors.card)) := by
  decide +kernel

theorem cutoff (n : ℕ) (ub : n≤213536830506) (odd : n%2=1) (nt : n%3≠0)
    (count : n.divisors.card=64) : ¬ n.gcd mask < 385 := by
  let g := n.gcd mask
  have dg : g∣n := Nat.gcd_dvd_left _ _
  have g2 : g%2=1 := by
    by_contra h
    have := (show 2∣g by omega).trans dg
    omega
  have g3 : g%3≠0 := by
    intro h
    have := (Nat.dvd_of_mod_eq_zero h).trans dg
    omega
  intro h
  obtain ⟨div,lb⟩ := lower (by omega) count h
  exact (not_lt.mpr (lb.trans ub)) (oddBound ⟨g,h⟩ g2 g3 div)

def reject (q : ℕ) : Bool :=
  decide ((q-2).gcd mask < 385) || decide (((q-1)/2).gcd mask < 385)

theorem passes {m : ℕ} (small : m<213536830501) (r : m%8=5) (hd : 3∣m+6)
    (counts : ∀ i<7, (m+i).divisors.card=2^i*4) : reject (m+6)=false := by
  let u := (m+5)/2
  have h2u : 2*u=m+5 := by dsimp [u]; omega
  have co : Nat.Coprime 2 u := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have mult := co.card_divisors_mul
  rw [h2u, counts 5 (by decide), show (2:ℕ).divisors.card=2 by decide] at mult
  have first := cutoff (m+4) (by omega) (by omega) (by omega) (counts 4 (by decide))
  have second := cutoff u (by omega) (by omega) (by omega) (by omega)
  unfold reject
  rw [show m+6-2=m+4 by omega,show (m+6-1)/2=u by omega]
  simp [first,second]

end A340230.Gate64

namespace A340230.FourHigh

/-- For a multiple-of-three anchor, the initial semiprime has known factor three.
    If the anchor also contains five, the next odd semiprime has known factor five.
    A single gcd thus checks all small trial divisors of their prime complements. -/
def reject (q : ℕ) : Bool :=
  Gate64.reject q ||
  ((q-6)/3).gcd PrimeFilter.smallMask != 1 ||
  ((q%5 == 0 && ((q-5)/10).gcd PrimeFilter.trialMask != 1) ||
  (!FourCompactGate.possible ((q-1)/2) ||
  (!FourCompactGate.possible (q-2) || FourTree.reject q)))

set_option maxRecDepth 4096 in
private theorem small : PrimeFilter.smallMask ∣ (997:ℕ).factorial := by decide +kernel

private theorem trial : PrimeFilter.trialMask ∣ (167:ℕ).factorial := by decide +kernel

theorem reject_false {m : ℕ} (hs : m<213536830501) (hm : 0 < m) (r : m%8=5) (hd : 3∣m+6)
    (counts : ∀ i<7, (m+i).divisors.card=2^i*4) : reject (m+6)=false := by
  obtain ⟨_, h0, h1⟩ := FourStart.first_two counts
  have h6 : (m+6).divisors.card = 256 := counts 6 (by decide)
  have chain := divisorChain_of_pos (m+6) 3 (by omega) (by
    intro p hp dv
    have hp2 := hp.two_le
    by_contra! h
    have he : p=2 := by omega
    subst p
    omega)
  rw [h6] at chain
  have lb : 6561 ≤ m+6 := chain.rough_power (by decide) (ExactEnumeration.needed_bound 256)
  have hh := FourStart.four_at_prime Nat.prime_three (by omega) (by omega) h0
  have hp : (m/3).Prime := hh.resolve_left (by norm_num; omega)
  have h3 : (m/3).gcd PrimeFilter.smallMask = 1 := hp.coprime_iff_not_dvd.mpr (fun dv => by
    have le := hp.dvd_factorial.mp (dv.trans small)
    omega)
  have h5 : ((m+6)%5 == 0 && ((m+6-5)/10).gcd PrimeFilter.trialMask != 1) = false := by
    by_cases h : (m+6)%5=0
    · have sh := FourStart.four_at_prime (by decide : Nat.Prime 5) (by omega) (by omega) h1
      have pr : ((m+6-5)/10).Prime := by
        rw [show (m+6-5)/10=((m+1)/2)/5 by omega]
        exact sh.resolve_left (by norm_num; omega)
      have co : ((m+6-5)/10).gcd PrimeFilter.trialMask = 1 := pr.coprime_iff_not_dvd.mpr (fun dv => by
        have le := pr.dvd_factorial.mp (dv.trans trial)
        omega)
      rw [co]
      simp
    · simp [h]
  have fail := FourTree.reject_false hm r counts
  have gates := fail
  simp only [FourTree.reject,Bool.or_eq_false_iff] at gates
  simp only [reject,Gate64.passes hs r hd counts,h5,Nat.add_sub_cancel,h3,bne_self_eq_false,FourCompactGate.possible_eq,fail,
    Bool.false_or, Bool.or_false]
  simp only [Bool.or_eq_false_iff]
  tauto

end A340230.FourHigh
namespace A340230.LastFour

open FourHigh (reject)
open PrimePower

def ranks (r : ℕ) : ℕ := (if r<9 then (if r<5 then (if r<3 then 0x4f69ed3da7acf59eb3d67acf59eb3d67a4f49e93ce79cf39e73ca794f29e33c678cf09e13c2784f09df3be77cef9dd3ba774ed9db3b676ced9d93b2764ec9d93b275ceb9d73ae75ceb9d73aa754ea9d53aa754ea9d53aa754ea9d53aa754ea9d53aa74ce99d33a674ce99d13a2744e89d13a2744e89d13a273ce79cf39e73ce79cf39e73ce69cd396724e49c938e71ce29c538a714e29c538a714e29c338670ce19c3386704e09c137e6f4de9bd3766ecdd9bb3766ecdd9bb3766ecdd9b936e6dcdb9b736e6d4d99b33666ccd99b33666ccd89af35e6bcd79af35e6bcd79af35a6b4d69ad35a6acd49a935269cd39a734e69cd39a734e694d29a534668cd19a334668cd09a1342684cf99f33e67ccf99d33a674ce99b33666ccd99b33265ccb99532a654ca99532a654c999332664cc999332664cc999332664cc999332664cc9993322644c798d31a634c698d316624c4989312624c498730e61cc298530a614c298530a614c298530a614c2985306604c0981302604c097f2fe5fcbe97d2fa5f4be97b2f65ecbc9792f25e4bc9792f25e4bc9772ea5d4ba9732e65ccb99732e25c4b89712e25c4b796f2de5b4b696d2d65acb596b2d65acb59692d25a4b49692ce59cb39672ce59cb29652ca594b29652ca58cb19612c2584af95f2be574ad95b2b656cad9592ae55cab9552aa554aa9552aa554aa9552aa554aa9532a6544a794f29e53ca794f29e53ca794f29e534a694d29652ca594b29652ca4949292524a394728e514a294528650ca0941282504a0941282504a0941282504a0941282504a09412824fc9f93f27a4f49d93b2764ec9c9392724e49c93926e4dc9b93526a4d49a93526a4cc999312624c4989312624c49792f25a4b49692d2564ac9592b2564a49392724e49c9392724a4949292524a48c9192324648c919232424849091f23e47c8f91f23a4748e91b23646c8d9192324648c9192324648c9192324648c9192324648c91922e4548a91522a4548a91522a4548a91522a44c8991322644c899132264448891121e43c8790f21e43c8790d21a4348690d21a4348690b21642c8590921242484909212424849092124248390520a41482905206404808ff1fa3f47e8fd1fa3f47d8fb1f63ec7d8f91ee3dc7b8f71ee3d47a8f51ea3cc798f31e23c4788f11e23c4778ef1de3bc778ed1da3b4768ed1da3ac748e91ce39c738e51ca394728e31c638c708e11c2384708e11c23846f8df1be3746e8dd1ba36c6d8db1b636c6c8d71ae35c6b8d71aa34c698d31a2344688d11a2344678cf19e33c678cd19a334668cd19a334658cb196324648c718e31c638c718e31c638c718e314628c518a314618c3186304608c11822fc5f8bf17a2f45e8bd17a2f45e8bd1762ec5d8bb1722e45b8b716e2d45a8b51662cc598b31662cc598b31662cc598b31622bc578af15e2bc578ad15a2b4558ab1562a4548a914e29c538a714e294518a314628c518a314628c508a1142284508a113e27c4f89f13e27c4f89f13e27c4f89f13a2744e89d13a2744e89d13a2744e89d13626c4d8991322644b89512a2544a89512a24c4989312624c4889112223c4788f11e2344688b1122244488710e21c4388710e21c4388710e21c4288510a2144188310620c4188310620c4188310620c408810fe1fc3f87d0fa1f43e87d0fa1f43e87d0fa1f43e87d0fa1f43e87d0fa1f43e87d0fa1f43e87b0f61ec3c8790f21dc3b8770ea1cc398730e61cc3886f0de1bc3786f0de1bc3786f0da1b43686b0d61a4348690d21a4348670ce19c338670ce19c338670ce19c338670ca194328650ca194318630c6184308610c21842f85f0be17c2f85f0ba1742e85d0ba1742e85d0ba1742e85d0b616c2d85b0b21642c8570ae15c2a8550a614c298530a614c298530a614c298530a6144288510a21442784f09e1342684d09a12c2584b09612c2584b09612c2584b09211c2384708e11c2384508a11421843082104208410821042083f07e0fc1f83f07a0ec1d83b0760ec1d8390720e41b83706e0dc1b83706e0dc1a83506a0cc188310620c4188310620c4188310620bc1782f05e0bc1782f05a0b41582b0560a41382704e09c1382704a0941282504a08c1182304608c1182304608c108210420840f81f03e07c0f81d03a0740e81d03a06c0d81b0360640c81702e05c0b81702e05c0b81702e05c0b81702a0540a8130260440780f01a0340680d01602c0580b0160240480901201c0380500a0140280300600c0180300600c0180300200400801002003ff7feffdffbff7feff9ff3fe7faff5febfd7faff5febfd7faff5febfc7f6fedfd3fa7f4fe9fd3fa7f4fe5fcbf97f0fe1fbbf67ecfd9fb3f67ecfd9fb3f57e8fd1fa3f47e8fcdf9bf37e6fcdf9bf27e4fc9f93f27e4fc9f93f27e4fc5f8bf07defbdf7bef7defbdf7bef7defb9f73ed7dafb5f63ec7d8fb1f63ec7d8fb1f63ec7d8fb1f63eb7d6fadf53ea7d2fa5f4be97d0fa1f43e77cef9df33e67caf95f2be57caf95f23e37c6f8df1be37c6f8df1be27c4f89f0be17c2f81efbdf7bef7defbde7baf75eebdd7baf71ee3dc7b6f6dedbdb7b6f6dedbda7b4f69ecbd97b2f65ecbd87b0f61ec3d87b0f61ebbd77aef5debbd67acf59eb3d67acf59eabd57aaf55eabd47a8f51ea3d47a8f51ea3d47a8f4de9bd37a4f49e93d27a4f45e8bd17a2f41e83d07a0f41e83d07a0f41e7bcf79ef3de7bcf79ef3de7bcf79ef39e73ce79cf35e6bcc798f31e63cc798f31e63cc796f2de5bca794f29e53ca794f29e4bc9792f21e43c778ef1de3bc778ef19e33c678cf19e33c678af15e23c4788f11e23c4788f11e23c4788f11e23c4788f11e23c4786f0de1bc2784f09e0bc1782f05e03c0780f01e03c077eefddfbbf77eefddf3be77cef5debbc776eedddbbb776eedddbbb776ee9dd3ba774ee9dd3ba774ee9dd3ba774ee9dd3ba774ee9dd3ba774ee9dcbb9772ee5dcbb9772ee5dc3b8770ee1dc3b8770edddbbb776eedddb3b676ced9db3b676ced9db3b576aed5dabb4768ecdd9bb3766ecdd9bb3764ec9d8bb1762ec1d83b0760ec1d83af75ceb9d73ae75ceb9d73ae75aeb1d63ac758eb1d5baa754ea9d53aa752ea1d43a8750ea1d43a8750e9dd33a674ce99d33a674ce99d33a674ce95d2ba574ae95d2ba574ae95d2ba574ae95d2ba574ae95d2ba5748e91d23a3746e89d0ba1742e81d03a0740e81cfb9f73ee7dcf39e73ae75ceb9d738e71cdb9b736e6dcdb9b736e69cd39a734e69ccb98730e61cc39872ee5dcbb9772ce59cb39672ce59cb39672ce59cb39572ae55cab94728e51ca394726e49c9392724e49c9391722e45c8b91722e45c8b90720e41c7b8f71ee3dc7b8f71ee3dc7b8f71ce39c6b8d71ae31c638c718e2dc5b8b716e2dc538a714e29c538a712e25c4b89712e25c4b89712e21c3b8770ce19c338570ae15c2b84708e11c2384708e11c2384708e11c2384708e0dc1382704e09c1382704e09c1381702e05c0b81700e01c03806fedfdbfb7f6fedfdbf37e6fcdf9bf37d6fadf5beb7d6fadf1bdb7b6f6dedbdb7b6f6dedbd3796f2de5bcb796f2de5bcb796f2de5bcb796f2de5bcb796f2de1bc3786f0de1bc3786f0de1bc3786f0de1bc3786eedddbbb766ecdd5ba3746e8dd1ba3746e8dd1ba3746e8dd1ba3746e8dd1ba3736e6dcdb9b726e4dc9b93726e4dc9b93726e4dc9b8b716e2dc5b83706e0dbdb7b6f6dedbdb736e6dcdb9b736e6dcdb5b6b6d6dadb5b636c6d8dadb536a6d2da5b4b686ced9db3b676ced99b33666ccd99b33666ccd99b33666ccd99b33666ccd95b2b656cad95b2b656cad91b23646c8d8db1b636c6d8db13626c4d89b13626c4d85b0b616c2d85b0b616c2d85b0b616c0d81b03606c0d81b035f6bed7dafb5f6bed7dafb5e6bcd79af35e6bcd79aeb5d6b8d6dadb5a6b2d65acb596b2d61abb576aed5dabb566aad55aab546a8d51aa3546a6d4da9b536a6d4da9b536a6d4da9b536a6d4da9b536a6d4da9b526a4d49a8b516a2d45a8b516a2d45a8b516a2d45a835069ed3da7b4e69cd39a734e69cd39a734e69cd35a6b4c698d31a5b4a694d29a534a692d25a4b49692d25a4b49692d25a4b49690d21a4348690d21a4348690d21a3b4768ed19a334668cd19a334668cd19a334668ad11a2343684d09a0b41682d05a0340680cfd9fb3e67acf59eb3d67acf19e33c676ced9db3b674ce99cb38670ce19bb3766ccd99b33666ccd99b33566acd59ab3566acd19a334668cd19a334668cd199b33664cc999332664cc998b31662cc198330660cc198330660cc198330660cc198330660cbd97b2f65ccb996b2c658cb19632c658cb19632b656cad95b2b656cad95b2b654ca594b28650ca19432764ec9d93b2764cc999332564ac9592b2564ac9592b2564ac9192324646c8d91b23646c8991322642c8590b21642c8590b20640c7d8fb1f63ec7d8fb1f63cc798f31e63cc798f31e63ac718e31b636c6d8db1a634c698d31a634c658cb19630c618c318630c618c318630c618c31762ec5d8b31662cc598b31662cc598b31662cc598ab1562ac5189b13626c4d89b12622c4588b10620c3d87b0f61cc398730d61ac3586b0d61ac3586b0d618c318630c618c3185b0b616c2d85b0b616c298530a614c2984b08610c2184308610c1d83b0760ec1d83b0760ec1d8330660ac1582b04606c0d81b03606c0d81302602c0180300600c0180300600c0180300600c01802ff5febfd7faff5febf97eafd5fabf57eafd5fabf57eafd5fabf57eafd5fabf17e2fc5f8bf17e2fc5f8bf17e2fc5f6bed7dafb5f4be97d2f95f2be17baf75eebdd7baf75eebdd7b2f65ecbd97aaf55eabd17a2f35e6bcd79af35e6bcd79af35e6bcd79af35e6bcd792f15e2bc578af15e0bbd77aef5dcbb9772ed5dabb576aed5dabb576aed5d8bb1762ec5d8bad75aeb5d4ba9752ea5d4ba9752ea5d4ba9752ea5d4ba574ae85ceb9d732e65ccb95722e45c8b8d71ae25c4b89712e25c4b89712e25c4b8570ae15c2b8570ae15c2b8570ae15c2b8570ae15c2b8570ae15c2b816fadf5bcb796f2de5bcb796f2de5bcb796eadd5bab756eadd5b8b716dadb5b6b6d6dadb5b6b6d6dadb5b4b696cad95b2b656cad95b0b616c2d85b0b616bad65acb596aad55aab556aad55aab556aad55aab5169ad35a6b4d69ad35a6b4d692d25a4b4968ad15a0b3d67acf59eb3d67acf59eb3966acd59ab31662cc598b31662cc598b2d65acb594b29652ca594b29652c9592b25642c8590b21642c858eb1d63ac758eb19632c658ab1562ac4588b11622c4588b1161ac3586b0d61ac3584b09612c2584b09612c2584b0560ac1580b01602c0580b01602c0580afd5fabf57eafd5f2be57caf95f2be57aaf55eabc576aed5daba574ae95d2ba574ae95d2b9572ae55cab8570ae15c2b856ead95b2b656aad55a2b4568ad15a2b4568acd59ab3566acd59ab2564ac558ab1562ac558ab1562ac5582b0560abd57aaf55cab9572ad55aab556aac558ab155aab554aa9552aa554aa954aa9552aa5542a854ea99532a554aa9552aa554aa95522a4548a91522a4546a8d51aa3546a8d51aa3546a8d51aa3546a8d51aa3546a8d51aa3544a89512a1542a8550aa1542a8550aa1542a8550aa0540a814fa9f53ea7d4fa9f53ea794f29d53aa754ea9d53aa754e29c538a6d4da9a534a694d29a534a694d29a532a654ca99530a614c298530a5d4b29652ca594b29552aa554aa94528a4d49a93526a4949292524a4948a90520a414829051ea3d47a8f51ea3d4728e51ca3546a8d51aa3546a8c518a3145a8b516a2d45a8b514a294528a514a2944a88510a2144288510a2144288510a214428750ea1942a8550aa1142283506a0d41a82504a0941282504a0941281500a0140280500a013fa7f4fe9fd3fa7f4fc9f93ea7d4fa9f13e27c4f89ed3da7b4f49e93d27a4f49e93d27a4f49e93d27a4f29e53ca794f29e53ca794f09dd3ba774ee9dd3b2764ec9d93b2764ea9d13a2734e69cd39a734e69c938a714e29c538a714e29c538a704e09c1382704e09c1382704de9bd3726e4dc9b536a6d4d89b13626c4d69ad35a6a4d49a534a694d29a1342674ce99d33a674ce99d332664cc99532a654ca995322644c8991322644c8991322634c698d31a634c698d31a634c6989312624c498930a604c09812fa5f4be97d2fa5f4be97d2fa5f4be9792f25e4ba9752ea5d4ba9752ea5d4ba9752ea5d4ba9752ea5d4b89712e25c4b89712e25c4b89712e25b4b696d2da5a4b49692d25a4b49692d25a4b49692d25a4b49652ca594b29652ca584b09612c2584b09612ba574ae95d2ba574ae95d2ba564ac9592aa554aa9552aa544a694d29a534a694d29a534a694d29a524a2945282504a093d27a4f49c9392724e49c93926a4c4989312624c4989312624c4989312624b49692d25a4b49692d25a4b49692d2524a4949292524a492921242484909212424849092123a4748e9192324548a91522a4548a91522a4548890d21a4348690d21a43486909212424849092124248290520a404809012024047e8fd1fa3f47e8fd1f23d47a8f51ea3d47a8f51ea3c4768ed1da3b4768ed1da3b4768ed1da3a4728e51ca394728e51ca394708e11c2384708e11c23746e8dd1ba3746e8dd1ba3746e8dd1ba3746e8dd1b23646a8d51aa3546a8d51aa3546a8d51aa354688d11a2334668cd192324648c5182304608c1182304608c11822f45e8bd17a2f45e8b91722e45c8b916a2d45a8b115a2b4568ad15a2b4568ad15a2b4568a91522a4528a1142284508a1142284508a113a2744c89512a2444889111a2344688d112224448891122244288510a2144288510a2144288510a2144288510a204408810fa1f43c8790f21e43c8790f21e43c8750ea1d43a8710e21b43686d0da1a4348690ca194328610c2184308610c2184308610c21843085d0ba1642c8590aa1542a8550aa154288510a2144288510a21442884d09a13424849092114208410820f41e83d07a0f41e83d07a0f41e83d0720d41a83506a0d41882d05a0b41682d0520a4148290520a4148290520941082103a0740e8190320640c8190320640a81502a0540a8150220440881102203404809012024048090120240280500a00400800ff9fe3fc7f8ff1fe3fc7f8ff1fe3fa7f4fe9fd3fa7f4fe1fc3f87f0fe1fc3f87f0fd9fa3f47e4fc9f93f27e4fc9f93f07e0fc1f83f07e0fc1f83ee7dcfb9f63ec7d8fb1f63ec7d4fa9f53ea7d0fa1f43e87d0fa1f43e87d0fa1f43e87d0fa1f33e67ccf99f33e67ccf99f33e67ccf99f33e67ccf91f13e27c4f89f13e27c0f81f03de7bcf79ee3dc7b4f69ed3d87b0f61eb3d67acf59ea3d47a4f41e83d07a0f41e83d07a0f41e73ce79cf39e73ce79cf39e63ca794f29e53ca790f21e43c8790f21e43c678cf19e33c678cf19e33c678cf19e33c4788f09e03c0780ef9df3be77cef9de3bc778ef1de3bc778ee9dd3b8770ee1db3b676ced9da3b4768ed1da3b2764ec9d83b0760ec1d83b0760ec1d83b075ceb9d73ae75ceb1d63ac758eb1d63ac754ea9d53a8750e99d23a4748e91d23a4748e91d13a2744e89d13a2744e81d03a0740e81cf39e73ce71ce39c738e69cd39a734e69cd39a734e61cc39872ce51ca394724e49c9392724e49c9392720e41c838e71ce39c738e71ce39c738e71ce31c638c718e31c638c718e31c538a710e21c438870ce19c338670ce19c338670ce11c2384704e09c1380700e01c0380700df9bf37e6f8df1bd37a6f4de1bc3786f0de1bc3766ecdd9bb3766ecdd1b93726e0dc1b836e6dcdb9b736c6d8db1b536a6d0da1b43666ccd99b33666ccd99b33666ccd99b33666ccd99b33646c8d91b23646c4d89b13626c4d89b13626c4d89b03606bcd79af35e6bcd79af35e6bcd79af35e6b8d71ae35a6b4d69ad3586b0d61ac3586b0d59ab3546a4d49a83506a0d41a734e69cd39a734e69cd39a734e69cd39a734e69cd39a734e69cd39a734e69cd39a634c698d31a634a694d29a5348690d21a434868cd19a3344688d11a2344688d11a1342684d09a1342680d01a0340680cf99f33e67ccf19e33c678cf19e33a674ce19c338670ce19c338670ce19b33666ccd99b336668cd19a334664cc999332664cc999332660cc198330660cc19732c658cb19532a650ca19432664cc999332664cc999332664cc9993326648c9192324648c8991322640c798f31e63cc798f31e63cc798f31e638c718e31a634c698d31a634c698c318630c618c318630c618b31662cc598a314624c4989312620c4188310620c4188310620c418830e61cc398730e61cc318630c614c2184308610c2184308610c1983306608c1182304608c1182304608c0981302604c0180300600c01802fe5fcbf97f2fe5fcbf97f2fe5f8bf17e2fc5f8be97d2fa5f4be97d2fa5f4be97c2f85f0be17c2f85f0be17c2f85f0be17b2f45e8bd17a2f45e4bc9792f05e0bc1782f05e0bc1782f05dcbb1762ec5d8bb1762ea5d4ba9752ea5d0ba1742e85d0ba1742e85d0ba1732e65ccb91722e45c4b89702e05c0b796f2de5bcb796f2de5bcb796f2de5bcb796e2dc5b8b716e2da5b4b696d2da5b4b696c2d85acb516a2d25a4b49692d05a0b41682d05a0b39672ce59cb39662cc598b29642c8590b19632c4588b11622c4588b09612c2584b09612c2580b015f2bc578af15d2ba574ae95d2ba570ae15c2b656cad95b2b6568ac9592b0560ac1572ae55cab9572ae55cab9572ae558ab1552aa554aa9542a8550aa1542a654ca99522a4548a91522a4548a91522a4548a91522a4548a89502a053ca794f29c534a694d29a534a614c298530a614c298530a614c298530a614c298530a614c298530a614c298530a594b29652ca594b296528a514a294528a514a294528a4949292524a4949292524a4949292524a494929051ca394728c518a314528a514a294528a514a294428650ca194328650ca1142284508a1142284508a0941282504a0941280500a014027e4fc9f93f27e4fc9f93f27e4fc9f93e27c4f89f13e27c4f49e93d27a4f49e93d27a4f49e13b2764ec9d13a2724e49c9392724e49c9392724e09c13826e4dc9b93626c4d89b13626c4d89b13626c4d89b13626c4d89a93526a4d09a1342684cc999332664cc999322644c8991322624c4989312604c0981302604c0981302604c09813025e4bc9792f25e4bc9712e25c4b89712e25c4b89692d25a4b49612c2564a8951292524a4941282504a0941282504a09412724e49c9392624c4989312624c4989312624a4949292424848c9192324648c9192324648c9192224448490921240480901202404808f91f23e47c8f91f23e4788f11e23a4748e91d23a4748e91d23a4748e91d23a4748e11b23646c8d91b23646c8d91b23646c8d1192324608b91722e45c8b91722e45c8b91722e4588b11622a4548a9142284508991222444889112222440881102204408811022043c8790f21e4388710d2184308610c2184308610c2184308610c21642c8590b21642c8590b21442885109212424849082104208410821041c8390720e41c8390720e41c8390720e41c8390720e41c8390720e4188310620c4188310620a4148290420840c81903204408811022024048010020040080100200400801001fe3fc7f8fe1fc3f87f0fe1fc3f87f0fd1fa3f47e8fd1fa3f47e8fd1fa3f07e0fb1f43e87c8f91f23e47c8f91f23e07c0f81f03e07b8f71ee3dc7b8f71ec3d47a8f51ea3d47a8f51ea3d47a8f51ea3d47a8f51e83d07a0f41e83d0798f31e63c8790f21e43c8790f21e43c8790f21e43c8790f21e43c8790f21e43c4780f01e03c0780f01de3bc770ee1dc3b4768ed1d83ac758eb1d43a8750ea1d43a8748e91d23a4748e81d03a0740e81d039c738e71ce398730e51ca394728e41c8390718e31c638c718e21c4388708e11c2384708e11c2380700e01be37c6f0de1bc3786f0de1ba3746e8dd1ba3746e0db1b63686c8d91b23646c8d81ae35c6b8d71ae3586a8d51aa3506a0d41a83506a0d41a8350698d31a4348690d21a4348690d21a4344680d01a0340680cf19e33c678ce19c334668cd19a334668cd198330660cb196328650ca192324648c9192324648c9192320640c8190320640c718e31c630c618c318630c618c314628c5188310618c318630c618c3186308610c11803005f8be17c2f85f0be17a2f05e0bc1782f05d8ba1742e85d0ba1742e85d0b91702e05c0b716e2d85b0b616c2d85b0b516a2d45a8b516a2d45a0b41682d05a0b41682d05a0b41682d05a0b41682d05a0b41662cc590b21642c4588b11622c0580b01602c0578af15e2bc570ae15a2b4568ad15a2b4568ac1582b0558ab1562ac558aa1542a8548a81502a0538a714e29c538a614a294528a514a294528a514a294528a4148290520a414828c518a3144284508a1142284508a1142280500a01402805009f13e27c4f89e13c2784f09e13c2784f09e13c2784f09e13c2784f09e13a2744e89d1382704e09c1382704e09c1382704e09c1382704e09b13626c4d89b1362684d09a1342684d09a1342644c0981302604c09712e25c4b89612c2544a0941262484909212424848890120240480901202404809012024048090120240480901202404808f11e23c4788f11e23c4788f11e2384708e11a2344688c1182304608c11622c4588a1142284508a1142244488911222444888110220440881102204408810e21c4388710e21c4308610c2184308610c2144288510a214420841082104208410620841082102204408801001fc3f87f0fe1fc3f87e0fc1f83f07e0fc1f83f07e0fa1f03e07c0f81f03d87b0f61ec3d07a0f41e43c8790f21e43c0780f01e03b8770ee1dc3b8760ec1d83b0750ea1d03a0740e61cc398730e61cc398720e41c4388710e21c4388710e01c03806f0de1b83706e0dc1b43686d0da1b43686c0d81b03606c0d81b03606c0d81b03586b0d61ac3506a0d41a8350690d01a0340680d01a0340680ce19c338670ce19c330660cc194320640c8190320640c618c318620c4188308610c0180300600c01802f85e0bc1782f05e0ba1742e85d0ba1742e85d0ba1702e05c0b81702e05c0b81702e05b0b616c2d85b0b61682d05a0b41682d05a0b41682d05a0b41682d05a0b41682d0590b21642c0580b01602c0570ae15c2b0560ac1582b0560aa1502a0540a614c298530a6148290520a4148290520a4148288500a0140280500a0140280500a01402784e09c1382704e09a1342684c09612c2584b09612c2504a09412424848090120240480901202404808e11c2384608a11422044088110218430861082104208410820841082100200400801002004007e0fc1f83f07e0fc1f03e07a0f41e83d0780f01e03c0780ec1d83b0760ec1d83b0760ec1d83a0740e81d03a0740e41c83806e0dc1b83706e0dc1b03606c0d41a8340660cc190320640c4188310620c4188310620c4180300600c01782f05c0b81702d05a0b41682c0580ac1582b0540a4148290520a4148290520a4148290500a0140280500a01402805009c1382704e09c1382704c0981282404808c118230460881102204408811022044084100200400801002003e07c0f81f03e0780f01e03c0780f01d03a0740e01c0380700d81b03606c0d81a0340680c8190320640c01803005c0b81602a0540a8140280500a0140280500a01402604c0901202404408811020040080100200400800f01e03c0780f01e0380700d01a0340600b01602c0580b01602c0580a0120240400801001c0300600c018030050080100200300600c018030040040080100200400000 else 0x501a01402805009ff3fe7fcfe9fd3fa7f4fe9fb3f67ecfd9fb3f67ecfc9f93f27e4fc9f93f27e4fb9f53ea7d4fa9f53ea7d4fa9f53ea7d4fa9f33e67ccf99f33e27c4f89ef3da7b4f69eb3d67acf59eb3d27a4f49e93d27a4f39e73ce79cf29e53c6784f09e13c2784f09e13c2784f09e13c277cef9df3ba774ee9dd3ba76ced9db3b6764ec9d93ae75ceb9d73ae75cea9d53aa754ea9d53aa754ea9d53aa754e99d33a2744e89d13a2744e79cd39a734e59cb396724e49c738e71ce39c738e71ce39c738e71ce39c538670ce09bf37e6f4de9bd37a6f4de9bd37a6f4dd9b93726e4dc9b936e6dcdb9b536a6d4da9b33666c4d89b13626bcd79af35e6bcd79af35e6bcd79af35a6b4d69ab3526a4d49a93526a4d39a734e69cd39a534a694d29a534a694d29a534668cd19a3342684d099f33e674cd99b33666ccd99b33666ccd99933265cca99532a64cc999332664cc999332664cc999332263cc798f31e63cc798f31e63cc798f31e634c698d31a634c698d31a62cc598b312624c4989312624c398530a614c198330660cc1981302604c0981302604c09813025fcbf97d2fa5f4be97b2f65ecbd97b2f65ecbd97b2f25e4bb9772ee5dcba9752ea5ccb99732e65ccb89712e25bcb796f2de5bcb796f2da5b4b596b2d65acb596b2d65acb59692ce59cb39672ce594b29652ca594b29652ca594b29632c658cb09612be57caf95f2be57caf95f2be574ad95b2b6564ac9592b2564ac9572ae554aa9552a654ca99532a2544a89512a2544a895129e53ca794f29e53ca794f29e53ca794f29e53ca794d29a534a694d29a534a594b296524a494928e51ca294528a50ca194328650ca194328650ca093f27e4fc9f93f27a4ec9d93b2764ec9c93726e4dc9b93726e4dc9b9352664cc999332664cc999332624c4989312624c49892f25e4bc9692d25a4b49692d2564ac949292524a4949292524a49492724e49c9392524a48c919232464849092123e47c8f91f23e4748d91b2324648c9192324648c91722e45c8b91722e45c8b91722e45c8a91522a4548a91522a44c8991121e43c8790f21e4348690d21a4348690d21a4348690b21642c8590b21241c8390720e41c8390720e41c8390720e41c8390520640c819012024047f8ff1fe3fc7f8ff1fe3fc7e8fd1fa3f47d8fb1f23dc7b8f51ea3d47a8f51ea3d47a8f51ea3cc798f11e23c4778ef1de3b4768ed1da3ac758eb1d63ac758e91d239c728e51ca394728e51ca394728e51ca394718e31c638c718e31c638c708e11c2384708e11be37c6f8dd1b636c6c8d91b235c6a8d51aa3546a8d51aa354698d31a6344688d11a233c678cf19e33c668cd19a334668cd19632c658cb19632c658cb19632c648c9192324648c718e31c638c718e31c638c718a314628c318630c608c11822fc5e8bd17a2f45e8bd1762ec5d8b91722dc5b8b716a2d45a8b51662cc588af15e2bc568ad15a2b4568ad15a2b4568ad15a2ac558ab1562a4548a91522a4548a91522a4548a914e29c538a514a294518a3146284508a11422845089f13a2744e89b1362644c8991322644c8991322644c8991322644c89912e25c4b89712a2544a89312624448891122244488911222444888f11e23c4788f11e2344688b11622c448891122244488911221c4388510a2144288510a2144288510a20c4188310620c418811021fc3e87d0f61ec3d87b0f21e43c8790f21dc3b8770ea1d43a8730e61cc388710e21c43786f0de1bc3786f0de1bc3786f0de1bc3786f0de1bc3786f0de1bc3686b0d61a4348690d21a4348690ce19c328650ca18c308610c2184308610c21843085f0be17c2f85f0be1742e85d0ba1742d8590b21642c8590ae15c2b8570aa1542a8550aa1542a8550aa1542a8550a614c2884f09e13c2784f09e1342684d09612c248490921242484908e11c2384508a1142284508a10c208410820fc1f83d07a0f41e83d07a0f41e83d07a0f41e83d07a0f41e83d07a0f41d83b0760e41c8390720e41c8390720e41c8390720e41c8390720e41c83706e0d4198330660cc198310620c4188310620c4188310620bc1782f05e0bc1682d05a0b41682d0560a41482704a0941282504a0941282504a094128230420841082104208410821042084108210420840f81d03a0740e81d03a0740e81d03a0740e81d03a06c0c81902e05c0b81502a0540a81302604c0881101e03c0780f01a0340580b01602c0580b01602404809012024048090120240480900e01c0380700a01401801001ffbff7feffdffbff7fcff9ff3fe7fcff9febfd7faff1fe3fc7f8ff1fe3fb7f6fedfdbfa7f4fe9fd3fa7f2fe5fcbf97f2fe5fc3f77eefddfbbf77ecfd5fabf57e8fd1fa3f47e8fcdf9bf37e6fcdf9bf27e4fc9f93f27e4fc9f93f27e4fc5f8bf17e0fc1f83f07e0fbdf73ee7dcfb9f73ee7dcfb9f73ee7dcfb9f73ee7dcfb9f73ee7dcfb9f73ed7dafb5f6bed7d8fadf5bea7d4fa9f53ea7d4fa9f4be97d2fa5f4be87cef9df3be77cef99f33e67ccf95f2be57caf95f23e47c8f91f23e47c6f8df1be27c4f89f13e17c2f85f0be17c2f81f03e07c0f81efbdf7bef7def3de7bcf75eebdd7baf75eebdd7baf75eebdd7baf71ee3dc7b8f71edbdb7b6f6dedbdb7b4f65ecbd97b2f65ecbd97b2f61ebbd77aef5debbd67aaf55eabd47a8f51ea3d47a8f4de9bd37a6f4de9bd37a6f4de9bd37a4f49e93d27a2f45e83d07a0f3de7bcf79ef39e73ce79af35e63cc798f31e63cc798f31e63cc798f31e5bcb796f2de5bcb796f2de5bcb796f2de5bcb796f2de5bcb796f2de5bca794f29e53ca794f29e53ca794f29e53ca794f29e4bc9792f25e43c8790f21e43c878ef1de3bc678cf15e2bc5788f11e23c4786f0de1bc3786f0de13c2784f09e13c2782f05e0bc1782f05e03c077eefddfbbe77cef9df3bd77aef5de3bc776eedddbba774ee9dd3ba774ee9dd3ba774ee5dcbb9770ee1dc3b8770edddbbb776ced9db3b676aed5dabb576aed1d9bb3764ec9d93b2764ec9d93b2764ec9d93b2764ec9d93b1762ec5d83b0760ec1d83b0760ebdd7bae75aeb5d63ac758eb1d63ac758eadd5baa754ea9d53a9752ea5d4ba9752ea1d43a8750ea1d3ba774ee9dd3ba774ee9dd3ba774ce99d33a674ce95d23a4748e91d23a4748e91d23a4748e91d1ba3744e85d0ba1742e85d0ba1742e81d03a0740e7dcfb9f73ee7dcf39e73ce79cf39e73ce79cf39e73ce79cf39e73ce79ceb9d738e71ce39b734e69cd39a734e69cd39a732e65ccb98730e61cc39772ee5dcb39672ce55cab94728e51ca394728e51c9b93726e4dc9b93726e4dc9b92724e45c8b91722e41c8390720e41c838f71ee3dc7b8f71ce39c738e71ce39c738e71ce39c738e71ce39c738e71ce39c6b8d71ae35c638c716e29c5389710e21c4388710e21c4388710e1dc3b8670ce19c2b84708e11c2384708e11c2384708e11c2384708e0dc1b83704e09c1382702e05c0b80700e01c0380700e01c0380700e01bfb7f6fedfdbfb7f6fedfdbfb7f6fedfdbf37e6fcdf5be37c6f8dedbdb7b6f6dedbd37a6f4de5bcb796f2de5bcb796f0de1bc3776eedddbbb776ecdd9bb3756eadd5bab756eadd5ba3746e8dd1ba3746e8dd1ba3736e6dcdb9b736e4dc9b93716e2dc5b8b716e2dc5b83706e0dbdb7b6f6dcdb9b736d6dadb5b6b6d6d8db1b636c6d6dadb5b6a6d4da5b4b696d2da5b4b686d0da1b43686d0d9db33666ccd99b33666ccd99b33666ccd99b2b656c8d91b23636c6d8db1b636c6d89b13626c4d89b13616c0d81b035f6bed79af35e6bcd79af35e6bad75aeb5d6bad71adb5b6b6d6dadb5b6b6d6dadb5a6b4d65acb596b2d61ac3586b0d61ac3586b0d61abb576aed5dabb566acd59ab3566acd55aa3546a8d51aa3546a8d51a9b536a6d4da9b536a4d45a8b516a2d45a8b506a0d3da7b4f69cd39a734e69ad35a6b4c698d31a634c698d31a634c698d31a634c698d31a634c696d2da5b4b694d29a4b49692d21a4348690d21a434768cd19a2b4568ad15a2b4568ad15a2b4568ad15a2b4568ad15a2b4568ad15a2b45688d11a2343686d0da1b43684d05a0b40680d019fb3f67ecfd9fb3f67ecf99f33e67ccf99f33e67ccf99f33e67ccf99f33d67acf59e33c678cf19e33c678ced9db3b676ced9db3b676ced9db3b676ced9db3b674ce99d33a674ce59cb39672ce59cb38670ce19bb3766ecdd9bb3766ccd59ab34668cd19a334668cd199b33666ccd99b33666ccd99332664cc999332664cc999332664cc999331662cc198330660cc19832f65ecbd97b2e65ccb596b2d65acb19632c658cb195b2a654ca99532a654ca99532a652ca594b29652ca594b29652ca594b29650ca193b2764ec9d93b2764cc9592b2564ac9592b2564ac9592324648c9192324648c9192324648c8d91322644c8590b21642c8590b20640c8190320640c819031f63cc798eb1d63ac718db1b636c6d8db1b636c6d8db1b636c698d31a632c618c318630c618c318630c5d8bb1762ec5d8bb1762ec5d8bb1762ec5d8bb1762cc598b31562ac558ab14628c518a314628c518a314628c518a314628c4d89b13626c4989311622c4588b11622c4588b11620c4188310620c4187b0e61cc398730e61cc398730e61cc398730d61ac318630c616c2d85b0a614c298530a614c2984b09612c2584b09610c2184308610c2184308610c218430860ec1d8330660cc198330660ac1182304608c1182303606c0980b01602c0580b01602c0580b01602c017faff5febfd7faff5febfd7faff5febfd7f2fe5fcbf97f2fe5fabf57e2fc5f8bed7dafb5f6be97d2f95f2be57caf85f0bdd7baf75eebd97b2f65eabd57a2f45e8bd17a2f45e8bd17a2f35e6bcd79af25e4bc9792f25e4bc9792f15e2bc578af05e0bc1782f05debb9772ee5dcbb9772ee5dcbb976aed5dabb576aec5d6bad75aea5d4ba574ae95d0ba1742e85ceb9d732e65ccb9572ae55cab9572ae45c8b91722e45c8b91722e45c8b91722e45c8b91722e45c8b9171ae35c6b89712e25c4b8970ae15c2b85702e05c0b81702e05c0b81702e05c0b7d6fadf5beb7d6fadf5bcb796f2dd5bab716e2dc5b8b716e2db5b4b696d2da5b4b696d2da5b4b656cad95b2b656c2d85b0b616c2d85aeb5d6bad65aab556aad55aab556aad55aab556aad55a8b516a2d45a8b4d69ad35a6b4d69ad35a4b49692d15a2b45682d05a0b41682d05a0b41682cf59eb3d67acf59eb3d67ace59cb39672cd59ab3566acd598b31662cc598b31662cc598b2d652ca594b2564ac9592b25642c758eb19632c658ab1562ac558ab15622c4588b1161ac3586b0d61ac2584b09612c2584b0560ac1580afd5fabe57caf95f2be57caf95f2be57caf55eabc578af15e2bc578af15e2bc578af15e2bb576aed5dabb576ae95d2ba574ae95d2ba572ae55c2b8570ae15c2b856eadd5bab756eadd5bab756eadd5bab756ead95b2b656cad95aab556aad55aab556aad55aab556aad55a2b4568ad159ab3566ac9592b2564ac9592b2564ac9592b2564ac558ab1562ac558ab0560abd57aaf55eabd57aae55aab556aad55aab155aab556aad55aaa554aa9552a9552aa5542a854ea99532a654ca99532a654ca9552aa554aa9552aa554aa95522a4548a91522a4548a8d51aa3544a8950aa1542a85502a0540a815029f53ea7d4fa9f53ea7d4fa9f53ca754ea9d53aa754ea9d53aa754ea9d538a6d4da9b536a6d4da9b536a694ca99532a654ca98530a614c298530a614c298530a614c298530a614ba9752ea5d4ba9752ca594b29652aa554aa9552aa5149a93526a4d49a92524a4949292524a4948a91522a414829051ea3d4728e51ca3946a8d51aa3546a8c518a314628b516a2d45a8b514a294528a512a2544a88510a2143a8750ca194328650ca194328650ca1942a85508a0d41a83506a0d41282504a0941282502a0540a81500a0140280500a013fa7f4fe9fd3fa7f4fe9fd3fa7f4fe9f93f27e4fa9f53ea7d4fa9f53ea7d4fa9f53ea7d4f89f13e27c4f89f13e27b4f69ed3da7b4f49e53ca784f09e13c2784f09e13c2784f09e13c2774ee9dd3ba774ee9d93b2764ec9d53aa754ea9d53a2744e89d13a2744e69cd39a734e69cd392714e29c1382704e09c13826f4de9bd37a6f4de9bd3726e4dc9b93726e4dc9b936a6d4da9b53626c4d89b13626c4d89b13626c4d89ad3526a4d49a534a694d09a1342674ce999332664ca99532a654ca99532a654ca991322644c698d31a634c698d31a634c6989312624c4989312624c4989312614c2985302604c097d2fa5f4bc9792ea5d4ba9752ea5d4ba9752ea5c4b89712da5a4b49692d25a4b49652ca594b29652c2574ae95d2b2564aa9552aa554a89512a2544a89512a2544a89512a2544a89512a2544a895129a534a694d29a534a694d29a534a6949292524a4949292514a094127a4f49e9392724e49c9392724e49c9392724e49c9352624c49692d25a4a4949292524a49492924a4949292524a4949292524a494929252424849091d23a4748e91d23a4748e91d2324648c9192324648a91522a4548a91122244488911222444889112224348690d21a4348690d21a4348690d21a4348690920a4148290520a404809011fa3f47e8fd1fa3f47e8fd1fa3e47c8f91f23e47c8f91f23e47c8f51ea3d47a8f51e23c4788f11e23c4788ed1da3b4768ed1da3b4768ed1d23a4728e51ca394728e51ca384708dd1b23646c8d51aa3546a8d51a2334668cd19a334648c9192314628c5182304608bd17a2f45e8b91722e45c8b91722e45c8b91722e45a8b516a2d45a8b516a2d45a8b516a2d4588b11622b4568ad15a2a4548a51422845089d13a2644c8991322544a895122244488911222444688d11a2344688d11a2344688d11a2344488911222444889112224428811022043e87d0f21d43a8710da1b43686d0da1b4348690d21a4348690ca1943085d0ba1742e85d0ba1642c8590b21642c8590b21642c8590b21642c8550aa1542a8510a2144288510a21442884d09a1342684d09a1342684d0921242484508a1142284508a114208410820f41e83d07a0f41e83d07a0f41e83d0720e41c8390720e41c8390720e41c83906a0d41a8310620c41882d05a0a4148290520941282504a0941282504a094128250420740e81d0320640c819032054088110220440881101a0340480901202404809012024048090120240480500a0140280500a0140280500a0140280500a0140280500a00400801002004007fcff9ff3fe7fcff1fe3fc7f8ff1fe3fa7f4fe9fd3f87f0fe1fb3f67ecfd9fb3f47e8fd1f93f27e4fc9f83f07e0fc1f83f07e0fc1f73ec7d8fb1f63ec7d8fb1f63ec7d8fb1f63ea7d4fa1f33e67ccf99f33e67ccf99f33e47c8f89f03e07bcf79ef3de7bcf79ef3dc7b8f71ed3da7b4f61ec3d87acf59eb3d67acf51ea3d47a8f51ea3d27a0f41e83d07a0f41e83d07a0f39e73ce79cf39e73ce79cf39e73ce798f31e63ca790f21e43c678cf19e33c678cf11e23c4788f11e23c4788f11e23c4784f01e03c0780f01e03c0780ef9df3be77cef9df3bc774ee9dd3ba774ee9dd3ba770ee1dc3b8770ee1db3b4768ed1da3b4764ec9d93b2760ec1d83ae75ceb1d63ac758ea9d53aa754ea9d43a8750ea1d33a674ce99d33a4748e91d23a4748e91d23a4748e91d23a2744e89d039e73ce79cf39e738e71ce39c738e71ce39c738e69cd39a730e61cc39872ce59cb39672ce59cb396728e51ca394728e51c9392724e49c9392720e39c738e71ce39c738e71ce39c738e71ce31c638a714e29c538a714e29c538a714e21c4388710e21c3384708e11c2384708e11c2382704e09c1382704e01bf37e6fcdf1be37c6f8df1be37c6f8df1be37c6f8df1be37c6f4de9bc3786f0de1bb3766ecdd9bb3766e8dd1b93706e0db9b736e6dcdb1b636c6d8db1b636a6d4da9b43686d0da1b43686d0da1b43686d0da1b43686ccd91b23626c4d89b03606c0d81b03606bcd71ae35a6b4d69ad35a6b4d69ad35a6b4d61ac3566acd59ab3566acd59ab3566acd59ab3566acd59ab3566acd51aa3546a8d51aa3546a4d49a93506a0d41a835069cd31a634a694d29a534a694d29a534a694d21a4348690d21a334668cd11a2344688d11a2342684d09a1340680d01a0340680d01a0340680d019f33e67ccf99e33c678cf19e33a670ce19c33666ccd99a334668cd19a334668cd19a334668cd19a334668cd19a334668cd19a334668cd19a334668cd19a334668cd19a332664cc999332664cc198330660cc198330660cc19732e658cb19632a650ca194328650ca19332664cc999332664cc9992324648c9191322640c819031e63cc798f31e63cc798e31c638c718e31c634c698d318630c618c31862cc518a314624c4988310620c398730e61cc398730c614c298530a614c2184308610c218430660cc1982304608c1181302604c01802fe5fcbf97f2fe5fcbf97f2fe5fcbf97f2fc5f8bf17d2f85f0be17c2f85f0be17c2f85f0be17c2f85f0bd97b2f65ecbd97b2f65e8bd17a2f45e8bd17a2f45e4bc1782f05e0bc1782f05e0bc1782f05dcbb1762ea5d0ba1732e65ccb99722e45c8b91722e45c8b91722e45c8b91722e45c4b89712e25c4b89702e05c0b81702e05c0b81702e05c0b81702e05c0b796e2dc5b4b696d2da5b4b696d2d85b0b616c2d85b0b616c2d65a8b516a2d45a8b49692d25a4b41682d05a0b41682d05a0b41682d059cb31662cc598b31652ca594b29642c8590b21642c658cb19632c658cb19622c4588b11622c4588b11622c4588b11612c2584b01602c0580b01602c0580b01602c0580af95f2be57caf95f2be57caf15e2bc578af15e2bc578af15e2ba574ae15c2b856cad95b2b6568ad15a2b2564ac9592b2560ac1582ae55cab9572ae55cab9572ae55cab9572ac558ab1562ac558aa9552aa554aa1542a854ca99532a654ca99532a654ca91522a4548a91512a2544a89512a2544a89512a0540a815029e53ca794f29e538a714e29c538a714e29c538a714e29c538a694d29a530a614c298530a614c298530a594b294524a4949290520a4148290520a4148290520a414728e51ca314628c514a2945288510a2144288510a214328650ca1142284508a1142284508a1142284504a014027e4fc9f93f27e4fc9f93e27c4f89f13e27a4f09e13c2764ec9d93b2764ec9d93b2764e89d13a2744e89d13a2744e89d13a2724e49c9392724e49c1382704e09b93726c4d89b13626c4d89b13526a4d09a1342684cc999332664cc999322644c8989312604c09812f25e4bc9712e25c4b49612c2584ac9592b2564ac9592b2564a89512a2544a4949292524a49412724e49c9312624c4989312524a4949292524a4949292524a49092124248490921242484909212424648c9192324648c911222444889112224448891122242484909202404809012023e47c8f91f23c4788f11e23c4788e91d2384708e11c23646c8d91b2364688d11a2324648c9192324648c9182304608b91722e45c8b91622c4588b11622c4588b11622c4548a9142284508991322644c8991322444488911222444889102204408811022044088110220440881102204408790f21e43c8790e21c4388710d21a4348690d21a4308610c2184308590b21642c8590b21642c8590a2124248410720e4188310620c4148290520a414821042084108190320640c8190320640c819022044088090120240080100200400801002004007f8ff1fe3fc7f8ff1fc3f87f0fe1fc3f47e0fc1f83f07e0fb1f43e87c8f81f03dc7b8f71ec3d87b0f61ec3d87a8f51ea3d47a8f51e83d07a0f41e83d07a0f41e83cc798f31e63cc798f21e43c8790f21e43c8788f11e23c4788f11e23c4788f11e23c4788f11e23c4788f01e03c0780f01e03bc778ef1dc3b4768ed1d83b0760ec1d83b0760ec1d63ac758ea1d23a4748e81d03a0740e81d03a0740e81d03a0738e61cc398730e61cc394728e41c8390720e41c8390718e31c6388710e11c0380700e01c0380700e01c037c6f8df1be37c6f0dd1ba3746e8dd1b83706e0db1b636c6d8db1b63686d0da1b43646c8d91b23646c8d91b23646c0d81ae35c6b8d71ac3586b0d61ac3546a8d51aa3546a8d51aa3546a8d41a834c698d31a634c698d31a634c690d21a4344688d11a2344688d01a0340680d01a0340680d019e33c678cf19e33c670ce19c338670ce19c334668cd19a334660cc198330658cb196328650c9190320640c8190320640c818e31c638c718c318630c618c314628c518a314628c518a314628c4188310620c418630c618c2184308610c1182304608c1182300600c0180300600c01802fc5f8bf17e2fc5f8be17a2f45e8bc1782f05e0bc1782f05e0bc1782f05d8ba1742e45c0b81702e05c0b816e2dc5b8b616c2d85a8b51682d05a0b41682d05a0b31662cc598b31662c8590b21622c4580b01602c0580b01602bc578af15c2b8570ae15c2b4568ad15a2b4568ad1582b0558ab1562a8550aa1542a8550a91502a0540a81502a0538a714c294528a4148290520a314628c518a3146288510a1142284508a1142284508a1142284508a11422845009f13e2784f09e13a2744e89d1382704d89b13626c4d89b13626c4d89a1322644c8981302604b89712e25c4b89712e25c4b89712e25c4b09612a2544a8941282504989312624c4989312624c4989312624c4989212424849092122240480901202404808f11e2384688d1182304608b11622c4588b1162284508a112220440881102204408710e21c4388710c2184308610a2144288510a2144208410820c418821042084108210420440881100200400800fe1fc3f07e0fc1f83f07e0fc1f83f07e0fc1f83f07e0fc1f43e87d0fa1f43e87d0fa1f43e87d0fa1f43e07c0f81f03e07c0f61ec3d87b0f61e83c8790f21e03c0780ee1dc3b8770ee1d83b0760ea1d43a8750e81d0398730e61cc398730e61cc398720e21c4388710e21c0380700de1b83706e0dc1b83686d0da1b43686d0da1b03606b0d61ac3586b0d61a8348690d21a4348690d01a0340680d01a0340680ce19c338670ce19c338660cc198328650c8190320640c618c318630c6188310620c2180300600c01802f85e0bc1782e85d0ba1742e85d0b81702d85b0b616c2d85b0b616c2d85a0b41682d0590b21642c8590b21602c0580b01602c0580b01602c0580ae15c2b8570ac1582b0550aa1542a0540a81502a0530a614c298530a614c298530a4148290520a2144280500a013c2784f09e13c2784e09c1382704d09a1302604c0981302604c09612c2584b09612824849090120240480901202404708e11c2304608a110220440881102184208410821042084108210410821042084108210420841082104208410801001f83f07e0f81f03e07c0f81f03e07c0f81e83c0780ec1d83b0740e81d0390700e01c0380700e01c0380700e01c03706e0dc1b03606c0d81b03606c0d41a8340660cc198330660cc190320640c4188310620c4180300600bc1782f05e0b81702e05c0b81702d05a0b01602c0580b01602b0560ac1582a0540a81482905009c1382704e09c1302504a09412825048090120240480901182304608c11022044084108200400800f81f03e0780f01e03a0740e81d0380700d81b03606c0d81b03606c0d81a0340680d01a0340640c01803005c0b81602c0580b01602c0580b01602a0540a8150280500a01402805009813026048090120220440800f01e03c0780f01c0340680d0180300580b0160280500a0140280500a012024048090120200380700c014028040080100180200400800800) else (if r<7 then 0x4fc9f93f27e4fc9f93ee7dcfb9f73ee7dcfb9f53ea7ccf99f33e67ccf99f13e27c4f89f13e27c4f79ef3da7acf59e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d279cf39e53c678cf19e33c6784f09e13c2784f09e13c2784ef9df3be77cef9df3be77cef9df3ba774ee9dd3ba774ee9dd3ba774ee9db3b676ced9d93b2764ec9d93b275ceb9d73ae75cea9d53aa754e99d33a6744e89d13a2744e89d13a2744e89d139e73ce79cf39e73ce79cd39a72ce49c9392724e49c738e71ce39c538a70ce19c338670ce19c1382704df9bf37e6fcdf9bf37a6ecdd9bb3766ecdc9b93726e4dc9b93726e4dc9b736a6d4d99b13626c4d89b13626bcd79af35e6bcd79af35e6b4d69ad35a6b4d69ab3566acd59ab3566acd59ab35269cd39a734e69cd39a534a694d19a334668cd19a133e67ccf99f33e674cd99b33666ccd99b33666ccd99b336664cc999332664cc99932e65ccb99532a64cc999332664cc9993322644c899132263cc798f31e63cc798d31a634c598b31662cc598b316624c498730e61cc298530a614c198330660cc1981302604c097f2fe5fcbf97f2fe5fcbf97f2fa5f4be97d2fa5f4bd97b2f65ecbd97b2f65ecbd97b2f65e4bc9792f25e4bc9792f25e4bb9772ee5dcbb9772ee5d4ba9732e65ccb99732e65c4b89712e25bcb796f2da5b4b696d2da5acb596b2d65acb596b2d65acb49692d25a4b49692d25a4b49692d25a4b49692d259cb39672ce59cb39672ce59cb39652ca594b19632c658cb19612be57cae95d2ba56cad95b2b656cad95b2b2564ac9572ae554aa9552a654ca99532a654ca894f29e53ca794f29e53ca794d29652ca594b29652ca4949292524a4949292524a494728e51ca394728a50ca194328650ca0941282504a09412824fc9f93d27a4f49e93d27a4ec9d93b2724e49c93926e4dc9a93526a4d4999332664cc999332664cc999332664c49893125e4b49692d25a4b4959292524a49392724e49c9392524648c9192324648c909212424849092123e47c8e91b23646c8d91b23646c8d91b23646c8c9192324648b91722a4548a91522644c8991122243c8790f21a4348690d21a4348690b21642c8590b212424849092124248490921241c8390720e4148290520640c819032064048090120240480901202404809012023fc7e8fd1fa3f47e8fd1fa3f47e8fd1fa3f47d8fb1f63ec7d8fb1f63ec7d8f91f23e47b8f71ea3d47a8f51e63cc798f31e63cc788f11e23c4788ef1de3bc778ef1de3b4768ed1da3b4768ed1d63ac748e71ce394728e51ca394728e51ca394728e51ca38c718e31c6384708df1be37c6e8dd1ba3746e8dd1ba3746e8dd1b636c6c8d91b23646c8d91b235c6b8d51aa3546a8d51aa3546a8d51a6344688d119e33c678cf19e33c668cd19632c658c9192324648c718e314618c3186304608c1182304608bf17e2fc5f8bf17a2f45e8bb1762ec5d8bb1762ec5d8bb1762e45c8b91722e45b8b716e2d45a8b51662c4588b115e2bc578ad15a2b4568ad15a2b4568ad15a2b4568ab1562ac548a915229c538a514a294528a314628c518a314628c518a113e27c4e89d13a2744e89d13a2744e89d13a2744d89b13626c4d89b13626c4d89b13626c4d89b1362644b89712e25c4b89512624c498931262444788f11a2344688d11a2344688d11a2344588b11221c4388710e21c4388710e2144288510a2144288510a2144288510a2144288510620c4188310620c4087f0fe1fc3e87d0f61ec3d87b0f21e43c8790f21dc3b8770ee1dc3b8750ea1d43a8750ea1d4398730e61c4388710e21c4388710e21bc3686d0da1b43686b0d21a4348670ce19c338670ce194328650ca194318630c618c318630c618c318610c21843085f0be17c2f85f0ba1742e85b0b616c2c8590b21642c8590b215c2b8570ae15c2b8570ae15c2b8570ae15c2b8550a614c298510a2144288510a2144288510a2144288510a213c2784f09a1342684d09612c2584b09612c2584b09211c2384708e11c2384708e11c2284508610c2184107e0fc1f83f07e0f41d83b0760ec1d8390720e41c83706e0dc1b83706a0cc198330660cc188310620bc1782f05a0b41682d0560ac158290520a4148290520a4148290520a4148290520a41482905209c1382504a0941282504a0941282504a08c1182304608c118230460841082103e07c0f81f03e07c0f81d03a06c0c8190320640c8190320640c81702e05c0a81502604c0981302604c088110220440881101e03c0780d01602c0480901202404809012024048090120240380700e0140280500a00c0180300600c01801002003ff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7fcff9ff3fe7faff5febfd7faff1fe3fc7f8fedfdbfa7f4fe9fd3f97f2fe5fc3f87f0fe1fc3f87f0fe1fbbf77eefddfbbf77eefddfbbf77eefddfbbf67ecfd9fb3f67eafd1fa3f47e8fd1fa3f47e8fd1fa3f47e6fcdf9bf27e2fc5f8bf07e0fbdf7bef7defbdf7bee7dcfb9f73ed7dafb5f63ec7d6fadf5beb7d4fa9f4be97d2fa1f43e87d0f9df3be77cef9df33e67ccf99f33e67ccf95f2be57caf95f23e47c8f91f1be37c6f8df1be37c4f89f13e27c4f89f13e27c4f89f13e17c2f85f0be17c2f85f0be17c2f81f03e07bef7defbdf7bef7defbdf7bef7defbdf7bef7def3de7bcf75eebdd7baf75eebdd7baf75ee3db7b6f69ed3da7b4f69ed3d97b2f65ecbd87b0f5deb3d67acf59eb3d67acf59eb3d67acf59eb3d67acf55eabd47a6f4de9bd37a6f4de9bd37a6f49e93d17a2f45e83cf79ef3de7bcf79cf39e73ce79af35e6bcc798f31e63cc798f31e63cc798f31e63cc798f2de5bcb796f2de5bcb796f2de53ca794f29e53ca792f25e4bc9790f21e43c8790f21e3bc778ef19e33c678af15e2bc578af11e23c4786f0de1bc3786f0de13c1782f05e03c0780f01e03c0780f01e03c0780efddfbbf77cef9df3be77cef9df3bd77aef5debbd77aef5debbd77aef5debbd77aef5de3bc778eedddbbb774ee9dd3ba774ee5dcbb9770edddbbb776ced9db3b576aed1da3b4768ed1da3b4768ed1da3b4768ed1d9bb3766ec9d93b1762ec5d83b0760ec1d7baf75eeb9d73ad75aeb5d63ac758eb1d5bab756ea9d53aa754ea9d53aa754ea5d4ba9750ea1d43a874ee9dd3ba674ce95d2ba5748e91d23a4748e91d23a4748e91d23a4748e91d23a4748e91d23a4748e91d23a4748e91d23a3744e89d13a2744e85d03a0740e81d039f73ee7dcf39e73ce79cf39e73ce79cf39e73ce79ceb9c738e6dcdb9b734e69cd399732e65ccb99732e61cc39872ee5dcbb9772ee5dcb39572ae55ca394728e4dc9b93726e4dc9b93726e49c9392724e45c8b91722e45c8390720e3dc7b8f71ee39c738e71ce39c738e71ce39c738e71ae35c6b8d718e31c638b716e2dc5b8b716e2dc5b8b716e2dc538a714e29c538a712e21c438870ee1dc3b8770ee1dc3b8770ee1dc3b8670ce19c338670ce15c2b8570ae15c2b85708e11c2383706e09c1382704e09c1382702e05c0b81702e05c0380700e01c0380700e01c0380700e01c03806fedf9bf37e6fcdf9beb7d6fadf5be37c6f8dedbdb7b6f6dedbdb7b6f6de9bd37a6f2de5bcb796f2de5bcb796f2de5bc3786eedddbbb776ecdd9bb3766ecdd9bb3766eadd5bab756eadd5ba3746e8dd1ba3746e6dcdb9b726e4dc9b93726e4dc5b83706e0dbdb7b6f6dedbdb736e6dcdb9b736e6dcdb9b736e6dadb5b636b6d6dadb5b6b6d4da9b536a6d4da9b53696d2da5b4b696d2da1b43676ced9db3b666ccd99b33666ccd99b33656cad95b2b656cad91b23646c8d91b23646c8d91b1b626c4d89b13626c2d81b03606c0d81b03606c0d81b03606c0d81b03606bed7dafb5f6bed79af35e6bcd79af35e6bcd79af35e6bcd79af35e6bad71ae35c6b8d71adb5b6b6d6dad35a6b4d69ad35a6b4d69ad3596b2d61ac3586b0d61ac3586aed5dabb576aed5dab3566aad55aab556aad55aab546a8d4da9b536a6d4da9b526a4d49a8b516a2d45a8b516a2d45a8b5069ed3da734e69cd35a6b4d69ad35a6b4d69ad35a6b4c698d31a634c696d2da5b4b696d2da5b4a694d29a534a694d29a534a694d29a534a694d25a4b49692d25a4b49692d25a4348690d21a4348690d1da3b4768ed1da3b4768ed1da3b4768ed19a334668ad15a2b44688d11a2344688d0da1b43686d0da1342684d09a1342682d05a0b41682d05a0b40680d01a034067ecfd9fb3e67ccf99f33e67ccf99eb3d67acf59eb3d678cf19e33c678cf19db3b676ced9db3a672ce59c33766ecd99b33666ccd99b33666ccd99b33666ccd99b33666ccd99b33566acd59ab3566acd59ab3566acd19a334668cd19a334668cd199b33666cc999332662cc598330660cc197b2f65ecbd97b2e65ccb99732e65ccb99732e65acb596b2d65acb596b2c658cb195b2b656cad95b2a654ca99532a654ca994b29652ca194328650ca19432764ec9d93b2764cc9592b24648c9191b23646c8990b21642c8590b21640c8190320640c8190320640c8190320640c8190320640c818fb1f63ec7d8fb1e63cc798f31e63cc798f31e63ac718e31b636c6d8db1a634c698cb19630c618c318630c618c318630c618bb1762ec5d8bb1762cc598ab1562ac518a314628c4d89b13624c4989312624c4989312624c4989311622c4588b11622c4588310620c418830f61ec3d8730d61ac358630c616c2d85b0b616c2d8530a614c2584b09612c218430760cc198330560ac1182304606c0d81b03604c0981302604c0980b01602c0580b01602c0580b00600c01803005febfd7faff5febfd7faff5febfd7faff5febfd7faff5fcbf97f2fe5fcbf97f2fe5fcbf57eafd5f8bf17e2fc5f8bf17e2fc5f6be97d2fa5f4be97caf95f2be57c2f85f0be17c2f75ecbd97b2f55eabd57a2f45e6bcd79af25e4bc978af15e2bc578af15e0bc1782f05e0bc1782f05e0bc1782f05e0bc1782f05debbd77aee5dcbb9772ee5dcbb9772ee5dabb5762ec5d8bad752ea5d2ba574ae85ceb9d73ae75ceb9d73ae75ceb9d73ae75ceb9d73ae65ccb9972ae55cab91722e45c6b8d71ae35c6b89712e25c4b89712e25c4b8970ae05c0b81702e05beb796f2de5bab756eadc5b8b6d6dadb5b4b696d2d95b2b656cad95b2b656c2d85b0b5d6bad75aeb5d6bad75aeb5d6b2d65acb596b2d55aab556a2d45a8b516a2d45a8b4d69ad25a4b4968ad15a2b4568ad15a0b41682d059eb3d67acf59eb39672ce59ab3566acd598b31662cb596b2964ac9592b2564ac9592b25642c758eb1d63ac758eb19632c5588b1161ac3586b0960ac1582b0560ac1582b0560ac1582b01602c057eafd5fabf57eafd5f2be57caf95eabd57aaf55eabd57aaf55eabd57aaf55e2bc578af15e2bb576aed5dabb576aed5d2ba574ae95d2b9570ae15c2b8570add5b2b656cad95b2b656aad55aab556aad15a2b4568acd59ab3566acd592b2564ac558ab1562ac558ab1562ac558ab1562ac157aaf55eab9572ae55cab9572ae55cab9572ae55cab9572ae55cab956aad55aab556aad55aab1562ac556aad55aaa554aa554aa9550aa1542a854ea9d532a654ca9552aa554aa9552aa5548a91522a4548a91522a4548a91522a3546a8d512a2544a8950aa1542a8550aa1542a8550aa1542a85502a0540a7d4fa9f53ca794f29e53ca794f29e53ca794f29e53ca794f29d53aa714da9b534a694d29a534a694d299532a654c29852ea5d4ba9752ea5d4ba9752ea5d4ba9752ea594b29652ca594aa9552aa554aa9552aa554aa95528a5149a92524a4548a91522a4148290520a4147a8f51ea3d47a8f51ea3d47a8f51ea3d47a8e51ca394728e51ca394728e51ca394728d51aa354628c518a314628c516a2d45a8b516a294528a514a2945289512a2544288510a2144288510a2144288510a2144288510a1d43a8750ca194328650aa1542a8550aa1141a83506a0941282504a0940a81502a0540a81500a0140280500a013fa7f4fe9fd3fa7f4fe9fd3fa7e4fc9f93f27e4fc9f93f27e4fc9f93f27e4fc9f93f27d4fa9f53ea7d4fa9f53ea7d4f89f13e27c4f89ed3d27a4f49e53ca794f29e53ca794f29e53ca794f09e13c2784f09e13ba774ee9dd3b2764ec9d53aa744e69cd392724e49c9392724e29c1382704e09c137a6f4de9bd3726e4da9b536a6c4d89b13626c4d89ad35a6b4d69ad35a6b4d69ad35a6b4d69ad3526a4d29a534a694d29a534a694d29a534a694d29a1342684ce99d332664cc99532a654c8991322644c8991322634c6989312624c4989312614c298530a614c298530a614c298530a614c298530a614c2985302604be9792f25e4bc9792f25e4bc9752ea5d4ba9752ea5c4b89712e25c4b89712e25c4b696d2da5b4b696d2d2594b29652c2584b09612c2584ae95d2ba574ae95d2ba574ac9552aa544a89512a2544a89512a2544a89512a2534a494928a514a2941282504a093d27a4e49c9392724d49a93526a4d49a9312624c4989312624b49692d2524a49292524a4849092124248490921242484909212424748e91d23a4648c91922a4548a9112224448690d21242484909212424849092124148290520a4148290520a414829012024047e8fd1fa3f47e8fd1f23e47c8f91f23d47a8f51ea3d47a8f51e23c4788ed1da3a4748e91ca394728e51c23846e8dd1ba3746e8dd1ba3746e8d91b23646c8d91b23546a8d51aa344688d11a2344668cd19a334668cd192314628c518a314608c1182304608c11822f45e8b916a2d45a8b11622c4588b115a2b4568ad15a2b4568ad15a2a4548a914a294528a514a294528a514a294528a514a2845089d13a2744c8991322644a89512a2444888d11a234448891122244288510a2144288510a2144087d0fa1f43e87d0f21e43c8790f21e43c8790f21d4388710e21c4388710da1b43686d0da1b43686d0da1b43686d0da1b4368690d21a4328650c2184308610ba1742e85d0ba1742e85d0ba1742e8590b21642a8550aa1542a8550aa1442885109a1342684d09a1242284508a1142284508a1142284508a1142084107a0f41e8390720e41c83506a0d41a8350620b41682d05a0b41682d05a0b4148290520a4148290520a4148290520a41482904a084108210420841081d03a0740e81d03a0740e81902a0540a811022044088110220440880d01a0340480901202404809012024048090120240280500a01400801001ff3fe7fcff9ff3fc7f4fe9fc3f87f0fe1fb3f67ecfd9fb3f67e8fd1fa3f27e4fc1f83f07e0fb9f73ee7dcfb9f73ee7dcfb1f53ea7d4fa9f53e87d0fa1f43e87d0f99f33e67ccf99f33e67ccf99f23e47c8f91f13e27c4f89f13e27c4f89f03e07c0f79ee3dc7b8f71ee3dc7b4f69ed3da7b4f61ec3d87b0f61ec3d87acf59ea3d47a8f49e93d27a4f49e93d27a4f49e93d07a0f41e83d079cf31e63ca794f29e43c678cf19e23c4788f11e23c4788f11e23c4788f11e13c2784f09e13c2784f09e13c2784f09e13c2784f01e03c0780f01e03c0780f01e03c077cef9df3bc778ef1de3ba774ee9dc3b8770ee1dc3b676ced9db3b4768ed1da3b4768ec9d93b2764ec9d83b0760ec1d83b0760ec1d83b075ceb9d63aa754ea9d53aa754ea9d53aa754ea9d43a8750ea1d33a674ce99d33a4748e91d23a2744e89d03a073ce79cf39c738e71ce39c738e71ce39c738e69cd39a730e61cc398730e61cc398730e61cc398730e61cc398730e59cb396728e51ca394724e49c8390720e39c738e71ce39c738e718e31c638a714e29c538a714e21c438670ce19c2384708e11c1382700df9bf37e6fcdf9bf37e6fcdf9bf37e6fcdf9bf37e6fcdf9be37a6f4de9bd37a6f0dd9bb3766e8dd1ba3746e8dc9b93726e4dc9b93706e0dc1b83706e0dc1b83706e0db9b736e6dcdb9b736e6dcdb9b736e6dcdb1b636a6d4da9b43686d0d99b33666ccd99b33646c8d91b13626c4d89b13626c0d79af35e6bcd79af35e6bcd79af35e6bcd79af35e6bcd79af35e6bcd79af35e6bcd71ae35a6b4d69ad3586b0d61ac3586acd59ab3566a8d51aa3546a8d49a83506a0d39a734e69cd39a734e69cd39a734e698d31a634c694d29a534a694d21a334668cd19a3344684d09a1342684d019f33e67ccf99f33e67ccf99f33c678cf19d33a674ce99d338670ce19b33666ccd19a334668cd19a332660cc19832e65ccb99732e65ccb99732e658cb19632c658cb19632c658cb19632c658cb19632c658ca99532a650ca194328650ca19332664cc999332664cc9993324648c9192324648c8991322644c819032063cc798f31c638c718e31c638c698d31a634c698d31a634c618b316628c518a314624c4989310620c4188310620c418830e61cc398730c618c318530a610c2184308610c2184308610c2184308610c1983304608c1181302604c0180300600c01803005fcbf97f2fe5fcbf97f2fe5f8bf17e2fa5f4be97d2fa5f4be97d2fa5f0bd97b2f45e8bd1792f25e4bc9792f25e4bc1782ee5dcbb9772ee5dcbb9762ec5d8bb1762ec5d8bb1762ea5d4ba9752ea5d4ba9752ea5d0ba1732e45c8b91722e45c4b89712e25c4b89712e25c4b89702e05c0b81702e05c0b816f2de5bcb796f2de5b8b716e2dc5b8b716d2da5b4b696c2d85b0b616c2d65acb596a2d25a4b41682d05a0b41682d05a0b41682d05a0b41672ce598b31662cc598b31662cc598b31662cc598b31662cc598b31652c8590b21642c8590b19632c4588b11612c2584b09612c2584b09612c2584b09602c0580af95f2be578ae95d2ba570ae15c2b8570ae15c2b8570ae15c2b656cad95b2b656cad15a2b4568ad15a2b2564ac9592b2564ac9582b055cab9572ae55cab9572ae55cab1552aa554aa1542a854ca99532a4548a91522a4548a91522a4544a895029e53ca794e29c538a714e29c538a714e29c538a694d29a530a594b29652ca594a294528a514a294528a514a292524a4949292524a4948290520a394728e51ca394728e51ca394728e518a314628c514a294528a514a214328650ca194328650ca1943284508a1142284508a1142282504a0940280500a01402805009f93f27c4f89f13e27c4f89e93d27a4f49e13c2784ec9d93a2724e49c9392724e49c9392724e49c9382704e09b93726e4dc9b93726c4d89b13626c4d89a93526a4d49a93526a4d49a9342684d09a1342684d09a1342684d09a1332664cc999332664cc991322624c4989312604c0981302604c09792f25e4bc9792e25c4b89692d25a4b09612c2584ac9592b2564ac9592a2544a8949292504a0941282504a0941282504a09412824e4989312624c4989292524a4949292524a4949292424648c9192324648c91923246488911212404809012024047c8f91f23e47c8f91f23c4788e91c2384708e11c23646c8d91a2344688d11a2344688c9192324608c1182304608c11722e45c8b91722e45c8b91722e45c8b11622c4588a91522a4508a11422644c8991222444488911222440881102204408790e21c4388710e21c4388710d21a4348690d21a4308610c21642c8590b21642c851092124248490921242084108210420841082104208390720e41c8390720e41c8390720e4188310620c4188310620a4148290420840c811022044088110220440881101202400801001fe3fc7f8ff1fe3fc7f8ff1fe3fc7f0fe1fc3f87f0fd1fa3f47e8fd1fa3f07e0fc1f83ec7d8fa1f43e87d0fa1f43e87d0fa1f23e07c0f81f03e07c0f81f03dc7b8f71ee3dc7b8f61ea3d47a8f41e83d0798f31e63cc798f21e43c8790f21e43c8790f21e43c4788f11e03c0778ef1de3bc778ef1de3bc778ef1de3bc778ee1dc3b4768ed1da3b4768ed1da3b4768ed1da3b0760ec1d83b0760ec1d83b0760eb1d63ac758eb1d63a8750ea1d43a8750e91d23a4748e91d03a0740e71cc398730e61cc398730e61cc398730e61ca394728e41c838c718e31c4388710e21c2384708e11c2380700e01c0380700df1be37c6f8df1be3786e8dd1ba3706e0dc1b83706e0dc1b83706d8db1b63686d0da1b43686c8d91b23646c8d91b23606c0d81b03606b8d61ac3586b0d61ac3546a8d51a83506a0d31a634c690d21a4348690d21a2344688d01a0340680d01a0340680d01a0340680d01a0340680d019e33c678ce19c338668cd19a334668cd19a330660cc198330660cc198330660cc19832c658cb19632c650c9192324648c9192324648c9192324648c9192324648c919031c638c718e31c638c718e31c638c718c318630c618a314620c4188310618c318630c618c318630c618c2184308610c2184304608c1182304600bf17e2fc5f0be17c2f85f0be17a2f45e8bd17a2f05e0bc1762ec5d8ba1742e85d0b91722e45c8b91722e05c0b716e2dc5b8b716e2d85b0b616c2d85b0b51682d05a0b41682cc598b31662cc598b31662cc598b31662cc598b31662cc598b31642c8590b21642c8590b21642c4588b11622c4580b01602c0580b01602c0580af15e2bc578af15e2b8568ad15a2b0560ac1582b0558ab1562ac558ab1542a4548a91522a4548a81502a0538a714e29c538a714c298530a614c298530a614c298530a514a294520a4148290518a3144288510a2142284500a0140280500a014027c4f89f13c2784e89c1382704e09c1382704e09c1382704e09c1382704e09c13626c4d89a1322644c8981302604c0981302604c09712e25c4b09512a2544a0941282504a09312424849092124244488911222444889011e23c4788f11e2384708e11a2304608c11622c4508911222444889110220440881102204408710e21c4388710e2184308610c2184308610c2184308610a2104208310420841082104208410821042084108110220440080100200400801001fc3f87f0fc1f83f07d0fa1f03d87b0f41e83d07a0f21e43c8790f21e43c8790f01dc3b8770ee1dc3b0750ea1d43a8750ea1d43a8740e81d03a0740e81cc390720e41c4388700e01c03786f0de1bc3786f0de1bc3786f0dc1b83706d0da1b43686d0d81b03606c0d81b03606b0d61ac3506a0d21a0340680d01a0340670ce19c330660ca194328650c8190318630c6188308610c2184308610c2184308610c2180300600be17c2f85f0bc1782e85c0b816c2d05a0b41682d0590b01602c0580b015c2b8570ae1582b0550aa1542a0540a81502a0540a614c298520a4148290520a4148288510a2144288510a2144288500a0140280500a01402805009e13c2784f09e13c2784f09e13c2784f09c1382704d09a1302604c0981302604b09612c25049092124248490921202404708e11c2384708e1182304608c1182304608a114220440881102204408810c2184308610c21042084108208410801002004007e0fc1f83f07e0f81e83d07a0f41e83c0780f01d83b0760ec1d83b0760e81d03a0720e41c0380700e01c0380700dc1b83706c0d81b03606c0d81b03606c0d41a83506a0d41a0340680cc198330640c8190310600c0180300600c01803005e0bc1782f05e0bc1782e05c0b81682d0580ac1582a0520a4148290520a0140280500a0140280500a01382604c0981302604a0941282504a0941202304608c1182304608c11822044088110210420800f81f03e07c0f81f03e07c0f01e03c0780e81d03a0700e01c0380700d81b03606c0d01a0340680d01a0340680c81803005c0b81702c0540a81502a0540a81502a0540a01402604c098120220440881002003c0700e01c0340680d01a0340680d01a0340680d01a0300600b0140280500a0140240400801001c0380600a0140200400800c0180300400400800 else 0x4fc9f93f27e4fc9f93f27e4fc9f93f27e4fc9f93f27e4fc9f93f27e4fc9f93f27dcfa9f53ea7ccf99f13e27c4f89f13e27bcf79ef3de7b4f69ed3d67acf49e93d27a4f49e93ce79cf39e53ca794f29e33c6784f09e13be774ee9db3b676ced9db3b676cec9d93ae75ceb9d53aa754ea9d53aa74ce99d33a674ce99d33a674ce89cf39e73ce79cf39e734e69cd39a734e69cd39a734e69cd39a734e69cd39672ce59cb39672ce59cb39672ce59cb39672ce49c9392724e39c738a714e29c338670ce19c338670ce19c3386704e09c137e6fcdf9bf37e6fcdf9bf37a6f4de9bd37a6f4de9bd37a6f4de9bd37a6f4de9bd3766ecdd9b93726e4dc9b93726dcdb9b736e6dcdb9b536a6d4d99b33666c4d89b135e6bcd69ad35a6acd59ab3566a4d49a934e69cd39a534a694d29a534668cd19a334668cd09a1342684cf99f33a674ce99b33666ccd99b33666ccd99b332664cc999332664cb99532a654ca99532a654ca99532a654c999332664cc999332664cc999131e63cc798f31e634c698d31a634c698d31a634c698d31a62cc4989312624c498730a614c298330660cc19833025fcbf97f2fe5fcbe97d2fa5f4bd97b2f25e4bc9772ee5dcbb9772ee5dcbb9772ee5dcbb9752ea5d4ba9752ea5ccb99732e65ccb99732e25c4b896f2de5bcb796f2de5bcb796f2da5b4b696d2da5acb49692d259cb39672ce59cb39672ce59cb39672ce594b29652c658cb19632c658cb19632c6584b09612c2584b09612c2584b09612be57caf95f2be57caf95f2be57caf95f2be57caf95d2b656cad9592b2564ab9572ae55cab9572ae55caa9552aa554aa9552a654ca99532a2544a89512a2544a794f29e534a694b292524a394728e51ca394728e51ca394728e51ca294528a514a194328650ca194328650ca19412824fc9e93d2764e49c9392724e49c9392724e49b93726a4d49a9332664cc999332664c49792f25e4b49692d25a4b49592b2564a49492924e4949292524648c9192324648c9192324648c9192123e47c8f91f23e47c8e91d23a4748e91b23646c8d9192324648c91923245c8b91522a454899132264448891122243c8790f21e43c8790f21e43c8790f21e43c8790f21e43c8790d21a42c8490920e41c8390720a4148290520a4148290520a40c8190120240480901202404809012023fc7f8ff1fa3f47e8fd1fa3f47d8fb1f63ec7d8fb1f63ec7d8fb1f63ec7d8fb1f63ec7d8fb1f63ec7c8f71ee3d4798f31e23c4788f11e23c4788f11e23bc768ed1d63ac758e91d23a4738e71ce39c728e51ca38c718e31c638c718e31c6384708e11c2384708df1ba3746e8db1b636c6d8db1b636c6d8db1b636c6d8db1b636c6d8db1b23646c8d91b23646c8d91b23646b8d71ae3546a8d31a634c698d31a634c688d11a2344688cf19e33c678cf19e334668cd19a334668cb192324648c718e31c638c718a30c618c318630c618c318630c618c3182304608c1182304608c11822fc5e8bd17a2f45e8bb1762ec5c8b91722e45b8b716a2d45a8b516a2d4598b31662cc588b11622c4588b11622c4588af15e2bc578af15a2b4568ad1562ac558ab1562ac558ab1562ac558ab1522a4548a714e29c528a514a28c518a314628c518a1142284508a114227c4f89f13e27c4e89d13a26c4d89b13626c4d89912e25c4b89712e25c4b89712a24c49893122244488911222444889112224448891122244488911222444788f11e23c4788f11e23c4788d11a2344588b11622c458891122244388710e21c4388710e21c4388710a2144188110220440881102204408811022043f87f0fe1fc3f87f0fe1fc3f87d0f61ec3d87b0f61ec3d87b0f21dc3b8770ee1dc3b8770ee1dc3a8750e61cc398730e61cc398730e61c43786f0de1b43686b0d21a4348690d21a4348690d21a4348690ce19c338650ca194318630c618c318630c618c318610c217c2f85f0be1742e85d0ba1742e85b0b616c2c8590b21642c8590ae15c2a8550aa1542a8550aa14c298510a21442884f09e13c2784f09e13c2784f09e13c2784f09e1342584b09612c2584b09612c2584b0961242384708e11c2384708e11c2384708e11c2384708e1142284508a1142284508a1142284508a10c21841082104208410820fc1f83f07e0f41e83d07a0f41e83d07a0ec1c83906e0dc1b8350660cc198330660cc1883105e0bc1782f05e0bc1682b0560ac1582b0520a41482704e09c1382704e09c1282504a0941282504a0941182304608c118230420841082103e07c0e81d03a06c0d81b03606c0d8190320640c81702e05c0a81502a04c09811022044088110220440780f01a0340680b0120240380700e01c0380700e01c0380700e01c0380500a0140280500a00c01803002004007feffdffbff7feff9ff3fe7fcff9ff3fe7fcff9febfd7faff1fe3fc7f8ff1fe3fc7f6fedfdbfb7f6fedfdbfb7f6fe9fd3fa7f4fe9fcbf97f2fe5fc3f87eefddfbbf77eefddfb3f67ecfd5fa3f47e8fcdf9bf27e2fc5f8bf07e0fbdf7bef7defbdf7bef7dcfb9f73ed7dafb5f6bed7dafb5f6bed7d8fb1f63ec7d8fb1f63ec7d6fadf5bea7d4fa9f53ea7d4fa9f53ea7d4fa9f53e97d2fa5f43e87d0fa1f43e87d0f9df3be67caf95f2be47c8f91f23e47c6f8df1be37c6f8df1be27c4f89f13e27c2f85f0be07c0f81f03df7bef7def3de7bcf79ef3de7bcf79ef3de7bcf79eebdd7b8f71ee3dc7b6f6dedbdb7b6f6dedbdb7b6f6dedbda7b2f65ec3d87b0f5debbd77aef59eb3d67acf59eb3d67acf55ea3d47a8f51ea3d47a8f51ea3d37a6f4de9bd37a6f4de9bd27a4f49e8bd07a0f41e83d079ef3de7bce79cf39e73ce79cf35e6bcd79af35e6bcc796f2de5bcb796f29e53ca794f29e53ca794f29e53c9792f21e43c878ef1de3bc778cf19e33c678cf19e2bc578af15e2bc578af15e23c4788f11e23c4786f0de1bc3784f09e0bc1782f05e0bc1782f01e03bf77eefddfbbe77cef9df3be77cef9df3be77cef9df3bd77aef5de3bc778ef1de3bc778ef1de3bc778eedddbbb774ee5dcbb9772ee5dcbb9772ee5dcbb9772ee1dc3b876eedddbbb776eedddb3b676ced5dabb4768ed1da3b4768ecdd9bb3764ec5d8bb1762ec5d8bb1762ec5d8bb1762ec5d8bb1762ec5d8bb1762ec1d83b0760ebdd7baf75eebdd7baf75eebdd73ae75ceb9d73ad75aeb5d6bad75aeb5d6bad75aeb1d63ac756eadd5bab756eadd5bab756ea9d53aa752ea5d4ba9752ea1d43a8750ea1d43a874ee9dd3ba774ee9dd33a674ce95d2ba574ae95d23a4748e91d1ba3746e89d13a1742e85d0ba1742e81d03a0740e81d03a0740e81d039f73ee7dcfb9f73ce79cf39e73ce79ceb9d73ae71cdb9b736e6dcdb9b734e69cd39a734e65ccb99730e5dcbb9772ee5dcbb9772ee5dcb39672ce55cab94728e51c9b93726e4dc9392724e45c8b90720e41c8390720e41c839071ee3dc7b8f71ee3dc738e71ce39c6b8d718e31c638b716e2dc5b8b716e29c538a712e25c4b88710e21c3b8670ce19c338670ce15c2b8570ae15c2b8570ae11c2384708e11c2384706e0dc1b82704e05c0b81702e05c0b81700e01bfb7f6fedfdbfb7f6fedfdbfb7f6fedfdbfb7e6fcdf9beb7d6f8df1be37c6f8df1be37c6f8df1be37c6f6de9bd37a6f2de5bcb796f2de1bbb776eedddbbb776eedddbbb766ecdd5bab756eadd5bab756eadd5ba3736e6dc9b93726e2dc5b8b716e0dc1b836f6dedbdb7b6f6dedbdb7b6e6dcdb9b736e6dcdb9b6b6d6dadb5b6b6c6d6dadb5b6b6d6dadb5b6b6d6da9b53696d2da5b4b696d2da1b43686d0da1b43686d0da1b43686d0da1b43686d0da1b43686d0da1b43686d0da1b43686ced99b33666ccd99b33666ccd99b33666ccd99b33666cad95b23646c8d91b23646c8d91b23636c6d8db1b636c6d89b13626c4d89b13626c2d85b03606c0d81b03606c0d81b035f6bed7dafb5e6bcd75aeb5d6bad75aeb5d6bad75aeb5c6b8d71adb5b6b4d69ad35a6b4d69acb596b2d61ac3586b0d61ac3586aed5dab3566acd55aab556aad51aa3546a8d51aa3546a8d4da93526a4d49a93526a2d45a8b516a2d45a8b516a0d41a83506a0d41a834f69ed3da734e69cd35a6b4d69ad35a634c698d31a634c698d31a634b696d2da5b4b696d2da5b4b694d29a534a692d25a4b49692d21a3b4768cd19a334668ad15a2b44688d0da1b43686d09a1342684d09a0b40680d01a0340680d01a0340680d01a0340680cfd9f33e67ccf59eb3d678cf19e33b676ced9db3b674ce99d33a674ce99cb38670ce19bb3766ecdd9bb3666ccd99b33666ccd99b33666ccd99b33566acd59a334668cd19a334666cc999332664cc999332664cc999332664cc598b31660cc197b2f65ecb99732e65ccb596b2d658cb19632c658cb19632c656cad95b2a652ca594b29652ca594b29650c9d93b2664cc9992b2564ac9592b2564ac9592b2564ac9592b2564ac9192324648c9192324648c9192323646c8991322644c8991322642c8590320640c8190320640c819032063ec7d8fb1e63cc758e31c638c718e31c638c718e31c638c718e31c638c718e31c636c6d8db1b636c6d8db1b636c6d8db1a634c698d319632c658cb19630c618c318630c618c31762ec598ab1562ac558ab14628c518a314628c5189b13626c4d89b13626c4d89b13626c4d89b13624c4989311622c4588310620c4188310620c3d87b0e61cc3986b0d61ac3586b0d618c318630c618c3185b0b616c2d85b0b616c2d85b0b616c2d85b0b616c2984b09610c218430760ec1d83b0660cc198330660cc198330560ac1582304608c1182304608c1182304606c0d81302604c0580b01602c0580b01602c0580b00600c017faff5febfd7faff5fcbf97f2fe5fcbf97eafd5f8bf17e2fc5f8bf17e2fc5f8bf17dafb5f4be97d2f95f2be57caf95f2be17baf75eebdd7baf65eabd57aaf45e8bcd79af35e4bc9792f25e4bc978af15e2bc177aef5dcbb9772ee5dcbb9772ee5dcbb576aed5d8bad75aea5d4ba974ae95d2ba5742e85d0ba1742e75ccb99732e65ccb99732e65ccb9572ae55c8b91722e35c6b8d71ae35c6b89712e25c4b8970ae15c2b81702e05c0b81702e05beb7d6fadf5beb7d6fadf5bcb796f2dd5bab756eadc5b8b716dadb5b6b6d6dadb5b6b6d6d2da5b4b696d2da5b4b656cad95b0b616c2d85b0b616c2d85b0b5d6bad75aeb5d6b2d65acb556aad55aab556aad45a8b516a2d35a6b4d69ad35a6b4d69ad35a6b4d69ad25a4b4968ad15a0b3d67acf59cb39672ce59cb3566acd59ab3566acd59ab3566acd59ab31662cc598b31662cc598b3165aca594b29652ca594b29652ca594b29652c9592b21642c8590b21642c758eb1d632c658cb1962ac558ab11622c3584b0960ac1582b05602c0580afd5fabf57eafd5fabf57eafd5fabf57eafd5fabf57caf95f2be57caf95f2be57aaf55eabd578af15e2bb576ae95cab9570add5bab756eadd5bab656cad95b2b656aad15a2b4568ad159ab3566ac958ab1562ac558ab1562ac558ab1562ac1582b0560ac1582b0560ac1582b0560ac157aaf55eabd57aae55cab9572ae55cab956aad558ab1562ac558ab1562ac558ab1562ac556aad55aaa554aa9552aa554aa954aa9552aa554aa9550aa153aa754ea99532a654aa9552aa554aa95522a4548a8d512a2544a89512a1542a8550aa1542a814fa9f53ea7d4fa9e53ca794f29e53ca794ea9d53aa754ea9c538a714e29c538a714da9b536a694d29a532a654ca98530a614c29852ea5d4ba9752ca594b29552aa554a294526a4d49a93526a4d49a92524a4548a91522a414828f51ea3d4728d51aa3546a8d51aa314628c516a2d45a8b516a2d45a8b516a294528a514a2944a89512a2544a89510a1d43a8750ea1d4328650ca194328650ca1943285508a1142284508a1142284508a1142283506a0d41a83506a0d41a83506a0941282502a0540a81502a0540a81502a014027f4fe9fd3fa7f4fe9fd3fa7f4fe9f93f27e4fc9f93ea7d4fa9f53ea7d4f89f13e27c4f69ed3da7b4f69ed3d27a4f29e53ca794f29e53c2784f09e13ba774ee9d93b2764ec9d93b2764ec9d93b2764ec9d93b2764ec9d93aa744e89cd39a734e49c538a714e29c538a704e09c1382704de9bd37a6e4da9b536a6d4da9b13626c4d89ad35a6a4d49a93526a4d49a93526a4d49a9352694d29a534a694d29a5342684d09a1342674ce99d332654ca99532a654ca991322644c8991322634c6989312624c4989312624c298530a604c0981302604be9792f25e4bc9792ea5d4ba9752ea5d4ba9752ea5c4b696d2da5b4b69692d25a4b49692d2594b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584ae95d2ba574ae95d2ba564ac9592b2564ac9592b2554aa9552aa544a89512a2544a89512a2544a694d29a534a694d292524a494528a514a294528a514a2941282504a093d27a4f49e93d27a4f49e93926a4d49a93526a4d49a93526a4d49a93526a4d49892d25a4b49692d25a4b49692d2524a4929212424849092123a4748e9192324648c9192324648c9192324548a91522a4548a91522a4548a9152224348690d21242484909212424849092124148290520a414809012023f47e8fd1f23d47a8f51e23c4788f11e23c4768ed1da3b4768ed1d23a4748e91d23a4748e91ca394728e51ca394708dd1ba3746e8dd1ba3746e8dd1ba3746e8dd1ba3746c8d91b23646c8d51a2344668cd19a334668cd19a334668cd19a334668cd19a334668cd192324648c518a314628c11822f45c8b916a2c4588b11622c4588b11622c4568ad1522a4548a91522a4548a9152294528a514a284508a11422844e89d13a2644c8991322644c8991322644c8991322644a89512a2544a89512224448891122244488911222344688d11a234448891122244288510a2144288510a2144288510a204408811021f43e8790ea1d43a8710e21c4388710da1b43686d0da1b4368690d21a4348690ca194328650c21843085d0ba1742e85d0ba1742e85d0ba1742c8550aa154288510a21442884d0921242284508a1041e83d07a0f41e83d0720e41c8390720e41c83906a0c4188310620c41882d05a0a41482904a0941282504a094128210420740e81d03a0740e81d03a0740c8190320640a81502a044088110220440680d01a0340680d01a0340680901202404809012024048090120140280500a0140080100200400800ff9ff3fe7f8fe9fd3fa7f0fe1fc3f87f0fd9fb3f67e8fd1fa3f47e8fd1fa3f27e4fc1f73ee7d8fa9f53ea7d4fa9f53ea7d4fa9f53ea7d0f99f33e67ccf99f23e47c8f89f03e07c0f81f03e07c0f81f03e07c0f81f03e07bcf79ef3de7b8f71ee3dc7b8f71ee3dc7b8f71ee3dc7b8f71ee3da7b4f61eb3d67acf59eb3d47a8f51ea3d47a8f51ea3d47a8f51ea3d27a0f41e73ce79cf31e63cc798f31e63cc798f31e63ca794f29e53ca790f21e43c8790f21e43c678cf19e33c678cf19e33c6788f11e23c4788f11e13c2780ef9df3bc778ef1de3bc778ef1de3bc778ee9dd3ba774ee9dc3b8770ed9da3b4768ed1da3b2764ec9d93b2764ec9d93b2764ec9d93b2764ec9d93b2764ec1d83b075ceb9d73ae75ceb9d73ae75ceb9d73ae758eb1d63aa754ea9d53a8750ea1d33a674ce99d33a4748e91d13a2744e81d03a0740e79cf39c734e69cc398730e61cc398730e59cb39672ce59cb394728e51c9392724e49c9392724e49c9390720e41c8390720e41c838e71ce39c638c718e31c638c714e21c438870ce19c338670ce11c2384708e11c2384708e11c1382704e09c1382704e09c1382704e09c0380700e01bf37e6f8df1be37c6f8df1be37c6f8df1be37c6f4de1bc3786f0de1bc3766ecdd9ba3746e8dd1ba3746e8dd1ba3746e8dd1b93726e4dc9b93726e4dc9b93706e0dc1b83706dcdb9b736e6d8db1b536a6d4da9b536a6d4da9b53686d0da1b43666ccd99b33666ccd99b33646c8d91b23646c8d91b23646c4d89b13606c0d81af35e6bcd79ae35c6b8d71ae35a6b4d69ad3586b0d59ab3566acd59ab3566acd59ab3566acd51aa3546a4d49a93506a0d41a834e69cd39a734e698d29a534a694d29a434668cd19a334668cd11a2342684d09a1342684d09a0340680d01a034067ccf99f33e67ccf99f33e67ccf99f33e67ccf99f33c678cf19e33c678cf19e33c678cf19e33c678cf19e33c674ce19c33666ccd99b33666ccd99a334664cc99933065ccb99732e65ccb99732e65ccb99732e658cb19632c658cb19632c658ca99532a654ca99532a654ca19332664cc9993324644c8991322644c818f31e63cc798f31e63cc798e31c638c718e31c638c718e31c638c718d31a634c698c318630c598b316628c518a312624c4188310620c4188310620c4188310620c398730e61cc398730e61cc398730c618c318630c618c2985308610c218430660cc198330660cc1983306608c1182304608c1181302604c01802fe5f8bf17e2fc5f8bf17e2fc5f8bf17e2fc5f8bf17d2fa5f4be17c2f85ecbd97b2f65e8bd17a2f45e8bd1792f25e0bc1782ee5dcbb9762ea5d4ba9752ea5d4ba1742e85d0ba1732e65ccb91722e45c8b89712e25c4b89702e05c0b796f2de5bcb716e2dc5b8b716e2dc5b8b716e2dc5b8b716e2da5b0b616c2d85b0b616c2d85b0b596b2d65acb596a2d45a8b51692d25a4b49692d25a4b49692d25a4b41682d05a0b41682ce59cb39662cc598b31662cc594b29652ca590b21642c8590b21642c8590b21642c6588b11622c4588b09612c2584b01602c0580b01602c0580b01602c057caf15e2bc578af15d2ba574ae95c2b8570ad95b2b656cad95b2b656cad95b2b656cad95b2b656cad95b2b4568ad15a2b4564ac9592b2564ac9592b0560ab9562ac554aa9552aa554aa9552a8550aa1542a8550a99532a6548a91512a2544a814f29e53ca794f29e538a714d29a534a614c298530a594b296528a5149290520a414728e51ca394728e51ca394728e51ca314528a510a2144288510a2144288510a2144288510a2144286508a1142284508a0941282504a0941282504a0941282504a01402805009f93f27e4fc9f93e27c4f89e93d27a4f49e93d27a4f09e13c2784f09e13c2784f09e13c2764ec9d93a2744e89d1392724e09c1382704e09c1382704e09c1382704e09b93726e4d89b13626a4d49a1342684cc999332664c8991312604c0981302604c0981302604c09813025e4bc9792f25e4bc9792f25e4bc9792e25c4b89712d25a4b49692d25a4b49692c2584b09592b2564ac9592b2564a89512a2524a4949292524a09392724e49c9392624c498929242484909212424648c919232444889112124248490921242484909212404809011f23e4788f11e23c4788f11d23a4748e11c2384708e11c23846c8d91b2344688c9192324648c1182304608c1182304608c11823045c8b91722e4588b11622c4588b11622c4548a1142284508a11322444889112224448891122224448891122244488910220440881102204408810f21e43c8710e21c4388710e21c4348690d21a4348610c2184308610c21642c8590b2144288510a21442884909212424849082104208410720e41c8390720e41c8390620c4188310620c4188290520a41482904208410821042084108210420840c81903204408811012024048090120040080100200400801002004007f8ff1fe3fc7f8ff1fe3fc7f8ff1fe3fc7f0fe1fc3f47e8fc1f83f07e0fc1f83f07d8fb1f43e47c8f81f03e07c0f81f03e07b8f71ee3dc7b8f71ee3dc7b8f61ec3d47a8f51e83d07a0f41e63cc798f31e63cc798f31e43c8790f21e23c4788f01e03bc778ef1de3bc778ef1de3bc778ef1de3bc778ef1de3b8770ee1da3b4768ed1da3b0758eb1d63ac758ea1d23a4740e81d03a0740e81d03a0740e81d03a0738e71ce39c738e71cc398730e61ca394728e41c838c710e21c4388710e21c4388708e11c2384700e01be3786f0de1bc3786f0de1bc3786f0de1bc3786f0de1ba3746e8dc1b836c6d8db1b63686d0da1b43686d0da1b43646c8d91b23646c8d91b23646c8d91b23646c0d81ae3586b0d61ac3586a8d41a83506a0d41a634c698d31a634c698d31a634c698d31a634c698d21a2344688d11a2344688d11a2344688d11a0340680cf19e338670ce19a334668cd198330660cc198330658cb19632c658cb19632c650ca194328648c9190320640c8190320640c8190320640c819031c638c618c318630c518a314628c518830c618c3184308610c2184308608c1180300600bf17e2fc5f8bf17e2f85f0be17c2f45e8bd17a2f45e0bb1762ec5d8bb1762e85d0ba1722e45c8b91722e05c0b81702e05c0b81702e05b8b716e2d85b0b616c2d45a8b51682d0598b31662cc590b21622c4588b01602c0580af15e2bc578af15e2bc578af15e2bc578ae15c2b8570ae15a2b4568ac1562ac550aa1542a8548a91522a0540a81502a0538a714e29c538a714e298530a614c298530a614c298528a514a294528a514a294528a514a294520a414828c518a2144288510a1142284508a1140280500a01402804f89f13e2784f09e13c2784f09d13a2744e89d13a2704e09c13626c4d89b1342684c8991322644c8991322644c8991322644c8991322604c09812e25c4b89712e25c4b09612c2584b09612c2544a89412624c490921242484909212424448891122244480901202404809012023c4788f11e23c4788f11e2384708e11a2344688d1182304608b1162284508a1142284508a114228448881102204388710e21c4388710e21c4388710e2184308610c2184308610a2144288410820c41883106208410821042084088110220040080100200400800fe1fc3f87e0fc1f83f07e0fc1f83f07e0fc1f83e87c0f81f03d87b0f41e43c8780f01e03c0780f01e03c0780f01e03c0780ee1dc3b8770ee1dc3b8770ee1d83b0760ea1d43a0740e81cc398730e61cc398720e21c4388710e21c4380700e01bc3786e0dc1b83706e0dc1b83686d0da1b43686c0d81b03586b0d61ac3586b0d61ac3586b0d61ac350690d21a0340680ce198330660ca194328640c8190320640c8190320640c618c318630c6188310620c2184308610c2184300600c0180300600c01803005f0bc1782e85d0ba1742e05c0b816c2d85b0b41682c8590b21602c0580ae15c2b8570ae15c2b8570ae15c2b8570ae15c2b8570ae15c2b8560ac1542a0540a6148290510a2144288510a2144280500a01402804f09c1382704e09c1342604c09812c2584b09612c2584a09412424849092120240480901202404708e11c2384708e11c2384708e11c2384708e1182304608c114228440881102184208410821042082104208400801001f83f07e0f81e83d07a0f01e03b0740e81d0390720e41c8390720e41c8390700e01c03706e0dc1b83706c0d81b03606c0d81b03506a0d41a8350680d01a0340680d0198320640c8190320640c4188310620c4180300600bc1702e05c0b81702e05a0b41682c0580b01602c0560ac1582b0560ac1582a0540a81502a0540a81502a0540a81502a0540a4148290500a0140280500a0140280500a01382704c0941282504809012024048090120240480901202304608c110210420801002004007c0f81f03c0780e81d03a0700d81b03606c0d81a0340680d01a0340680d01a0340640c8180300600b81602c0580a8150280500a01302404809012024044080100200400800f01c0380680d01a0340680d01802c0580b0140280500a014024048090100200400700e01c0380600c0140200400800c0180200400800800)) else (if r<13 then (if r<11 then 0x4fb9f53ea7d4fa9f53ea7ccf99f33e67ccf99f33e67ccf89ef3de7b4f69ed3d67acf59e93ce79cf39e53ca794f29e53ca794f29e53ca794f19e33c678cf09e13be774ee9dd3ba774ee9dd3ba774ee9dd3ba76ced9db3b676cec9d93b275ceb9d73ae754ea9d53aa754ea9d33a674ce99d33a2744e89cf39e73ce79cf39e734e69cd39a734e69cd39a734e69cb39672ce59cb396724e49c938e71ce29c538a714e19c3386704e09bf37a6f4dd9bb3766e4dc9b936e6dcdb9b736e6dcda9b536a6d4d99b33666ccd99b33666ccd99b13626c4d79af35e6bcd79ad35a6b4d69ab3566acd59ab3566acd59ab3566acd49a93526a4d49a93526a4d49a934e69cd29a534a68cd19a334267ccf99f33e67cce99d33a66ccc999332664cc999332664cc999332664cc99932e654ca99332664cc898f31e63cc798f31a634c698b31662cc598b31662cc598b31662cc598b312624c4989312624c4989312624c498930e61cc398530a60cc09812fe5fcbf97f2fa5f4be97b2f65ecbd97b2f65e4bc9772ee5dcbb9772ee5dcbb9772ee5dcbb9772ea5d4ba9752ea5ccb99732e65c4b896f2da5b4b696b2d65acb596b2d65a4b49692d25a4b39652ca594b29652ca594b29632c2584b09612c257cae95d2ba574ae95b2b656cad9592b2564ab9572ae554aa9552aa554a99532a654ca99532a6544a89512a2544a794f29e53ca794f29e534a694d29a534a594b29652ca4949292524a494728a514a294528a514a1943282504a093f27e4fc9f93f27e4fc9f93f27e4f49e93d2764ec9d93b2764e49c9392724e49c93726e4dc9a9332664cc999332624c49893125e4bc9792f25e4bc9792f25e4bc9792d25a4b49692b2564a49392724e4949292524a4949292524a4949292524a48c91923242484909212424848f91f23e47c8f91d23a4748e91d23a4748e91d23646c8d91b23646c8d91b23646c8c91922e45c8b91722a4548a91522a4548991322243c8790f21e43c8790d21a4348690d21642c8590920e41c8390720e4148290520a40c81901202404809012023fc7f8ff1fa3f47e8fd1f63ec7c8f91f23e47c8f91ee3dc7b8f51ea3d47a8f31e63cc798f31e63c4788ef1de3bc778ed1da3b4758eb1d23a4748e91ce39c738e71ce394728e51ca38c718e31c2384708e11c2384708e11c2384708e11c2384708e11c237c6f8df1be37c6f8df1be37c6f8df1be37c6e8dd1b636c6d8db1b636c6d8d91b23646c8d91ae3546a8d51aa354698d31a6344688d11a2344688d119e33c678cf19e334668cd19a334668cd19a334668cb19632c648c9192324648c918e31c638c718e314628c518a314628c518a314628c318630c608c1182304608bf17e2fc5f8bf17e2fc5e8bd17a2f45e8bd17a2f45d8bb1762ec5d8bb1762ec5d8bb1762ec5d8bb1762ec5d8bb1722e45c8b91722e45c8b91722dc5b8b716a2d45a8b31662cc598b11622c4588b11622c4588b11622c4588b11622c4588b11622bc578ad1562ac548a91522a4548a91522a4548a91522a4538a714e29c528a514a294528a514628c518a1142284508a114227c4f89f13e27c4e89d13a2744e89d13a26c4d8991322644c8991322644c8991322644c89712e25c4a8931262444889111e2344688d11622c4588b11622c4588b1122244488910e21c4388710e2144288510a20c4188110220440881102204408810fe1f43e87b0f61ec3d87b0f61ec3d87b0f61ec3d87b0f61ec3c8770ee1dc3b8770ee1d43a8750e61cc398710e21bc3686d0d61ac3586b0d21a4348670ce194318630c618c318630c618c3085f0be17c2f85f0ba1742e85d0ba1742d85b0b616c2d85b0b616c2d8590b21642b8570ae15c2b8570aa1542a8550a614c298530a614c2885109e13c2784f09e13c2784f09e1342684d09a12c25849092124248490921242384708a1142284508610c21843086104208410820fc1f83f07e0fc1e83d07a0f41e83d07a0ec1d83b0720e41b83706e0d41a83506a0d41a83506a0d41a83506a0d41a83506a0d41a8330660cc188310620c4188310620c4188310620c41782f05e0bc1682d05a0ac1582904e09c1382504a0941282504a0941282504608c1081f03e07c0e81d03606c0d81b03606c0d81b0360640c81902e0540a81302604c0981302604c088110220440881101e03c0780f01e0340680d01a02c058090120240480901202404809012024048090120240380500a00c0080100200400800ffdffbff7fcff9ff3fd7faff5febfd7f8ff1fe3fb7f6fedfdbfb7f6fe9fd3fa7f4fe5fcbf87f0fe1fbbf77eefddfbbf77eefddfbbf77eefddfbbf77eefddfb3f67ecfd5fabf47e8fd1f9bf37e6fcdf9bf37e4fc5f8bf17e0fc1f83f07e0fbdf73ee7dafb5f6bed7dafb5f6bed7dafb5f6bed7dafb5f6bed7dafb5f63ec7d8fb1f63ec7d6fa9f53ea7d4fa9f4be97d2fa5f43e87d0f9df3be77cef9df33e67ccf95f2be57caf95f2be57c8f91f23e37c6f8df1be37c6f8df1be27c4f89f13e27c4f85f0be17c0f81f03e07c0f81f03e07c0f81f03e07c0f81f03e07c0f81efbdf7bef7def3de7bcf79ef3de7bcf79ef3dd7baf75eebdd7baf71ee3dc7b6f6ded3da7b4f65ec3d87b0f61ec3d87aef5debbd77aef5deb3d67acf59eb3d67acf59eb3d67acf59eabd57a8f4de9bd37a6f4de9bd37a6f4de9bd37a6f4de9bd37a6f4de9bd27a4f49e93d27a2f45e8bd17a2f45e8bd07a0f3de7bcf79cf39e73ce79af35e6bcd79af35e6bcd79af31e63cb796f2de53c9792f25e43c8790f21e43c778cf19e2bc578af15e2bc578af15e2bc4786f0de1bc3786f0de1bc3784f05e0bc1782f05e0bc0780efddf3be77cef9df3be77cef9df3be77cef9debbd778ef1de3bb776eedddbba774ee9dcbb9770ee1dc3b8770ee1dbbb776eedddbbb776eedddbbb776eedddbbb776eed9db3b676ced5dabb5768ed1da3b4768ed1da3b4766ecdd9bb2764ec9d93b1762ec5d83b075eebdd7bae75ceb9d6bac758eb1d5bab756eadd5bab756eadd5bab756eadd5bab756eadd5bab756eadd5baa754ea9d53aa752ea1d43a874ee9dd3ba774ee9dd3ba774ee9dd3ba774ee9dd3ba674ce95d2ba574ae95d2ba574ae95d2ba574ae95d2ba574ae91d23a4746e8dd1ba3746e8dd13a2744e85d0ba1742e85d039f73ee7dcfb9f73ce79cf39e73ce79cf39d73ae71ce39c738e71ce39c738e71ce39c738e71ce39c738e6dcdb9b736e6dcdb9b736e6dcdb9b736e6dcdb9b734e69cd39a734e65cc398730e5dcbb9772ce59cab9572ae51ca394726e4dc9b93724e49c8b90720e41c839071ee3dc7b8e71ce39c738d71ae35c6b8d71ae35c6b8d71ae35c6b8c718e31c5b8b714e29c5389710e21c4388710e1dc338670ce15c2b85708e11c2384708e0dc1b83706e0dc1b83704e09c1382704e05c0b81702e05c0b80700e01c0380700dfdbfb7f6fcdf9bf37e6fcdf9beb7d6fadf5beb7d6f8dedbdb7b6f6dedbd37a6f4de5bc3786f0de1bc3776eedddbbb766ecdd9bb3766ecdd9bb3766ecdd9bb3756eadd5bab756eadd5bab756eadd5bab756eadd1ba3746e6dc9b93716e2dc5b83706e0dc1b7b6f6dedb9b736d6d8db1b636c6d8db1b636c6d8dadb5b6b6d4da9b536a6d4da9b536a6d4da9b536a6d4da9b53696d2da5b43686ced9db3b676ced9db3b676ced9db33666ccd99b33656cad95b2b656cad95b2b656c8d91b23646c6d8db13626c4d85b0b616c2d81b03606c0d81afb5e6bcd79af35e6bcd79af35e6bad75ae35c6b8d6dad35a6b4d69ad35a6b4d69ad3596b2d65ac3586aed5dabb576aed5dab3556aad55aab556a8d4da9b526a2d45a8b516a2d45a83506a0d41a834f69cd39a734e69cd39a734e69cd39a734e69ad35a634c698d2da5b4b694d29a5349692d25a4b48690d21a3b4768ed1da3b4768ed1da3b4768ed1da3b4768cd19a334568ad15a2b4568ad15a2344688d0da1b43686d0da1b42684d09a1342684d05a0b41682d05a0b41682d01a0340680d01a033f67ecfd9fb3e67ccf59e33c678cf19e33c678cf19db3a674ce99d33a674ce99d33a672ce59c338670cdd9bb3766ecd99b33666ccd99b33666ccd99b33666ccd99b33666ccd99ab3566acd59a334668cd19a334668cd19a334668ccd99b33664cc598b31662cc598b31662cc598b31660cc19832f65ecbd97b2f65ecbd9732e65ccb99732e65ccb99732d65acb596b2d658cad95b2b656cad95b2a654ca99532a654ca995329650ca194328650ca193b2764cc999332564ac9592323646c8d91b23646c8991322644c8991322644c8590320640c8190320640c819031f63ec7d8fb1f63ec7d8fb1f63ec7d8f31e63cc798eb1d638c718e31c636c6d8db1b636c698d31a634c698d319632c658cb19632c658cb19632c658cb19632c658cb19632c618bb1762ec598b31662ac558ab1562ac558ab1562ac518a314628c518a314628c518a314628c518a314628c518a313626c4d89b13626c4d89b12624c4988b10620c4187b0f61ec3d87b0f61cc3986b0d61ac3586b0d61ac318630b614c298530a614c2584b09612c218430860ec1d8330660cc198330660cc198330660ac1582b04608c1182304606c0d81b02604c0981302604c0980b01602c01803005febfd7faff5febf97f2fe5fcbf97f2fe5fcbf97f2fe5fcbf57eafd5f8bed7dafb5f6bed7d2f95f2be17c2f85f0be17c2f75eebdd7baf65ecbd97b2f65ecbd57aaf55eabd57aaf55eabd57aaf55e8bcd79af25e4bc9792f25e4bc9792f25e4bc9792f25e4bc978af15e2bc1782f05e0bbd77aef5debbd77aee5dcbb976aed5dabb576aec5d8bb1762ec5d8bad75aeb5d4ba574ae95d2ba5742e75ceb9d73ae75ccb99732e65ccb9972ae55cab9572ae55cab9572ae45c6b8d712e25c4b8570ae15c0b81702e05beb7d6fadf5beb7d6fadf5beb7d6fadf5beb7d6fadf5beb7d6f2de5bcb756eadd5bab756eadc5b8b716e2dc5b8b716e2dc5b8b716dadb5b6b696cad95b2b616c2d85b0b616c2d75aeb596b2d65aab556aad55a8b516a2d45a8b4d692d25a4b49692d15a0b41682d05a0b41682d059eb3d67acf59eb3d672ce59cb39672ce59cb3566acc598b31662cc598b3165acb596b29652c9592b2564ac9592b21642c858eb1d63ac758cb19632c658cb1562ac558ab1562ac558ab1562ac558ab11622c4588b11622c4588b11622c4588b11622c4588b11622c3586b0d612c2584b0560ac1582b0560ac1580b01602c0580b01602c057eafd5fabf57eafd5f2bd57aaf15e2bc576aed5dabb576aed5daba574ae55c2b8570ae15c2b8570ae15bab656cad95b2b656cad55aab556aad55aab556aad15a2b4568acd59ab2562ac5582b0560ac1582b0560ac1582b0560ac157aaf55eab956aad55aab556aad55aab556aad55aab5562ac558aad55aab556aad55aab556aad55aab556aa9552a9550aa1542a8550a9d532a654ca99532a554aa95522a4548a91522a4548a91522a4548a9151aa3546a8d51aa3546a8d51aa2544a89512a1542a814fa9f53ea7d4fa9e53ca794ea9d53aa754e29c538a6d4da9b534a694ca99532a654c298530a5d4ba9652ca594aa94528a514a294528a4d49a93524a4949291522a4548290520a414828f51ca394728d51aa354628c516a2d45a8b516a2d45a8b516a2d45a8b514a2544a89510a2144288510a2144288510a214428850ea1d4328650ca194328650aa1142284508a1141a83506a0d41a83506a0d41a83506a0d41a83506a0d41a83506a0d41a82504a0941281502a0540280500a01402804fe9fd3fa7f4fe9f93ea7d4fa9f53ea7d4fa9f53ea7c4f89f13e27c4f89f13e27c4f89f13e27b4f69ed3da7b4f69ed3da7b4f69ed3da7b4f69ed3da7b4f49e93d2794f29e53c2774ee9dd3b2764ec9d93b2764ec9d93b2764ec9d53a2744e89d13a2744e69cd39a724e49c9392724e29c538a714e09c137a6f4de9b93726e4da9b536a6d4da9b536a6c4d89b13626c4d89b13626c4d89b135a6b4d69ad3526a4d49a93526a4d29a5342684d09a1342684d09a1342684ce99d33a664cc999332664cc99532a654ca995322634c698d31a634c698d31a634c4989312624c498530a614c09813025f4be97d2f25d4ba9752ea5d4b89712e25c4b696d2da5b4b696d2da5b4b696d2da5b4b49692ca594b29652ca594b29612c2584b09612c2584b095d2ba574ae95d2ba574ae95d2ba574ae95d2b2564aa9512a2534a694d29a524a494928a514a093d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4e49c9392724e49a93526a4d49a93526a4d49a93526a4d49a93526a4c49692d25a4b4969292524a49492524a48490921242484909212424848e9192324648a91522a4548a9152224448890d21a4348690d21a434869092124248290520a4148290520a414829011fa3f47e8fd1fa3f47e8fd1fa3e47c8f51ea3d4788f11e23c4788f11da3a4748e91d23a4728e11c2384708e11c2384708e11ba3746e8dd1ba3746c8d91aa3546a8d11a2344688d11a2344668cd19a324648c9192324628c518a304608c1182304608c117a2f45e8b91722d45a8b516a2d45a8b51622c4568ad15a2b4568ad1522a4548a91522a4548a91522a4528a514a294528a514a294528a1142284508a11422845089d13a2744e89d13a2644a89512a2544a8951222444888d11a2344688d11a2244488910a2144288510a204408811022044087d0f21e43c8750ea1d43a8750ea1d43a8710e21c4388710e21c43686d0da1b4368690ca194328650ca194328650ca194328610c21842e85d0ba1642c8590b21542a8550aa1542a8510a2134248490921242484508a1142284108210420841082104208410821042083d07a0f41e83d0720d41a8350620c41682d05a0b4148290520a4148290520a4148290520941282504a0941282504a094108210420840e81d03a0740e81d03a0740e81d03a0740e81d03a0740e8190320640c8190320640c8190320640c81502204408811022044088110220340680d01a03404809012024048090120240480900a0140280500a0140280500a0140280500a0140280500a0140280500a0140280500a0140280500a0140280500a004007fcff9ff3fc7f8ff1fd3f87f0fe1fc3f87f0fe1fc3f87ecfd9fa3f47e8fc9f93f27e4fc1f83f07e0fc1f73ec7d8fb1f63ec7d8fb1f63ec7d4fa9f53ea7d4fa9f53ea7d4fa9f53e87ccf99f33e47c8f91f13e27c4f89f13e07c0f81ef3de7bcf79ef3de7bcf79ef3dc7b4f69ed3da7b4f69ec3d87b0f61ec3d87b0f61eb3d67acf59eb3d67acf51ea3d47a8f51ea3d27a4f41e83d07a0f41e83d07a0f41e83ce79cf31e53ca794f21e43c8790f21e43c8790f21e43c878cf19e33c4788f11e23c4788f11e23c4788f11e23c2784f09e03be77cef1de3bc774ee1dc3b8770ee1dc3b8770ee1dc3b8770ee1dc3b6768ed1da3b4768ed1da3b4768ec9d93b2764ec9d93b0760ec1d83b075ceb9d73ae758eb1d63ac758ea9d43a8750ea1d43a674ce99d33a674ce91d23a4744e89d13a2744e89d03a0740e81cf39e73ce79cf39e73ce79cf39c738e71cd39a734e61cc398730e61cc39672ce59cb39672ce59cb394728e51c9392724e49c9392724e49c9392724e49c9392724e41c8390720e41c839071ce39c738e71ce31c638c718e31c638c714e29c538a714e21c4388710e21c438670ce19c2382704e09c1382700e01c0380700e01c0380700e01bf37e6fcdf9bf37e6f8df1be37c6f8df1be37c6f8df1be37c6f4de9bd3786f0de1bc3786ecdd9bb3766e8dd1ba3726e4dc9b93726e4dc9b93726e4dc9b83706e0dc1b736e6dcdb9b736e6dcdb9b636c6d8da9b536a6d4da1b43686d0da1b33666ccd99b33666ccd99b33666ccd99b33646c8d91b13626c4d89b13606c0d81b035e6bcd71ae35c6b8d71ae35a6b4d69ad3586b0d61ac3586acd59ab3566a8d51aa3546a8d51aa3546a8d49a935069cd39a634c698d31a634c698d31a634c694d29a4348690d19a3346688d11a2344684d09a1342684d09a1342684d01a033e67ccf99f33e67ccf99f33e678ce99d33a674ce99d33a674ce19b33666ccd99b336668cd19a332664cc999332664cc198330660cc19832e65ccb19632c658cb19632a650ca19432664cc999332664cc9192324648c9192324648c9192324648c9192324644c8991322644c8991322644c819031e63cc798e31c638c718e31c638c718e31c634c698d318630c618b31662cc598b314628c518a314628c5189312624c4989312624c4989312624c4989312624c4188310620c4188310620c4188310620c398730e61cc398630c618c318630c614c2184308610c218430660cc198330660cc1983304608c1182302604c01803005fcbf97f2fe5fcbf97f2fc5f8bf17e2fc5f8bf17e2fa5f0be17c2f85f0be17b2f65ecbd97b2f65e8bd17a2f45e8bd17a2f45e8bc9792f25e4bc9792f05e0bc1782f05e0bc1782f05dcbb9772ee5dcbb1762ec5d4ba1742e85d0ba1742e85d0ba1732e65ccb91722e25c4b89712e25c4b89702e05c0b81702e05bcb796f2de5bcb796f2de5bcb796f2de5bcb796e2dc5b8b716d2da5b0b616c2d85b0b616c2d85b0b596b2d65a8b49692d05a0b41672ce59cb39672ce59cb39672cc598b31662cc598b29652ca594b29652c8590b21632c658cb19632c6588b11622c4588b11622c2584b09612c2584b09612c0580b01602be57caf95e2bc578af15e2bc578af15d2b8570ae15b2b6568ac9592b2564ac9592b2564ac9592b2564ac9592b2560ac1582b0560ac1582b0560ac1582b0560ac1572ae55cab9562ac558ab1562aa554aa9552a8550aa1532a6548a89512a2544a89512a0540a81502a0540a81502a0540a81502a0540a794f29e53ca794f29e53ca794e29c538a694d29a534a694d29a530a614b294528a514a294528a514a292520a414828e51ca394728e51ca314628a514a2944288510a214328650ca1943284504a0940280500a013f27e4fc9f93f27c4f89f13d27a4f49e13c2784f09e13c2784ec9d93b2764ec9d93b2764e89d13a2744e49c9392724e49c13726e4dc9b93726e4dc9b93726c4d89b13626c4d49a93526a4d49a93526a4d49a93526a4d49a93526a4d09a1332664cc999332664cc999332664cc999332664cc999322644c8991322624c4989312624c49812f25e4b89712e25a4b49692d2584b09612c2584ac9592b2564a89512a2544a8951292524a49412825049c9392724c4989292524a4949292524a4949292524a49492924248490921242484909212424849091922244488911222424849092023e47c8f91e23c4788f11e23c4788f11d23a4748e91d23a4748e91d23a4708e11c2384708d91b2364688d11a2344688d1192324648c11722e4588b11622c4588b11622a4548a91522a4548a11422644c89912224448891122244488891122244088110220440881102204408790f21c4388710e21c4388710e21c4348610c2184308610c2184308590a2144288510a2144288510a214428851092124248490921042084108210420841082104208410821041c8390720e41c8310620c4188310620a414829052084108190320640c811022044088110220440880900200400801001fe3f87f0fe1fa3f47e8fc1f83ec7d8fb1f43e87d0fa1f23e47c8f81f03e07b8f71ee3dc7b8f71ee3dc7b8f61ec3d87b0f61ea3d47a8f41e83d07a0f41e83d0798f31e63c8790f11e03c0780f01e03bc778ef1de3b8770ee1da3b4768ed1da3b4768ed1da3b4768ec1d83b0760ec1d83ac750ea1d23a4748e91d23a4748e91d23a4740e81d03a0740e71cc398730e61cc394728e51ca394728e51ca394728e51ca390720e41c8390720e41c638c710e21c4388710e21c4388710e11c0380700e01c0380700e01c037c6f8de1bc3786f0dd1ba3746e8dd1b83706e0dc1b83706d8db1b636c6d8db1b636c6d8da1b43686d0da1b43646c8d91b23646c8d91b03606c0d71ae35c6b0d61aa3546a8d51aa3546a8d51aa3506a0d41a634c698d31a634c698d31a634c698d31a634c698d31a4348690d21a4344688d11a2344688d01a0340678cf19e33c678cf19e33c678cf19e33c678ce19c334668cd19a334668cc198330660cc19832c658cb194328650ca194328648c9192324648c9192324648c9192324640c8190320640c8190320640c718e31c638c618c318630c618c314628c518a314620c4188310620c418630c618c3184308610c2184308610c2182300600bf17e2fc5f0be17c2f85e8bd17a2f05e0bb1762ec5d8bb1762e85c8b91722e45c8b91702e05b8b616c2d85b0b616a2d05a0b41662cc590b21642c4588b11602c0580b01602c0580b01602c0580b01602bc578ae15c2b8570ae15c2b8570ae15a2b4568ad1582b0558ab1562ac558ab1562a8550a91522a4548a81502a0540a815029c538a714e29c538a714e298528a5148290520a3144288510a2144284500a014027c4f89f13e27c4f89f13e27c4f89f13c2784f09d13a2744e89d13a2744e89d13a2704e09c1382704e09c13826c4d89b13626c4d89b13626c4d09a1342684d09a1342684d0991322644c8991322644c8991302604c0981302604c0981302604b89712e25c4b89612c2584b09612c2544a09412824c49893124248488911222444889112224448891122244480901202404788f11e23c4788f11c2384708e11c2344608c11622c4588a1142284508a114228448891122204408710e21c4388710e21c4388710e21c4388710c2184308510a2104208410821042084108210418821042084108210420841082102204408801001fc3f87f0fe1f83f07e0fc1f83f07e0fc1f83e87d0fa1f43e87c0f61ec3d87b0f61ec3d87b0f61ec3d87a0f41e83d0790f21e43c8790f01e03c0780f01e03b8760ec1d43a8750e81d03a0730e41c8390710e21c4380700e01c0380700e01c03786e0dc1b83686d0da1b43686d0da1b43606c0d81b03606c0d81b03606b0d41a8350690d21a0340680d01a0340680d01a0340680d019c330660ca194328640c8190320640c8190318630c4188310620c4188310610c2184308610c21803005f0bc1782f05e0bc1782f05e0bc1782f05d0b81702d85b0b61682d05a0b41642c8590b01602b8560ac1582b0560ac1582b0560ac1582b0550aa1502a0540a81502a0540a8150298530a614c290520a4148290520a2144280500a0140280500a013c2784e09c1382684d09a1342684d0981302604c09612c2584b0961282504a0941282504a0941282504a0941242404808e11c2384708e11c2384608c1182304608a1102204408610c218430861082084108210420841082104200400800fc1f83f07c0f81f03e07a0f41e83d07a0f41e03c0780f01e03b0760ec1d83a0740e81d03a0720e01c0380700e01c0380700e01c03806e0dc1b83606c0d81b03606c0d81b03606c0d41a8350680d0198320640c8190320640c4188310620c4180300600bc1702e05c0b81702d0580b01602c0580b01582b0560a8150290520a41402704e09c1382704c0941282504a0941282504a09011823046088110220440881102104208410821040080100200400801001f03e07c0f01e03a0740e81d0380700e01b03606c0d81b03606c0d81a0340680c8190320640c8190320600c01702e05c0b81702e0580b01602c0540a8140280500981202404809012022040080100200400780f01e0380700e01a0340680d01a0340680d01a0300580b01402805009012024048080100200380700e01c0380700c0180280500a010020040080100200300600c0100100200000000 else 0x4ff9fd3fa7f4fd9fb3f67ecfd9fb3f67ecfc9f93f27e4fc9f93f27dcfb9f73ee7dcfa9f53ea7ccf99f33e67ccf99f13de7bcf79ef3de7bcf79ef3de7b4f69ed3d67acf49e93d279cf39e73ce79cf39e53c678cf19e33c678cf19e33c2784f09e13c2784f09e13c2784f09e13c2784f09e13be77cef9df3be77cee9dd3ba774ee9db3b676cec9d73ae754ea9d53aa74ce99d33a674ce89cf39e73ce79cf39e73ce79cd39672ce59cb39672ce49c9392724e49c9392724e49c9392724e49c939271ce39c538670ce19c338670ce09c1382704e09c1382704df9bd37a6f4de9bd3766e4dc9b93726e4dc9b93726e4dc9b936e6dcdb9b53666ccd99b13626c4d79af35a6b4d69ad35a6b4d69ad35a6b4d69ad35a6acd59ab3526a4d49a935269cd39a734e69cd39a534a694d29a534a68cd19a334267ccf99f33e67ccf99d33a674cd99b33666ccd99b33666ccd99b336664cc99932e654ca99332664cc999332664cc8991322644c8991322644c8991322644c899132263cc798f31e63cc798d31a62cc598b316624c498930e61cc398730e61cc398730e61cc398530a614c298530a614c298530660cc1981302604bf97d2fa5f4bd97b2f65ecbd9792f25e4bb9772ee5d4ba9752ea5d4ba9732e25c4b89712e25c4b89712de5bcb796f2da5b4b696d2da5acb49692d25a4b49692d25a4b49692d259cb39672ca594b29652ca594b19612c2584b09612c257caf95d2b656cad95b2b656cac9592b2564ac9592b2564ac9592b2564ac9592b255cab9572ae55caa9532a6544a895129e53ca794f29e53ca794f29e53ca794f29a534a694d29a534a694b29652ca494929251ca394728a514a1943286504a09412824fc9f93f27e4fc9e93d27a4ec9d93b2764e49c9392724e49c9392724e49c93926e4dc9b93726e4dc9b93526a4d49a93526a4cc999332664cc999332664cc989312624c4989312624c4989312624bc9692d25a4b49692b2564ac9492925249c9392724a4949292524648c9092124247c8f91f23e47c8f91f23e47c8f91d23a46c8c91923245c8b91722e45c8b91722e45c8b91722a44c8991322644c8991322644c8891122243c8790d21a4348690b2164248490920e41c8390720e41c8390720e41c8290520640c81903202404809012023fc7e8fd1fa3ec7d8fb1f63ec7c8f91f23e47c8f91ee3d47a8f31e63cc798f31e63cc798f31e63cc798f31e63cc798f31e63cc798f31e63cc798f31e63cc798f11e23c4788f11e23c4788ef1de3bc778ed1da3ac748e91d239c738e71ce39c738e51ca394728e51ca394728e51c638c718e31c6384708e11c2384708e11be37c6e8dd1ba3746e8dd1b636c6d8db1b23646c8d91b235c6a8d51aa3546a8d31a634c698d31a6344688d119e33c678cf19e33c678cd19a334658cb196324648c9192324648c9192324648c919231c638c518a314628c518a30c618c318630c618c318630c608bf17e2fc5f8bf17a2f45e8bd17a2f45e8bb1762ec5d8bb1762ec5d8b91722e45b8b516a2d45a8b516a2cc598b11622c4578af15e2bc578af15e2bc578af15e2bc568ab1562ac558ab1562a4548a91522a4538a714e29c538a714e29c538a714a294528a31462844f89f13e27c4f89d13a2744e89d13a2744e89d13626c4d89b1322644c89913225c4b89712e25c4b89512a2544989312624448891122244488911222444889112223c4688d11622c4588b11622c4588b11622c4588b11622444889112224448891122244388710a214428831022044088110220440881102204408810fe1fc3e87d0fa1f43e87d0f61e43c8790ee1dc3b8770ee1dc3b8770ee1dc3b8750ea1d43a8730e61cc388710e21c43886f0de1bc3686d0da1b43586b0d61a4348670ce19c328650ca194318630c618c318630c618c318630c618c318630c6184308610be17c2f85d0ba16c2d85b0b616c2d85b0b616c2d85b0b616c2c8590ae1542a8550aa154298530a614c298530a2144288510a21442784f09e1342584b09612c2584b09612c2584b0961242484909211c2384708e11c2384708e11c2284508610c218410821042083f07e0fc1f83f07e0f41e83d07a0f41e83d07a0f41d83b0720e41c83906e0dc1a83506a0cc198330660cc198330620c4188310620bc1782f05a0ac1582b0560ac158290520a4148290520a41482904e09c1382704e09c1382704a0941282504a0941282304608c11823046084108210420840f81f03e07c0e81d03a06c0d81b0320640c81903205c0b81702a0540a81502a0540a81502a04c0981302604c09813022044088110220440881102203c0780f01e03c0780f01e03c0780f01e03c0780d01a0340680d01a0340680d01a0340680d01602c048090120240480901201c0380700e01c0280500a0140180300600c01801002004007feffdffbff7feff9ff3fe7faff5febfd7faff5febfc7f8fedfdbfb7f6fedfdbfb7f6fedfd3fa7f4fe9fcbf97f2fe1fc3f87eefddfbbf77eefddfbbf77eefd9fb3f67ecfd9fabf47e8fcdf9bf37e4fc9f93f27e4fc9f93f27e4fc9f93f27e4fc9f93f17e2fc5f8bf17e2fc1f83f07e0fc1f83f07e0fc1f83f07e0fc1f83f07defb9f73ee7dafb5f6bed7dafb5f63ec7d8fb1f63ec7d8fb1f5beb7d6fadf5beb7d4fa9f53ea7d4fa9f53ea7d4fa9f4be97d0fa1f43e87d0fa1f43e77cef99f2be57caf91f23e47c8f91f23e37c6f8df1be37c4f89f13e17c2f85f03e07c0f81f03e07c0f81f03e07bef7defbde7bcf79ef3de7baf71ee3dc7b8f71edbda7b4f69ed3da7b4f69ed3d97b0f61ec3d87b0f61ec3d87b0f5debbd67acf59eabd47a8f51e9bd37a4f45e8bd07a0f41e83d07a0f41e7bcf79ef3de7bce79cf39e73ce79cf35e6bcd798f31e63cc796f2de5bcb796f29e4bc9792f25e4bc9792f25e4bc9792f21e43c8790f21e43c8790f21e3bc678cf19e2bc578af11e23c4788f11e23c4788f0de1bc3786f0de1bc2784f09e13c1782f05e0bc1782f01e03c0780f01e03bf77eef9debbd778ef1de3bc776eedddbbb776eedddbbb774ee9dd3ba774ee9dcbb8770ee1dbbb776eedddbbb776ced9dabb576aed5dabb576aed5dabb576aed5dabb576aed5dabb576aed5dabb5768ed1da3b4768ecdd9bb3764ec9d93b2764ec9d93b1762ec5d83b0760ebdd7baf75eebdd73ad75aeb5d63ac756eadd5bab756eadd5bab756eadd53aa754ea9d53aa754ea9d53a9752ea1d43a874ee9dd3ba774ce99d2ba574ae91d23a4748e91d23a3746e8dd1ba3746e89d13a2744e89d13a1742e85d0ba1742e85d0ba1742e81d03a073ee7dcfb9f73ee7dcf39e73ce79cf39d73ae75ce39c738e6dcdb9b736e69cd39a732e65ccb99732e61cc398730e61cc398730e61cc398730e61cc39872ee59cb39672ce59cb39572ae55cab9572ae51ca393726e4dc9b93726e4dc9b93726e49c9392722e45c8b91722e45c8b91722e45c8b91720e41c7b8e71ce39c6b8d718e31c638b716e2dc5b8a714e29c538a714e25c4b89712e25c4b88710e21c3b8770ee1dc3b8770ee1dc338670ce19c338670ce19c338670ce19c2b84708e11c2384708e11c2384706e0dc1381702e05c0380700e01c0380700e01c0380700e01c03806fedf9bf37d6fadf5beb7d6fadf5be37c6f8df1be37b6f6dedbd37a6f4de5bc3786f0dddbbb776eedddbbb766ecdd9bb3766ecdd9bb3766eadd5ba3736e6dc9b93726e4dc9b93726e4dc9b93716e2dc1b83706e0dc1b836f6dedbdb7b6f6dedbdb7b6f6dedbdb7b6f6dcdb9b6b6d6dadb1b636c6d8db1b636c6d8db1b636b6d6dadb5b6b6d4da9b536a6d4da9b4b686d0da1b3b676ccd99b33666cad95b2b656cad91b23646c8d91b23646c8d91b1b636c6d8db1b636c4d89b13626c2d85b0b616c2d81b03606c0d7dafb5e6bad75aeb5d6bad75aeb5d6bad71ae35c6b8d71ae35c6b8d6dad35a6b4d69ad35a6b4d69ad3596b2d65ac3586aed59ab3566acd59ab3566acd59aab556a8d51aa3536a6d4da9b536a6d49a93526a4d49a93526a2d45a8b516a2d41a835069ed39a734e69cd39a6b4d69ad35a6b4d69ad35a6b4d698d31a634c698d31a634c698d31a634c698d31a5b4b696d2da5b4b694d25a4b49690d21a3b4768ed1da3b4768ed1da3b4768ed1da3b4668cd19a334668ad11a2344688d11a2343686d09a1342682d05a0b41682d05a0b40680cfd9fb3f67ccf99f33e67ccf99f33e67ccf99f33e67ccf59eb3c678cf19db3b676ce99cb39672ce59cb3866ecdd9b33666ccd99b33666ccd59ab3566acd59ab34668cd199b33666ccd99b32664cc999331662cc19833065ecbd97b2f65ecbd97b2e65ccb996b2d65acb596b2c658cb195b2b656cad9532a654ca594b29650ca193b2764ec9d93b2764ec9d93b2764cc999332564ac9592324648c9192323644c8991322644c8590b21642c8190320640c818fb1f63ec7d8f31e63cc758eb1d63ac758e31c638c718e31c638c6d8db1b634c698d31a634c698d31a632c658cb19630c618c31762ec598ab1562ac558ab1562ac558ab1562ac558ab15628c518a313626c4d89311622c4588b11622c4188310620c4187b0f61ec3d87b0f61ec398730d618c318630c618c318630c618c318630c618c318630c618c318630c616c2d85b0a612c2584b08610c1d8330660cc198330660cc198330560ac1582304606c0d81b03606c0d81302604c0580b01602c0580b01602c0580b00600bfd7faff5febfd7faff5febfd7f2fe5fcbf97f2fe5fcbf97f2fd5fabf57eafc5f8bf17e2fc5f8bed7dafb5f6bed7dafb5f6bed7dafb5f4be57caf85eebdd7baf75eebdd7baf75eebdd7baf75ecbd97b2f65ecbd97b2f65eabd17a2f45e8bd179af35e6bc9792f25e4bc9792f15e0bc1782f05e0bc1782f05e0bc1782f05e0bc1782f05e0bc1782f05debbd77aef5debbd77aef5debbd77aef5debb9772ee5dcbb976aec5d8bad75aeb5d6bad75aeb5d6bad75aeb5d6bad752ea5d2ba574ae85ceb9d73ae65ccb95722e45c8b91722e45c8b91722e45c8b91722e45c8b91722e45c6b8d71ae35c6b8d71ae35c6b89712e15c2b8570ae15c2b81702e05beb7d6fadf5beb7d6f2de5bcb796eadd5b8b716e2dc5b8b716e2db5b6b696d2da5b4b696d2d95b2b656cad95b2b656c2d85aeb5d6bad75aeb5d6bad75aeb5d6bad75aeb596b2d65aab556a2d35a6b4d69ad35a4b4568ad15a2b4568ad05a0b41682d05a0b41682d059eb3d67acf59eb3d67acf59cb39672cd59ab3566acc598b3165acb596b2d65aca594b29652ca594b2564ac9592b2564ac858eb1d63ac758eb19632c658cb19632c658ab1562ac4588b0d61ac3584b09612c2584b09612c1582b0560ac1580afd5fabf57eafd5fabf57eafd5fabf57eaf95f2be57caf95eabd57aaf55eabd57aaf15e2bb576aed5daba574ae95d2ba574ae95d2ba574ae95cab9572ae55cab9570ae15c2b756eadd5bab756ead95aab5568ad15a2b4568ad15a2b3566acd59ab3564ac9592b2564ac958ab1562ac558ab1562ac558ab1562ac5582af55eabd57aaf55eab9572ae55cab9572ae55cab9572ae55cab9572ae55aab556aad55aab556aad558ab1562ac558ab155aaa554aa9552aa554aa554aa8550aa1542a8550a9d53aa754ea9d53aa754ea9d532a654ca99532a654ca9552aa554aa9552aa554aa9552aa5548a91522a4546a8d51aa3546a8d512a2544a8550aa0540a81502a0540a81502a0540a81502a053ea7d4f29e53ca794ea9d53aa714e29c538a714da9b536a694d29a532a654ca99530a614c298530a614c298530a614c29752ea5d4ba9752ea5d4ba9752ea5d4ba9752ea5d4ba9752ea5d4ba9752ca594b29552aa554aa9552aa554a294528a514a293524a4948a91522a4148290520a414829051ea3d4728e51ca394728e51aa3546a8c518a314628c518a3145a8b514a2544a89512a2544a88510a2143a8750ea1d43a8650ca1942a8550aa1542a8550aa1142284506a0d41281502a01402804fe9fd3fa7f4fe9fd3fa7f4fe9f93f27e4fc9f93f27e4fa9f53ea7d4fa9f53e27c4f89f13e27c4f89f13da7a4f49e93d27a4f49e93d2794f29e53ca794f29e53ca794f29e13c2784f09e13c2774ee9dd3ba774ee9dd3ba774ec9d93aa754ea9d13a2744e89d13a2744e89d13a2744e89cd39a734e69c9392714e29c538a714e29c538a714e29c538a714e29c5382704e09c137a6f4de9bd37a6f4de9bd3726e4dc9b93726e4da9b13626c4d89b13626b4d69ad35a6b4d69ad35a6b4d69ad35a6a4d49a5342684d09a1342674ce99d33a664cc99932a654ca99532a654ca99532a654ca99532a654ca99532a644c698d312624c4989312624c4989312624c298530a614c2985302604c0981302604be97d2fa5e4bc9792f25e4ba9752ea5c4b89712da5b4b696d2da5b4b49652ca584b09612c2584b095d2ba574ae95d2ba574ae95d2b2554aa9512a2544a894d29a534a694d292514a294528a514a294528a514a294528a514a2941282504a093d27a4e49c93926a4d49a9352624c49692d25a4b49492924a49492925242484909212424748e91d2324648c91522a4548a9112224448690d21a434869092124248290520a40480901202404809011fa3f47c8f91f23e47c8f91f23e47c8f91f23e47a8f11e23b4748e91d23a4748e51ca394728e11c2384708e11c2384708e11c23846e8d91b23646c8d91b23546a8d51aa354688d11a2334668cd19a324648c918a314608bd17a2f45e8bd17a2e45c8b916a2d45a8b516a2d4588b11622c4588b115a2b4568ad15a2b4548a91522a4548a514a294528a11422844e89d1322544a891122244488911222444688d11a23446889112224448891122244488910a204408810fa1f43e8790f21e43c8790ea1d43a8750ea1d43a8710e21c4388710e21c4388710e21c43686d0da1b4348690d21a4348690d21a4348690d21a4328650ca1843085d0ba1742e8590b21642c8590aa1542a8550aa1542a8550aa154288510a2144288510a21442884d09a1342684d09a1242484909212424849092124248490921242484508a1142284508a104208410820f41e83d0720e41a83506a0c41883105a0b41682d05a0b4148290520a41282504a0941282504a094128210420840e81d03a0640c81502a0540a81502a0540a8150220440880d01a034048090120140280500a0140280500a014008010020040080100200400800ff9ff3fe7fcff9fe3fc7f8ff1fe3fc7f8ff1fe3fc7f8ff1fe3fa7f4fe9fc3f87f0fe1fc3f87f0fe1fc3f87f0fe1fc3f87f0fe1fc3f67ecfd9fa3f27e4fc9f83f07dcfb9f73ee7d8fb1f63ec7d8fb1f63ec7d8fa9f53e87d0fa1f43e67ccf99f33e67ccf99f33e67ccf99f33e67ccf91f13e27c4f89f13e07c0f81f03e07c0f81f03e07bcf79ef3de7bcf79ee3dc7b8f71ee3dc7b4f61ec3d87acf59eb3d67acf59eb3d67acf59eb3d67acf59ea3d47a8f49e93d27a4f41e83d07a0f41e73ce79cf39e73ce798f31e63ca794f29e53c8790f21e33c678cf11e23c2784f09e13c2784f09e13c2784f09e13c2784f09e03c0780f01e03c0780ef9df3be77cef9de3ba774ee1dc3b8770ed9db3b676ced9db3b676ced1d93b2760ec1d83b0760ec1d83ae75ceb9d73ae75ceb1d63ac758eb1d53a8750ea1d43a874ce91d23a4744e89d03a0740e81d03a0740e81d039e73ce79cf39e73ce79cf39e738e69cd39a734e69cd398730e61cb39672ce59cb39672ce59cb39672ce59ca394728e51ca392724e49c9392724e49c8390720e41c8390720e41c8390720e39c638c718e31c638c718e31c638a714e29c538a714e29c538a714e29c5388710e19c338670ce19c3384708e11c2384708e09c03806fcdf9bf37e6fcdf9be37c6f8df1bd37a6f4de9bd37a6f4de9bd37a6f4de1bb3766ecdd9bb3746e4dc9b93706e0db9b736e6d8db1b636c6d4da9b53686d0da1b33666ccd99b33666ccd99b33646c8d89b13626c4d81b03606c0d81af35e6bcd79af35e6bcd71ae35c6b4d69ad35a6b4d61ab3566acd59ab3546a4d49a93526a4d49a93526a4d41a83506a0d41a734e69cd31a634c698d31a634c694d29a534a694d29a434868cd19a3344688d11a2344688d11a1342684d09a1342680d01a0340680d01a0340680d01a0340680d019f33e67ccf19e33c678ce99d33a674ce99c338670ce19c338670ce19c336668cd19a332664cc99833065ccb99732c658cb19632a654ca99532a650c9993324644c8991322644c8190320640c819032063cc798f31e63cc718e31c634c698d31a634c698c318630c598b31662cc598b314628c518a312624c418730e61cc398730e61cc398730e61cc398730e61cc398730c614c298530a614c298530a614c298530a614c298430660cc1182304608c1182304608c1182302604c0981302604c0981300600c01802fe5fcbf97f2fe5fcbf17e2fc5f8bf17e2fa5f4be97d2fa5f0be17c2f85ecbd97a2f45e8bc9792f25e4bc1782f05dcbb9772ee5dcbb1762ec5d8bb1762ec5d8bb1762ec5d8bb1762ec5d8bb1762ec5d8bb1762ea5d4ba9742e85ccb99732e65ccb99732e45c8b91722e45c4b89712e25c4b89702e05c0b81702e05c0b81702e05bcb796e2da5b4b696d2da5b4b696d2da5b0b616c2d85b0b596b2d65acb596b2d65a8b516a2d45a8b49682d05a0b39672cc598b31662ca594b29652ca594b29652ca594b29642c8590b21632c658cb11622c4584b09612c2584b09612c2580b01602c057caf95f2be57caf95f2be57caf95f2be57caf95f2bc578ae95d2ba574ae15c2b8570ae15b2b4568ad15a2b4568ad15a2b4568ad1592b2564ac1572ae55cab1562ac558ab1562aa554aa9552aa550aa1542a8550aa1542a654ca99532a654ca99532a4548a91522a2544a89512a2544a89512a0540a814f29e53ca794f29e538a694d29a530a614c298530a614c298530a594b29652ca594a294528a514a294528a514a294528a5149292524a494829051ca394728e51ca394728e51ca394628c514a2945288510a214428650ca194328650ca1142282504a0941282504a0140280500a014027e4fc9f93e27c4f89e93d27a4f49e93d27a4f09e13c2764ec9d13a2744e49c9392724e49c9392724e49c9392724e49c9392724e49c9382704e09c1382704e09b93726e4d89b13526a4d49a9342684d09a1342684d09a1342684d0999332664c8989312624c0981302604c0981302604bc9792f25c4b89712e25a4b49612c2584ac9592b2564ac9592a2544a89512a2544a49412824e4989312624c4989312524a494921242484909212324648c9192324648c9192324648c91922242484909212424849092124248490921242484901202404808f91f23c4788f11e23a4748e91d23a4748e91d2384708e11c2384708d91a2344688d11a2344648c91822e45c8b91722e45c8b11622c4548a91522a4548a1142284508a1142284508a1142284508a11322644c8911222444889111220440881102204408811021e43c8790e21c4388690d21a4348690d21a4308610c2184308610c2184308610c21842c8590b21642c8590b2164288510a2144288510a214428849092124208390720e41c8390620a41482904208410821042084108210320640c8190320640c8190320640c8190220240480901202404809012024048090120040080100200400801002003fc7f8ff1fc3f87e8fd1fa3f07e0fc1f83f07e0fb1f43e87d0f91f23e07c0f81f03e07c0f71ee3dc7b8f71ee3dc7b8f71ee3dc7b8f61ec3d87b0f61ec3d87a8f51ea3d47a8f51ea3d47a8f41e83cc798f31e43c4788f11e03c0780ef1de3b8768ed1da3b4768ed1da3b4768ed1da3b0758eb1d63a8750ea1d43a8750e91d23a4748e91d03a0740e71ce39c730e61cc398730e61cc398730e61cc398730e61cc398730e61ca390720e41c638c718e31c638c710e21c4388710e21c4388710e21c4384700e01c0380700e01c0380700df1be37c6f0de1ba3746e8dd1ba3746e0dc1b836c6d8db1b636c6d8db1b636c6d0d91b23606c0d81ae3586b0d61aa3546a0d31a6348688d11a2344688d11a2344688d11a2344688d11a2344688d01a0340680cf19e33c678cf19e338670ce19c338670ce19c338668cd19a334668cd198330660cb196328650ca192324648c9192324648c9192324640c818e31c638c718c318630c618c318630c618a314628c4188310620c4188310618c3186308610c1182304608c11823005f8bf17e2f85f0be17c2f85f0bd17a2f45e8bd1782ec5d8bb1762ec5d8bb1762ec5d0ba1742e85d0ba1742e85d0b91722e45c8b91702e05c0b716e2dc5b8b716e2dc5b0b616a2d45a8b516a2d45a0b41682cc598b31662cc598b21642c8590b11622c0580b01602c0580b01602c0578af15e2bc578af15e2bc578af15e2bc578af15e2bc578af15c2b8570ae15c2b8568ac1582b0560ac1582b0560ac1582b0560ac1582ac558ab1562ac558ab1542a8550a91522a4548a915029c538a714c298530a514a290520a4148290520a4148290520a414828c510a2144288510a2144288510a2144288508a1140280500a01402804f89f13e27c4f09e13c2784f09e13c2784e89d13a2704e09c1382704e09c1382704e09b13626c4d09a1322644c89812e25c4b89612c2584b09612c2544a89512a2544a8941282504a09412624c498921222444809012023c4788f11e23c4788e11c2384708e11c2384708e11c2344688d11a2344688c1182304588b11622c4588b11622c4588a1142244408810e21c4388710e21c4388710e21c4308610c2184308610a2144288510a21042084108210420841082104188310620841082102204408811002004007f0fe1fc3f07e0fc1f83f07d0f81f03e07c0f81f03e07c0f81ec3d87a0f41e83c8790f21e43c8790f01e03c0770ee1dc3b0760ec1d83b0760ec1d83b0750ea1d43a8740e81cc398730e61cc398730e61cc398730e61c8390720e21c4388710e01c0380700e01bc3786f0dc1b43686d0da1b43686d0da1b43606c0d81ac3586b0d61ac3506a0d41a8348690d21a0340680d01a0338670ce19c338670cc198330660cc198330650ca194320640c618c318630c618c318630c6188308610c2184308610c2184308610c2184300600c0180300600be17c2f05e0bc1742e85d0ba1702e05b0b616c2d85a0b41682d05a0b41642c8590b01602b8570ae1582b0560aa1542a8540a614c298530a614c298530a614c298530a614c298530a614c298530a6148290520a2144288510a21402784f09e13c2784f09e13c2784e09c1382704e09a1342684d0981302604c09812c2584b0941282504a092124248490921202384708e11c2384608c1182284508a1142204408810c2184208210420841082104200400800fc1f83e07c0f81f03e07c0f41e83d0780ec1d83b0740e81d03a0740e81c8390720e41c83806e0dc1b83606c0d81a8350680d01a0340680d0198330660cc198330660c8190310600c0180300600c0180300600bc1782f05e0bc1702e05c0b41682d05a0b01602c0580b01582a0540a8148290520a4148290520a4148290520a01382704c0981302504a094128240480901202404608c1182304408811022044088108210420801002003e07c0f01d03a0700e01c0380700e01c0380700d81a0340640c8190320640c8180300600c0180300600b81702c0580b01502a0540a8140280500981302404408811022044088110220400801002003c0780e01a0340680c01802c0580b0140280500a0120240400700e01c0300600a0140280500a0140280400800c0180300400400800) else (if r<15 then 0x4fa9f53ea7ccf99f13de7bcf79ef3de7bcf79ef3da7b4f69ed3da7b4f69ed3da7b4f69ed3da7b4f69ed3d67acf59e93d27a4f49e93ce794f29e53ca794f19e33c678cf09e13c277cef9df3ba774ee9dd3ba76ced9db3b676ced9db3b676ced9d93b2764ec9d93b275ceb9d73ae75ceb9d53aa74ce89d13a2744e89cf39e73ce79cf39e734e69cd39672ce59cb39672ce59cb39672ce49c938e71ce39c738a714e19c338670ce19c338670ce19c338670ce09c13826fcdf9bf37e6f4de9bd37a6f4de9bd37a6f4dd9bb3766ecdd9bb3726e4dc9b736e6dcdb9b736a6ccd99b33666ccd99b13626c4d79af35a6acd59a93526a4d49a93526a4d49a93526a4d49a93526a4d39a734e694d29a534668cd19a334668cd19a1342684d09a133e67ccf99f33a674ce99d33a674ce99d33a674ce99b33666ccd99b33666ccd99b336664cc99932e65cca99532a654c999332664cc9991322644c798f31e634c698d31662cc598b31662cc598b316624c4989312624c498930e61cc398530a614c198330660cc198330660cc198330660cc1983306604c097f2fe5fcbe97d2fa5f4be97d2fa5f4be97b2f65ecbd97b2f65ecbd97b2f65ecbd97b2f25e4bc9792f25e4bb9772ee5dcbb9752ea5d4ba9752ea5ccb89712e25bcb796d2da5b4b696d2da5b4b696d2d65acb59692d25a4b49692d25a4b39672ce59cb39672ca594b29632c6584b09612be574ae95d2b656cac9572ae554a99532a654ca99532a2544a89512a253ca794f29e53ca794f29e53ca794d29a534a694d29652ca5949292524a4949292524a4949292524a4949292524a494728e51ca394728a514a294528650ca19412824fc9f93f27e4fc9f93f27e4fc9f93f27e4fc9f93f27a4f49e93b2764ec9d93b2764ec9d93b2764ec9d9392724e49c9392724dc9a93526a4d49a93526a4d49a93526a4d49a93526a4cc999332664cc999332664cc999332664cc999312624c49892f25e4bc9792f25a4b49692d25a4b49692b2564ac9592b2564a4949292524a49492925249c9392724e49c9392524a494929232464849092124248490921242484909212424848f91f23a4748e91b2324648c9192324648b91722a4548a91322644c889112224448891122243c8790f21a4348690d21a4348690d21a4348690d21a4348590b21642c8590b212424849092124248390720e41c8390720a4148290520640c81903206404809012023fc7f8ff1fe3fc7e8fd1fa3f47e8fd1f63ec7d8f91ee3dc7b8f71ee3dc7b8f71ee3dc7b8f71ee3dc7a8f31e63cc798f31e63c4788f11e23c4788ef1de3bc778ef1de3bc778ed1d63ac758eb1d63ac748e91ce394728e51ca394718e11c2384708e11c237c6f8dd1ba3746d8db1b63646c8d91b23646c8d91ae35c6b8d71ae35c6b8d71aa3546a8d51a634c688cf19e33c668cd19632c658cb19632c658c9192324648c9192324648c9192324648c718e31c628c518a314628c518630c618c31863045f8bf17e2fc5f8bf17a2f45e8bd17a2ec5d8bb1762e45c8b916e2dc5a8b516a2cc588b11622c4588b11622c4588b11622c4588b115e2b4568ad15a2b4558ab1562ac558ab15229c538a714e29c538a714e29c538a714e29c538a714e29c538a714e294528a514628c518a3142284508a114227c4f89f13e27c4f89f13e27c4f89d13a26c4d89b13626c4d8991322644c8991322644b89712e2544a89512a2544a89512a24c49893126244488911222444888f11e23c4788f11e23c4788f11e23c4688d11a2344688d11a2344688d11622c4588911221c4288510620c4188310620c41881102204408810fe1f43e87d0fa1f43e87d0fa1f43e87d0fa1f43e87b0f61ec3d8790f21dc3b8770ee1d43a8750ea1d43a8750ea1d43a8750ea1d43a8730e61cc398730e61cc398730e21bc3786d0da1b43686b0d61ac348690d219c338670ce19c338670ce194328650ca194328650c618c3085f0be17c2f85f0ba1742e85d0ba1742d85b0b61642c8590b21642c8570aa1542a8530a614c288510a213c2784f09e13c2684d09a1342684d096124248490921242384708e11c2384708e1142284508a1142184308610c218430821042084107e0fc1f83d07a0ec1d83b0720e41c83706a0d41a83506a0d41a8350660cc198330660cc198310620c4188310620bc1782f05a0b41582b0560ac1482905209c1382504a0941282504a08c1182304608c1182304608c108210420840f81f03e07c0f81d03a0740e81b03606c0d81b03606c0d81b03606c0d8190320640b81702e05c0b81502a0540981302604408811022044088110220440780f01e0340680d016024048090120240380500a0140280500a0140280300600c0180300600c00800ffdffbff7feffdffbff7feffdffbff7feff9febfd7faff5febfd7faff5fe3fb7f6fedfdbfb7f6fe9fd3fa7f4fe9fd3fa7f4fe5fcbf97f2fe5fcbf87f0fe1fc3f77eefddfbbf77eefd9fb3f67ecfd9fb3f67ecfd5fabf57eafd5fabf57e8fd1fa3f47e8fd1fa3f47e8fd1fa3f37e6fcdf93f27e4fc9f8bf17e2fc1f83ef7defbdf7bef7defbdf7bef7defbdf7bef7defbdf73ee7dcfb5f6bed7d8fadf5beb7d6fadf5bea7d4fa9f53ea7d2fa5f4be87d0fa1f43e87d0f9df3be77cef99f33e67ccf99f2be57caf95f2be57c8f91f23e47c8f91f23e47c8f91f1be37c6f8df1be37c6f8df13e17c2f81f03e07bef7defbdf7bcf79ef3de7bcf75eebdd7baf75eebdc7b8f71ee3dc7b8f6ded3da7b2f65ecbd97b2f65ecbd87b0f61ec3d87b0f5debbd67aaf55eabd57aaf55ea3d47a8f51ea3d47a6f4de93d27a4f45e8bd17a2f41e83d07a0f41e7bcf79ef3de73ce79cf39e73cd79af35e6bcc798f31e63cc796f29e53c9792f25e4bc8790f21e43c8790f21e43c778ef1de3bc778ef19e2bc578af11e23c4788f11e23c4788f11e23c4788f11e23c4788f11e1bc3786f09e0bc1782f05e0bc077eefddfbbf77eef9df3be77cef5debbc778ef1ddbbb776eeddd3ba772ee5dcbb9772ee5dc3b8770edddbbb776eedddbbb676ced9db3b576aed5dabb5768ed1da3b4768ed1d9bb3766ecdd93b2762ec5d8bb1762ec5d8bb1762ec5d8bb1762ec1d83af75eebdd7baf75eebdd7baf75eebdd7bae75aeb5d63ac758eadd5bab756ea9d53a9752ea5d4ba9752ea5d4ba9750e9dd3ba774ee9dd33a574ae91d23a4746e8dd1ba2742e85d0ba1742e81d03a073ee7dcfb9f73ee7dcf39d73ae75ce39c738e6dcdb9b734e69ccb99732e65ccb99732e65ccb99732e65cc398730e61cc398730e5dcbb9772ee5dcb39672ce59cb39672ce59cb39672ae55cab9572ae55ca394726e49c9392724e49c9392724e49c8b91722e41c8390720e41c8390720e41c7b8f71ee3dc7b8e71ae35c6b8d71ae31c638c718e2dc5b8b716e2dc5b8b716e2dc5b8b714e29c538a714e29c5389712e21c3b8770ee1dc3b8770ee1dc3b8770ee1dc3b8770ee1dc3b8670ae15c2384708e11c2384708e11c2383706e0dc1381702e05c0b81700e01c0380700e01c0380700dfdbfb7f6fedfdbfb7e6fcdf9bf37d6fadf5beb7d6f8df1be37c6f8df1be37b6f6dedbdb7b6f4de5bcb796f2de5bcb796f2de5bcb796f2de1bc3786f0de1bc3786f0dddbbb776eedddbbb776eedddbbb776eedddbb3766eadd5bab746e8dd1ba3736e6dc9b8b716e0dc1b83706e0dc1b83706e0dc1b83706e0dc1b83706dedbdb736e6dcdb9b6b6d6dadb5b6b6d6d8db1b636b6d6da9b536a6d4da9b536a6d4da9b53696d2da5b43686d0da1b43686ced9db3b676ced99b33666cad91b23636c6d8db13626c4d89b13626c4d85b0b606c0d81b03606c0d7dafb5f6bed7dafb5f6bcd79af35e6bcd75aeb5d6b8d71ae35c6b6d6dadb5b6b6d69acb596b0d61ac3586b0d61ac3576aed59ab3566aad55aab556aad55aa3536a6d4da93526a4d45a8b516a2d45a8b516a2d45a83506a0d41a834f69ed3da734d69ad35a6b4d698d31a634c698d31a634b696d2da534a694d29a534a694d29a534a694d25a4b49690d21a434768ed1da3b4668cd19a334668cd15a2b4568ad15a2344688d11a2344688d11a2344686d0da1341682d01a0340680cfd9fb3f67ccf99eb3d67acf19e33c678cf19e33b674ce99d339672ce59c338670cdd9bb3766ecdd9b33666ccd99ab3566acd59ab34668cd19a334668ccd99b33666ccd99b33664cc998b31662cc598b31662cc198330660cc197b2f65ecb99732e65ccb99732e65ccb99732d65acb596b2d65acb596b2c658cb19632c658cb19632c658cad95b2b654ca99532a654ca99532a654ca995329652ca594b29652ca594b29652ca594b29652ca594b29652ca19432864ec9d93b2764ec9d93b2764ec9d9332664ac9192324648c9192323646c8d91b23644c8991322644c8990b21642c8190320640c819031f63ec7d8f31e63cc798f31e63cc758eb1d63ac758eb1c638c718e31c636c6d8db1b636c6d8db1a634c698d31a634c698d31a634c698d31a634c698d31a634c698d31a632c658cb19632c658c318630c5d8bb1762ec5d8b31562ac558ab15628c4d89b13626c4d89312624c4989312624c4989312624c4989312624c4588b11620c3d87b0e61cc398730e61cc398730e61cc398730e61cc398730e61cc3586b0d61ac318630c616c2d85b0b616c2d85b0b614c298530a614c2984b08610c2184308610c218430860ec1d83b0660cc198330660ac1182303606c0d81b03606c0d81302604c0981302604c0981302604c0580b01602c0580b00600c01802ff5febfd7faff5febf97f2fe5fcbf97f2fe5fcbf97f2fe5fabf57eafd5f8bf17e2fb5f6bed7dafb5f4be97d2f95f2be57c2f85f0be17c2f85eebd97b2f65eabd57aaf55eabd17a2f45e8bcd79af35e6bcd79af35e6bcd79af35e6bcd79af35e6bcd79af35e6bc978af15e2bc578af15e2bc578af15e2bc5782f05debbd77aef5debbd77aee5dcbb976aed5d8bad75aea5d2ba574ae95d2ba1742e85d0ba1742e85ceb9d73ae65ccb99732e65ccb99732e65cab95722e45c8b91722e45c8b91722e35c4b89712e15c2b81702e05c0b81702e05c0b816fadf5beb7d6fadf5bcb796f2dd5b8b716dadb5b6b6d6d2da5b4b696d2da5b4b696d2da5b4b656cad95b2b656cad95b2b656cad85b0b5d6bad75aeb5d6bad65aab556aad55aab556aad55a8b4d69ad35a6b4d69ad25a4b49692d25a4b4568ad15a0b4167acf59eb3d672ce59cb3566acd59ab3566acd59ab3566acd59ab3566acd59ab3566acc598b3165acb596b2d65aca594b29652ca594b29652ca592b21642c8590b21642c8590b21642c8590b21642c858eb1d63ac758eb1d632c658cb19632c658cb19632c558ab1562ac5588b11622c4586b0d612c2584b0560ac1582b0560ac057eafd5fabf57eaf95f2be57aaf55eabd57aaf55eabc578af15dabb574ae55cab8570ae15c2b8570add5b2b656cad95b2b656aad55aab4568ad15a2b4566acd59ab3566acd59ab3566acd59ab3564ac9592b2564ac9592b2564ac9592b2564ac9592b1562ac5582af55eabd572ae55cab9572ae55cab9572ae55cab9572ae55cab556aac558ab155aaa554aa9552aa554aa9552aa554aa9552aa554aa954aa9550aa1542a854ea9d53aa754ea9952aa554aa9552aa4548a91522a4548a9151aa3544a89512a2542a8550aa1542a8550aa1542a815029f53ea7d4f29d53aa714e29c538a714e29c538a714e29c538a714e29c536a6d4da9b536a6d4da9b536a6d4d29a532a654ca99532a654c298530a614c298530a5d4ba9752ea5d4ba9752ea594aa9552aa554aa9552aa554a294528a514a294526a4d49a93524a4948a90520a4148290520a414828f51ca394728d51aa3546a8d51aa3546a8d51aa3546a8d51aa3546a8d518a2d45a8b516a2d45a8b516a2d4528a514a2544a88510a2143a8650ca194328650ca194328650ca194328550aa1542284508a1142284508a1142283506a0d41282502a0540a81502a054027f4fe9fd3fa7f4fe9fd3fa7f4fe9fd3f27e4fc9f93ea7d4fa9f13e27c4f89f13da7b4f69e93d27a4f29e13c2784ee9dd3b2764ec9d93b2764ea9d53aa754ea9d53aa744e89d139a734e69c9392714e29c538a714e29c5382704e09c13826f4dc9b93726e4dc9b93726e4dc9b536a6d4da9b536a6c4d89b13626c4d89ad35a6b4d69ad352694d29a1342684d09a1342684d09a1342684d09a1342684ce999332664cc999332654ca99532a654ca991322634c698d312624c498930a614c298530a614c09813025f4be9792f25e4bc9792f25e4ba9752ea5c4b896d2d25a4b29652ca594b09612c2584b095d2ba574ae9592b2564ac9592aa554aa9552aa554aa9552aa544a895129a534a6949292524a4949292514a0941282504a09412825049e93d27a4f49e93d27a4f49e93926a4d49a93526a4d4989312624c49893125a4b49692d25a4a4949292524a4949292524a49492524a49492925242484909212424849091d23a4748c91922a4548a91522a4548a91522a4548891121a4348690d212424849092124148290520a40480901202404809012023f47e8fd1f23d47a8f51ea3d4788f11e23c4788f11e23c4788f11da3b4768ed1da3b4748e91d23a4748e91d23a4728e11c2384708e11ba3746e8d91b23646c8d91b23646c8d91b23546a8d119a334668cd19a324648c9192324648c918a314608c11822f45e8bd1722e45c8b916a2d45a8b11622c4588b11622c4588ad15a2b4548a514a294528a514a284508a113a2744c8991322644c8991322644c8991322644c8991322644c89912a2544a89512a254488911222344688d11a234468891122244488510a2043e87d0fa1f43e87d0fa1f43c8790f21e43a8750e21c4388710e21c4388710e21b43686d0da1b43686d0da1b4348650ca194328650ca194328650ca194308610c2184308610c21843085d0ba1742e8590b21642c8590b21642c8550aa1542884d09a134248490921242484908a1142284508a104208410821042083d0720e41a83506a0c4188310620c41883105a0b41682d05a0b41682d0520a4148290520a4148290520a414829052094128210420840e81d03a0740c8190320540a815022044088110220440881102204408811022044088110220340680d01a0340680d012024048090120140080100200400800ff9ff3fe7fcff9ff3fc7f8ff1fe3fc7f8ff1fe3fa7f0fe1fc3f87f0fd9fb3f67e8fd1fa3f47e8fd1fa3f47e8fd1fa3f47e4fc9f93f27e4fc9f93f27e4fc1f83f07e0fc1f83f07e0fc1f83ee7dcfb9f73ee7dcfb9f73ee7d8fb1f53e87d0fa1f43e87d0fa1f43e87ccf99f33e47c8f89f13e27c4f89f13e07c0f81f03de7bcf79ef3de7bcf71ee3dc7b4f69ed3da7b4f69ec3d87b0f61ec3d87acf59ea3d47a8f51ea3d47a4f41e83d07a0f41e83ce79cf39e63cc798f31e63cc798f31e63cc798f31e63cc794f29e53ca794f29e53ca794f29e43c8790f19e33c6788f11e23c4788f09e13c2784f01e03be77cef9df3be77cef9df3be77cef1de3bc778ef1dd3ba774ee9dc3b8770ee1dc3b876ced9db3b676ced9db3b676ced9db3b676ced9db3b676ced9da3b4764ec9d93b075ceb9d73ae75ceb9d73ae75ceb9d73ac758eb1d63ac758ea9d53aa754ea9d53aa754ea9d53aa754ea1d43a8750ea1d43a8750ea1d43a674ce99d23a4748e91d23a2744e89d03a0740e81cf39e738e69cd39a734e69cc398730e61cb39672ce59cb39672ce59cb39672ce59cb396728e49c9392724e49c9392724e41c738e718e31c638a714e29c5388710e21c438870ce19c338670ce19c338670ce19c338670ce11c2382704e09c1382704e01bf37e6fcdf9bf37c6f4de9bc3786f0de1bc3786f0dd9bb3766e8dd1b93726e4dc9b83706dcdb9b736c6d8db1b636c6d8db1b636c6d4da1b43666ccd99b33666ccd99b33666c8d91b23626c0d81af35e6bcd79ae35c6b8d69ad35a6b0d61ac3586b0d61ac3586b0d61ac3586b0d61ac3566acd59ab3566acd59ab3566acd59ab3566acd51aa3546a4d49a93526a4d49a93506a0d41a835069cd39a734e69cd39a634c698d31a634c698d29a534a694d29a534a694d21a434868cd19a3346688d11a2342684d09a1342684d09a1342680d01a0340680cf99f33e678ce99d33a674ce99d33a674ce99d33a674ce99d33866ccd99b33666ccd99b33666ccd19a334668cd199330660cc198330660cb99732e65ccb99632c658ca99532a650ca194328650ca19432664cc9992324648c9192322644c899031e63cc798e31c638c718e31c638c718e31c638c718e31c638c718e31c634c698d31a634c618c318630c618c31862cc598b31662cc598a314628c518a314628c518a312624c4988310620c398730c618c3185308610c218330660cc1983304608c1182304608c1182304608c1182304608c1181302604c0981302604c0180300600c017f2fc5f8bf17e2fc5f8bf17e2fa5f4be97d2fa5f4be97d2fa5f4be97d2f85f0be17c2f85f0be17c2f85ecbd97b2f65ecbd97b2f65ecbd97a2f45e8bd17a2f25e4bc9792f25e4bc9792f25e4bc9792f25e4bc9792f25e4bc9782f05dcbb9772ec5d8bb1762ec5d8ba9742e85ccb99732e65ccb99722e25c4b89712e25c4b89712e25c4b89712e25c4b89702e05c0b81702de5bcb796e2dc5b8b696d2da5b4b696d2da5b0b616b2d45a8b51692d25a4b49692d25a4b49692d25a4b49682d05a0b39672ce59cb39672ce59cb39672ce59cb39672cc594b29652ca594b21632c658cb11622c4584b09602c0580b01602c0580af95f2be57caf95e2bc578ae95d2ba574ae95d2ba570ae15c2b8570ae15b2b6568ac9592b2564ac9592b2564ac9592b2564ac9592b0560ac1582b0560ab9572ae55cab9572ac558ab1562ac558ab1562ac558ab1562ac554aa9542a654ca91522a4544a89512a2540a815029e53ca794f29e538a694d298530a614c29652ca594a294528a4949290520a4148290520a4148290520a414828e51ca394728c518a314628c518a294528a514a2944288510a2143286508a1142282504a0941282504a013f27e4fc9f93f27e4fc9f93f27c4f89f13d27a4f09d93b2764e89d1392724e49c9392724e49c9392704dc9b93626c4d89b13626c4d89b13626c4d49a9342684d0999322644c8991322624c0981302604c0981302604c09813025e4bc9792e25a4b49692d25a4b49612c2584ac9592b2564ac9592a2544a89512a2544a89512a2544a8949292524a4941282504a0941282504a09392724e4989312624c4989312624c4989312624c4989312624c4989312624c4989312524a49092124248490921242484909212424849091923244488911222444889112224448490921242480901202404809011f23e47c8f91f23e47c8f91f23c4788e91d23a4708e11c2384708e11b23646c8d91b23646c8d91b2344688d1192324648c9182304608c11823045c8b91622c4588a91522a4508a11422844c8991322644c8991222444488911222444889112204408790f21e43c8710e21c4388710e21c4388710e21c4348690d2184308610b21642c8590a2144288510a214424849092104208390720e4188290520a41482905208410819022044088110220440881102204408809002004007f8ff1fc3f87f0fe1fc3f87f0fe1fc3f47e8fd1f83f07e0fc1f83f07e0fc1f83f07e0fc1f63e87d0fa1f43e87d0fa1f43e87d0fa1f43e47c8f91f03e07c0f71ee3dc7b8f71ee3dc7b8f71ee3dc7b0f61ec3d87a8f51e83d07a0f41e83d07a0f41e83d07a0f41e63cc798f31e63cc798f31e63cc798f31e63cc798f31e43c8790f21e43c4780f01e03c0780f01de3bc770ed1da3b0760ec1d63ac758eb1d43a8750e91d23a4748e91d03a0740e81d03a0740e81d03a0738e71ce39c738e71ce39c730e61cc398730e61cc394728e41c8390718e31c638c718e31c638c718e31c638c718e21c4388710e21c4384708e11c2384708e11c2380700e01be37c6f8de1bc3786f0de1bc3746e8dd1ba3746e8dd1ba3746e0db1b636c6d8db1b43686d0d91b03606b8d71ae35c6b0d61ac3586b0d61aa3546a8d51aa3546a8d51aa3546a8d51aa3546a8d41a8350698d31a634c698d31a634c698d21a4344688d11a2340680cf19e33c678cf19e33c670ce19a334668cc19632c658cb196328648c9192324648c9192324640c819031c638c718e31c638c718c318630c618c314628c518a314628c518a314628c518a310620c418830c618c2184308608c1182304600c01802fc5f8bf17e2fc5f8bf17e2f85e8bd17a2f05e0bc1762ec5d8bb1762ec5d8bb1742e85d0ba1742e85d0b91722e05b8b716e2dc5b8b716c2d85b0b516a2d45a8b516a2d45a8b41682d0598b31662cc598b31662c8590b11622c4588b11622c4580b01602c0580af15e2bc570ae15c2b8570ae15c2b4568ad15a2b4568ad15a2b4568ad1582b0560ab1542a8550a91522a0540a814e29c538a714e29c530a514a294520a414828c518a314628c510a2144284508a1142284508a1142284500a0140280500a014027c4f89f13c2784f09e13c2784e89d1382704e09b13626c4d89b13626c4d09a1342644c8981302604c0981302604b89712e2584b09612c2584b09612c2584b09612c2584b0951282504989212424849092122244488911222444808f11e23c4788f11c2384708d1182304608c1182304588b1162284508a1142284508a1142284508a114224448891102204388710e21c4388710e21c4388710e21c4308610c2184308610a2144288510a2144288410820c4188310620c41883104208410811022003f87f0fe1fc3f87f0fe1fc3f07e0fc1f83f07e0fc1f83f07d0f81f03d87b0f61e83d07a0f41e43c8780ee1dc3b8770ee1dc3b8770ee1dc3b8770ec1d83a8750ea1d43a8750ea1d43a8750ea1d43a8740e81d03a0740e61c8390720e41c8390720e41c8388710e21c4388710e21c4388710e21c4388710e21c0380700de1bc3786e0dc1b43686d0d81ac3586b0d61ac3586b0d61ac3586b0d61ac3586b0d41a83506a0d41a4340680ce19c338660cc198328650ca194328650ca194328640c8190318630c618c318630c6188310620c2184308610c2180300600be17c2f85f0be17c2f85e0bc1782f05e0ba1742e85d0b81702e05c0b81702e05c0b616c2d85a0b41682d0590b21642c8590b21602c0580b01602b8570ae1582a8550aa1502a0530a4148290510a2144288510a0140280500a01402784e09c1382704e09c1382704d09a1342684d09a1302604c09612c2584b09612c2504a0941282504a092124248490901202404809011c2384708e11c2384608c1182304508a110220440881102204408610c21042084108208410801002003f07c0f81f03d07a0f41e83d0780ec1d83b0760ec1d83b0760ec1d03a0740e41c8390720e41c8390720e41c0380700e01c03706e0dc1b03606c0d41a83506a0d01a0340660cc198330660cc198330640c8190320620c4188310620c0180300600c01802f05e0bc1702e05c0b81682d0580ac1582b0560ac1502a0540a81502a0540a4148280500a01382604c0941282504a0941282504809012023046088108210420841082003e07c0f81e03c0780f01e03c0740e81d03a0740e01c0380700e01c03606c0d81a0320640c0180300600b81702e0580b01602a0540a81502a0500a01402804c09813024048088110220440801001e03c0780e01c0380700e01c0340600c01602c0580a014028050090120240400800e01c0380600c0180300600c0140200400800c0180300400800800 else 0x5009ff3fe7fcff9ff3fe7f4fe9fd3fa7ecfd9fb3f67ecfd9f93f27e4fc9f93ee7dcfb9f53ea7d4f99f33e67ccf99f33e67ccf99f33e27c4f89f13e27c4f89f13de7bcf79ef3de7bcf79ef3de7bcf69ed3da7b4f69eb3d27a4f49e93d27a4f39e73ce79cf39e53ca794f19e33c678cf09e13be77cef9dd3ba774ed9db3b676cec9d93b275ceb9d73ae75ceb9d53aa74ce99d33a674ce99d33a2744e79cf39e734e69cd39672ce59cb39672ce59cb39672ce59cb396724e49c9392724e49c9392724e39c738e71ce39c738e71ce29c538a714e29c538a70ce19c3382704e09c1382704e09c137e6fcdf9bf37e6fcde9bd37a6f4de9bd3766ecdd9bb3766ecdd9bb3766e4db9b736a6d4da9b33666ccd99b33666ccd99b33626bcd79af35e6bcd79af35e6bcd79af35e6bcd79ad35a6b4d69ad35a6b4d69ad35a6acd59ab3566acd59ab3566a4d39a734e69cd39a534668cd19a1342684cf99f33a674ce99d33a674ce99b33666ccd99b336664cc99732a654ca99532a64cc8991322644c898f31a634c698d31a634c698d31a634c698d31a634c698d31a634c698d31a634c698b312624c498931261cc398730e614c298530a614c198330660cc09813025fcbf97f2fa5f4be97d2fa5f4be97d2fa5ecbd9792f25e4bc9772ee5d4ba9752ea5ccb99732e65ccb99712e25bcb696d2da5b4b696d2da5b4b696b2d65a4b39672ca58cb19632c658cb09612c2584b09612c2584b09612be57cae95d2ba574ae95d2ba56cad9592ae55cab9572ae55cab9572aa54ca99532a654ca99512a2544a895129e53ca794d29a534a694d29a534a694d29a52ca594b29652ca5949292524a4949292524a494728a514a194328650ca194328650ca194328650ca19412824fc9f93f27a4ec9d93b2764ec9d93b2764ec9c9392724e49c9392724e49c9392724dc9a9352664cc999332664cc999332664cc989312624bc9792d25a4b49592b2564ac949292524a49492924e49c9392524a48c9192324648c919232424849092124247c8f91f23a4748e91d23a4748e91b2364648c91922e45c8b91722e45c8a91522a4548991322644c8991322644c889112224448891122243c8790d21642c8490921242484909212424849092124248490720e4148290520a4148290520a4148290520a40c80901202404809012024047f8fd1fa3f47e8fd1fa3f47e8fd1f63ec7d8fb1f63e47c8f91f23e47c8f91f23e47b8f71ee3dc7b8f71ee3dc7b8f71ee3dc7a8f51ea3d47a8f51ea3d47a8f31e63cc798f11e23c4778ef1da3ac758eb1d63ac758eb1d63ac758eb1d239c738e51ca394728e51ca394728e51ca394728e51c638c708df1be3746e8dd1ba3746e8dd1b636c6c8d91b23646c8d91b23646c8d71aa3546a8d31a634c698d31a634c698d31a634c698d31a634c698d31a634c698d11a2344678cf19e33c668cd19a32c658cb19632c658c919231c638c718e31c638c718a314628c518a314618c318630c618c318630c618c11823045f8bf17e2fc5f8bf17e2fc5f8bf17e2fc5f8bf17a2f45e8bb1762ec5d8bb1762ec5d8bb1762ec5d8b91722e45b8b716e2dc5b8b716a2cc598b31622c4588af15e2bc568ad15a2b4568ad15a2b4568ad15a2b4558ab1522a4548a714e29c538a714e29c528a514628c518a31422844f89f13e27c4e89d13a26c4d89b13626c4c89712e2544a895126244488911222444788f11e23c4688d11a2344688b11622c4588b11622c44889112224448891122244388510a2144288510a2144288510a214418831062043f87f0fe1fc3f87f0fa1f43e87d0fa1ec3d87b0f21e43c8790f21e43c8770ee1dc3a8750ea1d43a8750ea1d43a8750ea1cc398730e21c4388710e21c43786f0de1bc3786f0de1b43686b0d21a4348690d219c338670ce19c338670ca194318630c618c318630c217c2f85f0be17c2f85f0be1742e85d0b616c2d85b0b21642c8570ae15c2b8570aa1542a8550aa1542a8530a614c298530a2144288510a21442784f09e13c2784f09e1342684d09612c2484708e11c2384708e11c2384708a1142284508a10c218430821042083f07e0fc1f83f07e0fc1e83d07a0ec1d8390720e41b83706e0dc1b83706a0cc198330660cc198330660c41782f05e0bc1782d05a0b41682d05a0b41682d05a0ac1582b0520a41382504a0941282504608c1182304608c1182104207c0f81f03e0740e81d03a0740d81b03606c0d81b03606c0d81b03606c0c8190320640b81702e05c0b81702e05c0b81502a0540a81502a0540a81502604c098110220440881101e03c0780d01602c05809012024048090120240480901202404809012024048090120240480700a0140280500a00c0080100200400800ffdffbfe7fcff9ff3fe7fcff9febfd7faff5febfd7faff5febfd7faff1fe3fc7f8ff1fe3fc7f6fedfdbfa7f4fe5fc3f87eefddfbbf77eefddfbbf67ecfd9fb3f67ecfd5fabf47e8fd1fa3f37e6fcdf9bf37e6fc9f93f27e4fc9f8bf17e2fc5f8bf17e2fc1f83f07e0fc1f7bee7dcfb9f73ee7dcfb5f6bed7dafb5f6bed7dafb5f63ec7d6fadf5bea7d4fa9f53ea7d4fa5f43e87d0fa1f43e87d0fa1f43e87d0fa1f3be77ccf95f2be57c8f91f1be37c6f89f13e27c4f89f13e17c2f85f0be07c0f81f03e07c0f7defbdf7bcf79eebdd7baf71ee3dc7b6f6dedbda7b2f65ecbd97b2f65ecbd97b0f61ec3d87b0f61ebbd77aef5deb3d67acf59eb3d67aaf55eabd57aaf51ea3d47a8f51ea3d37a4f49e8bd17a2f45e8bd17a2f45e8bd17a2f45e83cf79ef3de7bcf79ef3de7bcf79ef3de7bce79cf39e73ce79cf39e73cd79af35e6bcd79af35e63cc796f2de5bcb794f29e53ca794f29e4bc9792f25e4bc9792f25e4bc8790f21e43c8790f1de3bc778ef1de3bc778ef19e2bc578af15e2bc5788f11e23c3786f0de13c2782f01e03c0780f01dfbbf77eefddfbbf77cef9df3bd77aef5debbd77aef1de3bc778ef1de3bc776eedddbbb776eedddbbb776ee9dd3ba774ee9dd3ba774ee9dd3ba774ee9dd3ba774ee9dd3b9772ee5dcbb9770ee1dc3b776eedddbbb776eedddbbb776ced9db3b576aed5da3b4768ecdd9bb3766ec9d93b2764ec9d93b1762ec1d83b075eeb9d73ae75ceb9d6bac758eb1d5bab756eadd5bab756eadd5bab756ea9d4ba9750e9dd3ba774ee9dd3ba674ce99d33a674ae95d2ba574ae95d23a4748e8dd13a2744e89d13a2742e85d0ba0740e7dcfb9f73ee7dcfb9f73ce79ceb9d73ae75ce39c738e71ce39c736e6dcdb9a734e69cd39a732e61cc39772ee5dcbb9772ee5dcb39672ce55cab95728e51ca394728e51c9b93726e49c9391722e45c8b91722e45c8b91722e45c8b91722e45c8b90720e41c7b8f71ce39c738d718e31c638c718e31c5b8b714e29c538a714e29c538a714e29c538a714e29c538a714e29c538a714e29c538a714e29c5389710e21c4388710e21c4388710e21c438870ee1dc3b8770ee1dc3b8770ee1dc3b8670ae15c2b8570ae15c2384706e0dc1b83706e0dc1b83706e0dc1b83704e09c1381700e01c0380700e01bfb7f6fedfdbfb7e6fcdf9beb7d6fadf5beb7d6f8df1be37c6f8df1bdb7b6f6de9bd37a6f2de5bcb796f2de5bcb786f0dddbbb776eedddbbb766ecdd9bb3766ecdd9bb3766eadd5bab756eadd5bab756eadd5ba3746e8dcdb9b736e6dcdb93726e4dc5b8b716e2dc1b83706dedbdb7b6f6dedbdb736e6dadb5b6b6c6d8db1b636c6d8dadb536a6d4da9b536a6d4da9b4b696d2da5b4b696d2da5b4b686ced9db3b676ced99b33666ccd99b33656c8d91b23646c8d91b23646c8d91b23646c8d91b23636c6d8db13626c2d85b0b606c0d81b03606c0d81afb5f6bcd79af35d6bad75aeb5d6bad75aeb5d6b8d71ae35c6b6d6dad35a6b4d69ad35a6b4d65acb596b2d65acb596b2d65acb596b2d61ac3586aed5dab3556aad51aa3546a8d51aa3536a4d49a93526a4d45a83506a0d41a83506a0d41a7b4e69cd39a6b4d69ad31a634c698d31a634c698d31a5b4b696d29a534a694d29a5349692d25a4b49692d25a4b49692d25a4b48690d21a4348690d21a4348690d21a434768ed19a334668ad11a2343686d0da1342684d09a1342684d09a1342682d05a0b41682d05a0b41682d05a0b41682d05a033f67ecfd9fb3f67ccf59eb3d67acf59e33c678ced9db3b676ced9db3b674ce99d339672ce59c338670ce19c33766ecdd9bb3666ccd99ab3566acd59ab35668cd19a334668cd19a334668cd19a333666ccd99332664cc999332664cc999332664cc998b31662cc19833065ecbd97b2f65ecbd97b2f65ecbd97b2f65ecb99732d65acb59632b656cad95b2b654ca594b29650ca194328650ca193b2764ec9d93b2664cc999332664cc9592b25648c9192324648c9192324648c9192324646c8d91b22644c8991321642c818fb1f63ec798f31e63cc798eb1d63ac758e31c638c6d8db1b636c6d8d31a634c698d31a634c698d319632c658cb18630c618c318630c618c318630c618c318630c5d8b31662cc598b315628c518a314628c4d89b13624c4989312624c4988b11622c4588b11622c418831061ec3d87b0f61ec3d8730e61cc398730e61ac358630c618c2d85b0b616c298530a614c2985309612c2584308610c218430760ec1d83b0760ec198330660cc198330560ac1582b04608c1181b03606c0d81b03604c0981302604c0580300600bfd7faff5febfd7fafe5fcbf57eafd5f8bf17e2fc5f8bf17e2fb5f6bed7dafb5f6bed7dafb5f4be97d2fa5f4be97d2fa5f4be57caf85f0be17c2f75eebdd7baf75ecbd97b2f65ecbd97aaf55eabd57a2f45e8bd17a2f45e6bcd79af35e6bc9792f25e4bc9792f25e4bc9792f25e4bc578af15e0bc1782f05debbd77aee5dcbb9772ee5dabb576aed5dabb5762eb5d6bad75aeb5d6bad75aeb5d6bad752ea5d4ba574ae95d2ba574ae95d2ba5742e85d0ba1742e85d0ba1742e85d0ba1742e75ceb9d73ae75ceb9d73ae65cab9572ae55cab9171ae35c6b8d71ae25c4b8970ae05c0b816fadf5beb796f2de5bab756eadd5bab756eadd5bab716e2db5b6b6d6dadb5b6b6d6dadb5b6b6d6dadb5b6b6d6d2da5b4b656c2d85aeb5d6bad65aab556aad55aab556a2d45a8b4d69ad25a4b49692d15a2b4568ad15a0b41682cf59eb3d67acf59eb39672ce59cb39672ce59cb39672ce59cb39672ce59ab3566acd59ab3566acd59ab31662cc598b31662cc598b31662cb596b2964ac9592b2564ac9592b25642c8590b2163ac758eb1d63ac758eb1d63ac758eb1d632c658cb1562ac4588b11622c4588b11622c4588b11622c4588b11622c4588b11622c4586b0d61ac3584b09612c2584b0960ac1580afd5fabf57eafd5fabf57eafd5fabf57eaf95f2be57aaf55eabd57aaf55e2bc578aed5daba574ae95cab9572ae15c2b8570ae15c2b8570ae15bab756eadd5bab756eadd5bab756eadd5bab656cad95b2b656cad55aab556aad55aab556aad55a2b4568ad15a2b4566acd592b2564ac958ab1562ac558ab1562ac558ab0560ac1582b055eabd57aaf55eabd572ae55cab9572ae55cab9572ad55aab556aad55aab5562ac556aad55aab556aad55aab556aad552aa552aa1542a754ea9d532a654ca95522a4548a8d51aa2544a89512a1542a8550aa1540a81502a053ea7d4fa9e53ca794f29e53aa754ea9d53aa754ea9d53aa754ea9d53aa754ea9d53aa754ea9c538a714e29c538a6d4da9b536a6d4d29a534a654c298530a614c298530a614c29752ea5d4ba9752ea594b29652ca594aa9552aa514a294526a4d49a93524a4949291522a4548a91520a414828f51ea3d4728d51aa3546a8d518a2d45a8b514a294528a514a2544a89512a2544a89512a2544a89512a2144288510a214428850ea1d43a8750ea194328650ca1943285508a1142284508a1141a83504a0941282504a0941281502a05402804fe9f93f27e4fc9f93f27e4fc9f53ea7d4fa9f53ea7c4f89f13da7a4f49e93d27a4f29e53ca794f09e13c2774ee9d93b2764ec9d93b2764ec9d93b2754ea9d53aa754ea9d53aa744e89d139a734e69cd39a734e49c538a714e09c137a6f4de9bd37a6f4de9b93726e4dc9b93726e4dc9b93726e4dc9b536a6d4da9b536a6d4da9b13626c4d89b13626c4d89b13626b4d69a93526a4d49a93526a4d49a93526a4d49a93526a4d49a534a694d29a5342684d099d332664cc99532a654c899131a634c6989312624c498530a614c09812fa5e4bc9792f25e4ba9752ea5d4ba9752ea5d4ba9712e25c4b89712e25b4b696d2da5b4b696d2da5b4b49692d25a4b29652ca594b29652ca594b29652ca594b09612ba574ae95d2ba574ac9592b2564aa9552aa554aa9552a2544a89512a2534a4949292524a4949292524a294528a514a294528a504a094127a4f49c9392724d49a93526a4d49a93526a4d49a9312624b49692d25a4a4949292524a49292524a4949292524a494929252424848e91d23a4748e91d23a4748e9192324648a91522a44488911222444889112224448890d21a4348690d21a4348690d21a434869092124248290520a4148290520a4148290520a41482905202404809011fa3f47c8f91f23e47c8f91f23e47c8f91f23e47c8f91f23d47a8f51e23c4788f11da3b4768ed1da3b4748e91d23a4748e51ca394728e51ca3846e8dd1b23546a8d51aa3546a8d51aa3546a8d51aa3546a8d51a2344688d11a2344688d11a2344688d11a2344668c9192324648c9192324648c9192324648c9192314608c1182304608bd1722e45c8b91722e45c8b916a2d45a8b516a2d45a8b11622c4588b115a2b4568a91522a4548a91522a4548a91522a4548a91522a4548a514a284508a113a2744e89d13a2744c8991322544889111a2344688d1122244488510a204408811022044087d0fa1f43e87d0fa1f43c8790f21d43a8710da1b43686d0da1b43686d0da1b43686d0d21a4348690d21a4348690d21a4348690d21a4328610c21842e85d0b21642c8550aa1542a8550aa1442885109a134268490921242484508a114208410820f41e83d07a0f41c8390720d41a83506a0c4188310620c4168290520a4148290520a41482904a0941282504a0840e81d03a0740e8190320640c81502a0540a81502a0540a81502a0540880d01a0340680d01a0240480500a0140280500a00400801002004007fcff1fe3fc7f8ff1fd3fa7f4fe1fb3f67ecfd1fa3f47e4fc9f93f27e4fc9f93f27e4fc1f83f07e0fc1f73ec7d8fb1f63ec7d4fa9f53ea7d4fa9f53ea7d4fa9f53ea7d4fa1f43e87d0fa1f43e67ccf99f33e67ccf99f33e67c8f91f23e47c8f91f23e47c8f91f23e47c8f91f13e27c4f89f13e27c4f81f03e07bcf79ef3de7bcf79ee3dc7b8f71ee3da7b0f61ec3d87b0f59eb3d67acf59eb3d47a8f51ea3d27a4f49e83d079cf39e73cc798f31e63cc798f29e53ca794f21e43c8790f21e43c8790f19e33c678cf19e33c678cf19e33c678cf11e13c2780f01e03c0780f01e03be77cef9df3be778ef1de3bc778ef1de3bc778ef1de3bc778ef1de3bc778ef1de3bc778ee9dc3b8770ee1dc3b6768ed1d93b0760ec1d83b0760ec1d83b0760ec1d83b0760ec1d73ae75ceb9d73ae75ceb9d73ae75ceb1d63ac758eb1d63ac758eb1d53a8750ea1d43a874ce91d23a4744e89d03a0740e81d03a0740e81d039e738e71cd398730e61cc398730e61cc39872ce59ca394728e51ca394724e49c9392720e41c8390720e41c738e71ce39c738c718e31c638c718e31c538a710e21c438670ce19c338670ce11c1382704e09c1382700e01bf37c6f8de9bd37a6f4de1bc3786ecdd9bb3746e8dc9b93726e0dc1b836e6dcdb9b736e6dcdb9b636c6d8db1b636a6d4da9b43686d0da1b33666c8d91b23646c8d91b23646c8d91b23646c8d89b13626c4d89b03606c0d81b03606bcd79af35e6bcd79af35c6b8d69ac3586b0d61ac3566acd59ab3566acd59ab3566acd59ab3566acd59ab3566acd59ab3566a8d51aa3546a4d49a93526a4d41a734e69cd39a734e69cd39a734e69cd31a634c698d29a534a694d29a434668cd19a2344684d09a1342684d09a1340680d01a0340680d01a033e67ccf99f33e67ccf99f33e67ccf99f33e678cf19d33a674ce99d33a674ce19c338670ce19c338670cd99b33666ccd19a334664cc999330660cc19732e65ccb99732e65ccb99732e65ccb19632c658ca99532a654ca99532a654ca99532a654ca995328650ca194328650c999332664cc9192322644c8991322644c8991322640c8190320640c818f31c638c718e31c634c698d31a630c618c318630c618c318630c598b31662cc598b314628c5189312624c4989312624c4988310620c398630c618c318630a610c218330660cc1983306608c0981302604c0981300600bf97f2fe5fcbf97f2fe5fcbf97f2fe5fcbf97e2fc5f8bf17e2fa5f4be97c2f65ecbd97a2f45e8bd17a2f45e4bc9782f05e0bb9772ee5dcbb9772ec5d4ba9752e85d0b99732e65ccb91722e45c8b91712e25c4b89712e25c4b89712e25c4b89712e25c4b89712e25c4b81702e05c0b81702e05c0b816f2de5b8b716e2da5b0b616c2d85b0b596b2d65acb596b2d45a8b516a2d45a8b49692d25a4b49692d25a0b41682ce59cb31662cc598b31662cc598b31662cc598b31662cc598b31662ca594b29652ca594b29642c8590b19632c4584b09612c2584b09612c2584b01602c0580b015f2be57caf95f2be578af15e2bc578af15e2ba574ae15b2b6568ad15a2b2564ac9592b2564ac1582b0560ab9572ae55cab9572ac558ab1562ac558ab1562ac554aa9552aa554aa9542a8550a99532a4548a91522a4548a89512a2540a81502a0540a814f29e53ca794f29e53ca794f29e53ca794f29e53ca794f29e538a694d29a534a694d29a534a694d29a534a694d29a534a694d29a534a694c298530a614c298530a614c29652ca594b296528a514a294524a4948290520a4148290520a4148290520a4148290520a394628c514a294528a514a2945288510a214428850ca1142282504a0941282504a0140280500a0140280500a014027e4fc9f13e27c4f89f13e27c4f49e93d27a4f49e93c2784ec9d93b2764e89d13a2744e89c9392724e49c13826e4dc9b93726e4dc9b93626c4d89a9352684cc999322644c8991322644c8991322644c4989302604c0981302604c09792f25e4bc9792e25c4b89692d25a4b49692d2584ac9592b2564ac951292524a4949292524a4949292504a0941282504a0941282504a0941282504a09392724e49c9312624c4989312524a4949292524a4949292524a490921242484909192324648c91923244488911222424849092024047c8f91f23e47c8f91f23c4788f11e23c4788f11e23c4748e91d23a4748e11b23646c8d91b23646c8d91a2344688d11a2344688d11a2344648c9182304608c1182304608c11822e45c8b91722e45c8b91622c4588a9152284508a1142284508a11422845089913226448891122244488911122244488911222444889102204408790f21e43c8790f21e43c8790f21e43c8710e21c4348690d21a4348690d21a4348690d21a4348690d21a4348690d2184308610c21842c8590b216428851092124248410720e41c8390720c4188310620c4188310620c4148290520a41082103204408811022044088110220440881102202404809002003fc7f8ff1fc3f87f0fe1fc3f87f0fd1fa3f07e0fc1f83f07e0fb1f63ec7d0f91f23e47c8f91f23e47c8f91f23e47c8f91f23e07b8f71ee3d87b0f61ea3d47a8f51ea3d47a8f51e83d07a0f41e83d0798f31e63cc798f31e63cc798f31e43c8790f21e43c8790f21e23c4788f11e23c4780f01e03c0780f01de3b8770ee1da3b4768ed1da3b4768ed1da3b0760eb1d63ac758ea1d43a4748e91d23a0740e81ce39c730e61cc398728e51c8390720e41c8390720e31c638c710e21c2384708e11c2384700e01c03806f8df1be37c6f8df1be37c6f8df1be37c6f8df1be37c6f8df1be37c6f0de1bc3746e8dd1b836c6d8db1b636c6d8db1b63686d0da1b23646c8d81b03606c0d71ae3586a8d51aa3546a8d51aa3546a0d41a83506a0d41a634c698d21a2344688d11a2344688d11a2340680cf19e33c678ce19c338670ce19c334668cd198330660cb196328650ca194328650ca192324648c9192320640c8190320640c8190320640c718e31c638c718e31c638c718c318628c518a310620c4188310620c318630c610c2184304608c1182304608c1180300600c01803005f8bf17c2f85f0be17c2f85f0be17c2f45e0bc1762ec5d8bb1762ec5d8bb1762ec5d8bb1762ec5d8ba1742e85d0ba1742e45c8b91722e45c8b91722e45c8b91722e45c8b91702dc5b8b716c2d85a8b516a2d45a0b41682d05a0b41682d05a0b41682d0598b31642c4588b01602c0578af15e2bc578af15e2b8570ad15a2b4568ad15a2b4568ad15a2b0560ab1542a8550aa1542a8550aa1542a8550aa1542a8548a815029c538a714e29c538a714c298530a514a290520a414628c518a314628c510a2144288508a1142284508a11402804f89f13e2784f09e13c2744e89d1382704d89b13626c4d89b1362684d09a1342684c89813025c4b89712c2584b09512a2544a8941282504989312624c4989212424849092124248488911222404809011e23c4708e11c2384708e11c2344688d1182304608b11622c4588b1162284508a1142284508a114228448891102204408710e21c4388610c2184308610c2144288510a2144208310620c41883104204408811022044088110220440080100200400800fe1fc3f87f0fe1f83f07e0fc1f83f07e0fc1f83f07d0fa1f03e07c0f81f03e07b0f61ec3d87a0f41e43c8790f21e43c8790f21e43c0780f01e03c0780ee1dc3b8770ee1dc3b8770ee1dc3b8770ee1dc3b8760ec1d83b0760ec1d43a8750e81d03a0740e61cc398720e41c4388710e01c03806f0de1bc3786f0de1bc3786f0dc1b43686d0da1b43686c0d81b03606c0d81b03606c0d81b03606c0d81b03586b0d61ac3586a0d21a4348690d21a4348690d01a0340680ce19c330660cc198330660cc198330650ca194328640c818c310620c4184308600c01803005f0be17c2f85f0be17c2f85e0ba1742e05c0b81702d85b0b616c2d85b0b616c2d05a0b41642c8590b21602c0580ae15c2b0560ac1542a0540a81502a0530a614c298530a614c290520a21402804f09e13c2704e09c1382684d09a1302604c0981302604c09812c2504a0941282504a0941282504a09412424849092124248490901202384608c1142284508a114228450881102204308610c218430861082104208410821041082104208410821002004007e0fc1f83f07e0fc1f83f07e0fc1f83e07a0f41e03b0760ec1d83b0760ec1d83b0760ec1d03a0740e41c8390720e41c8380700e01c0380700dc1b83706c0d81b03606c0d81b03506a0d41a0340660c8190320640c8188310620c0180300600c01802f05e0bc1702d05a0b01602c0580ac1582b0540a8148290520a41402804e09c1382604c0981302504a094120240480901202304608c1102204408810821042084108210400801002004007c0f01e03c0780f01d0380700d81a0340680d01a0340640c8190300600c01702e05c0b81702c0580b0150280500a01302604c0901202404809011022044080100200400801002003c0780e01c0380700e01c0380680d01a0340680d01a0340600b0160280500a012020040080100200400700e018028050080100200400600c0180200400400000)))
def seqs (r : ℕ) : ℕ := (if r<9 then (if r<5 then (if r<3 then 0x2ffa37f51bf90dfb86fd637e81bf18df7c6fb837d71be88df286f7237b31bd48de806f3c379d1bcd0de606f1e37891bc30de146f0437771bbb0ddc46ee037681bb38dd786eb237581baa8dd346e9437441ba00dcec6e6e37321b988dcbc6e5037161b8a0dc4c6e1c370d1b838dc106dec36f51b778dbb06dce36e41b6d8db686dae36d21b660db246d8c36bf1b5d0dad06d5a36ab1b540da946d48369f1b4f0da6c6d1e368d1b460da046cfc36781b3a0d9c46cdc366c1b2c8d9586ca836501b250d91c6c82363f1b1c0d8d86c64362d1b160d8986c42361a1b0b8d8486c1e360b1afd0d7e46bda35e51af10d76c6ba635cf1ae20d70c6b7c35bd1add8d6e86b6835af1ad70d6a46b4a35a21ace0d65c6b2235901ac70d62c6b0e35841abe0d5e46aea35701ab78d5a86ad235661ab00d56c6aa835511aa78d5146a80353d1a9c8d4d86a5c352a1a940d4946a4435161a8a8d43c6a1835091a830d4046a0034f81a790d39869b434d71a6a0d34c699a34c81a628d304697e34be1a5d8d2c0695834a01a4f0d26c690634801a3e8d1e868f234741a398d1a868ce34651a2f8d148689834491a220d0f86864342e1a158d0a0684c34191a0a0d044681a34021a008cfec67f033f619f78cfa867d233e319f00cf6067aa33d419e48cf08678033bd19de0ced8676233a819d20ce7c6732339519c98ce186706338119c00cdf866f4337519b88cdbc66d6336219ae0cd5866a6334819a38cd14667c333b199c8cce06660332f19950cc9066343318198b8cc3866183309197e0cbe465ee32f319780cbb465d632e519720cb7065b232d6196a8cb40659e32ca19638cb00657a32b819588cab0654a32a0194b0ca4c651c328a19408c9d864e4327019338c99064ba325a192c0c94864963249191b8c8d06462322d19138c884643c321c190d8c84863fa31f518f70c7a463c031dc18ed0c74c63a231ce18e40c71c637e31be18dc8c6e0636631b218d50c6a4633c318b18c40c618630a318218be8c5e462ee317318b88c5a862ca316418af8c56c62a0314c18a38c51862803138189a8c4ac6252312618910c474622e310e18868c42c62103104187b0c3d461d830e718718c37461b030d218688c324619030b618538c290614430a118480c2306102307d183d0c1d460dc306918330c19460c63060182f8c16860943042181f0c0e46064302718100c0606022300f18070c0306016300618028c0005ffe2ffc17fb8bf905fc22fd517e98bf405f8c2fc417e08bf005f762faf17d28be885f2e2f9617ca0be4c5f222f8d17c50be205f0e2f8217bf8bdec5ef22f7817ba8bdcc5ed82f6617ae8bd6c5eaa2f5217a10bcfc5e7a2f3c179a0bcac5e542f2817920bc7c5e382f1217878bc285e0e2f00177f0bbdc5dde2eee17760bba05dc42edf176a0bb445d8a2ec217608baf05d762eb8175b0bacc5d602ea717508ba685d2a2e9417470ba145d062e80173f8b9e45cee2e7617340b9885cc22e5217238b90c5c802e3e171e8b8d45c622e2e17160b8745c382e17170b0b84c5c202e0717010b7fc5be42df016f78b7b45bd42de916f30b7905bb42dc616e28b70c5b722db316d88b69c5b4a2d9f16cc8b6605b2a2d8a16c48b6045afa2d7b16bd0b5c85ae22d6e16b30b58c5ab82d5916a98b5385a962d4816a08b4ec5a642d2f16930b4845a362d18168b8b4505a182d0816818b40859fe2cfd167b0b3c059dc2ce516710b37c59b82cd8166a8b34c599a2cc916638b31859882cbd165b8b28c59402c9416488b22859102c81163f0b1f058e62c6f16350b1a458c82c60162f0b16858aa2c5416278b124588c2c40161e8b0dc58622c3016120b08858422c1e160e0b06058202c0f16048b00c58022bfe15fd0afdc57d62be315f10af7457ae2bd615ea0af38579a2bc415dd8aee4576c2bb315d78aeb057542ba615d20ae7457342b9515c60ae0856fa2b7c15bc8adb856d62b5b15a80ad30567c2b3815988aca0564a2b20158f8ac5056262b1115870ac2c560a2b04157c0abb455ce2ae6156e8ab6855b02acf15670ab18557e2abc155b8aac455602aa815538aa7055362a9315460a9f454f62a6f15360a9a454cc2a65152e0a95854a22a4e15268a908547e2a3e151a8a8cc54642a3015168a8a454462a1415088a83c540c2a0215000a7f053f229f614f50a7a053ca29df14eb0a74c53a029cf14e60a704538029bb14dd0a6d4535829ab14d48a698533e299914ca0a64c5316298814c28a61052f6297514b68a5b052d4296314ad8a56052a4294e14a00a4c45260292a14938a4905244291f148e0a460522c291514860a410520628fe147b8a3ac51d228e814728a38051b228d7146a0a340519628c8145f0a2e4516428af14568a2b05148289d144c0a2545122288914430a2145104287a143b8a1b450c82862142f0a15450a4284f14248a11850882841141d8a0d45068283214178a0ac5050282614118a04c501c2804140109fd84fe627ef13f489f9c4fcc27e413f009f204f8627bf13dd09edc4f6027aa13d289e844f36279913c809e284f0c277e13bc09ddc4ee8277213b789d884eba275a13ac89d384e962744139e09ce04e6c2732139389c844e3c271d138a89c484e122705137f89bd84de226e8136e09b6c4dac26d3136509b244d8626be135a09ac44d5c26ac135489a704d2e2690134709a344d1626871340899f04cf22678133a899cc4cda266613320998c4cc0265a132b899484ca2264f1326099084c80263c131b898d04c4a262413110987c4c3c26191300897e84be225e312f10977c4bb825d412e9897344b8a25bf12dd896c04b5425a112d0096744b36259212c7896304afa257a12bb095c04ad6256712ad895544a9a254912a3895184a882541129c094d04a5625281293094704a3425171288894284a0e24f9127c093b449d824ea12748937849b624d8126a89350499e24ce126309308498024bf1259892ac495024a4124f0922849062480123f091ec48ee24751235891a048c02456122a0914c48a2244a1222890fc487c242f12148909848242411120589024480c2403120108ffc47f223f411f708fa847d023e411f088f7047b223d211e788f34478e23c111e008ef8477a23b811db88ec8476223ae11d288e8c4734239911ca08e40471c238711c208e0846fe237611b808db446cc236311b088d6846b0235711aa88d50469e234e11a488d204680233f119e08ce84668232d118d88c64462c2312118688c24460e2300117e88be045ea22f4117888bb045d622e0116d08b5c45ac22ce116408b10456622af115008a6845242291114608a20450c2285114188a0844fa227c11340897844b6225811298894044942244111d888d4445c2229111188888443e221c110d088504416220a11028880443fc21f910fa887c043d821ea10f38878043bc21d710ea08748439c21c810de886e4436821b310d588694434421a110cd88660432a219310c688630430e217e10ba085b842b8215910aa085444296214a10a388508427221381096884b0424e2124109188474423421181087884304216210910828840841fa20fa1079883b441d620e710710836041a420d0106788324418c20c4106188304417c20b51058882bc415820a810530828c4144209710470821c410a20841041081f840ec20751037881a840c82061102e8816040aa205110270813040962048101f880f4407420371018080a84050202510120807040362019100b080544020200f10060801c400c20011 else 0x17ff3bfd9dfe0efe677ec3bf21df8cefae77d23be79df38ef9677c63be01def0ef7477b93bd69dea8ef4a77a13bcf1de60ef18778a3bc21de0cef00777d3bbd9ddbceedc776c3bb59dda4eec0775f3bad1dd5ceea677513ba69dd08ee7e773e3b9c1dcccee5477263b919dc84ee4077173b8a9dc50ee2277063b829dbe4ede276ee3b741db9cedc876df3b6a9db4ced9e76c63b621db00ed7a76b83b5a9dab8ed5876a33b511da74ed2676903b471da14ed0876813b3d9d9e4ecec76723b351d96ceca876513b271d930ec9276403b1f9d8e8ec7276343b199d8acec5476223b0d9d860ec2476103b039d80cec0275fd3afd1d7d4ebe875f23af59d780ebb275d73aeb1d744eb8e75c23ae09d6cceb6475af3ad61d690eb40759e3ace9d66ceb22758f3ac61d624eb0a757f3abe9d5f0eae075683ab11d57ceabc755c3aac9d560eaa0754d3aa49d510ea7c75343a979d498ea4675203a8e9d470ea2c75133a889d438ea1475083a839d410e9f274f53a751d39ce9c874e13a6d9d368e9ae74d53a631d308e97e74bd3a599d2b4e95674a83a509d27ce92a748f3a469d230e91474863a409d1f8e8f674783a3a1d180e8be745d3a2b1d150e8a274503a239d104e878743b3a1b1d0c8e84c74243a119d074e83474183a091d03ce81274083a029d00ce7e073ed39ed9cf64e7b073d339e49cf10e77c73bd39dd9cee8e75e73ae39d01ce7ce722739039c71ce2ce70e738439c11cdf8e6f8737539b51cd98e6c8736339b09cd6ce6aa735239a61cd20e686733d399e1ccdce66c733339971cca0e63c731b398b1cc54e60072fb397d1cbe0e5e272ec39759cb98e5c472dd396b9cb50e5a072ca39629cb04e57c72b239569ca9ce54c729e394e9ca60e52e729439471ca0ce4fe727d393d1c9d8e4e6727139329c940e482723d391b9c8d0e464722f39159c894e43e7219390b9c850e420720d39059c820e3fc71fb38fb1c7cce3de71ea38f49c79ce3b071d538e71c730e39671c938e11c700e37871b638d89c69ce34471a138ca9c64ce324718a38c31c604e2e2716f38b61c5ace2c6716038ae1c564e2ac715438a69c510e284713e389c1c4cce242711d388d9c468e230711738871c430e2127108387d1c3dce1e670f038729c364e1ac70d538691c334e19470c338601c2ece17070b138541c28ce1407099384b1c24ce120708b38439c210e104707c383b1c1d4e0d2706738321c178e0b07057382a1c148e096704638229c0f0e074703638169c0a0e0447021380c9c04ce024700c38051c01ce006700037f79bfacdfd26fe637f01bf7cdfba6fc737e21befcdf7c6fbc37dc9bec8df486fa137cd1be2cdf0c6f8037be9bddcdeec6f7437b69bd94deb06f5637a81bd30de946f4637a09bd00de6e6f2b37949bc8cde446f1937871bc34de146f04377e1bbecddf26ef6377a9bba8ddce6ee6376f1bb3cdd986ec8375d1bad8dd686eab37529ba90dd306e9637499ba40dd126e83373b9b9d4dcde6e6e37341b998dcca6e5a372c9b934dc8e6e4537211b8f8dc786e38371b1b8c8dc5e6e2d37121b880dc306e1437079b838dc0a6e0036ff9b7f0dbf46df736f99b7c4dbdc6de836ea9b748db9a6dc936df1b6dcdb686db236d61b6acdb446d9d36cb9b650db266d8736c11b5ecdaf06d7536b61b590dac06d5b36a91b544da9c6d4936a41b518da866d3d369c9b4d0da5c6d2b36951b4a0da3c6d1c36881b428da066d01367d9b3b8d9d26cdd366c9b358d9946cc436611b2f0d9766cb6365a9b2c0d9586ca936539b298d93c6c9536471b22cd9126c8536401b1dcd8ec6c6b36351b188d8c26c5c36269b11cd8866c3e361e9b0e0d8626c2e36159b0a4d84a6c20360e1b05cd8266c1036069b02cd8026bff35ff1afe4d7e66bef35f49af78d7b66bcf35e41af0cd7846bc035da1aeb8d7546ba535cf9ae64d7306b9635c81ae24d7026b7d35b91adc4d6dc6b6b35b41ad98d6c66b5a35ab9ad38d6886b41359f1acecd6726b3035969acb0d64c6b2135901ac74d6366b1735829abe8d5e86af335789abb8d5c46ae1356f9ab70d5aa6ac935631aaf4d56e6ab235541aa68d5326a9435489aa20d4fc6a7935391a9a4d4ce6a60352f1a974d4b46a55352a1a93cd4986a4935231a908d46e6a2b35141a890d4446a21350f1a870d4306a1535079a80cd3f669fa34fb9a7d4d3e869f234f89a7acd3ca69e334f11a770d39c69ca34e11a6e4d36c69af34d61a684d32a699234c71a630d310697d34be1a5e4d2e8697334b69a5acd2bc694c34a31a504d2766937349a1a4bcd258692834901a47cd226691134881a41cd20a690434811a3ecd1f068f534791a3b4d1ce68e6346e9a348d19e68ce34659a314d17468b934589a2acd15468a2344e1a26cd12c689234479a234d112688434401a1ecd0de686c34359a198d0ba685a342b1a138d090684234209a0d4d066682934121a08cd0366815340a1a044d004680033fe19fd8cfe867f333f899fb4cfce67e433eb19f54cfa667d033e519f24cf8e67bd33dd99ea4cf44679f33cd19e64cf2e678d33c419e14cefe677b33b819db0cece676633b199d80ce7e6739339819cb8ce56672a339219c70ce306716338999c30ce0c6703337f19bf4cdf466f8337a99bbccddc66e9337199b80cdb866d9336b99b2ccd9066c7335c99ac8cd5466a9334f19a74cd36669a334c19a50cd0c66803338999c0ccdc6667332f99978ccb26655332519924cc886640331d998d0cc506625330c99844cc0e66053301197f8cbf665f632f99979ccbc265dd32ed19744cb9865c332df996e8cb5a65aa32d09967ccb3c659b32c819634cb14658732c0195f4cae4657132b7995a0cac6656232af99558ca96654532a0994fcca7065363299194b0ca526527329219484ca3c651d328d19448ca1c6509328419414ca0064f6327599394c9b664d832699933cc99264c73261992f8c97664b43258992b0c94464a0324e9925cc92c64903240991f0c8f06472323699190c8c66461323019178c8b46455322899120c88a6442321c990ccc85c642d32141909cc84a642432111907cc8326413320519010c7fa63ec31f318f8cc7c463df31eb98f50c7a663d031e298f10c77c63bc31da98ec8c76063af31d318e84c740639b31cc18e48c71c638531c198dfcc6f4637031b718d94c6c4635c31a998d34c68c6341319e98ce8c6706337319798cacc64c631c318b98c50c620630a318118bf0c5f662f8317698bb0c5d462e9317198b80c5ba62db316a18b38c59662c9316118afcc57462b3315898ab8c55062a7315098a7cc53c629c314c18a48c52062813140189f8c4f66277313a989b0c4d66268313298964c4ae6254312898910c47e623e311c188d8c46a62333118188a8c44e622631101886cc42e6211310718830c40c620330ff987f4c3dc61e130ed98758c3aa61d230e798728c38e61c330e0986e0c36e61b230d7986b8c35261a230d018668c332619330c598610c302617f30bd985d8c2e6617230b6985b0c2d2616330b098560c2a8614e30a1984fcc2786139309a184acc24e6125309118470c2306116308798428c21261073080183f4c1f660fa307a983d0c1d860df306e98368c1a260d030671832cc19060c7305e182e4c16460b03057982a4c14c60a1304f18268c1286092304618220c10a60833041181f4c0f860773038981b4c0d46068303298188c0be605b302c98140c0946049302318110c07660373018980b8c056602930141808cc044601f300e98068c026600e30069802cc0146008300298010c00260003) else (if r<7 then 0xbfd2dfcd6fe2b7eb5bf22df896fc2b7df5be4adf1d6f8cb7c15bdc2deb96f46b79f5bccade516f20b78d5bc12dded6ef2b7785bb9addbd6edab7675bb22dd796ebab7585ba7add396e98b74b5ba2adcf56e6eb72e5b96adc9d6e48b71f5b8f2dc656e30b70d5b832dc0d6e02b6fa5b7aadbbd6dd8b6e55b71adb816db8b6d75b69adb296d88b6b95b582daa56d4eb6a15b4eada696d2ab68c5b3ead9cd6ce0b66b5b352d9a16ccab65e5b2dad9656cacb6505b27ad91d6c8cb6405b1bad8c96c62b62c5b12ad88d6c3ab61a5b0b2d8516c20b6055b012d8056bf8b5fb5afc2d7cd6be4b5ec5af32d7916bc6b5d85aea2d7496b9cb5cb5ae4ad7196b7eb5ba5ad8ad6b56b54b5a55accad6616b18b5835ac02d5f96af4b5745ab7ad5a56ac4b5605aafad5756aa2b54d5aa5ad5216a7cb53c5a9aad4cd6a54b5295a932d4816a3cb51b5a8bad4556a28b5115a85ad4196a06b4f95a7a2d3c569dcb4ed5a752d39d69b6b4d85a6aad34d699eb4c75a632d3116970b4a95a542d28d6944b49d5a4e2d2696920b48e5a46ad21568ecb4705a37ad1b168d4b4665a30ad16d68a8b4515a24ad1216886b4425a1fad0e56868b42b5a13ad089683eb41c5a0aad01d680cb40359faacfc967dcb3e659f2acf7167b4b3d759eb2cf4567a0b3cb59e3acf096782b3bc59dcaced96764b3af59ceace6d6722b38959c32cdfd66fab37c59b9acdc166dcb36859b12cd7d66bcb35c59a82cd356692b34359a02ccbd6656b32659912cc816638b3195988acc1165feb2fe5979acbc165deb2ec59752cb9165c0b2dd596dacb5d65aab2d259672cb256584b2bd595cacacd6550b29e594daca356514b28159402c9f964f0b27459392c9c564c4b260592fac95964a8b25159282c92d648eb244591b2c8b5644eb223590eac869642eb2125907ac8256410b20558fd2c7dd63e0b1e158ef2c76d63acb1d358e92c73d6398b1ca58deac6e96370b1b558d8ac6b96358b1a958d2ac6896334b19758c9ac641631cb18b58b82c5bd62d4b16958b22c58562aab15458a92c53d6298b14658a1ac4f56278b139589b2c4b96254b12558912c4796226b10f58862c40561f6b0fa587bac3b161ccb0df586e2c36961a6b0cd585fac2f96172b0b558592c2a9614eb09d584dac25d611eb0895841ac20160f4b079583b2c1c560ceb06558322c17d60b0b05258282c1316088b03e581aac0d1605eb02e580fac0696016b00a5802ac0055ff0aff657f7abfa55fceafe057ef2bf615faaafcc57e5abf255f8cafbc57dbabec15f44af9957c92be195f06af8057bd2bdd55edeaf6857b1abd815eb2af5357a6abd215e8eaf4557a22bd095e60af26578eabc695e2eaf155788abc315e06aefc577cabbd15ddaaeea57722bb7d5dbcaedc576cabb595daaaecf575eabae15d5eaeae57562baa15d4aaea3574caba4d5d22ae8e57452ba1d5cf8ae7557382b9b55cd8ae695733ab9855cbcae5a572c2b95d5ca8ae525727ab92d5c8aae3c571bab89d5c3cae1b5709ab8495c1aae0957022b80d5c00adfd56fdab7e15beaadef56efab7715ba6add156e72b7355b96adc856e3ab6e15b6aadb256d7ab6a95b42ada056cdab6695b2ead9456c92b63d5b18ad8556c12b5e55ae8ad7156b52b5a15acaad5f56adab5595aa6ad4f56a62b5295a92ad4156a02b4e95a70ad37569aab4c95a62ad265691ab4755a32ad0d56842b40559f8acfb567b2b3d559deacea56732b38559bcacd25668ab339597aacb65659ab2c1595cacab5653ab2955944ac9b56482b2355912ac7d563d2b1dd58d0ac665632ab18d58b8ac59562bab129588aac3b561cab0e1586cac325616ab0815828ac115605ab0195800abfd55f72afad57ceabe255f0aaf7957b2abd355e6aaf115768abab55d32ae955744ab9755c8aae355714ab8855c3aae1556feab7e55bcaadd556e6ab7055b52ad7556b6ab4e55a5aad25568cab43559e2ace95668ab21558faac79562cab105583aac055600aafd557baabbd55dcaaec55702ab7d55baaada556b2ab5155a0aaca55622ab05557eaabc55582aab15552aaa65551aaa855530aa8e5545aaa155500aa79553b2a9d154e2aa6d5535aa98954b8aa585529aa9355498aa4755202a8f9547aaa3a551aaa8b15452aa1c550d2a85d5426aa1055072a82d540ea9ff54ff2a7e553e0a9ef54f4aa76953aea9d554e8aa7195386a9bc54dcaa6d15366a9a754d2aa689533ca99954cc2a63d5302a98054bd2a5c952e2a96e54b32a58d52aea95354a82a52d5294a94854a22a4f95276a939549aaa4b55258a9275490aa4615228a90c5484aa4215204a8fd547b2a3d151e2a8e754712a38551bea8dc546daa3615198a8bd54592a2bd5156a8a85451aa27d5132a89454452a221510ea87c543c2a1cd50dea86c54352a19d50baa85a5424aa1195084a840541eaa0d95066a82d5415aa0a15048a8225410aa041501ea80a5404aa0195002a7fb53f8a9f954fc6a7e053eea9f5d4fa8a7ce53e6a9ed54f66a7af53d529e994f42a7a053cea9e494f1ca78953c429e0d4f04a77d53be29dcd4ee0a76b53b429d954ebea75e53ada9d494e82a73e539c29cbd4e52a725539129c7d4e32a711538829c394e14a707537fa9bed4df0a6f65374a9b9d4dc8a6e1536d29b494d9ea6c65362a9b0d4d80a6b9535ba9ac14d4ea69e534e29a6d4d2ca68c5342299f94cf0a6745337a99b14cd6a669532e299694c90a6475320a98fd4c78a6305316a98a94c52a626530da98554c1ea6085303297f54bf8a5f952fb297cd4bd4a5e852f3a97914bb2a5d652eaa97414b8ea5c052dea96c94b5ca5a952d42967d4b2ea59452c6a962d4b0aa58152bf295f14af6a57052b6a959d4ac2a55852a6295154a86a53f529ca94d14a62a52e5295294914a42a51f5289a94494a1aa5045281a93e949f0a4f75279293ad49d2a4e85271a938149b2a4d65268293154982a4be525da92e1496ca4b25256a92b14948a49e524da92554928a48e5242a91e948e6a4705237291b548c8a462522fa915548a0a44a5223291114876a43a5219290b14856a4285212a9081482ca4135208a90114804a3f651f628f9947c0a3db51ec28f5d4796a3c851e328f0d477ea3ba51da28eb9475aa3aa51d0a8e794732a39251c6a8e31470ca38351c028df546eea37451b1a8d8146baa35651a528d154688a333519928c9d4646a321518ea8c51461ca309518428c1545fea2fa517ba8bd145e0a2ea517428b8945b8a2db516b28b0d4574a2b5515628a99454aa2a2514ea8a5d452ca2905146a8a1d44f8a279513aa89cd44dea26d51332898d44c2a2605127a89314496a2485120288f54478a239511a288cd445ca2285113a8889443ea21e510da88654430a21351062881943f6a1fa50fc287dd43d8a1e950f12877d43b8a1da50eca875d43a6a1cb50e5287154388a1bc50db286d54364a1b050d6a868d4340a19b50ca28645431ea18e50c4286154306a17f50bea85e942f2a16e50b5a859d42caa16450b12858542b8a15b50ab2854942a0a14d50a3a8511427aa1345095a847d4238a11a508a284454220a10a50842840941f6a0f95079283b541d2a0e75071a837941baa0d8506aa83394196a0c95061282fd416ca0b15057282ad4150a0a7504fa8261412aa093504928241411ea08a5040a820140f6a075503a281b140d0a0665032a817540b2a0565028a8135408aa0445021280fd407ca0355019a80c1405ea02c5015280a5404ca01a500c2805d4024a0115007280314016a00950032800d4004a0005 else 0xbf4bdfa1efcaf7e37beebdf65efacf7d47be73df2def8ef7c57be13df05ef7ef7b87bdb3decdef5af7a47bd1bde75ef1cf7807bbe3dde9eeeef76d7bb53dd89eea4f74f7ba4bdd0dee80f73d7b9d3dce1ee6af7317b973dcadee4cf7207b8e3dc69ee2ef70e7b843dc1dedf8f6f37b793dbb5edc2f6e07b6dbdb69edaef6d27b68bdb31ed90f6c67b61bdadded62f6aa7b53bda79ed32f6987b4abda25ed0cf67d7b393d98decc4f65f7b2e3d951ec9cf64a7b223d905ec7ef63e7b1e3d8c1ec58f6237b10bd881ec3cf61d7b0a3d849ec1ef6097b043d815ec00f5fd7afd3d7e5ebecf5eb7af53d791ebbef5db7aeabd74deba0f5cd7ae4bd6ddeb6af5b47ad93d6b9eb4af5a37accbd659eb20f57c7abdbd5e5eaf0f5767ab6bd5b1ead4f5677ab23d581eabaf5557aa7bd539ea96f53a7a983d4b5ea56f5247a8fbd465ea26f5127a87bd429ea12f4fe7a7abd3d1e9def4ec7a743d399e9c0f4dc7a69bd339e994f4be7a5dbd2e1e96af4af7a54bd291e942f49b7a4d3d249e922f48e7a3e3d1cde8e0f46b7a343d179e8b8f45b7a283d11de88cf43e7a1ebd0d1e864f4297a143d095e846f4227a0b3d04de820f4077a02bd005e7f6f3f879f93cfc1e7d2f3e779f1bcf55e7a8f3c979e43cee5e75af3ab79d2bce85e732f39879cb3ce4de724f38c79c53ce11e706f37e79bdbcdd1e6d8f36679b13cd81e6baf35779a9bcd41e69af34b79a23cd09e67ef33e799e3ccbde652f3267991bcc79e62af3127985bcc09e5faf2f9797bbcbc5e5dcf2ed79753cba1e5cef2e479713cb6de5b0f2cf7963bcb11e570f2b579573cab1e556f2a87951bca71e52ef29479483ca35e502f27f793dbc9c1e4def26d79353c999e4bcf25d792a3c931e492f2487921bc901e474f2347919bc8b9e448f222790fbc86de42af20d7903bc80de402f1fa78fc3c7d1e3d0f1e578ed3c75de3acf1ca78e3bc705e37cf1bc78db3c6cde364f19e78cd3c645e318f18278bfbc5d9e2e6f16e78b3bc585e2bcf15978aabc549e2a0f14a78a03c4ede26af1327898bc4ade24cf12378913c465e22cf1147888bc435e214f108787fbc3e5e1eaf0f378783c3a9e1cef0e47870bc381e1b4f0d27865bc321e18cf0bf785ebc2c1e15af0ab784fbc279e136f096784abc231e114f08178403c1f9e0f6f077783a3c1b1e0caf060782fbc159e0a8f04e7819bc0c9e046f021780c3c049e016f00978003bff1dff4eff077f6bbfaddfcaefe277edbbf65dfacefd277e53bf25df86efbb77da3bec5df5cefa977d03be5ddf26ef8e77c6bbe2ddf0eef8477c13bdf9def2ef7877b53bda5deccef6377b03bd6ddeaaef5477a8bbd31de80ef3d779bbbcd9de54ef277792bbc89de3cef1b7789bbc41de1eef0777833bc11de02eef277743bb99ddbeeedd7769bbb41dd9ceecd775dbbac1dd58eea777503ba79dd3aee987748bba0ddd00ee7d773b3b9d1dce2ee6b7732bb959dcaaee5377283b931dc88ee41771bbb8d5dc64ee287712bb87ddc32ee177706bb82ddc10ee027700bb7f1dbf6edf876fb3b7cddbdaedea76f4bb79ddbbceddb76ed3b761dbaaedd176e63b72ddb84edbf76de3b6d9db62edae76d3bb67ddb38ed9876cabb635db0ced8376bd3b5d5dae4ed6c76b43b571dab2ed5776ab3b54dda9ced42769cbb4e1da58ed2a76923b485da3aed1a768c3b45dda2aed1176873b3fdd9eeecf376783b3b9d9daeceb76753b391d9beecde766cbb359d9aaecca765ebb2e1d962ecaf7651bb281d932ec937648bb239d916ec8576413b205d8f8ec76763abb1c1d8d2ec64762ebb169d8aeec547627bb12dd890ec457621bb0f1d874ec36761a3b0c5d860ec2a7613bb079d832ec1376093b035d808ec0375fc3afb9d7d6ebe275f03af59d7a2ebcb75e3baf05d77eebb975dabaec9d742eba075cf3ae6dd734eb9475c7bae31d716eb8675c13ae01d6e8eb6d75b43ad95d6c8eb5e75ac3ad59d69eeb4c75a3bad19d682eb38759bbacc9d658eb2b758bbac41d610eb04757dbabd5d5e4eaea75733ab79d5baeacf75673ab15d586eac2755ebaae9d560eaa575523aa85d530ea9375483aa35d518ea897541ba9f5d4eaea6f75373a97dd4b4ea59752bba915d484ea3e751e3a8edd472ea387517ba8b5d448ea20750dba861d416ea0574fe3a7ddd3e6e9e874f23a789d3c2e9de74ecba749d39ae9c974e33a6edd374e9b774d93a6c5d35ee9ac74d5ba695d33ae99c74cb3a651d322e98a74c43a5fdd2f6e97874b9ba5a9d2c0e95b74aaba549d2a2e94e74a4ba519d27ee93d749e3a4e9d272e92e7496ba4a1d24ae924748b3a449d206e90174803a3edd1dee8ee74763a3a5d1bee8da7469ba329d188e8c27460ba2fdd16ae8b07456ba2b1d14ee89574493a219d106e87f743e3a1ddd0e8e8717436ba1add0d4e8687430ba16dd0b0e84f7423ba111d07ce83d741d3a0d5d058e820740e3a069d01ce80d7403ba011cff0e7ef73f539f99cfc8e7db73ebb9f3dcf8ce7c373e039ef1cf6ee7b373d8b9e95cf44e79f73cdb9e59cf2ae79073c7b9e25cf0ee78073bd39dadceb4e75973abb9d41ce9ce74b73a539cf9ce6ae72d739639c9dce4ce721739039c61ce18e7087382b9c09cdfee6fd7378b9b9dcdc2e6df736db9b49cd98e6c97363b9b19cd70e6b5735939ab9cd50e6a67351b9a81cd3ee699734a39a45cd1ae6887342b9a05cce6e6727334b9991ccc0e6557327b9931cc8ce642731bb98d9cc62e62d731139885cc38e618730ab980dcbfce5f772fab97d1cbe4e5eb72f2b9789cbc0e5dd72ee39759cba8e5d172e6b9729cb90e5c772e2396e5cb70e5b672d3b9699cb42e59572c8b9631cb12e58272bbb95d1cae0e56e72b0b9579cab6e55972ab39549caa0e54f72a1b94e1ca68e52c7294b9489ca3ee51a728cb9451ca22e5107285b941dca08e4fb727c393d9c9e0e4ed72733938dc9c2e4dd726939339c98ce4c57260392fdc96ee4b0725439295c93ce4997249b923dc912e4847240391e1c8e2e46c72313917dc8b8e4577226b9105c87ce43c721ab90cdc864e4307214b9081c83ce41b720bb903dc816e408720338fd9c7e6e3ee71f6b8fa1c7cee3e571ecb8f4dc79ee3cc71e538f25c782e3bd71ddb8ee9c756e3a871d338e89c734e38d71c5b8e29c70ae38471bfb8dc1c6dee36371b038d79c6b6e35771a8b8d25c68ae343719b38cd1c660e32b719538c9dc642e31f718e38c59c624e30d718638c19c606e2fe717ab8bc9c5dce2eb7174b8b95c5c6e2e0716e38b41c596e2c87163b8b15c582e2be715cb8ac9c552e29d714d38a61c528e28f7144b8a19c500e27a713bb89cdc4e2e262712fb8965c4a4e2507127b8935c48ce241711d388c9c45ee22b711438899c43ae21c710cb8839c40ee2047101387f9c3f2e1f670f7b87b1c3c2e1e070eeb876dc3b4e1d870e5b8709c37ee1bd70dd386d1c366e1ad70d5386a1c342e19c70ccb8635c318e18a70c3b8619c306e18070bbb85c9c2dee16970b03857dc2bae15970ab3854dc2a2e14e70a5b84e1c26ce1357099b84c9c260e12970923848dc23ce11d708d38451c224e10e7084383e9c1ece0f47078b83c1c1d6e0e87072b8389c1c2e0de706e3836dc1b0e0cf70663831dc180e0bb705ab82d1c15ce0a9705338295c13ee09c704bb8241c104e07f703ab81cdc0e4e06f703238185c0c0e05e702d3815dc0aae0527028b8131c084e040701eb80f1c072e037701a380cdc05ce02d70143809dc04ae01f700f3806dc02ce013700838031c014e009700338011c002e0007)) else (if r<13 then (if r<11 then 0x5ffe6ff337f09bf7cdfb66fd537e79bf34df8e6fb137d49be94df466f8b37c09bdecdee66f6737ae9bd5cde966f3737959bc94de426f1937899bc3cde1a6f0937819bbf4dde26ee9376b9bb44dd8e6ebf37549ba54dd226e8b37429ba0cdcf26e7337389b954dca66e4f37249b91cdc7a6e37370e9b814dbfe6dfb36fc9b7d4dbda6de736ed9b75cdb7a6db336d59b69cdb4a6d9f36c99b624db0e6d7736ba9b5acdad26d5f36ab9b544da966d4136999b4a4da366d1136849b3fcd9fa6cf136769b39cd9a66ccd36619b2dcd9626caf36529b274d90e6c7f363d9b1e4d8e66c5b362a9b124d87e6c2d360c9b054d81a6c0135fe9afecd7de6be535ef9af74d7a66bcb35e39aeecd76a6bad35d49ae74d72e6b8f35c19adfcd6ee6b7135b69ad94d6b66b5335a69acacd6226b0d357f9abd4d5e66ae935719ab54d5966ab735589aa94d5366a8735409a9dcd4d26a59351a9a88cd43a6a1735079a7acd3ce69e534f09a724d38269b534d79a68cd332698b34c39a5bcd2d2696734b19a574d2b6695534a29a4f4d266692b34939a454d226690f34789a3bcd1c668dd346b9a34cd1a268cd34629a2fcd17668b934549a29cd13a6891343f9a1e4d0da6865342c9a154d086683b341b9a0a4d04a681d34099a02cd00267f333f699fa4cfc667bf33dc99e84cf32679333c799e34cf0e677533b899dbcced2676533a999d34ce966747339c99cb4ce46671b338b99be4cdee66f3337899b94cdbe66d9336799b24cd7a66b5335899aaccd1666853340999ecccde666d333399974ccb6665733199989ccc4a661b330999834cc0665fd32f7997a4cbb265cd32e39968ccb36658932be995dccae6656d32b59957ccaa6653b329b994d4ca226507327c993d4c9de64e7326a99344c99664c93261992e4c96e64b332509927cc91e648d3240991f4c8f66463322f99164c8a2644b3223990ecc83a6415320798ffcc7f263f131f598f9cc7c263db31ec98f4cc752639f31ce98e5cc6f2637531aa98d3cc686633d319998cc4c64e6319318a98bd4c5ae62cd316598b14c57e62bb315a98abcc54e62a3315098a5cc52262893138989acc4ce6261312f98954c4a6624d3123988f4c45e6225310c98834c40e61fb30f7987b4c3c661dd30ed98744c39261b130ca9863cc31a618930c1985ecc2ea617130b798574c2ae61393099984bcc2366111307f983dcc1e660ed30729836cc1b260c73061982f4c17660a930519827cc1266091304398214c102607f3039981a4c0ce604f302598114c07e60393018980acc01e60092ffd97fd4bfd25fdd2fe697f04bf725fb52fd997e8cbf425f8f2fc597e14befa5f5b2fa997cf4be6e5f352f8f97c64be165ef92f7797bb4bdc25ed12f6797b0cbd7e5eb92f5997ac4bd4a5e952f4997a04bcd65e632f2f9795cbc9a5e412f0e9786cbc2a5e0f2efe97764bb925dc32ee0976ecbb5e5dab2ece97664bb2e5d8d2ec2975fcbaf65d672eb09755cbaa25d432e9e974dcba5a5d152e8797434ba065d012e7e973c4b9d25cdd2e6397314b9825ca32e4e97254b9125c832e3c971b4b8ce5c652e2d97164b89e5c432e18970bcb8565c252e0f9705cb7e65bed2df096f2cb78a5bc32dde96ec4b75a5ba72dcf96e54b7265b892dc396ddcb6d65b5d2dac96d2cb68a5b412d9a96cbcb64e5b1d2d8296b84b5b65ad52d6396adcb5565aa92d5296a7cb5225a8d2d45969ecb4f25a6d2d2e96954b4a25a4f2d25968ccb45a5a2b2d0996834b3ea59f12cf796794b3c659d92ce9966ecb35259a12cce9666cb322598b2cc1965f4b2ee59732cb596594b2c2595b2cac96534b28e59412c9d964c4b25e59292c919647cb20e59052c7f9639cb1c658d72c6a9632cb14258992c499621cb0fa587b2c3496144b05e58292c1196084b03658052c0195fdcafe257e72bef95f6cafaa57cf2be095eacaf4657972bc995dfcaef2576d2bb195d84ae9e57452b9f95ce4ae6657312b9395c7cae0e57032b7a95b94ad9656c72b6295b04ad7256b32b5795ab4ad12567f2b309597cacaa564d2b24958dcac6a562f2b1195874ac1a56072afa957ccabc255dd2aeb9572cab9255bf2ade956acab3e559b2aca9561cab0255772ab89558caaba55592aa59551caa7655272a8a95414a9f254f72a7595394a9b254d32a64952f4a97654b52a529525ca91a548b2a3a951bca8d254612a2a95144a89e54452a1e95094a83654192a099503ca80e53f129ef94f5ca76a539d29cd94e24a6fe536b299494c94a63e5319298b94c14a60252fb297994ba4a5ce52d5295f94af4a56e52b1295394a84a51e528d2940949c4a4c652572929948fca4765239291994874a42e51ff28fc947dca3e651ed28f59473ca39a51bb28d794694a33a519328c89461ca2f6517528b494584a29e514928a1944dca24e51212881943d4a1d650dd28699431ca18250bf285a94284a12a507d283b941b4a0ca505f282494104a062502b2811940649ffe4ff927f793f9c9fc64fd727e793f149f7a4fab27d393e949f424f8d27c493e0c9efa4f7527b193d7c9e9a4f4b279d93ce49e5a4f27278d93c3c9e164eff277e93bdc9dd64ecd275d93adc9d624e9d274b93a449d0e4e79272d9390c9c724e2d27159387c9c1e4e072701937f49bde4ddf26ee937449b8a4db326d3936549b164d8526c1935c49ad64d6726ac935349a624d2926929344c9a1a4d0b26839340499de4ce3266b93344998a4cb726539327c99324c8926439320498fa4c7b262e9310498724c2f261393084983a4c1b260792fcc97c24bdb25e692f24978e4bb725da92ebc97464b9f25cc92e44970e4b8525c092de496de4b6925b192d54968a4b3d259992cc4963e4b15257a92bc495a24ac7255d92ae4956a4aaf255392a74952a4a892541929f494ee4a73252c9290c94824a372518928bc94524a192502927ec93ea49e924f19278493ba49cf24e1926fc937249ab24d29264c931e497d24bd925ac92d2495124a3924b49246491724879242c920648f324789239c91ca48df246c92354919e48c72460922ec9152489f244c9222c910a4881243f921d490da48672428921149086483f241592084903e481523fe91fbc8fd647d923eb91f148f8247b923d791e8c8f22478523bb91dc48ed6476723aa91d3c8e5e4725238c91c4c8df246f5237491b748dae46cb235991a848d32468d2341919dc8cde465f232e919648ca6464b2322919048c6a463323139188c8c424617230a9183c8c16460522ff917948bc245cf22e39170c8b6a45b122d4916748b1a458b22c3916048afe457522b9915b48aae4551229e914b48a364509227b9138c89b244cd226591314897e44bb22519126c891e44852241911fc88f2446b223291184888e4441221e910ac88524417220891034880a43f321f490f9c87a243c921df90ecc876243ad21d390e84873e439921c990e0c8702437b21b590d6486ae435121a690cd48666432f219490c6c862e4309217e90be485ee42e1216f90b6c85aa42cd216390b0c858242a9215290a4c8516427f213d909b484d24263212b9093c848a422d21159089c8432420f21069081c83fa41fb20f59079483be41d720e590704837241af20d69065c8322417d20bb905cc82e2416520ad9055482a6414920a3904ec826a41312095904a4823e411d20869042c820a40f920779038481b640d7206790324817240b3205290284812a408d20449020c81024077203a901ac80ca405f20269012c808e4041201c900cc804e4023200e900448016400920029 else 0x5ffeeff977f4bbf6ddfa2efcb77dfbbef5df56efa577d0bbe6ddf1eef8d77bebbd75dea2ef4777a0bbcfdde76ef337794bbc9dde2eef157784bbbadddceeee5776cbbb25dd8eeebd775dbba95dd3eee9d774bbba45dd1aee737736bb98ddcaeee4b7722bb90ddc6eee31770dbb855dc26ee0f7700bb78ddbaeedd376e5bb715db5eed9d76cbbb645db1eed8976bfbb5e5dae6ed6776b2bb555da9aed4376a0bb4adda4aed19768bbb42dda0eed05767cbb36dd9a2eccf7665bb315d95aec9f764cbb24dd91aec897641bb1edd8e2ec6b7631bb135d87eec337610bb02dd812ebff75fcbafcdd7daebe575f0baf6dd78eebc375e0baeedd74aeba375c8bae2dd70eeb7f75bdbadd5d6c2eb5d75aabad2dd692eb43759cbacb5d656eb277577bab7dd5aeead37568bab2dd57eeaad7551baa55d522ea85753eba9cdd4e2ea67752dba955d48eea41751dba88dd43eea137500ba7fdd3eae9e774ebba745d39ee9c374dfba6e5d342e99f74c9ba625d2eae96f74b5ba5a5d2bee94d74a2ba4edd25ee9297491ba42dd212e9057475ba365d1aae8cf7466ba2d5d162e8a57451ba275d10ee87f743cba1bdd0d2e861742dba15dd0a2e8497415ba095d03ee81b7400b9ff5cff6e7f173f2b9f65cfa6e7d173ddb9ecdcf42e79d73cbb9e3dcf06e77173b6b9d95cec2e75b73a6b9d0dce7ae73b7397b9c75ce1ae6ff7379b9ba5cdc2e6db736ab9b2dcd8ae6b37352b9a4dcceee65d732cb992dcc82e6397317b989dcc3ae6177304b9815cbe6e5eb72f2b977dcb9ae5c372e0b96f5cb6ee59972c6b95bdcadae56772adb952dca7ee52b7293b9465ca2ae5137286b9405c9eee4f17275b935dc9a2e4c77262b92edc972e4a97253b9255c922e48b7244b920dc8fee47d723cb91adc8c2e4557227b911dc87ae43b7212b904dc822e40b7202b8fd5c7d2e3e171eab8f25c78ae3c371dfb8eddc74ee39b71ccb8e4dc70ee38371abb8d35c68ee3397199b8cb5c646e321718db8c5dc606e2f17176b8b9dc5bee2db716ab8b25c57ae2b1714eb8a5dc516e281713db89d5c4dae267712eb88fdc47ae2317112b8885c41ae20770f7b87adc3d2e1e370efb8765c3a2e1c570dcb86cdc346e18b70c4b85ddc2e6e17170b5b853dc29ae149709db84c5c256e1257091b8475c222e0ff707db83e5c1eae0e1706eb8345c16ee0b37056b8265c11ee0837040b81edc0eee06f7032b814dc08ee03f701ab80b5c052e027700ab8015c006dff16ff5b7f9dbfcadfd36fe7b7f25bf7adfaf6fd2b7e7dbf3adf936fbfb7d8dbeaedf556fa7b7d2dbe62df276f92b7c65be2adf0f6f80b7bf5bdeededd6f6cb7b4dbd9adecb6f60b7afdbd76dead6f50b7a6dbd22de896f42b79fdbce2de6b6f30b796dbca6de4d6f23b790dbc5ede296f11b7865bc2ede0d6f02b77edbbe6dded6ef1b7755bb9eddbf6edbb76c5bb5addab6ec7b7625bb06dd816ebab75adbabadd596eabb74bdba52dd276e90b7475ba36dd096e81b73fdb9e6dced6e6cb7355b986dcb16e54b7275b90edc856e40b71fdb8cedc576e2ab712db88adc396e1bb703db7eadbeb6df4b6f95b796dbc76de0b6efdb772dbb56dd9b6e3db6fadb796db6b6d9db6b6db536da7b6d05b67adb316d91b6c7db60adaff6d7db6be5b5dedaed6d70b6b3db57edab96d58b6aadb542da956d44b6a1db4fada6f6d34b6995b4beda516d23b6915b45ada236d0ab6845b412d9f36cf3b6785b3aad9d36ce7b6705b36ed9ab6cc9b6645b30ad9676cabb652db292d93d6c9cb64b5b236d90d6c7bb63bdb1c6d8dd6c6cb62fdb176d8b36c56b628db13ad8976c47b61e5b09ed8496c1db60c5b05ed82b6c12b605db026d8076c00b5fcdafded7ed6bf0b5f6dafa2d7cb6bdeb5eddaf66d7b16bd6b5e9daf2ad7876bbdb5dadaed2d7596ba2b5ce5ae4ed7236b8eb5c15adfad6f96b6db5b4dad86d6b76b5ab5aa5ad22d68d6b45b5a05acf2d6736b28b593dac96d6376b15b587dac32d60f6b04b580dabeed5f56af8b5795aba6d5d16ae6b5715ab76d5b96aceb5655ab22d58b6ac1b55fdaaeed5736ab5b5585aab6d5556aa6b551daa7ad5376a98b548daa3ed5076a82b5405a9fed4f56a76b535da9aad4c96a5fb52e5a962d4ab6a53b5295a932d4936a43b51eda8ded4656a2eb515da8a6d4516a26b50fda86ad4236a10b506da82ad40b69feb4f9da7bed3c769e0b4ef5a76ad3ab69cbb4e15a6f2d35d69a8b4d25a686d33f699cb4ccda64ed31f6986b4c1da602d2fd6975b4b95a5bed2d96963b4acda552d28f6944b499da4c2d25f692cb4955a49ad23b691bb48bda426d2116903b47d5a3d2d1dd68edb4755a372d1b368d5b4685a32ad18f68c3b4605a2f6d17768acb452da282d13f689db44cda246d121688eb443da206d0f9687bb43b5a1d6d0e56870b433da17ad0bb6857b42a5a122d087683cb418da0c2d04f681bb40cda04ed01b680cb4055a012d00167f5b3fa59fbecfdd67ebb3f4d9f9acfc567dfb3ee59f4ecfa367cdb3e459f06cf7d67b9b3dc59ececf6567a9b3d259e86cf356794b3c959e3ecf116782b3ba59dc6cedb6768b3afd9d7aceb76758b3ab59d4ece9f674ab3a4d9d1ece8d6741b39d59cd6ce65672cb394d9c8ece3f671db38e59c2ece1566fcb37dd9be6cddf66e7b371d9b76cdaf66d2b36759b32cd9366c5b36159af6cd4f66a4b35159a6ecd2d6690b34359a12cd07667ab33ad99baccd36668b332d998eccbf6654b32859936cc956642b31f598becc5b6629b3125988ecc316615b30a59846cc176606b2ffd97decbe765ebb2f45978acbc365deb2ead9742cb8965c0b2df596d2cb6565afb2d5d9696cb47659db2cbd9652cb23658ab2c3d9616cb056570b2b4d959acac96560b2aad954acaa3654eb2a35950eca7f653db29d594d2ca5d652db295d94aaca496521b28e59442ca1f6501b27ed93eec9ef64efb274d93a2c9c564e0b26fd9366c9ad64d1b26259306c97964bbb259d92c2c95b64a6b24d5924ac9136486b242d9202c8ff647cb23a591a2c8cf645bb2295913ec89b644ab2225910ec881643eb21c590b2c84b641cb20d5905ec82d6413b2085903ac81b6402b200d8ffac7f163f3b1f858fb6c7b763dab1ebd8f46c78d63c5b1de58ee6c76f63b1b1d758e96c74963a2b1cfd8e7ac7376399b1cc58e5ac72b6384b1c058deac6e3636bb1b458d9ac6c76359b1abd8d4ec6976348b1a0d8cfac6796336b19ad8ccac6596327b19358c76c629630fb18658c16c60762fdb17d58bd2c5e162eeb172d8b4ec59b62ccb15f58adec56962afb15758aaec55162a6b14d58a66c51b628bb142d8a06c4f36276b136589a6c4cf6264b131d8982c4b56254b127d8932c4976249b12358902c46d6230b116d8892c4456221b10fd8856c41f620ab100d87fac3f761f7b0fa587c6c3d961ebb0f158782c3bb61d7b0ea58746c39161c4b0e1586dac36761afb0d55869ec34d619db0cd58656c323618eb0c4d860ec2f96179b0bbd85bac2db6161b0add8566c2ad6152b0a858532c28d6143b0a0d84fac2776138b09bd848ac23f611ab08cd8442c2176107b081583fec1f760f6b07ad83c2c1db60e9b07358392c1c760ddb06d58362c1a560cfb0675832ec18b60c0b05fd82f2c17360b7b058d82aac15160a7b04f58266c12d6092b046d8232c113607eb03ed81eec0f16074b037d81aec0cb6062b02fd8176c0b9605ab028d8142c09d6048b020d80fec0796038b01ad80cec065602ab01358092c0476020b00f5806ec02f6015b00a58046c01f6008b0035800ec0056000b) else (if r<15 then 0x2ffbb7fbdbfd6dfcb6fc5b7dfdbed6df676fa9b7d0dbe6edf2b6f8bb7bbdbdaedebf6f5bb7acdbd3ede876f3db794dbc96de3b6f19b780dbbeedde76ee1b76adbb3edd8b6ec3b75bdbac6dd5b6eabb753dba26dd076e7db737db996dcbb6e47b719db8b6dc536e21b70bdb846dc176e05b6f9db796dbbf6dd9b6dddb6dedb636d9fb6c2db5e6dadf6d63b6b0db56edaaf6d45b69fdb4c6da4b6d1fb68ddb456da276d0db684db41eda076d01b67adb3aed9af6ccdb663db29ed93b6c95b647db22ed8db6c67b627db10ed8836c23b603daffed7eb6be7b5eddaf2ed77f6bb7b5d9dae66d72b6b8fb5c6dae06d6fb6b77b5b8dad8ed6bb6b41b59adaca6d63b6b15b585dac0ed5f36aedb573dab96d5936ac7b55ddaabed53f6a9db548daa36d5176a81b53fda9ced4df6a69b531da956d48b6a3db51cda8ded4636a2db50fda81ed40369f5b4f5da7a6d3bb69d3b4e5da716d38369bbb4dcda676d3376991b4c2da60ed2b76955b4a6da50ed25f692bb48fda446d21768fbb479da39ed1a368bdb45bda2ced16368adb44fda256d1276877b437da1aed0c76847b41ada0ced05f6827b410da06ed01767fdb3fcd9fdecfdb67e1b3edd9f3ecf9b67c7b3e0d9eeecf6367a5b3d1d9e66cf176781b3bad9db6cecf6763b3aed9d5eceab6745b39bd9caece4b6721b38cd9c4ece1f6703b378d9ba6cdbf66d7b35fd9ae6cd5f66a9b351d9a46cd176685b341d99e6ccef6667b32cd9956cc7b663bb315d98a6cc3b660db300d97e6cbdb65ddb2e7d96e6cb6765abb2d2d9686cb07657db2bbd95d6cad3655fb2acd9536ca8b653bb297d946eca176509b282d93fec9ef64edb270d9356c9a764cfb260d92d6c96364afb251d925ec927648db242d91eec8e76469b230d915ec8ab6451b224d90e6c85b642bb212d900ec7fb63fbb1f8d8fbec7cb63ddb1ecd8f4ec79763c7b1ddd8ed6c75363a1b1cbd8e2ec707637fb1b2d8d86c6936347b1a1d8cf6c66b6331b18fd8c76c6276311b186d8c1ec60362ffb17ad8bbec5c762e1b16dd8b56c59f62cbb159d8a96c5376287b13dd89dec4eb6263b12ed892ec483623fb11ad88b6c42f6209b102d880ec3c361dfb0edd8726c38761c1b0dbd8696c3336191b0c3d85e6c2df616db0aad8516c2576127b090d8466c22b6113b087d83bec1d760e3b06bd8346c19b60b9b059d829ec13b6097b04ad8246c117607db03cd81b6c0bf6055b027d811ec07b603bb01bd80a6c04b601fb009d8046c0176005aff9d7fa6bfc75fe1afebd7f26bf875fadafd3d7e86bf335f8dafc1d7dbebed75f69afb2d7d76beaf5f53afa6d7d06be7f5f39af99d7cb6be475f1baf88d7c16bdef5ef3af72d7b6ebdab5ec1af58d7a76bd2f5e81af2ed795ebc875e3faf1ed78c6bc4f5e1baf0ad7826bc075df5aef4d777ebba35da7aecdd7656bb175d89aebfd75f6bae75d55aea7d7536ba935d25ae8ed745eba0f5cfbae7cd739eb9c35cd7ae6ad7346b9875cadae50d7266b91b5c77ae37d71a6b8bf5c59ae29d711eb88b5c3fae1ad70b6b80b5c03adf5d6f9eb7b35bd3ade7d6f36b7935bc7added6ebeb7535b97adc9d6e06b6ff5b79adbad6d8eb6af5b51ada7d6d2eb6875b2dad8cd6c56b6135b07ad7bd6bd6b5d35addad6bd6b4eb5975ac5ad50d6a6eb5235a7fad3ed697eb4a75a41ad1bd68beb4575a25ad0cd685eb41b5a07acfcd67ceb3df59edacf4d6776b3b759cface4d66feb34f5989acc1d6606b2f7595dacacd654eb2a35933ac97d649eb23b591bac88d640eb1ff58f7ac72d6386b1b758d9ac6ad62deb147589fac49d6216b0eb5873ac31d615eb09f584bac24d60e6b06f5831ac07d6036aff757f5abf8d5faeafd357d1abe5d5ee6af6757afabd1d5e86af175783abbed5dceaedb5767abb2d5d7eaeb7574faba0d5ceeae6b5731ab91d5c66ae2f5705ab7cd5bb6adc756e1ab6ed5afead7b56b1ab52d5a86ad375693ab43d5a06acfb566fab34d5996acc7565fab2bd5936ac8b563bab14d588eac3b5611ab07d57feabdb55ebaaefd574eab9355b5aad5d5676ab2f5593aabfd55eeaae75569aab0d5546aa975549aa9fd54aeaa3f550faa86d540ea9fb54e9aa72d538ea9b354cbaa63d5306a97754b3aa56d5276a92f5495aa44d520ea8ff545baa27d5126a87b5435aa18d50bea83f5417aa09d5006a7df53eda9ebd4f16a77b53ada9d3d4e96a73f5393a9c4d4df6a6f75377a9b8d4d8ea6a75339a99ad4cbea64f5321a98dd4be6a5d752e1a96fd4b4ea58f52b7a95ad4aaea54b528da93dd499ea4ab5251a927d48f6a46f5233a913d487ea427520da900d47d6a3e351e5a8f1d475ea3a351b5a8d0d466ea32b518ba8c1d45fea2d75161a8acd4536a2535125a88fd4476a20f50fba871d433ea19350bfa85cd42c6a15b50aba850d4266a0fb507ba835d41a6a0cb505fa82bd4136a067502fa811d4086a02f5015a808d400e9ffb4ff9a7f8d3fb69fcf4fd5a7e9d3f3e9f7b4fb7a7dad3ec69f534fa3a7ced3dfe9ec74f5da7a7d3d169e734f2ba78dd3c569e1b4f07a77ad3bae9dcb4ee3a763d3b169d674ea9a753d3a6e9d234e8ba742d39de9ce34e67a730d397e9cb34e35a715d38769c234dffa6fcd37ce9bdf4de9a6f3d37869baf4db9a6d5d36869b3f4d8fa6bbd35969aa34d47a690d34769a2f4d0ba684d341699f34cf7a66cd333e99934cc3a65ad32c6995f4ca9a648d322e98df4c6da631d318698b74c55a628d310e98734c33a612d3066982b4c13a5fbd2fae97bf4bc5a5e0d2efe97774bb5a5d6d2e9e973b4b9ba5cbd2e3e97134b83a5bfd2d9e96bf4b53a5a4d2d06967b4b37a595d2ca6962f4b11a586d2c2e960b4b01a577d2bb695d34ad5a568d2b2e95934abfa55ed2a9e95434a9fa549d2a3695034a6ba531d294e949b4a21a50ed280e93ff49eda4f2d2766938f49c3a4ded26c6933f4999a4c8d26169303497ba4bad25b692c3495da4a7d252e9287492da493d24869233490da483d240e91fb48fba477d23ae91d348d3a468d232e918f48b5a457d225e912b487da43bd21c690b74853a427d20de902f480da405d1ffe8ff747f9a3fad1fbe8fcf47e1a3ebd1f0e8f6747a5a3d0d1e6e8f034775a3b2d1d7e8eb3474da39dd1ce68e5f4729a393d1c8e8e37470fa378d1bae8db346d5a366d1b268d7746b7a358d1abe8d4b46a3a349d1a368cff4675a32ed19568ca3464ba321d18f68c5b462ba312d187e8c1f4601a2fed17ee8bdf45e9a2ecd174e8b8b45c1a2d9d16a68b474595a2bfd15e68aef4571a2b6d159e8ab74559a2a9d15368a87453da295d14768a2f450ba283d140689e744eda274d136e89ab44b9a25bd12ce896344a7a24dd1266891f4489a243d11ee88eb445da22bd114e8877442fa210d1076881f4409a202d100e87e743e1a1efd0f6e87ab43cda1e4d0f1e875f43aba1c8d0e1e870b4373a1aad0d3e86934345a19fd0cf6863f4315a189d0c3e86134303a178d0bae85bb42d7a166d0b1e857342afa153d0a5e85234289a13ed09ce84db426ba132d098684bf4259a127d090e84834231a112d087e84274207a0ffd07d683d341e1a0eed073e839741c3a0dfd06e6836f41b1a0d3d06968327418da0bdd05c682d74165a0aed055e828f413fa09ad04a68247411ba08bd0456821740fda07cd03ce81e340eda06fd036681ab40d3a064d031e818340b5a055d027e81334097a049d022e810b407fa03ad01b680cf4063a02dd015e80a34045a021d00fe80734031a015d009e80434015a009d0036800f4003a000d else 0xbfffdfe7efebf7effbf57df9fefc9f7dafbe97df23ef87f7c2fbde7dedfef69f7b0fbd77deafef51f7a4fbd0fde6fef33f792fbc87de37ef15f77dfbba7ddb3eecbf762fbad7dd53ee9df745fba27dd0bee7ff736fb9afdc9fee3bf715fb8a7dc3fee1df70bfb847dc1bedfff6f9fb7bfdbdbede3f6f0fb75fdbabeda7f6d2fb66fdb27ed89f6c0fb5efdaebed63f6affb55fdaa7ed4bf69ffb4efda73ed27f691fb487da3bed1bf688fb3f7d9f3ecebf673fb397d9abecd3f663fb2f7d96feca3f64bfb21fd90bec81f633fb18fd8bbec5bf624fb0cfd863ec2df60cfb04fd81fec09f600fafd7d7dfebebf5eefaf4fd79bebbff5ddfaed7d753eba1f5c8fae0fd6ffeb7df5bcfad7fd6b7eb43f5a0facc7d65feb1df589fac07d5d3ead7f567fab27d58beac3f556faaafd54fea8df544faa1fd507ea75f538fa97fd4bbea57f517fa8a7d443ea1bf507fa82fd3fbe9f1f4effa767d37be9b7f4cffa667d31be98bf4c2fa5ffd2f3e961f4aefa55fd293e945f49efa4e7d263e92bf490fa47fd237e915f489fa427d203e8f7f474fa367d1afe8c1f45dfa2e7d15be8a3f44efa23fd113e873f436fa187d0a7e84ff426fa10fd06be831f412fa08fd027e80df402f9fffcfebe7e7f3eef9f47cf87e7bdf3dcf9edfcf4be79bf3caf9e3fcf03e77bf3bbf9dc7cecbe763f3a9f9d47ce8fe733f396f9ca7ce4fe71df387f9c2fce07e6f9f370f9b67cd8fe6b5f357f9a97cd3fe69df34bf99bfccdbe663f330f9957cca3e643f316f987fcc33e615f309f983fcc03e5f5f2f8f97a7cbbbe5d3f2e2f96efcb73e5adf2cdf965fcb23e585f2c1f95afcacfe565f2aff956fcaabe549f2a0f94d7ca5fe52bf292f947fca33e517f283f93efc9e7e4e7f26ef9347c99fe4cbf259f92c7c933e489f23df91dfc8dfe463f228f9117c86be433f213f9087c837e417f20af902fc7ffe3f9f1f6f8f7fc79be3a9f1cff8e67c70fe381f1bdf8dd7c6dbe361f1aef8d5fc6abe34bf1a4f8d0fc65be32bf193f8c97c633e30ff181f8bf7c5f7e2eff174f8b97c5afe2d3f165f8affc573e2aff156f8aa7c537e295f147f8a0fc4fbe279f12cf894fc49fe249f123f88efc46fe201f0fff879fc3a3e1cff0e1f86ffc34fe1a1f0cff864fc313e183f0bbf85afc2cbe15ff0a8f8537c283e12ff08df8457c217e105f07ef83dfc1d7e0e7f070f8357c1a7e0c3f058f82bfc14be099f04bf81e7c0e7e06ff034f816fc0afe051f01ff80dfc067e025f006f801fc007e001effef7fc7bfdfdfe5eff1f7f4fbfa3dfcbefe2f7ecfbf5bdfa1efc4f7dc7bedbdf67efb2f7d87beb7df47ef95f7ca7be3fdf1def89f7c37bdffdef9ef79f7ba7bdc3dedbef67f7ae7bd67de9bef4af7a3fbcebde71ef35f79a7bcbfde5def2bf792fbc83de35ef17f785fbc23de09ef02f780fbbfbddf3eef5f7797bbb7ddc9eee0f7697bb47dd99eecbf7637bb0fdd7beeb6f759fbab7dd4feea5f7517ba7bdd31ee95f7487ba2bdd09ee80f73efb9dfdce5ee71f7377b9a3dccdee63f72e7b94fdc95ee48f7227b8ffdc73ee35f717fb8abdc3dee1bf70bfb853dc1fee09f7047b7f7dbf5edf1f6f27b773dbb7edd6f6eafb743db9bedccf6e4fb71bdb87edbaf6dc7b6a7db4deda5f6d1fb683db3fed99f6cb7b653db21ed8bf6c47b60bdae7ed6af6b07b57bdabbed55f6a8fb517da85ed40f695fb49fda43ed1ff68f7b44bda1fed09f6837b413da03ecfef67afb3a3d9c5ecd9f669fb347d99becc4f65ffb2e7d961eca9f653fb277d937ec9af64c7b257d925ec91f6477b233d911ec83f63ffb1f3d8efec64f62f7b167d8adec55f6267b11bd883ec3ef61dfb0dfd869ec2ff6167b0a7d851ec23f6117b07fd835ec0ef603fb00bd7f9ebfbf5fafafcfd7d9ebe9f5f3faf9bd7bdebd8f5eafaf53d79febcbf5e47af1bd779ebb4f5d8faeafd755eba7f5d2fae7bd725eb8af5c07adfbd6ddeb69f5b37ad97d6c5eb5ff5aefad6bd6adeb53f5a8fad43d697eb42f59e7accfd65feb23f590fac6fd62feb11f5867ac2fd607eafcf57cfabdfd5e9eaeaf5747ab93d5bfead5f569fab2bd58feac4f55d7aabbd557ea9df54cfaa5fd511ea85f540fa9efd4edea70f537fa9b7d4d9ea5df527fa93bd481ea3ff51d7a8e7d463ea2af512fa88bd425ea10f506fa81fd409ea03f500fa7f7d3f5e9f8f4f97a7afd3d1e9e6f4f2fa767d397e9caf4e3fa717d385e9bcf4dcfa6dbd365e9aff4d67a69fd349e9a0f4cdfa66bd323e98cf4c5fa61bd305e977f4bb7a5c3d2dde968f4b17a587d2b9e959f4ac7a557d2a5e949f4a27a50fd27de931f495fa48bd229e90df4857a413d1ffe8fef47cfa3cfd1dfe8ecf4757a39fd1c3e8ddf46afa327d191e8c6f45ffa2ebd14be8a4f44ffa27bd139e89bf4467a207d0f1e877f4397a1c7d0dde86cf431fa18bd0c1e85ff42b7a153d09de84af4227a0ffd071e836f419fa0b7d059e826f4127a08fd043e81df40d7a05fd02be812f407fa023d007e800f3fe79febcfdbe7e8f3f179f6fcfb3e7d8f3e9f9efbcf75e7b5f3da79ea7cf4be7a0f3cff9e73cf35e793f3c5f9dfbcef9e775f3b6f9da7cecde763f3b079d57cea3e743f39ef9ce7ce6fe72ef39479c9fce45e71ef38af9c3fce19e704f380f9c03cdf7e6faf37c79bcbcde3e6ebf374f9b73cdafe6d4f369f9b43cd95e6c8f362f9affcd7de6bbf35cf9ad7cd61e69df34a79a4bcd1fe68ef344f9a0fccfbe676f339f99c7ccbfe658f32af994fcca5e649f322798fbcc6fe635f31a798cbcc5fe629f312f987fcc2de610f306f982fcc0be602f2fe797abcbd3e5d4f2e5f971bcb85e5c0f2d8f96c3cb5de5a7f2d179687cb3fe599f2c7f9637cb0de580f2bf795ebcaebe571f2b7f95a3cacbe563f2b179583caade554f2a6f9523ca8be53ff29f794e7ca71e52ff290f9477ca31e50ef284f940fc9ffe4fcf27d793cfc9d5e4e5f27279373c9a5e4d0f263f9303c97be4bbf258f92bbc951e4a0f24ef9247c91de47bf23b791cbc8e1e46df2367919fc8bde45af22c7915fc897e448f2237910fc879e43af21a790c7c861e422f210f907bc837e413f206f900fc7f7e3f5f1f7f8fbbc7d7e3e2f1f078f73c7b5e3d6f1e9f8f47c79be3cbf1e278f07c77fe3b9f1daf8e87c73de39bf1cd78e4bc71fe38cf1c478e1bc70be37df1bbf8dd3c6e7e36af1b478d93c6bde35bf1ac78d5bc69fe34af1a078cdfc66be332f19678ca7c64de31ff18cf8c5fc61de30df185f8bf3c5ede2e7f17378b8fc5c3e2ddf168f8b3fc59de2ccf164f8b0bc581e2b6f15a78acfc54be2a4f15178a6fc531e296f149f8a37c513e283f140f89fbc4f5e277f13af89bbc4d3e268f1337898fc4c1e25cf12cf8953c49be24af123f8917c47de23bf11c788cbc453e227f11278883c435e215f10a7883fc41de205f0fff87ebc3e1e1eef0f478793c3c5e1d9f0e9f8713c37de1bbf0dbf86d3c365e1aff0d67868fc345e19cf0c6f8623c30fe17ff0bdf85e7c2e1e16cf0b5785a7c2cde164f0b078563c2afe155f0a8f8527c28de142f09ff84f7c275e139f09a784b7c257e12af09478497c243e11ef08b78457c215e103f080f8403c1fde0f7f07a783bbc1d1e0e2f06ff8353c1a7e0d1f06878317c185e0bcf05b782cfc159e0a9f053f829bc143e09ef04c78257c129e092f0477822fc113e085f041f8203c0f9e079f03a781c7c0dbe067f03178187c0b9e05bf02cf8163c0a5e04ff0267811fc089e043f020780f7c071e035f017780b3c04be01df00e7806bc02fe016f0087803bc01be00bf003f8013c005e001f)))
def ix (r x : ℕ) := ranks r >>> (11*((x+15-r)/16)) % 2048


def idx (r j : ℕ) := (ranks r >>> (11*j)) % 2048

def linked (r j : ℕ) : Bool :=
  let i := idx r j
  let i' := idx r (j+1)
  let p := 16*j+r
  decide (i ≤ i') && (!PrimeFilter.possiblePrime p ||
    (decide (i < i') && ((seqs r >>> (17*i))%131072 == p)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b1_0 : RowSpan (linked 1) 0 512 :=
  rowBlock_sound _ 512 0 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b1_1 : RowSpan (linked 1) 512 1024 :=
  rowBlock_sound _ 512 512 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b1_2 : RowSpan (linked 1) 1024 1536 :=
  rowBlock_sound _ 512 1024 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b1_3 : RowSpan (linked 1) 1536 2048 :=
  rowBlock_sound _ 512 1536 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b1_4 : RowSpan (linked 1) 2048 2560 :=
  rowBlock_sound _ 512 2048 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b1_5 : RowSpan (linked 1) 2560 3072 :=
  rowBlock_sound _ 512 2560 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b1_6 : RowSpan (linked 1) 3072 3584 :=
  rowBlock_sound _ 512 3072 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b1_7 : RowSpan (linked 1) 3584 4096 :=
  rowBlock_sound _ 512 3584 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b1_8 : RowSpan (linked 1) 4096 4608 :=
  rowBlock_sound _ 512 4096 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b1_9 : RowSpan (linked 1) 4608 5120 :=
  rowBlock_sound _ 512 4608 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b1_10 : RowSpan (linked 1) 5120 5632 :=
  rowBlock_sound _ 512 5120 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b1_11 : RowSpan (linked 1) 5632 6144 :=
  rowBlock_sound _ 512 5632 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b3_0 : RowSpan (linked 3) 0 512 :=
  rowBlock_sound _ 512 0 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b3_1 : RowSpan (linked 3) 512 1024 :=
  rowBlock_sound _ 512 512 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b3_2 : RowSpan (linked 3) 1024 1536 :=
  rowBlock_sound _ 512 1024 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b3_3 : RowSpan (linked 3) 1536 2048 :=
  rowBlock_sound _ 512 1536 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b3_4 : RowSpan (linked 3) 2048 2560 :=
  rowBlock_sound _ 512 2048 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b3_5 : RowSpan (linked 3) 2560 3072 :=
  rowBlock_sound _ 512 2560 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b3_6 : RowSpan (linked 3) 3072 3584 :=
  rowBlock_sound _ 512 3072 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b3_7 : RowSpan (linked 3) 3584 4096 :=
  rowBlock_sound _ 512 3584 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b3_8 : RowSpan (linked 3) 4096 4608 :=
  rowBlock_sound _ 512 4096 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b3_9 : RowSpan (linked 3) 4608 5120 :=
  rowBlock_sound _ 512 4608 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b3_10 : RowSpan (linked 3) 5120 5632 :=
  rowBlock_sound _ 512 5120 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b3_11 : RowSpan (linked 3) 5632 6144 :=
  rowBlock_sound _ 512 5632 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b5_0 : RowSpan (linked 5) 0 512 :=
  rowBlock_sound _ 512 0 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b5_1 : RowSpan (linked 5) 512 1024 :=
  rowBlock_sound _ 512 512 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b5_2 : RowSpan (linked 5) 1024 1536 :=
  rowBlock_sound _ 512 1024 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b5_3 : RowSpan (linked 5) 1536 2048 :=
  rowBlock_sound _ 512 1536 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b5_4 : RowSpan (linked 5) 2048 2560 :=
  rowBlock_sound _ 512 2048 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b5_5 : RowSpan (linked 5) 2560 3072 :=
  rowBlock_sound _ 512 2560 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b5_6 : RowSpan (linked 5) 3072 3584 :=
  rowBlock_sound _ 512 3072 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b5_7 : RowSpan (linked 5) 3584 4096 :=
  rowBlock_sound _ 512 3584 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b5_8 : RowSpan (linked 5) 4096 4608 :=
  rowBlock_sound _ 512 4096 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b5_9 : RowSpan (linked 5) 4608 5120 :=
  rowBlock_sound _ 512 4608 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b5_10 : RowSpan (linked 5) 5120 5632 :=
  rowBlock_sound _ 512 5120 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b5_11 : RowSpan (linked 5) 5632 6144 :=
  rowBlock_sound _ 512 5632 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b7_0 : RowSpan (linked 7) 0 512 :=
  rowBlock_sound _ 512 0 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b7_1 : RowSpan (linked 7) 512 1024 :=
  rowBlock_sound _ 512 512 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b7_2 : RowSpan (linked 7) 1024 1536 :=
  rowBlock_sound _ 512 1024 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b7_3 : RowSpan (linked 7) 1536 2048 :=
  rowBlock_sound _ 512 1536 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b7_4 : RowSpan (linked 7) 2048 2560 :=
  rowBlock_sound _ 512 2048 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b7_5 : RowSpan (linked 7) 2560 3072 :=
  rowBlock_sound _ 512 2560 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b7_6 : RowSpan (linked 7) 3072 3584 :=
  rowBlock_sound _ 512 3072 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b7_7 : RowSpan (linked 7) 3584 4096 :=
  rowBlock_sound _ 512 3584 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b7_8 : RowSpan (linked 7) 4096 4608 :=
  rowBlock_sound _ 512 4096 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b7_9 : RowSpan (linked 7) 4608 5120 :=
  rowBlock_sound _ 512 4608 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b7_10 : RowSpan (linked 7) 5120 5632 :=
  rowBlock_sound _ 512 5120 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b7_11 : RowSpan (linked 7) 5632 6144 :=
  rowBlock_sound _ 512 5632 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b9_0 : RowSpan (linked 9) 0 512 :=
  rowBlock_sound _ 512 0 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b9_1 : RowSpan (linked 9) 512 1024 :=
  rowBlock_sound _ 512 512 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b9_2 : RowSpan (linked 9) 1024 1536 :=
  rowBlock_sound _ 512 1024 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b9_3 : RowSpan (linked 9) 1536 2048 :=
  rowBlock_sound _ 512 1536 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b9_4 : RowSpan (linked 9) 2048 2560 :=
  rowBlock_sound _ 512 2048 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b9_5 : RowSpan (linked 9) 2560 3072 :=
  rowBlock_sound _ 512 2560 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b9_6 : RowSpan (linked 9) 3072 3584 :=
  rowBlock_sound _ 512 3072 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b9_7 : RowSpan (linked 9) 3584 4096 :=
  rowBlock_sound _ 512 3584 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b9_8 : RowSpan (linked 9) 4096 4608 :=
  rowBlock_sound _ 512 4096 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b9_9 : RowSpan (linked 9) 4608 5120 :=
  rowBlock_sound _ 512 4608 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b9_10 : RowSpan (linked 9) 5120 5632 :=
  rowBlock_sound _ 512 5120 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b9_11 : RowSpan (linked 9) 5632 6144 :=
  rowBlock_sound _ 512 5632 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b11_0 : RowSpan (linked 11) 0 512 :=
  rowBlock_sound _ 512 0 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b11_1 : RowSpan (linked 11) 512 1024 :=
  rowBlock_sound _ 512 512 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b11_2 : RowSpan (linked 11) 1024 1536 :=
  rowBlock_sound _ 512 1024 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b11_3 : RowSpan (linked 11) 1536 2048 :=
  rowBlock_sound _ 512 1536 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b11_4 : RowSpan (linked 11) 2048 2560 :=
  rowBlock_sound _ 512 2048 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b11_5 : RowSpan (linked 11) 2560 3072 :=
  rowBlock_sound _ 512 2560 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b11_6 : RowSpan (linked 11) 3072 3584 :=
  rowBlock_sound _ 512 3072 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b11_7 : RowSpan (linked 11) 3584 4096 :=
  rowBlock_sound _ 512 3584 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b11_8 : RowSpan (linked 11) 4096 4608 :=
  rowBlock_sound _ 512 4096 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b11_9 : RowSpan (linked 11) 4608 5120 :=
  rowBlock_sound _ 512 4608 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b11_10 : RowSpan (linked 11) 5120 5632 :=
  rowBlock_sound _ 512 5120 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b11_11 : RowSpan (linked 11) 5632 6144 :=
  rowBlock_sound _ 512 5632 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b13_0 : RowSpan (linked 13) 0 512 :=
  rowBlock_sound _ 512 0 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b13_1 : RowSpan (linked 13) 512 1024 :=
  rowBlock_sound _ 512 512 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b13_2 : RowSpan (linked 13) 1024 1536 :=
  rowBlock_sound _ 512 1024 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b13_3 : RowSpan (linked 13) 1536 2048 :=
  rowBlock_sound _ 512 1536 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b13_4 : RowSpan (linked 13) 2048 2560 :=
  rowBlock_sound _ 512 2048 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b13_5 : RowSpan (linked 13) 2560 3072 :=
  rowBlock_sound _ 512 2560 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b13_6 : RowSpan (linked 13) 3072 3584 :=
  rowBlock_sound _ 512 3072 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b13_7 : RowSpan (linked 13) 3584 4096 :=
  rowBlock_sound _ 512 3584 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b13_8 : RowSpan (linked 13) 4096 4608 :=
  rowBlock_sound _ 512 4096 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b13_9 : RowSpan (linked 13) 4608 5120 :=
  rowBlock_sound _ 512 4608 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b13_10 : RowSpan (linked 13) 5120 5632 :=
  rowBlock_sound _ 512 5120 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b13_11 : RowSpan (linked 13) 5632 6144 :=
  rowBlock_sound _ 512 5632 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b15_0 : RowSpan (linked 15) 0 512 :=
  rowBlock_sound _ 512 0 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b15_1 : RowSpan (linked 15) 512 1024 :=
  rowBlock_sound _ 512 512 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b15_2 : RowSpan (linked 15) 1024 1536 :=
  rowBlock_sound _ 512 1024 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b15_3 : RowSpan (linked 15) 1536 2048 :=
  rowBlock_sound _ 512 1536 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b15_4 : RowSpan (linked 15) 2048 2560 :=
  rowBlock_sound _ 512 2048 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b15_5 : RowSpan (linked 15) 2560 3072 :=
  rowBlock_sound _ 512 2560 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b15_6 : RowSpan (linked 15) 3072 3584 :=
  rowBlock_sound _ 512 3072 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b15_7 : RowSpan (linked 15) 3584 4096 :=
  rowBlock_sound _ 512 3584 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b15_8 : RowSpan (linked 15) 4096 4608 :=
  rowBlock_sound _ 512 4096 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b15_9 : RowSpan (linked 15) 4608 5120 :=
  rowBlock_sound _ 512 4608 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b15_10 : RowSpan (linked 15) 5120 5632 :=
  rowBlock_sound _ 512 5120 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem b15_11 : RowSpan (linked 15) 5632 6144 :=
  rowBlock_sound _ 512 5632 (by decide +kernel)
private theorem verified (r : ℕ) (hr : r<16) (ho : r%2=1) :
    RowSpan (linked r) 0 6144 := by
  interval_cases r
  · norm_num at ho
  · exact (RowSpan.join (RowSpan.join (RowSpan.join b1_0 (RowSpan.join b1_1 b1_2)) (RowSpan.join b1_3 (RowSpan.join b1_4 b1_5))) (RowSpan.join (RowSpan.join b1_6 (RowSpan.join b1_7 b1_8)) (RowSpan.join b1_9 (RowSpan.join b1_10 b1_11))))
  · norm_num at ho
  · exact (RowSpan.join (RowSpan.join (RowSpan.join b3_0 (RowSpan.join b3_1 b3_2)) (RowSpan.join b3_3 (RowSpan.join b3_4 b3_5))) (RowSpan.join (RowSpan.join b3_6 (RowSpan.join b3_7 b3_8)) (RowSpan.join b3_9 (RowSpan.join b3_10 b3_11))))
  · norm_num at ho
  · exact (RowSpan.join (RowSpan.join (RowSpan.join b5_0 (RowSpan.join b5_1 b5_2)) (RowSpan.join b5_3 (RowSpan.join b5_4 b5_5))) (RowSpan.join (RowSpan.join b5_6 (RowSpan.join b5_7 b5_8)) (RowSpan.join b5_9 (RowSpan.join b5_10 b5_11))))
  · norm_num at ho
  · exact (RowSpan.join (RowSpan.join (RowSpan.join b7_0 (RowSpan.join b7_1 b7_2)) (RowSpan.join b7_3 (RowSpan.join b7_4 b7_5))) (RowSpan.join (RowSpan.join b7_6 (RowSpan.join b7_7 b7_8)) (RowSpan.join b7_9 (RowSpan.join b7_10 b7_11))))
  · norm_num at ho
  · exact (RowSpan.join (RowSpan.join (RowSpan.join b9_0 (RowSpan.join b9_1 b9_2)) (RowSpan.join b9_3 (RowSpan.join b9_4 b9_5))) (RowSpan.join (RowSpan.join b9_6 (RowSpan.join b9_7 b9_8)) (RowSpan.join b9_9 (RowSpan.join b9_10 b9_11))))
  · norm_num at ho
  · exact (RowSpan.join (RowSpan.join (RowSpan.join b11_0 (RowSpan.join b11_1 b11_2)) (RowSpan.join b11_3 (RowSpan.join b11_4 b11_5))) (RowSpan.join (RowSpan.join b11_6 (RowSpan.join b11_7 b11_8)) (RowSpan.join b11_9 (RowSpan.join b11_10 b11_11))))
  · norm_num at ho
  · exact (RowSpan.join (RowSpan.join (RowSpan.join b13_0 (RowSpan.join b13_1 b13_2)) (RowSpan.join b13_3 (RowSpan.join b13_4 b13_5))) (RowSpan.join (RowSpan.join b13_6 (RowSpan.join b13_7 b13_8)) (RowSpan.join b13_9 (RowSpan.join b13_10 b13_11))))
  · norm_num at ho
  · exact (RowSpan.join (RowSpan.join (RowSpan.join b15_0 (RowSpan.join b15_1 b15_2)) (RowSpan.join b15_3 (RowSpan.join b15_4 b15_5))) (RowSpan.join (RowSpan.join b15_6 (RowSpan.join b15_7 b15_8)) (RowSpan.join b15_9 (RowSpan.join b15_10 b15_11))))


private theorem mono (r k j : ℕ) (hr : r<16) (odd : r%2=1) (hk : k≤j) (hj : j≤6144) :
    idx r k ≤ idx r j := by
  induction j with
  | zero => simp [show k=0 by omega]
  | succ j ih =>
    by_cases h : k=j+1
    · simp [h]
    · have ok := verified r hr odd j (by omega) (by omega)
      simp only [linked,Bool.and_eq_true,decide_eq_true_eq] at ok
      exact (ih (by omega) (by omega)).trans ok.1

def runRank (b : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | j+1, w => reject (b*(w%131072)) && runRank b j (w>>>17)

private theorem runRank_mem (b n j w : ℕ) (h : runRank b n w=true) (lt : j<n) :
    reject (b*((w >>> (17*j))%131072))=true := by
  induction n generalizing j w with
  | zero => omega
  | succ n ih =>
    simp only [runRank,Bool.and_eq_true] at h
    cases j with
    | zero => simpa using h.1
    | succ j =>
      rw [show 17*(j+1)=17+17*j by omega,Nat.shiftRight_add]
      exact ih j _ h.2 (by omega)

def scanRank (r b lo hi : ℕ) : Bool :=
  let i := ix r lo
  runRank b (ix r (hi+1) - i) (seqs r >>> (17*i))

theorem scanRank_mem (r b lo hi p : ℕ) (hp : p.Prime)
    (hl : lo≤p) (hu : p≤hi) (hs : hi<98304) (hr : p%16=r) (ho : r%2=1)
    (h : scanRank r b lo hi=true) : reject (b*p)=true := by
  let i := idx r (p/16)
  have hlet : 16*(p/16)+r=p := by omega
  have ok := verified r (by omega) ho (p/16) (by omega) (by omega)
  simp only [linked,hlet,PrimeFilter.possiblePrime_prime p hp,Bool.not_true,Bool.false_or,
    Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  have a : ix r lo ≤ i := mono r _ _ (by omega) ho (by omega) (by omega)
  have z : i < ix r (hi+1) := ok.2.1.trans_le (mono r _ _ (by omega) ho (by omega) (by omega))
  have q := runRank_mem b (ix r (hi+1)-ix r lo) (i-ix r lo) (seqs r >>> (17*ix r lo)) h (by omega)
  rw [←Nat.shiftRight_add,show 17*ix r lo+17*(i-ix r lo)=17*i by omega,ok.2.2] at q
  exact q

end A340230.LastFour

namespace A340230.LastFour

open FourTree (bound admitted)
open FourHigh (reject)

def laneSmall (b : ℕ) := (0x50701030d0f090b0 >>> (4*(b%16)))%16
def laneLarge (b : ℕ) := (0x7d007f0019005b00d50097003100b300ad002f00c9008b0005004700e100e300dd00df007900bb003500f700910013000d008f002900eb006500a700410043003d003f00d9001b0095005700f10073006d00ef0089004b00c5000700a100a3009d009f0039007b00f500b7005100d300cd004f00e900ab002500670001000300fd00ff009900db0055001700b10033002d00af0049000b008500c700610063005d005f00f9003b00b5007700110093008d000f00a9006b00e5002700c100c300bd00bf0059009b001500d7007100f300ed006f000900cb0045008700210023001d001f00b900fb0075003700d10053004d00cf0069002b00a500e70081008300 >>> (8*(b%256)))%256

private theorem small_eq (b : ℕ) (odd : b%2=1) :
    b*laneSmall b%16=11 := by
  have chk : ∀ i : Fin 16, i.val%2=1 → i.val*laneSmall i.val%16=11 := by decide +kernel
  have h := chk ⟨b%16,by omega⟩ (by simpa using (show b%16%2=1 by omega))
  change b%16 * laneSmall (b%16) % 16=11 at h
  simpa only [laneSmall,Nat.mod_mod,Nat.mod_mul_mod] using h

private theorem large_eq (b : ℕ) (odd : b%2=1) :
    b*laneLarge b%256=131 := by
  have chk : ∀ i : Fin 256, i.val%2=1 → i.val*laneLarge i.val%256=131 := by decide +kernel
  have h := chk ⟨b%256,by omega⟩ (by simpa using (show b%256%2=1 by omega))
  change b%256 * laneLarge (b%256) % 256=131 at h
  simpa only [laneLarge,Nat.mod_mod,Nat.mod_mul_mod] using h

theorem lanes (b p : ℕ) (h : admitted (b*p)=true) (hd : b%9=0) :
    p%16=laneSmall b ∧ p%16%2=1 ∨ p%256=laneLarge b := by
  simp only [admitted,Bool.and_eq_true,beq_iff_eq] at h
  have odd : b%2=1 := by
    by_contra no
    have bos : b%2=0 := by omega
    have : b*p%2=0 := by rw [Nat.mul_mod,bos]; simp
    omega
  have po : p%2=1 := by
    by_contra no
    have bos : p%2=0 := by omega
    have : b*p%2=0 := by rw [Nat.mul_mod,bos]; simp
    omega
  have cop : Nat.Coprime 2 b := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have qt : b*p%9=0 := by rw [Nat.mul_mod,hd]; simp
  have w := h.2
  simp only [FourTriple.wheel,show b*p%3=0 by omega,ne_eq,not_true_eq_false,if_false,if_pos qt,
    Bool.or_eq_true,beq_iff_eq] at w
  rcases w with hw | hw
  · left
    have t : b*p ≡ b*laneSmall b [MOD 16] := hw.trans (small_eq b odd).symm
    have hh := t.cancel_left_of_coprime (show Nat.Coprime 16 b from cop.pow_left 4)
    change p%16=laneSmall b%16 at hh
    exact ⟨by simpa [laneSmall] using hh, by omega⟩
  · right
    have t : b*p ≡ b*laneLarge b [MOD 256] := hw.trans (large_eq b odd).symm
    have hh := t.cancel_left_of_coprime (show Nat.Coprime 256 b from cop.pow_left 8)
    change p%256=laneLarge b%256 at hh
    simpa [laneLarge] using hh

def first (lo r : ℕ) := lo+((r+256-lo%256)%256)

def scan256 (b cap : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, p => if p>cap then true else
    (!PrimeFilter.possiblePrime p || reject (b*p)) && scan256 b cap k (p+256)

theorem scan256_mem (b cap k p x : ℕ) (h : scan256 b cap k x=true)
    (hu : p≤cap) (hl : x≤p) (hi : p<x+256*k) (hr : x%256=p%256)
    (hp : p.Prime) : reject (b*p)=true := by
  induction k generalizing x with
  | zero => omega
  | succ k ih =>
    simp only [scan256,if_neg (by omega : ¬x>cap),Bool.and_eq_true] at h
    by_cases eq : x=p
    · simpa [eq,PrimeFilter.possiblePrime_prime p hp] using h.1
    · exact ih _ h.2 (by omega) (by omega) (by omega)

def last (b cap e lo : ℕ) : Bool :=
  if e=1 ∧ b%9=0 ∧ cap<98304 then
    scanRank (laneSmall b) b lo cap &&
    scan256 b cap (bound+1) (first lo (laneLarge b))
  else
    PrimeScan.walk (fun p => !admitted (b*p^e) || reject (b*p^e)) cap e (bound+1) lo

theorem last_mem (b cap e lo p : ℕ) (hp : p.Prime) (hl : lo≤p)
    (hc : p^e≤cap) (pb : p≤bound)
    (valid : admitted (b*p^e)=true) (h : last b cap e lo=true) : reject (b*p^e)=true := by
  unfold last at h
  split at h
  · rename_i hot
    rcases hot with ⟨rfl,hd,hs⟩
    simp only [pow_one] at hc valid ⊢
    rw [Bool.and_eq_true] at h
    rcases lanes b p valid hd with ⟨hr,ho⟩ | hr
    · exact scanRank_mem _ _ _ _ p hp hl hc hs hr (hr ▸ ho) h.1
    · have hz : first lo (laneLarge b) ≤ p ∧ first lo (laneLarge b)%256=p%256 := by
        unfold first
        omega
      exact scan256_mem b cap (bound+1) p _ h.2 hc hz.1 (by omega) hz.2 hp
  · have r := PrimeScan.walk_mem _ cap e (bound+1) lo p hp hl hc (by omega) h
    simpa [valid] using r

end A340230.LastFour


namespace A340230.FourFast

open ExactEnumeration
open FourTree (bound admitted)
open FourHigh (reject)

open LastFour (last last_mem)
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
    simp only [tree,Bool.or_eq_true] at h
    rcases h with hk' | h
    · exact hk _ _ _ _ hk'
    simp only [tree,descend_eq,empty,Bool.false_or]
    simp only [descend_eq] at h
    by_cases ht : t=1
    · simpa only [if_pos ht] using (show reject b=true by simpa only [if_pos ht] using h)
    · simp only [if_neg ht,List.all_eq_true] at h ⊢
      intro e he
      have hh := h e he
      by_cases hu : t/e=1
      · simpa only [branch,if_pos hu] using hh
      · simp only [branch,if_neg hu] at hh ⊢
        exact walk_mono _ _ (fun p => ih _ _ _) _ _ _ _ hh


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

def compactPacked (x : ℕ) : Bool :=
  FourFast.tree FourFast.empty (x%16) (x/16%2048) (x/32768%32768) (x/1073741824)

def compactCert (atRow : ℕ → ℕ) (lo len : ℕ)
    (ok : rowBlock (fun i => compactPacked (atRow i)) len lo=true) :
    RowCertificate (fun i => packedCheck (atRow i)) lo (lo+len) := by
  refine ⟨fun i h₁ h₂ => ?_⟩
  exact rowBlock_sound _ _ _ ok i h₁ h₂

end A340230.FourFront
end

section

namespace A340230.FourCertificate
open PrimePower
def atRow (i : ℕ) : ℕ := (if i<32 then (if i<16 then (if i<8 then (if i<4 then (if i<2 then (if i<1 then 0x880740220085 else 0xba05402a0085) else (if i<3 then 0xd002c00c0086 else 0xd404c0160085)) else (if i<6 then (if i<5 then 0xe600401f0085 else 0xea0240240086) else (if i<7 then 0x21a05c01b0044 else 0x43605c0130044))) else (if i<12 then (if i<10 then (if i<9 then 0x47e01401f0044 else 0x6440c400c0086) else (if i<11 then 0x64a01c01f0044 else 0x6940bc0090086)) else (if i<14 then (if i<13 then 0x6ae0b40370044 else 0x70e0540340044) else (if i<15 then 0x73e0240150045 else 0x90801c0240044)))) else (if i<24 then (if i<20 then (if i<18 then (if i<17 then 0xb160840340044 else 0xc3201c0640044) else (if i<19 then 0xd1a09c0340044 else 0xe5806c0570044)) else (if i<22 then (if i<21 then 0xe8803c0460044 else 0xeaa0740220045) else (if i<23 then 0x108c0540400044 else 0x11220cc0340044))) else (if i<28 then (if i<26 then (if i<25 then 0x130e0240360044 else 0x15200ac0400044) else (if i<27 then 0x163c04404f0045 else 0x190409404f0044)) else (if i<30 then (if i<29 then 0x191e08c04c0044 else 0x1f7208c01f0023) else (if i<31 then 0x24ae03c0130024 else 0x3f380c40240023))))) else (if i<48 then (if i<40 then (if i<36 then (if i<34 then (if i<33 then 0x5b640040250023 else 0x5f460b40360023) else (if i<35 then 0x67380240450023 else 0x7fb40440370024)) else (if i<38 then (if i<37 then 0x89cc0040460024 else 0x9f6209405a0023) else (if i<39 then 0xdf360bc0d90023 else 0xdf7e07407e0023))) else (if i<44 then (if i<42 then (if i<41 then 0xdfc602c0600024 else 0xdfde01408d0023) else (if i<43 then 0x11f220cc1170023 else 0x13f180d41360023)) else (if i<46 then (if i<45 then 0x13f780740c90023 else 0x13fa80440b40023) else (if i<47 then 0x150620c40fa0023 else 0x17fc40240d80023)))) else (if i<56 then (if i<52 then (if i<50 then (if i<49 then 0x181a20bc0c30024 else 0x19f120d41050023) else (if i<51 then 0x19fd20140ea0023 else 0x1bfe00040fc0023)) else (if i<54 then (if i<53 then 0x1df2e0b40cd0024 else 0x1e6c00840f60024) else (if i<55 then 0x1ebfc0341470023 else 0x232ba0d41350023))) else (if i<60 then (if i<58 then (if i<57 then 0x23f4009c0f60024 else 0x23fd000c22f0023) else (if i<59 then 0x24bde04c1290024 else 0x2ae5e03c1c80023)) else (if i<62 then (if i<61 then 0x2bf7805c1ba0023 else 0x2fa5808c1810024) else (if i<63 then 0x331820941470023 else (if i<64 then 0x51d8e00400c0024 else 0x11d4f60140130025)))))))
def index (b : ℕ) : ℕ := (if b<23957505 then (if b<2906145 then (if b<1177605 then (if b<235521 then (if b<213003 then (if b<190485 then 0 else 1) else (if b<217107 then 2 else 3)) else (if b<550935 then (if b<239625 then 4 else 5) else (if b<1103895 then 6 else 7))) else (if b<1751085 then (if b<1648647 then (if b<1642545 then 8 else 9) else (if b<1724463 then 10 else 11)) else (if b<1898505 then (if b<1849365 then 12 else 13) else (if b<2367495 then 14 else 15)))) else (if b<4995081 then (if b<3809295 then (if b<3434535 then (if b<3196935 then 16 else 17) else (if b<3760155 then 18 else 19)) else (if b<4337685 then (if b<3844125 then 20 else 21) else (if b<4491315 then 22 else 23))) else (if b<6584355 then (if b<5828625 then (if b<5537835 then 24 else 25) else (if b<6557733 then 26 else 27)) else (if b<9615375 then (if b<8243235 then 28 else 29) else (if b<16572465 then 30 else 31))))) else (if b<101091375 then (if b<58660875 then (if b<36122625 then (if b<27058185 then (if b<24975405 then 32 else 33) else (if b<33476625 then 34 else 35)) else (if b<58513455 then (if b<41781285 then 36 else 37) else (if b<58587165 then 38 else 39))) else (if b<83746845 then (if b<75270195 then (if b<58685445 then 40 else 41) else (if b<83648565 then 42 else 43)) else (if b<88180785 then (if b<83795985 then 44 else 45) else (if b<100601865 then 46 else 47)))) else (if b<150798375 then (if b<125614125 then (if b<109004805 then (if b<108808245 then 48 else 49) else (if b<117407745 then 50 else 51)) else (if b<128970765 then (if b<127598625 then 52 else 53) else (if b<147515445 then 54 else 55))) else (if b<184410135 then (if b<154105875 then (if b<150945795 then 56 else 57) else (if b<179927055 then 58 else 59)) else (if b<214304805 then (if b<199843875 then 60 else 61) else (if b<343291905 then 62 else (if b<1196677125 then 63 else 64)))))))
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
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem chunk5 : RowSpan rowOK 5 6 :=
  rowBlock_sound _ 1 5 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem chunk6 : RowSpan rowOK 6 7 :=
  rowBlock_sound _ 1 6 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem chunk7 : RowSpan rowOK 7 8 :=
  rowBlock_sound _ 1 7 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem chunk8 : RowSpan rowOK 8 9 :=
  rowBlock_sound _ 1 8 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem chunk9 : RowSpan rowOK 9 10 :=
  rowBlock_sound _ 1 9 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem chunk10 : RowSpan rowOK 10 11 :=
  rowBlock_sound _ 1 10 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem chunk11 : RowSpan rowOK 11 12 :=
  rowBlock_sound _ 1 11 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem chunk12 : RowSpan rowOK 12 13 :=
  rowBlock_sound _ 1 12 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem chunk13 : RowSpan rowOK 13 14 :=
  rowBlock_sound _ 1 13 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem chunk14 : RowSpan rowOK 14 15 :=
  rowBlock_sound _ 1 14 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem chunk15 : RowSpan rowOK 15 16 :=
  rowBlock_sound _ 1 15 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem chunk16 : RowSpan rowOK 16 17 :=
  rowBlock_sound _ 1 16 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem chunk17 : RowSpan rowOK 17 18 :=
  rowBlock_sound _ 1 17 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem chunk18 : RowSpan rowOK 18 19 :=
  rowBlock_sound _ 1 18 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem chunk19 : RowSpan rowOK 19 20 :=
  rowBlock_sound _ 1 19 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem chunk20 : RowSpan rowOK 20 21 :=
  rowBlock_sound _ 1 20 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem chunk21 : RowSpan rowOK 21 22 :=
  rowBlock_sound _ 1 21 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem chunk22 : RowSpan rowOK 22 23 :=
  rowBlock_sound _ 1 22 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem chunk23 : RowSpan rowOK 23 24 :=
  rowBlock_sound _ 1 23 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem chunk24 : RowSpan rowOK 24 25 :=
  rowBlock_sound _ 1 24 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem chunk25 : RowSpan rowOK 25 26 :=
  rowBlock_sound _ 1 25 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem chunk26 : RowSpan rowOK 26 27 :=
  rowBlock_sound _ 1 26 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem chunk27 : RowSpan rowOK 27 28 :=
  rowBlock_sound _ 1 27 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem chunk28 : RowSpan rowOK 28 29 :=
  rowBlock_sound _ 1 28 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem chunk29 : RowSpan rowOK 29 30 :=
  rowBlock_sound _ 1 29 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem chunk30 : RowSpan rowOK 30 31 :=
  rowBlock_sound _ 1 30 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem chunk31 : RowSpan rowOK 31 32 :=
  rowBlock_sound _ 1 31 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem chunk32 : RowSpan rowOK 32 33 :=
  rowBlock_sound _ 1 32 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem chunk33 : RowSpan rowOK 33 34 :=
  rowBlock_sound _ 1 33 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem chunk34 : RowSpan rowOK 34 35 :=
  rowBlock_sound _ 1 34 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem chunk35 : RowSpan rowOK 35 36 :=
  rowBlock_sound _ 1 35 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem chunk36 : RowSpan rowOK 36 37 :=
  rowBlock_sound _ 1 36 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem chunk37 : RowSpan rowOK 37 38 :=
  rowBlock_sound _ 1 37 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem chunk38 : RowSpan rowOK 38 39 :=
  rowBlock_sound _ 1 38 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem chunk39 : RowSpan rowOK 39 40 :=
  rowBlock_sound _ 1 39 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem chunk40 : RowSpan rowOK 40 41 :=
  rowBlock_sound _ 1 40 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem chunk41 : RowSpan rowOK 41 42 :=
  rowBlock_sound _ 1 41 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem chunk42 : RowSpan rowOK 42 43 :=
  rowBlock_sound _ 1 42 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem chunk43 : RowSpan rowOK 43 44 :=
  rowBlock_sound _ 1 43 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem chunk44 : RowSpan rowOK 44 45 :=
  rowBlock_sound _ 1 44 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem chunk45 : RowSpan rowOK 45 46 :=
  rowBlock_sound _ 1 45 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem chunk46 : RowSpan rowOK 46 47 :=
  rowBlock_sound _ 1 46 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem chunk47 : RowSpan rowOK 47 48 :=
  rowBlock_sound _ 1 47 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem chunk48 : RowSpan rowOK 48 49 :=
  rowBlock_sound _ 1 48 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem chunk49 : RowSpan rowOK 49 50 :=
  rowBlock_sound _ 1 49 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem chunk50 : RowSpan rowOK 50 51 :=
  rowBlock_sound _ 1 50 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem chunk51 : RowSpan rowOK 51 52 :=
  rowBlock_sound _ 1 51 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem chunk52 : RowSpan rowOK 52 53 :=
  rowBlock_sound _ 1 52 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem chunk53 : RowSpan rowOK 53 54 :=
  rowBlock_sound _ 1 53 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem chunk54 : RowSpan rowOK 54 55 :=
  rowBlock_sound _ 1 54 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem chunk55 : RowSpan rowOK 55 56 :=
  rowBlock_sound _ 1 55 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem chunk56 : RowSpan rowOK 56 57 :=
  rowBlock_sound _ 1 56 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem chunk57 : RowSpan rowOK 57 58 :=
  rowBlock_sound _ 1 57 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem chunk58 : RowSpan rowOK 58 59 :=
  rowBlock_sound _ 1 58 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem chunk59 : RowSpan rowOK 59 60 :=
  rowBlock_sound _ 1 59 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem chunk60 : RowSpan rowOK 60 61 :=
  rowBlock_sound _ 1 60 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem chunk61 : RowSpan rowOK 61 62 :=
  rowBlock_sound _ 1 61 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem chunk62 : RowSpan rowOK 62 63 :=
  rowBlock_sound _ 1 62 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem chunk63 : RowSpan rowOK 63 64 :=
  rowBlock_sound _ 1 63 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem chunk64 : RowSpan rowOK 64 65 :=
  rowBlock_sound _ 1 64 (by decide +kernel)

def prefixKnown := FourFront.hit atRow index 65
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem prefix_sound : ∀ d t l b, prefixKnown d t l b=true → FourFast.tree FourFast.empty d t l b=true :=
  FourFront.hit_sound atRow index 65 (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join chunk0 chunk1) (RowSpan.join chunk2 chunk3)) (RowSpan.join (RowSpan.join chunk4 chunk5) (RowSpan.join chunk6 chunk7))) (RowSpan.join (RowSpan.join (RowSpan.join chunk8 chunk9) (RowSpan.join chunk10 chunk11)) (RowSpan.join (RowSpan.join chunk12 chunk13) (RowSpan.join chunk14 chunk15)))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join chunk16 chunk17) (RowSpan.join chunk18 chunk19)) (RowSpan.join (RowSpan.join chunk20 chunk21) (RowSpan.join chunk22 chunk23))) (RowSpan.join (RowSpan.join (RowSpan.join chunk24 chunk25) (RowSpan.join chunk26 chunk27)) (RowSpan.join (RowSpan.join chunk28 chunk29) (RowSpan.join chunk30 chunk31))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join chunk32 chunk33) (RowSpan.join chunk34 chunk35)) (RowSpan.join (RowSpan.join chunk36 chunk37) (RowSpan.join chunk38 chunk39))) (RowSpan.join (RowSpan.join (RowSpan.join chunk40 chunk41) (RowSpan.join chunk42 chunk43)) (RowSpan.join (RowSpan.join chunk44 chunk45) (RowSpan.join chunk46 chunk47)))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join chunk48 chunk49) (RowSpan.join chunk50 chunk51)) (RowSpan.join (RowSpan.join chunk52 chunk53) (RowSpan.join chunk54 chunk55))) (RowSpan.join (RowSpan.join (RowSpan.join chunk56 chunk57) (RowSpan.join chunk58 chunk59)) (RowSpan.join (RowSpan.join chunk60 chunk61) (RowSpan.join chunk62 (RowSpan.join chunk63 chunk64)))))))
end A340230.FourCertificate
end
section

namespace A340230.FourCertificate.C2

open PrimePower

private def rowsAtPart0 : Array ℕ := #[0xe0dc0150106, 0x11c0dc00a0086, 0x4100dc00c0045, 0xb720dc0400045, 0x2017a0dc11a0023, 0x128ac80dc0100024, 0x2a0e400f0085, 0x17f040e41740023, 0x1d03a0e40ff0023, 0x30ca20e400a0024, 0xd240ec0280044, 0x108280ec06a0023, 0x14dc40ec0de0023, 0x2929c0ec1e90023, 0x16dba0f40c90023, 0x210260f415f0023, 0x6660fc0240045, 0xbef80fc0520024, 0xeb440fc0af0023, 0x13c7a0fc0ae0023, 0x1dee60fc1d10023, 0x275b80fc0fc0023, 0x8d41040280044, 0x10b3a1040930023, 0x1fedc1041f00023, 0x3e010c0160045, 0x3ef010c0280023, 0xd9fa10c0780023, 0x1dece11412d0023, 0x37611c0180044, 0x777a11c0420023, 0xb2a1240520044]
private def rowsAtPart1 : Array ℕ := #[0x22d7e12419e0023, 0x33ea81241630024, 0x52812c0100044, 0x86261340640023, 0x1cafe1340e80024, 0x1feac1341410023, 0x52a13c00f0044, 0xc721440070045, 0x12a14c00a0044, 0x4c5e15401f0023, 0x29c0c1541f00023, 0xc9de21540150024, 0x11d615c0570044, 0x1c86015c1530023, 0x41640100106, 0x32e16400a0045, 0xfd61640600044, 0x524816402a0024, 0x1b9ee1640b10023, 0x9e8a16c0640023, 0x21e7216c0e80024, 0x270b616c0fa0023, 0x2284217416f0023, 0x42417c0160044, 0xb5017c0240044, 0x741840130085, 0x7a01840220044, 0xf381840330044, 0xa0e18c0240045, 0xc2a18c0280044, 0xd3818c0610044, 0xeb218c0370044]
private def rowsAtPart2 : Array ℕ := #[0xbe6818c0780023, 0x401940090085, 0x7361940220044, 0x1e6a19401e0023, 0x25e4619417d0023, 0x153e19c0540044, 0xaf8c1a40750023, 0x171ee1ac0f60023, 0x4bb921ac00a0025, 0x3381b40180044, 0x7701b40330044, 0xa9a1b40570044, 0x9e421b409a0023, 0xb081c40360044, 0xde2e1c40d80023, 0x1d1d01c415a0023, 0x58e1d40220044, 0xbe21d40240045, 0x115e1d40370044, 0x13441d405a0044, 0x1b4ec1d40af0023, 0x4d21dc0130044, 0x9ba41dc04f0024, 0x13e101dc1350023, 0x3e181e401b0024, 0x2f4141e419f0023, 0x3227c1e41410023, 0x11461ec0310044, 0x11e021ec0b40023, 0x29e1f400c0044, 0x7e41f40640044, 0x2bde01f41b90023]
private def rowsAtPart3 : Array ℕ := #[0x16cb21fc10f0023, 0x99062040720023, 0x22f142041330023, 0x103c20c0310045, 0x2bdc820c12c0024, 0x5cc2140160044, 0x21dca21420e0023, 0xa221c0160085, 0x5222402d0085, 0x16a142240c70023, 0x43a22c0150044, 0xb3022c0280045, 0x15dbe22c0dc0023, 0x18a0a22c1060023, 0x425a23401b0023, 0xf92223c0640023, 0x2a82440220044, 0x17542440420044, 0xa51424405b0023, 0x51624c02a0044, 0x73d424c0400023, 0x17d9c24c0f00023, 0x266b224c0f60023, 0x222540130085, 0x89225402d0044, 0x42942540250023, 0x19d922540b10024, 0x9f225c02d0044, 0x115425c00c0023, 0x1dfc25c0450045, 0x1f89825c0ff0024, 0x902640240085]
private def rowsAtPart4 : Array ℕ := #[0xb5226402d0044, 0xf8a2640240045, 0x10ce2640520044, 0xd3b626408d0023, 0x30c3026418a0024, 0x76c26c0240044, 0xfdc26c0340044, 0xa27626c0790023, 0x13d8026c0880024, 0xfe2740090086, 0x2587a27418f0023, 0xf3c27c0390044, 0x18f027c04b0045, 0xca2840150085, 0x7542840360044, 0x1d7a2840130023, 0x4428c0180085, 0x962940220085, 0x4ce2940160044, 0x1e4b02941680023, 0x7d5c29c0360024, 0x3562a40100044, 0x482ac00c0085, 0xb0a2ac0310044, 0x5d4e2ac05b0023, 0x1dd362ac12c0023, 0x9402b40240044, 0x3aa2bc00c0044, 0x261b02bc0f40023, 0x662c40100086, 0x3902c40130044, 0xbd302c40b80023]
private def rowsAtPart5 : Array ℕ := #[0x2533e2c41ba0023, 0x2fd0c2c41470024, 0xa002cc0310044, 0x17f922cc11d0023, 0x6502d40150044, 0x97a2d40780044, 0xfd1c2d40f60023, 0x29cfa2dc11e0024, 0x7d142e404f0023, 0xebd22e409d0023, 0x9622ec0450044, 0x15cfe2ec1530023, 0x1ae342ec11e0023, 0xbd02f40390044, 0x17cf42f41720023, 0x270962f419f0023, 0x2fcdc2f41ae0023, 0x6dc2fc0570044, 0x1ee202fc16f0023, 0x6563040180044, 0x9cf23040630023, 0x11a743040d20023, 0x1bce03041b00023, 0x2dcce30419c0023, 0x23cd030c1680023, 0x9b831401f0044, 0xe2631404f0045, 0x2bcc031418a0023, 0x60831c01b0044, 0x357e31c0240023, 0xef1e31c0600023, 0x21cc231c20d0023]
private def rowsAtPart6 : Array ℕ := #[0x63240180106, 0x43e3240360044, 0x1a5e63240a90023, 0x29cb23241780023, 0x16632c00a0044, 0x1ba4232c1260023, 0x3323340100044, 0x91a3340330045, 0x15c23340540044, 0x642033c0330024, 0xb55633c0870023, 0x6943440250045, 0xdcae34408b0023, 0x177b83440be0024, 0x1a034c0150044, 0x138e34c0400044, 0xb703540540044, 0x23c883541420023, 0x9435c0250085, 0x97035c01b0044, 0xffa35c0250045, 0x1883640090045, 0xfc8c36409f0023, 0x21c7a3641300023, 0x5c8e36c0280024, 0x123e436c0d90023, 0x29c6a36c1a40023, 0x1fc6c37411e0023, 0x1129a37c08b0024, 0x3de3840130044, 0x33543840150023, 0x14e1838c00f0045]
private def rowsAtPart7 : Array ℕ := #[0x1bc503940fa0023, 0x2661e3941c80023, 0xd239c0220085, 0x7fe39c02a0044, 0x125439c0070087, 0x4d9a39c0340023, 0x257ac39c0f00023, 0xbec63a408e0023, 0x10ffc3a400a0024, 0x13c483a40c70023, 0x19c423a40e80023, 0x5783ac0160044, 0x20e43ac0090045, 0x1d25e3ac1360023, 0x2dc263ac1cc0023, 0x843b401e0085, 0x5c463b405a0023, 0x294c03b41b70023, 0xd7e3bc0630044, 0x7c3c3bc0790023, 0x5603c40250044, 0x88a3c40340044, 0x15d43c40450044, 0x21c1a3c40e70024, 0xaf83cc05a0044, 0x201003cc17d0023, 0xe743d40400044, 0x2b7c83d40090025, 0x1bc083dc0be0024, 0x3cb603dc00a0025, 0x59a3e40160044, 0x43ec00c0106]
private def rowsAtPart8 : Array ℕ := #[0x5ec3ec01b0044, 0x485e3ec0250024, 0x13c003ec1330023, 0x5303f40100045, 0xb843f40360044, 0x2e523f40130023, 0xfbfc3f408e0023, 0x3663fc0150044, 0x8e40402a0085, 0x116e40405b0044, 0x2fc40c0100044, 0x84240c0280044, 0xe9640c0340045, 0xbbe041406a0023, 0x5d6a241400f0024, 0x1bbc04241170023, 0x33642c0060045, 0x174042c04c0044, 0x23bb042c22b0023, 0x38843400a0086, 0x7bc44340460023, 0x25ba643424a0023, 0xf2e0c43400f0024, 0x136c443c0e70023, 0x97244402a0044, 0x5bb64440340023, 0x2ecc844419b0023, 0x4644c0150085, 0x58c44c00a0045, 0xcee44c06a0044, 0x3ba84540220023, 0x95a45c0400044]
private def rowsAtPart9 : Array ℕ := #[0x71c445c04c0023, 0x2590845c14a0023, 0x10646400f0086, 0x57446402d0044, 0xde446402a0045, 0x121c4640460044, 0x1b9a4640100023, 0x134264640cd0023, 0xe01846c05a0023, 0xd1a647409c0023, 0x99447c02d0044, 0x1940847c0de0023, 0x162c84840c30023, 0x21b5a4841530023, 0x304704841350023, 0xdb449402d0044, 0x1004849408d0023, 0x1fb4c4940d90024, 0x123e49c0370045, 0x7dd249c0540023, 0xcf0849c0720023, 0x9dc84a40570023, 0xc8e4ac0160045, 0xd9c4ac0360044, 0x1b524ac01b0023, 0x202964ac1560023, 0x253cc4ac12d0024, 0x384b401f0085, 0x2c4f84b41d70023, 0x2fb144bc1ad0023, 0xa64c401b0085, 0x7b344c40780023]
private def rowsAtPart10 : Array ℕ := #[0x13b284c40870024, 0x25b164c417b0023, 0x4584cc01e0044, 0x2826e4cc1dd0023, 0x2db064cc19b0023, 0x244e4d400f0023, 0x17a84e404f0044, 0xfb0c4e40f40023, 0x1eeae4e40fa0024, 0x27af44e418f0023, 0x244ec0090107, 0x113a4ec01e0045, 0x248a64ec0ea0023, 0x4e44f401e0044, 0xd544f405b0044, 0x11eea4f40090046, 0x2ff6e4f41330023, 0x11de4fc04f0044, 0x15aee4fc1510023, 0x7a45040240044, 0xe2e50402d0044, 0x11225040310045, 0x35ac650416f0024, 0x4cc50c0060045, 0xc2e50c0370044, 0x139050c0220045, 0x1af250c00c0024, 0x19ada50c18f0023, 0x25ace50c1530023, 0x1bad05141ae0023, 0x110a51c0520044, 0x95ee51c0640023]
private def rowsAtPart11 : Array ℕ := #[0x1899051c0c70024, 0x23ac051c1410023, 0x7a85240160044, 0x2e0c5240090045, 0x158505240e50023, 0x1fabc5241ec0023, 0x2bab05241b70023, 0x11ae52c0460044, 0x28bde5341e40023, 0x29aa253411d0024, 0x1b83253c1470023, 0x1faa453c11d0023, 0x10da54c0090024, 0x183c54c02a0045, 0x23a9054c0f40024, 0x2685540090045, 0x18cdc55409f0023, 0x143c55c0400044, 0x2bdc55c00c0045, 0x243a455c0e80023, 0x8525640390044, 0x607e56400c0045, 0xa66f856400c0025, 0xd7dfc56400f0025, 0xbce56c0420045, 0xcdc56c0390044, 0x952056c00c0045, 0xc16c56c00f0045, 0x19a7a56c0e70023, 0x14d9fa56c00f0025, 0x3b057400f0044, 0x11665740390044]
private def rowsAtPart12 : Array ℕ := #[0x153145740fc0023, 0x1e657c0100044, 0x94857c0340045, 0x286a25841630023, 0x5b458c01b0044, 0xbf5458c0610024, 0x15a5e58c0c30023, 0x11a5a5940790024, 0x2242259412d0023, 0x43c59c0180045, 0x13a5059c0b10023, 0x1f2e259c1120023, 0xc25a40070086, 0x14a5ac0220085, 0x1b65ac00a0045, 0x1f3e5ac0360045, 0xedf65ac0b10023, 0x11a425ac09f0023, 0x190625ac0dc0023, 0x23a305ac00c0024, 0xb865b40460044, 0x3e5bc0160085, 0xaa5bc0240085, 0xdf45bc0280045, 0x3a405bc0390023, 0xd1125bc0540023, 0xfa345bc08d0023, 0x12de25bc0a60023, 0x9005c40720044, 0xfca25c408b0023, 0x187da5c409d0023, 0x1185cc0100086]
private def rowsAtPart13 : Array ℕ := #[0xcb625cc0700023, 0x925d401f0085, 0x7f45d401e0044, 0x3a285d40250023, 0x281665d41440024, 0x3415a5d400c0024, 0x785dc02a0085, 0x6e85e40220044, 0x37a25e401f0023, 0x11fc5ec0400045, 0x9a0a5ec0570023, 0x605f40160085, 0x7c25f401f0044, 0x5a065f40390023, 0x119fa5f41120023, 0xc4c5fc0540044, 0x15ca5fc0420044, 0x79fc5fc0450023, 0x448845fc00c0025, 0x626040150085, 0x279d460410f0024, 0x59ee60c0330023, 0x179dc60c16f0023, 0xaacfa60c0150024, 0xf7666140b80023, 0x32fe061419c0024, 0x4e66a61400c0024, 0x4a61c0100085, 0x11cc61c0360044, 0x23ba61c01b0023, 0xc62661c0840023, 0x1b9c861c1ad0023]
private def rowsAtPart14 : Array ℕ := #[0x188886241050023, 0x1d9be6241cc0023, 0x6d662c0240044, 0x19d262c00f0023, 0xcc1062c0520023, 0x135b6e62c0100024, 0x99c26340610023, 0xbff726340100024, 0x12663c00f0044, 0xdce63c02a0044, 0xa06440280085, 0x6886440150044, 0x114a6440280045, 0x1b72a6440de0024, 0x2f06864412d0023, 0x2d864c0090045, 0x15186540450044, 0xb9a06540750023, 0x9d065c01e0044, 0x7296066c00c0024, 0xac667401f0045, 0xc202c6740130024, 0x997a67c0420024, 0x792a467c00c0024, 0x9d28067c00f0024, 0x7326840160045, 0x2d2a6840220023, 0x265a46841360024, 0x869400f0106, 0x1be06940130023, 0xf95c69409d0023, 0x1d469c00a0044]
private def rowsAtPart15 : Array ℕ := #[0x82869c0250044, 0xc9669c0280044, 0x8652c69c00c0025, 0x243106a41ae0023, 0x3192a6a41530024, 0xd046ac04f0044, 0x263066ac1960023, 0xecee6b40780024, 0x1193a6b40b10023, 0xf2506bc00a0046, 0x58a6c401b0044, 0xad06c402a0044, 0x592e6cc0570023, 0x27ee6d401b0023, 0x2486dc0100044, 0xea506dc09c0023, 0x1ddf26dc1630023, 0xb9106e40b40023, 0x1acb26e411d0023, 0x87d06ec0450024, 0xd9066ec0d30023, 0x1f8f46ec0d80024, 0x26f146ec19e0023, 0xb66f40130085, 0x158f66f40d90023, 0x7c86fc0400044, 0x138e87041300023, 0x198e27040af0024, 0xe5b0a70400f0024, 0x127472405a0044, 0x2e6647241290023, 0x72c0090207]
private def rowsAtPart16 : Array ℕ := #[0x3672c01e0085, 0x79872c0160045, 0x1364a72c09d0024, 0x5ce7340150045, 0xa473c0060086, 0xbee7440220044, 0x238987442280023, 0x18b274c0100023, 0x78ac74c0340024, 0x113b674c0cd0023, 0xc275401e0086, 0xde75c01e0085, 0x5876401f0085, 0xd12c76406a0024, 0x1c4ce76412d0023, 0x389076c0240023, 0x2873076c1ae0023, 0x13f877404f0044, 0x3c0c77400a0045, 0x1d86e7741290023, 0x255f07741bc0023, 0xbd0a77c04c0023, 0xc78c0160106, 0xba678c0390044, 0x22a9a78c0de0023, 0x2447940130044, 0x4c187940330023, 0x11fc79c0330044, 0x6c0e79c0370024, 0x10e7a79c0b40023, 0x1d0dc7a41350023, 0x98e7ac0790044]
private def rowsAtPart17 : Array ℕ := #[0x784c7ac04c0023, 0x9087b40220044, 0x2182a7b41510023, 0x5fa7bc0180044, 0x13b07bc0570044, 0x497a7bc0370023, 0x7fc7c401b0044, 0x183a7c40180023, 0x15627cc04c0045, 0x38307cc0370023, 0x982a7cc0600023, 0x313167cc1b00023, 0xe527d40450044, 0x2e1d67d41950023, 0x1fc7dc00f0044, 0x4f07dc0100044, 0x95e7dc0390044, 0xfb27dc0520044, 0x781c7dc0750023, 0x46a7e40040046, 0x18bb47e41260023, 0x22e207e411a0024, 0x27f567e415f0023, 0x118027ec0780024, 0x24e167ec1440023, 0x4d87f40180044, 0x9467f402a0044, 0xd7fe7f40d20023, 0x16ed07f40930023, 0x21cd67f41290023, 0x4527fc0370044, 0xbb47fc0600044]
private def rowsAtPart18 : Array ℕ := #[0x225987fc0dc0023, 0x80400a0207, 0x5b28040130044, 0xb7f080404f0024, 0xa3c80c0460044, 0xd7e680c0880023, 0x1891680c0d80023, 0x485c8140090045, 0x1fa428141780023, 0x127881c0450044, 0xccf081c0090046, 0x1c90281c0e70024, 0x1b48240160044, 0xf5568240870023, 0x2dc9a8241720024, 0x42282c0130044, 0x116c82c0070045, 0x12e682c0360045, 0xf7c482c09c0023, 0x1b7b882c1ab0023, 0x2ab5a82c1c60023, 0x683400a0106, 0xa883402a0085, 0x122a83402a0045, 0x54d28340040087, 0xa0c83c0280044, 0x619683c0360023, 0x1f7a483c1e90023, 0x40a84401e0044, 0x305684401b0023, 0x2179a8442080023, 0x363d48440090025]
private def rowsAtPart19 : Array ℕ := #[0x1952484c12d0023, 0x2f78484c1ab0023, 0x704285404b0023, 0x163e48540b40024, 0x257868542460023, 0x12b685c05a0044, 0x66086401f0044, 0x169ce8640090024, 0x44ec86c00c0045, 0x13ac87404c0044, 0x2176a8740e50024, 0x53a87c0240044, 0x38e2687c16c0023, 0xecd7287c0100024, 0x9888c02d0085, 0x110c88c0360044, 0x5c5a88c0450023, 0xfec688c0810024, 0x1575e88c0d80023, 0x2774c88c1630023, 0x6308940330044, 0xa9e8940340044, 0xa1889c0220044, 0x100089c0610044, 0x2573e89c1510023, 0x9928a40240044, 0xe368a40610044, 0x157468a40930024, 0x6188ac02d0044, 0x272408ac1d10023, 0x4188b400c0044, 0x688bc01f0085]
private def rowsAtPart20 : Array ℕ := #[0x5ae8bc01e0044, 0xf7348bc06a0024, 0x217228bc12d0023, 0x476f48c400f0024, 0xb988cc02d0044, 0xae048cc0460023, 0x1ad408cc0d90024, 0x508d40180085, 0xadc8d40420044, 0x10228d40310044, 0x37288d40360023, 0x885e8d405b0023, 0x4da8dc00f0045, 0x5e88dc04b0044, 0x571e8dc0070024, 0x14ac08dc0dc0023, 0x21b948dc0d80023, 0x9648e401f0044, 0xfb88e402d0045, 0x171a8e400f0023, 0x2d25c8e41210023, 0xac48ec0340044, 0x37108ec0180024, 0x970a8ec0930023, 0x2dc8f40040087, 0xc248f40250044, 0x65ca8f404c0023, 0x3d08fc0130044, 0x348a8fc01b0024, 0x196ea8fc0e50023, 0x30f708fc1ae0023, 0x34a90402a0044]
private def rowsAtPart21 : Array ℕ := #[0xf6ec9040f00023, 0x148229040a60024, 0x1a81c9040040046, 0x7290c0280085, 0x4aa90c0150044, 0x116e290c10f0023, 0x176dc90c0d30023, 0x2acf090c1780023, 0xf889140460044, 0x584e91400a0046, 0x946c9140630023, 0x2b6c09141290024, 0x24a7091c1420023, 0xf1e92404f0044, 0x56d69240370023, 0x176c492416c0023, 0x136c092c0af0023, 0x1f6b492c13c0023, 0x42893400a0045, 0x568be93400c0024, 0x7041293400f0024, 0xe30493c0730024, 0x116b293c09d0023, 0x2894400a0107, 0x76b494404b0023, 0x154309440bb0023, 0x15fca94408d0023, 0xf6a494c08b0023, 0x142e69540f00023, 0xc07095c06a0023, 0xd69695c0790023, 0x1968a95c0ae0024]
private def rowsAtPart22 : Array ℕ := #[0x3842295c1680023, 0x8f3096404f0023, 0x5df096c0340023, 0x9a9740150085, 0x7de69740400024, 0xa3497c04b0044, 0x5409840180044, 0x11e89840360045, 0xb6709840730023, 0x1b1749841420023, 0x2a5169841560024, 0x4c98c02a0085, 0x2564e98c1780023, 0xac889940730023, 0xf099c0250086, 0xc8a99c0240045, 0x565e99c0310023, 0x16eea99c0f40023, 0x76549a40330024, 0xd64e9a40870023, 0xc86749a40100024, 0x2a29ac0160044, 0xd2e9ac05a0044, 0x36509ac01f0023, 0x36bc9ac0020108, 0xa4009ac0420023, 0x9b400c0207, 0xa569b40250045, 0x15ac89b408b0023, 0x16429bc00a0024, 0x10409c404c0044, 0x78aa9c405a0023]
private def rowsAtPart23 : Array ℕ := #[0x2c8589c411d0023, 0x9669cc01e0044, 0xc5a9cc04b0044, 0x2f6049cc1440024, 0x162a9d40160023, 0x11369dc0600045, 0x17af89dc0fc0023, 0xc429e405a0044, 0x56169e40540023, 0x1160a9e40af0023, 0x23d5a9e417d0023, 0x28e909e41e60023, 0xeb09ec0520045, 0x760c9ec0730023, 0x3e9f400a0086, 0x51749f400c0045, 0x1dada9f40f00024, 0xfc9fc0220085, 0x7f29fc01f0044, 0x138c9fc00f0023, 0xb5f89fc0b10023, 0x2ee729fc17b0024, 0xaa040100106, 0x14ea040130086, 0x51aa0401b0044, 0x135e8a040c30023, 0x9a4a0c0360045, 0x2d5c6a0c1c80023, 0xc12a140630044, 0x1d5cea140c90024, 0xc1e4ea1400f0024, 0x71ea1c0280045]
private def rowsAtPart24 : Array ℕ := #[0x9efea1c0400023, 0x135d0a1c12d0023, 0x22972a1c19b0023, 0xf74a240310044, 0x130dfca240130024, 0x821aa2c0610023, 0x20c8ea2c0d20023, 0x814a340240044, 0x195b2a3418a0023, 0x212a3c00c0045, 0xf5ca3c04b0044, 0x48a4400f0085, 0x1d59ea441c80023, 0x29592a441740023, 0x80a540150085, 0x95ca5401b0045, 0xd0b2a5408b0023, 0x23580a5c2250023, 0x1cfca640160023, 0x19582a640ff0023, 0xe8aa6c04c0044, 0x10a6a6c04b0044, 0x5586a740250024, 0x1474a7c04f0044, 0x50a8400c0085, 0xaa6a840280044, 0xc56a840310044, 0x2155aa8412c0023, 0x33548a8415f0024, 0xeab6ca8400f0024, 0x2bea8c0180086, 0x32aa8c0160044]
private def rowsAtPart25 : Array ℕ := #[0x15f36a8c1050023, 0xdcc0a940930023, 0x150c4a940870023, 0x1f54ca9411a0023, 0x19c01ea940160024, 0x914a9c0730044, 0x3560a9c0220023, 0xab80a9c0570024, 0x2d536a9c1360024, 0x88eaa402a0044, 0xb82aa40340044, 0x10c8aa40370044, 0x26184aa41950023, 0x68eaac0360044, 0x8cab40310085, 0x1b530ab40f60023, 0x6abc00c0106, 0x553eabc0360023, 0x6b64abc0100045, 0x676ac40520044, 0xb1aac40060087, 0xdd8ac40540044, 0x8acc0180106, 0x85ead40180044, 0x4662ad40240024, 0x17514ad40d20023, 0x1522adc0150023, 0x159faadc0af0024, 0x5cae40130085, 0x45eae400f0044, 0x3518ae40340023, 0x15506ae40c00023]
private def rowsAtPart26 : Array ℕ := #[0x1b500ae40bb0024, 0xcaec0130106, 0xaeaec01b0086, 0x3d8aec0310044, 0x1416aec04b0044, 0xc9aaf402d0045, 0x7504af40720023, 0x134f8af40ae0023, 0x114eab0409c0023, 0x234d8b041630023, 0x1c0b0c0090044, 0x73cb0c0180044, 0x327ab0c0220023, 0x13ab140100044, 0x2b952b141170023, 0x137ab1c02d0045, 0xb4d8b1c0720023, 0x2aae0b1c1fb0023, 0x2eb2400c0085, 0x508b2400c0045, 0x724b240310044, 0x106cb240370044, 0xd4ceb240780023, 0x134c8b2412c0023, 0x884b2c0460044, 0x94cab2c0400024, 0x154beb2c14b0023, 0x66b340150085, 0x390b340160044, 0x2fdcb340240023, 0xe54b440460044, 0x94b2b440540023]
private def rowsAtPart27 : Array ℕ := #[0x486b4c0180044, 0x3e88b4c02a0023, 0x74a4b540420023, 0x1f48cb541e60023, 0x245c2b541b00023, 0x3147ab541510024, 0xa70b5c0310044, 0xb7eb5c0330044, 0x4dbab5c0060046, 0xf494b5c09a0023, 0x1c34cb5c12c0023, 0x21482b5c2050023, 0x2b6eeb5c15f0024, 0xc69aab5c00f0024, 0x6cb640100085, 0x285aeb641ad0023, 0x29472b6419f0023, 0x2d6e4b6418f0023, 0x88b6c01f0085, 0x6dcb6c0150045, 0x2a5a4b6c1740023, 0xb30b7402a0044, 0x3488b7401e0023, 0x11472b7c0ae0023, 0x147ab8400c0023, 0x2aa0b840160024, 0x25456b840ff0024, 0x56b8c00c0085, 0x5741cb8c0100024, 0x222b9400f0044, 0xdbcb940310045, 0x251d0b9412c0024]
private def rowsAtPart28 : Array ℕ := #[0x17e24b9c0d20023, 0xb36ba40220045, 0x786bac0250044, 0x11ba4bac09c0023, 0xabb40130106, 0xea64bb40810023, 0x67abbc0160044, 0xb1ebbc04c0044, 0x26f6bbc0090045, 0x24f32bbc1b70023, 0x300bc40090045, 0x87e4bc404b0023, 0x17b86bc411a0023, 0x56ebcc0450044, 0x13420bcc0840024, 0xebd40160106, 0x2564bd40150023, 0x11906bd40bb0023, 0x1a88bdc04b0044, 0x1740cbdc0ea0023, 0x1db68bdc13c0023, 0x880be40280044, 0xd40ebe405b0024, 0x141bebe40810023, 0x62bec0360085, 0xaeebec0240044, 0x3410bec0330023, 0x2d0bf40240044, 0x5406bf40520023, 0x1ea14bf416c0023, 0x7f878bf40100024, 0xca0bfc0390044]
private def rowsAtPart29 : Array ℕ := #[0x3f40bfc0090046, 0x8bac040220044, 0xc50c0c040160024, 0x62b2c0c0420023, 0xb3e8c0c0af0023, 0x29b2cc0c1510024, 0x353bec0c16c0024, 0x13eac140090024, 0x12514c140c30023, 0x1b3c8c1c1120023, 0x1e776c1c1440023, 0x84c2401b0085, 0xa0c2c0220085, 0x50ec2c01f0044, 0x61cc2c02a0044, 0x184f6c2c1210023, 0x77cc340220044, 0xb14ac340840023, 0x153b6c3414a0023, 0xc3c00f0207, 0x288c3c0130044, 0x12276c3c0930024, 0x1d3a6c3c1260023, 0x2939ac3c11a0024, 0x4f6c440090045, 0xc58c440450045, 0x2360ec4411e0024, 0xa8ec4c02a0044, 0x85f4c4c0360023, 0xa8c2c4c0100045, 0x12cc5401f0085, 0x9d2c540370045]
private def rowsAtPart30 : Array ℕ := #[0x1d38ec541c60023, 0x70c5c0180085, 0xa7cd4c5c0100025, 0x182cc6404f0044, 0x2137ac642040023, 0xdec6c0240085, 0x690c6c01f0044, 0x4c2cc6c0390023, 0x23370c6c2230023, 0x36114c6c15a0023, 0x58c740130085, 0x4c6c7401b0045, 0xbd58c740600024, 0xee8c840420044, 0x153cc840520044, 0x17364c8409f0024, 0x76c8c01b0085, 0x7acec8c0520023, 0x3f2c940150044, 0x13d30c940d30023, 0x696c9c0130044, 0xbabac9c08b0023, 0x2a1fec9c1720023, 0x496ca40220044, 0xbf8ca40150045, 0x2c1f4ca41d50023, 0x129ecac0570044, 0x583acac02d0024, 0x23f7ecac13c0023, 0x96cb40160085, 0x38acb40090086, 0x16bd2cb40b80024]
private def rowsAtPart31 : Array ℕ := #[0x20e3ecb41210023, 0x47ecbc0160044, 0x80f2cbc0340023, 0x1dcfecbc1060023, 0x98cc401f0085, 0x6eccc40390044, 0xa16cc40450044, 0xe4ecc40040046, 0x152accc04f0044, 0x532eccc0240024, 0x86dcccc05a0023, 0x172cd40150086, 0x1000cd40390045, 0x14a4cd40450044, 0x559ccd40400023, 0x2a54acd410f0023, 0xd28cdc0330044, 0x117fecdc09a0023, 0x272fccdc18a0023, 0xd8d5ecdc0130024, 0x2ce02ce41dd0023, 0x14af5ace40130024, 0x1312cec0130023, 0xb57ecec0640023, 0x4a0cf40160044, 0xca4cf40240044, 0x1bd4cf40090045, 0x26b82cf41cc0023, 0x2d2decf41350024, 0xd62cfc0460044, 0x292dacfc19e0023, 0x32de4cfc19b0024]
private def rowsAtPart32 : Array ℕ := #[0x21bed040130023, 0x6a84d0400c0045, 0x72f4d040700023, 0x8a28d0400f0045, 0x6a4d0c0310044, 0x7e626d0c00f0024, 0xd140100207, 0xb2e0d140ae0023, 0xd2d6d1c0cd0023, 0xa4d240180085, 0x68cd240280044, 0x1550d240250045, 0xa196d240520024, 0x8ad2c0070086, 0x20664d2c1810023, 0xdcd340220086, 0x2c8c6d341680024, 0x2d296d3c1c60023, 0x6d440130106, 0x72d440220085, 0x172a4d441680023, 0x9ef8d4c06a0023, 0x35710d4c1560023, 0x5ad5c01b0085, 0x168d5c00c0044, 0xe10d5c0600044, 0x3c78d5c01f0024, 0x223bcd5c16c0023, 0x4e4d640160044, 0x19fcd6402d0045, 0x1a146d641360023, 0x1f27cd641e40023]
private def rowsAtPart33 : Array ℕ := #[0xab2d6c0240044, 0x263a8d6c1350024, 0x8b2d740400044, 0x1122d740060046, 0x23268d742220023, 0x2b0d7c00a0045, 0x2525ed7c2410023, 0x38002d7c00c0024, 0x1c52d840310045, 0xab06d8c0720023, 0x4b4d940130044, 0x98d9c0100085, 0x3260d9c0160024, 0x22fcad9c1740023, 0x18c0da40460044, 0x12db6da40790023, 0x1252dac00c0023, 0x16c0dac04c0044, 0xb6db40250085, 0x5fcdb404c0044, 0x2d21edb41960023, 0x282dbc0160086, 0x576dbc01b0044, 0xebedbc0450044, 0x28bc6dbc0030047, 0x4cdc401b0085, 0x20fedc40390045, 0x27e62dc41da0023, 0xd46dcc0400044, 0x29202dd41720023, 0xac0ddc04f0044, 0x18c8de404b0044]
private def rowsAtPart34 : Array ℕ := #[0x2ad04de415a0024, 0x520edec0340023, 0x8dedfc01b0045, 0x3200dfc0310023, 0x21944dfc18f0023, 0x148e44dfc0100025, 0x231d8e0413c0023, 0x4e0c0130106, 0x3ae0c00f0085, 0x658e0c00f0045, 0x982e0c0250044, 0x444e2e0c00a0024, 0x91e2e1408e0023, 0x1344ee1409c0024, 0x80ae1c0310044, 0x1df7ce1c0c00023, 0x10f73ae1c00f0024, 0x10cce240330044, 0x74e2c0100085, 0xd38e340280045, 0x1b426e341440023, 0x1d1aee341060023, 0x184e3c0160086, 0x26dae3c00a0045, 0xd1b6e3c05a0024, 0x131b0e3c1290023, 0xccee4400a0023, 0x1b1a0e440f40023, 0xb1a8e4c0700023, 0xd584e4c00f0045, 0xcae5400a0086, 0x71a4e540310024]
private def rowsAtPart35 : Array ℕ := #[0x1e2c8e540f40024, 0xd3e8ee540100024, 0xb3ce5c0370044, 0x8d0e6401b0044, 0x222b4e641960023, 0x2cee6c0150044, 0xa30e6c0810044, 0xd186e6c0840023, 0xcee7401e0085, 0xad90e740090046, 0x15176e740be0023, 0x48e7c0280085, 0xdc8e7c00c0086, 0xf0ce7c0540045, 0x166ee7c0400045, 0x2f154e7c1420024, 0x9ae840180086, 0x4d2e8400f0044, 0x6a12e840360024, 0x123b2e840750023, 0x25156e842400023, 0x122e8c01e0085, 0x84ee8c0250044, 0xc86e8c0460045, 0x770ce8c00c0045, 0x1da7ae8c0be0023, 0x30e9401b0085, 0x49ee9400f0044, 0x792e940600044, 0xcd8e940330044, 0x1115ae9409a0023, 0x1bd96e9c14b0023]
private def rowsAtPart36 : Array ℕ := #[0x15ecea40420045, 0xe9eaea40ae0023, 0xf14cea40880023, 0x16736ea400f0045, 0x77aeac02a0045, 0x23130eac0f00024, 0x1366eb40450045, 0x86ebc0160085, 0xadcebc01f0044, 0x46eec40160044, 0xb130ec40640023, 0x1188cec408e0024, 0x1d11eec40c70024, 0x52ecc0130085, 0x3e8ecc00f0044, 0xadeecc0330044, 0xe74cecc09a0023, 0x13120ecc0c00023, 0x4dced40240044, 0x806ed40370044, 0x9122ed40520023, 0x33fbced41a40024, 0x84ccedc0630023, 0x26c10edc19c0023, 0x256ee401e0044, 0xdf0ee40360044, 0x7114ee40400023, 0xaaceec0220044, 0x67e8eec02a0023, 0x2fd32eec1a40023, 0x110faef40750024, 0x11eb0ef40730023]
private def rowsAtPart37 : Array ℕ := #[0x34cefc00f0044, 0x153aefc0310045, 0xb36eefc05b0024, 0x3ef040100085, 0x6c8f040100045, 0x26972f041530023, 0x28c40f041050023, 0x50eef0c04f0023, 0xb0e8f0c04c0024, 0x170dcf0c0e80023, 0x1faef140180023, 0x206f2f1411d0023, 0x494f1c0150044, 0x113cf1c05a0044, 0x90daf1c08d0023, 0x11738f1c0100045, 0x2781ef1c1a40023, 0x2caf2400f0044, 0x1a472f240e70023, 0x190baf2c0fc0023, 0x493b4f2c00c0024, 0x7d2ccf2c00a0025, 0x1340f340370045, 0x4e50f340280024, 0xf0bcf340ea0023, 0x141f2f340b10023, 0x23594f341a40023, 0x6eaf3c0330044, 0x304f440150044, 0x8e3cf4406a0023, 0x2cf4c0100085, 0x464f4c01b0044]
private def rowsAtPart38 : Array ℕ := #[0xae32f4c0600023, 0x1509ef4c1470023, 0xeaf540220085, 0x264f540150086, 0x8eef5402a0044, 0x7cf2f540450023, 0x2ecf5c00c0044, 0x616f5c0160045, 0x940f5c04c0044, 0x4bb2f5c02a0023, 0x62e6f5c0280023, 0x590f640090086, 0x1a72f6400f0023, 0x3098f6401f0023, 0x1b080f641a40023, 0x66f6c0240085, 0xc00f6c0520044, 0x1237ef6c0100045, 0x1c6f7400f0044, 0x10af7c0030087, 0x291ef7c01f0023, 0x2d056f7c1950023, 0x4914f840310023, 0x5076f840330023, 0x23058f842200023, 0x323faf841960024, 0xc3af8c0400044, 0x2b048f8c1830023, 0x1cdd8f941330023, 0x23f04f9c1ab0023, 0x8f8fa40420044, 0xfd8dcfa400f0024]
private def rowsAtPart39 : Array ℕ := #[0x2702cfac15f0023, 0xbb8fb40340044, 0x1ab44fb40d80024, 0x2bedcfbc1630024, 0xf8fc40240085, 0x5522fc40390023, 0x9032fc405b0023, 0x6fcc01b0106, 0x8efd400f0085, 0x8fdc0100106, 0x1063afdc0c30023, 0x1cb74fdc0b80023, 0x21002fdc1290023, 0x29c48fdc1bc0023, 0x5afe400f0085, 0x40fec00f0085, 0x1eff4fec1170023, 0x24feefec1740023, 0x33904fec14a0023, 0x3bcff401f0044, 0x1106ff40390044, 0x3008ff40150024, 0x259beff41300024, 0x62affc01e0044, 0x1cfe6ffc1050023, 0xffb0040100023, 0xa4b0140280044, 0xa11d0140780023, 0x18fcb01c0e10023, 0x2afb901c1260024, 0x6b702401e0044, 0xde30240340044]
private def rowsAtPart40 : Array ℕ := #[0xe1090240720024, 0x30702c00a0044, 0x28fab02c19c0023, 0x2970d02c16c0023, 0x265cd0341510023, 0x2b7030342040023, 0x69f03c0160044, 0xad703c0310044, 0x58e303c0240023, 0x2348d03c1360023, 0x5e30440240044, 0x3bff04c02d0023, 0x2af8904c1b00023, 0x1a0cd0540e50023, 0x1f20305414b0023, 0x27d3b0540ff0023, 0x2b46505c1cc0023, 0x50f0640180044, 0x10a90640570044, 0x13e4d0640af0023, 0x23706c00c0044, 0x92d06c02d0044, 0xef8506c0870023, 0x251e506c1b90023, 0xaf907404b0044, 0xd150740600044, 0xdbcd0740790023, 0xcf7707c0750023, 0x308400c0106, 0xa8f0840330044, 0x14f670840d30023, 0x71508c0180044]
private def rowsAtPart41 : Array ℕ := #[0x480d08c0280023, 0xaf6908c0630023, 0x13baf08c0d20023, 0x16cd09400c0024, 0x1fe110941530023, 0x85b09c01e0045, 0x171f09c0460044, 0x14b0a40100086, 0x5830a40460044, 0xce50a40250045, 0x16f450a40e70023, 0x4fd0ac0130044, 0x53e10ac0220023, 0x456f0b40340023, 0x4f3f0bc02d0023, 0x1c1710bc0b40023, 0xc90cc01f0086, 0x2e50cc0250044, 0x13230cc0400044, 0x2f310cc01b0023, 0xe50d40250085, 0x25f0d400c0044, 0xc5470d40640024, 0x2eefd0d41410024, 0x5f0dc0340085, 0xf230dc00a0023, 0xb10e40280085, 0xa2f0e40390045, 0x1af010e410f0023, 0x31f0ec00f0044, 0xeb90ec0390044, 0x161b0ec0330045]
private def rowsAtPart42 : Array ℕ := #[0xb250fc0220044, 0x2f010fc01e0023, 0xc8510404c0044, 0x91691040610023, 0x1a910c0180086, 0xef310c00f0023, 0x602910c0310024, 0xb34ef10c0100024, 0x8111402d0085, 0x29d11400f0045, 0xe6d1140360044, 0x1228b1140d80023, 0x2162d1141630023, 0x72711c0160044, 0xa5111c0220044, 0x2875911c1470024, 0x2d88f11c1e40023, 0xe8dfb11c0160024, 0x8ecb12c08b0023, 0x16eb513409d0024, 0x76113c02d0044, 0x97d13c0220045, 0x6ebd13c0460023, 0xceb713c0c90023, 0x329ff13c1440023, 0xeead1440e80023, 0x20e9b14414b0023, 0xa2114c02d0044, 0xbd6d14c08d0023, 0x15fd914c0ea0023, 0x92f15400a0086, 0x12e991541260023]
private def rowsAtPart43 : Array ℕ := #[0x133515c04c0044, 0x8e9b15c05a0023, 0x93116401f0044, 0xae9116404b0024, 0x22e7916415f0023, 0x1c4916c0070046, 0x18e7b16c1830023, 0x8251740280044, 0x99f17404f0044, 0x4e7f17c0220024, 0x231840060107, 0x71918405a0044, 0x584f1840420023, 0x49dd18c01e0023, 0x1bd1d18c0e10024, 0x20e5318c1ff0023, 0xbf51940360044, 0x2d0b519416c0024, 0x58719c0150044, 0x70119c0220044, 0x5371a40150044, 0x18331a40450045, 0x2ce2f1a41330024, 0x47b1ac0390044, 0x10151ac0540044, 0x324fd1ac1420023, 0x686791bc00f0024, 0xb5931c40790023, 0x157ff1c40ae0024, 0x28e131c419b0023, 0x7d1cc0250085, 0x18b1cc0130086]
private def rowsAtPart44 : Array ℕ := #[0x6d11cc01f0044, 0x177f51cc0fa0023, 0x1dd1d40180044, 0x20e0b1d40e10024, 0x23a571d417b0023, 0x209171dc1830023, 0x651e401e0085, 0x168b1e40340045, 0x4b1ec0130085, 0x4ef1ec0220044, 0x8191ec0130045, 0x1adf91ec0b80024, 0x311f400c0107, 0xb91fc01e0085, 0x12df11fc0be0023, 0x294891fc00a0024, 0x9f2040240085, 0x128d2040520044, 0xc1a12040810023, 0x206792041060024, 0x41b20c0220044, 0x5ba520c0070046, 0x1b26b20c0ae0023, 0x277a520c1d50023, 0x352140100085, 0x6892140130045, 0x246652141830023, 0x8721c0150086, 0x77d21c0180044, 0x2de121c02d0023, 0x14dcf21c0d20023, 0xde0b721c00c0025]
private def rowsAtPart45 : Array ℕ := #[0x9492240250044, 0xb652240370044, 0x4dd722404c0023, 0x8df2340360044, 0xadb923c0a90023, 0x1a15b23c0d30024, 0x2128724418a0023, 0x74d24c0150044, 0xeda524c0e70023, 0x10d9b2541060023, 0x18d8b25c0fa0023, 0x47726400f0044, 0x14d872641440023, 0xc726c02a0085, 0x28a526c0150024, 0x16d7d26c1630023, 0xf6a12740630023, 0xbc127c02a0045, 0x175b27c0100023, 0x2f24127c19e0023, 0xaf2840250085, 0x2292840130086, 0x2c1012841830023, 0x19c1f28c1120023, 0x24d4f28c0fc0024, 0x28fc128c1680023, 0x6bb1928c00c0025, 0x20d4b2941fe0023, 0x6129c0220085, 0x1ed3d2a40d30024, 0x1fc012a41170023, 0xfc92ac04c0044]
private def rowsAtPart46 : Array ℕ := #[0x1cac12ac0fc0023, 0x7f2b401b0085, 0x12372b40520044, 0x4d472b40310023, 0x1484b2b40f40023, 0x199812b40e10023, 0x23692bc0180023, 0x749f2bc0570023, 0x1ed252bc1360023, 0x2fe4f2bc1830024, 0x672cc0160085, 0x35b2cc00a0045, 0x1a82d2cc11a0023, 0x6d252d40450023, 0xd4812d40750023, 0x12d192d40810024, 0x26a8f2d419b0023, 0x3ad72dc0180023, 0xa3412dc05a0023, 0x20d032dc14a0023, 0xf19f2e40610023, 0x40c12ec0240023, 0xe32d2ec0a90023, 0x30ce32ec1b70023, 0x1cb2f40160086, 0x3e72f401b0044, 0xf812f400c0023, 0x372fc00c0085, 0x13692fc0370044, 0x315f72fc13c0023, 0x80730c0420044, 0xd6931402d0044]
private def rowsAtPart47 : Array ℕ := #[0x11d73140330045, 0xce331c0070024, 0x24cbf31c1720023, 0x2acb931c1810023, 0x7ef3240240044, 0x116d3240450044, 0x9ca532400c0046, 0x4ccf32c04b0023, 0x2341332c11d0024, 0x28cab32c16f0023, 0x12709932c0150024, 0x5693340280044, 0x6cc533406a0023, 0xb6993340130045, 0xccbf3340810023, 0x3b8533c0280023, 0x7d89533c0130024, 0x82934401b0044, 0xfde73440a90023, 0x28c933441170024, 0x55134c01e0045, 0x35d534c0160023, 0xcca734c0c70023, 0x24c8f34c14b0023, 0x161c8d34c0130024, 0x5d3540330085, 0x3873540100044, 0x113d3540340045, 0x282ab3541ab0023, 0x2cb35c0100045, 0x18f135c0130023, 0x10c9335c1050023]
private def rowsAtPart48 : Array ℕ := #[0xa7f3640370044, 0x1cef53640ea0024, 0xb136c0180085, 0x7a736c0610044, 0x107b0536c0100025, 0x27d3740070086, 0x10c7b3740a90023, 0x18c6b37c1810023, 0x22ed737c19f0023, 0x2ac5937c1ae0023, 0x61538401e0044, 0x109f53840b10023, 0x7e138c0360044, 0x9fd38c0520044, 0x16c5d38c09c0024, 0x5093940400044, 0x77739c0370044, 0x10f539c04b0044, 0x2833a40150044, 0x10c4b3a40730024, 0x27d6f3a41420024, 0x3773ac00c0044, 0x2ee9b3ac19c0023, 0x5e53b40130044, 0x2bd5b3b41810023, 0x26b3bc01f0044, 0x15673bc0460044, 0x16c2d3bc0cd0023, 0x25adb3c414b0023, 0xea93cc02a0045, 0x14c1f3cc0bb0023, 0x19e633cc0a60023]
private def rowsAtPart49 : Array ℕ := #[0x2299b3cc1300023, 0x176b3d40360045, 0x104b93d40840024, 0x16c153d40e50023, 0x533dc0150085, 0x8f93dc0150045, 0x12c113dc0a90023, 0x1c71b3dc0fa0023, 0x218513dc10f0024, 0x1bac53e40090025, 0x7813ec01e0044, 0xf853ec0340044, 0x1133f40250085, 0x1335b3f40a90023, 0x5faf3fc0400023, 0x1021b3fc08e0023, 0x9854040460044, 0xd0db4040730023, 0x12aed40400f0045, 0x135540c0570044, 0xcbe740c0730023, 0x1e47340c1420023, 0x5854140100044, 0x118b4140520044, 0x1b3334140dc0024, 0x3d1b41c0220023, 0xabd941c0610023, 0x4794240250044, 0xbdb42400c0023, 0xff7d4240be0023, 0x8bcb42c04f0023, 0x1a45742c00a0024]
private def rowsAtPart50 : Array ℕ := #[0xe29943405b0023, 0x1cbaf4341210023, 0xe314440400044, 0x3a7d44401e0024, 0x8bb34440880023, 0x12e1f4440c90023, 0x6144c0100085, 0x93d44c0750044, 0x14e1544c0a90024, 0x1f08144c14a0023, 0x241b744c1ad0023, 0x306f144c1360023, 0x4494540150044, 0x1eb8d4541350023, 0x6b745c00c0045, 0xf2745c0360045, 0x9a5f45c0730023, 0xeb9545c0e50023, 0x14b8f45c08e0024, 0x12014640390044, 0x72546c01b0044, 0x69f4740540044, 0x11e1d47400a0046, 0x14b774741420023, 0x3c747c00f0044, 0x6f147c01f0044, 0x90d47c0100045, 0x5934840130044, 0x1ab5948c19f0023, 0x19349400c0044, 0x35414940280023, 0x40149c0330044]
private def rowsAtPart51 : Array ℕ := #[0x26cf49c0100023, 0x1eb4549c1dd0023, 0x2b594a40130024, 0x9eb4ac0340044, 0xdb94bc0180045, 0x180f4bc04c0044, 0x1777b4bc1170023, 0x1463b4c40d90023, 0x2eb0d4c41a40023, 0xb334cc0780044, 0x17db4cc0370045, 0x2089d4cc15a0023, 0x574d40160085, 0x9694d40160045, 0xda14d40640044, 0x8ad4dc02a0044, 0x1ebb4f40100024, 0xe4974f400f0045, 0x3a14fc01b0044, 0x8fe74fc0600023, 0x1eae54fc0d20024, 0x1d75040070045, 0xf8d5040330044, 0x152495040e10023, 0x245eb5041260024, 0xaeb5140750044, 0xd8955140570023, 0x18ad35140a90024, 0x24ac751414a0023, 0x2aac15141ad0023, 0x14bb51c0240045, 0x8655240450044]
private def rowsAtPart52 : Array ℕ := #[0xdab5240400044, 0x180eb52411e0023, 0xad3f52c0810023, 0x10553401b0085, 0x2ac953402a0023, 0x20aab5341260023, 0x63153c0130045, 0x84d53c0180045, 0x171153c0280045, 0x1df54401b0086, 0xabb5440730044, 0xcaaf5440570024, 0x8aab54c0870023, 0xf975540570045, 0xaaa15540a60023, 0xaa355c0720044, 0x11bcd55c0d30023, 0x695640180085, 0x5af56402a0044, 0x48215640360023, 0x1aa815640f00023, 0x34a5f56c1680024, 0x17baf5740c00024, 0x18a735740de0023, 0x1ccb57c00c0023, 0xa80357c0700023, 0x14a6f57c1410023, 0x28f4757c14b0024, 0x6d58400f0085, 0x80558402d0045, 0xe5958404b0044, 0x31158c0130044]
private def rowsAtPart53 : Array ℕ := #[0xa7358c0700044, 0x22cc758c1720023, 0x57f59401f0045, 0xb6af5940880023, 0x1aa5159419e0023, 0x241235940e70023, 0x5d159c0280044, 0xf4f59c0450044, 0x13bd59c0420044, 0x1e1359c0340045, 0x2f7eb59c1300023, 0x55a400f0106, 0xbbb5ac0370044, 0xee55ac02d0045, 0x116915ac08d0024, 0x20a335ac1fb0023, 0x2e15bc0180044, 0xb4115bc0780023, 0x111f5c40400044, 0x2a395c401b0023, 0xea2d5c40840023, 0x7bd5cc0390044, 0x37855d40060046, 0xca1f5d40720023, 0x435e40250085, 0xaa115e40600023, 0xb1735e405a0024, 0x1dd09d5e40130024, 0x11755ec0540044, 0x17c95ec00a0023, 0x1c50b5ec0e50024, 0x51f5f400f0045]
private def rowsAtPart54 : Array ℕ := #[0x9575f40310044, 0x193cb5f412c0023, 0x2b5fc0180085, 0x10695fc0340044, 0x25155fc0400045, 0x109f35fc0720024, 0x185595fc09c0023, 0x23c216040e50023, 0x47bfd60400a0025, 0x7c560c00a0086, 0x5596140180044, 0xed761405a0044, 0x49e761402a0023, 0x2b60f61417d0023, 0x49d536140100024, 0x9e361c06a0044, 0x29d96240180023, 0x89d36240570023, 0x2538f6241470023, 0xca362c0310044, 0x12ead62c0e10023, 0x2224f62c12c0023, 0x9cb63400a0023, 0x4d763c0280044, 0x128d63c0420045, 0xcc2d63c0880023, 0xea5763c00c0045, 0x1908f63c00a0046, 0x1bfcf63c0f60023, 0x3299163c15a0024, 0x41b64400f0045, 0x2c32964400a0024]
private def rowsAtPart55 : Array ℕ := #[0x83964c01f0044, 0xbcf64c0240044, 0x15d4f64c0c00023, 0x250f164c18a0023, 0x876540280085, 0x1014f96540180024, 0x72d65c05b0044, 0x19d3b65c1330023, 0xbf66401f0085, 0x7d166c0180044, 0x984f66c0540023, 0x1805766c09a0023, 0x321ff66c1950024, 0x15d967400f0023, 0x670f6740390023, 0x567c0150106, 0x7167c00c0085, 0x35cf67c01e0023, 0x1297167c1210023, 0x2ede767c12c0023, 0x721af67c0100024, 0xe96d6840930023, 0x3d368c00c0044, 0xfd968c02d0044, 0x1695d68c15f0023, 0x95b169404c0024, 0x1381d6940e80023, 0x3f69c0130085, 0x2fd69c00f0044, 0xbd969c0570044, 0x647169c04b0023, 0x2deb6a400a0045]
private def rowsAtPart56 : Array ℕ := #[0x1c93f6a41bc0023, 0x1f16ac0060045, 0x9536ac0640044, 0xddd6b40370044, 0x11a96b40420044, 0x149376b408d0024, 0x7db6bc0250044, 0x18bb6bc0390045, 0x27a576bc1d70023, 0x5f6c40180085, 0x93b6c40630044, 0xa496c40180045, 0x16f16c404b0044, 0x129296c40bb0023, 0x841b6cc00a0045, 0xd2ff6cc09d0023, 0xe9256cc0640024, 0xf916d404c0044, 0x57eb6d400f0045, 0xc48d6d404f0023, 0x13af6dc0460045, 0x53d6e40130045, 0x2321d6e40e10023, 0x9a60b6e40100024, 0x90b6f40610044, 0x2df56f401f0023, 0x137a1d6f40100025, 0x11117040420044, 0x6de17040520023, 0x1b2b97041210023, 0x8f370c0600044, 0xbe770c0280044]
private def rowsAtPart57 : Array ℕ := #[0x1f2a57140fc0024, 0xb4972c0330044, 0x1b01b72c1410023, 0x8c373c0090023, 0x541173c00a0045, 0x2489f73c0fa0024, 0x2e3a973c1960023, 0x28b97440280023, 0x1bec77441290023, 0x2b26974417b0023, 0x1cf74c0100086, 0xeb1b74c0060025, 0x18d8774c0c90024, 0x7e7db74c00c0024, 0xa410774c00f0024, 0xc2a6774c0100024, 0x3b7540150085, 0x14afd7640f60023, 0x1ed6976410f0023, 0xc88776c0c30023, 0x1bc2976c0f40023, 0x757740060086, 0x18ae97740d90023, 0x3f177c0100044, 0x60d77c0250044, 0x159a977c0be0023, 0x87b78405b0044, 0x11f97840540044, 0x1e85d7841330023, 0x9378c0180085, 0x38778c02d0044, 0xf72978c0880023]
private def rowsAtPart58 : Array ℕ := #[0x23c0178c1210024, 0xaf7940060086, 0x3d979400c0045, 0x86379c05a0044, 0x685d79c0420023, 0x94a979c0520023, 0x1884b79c17d0023, 0x457a40100085, 0x1f57a400a0044, 0x63697a40370023, 0x1a8417a419c0023, 0x2083b7a41470023, 0x521f7b40370023, 0x68457b402d0024, 0xba897b404b0023, 0x1e82d7b41da0023, 0x637bc0060086, 0xc34b7bc0630024, 0x114817bc0b80023, 0x208237bc1f90023, 0x3fb7cc0130044, 0x299457cc1ba0023, 0x2dee17cc1260023, 0x33f7d401b0044, 0xcbd7d40570044, 0x80c17d40600023, 0x2f057dc0060046, 0xa8197dc06a0023, 0x177e40060107, 0x81b7e40570044, 0x247f77e416f0023, 0x107fb17e40150024]
private def rowsAtPart59 : Array ℕ := #[0x14df7ec0420044, 0x112f7f404c0044, 0x296a77f41ec0023, 0xc7f77fc07e0023, 0x1208f7fc0c00023, 0x171c57fc0bb0024, 0x1958040070086, 0x1e2f18041410023, 0x267d58041830023, 0x100980c04b0044, 0x1ba380c0150023, 0x7eb8140070045, 0xd318140450044, 0xa34781c00f0045, 0x8b8240130085, 0x78182401b0045, 0x1c7bf8240c30024, 0x582c00a0106, 0x7d382c0540044, 0xd6b8340340044, 0x10ca78340880024, 0x10e783c0330045, 0x107b383c0a60023, 0x167ad83c09a0024, 0x598440310085, 0x2a7918441ab0023, 0x118b84c04f0044, 0xe118540280044, 0x47a78540460023, 0x4185c0240085, 0x7a385c0520044, 0x2a01785c1f30023]
private def rowsAtPart60 : Array ℕ := #[0xc2d8640360044, 0x87938640840023, 0x1cc6b8641560023, 0x15418740400045, 0x764987404f0023, 0xe77587c0e10023, 0x477788401f0024, 0x1fb0d8841510023, 0x2875388416c0023, 0x55788c0150044, 0x1fa8788c0090024, 0xe198940420044, 0x12bd8940460044, 0x2674589415a0023, 0xb589c0090086, 0x75b8a404f0044, 0x426b8a40220024, 0x21e158a40d90023, 0x818ac0090107, 0x2678ac00f0044, 0x141f8ac0390044, 0x188d8ac0460045, 0x1a7398ac19b0023, 0x2c7278ac1300024, 0x2b98b40130044, 0x82578b40570023, 0x1c72f8b41ba0023, 0x227298b41360023, 0x101f8bc0360044, 0x17158bc0520045, 0x144b98bc0d80023, 0x1872b8bc0f60023]
private def rowsAtPart61 : Array ℕ := #[0x338c400c0085, 0x8a38c401f0045, 0x12218c40370044, 0x4d9d8c40070046, 0x59a938c40090025, 0x184a58cc0060025, 0x227118cc2170023, 0x2c97d8cc1da0023, 0x1022f8d40c00023, 0x1e70d8d41120023, 0x7f4638d400c0025, 0xbd8dc0280085, 0x207038dc0de0024, 0x1b18e400f0086, 0xd818e40420044, 0x7138ec04c0044, 0x2047d8ec1050024, 0x21f8f40100044, 0x558fc01e0085, 0x10278fc0400044, 0x1c6e78fc11e0023, 0x6fb90404b0044, 0xa2590401f0044, 0xab839040450023, 0x170bd9041120023, 0x186e39040dc0023, 0x8d90c01e0085, 0x11d990c0450044, 0x9d1190c0750023, 0x1624b90c08e0023, 0x1f91d90c00a0024, 0x79140150106]
private def rowsAtPart62 : Array ℕ := #[0x46e791402d0023, 0x9d791c0250044, 0xc2991c0390044, 0x759240070086, 0x6279240130044, 0xe6cd9240630024, 0x146c79240b80023, 0x19f5f9240d20024, 0xd3992c02a0044, 0x126b99340a60023, 0x10b9f93c0c70023, 0x15cd593c0e80023, 0x22994400a0044, 0x37f394402a0023, 0x804d9440070046, 0x5f94c00f0086, 0x404994c00a0045, 0x3667d94c1740024, 0x4595400f0085, 0x62d9540150044, 0x92195404b0044, 0xb3d9540250044, 0x42d95c01f0044, 0xc9d95c0420044, 0x469f95c0450023, 0x13a4195c09f0024, 0x2268195c15a0023, 0x66959640640023, 0xc68f9640700023, 0xeea396400f0045, 0x3066b96414b0024, 0x90996c0370044]
private def rowsAtPart63 : Array ℕ := #[0x4159740340044, 0x21597c01e0086, 0x68397c0460044, 0x168e397c0f00023, 0x867398404c0023, 0xf9798c0450044, 0x1066398c0ff0023, 0x2cad998c11e0023, 0x66b9940450044, 0x1265999411e0023, 0x30d9d9941ad0023, 0x17799c0130044, 0x3e59a40180044, 0x12a99a40540044, 0x46579a40280023, 0x945c79a40130024, 0x6b9ac01b0085, 0xb999ac01b0045, 0x41639ac0310023, 0x1863b9ac17b0023, 0x1067c39ac0130024, 0x26499b40160023, 0xe63d9b40090024, 0x2489d9b41410023, 0xa39bc0250085, 0x1b19bc00c0044, 0xb2f9bc0360044, 0x1c6279bc1b90023, 0x2175d9bc1260023, 0x2861b9bc1960023, 0xf59c400c0086, 0x399cc00c0085]
private def rowsAtPart64 : Array ℕ := #[0x79b9cc0280044, 0x70059cc0390024, 0x1b4dd9cc0f00023, 0xb179d405b0044, 0x3b9dc00a0085, 0x6239dc0420044, 0x126119dc07e0024, 0x245ff9dc2350023, 0xad7bf9dc00f0024, 0x1211d9e409f0023, 0x39d9ec01e0044, 0xefdd9ec0840023, 0xd6d9f404b0045, 0xc5ff9f40070025, 0x20f0f9f40d30023, 0x5c1da040330023, 0x1f22ba041720023, 0x24361a041810023, 0x3a5c1a0418f0024, 0x5f3a0c0400044, 0x2adda0c0180023, 0x145d7a140cd0023, 0x1231a1c0340045, 0x2c5a7a2c18f0023, 0x355a340130045, 0xeefa340310044, 0xcaaba340870023, 0x165b5a340e10023, 0x47a3c00a0085, 0xe33a3c0370044, 0x2a599a3c17d0023, 0xf93a4404b0044]
private def rowsAtPart65 : Array ℕ := #[0x121a4c0070086, 0x33da4c0100044, 0x118909a4c0100024, 0x3665a5400a0045, 0x2e091a541740024, 0x5dd37a5400a0025, 0xa35a5c01f0045, 0x25a1a5c0250023, 0x15345a5c0880023, 0xa87a640400044, 0x4da6c0100085, 0x658da6c0630023, 0x2456fa6c1470023, 0x2c0d5a6c11a0023, 0x1257a740340044, 0x127efa740dc0023, 0x3779da741630023, 0xea7a7c0640044, 0x22561a7c1350023, 0x35a840130085, 0xc56fa840c00023, 0x2571a8c0180023, 0x27b73a8c1410024, 0x61fa940180044, 0xa57a9404c0044, 0x1c54fa9411d0023, 0xe9239a940130024, 0xf5a9c0060086, 0x12551a9c11d0023, 0x14547aa413c0023, 0x8c5aac00c0086, 0x2065aac0160023]
private def rowsAtPart66 : Array ℕ := #[0xc2d1aac0090024, 0x10543aac0700024, 0x139ffaac00f0046, 0x1c537aac0ff0023, 0x5ab40160106, 0x54bab40390044, 0x659ab401e0044, 0x1301ab40540044, 0x895fdab400f0025, 0x7209abc00c0045, 0xff1fbabc00f0025, 0xba1ac40250044, 0xe5fac40390044, 0xa6abac400c0045, 0x309f7ac41ab0023, 0x12e9acc0390045, 0x1865acc0450044, 0x652dacc0400023, 0x1e515acc1d70023, 0x7a1ad40250044, 0xf297fad40100024, 0x451fadc01e0024, 0x1650dadc0c90023, 0x27637adc15a0023, 0x51bae40370044, 0x5db3ae40460023, 0x27aec0160085, 0x5daec00a0085, 0x135aec00f0086, 0x9a5aec0420044, 0x2c73aec01e0023, 0x850baec0540023]
private def rowsAtPart67 : Array ℕ := #[0x1add5aec00c0046, 0x79af40240085, 0xeed5af409f0023, 0x1e277af400c0024, 0x503afc0360044, 0xc65afc05b0044, 0x1743b040460045, 0x17ff7b040d30023, 0x104e3b0c0930023, 0x14eb7b0c0b80023, 0x19fedb0c1350023, 0x707b140250044, 0x11d77b1409d0023, 0xe4d5b1c0810023, 0x264bdb1c1060024, 0x2e9a1b1c00c0024, 0x3c71db1c00f0024, 0x49b240160085, 0x65b2c00f0085, 0x4d3b2c0340044, 0x89b7b2c04c0023, 0xea3b340420044, 0x5877b340310023, 0x264a5b341810023, 0x31b3c00f0085, 0x469b3c0150044, 0x2737b3c0160023, 0x14941b3c0840023, 0x25fb1b3c1330024, 0x4bbb440330044, 0x1673b4404b0044, 0x13acfb440ea0023]
private def rowsAtPart68 : Array ℕ := #[0x20009b440cd0023, 0x10bb4c0240085, 0x84abb4c04b0023, 0x1a499b4c0b40024, 0x13086fb4c0160024, 0x28483b541950023, 0x36d99b5415f0023, 0x6bb5c0160085, 0x287b5c0090086, 0x649db5c0390023, 0x145bb6404c0044, 0x2499b640240023, 0x14487b6408b0024, 0xe6fbb6c0750024, 0x48bb740310044, 0x17bdb7404b0044, 0x106f1b740af0023, 0x1a95db7413c0023, 0x915b7c01e0044, 0x2481b7c0150023, 0x847bb7c0810023, 0xd5b1b7c09f0023, 0x1c953b7c1300023, 0x5b8c0100106, 0xbd5b8c0220045, 0x12461b8c0b80023, 0x8db940160086, 0x6e1b9402a0044, 0x8fdb940280044, 0x1137b940540044, 0x8463b940390024, 0xe45db940de0023]
private def rowsAtPart69 : Array ℕ := #[0x81ddba40420024, 0x8d77ba40390023, 0x66863ba400c0024, 0x75bac0180085, 0x2451bac0100024, 0x509dbac0360023, 0x19575bac0cd0024, 0x7093bb40540023, 0x16435bb415a0023, 0x2e41dbb41d10023, 0x30413bbc14a0024, 0x279bc400c0044, 0x297c3bc41b90023, 0x1c417bcc1b70023, 0x33649bcc0090025, 0x42bbd402d0044, 0x1a51bd404b0045, 0x18413bd40070025, 0x2a401bd41210024, 0xe7bdc0180085, 0xc81bdc02a0044, 0x1cbfbdc00f0024, 0xa81be401e0044, 0xe4dbe40330045, 0x1069be404f0044, 0xdf21be40a60023, 0x13057be409a0024, 0x223f9be42140023, 0x183fbbec0f40023, 0x99bf40090086, 0x876b7bf400c0024, 0xa69bfc0330044]
private def rowsAtPart70 : Array ℕ := #[0x81c0c0130085, 0x885c0c0220044, 0x2215bc0c1950023, 0x8d7c140700044, 0x8875c140370023, 0x3e3c1c02a0044, 0x7a03c1c05b0023, 0x183cbc1c0a60024, 0x1f605c240c90023, 0x1021c2c05a0045, 0x68b9c2c0460023, 0x2accdc2c1120023, 0x2f269c2c17d0024, 0xcd831c2c00f0024, 0x3cbc340070045, 0x12b1bc340c70023, 0x1bc3c0070107, 0x639c3c04f0044, 0xd9bc3c04c0045, 0x1bc3dc4414a0023, 0x3b3c4c0280044, 0xb333c4c00c0045, 0xc3a7c4c0540024, 0x1e395c4c1300023, 0xd83c540520044, 0x14e5c540100023, 0x661bc540340024, 0x673c5c0220044, 0xcc7c5c02a0044, 0x28d4bc6414a0024, 0x609c6c0220045, 0x20373c6c1440023]
private def rowsAtPart71 : Array ℕ := #[0x7c7401e0106, 0x28fc7400a0044, 0x877c7400f0045, 0x4387c740420023, 0x22acbc7419c0023, 0x8fc7c0150085, 0x637dc7c0610023, 0x1571fc7c0ff0023, 0x9c8401b0106, 0x5f1c840310044, 0xf6fc840370045, 0x2bbedc841d10023, 0x85fc8c0330044, 0x1723c8c0420045, 0xa369c8c09f0023, 0x13a3bc8c07e0023, 0x2e345c8c13c0024, 0x77c9401e0085, 0x36bc940250044, 0xacdc940130045, 0xce9c9401e0045, 0x169dc940400044, 0xc35fc940be0023, 0x1f103c940c70023, 0x93c9c01e0085, 0x6e7c9c01b0044, 0x102fc9c04f0044, 0x2282dc9c1170024, 0x1034bca40fc0023, 0x353cac0240044, 0x1c5adcac1510023, 0x2432fcac16c0023]
private def rowsAtPart72 : Array ℕ := #[0x7ddcb40180045, 0xe9dcb40310044, 0x1017cb40330044, 0xf201cb40b40023, 0xc67cbc0370044, 0x22321cbc0ea0024, 0x18323cc41780023, 0x11eb39ccc0100024, 0xf79cd401b0045, 0x323cdc0220044, 0xbffcdc02d0044, 0x1e305cdc1d50023, 0x2d6a7cdc16f0024, 0x4bce400c0086, 0x1608fce41060023, 0xc37cec0250045, 0x222f1cec2130023, 0x11cfcf401f0045, 0x7e71cf40330023, 0x242e7cf42320023, 0x579cfc0100045, 0x795cfc0340044, 0x10a9d0c0420044, 0x1625d0c0460044, 0x15df1d0c0b10024, 0xc771d140100045, 0x27189d1413c0024, 0x7cfd1c0630044, 0x1369d1c04b0044, 0xa2d9d1c0460024, 0xfb71d1c0bb0023, 0x60ba7d1c00c0024]
private def rowsAtPart73 : Array ℕ := #[0x2dbd2401f0044, 0x27c5d2401e0023, 0x3d2c00f0106, 0x2c2a7d2c1bc0023, 0xae1d340390044, 0x15b53d340e70023, 0x5d3c0090106, 0xa7d3c0220085, 0x1b5d3c0150086, 0x2c3d3c01e0044, 0x1079d3c0360044, 0x21db5d3c1680023, 0x26eebd3c1560023, 0x531d440420044, 0x13f5d440390045, 0xf8d3d4407e0024, 0x92cb5d4400f0024, 0x3dd4c0220085, 0x4abd4c0100044, 0xf01d4c05b0044, 0x130183d4c0180024, 0x9653d540700023, 0x1db2bd541050023, 0xabd5c00a0086, 0x1a9ebd5c0ea0023, 0x25d640150085, 0xc7d6401b0085, 0x319d6400c0044, 0x796fd640310023, 0x18b9d6c00a0045, 0x1476bd6c0b40023, 0x2289d740220023]
private def rowsAtPart74 : Array ℕ := #[0x1e6ffd740c30023, 0x26265d741050024, 0x93b5d7c04b0024, 0xe4ebd7c07e0023, 0x1d88dd7c15f0023, 0x27bd8401b0044, 0x1bcbd840400045, 0x6275d840600023, 0xb3abd840630023, 0x13d387d840150024, 0x7bd8c01f0085, 0xb1d8c0240085, 0x4e9d8c0180044, 0xd59d8c01f0045, 0x14bbd8c0520044, 0x3135d8c0250023, 0x20253d8c0dc0024, 0xb8fd9404f0044, 0x1945d9404c0045, 0x1d7dd940330045, 0x512bd9402d0023, 0x5dfda401f0044, 0xe24dda40dc0023, 0x157dac00c0086, 0x2e225dac19f0023, 0x24bdb40070045, 0x1fd3db40370045, 0x2e97db40180024, 0x12239db411a0023, 0x2241dbc0160023, 0x235d1dbc1780023, 0xb9dcc01b0085]
private def rowsAtPart75 : Array ℕ := #[0x233dcc0180044, 0x341dcc00c0045, 0x2a209dcc17b0023, 0x69dd40250085, 0x6bddd401b0044, 0xe21ddd40610024, 0x1a211dd41960023, 0x421fddc02a0023, 0x12b35ddc0780023, 0xfd1de40460044, 0x10dfde404c0044, 0xbd1bdec07e0023, 0x10e51dec0c90023, 0x201f3dec1f30023, 0x871df401b0044, 0x16c9df40450044, 0xdd11df40700024, 0x17f7ddf40ff0023, 0x34f8ddf41530023, 0x203dfc0160044, 0x361cddfc1720024, 0x68de0402d0044, 0xbd3e040610044, 0xec7e0402a0044, 0x21f9e0400f0024, 0xec43e040100045, 0x221d1e0c1330023, 0x1ebe140150044, 0x94de1402d0044, 0x12cbe140390044, 0x459e1c0240044, 0x142be1c0420044]
private def rowsAtPart76 : Array ℕ := #[0x81dbe1c0520023, 0x201c3e1c1210023, 0x7e2400c0106, 0xa933e2407e0023, 0xc5e2c0280085, 0x77f3e2c0060025, 0x1e1b5e2c10f0023, 0xecde3402d0044, 0x15f9e340520044, 0x5be3c0150085, 0x29f23e3c1530024, 0xbe440150106, 0x1bbe440130044, 0x6f6be4402d0023, 0xfb081e440100024, 0x697e5401e0044, 0x28183e540070025, 0x4415e5c0330023, 0x1818be5c0d90023, 0x2cdc5e5c18a0023, 0x1f5e640180086, 0x12d5e6400a0024, 0x29c85e6416f0023, 0x34a8be641510023, 0x463e6c0100045, 0xd537e6c08e0023, 0x1617de6c0c70023, 0x6d1e740150044, 0x104fe7405b0045, 0x19799e7410f0023, 0xcfe7c02a0085, 0xa4de7c0360044]
private def rowsAtPart77 : Array ℕ := #[0xb5be7c0450044, 0xe175e7c08e0023, 0x1416fe7c00a0024, 0x208c5e7c11e0023, 0x4177e840400023, 0x173e8c0100044, 0x1a645e8c0e80023, 0x8163e9407e0023, 0x17505e940cd0023, 0x10d40fe9400f0025, 0x64fe9c0340044, 0xdb1e9c0420044, 0x6505e9c00a0045, 0xa159e9c09d0023, 0x15bea400f0044, 0x7afea401e0044, 0x8bdea40310045, 0x1ee3ea40150023, 0x104cfea40100045, 0xd5eac01f0085, 0xe1feac0450044, 0xb005eb40610023, 0x1013beb40fa0023, 0x1a3a7eb41170023, 0x1f4ddeb41740023, 0x2e87feb41780024, 0xd13ebc0310044, 0x613debc02a0024, 0x7ec5ebc0460023, 0x3b1ec40150045, 0x1c45ecc0100023, 0xa129ecc05b0023]
private def rowsAtPart78 : Array ℕ := #[0x28ec1ecc1060023, 0x39edc0070107, 0x1a109edc1950023, 0x2636bee41c60023, 0x113eec00c0044, 0x10e5eec04f0044, 0x610deec0370023, 0x18fbfeec1290023, 0x7efc0160106, 0x3defc00f0107, 0x80befc0030087, 0x8e3efc01e0044, 0x40ffefc0250023, 0x160edefc0de0023, 0x280dbefc1120024, 0x85df0406a0044, 0x9f0c00f0106, 0x20f1f0c0130023, 0x751f140240044, 0x14b939f140100024, 0x10aabf1c0870024, 0x1fe4df1c17b0023, 0x1215f240570044, 0x36fff240250023, 0x12aa1f240de0023, 0x21e43f241120024, 0x79f2c0130086, 0xf961f2c0a60023, 0x11c2ff2c0720023, 0x1c0b7f2c0c00024, 0xe81f340630044, 0x1d2f7f340bb0023]
private def rowsAtPart79 : Array ℕ := #[0x14f1f3c0460044, 0x1a0a9f3c1060023, 0x42df440100044, 0x9dff4401e0045, 0x321f540280044, 0x12f3f5404b0044, 0x20a9f540150023, 0xa58df540540024, 0x1992ff541300023, 0xc583f5c0930023, 0x1c087f5c11a0023, 0x430df6402d0023, 0x3006bf641b00023, 0xa6bf6c01e0045, 0x1056ff6c0ae0023, 0xef5f740460044, 0x1cabf740420045, 0xa081f740450024, 0x2e05df7419e0023, 0x4f1f7c00a0086, 0x28a33f7c1b00023, 0x2f1f840160044, 0x11b5f840090045, 0x235f8c01b0086, 0x6d9f8c0160044, 0x13411f8c0e50023, 0x26a25f8c00a0025, 0x39cbff9400a0024, 0xa3bf9c0540044, 0x1172df9c0700023, 0x20043f9c1420023, 0x32031f9c1560024]
private def rowsAtPart80 : Array ℕ := #[0x1519fa404b0045, 0xa051fa409c0023, 0x13723fa40070025, 0x28033fa41680023, 0x6a7fac0180045, 0xd9dfac0330044, 0xc047fac0bb0023, 0xa23fb40310044, 0xd17fb40400044, 0x26025fb41560023, 0x2c01ffb412d0024, 0x33b85fb414b0023, 0x22021fbc1560023, 0x9b9fc40330044, 0xcef3fc409a0023, 0x24017fc41440023, 0x4c5fcc0100044, 0xcfffcc0250044, 0xeee9fcc0790024, 0x409fd40100044, 0xafffd40250044, 0x16015fd41560023, 0x31619fdc18f0024, 0x891e3fdc0100024, 0x291fe40100044, 0x9f3fe407e0044, 0x4fffec0250044, 0x16edfec0450045, 0x11d8bfec0be0023, 0xbfffff40790023, 0xffffc0250085, 0x69d5ffc04f0023]
def rowsAt (i : ℕ) : ℕ :=
  let j := i/32
  (if j<40 then (if j<20 then (if j<10 then (if j<5 then (if j<2 then (if j<1 then rowsAtPart0 else rowsAtPart1) else (if j<3 then rowsAtPart2 else (if j<4 then rowsAtPart3 else rowsAtPart4))) else (if j<7 then (if j<6 then rowsAtPart5 else rowsAtPart6) else (if j<8 then rowsAtPart7 else (if j<9 then rowsAtPart8 else rowsAtPart9)))) else (if j<15 then (if j<12 then (if j<11 then rowsAtPart10 else rowsAtPart11) else (if j<13 then rowsAtPart12 else (if j<14 then rowsAtPart13 else rowsAtPart14))) else (if j<17 then (if j<16 then rowsAtPart15 else rowsAtPart16) else (if j<18 then rowsAtPart17 else (if j<19 then rowsAtPart18 else rowsAtPart19))))) else (if j<30 then (if j<25 then (if j<22 then (if j<21 then rowsAtPart20 else rowsAtPart21) else (if j<23 then rowsAtPart22 else (if j<24 then rowsAtPart23 else rowsAtPart24))) else (if j<27 then (if j<26 then rowsAtPart25 else rowsAtPart26) else (if j<28 then rowsAtPart27 else (if j<29 then rowsAtPart28 else rowsAtPart29)))) else (if j<35 then (if j<32 then (if j<31 then rowsAtPart30 else rowsAtPart31) else (if j<33 then rowsAtPart32 else (if j<34 then rowsAtPart33 else rowsAtPart34))) else (if j<37 then (if j<36 then rowsAtPart35 else rowsAtPart36) else (if j<38 then rowsAtPart37 else (if j<39 then rowsAtPart38 else rowsAtPart39)))))) else (if j<60 then (if j<50 then (if j<45 then (if j<42 then (if j<41 then rowsAtPart40 else rowsAtPart41) else (if j<43 then rowsAtPart42 else (if j<44 then rowsAtPart43 else rowsAtPart44))) else (if j<47 then (if j<46 then rowsAtPart45 else rowsAtPart46) else (if j<48 then rowsAtPart47 else (if j<49 then rowsAtPart48 else rowsAtPart49)))) else (if j<55 then (if j<52 then (if j<51 then rowsAtPart50 else rowsAtPart51) else (if j<53 then rowsAtPart52 else (if j<54 then rowsAtPart53 else rowsAtPart54))) else (if j<57 then (if j<56 then rowsAtPart55 else rowsAtPart56) else (if j<58 then rowsAtPart57 else (if j<59 then rowsAtPart58 else rowsAtPart59))))) else (if j<70 then (if j<65 then (if j<62 then (if j<61 then rowsAtPart60 else rowsAtPart61) else (if j<63 then rowsAtPart62 else (if j<64 then rowsAtPart63 else rowsAtPart64))) else (if j<67 then (if j<66 then rowsAtPart65 else rowsAtPart66) else (if j<68 then rowsAtPart67 else (if j<69 then rowsAtPart68 else rowsAtPart69)))) else (if j<75 then (if j<72 then (if j<71 then rowsAtPart70 else rowsAtPart71) else (if j<73 then rowsAtPart72 else (if j<74 then rowsAtPart73 else rowsAtPart74))) else (if j<78 then (if j<76 then rowsAtPart75 else (if j<77 then rowsAtPart76 else rowsAtPart77)) else (if j<79 then rowsAtPart78 else (if j<80 then rowsAtPart79 else rowsAtPart80)))))))[i%32]?.getD 0
private def rowsOffsetWordPart0 : Array ℕ := #[0x0, 0x0, 0x0, 0x10000e000a00060000000000000000, 0x2600230022001f001d001c00190016, 0x3700360033002e002c002900280027, 0x4d00490047004600450041003c0039, 0x60005d005b0058005500500050004d, 0x6f006e006a00680067006500630061, 0x8b00890085007f007b007700730070, 0x9b009a00960095009400910090008d, 0xb100ad00aa00a800a700a400a2009d, 0xc900c600c400c000bc00b900b800b3, 0xdc00db00d800d500d200d000ce00cb, 0xf200ef00eb00e700e200e000df00dd, 0x107010300ff00fe00fc00fa00f800f4, 0x11701130110010f010f010d010a0108, 0x12a012901280122011f011e011b0118, 0x13d013b013601350132012f012f012c, 0x151014d014a0146014601450142013e, 0x16a016801670162015e015d01570153, 0x181017e017801740171016f016c016c, 0x1950194018d018c0189018701840183, 0x1af01ab01a901a701a601a1019f019c, 0x1c801c601c201c001bb01b801b501b3, 0x1d601d401d301d301d201d001cf01ca, 0x1e901e701e501e301df01dc01dc01d9, 0x1f901f701f301f101ee01ed01ec01ea, 0x204020301ff01fd01fd01fd01fd01fa, 0x2150211020f020c020b020a02070205, 0x2230221021f021e021b021902160216, 0x23e023902370233022e022c02280226]
private def rowsOffsetWordPart1 : Array ℕ := #[0x2590255024f024c0249024702440241, 0x26b026902680266026502620260025c, 0x27f027e027c027902760274026e026e, 0x29b029802950291028c028702840283, 0x2b502b202b002ad02ac02a802a3029f, 0x2c502c302c202c102bd02bc02bb02b7, 0x2dd02da02d502d202ce02cd02cb02c6, 0x2f102ee02ec02e702e502e402e102de, 0x30903070305030302ff02fc02fa02f6, 0x3170316031403120311030e030e030b, 0x330032e032d032903250321031e0318, 0x34803450341033c033a033703360333, 0x35e035b03580352034f034d034a0348, 0x37703750372036e036603620360035e, 0x3860384038203810380037d037b0378, 0x39f039b039803950392038f038d038a, 0x3b303b003ac03ab03a903a703a303a1, 0x3cd03ca03c503c303c103be03bb03b8, 0x3e103dd03da03d703d403d203d003cd, 0x3fd03f803f603f403f003eb03e803e4, 0x411040f040d04090408040604040400, 0x42504220420041c0417041704150412, 0x43504320430042e042b042a04290428, 0x44204420441043f043e043d043c0439, 0x456045304520451044e044c04470446, 0x46b0468046504630462045e045c045a, 0x487048604840480047f047a04750470, 0x4a0049e049b049804960492048d0489, 0x4bb04b604b304b104ac04aa04a704a3, 0x4d304d204cf04cb04c604c204be04bc, 0x4e304e104e004de04dd04dc04da04d6, 0x4f704f304ef04ee04e904e804e704e4]
private def rowsOffsetWordPart2 : Array ℕ := #[0x5060504050104fe04fc04fa04fa04f9, 0x51b0518051405110510050d050b050a, 0x52e052d052b052705250523051f051c, 0x5400540053d053a0538053405300530, 0x554055305520552054d054805440542, 0x5690567056505620560055e055b0559, 0x57a057a0577057405720570056d056a, 0x58d058c0588058605850582057e057b, 0x5a405a305a305a0059b059805940590, 0x5b105b005ad05ab05aa05a905a705a6, 0x5c605c105bf05bd05bc05bb05b705b4, 0x5db05d805d505d405d105cd05ca05ca, 0x5ef05eb05e705e405e105df05de05de, 0x60706050602060005fd05f905f405f1, 0x6190617061506120610060f060c060a, 0x62e062c062a062906240621061d061c, 0x6420640063e063b0639063606330630, 0x658065506540653064e064c06460642, 0x664066406630662065f065d065c065b, 0x672067006700670066f066c06690667, 0x68606830682067f067e067906790675, 0x698069606950691068f068d068c0689, 0x6b006b006ac06ab06a606a2069f069c, 0x6c206bf06bc06b806b806b606b506b2, 0x6d706d606d306d006cf06ca06c906c7, 0x6ef06ed06e906e806e606e406e006de, 0x7060703070106ff06fb06f906f606f5, 0x71b07180718071507140711070e0709, 0x72307230721072107210720071e071b, 0x73707350733073107310730072a0727, 0x750074c074c074707430741073d073a, 0x76307610760075c075a075707540754]
private def rowsOffsetWordPart3 : Array ℕ := #[0x77507730771076e076d076b07690766, 0x785078307830780077d077b077a0778, 0x79c07980792078f078e078b07890786, 0x7b207b107af07ad07ab07a807a507a0, 0x7ca07c907c807c307c107bf07ba07b5, 0x7e107e007df07db07d607d207cf07cc, 0x7f807f507f007ec07eb07e807e507e4, 0x80f080c080a08090804080307ff07fe, 0x81c081808170817081608150813080f, 0x831082e082a0829082608230820081f, 0x8490844083e083d083b083708350833, 0x8640861085a085808550853084f084b, 0x878087508720871086d086b08680866, 0x892088e088d088a088708850881087d, 0x8aa08a708a308a008a0089a08970897, 0x8bf08bd08bc08b608b308af08ad08ab, 0x8d008ce08c908c808c508c308c008c0, 0x8e508e008de08dd08db08d808d408d3, 0x904090008fd08fc08f808f108ec08e8, 0x9140911090f090d0909090809070906, 0x926092409220920091b091909160916, 0x942093f093d0939093709350931092d, 0x95d09590957095509550951094a0945, 0x973096e096b096909670963095f095f, 0x989098709840982097e097b097a0975, 0x99e099b099809940991098f098f098b, 0x9ba09b509b309ae09aa09a709a509a4, 0x9c809c809c409c309c109c109be09bd, 0x9e009de09da09d609d409d209d009cf, 0x9f309ef09ed09eb09e909e409e409e2, 0xa0c0a070a040a0009fc09fb09f709f5, 0xa1e0a1d0a1a0a180a160a130a100a0d]
private def rowsOffsetWordPart4 : Array ℕ := #[0xa20]
def rowsOffsetWord (i : ℕ) : ℕ :=
  let j := i/32
  (if j<2 then (if j<1 then rowsOffsetWordPart0 else rowsOffsetWordPart1) else (if j<3 then rowsOffsetWordPart2 else (if j<4 then rowsOffsetWordPart3 else rowsOffsetWordPart4)))[i%32]?.getD 0
private def rowsOff (k : ℕ) := (rowsOffsetWord (k/8) >>> (16*(k%8)))%65536
private def rowsSeek (b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 2592
  | fuel+1, i => if rowsAt i/1073741824=b then i else rowsSeek b fuel (i+1)
def rowsIx (b : ℕ) : ℕ :=
  let k := b/2%1024
  rowsSeek b (rowsOff (k+1)-rowsOff k) (rowsOff k)
def rowsOK (i : ℕ) := FourFront.packedCheck (rowsAt i)
def rowsKnown := FourFront.hit rowsAt rowsIx 2592
def baseKnown (d t lo b : ℕ) := rowsKnown d t lo b || prefixKnown d t lo b

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB000 : RowCertificate rowsOK 0 6 :=
  FourFront.compactCert rowsAt 0 6 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB001 : RowCertificate rowsOK 6 7 :=
  FourFront.compactCert rowsAt 6 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB002 : RowCertificate rowsOK 7 29 :=
  FourFront.compactCert rowsAt 7 22 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB003 : RowCertificate rowsOK 29 38 :=
  FourFront.compactCert rowsAt 29 9 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB004 : RowCertificate rowsOK 38 40 :=
  FourFront.compactCert rowsAt 38 2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB005 : RowCertificate rowsOK 40 41 :=
  FourFront.compactCert rowsAt 40 1 (by decide +kernel)
theorem rowsSpan000 : RowSpan rowsOK 0 41 := (RowSpan.join (RowSpan.join rowsB000.checked (RowSpan.join rowsB001.checked rowsB002.checked)) (RowSpan.join rowsB003.checked (RowSpan.join rowsB004.checked rowsB005.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB006 : RowCertificate rowsOK 41 47 :=
  FourFront.compactCert rowsAt 41 6 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB007 : RowCertificate rowsOK 47 55 :=
  FourFront.compactCert rowsAt 47 8 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB008 : RowCertificate rowsOK 55 61 :=
  FourFront.compactCert rowsAt 55 6 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB009 : RowCertificate rowsOK 61 65 :=
  FourFront.compactCert rowsAt 61 4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB010 : RowCertificate rowsOK 65 66 :=
  FourFront.compactCert rowsAt 65 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB011 : RowCertificate rowsOK 66 77 :=
  FourFront.compactCert rowsAt 66 11 (by decide +kernel)
theorem rowsSpan001 : RowSpan rowsOK 41 77 := (RowSpan.join (RowSpan.join rowsB006.checked (RowSpan.join rowsB007.checked rowsB008.checked)) (RowSpan.join rowsB009.checked (RowSpan.join rowsB010.checked rowsB011.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB012 : RowCertificate rowsOK 77 93 :=
  FourFront.compactCert rowsAt 77 16 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB013 : RowCertificate rowsOK 93 101 :=
  FourFront.compactCert rowsAt 93 8 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB014 : RowCertificate rowsOK 101 112 :=
  FourFront.compactCert rowsAt 101 11 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB015 : RowCertificate rowsOK 112 119 :=
  FourFront.compactCert rowsAt 112 7 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB016 : RowCertificate rowsOK 119 120 :=
  FourFront.compactCert rowsAt 119 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB017 : RowCertificate rowsOK 120 124 :=
  FourFront.compactCert rowsAt 120 4 (by decide +kernel)
theorem rowsSpan002 : RowSpan rowsOK 77 124 := (RowSpan.join (RowSpan.join rowsB012.checked (RowSpan.join rowsB013.checked rowsB014.checked)) (RowSpan.join rowsB015.checked (RowSpan.join rowsB016.checked rowsB017.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB018 : RowCertificate rowsOK 124 133 :=
  FourFront.compactCert rowsAt 124 9 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB019 : RowCertificate rowsOK 133 143 :=
  FourFront.compactCert rowsAt 133 10 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB020 : RowCertificate rowsOK 143 148 :=
  FourFront.compactCert rowsAt 143 5 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB021 : RowCertificate rowsOK 148 150 :=
  FourFront.compactCert rowsAt 148 2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB022 : RowCertificate rowsOK 150 151 :=
  FourFront.compactCert rowsAt 150 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB023 : RowCertificate rowsOK 151 157 :=
  FourFront.compactCert rowsAt 151 6 (by decide +kernel)
theorem rowsSpan003 : RowSpan rowsOK 124 157 := (RowSpan.join (RowSpan.join rowsB018.checked (RowSpan.join rowsB019.checked rowsB020.checked)) (RowSpan.join rowsB021.checked (RowSpan.join rowsB022.checked rowsB023.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB024 : RowCertificate rowsOK 157 162 :=
  FourFront.compactCert rowsAt 157 5 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB025 : RowCertificate rowsOK 162 188 :=
  FourFront.compactCert rowsAt 162 26 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB026 : RowCertificate rowsOK 188 196 :=
  FourFront.compactCert rowsAt 188 8 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB027 : RowCertificate rowsOK 196 197 :=
  FourFront.compactCert rowsAt 196 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB028 : RowCertificate rowsOK 197 206 :=
  FourFront.compactCert rowsAt 197 9 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB029 : RowCertificate rowsOK 206 207 :=
  FourFront.compactCert rowsAt 206 1 (by decide +kernel)
theorem rowsSpan004 : RowSpan rowsOK 157 207 := (RowSpan.join (RowSpan.join rowsB024.checked (RowSpan.join rowsB025.checked rowsB026.checked)) (RowSpan.join rowsB027.checked (RowSpan.join rowsB028.checked rowsB029.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB030 : RowCertificate rowsOK 207 213 :=
  FourFront.compactCert rowsAt 207 6 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB031 : RowCertificate rowsOK 213 214 :=
  FourFront.compactCert rowsAt 213 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB032 : RowCertificate rowsOK 214 235 :=
  FourFront.compactCert rowsAt 214 21 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB033 : RowCertificate rowsOK 235 255 :=
  FourFront.compactCert rowsAt 235 20 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB034 : RowCertificate rowsOK 255 256 :=
  FourFront.compactCert rowsAt 255 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB035 : RowCertificate rowsOK 256 263 :=
  FourFront.compactCert rowsAt 256 7 (by decide +kernel)
theorem rowsSpan005 : RowSpan rowsOK 207 263 := (RowSpan.join (RowSpan.join rowsB030.checked (RowSpan.join rowsB031.checked rowsB032.checked)) (RowSpan.join rowsB033.checked (RowSpan.join rowsB034.checked rowsB035.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB036 : RowCertificate rowsOK 263 266 :=
  FourFront.compactCert rowsAt 263 3 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB037 : RowCertificate rowsOK 266 272 :=
  FourFront.compactCert rowsAt 266 6 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB038 : RowCertificate rowsOK 272 281 :=
  FourFront.compactCert rowsAt 272 9 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB039 : RowCertificate rowsOK 281 287 :=
  FourFront.compactCert rowsAt 281 6 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB040 : RowCertificate rowsOK 287 308 :=
  FourFront.compactCert rowsAt 287 21 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB041 : RowCertificate rowsOK 308 322 :=
  FourFront.compactCert rowsAt 308 14 (by decide +kernel)
theorem rowsSpan006 : RowSpan rowsOK 263 322 := (RowSpan.join (RowSpan.join rowsB036.checked (RowSpan.join rowsB037.checked rowsB038.checked)) (RowSpan.join rowsB039.checked (RowSpan.join rowsB040.checked rowsB041.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB042 : RowCertificate rowsOK 322 340 :=
  FourFront.compactCert rowsAt 322 18 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB043 : RowCertificate rowsOK 340 346 :=
  FourFront.compactCert rowsAt 340 6 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB044 : RowCertificate rowsOK 346 364 :=
  FourFront.compactCert rowsAt 346 18 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB045 : RowCertificate rowsOK 364 367 :=
  FourFront.compactCert rowsAt 364 3 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB046 : RowCertificate rowsOK 367 370 :=
  FourFront.compactCert rowsAt 367 3 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB047 : RowCertificate rowsOK 370 385 :=
  FourFront.compactCert rowsAt 370 15 (by decide +kernel)
theorem rowsSpan007 : RowSpan rowsOK 322 385 := (RowSpan.join (RowSpan.join rowsB042.checked (RowSpan.join rowsB043.checked rowsB044.checked)) (RowSpan.join rowsB045.checked (RowSpan.join rowsB046.checked rowsB047.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB048 : RowCertificate rowsOK 385 388 :=
  FourFront.compactCert rowsAt 385 3 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB049 : RowCertificate rowsOK 388 396 :=
  FourFront.compactCert rowsAt 388 8 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB050 : RowCertificate rowsOK 396 398 :=
  FourFront.compactCert rowsAt 396 2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB051 : RowCertificate rowsOK 398 399 :=
  FourFront.compactCert rowsAt 398 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB052 : RowCertificate rowsOK 399 418 :=
  FourFront.compactCert rowsAt 399 19 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB053 : RowCertificate rowsOK 418 435 :=
  FourFront.compactCert rowsAt 418 17 (by decide +kernel)
theorem rowsSpan008 : RowSpan rowsOK 385 435 := (RowSpan.join (RowSpan.join rowsB048.checked (RowSpan.join rowsB049.checked rowsB050.checked)) (RowSpan.join rowsB051.checked (RowSpan.join rowsB052.checked rowsB053.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB054 : RowCertificate rowsOK 435 443 :=
  FourFront.compactCert rowsAt 435 8 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB055 : RowCertificate rowsOK 443 450 :=
  FourFront.compactCert rowsAt 443 7 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB056 : RowCertificate rowsOK 450 456 :=
  FourFront.compactCert rowsAt 450 6 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB057 : RowCertificate rowsOK 456 457 :=
  FourFront.compactCert rowsAt 456 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB058 : RowCertificate rowsOK 457 463 :=
  FourFront.compactCert rowsAt 457 6 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB059 : RowCertificate rowsOK 463 468 :=
  FourFront.compactCert rowsAt 463 5 (by decide +kernel)
theorem rowsSpan009 : RowSpan rowsOK 435 468 := (RowSpan.join (RowSpan.join rowsB054.checked (RowSpan.join rowsB055.checked rowsB056.checked)) (RowSpan.join rowsB057.checked (RowSpan.join rowsB058.checked rowsB059.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB060 : RowCertificate rowsOK 468 479 :=
  FourFront.compactCert rowsAt 468 11 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB061 : RowCertificate rowsOK 479 480 :=
  FourFront.compactCert rowsAt 479 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB062 : RowCertificate rowsOK 480 494 :=
  FourFront.compactCert rowsAt 480 14 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB063 : RowCertificate rowsOK 494 503 :=
  FourFront.compactCert rowsAt 494 9 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB064 : RowCertificate rowsOK 503 511 :=
  FourFront.compactCert rowsAt 503 8 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB065 : RowCertificate rowsOK 511 512 :=
  FourFront.compactCert rowsAt 511 1 (by decide +kernel)
theorem rowsSpan010 : RowSpan rowsOK 468 512 := (RowSpan.join (RowSpan.join rowsB060.checked (RowSpan.join rowsB061.checked rowsB062.checked)) (RowSpan.join rowsB063.checked (RowSpan.join rowsB064.checked rowsB065.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB066 : RowCertificate rowsOK 512 516 :=
  FourFront.compactCert rowsAt 512 4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB067 : RowCertificate rowsOK 516 517 :=
  FourFront.compactCert rowsAt 516 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB068 : RowCertificate rowsOK 517 537 :=
  FourFront.compactCert rowsAt 517 20 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB069 : RowCertificate rowsOK 537 547 :=
  FourFront.compactCert rowsAt 537 10 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB070 : RowCertificate rowsOK 547 558 :=
  FourFront.compactCert rowsAt 547 11 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB071 : RowCertificate rowsOK 558 559 :=
  FourFront.compactCert rowsAt 558 1 (by decide +kernel)
theorem rowsSpan011 : RowSpan rowsOK 512 559 := (RowSpan.join (RowSpan.join rowsB066.checked (RowSpan.join rowsB067.checked rowsB068.checked)) (RowSpan.join rowsB069.checked (RowSpan.join rowsB070.checked rowsB071.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB072 : RowCertificate rowsOK 559 563 :=
  FourFront.compactCert rowsAt 559 4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB073 : RowCertificate rowsOK 563 570 :=
  FourFront.compactCert rowsAt 563 7 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB074 : RowCertificate rowsOK 570 585 :=
  FourFront.compactCert rowsAt 570 15 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB075 : RowCertificate rowsOK 585 591 :=
  FourFront.compactCert rowsAt 585 6 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB076 : RowCertificate rowsOK 591 597 :=
  FourFront.compactCert rowsAt 591 6 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB077 : RowCertificate rowsOK 597 598 :=
  FourFront.compactCert rowsAt 597 1 (by decide +kernel)
theorem rowsSpan012 : RowSpan rowsOK 559 598 := (RowSpan.join (RowSpan.join rowsB072.checked (RowSpan.join rowsB073.checked rowsB074.checked)) (RowSpan.join rowsB075.checked (RowSpan.join rowsB076.checked rowsB077.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB078 : RowCertificate rowsOK 598 624 :=
  FourFront.compactCert rowsAt 598 26 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB079 : RowCertificate rowsOK 624 638 :=
  FourFront.compactCert rowsAt 624 14 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB080 : RowCertificate rowsOK 638 647 :=
  FourFront.compactCert rowsAt 638 9 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB081 : RowCertificate rowsOK 647 658 :=
  FourFront.compactCert rowsAt 647 11 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB082 : RowCertificate rowsOK 658 666 :=
  FourFront.compactCert rowsAt 658 8 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB083 : RowCertificate rowsOK 666 676 :=
  FourFront.compactCert rowsAt 666 10 (by decide +kernel)
theorem rowsSpan013 : RowSpan rowsOK 598 676 := (RowSpan.join (RowSpan.join rowsB078.checked (RowSpan.join rowsB079.checked rowsB080.checked)) (RowSpan.join rowsB081.checked (RowSpan.join rowsB082.checked rowsB083.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB084 : RowCertificate rowsOK 676 695 :=
  FourFront.compactCert rowsAt 676 19 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB085 : RowCertificate rowsOK 695 725 :=
  FourFront.compactCert rowsAt 695 30 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB086 : RowCertificate rowsOK 725 733 :=
  FourFront.compactCert rowsAt 725 8 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB087 : RowCertificate rowsOK 733 740 :=
  FourFront.compactCert rowsAt 733 7 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB088 : RowCertificate rowsOK 740 750 :=
  FourFront.compactCert rowsAt 740 10 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB089 : RowCertificate rowsOK 750 751 :=
  FourFront.compactCert rowsAt 750 1 (by decide +kernel)
theorem rowsSpan014 : RowSpan rowsOK 676 751 := (RowSpan.join (RowSpan.join rowsB084.checked (RowSpan.join rowsB085.checked rowsB086.checked)) (RowSpan.join rowsB087.checked (RowSpan.join rowsB088.checked rowsB089.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB090 : RowCertificate rowsOK 751 759 :=
  FourFront.compactCert rowsAt 751 8 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB091 : RowCertificate rowsOK 759 777 :=
  FourFront.compactCert rowsAt 759 18 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB092 : RowCertificate rowsOK 777 779 :=
  FourFront.compactCert rowsAt 777 2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB093 : RowCertificate rowsOK 779 782 :=
  FourFront.compactCert rowsAt 779 3 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB094 : RowCertificate rowsOK 782 792 :=
  FourFront.compactCert rowsAt 782 10 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB095 : RowCertificate rowsOK 792 793 :=
  FourFront.compactCert rowsAt 792 1 (by decide +kernel)
theorem rowsSpan015 : RowSpan rowsOK 751 793 := (RowSpan.join (RowSpan.join rowsB090.checked (RowSpan.join rowsB091.checked rowsB092.checked)) (RowSpan.join rowsB093.checked (RowSpan.join rowsB094.checked rowsB095.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB096 : RowCertificate rowsOK 793 816 :=
  FourFront.compactCert rowsAt 793 23 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB097 : RowCertificate rowsOK 816 826 :=
  FourFront.compactCert rowsAt 816 10 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB098 : RowCertificate rowsOK 826 828 :=
  FourFront.compactCert rowsAt 826 2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB099 : RowCertificate rowsOK 828 834 :=
  FourFront.compactCert rowsAt 828 6 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB100 : RowCertificate rowsOK 834 842 :=
  FourFront.compactCert rowsAt 834 8 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB101 : RowCertificate rowsOK 842 843 :=
  FourFront.compactCert rowsAt 842 1 (by decide +kernel)
theorem rowsSpan016 : RowSpan rowsOK 793 843 := (RowSpan.join (RowSpan.join rowsB096.checked (RowSpan.join rowsB097.checked rowsB098.checked)) (RowSpan.join rowsB099.checked (RowSpan.join rowsB100.checked rowsB101.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB102 : RowCertificate rowsOK 843 845 :=
  FourFront.compactCert rowsAt 843 2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB103 : RowCertificate rowsOK 845 846 :=
  FourFront.compactCert rowsAt 845 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB104 : RowCertificate rowsOK 846 850 :=
  FourFront.compactCert rowsAt 846 4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB105 : RowCertificate rowsOK 850 851 :=
  FourFront.compactCert rowsAt 850 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB106 : RowCertificate rowsOK 851 860 :=
  FourFront.compactCert rowsAt 851 9 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB107 : RowCertificate rowsOK 860 872 :=
  FourFront.compactCert rowsAt 860 12 (by decide +kernel)
theorem rowsSpan017 : RowSpan rowsOK 843 872 := (RowSpan.join (RowSpan.join rowsB102.checked (RowSpan.join rowsB103.checked rowsB104.checked)) (RowSpan.join rowsB105.checked (RowSpan.join rowsB106.checked rowsB107.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB108 : RowCertificate rowsOK 872 888 :=
  FourFront.compactCert rowsAt 872 16 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB109 : RowCertificate rowsOK 888 891 :=
  FourFront.compactCert rowsAt 888 3 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB110 : RowCertificate rowsOK 891 893 :=
  FourFront.compactCert rowsAt 891 2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB111 : RowCertificate rowsOK 893 897 :=
  FourFront.compactCert rowsAt 893 4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB112 : RowCertificate rowsOK 897 906 :=
  FourFront.compactCert rowsAt 897 9 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB113 : RowCertificate rowsOK 906 912 :=
  FourFront.compactCert rowsAt 906 6 (by decide +kernel)
theorem rowsSpan018 : RowSpan rowsOK 872 912 := (RowSpan.join (RowSpan.join rowsB108.checked (RowSpan.join rowsB109.checked rowsB110.checked)) (RowSpan.join rowsB111.checked (RowSpan.join rowsB112.checked rowsB113.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB114 : RowCertificate rowsOK 912 931 :=
  FourFront.compactCert rowsAt 912 19 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB115 : RowCertificate rowsOK 931 941 :=
  FourFront.compactCert rowsAt 931 10 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB116 : RowCertificate rowsOK 941 948 :=
  FourFront.compactCert rowsAt 941 7 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB117 : RowCertificate rowsOK 948 952 :=
  FourFront.compactCert rowsAt 948 4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB118 : RowCertificate rowsOK 952 970 :=
  FourFront.compactCert rowsAt 952 18 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB119 : RowCertificate rowsOK 970 978 :=
  FourFront.compactCert rowsAt 970 8 (by decide +kernel)
theorem rowsSpan019 : RowSpan rowsOK 912 978 := (RowSpan.join (RowSpan.join rowsB114.checked (RowSpan.join rowsB115.checked rowsB116.checked)) (RowSpan.join rowsB117.checked (RowSpan.join rowsB118.checked rowsB119.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB120 : RowCertificate rowsOK 978 987 :=
  FourFront.compactCert rowsAt 978 9 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB121 : RowCertificate rowsOK 987 1003 :=
  FourFront.compactCert rowsAt 987 16 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB122 : RowCertificate rowsOK 1003 1016 :=
  FourFront.compactCert rowsAt 1003 13 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB123 : RowCertificate rowsOK 1016 1034 :=
  FourFront.compactCert rowsAt 1016 18 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB124 : RowCertificate rowsOK 1034 1037 :=
  FourFront.compactCert rowsAt 1034 3 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB125 : RowCertificate rowsOK 1037 1038 :=
  FourFront.compactCert rowsAt 1037 1 (by decide +kernel)
theorem rowsSpan020 : RowSpan rowsOK 978 1038 := (RowSpan.join (RowSpan.join rowsB120.checked (RowSpan.join rowsB121.checked rowsB122.checked)) (RowSpan.join rowsB123.checked (RowSpan.join rowsB124.checked rowsB125.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB126 : RowCertificate rowsOK 1038 1048 :=
  FourFront.compactCert rowsAt 1038 10 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB127 : RowCertificate rowsOK 1048 1049 :=
  FourFront.compactCert rowsAt 1048 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB128 : RowCertificate rowsOK 1049 1061 :=
  FourFront.compactCert rowsAt 1049 12 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB129 : RowCertificate rowsOK 1061 1066 :=
  FourFront.compactCert rowsAt 1061 5 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB130 : RowCertificate rowsOK 1066 1072 :=
  FourFront.compactCert rowsAt 1066 6 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB131 : RowCertificate rowsOK 1072 1078 :=
  FourFront.compactCert rowsAt 1072 6 (by decide +kernel)
theorem rowsSpan021 : RowSpan rowsOK 1038 1078 := (RowSpan.join (RowSpan.join rowsB126.checked (RowSpan.join rowsB127.checked rowsB128.checked)) (RowSpan.join rowsB129.checked (RowSpan.join rowsB130.checked rowsB131.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB132 : RowCertificate rowsOK 1078 1095 :=
  FourFront.compactCert rowsAt 1078 17 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB133 : RowCertificate rowsOK 1095 1096 :=
  FourFront.compactCert rowsAt 1095 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB134 : RowCertificate rowsOK 1096 1097 :=
  FourFront.compactCert rowsAt 1096 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB135 : RowCertificate rowsOK 1097 1111 :=
  FourFront.compactCert rowsAt 1097 14 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB136 : RowCertificate rowsOK 1111 1114 :=
  FourFront.compactCert rowsAt 1111 3 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB137 : RowCertificate rowsOK 1114 1115 :=
  FourFront.compactCert rowsAt 1114 1 (by decide +kernel)
theorem rowsSpan022 : RowSpan rowsOK 1078 1115 := (RowSpan.join (RowSpan.join rowsB132.checked (RowSpan.join rowsB133.checked rowsB134.checked)) (RowSpan.join rowsB135.checked (RowSpan.join rowsB136.checked rowsB137.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB138 : RowCertificate rowsOK 1115 1125 :=
  FourFront.compactCert rowsAt 1115 10 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB139 : RowCertificate rowsOK 1125 1137 :=
  FourFront.compactCert rowsAt 1125 12 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB140 : RowCertificate rowsOK 1137 1146 :=
  FourFront.compactCert rowsAt 1137 9 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB141 : RowCertificate rowsOK 1146 1153 :=
  FourFront.compactCert rowsAt 1146 7 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB142 : RowCertificate rowsOK 1153 1165 :=
  FourFront.compactCert rowsAt 1153 12 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB143 : RowCertificate rowsOK 1165 1167 :=
  FourFront.compactCert rowsAt 1165 2 (by decide +kernel)
theorem rowsSpan023 : RowSpan rowsOK 1115 1167 := (RowSpan.join (RowSpan.join rowsB138.checked (RowSpan.join rowsB139.checked rowsB140.checked)) (RowSpan.join rowsB141.checked (RowSpan.join rowsB142.checked rowsB143.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB144 : RowCertificate rowsOK 1167 1179 :=
  FourFront.compactCert rowsAt 1167 12 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB145 : RowCertificate rowsOK 1179 1187 :=
  FourFront.compactCert rowsAt 1179 8 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB146 : RowCertificate rowsOK 1187 1188 :=
  FourFront.compactCert rowsAt 1187 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB147 : RowCertificate rowsOK 1188 1201 :=
  FourFront.compactCert rowsAt 1188 13 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB148 : RowCertificate rowsOK 1201 1212 :=
  FourFront.compactCert rowsAt 1201 11 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB149 : RowCertificate rowsOK 1212 1214 :=
  FourFront.compactCert rowsAt 1212 2 (by decide +kernel)
theorem rowsSpan024 : RowSpan rowsOK 1167 1214 := (RowSpan.join (RowSpan.join rowsB144.checked (RowSpan.join rowsB145.checked rowsB146.checked)) (RowSpan.join rowsB147.checked (RowSpan.join rowsB148.checked rowsB149.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB150 : RowCertificate rowsOK 1214 1215 :=
  FourFront.compactCert rowsAt 1214 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB151 : RowCertificate rowsOK 1215 1222 :=
  FourFront.compactCert rowsAt 1215 7 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB152 : RowCertificate rowsOK 1222 1226 :=
  FourFront.compactCert rowsAt 1222 4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB153 : RowCertificate rowsOK 1226 1234 :=
  FourFront.compactCert rowsAt 1226 8 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB154 : RowCertificate rowsOK 1234 1235 :=
  FourFront.compactCert rowsAt 1234 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB155 : RowCertificate rowsOK 1235 1236 :=
  FourFront.compactCert rowsAt 1235 1 (by decide +kernel)
theorem rowsSpan025 : RowSpan rowsOK 1214 1236 := (RowSpan.join (RowSpan.join rowsB150.checked (RowSpan.join rowsB151.checked rowsB152.checked)) (RowSpan.join rowsB153.checked (RowSpan.join rowsB154.checked rowsB155.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB156 : RowCertificate rowsOK 1236 1262 :=
  FourFront.compactCert rowsAt 1236 26 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB157 : RowCertificate rowsOK 1262 1263 :=
  FourFront.compactCert rowsAt 1262 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB158 : RowCertificate rowsOK 1263 1264 :=
  FourFront.compactCert rowsAt 1263 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB159 : RowCertificate rowsOK 1264 1273 :=
  FourFront.compactCert rowsAt 1264 9 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB160 : RowCertificate rowsOK 1273 1274 :=
  FourFront.compactCert rowsAt 1273 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB161 : RowCertificate rowsOK 1274 1281 :=
  FourFront.compactCert rowsAt 1274 7 (by decide +kernel)
theorem rowsSpan026 : RowSpan rowsOK 1236 1281 := (RowSpan.join (RowSpan.join rowsB156.checked (RowSpan.join rowsB157.checked rowsB158.checked)) (RowSpan.join rowsB159.checked (RowSpan.join rowsB160.checked rowsB161.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB162 : RowCertificate rowsOK 1281 1288 :=
  FourFront.compactCert rowsAt 1281 7 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB163 : RowCertificate rowsOK 1288 1300 :=
  FourFront.compactCert rowsAt 1288 12 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB164 : RowCertificate rowsOK 1300 1304 :=
  FourFront.compactCert rowsAt 1300 4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB165 : RowCertificate rowsOK 1304 1308 :=
  FourFront.compactCert rowsAt 1304 4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB166 : RowCertificate rowsOK 1308 1309 :=
  FourFront.compactCert rowsAt 1308 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB167 : RowCertificate rowsOK 1309 1319 :=
  FourFront.compactCert rowsAt 1309 10 (by decide +kernel)
theorem rowsSpan027 : RowSpan rowsOK 1281 1319 := (RowSpan.join (RowSpan.join rowsB162.checked (RowSpan.join rowsB163.checked rowsB164.checked)) (RowSpan.join rowsB165.checked (RowSpan.join rowsB166.checked rowsB167.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB168 : RowCertificate rowsOK 1319 1329 :=
  FourFront.compactCert rowsAt 1319 10 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB169 : RowCertificate rowsOK 1329 1333 :=
  FourFront.compactCert rowsAt 1329 4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB170 : RowCertificate rowsOK 1333 1337 :=
  FourFront.compactCert rowsAt 1333 4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB171 : RowCertificate rowsOK 1337 1338 :=
  FourFront.compactCert rowsAt 1337 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB172 : RowCertificate rowsOK 1338 1349 :=
  FourFront.compactCert rowsAt 1338 11 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB173 : RowCertificate rowsOK 1349 1350 :=
  FourFront.compactCert rowsAt 1349 1 (by decide +kernel)
theorem rowsSpan028 : RowSpan rowsOK 1319 1350 := (RowSpan.join (RowSpan.join rowsB168.checked (RowSpan.join rowsB169.checked rowsB170.checked)) (RowSpan.join rowsB171.checked (RowSpan.join rowsB172.checked rowsB173.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB174 : RowCertificate rowsOK 1350 1358 :=
  FourFront.compactCert rowsAt 1350 8 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB175 : RowCertificate rowsOK 1358 1386 :=
  FourFront.compactCert rowsAt 1358 28 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB176 : RowCertificate rowsOK 1386 1395 :=
  FourFront.compactCert rowsAt 1386 9 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB177 : RowCertificate rowsOK 1395 1410 :=
  FourFront.compactCert rowsAt 1395 15 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB178 : RowCertificate rowsOK 1410 1416 :=
  FourFront.compactCert rowsAt 1410 6 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB179 : RowCertificate rowsOK 1416 1419 :=
  FourFront.compactCert rowsAt 1416 3 (by decide +kernel)
theorem rowsSpan029 : RowSpan rowsOK 1350 1419 := (RowSpan.join (RowSpan.join rowsB174.checked (RowSpan.join rowsB175.checked rowsB176.checked)) (RowSpan.join rowsB177.checked (RowSpan.join rowsB178.checked rowsB179.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB180 : RowCertificate rowsOK 1419 1432 :=
  FourFront.compactCert rowsAt 1419 13 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB181 : RowCertificate rowsOK 1432 1433 :=
  FourFront.compactCert rowsAt 1432 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB182 : RowCertificate rowsOK 1433 1447 :=
  FourFront.compactCert rowsAt 1433 14 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB183 : RowCertificate rowsOK 1447 1458 :=
  FourFront.compactCert rowsAt 1447 11 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB184 : RowCertificate rowsOK 1458 1482 :=
  FourFront.compactCert rowsAt 1458 24 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB185 : RowCertificate rowsOK 1482 1491 :=
  FourFront.compactCert rowsAt 1482 9 (by decide +kernel)
theorem rowsSpan030 : RowSpan rowsOK 1419 1491 := (RowSpan.join (RowSpan.join rowsB180.checked (RowSpan.join rowsB181.checked rowsB182.checked)) (RowSpan.join rowsB183.checked (RowSpan.join rowsB184.checked rowsB185.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB186 : RowCertificate rowsOK 1491 1498 :=
  FourFront.compactCert rowsAt 1491 7 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB187 : RowCertificate rowsOK 1498 1499 :=
  FourFront.compactCert rowsAt 1498 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB188 : RowCertificate rowsOK 1499 1500 :=
  FourFront.compactCert rowsAt 1499 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB189 : RowCertificate rowsOK 1500 1505 :=
  FourFront.compactCert rowsAt 1500 5 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB190 : RowCertificate rowsOK 1505 1506 :=
  FourFront.compactCert rowsAt 1505 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB191 : RowCertificate rowsOK 1506 1530 :=
  FourFront.compactCert rowsAt 1506 24 (by decide +kernel)
theorem rowsSpan031 : RowSpan rowsOK 1491 1530 := (RowSpan.join (RowSpan.join rowsB186.checked (RowSpan.join rowsB187.checked rowsB188.checked)) (RowSpan.join rowsB189.checked (RowSpan.join rowsB190.checked rowsB191.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB192 : RowCertificate rowsOK 1530 1533 :=
  FourFront.compactCert rowsAt 1530 3 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB193 : RowCertificate rowsOK 1533 1534 :=
  FourFront.compactCert rowsAt 1533 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB194 : RowCertificate rowsOK 1534 1548 :=
  FourFront.compactCert rowsAt 1534 14 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB195 : RowCertificate rowsOK 1548 1557 :=
  FourFront.compactCert rowsAt 1548 9 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB196 : RowCertificate rowsOK 1557 1561 :=
  FourFront.compactCert rowsAt 1557 4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB197 : RowCertificate rowsOK 1561 1572 :=
  FourFront.compactCert rowsAt 1561 11 (by decide +kernel)
theorem rowsSpan032 : RowSpan rowsOK 1530 1572 := (RowSpan.join (RowSpan.join rowsB192.checked (RowSpan.join rowsB193.checked rowsB194.checked)) (RowSpan.join rowsB195.checked (RowSpan.join rowsB196.checked rowsB197.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB198 : RowCertificate rowsOK 1572 1590 :=
  FourFront.compactCert rowsAt 1572 18 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB199 : RowCertificate rowsOK 1590 1596 :=
  FourFront.compactCert rowsAt 1590 6 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB200 : RowCertificate rowsOK 1596 1597 :=
  FourFront.compactCert rowsAt 1596 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB201 : RowCertificate rowsOK 1597 1612 :=
  FourFront.compactCert rowsAt 1597 15 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB202 : RowCertificate rowsOK 1612 1624 :=
  FourFront.compactCert rowsAt 1612 12 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB203 : RowCertificate rowsOK 1624 1627 :=
  FourFront.compactCert rowsAt 1624 3 (by decide +kernel)
theorem rowsSpan033 : RowSpan rowsOK 1572 1627 := (RowSpan.join (RowSpan.join rowsB198.checked (RowSpan.join rowsB199.checked rowsB200.checked)) (RowSpan.join rowsB201.checked (RowSpan.join rowsB202.checked rowsB203.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB204 : RowCertificate rowsOK 1627 1629 :=
  FourFront.compactCert rowsAt 1627 2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB205 : RowCertificate rowsOK 1629 1630 :=
  FourFront.compactCert rowsAt 1629 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB206 : RowCertificate rowsOK 1630 1645 :=
  FourFront.compactCert rowsAt 1630 15 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB207 : RowCertificate rowsOK 1645 1653 :=
  FourFront.compactCert rowsAt 1645 8 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB208 : RowCertificate rowsOK 1653 1654 :=
  FourFront.compactCert rowsAt 1653 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB209 : RowCertificate rowsOK 1654 1682 :=
  FourFront.compactCert rowsAt 1654 28 (by decide +kernel)
theorem rowsSpan034 : RowSpan rowsOK 1627 1682 := (RowSpan.join (RowSpan.join rowsB204.checked (RowSpan.join rowsB205.checked rowsB206.checked)) (RowSpan.join rowsB207.checked (RowSpan.join rowsB208.checked rowsB209.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB210 : RowCertificate rowsOK 1682 1692 :=
  FourFront.compactCert rowsAt 1682 10 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB211 : RowCertificate rowsOK 1692 1695 :=
  FourFront.compactCert rowsAt 1692 3 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB212 : RowCertificate rowsOK 1695 1707 :=
  FourFront.compactCert rowsAt 1695 12 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB213 : RowCertificate rowsOK 1707 1712 :=
  FourFront.compactCert rowsAt 1707 5 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB214 : RowCertificate rowsOK 1712 1725 :=
  FourFront.compactCert rowsAt 1712 13 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB215 : RowCertificate rowsOK 1725 1730 :=
  FourFront.compactCert rowsAt 1725 5 (by decide +kernel)
theorem rowsSpan035 : RowSpan rowsOK 1682 1730 := (RowSpan.join (RowSpan.join rowsB210.checked (RowSpan.join rowsB211.checked rowsB212.checked)) (RowSpan.join rowsB213.checked (RowSpan.join rowsB214.checked rowsB215.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB216 : RowCertificate rowsOK 1730 1738 :=
  FourFront.compactCert rowsAt 1730 8 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB217 : RowCertificate rowsOK 1738 1750 :=
  FourFront.compactCert rowsAt 1738 12 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB218 : RowCertificate rowsOK 1750 1751 :=
  FourFront.compactCert rowsAt 1750 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB219 : RowCertificate rowsOK 1751 1769 :=
  FourFront.compactCert rowsAt 1751 18 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB220 : RowCertificate rowsOK 1769 1776 :=
  FourFront.compactCert rowsAt 1769 7 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB221 : RowCertificate rowsOK 1776 1782 :=
  FourFront.compactCert rowsAt 1776 6 (by decide +kernel)
theorem rowsSpan036 : RowSpan rowsOK 1730 1782 := (RowSpan.join (RowSpan.join rowsB216.checked (RowSpan.join rowsB217.checked rowsB218.checked)) (RowSpan.join rowsB219.checked (RowSpan.join rowsB220.checked rowsB221.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB222 : RowCertificate rowsOK 1782 1787 :=
  FourFront.compactCert rowsAt 1782 5 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB223 : RowCertificate rowsOK 1787 1788 :=
  FourFront.compactCert rowsAt 1787 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB224 : RowCertificate rowsOK 1788 1793 :=
  FourFront.compactCert rowsAt 1788 5 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB225 : RowCertificate rowsOK 1793 1794 :=
  FourFront.compactCert rowsAt 1793 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB226 : RowCertificate rowsOK 1794 1820 :=
  FourFront.compactCert rowsAt 1794 26 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB227 : RowCertificate rowsOK 1820 1827 :=
  FourFront.compactCert rowsAt 1820 7 (by decide +kernel)
theorem rowsSpan037 : RowSpan rowsOK 1782 1827 := (RowSpan.join (RowSpan.join rowsB222.checked (RowSpan.join rowsB223.checked rowsB224.checked)) (RowSpan.join rowsB225.checked (RowSpan.join rowsB226.checked rowsB227.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB228 : RowCertificate rowsOK 1827 1828 :=
  FourFront.compactCert rowsAt 1827 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB229 : RowCertificate rowsOK 1828 1845 :=
  FourFront.compactCert rowsAt 1828 17 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB230 : RowCertificate rowsOK 1845 1846 :=
  FourFront.compactCert rowsAt 1845 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB231 : RowCertificate rowsOK 1846 1857 :=
  FourFront.compactCert rowsAt 1846 11 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB232 : RowCertificate rowsOK 1857 1858 :=
  FourFront.compactCert rowsAt 1857 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB233 : RowCertificate rowsOK 1858 1863 :=
  FourFront.compactCert rowsAt 1858 5 (by decide +kernel)
theorem rowsSpan038 : RowSpan rowsOK 1827 1863 := (RowSpan.join (RowSpan.join rowsB228.checked (RowSpan.join rowsB229.checked rowsB230.checked)) (RowSpan.join rowsB231.checked (RowSpan.join rowsB232.checked rowsB233.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB234 : RowCertificate rowsOK 1863 1864 :=
  FourFront.compactCert rowsAt 1863 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB235 : RowCertificate rowsOK 1864 1865 :=
  FourFront.compactCert rowsAt 1864 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB236 : RowCertificate rowsOK 1865 1872 :=
  FourFront.compactCert rowsAt 1865 7 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB237 : RowCertificate rowsOK 1872 1873 :=
  FourFront.compactCert rowsAt 1872 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB238 : RowCertificate rowsOK 1873 1884 :=
  FourFront.compactCert rowsAt 1873 11 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB239 : RowCertificate rowsOK 1884 1894 :=
  FourFront.compactCert rowsAt 1884 10 (by decide +kernel)
theorem rowsSpan039 : RowSpan rowsOK 1863 1894 := (RowSpan.join (RowSpan.join rowsB234.checked (RowSpan.join rowsB235.checked rowsB236.checked)) (RowSpan.join rowsB237.checked (RowSpan.join rowsB238.checked rowsB239.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB240 : RowCertificate rowsOK 1894 1902 :=
  FourFront.compactCert rowsAt 1894 8 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB241 : RowCertificate rowsOK 1902 1905 :=
  FourFront.compactCert rowsAt 1902 3 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB242 : RowCertificate rowsOK 1905 1906 :=
  FourFront.compactCert rowsAt 1905 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB243 : RowCertificate rowsOK 1906 1934 :=
  FourFront.compactCert rowsAt 1906 28 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB244 : RowCertificate rowsOK 1934 1939 :=
  FourFront.compactCert rowsAt 1934 5 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB245 : RowCertificate rowsOK 1939 1944 :=
  FourFront.compactCert rowsAt 1939 5 (by decide +kernel)
theorem rowsSpan040 : RowSpan rowsOK 1894 1944 := (RowSpan.join (RowSpan.join rowsB240.checked (RowSpan.join rowsB241.checked rowsB242.checked)) (RowSpan.join rowsB243.checked (RowSpan.join rowsB244.checked rowsB245.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB246 : RowCertificate rowsOK 1944 1952 :=
  FourFront.compactCert rowsAt 1944 8 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB247 : RowCertificate rowsOK 1952 1953 :=
  FourFront.compactCert rowsAt 1952 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB248 : RowCertificate rowsOK 1953 1969 :=
  FourFront.compactCert rowsAt 1953 16 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB249 : RowCertificate rowsOK 1969 1971 :=
  FourFront.compactCert rowsAt 1969 2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB250 : RowCertificate rowsOK 1971 1987 :=
  FourFront.compactCert rowsAt 1971 16 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB251 : RowCertificate rowsOK 1987 1988 :=
  FourFront.compactCert rowsAt 1987 1 (by decide +kernel)
theorem rowsSpan041 : RowSpan rowsOK 1944 1988 := (RowSpan.join (RowSpan.join rowsB246.checked (RowSpan.join rowsB247.checked rowsB248.checked)) (RowSpan.join rowsB249.checked (RowSpan.join rowsB250.checked rowsB251.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB252 : RowCertificate rowsOK 1988 1996 :=
  FourFront.compactCert rowsAt 1988 8 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB253 : RowCertificate rowsOK 1996 1997 :=
  FourFront.compactCert rowsAt 1996 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB254 : RowCertificate rowsOK 1997 2002 :=
  FourFront.compactCert rowsAt 1997 5 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB255 : RowCertificate rowsOK 2002 2003 :=
  FourFront.compactCert rowsAt 2002 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB256 : RowCertificate rowsOK 2003 2018 :=
  FourFront.compactCert rowsAt 2003 15 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB257 : RowCertificate rowsOK 2018 2027 :=
  FourFront.compactCert rowsAt 2018 9 (by decide +kernel)
theorem rowsSpan042 : RowSpan rowsOK 1988 2027 := (RowSpan.join (RowSpan.join rowsB252.checked (RowSpan.join rowsB253.checked rowsB254.checked)) (RowSpan.join rowsB255.checked (RowSpan.join rowsB256.checked rowsB257.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB258 : RowCertificate rowsOK 2027 2028 :=
  FourFront.compactCert rowsAt 2027 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB259 : RowCertificate rowsOK 2028 2041 :=
  FourFront.compactCert rowsAt 2028 13 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB260 : RowCertificate rowsOK 2041 2042 :=
  FourFront.compactCert rowsAt 2041 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB261 : RowCertificate rowsOK 2042 2047 :=
  FourFront.compactCert rowsAt 2042 5 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB262 : RowCertificate rowsOK 2047 2048 :=
  FourFront.compactCert rowsAt 2047 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB263 : RowCertificate rowsOK 2048 2052 :=
  FourFront.compactCert rowsAt 2048 4 (by decide +kernel)
theorem rowsSpan043 : RowSpan rowsOK 2027 2052 := (RowSpan.join (RowSpan.join rowsB258.checked (RowSpan.join rowsB259.checked rowsB260.checked)) (RowSpan.join rowsB261.checked (RowSpan.join rowsB262.checked rowsB263.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB264 : RowCertificate rowsOK 2052 2053 :=
  FourFront.compactCert rowsAt 2052 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB265 : RowCertificate rowsOK 2053 2072 :=
  FourFront.compactCert rowsAt 2053 19 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB266 : RowCertificate rowsOK 2072 2076 :=
  FourFront.compactCert rowsAt 2072 4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB267 : RowCertificate rowsOK 2076 2077 :=
  FourFront.compactCert rowsAt 2076 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB268 : RowCertificate rowsOK 2077 2083 :=
  FourFront.compactCert rowsAt 2077 6 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB269 : RowCertificate rowsOK 2083 2091 :=
  FourFront.compactCert rowsAt 2083 8 (by decide +kernel)
theorem rowsSpan044 : RowSpan rowsOK 2052 2091 := (RowSpan.join (RowSpan.join rowsB264.checked (RowSpan.join rowsB265.checked rowsB266.checked)) (RowSpan.join rowsB267.checked (RowSpan.join rowsB268.checked rowsB269.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB270 : RowCertificate rowsOK 2091 2099 :=
  FourFront.compactCert rowsAt 2091 8 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB271 : RowCertificate rowsOK 2099 2101 :=
  FourFront.compactCert rowsAt 2099 2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB272 : RowCertificate rowsOK 2101 2107 :=
  FourFront.compactCert rowsAt 2101 6 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB273 : RowCertificate rowsOK 2107 2116 :=
  FourFront.compactCert rowsAt 2107 9 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB274 : RowCertificate rowsOK 2116 2138 :=
  FourFront.compactCert rowsAt 2116 22 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB275 : RowCertificate rowsOK 2138 2139 :=
  FourFront.compactCert rowsAt 2138 1 (by decide +kernel)
theorem rowsSpan045 : RowSpan rowsOK 2091 2139 := (RowSpan.join (RowSpan.join rowsB270.checked (RowSpan.join rowsB271.checked rowsB272.checked)) (RowSpan.join rowsB273.checked (RowSpan.join rowsB274.checked rowsB275.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB276 : RowCertificate rowsOK 2139 2140 :=
  FourFront.compactCert rowsAt 2139 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB277 : RowCertificate rowsOK 2140 2161 :=
  FourFront.compactCert rowsAt 2140 21 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB278 : RowCertificate rowsOK 2161 2162 :=
  FourFront.compactCert rowsAt 2161 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB279 : RowCertificate rowsOK 2162 2168 :=
  FourFront.compactCert rowsAt 2162 6 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB280 : RowCertificate rowsOK 2168 2169 :=
  FourFront.compactCert rowsAt 2168 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB281 : RowCertificate rowsOK 2169 2185 :=
  FourFront.compactCert rowsAt 2169 16 (by decide +kernel)
theorem rowsSpan046 : RowSpan rowsOK 2139 2185 := (RowSpan.join (RowSpan.join rowsB276.checked (RowSpan.join rowsB277.checked rowsB278.checked)) (RowSpan.join rowsB279.checked (RowSpan.join rowsB280.checked rowsB281.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB282 : RowCertificate rowsOK 2185 2200 :=
  FourFront.compactCert rowsAt 2185 15 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB283 : RowCertificate rowsOK 2200 2219 :=
  FourFront.compactCert rowsAt 2200 19 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB284 : RowCertificate rowsOK 2219 2223 :=
  FourFront.compactCert rowsAt 2219 4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB285 : RowCertificate rowsOK 2223 2237 :=
  FourFront.compactCert rowsAt 2223 14 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB286 : RowCertificate rowsOK 2237 2240 :=
  FourFront.compactCert rowsAt 2237 3 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB287 : RowCertificate rowsOK 2240 2254 :=
  FourFront.compactCert rowsAt 2240 14 (by decide +kernel)
theorem rowsSpan047 : RowSpan rowsOK 2185 2254 := (RowSpan.join (RowSpan.join rowsB282.checked (RowSpan.join rowsB283.checked rowsB284.checked)) (RowSpan.join rowsB285.checked (RowSpan.join rowsB286.checked rowsB287.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB288 : RowCertificate rowsOK 2254 2256 :=
  FourFront.compactCert rowsAt 2254 2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB289 : RowCertificate rowsOK 2256 2265 :=
  FourFront.compactCert rowsAt 2256 9 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB290 : RowCertificate rowsOK 2265 2270 :=
  FourFront.compactCert rowsAt 2265 5 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB291 : RowCertificate rowsOK 2270 2273 :=
  FourFront.compactCert rowsAt 2270 3 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB292 : RowCertificate rowsOK 2273 2274 :=
  FourFront.compactCert rowsAt 2273 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB293 : RowCertificate rowsOK 2274 2290 :=
  FourFront.compactCert rowsAt 2274 16 (by decide +kernel)
theorem rowsSpan048 : RowSpan rowsOK 2254 2290 := (RowSpan.join (RowSpan.join rowsB288.checked (RowSpan.join rowsB289.checked rowsB290.checked)) (RowSpan.join rowsB291.checked (RowSpan.join rowsB292.checked rowsB293.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB294 : RowCertificate rowsOK 2290 2301 :=
  FourFront.compactCert rowsAt 2290 11 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB295 : RowCertificate rowsOK 2301 2313 :=
  FourFront.compactCert rowsAt 2301 12 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB296 : RowCertificate rowsOK 2313 2317 :=
  FourFront.compactCert rowsAt 2313 4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB297 : RowCertificate rowsOK 2317 2318 :=
  FourFront.compactCert rowsAt 2317 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB298 : RowCertificate rowsOK 2318 2336 :=
  FourFront.compactCert rowsAt 2318 18 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB299 : RowCertificate rowsOK 2336 2338 :=
  FourFront.compactCert rowsAt 2336 2 (by decide +kernel)
theorem rowsSpan049 : RowSpan rowsOK 2290 2338 := (RowSpan.join (RowSpan.join rowsB294.checked (RowSpan.join rowsB295.checked rowsB296.checked)) (RowSpan.join rowsB297.checked (RowSpan.join rowsB298.checked rowsB299.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB300 : RowCertificate rowsOK 2338 2339 :=
  FourFront.compactCert rowsAt 2338 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB301 : RowCertificate rowsOK 2339 2342 :=
  FourFront.compactCert rowsAt 2339 3 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB302 : RowCertificate rowsOK 2342 2343 :=
  FourFront.compactCert rowsAt 2342 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB303 : RowCertificate rowsOK 2343 2354 :=
  FourFront.compactCert rowsAt 2343 11 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB304 : RowCertificate rowsOK 2354 2361 :=
  FourFront.compactCert rowsAt 2354 7 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB305 : RowCertificate rowsOK 2361 2362 :=
  FourFront.compactCert rowsAt 2361 1 (by decide +kernel)
theorem rowsSpan050 : RowSpan rowsOK 2338 2362 := (RowSpan.join (RowSpan.join rowsB300.checked (RowSpan.join rowsB301.checked rowsB302.checked)) (RowSpan.join rowsB303.checked (RowSpan.join rowsB304.checked rowsB305.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB306 : RowCertificate rowsOK 2362 2371 :=
  FourFront.compactCert rowsAt 2362 9 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB307 : RowCertificate rowsOK 2371 2381 :=
  FourFront.compactCert rowsAt 2371 10 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB308 : RowCertificate rowsOK 2381 2393 :=
  FourFront.compactCert rowsAt 2381 12 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB309 : RowCertificate rowsOK 2393 2394 :=
  FourFront.compactCert rowsAt 2393 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB310 : RowCertificate rowsOK 2394 2401 :=
  FourFront.compactCert rowsAt 2394 7 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB311 : RowCertificate rowsOK 2401 2414 :=
  FourFront.compactCert rowsAt 2401 13 (by decide +kernel)
theorem rowsSpan051 : RowSpan rowsOK 2362 2414 := (RowSpan.join (RowSpan.join rowsB306.checked (RowSpan.join rowsB307.checked rowsB308.checked)) (RowSpan.join rowsB309.checked (RowSpan.join rowsB310.checked rowsB311.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB312 : RowCertificate rowsOK 2414 2421 :=
  FourFront.compactCert rowsAt 2414 7 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB313 : RowCertificate rowsOK 2421 2427 :=
  FourFront.compactCert rowsAt 2421 6 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB314 : RowCertificate rowsOK 2427 2430 :=
  FourFront.compactCert rowsAt 2427 3 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB315 : RowCertificate rowsOK 2430 2441 :=
  FourFront.compactCert rowsAt 2430 11 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB316 : RowCertificate rowsOK 2441 2444 :=
  FourFront.compactCert rowsAt 2441 3 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB317 : RowCertificate rowsOK 2444 2445 :=
  FourFront.compactCert rowsAt 2444 1 (by decide +kernel)
theorem rowsSpan052 : RowSpan rowsOK 2414 2445 := (RowSpan.join (RowSpan.join rowsB312.checked (RowSpan.join rowsB313.checked rowsB314.checked)) (RowSpan.join rowsB315.checked (RowSpan.join rowsB316.checked rowsB317.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB318 : RowCertificate rowsOK 2445 2453 :=
  FourFront.compactCert rowsAt 2445 8 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB319 : RowCertificate rowsOK 2453 2456 :=
  FourFront.compactCert rowsAt 2453 3 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB320 : RowCertificate rowsOK 2456 2469 :=
  FourFront.compactCert rowsAt 2456 13 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB321 : RowCertificate rowsOK 2469 2470 :=
  FourFront.compactCert rowsAt 2469 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB322 : RowCertificate rowsOK 2470 2478 :=
  FourFront.compactCert rowsAt 2470 8 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB323 : RowCertificate rowsOK 2478 2479 :=
  FourFront.compactCert rowsAt 2478 1 (by decide +kernel)
theorem rowsSpan053 : RowSpan rowsOK 2445 2479 := (RowSpan.join (RowSpan.join rowsB318.checked (RowSpan.join rowsB319.checked rowsB320.checked)) (RowSpan.join rowsB321.checked (RowSpan.join rowsB322.checked rowsB323.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB324 : RowCertificate rowsOK 2479 2493 :=
  FourFront.compactCert rowsAt 2479 14 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB325 : RowCertificate rowsOK 2493 2500 :=
  FourFront.compactCert rowsAt 2493 7 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB326 : RowCertificate rowsOK 2500 2501 :=
  FourFront.compactCert rowsAt 2500 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB327 : RowCertificate rowsOK 2501 2522 :=
  FourFront.compactCert rowsAt 2501 21 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB328 : RowCertificate rowsOK 2522 2532 :=
  FourFront.compactCert rowsAt 2522 10 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB329 : RowCertificate rowsOK 2532 2549 :=
  FourFront.compactCert rowsAt 2532 17 (by decide +kernel)
theorem rowsSpan054 : RowSpan rowsOK 2479 2549 := (RowSpan.join (RowSpan.join rowsB324.checked (RowSpan.join rowsB325.checked rowsB326.checked)) (RowSpan.join rowsB327.checked (RowSpan.join rowsB328.checked rowsB329.checked)))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB330 : RowCertificate rowsOK 2549 2564 :=
  FourFront.compactCert rowsAt 2549 15 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB331 : RowCertificate rowsOK 2564 2579 :=
  FourFront.compactCert rowsAt 2564 15 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB332 : RowCertificate rowsOK 2579 2584 :=
  FourFront.compactCert rowsAt 2579 5 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rowsB333 : RowCertificate rowsOK 2584 2592 :=
  FourFront.compactCert rowsAt 2584 8 (by decide +kernel)
theorem rowsSpan055 : RowSpan rowsOK 2549 2592 := (RowSpan.join (RowSpan.join rowsB330.checked rowsB331.checked) (RowSpan.join rowsB332.checked rowsB333.checked))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

private theorem rowsAll : RowSpan rowsOK 0 2592 := (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rowsSpan000 (RowSpan.join rowsSpan001 rowsSpan002)) (RowSpan.join (RowSpan.join rowsSpan003 rowsSpan004) (RowSpan.join rowsSpan005 rowsSpan006))) (RowSpan.join (RowSpan.join rowsSpan007 (RowSpan.join rowsSpan008 rowsSpan009)) (RowSpan.join (RowSpan.join rowsSpan010 rowsSpan011) (RowSpan.join rowsSpan012 rowsSpan013)))) (RowSpan.join (RowSpan.join (RowSpan.join rowsSpan014 (RowSpan.join rowsSpan015 rowsSpan016)) (RowSpan.join (RowSpan.join rowsSpan017 rowsSpan018) (RowSpan.join rowsSpan019 rowsSpan020))) (RowSpan.join (RowSpan.join rowsSpan021 (RowSpan.join rowsSpan022 rowsSpan023)) (RowSpan.join (RowSpan.join rowsSpan024 rowsSpan025) (RowSpan.join rowsSpan026 rowsSpan027))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rowsSpan028 (RowSpan.join rowsSpan029 rowsSpan030)) (RowSpan.join (RowSpan.join rowsSpan031 rowsSpan032) (RowSpan.join rowsSpan033 rowsSpan034))) (RowSpan.join (RowSpan.join rowsSpan035 (RowSpan.join rowsSpan036 rowsSpan037)) (RowSpan.join (RowSpan.join rowsSpan038 rowsSpan039) (RowSpan.join rowsSpan040 rowsSpan041)))) (RowSpan.join (RowSpan.join (RowSpan.join rowsSpan042 (RowSpan.join rowsSpan043 rowsSpan044)) (RowSpan.join (RowSpan.join rowsSpan045 rowsSpan046) (RowSpan.join rowsSpan047 rowsSpan048))) (RowSpan.join (RowSpan.join rowsSpan049 (RowSpan.join rowsSpan050 rowsSpan051)) (RowSpan.join (RowSpan.join rowsSpan052 rowsSpan053) (RowSpan.join rowsSpan054 rowsSpan055))))))
theorem rowsKnown_sound : ∀ d t lo b, rowsKnown d t lo b=true → FourFast.tree FourFast.empty d t lo b=true :=
  FourFront.hit_sound rowsAt rowsIx 2592 rowsAll
theorem baseKnown_sound (d t lo b : ℕ) (h : baseKnown d t lo b=true) : FourFast.tree FourFast.empty d t lo b=true := by
  rw [baseKnown,Bool.or_eq_true] at h
  exact h.elim (rowsKnown_sound d t lo b) (prefix_sound d t lo b)

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

private def midAtPart0 : Array ℕ := #[0x4a40060207, 0x57c0070207, 0x1b6c0070106, 0x207c0060106, 0x23dc0090106, 0x26640070106, 0x281400a0106, 0x32340090106, 0x381c00a0106, 0x90b40040107, 0xfb040090085, 0x1188c00a0085, 0x12da40070085, 0x1539c00c0085, 0x18a740090085, 0x1ac3400f0085, 0x1b8dc00a0085, 0x1c9bc0100085, 0x215ac00c0085, 0x244140060086, 0x2ad8c0070086, 0x2d3840040086, 0x3807c0090086, 0x83f7c0070044, 0xac92c0090044, 0xc0e0400a0044, 0xcbf340090044, 0xe3f1c00a0044, 0xe97b400c0044, 0xfdc8c0060045, 0x12bed40070045]
def midAt (i : ℕ) : ℕ :=
  midAtPart0[i%32]?.getD 0
def midIx (b : ℕ) : ℕ :=
  (if b<27405 then (if b<3213 then (if b<2079 then (if b<351 then 0 else (if b<1755 then 1 else 2)) else (if b<2457 then (if b<2295 then 3 else 4) else (if b<2565 then 5 else 6))) else (if b<17955 then (if b<9261 then (if b<3591 then 7 else 8) else (if b<16065 then 9 else 10)) else (if b<21735 then (if b<19305 then 11 else 12) else (if b<25245 then 13 else 14)))) else (if b<135135 then (if b<37125 then (if b<29295 then (if b<28215 then 15 else 16) else (if b<34155 then 17 else 18)) else (if b<46305 then (if b<43875 then 19 else 20) else (if b<57375 then 21 else 22))) else (if b<233415 then (if b<197505 then (if b<176715 then 23 else 24) else (if b<208845 then 25 else 26)) else (if b<259875 then (if b<239085 then 27 else 28) else (if b<307125 then 29 else 30)))))
def midOK (i : ℕ) := FourFast.tree baseKnown ((midAt i)%16) ((midAt i)/16%2048) ((midAt i)/32768%32768) ((midAt i)/1073741824)
def midKnown := FourFront.hit midAt midIx 31
def stackKnown (d t lo b : ℕ) := midKnown d t lo b || baseKnown d t lo b

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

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

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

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

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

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

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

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

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def midB016 : RowCertificate midOK 16 17 :=
  ⟨rowBlock_sound midOK 1 16 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def midB017 : RowCertificate midOK 17 18 :=
  ⟨rowBlock_sound midOK 1 17 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def midB018 : RowCertificate midOK 18 19 :=
  ⟨rowBlock_sound midOK 1 18 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def midB019 : RowCertificate midOK 19 20 :=
  ⟨rowBlock_sound midOK 1 19 (by decide +kernel)⟩
theorem midSpan004 : RowSpan midOK 16 20 := (RowSpan.join (RowSpan.join midB016.checked midB017.checked) (RowSpan.join midB018.checked midB019.checked))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def midB020 : RowCertificate midOK 20 21 :=
  ⟨rowBlock_sound midOK 1 20 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def midB021 : RowCertificate midOK 21 22 :=
  ⟨rowBlock_sound midOK 1 21 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def midB022 : RowCertificate midOK 22 23 :=
  ⟨rowBlock_sound midOK 1 22 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def midB023 : RowCertificate midOK 23 24 :=
  ⟨rowBlock_sound midOK 1 23 (by decide +kernel)⟩
theorem midSpan005 : RowSpan midOK 20 24 := (RowSpan.join (RowSpan.join midB020.checked midB021.checked) (RowSpan.join midB022.checked midB023.checked))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def midB024 : RowCertificate midOK 24 25 :=
  ⟨rowBlock_sound midOK 1 24 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def midB025 : RowCertificate midOK 25 26 :=
  ⟨rowBlock_sound midOK 1 25 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def midB026 : RowCertificate midOK 26 27 :=
  ⟨rowBlock_sound midOK 1 26 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def midB027 : RowCertificate midOK 27 28 :=
  ⟨rowBlock_sound midOK 1 27 (by decide +kernel)⟩
theorem midSpan006 : RowSpan midOK 24 28 := (RowSpan.join (RowSpan.join midB024.checked midB025.checked) (RowSpan.join midB026.checked midB027.checked))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def midB028 : RowCertificate midOK 28 29 :=
  ⟨rowBlock_sound midOK 1 28 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def midB029 : RowCertificate midOK 29 30 :=
  ⟨rowBlock_sound midOK 1 29 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def midB030 : RowCertificate midOK 30 31 :=
  ⟨rowBlock_sound midOK 1 30 (by decide +kernel)⟩
theorem midSpan007 : RowSpan midOK 28 31 := (RowSpan.join midB028.checked (RowSpan.join midB029.checked midB030.checked))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

private theorem midAll : RowSpan midOK 0 31 := (RowSpan.join (RowSpan.join (RowSpan.join midSpan000 midSpan001) (RowSpan.join midSpan002 midSpan003)) (RowSpan.join (RowSpan.join midSpan004 midSpan005) (RowSpan.join midSpan006 midSpan007)))
theorem midKnown_sound : ∀ d t lo b, midKnown d t lo b=true → FourFast.tree FourFast.empty d t lo b=true :=
  FourFront.hit_sound midAt midIx 31 (fun i a h => FourFast.expand baseKnown baseKnown_sound _ _ _ _ (midAll i a h))
theorem stackKnown_sound (d t lo b : ℕ) (h : stackKnown d t lo b=true) : FourFast.tree FourFast.empty d t lo b=true := by
  rw [stackKnown,Bool.or_eq_true] at h
  exact h.elim (midKnown_sound d t lo b) (baseKnown_sound d t lo b)

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

private def headAtPart0 : Array ℕ := #[0x6c0020408, 0x222c0020208, 0x36bc9ac0020108]
def headAt (i : ℕ) : ℕ :=
  headAtPart0[i%32]?.getD 0
def headIx (b : ℕ) : ℕ :=
  (if b<2187 then 0 else (if b<14348907 then 1 else 2))
def headOK (i : ℕ) := FourFast.tree stackKnown ((headAt i)%16) ((headAt i)/16%2048) ((headAt i)/32768%32768) ((headAt i)/1073741824)
def headKnown := FourFront.hit headAt headIx 3

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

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
theorem headSpan000 : RowSpan headOK 0 3 := (RowSpan.join headB000.checked (RowSpan.join headB001.checked headB002.checked))

end A340230.FourCertificate.C2
end

section

namespace A340230.FourCertificate.C2

open PrimePower

private theorem headAll : RowSpan headOK 0 3 := headSpan000
theorem headKnown_sound : ∀ d t lo b, headKnown d t lo b=true → FourFast.tree FourFast.empty d t lo b=true :=
  FourFront.hit_sound headAt headIx 3 (fun i a h => FourFast.expand stackKnown stackKnown_sound _ _ _ _ (headAll i a h))
theorem head27 : FourFast.tree FourFast.empty 8 64 4 27=true :=
  headKnown_sound _ _ _ _ (by decide +kernel)
theorem head2187 : FourFast.tree FourFast.empty 8 32 4 2187=true :=
  headKnown_sound _ _ _ _ (by decide +kernel)
theorem head14348907 : FourFast.tree FourFast.empty 8 16 4 14348907=true :=
  headKnown_sound _ _ _ _ (by decide +kernel)

end A340230.FourCertificate.C2
end


namespace A340230.FourPackaging

open OMA.S_oeis_a340230

private theorem common {m : ℕ} (small : m < 213536830501) (r : m % 8 = 5)
    (k : m.divisors.card = 4) (g : Good 7 m) :
    (m + 6).divisors.card = 256 ∧ FourTree.admitted (m + 6) = true ∧
      (3 ∣ m+6 → FourHigh.reject (m + 6) = false) ∧ m + 6 ≤ FourTree.bound := by
  have h : ∀ i < 7, (m + i).divisors.card = 2^i * 4 := by
    intro i hi
    simpa only [k] using g i hi
  refine ⟨by simpa using h 6 (by decide), ?_, (fun hd => FourHigh.reject_false small (by omega) r hd h), ?_⟩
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

private theorem peel {m e t : ℕ} (small : m < 213536830501) (r : m % 8 = 5)
    (k : m.divisors.card = 4) (g : Good 7 m) (he : (m+6).factorization 3 = e)
    (hprod : (e+1)*t = 256) (ep : e≠0)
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
  change FourHigh.reject (m+6) = true at no
  have hd : 3 ∣ m+6 := by
    change 3 ∣ n
    rw [←hm]
    exact dvd_mul_of_dvd_left (dvd_pow_self 3 ep) _
  simp [fail hd] at no

theorem three_once {m : ℕ} (small : m < 213536830501) (r : m % 8 = 5)
    (k : m.divisors.card = 4) (g : Good 7 m) (he : (m+6).factorization 3 = 1)
    (ch : FourFast.tree FourFast.empty 8 128 4 3 = true) : False :=
  peel (t := 128) small r k g he (by decide) (by decide) (by simpa using ch)

theorem three_high {m : ℕ} (small : m < 213536830501) (r : m % 8 = 5)
    (k : m.divisors.card = 4) (g : Good 7 m)
    (he : (m+6).factorization 3 ∈ [3,7,15])
    (c3 : FourFast.tree FourFast.empty 8 64 4 27 = true)
    (c7 : FourFast.tree FourFast.empty 8 32 4 2187 = true)
    (c15 : FourFast.tree FourFast.empty 8 16 4 14348907 = true) : False := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with h | h | h
  · exact peel (t := 64) small r k g h (by decide) (by decide) c3
  · exact peel (t := 32) small r k g h (by decide) (by decide) c7
  · exact peel (t := 16) small r k g h (by decide) (by decide) c15

end A340230.FourPackaging

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem OMA.solution : OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H1_R1.H3 := by
  intro m he hm r k g
  by_contra! small
  exact A340230.FourPackaging.three_high small r k g
    (A340230.FourPackaging.high_three_exponents small r k g he)
    A340230.FourCertificate.C2.head27 A340230.FourCertificate.C2.head2187
    A340230.FourCertificate.C2.head14348907
