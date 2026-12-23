import OMAReductions.R_oeis_a052999_R1
import Mathlib.NumberTheory.LucasPrimality

open OMA.S_oeis_a052999

namespace OMA.A052999

private theorem lucas_of_factorization {p : ℕ} (a : ZMod p) (factors : List ℕ)
    (hprod : factors.prod = p - 1) (hprime : ∀ q ∈ factors, q.Prime)
    (hpower : a ^ (p - 1) = 1)
    (hcheck : ∀ q ∈ factors, a ^ ((p - 1) / q) ≠ 1) : p.Prime := by
  refine lucas_primality p a hpower fun q hq hd => hcheck q ?_
  rw [← hprod] at hd
  exact mem_list_primes_of_dvd_prod hq.prime (fun r hr => (hprime r hr).prime) hd

-- The large witness for digits 3 and 8 uses three nested Lucas certificates.
private theorem prime_413571622949 : Nat.Prime 413571622949 := by
  apply lucas_of_factorization (2 : ZMod 413571622949) [2, 2, 11, 49081, 191507]
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · simp only [Nat.reduceSub]
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

private theorem prime_827143245899 : Nat.Prime 827143245899 := by
  apply lucas_of_factorization (2 : ZMod 827143245899) [2, 413571622949]
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · norm_num
    · exact prime_413571622949
  · simp only [Nat.reduceSub]
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;>
      simp only [Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

private theorem prime_80000000000000000000000000000003 :
    Nat.Prime 80000000000000000000000000000003 := by
  apply lucas_of_factorization (2 : ZMod 80000000000000000000000000000003)
    [2, 41, 659, 1613, 752459, 1474663, 827143245899]
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact prime_827143245899 | norm_num
  · simp only [Nat.reduceSub]
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

private theorem dvd_of_digits (m : ℕ) (l : List ℕ) (h : ∀ d ∈ l, m ∣ d) :
    m ∣ Nat.ofDigits 10 l := by
  induction l with
  | nil => simp
  | cons d rest ih =>
    rw [Nat.ofDigits_cons]
    exact Nat.dvd_add (h d (by simp)) (dvd_mul_of_dvd_right (ih fun e he =>
      h e (by simp [he])) 10)

private theorem sum_nonzero_digits (l : List ℕ) :
    (l.filter (fun d => d ≠ 0)).sum = l.sum := by
  induction l with
  | nil => rfl
  | cons d rest ih =>
    by_cases hd : d = 0
    · subst d
      simpa using ih
    · simpa [hd] using congrArg (d + ·) ih

private theorem two_digit_constraints {p : ℕ} (hp : p.Prime) (hpgt : 79 < p)
    (hlen : (nonzeroDigits p).length ≤ 2) :
    ∃ a b : Fin 10, nonzeroDigits p = [a.val, b.val] ∧
      (a.val = 1 ∨ a.val = 3 ∨ a.val = 7 ∨ a.val = 9) ∧
      b.val ≠ 0 ∧ ¬ 3 ∣ a.val + b.val ∧ ¬ (a.val = 7 ∧ b.val = 7) := by
  have no_dvd (d : ℕ) (hd : 2 ≤ d) (hlt : d < p) : ¬ d ∣ p := by
    intro h
    exact (Nat.ne_of_lt hlt) ((Nat.dvd_prime_two_le hp hd).mp h)
  have htwo : p % 2 ≠ 0 := fun h => no_dvd 2 (by decide) (by omega) (Nat.dvd_of_mod_eq_zero h)
  have hfive : p % 5 ≠ 0 := fun h => no_dvd 5 (by decide) (by omega) (Nat.dvd_of_mod_eq_zero h)
  have hlast : p % 10 = 1 ∨ p % 10 = 3 ∨ p % 10 = 7 ∨ p % 10 = 9 := by omega
  have hnz : p % 10 ≠ 0 := by omega
  have hdigit := Nat.digits_def' (b := 10) (by decide) (n := p) (by omega)
  let tail := (Nat.digits 10 (p / 10)).filter (fun d => d ≠ 0)
  have hfilter : nonzeroDigits p = p % 10 :: tail := by
    simp [nonzeroDigits, hdigit, hnz, tail]
  have htail : tail ≠ [] := by
    intro h
    have hz : 0 ∣ Nat.ofDigits 10 (Nat.digits 10 (p / 10)) := by
      apply dvd_of_digits
      intro d hd
      by_contra hd0
      have hm : d ∈ tail := List.mem_filter.mpr ⟨hd, by simpa using hd0⟩
      simp [h] at hm
    rw [Nat.ofDigits_digits, zero_dvd_iff] at hz
    omega
  have hton : tail.length = 1 := by
    have hpos := List.length_pos_iff.mpr htail
    rw [hfilter, List.length_cons] at hlen
    omega
  obtain ⟨d, hd⟩ := List.length_eq_one_iff.mp hton
  have hm : d ∈ tail := by rw [hd]; simp
  have hm' := List.mem_filter.mp hm
  have hds : nonzeroDigits p = [p % 10, d] := by rw [hfilter, hd]
  refine ⟨⟨p % 10, Nat.mod_lt _ (by decide)⟩, ⟨d, Nat.digits_lt_base (by decide) hm'.1⟩,
    hds, hlast, by simpa using hm'.2, ?_, ?_⟩
  · change ¬ 3 ∣ p % 10 + d
    intro h
    apply no_dvd 3 (by decide) (by omega)
    rw [Nat.three_dvd_iff, ← sum_nonzero_digits, ← nonzeroDigits, hds]
    simpa using h
  · change ¬ (p % 10 = 7 ∧ d = 7)
    rintro ⟨hfirst, hsecond⟩
    apply no_dvd 7 (by decide) (by omega)
    rw [← Nat.ofDigits_digits 10 p]
    apply dvd_of_digits
    intro e he
    by_cases he0 : e = 0
    · simp [he0]
    · have he' : e ∈ nonzeroDigits p := List.mem_filter.mpr ⟨he, by simpa using he0⟩
      rw [hds, hfirst, hsecond] at he'
      have : e = 7 := by simpa using he'
      simp [this]

-- The entries give two distinct representatives for each admissible unordered digit pair.
private def witnesses (a b : ℕ) : ℕ × ℕ :=
  match min a b, max a b with
  | 1, 1 => (11, 101)
  | 1, 3 => (13, 31)
  | 1, 4 => (41, 401)
  | 1, 6 => (61, 601)
  | 1, 7 => (17, 71)
  | 1, 9 => (19, 109)
  | 2, 3 => (23, 2003)
  | 2, 9 => (29, 200009)
  | 3, 4 => (43, 4003)
  | 3, 5 => (53, 503)
  | 3, 7 => (37, 73)
  | 3, 8 => (83, 80000000000000000000000000000003)
  | 4, 7 => (47, 4007)
  | 4, 9 => (409, 40009)
  | 5, 9 => (59, 509)
  | 6, 7 => (67, 607)
  | 7, 9 => (79, 97)
  | 8, 9 => (89, 809)
  | _, _ => (0, 0)

private def certifiedPrimes : List ℕ :=
  [11, 101, 13, 31, 41, 401, 61, 601, 17, 71, 19, 109, 23, 2003, 29, 200009,
    43, 4003, 53, 503, 37, 73, 83, 80000000000000000000000000000003, 47, 4007,
    409, 40009, 59, 509, 67, 607, 79, 97, 89, 809]

private theorem certified_primes (q : ℕ) (hq : q ∈ certifiedPrimes) : q.Prime := by
  simp only [certifiedPrimes, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact prime_80000000000000000000000000000003 | norm_num

private theorem witness_table :
    ∀ a b : Fin 10, (a.val = 1 ∨ a.val = 3 ∨ a.val = 7 ∨ a.val = 9) →
    b.val ≠ 0 → ¬ 3 ∣ a.val + b.val → ¬ (a.val = 7 ∧ b.val = 7) →
    let r := (witnesses a.val b.val).1
    let s := (witnesses a.val b.val).2
    r ∈ certifiedPrimes ∧ s ∈ certifiedPrimes ∧ r ≠ s ∧
    (nonzeroDigits r = [a.val, b.val] ∨ nonzeroDigits r = [b.val, a.val]) ∧
    (nonzeroDigits s = [a.val, b.val] ∨ nonzeroDigits s = [b.val, a.val]) := by
  intro a b
  fin_cases a <;> fin_cases b <;> decide +kernel

private theorem perm_of_digits {q a b : ℕ}
    (h : nonzeroDigits q = [a, b] ∨ nonzeroDigits q = [b, a]) :
    [a, b].Perm (nonzeroDigits q) := by
  rcases h with h | h
  · rw [h]
  · rw [h]
    exact List.Perm.swap b a []

theorem other_prime {p : ℕ} (hp : p.Prime) (hpgt : 79 < p)
    (hlen : (nonzeroDigits p).length ≤ 2) :
    ∃ q : ℕ, q.Prime ∧ q ≠ p ∧ sameNonzeroDigits p q := by
  obtain ⟨a, b, hdigits, ha, hb, hsum, hseven⟩ := two_digit_constraints hp hpgt hlen
  let r := (witnesses a.val b.val).1
  let s := (witnesses a.val b.val).2
  have hw := witness_table a b ha hb hsum hseven
  change r ∈ certifiedPrimes ∧ s ∈ certifiedPrimes ∧ r ≠ s ∧
    (nonzeroDigits r = [a.val, b.val] ∨ nonzeroDigits r = [b.val, a.val]) ∧
    (nonzeroDigits s = [a.val, b.val] ∨ nonzeroDigits s = [b.val, a.val]) at hw
  obtain ⟨hrprime, hsprime, hrs, hrdigits, hsdigits⟩ := hw
  by_cases hr : r = p
  · refine ⟨s, certified_primes s hsprime, fun h => hrs (hr.trans h.symm), ?_⟩
    unfold sameNonzeroDigits
    rw [hdigits]
    exact perm_of_digits hsdigits
  · refine ⟨r, certified_primes r hrprime, hr, ?_⟩
    unfold sameNonzeroDigits
    rw [hdigits]
    exact perm_of_digits hrdigits

end OMA.A052999

theorem OMA.solution : OMA.R_oeis_a052999_R1.H2 := by
  intro n hn hdigits
  have h22 : prime 22 = 79 :=
    OMA.R_oeis_a052999_R1.prime_eq_of_count (by decide) (by decide +kernel)
  have hlt : prime 22 < prime n :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega : 22 - 1 < n - 1)
  rw [h22] at hlt
  exact OMA.A052999.other_prime (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _) hlt hdigits

