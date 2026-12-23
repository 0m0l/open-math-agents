import OMAReductions.R_oeis_a357992_R2

-- Reduction oeis-a357992.R2.H2.R1 of step oeis-a357992.R2.H2 (A357992; the isolated first appearance of a
-- prime through a composite fallback radical).
-- Credit: @nunukim. Builds on the reduction oeis-a357992.R2 by @loredan1994 and its lemmas.
-- The step is split into
--   H1: the statement of step oeis-a357992.R2.H1 (two consecutive multiples at the first appearance of a
--       prime p: then p itself is a term within four more positions), and
--   H2: when the first multiple of a prime p ≥ 5 appears, every composite number below p has already
--       appeared.
-- H2 drops the fallback, the radical and the auxiliary prime s of the original step. The proof is a strong
-- induction on the index: composite v < p are given by H2; v = 2, 3 are initial terms; a prime v = s ≥ 5 was
-- born (first divides a term) at some index b ≤ n+1. The case b = n+1 is impossible, because two
-- consecutive multiples at the birth of s are never followed by a fallback step; for b ≤ n the argument of
-- the main theorem of R2 at index b - 3 (using H1, or the induction hypothesis in the composite-selector
-- case) puts s at an index ≤ b + 4 ≤ n + 4.
-- Numerical evidence for H2 (10^6 terms): no exception; the least unused composite is always at least
-- 1.69 times the least prime that has not yet divided a term. H2 is NOT a consequence of the recurrence
-- alone (the start 1, 3, 9 gives 1, 3, 9, 6, 12 with 4 unused), so its proof must use the start 1, 2, 3.

namespace OMA.R_oeis_a357992_R2_H2_R1
open OMA.S_oeis_a357992 Lag357992 OMA.R_oeis_a357992_R2

/-- The statement of step oeis-a357992.R2.H1. -/
def H1 : Prop := ∀ (a : ℕ → ℕ), IsSeq a → ∀ n p : ℕ, p.Prime → 5 ≤ p →
    (∀ j ≤ n+2, ¬p ∣ a j) → p ∣ a (n+3) → p ∣ a (n+4) →
    ∃ k ≤ n+7, a k = p

/-- When the first multiple of a prime `p ≥ 5` appears, every composite below `p` has appeared. -/
def H2 : Prop := ∀ (a : ℕ → ℕ), IsSeq a → ∀ n p : ℕ, p.Prime → 5 ≤ p →
    (∀ j ≤ n+2, ¬p ∣ a j) → p ∣ a (n+3) →
    ∀ c, 1 < c → c < p → ¬c.Prime → ∃ k ≤ n+2, a k = c

/-- At two consecutive multiples of a fresh prime, the second selector is a genuine
new prime of its step (not a fallback radical). -/
theorem second_selector_new {a : ℕ → ℕ} (h : IsSeq a) {n p : ℕ} (hp : p.Prime)
    (fresh : ∀ j ≤ n+2, ¬p ∣ a j) (d1 : p ∣ a (n+3)) (d2 : p ∣ a (n+4)) :
    (selector_exists h (n+1)).choose ∈ newPrimes (a (n+2)) (a (n+3)) := by
  obtain ⟨_, rs, -⟩ := joint_second_form h hp fresh d1 d2
  have R := sel_spec h n
  have S := sel_spec h (n+1)
  have x := first_factor_form h hp fresh d1
  generalize (selector_exists h n).choose = r at R x rs
  generalize (selector_exists h (n+1)).choose = s at S rs ⊢
  obtain ⟨r1, -, rd, -, rleg⟩ := R
  obtain ⟨s1, -, sd, -, sleg'⟩ := S
  have rad_dvd : ∀ z m : ℕ, (∀ q ∈ z.primeFactors, q ∣ m) → rad z ∣ m := fun z m hm =>
    Finset.prod_primes_dvd m (fun q hq => (Nat.prime_of_mem_primeFactors hq).prime) hm
  have dvd_rad : ∀ z q : ℕ, q ∈ z.primeFactors → q ∣ rad z := fun z q hq =>
    Finset.dvd_prod_of_mem (fun q => q) hq
  rcases sleg' with mem | ⟨empty, srad⟩
  · exact mem
  · exfalso
    have empty : newPrimes (a (n+2)) (a (n+3)) = ∅ := empty
    have srad : s = rad (a (n+2)) := srad
    have sr : s ∣ r := by
      rw [srad]
      apply rad_dvd
      intro q hq
      have qp := Nat.prime_of_mem_primeFactors hq
      have qd : q ∣ a (n+3) := by
        by_contra nd
        have : q ∈ newPrimes (a (n+2)) (a (n+3)) := Finset.mem_filter.mpr ⟨hq, nd⟩
        rw [empty] at this; simp at this
      rw [x] at qd
      rcases qp.dvd_mul.mp qd with h1 | h2
      · exact h1
      · have e := (Nat.prime_dvd_prime_iff_eq qp hp).mp h2
        exact False.elim (fresh (n+2) (by omega)
          (by rw [← e]; exact Nat.dvd_of_mem_primeFactors hq))
    rcases rleg with mem | ⟨empty', rrad⟩
    · have rp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp mem).1
      rcases (Nat.dvd_prime rp).mp sr with e | e
      · omega
      · exact rs e.symm
    · have rs' : r ∣ s := by
        rw [rrad, srad]
        apply rad_dvd
        intro q hq
        apply dvd_rad
        have qp := Nat.prime_of_mem_primeFactors hq
        have qd : q ∣ a (n+2) := by
          by_contra nd
          have : q ∈ newPrimes (a (n+1)) (a (n+2)) := Finset.mem_filter.mpr ⟨hq, nd⟩
          rw [empty'] at this; simp at this
        exact qp.mem_primeFactors qd (pos_term h _).ne'
      exact rs (Nat.dvd_antisymm rs' sr)

/-- Two consecutive multiples at the first appearance of a prime are never followed
by a fallback step: the first selector has a prime that is new for the next step. -/
theorem no_fallback_after_joint {a : ℕ → ℕ} (h : IsSeq a) {n p : ℕ} (hp : p.Prime)
    (fresh : ∀ j ≤ n+2, ¬p ∣ a j) (d1 : p ∣ a (n+3)) (d2 : p ∣ a (n+4)) :
    newPrimes (a (n+3)) (a (n+4)) ≠ ∅ := by
  intro empty
  have snew := second_selector_new h hp fresh d1 d2
  obtain ⟨shape, -, -⟩ := joint_second_form h hp fresh d1 d2
  have R := sel_spec h n
  have x := first_factor_form h hp fresh d1
  generalize (selector_exists h n).choose = r at R x
  generalize (selector_exists h (n+1)).choose = s at snew shape
  obtain ⟨r1, -, rd, -, -⟩ := R
  have sp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp snew).1
  have snd : ¬ s ∣ a (n+3) := (Finset.mem_filter.mp snew).2
  have pr : ¬ p ∣ r := fun d => fresh (n+1) (by omega) (d.trans rd)
  have q0p := Nat.minFac_prime (show r ≠ 1 by omega)
  have q0r := Nat.minFac_dvd r
  have q3 : r.minFac ∣ a (n+3) := by rw [x]; exact q0r.trans (dvd_mul_right r p)
  have q4 : r.minFac ∣ a (n+4) := by
    by_contra nd
    have : r.minFac ∈ newPrimes (a (n+3)) (a (n+4)) :=
      Finset.mem_filter.mpr ⟨q0p.mem_primeFactors q3 (pos_term h _).ne', nd⟩
    rw [empty] at this; simp at this
  rw [shape] at q4
  rcases q0p.dvd_mul.mp q4 with d | d
  · have e := (Nat.prime_dvd_prime_iff_eq q0p sp).mp d
    exact snd (by rw [← e]; exact q3)
  · have e := (Nat.prime_dvd_prime_iff_eq q0p hp).mp d
    exact pr (by rw [← e]; exact q0r)

theorem main : H1 → H2 → OMA.R_oeis_a357992_R2.H2 := by
  intro h1 jc a h n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro p hp p5 fresh d3 nd4 empty notprime s hs sR sne snd4 v hv vp sv
  by_cases vprime : v.Prime
  swap
  · have v1 : 1 < v := by
      have := Nat.le_of_dvd hv sv
      have := hs.two_le
      omega
    obtain ⟨k, hk, e⟩ := jc a h n p hp p5 fresh d3 v v1 vp vprime
    exact ⟨k, by omega, e⟩
  have vs : s = v := (Nat.prime_dvd_prime_iff_eq hs vprime).mp sv
  subst vs
  have sd1 : s ∣ a (n+1) := sR.trans (Nat.prod_primeFactors_dvd _)
  by_cases s5 : 5 ≤ s
  swap
  · have h2 := hs.two_le
    have h4 : s ≠ 4 := by
      rintro rfl
      exact absurd hs (by decide)
    rcases (show s = 2 ∨ s = 3 by omega) with e | e
    · exact ⟨1, by omega, by rw [e]; exact h.2.1⟩
    · exact ⟨2, by omega, by rw [e]; exact h.2.2.1⟩
  have bdiv := birth_div h s hs
  have ble := birth_le h hs sd1
  have sfresh : ∀ k, k < Nat.find (factor_occurs h hs) → ¬ s ∣ a k :=
    fun k hk dk => absurd (birth_le h hs dk) (by omega)
  generalize Nat.find (factor_occurs h hs) = b at bdiv ble sfresh
  have b3 : 3 ≤ b := by
    by_contra! sm
    have bd := Nat.le_of_dvd (pos_term h b) bdiv
    interval_cases b <;> simp [h.1, h.2.1, h.2.2.1] at bd <;> omega
  obtain ⟨m, rfl⟩ : ∃ m, b = m+3 := ⟨b-3, by omega⟩
  have sfresh' : ∀ k ≤ m+2, ¬ s ∣ a k := fun k hk => sfresh k (by omega)
  -- the birth of `s` is not at index `n+1`
  have bn : m+3 ≠ n+1 := by
    intro e
    have hn : n = m+2 := by omega
    subst hn
    have d4 : s ∣ a (m+4) := by
      by_contra nd
      have : s ∈ newPrimes (a (m+2+1)) (a (m+2+2)) :=
        Finset.mem_filter.mpr ⟨hs.mem_primeFactors sd1 (pos_term h _).ne', nd⟩
      rw [empty] at this; simp at this
    exact no_fallback_after_joint h hs sfresh' bdiv d4 empty
  by_cases adj : s ∣ a (m+4)
  · obtain ⟨k, bk, ek⟩ := h1 a h m s hs s5 sfresh' bdiv adj
    exact ⟨k, by omega, ek⟩
  · have hit : a (m+5) = s := by
      by_cases prime : ((selector_exists h m).choose).Prime
      · exact prime_selector_birth h hs sfresh' bdiv prime adj
      rcases birth_two_or_competitor h hs sfresh' bdiv adj with done | ⟨below, s', hs', d1, nd, d2, ne⟩
      · exact done
      obtain ⟨empty', radical⟩ : newPrimes (a (m+1)) (a (m+2)) = ∅ ∧
          (selector_exists h m).choose = rad (a (m+1)) := by
        rcases (sel_spec h m).2.2.2.2 with mem | fb
        · exact False.elim (prime (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp mem).1))
        · exact fb
      rw [radical] at prime d1 ne
      obtain ⟨k, hk, eq⟩ := ih m (by omega) s hs s5 sfresh' bdiv adj empty' prime s' hs' d1 ne nd
        (a (m+5)) (pos_term h _) below d2
      exact False.elim (earlier_ne h (by omega : k < m+5) eq)
    exact ⟨m+5, by omega, hit⟩


end OMA.R_oeis_a357992_R2_H2_R1
