import OMAReductions.R_mo_152946_R1
import Mathlib

/-!
# Large jumps at the first prime above a cutoff

Reduction mo-152946.R1.H1.R1 of step mo-152946.R1.H1
Credit: @Aranduil. Source: Kovács and Soltész, MathOverflow 152946,
and their note "A multiplicative variant arithmetic derivation".
Builds on PrimeTransfer in mo-152946.R1 by @jh005479-sudo.

Write E(t,p) for the p-adic exponent of the t-th iterate.
The input to coordinate p is the sum of the p-adic exponents of all
positive E(t,q). Suppose each coordinate is bounded separately.
Then each fixed p eventually receives at most d+2 units over d consecutive
steps (d positive). At most two odd labels above height one can have no
input at one late step.

An escaping orbit would have to cross each long CRT exclusion interval.
Fix such an interval beginning at A. For any cutoff P at least A, at
the first time any coordinate p>P reaches A all its inputs must come
from q ≤ P. The common mod-four barriers keep those q permanently high.

Consequences include every_cut, sum_growth and occasional_caps. For every
fixed d and every sufficiently large y, either a prime up to y+3 stays
above height (y+3)^d eventually or more than d primes below y all stay
above height y eventually. Thus even occasional bounds along a sparse
sequence of cuts can suffice. The two remaining hypotheses concern large
individual upward transfers into a new record at p, and simultaneous
transfers at every sufficiently large cut.
-/

open OMA.S_mo_152946 PrimeTransfer Finset

namespace OMA.R_mo_152946_R1_H1_R1

lemma next (n t p : ℕ) :
    (f^[t+1] n).factorization p = (f^[t] n).factorization p - 1 +
      ∑ q ∈ (f^[t] n).primeFactors, ((f^[t] n).factorization q).factorization p := by
  rw [Function.iterate_succ_apply', valuation_formula]

lemma blocks {n : ℕ}
    (b : ∀ p : ℕ, p.Prime → ∃ B, ∀ t : ℕ, (f^[t] n).factorization p ≤ B)
    (k L : ℕ) :
    ∃ A > L, ∀ t q j : ℕ, j < k → (f^[t] n).factorization q ≠ A + j := by
  let ps (i : Fin k) := Nat.nth Nat.Prime i.val
  have inj : Function.Injective ps := by
    intro i j h
    apply Fin.ext
    have h' := congrArg Nat.primeCounting' h
    simpa [ps, Nat.primeCounting'_nth_eq] using h'
  exact forbidden_blocks ps inj (fun _ => Nat.prime_nth_prime _)
    (fun i => b (ps i) (Nat.prime_nth_prime _)) L

lemma strip {n p : ℕ} (p2 : p ≠ 2) (hp : p.Prime)
    (b : ∀ r : ℕ, r.Prime → ∃ B, ∀ t : ℕ, (f^[t] n).factorization r ≤ B) :
    ∃ T : ℕ, ∀ s ≥ T, ∀ t ≥ T,
      (f^[t] n).factorization p ≤ (f^[s] n).factorization p - 1 + 3 := by
  classical
  obtain ⟨B,hB⟩ := b p hp
  obtain ⟨U,hu⟩ := eventual_parity (n := n) (b 2 Nat.prime_two)
  obtain ⟨V,hv⟩ := common_barriers (n := n) (b 2 Nat.prime_two)
  let L := max U V
  have vu : U ≤ L := le_max_left ..
  have vv : V ≤ L := le_max_right ..
  let P (k : ℕ) := ∃ t ≥ L, 4*k < (f^[t] n).factorization p
  let k := Nat.findGreatest P B
  by_cases e : ∃ t ≥ L, 0 < (f^[t] n).factorization p
  · have existsK : P k := Nat.findGreatest_spec (P := P) (m := 0) (Nat.zero_le B) (by simpa [P] using e)
    obtain ⟨T,ht,hit⟩ := existsK
    refine ⟨T, ?_⟩
    intro s hs t h
    have posk : k = 0 ∨ 4*k < (f^[s] n).factorization p := by
      by_cases pos : 0 < k
      · exact Or.inr (hv T (vv.trans ht) p p2 k pos hit s hs)
      · omega
    by_contra! big
    have pos : 4*(k+1) ≤ (f^[t] n).factorization p := by omega
    have strict : 4*(k+1) < (f^[t] n).factorization p := by
      rcases pos.eq_or_lt with he|hl'
      · have mem : p ∈ (f^[t] n).primeFactors := by
          rw [← Nat.support_factorization, Finsupp.mem_support_iff]
          omega
        exact ((hu t (by omega)).1 p mem p2 (show 4 ∣ (f^[t] n).factorization p from ⟨_,he.symm⟩)).elim
      · exact hl'
    have hkb := hB t
    exact (Nat.lt_succ_self k).not_ge (Nat.le_findGreatest (P := P) (m := k+1)
      (by omega : k+1 ≤ B) ⟨t,by omega,strict⟩)
  · push Not at e
    exact ⟨L,fun s hs t ht => by have := e t ht; omega⟩

/-- Once a fixed coordinate has settled in its final strip, over any
positive number of steps its total input exceeds elapsed time by at most
two. In particular at one step the input is at most three. -/
lemma total_flux {n p : ℕ} (hp : p.Prime)
    (b : ∀ r : ℕ, r.Prime → ∃ B, ∀ t : ℕ, (f^[t] n).factorization r ≤ B) :
    ∃ T : ℕ, ∀ s ≥ T, ∀ d : ℕ,
      (∑ i ∈ range (d+1), ∑ q ∈ (f^[s+i] n).primeFactors,
        ((f^[s+i] n).factorization q).factorization p) ≤ d+3 := by
  have settled : ∃ T : ℕ, ∀ s ≥ T, ∀ t ≥ T,
      (f^[t] n).factorization p ≤ (f^[s] n).factorization p - 1 + 3 := by
    by_cases pe : p = 2
    · obtain ⟨k,T,h⟩ := recurrent_strip (n := n) hp (b p hp)
      refine ⟨T,fun s hs t ht => ?_⟩
      have lo : k*p ≤ (f^[s] n).factorization p := (h s hs).1
      have hi : (f^[t] n).factorization p < k*p+p := (h t ht).2
      omega
    · exact strip pe hp b
  obtain ⟨T,h⟩ := settled
  refine ⟨T,fun s hs d => ?_⟩
  have bound : (∑ i ∈ range (d+1), ∑ q ∈ (f^[s+i] n).primeFactors,
        ((f^[s+i] n).factorization q).factorization p) + ((f^[s] n).factorization p - 1)
      ≤ (f^[s+d+1] n).factorization p + d := by
    induction d with
    | zero =>
      simp only [Nat.add_zero]
      rw [next, Nat.add_comm]
      exact le_rfl
    | succ d ih =>
      rw [sum_range_succ,← Nat.add_assoc s d]
      have h' := next n (s+d+1) p
      omega
  have := h s hs (s+d+1) (by omega)
  omega

lemma finite_flux {n : ℕ}
    (b : ∀ r : ℕ, r.Prime → ∃ B, ∀ t : ℕ, (f^[t] n).factorization r ≤ B) (L : ℕ) :
    ∃ T : ℕ, ∀ s ≥ T, ∀ p ≤ L, p.Prime →
      (∑ q ∈ (f^[s] n).primeFactors, ((f^[s] n).factorization q).factorization p) ≤ 3 := by
  induction L with
  | zero =>
    exact ⟨0,fun _ _ p h hp => by have := hp.two_le; omega⟩
  | succ L ih =>
    obtain ⟨T,ht⟩ := ih
    by_cases pr : (L+1).Prime
    · obtain ⟨U,hu⟩ := total_flux pr b
      refine ⟨max T U,fun s hs p h hp => ?_⟩
      rcases h.lt_or_eq with e|rfl
      · exact ht s (by omega) p (by omega) hp
      · simpa using hu s (by omega) 0
    · exact ⟨T,fun s hs p h hp => ht s hs p (by by_contra! h'; exact pr (by rwa [← show p=L+1 by omega])) hp⟩

/-- Record crossings arbitrarily late and outside any prescribed
finite set of receiving primes and contributing primes. -/
lemma big_record {n : ℕ}
    (b : ∀ r : ℕ, r.Prime → ∃ B, ∀ t : ℕ, (f^[t] n).factorization r ≤ B)
    (esc : ∀ M : ℕ, ∃ t p : ℕ, M < (f^[t] n).factorization p)
    (L k : ℕ) :
    ∃ t ≥ L, ∃ p > L, p.Prime ∧
      (∀ s ≤ t, ∀ q : ℕ, (f^[s] n).factorization q + k < (f^[t+1] n).factorization p) ∧
      (∀ q : ℕ, 0 < ((f^[t] n).factorization q).factorization p → L < q) ∧
      (∀ q ≤ L, q.Prime → (∑ r ∈ (f^[t] n).primeFactors,
        ((f^[t] n).factorization r).factorization q) ≤ 3) := by
  classical
  have neg : ¬ ∃ p : ℕ, p.Prime ∧ ¬ ∃ B, ∀ t : ℕ, (f^[t] n).factorization p ≤ B :=
    fun ⟨p,h,u⟩ => u (b p h)
  obtain ⟨C,hC⟩ := bounded_on_initial (n := n) neg L
  obtain ⟨D,hD⟩ := bounded_on_initial (n := n) neg (max C L)
  obtain ⟨T,ht⟩ := finite_flux b L
  let R := ∑ t ∈ range (max T L + 1), f^[t] n
  obtain ⟨A,hA,hole⟩ := blocks b k (max R D)
  let P (t : ℕ) := ∃ p, A ≤ (f^[t] n).factorization p
  have ex : ∃ t, P t := by
    obtain ⟨t,p,h⟩ := esc A
    exact ⟨t,p,h.le⟩
  let j := Nat.find ex
  have hit : P j := Nat.find_spec ex
  have no (s : ℕ) (h : s < j) : ¬ P s := Nat.find_min ex h
  obtain ⟨p,hp⟩ := hit
  have late : max T L < j := by
    by_contra! h
    have le : f^[j] n ≤ R := single_le_sum (f := fun t => f^[t] n)
      (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega : j < max T L + 1))
    have := exponent_le_number (f^[j] n) p
    omega
  have prime : p.Prime := by
    by_contra bad
    rw [Nat.factorization_eq_zero_of_not_prime _ bad] at hp
    omega
  have large : max C L < p := by
    by_contra! low
    have : (f^[j] n).factorization p ≤ D := hD p low prime j
    omega
  have high : A + k ≤ (f^[j] n).factorization p := by
    by_contra! h
    have := hole j p ((f^[j] n).factorization p - A) (by omega)
    omega
  obtain ⟨t,eq⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  refine ⟨t,by omega,p,by omega,prime,?_,?_,ht t (by omega)⟩
  · intro s hs q
    have small : (f^[s] n).factorization q < A :=
      lt_of_not_ge fun h => no s (by omega) ⟨q,h⟩
    rw [show t+1=j from eq.symm]
    omega
  · intro q h
    by_contra! low
    have pos : 0 < (f^[t] n).factorization q :=
      h.trans_le (exponent_le_number _ _)
    have pq : q.Prime := by
      by_contra bad
      rw [Nat.factorization_eq_zero_of_not_prime _ bad] at pos
      omega
    have bound : (f^[t] n).factorization q ≤ C := hC q low pq t
    have dv : p ∣ (f^[t] n).factorization q :=
      Nat.dvd_of_mem_primeFactors (by rw [← Nat.support_factorization, Finsupp.mem_support_iff]; exact h.ne')
    have := Nat.le_of_dvd pos dv
    omega

/-- Persistence everywhere, with an absolute loss of at most three,
uniform in the prime label. The first prime is immaterial here. -/
lemma persistent {n : ℕ}
    (b : ∀ r : ℕ, r.Prime → ∃ B, ∀ t : ℕ, (f^[t] n).factorization r ≤ B) :
    ∃ T : ℕ, ∀ t ≥ T, ∀ q : ℕ, q ≠ 2 → ∀ s ≥ t,
      (f^[t] n).factorization q ≤ (f^[s] n).factorization q + 3 := by
  obtain ⟨U,hu⟩ := eventual_parity (n := n) (b 2 Nat.prime_two)
  obtain ⟨V,hv⟩ := common_barriers (n := n) (b 2 Nat.prime_two)
  refine ⟨max U V, ?_⟩
  intro t ht q ne s h
  let k := (f^[t] n).factorization q / 4
  by_cases e : k = 0
  · dsimp [k] at e
    omega
  have large : 4*k < (f^[t] n).factorization q := by
    have low : 4*k ≤ (f^[t] n).factorization q := by dsimp [k]; omega
    by_contra! h
    have mem : q ∈ (f^[t] n).primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]
      omega
    exact (hu t (by omega)).1 q mem ne
      (show 4 ∣ (f^[t] n).factorization q from ⟨k,by omega⟩)
  have fwd : 4*k < (f^[s] n).factorization q := hv t (by omega) q ne k (by omega) large s h
  dsimp [k] at *
  omega

lemma positivity_of_input {x p q : ℕ} (h : 0 < (x.factorization q).factorization p) :
    p ≤ x.factorization q ∧ q ∈ x.primeFactors := by
  have pos := h.trans_le (exponent_le_number _ _)
  have dv : p ∣ x.factorization q :=
    Nat.dvd_of_mem_primeFactors (by rw [← Nat.support_factorization, Finsupp.mem_support_iff]; exact h.ne')
  exact ⟨Nat.le_of_dvd pos dv,by rw [← Nat.support_factorization, Finsupp.mem_support_iff]; exact pos.ne'⟩

/-- Among odd labels of height greater than one there are at most two
which receive nothing in the current update. -/
lemma no_input {n : ℕ}
    (b : ∀ r : ℕ, r.Prime → ∃ B, ∀ t : ℕ, (f^[t] n).factorization r ≤ B) :
    ∃ T : ℕ, ∀ t ≥ T,
      ((f^[t] n).primeFactors.filter fun q => q ≠ 2 ∧ 1 < (f^[t] n).factorization q ∧
        (∑ r ∈ (f^[t] n).primeFactors, ((f^[t] n).factorization r).factorization q) = 0).card ≤ 2 := by
  obtain ⟨T,ht⟩ := eventual_parity (n := n) (b 2 Nat.prime_two)
  let W (s : ℕ) := (f^[s] n).primeFactors.filter fun q => q ≠ 2 ∧ 2 ∣ (f^[s] n).factorization q
  have small (s : ℕ) (h : T ≤ s) : (W s).card ≤ 1 := by
    apply card_le_one.mpr
    intro q hq r hr
    obtain ⟨a,u,v⟩ := mem_filter.mp hq
    obtain ⟨a',u',v'⟩ := mem_filter.mp hr
    exact (ht s h).2 q a r a' u u' v v'
  refine ⟨T,fun t h => ?_⟩
  refine le_trans (card_le_card ?_) ((card_union_le (W t) (W (t+1))).trans
    (Nat.add_le_add (small t h) (small (t+1) (by omega))))
  intro q hq
  obtain ⟨m,ne,high,no⟩ := mem_filter.mp hq
  by_cases even : 2 ∣ (f^[t] n).factorization q
  · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨m,ne,even⟩))
  have eq := next n t q
  rw [no] at eq
  have mem : q ∈ (f^[t+1] n).primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem,ne,by omega⟩))

/-- The gap can be fixed while the label cutoff P tends to infinity.
The first exponent beyond P to reach the gap can only draw from labels
at most P. Every contributing label stays large from then on. -/
lemma label_record {n : ℕ}
    (b : ∀ r : ℕ, r.Prime → ∃ B, ∀ t : ℕ, (f^[t] n).factorization r ≤ B)
    (esc : ∀ M : ℕ, ∃ t p : ℕ, M < (f^[t] n).factorization p)
    (L k : ℕ) :
    ∃ A > L, ∀ P ≥ A, ∃ t ≥ L, ∃ p > P, p.Prime ∧
      (∀ s ≤ t, ∀ q > P, (f^[s] n).factorization q < A) ∧
      A + k ≤ (f^[t+1] n).factorization p ∧
      (∀ q : ℕ, 0 < ((f^[t] n).factorization q).factorization p →
        L < q ∧ q ≤ P ∧ ∀ u ≥ t, p ≤ (f^[u] n).factorization q + 3) ∧
      (∀ u ≥ t+1, A+k ≤ (f^[u] n).factorization p + 3) := by
  classical
  have neg : ¬ ∃ p : ℕ, p.Prime ∧ ¬ ∃ B, ∀ t : ℕ, (f^[t] n).factorization p ≤ B :=
    fun ⟨p,h,u⟩ => u (b p h)
  obtain ⟨C,hC⟩ := bounded_on_initial (n := n) neg (max 2 L)
  obtain ⟨T,ht⟩ := persistent b
  let R := ∑ t ∈ range (max T L + 1), f^[t] n
  obtain ⟨A,hA,hole⟩ := blocks b k (max R (max C (max 2 L)))
  refine ⟨A,by omega,?_⟩
  intro P large
  let Q (t : ℕ) := ∃ p > P, A ≤ (f^[t] n).factorization p
  have ex : ∃ t, Q t := by
    obtain ⟨D,hD⟩ := bounded_on_initial (n := n) neg P
    obtain ⟨t,p,h⟩ := esc (max D A)
    have prime : p.Prime := by
      by_contra hn
      rw [Nat.factorization_eq_zero_of_not_prime _ hn] at h
      omega
    refine ⟨t,p,?_,by omega⟩
    by_contra! e
    have : (f^[t] n).factorization p ≤ D := hD p e prime t
    omega
  let j := Nat.find ex
  have hit : Q j := Nat.find_spec ex
  obtain ⟨p,pp,hp⟩ := hit
  have late : max T L < j := by
    by_contra! h
    have le : f^[j] n ≤ R := single_le_sum (f := fun t => f^[t] n)
      (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega : j < max T L + 1))
    have := exponent_le_number (f^[j] n) p
    omega
  have prime : p.Prime := by
    by_contra bad
    rw [Nat.factorization_eq_zero_of_not_prime _ bad] at hp
    omega
  obtain ⟨t,eq⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  have start : j = t+1 := eq
  have low (s : ℕ) (hs : s ≤ t) (q : ℕ) (hq : P < q) :
      (f^[s] n).factorization q < A := by
    by_contra! big
    exact Nat.find_min ex (show s < j by omega) ⟨q,hq,big⟩
  have high : A + k ≤ (f^[j] n).factorization p := by
    by_contra! h
    have := hole j p ((f^[j] n).factorization p - A) (by omega)
    omega
  rw [start] at high
  refine ⟨t,by omega,p,pp,prime,low,high,?_,fun u hu => high.trans (ht _ (by omega) p (by omega) u hu)⟩
  intro q h
  obtain ⟨mass,hq⟩ := positivity_of_input h
  have lower : max 2 L < q := by
    by_contra! small
    have : (f^[t] n).factorization q ≤ C := hC q small (Nat.prime_of_mem_primeFactors hq) t
    omega
  exact ⟨by omega,le_of_not_gt (fun e => by have := low t le_rfl q e; omega),
    fun u hu => mass.trans (ht t (by omega) q (by omega) u hu)⟩

lemma burst {x p k : ℕ} (big : k*k < ∑ q ∈ x.primeFactors, (x.factorization q).factorization p) :
    (∃ q ∈ x.primeFactors, k < (x.factorization q).factorization p) ∨
    k < (x.primeFactors.filter fun q => 0 < (x.factorization q).factorization p).card := by
  by_cases e : ∃ q ∈ x.primeFactors, k < (x.factorization q).factorization p
  · exact Or.inl e
  push Not at e
  right
  by_contra! few
  let S := x.primeFactors.filter fun q => 0 < (x.factorization q).factorization p
  apply big.not_ge
  calc
    _ = ∑ q ∈ S, (x.factorization q).factorization p := by
      symm
      apply sum_subset (filter_subset _ _)
      intro q hq h
      exact Nat.eq_zero_of_not_pos fun h' => h (mem_filter.mpr ⟨hq,h'⟩)
    _ ≤ ∑ _ ∈ S, k := sum_le_sum fun q hq => e q (mem_filter.mp hq).1
    _ = S.card * k := by simp
    _ ≤ k * k := Nat.mul_le_mul_right k few

/-- For every sufficiently large integer cut y, one of two persistent
obstructions holds. A prime up to y+3 has height exceeding (y+3)^d,
or more than d primes below y have already reached height y for good.
The threshold depends on the orbit and on d, not on y. -/
theorem every_cut {n : ℕ}
    (b : ∀ r : ℕ, r.Prime → ∃ B, ∀ t : ℕ, (f^[t] n).factorization r ≤ B)
    (esc : ∀ M : ℕ, ∃ t p : ℕ, M < (f^[t] n).factorization p)
    (d : ℕ) :
    ∃ Y : ℕ, ∀ y ≥ Y,
      (∃ q ≤ y+3, q.Prime ∧ ∃ t : ℕ, ∀ s ≥ t,
        (y+3)^d < (f^[s] n).factorization q) ∨
      (∃ S : Finset ℕ, d < S.card ∧ ∃ t : ℕ, ∀ q ∈ S, q.Prime ∧ q < y ∧
        ∀ s ≥ t, y < (f^[s] n).factorization q) := by
  let k := d+4
  obtain ⟨T,ht⟩ := persistent b
  obtain ⟨A,hA,h⟩ := label_record b esc (max T 3) (k*k)
  refine ⟨A, fun y hy => ?_⟩
  obtain ⟨t,late,p,hp,prime,low,high,parents,_⟩ := h (y+3) (by omega)
  have prior := low t le_rfl p hp
  have big : k*k < ∑ q ∈ (f^[t] n).primeFactors,
      ((f^[t] n).factorization q).factorization p := by
    rw [next] at high
    omega
  rcases burst big with ⟨q,hq,power⟩|lot
  · obtain ⟨_,qle,_⟩ := parents q (by omega)
    have pq := Nat.prime_of_mem_primeFactors hq
    have pos := pq.factorization_pos_of_dvd
      (Nat.mem_primeFactors.mp hq).2.2 (Nat.dvd_of_mem_primeFactors hq)
    have le : p^(d+1) ≤ (f^[t] n).factorization q :=
      Nat.le_of_dvd pos ((prime.pow_dvd_iff_le_factorization pos.ne').mpr (by dsimp [k] at power; omega))
    left
    refine ⟨q,qle,pq,t,fun s hs => ?_⟩
    have keep : (f^[t] n).factorization q ≤ (f^[s] n).factorization q + 3 := by
      exact ht t (by omega) q (by have := (parents q (by omega)).1; omega) s hs
    have z := Nat.pow_le_pow_left (show y+3 ≤ p by omega) d
    have pd : 1 ≤ p^d := Nat.one_le_pow _ _ prime.pos
    rw [pow_succ] at le
    nlinarith
  · let U := (f^[t] n).primeFactors.filter fun q =>
      0 < ((f^[t] n).factorization q).factorization p
    have many : k < U.card := lot
    have size : (Ico y (y+4)).card = 4 := by rw [Nat.card_Ico]; omega
    right
    refine ⟨U \ Ico y (y+4),?_,t,?_⟩
    · have hsize := le_card_sdiff (Ico y (y+4)) U
      dsimp [k] at many
      omega
    · intro q hq
      obtain ⟨m,notin⟩ := mem_sdiff.mp hq
      obtain ⟨mem,donor⟩ := mem_filter.mp m
      obtain ⟨_,qle,stable⟩ := parents q donor
      rw [mem_Ico] at notin
      exact ⟨Nat.prime_of_mem_primeFactors mem,by omega,fun s hs => by have := stable s hs; omega⟩

/-- For every sufficiently large y, the sum of exponents of primes
up to y+3 must eventually exceed any specified linear function of y. -/
theorem sum_growth {n : ℕ}
    (b : ∀ r : ℕ, r.Prime → ∃ B, ∀ t : ℕ, (f^[t] n).factorization r ≤ B)
    (esc : ∀ M : ℕ, ∃ t p : ℕ, M < (f^[t] n).factorization p)
    (d : ℕ) :
    ∃ Y : ℕ, ∀ y ≥ Y, ∃ T : ℕ, ∀ t ≥ T,
      d*y < ∑ q ∈ range (y+4), (f^[t] n).factorization q := by
  obtain ⟨Y,h⟩ := every_cut b esc (d+2)
  refine ⟨max Y (d+1), fun y hy => ?_⟩
  rcases h y (by omega) with ⟨q,hq,_,T,hT⟩|⟨S,m,T,hT⟩
  · refine ⟨T,fun t ht => ?_⟩
    have le : d*y ≤ (y+3)^(d+2) :=
      (show d*y ≤ (y+3)^2 by nlinarith [show d ≤ y by omega]).trans (Nat.pow_le_pow_right (by omega) (by omega))
    exact (le.trans_lt (hT t ht)).trans_le
      (single_le_sum (f := fun q => (f^[t] n).factorization q)
        (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega : q < y+4)))
  · refine ⟨T,fun t ht => ?_⟩
    have sub : S ⊆ range (y+4) := fun q hq => mem_range.mpr (by have := (hT q hq).2.1; omega)
    calc
      _ < S.card*y := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      _ = ∑ _ ∈ S, y := by simp
      _ ≤ ∑ q ∈ S, (f^[t] n).factorization q := sum_le_sum fun q hq => ((hT q hq).2.2 t ht).le
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)

/-- Only need occasional caps at arbitrarily large individual cuts.
Neither a bound uniform in time nor bounded jumps are assumed. -/
theorem occasional_caps {n C : ℕ}
    (b : ∀ r : ℕ, r.Prime → ∃ B, ∀ t : ℕ, (f^[t] n).factorization r ≤ B)
    (caps : ∀ Y : ℕ, ∃ y ≥ Y, ∀ T : ℕ, ∃ t ≥ T,
      (∀ q ≤ y+3, q.Prime → (f^[t] n).factorization q ≤ (y+3)^C) ∧
      ((range y).filter fun q => y < (f^[t] n).factorization q).card ≤ C) :
    ∃ B : ℕ, ∀ t p : ℕ, (f^[t] n).factorization p ≤ B := by
  by_contra! h
  obtain ⟨Y,hY⟩ := every_cut b h C
  obtain ⟨y,hy,hit⟩ := caps Y
  rcases hY y hy with ⟨q,hq,p,T,hT⟩|⟨S,m,T,hT⟩
  · obtain ⟨t,ht,le,_⟩ := hit T
    exact (hT t ht).not_ge (le q hq p)
  · obtain ⟨t,ht,_,le⟩ := hit T
    exact m.not_ge ((card_le_card fun q hq => mem_filter.mpr
      ⟨mem_range.mpr (hT q hq).2.1,(hT q hq).2.2 t ht⟩).trans le)

/-- The gap is fixed before we vary the cutoff. If an individual
upward transfer into a new label cannot be very large, then a wide
simultaneous transfer occurs at every sufficiently large cutoff. -/
theorem packets {n : ℕ}
    (b : ∀ r : ℕ, r.Prime → ∃ B, ∀ t : ℕ, (f^[t] n).factorization r ≤ B)
    (esc : ∀ M : ℕ, ∃ t p : ℕ, M < (f^[t] n).factorization p) :
    (∀ d : ℕ, ∃ t ≥ d, ∃ p : ℕ, p.Prime ∧ ∃ q ∈ (f^[t] n).primeFactors,
      d < q ∧ q < p ∧ (∀ s ≤ t, (f^[s] n).factorization p < q) ∧
      (∀ s ≤ t, ∀ u ≥ t+1,
        (f^[s] n).factorization p + d < (f^[u] n).factorization p) ∧
      (∀ u ≥ t, p^d ≤ (f^[u] n).factorization q) ∧
      d < ((f^[t] n).factorization q).factorization p) ∨
    (∀ d : ℕ, ∃ A > d, ∃ Y ≥ A, ∀ y ≥ Y,
      ∃ t ≥ d, ∃ p > y+3, p.Prime ∧
      (∀ s ≤ t, ∀ r > y+3, (f^[s] n).factorization r < A) ∧
      (∀ s ≥ t+1, A+d ≤ (f^[s] n).factorization p) ∧
      ∃ S : Finset ℕ, d < S.card ∧ ∀ q ∈ S, q.Prime ∧ A < q ∧ q < y ∧
        p ∣ (f^[t] n).factorization q ∧ 0 < (f^[t] n).factorization q ∧
        (f^[t] n).factorization q ≤ (f^[t+1] n).factorization q ∧
        (∀ s ≥ t, p ≤ (f^[s] n).factorization q + 3)) := by
  by_cases heavy :
    (∀ d : ℕ, ∃ t ≥ d, ∃ p : ℕ, p.Prime ∧ ∃ q ∈ (f^[t] n).primeFactors,
      d < q ∧ q < p ∧ (∀ s ≤ t, (f^[s] n).factorization p < q) ∧
      (∀ s ≤ t, ∀ u ≥ t+1,
        (f^[s] n).factorization p + d < (f^[u] n).factorization p) ∧
      (∀ u ≥ t, p^d ≤ (f^[u] n).factorization q) ∧
      d < ((f^[t] n).factorization q).factorization p)
  · exact Or.inl heavy
  right
  push Not at heavy
  obtain ⟨D,hD⟩ := heavy
  obtain ⟨T,ht⟩ := no_input b
  obtain ⟨V,hv⟩ := persistent b
  intro d
  let k := d + D + 7
  have dk : D ≤ k := by dsimp [k]; omega
  have k2 : d + D + 6 < k*k := by dsimp [k]; nlinarith
  obtain ⟨A,hA,h⟩ := label_record b esc (max (max T V) k) (k*k)
  have neg : ¬ ∃ p : ℕ, p.Prime ∧ ¬ ∃ B, ∀ t : ℕ, (f^[t] n).factorization p ≤ B :=
    fun ⟨p,h,u⟩ => u (b p h)
  obtain ⟨C,hC⟩ := bounded_on_initial (n := n) neg A
  refine ⟨A,by dsimp [k] at *; omega,max C A,by omega,?_⟩
  intro y hy
  obtain ⟨t,late,p,hp,prime,low,high,parents,stay⟩ := h (y+3) (by omega)
  have prior := low t le_rfl p hp
  have dt : d ≤ t := by dsimp [k] at *; omega
  have p2 : 2 < p := by omega
  have big : k*k < ∑ q ∈ (f^[t] n).primeFactors,
      ((f^[t] n).factorization q).factorization p := by
    rw [next] at high
    omega
  have donors (q : ℕ) (u : 0 < ((f^[t] n).factorization q).factorization p) :
      A < q ∧ q ≤ y+3 := by
    obtain ⟨m,hq⟩ := positivity_of_input u
    refine ⟨?_,(parents q u).2.1⟩
    by_contra! e
    have le : (f^[t] n).factorization q ≤ C := hC q e (Nat.prime_of_mem_primeFactors hq) t
    omega
  rcases burst big with ⟨q,hq,power⟩|lot
  · obtain ⟨qa,qp⟩ := donors q (by omega)
    have strong : ∀ u ≥ t, p^D ≤ (f^[u] n).factorization q := by
      intro u hu
      have stable := hv t (by omega) q (by omega) u hu
      have pos := (positivity_of_input (x := f^[t] n) (p := p) (q := q) (by omega)).1
      have le : p^(D+1) ≤ (f^[t] n).factorization q :=
        Nat.le_of_dvd (by omega) ((prime.pow_dvd_iff_le_factorization (by omega)).mpr (by omega))
      have pd : 1 ≤ p^D := Nat.one_le_pow _ _ prime.pos
      have upper : 5 ≤ p := by omega
      rw [pow_succ] at le
      nlinarith
    have cap := hD t (by omega) p prime q hq (by omega) (by omega)
      (fun s hs => (low s hs p hp).trans qa)
      (fun s hs u hu => by have := low s hs p hp; have := stay u hu; omega) strong
    omega
  let W := (f^[t] n).primeFactors.filter fun q =>
      0 < ((f^[t] n).factorization q).factorization p
  let Z := (f^[t] n).primeFactors.filter fun q => q ≠ 2 ∧ 1 < (f^[t] n).factorization q ∧
    (∑ r ∈ (f^[t] n).primeFactors, ((f^[t] n).factorization r).factorization q) = 0
  have small : Z.card ≤ 2 := ht t (by omega)
  have many : k < W.card := lot
  refine ⟨t,dt,p,hp,prime,low,fun s hs => by have := stay s hs; omega,
    (W \ Ico y (y+4)) \ Z,?_,?_⟩
  · have size : (Ico y (y+4)).card = 4 := by rw [Nat.card_Ico]; omega
    have := le_card_sdiff (Ico y (y+4)) W
    have := le_card_sdiff Z (W \ Ico y (y+4))
    dsimp [k] at many
    omega
  intro q hq
  obtain ⟨good,nz⟩ := mem_sdiff.mp hq
  obtain ⟨m,notin⟩ := mem_sdiff.mp good
  obtain ⟨mem,donor⟩ := mem_filter.mp m
  obtain ⟨qa,qp⟩ := donors q donor
  rw [mem_Ico] at notin
  have mass := (positivity_of_input donor).1
  have dv : p ∣ (f^[t] n).factorization q :=
    Nat.dvd_of_mem_primeFactors (by rw [← Nat.support_factorization, Finsupp.mem_support_iff]; exact donor.ne')
  have pos : 0 < (∑ r ∈ (f^[t] n).primeFactors, ((f^[t] n).factorization r).factorization q) := by
    by_contra! e
    exact nz (mem_filter.mpr ⟨mem,by omega,by omega,by omega⟩)
  exact ⟨Nat.prime_of_mem_primeFactors mem,qa,by omega,dv,by omega,
    by rw [next]; omega,(parents q donor).2.2⟩

lemma heights {n : ℕ} (u : ∀ B : ℕ, ∃ t p q : ℕ, q ∈ (f^[t] n).primeFactors ∧
    B < ((f^[t] n).factorization q).factorization p) :
    ∀ B : ℕ, ∃ t q : ℕ, B < (f^[t] n).factorization q := by
  intro B
  obtain ⟨t,p,q,_,v⟩ := u B
  exact ⟨t,q,v.trans_le (exponent_le_number _ _)⟩

/-- An arbitrarily large prime-power transfer q to p with q smaller than p.
It starts a new record for p, separated from all earlier values forever.
The donor itself must stay above a power of the larger prime. -/
def H1 : Prop :=
  ∀ n : ℕ,
    (∀ d : ℕ, ∃ t ≥ d, ∃ p : ℕ, p.Prime ∧ ∃ q ∈ (f^[t] n).primeFactors,
      d < q ∧ q < p ∧ (∀ s ≤ t, (f^[s] n).factorization p < q) ∧
      (∀ s ≤ t, ∀ u ≥ t+1,
        (f^[s] n).factorization p + d < (f^[u] n).factorization p) ∧
      (∀ u ≥ t, p^d ≤ (f^[u] n).factorization q) ∧
      d < ((f^[t] n).factorization q).factorization p) →
    ∃ r : ℕ, r.Prime ∧ ¬ ∃ B, ∀ t : ℕ, (f^[t] n).factorization r ≤ B

/-- The remaining wide transfer case. At every sufficiently large cut y,
one p above the cut is fed simultaneously by many nondecreasing
coordinates below it, each of which stays high forever. -/
def H2 : Prop :=
  ∀ n : ℕ,
    (∀ B : ℕ, ∃ t p q : ℕ, q ∈ (f^[t] n).primeFactors ∧
      B < ((f^[t] n).factorization q).factorization p) →
    (∀ d : ℕ, ∃ A > d, ∃ Y ≥ A, ∀ y ≥ Y,
      ∃ t ≥ d, ∃ p > y+3, p.Prime ∧
      (∀ s ≤ t, ∀ r > y+3, (f^[s] n).factorization r < A) ∧
      (∀ s ≥ t+1, A+d ≤ (f^[s] n).factorization p) ∧
      ∃ S : Finset ℕ, d < S.card ∧ ∀ q ∈ S, q.Prime ∧ A < q ∧ q < y ∧
        p ∣ (f^[t] n).factorization q ∧ 0 < (f^[t] n).factorization q ∧
        (f^[t] n).factorization q ≤ (f^[t+1] n).factorization q ∧
        (∀ s ≥ t, p ≤ (f^[s] n).factorization q + 3)) →
    ∃ r : ℕ, r.Prime ∧ ¬ ∃ B, ∀ t : ℕ, (f^[t] n).factorization r ≤ B

theorem main : H1 → H2 → OMA.R_mo_152946_R1.H1 := by
  intro heavy wide n u
  change ∀ B : ℕ, ∃ t p q : ℕ, q ∈ (f^[t] n).primeFactors ∧
    B < ((f^[t] n).factorization q).factorization p at u
  change ∃ r : ℕ, r.Prime ∧ ¬ ∃ B, ∀ t : ℕ, (f^[t] n).factorization r ≤ B
  by_contra neg
  have b : ∀ r : ℕ, r.Prime → ∃ B, ∀ t : ℕ, (f^[t] n).factorization r ≤ B := by
    intro r pr
    by_contra h
    exact neg ⟨r,pr,h⟩
  rcases packets b (heights u) with a|a
  · exact neg (heavy n a)
  · exact neg (wide n u a)

end OMA.R_mo_152946_R1_H1_R1

