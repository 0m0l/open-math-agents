import OMAReductions.R_oeis_a365339_R1

/-!
# The last prime compatible with a monotone totient subsequence

Credit: @jade-42

Pollack, Pomerance and Treviño discuss a prime-free competitor and a run of
composites following a prime in section 9 of *Sets of monotonicity for Euler's
totient function*. Here the last prime that could be inserted splits the two
cases. Every later prime must be blocked by a nonprime in the candidate set:
if p < c, putting p before c fails exactly when φ(c) + 1 < p. Points before
p are automatically compatible with it. The finite cutoff lies in the range
covered by their Table 9.1.
-/

namespace OMA.R_oeis_a365339_R1_H2_R1

open Finset Filter OMA.S_oeis_a365339

/-- One finite upper bound. Monotonicity of the excess gives all earlier bounds. -/
def H1 : Prop := g 50000 ≤ Nat.primeCounting 50000 + 64

/-- When every prime above the cutoff is blocked, only the indicated small
primes can join the nonprime set C. Here C is allowed to contain 1. -/
def H2 : Prop := ∀ N : ℕ, 50000 < N → ∀ C : Finset ℕ,
  C ⊆ Icc 1 N → (∀ c ∈ C, ¬ Nat.Prime c) → MonotoneOn Nat.totient (C : Set ℕ) →
  (∀ q ∈ Nat.primesLE N, 50000 < q → ∃ c ∈ C, q < c ∧ c.totient + 1 < q) →
  C.card + ((Nat.primesLE 50000).filter
    (fun p => ∀ c ∈ C, p < c → p ≤ c.totient + 1)).card ≤ Nat.primeCounting N + 64

/-- After an insertable prime p, a nonprime run blocking every later prime
must cost at least its length in omitted primes. -/
def H3 : Prop := ∀ p N : ℕ, 50000 < p → p.Prime → p ≤ N → ∀ C : Finset ℕ,
  C ⊆ Ioc p N → (∀ c ∈ C, ¬ Nat.Prime c) → MonotoneOn Nat.totient (C : Set ℕ) →
  (∀ c ∈ C, p ≤ c.totient + 1) →
  (∀ q ∈ Nat.primesLE N, p < q → ∃ c ∈ C, q < c ∧ c.totient + 1 < q) →
  C.card + Nat.primeCounting p ≤ Nat.primeCounting N

theorem card_le_g {N : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Icc 1 N) (hm : MonotoneOn Nat.totient (A : Set ℕ)) : A.card ≤ g N := by
  apply le_csSup (s := {k | ∃ S : Finset ℕ, S ⊆ Icc 1 N ∧
    MonotoneOn Nat.totient (S : Set ℕ) ∧ S.card = k})
  · refine ⟨(Icc 1 N).card, ?_⟩
    rintro k ⟨S, hS, _, rfl⟩
    exact card_le_card hS
  · exact ⟨A, hA, hm, rfl⟩

theorem bound_sets (base : H1) (shadow : H2) (run : H3) (N : ℕ) :
    ∀ A : Finset ℕ, A ⊆ Icc 1 N → MonotoneOn Nat.totient (A : Set ℕ) →
      A.card ≤ Nat.primeCounting N + 64 := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro A hA hm
    by_cases early : N ≤ 50000
    · have h := OMA.R_oeis_a365339_R1.prime_excess_monotone early
      have h' := card_le_g hA hm
      change g 50000 ≤ Nat.primeCounting 50000 + 64 at base
      omega
    have large : 50000 < N := by omega
    let C := A.filter (fun c => ¬ c.Prime)
    let ok (q : ℕ) := ∀ c ∈ C, q < c → q ≤ c.totient + 1
    let P := (Nat.primesLE N).filter (fun q => 50000 < q ∧ ok q)
    have chosen {q : ℕ} (hq : q ∈ A) (prime : q.Prime) : ok q := by
      intro c hc lt
      have m := hm hq (mem_filter.mp hc).1 lt.le
      rw [Nat.totient_prime prime] at m
      omega
    have blocked {q : ℕ} (h : ¬ ok q) : ∃ c ∈ C, q < c ∧ c.totient + 1 < q := by
      simpa [ok, not_forall, not_le] using h
    by_cases hex : P.Nonempty
    · let p := P.max' hex
      have hpin := P.max'_mem hex
      change p ∈ P at hpin
      obtain ⟨hpN, hpbig, hpok⟩ := mem_filter.mp hpin
      obtain ⟨hp_le, hprime⟩ := Nat.mem_primesLE.mp hpN
      have hblock {q : ℕ} (hq : q ∈ Nat.primesLE N) (hpq : p < q) :
          ∃ c ∈ C, q < c ∧ c.totient + 1 < q := by
        apply blocked
        intro good
        have hqin : q ∈ P := mem_filter.mpr ⟨hq, hpbig.trans hpq, good⟩
        exact hpq.not_ge (P.le_max' q hqin)
      let R := A.filter (fun a => p < a)
      have rsub : R ⊆ Ioc p N := by
        intro c hc
        obtain ⟨ha, hpc⟩ := mem_filter.mp hc
        exact mem_Ioc.mpr ⟨hpc, (mem_Icc.mp (hA ha)).2⟩
      have rcomp {c : ℕ} (hc : c ∈ R) : c ∈ C := by
        obtain ⟨ha, hpc⟩ := mem_filter.mp hc
        refine mem_filter.mpr ⟨ha, fun prime => ?_⟩
        have hqin : c ∈ P := mem_filter.mpr
          ⟨Nat.mem_primesLE.mpr ⟨(mem_Icc.mp (hA ha)).2, prime⟩, hpbig.trans hpc,
            chosen ha prime⟩
        exact hpc.not_ge (P.le_max' c hqin)
      have hr := run p N hpbig hprime hp_le R rsub
        (fun _ hc => (mem_filter.mp (rcomp hc)).2)
        (hm.mono (by intro x hx; exact (mem_filter.mp hx).1))
        (fun _ hc => hpok _ (rcomp hc) (mem_filter.mp hc).2)
        (by
          intro q hq pq
          obtain ⟨c, hc, qc, bad⟩ := hblock hq pq
          exact ⟨c, mem_filter.mpr ⟨(mem_filter.mp hc).1, pq.trans qc⟩, qc, bad⟩)
      let L := A.filter (fun a => a < p)
      have hl := ih (p-1) (by omega) L
        (by
          intro a ha
          obtain ⟨h, lt⟩ := mem_filter.mp ha
          exact mem_Icc.mpr ⟨(mem_Icc.mp (hA h)).1, by omega⟩)
        (hm.mono (by intro x hx; exact (mem_filter.mp hx).1))
      have incl : A ⊆ insert p (L ∪ R) := by
        intro a ha
        rcases lt_trichotomy a p with lt | rfl | gt
        · exact mem_insert_of_mem (mem_union_left _ (mem_filter.mpr ⟨ha, lt⟩))
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_union_right _ (mem_filter.mpr ⟨ha, gt⟩))
      have size := (card_le_card incl).trans (card_insert_le _ _)
      have both := card_union_le L R
      have inc : Nat.primeCounting p = Nat.primeCounting (p-1) + 1 := by
        rw [Nat.primeCounting_sub_one]
        exact Nat.count_succ_eq_succ_count hprime
      omega
    · have allbad : ∀ q ∈ Nat.primesLE N, 50000 < q → ∃ c ∈ C, q < c ∧ c.totient + 1 < q := by
        intro q hq hqbig
        exact blocked (fun good => hex ⟨q, mem_filter.mpr ⟨hq, hqbig, good⟩⟩)
      let S := (Nat.primesLE 50000).filter ok
      have hs := shadow N large C ((filter_subset _ _).trans hA)
        (fun _ hc => (mem_filter.mp hc).2)
        (hm.mono (by intro x hx; exact (mem_filter.mp hx).1)) allbad
      change C.card + S.card ≤ _ at hs
      have cover : A ⊆ C ∪ S := by
        intro a ha
        by_cases prime : a.Prime
        · have good := chosen ha prime
          have small : a ≤ 50000 := by
            by_contra! big
            exact hex ⟨a, mem_filter.mpr
              ⟨Nat.mem_primesLE.mpr ⟨(mem_Icc.mp (hA ha)).2, prime⟩, big, good⟩⟩
          exact mem_union_right _ (mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨small, prime⟩, good⟩)
        · exact mem_union_left _ (mem_filter.mpr ⟨ha, prime⟩)
      exact (card_le_card cover).trans ((card_union_le _ _).trans hs)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a365339_R1.H2 := by
  intro base shadow run
  apply Filter.Eventually.frequently
  apply Filter.Eventually.of_forall
  intro N
  unfold g
  apply csSup_le
  · refine ⟨0, ∅, empty_subset _, ?_, rfl⟩
    intro x hx
    simp at hx
  rintro k ⟨A, hA, hm, rfl⟩
  exact bound_sets base shadow run N A hA hm

end OMA.R_oeis_a365339_R1_H2_R1
