-- Credit: @MBimrose
import OMAStatements.S_oeis_a397128
import Mathlib

/-!
# Block-compatibility reduction of A397128 (lint-compliant inline version)

For a sequence `a`, write its prime support at `n` as `(a n).primeFactors` and
the run-start block as the inline term
`R a n = if n = 0 then (a 0).primeFactors else (a n).primeFactors \ (a (n-1)).primeFactors`.

The lemmas below prove, for every `Valid a`, the block decomposition of supports,
disjointness of consecutive blocks, `R k = A k ∩ A (k+1)`, and the equivalence
between the local greedy admissibility condition at `K ≥ 2` and block compatibility
`R (K-1) ⊆ T` and `Disjoint (R (K-2)) T` for `T = primeFactors m`.

H1 and H2 are the open block-compatibility statements for prime supports of size 2 and >=3.
H3 is the local greedy minimality theorem already established in the merged R2 reduction
(existence of a lexicographically least valid sequence, and `local_greedy_minimum` in
local-condition language).  The main theorem derives the target from H1,H2,H3: every
`m` satisfying `S m` has `m.primeFactors.card ≥ 2`, block compatibility produces arbitrarily
late local-admissible positions for `m`, local greedy minimality forces `a K < m` there,
and injectivity bounds the number of such positions by `m`.
-/

namespace OMA.A397128Blocks
open OMA.S_oeis_a397128

@[simp] lemma R_zero (a : ℕ → ℕ) : ((fun (a : ℕ → ℕ) (n : ℕ) => if n = 0 then (a 0).primeFactors else (a n).primeFactors \ (a (n - 1)).primeFactors) a 0) = ((a 0).primeFactors) := by simp
@[simp] lemma R_succ (a : ℕ → ℕ) (k : ℕ) : ((fun (a : ℕ → ℕ) (n : ℕ) => if n = 0 then (a 0).primeFactors else (a n).primeFactors \ (a (n - 1)).primeFactors) a (k + 1)) = ((a (k + 1)).primeFactors) \ ((a k).primeFactors) := by simp

lemma R_eq_diff_of_pos (a : ℕ → ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ((fun (a : ℕ → ℕ) (n : ℕ) => if n = 0 then (a 0).primeFactors else (a n).primeFactors \ (a (n - 1)).primeFactors) a k) = ((a k).primeFactors) \ ((a (k - 1)).primeFactors) := by
  obtain ⟨t, rfl⟩ : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
  simp

lemma mem_pf_pos {m p : ℕ} (hm : 0 < m) :
    p ∈ m.primeFactors ↔ p.Prime ∧ p ∣ m := by
  simp [Nat.mem_primeFactors, hm.ne']

lemma mem_A_iff {a : ℕ → ℕ} (hv : Valid a) (n p : ℕ) :
    p ∈ ((a n).primeFactors) ↔ p.Prime ∧ p ∣ a n := by
  have hn : 0 < a n := (hv.2.1 n).1
  simp [Nat.mem_primeFactors, hn.ne']

lemma no_three {a : ℕ → ℕ} (hv : Valid a) {p : ℕ} (hp : p.Prime) :
    ∀ n : ℕ, p ∣ a n → p ∣ a (n + 1) → p ∣ a (n + 2) → False := by
  intro n
  induction n with
  | zero =>
      intro h0 _ h2
      exact (hv.2.2 p hp 0 h0 (Or.inl rfl)).2 h2
  | succ n ih =>
      intro h0 h1 h2
      by_cases hprev : p ∣ a n
      · exact ih hprev h0 h1
      · exact (hv.2.2 p hp (n + 1) h0 (Or.inr hprev)).2 h2

lemma A_zero_subset_A_one {a : ℕ → ℕ} (hv : Valid a) : ((a 0).primeFactors) ⊆ ((a 1).primeFactors) := by
  intro p hp
  have hp' := (mem_A_iff hv 0 p).mp hp
  rw [mem_A_iff hv 1 p]
  exact ⟨hp'.1, (hv.2.2 p hp'.1 0 hp'.2 (Or.inl rfl)).1⟩

lemma R_subset_A (a : ℕ → ℕ) (k : ℕ) : ((fun (a : ℕ → ℕ) (n : ℕ) => if n = 0 then (a 0).primeFactors else (a n).primeFactors \ (a (n - 1)).primeFactors) a k) ⊆ ((a k).primeFactors) := by
  cases k with
  | zero => exact Finset.Subset.refl _
  | succ k => exact Finset.sdiff_subset

lemma R_subset_A_next {a : ℕ → ℕ} (hv : Valid a) (k : ℕ) : ((fun (a : ℕ → ℕ) (n : ℕ) => if n = 0 then (a 0).primeFactors else (a n).primeFactors \ (a (n - 1)).primeFactors) a k) ⊆ ((a (k + 1)).primeFactors) := by
  cases k with
  | zero =>
      intro p hp
      exact A_zero_subset_A_one hv hp
  | succ k =>
      intro p hp
      have hpA : p ∈ ((a (k + 1)).primeFactors) := (Finset.mem_sdiff.mp hp).1
      have hpnA : p ∉ ((a k).primeFactors) := (Finset.mem_sdiff.mp hp).2
      have hp' := (mem_A_iff hv (k + 1) p).mp hpA
      rw [mem_A_iff hv (k + 2) p]
      have hnot : ¬ p ∣ a ((k + 1) - 1) := by
        simpa using fun h => hpnA ((mem_A_iff hv k p).mpr ⟨hp'.1, h⟩)
      exact ⟨hp'.1, (hv.2.2 p hp'.1 (k + 1) hp'.2 (Or.inr hnot)).1⟩

theorem support_eq_union {a : ℕ → ℕ} (hv : Valid a) :
    ∀ n : ℕ, 1 ≤ n → ((a n).primeFactors) = ((fun (a : ℕ → ℕ) (n : ℕ) => if n = 0 then (a 0).primeFactors else (a n).primeFactors \ (a (n - 1)).primeFactors) a (n - 1)) ∪ ((fun (a : ℕ → ℕ) (n : ℕ) => if n = 0 then (a 0).primeFactors else (a n).primeFactors \ (a (n - 1)).primeFactors) a n) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  cases m with
  | zero =>
      ext p
      constructor
      · intro hp
        by_cases h0 : p ∈ ((a 0).primeFactors)
        · exact Finset.mem_union.mpr (Or.inl h0)
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hp, h0⟩))
      · intro hp
        rcases Finset.mem_union.mp hp with h0 | h1
        · exact A_zero_subset_A_one hv h0
        · exact (Finset.mem_sdiff.mp h1).1
  | succ m =>
      ext p
      constructor
      · intro hp
        by_cases hpA : p ∈ ((a (m + 1)).primeFactors)
        · have hpnot : p ∉ ((a m).primeFactors) := by
            intro hpm
            have hp' := (mem_A_iff hv (m + 2) p).mp hp
            have hp1 := (mem_A_iff hv (m + 1) p).mp hpA
            have hp0 := (mem_A_iff hv m p).mp hpm
            exact no_three hv hp0.1 m hp0.2 hp1.2 hp'.2
          exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hpA, hpnot⟩))
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hp, hpA⟩))
      · intro hp
        rcases Finset.mem_union.mp hp with h1 | h2
        · exact R_subset_A_next hv (m + 1) h1
        · exact (Finset.mem_sdiff.mp h2).1

theorem support_disjoint_blocks {a : ℕ → ℕ} (_hv : Valid a) :
    ∀ n : ℕ, 1 ≤ n → Disjoint (((fun (a : ℕ → ℕ) (n : ℕ) => if n = 0 then (a 0).primeFactors else (a n).primeFactors \ (a (n - 1)).primeFactors) a (n - 1))) (((fun (a : ℕ → ℕ) (n : ℕ) => if n = 0 then (a 0).primeFactors else (a n).primeFactors \ (a (n - 1)).primeFactors) a n)) := by
  intro n hn
  rw [Finset.disjoint_left]
  intro p h1 h2
  have hpA : p ∈ ((a (n - 1)).primeFactors) := by
    have h := R_subset_A a (n - 1) h1
    exact h
  have h2' : p ∈ ((a n).primeFactors) \ ((a (n - 1)).primeFactors) := by
    obtain ⟨t, ht⟩ : ∃ t, n = t + 1 := ⟨n - 1, by omega⟩
    have h2n : p ∈ ((fun (a : ℕ → ℕ) (n : ℕ) => if n = 0 then (a 0).primeFactors else (a n).primeFactors \ (a (n - 1)).primeFactors) a (n - 1 + 1)) := by simpa [ht] using h2
    simpa [ht, R_succ] using h2n
  exact (Finset.mem_sdiff.mp h2').2 hpA

theorem R_inter_A_next_eq {a : ℕ → ℕ} (hv : Valid a) (k : ℕ) :
    ((fun (a : ℕ → ℕ) (n : ℕ) => if n = 0 then (a 0).primeFactors else (a n).primeFactors \ (a (n - 1)).primeFactors) a k) = ((a k).primeFactors) ∩ ((a (k + 1)).primeFactors) := by
  ext p
  constructor
  · intro hp
    exact Finset.mem_inter.mpr ⟨R_subset_A a k hp, R_subset_A_next hv k hp⟩
  · intro hp
    have hA := (Finset.mem_inter.mp hp).1
    have hA1 := (Finset.mem_inter.mp hp).2
    cases k with
    | zero => simpa using hA
    | succ k =>
        have hnot : p ∉ ((a k).primeFactors) := by
          intro hAk
          have hp' := (mem_A_iff hv (k + 1) p).mp hA
          have hp1 := (mem_A_iff hv k p).mp hAk
          have hp2 := (mem_A_iff hv (k + 2) p).mp hA1
          exact no_three hv hp1.1 k hp1.2 hp'.2 hp2.2
        exact Finset.mem_sdiff.mpr ⟨hA, hnot⟩

theorem R_disjoint_R_prev {a : ℕ → ℕ} (_hv : Valid a) (k : ℕ) :
    Disjoint (((fun (a : ℕ → ℕ) (n : ℕ) => if n = 0 then (a 0).primeFactors else (a n).primeFactors \ (a (n - 1)).primeFactors) a (k + 1))) (((fun (a : ℕ → ℕ) (n : ℕ) => if n = 0 then (a 0).primeFactors else (a n).primeFactors \ (a (n - 1)).primeFactors) a k)) := by
  rw [Finset.disjoint_left]
  intro p h1 h2
  have hA : p ∈ ((a k).primeFactors) := R_subset_A a k h2
  exact (Finset.mem_sdiff.mp h1).2 hA

theorem R_disjoint_R_two_prev {a : ℕ → ℕ} (hv : Valid a) (k : ℕ) :
    Disjoint (((fun (a : ℕ → ℕ) (n : ℕ) => if n = 0 then (a 0).primeFactors else (a n).primeFactors \ (a (n - 1)).primeFactors) a (k + 2))) (((fun (a : ℕ → ℕ) (n : ℕ) => if n = 0 then (a 0).primeFactors else (a n).primeFactors \ (a (n - 1)).primeFactors) a k)) := by
  rw [Finset.disjoint_left]
  intro p h1 h2
  have hsub : ((fun (a : ℕ → ℕ) (n : ℕ) => if n = 0 then (a 0).primeFactors else (a n).primeFactors \ (a (n - 1)).primeFactors) a k) ⊆ ((a (k + 1)).primeFactors) := R_subset_A_next hv k
  exact (Finset.mem_sdiff.mp h1).2 (hsub h2)

/-- Local greedy admissibility of positive `m` at step `K ≥ 2`, in block language. -/
theorem local_cond_iff_blocks {a : ℕ → ℕ} (hv : Valid a) {K m : ℕ} (hK : 2 ≤ K)
    (hm : 0 < m) :
    (∀ p : ℕ, p.Prime → 0 < K → p ∣ a (K - 1) →
      (p ∣ m ↔ K = 1 ∨ ¬ p ∣ a (K - 2))) ↔
    ((fun (a : ℕ → ℕ) (n : ℕ) => if n = 0 then (a 0).primeFactors else (a n).primeFactors \ (a (n - 1)).primeFactors) a (K - 1)) ⊆ m.primeFactors ∧ Disjoint (((fun (a : ℕ → ℕ) (n : ℕ) => if n = 0 then (a 0).primeFactors else (a n).primeFactors \ (a (n - 1)).primeFactors) a (K - 2))) m.primeFactors := by
  have hKpos : 0 < K := by omega
  constructor
  · intro hcond
    constructor
    · intro p hpR
      have hpDiff : p ∈ ((a (K - 1)).primeFactors) \ ((a (K - 2)).primeFactors) := by
        have h := hpR
        rw [R_eq_diff_of_pos a (by omega : 1 ≤ K - 1),
          show K - 1 - 1 = K - 2 by omega] at h
        exact h
      have hpA : p ∈ ((a (K - 1)).primeFactors) := (Finset.mem_sdiff.mp hpDiff).1
      have hpnA : p ∉ ((a (K - 2)).primeFactors) := (Finset.mem_sdiff.mp hpDiff).2
      have hp' := (mem_A_iff hv (K - 1) p).mp hpA
      have hnotdiv : ¬ p ∣ a (K - 2) := by
        intro hd
        exact hpnA ((mem_A_iff hv (K - 2) p).mpr ⟨hp'.1, hd⟩)
      have hdivm : p ∣ m :=
        (hcond p hp'.1 hKpos hp'.2).mpr (Or.inr hnotdiv)
      exact (mem_pf_pos hm).mpr ⟨hp'.1, hdivm⟩
    · rw [Finset.disjoint_left]
      intro p hpR hpM
      have hsub : ((fun (a : ℕ → ℕ) (n : ℕ) => if n = 0 then (a 0).primeFactors else (a n).primeFactors \ (a (n - 1)).primeFactors) a (K - 2)) ⊆ ((a (K - 1)).primeFactors) := by
        have := R_subset_A_next hv (K - 2)
        simpa [show K - 2 + 1 = K - 1 by omega] using this
      have hpA2 : p ∈ ((a (K - 2)).primeFactors) := R_subset_A a (K - 2) hpR
      have hpA1 : p ∈ ((a (K - 1)).primeFactors) := hsub hpR
      have hp2 := (mem_A_iff hv (K - 2) p).mp hpA2
      have hp1 := (mem_A_iff hv (K - 1) p).mp hpA1
      have hdivm : p ∣ m := ((mem_pf_pos hm).mp hpM).2
      have hiff := (hcond p hp1.1 hKpos hp1.2).mp hdivm
      rcases hiff with h1 | hnot
      · omega
      · exact hnot hp2.2
  · intro hblocks p hp hK hpdiv
    have hpA1 : p ∈ ((a (K - 1)).primeFactors) := (mem_A_iff hv (K - 1) p).mpr ⟨hp, hpdiv⟩
    have hunion : ((a (K - 1)).primeFactors) = ((fun (a : ℕ → ℕ) (n : ℕ) => if n = 0 then (a 0).primeFactors else (a n).primeFactors \ (a (n - 1)).primeFactors) a (K - 2)) ∪ ((fun (a : ℕ → ℕ) (n : ℕ) => if n = 0 then (a 0).primeFactors else (a n).primeFactors \ (a (n - 1)).primeFactors) a (K - 1)) := by
      have := support_eq_union hv (K - 1) (by omega)
      simpa [show K - 1 - 1 = K - 2 by omega] using this
    have hmem : p ∈ ((fun (a : ℕ → ℕ) (n : ℕ) => if n = 0 then (a 0).primeFactors else (a n).primeFactors \ (a (n - 1)).primeFactors) a (K - 2)) ∪ ((fun (a : ℕ → ℕ) (n : ℕ) => if n = 0 then (a 0).primeFactors else (a n).primeFactors \ (a (n - 1)).primeFactors) a (K - 1)) := by
      rwa [← hunion]
    rcases Finset.mem_union.mp hmem with h2 | h1
    · have hpA2 : p ∈ ((a (K - 2)).primeFactors) := R_subset_A a (K - 2) h2
      have hpdiv2 : p ∣ a (K - 2) := ((mem_A_iff hv (K - 2) p).mp hpA2).2
      have hpnotM : p ∉ m.primeFactors := by
        intro hM
        exact (Finset.disjoint_left.mp hblocks.2) h2 hM
      have hpnotdivM : ¬ p ∣ m := by
        intro hd
        exact hpnotM ((mem_pf_pos hm).mpr ⟨hp, hd⟩)
      constructor
      · intro hd
        exact False.elim (hpnotdivM hd)
      · intro hrhs
        rcases hrhs with h1 | hnot
        · omega
        · exact False.elim (hnot hpdiv2)
    · have hM : p ∈ m.primeFactors := hblocks.1 h1
      have hpdivM : p ∣ m := ((mem_pf_pos hm).mp hM).2
      have hpDiff : p ∈ ((a (K - 1)).primeFactors) \ ((a (K - 2)).primeFactors) := by
        have h := h1
        rw [R_eq_diff_of_pos a (by omega : 1 ≤ K - 1),
          show K - 1 - 1 = K - 2 by omega] at h
        exact h
      have hpnotA2 : p ∉ ((a (K - 2)).primeFactors) := (Finset.mem_sdiff.mp hpDiff).2
      have hpnotdiv2 : ¬ p ∣ a (K - 2) := by
        intro hd
        exact hpnotA2 ((mem_A_iff hv (K - 2) p).mpr ⟨hp, hd⟩)
      constructor
      · intro _
        exact Or.inr hpnotdiv2
      · intro _
        exact hpdivM

end OMA.A397128Blocks

namespace OMA.R_oeis_a397128_R3

open OMA.S_oeis_a397128
open OMA.A397128Blocks

/-- Block-compatibility step for two-prime supports: arbitrarily late compatible positions. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, IsLexLeast a → ∀ T : Finset ℕ, T.card = 2 →
    (∀ p ∈ T, p.Prime) → ∀ N : ℕ, ∃ K : ℕ, N < K ∧ 2 ≤ K ∧
      ((fun (a : ℕ → ℕ) (n : ℕ) => if n = 0 then (a 0).primeFactors else (a n).primeFactors \ (a (n - 1)).primeFactors) a (K - 1)) ⊆ T ∧ Disjoint ((fun (a : ℕ → ℕ) (n : ℕ) => if n = 0 then (a 0).primeFactors else (a n).primeFactors \ (a (n - 1)).primeFactors) a (K - 2)) T

/-- Block-compatibility step for supports of cardinality at least three. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsLexLeast a → ∀ T : Finset ℕ, 3 ≤ T.card →
    (∀ p ∈ T, p.Prime) → ∀ N : ℕ, ∃ K : ℕ, N < K ∧ 2 ≤ K ∧
      ((fun (a : ℕ → ℕ) (n : ℕ) => if n = 0 then (a 0).primeFactors else (a n).primeFactors \ (a (n - 1)).primeFactors) a (K - 1)) ⊆ T ∧ Disjoint ((fun (a : ℕ → ℕ) (n : ℕ) => if n = 0 then (a 0).primeFactors else (a n).primeFactors \ (a (n - 1)).primeFactors) a (K - 2)) T

/-- Local greedy minimality plus existence of a lexicographically least valid sequence
(known theorem from the merged R2 reduction, stated here in local-condition language). -/
def H3 : Prop :=
  (∃ a : ℕ → ℕ, IsLexLeast a) ∧
  ∀ a : ℕ → ℕ, IsLexLeast a → ∀ K z : ℕ, S z →
    (∀ j : ℕ, j < K → a j ≠ z) →
    (∀ p : ℕ, p.Prime → 0 < K → p ∣ a (K - 1) →
      (p ∣ z ↔ K = 1 ∨ ¬ p ∣ a (K - 2))) →
    a K ≤ z

lemma S_primeFactors_card_ge_two {m : ℕ} (hm : S m) :
    2 ≤ m.primeFactors.card ∧ ∀ p ∈ m.primeFactors, p.Prime := by
  have hm0 : 0 < m := hm.1
  constructor
  · by_contra hlt
    have hle1 : m.primeFactors.card ≤ 1 := by omega
    have hnsq : ¬ Squarefree m := hm.2.1
    rw [Nat.squarefree_iff_prime_squarefree] at hnsq
    push Not at hnsq
    obtain ⟨p0, hp0, hd0⟩ := hnsq
    have hp0mem : p0 ∈ m.primeFactors :=
      (mem_pf_pos hm0).mpr ⟨hp0, dvd_trans (dvd_mul_right p0 p0) hd0⟩
    have hnall : ¬ (∀ p : ℕ, p.Prime → p ∣ m → p ^ 2 ∣ m) := hm.2.2
    push Not at hnall
    obtain ⟨p1, hp1, hd1, hnot1⟩ := hnall
    have hp1mem : p1 ∈ m.primeFactors := (mem_pf_pos hm0).mpr ⟨hp1, hd1⟩
    have heq : p1 = p0 := Finset.card_le_one.mp hle1 p1 hp1mem p0 hp0mem
    rw [heq] at hnot1
    exact hnot1 (by simpa [pow_two] using hd0)
  · intro p hp
    exact ((mem_pf_pos hm0).mp hp).1

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a397128.main := by
  intro h1 h2 h3
  unfold H1 at h1
  unfold H2 at h2
  unfold H3 at h3
  rw [show type_of% @OMA.S_oeis_a397128.main = ∃ a : ℕ → ℕ, IsLexLeast a ∧ Set.range a = {k | S k} from rfl]
  have h3e : ∃ a : ℕ → ℕ, IsLexLeast a := h3.1
  have h3g : ∀ a : ℕ → ℕ, IsLexLeast a → ∀ K z : ℕ, S z →
      (∀ j : ℕ, j < K → a j ≠ z) →
      (∀ p : ℕ, p.Prime → 0 < K → p ∣ a (K - 1) →
        (p ∣ z ↔ K = 1 ∨ ¬ p ∣ a (K - 2))) → a K ≤ z := h3.2
  obtain ⟨a, ha⟩ := h3e
  refine ⟨a, ha, ?_⟩
  ext m
  constructor
  · intro hm
    rcases hm with ⟨n, rfl⟩
    exact ha.1.2.1 n
  · intro hm
    by_contra hnotmem
    have hunused : ∀ n : ℕ, a n ≠ m := by
      intro n hn
      exact hnotmem ⟨n, hn⟩
    obtain ⟨hcard, hprime⟩ := S_primeFactors_card_ge_two hm
    have hm0 : 0 < m := hm.1
    have hpos : ∀ N : ℕ, ∃ K : ℕ, N < K ∧ 2 ≤ K ∧
        (((fun (a : ℕ → ℕ) (n : ℕ) => if n = 0 then (a 0).primeFactors else (a n).primeFactors \ (a (n - 1)).primeFactors) a (K - 1)) ⊆ m.primeFactors ∧
         Disjoint (((fun (a : ℕ → ℕ) (n : ℕ) => if n = 0 then (a 0).primeFactors else (a n).primeFactors \ (a (n - 1)).primeFactors) a (K - 2))) m.primeFactors) := by
      intro N
      by_cases hc2 : m.primeFactors.card = 2
      · exact h1 a ha m.primeFactors hc2 hprime N
      · have hc3 : 3 ≤ m.primeFactors.card := by omega
        exact h2 a ha m.primeFactors hc3 hprime N
    have hbound : ∀ K : ℕ, 2 ≤ K →
        (((fun (a : ℕ → ℕ) (n : ℕ) => if n = 0 then (a 0).primeFactors else (a n).primeFactors \ (a (n - 1)).primeFactors) a (K - 1)) ⊆ m.primeFactors ∧
         Disjoint (((fun (a : ℕ → ℕ) (n : ℕ) => if n = 0 then (a 0).primeFactors else (a n).primeFactors \ (a (n - 1)).primeFactors) a (K - 2))) m.primeFactors) →
        a K < m := by
      intro K hK hblocks
      have hloc : ∀ p : ℕ, p.Prime → 0 < K → p ∣ a (K - 1) →
          (p ∣ m ↔ K = 1 ∨ ¬ p ∣ a (K - 2)) :=
        (local_cond_iff_blocks ha.1 hK hm0).mpr hblocks
      have hle : a K ≤ m := h3g a ha K m hm (fun j hj => hunused j) hloc
      have hne : a K ≠ m := hunused K
      omega
    have hnext : ∀ j : ℕ, ∃ K : ℕ, j < K ∧ a K < m := by
      intro j
      obtain ⟨K, hKj, hK2, hb⟩ := hpos j
      exact ⟨K, hKj, hbound K hK2 hb⟩
    let step : ℕ → ℕ := fun j => Classical.choose (hnext j)
    have hstep_gt : ∀ j, j < step j := fun j => (Classical.choose_spec (hnext j)).1
    have hstep_lt : ∀ j, a (step j) < m := fun j => (Classical.choose_spec (hnext j)).2
    let f : ℕ → ℕ := fun j => Nat.rec (step 0) (fun _ prev => step prev) j
    have hf_succ : ∀ j, f (j + 1) = step (f j) := fun j => rfl
    have hf_lt_succ : ∀ j, f j < f (j + 1) := by
      intro j
      rw [hf_succ]
      exact hstep_gt (f j)
    have hf_strict : StrictMono f := strictMono_nat_of_lt_succ hf_lt_succ
    have hf_inj : Function.Injective f := hf_strict.injective
    have hg_inj : Function.Injective (fun j : ℕ => a (f j)) := by
      intro x y hxy
      exact hf_inj (ha.1.1 hxy)
    have hf_lt : ∀ j : ℕ, a (f j) < m := by
      intro j
      cases j with
      | zero => exact hstep_lt 0
      | succ j => rw [hf_succ]; exact hstep_lt (f j)
    have hrange_sub : Set.range (fun j : ℕ => a (f j)) ⊆ Set.Iio m := by
      intro v hv
      rcases hv with ⟨j, rfl⟩
      exact hf_lt j
    have hfin : Set.range (fun j : ℕ => a (f j)) ⊆ (Finset.range m : Set ℕ) := by
      intro v hv
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Set.mem_Iio.mp (hrange_sub hv)))
    have hcardfin : (Set.range (fun j : ℕ => a (f j))).Finite :=
      (Finset.range m).finite_toSet.subset hfin
    have hinf_range : (Set.range (fun j : ℕ => a (f j))).Infinite :=
      Set.infinite_range_of_injective hg_inj
    exact hinf_range hcardfin

end OMA.R_oeis_a397128_R3
