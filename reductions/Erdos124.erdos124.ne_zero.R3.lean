import FormalConjectures.ErdosProblems.«124»

-- Reduction Erdos124.erdos124.ne_zero.R3 of Erdős Problem 124 (`k ≠ 0`).
-- Credit: @MBimrose

/-!
# Reduction of Erdős Problem 124 (`ne_zero`): refreshing is proved, gap closing is the open step

The target is
```
∀ k ≠ 0, ∀ D : Finset ℕ, (∀ d ∈ D, 3 ≤ d) →
  1 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹ → D.gcd id = 1 →
  ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, Erdos124.sumsOfDistinctPowers d k.
```
`S_D(k) = ∑ d ∈ D, sumsOfDistinctPowers d k` is the level-`k` sumset: the sums
`∑ d ∈ D, ∑ i ∈ s_d, d ^ i` over finsets `s_d` of exponents `≥ k`.  Put
`C_k = ∑ d ∈ D, (d ^ k - 1) / (d - 1)`.

**This file proves, sorry-free, the refreshing theorem `refreshing` (`H2` below):** for every `D`
with `3 ≤ d` for `d ∈ D` and `1 ≤ ∑ d ∈ D, (d - 1)⁻¹`, for every `k` and every `m`, the window
`[m, m + C_k]` meets `S_D(k)`.  In particular the complement of every level-`k` sumset contains no
run of `C_k + 1` consecutive integers.

Honest attribution of this estimate.  Bounded gaps for such sumsets are *not* new.  BEGL96 Claim 1
(p. 134) gives gaps at every level `s` under `∑_{b∈B} 1/(b-1) > 2`; and Fan (arXiv:2607.14071v7, §7:
the estimate under (1.14), i.e. `b - ∑_{b' < b} b' ≤ ∑_{d∈D_i} d^k/(d-1)` for `∑_{d∈D_i} 1/(d-1) ≥ 1`,
combined with Lemma 2.1 = Burr–Erdős 1981 Lemma 3.2) gives, under the target's own hypothesis
`∑_{d∈D} 1/(d-1) ≥ 1`, the gap bound `C_k + ∑_{d∈D} 1/(d-1)`.  What is established here is the
sharper constant `C_k` alone, by an elementary argument from the merged `k = 0` theorem rather than
from a mixed power-set theorem, formalized end to end.  The syndeticity itself is not claimed as new
mathematics: the sharper constant is a quantitative convenience, and the open step `H1` below does
not depend on which of the two constants is used.

Proof of the refreshing theorem.  Take `n = m + C_k`.  The merged `k = 0` theorem (the statement
BEGL96 announce as their Conjecture on p. 133; their Theorem 1 on p. 134 is a different,
`limsup`-type complete-sequence statement, and does not have the hypothesis `∑ 1/(d-1) ≥ 1`; proved
on main in `proofs/Erdos124.erdos124.zero.lean`, commit `1d039e32abd`) writes `n = ∑ d ∈ D, ∑ i ∈ g_d, d ^ i` with finite `g_d ⊆ ℕ`.  Split every `g_d`
into its low part (`i < k`) and its high part (`k ≤ i`); the low parts add up to some `E` with
`E ≤ C_k` (`low_le`: a sum of distinct `d^i`, `i < k`, is at most `1 + d + … + d ^ (k-1)`), and the
high parts add up to an element `x` of `S_D(k)` (`sum_mem_level`).  Then `x = n - E ∈ [m, m + C_k]`.
The digit split, the `C_k` budget and the `sumsOfDistinctPowers` membership are new here; `brown`,
`geo`, `key` and `zero_rep` are reused verbatim from the file above.

**What is left (`H1` below, open): gap closing.**  `H1` says that a level-`k` sumset of this family
which meets every window of length `C_k + 1` is cofinite.  That is not a formal consequence of
syndeticity for a general set of integers, and it is not any published theorem in the target's
range `1 ≤ ∑ 1/(d-1) < 2`: BEGL96 p. 137 disposes of the four level-1 sets `{3,4,7}`, `{3,5,7,13}`,
`{3,6,7,21,…}` and `{3,4,5}` one at a time by explicit interval bootstrapping and says nothing about
larger `D` or about `k ≥ 2`; Fan's Theorem 1.6 needs two disjoint nonempty parts each with reciprocal
sum `≥ 1`, i.e. `∑ 1/(d-1) ≥ 2`; Bergelson–Simmons (Thm 1.23) need three such parts, i.e. `≥ 3`.  `H1` isolates the remaining cofinality step after refreshing:
it carries the refreshing hypothesis as an assumption, and it is a statement about the sumset alone.

`main` is the lossless assembly `H1 → H2 → target`.
-/

namespace OMA.R_Erdos124_erdos124_ne_zero_R3

open Finset Filter
open scoped Pointwise

/-- **H1** (gap closing, the open step): a level-`k` sumset of this family that meets every window
of length `C_k + 1` is cofinite. -/
def H1 : Prop :=
  ∀ (D : Finset ℕ) (k : ℕ), (∀ d ∈ D, 3 ≤ d) → 1 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹ → 1 ≤ k →
    (∀ m : ℕ, ∃ x : ℕ, m ≤ x ∧ x ≤ m + ∑ d ∈ D, (d ^ k - 1) / (d - 1) ∧
      x ∈ ∑ d ∈ D, Erdos124.sumsOfDistinctPowers d k) →
    D.gcd id = 1 → ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, Erdos124.sumsOfDistinctPowers d k

/-- **H2** (refreshing; proved below as `refreshing`): every window `[m, m + C_k]` meets the
level-`k` sumset. -/
def H2 : Prop :=
  ∀ (D : Finset ℕ) (k : ℕ), (∀ d ∈ D, 3 ≤ d) → 1 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹ → 1 ≤ k →
    ∀ m : ℕ, ∃ x : ℕ, m ≤ x ∧ x ≤ m + ∑ d ∈ D, (d ^ k - 1) / (d - 1) ∧
      x ∈ ∑ d ∈ D, Erdos124.sumsOfDistinctPowers d k


/-- Brown's criterion: if each term is at most one more than the sum of the earlier ones, every
number up to an initial sum is a sum of distinct earlier terms.
Reused from `proofs/Erdos124.erdos124.zero.lean` (lefttosolve main). -/
theorem brown {α : Type*} [DecidableEq α] (w : α → ℕ) (s : Finset α) :
    (∀ a ∈ s, w a ≤ 1 + ∑ b ∈ s.filter (fun b => w b < w a), w b) →
      ∀ n ≤ ∑ b ∈ s, w b, ∃ t ⊆ s, ∑ b ∈ t, w b = n := by
  induction s using induction_on_max_value w with
  | empty =>
    intro _ n hn
    exact ⟨∅, by simp, by simp at hn; simp [hn]⟩
  | insert a s ha hmax ih =>
    intro h n hn
    have h' : ∀ x ∈ s, w x ≤ 1 + ∑ b ∈ s.filter (fun b => w b < w x), w b := by
      intro x hx
      have := h x (mem_insert_of_mem hx)
      rwa [filter_insert, if_neg (not_lt.2 (hmax x hx))] at this
    have ha' := h a (mem_insert_self a s)
    rw [filter_insert, if_neg (lt_irrefl _)] at ha'
    have hle : ∑ b ∈ s.filter (fun b => w b < w a), w b ≤ ∑ b ∈ s, w b :=
      sum_le_sum_of_subset (filter_subset _ _)
    rw [sum_insert ha] at hn
    by_cases hns : n ≤ ∑ b ∈ s, w b
    · obtain ⟨t, hts, rfl⟩ := ih h' n hns
      exact ⟨t, hts.trans (subset_insert _ _), rfl⟩
    · obtain ⟨t, hts, ht⟩ := ih h' (n - w a) (by omega)
      refine ⟨insert a t, insert_subset_insert _ hts, ?_⟩
      rw [sum_insert (fun hat => ha (hts hat)), ht]
      omega

/-- Geometric lower bound on the total weight below `x`.
Reused from `proofs/Erdos124.erdos124.zero.lean` (lefttosolve main). -/
theorem geo (e x X : ℕ) (he : 2 ≤ e) (hx : x < X) :
    ((x : ℚ) - 1) ≤ ((e : ℚ) - 1) * ∑ j ∈ (range X).filter (fun j => e ^ j < x), ((e : ℚ) ^ j) := by
  have hex : ∃ t, x ≤ e ^ t := ⟨x, (Nat.lt_pow_self (by omega)).le⟩
  classical
  set t := Nat.find hex with ht
  have hfil : (range X).filter (fun j => e ^ j < x) = range t := by
    ext j
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨_, hj⟩
      by_contra hc
      have h1 : x ≤ e ^ t := Nat.find_spec hex
      have h2 : e ^ t ≤ e ^ j := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    · intro hj
      have h1 : ¬ x ≤ e ^ j := Nat.find_min hex hj
      have h2 : j < e ^ j := Nat.lt_pow_self (by omega)
      omega
  rw [hfil]
  have hg := geom_sum_mul (e : ℚ) t
  have h1 : x ≤ e ^ t := Nat.find_spec hex
  have h1' : (x : ℚ) ≤ (e : ℚ) ^ t := by exact_mod_cast h1
  rw [mul_comm]
  linarith

/-- Weighted Brown condition for the distinct powers of `D`.
Reused from `proofs/Erdos124.erdos124.zero.lean` (lefttosolve main). -/
theorem key (D : Finset ℕ) (hD : ∀ d ∈ D, 3 ≤ d) (hsum : 1 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (x X : ℕ) (hx1 : 1 ≤ x) (hx : x < X) :
    x ≤ 1 + ∑ b ∈ ((D ×ˢ range X).filter (fun p : ℕ × ℕ => p.1 ^ p.2 < X)).filter
      (fun b : ℕ × ℕ => b.1 ^ b.2 < x), b.1 ^ b.2 := by
  rw [filter_filter]
  have hcongr : ((D ×ˢ range X).filter (fun p : ℕ × ℕ => p.1 ^ p.2 < X ∧ p.1 ^ p.2 < x)) =
      ((D ×ˢ range X).filter (fun p : ℕ × ℕ => p.1 ^ p.2 < x)) := by
    apply filter_congr
    intro p _
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨by omega, h⟩
  rw [hcongr, sum_filter, sum_product]
  simp_rw [← sum_filter]
  have hQ : ((x : ℚ) - 1) ≤ ∑ e ∈ D, ∑ j ∈ (range X).filter (fun j => e ^ j < x), ((e : ℚ) ^ j) := by
    calc ((x : ℚ) - 1) ≤ ((x : ℚ) - 1) * ∑ d ∈ D, (d - 1 : ℚ)⁻¹ := by
          have : (0 : ℚ) ≤ (x : ℚ) - 1 := by
            have : (1 : ℚ) ≤ x := by exact_mod_cast hx1
            linarith
          nlinarith
      _ = ∑ e ∈ D, ((x : ℚ) - 1) * (e - 1 : ℚ)⁻¹ := by rw [mul_sum]
      _ ≤ _ := by
          apply sum_le_sum
          intro e he
          have he3 := hD e he
          have hpos : (0 : ℚ) < (e : ℚ) - 1 := by
            have : (3 : ℚ) ≤ e := by exact_mod_cast he3
            linarith
          have hg := geo e x X (by omega) hx
          rw [← div_eq_mul_inv, div_le_iff₀ hpos]
          linarith
  have hcast : ((∑ e ∈ D, ∑ j ∈ (range X).filter (fun j => e ^ j < x), e ^ j : ℕ) : ℚ) =
      ∑ e ∈ D, ∑ j ∈ (range X).filter (fun j => e ^ j < x), ((e : ℚ) ^ j) := by
    push_cast; rfl
  have : (x : ℚ) ≤ 1 + ((∑ e ∈ D, ∑ j ∈ (range X).filter (fun j => e ^ j < x), e ^ j : ℕ) : ℚ) := by
    rw [hcast]; linarith
  exact_mod_cast this

/-- k = 0 representation, in the form used below: every `n` is `∑ d ∈ D, ∑ j ∈ g d, d^j`.
Reused from `proofs/Erdos124.erdos124.zero.lean` (lefttosolve main), final assembly. -/
theorem zero_rep (D : Finset ℕ) (hD : ∀ d ∈ D, 3 ≤ d)
    (hsum : 1 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹) (n : ℕ) :
    ∃ g : ℕ → Finset ℕ, ∑ d ∈ D, ∑ j ∈ g d, d ^ j = n := by
  classical
  set X := n + 2 with hX
  set s := (D ×ˢ range X).filter (fun p : ℕ × ℕ => p.1 ^ p.2 < X) with hs
  have hcond : ∀ a ∈ s, (fun p : ℕ × ℕ => p.1 ^ p.2) a ≤
      1 + ∑ b ∈ s.filter (fun b => (fun p : ℕ × ℕ => p.1 ^ p.2) b <
        (fun p : ℕ × ℕ => p.1 ^ p.2) a), (fun p : ℕ × ℕ => p.1 ^ p.2) b := by
    intro a ha
    have ha' := (mem_filter.1 ha)
    have hd := hD a.1 (mem_product.1 ha'.1).1
    have h1 : 1 ≤ a.1 ^ a.2 := Nat.one_le_pow _ _ (by omega)
    exact key D hD hsum (a.1 ^ a.2) X h1 ha'.2
  have htot : n ≤ ∑ b ∈ s, (fun p : ℕ × ℕ => p.1 ^ p.2) b := by
    have := key D hD hsum (n + 1) X (by omega) (by omega)
    rw [← hs] at this
    have hle : ∑ b ∈ s.filter (fun b : ℕ × ℕ => b.1 ^ b.2 < n + 1), b.1 ^ b.2 ≤
        ∑ b ∈ s, b.1 ^ b.2 := sum_le_sum_of_subset (filter_subset _ _)
    simp only
    omega
  obtain ⟨t, hts, htn⟩ := brown (fun p : ℕ × ℕ => p.1 ^ p.2) s hcond n htot
  refine ⟨fun d => (t.filter (fun p => p.1 = d)).image Prod.snd, ?_⟩
  rw [← htn]
  have hmaps : ∀ p ∈ t, p.1 ∈ D := fun p hp =>
    (mem_product.1 (mem_filter.1 (hts hp)).1).1
  rw [← sum_fiberwise_of_maps_to hmaps (fun p => p.1 ^ p.2)]
  apply sum_congr rfl
  intro d _
  rw [sum_image]
  · apply sum_congr rfl
    intro p hp
    rw [(mem_filter.1 hp).2]
  · intro p hp q hq hpq
    exact Prod.ext ((mem_filter.1 hp).2.trans (mem_filter.1 hq).2.symm) hpq

/-- A sum of distinct powers of the `d ∈ D` with all exponents `≥ k` lies in the level-`k` sumset. -/
theorem sum_mem_level (D : Finset ℕ) (k : ℕ) (g : ℕ → Finset ℕ)
    (hg : ∀ d ∈ D, ∀ j ∈ g d, k ≤ j) :
    (∑ d ∈ D, ∑ j ∈ g d, d ^ j) ∈ ∑ d ∈ D, Erdos124.sumsOfDistinctPowers d k := by
  classical
  induction D using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 : (∑ j ∈ g a, a ^ j) ∈ Erdos124.sumsOfDistinctPowers a k :=
      ⟨g a, hg a (Finset.mem_insert_self a s), rfl⟩
    have h2 : (∑ d ∈ s, ∑ j ∈ g d, d ^ j) ∈ ∑ d ∈ s, Erdos124.sumsOfDistinctPowers d k :=
      ih (fun d hd j hj => hg d (Finset.mem_insert_of_mem hd) j hj)
    exact Set.add_mem_add h1 h2

/-- Sum of `d ^ j` for `j < k` is at most `(d ^ k - 1) / (d - 1)`. -/
theorem geom_mul (d k : ℕ) (hd : 2 ≤ d) : (∑ j ∈ range k, d ^ j) * (d - 1) = d ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, add_mul, ih, pow_succ]
    have hmuls : d ^ k * (d - 1) = d ^ k * d - d ^ k := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    have h1 : 0 < d ^ k := Nat.pow_pos (by omega : 0 < d)
    have h2 : d ^ k ≤ d ^ k * d := Nat.le_mul_of_pos_right _ (by omega)
    rw [hmuls]
    omega

/-- Low-digit bound. -/
theorem low_le (d k : ℕ) (hd : 3 ≤ d) (s : Finset ℕ) :
    (∑ j ∈ s.filter (fun j => j < k), d ^ j) ≤ (d ^ k - 1) / (d - 1) := by
  have hsub : s.filter (fun j => j < k) ⊆ range k := by
    intro j hj
    simp only [mem_filter, mem_range] at hj ⊢
    omega
  have h1 : (∑ j ∈ s.filter (fun j => j < k), d ^ j) ≤ ∑ j ∈ range k, d ^ j :=
    sum_le_sum_of_subset_of_nonneg hsub (by intro j _ _; exact Nat.zero_le _)
  have h2 : (∑ j ∈ range k, d ^ j) = (d ^ k - 1) / (d - 1) := by
    have hm := geom_mul d k (by omega)
    have hm' : (d - 1) * (∑ j ∈ range k, d ^ j) = d ^ k - 1 := by
      rw [Nat.mul_comm]; exact hm
    exact Nat.eq_div_of_mul_eq_right (by omega) hm'
  omega

/-- **Main harvest lemma.** For every admissible `D`, every `k ≥ 1` and every `m`, the window
`[m, m + C_k]` meets the level-`k` sumset. -/
lemma refreshing_raw (D : Finset ℕ) (hD : ∀ d ∈ D, 3 ≤ d)
    (hsum : 1 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹) (k : ℕ) (m : ℕ) :
    ∃ x, m ≤ x ∧ x ≤ m + ∑ d ∈ D, (d ^ k - 1) / (d - 1) ∧
      x ∈ ∑ d ∈ D, Erdos124.sumsOfDistinctPowers d k := by
  classical
  set n := m + ∑ d ∈ D, (d ^ k - 1) / (d - 1) with hn_def
  obtain ⟨g, hg⟩ := zero_rep D hD hsum n
  set lo : ℕ → Finset ℕ := fun d => (g d).filter (fun j => j < k) with hlo
  set hi : ℕ → Finset ℕ := fun d => (g d).filter (fun j => ¬ j < k) with hhi
  have hsplit : ∀ d, (∑ j ∈ g d, d ^ j) =
      (∑ j ∈ lo d, d ^ j) + (∑ j ∈ hi d, d ^ j) := by
    intro d
    have := sum_filter_add_sum_filter_not (g d) (fun j => j < k) (fun j => d ^ j)
    rw [hlo, hhi]
    exact this.symm
  set E := ∑ d ∈ D, ∑ j ∈ lo d, d ^ j with hE
  set H := ∑ d ∈ D, ∑ j ∈ hi d, d ^ j with hH
  have hn : n = E + H := by
    rw [← hg, ← Finset.sum_add_distrib]
    exact sum_congr rfl (fun d _ => hsplit d)
  have hEbound : E ≤ ∑ d ∈ D, (d ^ k - 1) / (d - 1) := by
    rw [hE]
    apply sum_le_sum
    intro d hd
    have hd3 := hD d hd
    have := low_le d k hd3 (g d)
    simpa [hlo] using this
  have hHmem : H ∈ ∑ d ∈ D, Erdos124.sumsOfDistinctPowers d k := by
    exact sum_mem_level D k hi (by
      intro d _ j hj
      simp only [hhi, mem_filter] at hj
      omega)
  refine ⟨n - E, by omega, by omega, ?_⟩
  rwa [show n - E = H by omega]


/-- **Refreshing (`H2`), proved**: every window `[m, m + C_k]` meets the level-`k` sumset. -/
lemma refreshing : H2 := by
  intro D k hD hsum _hk m
  exact refreshing_raw D hD hsum k m

/-- **Reduction**: refreshing (proved) plus gap closing (open) gives Erdős 124 (`ne_zero`). -/
theorem main : H1 → H2 → type_of% @Erdos124.erdos124.ne_zero := by
  intro h1 h2 k hk D hD hsum hgcd
  have hk1 : 1 ≤ k := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hk)
  exact h1 D k hD hsum hk1 (h2 D k hD hsum hk1) hgcd

end OMA.R_Erdos124_erdos124_ne_zero_R3
