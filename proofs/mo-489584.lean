import OMAStatements.S_mo_489584
import Mathlib

import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Multiset.Replicate
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Tactic.ByContra

/-!
# A maximum principle for unique shortest coin representations

Candidate formalization of the independently reviewed argument in
`coin/theory/STRUCTURAL_BRIDGES.md` and `coin/formal/STRUCTURAL_REVIEW.md`.

This file proves auxiliary statements with their hypotheses explicit. In
particular, the final dissociation theorem ASSUMES unbounded shortest lengths;
deriving that hypothesis in MO 489584 is still missing. No root solution or
checker acceptance is claimed. This candidate must be typechecked when the
shared runtime becomes available.
-/

namespace OMA.CoinMaximum489584

open OMA.S_mo_489584

/-- Integer-valued score, so negative values are not truncated. -/
def score (f : ℕ → ℕ) (L n : ℕ) : ℤ := (L : ℤ) * (f n : ℤ) - (n : ℤ)

theorem score_le_iff (f : ℕ → ℕ) (L u v : ℕ) :
    score f L u ≤ score f L v ↔ L * f u + v ≤ L * f v + u := by
  constructor
  · intro h
    have hc : (L : ℤ) * (f u : ℤ) + (v : ℤ) ≤
        (L : ℤ) * (f v : ℤ) + (u : ℤ) := by
      dsimp [score] at h
      omega
    exact_mod_cast hc
  · intro h
    have hc : (L : ℤ) * (f u : ℤ) + (v : ℤ) ≤
        (L : ℤ) * (f v : ℤ) + (u : ℤ) := by exact_mod_cast h
    dsimp [score]
    omega

/-- An explicit cutoff beyond which the score is negative. -/
theorem score_negative_after_cutoff {f : ℕ → ℕ} {L b : ℕ}
    (hbL : L < b) (hbound : ∀ n : ℕ, f n ≤ n / b + (b - 1))
    {n : ℕ} (hn : b * (L * (b - 1) + 1) ≤ n) : score f L n < 0 := by
  have hb : 0 < b := by omega
  have hq : L * (b - 1) + 1 ≤ n / b := by
    apply (Nat.le_div_iff_mul_le hb).2
    calc
      (L * (b - 1) + 1) * b = b * (L * (b - 1) + 1) := Nat.mul_comm _ _
      _ ≤ n := hn
  have hprod := Nat.mul_le_mul_left L (hbound n)
  have hmore := Nat.mul_le_mul_right (n / b) (show L + 1 ≤ b by omega)
  have hdiv := Nat.div_add_mod n b
  simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul] at hprod hmore
  have hstrict : L * f n < n := by omega
  have hcast : (L : ℤ) * (f n : ℤ) < (n : ℤ) := by exact_mod_cast hstrict
  dsimp [score]
  omega

/-- Sublinear comparison with one denomination larger than L is enough for a
global score maximum; the proof searches an explicit finite interval. -/
theorem score_has_maximum_of_bound {f : ℕ → ℕ} (hf0 : f 0 = 0)
    (L b : ℕ) (hbL : L < b) (hbound : ∀ n : ℕ, f n ≤ n / b + (b - 1)) :
    ∃ N : ℕ, ∀ n : ℕ, score f L n ≤ score f L N := by
  classical
  let T := b * (L * (b - 1) + 1)
  have hT : 0 < T := Nat.mul_pos (by omega) (by omega)
  have hnonempty : (Finset.range T).Nonempty := ⟨0, Finset.mem_range.mpr hT⟩
  obtain ⟨N, _hN, hmax⟩ := (Finset.range T).exists_max_image (score f L) hnonempty
  have hzero : 0 ≤ score f L N := by
    have hz := hmax 0 (Finset.mem_range.mpr hT)
    simpa [score, hf0] using hz
  refine ⟨N, ?_⟩
  intro n
  by_cases hn : n < T
  · exact hmax n (Finset.mem_range.mpr hn)
  · have hnegative := score_negative_after_cutoff hbL hbound (show T ≤ n by omega)
    exact hnegative.le.trans hzero

theorem score_has_maximum {f : ℕ → ℕ} (hf0 : f 0 = 0)
    (hslow : ∀ L : ℕ, ∃ b : ℕ, L < b ∧ ∀ n : ℕ, f n ≤ n / b + (b - 1))
    (L : ℕ) : ∃ N : ℕ, ∀ n : ℕ, score f L n ≤ score f L N := by
  obtain ⟨b, hbL, hbound⟩ := hslow L
  exact score_has_maximum_of_bound hf0 L b hbL hbound

/-- At a score maximum, a permissible positive backward coin step decreases
the shortest length by exactly one. -/
theorem predecessor_length_at_maximum {f : ℕ → ℕ} {L N s : ℕ}
    (hs : 0 < s) (hsN : s ≤ N)
    (hmax : ∀ n : ℕ, score f L n ≤ score f L N)
    (hstep : f N ≤ f (N - s) + 1) : f (N - s) + 1 = f N := by
  have hm := (score_le_iff f L (N - s) N).mp (hmax (N - s))
  have hlt : f (N - s) < f N := by
    by_contra! hge
    have hmul := Nat.mul_le_mul_left L hge
    omega
  omega

/-- If f is unbounded, score maxima can be placed beyond every prescribed
bound. The chosen positive coefficient is L=u+1. -/
theorem arbitrarily_large_score_maxima {f : ℕ → ℕ} (hf0 : f 0 = 0)
    (hslow : ∀ L : ℕ, ∃ b : ℕ, L < b ∧ ∀ n : ℕ, f n ≤ n / b + (b - 1))
    (hunbounded : ∀ K : ℕ, ∃ u : ℕ, K < f u) (A : ℕ) :
    ∃ L N : ℕ, 0 < L ∧ A < N ∧ ∀ n : ℕ, score f L n ≤ score f L N := by
  classical
  obtain ⟨t, _ht, hK⟩ := (Finset.range (A + 1)).exists_max_image f
    ⟨0, by simp⟩
  obtain ⟨u, hu⟩ := hunbounded (f t)
  let L := u + 1
  obtain ⟨N, hN⟩ := score_has_maximum hf0 hslow L
  have hAN : A < N := by
    by_contra! hsmall
    have hNt := hK N (Finset.mem_range.mpr (by omega))
    have hmul := Nat.mul_le_mul_left L (show f N + 1 ≤ f u by omega)
    simp only [Nat.mul_add, Nat.mul_one] at hmul
    have hscore := (score_le_iff f L u N).mp (hN u)
    have hLu : u < L := by dsimp [L]; omega
    omega
  exact ⟨L, N, by dsimp [L]; omega, hAN, hN⟩

/-- A shortest representation, with uniqueness supplied separately. -/
def IsShortest (S : Set ℕ) (n : ℕ) (M : Multiset ℕ) : Prop :=
  IsRep S n M ∧ ∀ T : Multiset ℕ, IsRep S n T → M.card ≤ T.card

theorem shortest_zero_card {S : Set ℕ} {M : Multiset ℕ}
    (h : IsShortest S 0 M) : M.card = 0 := by
  have hempty : IsRep S 0 (0 : Multiset ℕ) := by simp [IsRep]
  have hc := h.2 0 hempty
  simpa using hc

theorem shortest_unique {S : Set ℕ} (hu : UniqueSSR S) {n : ℕ}
    {L R : Multiset ℕ} (hL : IsShortest S n L) (hR : IsShortest S n R) : L = R := by
  by_cases hn : n = 0
  · subst n
    have hLc := shortest_zero_card hL
    have hRc := shortest_zero_card hR
    exact (Multiset.card_eq_zero.mp hLc).trans (Multiset.card_eq_zero.mp hRc).symm
  · obtain ⟨M, hM, hmin, huniq⟩ := hu n (by omega)
    have hLM : L.card = M.card := Nat.le_antisymm (hL.2 M hM) (hmin L hL.1)
    have hRM : R.card = M.card := Nat.le_antisymm (hR.2 M hM) (hmin R hR.1)
    exact (huniq L hL.1 hLM).trans (huniq R hR.1 hRM).symm

theorem shortest_part {S : Set ℕ} {n : ℕ} {U V : Multiset ℕ}
    (h : IsShortest S n (U + V)) : IsShortest S U.sum U := by
  refine ⟨⟨fun x hx => h.1.1 x (Multiset.mem_add.mpr (Or.inl hx)), rfl⟩, ?_⟩
  intro T hT
  have hTV : IsRep S n (T + V) := by
    constructor
    · intro x hx
      rcases Multiset.mem_add.mp hx with hx | hx
      · exact hT.1 x hx
      · exact h.1.1 x (Multiset.mem_add.mpr (Or.inr hx))
    · calc
        (T + V).sum = U.sum + V.sum := by rw [Multiset.sum_add, hT.2]
        _ = n := by simpa only [Multiset.sum_add] using h.1.2
  have hc := h.2 (T + V) hTV
  simp only [Multiset.card_add] at hc
  omega

theorem shortest_submultiset {S : Set ℕ} {n : ℕ} {R U : Multiset ℕ}
    (hR : IsShortest S n R) (hUR : U ≤ R) : IsShortest S U.sum U := by
  obtain ⟨V, hV⟩ := Multiset.le_iff_exists_add.mp hUR
  rw [hV] at hR
  exact shortest_part hR

/-- Appending a coin to an optimum gives the needed one-step length bound. -/
theorem coins_mem_at_score_maximum {S : Set ℕ}
    (hpos : ∀ a ∈ S, 0 < a) (hu : UniqueSSR S)
    (R : ℕ → Multiset ℕ) (hR : ∀ n : ℕ, IsShortest S n (R n))
    {L N : ℕ}
    (hmax : ∀ n : ℕ, score (fun j => (R j).card) L n ≤
      score (fun j => (R j).card) L N) :
    ∀ s ∈ S, s ≤ N → s ∈ R N := by
  intro s hs hsN
  let T := s ::ₘ R (N - s)
  have hT : IsRep S N T := by
    constructor
    · intro a ha
      rcases Multiset.mem_cons.mp ha with rfl | ha
      · exact hs
      · exact (hR (N - s)).1.1 a ha
    · dsimp [T]
      rw [Multiset.sum_cons, (hR (N - s)).1.2]
      omega
  have hstep : (R N).card ≤ (R (N - s)).card + 1 := by
    simpa only [T, Multiset.card_cons] using (hR N).2 T hT
  have he := predecessor_length_at_maximum (hpos s hs) hsN hmax hstep
  have hcard : T.card = (R N).card := by simpa only [T, Multiset.card_cons] using he
  have hshortT : IsShortest S N T := by
    refine ⟨hT, ?_⟩
    intro U hU
    rw [hcard]
    exact (hR N).2 U hU
  have hsame := shortest_unique hu hshortT (hR N)
  rw [← hsame]
  exact Multiset.mem_cons_self s _

/-- A coin b and the coin 1 give the comparison bound required by the
arithmetic maximum principle. -/
theorem shortest_length_coin_bound {S : Set ℕ} (h1 : 1 ∈ S)
    {b : ℕ} (hb : b ∈ S) (hbpos : 0 < b)
    (R : ℕ → Multiset ℕ) (hR : ∀ n : ℕ, IsShortest S n (R n)) (n : ℕ) :
    (R n).card ≤ n / b + (b - 1) := by
  let T := Multiset.replicate (n / b) b + Multiset.replicate (n % b) 1
  have hT : IsRep S n T := by
    constructor
    · intro a ha
      rcases Multiset.mem_add.mp ha with ha | ha
      · obtain rfl := Multiset.eq_of_mem_replicate ha
        exact hb
      · obtain rfl := Multiset.eq_of_mem_replicate ha
        exact h1
    · dsimp [T]
      simp only [Multiset.sum_add, Multiset.sum_replicate, nsmul_eq_mul,
        Nat.cast_id, Nat.mul_one]
      simpa only [Nat.mul_comm] using Nat.div_add_mod n b
  have hc := (hR n).2 T hT
  have hm := Nat.mod_lt n hbpos
  simp only [T, Multiset.card_add, Multiset.card_replicate] at hc
  omega

/-- Every finite collection of coins occurs in one shortest representation,
provided shortest lengths are unbounded. -/
theorem common_shortest_of_unbounded_length {S : Set ℕ}
    (hpos : ∀ a ∈ S, 0 < a) (h1 : 1 ∈ S)
    (hSunbounded : ∀ K : ℕ, ∃ b ∈ S, K < b) (hu : UniqueSSR S)
    (R : ℕ → Multiset ℕ) (hR : ∀ n : ℕ, IsShortest S n (R n))
    (hlength : ∀ K : ℕ, ∃ n : ℕ, K < (R n).card)
    (F : Finset ℕ) (hF : ∀ a ∈ F, a ∈ S) :
    ∃ (N : ℕ) (M : Multiset ℕ), IsShortest S N M ∧ ∀ a ∈ F, a ∈ M := by
  have hf0 : (R 0).card = 0 := shortest_zero_card (hR 0)
  have hslow : ∀ L : ℕ, ∃ b : ℕ, L < b ∧
      ∀ n : ℕ, (R n).card ≤ n / b + (b - 1) := by
    intro L
    obtain ⟨b, hb, hbL⟩ := hSunbounded L
    exact ⟨b, hbL, shortest_length_coin_bound h1 hb (hpos b hb) R hR⟩
  obtain ⟨L, N, _hL, hFN, hmax⟩ := arbitrarily_large_score_maxima hf0 hslow hlength F.val.sum
  refine ⟨N, R N, hR N, ?_⟩
  intro a ha
  apply coins_mem_at_score_maximum hpos hu R hR hmax a (hF a ha)
  have haF : a ∈ F.val := by simpa using ha
  exact (Multiset.le_sum_of_mem haF).trans hFN.le

/-- The unbounded-length structural bridge. This is not the root theorem:
unbounded shortest lengths are an explicit additional hypothesis. -/
theorem distinct_subset_sums_of_unbounded_length {S : Set ℕ}
    (hpos : ∀ a ∈ S, 0 < a) (h1 : 1 ∈ S)
    (hSunbounded : ∀ K : ℕ, ∃ b ∈ S, K < b) (hu : UniqueSSR S)
    (R : ℕ → Multiset ℕ) (hR : ∀ n : ℕ, IsShortest S n (R n))
    (hlength : ∀ K : ℕ, ∃ n : ℕ, K < (R n).card)
    (A B : Finset ℕ) (hA : ∀ a ∈ A, a ∈ S) (hB : ∀ b ∈ B, b ∈ S)
    (hsum : A.val.sum = B.val.sum) : A = B := by
  have hAB : ∀ a ∈ A ∪ B, a ∈ S := by
    intro a ha
    rcases Finset.mem_union.mp ha with ha | ha
    · exact hA a ha
    · exact hB a ha
  obtain ⟨N, M, hM, hcontains⟩ :=
    common_shortest_of_unbounded_length hpos h1 hSunbounded hu R hR hlength (A ∪ B) hAB
  have hAM : A.val ≤ M := by
    apply (Multiset.le_iff_subset A.nodup).2
    intro a ha
    exact hcontains a (Finset.mem_union_left B (by simpa using ha))
  have hBM : B.val ≤ M := by
    apply (Multiset.le_iff_subset B.nodup).2
    intro b hb
    exact hcontains b (Finset.mem_union_right A (by simpa using hb))
  have hshortA := shortest_submultiset hM hAM
  have hshortB := shortest_submultiset hM hBM
  apply Finset.val_injective
  exact shortest_unique hu (by simpa only [hsum] using hshortA) hshortB

end OMA.CoinMaximum489584


/-!
# A quantitative bound from an explicit squarefree shortening

The preceding checked maximum-principle body is preserved verbatim. The new
statements below keep the shortening witness and the bound on the finite
initial interval explicit. Neither statement assumes or proves the missing
gap-versus-length implication in the registered root problem.
-/

namespace OMA.CoinMaximum489584

open OMA.S_mo_489584

/-- If a finite set of coins admits a strictly shorter representation of its
sum, no score maximizer can reach an upper bound for all coins in that set. -/
theorem score_maximum_below_of_shortening {S : Set ℕ}
    (hpos : ∀ a ∈ S, 0 < a) (hu : UniqueSSR S)
    (R : ℕ → Multiset ℕ) (hR : ∀ n : ℕ, IsShortest S n (R n))
    (T : Finset ℕ) (hT : ∀ a ∈ T, a ∈ S)
    (A : ℕ) (hsmall : ∀ a ∈ T, a ≤ A)
    (U : Multiset ℕ) (hU : IsRep S T.val.sum U) (hshorter : U.card < T.card)
    {L N : ℕ}
    (hmax : ∀ n : ℕ, score (fun j => (R j).card) L n ≤
      score (fun j => (R j).card) L N) : N < A := by
  by_contra! hAN
  have hTR : T.val ≤ R N := by
    apply (Multiset.le_iff_subset T.nodup).2
    intro a ha
    have haT : a ∈ T := by simpa using ha
    exact coins_mem_at_score_maximum hpos hu R hR hmax a (hT a haT)
      ((hsmall a haT).trans hAN)
  have hminimal := shortest_submultiset (hR N) hTR
  have hle := hminimal.2 U hU
  change T.card ≤ U.card at hle
  omega

/-- An explicit squarefree shortening upgrades any bound on shortest lengths
below A to the same bound at every nonnegative total. The set must be unbounded
so that each score function has a maximum. The witness U and the finite-interval
bound remain assumptions; this is an auxiliary implication, not a root solution. -/
theorem global_length_bound_of_shortening {S : Set ℕ}
    (hpos : ∀ a ∈ S, 0 < a) (h1 : 1 ∈ S)
    (hSunbounded : ∀ B : ℕ, ∃ b ∈ S, B < b) (hu : UniqueSSR S)
    (R : ℕ → Multiset ℕ) (hR : ∀ n : ℕ, IsShortest S n (R n))
    (T : Finset ℕ) (hT : ∀ a ∈ T, a ∈ S)
    (A : ℕ) (hsmall : ∀ a ∈ T, a ≤ A)
    (U : Multiset ℕ) (hU : IsRep S T.val.sum U) (hshorter : U.card < T.card)
    (K : ℕ) (hprefix : ∀ n : ℕ, n < A → (R n).card ≤ K) :
    ∀ n : ℕ, (R n).card ≤ K := by
  have hf0 : (R 0).card = 0 := shortest_zero_card (hR 0)
  have hslow : ∀ L : ℕ, ∃ b : ℕ, L < b ∧
      ∀ n : ℕ, (R n).card ≤ n / b + (b - 1) := by
    intro L
    obtain ⟨b, hb, hbL⟩ := hSunbounded L
    exact ⟨b, hbL, shortest_length_coin_bound h1 hb (hpos b hb) R hR⟩
  intro n
  obtain ⟨N, hmax⟩ := score_has_maximum hf0 hslow (n + 1)
  have hNA := score_maximum_below_of_shortening hpos hu R hR T hT A hsmall
    U hU hshorter hmax
  have hNK := hprefix N hNA
  by_contra! hKn
  have hmul := Nat.mul_le_mul_left (n + 1)
    (show (R N).card + 1 ≤ (R n).card by omega)
  simp only [Nat.mul_add, Nat.mul_one] at hmul
  have hscore := (score_le_iff (fun j => (R j).card) (n + 1) n N).mp (hmax n)
  omega

end OMA.CoinMaximum489584



/-!
# A binary prefix and one extra denomination force bounded shortest length

This extension constructs binary representations by induction, then applies the
checked explicit-shortening theorem with threshold A = 2^k. Its final interface
accepts exactly the relevant outputs of R1.least_departure. The proof does not
assume the leastness or k >= 3 properties, since they are not needed here.
No conclusion about bounded denomination gaps or the full root is asserted.
-/

namespace OMA.CoinMaximum489584

open OMA.S_mo_489584

/-- Every n below 2^k has a squarefree representation using at most k powers
of two, all with exponent strictly below k. -/
theorem exists_binary_finset (k n : ℕ) (hn : n < 2 ^ k) :
    ∃ T : Finset ℕ, (∀ a ∈ T, ∃ i < k, a = 2 ^ i) ∧
      T.val.sum = n ∧ T.card ≤ k := by
  classical
  induction k generalizing n with
  | zero =>
    have hn0 : n = 0 := by
      simp only [pow_zero] at hn
      omega
    subst n
    exact ⟨∅, by simp, by simp, by simp⟩
  | succ k ih =>
    by_cases hlow : n < 2 ^ k
    · obtain ⟨T, hT, hsum, hcard⟩ := ih n hlow
      refine ⟨T, ?_, hsum, ?_⟩
      · intro a ha
        obtain ⟨i, hi, hai⟩ := hT a ha
        exact ⟨i, by omega, hai⟩
      · omega
    · have hrem : n - 2 ^ k < 2 ^ k := by
        rw [pow_succ] at hn
        omega
      obtain ⟨T, hT, hsum, hcard⟩ := ih (n - 2 ^ k) hrem
      have hnot : 2 ^ k ∉ T := by
        intro hmem
        obtain ⟨i, hi, heq⟩ := hT (2 ^ k) hmem
        have hlt := Nat.pow_lt_pow_right (by decide : 1 < 2) hi
        omega
      refine ⟨insert (2 ^ k) T, ?_, ?_, ?_⟩
      · intro a ha
        rcases Finset.mem_insert.mp ha with heq | hmem
        · exact ⟨k, by omega, heq⟩
        · obtain ⟨i, hi, hai⟩ := hT a hmem
          exact ⟨i, by omega, hai⟩
      · rw [Finset.insert_val_of_notMem hnot, Multiset.sum_cons, hsum]
        omega
      · rw [Finset.card_insert_of_notMem hnot]
        omega

/-- The root growth condition already makes S unbounded, once 1 belongs to S.
Only the strict-successor part of that condition is used. -/
theorem coin_set_unbounded_of_successor {S : Set ℕ} (h1 : 1 ∈ S)
    (hg : ∀ a ∈ S, ∃ b ∈ S, a < b) :
    ∀ B : ℕ, ∃ b ∈ S, B < b := by
  intro B
  induction B with
  | zero => exact ⟨1, h1, by decide⟩
  | succ B ih =>
    obtain ⟨b, hb, hBb⟩ := ih
    obtain ⟨c, hc, hbc⟩ := hg b hb
    exact ⟨c, hc, by omega⟩

/-- A full binary prefix through 2^k and any extra coin strictly between 2^k
and 2^(k+1) force all shortest representations to have at most k coins.
Neither leastness of the extra coin nor an unbounded-gap condition is used. -/
theorem global_length_bound_of_binary_extra {S : Set ℕ}
    (hpos : ∀ a ∈ S, 0 < a)
    (hSunbounded : ∀ B : ℕ, ∃ b ∈ S, B < b) (hu : UniqueSSR S)
    (R : ℕ → Multiset ℕ) (hR : ∀ n : ℕ, IsShortest S n (R n))
    (k C : ℕ) (hC : C ∈ S) (hlo : 2 ^ k < C) (hhi : C < 2 ^ (k + 1))
    (hpows : ∀ i ≤ k, 2 ^ i ∈ S) : ∀ n : ℕ, (R n).card ≤ k := by
  classical
  have h1 : 1 ∈ S := by simpa only [pow_zero] using hpows 0 (Nat.zero_le k)
  have hrem : C - 2 ^ k < 2 ^ k := by
    rw [pow_succ] at hhi
    omega
  obtain ⟨D, hD, hDsum, _hDcard⟩ := exists_binary_finset k (C - 2 ^ k) hrem
  have hnot : 2 ^ k ∉ D := by
    intro hmem
    obtain ⟨i, hi, heq⟩ := hD (2 ^ k) hmem
    have hlt := Nat.pow_lt_pow_right (by decide : 1 < 2) hi
    omega
  have hDpos : 0 < D.card := by
    by_contra! hzero
    have hDempty : D = ∅ := Finset.card_eq_zero.mp (by omega)
    have hremzero : C - 2 ^ k = 0 := by simpa only [hDempty, Finset.empty_val,
      Multiset.sum_zero] using hDsum.symm
    omega
  let T := insert (2 ^ k) D
  have hT : ∀ a ∈ T, a ∈ S := by
    intro a ha
    rcases Finset.mem_insert.mp ha with heq | hmem
    · simpa only [heq] using hpows k (Nat.le_refl k)
    · obtain ⟨i, hi, heq⟩ := hD a hmem
      simpa only [heq] using hpows i (by omega)
  have hsmall : ∀ a ∈ T, a ≤ 2 ^ k := by
    intro a ha
    rcases Finset.mem_insert.mp ha with heq | hmem
    · omega
    · obtain ⟨i, hi, heq⟩ := hD a hmem
      have hlt := Nat.pow_lt_pow_right (by decide : 1 < 2) hi
      omega
  have hTsum : T.val.sum = C := by
    dsimp only [T]
    rw [Finset.insert_val_of_notMem hnot, Multiset.sum_cons, hDsum]
    omega
  have hU : IsRep S T.val.sum ({C} : Multiset ℕ) := by
    constructor
    · intro a ha
      have heq : a = C := by simpa only [Multiset.mem_singleton] using ha
      simpa only [heq] using hC
    · simpa only [Multiset.sum_singleton] using hTsum.symm
  have hshorter : ({C} : Multiset ℕ).card < T.card := by
    dsimp only [T]
    rw [Multiset.card_singleton, Finset.card_insert_of_notMem hnot]
    omega
  have hprefix : ∀ n : ℕ, n < 2 ^ k → (R n).card ≤ k := by
    intro n hn
    obtain ⟨E, hE, hEsum, hEcard⟩ := exists_binary_finset k n hn
    have hErep : IsRep S n E.val := by
      refine ⟨?_, hEsum⟩
      intro a ha
      obtain ⟨i, hi, heq⟩ := hE a (by simpa using ha)
      simpa only [heq] using hpows i (by omega)
    exact ((hR n).2 E.val hErep).trans hEcard
  exact global_length_bound_of_shortening hpos h1 hSunbounded hu R hR T hT
    (2 ^ k) hsmall {C} hU hshorter k hprefix

/-- Directly compatible with the root hypotheses and the binary-prefix/extra
coin outputs of R1.least_departure. Additional R1 outputs (k >= 3, leastness,
and the three-summand obstruction) are not required for this consequence. -/
theorem global_length_bound_at_least_departure {S : Set ℕ}
    (hs : ((∀ c ∈ S, 0 < c) ∧
      (∀ a ∈ S, ∃ b ∈ S, a < b ∧ b ≤ 2 * a) ∧
      (∀ D : ℕ, ∃ a ∈ S, ∀ c ∈ S, a < c → a + D < c) ∧ UniqueSSR S))
    (R : ℕ → Multiset ℕ) (hR : ∀ n : ℕ, IsShortest S n (R n))
    (k C : ℕ) (hC : C ∈ S) (hlo : 2 ^ k < C) (hhi : C < 2 ^ (k + 1))
    (hpows : ∀ i ≤ k, 2 ^ i ∈ S) : ∀ n : ℕ, (R n).card ≤ k := by
  have h1 : 1 ∈ S := by simpa only [pow_zero] using hpows 0 (Nat.zero_le k)
  have hSunbounded : ∀ B : ℕ, ∃ b ∈ S, B < b := by
    apply coin_set_unbounded_of_successor h1
    intro a ha
    obtain ⟨b, hb, hab, _hupper⟩ := hs.2.1 a ha
    exact ⟨b, hb, hab⟩
  exact global_length_bound_of_binary_extra hs.1 hSunbounded hs.2.2.2 R hR
    k C hC hlo hhi hpows

end OMA.CoinMaximum489584



/-!
# Conditional classification and an exact bounded-length alternative

The following extension removes any reliance on R1.least_departure. Under
positive coins, the root growth condition, and UniqueSSR, unbounded shortest
lengths imply that the coin set is exactly the powers of two. The unbounded-
length hypothesis is explicit and is not derived from the root's gap condition.
The final dichotomy isolates bounded shortest lengths as the remaining case.
-/

namespace OMA.CoinMaximum489584

open OMA.S_mo_489584

/-- A representation of 1 using positive natural-number coins must use coin 1. -/
theorem one_mem_of_positive_rep {S : Set ℕ} (hpos : ∀ a ∈ S, 0 < a)
    {M : Multiset ℕ} (hM : IsRep S 1 M) : 1 ∈ S := by
  have hne : M ≠ 0 := by
    intro hzero
    have hsum := hM.2
    rw [hzero, Multiset.sum_zero] at hsum
    omega
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
  have haS := hM.1 a ha
  have hap := hpos a haS
  have hale := Multiset.le_sum_of_mem ha
  have hsum := hM.2
  have heq : a = 1 := by omega
  simpa only [heq] using haS

/-- With the exact root growth condition, unbounded shortest lengths force the
binary coin system. The unbounded-length assumption is not a conclusion from
unbounded denomination gaps; that separate bridge is the unresolved root case. -/
theorem binary_of_unbounded_shortest_lengths {S : Set ℕ}
    (hpos : ∀ a ∈ S, 0 < a)
    (hg : ∀ a ∈ S, ∃ b ∈ S, a < b ∧ b ≤ 2 * a) (hu : UniqueSSR S)
    (R : ℕ → Multiset ℕ) (hR : ∀ n : ℕ, IsShortest S n (R n))
    (hlength : ∀ K : ℕ, ∃ n : ℕ, K < (R n).card) :
    S = Set.range (fun k : ℕ => 2 ^ k) := by
  classical
  have h1 : 1 ∈ S := one_mem_of_positive_rep hpos (hR 1).1
  have hSunbounded : ∀ B : ℕ, ∃ b ∈ S, B < b := by
    apply coin_set_unbounded_of_successor h1
    intro a ha
    obtain ⟨b, hb, hab, _hupper⟩ := hg a ha
    exact ⟨b, hb, hab⟩
  have hprefix : ∀ k : ℕ, ∀ i ≤ k, 2 ^ i ∈ S := by
    intro k
    induction k with
    | zero =>
      intro i hi
      have hi0 : i = 0 := by omega
      simpa only [hi0, pow_zero] using h1
    | succ k ih =>
      obtain ⟨b, hb, hlo, hupper⟩ := hg (2 ^ k) (ih k (Nat.le_refl k))
      have hle : b ≤ 2 ^ (k + 1) := by
        simpa only [pow_succ, Nat.mul_comm] using hupper
      have heq : b = 2 ^ (k + 1) := by
        by_contra hne
        have hstrict : b < 2 ^ (k + 1) := by omega
        have hbound := global_length_bound_of_binary_extra hpos hSunbounded hu
          R hR k b hb hlo hstrict ih
        obtain ⟨n, hn⟩ := hlength k
        have hnk := hbound n
        omega
      have hnext : 2 ^ (k + 1) ∈ S := by simpa only [heq] using hb
      intro i hi
      by_cases hprev : i ≤ k
      · exact ih i hprev
      · have hieq : i = k + 1 := by omega
        simpa only [hieq] using hnext
  have hpows : ∀ k : ℕ, 2 ^ k ∈ S := fun k => hprefix k k (Nat.le_refl k)
  apply Set.ext
  intro a
  constructor
  · intro ha
    obtain ⟨T, hT, hTsum, _hTcard⟩ :=
      exists_binary_finset a a (Nat.lt_two_pow_self (n := a))
    have hTS : ∀ t ∈ T, t ∈ S := by
      intro t ht
      obtain ⟨i, _hi, heq⟩ := hT t ht
      simpa only [heq] using hpows i
    have hsingle : ∀ t ∈ ({a} : Finset ℕ), t ∈ S := by
      intro t ht
      have heq : t = a := Finset.mem_singleton.mp ht
      simpa only [heq] using ha
    have hsame : T = ({a} : Finset ℕ) :=
      distinct_subset_sums_of_unbounded_length hpos h1 hSunbounded hu R hR hlength
        T {a} hTS hsingle (by simpa using hTsum)
    have haT : a ∈ T := by rw [hsame]; simp
    obtain ⟨i, _hi, hai⟩ := hT a haT
    exact ⟨i, hai.symm⟩
  · rintro ⟨k, rfl⟩
    exact hpows k

/-- Under positivity, growth, and UniqueSSR, either the system is binary or
all shortest lengths admit one finite global bound. No gap condition has been
used to exclude the latter alternative. -/
theorem binary_or_bounded_shortest_lengths {S : Set ℕ}
    (hpos : ∀ a ∈ S, 0 < a)
    (hg : ∀ a ∈ S, ∃ b ∈ S, a < b ∧ b ≤ 2 * a) (hu : UniqueSSR S)
    (R : ℕ → Multiset ℕ) (hR : ∀ n : ℕ, IsShortest S n (R n)) :
    S = Set.range (fun k : ℕ => 2 ^ k) ∨ ∃ K : ℕ, ∀ n : ℕ, (R n).card ≤ K := by
  classical
  by_cases hbounded : ∃ K : ℕ, ∀ n : ℕ, (R n).card ≤ K
  · exact Or.inr hbounded
  · have hlength : ∀ K : ℕ, ∃ n : ℕ, K < (R n).card := by
      intro K
      by_contra! hK
      exact hbounded ⟨K, hK⟩
    exact Or.inl (binary_of_unbounded_shortest_lengths hpos hg hu R hR hlength)

end OMA.CoinMaximum489584


-- Append after FiniteLaplace.lean and HistogramSuffix.lean.
namespace OMA.CoinAnalytic489584

noncomputable def denomPrefix (D : Set ℕ) (T : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (T+1)).filter (· ∈ D)

noncomputable def orderedPrefix (D : Set ℕ) (H T : ℕ) : Finset (Fin H → ℕ) :=
  (Fintype.piFinset (fun _ : Fin H => denomPrefix D T)).filter (fun w => ∑ i, w i ≤ T)

theorem mem_denomPrefix {D : Set ℕ} {T s : ℕ} :
    s ∈ denomPrefix D T ↔ s ∈ D ∧ s ≤ T := by
  classical
  simp [denomPrefix, and_comm]

theorem mem_orderedPrefix {D : Set ℕ} {H T : ℕ} {w : Fin H → ℕ} :
    w ∈ orderedPrefix D H T ↔ (∀ i, w i ∈ D) ∧ ∑ i, w i ≤ T := by
  classical
  constructor
  · intro hw
    obtain ⟨hp, htotal⟩ := Finset.mem_filter.mp hw
    refine ⟨fun i => (mem_denomPrefix.mp (Fintype.mem_piFinset.mp hp i)).1, htotal⟩
  · rintro ⟨hp, ht⟩
    apply Finset.mem_filter.mpr
    refine ⟨Fintype.mem_piFinset.mpr (fun i => mem_denomPrefix.mpr ⟨hp i, ?_⟩), ht⟩
    exact le_trans (Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) ht

end OMA.CoinAnalytic489584

/- Append after ConditionalClassification and WordSandwichSuffix. -/
namespace OMA.CoinAmountCount489584

open OMA.S_mo_489584 OMA.CoinAnalytic489584
open scoped Classical

/-- Possible sums of at most q letters from A, including repetition. -/
def shortTotals (A : Finset ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | q+1 => ((insert 0 A) ×ˢ (shortTotals A q)).image (fun z => z.1+z.2)

theorem card_shortTotals (A : Finset ℕ) (q : ℕ) :
    (shortTotals A q).card ≤ (A.card+1)^q := by
  induction q with
  | zero => simp [shortTotals]
  | succ q ih =>
    have hins : (insert 0 A).card ≤ A.card+1 := by
      by_cases hm : 0 ∈ A <;> simp [hm]
    calc
      _ ≤ ((insert 0 A) ×ˢ shortTotals A q).card := Finset.card_image_le
      _ = (insert 0 A).card*(shortTotals A q).card := Finset.card_product _ _
      _ ≤ (A.card+1)*(A.card+1)^q := Nat.mul_le_mul hins ih
      _ = _ := by rw [pow_succ, Nat.mul_comm]

theorem mem_shortTotals (A : Finset ℕ) (M : Multiset ℕ)
    (hm : ∀ s ∈ M, s ∈ A) (q : ℕ) (hq : M.card ≤ q) : M.sum ∈ shortTotals A q := by
  have hzero (k : ℕ) : 0 ∈ shortTotals A k := by
    induction k with
    | zero => simp [shortTotals]
    | succ k ih =>
      exact Finset.mem_image.mpr ⟨(0,0),
        Finset.mem_product.mpr ⟨Finset.mem_insert_self _ _, ih⟩, rfl⟩
  induction M using Multiset.induction_on generalizing q with
  | empty => simpa using hzero q
  | cons a U ih =>
    cases q with
    | zero => simp at hq
    | succ q =>
      have ha := hm a (Multiset.mem_cons_self _ _)
      have hu (z : ℕ) (hz : z ∈ U) := hm z (Multiset.mem_cons.mpr (Or.inr hz))
      have hc : U.card ≤ q := by simpa using hq
      exact Finset.mem_image.mpr ⟨(a,U.sum),
        Finset.mem_product.mpr ⟨Finset.mem_insert_of_mem ha, ih hu q hc⟩,
        (Multiset.sum_cons _ _).symm⟩

/-- Original-value alphabet for payments of pn, n≤X. Every exceptional
denomination occurs below A. A divided denomination is bounded by X itself. -/
noncomputable def paymentAlphabet (S : Set ℕ) (p A X : ℕ) : Finset ℕ :=
  Finset.range A ∪ (denomPrefix {s | p*s ∈ S} X).image (p*·)

theorem card_paymentAlphabet (S : Set ℕ) (p A X : ℕ) :
    (paymentAlphabet S p A X).card ≤ A + (denomPrefix {s | p*s ∈ S} X).card := by
  calc
    _ ≤ (Finset.range A).card+((denomPrefix {s | p*s ∈ S} X).image (p*·)).card :=
      Finset.card_union_le _ _
    _ ≤ _ := by
      rw [Finset.card_range]
      exact Nat.add_le_add_left (Finset.card_image_le
        (s := denomPrefix {s | p*s ∈ S} X) (f := (p*·))) A

theorem mem_paymentAlphabet {S : Set ℕ} {p A X n : ℕ} (hp : 0 < p)
    (hdiv : ∀ s ∈ S, A ≤ s → p ∣ s) (hn : n ≤ X) (M : Multiset ℕ) (hM : IsRep S (p*n) M)
    (s : ℕ) (hs : s ∈ M) : s ∈ paymentAlphabet S p A X := by
  by_cases ha : s < A
  · exact Finset.mem_union_left _ (Finset.mem_range.mpr ha)
  · have hsS := hM.1 s hs
    obtain ⟨z, hz⟩ := hdiv s hsS (by omega)
    have hle : p*z ≤ p*n := by
      rw [← hz, ← hM.2]
      exact Multiset.le_sum_of_mem hs
    have hzX : z ≤ X := (Nat.le_of_mul_le_mul_left hle hp).trans hn
    have hzS : p*z ∈ S := by rw [← hz]; exact hsS
    exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨z, mem_denomPrefix.mpr ⟨hzS, hzX⟩, hz.symm⟩)

private theorem card_of_scaled_cover (p : ℕ) (hp : 0 < p) (Z T : Finset ℕ)
    (hcover : ∀ n ∈ Z, p*n ∈ T) : Z.card ≤ T.card := by
  have hi : Function.Injective (p*·) := fun _ _ he => Nat.eq_of_mul_eq_mul_left hp he
  calc
    _ = (Z.image (p*·)).card := (Finset.card_image_of_injective _ hi).symm
    _ ≤ _ := Finset.card_le_card (by
      intro x hx
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
      exact hcover n hn)

/-- Cardinality of all low original ranks in the scaled interval. -/
theorem card_low_amounts {S : Set ℕ} (p A X q : ℕ) (hp : 0 < p)
    (hdiv : ∀ s ∈ S, A ≤ s → p ∣ s) (R : ℕ → Multiset ℕ)
    (hR : ∀ z, IsRep S z (R z)) :
    ((Finset.range (X+1)).filter (fun n => (R (p*n)).card ≤ q)).card ≤
      (A + (denomPrefix {s | p*s ∈ S} X).card + 1)^q := by
  let W := paymentAlphabet S p A X
  apply le_trans (b := (shortTotals W q).card)
  · apply card_of_scaled_cover p hp
    intro n hn
    obtain ⟨hx, hc⟩ := Finset.mem_filter.mp hn
    have hX := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
    rw [← (hR (p*n)).2]
    exact mem_shortTotals W (R (p*n)) (mem_paymentAlphabet hp hdiv hX _ (hR _) ) q hc
  · exact (card_shortTotals W q).trans (Nat.pow_le_pow_left
      (Nat.add_le_add_right (card_paymentAlphabet S p A X) 1) q)

/-- One exceptional coin costs one slot. Remaining original coins may still
be mixed and may repeat. -/
theorem card_mixed_amounts {S : Set ℕ} (p A X q : ℕ) (hp : 0 < p)
    (hdiv : ∀ s ∈ S, A ≤ s → p ∣ s) (R : ℕ → Multiset ℕ)
    (hR : ∀ z, IsRep S z (R z)) :
    ((Finset.range (X+1)).filter (fun n =>
      (R (p*n)).card ≤ q+1 ∧ ∃ s ∈ R (p*n), ¬p ∣ s)).card ≤
      A*(A+(denomPrefix {s | p*s ∈ S} X).card+1)^q := by
  classical
  let W := paymentAlphabet S p A X
  let Z := ((Finset.range A) ×ˢ shortTotals W q).image (fun z => z.1+z.2)
  apply le_trans (b := Z.card)
  · apply card_of_scaled_cover p hp
    intro n hn
    obtain ⟨hx, hc, s, hmem, hbad⟩ := Finset.mem_filter.mp hn
    have hX := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
    have hsA : s < A := by
      by_contra! hge
      exact hbad (hdiv s ((hR _).1 s hmem) hge)
    obtain ⟨U, he⟩ := Multiset.exists_cons_of_mem hmem
    have halph := mem_paymentAlphabet hp hdiv hX _ (hR (p*n))
    have hU (v : ℕ) (hv : v ∈ U) : v ∈ W := by
      apply halph v
      rw [he]
      exact Multiset.mem_cons.mpr (Or.inr hv)
    have hcard : U.card ≤ q := by simpa [he] using hc
    have hsum := (hR (p*n)).2
    rw [he, Multiset.sum_cons] at hsum
    exact Finset.mem_image.mpr ⟨(s,U.sum), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr hsA, mem_shortTotals W U hU q hcard⟩, hsum⟩
  · calc
      _ ≤ ((Finset.range A) ×ˢ shortTotals W q).card := Finset.card_image_le
      _ = A*(shortTotals W q).card := by simp
      _ ≤ _ := Nat.mul_le_mul_left A ((card_shortTotals W q).trans (Nat.pow_le_pow_left
        (Nat.add_le_add_right (card_paymentAlphabet S p A X) 1) q))

end OMA.CoinAmountCount489584


/- Append after LowAmountsSuffix. -/
namespace OMA.CoinAmountCount489584

open OMA.S_mo_489584 OMA.CoinAnalytic489584
open scoped Classical

theorem repeated_of_not_nodup (M : Multiset ℕ) (h : ¬M.Nodup) :
    ∃ s U, M = s ::ₘ s ::ₘ U := by
  induction M using Multiset.induction_on with
  | empty => simp at h
  | cons a U ih =>
    by_cases hm : a ∈ U
    · obtain ⟨V, he⟩ := Multiset.exists_cons_of_mem hm
      exact ⟨a,V,congrArg (fun s => a ::ₘ s) he⟩
    · have hbad : ¬U.Nodup := fun hU => h (Multiset.nodup_cons.mpr ⟨hm,hU⟩)
      obtain ⟨s,V,rfl⟩ := ih hbad
      refine ⟨s,a ::ₘ V, ?_⟩
      calc
        _ = s ::ₘ a ::ₘ s ::ₘ V := Multiset.cons_swap _ _ _
        _ = _ := congrArg (fun W => s ::ₘ W) (Multiset.cons_swap _ _ _)

/-- A repeated coin uses two slots but gives only one freely chosen label. -/
theorem card_repeated_amounts {S : Set ℕ} (p A X q : ℕ) (hp : 0 < p)
    (hdiv : ∀ s ∈ S, A ≤ s → p ∣ s) (R : ℕ → Multiset ℕ)
    (hR : ∀ z, IsRep S z (R z)) :
    ((Finset.range (X+1)).filter (fun n =>
      (R (p*n)).card ≤ q+2 ∧ ∃ s U, R (p*n) = s ::ₘ s ::ₘ U)).card ≤
      (A+(denomPrefix {s | p*s ∈ S} X).card+1)^(q+1) := by
  classical
  let W := paymentAlphabet S p A X
  let M := A+(denomPrefix {s | p*s ∈ S} X).card+1
  let Z := (W ×ˢ shortTotals W q).image (fun z => z.1+(z.1+z.2))
  apply le_trans (b := Z.card)
  · apply card_of_scaled_cover p hp
    intro n hn
    obtain ⟨hx,hc,s,U,he⟩ := Finset.mem_filter.mp hn
    have hX := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
    have halph := mem_paymentAlphabet hp hdiv hX _ (hR (p*n))
    have hs : s ∈ W := halph s (he ▸ Multiset.mem_cons_self _ _)
    have hU (v : ℕ) (hv : v ∈ U) : v ∈ W := by
      apply halph v
      rw [he]
      exact Multiset.mem_cons.mpr (Or.inr (Multiset.mem_cons.mpr (Or.inr hv)))
    have hcard : U.card ≤ q := by
      rw [he, Multiset.card_cons, Multiset.card_cons] at hc
      omega
    have hsum := (hR (p*n)).2
    rw [he, Multiset.sum_cons, Multiset.sum_cons] at hsum
    exact Finset.mem_image.mpr ⟨(s,U.sum),
      Finset.mem_product.mpr ⟨hs, mem_shortTotals W U hU q hcard⟩, hsum⟩
  · have hWM : W.card+1 ≤ M := Nat.add_le_add_right (card_paymentAlphabet S p A X) 1
    calc
      _ ≤ (W ×ˢ shortTotals W q).card := Finset.card_image_le
      _ = W.card*(shortTotals W q).card := Finset.card_product _ _
      _ ≤ M*M^q := Nat.mul_le_mul (by omega)
        ((card_shortTotals W q).trans (Nat.pow_le_pow_left hWM q))
      _ = _ := by rw [pow_succ, Nat.mul_comm]

end OMA.CoinAmountCount489584



namespace OMA.CoinWordCount489584

noncomputable def alphabetWords (A : Finset ℕ) (j : ℕ) : Finset (Fin j → ℕ) :=
  Fintype.piFinset (fun _ : Fin j => A)

noncomputable def failingWords (A : Finset ℕ) (g : ℕ → ℕ) (b j : ℕ) :
    Finset (Fin j → ℕ) :=
  (alphabetWords A j).filter (fun w => g (b+∑ i, w i) < g b+j)

/-- The first position where the optimal rank fails to increase costs at most
L choices. The other coordinates remain arbitrary, including repetitions. -/
theorem card_failingWords (A : Finset ℕ) (g : ℕ → ℕ) (H L : ℕ)
    (hstep : ∀ b, ∀ a ∈ A, g (b+a) ≤ g b+1)
    (hlinks : ∀ b, g b < H → (A.filter (fun a => g (b+a) ≤ g b)).card ≤ L)
    (j b : ℕ) (hheight : g b+j ≤ H) :
    (failingWords A g b j).card ≤ j*L*A.card^(j-1) := by
  classical
  induction j generalizing b with
  | zero => simp [failingWords]
  | succ j ih =>
    let B := A.filter (fun a => g (b+a) ≤ g b)
    let G := A.filter (fun a => g b < g (b+a))
    let cons (a : ℕ) (v : Fin j → ℕ) : Fin (j+1) → ℕ := Fin.cases a v
    let F (a : ℕ) := (alphabetWords A j).image (cons a)
    let J (a : ℕ) := (failingWords A g (b+a) j).image (cons a)
    have hB : B.card ≤ L := hlinks b (by omega)
    have hG : G.card ≤ A.card := Finset.card_le_card (Finset.filter_subset _ _)
    have hcardW : (alphabetWords A j).card = A.card^j := by
      simp [alphabetWords]
    have hsub : failingWords A g b (j+1) ⊆ B.biUnion F ∪ G.biUnion J := by
      intro w hw
      obtain ⟨hletters, hfail⟩ := Finset.mem_filter.mp hw
      have hmem (i : Fin (j+1)) : w i ∈ A := Fintype.mem_piFinset.mp hletters i
      let v := fun i : Fin j => w i.succ
      have hv : v ∈ alphabetWords A j := Fintype.mem_piFinset.mpr (fun i => hmem i.succ)
      have hcons : cons (w 0) v = w := by
        funext i
        exact Fin.cases rfl (fun _ => rfl) i
      by_cases hbad : g (b+w 0) ≤ g b
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
          ⟨w 0, Finset.mem_filter.mpr ⟨hmem 0,hbad⟩,
            Finset.mem_image.mpr ⟨v,hv,hcons⟩⟩)
      · have hgood : g (b+w 0) = g b+1 := by
          have := hstep b (w 0) (hmem 0)
          omega
        have htotal : b+∑ i, w i = (b+w 0)+∑ i, v i := by
          rw [Fin.sum_univ_succ]
          simp only [v, Nat.add_assoc]
        rw [htotal] at hfail
        have hvbad : v ∈ failingWords A g (b+w 0) j :=
          Finset.mem_filter.mpr ⟨hv, by omega⟩
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨w 0, Finset.mem_filter.mpr ⟨hmem 0,by omega⟩,
            Finset.mem_image.mpr ⟨v,hvbad,hcons⟩⟩)
    have hbadCount : (B.biUnion F).card ≤ L*A.card^j :=
      (Finset.card_biUnion_le_card_mul B F _ (fun _ _ =>
        Finset.card_image_le.trans hcardW.le)).trans (Nat.mul_le_mul_right _ hB)
    have hgoodCount : (G.biUnion J).card ≤ A.card*(j*L*A.card^(j-1)) := by
      apply le_trans (Finset.card_biUnion_le_card_mul G J (j*L*A.card^(j-1)) ?_)
        (Nat.mul_le_mul_right _ hG)
      intro a ha
      obtain ⟨hmem, _⟩ := Finset.mem_filter.mp ha
      have hh := hstep b a hmem
      exact Finset.card_image_le.trans (ih (b+a) (by omega))
    calc
      _ ≤ (B.biUnion F ∪ G.biUnion J).card := Finset.card_le_card hsub
      _ ≤ (B.biUnion F).card + (G.biUnion J).card := Finset.card_union_le _ _
      _ ≤ L*A.card^j + A.card*(j*L*A.card^(j-1)) := Nat.add_le_add hbadCount hgoodCount
      _ = _ := by
        cases j with
        | zero => simp
        | succ j => simp only [Nat.succ_sub_one, pow_succ]; ring

theorem card_nonoptimal_words (A : Finset ℕ) (g : ℕ → ℕ) (H L j : ℕ)
    (hz : g 0 = 0) (hj : j ≤ H)
    (hstep : ∀ b, ∀ a ∈ A, g (b+a) ≤ g b+1)
    (hlinks : ∀ b, g b < H → (A.filter (fun a => g (b+a) ≤ g b)).card ≤ L) :
    ((Fintype.piFinset (fun _ : Fin j => A)).filter
      (fun w => g (∑ i, w i) < j)).card ≤ j*L*A.card^(j-1) := by
  simpa only [failingWords, alphabetWords, hz, Nat.zero_add] using
    card_failingWords A g H L hstep hlinks j 0 (by simpa [hz] using hj)

end OMA.CoinWordCount489584


/- Append after FirstFailure, ConditionalClassification and WordSandwichSuffix. -/
namespace OMA.CoinWordCount489584

open OMA.S_mo_489584 OMA.CoinMaximum489584 OMA.CoinAnalytic489584

/-- One scaled pure coin can be appended to an original, possibly mixed,
optimal payment of pb. -/
theorem scaled_rank_step {S : Set ℕ} (R : ℕ → Multiset ℕ)
    (hR : ∀ n, IsShortest S n (R n)) (p b a : ℕ) (ha : p*a ∈ S) :
    (R (p*(b+a))).card ≤ (R (p*b)).card+1 := by
  let T := p*a ::ₘ R (p*b)
  have hrep : IsRep S (p*(b+a)) T := by
    refine ⟨?_, ?_⟩
    · intro s hs
      rcases Multiset.mem_cons.mp hs with rfl | hm
      · exact ha
      · exact (hR _).1.1 s hm
    · change (p*a ::ₘ R (p*b)).sum = p*(b+a)
      rw [Multiset.sum_cons, (hR _).1.2, Nat.mul_add, Nat.add_comm]
  simpa only [T, Multiset.card_cons] using (hR _).2 T hrep

/-- The finite link bound bounds nonoptimal H-words in the very same
cumulative count used by the Laplace transform. -/
theorem card_nonoptimal_orderedPrefix {S : Set ℕ} (R : ℕ → Multiset ℕ)
    (hR : ∀ n, IsShortest S n (R n)) (p X H L j : ℕ) (hj : j ≤ H)
    (hlinks : ∀ b, (R (p*b)).card < H →
      ((denomPrefix {s | p*s ∈ S} X).filter (fun a =>
        (R (p*(b+a))).card ≤ (R (p*b)).card)).card ≤ L) :
    ((orderedPrefix {s | p*s ∈ S} j X).filter (fun w =>
      (R (p*∑ i, w i)).card < j)).card ≤
      j*L*(denomPrefix {s | p*s ∈ S} X).card^(j-1) := by
  classical
  let D : Set ℕ := {s | p*s ∈ S}
  let A := denomPrefix D X
  let g := fun b : ℕ => (R (p*b)).card
  have hg : g 0 = 0 := by simpa [g] using shortest_zero_card (hR 0)
  have hstep (b a : ℕ) (ha : a ∈ A) : g (b+a) ≤ g b+1 :=
    scaled_rank_step R hR p b a (mem_denomPrefix.mp ha).1
  apply le_trans (b := ((Fintype.piFinset (fun _ : Fin j => A)).filter
    (fun w => g (∑ i, w i) < j)).card)
  · apply Finset.card_le_card
    intro w hw
    obtain ⟨hordered, hbad⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hordered).1, hbad⟩
  · exact card_nonoptimal_words A g H L j hg hj hstep hlinks

end OMA.CoinWordCount489584



namespace OMA.CoinWordGrowth489584

/-- A power cutoff for every natural X, including points between consecutive
perfect powers. The coefficient is independent of X. -/
theorem exists_power_cutoff (l X : ℕ) (hl : 0 < l) :
    ∃ y : ℕ, 0 < y ∧ X ≤ y^l ∧ y^l ≤ 2^l*(X+1) := by
  have hex : ∃ y : ℕ, 0 < y ∧ X ≤ y^l :=
    ⟨X+1,by omega,(Nat.le_succ _).trans (Nat.le_self_pow (by omega : l ≠ 0) _)⟩
  let y := Nat.find hex
  obtain ⟨hy,hX⟩ : 0 < y ∧ X ≤ y^l := Nat.find_spec hex
  refine ⟨y,hy,hX,?_⟩
  by_cases hy1 : y = 1
  · rw [hy1,one_pow]
    exact Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
  · have hy2 : 0 < y-1 := by omega
    have hsmall : (y-1)^l < X := by
      by_contra! h
      have := Nat.find_min' hex ⟨hy2,h⟩
      change y ≤ y-1 at this
      omega
    calc
      _ ≤ (2*(y-1))^l := Nat.pow_le_pow_left (by omega) _
      _ = _ := mul_pow _ _ _
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

/-- Absorb the first-failure term in the unrestricted word count. -/
theorem critical_power_bound (h m s l U V : ℕ) (hl : h+1 ≤ l)
    (hm : m^(h+1) ≤ U+(h+1)*s*m^h) (hs : s^l ≤ V) :
    m^(h+1) ≤ 2*U+(2*(h+1))^(h+1)*(V+1) := by
  by_cases hsmall : m ≤ 2*(h+1)*s
  · have hs' : s^(h+1) ≤ V+1 := by
      by_cases hz : s = 0
      · simp [hz]
      · exact (Nat.pow_le_pow_right (by omega : 0 < s) hl).trans (hs.trans (Nat.le_succ _))
    calc
      _ ≤ (2*(h+1)*s)^(h+1) := Nat.pow_le_pow_left hsmall _
      _ = (2*(h+1))^(h+1)*s^(h+1) := mul_pow _ _ _
      _ ≤ (2*(h+1))^(h+1)*(V+1) := Nat.mul_le_mul_left _ hs'
      _ ≤ _ := Nat.le_add_left _ _
  · have hh := Nat.mul_le_mul_right (m^h) (show 2*(h+1)*s ≤ m by omega)
    have hhalf : 2*((h+1)*s*m^h) ≤ m^(h+1) := by
      calc
        _ = (2*(h+1)*s)*m^h := by ring
        _ ≤ m*m^h := hh
        _ = _ := by rw [pow_succ,Nat.mul_comm]
    omega

/-- Critical global growth with coefficients fixed across all amounts. -/
theorem critical_power_linear (h l U V : ℕ) (hl : h+1 ≤ l) (M L : ℕ → ℕ)
    (hm : ∀ n, (M n)^(h+1) ≤ U*(n+1)+(h+1)*L n*(M n)^h)
    (hs : ∀ n, (L n)^l ≤ V*(n+1)) :
    ∃ C : ℕ, ∀ n, (M n)^(h+1) ≤ C*(n+1) := by
  refine ⟨2*U+(2*(h+1))^(h+1)*(V+1),?_⟩
  intro n
  have hh := critical_power_bound h (M n) (L n) l _ _ hl (hm n) (hs n)
  have hv : V*(n+1)+1 ≤ (V+1)*(n+1) := by rw [Nat.succ_mul]; omega
  calc
    _ ≤ _ := hh
    _ ≤ 2*(U*(n+1))+(2*(h+1))^(h+1)*((V+1)*(n+1)) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ hv) _
    _ = _ := by ring

/-- An elementary fixed-threshold substitute for comparing real fractional
powers. For every integer coefficient, the lower-order term is at most the
scale plus an absolute constant, independent of the scale. -/
theorem subcritical_product (h l CM CL v m s X : ℕ) (hl : h+2 ≤ l)
    (hm : m^(h+1) ≤ CM*X) (hs : s^l ≤ CL*X) :
    let F := v*(CM+1)
    let D := v*F^h
    let T := (CL+1)*D
    v*m^h*s ≤ D*T^(h+1) + X := by
  dsimp only
  let F := v*(CM+1)
  let D := v*F^h
  let T := (CL+1)*D
  change v*m^h*s ≤ D*T^(h+1)+X
  by_cases hlarge : F*s ≤ m
  · have hbound : (CM+1)*(v*m^h*s) ≤ (CM+1)*X := calc
      _ = (F*s)*m^h := by dsimp [F]; ring
      _ ≤ m*m^h := Nat.mul_le_mul_right _ hlarge
      _ = m^(h+1) := by rw [pow_succ,Nat.mul_comm]
      _ ≤ CM*X := hm
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_succ _)
    exact (Nat.le_of_mul_le_mul_left hbound (by omega)).trans (Nat.le_add_left _ _)
  · have hb : v*m^h*s ≤ D*s^(h+1) := calc
      _ ≤ v*(F*s)^h*s := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (by omega : m ≤ F*s) h))
      _ = _ := by dsimp [D]; rw [mul_pow,pow_succ]; ring
    by_cases hsmall : s ≤ T
    · exact hb.trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsmall _)).trans
        (Nat.le_add_right _ _))
    · have hsp : 0 < s := by omega
      have hbound : (CL+1)*(D*s^(h+1)) ≤ (CL+1)*X := calc
        _ = T*s^(h+1) := by dsimp [T]; ring
        _ ≤ s*s^(h+1) := Nat.mul_le_mul_right _ (by omega)
        _ = s^(h+2) := by rw [show h+2=(h+1)+1 by omega, pow_succ s (h+1),Nat.mul_comm]
        _ ≤ s^l := Nat.pow_le_pow_right hsp hl
        _ ≤ CL*X := hs
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_succ _)
      exact hb.trans ((Nat.le_of_mul_le_mul_left hbound (by omega)).trans (Nat.le_add_left _ _))

/-- The little-o bound in precisely the affine-error form required by the
finite Laplace lemma. -/
theorem subcritical_affine_error (h l CM CL : ℕ) (hl : h+2 ≤ l) (M L : ℕ → ℕ)
    (hm : ∀ n, (M n)^(h+1) ≤ CM*(n+1)) (hs : ∀ n, (L n)^l ≤ CL*(n+1)) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ,
      (((M n)^h*L n : ℕ):ℝ) ≤ C+ε*(n:ℝ) := by
  intro ε he
  obtain ⟨v,hv⟩ := exists_nat_gt (1/ε)
  have hvpos : 0 < (v:ℝ) := (div_pos zero_lt_one he).trans hv
  have hrec : 1/(v:ℝ) ≤ ε := (div_le_iff₀ hvpos).2 (by
    have hh := (div_lt_iff₀ he).1 hv
    linarith)
  let F := v*(CM+1)
  let D := v*F^h
  let T := (CL+1)*D
  let C₀ := D*T^(h+1)+1
  refine ⟨(C₀:ℝ)/v,?_⟩
  intro n
  have hn := subcritical_product h l CM CL v (M n) (L n) (n+1) hl (hm n) (hs n)
  have hn' : v*((M n)^h*L n) ≤ C₀+n := by
    change v*(M n)^h*L n ≤ D*T^(h+1)+(n+1) at hn
    dsimp [C₀]
    simpa only [Nat.mul_assoc,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hn
  have hc : (v:ℝ)*(((M n)^h*L n : ℕ):ℝ) ≤ (C₀:ℝ)+n := by exact_mod_cast hn'
  calc
    _ ≤ ((C₀:ℝ)+n)/v := (le_div_iff₀ hvpos).2 (by simpa only [mul_comm] using hc)
    _ = (C₀:ℝ)/v+(1/(v:ℝ))*(n:ℝ) := by ring
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right hrec (Nat.cast_nonneg n))

end OMA.CoinWordGrowth489584


/- Append after IntegerWordGrowth. -/
namespace OMA.CoinWordGrowth489584

theorem affine_power_linear (a c h C : ℕ) (M : ℕ → ℕ)
    (hm : ∀ n, (M n)^h ≤ C*(n+1)) :
    ∃ K : ℕ, ∀ n, (a+c*M n)^h ≤ K*(n+1) := by
  refine ⟨(a+c)^h*(C+1),?_⟩
  intro n
  let z := max 1 (M n)
  have hz : 1 ≤ z := le_max_left _ _
  have hzm : M n ≤ z := le_max_right _ _
  have hbase : a+c*M n ≤ (a+c)*z := by
    have ha : a ≤ a*z := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left a hz
    rw [Nat.add_mul]
    exact Nat.add_le_add ha (Nat.mul_le_mul_left c hzm)
  have hzp : z^h ≤ (C+1)*(n+1) := by
    by_cases hp : 1 ≤ M n
    · rw [show z = M n from max_eq_right hp]
      exact (hm n).trans (Nat.mul_le_mul_right (n+1) (Nat.le_succ _))
    · have hz1 : z = 1 := max_eq_left (by omega)
      rw [hz1,one_pow]
      exact Nat.mul_pos (by omega) (by omega)
  calc
    _ ≤ ((a+c)*z)^h := Nat.pow_le_pow_left hbase h
    _ = (a+c)^h*z^h := mul_pow _ _ _
    _ ≤ (a+c)^h*((C+1)*(n+1)) := Nat.mul_le_mul_left _ hzp
    _ = _ := by ring

/-- The integer upper root required by the positive and negative partner
bounds can be chosen at every actual p-scaled prefix. -/
theorem exists_uniform_link_scale (l p a c : ℕ) (hl : 0 < l) :
    ∃ (Y : ℕ → ℕ) (C : ℕ), (∀ n, 0 < Y n ∧ p*n ≤ (Y n)^l) ∧
      ∀ n, (a+c*Y n)^l ≤ C*(n+1) := by
  classical
  choose Y hY using fun n : ℕ => exists_power_cutoff l (p*n) hl
  have hpow (n : ℕ) : (Y n)^l ≤ (2^l*(p+1))*(n+1) := calc
    _ ≤ 2^l*(p*n+1) := (hY n).2.2
    _ ≤ 2^l*((p+1)*(n+1)) := Nat.mul_le_mul_left _ (by ring_nf; omega)
    _ = _ := by ring
  obtain ⟨C,hC⟩ := affine_power_linear a c l _ Y hpow
  exact ⟨Y,C,fun n => ⟨(hY n).1,(hY n).2.1⟩,hC⟩

/-- A finite sandwich with fixed additive exceptions and error coefficients
supplies the real affine-error premise of the analytic moment theorem. -/
theorem affine_error_of_word_sandwich (h l CM CL a b c₀ c₁ : ℕ)
    (hl : h+2 ≤ l) (M L : ℕ → ℕ) (B : ℕ → ℝ) (slope : ℝ)
    (hm : ∀ n, (M n)^(h+1) ≤ CM*(n+1))
    (hs : ∀ n, (L n)^l ≤ CL*(n+1))
    (herr : ∀ n : ℕ, |B n - slope*(n:ℝ)| ≤
      ((c₀+c₁*(a+M n)^h*(b+L n) : ℕ):ℝ)) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ,
      |B n-slope*(n:ℝ)| ≤ C+ε*(n:ℝ) := by
  obtain ⟨CM',hM'⟩ := affine_power_linear a 1 (h+1) CM M hm
  obtain ⟨CL',hL'⟩ := affine_power_linear (c₁*b) c₁ l CL L hs
  intro ε he
  obtain ⟨C,hC⟩ := subcritical_affine_error h l CM' CL' hl
    (fun n => a+1*M n) (fun n => c₁*b+c₁*L n) hM' hL' ε he
  refine ⟨(c₀:ℝ)+C,?_⟩
  intro n
  have heq : c₀+c₁*(a+M n)^h*(b+L n) =
      c₀+(a+1*M n)^h*(c₁*b+c₁*L n) := by ring
  calc
    _ ≤ _ := herr n
    _ = (c₀:ℝ)+(((a+1*M n)^h*(c₁*b+c₁*L n):ℕ):ℝ) := by rw [heq,Nat.cast_add]
    _ ≤ (c₀:ℝ)+(C+ε*n) := add_le_add le_rfl (hC n)
    _ = _ := by ring

end OMA.CoinWordGrowth489584




namespace OMA.CoinCube489584

open OMA.S_mo_489584

/-- A payment at the given amount with at most the given number of coins. -/
def Low (S : Set ℕ) (q n : ℕ) : Prop :=
  ∃ T : Multiset ℕ, IsRep S n T ∧ T.card ≤ q

/-- Low payments on the subsets of size at most q+1 force low payments on the
entire cube generated by distinct denominations. -/
theorem low_cube_of_small_subsets {S : Set ℕ} (hu : UniqueSSR S)
    (hp : ∀ s ∈ S, 0 < s) (q v : ℕ) (E : Finset ℕ) (hE : ∀ s ∈ E, s ∈ S)
    (hsmall : ∀ J ⊆ E, J.card ≤ q + 1 → Low S q (v + ∑ s ∈ J, s)) :
    ∀ J ⊆ E, Low S q (v + ∑ s ∈ J, s) := by
  classical
  suffices h : ∀ m : ℕ, ∀ J : Finset ℕ, J.card = m → J ⊆ E →
      Low S q (v + ∑ s ∈ J, s) by
    intro J hJ
    exact h J.card J rfl hJ
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro J hm hJ
    by_cases hsize : J.card ≤ q + 1
    · exact hsmall J hJ hsize
    · have hpay (s : ℕ) (hs : s ∈ J) :
          ∃ T : Multiset ℕ, IsRep S (v + ∑ a ∈ J, a) T ∧ T.card ≤ q+1 ∧ s ∈ T := by
        have hlt : (J.erase s).card < m := by rw [Finset.card_erase_of_mem hs]; omega
        obtain ⟨T, hT, hc⟩ := ih (J.erase s).card hlt (J.erase s) rfl
          ((Finset.erase_subset _ _).trans hJ)
        have he : (∑ a ∈ J.erase s, a) + s = ∑ a ∈ J, a :=
          Finset.sum_erase_add J (fun a : ℕ => a) hs
        refine ⟨s ::ₘ T, ⟨?_, ?_⟩, ?_, Multiset.mem_cons_self _ _⟩
        · intro x hx
          rcases Multiset.mem_cons.mp hx with rfl | hx
          · exact hE _ (hJ hs)
          · exact hT.1 _ hx
        · rw [Multiset.sum_cons, hT.2]
          omega
        · simp only [Multiset.card_cons]
          omega
      obtain ⟨s, hs⟩ := Finset.card_pos.mp (by omega : 0 < J.card)
      have hcoinpos := hp s (hE s (hJ hs))
      have herase := Finset.sum_erase_add J (fun a : ℕ => a) hs
      have hpos : 1 ≤ v + ∑ a ∈ J, a := by omega
      obtain ⟨M, hM, hmin, huniq⟩ := hu _ hpos
      by_cases hcard : M.card ≤ q
      · exact ⟨M, hM, hcard⟩
      · obtain ⟨T, hT, hc, _⟩ := hpay s hs
        have hupper := (hmin T hT).trans hc
        have hsub : J.val ≤ M := (Multiset.le_iff_subset J.nodup).2 (by
          intro a ha
          obtain ⟨V, hV, hVcard, hmem⟩ := hpay a (by simpa using ha)
          have hle := hmin V hV
          have heq : V = M := huniq V hV (by omega)
          exact heq ▸ hmem)
        have hcount : J.card ≤ M.card := Multiset.card_le_card hsub
        omega

private theorem disjoint_block_of_card {blocks : Finset (Finset ℕ)} {J : Finset ℕ}
    (hsep : ∀ K ∈ blocks, ∀ L ∈ blocks, K ≠ L → Disjoint K L)
    (hcard : J.card < blocks.card) : ∃ K ∈ blocks, Disjoint K J := by
  classical
  by_contra hno
  have hhit (K : ↥blocks) : ∃ x : ↥J, (x : ℕ) ∈ (K : Finset ℕ) := by
    by_contra hmiss
    apply hno
    refine ⟨K, K.property, Finset.disjoint_left.mpr ?_⟩
    intro x hxK hxJ
    exact hmiss ⟨⟨x,hxJ⟩, hxK⟩
  choose pick hpick using hhit
  have hinj : Function.Injective pick := by
    intro K L heq
    by_contra hne
    have hKL : (K : Finset ℕ) ≠ (L : Finset ℕ) := fun h => hne (Subtype.ext h)
    have hd := hsep K K.property L L.property hKL
    have hmem : (pick K : ℕ) ∈ (L : Finset ℕ) := by rw [heq]; exact hpick L
    exact Finset.disjoint_left.mp hd (hpick K) hmem
  have hle : blocks.card ≤ J.card := by simpa using Fintype.card_le_of_injective pick hinj
  omega

/-- At least q+2 disjoint equal-sum blocks allow a shift of the base of the
entire low cube by the common block sum. -/
theorem shift_low_cube_of_disjoint_blocks {S : Set ℕ} (hu : UniqueSSR S)
    (hp : ∀ s ∈ S, 0 < s) (q v d : ℕ) (E : Finset ℕ) (hE : ∀ s ∈ E, s ∈ S)
    (blocks : Finset (Finset ℕ)) (hnum : q+2 ≤ blocks.card)
    (hsub : ∀ K ∈ blocks, K ⊆ E)
    (hsep : ∀ K ∈ blocks, ∀ L ∈ blocks, K ≠ L → Disjoint K L)
    (hsum : ∀ K ∈ blocks, (∑ s ∈ K, s) = d)
    (hcube : ∀ J ⊆ E, Low S q (v + ∑ s ∈ J, s)) :
    ∀ J ⊆ E, Low S q (v+d + ∑ s ∈ J, s) := by
  apply low_cube_of_small_subsets hu hp q (v+d) E hE
  intro J hJ hsize
  obtain ⟨K, hK, hdis⟩ := disjoint_block_of_card hsep (by omega : J.card < blocks.card)
  have hn := hcube (K ∪ J) (Finset.union_subset (hsub K hK) hJ)
  rw [Finset.sum_union hdis, hsum K hK, ← Nat.add_assoc] at hn
  exact hn

end OMA.CoinCube489584


namespace OMA.CoinCube489584

open OMA.S_mo_489584

private theorem multiset_sum_eq_finset (J : Finset ℕ) : J.val.sum = ∑ s ∈ J, s := by
  induction J using Finset.induction_on with
  | empty => simp
  | @insert a J ha ih =>
    rw [Finset.insert_val_of_notMem ha, Multiset.sum_cons, Finset.sum_insert ha, ih]

/-- Subtract a strictly positive common amount `b`. If every one-label deletion
is still nonnegative and has a payment of length at most `q`, so does the face
itself. A first rise would put every distinct label into one shortest payment. -/
theorem low_negative_face_of_deletions {S : Set ℕ} (hu : UniqueSSR S) (b q : ℕ)
    (hb : 0 < b) (J : Finset ℕ) (hn : J.Nonempty)
    (hcoin : ∀ s ∈ J, s ∈ S) (hp : ∀ s ∈ J, 0 < s)
    (hdel : ∀ s ∈ J, b ≤ ∑ a ∈ J.erase s, a ∧
      Low S q ((∑ a ∈ J.erase s, a) - b)) : Low S q ((∑ a ∈ J, a) - b) := by
  classical
  obtain ⟨s, hs⟩ := hn
  have hbound := (hdel s hs).1
  have hspos := hp s hs
  have he := Finset.sum_erase_add J (fun a : ℕ => a) hs
  obtain ⟨M, hM, hmin, huniq⟩ := hu ((∑ a ∈ J, a) - b) (by omega)
  by_contra hno
  have hlarge : q < M.card := Nat.lt_of_not_ge (fun h => hno ⟨M, hM, h⟩)
  have hsub : J.val ≤ M := (Multiset.le_iff_subset J.nodup).2 (by
    intro a ha
    have haJ : a ∈ J := ha
    obtain ⟨hge, T, hT, hc⟩ := hdel a haJ
    have hers := Finset.sum_erase_add J (fun x : ℕ => x) haJ
    have hrep : IsRep S ((∑ x ∈ J, x) - b) (a ::ₘ T) := by
      constructor
      · intro x hx
        rcases Multiset.mem_cons.mp hx with rfl | hxt
        · exact hcoin _ haJ
        · exact hT.1 x hxt
      · rw [Multiset.sum_cons, hT.2]
        omega
    have hle := hmin (a ::ₘ T) hrep
    have hcard : (a ::ₘ T).card = M.card := by
      simp only [Multiset.card_cons] at hle ⊢
      omega
    have heq := huniq (a ::ₘ T) hrep hcard
    exact heq ▸ Multiset.mem_cons_self a T)
  obtain ⟨V, hV⟩ := Multiset.le_iff_exists_add.mp hsub
  have htotal := hM.2
  rw [hV, Multiset.sum_add, multiset_sum_eq_finset] at htotal
  omega

/-- In a cube colored by the actual shortest length, if every deletion has
rank at most `q`, the whole face also has rank at most `q`. This gives the
nonincrease between successive homogeneous nonempty levels. -/
theorem negative_face_rank_le {S : Set ℕ} (hu : UniqueSSR S)
    (R : ℕ → Multiset ℕ) (hR : ∀ n, IsRep S n (R n) ∧
      ∀ T : Multiset ℕ, IsRep S n T → (R n).card ≤ T.card)
    (b q : ℕ) (hb : 0 < b) (J : Finset ℕ) (hn : J.Nonempty)
    (hcoin : ∀ s ∈ J, s ∈ S) (hp : ∀ s ∈ J, 0 < s)
    (hdel : ∀ s ∈ J, b ≤ ∑ a ∈ J.erase s, a ∧
      (R ((∑ a ∈ J.erase s, a) - b)).card ≤ q) :
    (R ((∑ a ∈ J, a) - b)).card ≤ q := by
  obtain ⟨T, hT, hc⟩ := low_negative_face_of_deletions hu b q hb J hn hcoin hp
    (fun s hs => ⟨(hdel s hs).1, R _, (hR _).1, (hdel s hs).2⟩)
  exact ((hR _).2 T hT).trans hc

/-- A common negative offset propagates the singleton rank bound to all
nonempty subsets of distinct denominations. Singleton amount zero is allowed. -/
theorem low_signed_cube_of_low_singletons {S : Set ℕ} (hu : UniqueSSR S)
    (b q : ℕ) (hb : 0 < b) (E : Finset ℕ) (hE : ∀ s ∈ E, s ∈ S)
    (hsingle : ∀ s ∈ E, b ≤ s ∧ Low S q (s - b)) :
    ∀ J ⊆ E, J.Nonempty → Low S q ((∑ s ∈ J, s) - b) := by
  classical
  suffices h : ∀ m : ℕ, ∀ J : Finset ℕ, J.card = m → J ⊆ E → J.Nonempty →
      Low S q ((∑ s ∈ J, s) - b) by
    intro J hJ hn
    exact h J.card J rfl hJ hn
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro J hm hJ hn
    by_cases hone : J.card = 1
    · obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp hone
      have hs : s ∈ E := hJ (by simp)
      simpa using (hsingle s hs).2
    · have hpos := Finset.card_pos.mpr hn
      apply low_negative_face_of_deletions hu b q hb J hn (fun s hs => hE s (hJ hs))
        (fun s hs => hb.trans_le (hsingle s (hJ hs)).1)
      intro s hs
      have hcard := Finset.card_erase_of_mem hs
      have hen : (J.erase s).Nonempty := Finset.card_pos.mp (by omega)
      have hsub : J.erase s ⊆ E := (Finset.erase_subset _ _).trans hJ
      obtain ⟨a, ha⟩ := hen
      have haBound := (hsingle a (hsub ha)).1
      have hsum := Finset.sum_erase_add (J.erase s) (fun x : ℕ => x) ha
      refine ⟨by omega, ?_⟩
      exact ih (J.erase s).card (by omega) (J.erase s) rfl hsub ⟨a, ha⟩

private theorem eq_chosen_of_equal_card {S : Set ℕ} (hu : UniqueSSR S)
    (R : ℕ → Multiset ℕ) (hR : ∀ n, IsRep S n (R n) ∧
      ∀ T : Multiset ℕ, IsRep S n T → (R n).card ≤ T.card)
    {n : ℕ} (hn : 1 ≤ n) {T : Multiset ℕ} (hT : IsRep S n T)
    (hc : T.card = (R n).card) : T = R n := by
  obtain ⟨M, hM, hmin, huniq⟩ := hu n hn
  have heq := Nat.le_antisymm ((hR n).2 M hM) (hmin (R n) (hR n).1)
  exact (huniq T hT (hc.trans heq)).trans (huniq (R n) (hR n).1 heq).symm

/-- A protected singleton already has the full allowed rank. Some other label
can therefore be deleted without lowering the rank of the remaining face. -/
theorem exists_protected_deletion {S : Set ℕ} (hu : UniqueSSR S)
    (R : ℕ → Multiset ℕ) (hR : ∀ n, IsRep S n (R n) ∧
      ∀ T : Multiset ℕ, IsRep S n T → (R n).card ≤ T.card)
    (b q i : ℕ) (hbi : b ≤ i) (J : Finset ℕ) (hi : i ∈ J)
    (hn : (J.erase i).Nonempty) (hcoin : ∀ s ∈ J, s ∈ S)
    (hpos : ∀ s ∈ J, 0 < s) (hanchor : (R (i-b)).card = q)
    (hcap : (R ((∑ a ∈ J, a)-b)).card ≤ q) :
    ∃ s ∈ J.erase i, (R ((∑ a ∈ J, a)-b)).card ≤
      (R ((∑ a ∈ J.erase s, a)-b)).card := by
  classical
  by_contra hno
  have hsub : (J.erase i).val ≤ R ((∑ a ∈ J, a)-b) :=
    (Multiset.le_iff_subset (J.erase i).nodup).2 (by
      intro s hs
      have hsJ : s ∈ J.erase i := hs
      obtain ⟨hne, hsIn⟩ := Finset.mem_erase.mp hsJ
      have hiIn : i ∈ J.erase s := Finset.mem_erase.mpr ⟨Ne.symm hne, hi⟩
      have hlow := Finset.sum_erase_add (J.erase s) (fun a : ℕ => a) hiIn
      have he := Finset.sum_erase_add J (fun a : ℕ => a) hsIn
      have hspos := hpos s hsIn
      let V := R ((∑ a ∈ J.erase s, a)-b)
      have hV := (hR ((∑ a ∈ J.erase s, a)-b)).1
      have hrep : IsRep S ((∑ a ∈ J, a)-b) (s ::ₘ V) := by
        constructor
        · intro x hx
          rcases Multiset.mem_cons.mp hx with rfl | hxV
          · exact hcoin _ hsIn
          · exact hV.1 x hxV
        · rw [Multiset.sum_cons]
          change s + (R _).sum = _
          rw [hV.2]
          omega
      have hshort : V.card < (R ((∑ a ∈ J, a)-b)).card :=
        Nat.lt_of_not_ge (fun h => hno ⟨s, hsJ, h⟩)
      have hmin := (hR _).2 (s ::ₘ V) hrep
      have hcard : (s ::ₘ V).card = (R ((∑ a ∈ J, a)-b)).card := by
        simp only [Multiset.card_cons] at hmin ⊢
        omega
      have heq := eq_chosen_of_equal_card hu R hR (by omega) hrep hcard
      exact heq ▸ Multiset.mem_cons_self s V)
  obtain ⟨V, hV⟩ := Multiset.le_iff_exists_add.mp hsub
  have hsum := (hR ((∑ a ∈ J, a)-b)).1.2
  rw [hV, Multiset.sum_add, multiset_sum_eq_finset] at hsum
  have he := Finset.sum_erase_add J (fun a : ℕ => a) hi
  have hrep : IsRep S (i-b) V := by
    constructor
    · intro a ha
      apply (hR ((∑ x ∈ J, x)-b)).1.1 a
      rw [hV]
      exact Multiset.mem_add.mpr (Or.inr ha)
    · omega
  have hmin := (hR (i-b)).2 V hrep
  rw [hV, Multiset.card_add] at hcap
  have hlen : 0 < (J.erase i).val.card := Finset.card_pos.mpr hn
  omega

end OMA.CoinCube489584


/- Append after the canonical IsRep, UniqueSSR and CoinCube489584.Low. -/
namespace OMA.CoinCube489584

open OMA.S_mo_489584

private theorem positive_val_sum (J : Finset ℕ) : J.val.sum = ∑ a ∈ J, a := by
  induction J using Finset.induction_on with
  | empty => simp
  | @insert a J ha ih =>
    rw [Finset.insert_val_of_notMem ha, Multiset.sum_cons, Finset.sum_insert ha, ih]

/-- At a nonnegative base of rank at least `q`, low singleton shifts generate
low shifts on every nonempty subset. The base need not itself have rank `q`. -/
theorem low_positive_cube_of_low_singletons {S : Set ℕ} (hu : UniqueSSR S)
    (hp : ∀ s ∈ S, 0 < s) (v q : ℕ) (hbase : ∀ T : Multiset ℕ, IsRep S v T → q ≤ T.card)
    (E : Finset ℕ) (hE : ∀ s ∈ E, s ∈ S) (hsingle : ∀ s ∈ E, Low S q (v+s)) :
    ∀ J ⊆ E, J.Nonempty → Low S q (v+(∑ a ∈ J, a)) := by
  classical
  suffices h : ∀ n : ℕ, ∀ J : Finset ℕ, J.card = n → J ⊆ E → J.Nonempty →
      Low S q (v+(∑ a ∈ J, a)) by
    intro J hJ hn
    exact h J.card J rfl hJ hn
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro J hm hJ hn
    by_cases hone : J.card = 1
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hone
      simpa using hsingle a (hJ (by simp))
    · have hJpos := Finset.card_pos.mpr hn
      have hpays (a : ℕ) (ha : a ∈ J) : ∃ T : Multiset ℕ,
          IsRep S (v+(∑ x ∈ J, x)) T ∧ T.card ≤ q+1 ∧ a ∈ T := by
        have hecard := Finset.card_erase_of_mem ha
        obtain ⟨U, hU, hc⟩ := ih (J.erase a).card (by omega) (J.erase a) rfl
          ((Finset.erase_subset _ _).trans hJ) (Finset.card_pos.mp (by omega))
        have he := Finset.sum_erase_add J (fun x : ℕ => x) ha
        refine ⟨a ::ₘ U, ⟨?_, ?_⟩, ?_, Multiset.mem_cons_self _ _⟩
        · intro x hx
          rcases Multiset.mem_cons.mp hx with rfl | hmem
          · exact hE _ (hJ ha)
          · exact hU.1 x hmem
        · rw [Multiset.sum_cons, hU.2]
          omega
        · simp only [Multiset.card_cons]
          omega
      obtain ⟨a, ha⟩ := hn
      have haPos := hp a (hE a (hJ ha))
      have herase := Finset.sum_erase_add J (fun x : ℕ => x) ha
      obtain ⟨M, hM, hmin, huniq⟩ := hu (v+(∑ x ∈ J, x)) (by omega)
      by_cases hmSmall : M.card ≤ q
      · exact ⟨M,hM,hmSmall⟩
      · obtain ⟨T, hT, hc, _⟩ := hpays a ha
        have hupper := (hmin T hT).trans hc
        have hsub : J.val ≤ M := (Multiset.le_iff_subset J.nodup).2 (by
          intro s hs
          obtain ⟨V,hV,hcard,hmem⟩ := hpays s hs
          have hle := hmin V hV
          have heq := huniq V hV (by omega)
          exact heq ▸ hmem)
        obtain ⟨V,hV⟩ := Multiset.le_iff_exists_add.mp hsub
        have htotal := hM.2
        rw [hV, Multiset.sum_add, positive_val_sum] at htotal
        have hrep : IsRep S v V := by
          constructor
          · intro x hx
            apply hM.1 x
            rw [hV]
            exact Multiset.mem_add.mpr (Or.inr hx)
          · omega
        have hlow := hbase V hrep
        rw [hV, Multiset.card_add] at hupper
        change J.card + V.card ≤ q+1 at hupper
        omega

end OMA.CoinCube489584


namespace OMA.CoinCube489584

/-- The obstruction supplied by finite-cube propagation and exclusion of low
arithmetic progressions. Every chosen block is nonempty. -/
def AvoidsEqualBlocks (E : Finset ℕ) (k : ℕ) : Prop :=
  ∀ (d : ℕ) (G : Finset (Finset ℕ)),
    (∀ J ∈ G, J ⊆ E ∧ J.Nonempty ∧ (∑ a ∈ J, a) = d) →
    (∀ A ∈ G, ∀ B ∈ G, A ≠ B → Disjoint A B) → G.card < k

/-- The `l`-element subsets of `E` with the indicated exact sum. -/
def sumFiber (E : Finset ℕ) (l d : ℕ) : Finset (Finset ℕ) :=
  (E.powersetCard l).filter fun J => (∑ a ∈ J, a) = d

private theorem mem_sumFiber {E J : Finset ℕ} {l d : ℕ} :
    J ∈ sumFiber E l d ↔ (J ⊆ E ∧ J.card = l) ∧ (∑ a ∈ J, a) = d := by
  simp only [sumFiber, Finset.mem_filter, Finset.mem_powersetCard]

private theorem card_union_local {α β : Type*} [DecidableEq β] (A : Finset α)
    (f : α → Finset β) (C : ℕ) (h : ∀ x ∈ A, (f x).card ≤ C) :
    (A.biUnion f).card ≤ A.card * C := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A ha ih =>
    have hmain := ih (fun x hx => h x (Finset.mem_insert_of_mem hx))
    have hnew := h a (Finset.mem_insert_self _ _)
    calc
      ((insert a A).biUnion f).card = (f a ∪ A.biUnion f).card := by rw [Finset.biUnion_insert]
      _ ≤ (f a).card + (A.biUnion f).card := Finset.card_union_le _ _
      _ ≤ (insert a A).card * C := by rw [Finset.card_insert_of_notMem ha, Nat.succ_mul]; omega

/-- Choose a maximal disjoint collection. Its union meets every member of the
original family. The result is also valid for an empty family. -/
private theorem exists_covering_blocks (F : Finset (Finset ℕ))
    (hn : ∀ J ∈ F, J.Nonempty) :
    ∃ G ⊆ F, (∀ A ∈ G, ∀ B ∈ G, A ≠ B → Disjoint A B) ∧
      ∀ J ∈ F, ∃ x ∈ G.biUnion id, x ∈ J := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨∅, fun _ h => h, by simp, by simp⟩
  | @insert J F hJ ih =>
    obtain ⟨G, hG, hsep, hcover⟩ := ih (fun A hA => hn A (Finset.mem_insert_of_mem hA))
    by_cases hit : ∃ x ∈ G.biUnion id, x ∈ J
    · refine ⟨G, (fun A hA => Finset.mem_insert_of_mem (hG hA)), hsep, ?_⟩
      intro A hA
      rcases Finset.mem_insert.mp hA with rfl | hA
      · exact hit
      · exact hcover A hA
    · have hdis (A : Finset ℕ) (hA : A ∈ G) : Disjoint J A := by
        apply Finset.disjoint_left.mpr
        intro x hxJ hxA
        exact hit ⟨x, Finset.mem_biUnion.mpr ⟨A, hA, hxA⟩, hxJ⟩
      refine ⟨insert J G, Finset.insert_subset_insert J hG, ?_, ?_⟩
      · intro A hA B hB hne
        rcases Finset.mem_insert.mp hA with hAJ | hAG
        · subst A
          rcases Finset.mem_insert.mp hB with hBJ | hBG
          · exact False.elim (hne hBJ.symm)
          · exact hdis B hBG
        · rcases Finset.mem_insert.mp hB with hBJ | hBG
          · subst B
            exact (hdis A hAG).symm
          · exact hsep A hAG B hBG hne
      · intro A hA
        rcases Finset.mem_insert.mp hA with hAJ | hAF
        · subst A
          obtain ⟨x, hx⟩ := hn J (Finset.mem_insert_self _ _)
          exact ⟨x, Finset.mem_biUnion.mpr ⟨J, Finset.mem_insert_self _ _, hx⟩, hx⟩
        · obtain ⟨x, hx, hxA⟩ := hcover A hAF
          obtain ⟨B, hB, hxB⟩ := Finset.mem_biUnion.mp hx
          exact ⟨x, Finset.mem_biUnion.mpr ⟨B, Finset.mem_insert_of_mem hB, hxB⟩, hxA⟩

/-- No `k` disjoint nonempty equal-sum blocks gives a uniform bound for the
multiplicity of any fixed `l`-subset sum. -/
theorem sumFiber_card_le (E : Finset ℕ) (k : ℕ) (havoid : AvoidsEqualBlocks E k) :
    ∀ l d, (sumFiber E l d).card ≤ l.factorial * (k-1)^l := by
  classical
  intro l
  induction l with
  | zero =>
    intro d
    have hsub : sumFiber E 0 d ⊆ {∅} := by
      intro J hJ
      have hempty := Finset.card_eq_zero.mp (mem_sumFiber.mp hJ).1.2
      simp [hempty]
    simpa using Finset.card_le_card hsub
  | succ l ih =>
    intro d
    let F := sumFiber E (l+1) d
    have hdata (J : Finset ℕ) (hJ : J ∈ F) := mem_sumFiber.mp hJ
    have hn (J : Finset ℕ) (hJ : J ∈ F) : J.Nonempty := Finset.card_pos.mp (by
      rw [(hdata J hJ).1.2]; omega)
    obtain ⟨G, hG, hsep, hcover⟩ := exists_covering_blocks F hn
    have hGcard := havoid d G (fun J hJ =>
      ⟨(hdata J (hG hJ)).1.1, hn J (hG hJ), (hdata J (hG hJ)).2⟩) hsep
    have hGle : G.card ≤ k-1 := by omega
    let U := G.biUnion id
    have hUcard : U.card ≤ (k-1)*(l+1) := (card_union_local G id (l+1)
      (fun J hJ => (hdata J (hG hJ)).1.2.le)).trans (Nat.mul_le_mul_right _ hGle)
    let lifted := fun a : ℕ => (sumFiber E l (d-a)).image (fun T => insert a T)
    have hsub : F ⊆ U.biUnion lifted := by
      intro J hJ
      obtain ⟨a, haU, ha⟩ := hcover J hJ
      apply Finset.mem_biUnion.mpr
      refine ⟨a, haU, Finset.mem_image.mpr ⟨J.erase a, ?_, Finset.insert_erase ha⟩⟩
      have hcard := Finset.card_erase_of_mem ha
      obtain ⟨⟨hJE, hJcard⟩, hsum⟩ := hdata J hJ
      have he := Finset.sum_erase_add J (fun x : ℕ => x) ha
      exact mem_sumFiber.mpr ⟨⟨(Finset.erase_subset _ _).trans hJE, by omega⟩, by omega⟩
    have hlift (a : ℕ) : (lifted a).card ≤ l.factorial * (k-1)^l :=
      Finset.card_image_le.trans (ih (d-a))
    calc
      (sumFiber E (l+1) d).card ≤ (U.biUnion lifted).card := Finset.card_le_card hsub
      _ ≤ U.card * (l.factorial * (k-1)^l) := card_union_local U lifted _ (fun a _ => hlift a)
      _ ≤ ((k-1)*(l+1)) * (l.factorial * (k-1)^l) := Nat.mul_le_mul_right _ hUcard
      _ = (l+1).factorial * (k-1)^(l+1) := by rw [Nat.factorial_succ, pow_succ]; ring

/-- Integer-power form of the uniform bad-partner bound. The exponent `l` is
arbitrary; the constant depends only on `l` and the forbidden multiplicity. -/
theorem pow_card_sub_le_of_avoids_eq_blocks (E : Finset ℕ) (k l X : ℕ)
    (havoid : AvoidsEqualBlocks E k) (hX : ∀ a ∈ E, a ≤ X) :
    (E.card+1-l)^l ≤ l.factorial * ((l*X+1) * (l.factorial * (k-1)^l)) := by
  classical
  have hsub : E.powersetCard l ⊆ (Finset.range (l*X+1)).biUnion (sumFiber E l) := by
    intro J hJ
    obtain ⟨hJE, hc⟩ := Finset.mem_powersetCard.mp hJ
    have hsum : (∑ a ∈ J, a) ≤ l*X := by
      calc
        (∑ a ∈ J, a) ≤ ∑ _a ∈ J, X := Finset.sum_le_sum (fun a ha => hX a (hJE ha))
        _ = l*X := by simp [hc]
    exact Finset.mem_biUnion.mpr ⟨∑ a ∈ J, a, Finset.mem_range.mpr (by omega),
      mem_sumFiber.mpr ⟨⟨hJE, hc⟩, rfl⟩⟩
  have hcard := (Finset.card_le_card hsub).trans (card_union_local _ _ _
    (fun d _ => sumFiber_card_le E k havoid l d))
  rw [Finset.card_powersetCard, Finset.card_range] at hcard
  calc
    (E.card+1-l)^l ≤ E.card.descFactorial l := Nat.pow_sub_le_descFactorial E.card l
    _ = l.factorial * E.card.choose l := Nat.descFactorial_eq_factorial_mul_choose E.card l
    _ ≤ _ := Nat.mul_le_mul_left _ hcard

end OMA.CoinCube489584


/- Append after the audited FiniteCube and the definition AvoidsEqualBlocks. -/
namespace OMA.CoinCube489584

open OMA.S_mo_489584

private theorem block_avoiding_small_face {G : Finset (Finset ℕ)} {J : Finset ℕ}
    (hsep : ∀ A ∈ G, ∀ B ∈ G, A ≠ B → Disjoint A B) (hcard : J.card < G.card) :
    ∃ K ∈ G, Disjoint K J := by
  classical
  by_contra hno
  have hhit (K : ↥G) : ∃ x : ↥J, (x : ℕ) ∈ (K : Finset ℕ) := by
    by_contra hmiss
    apply hno
    refine ⟨K, K.property, Finset.disjoint_left.mpr ?_⟩
    intro x hxK hxJ
    exact hmiss ⟨⟨x,hxJ⟩, hxK⟩
  choose pick hpick using hhit
  have hinj : Function.Injective pick := by
    intro K L heq
    by_contra hne
    have hKL : (K : Finset ℕ) ≠ (L : Finset ℕ) := fun h => hne (Subtype.ext h)
    have hd := hsep K K.property L L.property hKL
    have hm : (pick K : ℕ) ∈ (L : Finset ℕ) := by rw [heq]; exact hpick L
    exact Finset.disjoint_left.mp hd (hpick K) hm
  have hh : G.card ≤ J.card := by simpa using Fintype.card_le_of_injective pick hinj
  omega

/-- If every nonempty subset is low at the signed offset `v-b`, equal blocks
would give a low arithmetic progression. The exclusion may be restricted to
progressions whose step is an actual nonempty subset total of this cube. -/
theorem avoids_equal_blocks_of_no_low_progression {S : Set ℕ} (hu : UniqueSSR S)
    (hp : ∀ s ∈ S, 0 < s) (q v b : ℕ) (E : Finset ℕ) (hE : ∀ s ∈ E, s ∈ S)
    (hbound : ∀ s ∈ E, b ≤ v+s)
    (hlow : ∀ J ⊆ E, J.Nonempty → Low S q ((v+(∑ a ∈ J, a))-b))
    (hno : ∀ J ⊆ E, J.Nonempty →
      ¬ ∀ t : ℕ, Low S q (((v+(∑ a ∈ J, a))-b)+t*(∑ a ∈ J, a))) :
    AvoidsEqualBlocks E (q+2) := by
  classical
  intro d G hG hsep
  by_contra hsmall
  have hnum : q+2 ≤ G.card := by omega
  obtain ⟨K₀, hK₀⟩ := Finset.card_pos.mp (by omega : 0 < G.card)
  obtain ⟨hKsub, hKne, hKsum⟩ := hG K₀ hK₀
  obtain ⟨s, hs⟩ := hKne
  have hb := hbound s (hKsub hs)
  have he := Finset.sum_erase_add K₀ (fun a : ℕ => a) hs
  have hbase : b ≤ v+d := by omega
  have hfirst : ∀ J ⊆ E, Low S q ((v+d-b)+(∑ a ∈ J, a)) := by
    apply low_cube_of_small_subsets hu hp q (v+d-b) E hE
    intro J hJ hcard
    obtain ⟨K, hKG, hdis⟩ := block_avoiding_small_face hsep (by omega : J.card < G.card)
    obtain ⟨hsub, hne, hsum⟩ := hG K hKG
    obtain ⟨a, ha⟩ := hne
    have hpos : (K ∪ J).Nonempty := ⟨a, Finset.mem_union.mpr (Or.inl ha)⟩
    have h := hlow (K ∪ J) (Finset.union_subset hsub hJ) hpos
    rw [Finset.sum_union hdis, hsum] at h
    convert h using 1
    omega
  have hall (t : ℕ) : ∀ J ⊆ E, Low S q ((v+d-b+t*d)+(∑ a ∈ J, a)) := by
    induction t with
    | zero => simpa using hfirst
    | succ t ih =>
      have h := shift_low_cube_of_disjoint_blocks hu hp q (v+d-b+t*d) d E hE G hnum
        (fun K hK => (hG K hK).1) hsep (fun K hK => (hG K hK).2.2) ih
      simpa only [Nat.succ_mul, Nat.add_assoc] using h
  apply hno K₀ hKsub ⟨s,hs⟩
  intro t
  simpa [hKsum] using hall t ∅ (Finset.empty_subset E)

end OMA.CoinCube489584


namespace OMA.CoinCube489584

/-- Each state records the current amount and the set of labels adjoined since
its initial amount. Counting distinct states can only reduce the path count. -/
def pathLayer (initial : Finset ℕ) (next : ℕ → Finset ℕ) : ℕ → Finset (ℕ × Finset ℕ)
  | 0 => initial.image (fun x => (x, ∅))
  | m+1 => (pathLayer initial next m).biUnion fun v =>
      (next v.1).image fun s => (v.1+s, insert s v.2)

private theorem card_union_step_le {α β : Type*} [DecidableEq β] (A : Finset α)
    (f : α → Finset β) (L : ℕ) (h : ∀ a, (f a).card ≤ L) :
    (A.biUnion f).card ≤ A.card * L := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A ha ih =>
    calc
      ((insert a A).biUnion f).card = (f a ∪ A.biUnion f).card := by rw [Finset.biUnion_insert]
      _ ≤ (f a).card + (A.biUnion f).card := Finset.card_union_le _ _
      _ ≤ (insert a A).card * L := by
        rw [Finset.card_insert_of_notMem ha, Nat.succ_mul]
        have := h a
        omega

/-- An upper bound for the number of allowed labels at every reached amount
bounds the number of states of each length. -/
theorem card_pathLayer_le (initial : Finset ℕ) (next : ℕ → Finset ℕ)
    (L : ℕ) (h : ∀ n, (next n).card ≤ L) (m : ℕ) :
    (pathLayer initial next m).card ≤ initial.card * L^m := by
  induction m with
  | zero => simpa [pathLayer] using
      (Finset.card_image_le (s := initial) (f := fun n => (n, (∅ : Finset ℕ))))
  | succ m ih =>
    have hstep (v : ℕ × Finset ℕ) :
        ((next v.1).image (fun s => (v.1+s, insert s v.2))).card ≤ L :=
      Finset.card_image_le.trans (h v.1)
    calc
      (pathLayer initial next (m+1)).card ≤ (pathLayer initial next m).card * L :=
        card_union_step_le _ _ _ hstep
      _ ≤ (initial.card * L^m) * L := Nat.mul_le_mul_right L ih
      _ = initial.card * L^(m+1) := by rw [pow_succ, Nat.mul_assoc]

/-- A removable other label at every proper protected subface puts the full
coordinate deletion into the counted layer at the cube's exact top. -/
theorem protected_shadow_mem_pathLayer (initial : Finset ℕ) (next : ℕ → Finset ℕ)
    (value : Finset ℕ → ℕ) (E : Finset ℕ) (i : ℕ) (hi : i ∈ E)
    (hroot : value {i} ∈ initial)
    (hstep : ∀ J ⊆ E, i ∈ J → (J.erase i).Nonempty →
      ∃ s ∈ J.erase i, s ∈ next (value (J.erase s)) ∧ value J = value (J.erase s)+s) :
    (value E, E.erase i) ∈ pathLayer initial next (E.card-1) := by
  classical
  suffices h : ∀ m : ℕ, ∀ J : Finset ℕ, J.card = m → J ⊆ E → i ∈ J →
      (value J, J.erase i) ∈ pathLayer initial next (J.card-1) by
    exact h E.card E rfl (fun _ hs => hs) hi
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro J hm hJ hj
    by_cases hn : (J.erase i).Nonempty
    · obtain ⟨s, hs, hnext, hvalue⟩ := hstep J hJ hj hn
      obtain ⟨hsi, hsJ⟩ := Finset.mem_erase.mp hs
      have hi' : i ∈ J.erase s := Finset.mem_erase.mpr ⟨Ne.symm hsi, hj⟩
      have hc := Finset.card_erase_of_mem hsJ
      have hpos := Finset.card_pos.mpr (show (J.erase s).Nonempty from ⟨i,hi'⟩)
      have hrec := ih (J.erase s).card (by omega) (J.erase s) rfl
        ((Finset.erase_subset _ _).trans hJ) hi'
      have hindex : J.card-1 = ((J.erase s).card-1)+1 := by omega
      rw [hindex, pathLayer]
      apply Finset.mem_biUnion.mpr
      refine ⟨(value (J.erase s), (J.erase s).erase i), hrec, Finset.mem_image.mpr ?_⟩
      refine ⟨s, hnext, ?_⟩
      change (value (J.erase s)+s, insert s ((J.erase s).erase i)) = (value J, J.erase i)
      have heq : (J.erase s).erase i = (J.erase i).erase s := Finset.erase_right_comm
      rw [← hvalue, heq, Finset.insert_erase hs]
    · have heq : J = {i} := by
        apply Finset.ext
        intro s
        constructor
        · intro hs
          by_contra hsi
          have hneq : s ≠ i := fun he => hsi (by simp [he])
          exact hn ⟨s, Finset.mem_erase.mpr ⟨hneq, hs⟩⟩
        · intro hs
          have he : s = i := Finset.mem_singleton.mp hs
          simpa only [he] using hj
      rw [heq]
      simpa [pathLayer, Finset.mem_image] using hroot

end OMA.CoinCube489584


namespace OMA.CoinCube489584

/-- Encode a label together with one particular top into a common finite
alphabet. Tags prevent deletions of cubes at different tops from colliding. -/
def tagAt {τ α : Type*} {n : ℕ} (tag : τ × α ↪ Fin n) (t : τ) : α ↪ Fin n where
  toFun a := tag (t,a)
  inj' _ _ h := congrArg Prod.snd (tag.injective h)

/-- For nonempty faces, the tagged set uniquely determines both its top and
its constituent labels. -/
private theorem tagged_set_injective {τ α : Type*} {n : ℕ} (tag : τ × α ↪ Fin n)
    {u v : τ} {A B : Finset α} (hne : A.Nonempty)
    (he : A.map (tagAt tag u) = B.map (tagAt tag v)) : u = v ∧ A = B := by
  obtain ⟨a, ha⟩ := hne
  have hm := Finset.mem_map_of_mem (tagAt tag u) ha
  rw [he] at hm
  obtain ⟨b, _, hb⟩ := Finset.mem_map.mp hm
  have hpair : (v,b) = (u,a) := tag.injective hb
  have htop : u = v := (congrArg Prod.fst hpair).symm
  subst v
  exact ⟨rfl, (Finset.map_injective (tagAt tag u)) he⟩

/-- If each one-label deletion from each nonempty uniform cube is recorded by
a path at the same top, the path count bounds the lower shadow. The conclusion
uses only integer binomial coefficients. -/
theorem choose_le_paths_of_tagged_cubes {τ α W : Type*} [DecidableEq α]
    {n k B : ℕ} (tag : τ × α ↪ Fin n) (C : Finset (τ × Finset α)) (P : Finset W)
    (top : W → τ) (labels : W → Finset α) (hk : 1 ≤ k) (hkB : k ≤ B) (hBn : B ≤ n)
    (hsize : ∀ c ∈ C, c.2.card = k) (hrich : B.choose k ≤ C.card)
    (hpath : ∀ c ∈ C, ∀ s ∈ c.2, ∃ w ∈ P, top w = c.1 ∧ labels w = c.2.erase s) :
    B.choose (k-1) ≤ P.card := by
  classical
  let encode : τ × Finset α → Finset (Fin n) := fun c => c.2.map (tagAt tag c.1)
  let F := C.image encode
  have hi : Set.InjOn encode ↑C := by
    intro c hc e _ h
    have hpos : 0 < c.2.card := by rw [hsize c hc]; omega
    obtain ⟨h1, h2⟩ := tagged_set_injective tag (Finset.card_pos.mp hpos) h
    exact Prod.ext h1 h2
  have hcard : F.card = C.card := Finset.card_image_of_injOn hi
  have hF : (F : Set (Finset (Fin n))).Sized k := by
    intro J hJ
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hJ
    simpa [encode] using hsize c hc
  have hkk := Finset.kruskal_katona_lovasz_form (i := 1) (𝒜 := F) hk hkB hBn hF
    (hrich.trans_eq hcard.symm)
  have hbound : B.choose (k-1) ≤ F.shadow.card := by simpa using hkk
  let decode : W → Finset (Fin n) := fun w => (labels w).map (tagAt tag (top w))
  have hsub : F.shadow ⊆ P.image decode := by
    intro J hJ
    obtain ⟨G, hG, a, ha, rfl⟩ := Finset.mem_shadow_iff.mp hJ
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hG
    obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨w, hw, ht, hl⟩ := hpath c hc s hs
    apply Finset.mem_image.mpr
    refine ⟨w, hw, ?_⟩
    change (labels w).map (tagAt tag (top w)) = (c.2.map (tagAt tag c.1)).erase _
    rw [ht, hl, Finset.map_erase]
  exact (hbound.trans (Finset.card_le_card hsub)).trans Finset.card_image_le

/-- A purely natural-power form of the shadow estimate at a given scale. -/
theorem pow_le_factorial_mul_paths {τ α W : Type*} [DecidableEq α]
    {n k B : ℕ} (tag : τ × α ↪ Fin n) (C : Finset (τ × Finset α)) (P : Finset W)
    (top : W → τ) (labels : W → Finset α) (hk : 1 ≤ k) (hkB : k ≤ B) (hBn : B ≤ n)
    (hsize : ∀ c ∈ C, c.2.card = k) (hrich : B^k ≤ C.card)
    (hpath : ∀ c ∈ C, ∀ s ∈ c.2, ∃ w ∈ P, top w = c.1 ∧ labels w = c.2.erase s) :
    (B+1-(k-1))^(k-1) ≤ (k-1).factorial * P.card := by
  have h := choose_le_paths_of_tagged_cubes tag C P top labels hk hkB hBn hsize
    ((Nat.choose_le_pow B k).trans hrich) hpath
  calc
    (B+1-(k-1))^(k-1) ≤ B.descFactorial (k-1) := Nat.pow_sub_le_descFactorial B (k-1)
    _ = (k-1).factorial * B.choose (k-1) := Nat.descFactorial_eq_factorial_mul_choose B (k-1)
    _ ≤ (k-1).factorial * P.card := Nat.mul_le_mul_left _ h

end OMA.CoinCube489584



/- Append after TaggedShadow.lean. -/
namespace OMA.CoinCube489584

private def clip (X a : ℕ) : Fin (X+1) := ⟨min a X, by omega⟩

private def originalNat (X : ℕ) : Fin (X+1) ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩

private theorem original_clip (X a : ℕ) (h : a ≤ X) : originalNat X (clip X a) = a := by
  change min a X = a
  exact min_eq_left h

private theorem original_image_clip (X : ℕ) (A : Finset ℕ) (hA : ∀ a ∈ A, a ≤ X) :
    (A.image (clip X)).map (originalNat X) = A := by
  apply Finset.ext
  intro y
  constructor
  · intro hy
    obtain ⟨v, hv, hval⟩ := Finset.mem_map.mp hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
    rw [original_clip X a (hA a ha)] at hval
    exact hval ▸ ha
  · intro hy
    exact Finset.mem_map.mpr ⟨clip X y, Finset.mem_image.mpr ⟨y,hy,rfl⟩, original_clip X y (hA y hy)⟩

private theorem image_clip_erase (X : ℕ) (A : Finset ℕ) (hA : ∀ a ∈ A, a ≤ X)
    (s : ℕ) (hs : s ∈ A) :
    (A.erase s).image (clip X) = (A.image (clip X)).erase (clip X s) := by
  apply Finset.map_injective (originalNat X)
  rw [original_image_clip X (A.erase s) (fun a ha => hA a (Finset.mem_of_mem_erase ha)),
    Finset.map_erase, original_image_clip X A hA, original_clip X s (hA s hs)]

/-- Bounded natural tops and labels can use the finite-alphabet shadow theorem
directly. Path records and their decoded label sets may use unrestricted naturals. -/
theorem nat_pow_le_factorial_mul_paths {W : Type*} {T X k B : ℕ}
    (C : Finset (ℕ × Finset ℕ)) (P : Finset W) (top : W → ℕ) (labels : W → Finset ℕ)
    (hk : 1 ≤ k) (hkB : k ≤ B) (hBn : B ≤ (T+1)*(X+1))
    (hT : ∀ c ∈ C, c.1 ≤ T) (hX : ∀ c ∈ C, ∀ a ∈ c.2, a ≤ X)
    (hsize : ∀ c ∈ C, c.2.card = k) (hrich : B^k ≤ C.card)
    (hpath : ∀ c ∈ C, ∀ s ∈ c.2, ∃ w ∈ P, top w = c.1 ∧ labels w = c.2.erase s) :
    (B+1-(k-1))^(k-1) ≤ (k-1).factorial * P.card := by
  classical
  let pack (c : ℕ × Finset ℕ) : Fin (T+1) × Finset (Fin (X+1)) :=
    (clip T c.1, c.2.image (clip X))
  have hinj : Set.InjOn pack ↑C := by
    intro c hc e he h
    have htop := congrArg (fun w : Fin (T+1) × Finset (Fin (X+1)) => originalNat T w.1) h
    have hlab := congrArg (fun w : Fin (T+1) × Finset (Fin (X+1)) => w.2.map (originalNat X)) h
    change originalNat T (clip T c.1) = originalNat T (clip T e.1) at htop
    change (c.2.image (clip X)).map (originalNat X) = (e.2.image (clip X)).map (originalNat X) at hlab
    rw [original_clip _ _ (hT c hc), original_clip _ _ (hT e he)] at htop
    rw [original_image_clip _ _ (hX c hc), original_image_clip _ _ (hX e he)] at hlab
    exact Prod.ext htop hlab
  let tag := (Fintype.equivFin (Fin (T+1) × Fin (X+1))).toEmbedding
  apply pow_le_factorial_mul_paths tag (C.image pack) P (fun w => clip T (top w))
    (fun w => (labels w).image (clip X)) hk hkB (by simpa using hBn)
  · intro v hv
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hv
    have h := congrArg Finset.card (original_image_clip X c.2 (hX c hc))
    change (c.2.image (clip X)).card = k
    simpa only [Finset.card_map, hsize c hc] using h
  · rwa [Finset.card_image_of_injOn hinj]
  · intro v hv s hs
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨w, hw, ht, hl⟩ := hpath c hc a ha
    refine ⟨w, hw, ?_, ?_⟩
    · change clip T (top w) = clip T c.1
      rw [ht]
    · change (labels w).image (clip X) = (c.2.image (clip X)).erase (clip X a)
      rw [hl, image_clip_erase X c.2 (hX c hc) a ha]

end OMA.CoinCube489584


/- Append after FiniteCountCore.lean. All amounts below use original units. -/
namespace OMA.CoinCube489584

open OMA.S_mo_489584

/-- An all-pure cube of low nonempty shifts cannot contain the forbidden
number of equal blocks, using just the zero-residue no-progression profile. -/
theorem avoids_of_pure_shifted_cube {S : Set ℕ} (hu : UniqueSSR S)
    (hp : ∀ s ∈ S, 0 < s) (R : ℕ → Multiset ℕ)
    (hmin : ∀ n T, IsRep S n T → (R n).card ≤ T.card)
    (p H q v b : ℕ) (hq : q < H) (hv : p ∣ v) (hb : p ∣ b)
    (hprof : ∀ u t : ℕ, 0 < t → ¬∀ j : ℕ, (R (p*(u+j*t))).card < H)
    (E : Finset ℕ) (hE : ∀ s ∈ E, s ∈ S) (hpure : ∀ s ∈ E, p ∣ s)
    (hbound : ∀ s ∈ E, b ≤ v+s)
    (hlow : ∀ J ⊆ E, J.Nonempty → Low S q ((v+(∑ a ∈ J, a))-b)) :
    AvoidsEqualBlocks E (q+2) := by
  apply avoids_equal_blocks_of_no_low_progression hu hp q v b E hE hbound hlow
  intro J hJ hn hall
  obtain ⟨s, hs⟩ := hn
  have hspos := hp s (hE s (hJ hs))
  have he := Finset.sum_erase_add J (fun a : ℕ => a) hs
  have hsumdiv : p ∣ ∑ a ∈ J, a := Finset.dvd_sum (fun a ha => hpure a (hJ ha))
  obtain ⟨t, ht⟩ := hsumdiv
  obtain ⟨u, hu'⟩ := hv
  obtain ⟨w, hw⟩ := hb
  have hstep : 0 < t := by
    by_contra hnot
    have hz : t = 0 := by omega
    rw [hz, Nat.mul_zero] at ht
    omega
  apply hprof (u+t-w) t hstep
  intro j
  obtain ⟨M,hM,hc⟩ := hall j
  have hr := (hmin _ M hM).trans hc
  have heq : (v+(∑ a ∈ J, a))-b+j*(∑ a ∈ J, a) = p*((u+t-w)+j*t) := by
    rw [hu', hw, ht, Nat.mul_add, Nat.mul_sub, Nat.mul_add]
    ring
  rw [heq] at hr
  exact hr.trans_lt hq

/-- Integer bound for original pure coins whose positive shift remains at or
below a prescribed submaximal rank. -/
theorem pure_positive_bad_link_power {S : Set ℕ} (hu : UniqueSSR S)
    (hp : ∀ s ∈ S, 0 < s) (R : ℕ → Multiset ℕ)
    (hR : ∀ n, IsRep S n (R n) ∧ ∀ T, IsRep S n T → (R n).card ≤ T.card)
    (p H q v l X : ℕ) (hq : q < H) (hv : p ∣ v) (hrank : q ≤ (R v).card)
    (hprof : ∀ u t : ℕ, 0 < t → ¬∀ j : ℕ, (R (p*(u+j*t))).card < H)
    (E : Finset ℕ) (hE : ∀ s ∈ E, s ∈ S) (hpure : ∀ s ∈ E, p ∣ s)
    (hX : ∀ s ∈ E, s ≤ X) (hlow : ∀ s ∈ E, (R (v+s)).card ≤ q) :
    (E.card+1-l)^l ≤ l.factorial * ((l*X+1) * (l.factorial * (q+2-1)^l)) := by
  apply pow_card_sub_le_of_avoids_eq_blocks E (q+2) l X _ hX
  apply avoids_of_pure_shifted_cube hu hp R (fun n => (hR n).2) p H q v 0 hq hv (dvd_zero _)
    hprof E hE hpure (fun _ _ => Nat.zero_le _)
  have h := low_positive_cube_of_low_singletons hu hp v q (fun T hT => hrank.trans ((hR v).2 T hT))
    E hE (fun s hs => ⟨R _, (hR _).1, hlow s hs⟩)
  simpa only [Nat.sub_zero] using h

/-- The same integer bound at a genuinely negative offset. The singleton
amount may equal zero, exactly as in signed subset closure. -/
theorem pure_negative_bad_link_power {S : Set ℕ} (hu : UniqueSSR S)
    (hp : ∀ s ∈ S, 0 < s) (R : ℕ → Multiset ℕ)
    (hR : ∀ n, IsRep S n (R n) ∧ ∀ T, IsRep S n T → (R n).card ≤ T.card)
    (p H q b l X : ℕ) (hq : q < H) (hb : 0 < b) (hbdiv : p ∣ b)
    (hprof : ∀ u t : ℕ, 0 < t → ¬∀ j : ℕ, (R (p*(u+j*t))).card < H)
    (E : Finset ℕ) (hE : ∀ s ∈ E, s ∈ S) (hpure : ∀ s ∈ E, p ∣ s)
    (hX : ∀ s ∈ E, s ≤ X) (hlow : ∀ s ∈ E, b ≤ s ∧ (R (s-b)).card ≤ q) :
    (E.card+1-l)^l ≤ l.factorial * ((l*X+1) * (l.factorial * (q+2-1)^l)) := by
  apply pow_card_sub_le_of_avoids_eq_blocks E (q+2) l X _ hX
  apply avoids_of_pure_shifted_cube hu hp R (fun n => (hR n).2) p H q 0 b hq (dvd_zero _) hbdiv
    hprof E hE hpure (fun s hs => by simpa using (hlow s hs).1)
  have h := low_signed_cube_of_low_singletons hu b q hb E hE
    (fun s hs => ⟨(hlow s hs).1, R _, (hR _).1, (hlow s hs).2⟩)
  simpa only [Nat.zero_add] using h

end OMA.CoinCube489584


namespace OMA.CoinCube489584

/-- Choose one uniform cube for each rich negative offset. Its top and its
labels recover the magnitude of the offset as `sum(labels) - top`. -/
theorem exists_uniform_cubes_of_rich_offsets (offsets : Finset ℕ) (partners : ℕ → Finset ℕ)
    (k : ℕ) (hk : 1 ≤ k) (hrich : ∀ b ∈ offsets, k ≤ (partners b).card)
    (hpositive : ∀ b ∈ offsets, ∀ s ∈ partners b, b < s) :
    ∃ C : Finset (ℕ × Finset ℕ), C.card = offsets.card ∧
      ∀ c ∈ C, let b := (∑ a ∈ c.2, a)-c.1
        b ∈ offsets ∧ c.2 ⊆ partners b ∧ c.2.card = k ∧ c.1 = (∑ a ∈ c.2, a)-b := by
  classical
  have hchoose (b : ↥offsets) : ∃ A ⊆ partners b, A.card = k :=
    Finset.exists_subset_card_eq (hrich b b.property)
  choose chosen hsub hcard using hchoose
  let encode (b : ↥offsets) : ℕ × Finset ℕ := ((∑ a ∈ chosen b, a)-(b : ℕ), chosen b)
  let debit (c : ℕ × Finset ℕ) : ℕ := (∑ a ∈ c.2, a)-c.1
  have hdecode (b : ↥offsets) : debit (encode b) = (b : ℕ) := by
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < (chosen b).card by rw [hcard b]; omega)
    have hlt := hpositive b b.property a (hsub b ha)
    have he := Finset.sum_erase_add (chosen b) (fun x : ℕ => x) ha
    change (∑ a ∈ chosen b, a) - ((∑ a ∈ chosen b, a)-(b : ℕ)) = (b : ℕ)
    omega
  have hinj : Set.InjOn encode ↑offsets.attach := by
    intro b _ b' _ h
    apply Subtype.ext
    exact (hdecode b).symm.trans ((congrArg debit h).trans (hdecode b'))
  refine ⟨offsets.attach.image encode, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hinj, Finset.card_attach]
  · intro c hc
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hc
    change debit (encode b) ∈ offsets ∧ chosen b ⊆ partners (debit (encode b)) ∧
      (chosen b).card = k ∧ (encode b).1 = (∑ a ∈ chosen b, a)-debit (encode b)
    rw [hdecode b]
    exact ⟨b.property,hsub b,hcard b,rfl⟩

end OMA.CoinCube489584


/- Append after the assembled finite count core. -/
namespace OMA.CoinCube489584

open OMA.S_mo_489584

/-- The lower shadow at a specified protected label belongs to the counted
layer. The successor rule is needed only on the actual nonempty subfaces. -/
theorem actual_protected_shadow_mem {S : Set ℕ} (hu : UniqueSSR S)
    (R : ℕ → Multiset ℕ) (hR : ∀ n, IsRep S n (R n) ∧
      ∀ T : Multiset ℕ, IsRep S n T → (R n).card ≤ T.card)
    (initial : Finset ℕ) (next : ℕ → Finset ℕ) (E : Finset ℕ) (b q i : ℕ)
    (hb : 0 < b) (hi : i ∈ E)
    (hdata : ∀ s ∈ E, s ∈ S ∧ b < s ∧ (R (s-b)).card = q ∧ s-b ∈ initial)
    (hallow : ∀ J ⊆ E, J.Nonempty → (R ((∑ x ∈ J, x)-b)).card ≤ q →
      ∀ s ∈ E, (R (((∑ x ∈ J, x)-b)+s)).card ≤ (R ((∑ x ∈ J, x)-b)).card →
        s ∈ next ((∑ x ∈ J, x)-b)) :
    ((∑ x ∈ E, x)-b, E.erase i) ∈ pathLayer initial next (E.card-1) := by
  classical
  have hlow := low_signed_cube_of_low_singletons hu b q hb E (fun s hs => (hdata s hs).1)
    (fun s hs => ⟨(hdata s hs).2.1.le, R _, (hR _).1, (hdata s hs).2.2.1.le⟩)
  have hcap (J : Finset ℕ) (hJ : J ⊆ E) (hn : J.Nonempty) :
      (R ((∑ a ∈ J, a)-b)).card ≤ q := by
    obtain ⟨T,hT,hc⟩ := hlow J hJ hn
    exact ((hR _).2 T hT).trans hc
  apply protected_shadow_mem_pathLayer initial next (fun J => (∑ a ∈ J, a)-b) E i hi
  · simpa using (hdata i hi).2.2.2
  · intro J hJ hiJ hn
    obtain ⟨s, hs, hcmp⟩ := exists_protected_deletion hu R hR b q i (hdata i hi).2.1.le J hiJ hn
      (fun a ha => (hdata a (hJ ha)).1) (fun a ha => hb.trans (hdata a (hJ ha)).2.1)
      (hdata i hi).2.2.1 (hcap J hJ ⟨i,hiJ⟩)
    obtain ⟨hsi, hsJ⟩ := Finset.mem_erase.mp hs
    have hi' : i ∈ J.erase s := Finset.mem_erase.mpr ⟨Ne.symm hsi, hiJ⟩
    have hsub : J.erase s ⊆ E := (Finset.erase_subset _ _).trans hJ
    have hpos := (hdata i hi).2.1
    have hsmall := Finset.sum_erase_add (J.erase s) (fun a : ℕ => a) hi'
    have he := Finset.sum_erase_add J (fun a : ℕ => a) hsJ
    have hval : (∑ a ∈ J, a)-b = ((∑ a ∈ J.erase s, a)-b)+s := by omega
    refine ⟨s,hs,?_,hval⟩
    apply hallow (J.erase s) hsub ⟨i,hi'⟩ (hcap (J.erase s) hsub ⟨i,hi'⟩) s (hJ hsJ)
    rw [← hval]
    exact hcmp

/-- The finite endpoint of the negative-offset argument. The ground labels and
all optimal ranks are genuine denominations and ranks in the original system.
`debit c` is the magnitude of the negative offset of the cube `c`. -/
theorem actual_negative_cube_count {S : Set ℕ} (hu : UniqueSSR S)
    (R : ℕ → Multiset ℕ) (hR : ∀ n, IsRep S n (R n) ∧
      ∀ V : Multiset ℕ, IsRep S n V → (R n).card ≤ V.card)
    (initial : Finset ℕ) (next : ℕ → Finset ℕ) (L q k B T X : ℕ)
    (C : Finset (ℕ × Finset ℕ)) (debit : ℕ × Finset ℕ → ℕ)
    (hk : 1 ≤ k) (hkB : k ≤ B) (hBn : B ≤ (T+1)*(X+1))
    (hT : ∀ c ∈ C, c.1 ≤ T) (hX : ∀ c ∈ C, ∀ s ∈ c.2, s ≤ X)
    (hsize : ∀ c ∈ C, c.2.card = k) (hrich : B^k ≤ C.card)
    (hnext : ∀ y, (next y).card ≤ L)
    (hbase : ∀ c ∈ C, 0 < debit c ∧ c.1 = (∑ a ∈ c.2, a)-debit c)
    (hdata : ∀ c ∈ C, ∀ s ∈ c.2,
      s ∈ S ∧ debit c < s ∧ (R (s-debit c)).card = q ∧ s-debit c ∈ initial)
    (hallow : ∀ c ∈ C, ∀ J ⊆ c.2, J.Nonempty → (R ((∑ x ∈ J, x)-debit c)).card ≤ q →
      ∀ s ∈ c.2, (R (((∑ x ∈ J, x)-debit c)+s)).card ≤ (R ((∑ x ∈ J, x)-debit c)).card →
        s ∈ next ((∑ x ∈ J, x)-debit c)) :
    (B+1-(k-1))^(k-1) ≤ (k-1).factorial * (initial.card * L^(k-1)) := by
  let P := pathLayer initial next (k-1)
  have hw (c : ℕ × Finset ℕ) (hc : c ∈ C) (s : ℕ) (hs : s ∈ c.2) :
      ∃ w ∈ P, (Prod.fst w) = c.1 ∧ (Prod.snd w) = c.2.erase s := by
    have hmem := actual_protected_shadow_mem hu R hR initial next c.2 (debit c) q s
      (hbase c hc).1 hs (hdata c hc) (hallow c hc)
    rw [← (hbase c hc).2, hsize c hc] at hmem
    exact ⟨(c.1,c.2.erase s), hmem, rfl, rfl⟩
  have hshadow := nat_pow_le_factorial_mul_paths C P Prod.fst Prod.snd hk hkB hBn hT hX
    hsize hrich hw
  exact hshadow.trans (Nat.mul_le_mul_left _ (card_pathLayer_le initial next L hnext (k-1)))

end OMA.CoinCube489584


namespace OMA.CoinCube489584

/-- Taking an integer upper root absorbs a fixed coefficient without real
powers. This is enough when the argument is taken along perfect powers. -/
theorem card_le_of_shifted_power_bound (m l C Y : ℕ) (hl : 0 < l)
    (h : (m+1-l)^l ≤ C * Y^l) : m ≤ l+C*Y := by
  have hcoeff := Nat.le_self_pow (by omega : l ≠ 0) C
  have hpow : (m+1-l)^l ≤ (C*Y)^l := by
    rw [mul_pow]
    exact h.trans (Nat.mul_le_mul_right _ hcoeff)
  have hroot := (Nat.pow_le_pow_iff_left (by omega : l ≠ 0)).mp hpow
  omega

/-- The abstract equal-block estimate becomes linear in a chosen upper l-th
root of the denomination cutoff. -/
theorem card_le_of_fiber_power (m k l X Y : ℕ) (hl : 0 < l) (hY : 0 < Y) (hX : X ≤ Y^l)
    (h : (m+1-l)^l ≤ l.factorial * ((l*X+1) * (l.factorial * (k-1)^l))) :
    m ≤ l + (l.factorial * ((l+1) * (l.factorial*(k-1)^l))) * Y := by
  apply card_le_of_shifted_power_bound _ _ _ _ hl
  have hp := Nat.pow_pos hY (n := l)
  have hx := Nat.mul_le_mul_left l hX
  have ha : l*X+1 ≤ (l+1)*Y^l := by rw [Nat.succ_mul]; omega
  calc
    _ ≤ l.factorial * ((l*X+1) * (l.factorial*(k-1)^l)) := h
    _ ≤ l.factorial * (((l+1)*Y^l) * (l.factorial*(k-1)^l)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ha)
    _ = _ := by ring

private theorem absorb_strict_power (z C a b : ℕ) (hc : C < z) (hab : a < b) :
    C*z^a < z^b := by
  have hz : 0 < z := by omega
  calc
    C*z^a < z*z^a := Nat.mul_lt_mul_of_pos_right hc (Nat.pow_pos hz)
    _ = z^(a+1) := by rw [pow_succ, Nat.mul_comm]
    _ ≤ z^b := Nat.pow_le_pow_right hz (by omega)

/-- A natural power scale that leaves a strictly positive exponent margin for
both uses of the finite shadow bound. Here `H=q+1`, `k=q+2`. -/
theorem integer_scale_exponent_gaps (q l : ℕ) :
    let H := q+1
    let e := H^2+H+1
    let D := H*e
    H*D < l →
      (H^2*l)*(q+2)+D < D*l ∧ (e*l*q)+D*H < (H^2*l)*H := by
  dsimp only
  intro hl
  let H := q+1
  let e := H^2+H+1
  let D := H*e
  change H*D < l at hl
  change (H^2*l)*(q+2)+D < D*l ∧ (e*l*q)+D*H < (H^2*l)*H
  have he1 : D*l = (H^2*l)*(q+2)+H*l := by dsimp [D,e,H]; ring
  have he2 : (H^2*l)*H = (e*l*q)+l := by dsimp [e,H]; ring
  have hdl : H*D = q*D+D := by dsimp [H]; ring
  have hhl : H*l = q*l+l := by dsimp [H]; ring
  have hc := Nat.mul_comm D H
  omega

/-- All constants and powers in this final comparison are natural numbers.
The premise `hshadow` is supplied by the actual protected-cube count. -/
theorem false_of_integer_cube_bounds
    (q z startExp linkExp binExp richExp I L N CI CL CR : ℕ)
    (hgap₁ : binExp*(q+2)+linkExp < richExp)
    (hgap₂ : startExp+linkExp*(q+1) < binExp*(q+1))
    (hscale : 2*(q+1) ≤ z^binExp)
    (hc₁ : CR*CL < z) (hc₂ : 2^(q+1)*(q+1).factorial*CI*CL^(q+1) < z)
    (hI : I ≤ CI*z^startExp) (hL : L ≤ CL*z^linkExp) (hN : z^richExp ≤ CR*(N*L))
    (hshadow : (z^binExp)^(q+2) ≤ N →
      (z^binExp+1-(q+1))^(q+1) ≤ (q+1).factorial * (I*L^(q+1))) : False := by
  have hm : (z^binExp)^(q+2) ≤ N := by
    by_contra hnot
    have hle : N ≤ (z^binExp)^(q+2) := by omega
    have hh : z^richExp < z^richExp := calc
      z^richExp ≤ CR*(N*L) := hN
      _ ≤ CR*((z^binExp)^(q+2)*(CL*z^linkExp)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hle hL)
      _ = (CR*CL) * z^(binExp*(q+2)+linkExp) := by
        rw [pow_add z (binExp*(q+2)) linkExp, pow_mul z binExp (q+2)]
        ring
      _ < z^richExp := absorb_strict_power _ _ _ _ hc₁ hgap₁
    exact (Nat.lt_irrefl _) hh
  have hB : z^binExp ≤ 2*(z^binExp+1-(q+1)) := by omega
  have hs := hshadow hm
  have hpow : (z^binExp)^(q+1) ≤ 2^(q+1)*(z^binExp+1-(q+1))^(q+1) := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left hB _
  have hI' : I*L^(q+1) ≤ (CI*z^startExp)*(CL*z^linkExp)^(q+1) :=
    Nat.mul_le_mul hI (Nat.pow_le_pow_left hL _)
  have hh : z^(binExp*(q+1)) < z^(binExp*(q+1)) := calc
    z^(binExp*(q+1)) = (z^binExp)^(q+1) := pow_mul _ _ _
    _ ≤ 2^(q+1)*(z^binExp+1-(q+1))^(q+1) := hpow
    _ ≤ 2^(q+1)*((q+1).factorial*(I*L^(q+1))) := Nat.mul_le_mul_left _ hs
    _ ≤ 2^(q+1)*((q+1).factorial*((CI*z^startExp)*(CL*z^linkExp)^(q+1))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hI')
    _ = (2^(q+1)*(q+1).factorial*CI*CL^(q+1)) * z^(startExp+linkExp*(q+1)) := by
      rw [mul_pow CL (z^linkExp) (q+1), pow_add z startExp (linkExp*(q+1)), pow_mul z linkExp (q+1)]
      ring
    _ < z^(binExp*(q+1)) := absorb_strict_power _ _ _ _ hc₂ hgap₂
  exact (Nat.lt_irrefl _) hh

end OMA.CoinCube489584


/- Append after PureBadLink and IntegerScale. All labels use original units. -/
namespace OMA.CoinCube489584

open OMA.S_mo_489584

def linkBudget (l H Y : ℕ) : ℕ := l + (l.factorial*((l+1)*(l.factorial*H^l)))*Y

def rankSuccessors (A : Finset ℕ) (R : ℕ → Multiset ℕ) (p H y : ℕ) : Finset ℕ :=
  if p ∣ y ∧ (R y).card < H then A.filter (fun s => (R (y+s)).card ≤ (R y).card) else ∅

def exactNegativePartners (A : Finset ℕ) (R : ℕ → Multiset ℕ) (q b : ℕ) : Finset ℕ :=
  A.filter fun s => b < s ∧ (R (s-b)).card = q

private theorem budget_of_link_power (m q H l X Y : ℕ) (hq : q < H) (hl : 0 < l)
    (hY : 0 < Y) (hX : X ≤ Y^l)
    (h : (m+1-l)^l ≤ l.factorial*((l*X+1)*(l.factorial*(q+2-1)^l))) :
    m ≤ linkBudget l H Y := by
  have hm := card_le_of_fiber_power m (q+2) l X Y hl hY hX h
  have hr : (q+2-1)^l ≤ H^l := Nat.pow_le_pow_left (by omega) l
  have hc := Nat.mul_le_mul_left l.factorial (Nat.mul_le_mul_left (l+1)
    (Nat.mul_le_mul_left l.factorial hr))
  exact hm.trans (Nat.add_le_add_left (Nat.mul_le_mul_right Y hc) l)

/-- Uniform successor-degree bound simultaneously for every reachable original
amount and every true submaximal rank. Off the pure residue or at higher rank
the chosen successor set is empty. -/
theorem card_rankSuccessors_le {S : Set ℕ} (hu : UniqueSSR S) (hp : ∀ s ∈ S, 0 < s)
    (R : ℕ → Multiset ℕ) (hR : ∀ n, IsRep S n (R n) ∧ ∀ M, IsRep S n M → (R n).card ≤ M.card)
    (p H l X Y : ℕ) (hl : 0 < l) (hY : 0 < Y) (hX : X ≤ Y^l)
    (hprof : ∀ u t : ℕ, 0 < t → ¬∀ j : ℕ, (R (p*(u+j*t))).card < H)
    (A : Finset ℕ) (hA : ∀ s ∈ A, s ∈ S ∧ p ∣ s ∧ s ≤ X) (y : ℕ) :
    (rankSuccessors A R p H y).card ≤ linkBudget l H Y := by
  by_cases hy : p ∣ y ∧ (R y).card < H
  · rw [rankSuccessors, if_pos hy]
    let E := A.filter fun s => (R (y+s)).card ≤ (R y).card
    have hm (s : ℕ) (hs : s ∈ E) := hA s (Finset.mem_filter.mp hs).1
    apply budget_of_link_power E.card (R y).card H l X Y hy.2 hl hY hX
    exact pure_positive_bad_link_power hu hp R hR p H (R y).card y l X hy.2 hy.1 (by rfl)
      hprof E (fun s hs => (hm s hs).1) (fun s hs => (hm s hs).2.1)
      (fun s hs => (hm s hs).2.2) (fun _ hs => (Finset.mem_filter.mp hs).2)
  · simp [rankSuccessors,hy]

/-- Uniform upper bound on the negative partners counted by the signed strip. -/
theorem card_exactNegativePartners_le {S : Set ℕ} (hu : UniqueSSR S) (hp : ∀ s ∈ S, 0 < s)
    (R : ℕ → Multiset ℕ) (hR : ∀ n, IsRep S n (R n) ∧ ∀ M, IsRep S n M → (R n).card ≤ M.card)
    (p H q b l X Y : ℕ) (hq : q < H) (hb : 0 < b) (hdiv : p ∣ b)
    (hl : 0 < l) (hY : 0 < Y) (hX : X ≤ Y^l)
    (hprof : ∀ u t : ℕ, 0 < t → ¬∀ j : ℕ, (R (p*(u+j*t))).card < H)
    (A : Finset ℕ) (hA : ∀ s ∈ A, s ∈ S ∧ p ∣ s ∧ s ≤ X) :
    (exactNegativePartners A R q b).card ≤ linkBudget l H Y := by
  let E := exactNegativePartners A R q b
  have hm (s : ℕ) (hs : s ∈ E) := hA s (Finset.mem_filter.mp hs).1
  apply budget_of_link_power E.card q H l X Y hq hl hY hX
  apply pure_negative_bad_link_power hu hp R hR p H q b l X hq hb hdiv hprof E
    (fun s hs => (hm s hs).1) (fun s hs => (hm s hs).2.1) (fun s hs => (hm s hs).2.2)
  intro s hs
  have hps : b < s ∧ (R (s-b)).card = q := (Finset.mem_filter.mp hs).2
  exact ⟨hps.1.le,hps.2.le⟩

/-- A certified nonincreasing shift lies in the concrete successor alphabet. -/
theorem mem_rankSuccessors {A : Finset ℕ} {R : ℕ → Multiset ℕ} {p H y s : ℕ}
    (hdiv : p ∣ y) (hrank : (R y).card < H) (hs : s ∈ A)
    (hle : (R (y+s)).card ≤ (R y).card) : s ∈ rankSuccessors A R p H y := by
  simp [rankSuccessors,hdiv,hrank,hs,hle]

end OMA.CoinCube489584


/- Append after UniformPartners, RichCubeChoice and FiniteApplication. -/
namespace OMA.CoinCube489584

open OMA.S_mo_489584

/-- Too many rich negative multiples of `p` contradict the projected path
budget. The only size input left for low starting values is `initial.card`. -/
theorem pure_rich_offsets_shadow_bound {S : Set ℕ} (hu : UniqueSSR S)
    (hp : ∀ s ∈ S, 0 < s) (R : ℕ → Multiset ℕ)
    (hR : ∀ n, IsRep S n (R n) ∧ ∀ M, IsRep S n M → (R n).card ≤ M.card)
    (p H q k B l X Y : ℕ) (hq : q < H) (hk : 1 ≤ k) (hkB : k ≤ B)
    (hBn : B ≤ (k*X+1)*(X+1)) (hl : 0 < l) (hY : 0 < Y) (hXroot : X ≤ Y^l)
    (hprof : ∀ u t : ℕ, 0 < t → ¬∀ j : ℕ, (R (p*(u+j*t))).card < H)
    (A offsets initial : Finset ℕ) (hA : ∀ s ∈ A, s ∈ S ∧ p ∣ s ∧ s ≤ X)
    (hoff : ∀ b ∈ offsets, 0 < b ∧ p ∣ b)
    (hrich : ∀ b ∈ offsets, k ≤ (exactNegativePartners A R q b).card)
    (hstart : ∀ b ∈ offsets, ∀ s ∈ exactNegativePartners A R q b, s-b ∈ initial)
    (hN : B^k ≤ offsets.card) :
    (B+1-(k-1))^(k-1) ≤ (k-1).factorial * (initial.card*(linkBudget l H Y)^(k-1)) := by
  classical
  let partners := exactNegativePartners A R q
  have partner (b s : ℕ) (hs : s ∈ partners b) : s ∈ A ∧ b < s ∧ (R (s-b)).card = q :=
    Finset.mem_filter.mp hs
  obtain ⟨C,hcard,hspec⟩ := exists_uniform_cubes_of_rich_offsets offsets partners k hk hrich
    (fun b _ s hs => (partner b s hs).2.1)
  let debit (c : ℕ × Finset ℕ) := (∑ a ∈ c.2, a)-c.1
  have info (c : ℕ × Finset ℕ) (hc : c ∈ C) : debit c ∈ offsets ∧ c.2 ⊆ partners (debit c) ∧
      c.2.card = k ∧ c.1 = (∑ a ∈ c.2, a)-debit c := hspec c hc
  have label (c : ℕ × Finset ℕ) (hc : c ∈ C) (s : ℕ) (hs : s ∈ c.2) :=
    partner (debit c) s ((info c hc).2.1 hs)
  apply actual_negative_cube_count hu R hR initial (rankSuccessors A R p H) (linkBudget l H Y)
    q k B (k*X) X C debit hk hkB hBn
  · intro c hc
    have hsum : (∑ s ∈ c.2, s) ≤ k*X := by
      calc
        _ ≤ ∑ _s ∈ c.2, X := Finset.sum_le_sum (fun s hs => (hA s (label c hc s hs).1).2.2)
        _ = _ := by simp [(info c hc).2.2.1]
    have he := (info c hc).2.2.2
    omega
  · intro c hc s hs
    exact (hA s (label c hc s hs).1).2.2
  · exact fun c hc => (info c hc).2.2.1
  · rwa [hcard]
  · exact card_rankSuccessors_le hu hp R hR p H l X Y hl hY hXroot hprof A hA
  · intro c hc
    exact ⟨(hoff (debit c) (info c hc).1).1,(info c hc).2.2.2⟩
  · intro c hc s hs
    have h := label c hc s hs
    exact ⟨(hA s h.1).1,h.2.1,h.2.2,hstart (debit c) (info c hc).1 s ((info c hc).2.1 hs)⟩
  · intro c hc J hJ hn hcap s hs hle
    have hdiv : p ∣ ∑ a ∈ J, a := Finset.dvd_sum (fun a ha => (hA a (label c hc a (hJ ha)).1).2.1)
    obtain ⟨u,hu'⟩ := hdiv
    obtain ⟨v,hv⟩ := (hoff (debit c) (info c hc).1).2
    have hy : p ∣ (∑ a ∈ J, a) - debit c := ⟨u-v,by rw [hu',hv,Nat.mul_sub]⟩
    exact mem_rankSuccessors hy (hcap.trans_lt hq) (label c hc s hs).1 hle

/-- Count the labels over all offsets by separating the small fibers. -/
theorem partner_mass_le (O : Finset ℕ) (m : ℕ → ℕ) (k L : ℕ) (hc : ∀ a ∈ O, m a ≤ L) :
    (∑ a ∈ O, m a) ≤ (k-1)*O.card + (O.filter (fun a => k ≤ m a)).card*L := by
  classical
  have point (a : ℕ) (ha : a ∈ O) : m a ≤ (k-1)+(if k ≤ m a then L else 0) := by
    by_cases hs : k ≤ m a
    · rw [if_pos hs]
      have := hc a ha
      omega
    · rw [if_neg hs]
      omega
  have hsum := Finset.sum_le_sum point
  have hrich : (∑ a ∈ O, if k ≤ m a then L else 0) = (O.filter (fun a => k ≤ m a)).card*L := by
    rw [← Finset.sum_filter]
    simp
  rw [Nat.mul_comm (k-1) O.card]
  simpa [Finset.sum_add_distrib, nsmul_eq_mul, hrich] using hsum

/-- A quantitative surplus in the signed strip gives the number of rich
negative offsets in the format used by the final integer-scale argument. -/
theorem rich_offsets_budget (O : Finset ℕ) (m : ℕ → ℕ) (k L C X : ℕ)
    (hc : ∀ a ∈ O, m a ≤ L) (hlower : X ≤ C*(∑ a ∈ O, m a))
    (hsurplus : 2*((k-1)*O.card) ≤ ∑ a ∈ O, m a) :
    X ≤ (2*C) * ((O.filter (fun a => k ≤ m a)).card*L) := by
  have hm := partner_mass_le O m k L hc
  have hh : (∑ a ∈ O, m a) ≤ 2*((O.filter (fun a => k ≤ m a)).card*L) := by omega
  calc
    _ ≤ C*(∑ a ∈ O, m a) := hlower
    _ ≤ C*(2*((O.filter (fun a => k ≤ m a)).card*L)) := Nat.mul_le_mul_left _ hh
    _ = _ := by ring

end OMA.CoinCube489584


/- Append after IntegerScale. -/
namespace OMA.CoinCube489584

/-- Any fixed integral grid dilation has arbitrarily large perfect-power
cutoffs, with both the grid width and the integer power base arbitrarily large. -/
theorem exists_grid_perfect_power (C n floor : ℕ) (hC : 0 < C) (hn : 0 < n) :
    ∃ z W : ℕ, floor ≤ z ∧ floor ≤ W ∧ 0 < W ∧ C*W = z^n := by
  let t := max floor 1
  have ht : floor ≤ t := le_max_left _ _
  have htpos : 0 < t := by
    have htone : 1 ≤ t := le_max_right floor 1
    omega
  have htpow := Nat.le_self_pow (by omega : n ≠ 0) t
  have hCpow : 1 ≤ C^(n-1) := Nat.pow_pos hC
  have hz : t ≤ C*t := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right t (show 1 ≤ C by omega)
  have hw : t^n ≤ C^(n-1)*t^n := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (t^n) hCpow
  refine ⟨C*t,C^(n-1)*t^n,ht.trans hz,ht.trans (htpow.trans hw),htpos.trans_le (htpow.trans hw),?_⟩
  have hsucc : n-1+1=n := by omega
  have hpow : C*C^(n-1) = C^n := by rw [Nat.mul_comm, ← pow_succ, hsucc]
  rw [← Nat.mul_assoc, hpow, mul_pow]

end OMA.CoinCube489584



namespace OMA.CoinPermutation489584

theorem exists_word_of_length (L : List ℕ) (H : ℕ) (hL : L.length = H) :
    ∃ w : Fin H → ℕ, List.ofFn w = L := by
  let w : Fin H → ℕ := fun i => L.get (Fin.cast hL.symm i)
  refine ⟨w, ?_⟩
  calc
    List.ofFn w = List.ofFn L.get := (List.ofFn_congr hL L.get).symm
    _ = L := List.ofFn_get L

/-- Injectively encoded orderings of one multiset number at most its factorial. -/
theorem card_le_factorial_of_permutations {α : Type*} [DecidableEq α]
    (F : Finset α) (encode : α → List ℕ) (hinj : Function.Injective encode)
    (L : List ℕ) (hperm : ∀ w ∈ F, (encode w).Perm L) :
    F.card ≤ L.length.factorial := by
  classical
  have hsub : F.image encode ⊆ L.permutations.toFinset := by
    intro U hU
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hU
    exact List.mem_toFinset.mpr (List.mem_permutations.mpr (hperm w hw))
  calc
    F.card = (F.image encode).card := (Finset.card_image_of_injective F hinj).symm
    _ ≤ L.permutations.toFinset.card := Finset.card_le_card hsub
    _ ≤ L.permutations.length := List.toFinset_card_le L.permutations
    _ = L.length.factorial := List.length_permutations L

/-- Every distinct ordering occurs when a tuple family is exactly one
permutation fiber of a list without repeated entries. -/
theorem card_words_of_nodup {H : ℕ} (F : Finset (Fin H → ℕ))
    (L : List ℕ) (hlen : L.length = H) (hnd : L.Nodup)
    (hF : ∀ w, w ∈ F ↔ (List.ofFn w).Perm L) :
    F.card = H.factorial := by
  classical
  have heq : F.image List.ofFn = L.permutations.toFinset := by
    ext U
    constructor
    · intro hU
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hU
      exact List.mem_toFinset.mpr (List.mem_permutations.mpr ((hF w).mp hw))
    · intro hU
      have hp := List.mem_permutations.mp (List.mem_toFinset.mp hU)
      obtain ⟨w, hw⟩ := exists_word_of_length U H (hp.length_eq.trans hlen)
      exact Finset.mem_image.mpr ⟨w, (hF w).mpr (by simpa only [hw] using hp), hw⟩
  calc
    F.card = (F.image List.ofFn).card :=
      (Finset.card_image_of_injective F List.ofFn_injective).symm
    _ = L.permutations.toFinset.card := congrArg Finset.card heq
    _ = L.permutations.length := List.toFinset_card_of_nodup (List.nodup_permutations L hnd)
    _ = H.factorial := by rw [List.length_permutations, hlen]

theorem card_eq_factorial_of_permutations {α : Type*} [DecidableEq α]
    (F : Finset α) (encode : α → List ℕ) (hinj : Function.Injective encode)
    (L : List ℕ) (hnd : L.Nodup)
    (hperm : ∀ w ∈ F, (encode w).Perm L)
    (hcover : ∀ U : List ℕ, U.Perm L → ∃ w ∈ F, encode w = U) :
    F.card = L.length.factorial := by
  classical
  have heq : F.image encode = L.permutations.toFinset := by
    ext U
    constructor
    · intro hU
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hU
      exact List.mem_toFinset.mpr (List.mem_permutations.mpr (hperm w hw))
    · intro hU
      obtain ⟨w, hw, he⟩ := hcover U (List.mem_permutations.mp (List.mem_toFinset.mp hU))
      exact Finset.mem_image.mpr ⟨w, hw, he⟩
  calc
    F.card = (F.image encode).card := (Finset.card_image_of_injective F hinj).symm
    _ = L.permutations.toFinset.card := congrArg Finset.card heq
    _ = L.permutations.length := List.toFinset_card_of_nodup (List.nodup_permutations L hnd)
    _ = L.length.factorial := List.length_permutations L

theorem scaled_ofFn_injective {H p : ℕ} (hp : 0 < p) :
    Function.Injective (fun w : Fin H → ℕ => List.ofFn (fun i => p * w i)) := by
  intro w v he
  have hf := List.ofFn_injective he
  funext i
  have hi := congrFun hf i
  exact (Nat.le_of_mul_le_mul_left hi.le hp).antisymm
    (Nat.le_of_mul_le_mul_left hi.ge hp)

theorem map_mul_div_eq (p : ℕ) (L : List ℕ) (hdiv : ∀ s ∈ L, p ∣ s) :
    (L.map (fun s => s / p)).map (fun s => p*s) = L := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ha : p * (a / p) = a := Nat.mul_div_cancel' (hdiv a (by simp))
    have htail : ∀ s ∈ L, p ∣ s := fun s hs => hdiv s (by simp [hs])
    simp only [List.map_cons, ha, ih htail]

theorem word_sum_fiber_total {α : Type*} [DecidableEq α] (F : Finset α)
    (value : α → ℕ) (X : ℕ) (hbound : ∀ w ∈ F, value w ≤ X) :
    ∑ n ∈ Finset.range (X+1), (F.filter (fun w => value w = n)).card = F.card := by
  classical
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  calc
    (∑ w ∈ F, ∑ n ∈ Finset.range (X+1), if value w = n then 1 else 0) =
        ∑ _w ∈ F, (1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro w hw
      simp [hbound w hw, Nat.lt_succ_iff]
    _ = F.card := by simp

end OMA.CoinPermutation489584


/- Append after ConditionalClassification, WordSandwichSuffix and PermutationWords. -/
namespace OMA.CoinNormalCount489584

open OMA.S_mo_489584 OMA.CoinMaximum489584
open OMA.CoinAnalytic489584 OMA.CoinPermutation489584

noncomputable def wordFiber (S : Set ℕ) (p H X n : ℕ) : Finset (Fin H → ℕ) :=
  (orderedPrefix {s | p*s ∈ S} H X).filter (fun w => ∑ i, w i = n)

theorem scaled_word_isRep {S : Set ℕ} {p H n : ℕ} (w : Fin H → ℕ)
    (hS : ∀ i, p*w i ∈ S) (hn : ∑ i, w i = n) :
    IsRep S (p*n) (List.ofFn (fun i => p*w i) : Multiset ℕ) := by
  constructor
  · intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (Multiset.mem_coe.mp ha)
    exact hS i
  · simp only [Multiset.sum_coe, List.sum_ofFn, ← Finset.mul_sum, hn]

theorem normal_word_perm {S : Set ℕ} (hu : UniqueSSR S)
    (R : ℕ → Multiset ℕ) (hR : ∀ n, IsShortest S n (R n))
    {p H X n : ℕ} (hcard : (R (p*n)).card = H)
    (w : Fin H → ℕ) (hw : w ∈ wordFiber S p H X n) :
    (List.ofFn (fun i => p*w i)).Perm (R (p*n)).toList := by
  obtain ⟨hprefix, hsum⟩ := Finset.mem_filter.mp hw
  obtain ⟨hS, _⟩ := mem_orderedPrefix.mp hprefix
  have hrep := scaled_word_isRep w hS hsum
  have hlen : (List.ofFn (fun i => p*w i) : Multiset ℕ).card = H := by simp
  have hshort : IsShortest S (p*n) (List.ofFn (fun i => p*w i) : Multiset ℕ) := by
    refine ⟨hrep, ?_⟩
    intro T hT
    have h := (hR (p*n)).2 T hT
    omega
  have he := shortest_unique hu hshort (hR (p*n))
  apply Multiset.coe_eq_coe.mp
  simpa only [Multiset.coe_toList] using he

theorem normal_fiber_card_le {S : Set ℕ} (hu : UniqueSSR S)
    (R : ℕ → Multiset ℕ) (hR : ∀ n, IsShortest S n (R n))
    {p H X n : ℕ} (hp : 0 < p) (hcard : (R (p*n)).card = H) :
    (wordFiber S p H X n).card ≤ H.factorial := by
  have h := card_le_factorial_of_permutations (wordFiber S p H X n)
    (fun w => List.ofFn (fun i => p*w i)) (scaled_ofFn_injective hp)
    (R (p*n)).toList (normal_word_perm hu R hR hcard)
  simpa only [Multiset.length_toList, hcard] using h

theorem normal_fiber_card_eq {S : Set ℕ} (hu : UniqueSSR S)
    (R : ℕ → Multiset ℕ) (hR : ∀ n, IsShortest S n (R n))
    {p H X n : ℕ} (hp : 0 < p) (hnX : n ≤ X)
    (hcard : (R (p*n)).card = H) (hnd : (R (p*n)).Nodup)
    (hpure : ∀ a ∈ R (p*n), p ∣ a) :
    (wordFiber S p H X n).card = H.factorial := by
  classical
  have hlist : (R (p*n)).toList.Nodup := by
    apply Multiset.coe_nodup.mp
    simpa only [Multiset.coe_toList] using hnd
  have hcover (V : List ℕ) (hV : V.Perm (R (p*n)).toList) :
      ∃ w ∈ wordFiber S p H X n, List.ofFn (fun i => p*w i) = V := by
    have hmem (a : ℕ) (ha : a ∈ V) : a ∈ R (p*n) :=
      Multiset.mem_toList.mp (hV.mem_iff.mp ha)
    have hdiv : ∀ a ∈ V, p ∣ a := fun a ha => hpure a (hmem a ha)
    have hlen : (V.map (fun a => a/p)).length = H := by
      rw [List.length_map, hV.length_eq, Multiset.length_toList, hcard]
    obtain ⟨w, hw⟩ := exists_word_of_length (V.map (fun a => a/p)) H hlen
    have hencoded : List.ofFn (fun i => p*w i) = V := by
      calc
        _ = (List.ofFn w).map (fun a => p*a) := by simp [Function.comp_def]
        _ = (V.map (fun a => a/p)).map (fun a => p*a) := by rw [hw]
        _ = V := map_mul_div_eq p V hdiv
    have hs (i : Fin H) : p*w i ∈ S := by
      have hi : p*w i ∈ List.ofFn (fun j => p*w j) := List.mem_ofFn.mpr ⟨i, rfl⟩
      rw [hencoded] at hi
      exact (hR (p*n)).1.1 _ (hmem _ hi)
    have hscale : p * (∑ i, w i) = p*n := by
      calc
        _ = (List.ofFn (fun i => p*w i)).sum := by simp only [List.sum_ofFn, Finset.mul_sum]
        _ = V.sum := by rw [hencoded]
        _ = (R (p*n)).toList.sum := hV.sum_eq
        _ = p*n := by
          change ((R (p*n)).toList : Multiset ℕ).sum = p*n
          rw [Multiset.coe_toList]
          exact (hR (p*n)).1.2
    have hsum : ∑ i, w i = n :=
      (Nat.le_of_mul_le_mul_left hscale.le hp).antisymm
        (Nat.le_of_mul_le_mul_left hscale.ge hp)
    refine ⟨w, Finset.mem_filter.mpr ⟨mem_orderedPrefix.mpr ⟨hs, ?_⟩, hsum⟩, hencoded⟩
    rw [hsum]
    exact hnX
  have he := card_eq_factorial_of_permutations (wordFiber S p H X n)
    (fun w => List.ofFn (fun i => p*w i)) (scaled_ofFn_injective hp)
    (R (p*n)).toList hlist (normal_word_perm hu R hR hcard) hcover
  simpa only [Multiset.length_toList, hcard] using he

end OMA.CoinNormalCount489584


/- Append after FirstFailurePaymentsSuffix, WordSandwichSuffix and
IntegerWordGrowth. This uses only the upper normal-fiber bound. -/
namespace OMA.CoinWordCount489584

open OMA.S_mo_489584 OMA.CoinMaximum489584 OMA.CoinAnalytic489584
open OMA.CoinWordGrowth489584

theorem rank_le_word_length (g : ℕ → ℕ) (A : Finset ℕ)
    (hstep : ∀ b, ∀ a ∈ A, g (b+a) ≤ g b+1) (j : ℕ) (b : ℕ) (w : Fin j → ℕ)
    (hw : ∀ i, w i ∈ A) : g (b+∑ i, w i) ≤ g b+j := by
  induction j generalizing b with
  | zero => simp
  | succ j ih =>
    have hr := ih (b+w 0) (fun i => w i.succ) (fun i => hw i.succ)
    have hs := hstep b (w 0) (hw 0)
    rw [Fin.sum_univ_succ, ← Nat.add_assoc]
    omega

/-- Counting the unrestricted X-alphabet gives critical growth as soon as
the cumulative normal fibers at total cutoff H*X have their factorial cap. -/
theorem linear_power_of_normal_bound (D : Set ℕ) (g : ℕ → ℕ) (h l V : ℕ)
    (hl : h+1 ≤ l) (L : ℕ → ℕ) (hL : ∀ n, (L n)^l ≤ V*(n+1))
    (hg : g 0 = 0) (hstep : ∀ b, ∀ a ∈ D, g (b+a) ≤ g b+1)
    (hlinks : ∀ X b : ℕ, g b < h+1 →
      ((denomPrefix D X).filter (fun a => g (b+a) ≤ g b)).card ≤ L X)
    (hgood : ∀ n : ℕ, ((orderedPrefix D (h+1) n).filter (fun w =>
      g (∑ i, w i) = h+1)).card ≤ (h+1).factorial*(n+1)) :
    ∃ C : ℕ, ∀ X, (denomPrefix D X).card^(h+1) ≤ C*(X+1) := by
  classical
  let H := h+1
  apply critical_power_linear h l (H.factorial*(H+1)) V hl
    (fun n => (denomPrefix D n).card) L ?_ hL
  intro X
  let A := denomPrefix D X
  let W := alphabetWords A H
  let bad := W.filter (fun w => g (∑ i, w i) < H)
  let good := (orderedPrefix D H (H*X)).filter (fun w => g (∑ i, w i) = H)
  have hste (b a : ℕ) (ha : a ∈ A) : g (b+a) ≤ g b+1 :=
    hstep b a (mem_denomPrefix.mp ha).1
  have hbad : bad.card ≤ H*L X*A.card^h := by
    simpa only [bad,W,alphabetWords,H,Nat.succ_sub_one] using
      card_nonoptimal_words A g (h+1) (L X) (h+1) hg le_rfl hste (hlinks X)
  have hsub : W ⊆ good ∪ bad := by
    intro w hw
    have hmem (i : Fin H) : w i ∈ A := Fintype.mem_piFinset.mp hw i
    by_cases hlow : g (∑ i, w i) < H
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw,hlow⟩)
    · have hr : g (∑ i, w i) ≤ H := by
        simpa only [hg,Nat.zero_add] using rank_le_word_length g A hste H 0 w hmem
      have hX : (∑ i, w i) ≤ H*X := calc
        _ ≤ ∑ _i : Fin H, X := Finset.sum_le_sum (fun i _ => (mem_denomPrefix.mp (hmem i)).2)
        _ = _ := by simp
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨mem_orderedPrefix.mpr ⟨fun i => (mem_denomPrefix.mp (hmem i)).1,hX⟩,by omega⟩)
  have hfac : good.card ≤ H.factorial*(H+1)*(X+1) := calc
    _ ≤ H.factorial*(H*X+1) := hgood _
    _ ≤ H.factorial*((H+1)*(X+1)) :=
      Nat.mul_le_mul_left _ (by ring_nf; omega)
    _ = _ := by ring
  have hsize : W.card = A.card^H := by simp [W,alphabetWords]
  calc
    _ = W.card := hsize.symm
    _ ≤ (good ∪ bad).card := Finset.card_le_card hsub
    _ ≤ good.card+bad.card := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add hfac hbad

end OMA.CoinWordCount489584


/- Integration after UniformPartners, WordSandwichSuffix, and
AffineWordErrorSuffix. All shortest payments below are in the original units. -/
namespace OMA.CoinWordCount489584

open OMA.S_mo_489584 OMA.CoinMaximum489584 OMA.CoinCube489584
open OMA.CoinAnalytic489584 OMA.CoinWordGrowth489584

theorem scaled_word_link_bound {S : Set ℕ} (hu : UniqueSSR S)
    (hpos : ∀ s ∈ S, 0 < s) (R : ℕ → Multiset ℕ)
    (hR : ∀ n, IsShortest S n (R n)) (p H l X Y : ℕ)
    (hp : 0 < p) (hl : 0 < l) (hY : 0 < Y) (hX : p*X ≤ Y^l)
    (hprof : ∀ u t : ℕ, 0 < t → ¬∀ j : ℕ, (R (p*(u+j*t))).card < H)
    (b : ℕ) (hb : (R (p*b)).card < H) :
    ((denomPrefix {s | p*s ∈ S} X).filter (fun s =>
      (R (p*(b+s))).card ≤ (R (p*b)).card)).card ≤ linkBudget l H Y := by
  classical
  let A := denomPrefix {s | p*s ∈ S} X
  let W := A.image (p*·)
  let F := A.filter (fun s => (R (p*(b+s))).card ≤ (R (p*b)).card)
  have hi : Function.Injective (p*·) := fun _ _ he => Nat.eq_of_mul_eq_mul_left hp he
  have hW (z : ℕ) (hz : z ∈ W) : z ∈ S ∧ p ∣ z ∧ z ≤ p*X := by
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hm,hcap⟩ := mem_denomPrefix.mp hs
    exact ⟨hm,⟨s,rfl⟩,Nat.mul_le_mul_left p hcap⟩
  have hinto : F.image (p*·) ⊆ rankSuccessors W R p H (p*b) := by
    intro z hz
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨ha,hr⟩ := Finset.mem_filter.mp hs
    apply mem_rankSuccessors ⟨b,rfl⟩ hb (Finset.mem_image_of_mem _ ha)
    simpa only [Nat.mul_add] using hr
  calc
    F.card = (F.image (p*·)).card := (Finset.card_image_of_injective _ hi).symm
    _ ≤ _ := Finset.card_le_card hinto
    _ ≤ _ := card_rankSuccessors_le hu hpos R hR p H l (p*X) Y hl hY hX hprof W hW (p*b)

/-- A single choice of finite link bounds works at every base and prefix;
its l-th power grows at most linearly in the ordinary scaled prefix cutoff. -/
theorem exists_uniform_word_links {S : Set ℕ} (hu : UniqueSSR S)
    (hpos : ∀ s ∈ S, 0 < s) (R : ℕ → Multiset ℕ)
    (hR : ∀ n, IsShortest S n (R n)) (p H l : ℕ) (hp : 0 < p) (hl : 0 < l)
    (hprof : ∀ u t : ℕ, 0 < t → ¬∀ j : ℕ, (R (p*(u+j*t))).card < H) :
    ∃ (L : ℕ → ℕ) (C : ℕ), (∀ X, (L X)^l ≤ C*(X+1)) ∧
      ∀ X b : ℕ, (R (p*b)).card < H →
        ((denomPrefix {s | p*s ∈ S} X).filter (fun s =>
          (R (p*(b+s))).card ≤ (R (p*b)).card)).card ≤ L X := by
  let c := l.factorial*((l+1)*(l.factorial*H^l))
  obtain ⟨Y,C,hY,hC⟩ := exists_uniform_link_scale l p l c hl
  refine ⟨fun X => linkBudget l H (Y X),C,hC,?_⟩
  intro X b hb
  exact scaled_word_link_bound hu hpos R hR p H l X (Y X) hp hl
    (hY X).1 (hY X).2 hprof b hb

end OMA.CoinWordCount489584


/- Append after LowAmountsSuffix. This supplies the initial states in the
original, undivided currency used by pure_rich_offsets_shadow_bound. -/
namespace OMA.CoinAmountCount489584

open OMA.S_mo_489584 OMA.CoinAnalytic489584

def scaledInitial (R : ℕ → Multiset ℕ) (p X q : ℕ) : Finset ℕ :=
  ((Finset.range (X+1)).filter (fun n => (R (p*n)).card ≤ q)).image (p*·)

theorem mem_scaledInitial {R : ℕ → Multiset ℕ} {p X q s b : ℕ} (hp : 0 < p)
    (hs : p ∣ s) (hb : p ∣ b) (hX : s ≤ p*X) (hr : (R (s-b)).card ≤ q) :
    s-b ∈ scaledInitial R p X q := by
  obtain ⟨u,rfl⟩ := hs
  obtain ⟨v,rfl⟩ := hb
  have hu : u ≤ X := Nat.le_of_mul_le_mul_left hX hp
  refine Finset.mem_image.mpr ⟨u-v,Finset.mem_filter.mpr ⟨?_,?_⟩,Nat.mul_sub p u v⟩
  · exact Finset.mem_range.mpr (by omega)
  · simpa only [Nat.mul_sub] using hr

theorem card_scaledInitial {S : Set ℕ} (R : ℕ → Multiset ℕ)
    (hR : ∀ n, IsRep S n (R n)) (p A X q : ℕ) (hp : 0 < p)
    (hdiv : ∀ s ∈ S, A ≤ s → p ∣ s) :
    (scaledInitial R p X q).card ≤ (A+(denomPrefix {s | p*s ∈ S} X).card+1)^q :=
  Finset.card_image_le.trans (card_low_amounts p A X q hp hdiv R hR)

/-- Perfect H-th power cutoffs in the final contradiction require only
integer powers, regardless of the scale used to obtain the global bound. -/
theorem card_scaledInitial_at_power {S : Set ℕ} (R : ℕ → Multiset ℕ)
    (hR : ∀ n, IsRep S n (R n)) (p A H C q Y : ℕ) (hp : 0 < p)
    (hH : 0 < H) (hY : 0 < Y) (hdiv : ∀ s ∈ S, A ≤ s → p ∣ s)
    (hcrit : ∀ X, (denomPrefix {s | p*s ∈ S} X).card^H ≤ C*(X+1)) :
    (scaledInitial R p (Y^H) q).card ≤ (A+2*C+2)^q*Y^q := by
  let m := (denomPrefix {s | p*s ∈ S} (Y^H)).card
  have hyp : 0 < Y^H := Nat.pow_pos hY
  have hc : 2*C ≤ (2*C+1)^H :=
    (Nat.le_succ _).trans (Nat.le_self_pow (by omega : H ≠ 0) _)
  have hm : m^H ≤ ((2*C+1)*Y)^H := calc
    _ ≤ C*(Y^H+1) := hcrit _
    _ ≤ C*(2*Y^H) := Nat.mul_le_mul_left _ (by omega)
    _ = (2*C)*Y^H := by ring
    _ ≤ (2*C+1)^H*Y^H := Nat.mul_le_mul_right _ hc
    _ = _ := (mul_pow _ _ _).symm
  have hm' : m ≤ (2*C+1)*Y := (Nat.pow_le_pow_iff_left (by omega : H ≠ 0)).mp hm
  have hA : A+1 ≤ (A+1)*Y := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (A+1) (show 1 ≤ Y by omega)
  have hb : A+m+1 ≤ (A+2*C+2)*Y := calc
    _ = (A+1)+m := by omega
    _ ≤ (A+1)*Y+(2*C+1)*Y := Nat.add_le_add hA hm'
    _ = _ := by ring
  calc
    _ ≤ (A+m+1)^q := card_scaledInitial R hR p A _ q hp hdiv
    _ ≤ ((A+2*C+2)*Y)^q := Nat.pow_le_pow_left hb _
    _ = _ := mul_pow _ _ _

end OMA.CoinAmountCount489584


/- Append after NormalWordsSuffix, CriticalWordCountSuffix and ScaledWordLinksSuffix. -/
namespace OMA.CoinWordCount489584

open OMA.S_mo_489584 OMA.CoinMaximum489584 OMA.CoinAnalytic489584
open OMA.CoinNormalCount489584 OMA.CoinPermutation489584

theorem card_normal_orderedPrefix_le {S : Set ℕ} (hu : UniqueSSR S)
    (R : ℕ → Multiset ℕ) (hR : ∀ n, IsShortest S n (R n))
    (p H X : ℕ) (hp : 0 < p) :
    ((orderedPrefix {s | p*s ∈ S} H X).filter
      (fun w => (R (p*∑ i, w i)).card = H)).card ≤ H.factorial*(X+1) := by
  classical
  let F := (orderedPrefix {s | p*s ∈ S} H X).filter
    (fun w => (R (p*∑ i, w i)).card = H)
  let val := fun w : Fin H → ℕ => ∑ i, w i
  have hcap (w : Fin H → ℕ) (hw : w ∈ F) : val w ≤ X :=
    (mem_orderedPrefix.mp (Finset.mem_filter.mp hw).1).2
  have hsmall (n : ℕ) : (F.filter (fun w => val w = n)).card ≤ H.factorial := by
    let T := F.filter (fun w => val w = n)
    rcases Finset.eq_empty_or_nonempty T with hz | ⟨w,hw⟩
    · simpa only [show F.filter (fun w => val w = n) = ∅ from hz, Finset.card_empty]
        using Nat.zero_le H.factorial
    · obtain ⟨hF,hsum⟩ := Finset.mem_filter.mp hw
      have hr : (R (p*val w)).card = H := (Finset.mem_filter.mp hF).2
      rw [hsum] at hr
      apply le_trans (b := (wordFiber S p H X n).card)
      · apply Finset.card_le_card
        intro v hv
        obtain ⟨hV,hval⟩ := Finset.mem_filter.mp hv
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hV).1,hval⟩
      · exact normal_fiber_card_le hu R hR hp hr
  calc
    F.card = ∑ n ∈ Finset.range (X+1), (F.filter (fun w => val w=n)).card :=
      (word_sum_fiber_total F val X hcap).symm
    _ ≤ ∑ _n ∈ Finset.range (X+1), H.factorial := Finset.sum_le_sum (fun n _ => hsmall n)
    _ = _ := by simp [Nat.mul_comm]

/-- Both critical growth and uniform first-failure bounds follow from the
original shortest payments and the extracted no-progression profile. -/
theorem original_word_growth {S : Set ℕ} (hu : UniqueSSR S)
    (hpos : ∀ s ∈ S, 0 < s) (R : ℕ → Multiset ℕ) (hR : ∀ n, IsShortest S n (R n))
    (p h l : ℕ) (hp : 0 < p) (hl : h+2 ≤ l)
    (hprof : ∀ u t : ℕ, 0 < t → ¬∀ j : ℕ, (R (p*(u+j*t))).card < h+1) :
    ∃ (L : ℕ → ℕ) (CM CL : ℕ),
      (∀ X, (denomPrefix {s | p*s ∈ S} X).card^(h+1) ≤ CM*(X+1)) ∧
      (∀ X, (L X)^l ≤ CL*(X+1)) ∧
      ∀ X b : ℕ, (R (p*b)).card < h+1 →
        ((denomPrefix {s | p*s ∈ S} X).filter (fun s =>
          (R (p*(b+s))).card ≤ (R (p*b)).card)).card ≤ L X := by
  obtain ⟨L,CL,hL,hlinks⟩ := exists_uniform_word_links hu hpos R hR p (h+1) l hp
    (by omega) hprof
  let D := {s | p*s ∈ S}
  let g := fun b : ℕ => (R (p*b)).card
  have hg : g 0 = 0 := by simpa [g] using shortest_zero_card (hR 0)
  obtain ⟨CM,hM⟩ := linear_power_of_normal_bound D g h l CL (by omega) L hL hg
    (fun b a ha => scaled_rank_step R hR p b a ha) hlinks
    (fun n => card_normal_orderedPrefix_le hu R hR p (h+1) n hp)
  exact ⟨L,CM,CL,hM,hL,hlinks⟩

end OMA.CoinWordCount489584


/- Append after NormalWordsSuffix and the original amount-count estimates. -/
namespace OMA.CoinNormalCount489584

open OMA.S_mo_489584 OMA.CoinMaximum489584 OMA.CoinAnalytic489584
open OMA.CoinPermutation489584 OMA.CoinAmountCount489584

/-- All but a controlled number of totals have a pure, square-free shortest
payment of maximal eventual length. Each such total contributes exactly H!
ordered words to the same cumulative count used by the analytic argument. -/
theorem factorial_word_lower {S : Set ℕ} (hu : UniqueSSR S)
    (R : ℕ → Multiset ℕ) (hR : ∀ n, IsShortest S n (R n))
    (p q A N X : ℕ) (hp : 0 < p) (hq : 0 < q)
    (hdiv : ∀ s ∈ S, A ≤ s → p ∣ s)
    (htail : ∀ n ≥ N, (R (p*n)).card ≤ q+1) :
    (q+1).factorial*X ≤ (orderedPrefix {s | p*s ∈ S} (q+1) X).card +
      (q+1).factorial*(N+(A+2)*(A+(denomPrefix {s | p*s ∈ S} X).card+1)^q) := by
  classical
  let V := A+(denomPrefix {s | p*s ∈ S} X).card+1
  let U := Finset.range (X+1)
  let E₀ := Finset.range N
  let E₁ := U.filter (fun n => (R (p*n)).card ≤ q)
  let E₂ := U.filter (fun n => (R (p*n)).card ≤ q+1 ∧
    ∃ s ∈ R (p*n), ¬p ∣ s)
  let E₃ := U.filter (fun n => (R (p*n)).card ≤ q+1 ∧
    ∃ s T, R (p*n) = s ::ₘ s ::ₘ T)
  let E := E₀ ∪ E₁ ∪ E₂ ∪ E₃
  let G := U \ E
  let F := orderedPrefix {s | p*s ∈ S} (q+1) X
  have h₁ : E₁.card ≤ V^q :=
    card_low_amounts p A X q hp hdiv R (fun n => (hR n).1)
  have h₂ : E₂.card ≤ A*V^q :=
    card_mixed_amounts p A X q hp hdiv R (fun n => (hR n).1)
  have h₃ : E₃.card ≤ V^q := by
    have h := card_repeated_amounts p A X (q-1) hp hdiv R (fun n => (hR n).1)
    have he : q-1+2 = q+1 := by omega
    have hf : q-1+1 = q := by omega
    simpa only [he,hf] using h
  have hE : E.card ≤ N+(A+2)*V^q := calc
    E.card ≤ (E₀ ∪ E₁ ∪ E₂).card+E₃.card := Finset.card_union_le _ _
    _ ≤ (E₀ ∪ E₁).card+E₂.card+E₃.card :=
      Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ (E₀.card+E₁.card)+E₂.card+E₃.card :=
      Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
    _ ≤ (N+V^q)+A*V^q+V^q := by
      have h₀ : E₀.card = N := Finset.card_range N
      rw [h₀]
      exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left h₁ N) h₂) h₃
    _ = N+(A+2)*V^q := by ring
  have hgood (n : ℕ) (hn : n ∈ G) :
      (wordFiber S p (q+1) X n).card = (q+1).factorial := by
    obtain ⟨hnU,hnE⟩ := Finset.mem_sdiff.mp hn
    have hnX : n ≤ X := Nat.lt_succ_iff.mp (Finset.mem_range.mp hnU)
    have hnN : N ≤ n := by
      by_contra! hlt
      apply hnE
      exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_range.mpr hlt)))
    have hmax := htail n hnN
    have hnotlow : ¬(R (p*n)).card ≤ q := by
      intro hc
      apply hnE
      exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hnU,hc⟩)))
    have hcard : (R (p*n)).card = q+1 := by omega
    have hpure : ∀ a ∈ R (p*n), p ∣ a := by
      intro a ha
      by_contra hd
      apply hnE
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hnU,hmax,a,ha,hd⟩))
    have hnd : (R (p*n)).Nodup := by
      by_contra hbad
      obtain ⟨a,T,he⟩ := repeated_of_not_nodup (R (p*n)) hbad
      apply hnE
      exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hnU,hmax,a,T,he⟩)
    exact normal_fiber_card_eq hu R hR hp hnX hcard hnd hpure
  have htotal : (∑ n ∈ U, (wordFiber S p (q+1) X n).card) = F.card := by
    apply word_sum_fiber_total F (fun w => ∑ i, w i) X
    intro w hw
    exact (mem_orderedPrefix.mp hw).2
  have hG : (q+1).factorial*G.card ≤ F.card := calc
    _ = ∑ _n ∈ G, (q+1).factorial := by simp [Nat.mul_comm]
    _ = ∑ n ∈ G, (wordFiber S p (q+1) X n).card :=
      Finset.sum_congr rfl (fun n hn => (hgood n hn).symm)
    _ ≤ ∑ n ∈ U, (wordFiber S p (q+1) X n).card :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
        (fun _ _ _ => Nat.zero_le _)
    _ = F.card := htotal
  have hcover : U ⊆ G ∪ E := by
    intro n hn
    by_cases he : n ∈ E
    · exact Finset.mem_union_right _ he
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hn,he⟩)
  have hcard : X+1 ≤ G.card+E.card := by
    calc
      X+1 = U.card := (Finset.card_range _).symm
      _ ≤ (G ∪ E).card := Finset.card_le_card hcover
      _ ≤ G.card+E.card := Finset.card_union_le _ _
  have hcount : X ≤ G.card+(N+(A+2)*V^q) := by omega
  calc
    (q+1).factorial*X ≤ (q+1).factorial*(G.card+(N+(A+2)*V^q)) :=
      Nat.mul_le_mul_left _ hcount
    _ = (q+1).factorial*G.card+(q+1).factorial*(N+(A+2)*V^q) := by ring
    _ ≤ F.card+(q+1).factorial*(N+(A+2)*V^q) := Nat.add_le_add_right hG _

end OMA.CoinNormalCount489584


/- Append after the original-word growth and factorial lower-count theorems. -/
namespace OMA.CoinNormalCount489584

open OMA.S_mo_489584 OMA.CoinMaximum489584 OMA.CoinAnalytic489584
open OMA.CoinWordCount489584 OMA.CoinWordGrowth489584

theorem factorial_word_upper {S : Set ℕ} (hu : UniqueSSR S)
    (R : ℕ → Multiset ℕ) (hR : ∀ n, IsShortest S n (R n))
    (p q X L : ℕ) (hp : 0 < p)
    (hlinks : ∀ b : ℕ, (R (p*b)).card < q+1 →
      ((denomPrefix {s | p*s ∈ S} X).filter (fun a =>
        (R (p*(b+a))).card ≤ (R (p*b)).card)).card ≤ L) :
    (orderedPrefix {s | p*s ∈ S} (q+1) X).card ≤
      (q+1).factorial*(X+1)+(q+1)*L*(denomPrefix {s | p*s ∈ S} X).card^q := by
  classical
  let D := {s | p*s ∈ S}
  let W := orderedPrefix D (q+1) X
  let val := fun w : Fin (q+1) → ℕ => (R (p*∑ i, w i)).card
  let G := W.filter (fun w => val w = q+1)
  let E := W.filter (fun w => val w < q+1)
  have hcover : W ⊆ G ∪ E := by
    intro w hw
    have hS := (mem_orderedPrefix.mp hw).1
    have hrep := scaled_word_isRep (p := p) w hS rfl
    have hc : val w ≤ q+1 := by
      have hlen : (List.ofFn (fun i => p*w i) : Multiset ℕ).card = q+1 := by simp
      exact ((hR _).2 _ hrep).trans hlen.le
    by_cases he : val w = q+1
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw,he⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw,by omega⟩)
  have hG : G.card ≤ (q+1).factorial*(X+1) := card_normal_orderedPrefix_le hu R hR p (q+1) X hp
  have hE : E.card ≤ (q+1)*L*(denomPrefix D X).card^q := by
    simpa only [Nat.succ_sub_one] using
      card_nonoptimal_orderedPrefix R hR p X (q+1) L (q+1) le_rfl hlinks
  exact (Finset.card_le_card hcover).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add hG hE))

private theorem abs_of_finite_word_counts (q A N X M L B : ℕ)
    (hlo : (q+1).factorial*X ≤ B+(q+1).factorial*(N+(A+2)*(A+M+1)^q))
    (hhi : B ≤ (q+1).factorial*(X+1)+(q+1)*L*M^q) :
    |(B:ℝ)-((q+1).factorial:ℝ)*(X:ℝ)| ≤
    ((((q+1).factorial*N+(q+1).factorial)+
      ((q+1).factorial*(A+2)+(q+1))*((A+1)+M)^q*(1+L) : ℕ):ℝ) := by
  let F := (q+1).factorial
  let c₀ := F*N+F
  let c₁ := F*(A+2)+(q+1)
  let K := ((A+1)+M)^q
  let E := c₀+c₁*K*(1+L)
  have hcF : F*(A+2) ≤ c₁ := Nat.le_add_right _ _
  have hcH : q+1 ≤ c₁ := Nat.le_add_left _ _
  have hK : M^q ≤ K := Nat.pow_le_pow_left (Nat.le_add_left _ _) q
  have hle : F*(N+(A+2)*(A+M+1)^q) ≤ E := calc
    _ = F*N+(F*(A+2))*K := by
      rw [show A+M+1=(A+1)+M by omega]
      dsimp only [K]
      ring
    _ ≤ c₀+c₁*K*(1+L) := by
      apply Nat.add_le_add (Nat.le_add_right _ _)
      have hh := Nat.mul_le_mul (Nat.mul_le_mul_right K hcF) (show 1 ≤ 1+L by omega)
      simpa only [Nat.mul_one] using hh
  have hup : F+(q+1)*L*M^q ≤ E := calc
    _ = F+(q+1)*M^q*L := by ring
    _ ≤ c₀+c₁*K*(1+L) := Nat.add_le_add (Nat.le_add_left _ _)
      (Nat.mul_le_mul (Nat.mul_le_mul hcH hK) (by omega))
  have hl : F*X ≤ B+E := hlo.trans (Nat.add_le_add_left hle B)
  have hh : B ≤ F*X+E := calc
    B ≤ F*(X+1)+(q+1)*L*M^q := hhi
    _ = F*X+(F+(q+1)*L*M^q) := by ring
    _ ≤ F*X+E := Nat.add_le_add_left hup _
  have hlr : (F:ℝ)*(X:ℝ) ≤ (B:ℝ)+(E:ℝ) := by exact_mod_cast hl
  have hhr : (B:ℝ) ≤ (F:ℝ)*(X:ℝ)+(E:ℝ) := by exact_mod_cast hh
  change |(B:ℝ)-(F:ℝ)*(X:ℝ)| ≤ (E:ℝ)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- The exact factorial slope of the source's pure ordered words on all
natural prefixes, using the global original shortest-payment family. -/
theorem factorial_word_asymptotic {S : Set ℕ} (hu : UniqueSSR S)
    (hpos : ∀ s ∈ S, 0 < s) (R : ℕ → Multiset ℕ) (hR : ∀ n, IsShortest S n (R n))
    (p q A N : ℕ) (hp : 0 < p) (hq : 0 < q)
    (hdiv : ∀ s ∈ S, A ≤ s → p ∣ s)
    (htail : ∀ n ≥ N, (R (p*n)).card ≤ q+1)
    (hprof : ∀ u t : ℕ, 0 < t → ¬∀ j : ℕ, (R (p*(u+j*t))).card < q+1) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ,
      |((orderedPrefix {s | p*s ∈ S} (q+1) n).card : ℝ) -
        ((q+1).factorial:ℝ)*(n:ℝ)| ≤ C+ε*(n:ℝ) := by
  let D := {s | p*s ∈ S}
  let M := fun n => (denomPrefix D n).card
  let B := fun n => ((orderedPrefix D (q+1) n).card : ℝ)
  let F := (q+1).factorial
  obtain ⟨L,CM,CL,hM,hL,hlinks⟩ := original_word_growth hu hpos R hR p q (q+2) hp le_rfl hprof
  apply affine_error_of_word_sandwich q (q+2) CM CL (A+1) 1
    (F*N+F) (F*(A+2)+(q+1)) le_rfl M L B F hM hL
  intro n
  exact abs_of_finite_word_counts q A N n (M n) (L n) (orderedPrefix D (q+1) n).card
    (factorial_word_lower hu R hR p q A N n hp hq hdiv htail)
    (factorial_word_upper hu R hR p q n (L n) hp (hlinks n))

end OMA.CoinNormalCount489584


namespace OMA.CoinAnalytic489584

/-- Evaluate a finite Laplace sum directly on its cumulative count. The upper
endpoint term is retained, so the formula also applies to a moving cutoff. -/
def weightedPrefix (r : ℝ) (T : ℕ) (B : ℕ → ℝ) : ℝ :=
  (1 - r) * (∑ n ∈ Finset.range T, B n * r ^ n) + B T * r ^ T

theorem weightedPrefix_succ (r : ℝ) (T : ℕ) (B : ℕ → ℝ) :
    weightedPrefix r (T + 1) B =
      weightedPrefix r T B + (B (T + 1) - B T) * r ^ (T + 1) := by
  simp only [weightedPrefix, Finset.sum_range_succ, pow_succ]
  ring

/-- In particular, taking B to be the counts of ordered words of total at
most n recovers their weighted count up to T on the right. -/
theorem weightedPrefix_eq_count_increments (r : ℝ) (T : ℕ) (B : ℕ → ℝ) :
    weightedPrefix r T B =
      B 0 + ∑ n ∈ Finset.range T, (B (n + 1) - B n) * r ^ (n + 1) := by
  induction T with
  | zero => simp [weightedPrefix]
  | succ T ih =>
    rw [weightedPrefix_succ, ih, Finset.sum_range_succ]
    ring

theorem weightedPrefix_affine (r a b : ℝ) (T : ℕ) :
    weightedPrefix r T (fun n => a + b * (n : ℝ)) =
      a + b * ∑ n ∈ Finset.range T, r ^ (n + 1) := by
  induction T with
  | zero => simp [weightedPrefix]
  | succ T ih =>
    rw [weightedPrefix_succ, ih, Finset.sum_range_succ]
    simp only [Nat.cast_succ]
    ring

theorem weightedPrefix_mono {r : ℝ} (h₀ : 0 ≤ r) (h₁ : r ≤ 1)
    (T : ℕ) {B D : ℕ → ℝ} (h : ∀ n ≤ T, B n ≤ D n) :
    weightedPrefix r T B ≤ weightedPrefix r T D := by
  unfold weightedPrefix
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr h₁)
    apply Finset.sum_le_sum
    intro n hn
    exact mul_le_mul_of_nonneg_right (h n (Nat.le_of_lt (Finset.mem_range.mp hn)))
      (pow_nonneg h₀ n)
  · exact mul_le_mul_of_nonneg_right (h T le_rfl) (pow_nonneg h₀ T)

/-- A cumulative error C + ε n incurs at most C plus ε times the elementary
geometric sum. This estimate has no dependence on the cutoff. -/
theorem weightedPrefix_error {r : ℝ} (h₀ : 0 ≤ r) (h₁ : r ≤ 1)
    (T : ℕ) (B : ℕ → ℝ) (c C ε : ℝ)
    (hB : ∀ n ≤ T, |B n - c * (n : ℝ)| ≤ C + ε * (n : ℝ)) :
    |weightedPrefix r T B - c * ∑ n ∈ Finset.range T, r ^ (n + 1)| ≤
      C + ε * ∑ n ∈ Finset.range T, r ^ (n + 1) := by
  have hl := weightedPrefix_mono h₀ h₁ T
    (B := fun n => -C + (c - ε) * (n : ℝ)) (D := B) (by
      intro n hn
      nlinarith only [(abs_le.mp (hB n hn)).1])
  have hu := weightedPrefix_mono h₀ h₁ T
    (B := B) (D := fun n => C + (c + ε) * (n : ℝ)) (by
      intro n hn
      nlinarith only [(abs_le.mp (hB n hn)).2])
  rw [weightedPrefix_affine] at hl hu
  apply abs_le.mpr
  constructor <;> nlinarith only [hl, hu]

end OMA.CoinAnalytic489584

-- Append after FiniteLaplace.lean to compile the cumulative word-count bridge.
namespace OMA.CoinAnalytic489584

theorem weightedPrefix_point (r : ℝ) (v T : ℕ) :
    weightedPrefix r T (fun n => if v ≤ n then 1 else 0) =
      if v ≤ T then r ^ v else 0 := by
  induction T with
  | zero =>
    by_cases hz : v = 0
    · subst v
      simp [weightedPrefix]
    · simp [weightedPrefix, hz]
  | succ T ih =>
    rw [weightedPrefix_succ, ih]
    by_cases h : v ≤ T
    · simp [h, Nat.le_succ_of_le h]
    · by_cases h' : v ≤ T + 1
      · have hv : v = T + 1 := by omega
        subst v
        simp
      · simp [h, h']

theorem weightedPrefix_finset_sum {ι : Type*} (r : ℝ) (T : ℕ) (A : Finset ι)
    (B : ι → ℕ → ℝ) :
    weightedPrefix r T (fun n => ∑ i ∈ A, B i n) =
      ∑ i ∈ A, weightedPrefix r T (B i) := by
  classical
  calc
    _ = (1-r) * (∑ n ∈ Finset.range T, ∑ i ∈ A, B i n * r ^ n) +
          ∑ i ∈ A, B i T * r ^ T := by simp only [weightedPrefix, Finset.sum_mul]
    _ = (1-r) * (∑ i ∈ A, ∑ n ∈ Finset.range T, B i n * r ^ n) +
          ∑ i ∈ A, B i T * r ^ T := by rw [Finset.sum_comm (s := Finset.range T) (t := A)]
    _ = _ := by simp only [weightedPrefix, Finset.mul_sum, Finset.sum_add_distrib]

/-- The prefix counts may count any concrete finite set of words, with no
choice of order or bijection between words and represented values. -/
theorem weightedPrefix_count_finset {ι : Type*} (r : ℝ) (T : ℕ)
    (A : Finset ι) (v : ι → ℕ) :
    weightedPrefix r T (fun n => ((A.filter (fun i => v i ≤ n)).card : ℝ)) =
      ∑ i ∈ A.filter (fun i => v i ≤ T), r ^ v i := by
  classical
  have hcount : (fun n => ((A.filter (fun i => v i ≤ n)).card : ℝ)) =
      (fun n => ∑ i ∈ A, if v i ≤ n then (1 : ℝ) else 0) := by
    funext n
    rw [← Finset.sum_filter]
    simp
  rw [hcount, weightedPrefix_finset_sum]
  simp only [weightedPrefix_point, Finset.sum_filter]

theorem ordered_word_weight_sum (r : ℝ) (A : Finset ℕ) (H : ℕ) :
    (∑ s ∈ A, r ^ s) ^ H =
      ∑ w ∈ Fintype.piFinset (fun _ : Fin H => A), r ^ (∑ i, w i) := by
  classical
  have hprod (w : Fin H → ℕ) (I : Finset (Fin H)) :
      (∏ i ∈ I, r ^ w i) = r ^ (∑ i ∈ I, w i) := by
    induction I using Finset.induction_on with
    | empty => simp
    | insert i I hi ih => simp [hi, ih, pow_add]
  rw [Finset.sum_pow']
  apply Finset.sum_congr rfl
  intro w _
  exact hprod w Finset.univ

end OMA.CoinAnalytic489584

-- Append after FiniteLaplace.lean and HistogramSuffix.lean.
namespace OMA.CoinAnalytic489584

private theorem fixed_window_filter (D : Set ℕ) (H : ℕ) {n T : ℕ} (hn : n ≤ T) :
    ((Fintype.piFinset (fun _ : Fin H => denomPrefix D T)).filter (fun w => ∑ i, w i ≤ n)) =
      orderedPrefix D H n := by
  classical
  ext w
  rw [Finset.mem_filter, Fintype.mem_piFinset, mem_orderedPrefix]
  constructor
  · rintro ⟨h, ht⟩
    exact ⟨fun i => (mem_denomPrefix.mp (h i)).1, ht⟩
  · rintro ⟨h, ht⟩
    refine ⟨fun i => mem_denomPrefix.mpr ⟨h i, ?_⟩, ht⟩
    exact (Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
      (ht.trans hn)

theorem weighted_orderedPrefix (D : Set ℕ) (H T : ℕ) (r : ℝ) :
    weightedPrefix r T (fun n => ((orderedPrefix D H n).card : ℝ)) =
      ∑ w ∈ orderedPrefix D H T, r ^ (∑ i, w i) := by
  classical
  let A := Fintype.piFinset (fun _ : Fin H => denomPrefix D T)
  let v (w : Fin H → ℕ) := ∑ i, w i
  have h (n : ℕ) (hn : n ≤ T) : A.filter (fun w => v w ≤ n) = orderedPrefix D H n :=
    fixed_window_filter D H hn
  have hs : (∑ n ∈ Finset.range T, ((orderedPrefix D H n).card : ℝ) * r ^ n) =
      ∑ n ∈ Finset.range T, ((A.filter (fun i => v i ≤ n)).card : ℝ) * r ^ n := by
    apply Finset.sum_congr rfl
    intro n hn
    rw [h n (Finset.mem_range.mp hn).le]
  calc
    _ = weightedPrefix r T (fun n => ((A.filter (fun i => v i ≤ n)).card : ℝ)) := by
      simp only [weightedPrefix, hs, h T le_rfl]
    _ = ∑ w ∈ A.filter (fun i => v i ≤ T), r^(v w) := weightedPrefix_count_finset r T A v
    _ = _ := by rw [h T le_rfl]

/-- A finite Laplace transform of the single denominations is bounded by the
word transforms at total cutoffs T and H*T, with repetitions allowed. -/
theorem word_laplace_sandwich (D : Set ℕ) (H T : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    weightedPrefix r T (fun n => ((orderedPrefix D H n).card : ℝ)) ≤
      (∑ s ∈ denomPrefix D T, r ^ s) ^ H ∧
    (∑ s ∈ denomPrefix D T, r ^ s) ^ H ≤
      weightedPrefix r (H*T) (fun n => ((orderedPrefix D H n).card : ℝ)) := by
  classical
  rw [ordered_word_weight_sum, weighted_orderedPrefix, weighted_orderedPrefix]
  constructor
  · apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.filter_subset _ _
    · intro w _ _
      exact pow_nonneg hr _
  · apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro w hw
      have hi := Fintype.mem_piFinset.mp hw
      apply mem_orderedPrefix.mpr
      refine ⟨fun i => (mem_denomPrefix.mp (hi i)).1, ?_⟩
      calc
        ∑ i, w i ≤ ∑ _i : Fin H, T := Finset.sum_le_sum (fun i _ => (mem_denomPrefix.mp (hi i)).2)
        _ = H * T := by simp
    · intro w _ _
      exact pow_nonneg hr _

end OMA.CoinAnalytic489584

-- Append to FiniteLaplace.lean.
open Filter
open scoped Topology

namespace OMA.CoinAnalytic489584

/-- A convergent geometric normalization transfers the asymptotic slope of the
cumulative word count to its finite weighted count, with arbitrary cutoffs. -/
theorem tendsto_weightedPrefix_of_affine_error
    (B : ℕ → ℝ) (c : ℝ)
    (hB : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ,
      |B n - c * (n : ℝ)| ≤ C + ε * (n : ℝ))
    (a r : ℕ → ℝ) (T : ℕ → ℕ) (L : ℝ)
    (ha₀ : ∀ N, 0 ≤ a N) (hr₀ : ∀ N, 0 ≤ r N) (hr₁ : ∀ N, r N ≤ 1)
    (ha : Tendsto a atTop (𝓝 0))
    (hG : Tendsto (fun N => a N * ∑ n ∈ Finset.range (T N), r N ^ (n + 1))
      atTop (𝓝 L)) :
    Tendsto (fun N => a N * weightedPrefix (r N) (T N) B) atTop (𝓝 (c * L)) := by
  let G (N : ℕ) : ℝ := ∑ n ∈ Finset.range (T N), r N ^ (n + 1)
  change Tendsto (fun N => a N * G N) atTop (𝓝 L) at hG
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ : ℝ := (ε / 4) / (|L| + 1)
  have hL : 0 < |L| + 1 := by positivity
  have hδ : 0 < δ := div_pos (by linarith) hL
  have hδL : δ * (|L| + 1) = ε / 4 := div_mul_cancel₀ _ hL.ne'
  obtain ⟨C, hC⟩ := hB δ hδ
  have hsmall : Tendsto (fun N => C * a N) atTop (𝓝 (C * 0)) :=
    tendsto_const_nhds.mul ha
  have hCsmall : ∀ᶠ N in atTop, C * a N < ε / 4 :=
    (tendsto_order.mp hsmall).2 _ (by linarith)
  have hbounded : ∀ᶠ N in atTop, a N * G N < |L| + 1 :=
    (tendsto_order.mp hG).2 _ (by linarith [le_abs_self L])
  have hmain : Tendsto (fun N => c * (a N * G N)) atTop (𝓝 (c * L)) :=
    tendsto_const_nhds.mul hG
  have hclose := (Metric.tendsto_nhds.mp hmain) (ε / 2) (by linarith)
  filter_upwards [hCsmall, hbounded, hclose] with N hCs hVs hnear
  have h1 := weightedPrefix_error (hr₀ N) (hr₁ N) (T N) B c C δ
    (fun n _ => hC n)
  change |weightedPrefix (r N) (T N) B - c * G N| ≤ C + δ * G N at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (ha₀ N)
  have hdiff :
      |a N * weightedPrefix (r N) (T N) B - c * (a N * G N)| ≤
        C * a N + δ * (a N * G N) := by
    rw [show a N * weightedPrefix (r N) (T N) B - c * (a N * G N) =
      a N * (weightedPrefix (r N) (T N) B - c * G N) by ring,
      abs_mul, abs_of_nonneg (ha₀ N)]
    nlinarith only [h2]
  have herr := mul_lt_mul_of_pos_left hVs hδ
  rw [hδL] at herr
  rw [Real.dist_eq] at hnear ⊢
  exact lt_of_le_of_lt
    (abs_sub_le (a N * weightedPrefix (r N) (T N) B) (c * (a N * G N)) (c * L))
    (by linarith)

end OMA.CoinAnalytic489584


open Filter
open scoped Topology

namespace OMA.CoinAnalytic489584

private theorem exp_neg_sandwich {x : ℝ} (hx : 0 ≤ x) :
    x / (1 + x) ≤ 1 - Real.exp (-x) ∧ 1 - Real.exp (-x) ≤ x := by
  have hpos : 0 < 1 + x := by linarith
  have hre : Real.exp (-x) ≤ 1 / (1 + x) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le hpos (by linarith only [Real.add_one_le_exp x])
  constructor
  · calc
      x / (1 + x) = 1 - 1 / (1 + x) := by
        field_simp
        ring
      _ ≤ _ := by linarith only [hre]
  · linarith only [Real.add_one_le_exp (-x)]

theorem tendsto_scale_exp_defect {j : ℝ} (hj : 0 < j) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) * (1 - Real.exp (-(j / (n + 1)))))
      atTop (𝓝 j) := by
  have hx : Tendsto (fun n : ℕ => j / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul j
  have hlow : Tendsto (fun n : ℕ => j / (1 + j / ((n : ℝ) + 1))) atTop (𝓝 j) := by
    have hu : Tendsto (fun n : ℕ => 1 + j / ((n : ℝ) + 1)) atTop (𝓝 (1 + (0 : ℝ))) :=
      tendsto_const_nhds.add hx
    simpa [Pi.div_def] using (tendsto_const_nhds (x := j)).div hu (by norm_num)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
  · intro n
    have hw : 0 < (n : ℝ) + 1 := by positivity
    have hl := (exp_neg_sandwich (div_nonneg hj.le hw.le)).1
    calc
      _ = ((n : ℝ) + 1) * ((j / (n + 1)) / (1 + j / (n + 1))) := by
        rw [← mul_div_assoc]
        congr 1
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hl hw.le
  · intro n
    have hw : 0 < (n : ℝ) + 1 := by positivity
    calc
      _ ≤ ((n : ℝ) + 1) * (j / (n + 1)) :=
        mul_le_mul_of_nonneg_left (exp_neg_sandwich (div_nonneg hj.le hw.le)).2 hw.le
      _ = _ := by field_simp

theorem tendsto_exp_quadratic_power {j : ℝ} (hj : 0 < j) {h : ℕ} (hh : 0 < h) :
    Tendsto (fun n : ℕ => Real.exp (-(j / ((n : ℝ) + 1))) ^ (h * (n+1)^2))
      atTop (𝓝 0) := by
  let b : ℝ := Real.exp (-(j * (h : ℝ)))
  have hb₀ : 0 ≤ b := (Real.exp_pos _).le
  have hb₁ : b < 1 := by
    apply Real.exp_lt_one_iff.mpr
    exact neg_neg_of_pos (mul_pos hj (by exact_mod_cast hh))
  have hb := tendsto_pow_atTop_nhds_zero_of_lt_one hb₀ hb₁
  have hb' : Tendsto (fun n : ℕ => b ^ (n+1)) atTop (𝓝 0) := by
    simpa [pow_succ] using hb.mul_const b
  convert hb' using 1
  funext n
  dsimp [b]
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
  congr 1
  push_cast
  have hw : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp

private theorem geom_scale_identity (w r : ℝ) (hw : w ≠ 0) (hr : r < 1) (T : ℕ) :
    (1 / w) * (∑ n ∈ Finset.range T, r^(n+1)) =
      (r * (1-r^T)) / (w * (1-r)) := by
  have hd : 1-r ≠ 0 := (sub_pos.mpr hr).ne'
  have hg : (∑ n ∈ Finset.range T, r^(n+1)) = r * (∑ n ∈ Finset.range T, r^n) := by
    simp only [pow_succ, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  rw [hg, ← geom_sum_mul_neg r T]
  field_simp

/-- The normalization used by Abel summation at both cutoffs W² and H W². -/
theorem tendsto_scaled_geom_quadratic {j : ℝ} (hj : 0 < j) {h : ℕ} (hh : 0 < h) :
    Tendsto (fun n : ℕ => (1 / ((n : ℝ)+1)) *
      ∑ i ∈ Finset.range (h*(n+1)^2), Real.exp (-(j / ((n : ℝ)+1)))^(i+1))
      atTop (𝓝 (1 / j)) := by
  have hx : Tendsto (fun n : ℕ => -(j / ((n : ℝ)+1))) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul j).neg
  have hr : Tendsto (fun n : ℕ => Real.exp (-(j / ((n : ℝ)+1)))) atTop (𝓝 1) := by
    simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp hx
  have hnum : Tendsto (fun n : ℕ => Real.exp (-(j / ((n : ℝ)+1))) *
      (1 - Real.exp (-(j / ((n : ℝ)+1)))^(h*(n+1)^2))) atTop (𝓝 (1*(1-0) : ℝ)) :=
    hr.mul (tendsto_const_nhds.sub (tendsto_exp_quadratic_power hj hh))
  have hquot := hnum.div (tendsto_scale_exp_defect hj) hj.ne'
  have heq (n : ℕ) := geom_scale_identity ((n : ℝ)+1) (Real.exp (-(j / ((n : ℝ)+1))))
    (by positivity) (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (div_pos hj (by positivity)))) (h*(n+1)^2)
  simp_rw [heq]
  simpa [Pi.div_def] using hquot

end OMA.CoinAnalytic489584

-- Append after FiniteLaplace, HistogramSuffix, WordSandwichSuffix,
-- AbelLimitSuffix, and GeometricScale (omit the repeated Mathlib imports).
open Filter
open scoped Topology

namespace OMA.CoinAnalytic489584

/-- The asymptotic slope of the actual cumulative H-word count determines
each exponential moment of the rescaled, finite set of denominations. -/
theorem tendsto_denomination_moment (D : Set ℕ) {H : ℕ} (hH : 0 < H)
    (c : ℝ) (hB : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ,
      |((orderedPrefix D H n).card : ℝ) - c * (n : ℝ)| ≤ C + ε * (n : ℝ))
    {j : ℝ} (hj : 0 < j) :
    Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) ^ (H⁻¹ : ℝ) *
      ∑ s ∈ denomPrefix D ((n+1)^2), Real.exp (-(j / ((n : ℝ)+1))) ^ s)
      atTop (𝓝 ((c * (1 / j)) ^ (H⁻¹ : ℝ))) := by
  let a (n : ℕ) : ℝ := 1 / ((n : ℝ)+1)
  let r (n : ℕ) : ℝ := Real.exp (-(j / ((n : ℝ)+1)))
  let B (n : ℕ) : ℝ := (orderedPrefix D H n).card
  let F (n : ℕ) : ℝ := ∑ s ∈ denomPrefix D ((n+1)^2), r n ^ s
  have ha (n : ℕ) : 0 ≤ a n := by dsimp [a]; positivity
  have hr (n : ℕ) : 0 ≤ r n := (Real.exp_pos _).le
  have hr' (n : ℕ) : r n ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hf (n : ℕ) : 0 ≤ F n := Finset.sum_nonneg (fun s _ => pow_nonneg (hr _) s)
  have hcut {h : ℕ} (hh : 0 < h) :
      Tendsto (fun n : ℕ => a n * weightedPrefix (r n) (h*(n+1)^2) B)
        atTop (𝓝 (c * (1 / j))) :=
    tendsto_weightedPrefix_of_affine_error B c hB a r (fun n => h*(n+1)^2)
      (1 / j) ha hr hr' tendsto_one_div_add_atTop_nhds_zero_nat (tendsto_scaled_geom_quadratic hj hh)
  have hlo : Tendsto (fun n : ℕ => a n * weightedPrefix (r n) ((n+1)^2) B)
      atTop (𝓝 (c * (1 / j))) := by
    simpa only [one_mul] using hcut (h := 1) (by decide)
  have hs (n : ℕ) := word_laplace_sandwich D H ((n+1)^2) (hr n)
  have hpow : Tendsto (fun n : ℕ => a n * F n ^ H) atTop (𝓝 (c * (1 / j))) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hlo (hcut hH)
      (fun n => mul_le_mul_of_nonneg_left (hs n).1 (ha n))
      (fun n => mul_le_mul_of_nonneg_left (hs n).2 (ha n))
  have he (n : ℕ) : (a n * F n ^ H) ^ (H⁻¹ : ℝ) = (a n) ^ (H⁻¹ : ℝ) * F n := by
    rw [Real.mul_rpow (ha n) (pow_nonneg (hf n) H), Real.pow_rpow_inv_natCast (hf n) hH.ne']
  have ht := hpow.rpow_const (p := (H⁻¹ : ℝ)) (Or.inr (by positivity))
  simpa only [he] using ht

/-- The same limit in the variables of the polynomial test: each kth
monomial supplies the exponential rate k+1. -/
theorem tendsto_denomination_monomial (D : Set ℕ) {H : ℕ} (hH : 0 < H)
    (c : ℝ) (hB : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ,
      |((orderedPrefix D H n).card : ℝ) - c * (n : ℝ)| ≤ C + ε * (n : ℝ)) (k : ℕ) :
    Tendsto (fun n : ℕ => ∑ s ∈ denomPrefix D ((n+1)^2),
      ((1 / ((n : ℝ) + 1)) ^ (H⁻¹ : ℝ) * Real.exp (-((s : ℝ) / (n+1)))) *
        Real.exp (-((s : ℝ) / (n+1))) ^ k)
      atTop (𝓝 ((c * (1 / ((k : ℝ)+1))) ^ (H⁻¹ : ℝ))) := by
  have ht := tendsto_denomination_moment D hH c hB (j := (k : ℝ)+1) (by positivity)
  have he (n s : ℕ) : Real.exp (-((s : ℝ) / (n+1))) *
      Real.exp (-((s : ℝ) / (n+1))) ^ k = Real.exp (-(((k : ℝ)+1) / (n+1))) ^ s := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  convert ht using 1
  funext n
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [mul_assoc, he]

end OMA.CoinAnalytic489584


namespace OMA.CoinAnalytic489584

/-- A trapezoid on [l,h] with a flat top on [a,b]. -/
noncomputable def momentWindow (l a b h x : ℝ) : ℝ :=
  max 0 (min 1 (min ((x - l) / (a - l)) ((h - x) / (h - b))))

theorem momentWindow_continuous (l a b h : ℝ) :
    Continuous (momentWindow l a b h) := by
  unfold momentWindow
  fun_prop

theorem momentWindow_bounds (l a b h x : ℝ) :
    0 ≤ momentWindow l a b h x ∧ momentWindow l a b h x ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem momentWindow_zero {l a b h x : ℝ} (hla : l < a) (hbh : b < h)
    (hx : x ≤ l ∨ h ≤ x) : momentWindow l a b h x = 0 := by
  unfold momentWindow
  apply max_eq_left
  apply le_trans (min_le_right _ _)
  rcases hx with hx | hx
  · exact le_trans (min_le_left _ _)
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_nonneg.mpr hla.le))
  · exact le_trans (min_le_right _ _)
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_nonneg.mpr hbh.le))

theorem momentWindow_one {l a b h x : ℝ} (hla : l < a) (hbh : b < h)
    (hax : a ≤ x) (hxb : x ≤ b) : momentWindow l a b h x = 1 := by
  have h₁ : 1 ≤ (x - l) / (a - l) :=
    (le_div_iff₀ (sub_pos.mpr hla)).mpr (by linarith)
  have h₂ : 1 ≤ (h - x) / (h - b) :=
    (le_div_iff₀ (sub_pos.mpr hbh)).mpr (by linarith)
  rw [momentWindow, min_eq_left (le_min h₁ h₂), max_eq_right zero_le_one]

/-- The polynomial is nonpositive outside the cell, at most one everywhere
on the unit interval, and within 2ε of one on the central plateau. -/
theorem exists_moment_window_minorant {l a b h ε : ℝ} (hla : l < a)
    (hbh : b < h) (hε : 0 < ε) :
    ∃ P : Polynomial ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      (-2 * ε ≤ P.eval x ∧ P.eval x ≤ 1) ∧
      ((x ≤ l ∨ h ≤ x) → P.eval x ≤ 0) ∧
      ((a ≤ x ∧ x ≤ b) → 1 - 2 * ε ≤ P.eval x) := by
  obtain ⟨Q, hQ⟩ := exists_polynomial_near_of_continuousOn 0 1
    (momentWindow l a b h) (momentWindow_continuous l a b h).continuousOn ε hε
  refine ⟨Q - Polynomial.C ε, ?_⟩
  intro x hx
  have h₁ := (abs_lt.mp (hQ x hx)).1
  have h₂ := (abs_lt.mp (hQ x hx)).2
  have hb := momentWindow_bounds l a b h x
  simp only [Polynomial.eval_sub, Polynomial.eval_C]
  refine ⟨⟨by linarith [hb.1], by linarith [hb.2]⟩, ?_, ?_⟩
  · intro ho
    rw [momentWindow_zero hla hbh ho] at h₂
    linarith
  · intro hi
    rw [momentWindow_one hla hbh hi.1 hi.2] at h₁
    linarith

end OMA.CoinAnalytic489584


open MeasureTheory Filter
open scoped Topology

namespace OMA.CoinAnalytic489584

theorem finite_polynomial_moment {ι : Type*} (A : Finset ι) (w z : ι → ℝ)
    (P : Polynomial ℝ) :
    (∑ i ∈ A, w i * P.eval (z i)) =
      ∑ k ∈ P.support, P.coeff k * (∑ i ∈ A, w i * z i ^ k) := by
  classical
  calc
    _ = ∑ i ∈ A, ∑ k ∈ P.support, w i * (P.coeff k * z i ^ k) := by
      simp only [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.mul_sum]
    _ = ∑ k ∈ P.support, ∑ i ∈ A, w i * (P.coeff k * z i ^ k) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring

/-- The unit-interval coordinate is exp(-t). Its kth monomial therefore
multiplies the Gamma weight's exponential rate by k+1. -/
theorem reference_monomial_moment {α : ℝ} (hα : 0 < α) (k : ℕ) :
    (∫ t : ℝ in Set.Ioi 0, t ^ (α - 1) * Real.exp (-t) * Real.exp (-t) ^ k) =
      (1 / ((k : ℝ) + 1)) ^ α * Real.Gamma α := by
  have he (t : ℝ) : t ^ (α - 1) * Real.exp (-t) * Real.exp (-t) ^ k =
      t ^ (α - 1) * Real.exp (-(((k : ℝ) + 1) * t)) := by
    rw [mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 2
    ring
  simp_rw [he]
  exact Real.integral_rpow_mul_exp_neg_mul_Ioi hα (by positivity)

theorem reference_monomial_integrable {α : ℝ} (hα : 0 < α) (k : ℕ) :
    IntegrableOn (fun t : ℝ => t ^ (α - 1) * Real.exp (-t) * Real.exp (-t) ^ k)
      (Set.Ioi 0) := by
  by_contra hn
  have hz := integral_undef hn
  rw [reference_monomial_moment hα k] at hz
  have hpos := mul_pos (Real.rpow_pos_of_pos (by positivity : 0 < 1 / ((k : ℝ) + 1)) α)
    (Real.Gamma_pos_of_pos hα)
  exact hpos.ne' hz

/-- A finitely supported polynomial requires only its finitely many scalar
monomial limits. -/
theorem tendsto_finite_polynomial_moment {ι : Type*}
    (A : ℕ → Finset ι) (w z : ℕ → ι → ℝ) (m : ℕ → ℝ) (P : Polynomial ℝ)
    (hm : ∀ k, Tendsto (fun N => ∑ i ∈ A N, w N i * z N i ^ k)
      atTop (𝓝 (m k))) :
    Tendsto (fun N => ∑ i ∈ A N, w N i * P.eval (z N i)) atTop
      (𝓝 (∑ k ∈ P.support, P.coeff k * m k)) := by
  simp_rw [finite_polynomial_moment]
  exact tendsto_finsetSum _ (fun k _ => tendsto_const_nhds.mul (hm k))

end OMA.CoinAnalytic489584

-- Append to the frozen AnalyticCore.
open MeasureTheory Filter
open scoped Topology

namespace OMA.CoinAnalytic489584

noncomputable def gammaWeight (α t : ℝ) : ℝ := t^(α-1) * Real.exp (-t)
noncomputable def gammaTest (α : ℝ) (P : Polynomial ℝ) (t : ℝ) : ℝ :=
  gammaWeight α t * P.eval (Real.exp (-t))

private theorem gammaTest_expand (α : ℝ) (P : Polynomial ℝ) (t : ℝ) :
    gammaTest α P t = ∑ k ∈ P.support, P.coeff k *
      (t^(α-1) * Real.exp (-t) * Real.exp (-t)^k) := by
  rw [gammaTest, Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  dsimp [gammaWeight]
  ring

theorem gammaTest_integrable {α : ℝ} (hα : 0 < α) (P : Polynomial ℝ) :
    IntegrableOn (gammaTest α P) (Set.Ioi 0) := by
  change Integrable (fun t => gammaTest α P t) (volume.restrict (Set.Ioi 0))
  simp_rw [gammaTest_expand]
  exact integrable_finsetSum _ (fun k _ => (reference_monomial_integrable hα k).const_mul _)

theorem gammaTest_integral {α : ℝ} (hα : 0 < α) (P : Polynomial ℝ) :
    (∫ t in Set.Ioi 0, gammaTest α P t) = ∑ k ∈ P.support, P.coeff k *
      ((1 / ((k : ℝ)+1))^α * Real.Gamma α) := by
  simp_rw [gammaTest_expand]
  rw [integral_finsetSum _ (fun k _ => (reference_monomial_integrable hα k).const_mul _)]
  simp_rw [integral_const_mul, reference_monomial_moment hα]

theorem tendsto_denomination_test (D : Set ℕ) {H : ℕ} (hH : 0 < H) {c : ℝ} (hc : 0 < c)
    (hB : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ,
      |((orderedPrefix D H n).card : ℝ) - c * (n : ℝ)| ≤ C + ε * (n : ℝ)) (P : Polynomial ℝ) :
    Tendsto (fun n : ℕ => ∑ s ∈ denomPrefix D ((n+1)^2),
      ((1 / ((n : ℝ)+1))^(H⁻¹ : ℝ) * Real.exp (-((s : ℝ) / (n+1)))) *
        P.eval (Real.exp (-((s : ℝ) / (n+1)))))
      atTop (𝓝 ((c^(H⁻¹ : ℝ) / Real.Gamma (H⁻¹ : ℝ)) *
        ∫ t in Set.Ioi 0, gammaTest (H⁻¹ : ℝ) P t)) := by
  let α : ℝ := (H : ℝ)⁻¹
  have hα : 0 < α := by dsimp [α]; positivity
  have hΓ : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  have he : (∑ k ∈ P.support, P.coeff k * ((c * (1 / ((k : ℝ)+1)))^α)) =
      c^α / Real.Gamma α * ∫ t in Set.Ioi 0, gammaTest α P t := by
    rw [gammaTest_integral hα, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Real.mul_rpow hc.le (by positivity)]
    field_simp
  rw [← he]
  exact tendsto_finite_polynomial_moment _ _ _ _ P (tendsto_denomination_monomial D hH c hB)

private theorem integral_lower_on_interval (f : ℝ → ℝ) (hf : IntegrableOn f (Set.Ioi 0))
    {u v m : ℝ} (hu : 0 < u) (huv : u ≤ v) (hm : 0 ≤ m)
    (hpos : ∀ t ∈ Set.Ioi 0, 0 ≤ f t) (hlow : ∀ t ∈ Set.Icc u v, m ≤ f t) :
    (v-u)*m ≤ ∫ t in Set.Ioi 0, f t := by
  have hs : Set.Icc u v ⊆ Set.Ioi 0 := fun t ht => hu.trans_le ht.1
  have hleft := setIntegral_mono_of_nonneg (μ := volume)
    (fun (_ : ℝ) (_ : _ ∈ Set.Icc u v) => hm) hlow (hf.mono_set hs)
  have hright := setIntegral_mono_set hf
    ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ hpos))
    (s := Set.Icc u v) (ae_of_all _ (fun _ ht => hs ht))
  rw [setIntegral_const, Real.volume_real_Icc_of_le huv, smul_eq_mul] at hleft
  exact hleft.trans hright

/-- The central interval contributes one half of its minimum density.
The polynomial may dip below zero by at most b outside it. -/
theorem gammaTest_lower {α a b : ℝ} (hα : 0 < α) (hα' : α ≤ 1)
    (ha : 1 ≤ a) (P : Polynomial ℝ)
    (hpos : ∀ t ∈ Set.Ioi 0, -b ≤ P.eval (Real.exp (-t)))
    (hcore : ∀ t ∈ Set.Icc (a+1/4) (a+3/4), 1-b ≤ P.eval (Real.exp (-t))) :
    (1/2 : ℝ) * ((a+1)^(α-1) * Real.exp (-(a+1))) - b * Real.Gamma α ≤
      ∫ t in Set.Ioi 0, gammaTest α P t := by
  let m : ℝ := (a+1)^(α-1) * Real.exp (-(a+1))
  let J : Polynomial ℝ := P + Polynomial.C b
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have hpos' (t : ℝ) (ht : t ∈ Set.Ioi 0) : 0 ≤ gammaTest α J t := by
    rw [gammaTest, show J.eval (Real.exp (-t)) = P.eval (Real.exp (-t)) + b by simp [J]]
    have hg : 0 ≤ gammaWeight α t := mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le
    exact mul_nonneg hg (by linarith only [hpos t ht])
  have hlow (t : ℝ) (ht : t ∈ Set.Icc (a+1/4) (a+3/4)) : m ≤ gammaTest α J t := by
    have ht₀ : 0 < t := by linarith only [ha, ht.1]
    have ht₁ : t ≤ a+1 := by linarith only [ht.2]
    have hg : m ≤ gammaWeight α t :=
      mul_le_mul (Real.rpow_le_rpow_of_nonpos ht₀ ht₁ (sub_nonpos.mpr hα'))
        (Real.exp_le_exp.mpr (neg_le_neg ht₁)) (Real.exp_pos _).le
        (Real.rpow_nonneg ht₀.le _)
    have he : 1 ≤ J.eval (Real.exp (-t)) := by
      simp only [J, Polynomial.eval_add, Polynomial.eval_C]
      linarith only [hcore t ht]
    exact hg.trans (le_mul_of_one_le_right (hm.trans hg) he)
  have hb := integral_lower_on_interval (gammaTest α J) (gammaTest_integrable hα J)
    (by linarith : 0 < a+1/4) (by linarith : a+1/4 ≤ a+3/4) hm hpos' hlow
  have hg : IntegrableOn (gammaWeight α) (Set.Ioi 0) := by
    change IntegrableOn (fun t : ℝ => t^(α-1) * Real.exp (-t)) (Set.Ioi 0)
    simpa using reference_monomial_integrable hα 0
  have hgi : (∫ t in Set.Ioi 0, gammaWeight α t) = Real.Gamma α := by
    simpa [gammaWeight] using reference_monomial_moment hα 0
  have he (t : ℝ) : gammaTest α J t = gammaTest α P t + b * gammaWeight α t := by
    simp only [gammaTest, J, Polynomial.eval_add, Polynomial.eval_C]
    ring
  simp_rw [he] at hb
  rw [integral_add (gammaTest_integrable hα P) (hg.const_mul b), integral_const_mul, hgi] at hb
  dsimp [m] at hb
  linarith only [hb]

end OMA.CoinAnalytic489584

-- Append after ReferenceBoundSuffix.
open MeasureTheory Filter
open scoped Topology

namespace OMA.CoinAnalytic489584

noncomputable def denomCell (D : Set ℕ) (a W : ℕ) : Finset ℕ :=
  (denomPrefix D ((a+1)*W)).filter (fun s => a*W < s)

theorem mem_denomCell {D : Set ℕ} {a W s : ℕ} :
    s ∈ denomCell D a W ↔ s ∈ D ∧ a*W < s ∧ s ≤ (a+1)*W := by
  simp only [denomCell, Finset.mem_filter, mem_denomPrefix]
  tauto

private theorem test_le_cell (D : Set ℕ) (a n : ℕ) (α : ℝ) (P : Polynomial ℝ)
    (hupper : ∀ z ∈ Set.Icc (0 : ℝ) 1, P.eval z ≤ 1)
    (hoff : ∀ z ∈ Set.Icc (0 : ℝ) 1,
      (z ≤ Real.exp (-((a : ℝ) + 1)) ∨ Real.exp (-(a : ℝ)) ≤ z) → P.eval z ≤ 0) :
    (∑ s ∈ denomPrefix D ((n+1)^2),
      ((1 / ((n : ℝ)+1))^α * Real.exp (-((s : ℝ) / (n+1)))) *
        P.eval (Real.exp (-((s : ℝ) / (n+1))))) ≤
      ((1 / ((n : ℝ)+1))^α * Real.exp (-(a : ℝ))) * (denomCell D a (n+1)).card := by
  classical
  let A := denomPrefix D ((n+1)^2)
  let C := denomCell D a (n+1)
  let v : ℝ := (1 / ((n : ℝ)+1))^α
  let z (s : ℕ) : ℝ := Real.exp (-((s : ℝ) / (n+1)))
  have hw : 0 < (n : ℝ) + 1 := by positivity
  have hv : 0 ≤ v := Real.rpow_nonneg (by positivity) _
  have hunit (s : ℕ) : z s ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))⟩
  change (∑ s ∈ A, v * z s * P.eval (z s)) ≤ (v * Real.exp (-(a : ℝ))) * C.card
  calc
    _ ≤ ∑ s ∈ A, if s ∈ C then v * Real.exp (-(a : ℝ)) else 0 := by
      apply Finset.sum_le_sum
      intro s hs
      by_cases hc : s ∈ C
      · rw [if_pos hc]
        have hl : (a : ℝ)*((n : ℝ)+1) ≤ s := by
          exact_mod_cast (mem_denomCell.mp hc).2.1.le
        have hz := Real.exp_le_exp.mpr (neg_le_neg ((le_div_iff₀ hw).mpr hl))
        exact (mul_le_of_le_one_right (mul_nonneg hv (hunit s).1) (hupper _ (hunit s))).trans
          (mul_le_mul_of_nonneg_left hz hv)
      · rw [if_neg hc]
        have hd := (mem_denomPrefix.mp hs).1
        have ho : z s ≤ Real.exp (-((a : ℝ)+1)) ∨ Real.exp (-(a : ℝ)) ≤ z s := by
          by_cases hlow : a*(n+1) < s
          · have hu : (a+1)*(n+1) < s := by
              by_contra! hn
              exact hc (mem_denomCell.mpr ⟨hd, hlow, hn⟩)
            have hur : ((a : ℝ)+1)*((n : ℝ)+1) ≤ s := by exact_mod_cast hu.le
            exact Or.inl (Real.exp_le_exp.mpr (neg_le_neg ((le_div_iff₀ hw).mpr hur)))
          · have hlr : (s : ℝ) ≤ (a : ℝ)*((n : ℝ)+1) := by exact_mod_cast (Nat.le_of_not_gt hlow)
            exact Or.inr (Real.exp_le_exp.mpr (neg_le_neg ((div_le_iff₀ hw).mpr hlr)))
        exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hv (hunit s).1) (hoff _ (hunit s) ho)
    _ = ∑ _s ∈ A.filter (· ∈ C), v * Real.exp (-(a : ℝ)) := by rw [Finset.sum_filter]
    _ ≤ ∑ _s ∈ C, v * Real.exp (-(a : ℝ)) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro s hs
        exact (Finset.mem_filter.mp hs).2
      · intro _ _ _
        exact mul_nonneg hv (Real.exp_pos _).le
    _ = _ := by simp [mul_comm]

/-- A single positive constant is valid for every fixed cell. Only the
eventual threshold depends on its index. -/
theorem eventual_denomCell_lower (D : Set ℕ) {H : ℕ} (hH : 0 < H)
    {c : ℝ} (hc : 0 < c)
    (hB : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ,
      |((orderedPrefix D H n).card : ℝ) - c * (n : ℝ)| ≤ C + ε * (n : ℝ)) :
    ∃ K : ℝ, 0 < K ∧ ∀ a : ℕ, 1 ≤ a → ∀ᶠ n : ℕ in atTop,
      K * ((n : ℝ)+1)^(H⁻¹ : ℝ) * ((a : ℝ)+1)^((H⁻¹ : ℝ)-1) ≤
        (denomCell D a (n+1)).card := by
  let α : ℝ := (H : ℝ)⁻¹
  have hα : 0 < α := by dsimp [α]; positivity
  have hH' : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hα' : α ≤ 1 := by
    dsimp [α]
    rw [← one_div]
    exact (div_le_one (by positivity)).mpr hH'
  let κ := c^α / Real.Gamma α
  have hΓ := Real.Gamma_pos_of_pos hα
  have hκ : 0 < κ := div_pos (Real.rpow_pos_of_pos hc α) hΓ
  refine ⟨κ / (8 * Real.exp 1), by positivity, ?_⟩
  intro a ha
  let b : ℝ := a
  have hb : 1 ≤ b := by
    change (1 : ℝ) ≤ (a : ℝ)
    exact_mod_cast ha
  let M := (b+1)^(α-1) * Real.exp (-(b+1))
  have hM : 0 < M := by dsimp [M]; positivity
  let δ := M / (8 * Real.Gamma α)
  have hδ : 0 < δ := div_pos hM (by positivity)
  obtain ⟨P, hp⟩ := exists_moment_window_minorant
    (l := Real.exp (-(b+1))) (a := Real.exp (-(b+3/4))) (b := Real.exp (-(b+1/4)))
    (h := Real.exp (-b)) (Real.exp_lt_exp.mpr (by linarith)) (Real.exp_lt_exp.mpr (by linarith)) hδ
  have hunit (t : ℝ) (ht : 0 ≤ t) : Real.exp (-t) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)⟩
  have hlow := gammaTest_lower hα hα' hb P (b := 2*δ) (fun t ht => by
    have hw := (hp _ (hunit t ht.le)).1.1
    linarith only [hw]) (fun t ht => by
    have ht' : 0 ≤ t := by linarith only [hb, ht.1]
    have hz := (hp _ (hunit t ht')).2.2
      ⟨Real.exp_le_exp.mpr (neg_le_neg ht.2), Real.exp_le_exp.mpr (neg_le_neg ht.1)⟩
    exact hz)
  have hcost : (2*δ)*Real.Gamma α = M/4 := by
    dsimp [δ]
    field_simp
    <;> ring
  change (1/2 : ℝ) * M - (2*δ)*Real.Gamma α ≤ _ at hlow
  rw [hcost] at hlow
  have hpint : M/4 ≤ ∫ t in Set.Ioi 0, gammaTest α P t := by linarith only [hlow]
  have hlim := tendsto_denomination_test D hH hc hB P
  have hlt : κ*M/8 < κ * ∫ t in Set.Ioi 0, gammaTest α P t := by
    have h := mul_le_mul_of_nonneg_left hpint hκ.le
    nlinarith only [h, mul_pos hκ hM]
  have hf := (tendsto_order.mp hlim).1 _ hlt
  filter_upwards [hf] with n hn
  have hu := test_le_cell D a n α P (fun z hz => (hp z hz).1.2) (fun z hz => (hp z hz).2.1)
  have hrow := hn.le.trans hu
  let W : ℝ := (n : ℝ) + 1
  have hW : 0 < W := by dsimp [W]; positivity
  have hcancel : (1/W)^α * W^α = 1 := by
    rw [← Real.mul_rpow (by positivity : 0 ≤ 1/W) hW.le, one_div_mul_cancel hW.ne', Real.one_rpow]
  have he : Real.exp (-(b+1)) = Real.exp (-b) / Real.exp 1 := by
    rw [← Real.exp_sub]
    congr 1
    ring
  have hmul : 0 ≤ W^α / Real.exp (-b) := by positivity
  change κ/(8 * Real.exp 1) * W^α * (b+1)^(α-1) ≤ ((denomCell D a (n+1)).card : ℝ)
  calc
    _ = (κ*M/8) * (W^α / Real.exp (-b)) := by
      dsimp [M]
      rw [he]
      field_simp
      <;> ring
    _ ≤ (((1/W)^α * Real.exp (-b)) * (denomCell D a (n+1)).card) * (W^α / Real.exp (-b)) :=
      mul_le_mul_of_nonneg_right hrow hmul
    _ = _ := by
      rw [show (((1/W)^α * Real.exp (-b)) * (denomCell D a (n+1)).card) *
          (W^α / Real.exp (-b)) =
          ((1/W)^α * W^α) * (denomCell D a (n+1)).card *
          (Real.exp (-b) / Real.exp (-b)) by ring,
        hcancel, div_self (Real.exp_ne_zero _)]
      ring

end OMA.CoinAnalytic489584

-- Append after CellBoundSuffix.
open Filter
open scoped Topology

namespace OMA.CoinAnalytic489584

noncomputable def denomBand (D : Set ℕ) (r W : ℕ) : Finset ℕ :=
  (denomPrefix D (2*r*W)).filter (fun s => r*W < s)

theorem mem_denomBand {D : Set ℕ} {r W s : ℕ} :
    s ∈ denomBand D r W ↔ s ∈ D ∧ r*W < s ∧ s ≤ 2*r*W := by
  simp only [denomBand, Finset.mem_filter, mem_denomPrefix]
  tauto

/-- Finite count of the r adjacent width-W cells inside (rW,2rW]. -/
theorem sum_cells_le_band (D : Set ℕ) (r W : ℕ) :
    (∑ a ∈ Finset.Ico r (2*r), (denomCell D a W).card) ≤ (denomBand D r W).card := by
  classical
  rw [← Finset.card_sigma]
  apply Finset.card_le_card_of_injOn (fun z : Σ _a : ℕ, ℕ => z.2)
  · rintro ⟨a,s⟩ hs
    obtain ⟨ha, ht⟩ := Finset.mem_sigma.mp hs
    obtain ⟨hr, ha'⟩ := Finset.mem_Ico.mp ha
    obtain ⟨hd, hl, hu⟩ := mem_denomCell.mp ht
    exact mem_denomBand.mpr ⟨hd, (Nat.mul_le_mul_right W hr).trans_lt hl,
      hu.trans (Nat.mul_le_mul_right W ha')⟩
  · rintro ⟨a,s⟩ hs ⟨b,t⟩ ht hst
    change s = t at hst
    subst t
    have ha := mem_denomCell.mp (Finset.mem_sigma.mp hs).2
    have hb := mem_denomCell.mp (Finset.mem_sigma.mp ht).2
    have hab : a = b := by
      rcases lt_trichotomy a b with h | h | h
      · have hx := Nat.mul_le_mul_right W (show a+1 ≤ b from h)
        exact False.elim ((not_lt_of_ge (ha.2.2.trans hx)) hb.2.1)
      · exact h
      · have hx := Nat.mul_le_mul_right W (show b+1 ≤ a from h)
        exact False.elim ((not_lt_of_ge (hb.2.2.trans hx)) ha.2.1)
    subst b
    rfl

theorem lower_denomBand (D : Set ℕ) {α K : ℝ} (hα : α ≤ 1) (hK : 0 ≤ K)
    {r W : ℕ} (hr : 0 < r)
    (hcells : ∀ a ∈ Finset.Ico r (2*r), K * (W:ℝ)^α * ((a:ℝ)+1)^(α-1) ≤
      ((denomCell D a W).card : ℝ)) :
    (K * (2 : ℝ)^(α-1)) * (W : ℝ)^α * (r:ℝ)^α ≤ (denomBand D r W).card := by
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  let A := K * (W:ℝ)^α * (2*(r:ℝ))^(α-1)
  have hf (a : ℕ) (ha : a ∈ Finset.Ico r (2*r)) :
      A ≤ ((denomCell D a W).card : ℝ) := by
    have ha' : (a:ℝ)+1 ≤ 2*(r:ℝ) := by exact_mod_cast (show a+1 ≤ 2*r from (Finset.mem_Ico.mp ha).2)
    have hp := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (a:ℝ)+1) ha'
      (sub_nonpos.mpr hα)
    exact (mul_le_mul_of_nonneg_left hp (mul_nonneg hK (Real.rpow_nonneg (Nat.cast_nonneg W) α))).trans
      (hcells a ha)
  have hn : (Finset.Ico r (2*r)).card = r := by rw [Nat.card_Ico]; omega
  calc
    _ = (r:ℝ)*A := by
      dsimp [A]
      rw [Real.mul_rpow (by norm_num : 0 ≤ (2:ℝ)) hr'.le, Real.rpow_sub_one hr'.ne']
      field_simp
    _ = ∑ _a ∈ Finset.Ico r (2*r), A := by simp [hn]
    _ ≤ ∑ a ∈ Finset.Ico r (2*r), ((denomCell D a W).card : ℝ) := Finset.sum_le_sum hf
    _ ≤ (denomBand D r W).card := by exact_mod_cast sum_cells_le_band D r W

/-- The cell index selected by an integer numerator sum z produces
strictly negative offsets with magnitude between W and 3W. -/
theorem grid_target_cell_bounds {D : Set ℕ} {z s W : ℕ} (hW : 0 < W)
    (hs : s ∈ denomCell D (z/W+2) W) : s ∈ D ∧ z+W ≤ s ∧ s ≤ z+3*W := by
  obtain ⟨hd, hl, hu⟩ := mem_denomCell.mp hs
  have hquot := Nat.div_mul_le_self z W
  have hrem := Nat.mod_lt z hW
  have hdiv := Nat.mod_add_div z W
  have hdiv' : z % W + z / W * W = z := by simpa [Nat.mul_comm] using hdiv
  constructor
  · exact hd
  · constructor <;> nlinarith only [hl, hu, hquot, hrem, hdiv']

private theorem grid_target_index {q r W : ℕ} (_hW : 0 < W) {w : Fin q → ℕ}
    (hw : ∀ i, w i ≤ 2*r*W) : (∑ i, w i)/W + 3 ≤ (2*q+3)*r ∨ r = 0 := by
  by_cases hr : r = 0
  · exact Or.inr hr
  have hs : (∑ i, w i) ≤ (2*q*r)*W := by
    calc
      _ ≤ ∑ _i : Fin q, 2*r*W := Finset.sum_le_sum (fun i _ => hw i)
      _ = _ := by simp; ring
  have hq : (∑ i, w i)/W ≤ 2*q*r := by
    exact Nat.div_le_of_le_mul (by simpa [Nat.mul_comm] using hs)
  exact Or.inl (by nlinarith only [hq, show 1 ≤ r by omega])

/-- The r-dependence of the denominator lower cancels the q-fold numerator
lower exactly when α=1/(q+1). -/
theorem grid_scale_cancellation (q : ℕ) {u v W r : ℝ} (hW : 0 < W) (hr : 0 < r) :
    let α : ℝ := ((q+1 : ℕ) : ℝ)⁻¹
    (u*W^α*r^α)^q * (v*W^α*r^(α-1)) = (u^q*v)*W := by
  dsimp only
  let α : ℝ := ((q+1 : ℕ) : ℝ)⁻¹
  have hw : (W^α)^(q+1) = W := Real.rpow_inv_natCast_pow hW.le (by omega)
  have hrr : (r^α)^(q+1) = r := Real.rpow_inv_natCast_pow hr.le (by omega)
  change (u*W^α*r^α)^q * (v*W^α*r^(α-1)) = (u^q*v)*W
  rw [Real.rpow_sub_one hr.ne']
  calc
    _ = (u^q*v)*(W^α)^(q+1)*((r^α)^(q+1)/r) := by ring
    _ = _ := by rw [hw, hrr, div_self hr.ne', mul_one]

end OMA.CoinAnalytic489584

-- Append after the frozen AnalyticCells.
open Filter
open scoped Topology

namespace OMA.CoinAnalytic489584

/-- Raw ordered numerator words and one denominator coin, all at most X. -/
noncomputable def signedDisplays (D : Set ℕ) (q X W : ℕ) : Finset ((Fin q → ℕ) × ℕ) :=
  ((Fintype.piFinset (fun _ : Fin q => denomPrefix D X)).product (denomPrefix D X)).filter
    (fun e => (∑ i, e.1 i)+W ≤ e.2 ∧ e.2 ≤ (∑ i, e.1 i)+3*W)

theorem mem_signedDisplays {D : Set ℕ} {q X W : ℕ} {w : Fin q → ℕ} {s : ℕ} :
    (w,s) ∈ signedDisplays D q X W ↔
      (∀ i, w i ∈ D ∧ w i ≤ X) ∧ (s ∈ D ∧ s ≤ X) ∧
        (∑ i, w i)+W ≤ s ∧ s ≤ (∑ i, w i)+3*W := by
  constructor
  · intro he
    obtain ⟨hp, hstrip⟩ := Finset.mem_filter.mp he
    obtain ⟨hw, hs⟩ := Finset.mem_product.mp hp
    exact ⟨fun i => mem_denomPrefix.mp (Fintype.mem_piFinset.mp hw i), mem_denomPrefix.mp hs, hstrip⟩
  · rintro ⟨hw, hs, hstrip⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Fintype.mem_piFinset.mpr (fun i => mem_denomPrefix.mpr (hw i)), mem_denomPrefix.mpr hs⟩, hstrip⟩

private noncomputable def gridWords (D : Set ℕ) (q r W : ℕ) : Finset (Fin q → ℕ) :=
  Fintype.piFinset (fun _ => denomBand D r W)

private noncomputable def gridLabels (D : Set ℕ) {q : ℕ} (W : ℕ) (w : Fin q → ℕ) : Finset ℕ :=
  denomCell D ((∑ i, w i)/W + 2) W

private theorem index_of_grid_word {D : Set ℕ} {q r W : ℕ} (hr : 0 < r) (hW : 0 < W)
    {w : Fin q → ℕ} (hw : w ∈ gridWords D q r W) :
    (∑ i, w i)/W + 3 ≤ (2*q+3)*r := by
  exact (grid_target_index hW (fun i => (mem_denomBand.mp (Fintype.mem_piFinset.mp hw i)).2.2)).resolve_right hr.ne'

/-- Word boxes having different dyadic indices cannot encode the same actual
ordered display because their first numerator coordinates are in disjoint bands. -/
theorem sum_grid_words_le_signedDisplays (D : Set ℕ) {q W : ℕ} (hq : 0 < q) (hW : 0 < W)
    (J : ℕ) :
    (∑ j ∈ Finset.range J, ∑ w ∈ gridWords D q (2^j) W, (gridLabels D W w).card) ≤
      (signedDisplays D q ((2*q+3)*2^J*W) W).card := by
  classical
  let rows (j : ℕ) := (gridWords D q (2^j) W).sigma (gridLabels D W)
  have row_card (j : ℕ) : (rows j).card =
      ∑ w ∈ gridWords D q (2^j) W, (gridLabels D W w).card := Finset.card_sigma _ _
  simp_rw [← row_card, ← Finset.card_sigma]
  let encode (z : Σ _j : ℕ, Σ _w : Fin q → ℕ, ℕ) := (z.2.1,z.2.2)
  apply Finset.card_le_card_of_injOn encode
  · rintro ⟨j,w,s⟩ hz
    obtain ⟨hj, hrow⟩ := Finset.mem_sigma.mp hz
    obtain ⟨hw, hs⟩ := Finset.mem_sigma.mp hrow
    have hj' : 2^j ≤ 2^J := Nat.pow_le_pow_right (by decide) (Finset.mem_range.mp hj).le
    have hr : 0 < 2^j := by positivity
    have hsize : (2*q+3)*2^j ≤ (2*q+3)*2^J := Nat.mul_le_mul_left _ hj'
    have hden := mem_denomCell.mp hs
    have hspan := grid_target_cell_bounds hW hs
    apply mem_signedDisplays.mpr
    refine ⟨?_, ⟨hden.1, ?_⟩, hspan.2⟩
    · intro i
      obtain ⟨hd, _, ht⟩ := mem_denomBand.mp (Fintype.mem_piFinset.mp hw i)
      exact ⟨hd, ht.trans (Nat.mul_le_mul_right W
        ((Nat.mul_le_mul_right (2^j) (show 2 ≤ 2*q+3 by omega)).trans hsize))⟩
    · have hi := index_of_grid_word hr hW hw
      exact hden.2.2.trans (Nat.mul_le_mul_right W (hi.trans hsize))
  · rintro ⟨j,w,s⟩ hz ⟨k,w',s'⟩ hz' he
    have ew : w = w' := congrArg Prod.fst he
    have es : s = s' := congrArg Prod.snd he
    subst w'
    subst s'
    have hw := (Finset.mem_sigma.mp (Finset.mem_sigma.mp hz).2).1
    have hw' := (Finset.mem_sigma.mp (Finset.mem_sigma.mp hz').2).1
    let i : Fin q := ⟨0, hq⟩
    have hj := mem_denomBand.mp (Fintype.mem_piFinset.mp hw i)
    have hk := mem_denomBand.mp (Fintype.mem_piFinset.mp hw' i)
    have hp (l m : ℕ) (h : l < m) : (2 * 2^l)*W ≤ (2^m)*W := by
      apply Nat.mul_le_mul_right
      calc
        2*2^l = 2^(l+1) := by rw [pow_succ]; omega
        _ ≤ _ := Nat.pow_le_pow_right (by decide) h
    have ej : j = k := by
      rcases lt_trichotomy j k with h | h | h
      · have hsep := hp j k h
        exact False.elim ((not_lt_of_ge (hj.2.2.trans hsep)) hk.2.1)
      · exact h
      · have hsep := hp k j h
        exact False.elim ((not_lt_of_ge (hk.2.2.trans hsep)) hj.2.1)
    subst k
    rfl

private theorem grid_scale_lower (D : Set ℕ) (q : ℕ) {W r : ℕ} (hW : 0 < W) (hr : 0 < r)
    (K : ℝ) (hK : 0 < K)
    (cells : ∀ i : ℕ, 1 ≤ i → i+1 ≤ (2*q+3)*r →
      K*(W:ℝ)^(((q+1:ℕ):ℝ)⁻¹)*((i:ℝ)+1)^(((q+1:ℕ):ℝ)⁻¹-1) ≤
        (denomCell D i W).card) :
    let α := (((q+1:ℕ):ℝ)⁻¹)
    ((K*(2:ℝ)^(α-1))^q * (K*((2*q+3:ℕ):ℝ)^(α-1))) * W ≤
      ∑ w ∈ gridWords D q r W, ((gridLabels D W w).card : ℝ) := by
  let α : ℝ := ((q+1:ℕ):ℝ)⁻¹
  let u := K*(2:ℝ)^(α-1)
  let v := K*((2*q+3:ℕ):ℝ)^(α-1)
  have hW' : 0 < (W:ℝ) := by exact_mod_cast hW
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have hα : α ≤ 1 := by
    dsimp [α]
    rw [← one_div]
    apply (div_le_one (by positivity)).mpr
    exact_mod_cast (show 1 ≤ q+1 by omega)
  have hband : u*(W:ℝ)^α*(r:ℝ)^α ≤ (denomBand D r W).card := by
    apply lower_denomBand D hα hK.le hr
    intro a ha
    have hab := Finset.mem_Ico.mp ha
    exact cells a (hr.trans_le hab.1)
      (hab.2.trans_le (Nat.mul_le_mul_right r (show 2 ≤ 2*q+3 by omega)))
  let T := v*(W:ℝ)^α*(r:ℝ)^(α-1)
  have hT : 0 ≤ T := by dsimp [T,v]; positivity
  have hden (w : Fin q → ℕ) (hw : w ∈ gridWords D q r W) :
      T ≤ ((gridLabels D W w).card : ℝ) := by
    let i := (∑ j, w j)/W + 2
    have hi : i+1 ≤ (2*q+3)*r := index_of_grid_word hr hW hw
    have hie : (i:ℝ)+1 ≤ ((2*q+3:ℕ):ℝ)*(r:ℝ) := by exact_mod_cast hi
    have hd : ((2*q+3:ℕ):ℝ) ≥ 0 := Nat.cast_nonneg _
    have hl := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (i:ℝ)+1) hie
      (sub_nonpos.mpr hα)
    calc
      T = K*(W:ℝ)^α * (((2*q+3:ℕ):ℝ)*(r:ℝ))^(α-1) := by
        dsimp only [T,v]
        rw [Real.mul_rpow hd hr'.le]
        ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hl
        (mul_nonneg hK.le (Real.rpow_nonneg hW'.le _))).trans (cells i (Nat.succ_le_succ (Nat.zero_le _)) hi)
  change (u^q*v)*(W:ℝ) ≤ _
  calc
    _ = (u*(W:ℝ)^α*(r:ℝ)^α)^q*T := (grid_scale_cancellation q (u := u) (v := v) hW' hr').symm
    _ ≤ ((denomBand D r W).card : ℝ)^q*T :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by dsimp [u]; positivity) hband q) hT
    _ = ∑ _w ∈ gridWords D q r W, T := by
      simp [gridWords]
    _ ≤ _ := Finset.sum_le_sum hden

/-- For any requested incidence rate the signed strip at cutoff X=CW contains
that many actual word displays per unit width, for all sufficiently large W.
The constant integer C is chosen before W tends to infinity. -/
theorem eventual_signedDisplays_lower (D : Set ℕ) {q : ℕ} (hq : 0 < q) {c : ℝ} (hc : 0 < c)
    (hB : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ,
      |((orderedPrefix D (q+1) n).card : ℝ) - c * (n : ℝ)| ≤ C + ε * (n : ℝ))
    (K : ℕ) : ∃ C : ℕ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      K*(n+1) ≤ (signedDisplays D q (C*(n+1)) (n+1)).card := by
  classical
  let α : ℝ := ((q+1:ℕ):ℝ)⁻¹
  obtain ⟨k, hk, hcell⟩ := eventual_denomCell_lower D (H := q+1) (by omega) hc hB
  let v : ℝ := (k*(2:ℝ)^(α-1))^q * (k*((2*q+3:ℕ):ℝ)^(α-1))
  have hv : 0 < v := by dsimp [v]; positivity
  obtain ⟨J,hJ⟩ := exists_nat_gt ((K:ℝ)/v)
  have hslope : (K:ℝ) ≤ J*v := ((div_lt_iff₀ hv).mp hJ).le
  let C := (2*q+3)*2^J
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  have hall : ∀ᶠ n : ℕ in atTop, ∀ i ∈ Finset.Icc 1 C,
      k*((n:ℝ)+1)^α * ((i:ℝ)+1)^(α-1) ≤ (denomCell D i (n+1)).card :=
    (Filter.eventually_all_finset _).mpr (fun i hi => hcell i (Finset.mem_Icc.mp hi).1)
  filter_upwards [hall] with n hn
  let W := n+1
  have hW : 0 < W := by dsimp [W]; omega
  have each (j : ℕ) (hj : j ∈ Finset.range J) : v*(W:ℝ) ≤
      ∑ w ∈ gridWords D q (2^j) W, ((gridLabels D W w).card : ℝ) := by
    apply grid_scale_lower D q hW (by positivity) k hk
    intro i hi hi'
    have hU : (2*q+3)*2^j ≤ C := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
      (by decide) (Finset.mem_range.mp hj).le)
    have hmem := Finset.mem_Icc.mpr ⟨hi,(by omega : i ≤ C)⟩
    simpa only [α, W, Nat.cast_succ] using hn i hmem
  have hlast := sum_grid_words_le_signedDisplays D hq hW J
  have hr : (K:ℝ)*(W:ℝ) ≤ ((signedDisplays D q (C*W) W).card : ℝ) := calc
    _ ≤ (J:ℝ)*v*(W:ℝ) := mul_le_mul_of_nonneg_right hslope (Nat.cast_nonneg _)
    _ = ∑ _j ∈ Finset.range J, v*(W:ℝ) := by simp; ring
    _ ≤ _ := (Finset.sum_le_sum each).trans (by exact_mod_cast hlast)
  exact_mod_cast hr

end OMA.CoinAnalytic489584


/- Integration after GridDisplaysSuffix, NormalWordsSuffix, FirstFailurePaymentsSuffix,
ScaledWordLinksSuffix, and UniformPartners. All row and partner values are original amounts. -/
namespace OMA.CoinSignedRows489584

open OMA.S_mo_489584 OMA.CoinMaximum489584 OMA.CoinCube489584
open OMA.CoinAnalytic489584 OMA.CoinWordCount489584 OMA.CoinNormalCount489584

noncomputable def displayPool (S : Set ℕ) (p X : ℕ) : Finset ℕ :=
  (denomPrefix {s | p*s ∈ S} X).image (p*·)

def displayOffsets (p W : ℕ) : Finset ℕ :=
  (Finset.Icc W (3*W)).image (p*·)

private theorem row_union_le {α β : Type*} [DecidableEq β] (O : Finset α)
    (F : α → Finset β) : (O.biUnion F).card ≤ ∑ b ∈ O, (F b).card := by
  classical
  induction O using Finset.induction_on with
  | empty => simp
  | @insert b O hb ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hb]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left ih _)

/-- Normal signed displays map to a true optimal word fiber in each original
partner row. Shortened words are charged once for each possible denominator. -/
theorem signedDisplays_card_le_rows {S : Set ℕ} (hu : UniqueSSR S)
    (hpos : ∀ s ∈ S, 0 < s) (R : ℕ → Multiset ℕ) (hR : ∀ n, IsShortest S n (R n))
    (p H q X W L : ℕ) (hp : 0 < p) (hq : 0 < q) (hqH : q ≤ H) (hW : 0 < W)
    (hlinks : ∀ b, (R (p*b)).card < H →
      ((denomPrefix {s | p*s ∈ S} X).filter (fun a =>
        (R (p*(b+a))).card ≤ (R (p*b)).card)).card ≤ L) :
    (signedDisplays {s | p*s ∈ S} q X W).card ≤
      q.factorial*(∑ b ∈ displayOffsets p W, (exactNegativePartners (displayPool S p X) R q b).card)
      + q*L*(denomPrefix {s | p*s ∈ S} X).card^q := by
  classical
  let D : Set ℕ := {s | p*s ∈ S}
  let labels := denomPrefix D X
  let A := displayPool S p X
  let O := displayOffsets p W
  let P := exactNegativePartners A R q
  let row (b t : ℕ) := (wordFiber S p q X ((t-b)/p)).image (fun w => (w,t/p))
  let rows (b : ℕ) := (P b).biUnion (row b)
  let bad := (orderedPrefix D q X).filter (fun w => (R (p*∑ i, w i)).card < q)
  have unscale (s : ℕ) : (p*s)/p = s :=
    Nat.eq_of_mul_eq_mul_left hp (Nat.mul_div_cancel' (show p ∣ p*s from ⟨s,rfl⟩))
  have hrows (b : ℕ) (hb : b ∈ O) : (rows b).card ≤ (P b).card*q.factorial := by
    apply Finset.card_biUnion_le_card_mul
    intro t ht
    have h := Finset.mem_filter.mp (show t ∈ exactNegativePartners A R q b from ht)
    have hdiv : p ∣ t-b := by
      obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp (show t ∈ displayPool S p X from h.1)
      obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp (show b ∈ displayOffsets p W from hb)
      exact ⟨s-c,(Nat.mul_sub p s c).symm⟩
    have hrank : (R (p*((t-b)/p))).card = q := by
      rw [Nat.mul_div_cancel' hdiv]
      exact h.2.2
    exact Finset.card_image_le.trans (normal_fiber_card_le hu R hR hp hrank)
  have hcover : signedDisplays D q X W ⊆ (O.biUnion rows) ∪ (bad ×ˢ labels) := by
    rintro ⟨w,s⟩ he
    obtain ⟨hw,hs,hlo,hhi⟩ := mem_signedDisplays.mp he
    let z := ∑ i, w i
    have hzX : z ≤ X := by dsimp [z]; omega
    have hzs : z < s := by dsimp [z]; omega
    have hprefix : w ∈ orderedPrefix D q X := mem_orderedPrefix.mpr ⟨fun i => (hw i).1,hzX⟩
    have hrep := scaled_word_isRep (p := p) w (fun i => (hw i).1) (show (∑ i,w i) = z from rfl)
    have hrank : (R (p*z)).card ≤ q := by
      simpa using (hR (p*z)).2 _ hrep
    by_cases hg : (R (p*z)).card = q
    · apply Finset.mem_union_left
      have hzpos : 0 < z := by
        let i : Fin q := ⟨0,hq⟩
        have hpi := hpos (p*w i) (hw i).1
        have hi : 0 < w i := by
          by_contra! hzero
          have hwi : w i = 0 := by omega
          simp [hwi] at hpi
        exact hi.trans_le (Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
      let c := s-z
      have hc : c ∈ Finset.Icc W (3*W) := by
        apply Finset.mem_Icc.mpr
        dsimp [c,z]
        omega
      have hcO : p*c ∈ O := Finset.mem_image_of_mem _ hc
      have htA : p*s ∈ A := Finset.mem_image_of_mem _ (mem_denomPrefix.mpr hs)
      have hcsmall : c < s := by dsimp [c]; omega
      have hdiff : p*s-p*c = p*z := by
        rw [← Nat.mul_sub]
        congr 1
        dsimp [c]
        omega
      have htP : p*s ∈ P (p*c) := Finset.mem_filter.mpr ⟨htA,
        Nat.mul_lt_mul_of_pos_left hcsmall hp,by simpa only [hdiff] using hg⟩
      refine Finset.mem_biUnion.mpr ⟨p*c,hcO,Finset.mem_biUnion.mpr ⟨p*s,htP,?_⟩⟩
      apply Finset.mem_image.mpr
      refine ⟨w,Finset.mem_filter.mpr ⟨hprefix,?_⟩,?_⟩
      · simp only [hdiff,unscale,z]
      · simp only [unscale]
    · apply Finset.mem_union_right
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hprefix,lt_of_le_of_ne hrank hg⟩,mem_denomPrefix.mpr hs⟩
  have hgood : (O.biUnion rows).card ≤ q.factorial*(∑ b ∈ O, (P b).card) := by
    calc
      _ ≤ ∑ b ∈ O, (rows b).card := row_union_le O rows
      _ ≤ ∑ b ∈ O, (P b).card*q.factorial := Finset.sum_le_sum hrows
      _ = _ := by rw [← Finset.sum_mul, Nat.mul_comm]
  have hbad := card_nonoptimal_orderedPrefix R hR p X H L q hqH hlinks
  have htail : (bad ×ˢ labels).card ≤ q*L*labels.card^q := by
    rw [Finset.card_product]
    calc
      _ ≤ (q*L*labels.card^(q-1))*labels.card := Nat.mul_le_mul_right _ hbad
      _ = q*L*labels.card^q := by
        rw [Nat.mul_assoc, ← pow_succ, show q-1+1=q by omega]
  exact (Finset.card_le_card hcover).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add hgood htail))

/-- The profile supplies both incidence bounds with the same finite budget. -/
theorem signedDisplays_and_row_cap {S : Set ℕ} (hu : UniqueSSR S)
    (hpos : ∀ s ∈ S, 0 < s) (R : ℕ → Multiset ℕ) (hR : ∀ n, IsShortest S n (R n))
    (p H q l X W Y : ℕ) (hp : 0 < p) (hq : 0 < q) (hqH : q < H)
    (hl : 0 < l) (hW : 0 < W) (hY : 0 < Y) (hX : p*X ≤ Y^l)
    (hprof : ∀ u t : ℕ, 0 < t → ¬∀ j : ℕ, (R (p*(u+j*t))).card < H) :
    (signedDisplays {s | p*s ∈ S} q X W).card ≤
      q.factorial*(∑ b ∈ displayOffsets p W, (exactNegativePartners (displayPool S p X) R q b).card)
      + q*(linkBudget l H Y)*(denomPrefix {s | p*s ∈ S} X).card^q ∧
    ∀ b ∈ displayOffsets p W,
      (exactNegativePartners (displayPool S p X) R q b).card ≤ linkBudget l H Y := by
  constructor
  · exact signedDisplays_card_le_rows hu hpos R hR p H q X W _ hp hq hqH.le hW
      (scaled_word_link_bound hu hpos R hR p H l X Y hp hl hY hX hprof)
  · intro b hb
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hb
    have hcpos : 0 < c := hW.trans_le (Finset.mem_Icc.mp hc).1
    apply card_exactNegativePartners_le hu hpos R hR p H q (p*c) l (p*X) Y hqH
      (Nat.mul_pos hp hcpos) ⟨c,rfl⟩ hl hY hX hprof
    intro s hs
    obtain ⟨u,hu',rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨hm,hle⟩ := mem_denomPrefix.mp hu'
    exact ⟨hm,⟨u,rfl⟩,Nat.mul_le_mul_left _ hle⟩

end OMA.CoinSignedRows489584


/- Integration after SignedDisplayRows, ScaledInitialSuffix, PureCubeCount and GridScaleSuffix. -/
open Filter
namespace OMA.CoinSignedRows489584

open OMA.S_mo_489584 OMA.CoinMaximum489584 OMA.CoinCube489584
open OMA.CoinAnalytic489584 OMA.CoinAmountCount489584

private theorem pool_info {S : Set ℕ} {p X t : ℕ} (h : t ∈ displayPool S p X) :
    t ∈ S ∧ p ∣ t ∧ t ≤ p*X := by
  obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨hm,hle⟩ := mem_denomPrefix.mp hs
  exact ⟨hm,⟨s,rfl⟩,Nat.mul_le_mul_left _ hle⟩

private theorem offset_info {p W b : ℕ} (hp : 0 < p) (hW : 0 < W)
    (hb : b ∈ displayOffsets p W) : 0 < b ∧ p ∣ b := by
  obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hb
  exact ⟨Nat.mul_pos hp (hW.trans_le (Finset.mem_Icc.mp hc).1),⟨c,rfl⟩⟩

private theorem card_offsets (p W : ℕ) (hW : 0 < W) :
    (displayOffsets p W).card ≤ 4*W := by
  have hs : Finset.Icc W (3*W) ⊆ Finset.range (3*W+1) :=
    fun _ h => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp h).2)
  calc
    _ ≤ (Finset.Icc W (3*W)).card := Finset.card_image_le
    _ ≤ (Finset.range (3*W+1)).card := Finset.card_le_card hs
    _ = 3*W+1 := Finset.card_range _
    _ ≤ 4*W := by omega

private theorem critical_root (M H C Y : ℕ) (hH : 0 < H) (hY : 0 < Y)
    (h : M^H ≤ C*(Y^H+1)) : M ≤ (2*C+1)*Y := by
  have hc : 2*C ≤ (2*C+1)^H :=
    (Nat.le_succ _).trans (Nat.le_self_pow (by omega : H ≠ 0) _)
  have hpos := Nat.pow_pos hY (n := H)
  apply (Nat.pow_le_pow_iff_left (by omega : H ≠ 0)).mp
  calc
    M^H ≤ C*(Y^H+1) := h
    _ ≤ C*(2*Y^H) := Nat.mul_le_mul_left _ (by omega)
    _ = (2*C)*Y^H := by ring
    _ ≤ (2*C+1)^H*Y^H := Nat.mul_le_mul_right _ hc
    _ = _ := (mul_pow _ _ _).symm

private theorem rich_budget_of_displays (p q k L C W X F E : ℕ) (hW : 0 < W)
    (m : ℕ → ℕ) (hm : ∀ b ∈ displayOffsets p W, m b ≤ L) (hx : C*W=X)
    (hgrid : (q.factorial*(8*(k-1)+1)+1)*W ≤ F)
    (hrows : F ≤ q.factorial*(∑ b ∈ displayOffsets p W,m b)+E) (he : E ≤ W) :
    X ≤ (2*C)*(((displayOffsets p W).filter (fun b => k ≤ m b)).card*L) := by
  let O := displayOffsets p W
  let mass := ∑ b ∈ O,m b
  have hmain : (8*(k-1)+1)*W ≤ mass := by
    have hs : q.factorial*((8*(k-1)+1)*W)+W ≤ q.factorial*mass+W := calc
      _ = (q.factorial*(8*(k-1)+1)+1)*W := by ring
      _ ≤ F := hgrid
      _ ≤ q.factorial*mass+E := hrows
      _ ≤ q.factorial*mass+W := Nat.add_le_add_left he _
    exact Nat.le_of_mul_le_mul_left (show q.factorial*((8*(k-1)+1)*W) ≤ q.factorial*mass by omega) (Nat.factorial_pos q)
  have wle : W ≤ mass := by
    calc
      W = 1*W := (Nat.one_mul _).symm
      _ ≤ (8*(k-1)+1)*W := Nat.mul_le_mul_right _ (by omega)
      _ ≤ mass := hmain
  have surplus : 2*((k-1)*O.card) ≤ mass := calc
    _ ≤ 2*((k-1)*(4*W)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (card_offsets p W hW))
    _ = (8*(k-1))*W := by ring
    _ ≤ (8*(k-1)+1)*W := Nat.mul_le_mul_right _ (Nat.le_succ _)
    _ ≤ mass := hmain
  exact rich_offsets_budget O m k L C X hm (hx ▸ Nat.mul_le_mul_left C wle) surplus

/-- Positive-density signed incidence along every fixed grid dilation is
incompatible with the true shortest-payment profile and critical growth. -/
theorem false_of_profile_grid {S : Set ℕ} (hu : UniqueSSR S)
    (hpos : ∀ s ∈ S, 0 < s) (R : ℕ → Multiset ℕ) (hR : ∀ n, IsShortest S n (R n))
    (p q A CM : ℕ) (hp : 0 < p) (hq : 0 < q)
    (hdiv : ∀ s ∈ S, A ≤ s → p ∣ s)
    (hprof : ∀ u t : ℕ, 0 < t → ¬∀ j : ℕ, (R (p*(u+j*t))).card < q+1)
    (hcrit : ∀ X, (denomPrefix {s | p*s ∈ S} X).card^(q+1) ≤ CM*(X+1))
    (hgrid : ∀ K : ℕ, ∃ C : ℕ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      K*(n+1) ≤ (signedDisplays {s | p*s ∈ S} q (C*(n+1)) (n+1)).card) : False := by
  classical
  let Dset : Set ℕ := {s | p*s ∈ S}
  let H := q+1
  let k := q+2
  let e := H^2+H+1
  let D := H*e
  let l := H*D+1
  let be := H^2*l
  let re := D*l
  let se := e*l*q
  let CL := l+(l.factorial*((l+1)*(l.factorial*H^l)))*p
  let CI := (A+2*CM+2)^q
  let CE := q*CL*(2*CM+1)^q
  let K := q.factorial*(8*(k-1)+1)+1
  have hH : 0 < H := by dsimp [H]; omega
  have he : 0 < e := by dsimp [e]; omega
  have hD : 0 < D := Nat.mul_pos hH he
  have hl : 0 < l := by dsimp [l]; omega
  have hbe : 0 < be := Nat.mul_pos (Nat.pow_pos hH) hl
  have hre : 0 < re := Nat.mul_pos hD hl
  have hgaps : be*(q+2)+D < re ∧ se+D*(q+1) < be*(q+1) :=
    integer_scale_exponent_gaps q l (by change H*D < H*D+1; omega)
  have herrgap : D+se < re := by
    have hlarge : H < l := by
      have hs : H ≤ H*D := by
        simpa only [Nat.mul_one] using Nat.mul_le_mul_left H (show 1 ≤ D by omega)
      change H < H*D+1
      omega
    have hdiff : D < e*l := by
      simpa only [D,Nat.mul_comm H e] using Nat.mul_lt_mul_of_pos_left hlarge he
    have heq : re = se+e*l := by dsimp [re,se,D,H]; ring
    omega
  obtain ⟨C,hC,hgridC⟩ := hgrid K
  obtain ⟨floor,hfloor⟩ := Filter.eventually_atTop.mp hgridC
  let cutoff := floor+2+2*H+(2*C)*CL+2^H*H.factorial*CI*CL^H+C*CE
  obtain ⟨z,W,hzlarge,hWlarge,hW,hXeq⟩ := exists_grid_perfect_power C re cutoff hC hre
  have hz : 0 < z := by dsimp [cutoff] at hzlarge; omega
  let X := z^re
  let Y := p*z^D
  let L := linkBudget l H Y
  let M := (denomPrefix Dset X).card
  let O := displayOffsets p W
  let m := fun b => (exactNegativePartners (displayPool S p X) R q b).card
  let rich := O.filter (fun b => k ≤ m b)
  let initial := scaledInitial R p X q
  have hY : 0 < Y := Nat.mul_pos hp (Nat.pow_pos hz)
  have hXP : p*X ≤ Y^l := by
    change p*z^(D*l) ≤ (p*z^D)^l
    rw [mul_pow, ← pow_mul]
    exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega : l ≠ 0) p)
  have hlpow : L ≤ CL*z^D := by
    have hh : l ≤ l*z^D := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left l (show 1 ≤ z^D from Nat.pow_pos hz)
    let c := l.factorial*((l+1)*(l.factorial*H^l))
    calc
      L = l+(c*p)*z^D := by dsimp only [L,linkBudget,Y,c]; ring
      _ ≤ l*z^D+(c*p)*z^D := Nat.add_le_add_right hh _
      _ = CL*z^D := by dsimp only [CL,c]; ring
  have hperf : X = (z^(e*l))^H := by
    rw [← pow_mul]
    change z^((H*e)*l) = z^((e*l)*H)
    congr 1 <;> ring
  have hmroot : M ≤ (2*CM+1)*z^(e*l) := by
    apply critical_root M H CM _ hH (Nat.pow_pos hz)
    rw [← hperf]
    exact hcrit X
  have hI : initial.card ≤ CI*z^se := by
    have hh := card_scaledInitial_at_power R (fun n => (hR n).1) p A H CM q
      (z^(e*l)) hp hH (Nat.pow_pos hz) hdiv hcrit
    rw [← hperf, ← pow_mul] at hh
    exact hh
  have herror : q*L*M^q ≤ W := by
    have hbound : q*L*M^q ≤ CE*z^(D+se) := calc
      _ ≤ q*(CL*z^D)*((2*CM+1)*z^(e*l))^q :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hlpow) (Nat.pow_le_pow_left hmroot q)
      _ = CE*z^(D+se) := by
        dsimp only [CE,se]
        rw [mul_pow (2*CM+1), pow_add z D, pow_mul z (e*l) q]
        ring
    have hcoef : C*CE < z := by dsimp [cutoff] at hzlarge; omega
    have hlt : C*(q*L*M^q) < X := calc
      _ ≤ C*(CE*z^(D+se)) := Nat.mul_le_mul_left _ hbound
      _ = (C*CE)*z^(D+se) := (Nat.mul_assoc _ _ _).symm
      _ < z*z^(D+se) := Nat.mul_lt_mul_of_pos_right hcoef (Nat.pow_pos hz)
      _ = z^(D+se+1) := by rw [pow_succ, Nat.mul_comm]
      _ ≤ z^re := Nat.pow_le_pow_right hz (by omega)
    change C*W = X at hXeq
    rw [← hXeq] at hlt
    exact Nat.le_of_mul_le_mul_left hlt.le hC
  have hmany : K*W ≤ (signedDisplays Dset q X W).card := by
    have ht : floor ≤ W-1 := by dsimp [cutoff] at hWlarge; omega
    have hh := hfloor (W-1) ht
    rw [show W-1+1=W by omega,hXeq] at hh
    exact hh
  obtain ⟨hrows,hrowcap⟩ := signedDisplays_and_row_cap hu hpos R hR p H q l X W Y hp hq
    (by change q < q+1; omega) hl hW hY hXP hprof
  have hN : z^re ≤ (2*C)*(rich.card*L) :=
    rich_budget_of_displays p q k L C W X _ _ hW m hrowcap hXeq hmany hrows herror
  have hscale : 2*(q+1) ≤ z^be := by
    have ha : 2*H ≤ z := by dsimp [cutoff] at hzlarge; omega
    exact ha.trans (Nat.le_self_pow (by omega : be ≠ 0) z)
  apply false_of_integer_cube_bounds q z se D be re initial.card L rich.card CI CL (2*C)
    hgaps.1 hgaps.2 hscale (by dsimp [cutoff] at hzlarge; omega)
    (by change 2^H*H.factorial*CI*CL^H < z; dsimp [cutoff] at hzlarge; omega) hI hlpow hN
  intro hrich
  have hBk : k ≤ z^be := by dsimp [k]; omega
  have hbX : z^be ≤ X := by
    have hbe' : be ≤ be*(q+2) := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left be (show 1 ≤ q+2 by omega)
    exact Nat.pow_le_pow_right hz (by omega)
  have hbU : z^be ≤ (k*(p*X)+1)*(p*X+1) := by
    have hpx : X ≤ p*X := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right X hp
    have hu : p*X+1 ≤ (k*(p*X)+1)*(p*X+1) := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right (p*X+1) (show 1 ≤ k*(p*X)+1 by omega)
    exact hbX.trans (hpx.trans ((Nat.le_succ _).trans hu))
  have hrichO (b : ℕ) (hb : b ∈ rich) : b ∈ O := (Finset.mem_filter.mp hb).1
  have hh := pure_rich_offsets_shadow_bound hu hpos R hR p H q k (z^be) l (p*X) Y
    (by change q < q+1; omega) (by dsimp [k]; omega) hBk hbU hl hY hXP hprof
    (displayPool S p X) rich initial (fun _ hb => pool_info hb)
    (fun b hb => offset_info hp hW (hrichO b hb))
    (fun _ hb => (Finset.mem_filter.mp hb).2) (fun b hb s hs => by
      have ha := Finset.mem_filter.mp hs
      have hm := pool_info ha.1
      have hd := offset_info hp hW (hrichO b hb)
      exact mem_scaledInitial hp hm.2.1 hd.2 hm.2.2 ha.2.2.le) hrich
  have hk : k-1=q+1 := by dsimp [k]
  simpa only [hk] using hh

end OMA.CoinSignedRows489584



namespace OMA.CoinFiniteKernel489584

/-- The natural-number restriction of a translation-invariant pseudometric. -/
structure AdditiveDistance where
  dist : ℕ → ℕ → ℝ
  nonneg : ∀ x y, 0 ≤ dist x y
  symm : ∀ x y, dist x y = dist y x
  triangle : ∀ x y z, dist x z ≤ dist x y + dist y z
  shift : ∀ x y t, dist (x + t) (y + t) = dist x y

def Supported (S : Set ℕ) (T : Multiset ℕ) : Prop := ∀ a ∈ T, a ∈ S

def Reach (D : AdditiveDistance) (S : Set ℕ) (h n : ℕ) : Prop :=
  ∃ T : Multiset ℕ, Supported S T ∧ T.card ≤ h ∧ D.dist n T.sum = 0

private theorem positive_gap_on_segment (g : ℕ → ℝ) (hn : ∀ n, 0 ≤ g n) (m : ℕ) :
    ∃ e : ℝ, 0 < e ∧ ∀ n ≤ m, g n = 0 ∨ e ≤ g n := by
  induction m with
  | zero =>
    by_cases hz : g 0 = 0
    · refine ⟨1, by norm_num, ?_⟩
      intro n h
      have hzero : n = 0 := by omega
      subst n
      exact Or.inl hz
    · refine ⟨g 0, lt_of_le_of_ne (hn 0) (Ne.symm hz), ?_⟩
      intro n h
      have hzero : n = 0 := by omega
      subst n
      exact Or.inr le_rfl
  | succ m ih =>
    obtain ⟨e, he, hg⟩ := ih
    by_cases hz : g (m+1) = 0
    · refine ⟨e, he, ?_⟩
      intro n hn'
      by_cases h : n = m+1
      · exact Or.inl (by simpa only [h] using hz)
      · exact hg n (by omega)
    · refine ⟨min e (g (m+1)), lt_min he (lt_of_le_of_ne (hn _) (Ne.symm hz)), ?_⟩
      intro n hn'
      by_cases h : n = m+1
      · exact Or.inr (by rw [h]; exact min_le_right _ _)
      · exact (hg n (by omega)).imp_right (fun h' => (min_le_left _ _).trans h')

private theorem sum_le_card_mul (T : Multiset ℕ) (K : ℕ)
    (hb : ∀ x ∈ T, x ≤ K) : T.sum ≤ T.card * K := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons a T ih =>
    have ha := hb a (Multiset.mem_cons_self _ _)
    have ht := ih (fun x hx => hb x (Multiset.mem_cons.mpr (Or.inr hx)))
    simp only [Multiset.sum_cons, Multiset.card_cons, Nat.succ_mul]
    omega

/-- A point with no representative of length below `h` is isolated from the
other classes represented by at most `h` summands. -/
theorem isolated_at_rank (D : AdditiveDistance) (S : Set ℕ)
    (htail : ∀ e : ℝ, 0 < e → ∃ K : ℕ, ∀ s ∈ S, K ≤ s → D.dist 0 s < e)
    (x h : ℕ)
    (hno : ∀ T : Multiset ℕ, Supported S T → T.card < h → D.dist x T.sum ≠ 0) :
    ∃ e : ℝ, 0 < e ∧ ∀ T : Multiset ℕ, Supported S T → T.card ≤ h →
      D.dist x T.sum = 0 ∨ e ≤ D.dist x T.sum := by
  induction h with
  | zero =>
    obtain ⟨e, he, hg⟩ := positive_gap_on_segment (D.dist x) (D.nonneg x) 0
    refine ⟨e, he, ?_⟩
    intro T _ hc
    have hT : T = 0 := Multiset.card_eq_zero.mp (by omega)
    subst T
    simpa using hg 0 (by omega)
  | succ h ih =>
    obtain ⟨e, he, hiso⟩ := ih (fun T hT hc => hno T hT (by omega))
    obtain ⟨K, hK⟩ := htail (e/2) (by linarith)
    obtain ⟨b, hb, hbounded⟩ := positive_gap_on_segment (D.dist x) (D.nonneg x) ((h+1)*K)
    refine ⟨min b (e/2), lt_min hb (by linarith), ?_⟩
    intro T hT hc
    by_cases hlarge : ∃ s ∈ T, K ≤ s
    · obtain ⟨s, hs, hKs⟩ := hlarge
      have hsS := hT s hs
      obtain ⟨U, hU⟩ := Multiset.exists_cons_of_mem hs
      subst T
      have hcU : U.card ≤ h := by simpa only [Multiset.card_cons, Nat.succ_le_succ_iff] using hc
      have hsU : Supported S U := fun a ha => hT a (Multiset.mem_cons.mpr (Or.inr ha))
      have hpos := (hiso U hsU hcU).resolve_left (hno U hsU (by omega))
      have hrem : D.dist (s + U.sum) U.sum = D.dist 0 s := by
        calc
          D.dist (s + U.sum) U.sum = D.dist s 0 := by simpa using D.shift s 0 U.sum
          _ = D.dist 0 s := D.symm _ _
      have htri := D.triangle x (s + U.sum) U.sum
      rw [hrem] at htri
      have hsml := hK s hsS hKs
      right
      simp only [Multiset.sum_cons]
      exact (min_le_right _ _).trans (by linarith)
    · have hall : ∀ s ∈ T, s ≤ K := by
        intro s hs
        by_contra! hgt
        exact hlarge ⟨s, hs, by omega⟩
      have ht := (sum_le_card_mul T K hall).trans (Nat.mul_le_mul_right K hc)
      exact (hbounded T.sum ht).imp_right (fun h' => (min_le_left _ _).trans h')

/-- A bounded additive basis modulo a translation-invariant distance whose
denomination distances tend to zero has all large denominations in the kernel. -/
theorem eventually_coins_in_kernel (D : AdditiveDistance) (S : Set ℕ)
    (htail : ∀ e : ℝ, 0 < e → ∃ K : ℕ, ∀ s ∈ S, K ≤ s → D.dist 0 s < e)
    (hcover : ∃ H : ℕ, ∀ n, Reach D S H n) :
    ∃ K : ℕ, ∀ s ∈ S, K ≤ s → D.dist 0 s = 0 := by
  classical
  let L := Nat.find hcover
  have hL : ∀ n, Reach D S L n := Nat.find_spec hcover
  cases hval : L with
  | zero =>
    refine ⟨0, ?_⟩
    intro s _ _
    obtain ⟨T, _, hc, hd⟩ := hL s
    have hT : T = 0 := Multiset.card_eq_zero.mp (by omega)
    subst T
    simpa [D.symm 0 s] using hd
  | succ h =>
    have hnot : ¬ ∀ n, Reach D S h n := by
      intro hsmall
      have hm : L ≤ h := Nat.find_min' hcover hsmall
      omega
    push Not at hnot
    obtain ⟨x, hx⟩ := hnot
    have hno (T : Multiset ℕ) (hT : Supported S T) (hc : T.card < h+1) :
        D.dist x T.sum ≠ 0 := fun hd => hx ⟨T, hT, by omega, hd⟩
    obtain ⟨e, he, hiso⟩ := isolated_at_rank D S htail x (h+1) hno
    obtain ⟨K, hK⟩ := htail e he
    refine ⟨K, ?_⟩
    intro s hs hKs
    obtain ⟨T, hT, hc, hd⟩ := hL (x+s)
    have hzero : D.dist T.sum (x+s) = 0 := (D.symm _ _).trans hd
    have hdist : D.dist x T.sum = D.dist x (x+s) := by
      have h₁ := D.triangle x (x+s) T.sum
      have h₂ := D.triangle x T.sum (x+s)
      linarith
    have hshift : D.dist x (x+s) = D.dist 0 s := by
      simpa [Nat.add_comm s x] using D.shift 0 s x
    have h := hiso T hT (by omega)
    rw [hdist, hshift] at h
    exact h.resolve_right (not_le.mpr (hK s hs hKs))

end OMA.CoinFiniteKernel489584



namespace OMA.CoinPeriodProfile489584

/-- The natural part of a nontrivial additive kernel is `pℕ`. -/
theorem least_positive_kernel_period (C : ℕ → Prop) (hzero : C 0)
    (hadd : ∀ a b, C a → C b → C (a+b))
    (hsub : ∀ a b, b ≤ a → C a → C b → C (a-b))
    (hex : ∃ s : ℕ, 0 < s ∧ C s) :
    ∃ p : ℕ, 0 < p ∧ C p ∧ ∀ n, C n ↔ p ∣ n := by
  classical
  let p := Nat.find hex
  have hp : 0 < p ∧ C p := Nat.find_spec hex
  refine ⟨p, hp.1, hp.2, ?_⟩
  have fromKernel (n : ℕ) : C n → p ∣ n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases hz : n = 0
      · simp [hz]
      · have hpn : p ≤ n := Nat.find_min' hex ⟨by omega, hn⟩
        have hd := ih (n-p) (by omega) (hsub n p hpn hn hp.2)
        have hsum := dvd_add hd (dvd_refl p)
        simpa only [Nat.sub_add_cancel hpn] using hsum
  intro n
  refine ⟨fromKernel n, ?_⟩
  rintro ⟨k, rfl⟩
  induction k with
  | zero => simpa using hzero
  | succ k ih => simpa only [Nat.mul_succ] using hadd (p*k) p ih hp.2

/-- A bounded integer sequence has a largest value still attained arbitrarily
far out. Its values eventually stay below or equal to this height. -/
theorem exists_eventual_height (g : ℕ → ℕ) (K : ℕ) (hK : ∀ n, g n ≤ K) :
    ∃ H : ℕ, (∃ A : ℕ, ∀ n ≥ A, g n ≤ H) ∧ ∀ A : ℕ, ∃ n ≥ A, g n = H := by
  classical
  have hex : ∃ h : ℕ, ∃ A : ℕ, ∀ n ≥ A, g n ≤ h := ⟨K, 0, fun n _ => hK n⟩
  let H := Nat.find hex
  obtain ⟨A, hA⟩ : ∃ A : ℕ, ∀ n ≥ A, g n ≤ H := Nat.find_spec hex
  refine ⟨H, ⟨A, hA⟩, ?_⟩
  intro B
  by_contra! hno
  have hlt : ∀ n ≥ max A B, g n < H := by
    intro n hn
    exact lt_of_le_of_ne (hA n ((le_max_left _ _).trans hn))
      (hno n ((le_max_right _ _).trans hn))
  have hp := hlt (max A B) le_rfl
  have hsm : ∃ a : ℕ, ∀ n ≥ a, g n ≤ H-1 :=
    ⟨max A B, fun n hn => by have := hlt n hn; omega⟩
  have hmin : H ≤ H-1 := Nat.find_min' hex hsm
  omega

/-- Bounded positive backwards steps from every late maximum give bounded
forward distance to a maximum from every late starting point. -/
theorem syndetic_of_descent (g : ℕ → ℕ) (H A B : ℕ)
    (hrec : ∀ a : ℕ, ∃ n ≥ a, g n = H)
    (hdesc : ∀ n ≥ A, g n = H → ∃ b : ℕ, 0 < b ∧ b ≤ B ∧ b ≤ n ∧ g (n-b) = H) :
    ∀ a ≥ A, ∃ j ≤ B, g (a+j) = H := by
  classical
  intro a ha
  let n := Nat.find (hrec a)
  have hn : a ≤ n ∧ g n = H := Nat.find_spec (hrec a)
  have hnear : n ≤ a+B := by
    by_contra! hfar
    obtain ⟨b, hb, hbB, hbn, htop⟩ := hdesc n (ha.trans hn.1) hn.2
    have hmin : n ≤ n-b := Nat.find_min' (hrec a) ⟨by omega, htop⟩
    omega
  refine ⟨n-a, by omega, ?_⟩
  have he : a+(n-a)=n := by omega
  simpa only [he] using hn.2

/-- If a rank rise forces the appended denomination to occur in an optimizer,
more test denominations than the support size give backwards descent. -/
theorem descent_of_omitted_coin (g : ℕ → ℕ) (tags : ℕ → Finset ℕ)
    (steps : Finset ℕ) (K H A B : ℕ) (hcount : K < steps.card)
    (htags : ∀ n, (tags n).card ≤ K)
    (hstep : ∀ s ∈ steps, 0 < s ∧ s ≤ B)
    (hmax : ∀ n ≥ A, g n ≤ H)
    (hforce : ∀ n s, s ∈ steps → s ≤ n → g (n-s) < g n → s ∈ tags n) :
    ∀ n ≥ A+B, g n = H → ∃ b : ℕ, 0 < b ∧ b ≤ B ∧ b ≤ n ∧ g (n-b) = H := by
  intro n hn hg
  have hnot : ¬steps ⊆ tags n := fun ht => by
    have := (Finset.card_le_card ht).trans (htags n)
    omega
  have hex : ∃ b ∈ steps, b ∉ tags n := by
    by_contra! hall
    exact hnot hall
  obtain ⟨b, hb, hmiss⟩ := hex
  obtain ⟨hbpos, hbB⟩ := hstep b hb
  have hbn : b ≤ n := by omega
  have hlower : ¬g (n-b) < g n := fun h => hmiss (hforce n b hb hbn h)
  have hupper := hmax (n-b) (by omega)
  exact ⟨b, hbpos, hbB, hbn, by omega⟩

/-- Infrequent step failures along some arbitrarily long prefixes. -/
def RareFailures (f : ℕ → ℕ) (p : ℕ) : Prop :=
  ∀ B : ℕ, 0 < B → ∃ N : ℕ, 2*B ≤ N ∧
    2*B*((Finset.range N).filter (fun n => f (n+p) ≠ f n)).card < N

/-- Counting unit-sized changes converts small Cesàro sums into sparse failures. -/
theorem rareFailures_of_small_sums (f : ℕ → ℕ) (p : ℕ)
    (hsmall : ∀ B : ℕ, 0 < B → ∃ N : ℕ, 2*B ≤ N ∧
      (2*(B:ℝ))*(∑ n ∈ Finset.range N, |(f (n+p):ℝ)-(f n:ℝ)|) < (N:ℝ)) :
    RareFailures f p := by
  classical
  intro B hB
  obtain ⟨N, hN, hval⟩ := hsmall B hB
  let bad := (Finset.range N).filter (fun n => f (n+p) ≠ f n)
  have hcount : (bad.card:ℝ) ≤ ∑ n ∈ Finset.range N, |(f (n+p):ℝ)-(f n:ℝ)| := by
    calc
      (bad.card:ℝ) = ∑ _n ∈ bad, (1:ℝ) := by simp
      _ ≤ ∑ n ∈ bad, |(f (n+p):ℝ)-(f n:ℝ)| := by
        apply Finset.sum_le_sum
        intro n hn
        have hne : f (n+p) ≠ f n := (Finset.mem_filter.mp hn).2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hi : f (n+p)+1 ≤ f n := by omega
          have hr : (f (n+p):ℝ)+1 ≤ (f n:ℝ) := by exact_mod_cast hi
          rw [abs_of_nonpos (by linarith : (f (n+p):ℝ)-(f n:ℝ) ≤ 0)]
          linarith
        · have hi : f n+1 ≤ f (n+p) := by omega
          have hr : (f n:ℝ)+1 ≤ (f (n+p):ℝ) := by exact_mod_cast hi
          rw [abs_of_nonneg (by linarith : 0 ≤ (f (n+p):ℝ)-(f n:ℝ))]
          linarith
      _ ≤ ∑ n ∈ Finset.range N, |(f (n+p):ℝ)-(f n:ℝ)| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => abs_nonneg _)
  refine ⟨N, hN, ?_⟩
  have hh := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hcount (show (0:ℝ) ≤ 2*B by positivity)) hval
  change 2*B*bad.card < N
  exact_mod_cast hh

private theorem block_lower_bound (P : ℕ → Prop) [DecidablePred P]
    (B N : ℕ) (hhit : ∀ t : ℕ, ∃ j < B, P (t+j)) :
    N / B ≤ ((Finset.range N).filter P).card := by
  classical
  choose pick hpick using hhit
  let F : Fin (N/B) → ↥((Finset.range N).filter P) := fun i =>
    ⟨i.val*B + pick (i.val*B), Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
      have hlt := (hpick (i.val*B)).1
      have hle := Nat.mul_le_mul_right B (show i.val+1 ≤ N/B from i.isLt)
      have hdiv := Nat.div_mul_le_self N B
      rw [Nat.add_mul, Nat.one_mul] at hle
      omega), (hpick _).2⟩⟩
  have hinj : Function.Injective F := by
    intro i j h
    have heq : i.val*B + pick (i.val*B) = j.val*B + pick (j.val*B) := congrArg Subtype.val h
    have hi := (hpick (i.val*B)).1
    have hj := (hpick (j.val*B)).1
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with hlt | he | hgt
    · have hh := Nat.mul_le_mul_right B (show i.val+1 ≤ j.val from hlt)
      rw [Nat.add_mul, Nat.one_mul] at hh
      omega
    · exact he
    · have hh := Nat.mul_le_mul_right B (show j.val+1 ≤ i.val from hgt)
      rw [Nat.add_mul, Nat.one_mul] at hh
      omega
  simpa using Fintype.card_le_of_injective F hinj

theorem long_flat_windows (f : ℕ → ℕ) (p : ℕ) (hrare : RareFailures f p) (B : ℕ) :
    ∃ t : ℕ, ∀ j < B, f (t+j+p) = f (t+j) := by
  classical
  by_cases hb : B = 0
  · exact ⟨0, by simp [hb]⟩
  by_contra! hhit
  obtain ⟨N, hN, hn⟩ := hrare B (by omega)
  have hcount := block_lower_bound (fun n => f (n+p) ≠ f n) B N hhit
  have hmul := Nat.mul_le_mul_right (2*B) hcount
  have hmod := Nat.mod_lt N (by omega : 0 < B)
  have hdiv := Nat.div_add_mod N B
  have hident : (N/B)*(2*B) = 2*(B*(N/B)) := by ring
  have hcomm : ((Finset.range N).filter (fun n => f (n+p) ≠ f n)).card*(2*B) =
      2*B*((Finset.range N).filter (fun n => f (n+p) ≠ f n)).card := Nat.mul_comm _ _
  rw [hident, hcomm] at hmul
  omega

private theorem nearby_multiple (a d : ℕ) (hd : 0 < d) :
    ∃ j : ℕ, a ≤ j*d ∧ j*d ≤ a+d := by
  refine ⟨a/d+1, ?_, ?_⟩ <;>
    have h₁ := Nat.mod_lt a hd <;> have h₂ := Nat.div_add_mod a d <;>
    have h₃ := Nat.div_mul_le_self a d <;>
    rw [Nat.add_mul, Nat.one_mul] <;> rw [Nat.mul_comm d (a/d)] at h₂ <;> omega

/-- On class zero, a very long flat window contradicts a full low arithmetic
progression when the maximum is attained at bounded distance. -/
theorem no_submaximal_progression (f : ℕ → ℕ) (p H A B : ℕ) (hp : 0 < p)
    (hrare : RareFailures f p)
    (htop : ∀ a ≥ A, ∃ j ≤ B, f (p*(a+j)) = H)
    (u d : ℕ) (hd : 0 < d) : ¬∀ j : ℕ, f (p*(u+j*d)) < H := by
  intro hlow
  let L := A+B+u+d+2
  obtain ⟨t, hflat⟩ := long_flat_windows f p hrare ((L+1)*p)
  obtain ⟨b, htb, hbt⟩ := nearby_multiple t p hp
  obtain ⟨v, hvB, hv⟩ := htop (b+A) (by omega)
  obtain ⟨j, hjb, hjb'⟩ := nearby_multiple b d hd
  have hconst (i : ℕ) (hi : i ≤ L) : f (p*(b+i)) = f (p*b) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hbase : t ≤ p*(b+i) := by
        rw [Nat.mul_add, Nat.mul_comm p b]
        omega
      have hmult := Nat.mul_le_mul_right p (show i+1 ≤ L from hi)
      rw [Nat.add_mul, Nat.one_mul] at hmult
      have hwin : p*(b+i)-t < (L+1)*p := by
        rw [Nat.mul_add, Nat.mul_comm p b, Nat.mul_comm p i, Nat.add_mul, Nat.one_mul]
        omega
      have he := hflat (p*(b+i)-t) hwin
      have hloc : t+(p*(b+i)-t)=p*(b+i) := by omega
      rw [hloc] at he
      have hstep : p*(b+(i+1)) = p*(b+i)+p := by ring
      rw [hstep, he]
      exact ih (by omega)
  have h1 := hconst (A+v) (by dsimp [L]; omega)
  have h2 := hconst (u+j*d-b) (by dsimp [L]; omega)
  have he : b+(u+j*d-b)=u+j*d := by omega
  rw [he] at h2
  rw [Nat.add_assoc] at hv
  have hl := hlow j
  omega

end OMA.CoinPeriodProfile489584


/- Append after the archived ConditionalClassification, FiniteKernel, and
PeriodProfile sources. This file uses their existing definitions unchanged. -/

namespace OMA.CoinProfileAssembly489584

open OMA.S_mo_489584 OMA.CoinMaximum489584 OMA.CoinFiniteKernel489584
open OMA.CoinPeriodProfile489584

private theorem many_positive_steps (P : ℕ → Prop)
    (hinf : ∀ a : ℕ, ∃ s > a, P s) (K : ℕ) :
    ∃ T : Finset ℕ, K ≤ T.card ∧ ∀ s ∈ T, 0 < s ∧ P s := by
  classical
  induction K with
  | zero => exact ⟨∅, by simp, by simp⟩
  | succ K ih =>
    obtain ⟨T, hc, hall⟩ := ih
    obtain ⟨s, hs, hP⟩ := hinf (T.sup id)
    have hnot : s ∉ T := by
      intro hm
      have hle : s ≤ T.sup id := Finset.le_sup (f := id) hm
      omega
    refine ⟨insert s T, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hnot]
      omega
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl | hmem
      · exact ⟨by omega, hP⟩
      · exact hall a hmem

private theorem forced_scaled_member {S : Set ℕ} (hu : UniqueSSR S)
    (R : ℕ → Multiset ℕ) (hR : ∀ n, IsShortest S n (R n))
    (p n s : ℕ) (hs : s ≤ n) (hcoin : p*s ∈ S)
    (hlt : (R (p*(n-s))).card < (R (p*n)).card) : p*s ∈ R (p*n) := by
  let T := p*s ::ₘ R (p*(n-s))
  have hT : IsRep S (p*n) T := by
    refine ⟨?_, ?_⟩
    · intro a ha
      rcases Multiset.mem_cons.mp ha with rfl | hmem
      · exact hcoin
      · exact (hR _).1.1 a hmem
    · change (p*s ::ₘ R (p*(n-s))).sum = p*n
      rw [Multiset.sum_cons, (hR _).1.2, ← Nat.mul_add]
      congr 1
      omega
  have hcard : T.card = (R (p*n)).card := by
    have hmin := (hR (p*n)).2 T hT
    have hc : T.card = (R (p*(n-s))).card+1 := Multiset.card_cons _ _
    omega
  have hshort : IsShortest S (p*n) T :=
    ⟨hT, fun V hV => hcard.trans_le ((hR _).2 V hV)⟩
  have he := shortest_unique hu hshort (hR _)
  rw [← he]
  exact Multiset.mem_cons_self _ _

/-- The period and zero-class profile required by the counting argument,
starting from the actual unique shortest payments and the Cesàro-distance
properties. The tail alphabet need not supply its own unique shortest payments. -/
theorem zero_class_profile {S : Set ℕ} (hu : UniqueSSR S)
    (hinf : ∀ a : ℕ, ∃ s > a, s ∈ S)
    (R : ℕ → Multiset ℕ) (hR : ∀ n, IsShortest S n (R n))
    (K : ℕ) (hK : ∀ n, (R n).card ≤ K)
    (D : AdditiveDistance) (hrefl : ∀ n, D.dist n n = 0)
    (htail : ∀ e : ℝ, 0 < e → ∃ a : ℕ, ∀ s ∈ S, a ≤ s → D.dist 0 s < e)
    (hrare : ∀ p : ℕ, D.dist 0 p = 0 → RareFailures (fun n => (R n).card) p) :
    ∃ p H : ℕ, 0 < p ∧ (∃ a : ℕ, ∀ s ∈ S, a ≤ s → p ∣ s) ∧
      (∃ a : ℕ, ∀ n ≥ a, (R (p*n)).card ≤ H) ∧
      ∀ u d : ℕ, 0 < d → ¬∀ j : ℕ, (R (p*(u+j*d))).card < H := by
  classical
  have hc : ∀ n, Reach D S K n := by
    intro n
    exact ⟨R n, (hR n).1.1, hK n, by rw [(hR n).1.2]; exact hrefl n⟩
  obtain ⟨a, ha⟩ := eventually_coins_in_kernel D S htail ⟨K, hc⟩
  obtain ⟨s₀, hsa, hs₀⟩ := hinf a
  let C : ℕ → Prop := fun n => D.dist 0 n = 0
  have hcadd (x y : ℕ) (hx : C x) (hy : C y) : C (x+y) := by
    have hshift : D.dist x (x+y) = D.dist 0 y := by
      simpa [Nat.add_comm y x] using D.shift 0 y x
    change D.dist 0 x = 0 at hx
    change D.dist 0 y = 0 at hy
    change D.dist 0 (x+y) = 0
    have htri := D.triangle 0 x (x+y)
    linarith [D.nonneg 0 (x+y)]
  have hcsub (x y : ℕ) (hle : y ≤ x) (hx : C x) (hy : C y) : C (x-y) := by
    have hshift := D.shift 0 (x-y) y
    rw [Nat.zero_add, Nat.sub_add_cancel hle] at hshift
    change D.dist 0 x = 0 at hx
    change D.dist 0 y = 0 at hy
    change D.dist 0 (x-y) = 0
    have htri := D.triangle y 0 x
    linarith [D.nonneg 0 (x-y), D.symm y 0]
  obtain ⟨p, hp, hCp, hdiv⟩ := least_positive_kernel_period C (hrefl 0) hcadd hcsub
    ⟨s₀, by omega, ha s₀ hs₀ (by omega)⟩
  have hlarge (s : ℕ) (hs : s ∈ S) (has : a ≤ s) : p ∣ s := (hdiv s).1 (ha s hs has)
  let g := fun n : ℕ => (R (p*n)).card
  obtain ⟨H, ⟨A, hA⟩, hrec⟩ := exists_eventual_height g K (fun n => hK (p*n))
  have hmany (n : ℕ) : ∃ z > n, p*z ∈ S := by
    obtain ⟨s, hbig, hs⟩ := hinf (max a (p*n))
    obtain ⟨z, hz⟩ := hlarge s hs ((le_max_left _ _).trans (Nat.le_of_lt hbig))
    refine ⟨z, ?_, hz ▸ hs⟩
    by_contra! hzn
    have hh := Nat.mul_le_mul_left p hzn
    have hle := le_max_right a (p*n)
    omega
  obtain ⟨steps, hnum, hsteps⟩ := many_positive_steps (fun z => p*z ∈ S) hmany (K+1)
  let B := steps.sup id
  let tags := fun n : ℕ => steps.filter (fun s => p*s ∈ R (p*n))
  have hinj : Function.Injective (fun s : ℕ => p*s) := by
    intro s t heq
    exact Nat.eq_of_mul_eq_mul_left hp heq
  have htags (n : ℕ) : (tags n).card ≤ K := by
    let U := (tags n).image (fun s => p*s)
    have hsupp : U.val ≤ R (p*n) := (Multiset.le_iff_subset U.nodup).2 (by
      intro z hz
      obtain ⟨s, hs, hmul⟩ := Finset.mem_image.mp (show z ∈ U from hz)
      exact hmul ▸ (Finset.mem_filter.mp hs).2)
    have hh : U.card ≤ (R (p*n)).card := Multiset.card_le_card hsupp
    have hsize : U.card = (tags n).card := Finset.card_image_of_injective _ hinj
    exact hsize ▸ hh.trans (hK _)
  have hforce (n s : ℕ) (hs : s ∈ steps) (hle : s ≤ n) (hlt : g (n-s) < g n) : s ∈ tags n :=
    Finset.mem_filter.mpr ⟨hs, forced_scaled_member hu R hR p n s hle (hsteps s hs).2 hlt⟩
  have hpos (s : ℕ) (hs : s ∈ steps) : 0 < s ∧ s ≤ B :=
    ⟨(hsteps s hs).1, Finset.le_sup (f := id) hs⟩
  have hdesc := descent_of_omitted_coin g tags steps K H A B (by omega) htags hpos hA hforce
  have htop := syndetic_of_descent g H (A+B) B hrec hdesc
  refine ⟨p, H, hp, ⟨a, hlarge⟩, ⟨A, hA⟩, ?_⟩
  exact no_submaximal_progression (fun n => (R n).card) p H (A+B) B hp (hrare p hCp) htop

end OMA.CoinProfileAssembly489584


/- Append after ConditionalClassification. These two elementary endpoint
lemmas give the unbounded alphabet and the height H≥2 from the actual source. -/
namespace OMA.CoinProfileEndpoints489584

open OMA.S_mo_489584 OMA.CoinMaximum489584

private theorem sum_cap (T : Multiset ℕ) (a : ℕ) (h : ∀ s ∈ T, s ≤ a) :
    T.sum ≤ T.card*a := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons s U ih =>
    have hs := h s (Multiset.mem_cons_self _ _)
    have hu := ih (fun b hb => h b (Multiset.mem_cons.mpr (Or.inr hb)))
    simp only [Multiset.sum_cons, Multiset.card_cons, Nat.succ_mul]
    omega

theorem denominations_unbounded_of_bounded_payments {S : Set ℕ}
    (R : ℕ → Multiset ℕ) (hR : ∀ n, IsShortest S n (R n))
    (K : ℕ) (hK : ∀ n, (R n).card ≤ K) : ∀ a : ℕ, ∃ s > a, s ∈ S := by
  intro a
  by_contra! hno
  let n := K*a+1
  have hall (s : ℕ) (hs : s ∈ R n) : s ≤ a := by
    by_contra! hgt
    exact (hno s hgt) ((hR n).1.1 s hs)
  have hsum := (sum_cap (R n) a hall).trans (Nat.mul_le_mul_right a (hK n))
  rw [(hR n).1.2] at hsum
  dsimp [n] at hsum
  omega

private theorem low_payment_mem {T : Multiset ℕ} (hpos : 0 < T.sum) (hc : T.card ≤ 1) :
    T.sum ∈ T := by
  induction T using Multiset.induction_on with
  | empty => simp at hpos
  | cons a U ih =>
    have hcard : U.card = 0 := by rw [Multiset.card_cons] at hc; omega
    have hz := Multiset.card_eq_zero.mp hcard
    subst U
    simp

theorem height_at_least_two_of_unbounded_gaps {S : Set ℕ}
    (hgap : ∀ D : ℕ, ∃ a ∈ S, ∀ c ∈ S, a < c → a+D < c)
    (R : ℕ → Multiset ℕ) (hR : ∀ n, IsShortest S n (R n))
    (p H A : ℕ) (hp : 0 < p) (hA : ∀ n ≥ A, (R (p*n)).card ≤ H) : 2 ≤ H := by
  by_contra! hsmall
  obtain ⟨a, _, hgap'⟩ := hgap (p*(A+1))
  let n := a/p+A+1
  have hmul : p*n = a/p*p+p*(A+1) := by dsimp [n]; ring
  have hdiv := Nat.div_add_mod a p
  rw [Nat.mul_comm p (a/p)] at hdiv
  have hmod := Nat.mod_lt a hp
  have ha0 := Nat.div_mul_le_self a p
  have hp' : p ≤ p*(A+1) := by
    have hh := Nat.mul_le_mul_left p (show 1 ≤ A+1 by omega)
    simpa using hh
  have hlt : a < p*n := by omega
  have hle : p*n ≤ a+p*(A+1) := by omega
  have hnA : A ≤ n := (Nat.le_add_left A (a/p)).trans (Nat.le_succ _)
  have hcard := hA n hnA
  have hpos : 0 < (R (p*n)).sum := by rw [(hR _).1.2]; omega
  have hmem := low_payment_mem hpos (by omega : (R (p*n)).card ≤ 1)
  have hcoin := (hR (p*n)).1.1 _ hmem
  rw [(hR _).1.2] at hcoin
  exact (Nat.not_lt_of_ge hle) (hgap' _ hcoin hlt)

end OMA.CoinProfileEndpoints489584



open Filter Finset
open scoped Topology

namespace OMA.CoinCesaro489584

noncomputable def average (a : ℕ → ℝ) (N : ℕ) : ℝ :=
  (∑ n ∈ Finset.range N, a n) / (N : ℝ)

theorem average_nonneg (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (N : ℕ) :
    0 ≤ average a N := by
  exact div_nonneg (Finset.sum_nonneg (fun n _ => ha n)) (Nat.cast_nonneg N)

theorem average_le (a : ℕ → ℝ) (h : ℝ)
    (ha : ∀ n, 0 ≤ a n ∧ a n ≤ h) (N : ℕ) : average a N ≤ h := by
  have hh : 0 ≤ h := (ha 0).1.trans (ha 0).2
  by_cases hn : N = 0
  · subst N
    simpa [average] using hh
  · have hp : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    apply (div_le_iff₀ hp).mpr
    calc
      (∑ n ∈ Finset.range N, a n) ≤ ∑ _n ∈ Finset.range N, h :=
        Finset.sum_le_sum (fun n _ => (ha n).2)
      _ = h * (N : ℝ) := by simp [mul_comm]

theorem average_shift_difference_le (a : ℕ → ℝ) (h : ℝ)
    (ha : ∀ n, 0 ≤ a n ∧ a n ≤ h) (N t : ℕ) :
    |average (fun n => a (n+t)) N - average a N| ≤ (t : ℝ) * h / (N : ℝ) := by
  have hleft := Finset.sum_range_add a t N
  have hright := Finset.sum_range_add a N t
  have hleftsum : (∑ n ∈ Finset.range N, a (t+n)) =
      ∑ n ∈ Finset.range N, a (n+t) := by
    apply Finset.sum_congr rfl
    intro n _
    rw [Nat.add_comm t n]
  have hrightsum : (∑ n ∈ Finset.range t, a (N+n)) =
      ∑ n ∈ Finset.range t, a (n+N) := by
    apply Finset.sum_congr rfl
    intro n _
    rw [Nat.add_comm N n]
  rw [Nat.add_comm t N, hleftsum] at hleft
  rw [hrightsum] at hright
  have hid :
      (∑ n ∈ Finset.range N, a (n+t)) + (∑ n ∈ Finset.range t, a n) =
      (∑ n ∈ Finset.range N, a n) + (∑ n ∈ Finset.range t, a (n+N)) := by
    linarith
  have hzero : 0 ≤ ∑ n ∈ Finset.range t, a n :=
    Finset.sum_nonneg (fun n _ => (ha n).1)
  have hzero' : 0 ≤ ∑ n ∈ Finset.range t, a (n+N) :=
    Finset.sum_nonneg (fun n _ => (ha (n+N)).1)
  have hupper : (∑ n ∈ Finset.range t, a n) ≤ (t : ℝ) * h := by
    calc
      _ ≤ ∑ _n ∈ Finset.range t, h := Finset.sum_le_sum (fun n _ => (ha n).2)
      _ = _ := by simp
  have hupper' : (∑ n ∈ Finset.range t, a (n+N)) ≤ (t : ℝ) * h := by
    calc
      _ ≤ ∑ _n ∈ Finset.range t, h := Finset.sum_le_sum (fun n _ => (ha (n+N)).2)
      _ = _ := by simp
  have hb : |(∑ n ∈ Finset.range N, a (n+t)) -
      (∑ n ∈ Finset.range N, a n)| ≤ (t : ℝ) * h := by
    apply abs_le.mpr
    constructor <;> linarith
  unfold average
  rw [← sub_div, abs_div, show |(N : ℝ)| = (N : ℝ) from
    abs_of_nonneg (Nat.cast_nonneg N)]
  exact div_le_div_of_nonneg_right hb (Nat.cast_nonneg N)

theorem average_shift_difference_tendsto_zero (a : ℕ → ℝ) (h : ℝ)
    (ha : ∀ n, 0 ≤ a n ∧ a n ≤ h) (t : ℕ) :
    Tendsto (fun N => average (fun n => a (n+t)) N - average a N) atTop (𝓝 0) := by
  have hi : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hb : Tendsto (fun N : ℕ => (t : ℝ) * h / (N : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds.mul hi :
      Tendsto (fun N : ℕ => ((t : ℝ) * h) * (N : ℝ)⁻¹) atTop (𝓝 (((t : ℝ) * h) * 0)))
  have hz := squeeze_zero
    (fun N => abs_nonneg (average (fun n => a (n+t)) N - average a N))
    (fun N => average_shift_difference_le a h ha N t) hb
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hz)

noncomputable def averagedDistance (f : ℕ → ℝ) (N i j : ℕ) : ℝ :=
  average (fun n => |f (n+i) - f (n+j)|) N

private theorem abs_difference_bounds (f : ℕ → ℝ) (h : ℝ)
    (hf : ∀ n, 0 ≤ f n ∧ f n ≤ h) (i j n : ℕ) :
    0 ≤ |f (n+i) - f (n+j)| ∧ |f (n+i) - f (n+j)| ≤ h := by
  refine ⟨abs_nonneg _, abs_le.mpr ?_⟩
  constructor <;> linarith [(hf (n+i)).1, (hf (n+i)).2, (hf (n+j)).1, (hf (n+j)).2]

theorem averagedDistance_bounds (f : ℕ → ℝ) (h : ℝ)
    (hf : ∀ n, 0 ≤ f n ∧ f n ≤ h) (N i j : ℕ) :
    0 ≤ averagedDistance f N i j ∧ averagedDistance f N i j ≤ h := by
  exact ⟨average_nonneg _ (fun n => (abs_difference_bounds f h hf i j n).1) N,
    average_le _ h (abs_difference_bounds f h hf i j) N⟩

theorem averagedDistance_triangle (f : ℕ → ℝ) (N i j k : ℕ) :
    averagedDistance f N i k ≤ averagedDistance f N i j + averagedDistance f N j k := by
  unfold averagedDistance average
  rw [← add_div, ← Finset.sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  exact Finset.sum_le_sum (fun n _ => abs_sub_le (f (n+i)) (f (n+j)) (f (n+k)))

/-- One diagonal subsequence gives every translated mean distance a limit. -/
theorem exists_distance_limits (f : ℕ → ℝ) (h : ℝ)
    (hf : ∀ n, 0 ≤ f n ∧ f n ≤ h) :
    ∃ (d : (ℕ × ℕ) → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      (∀ i j, Tendsto (fun N => averagedDistance f (φ N) i j) atTop (𝓝 (d (i,j)))) ∧
      (∀ i j, 0 ≤ d (i,j) ∧ d (i,j) ≤ h) := by
  let a (N : ℕ) (ij : ℕ × ℕ) : ℝ := averagedDistance f N ij.1 ij.2
  have hc : IsCompact (Set.Icc (fun _ : ℕ × ℕ => (0 : ℝ)) (fun _ => h)) := isCompact_Icc
  have hm (N : ℕ) : a N ∈ Set.Icc (fun _ : ℕ × ℕ => (0 : ℝ)) (fun _ => h) := by
    constructor
    · intro ij
      exact (averagedDistance_bounds f h hf N ij.1 ij.2).1
    · intro ij
      exact (averagedDistance_bounds f h hf N ij.1 ij.2).2
  obtain ⟨d, hd, φ, hφ, hlim⟩ := hc.tendsto_subseq hm
  refine ⟨d, φ, hφ, ?_, ?_⟩
  · intro i j
    exact ((continuous_apply (i,j)).tendsto d).comp hlim
  · intro i j
    exact ⟨hd.1 (i,j), hd.2 (i,j)⟩

/-- The subsequential distance is reflexive, symmetric, satisfies the triangle
inequality, and is invariant under every simultaneous natural translation. -/
theorem distance_properties_of_limits (f : ℕ → ℝ) (h : ℝ)
    (hf : ∀ n, 0 ≤ f n ∧ f n ≤ h)
    (d : (ℕ × ℕ) → ℝ) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hlim : ∀ i j, Tendsto (fun N => averagedDistance f (φ N) i j) atTop (𝓝 (d (i,j)))) :
    (∀ i, d (i,i) = 0) ∧
    (∀ i j, d (i,j) = d (j,i)) ∧
    (∀ i j k, d (i,k) ≤ d (i,j) + d (j,k)) ∧
    (∀ i j t, d (i+t,j+t) = d (i,j)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    have hz : Tendsto (fun N => averagedDistance f (φ N) i i) atTop (𝓝 0) := by
      simpa [averagedDistance, average] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    exact tendsto_nhds_unique (hlim i i) hz
  · intro i j
    have he : Tendsto (fun N => averagedDistance f (φ N) i j) atTop (𝓝 (d (j,i))) := by
      simpa [averagedDistance, abs_sub_comm] using hlim j i
    exact tendsto_nhds_unique (hlim i j) he
  · intro i j k
    exact le_of_tendsto_of_tendsto (hlim i k) ((hlim i j).add (hlim j k))
      (Filter.Eventually.of_forall (fun N => averagedDistance_triangle f (φ N) i j k))
  · intro i j t
    have hs := (average_shift_difference_tendsto_zero
      (fun n => |f (n+i)-f (n+j)|) h (abs_difference_bounds f h hf i j) t).comp hφ.tendsto_atTop
    have hz : Tendsto (fun N => averagedDistance f (φ N) (i+t) (j+t) -
        averagedDistance f (φ N) i j) atTop (𝓝 0) := by
      simpa [averagedDistance, Function.comp_def, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hs
    have he := tendsto_nhds_unique ((hlim (i+t) (j+t)).sub (hlim i j)) hz
    linarith

end OMA.CoinCesaro489584



namespace OMA.CoinFiniteBudget489584

/-- A bound on all finite sums gives convergence to zero along denominations. -/
theorem tail_small_of_finite_budget (S : Set ℕ) (w : ℕ → ℝ) (B : ℝ)
    (hbudget : ∀ T : Finset ℕ, (∀ s ∈ T, s ∈ S) → ∑ s ∈ T, w s ≤ B) :
    ∀ e : ℝ, 0 < e → ∃ a : ℕ, ∀ s ∈ S, a ≤ s → w s < e := by
  classical
  intro e he
  by_contra! hfail
  have many (k : ℕ) : ∃ T : Finset ℕ, T.card = k ∧ ∀ s ∈ T, s ∈ S ∧ e ≤ w s := by
    induction k with
    | zero => exact ⟨∅, by simp, by simp⟩
    | succ k ih =>
      obtain ⟨T, hc, hall⟩ := ih
      obtain ⟨s, hs, hbound, hweight⟩ := hfail (T.sup id + 1)
      have hnot : s ∉ T := by
        intro hm
        have hle : s ≤ T.sup id := Finset.le_sup (f := id) hm
        omega
      refine ⟨insert s T, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hnot, hc]
      · intro t ht
        rcases Finset.mem_insert.mp ht with rfl | ht
        · exact ⟨hs, hweight⟩
        · exact hall t ht
  obtain ⟨k, hk⟩ := exists_nat_gt (B/e)
  have hbig : B < (k:ℝ)*e := (div_lt_iff₀ he).mp hk
  obtain ⟨T, hcard, hall⟩ := many k
  have hsum : (k:ℝ)*e ≤ ∑ s ∈ T, w s := by
    calc
      (k:ℝ)*e = ∑ _s ∈ T, e := by simp [hcard, nsmul_eq_mul]
      _ ≤ ∑ s ∈ T, w s := Finset.sum_le_sum (fun s hs => (hall s hs).2)
  exact (not_lt_of_ge (hsum.trans (hbudget T (fun s hs => (hall s hs).1)))) hbig

/-- Each distinct denomination in a normal multiset consumes one of its slots. -/
theorem sum_membership_le_card (T : Finset ℕ) (M : Multiset ℕ) :
    (∑ s ∈ T, if s ∈ M then (1:ℝ) else 0) ≤ (M.card:ℝ) := by
  classical
  let U := T.filter (fun s => s ∈ M)
  have hsub : U.val ≤ M := (Multiset.le_iff_subset U.nodup).2 (by
    intro s hs
    exact (Finset.mem_filter.mp (show s ∈ U from hs)).2)
  have hcard : U.card ≤ M.card := Multiset.card_le_card hsub
  calc
    (∑ s ∈ T, if s ∈ M then (1:ℝ) else 0) = ∑ _s ∈ U, (1:ℝ) := by
      simp only [U, Finset.sum_filter]
    _ = (U.card:ℝ) := by simp
    _ ≤ (M.card:ℝ) := by exact_mod_cast hcard

end OMA.CoinFiniteBudget489584


/- Append after ConditionalClassification, CesaroDistance, and FiniteBudget.
The cardinalities, coin membership, and uniqueness below use original payments. -/

namespace OMA.CoinCesaroBudget489584

open Filter Topology OMA.S_mo_489584 OMA.CoinMaximum489584
open OMA.CoinCesaro489584 OMA.CoinFiniteBudget489584

noncomputable section

def occupancy (R : ℕ → Multiset ℕ) (s n : ℕ) : ℝ := if s ∈ R n then 1 else 0

def realRank (R : ℕ → Multiset ℕ) (n : ℕ) : ℝ := (R n).card

/-- The positive increment is exactly the event that the appended coin occurs
in the new unique optimum. -/
theorem absolute_rank_change {S : Set ℕ} (hu : UniqueSSR S) (R : ℕ → Multiset ℕ)
    (hR : ∀ n, IsShortest S n (R n)) (s : ℕ) (hs : s ∈ S) (n : ℕ) :
    |realRank R n-realRank R (n+s)| =
      2*occupancy R s (n+s) - (realRank R (n+s)-realRank R n) := by
  let T := s ::ₘ R n
  have hT : IsRep S (n+s) T := by
    refine ⟨?_, ?_⟩
    · intro a ha
      rcases Multiset.mem_cons.mp ha with rfl | hm
      · exact hs
      · exact (hR n).1.1 a hm
    · change (s ::ₘ R n).sum = n+s
      rw [Multiset.sum_cons, (hR n).1.2, Nat.add_comm]
  have hupper : (R (n+s)).card ≤ (R n).card+1 := by
    simpa only [T, Multiset.card_cons] using (hR _).2 T hT
  by_cases hhit : s ∈ R (n+s)
  · obtain ⟨U, hU⟩ := Multiset.exists_cons_of_mem hhit
    have hsum := (hR (n+s)).1.2
    rw [hU, Multiset.sum_cons] at hsum
    have hrep : IsRep S n U := by
      refine ⟨?_, by omega⟩
      intro a ha
      apply (hR (n+s)).1.1
      rw [hU]
      exact Multiset.mem_cons.mpr (Or.inr ha)
    have hmin := (hR n).2 U hrep
    have hcard : (R (n+s)).card = U.card+1 := by rw [hU, Multiset.card_cons]
    have he : (R (n+s)).card = (R n).card+1 := by omega
    have hreal : realRank R (n+s) = realRank R n+1 := by
      unfold realRank
      exact_mod_cast he
    rw [hreal, occupancy, if_pos hhit, abs_of_nonpos (by linarith)]
    ring
  · have hlow : (R (n+s)).card ≤ (R n).card := by
      by_contra! hgt
      have hcard : T.card = (R (n+s)).card := by
        change (s ::ₘ R n).card = _
        rw [Multiset.card_cons]
        omega
      have hshort : IsShortest S (n+s) T := ⟨hT, fun V hV => hcard.trans_le ((hR _).2 V hV)⟩
      have heq := shortest_unique hu hshort (hR _)
      apply hhit
      rw [← heq]
      exact Multiset.mem_cons_self _ _
    have hr : realRank R (n+s) ≤ realRank R n := by
      unfold realRank
      exact_mod_cast hlow
    rw [occupancy, if_neg hhit, abs_of_nonneg (by linarith)]
    ring

private theorem average_change_identity {S : Set ℕ} (hu : UniqueSSR S)
    (R : ℕ → Multiset ℕ) (hR : ∀ n, IsShortest S n (R n)) (s : ℕ) (hs : s ∈ S) (N : ℕ) :
    averagedDistance (realRank R) N 0 s =
      2*average (fun n => occupancy R s (n+s)) N -
        (average (fun n => realRank R (n+s)) N - average (realRank R) N) := by
  have hsum : (∑ n ∈ Finset.range N, |realRank R n-realRank R (n+s)|) =
      ∑ n ∈ Finset.range N, (2*occupancy R s (n+s)-(realRank R (n+s)-realRank R n)) :=
    Finset.sum_congr rfl (fun n _ => absolute_rank_change hu R hR s hs n)
  unfold averagedDistance OMA.CoinCesaro489584.average
  simp only [Nat.add_zero]
  rw [hsum]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

private theorem finite_occupancy_bound (R : ℕ → Multiset ℕ) (K : ℕ)
    (hK : ∀ n, (R n).card ≤ K) (T : Finset ℕ) (N : ℕ) :
    ∑ s ∈ T, 2*average (occupancy R s) N ≤ 2*(K:ℝ) := by
  classical
  by_cases hz : N = 0
  · subst N
    simp [OMA.CoinCesaro489584.average] <;> positivity
  have hp : 0 < (N:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hz)
  have htotal : (∑ n ∈ Finset.range N, ∑ s ∈ T, occupancy R s n) ≤ (N:ℝ)*K := by
    calc
      _ ≤ ∑ _n ∈ Finset.range N, (K:ℝ) := by
        apply Finset.sum_le_sum
        intro n _
        exact (sum_membership_le_card T (R n)).trans (by exact_mod_cast hK n)
      _ = _ := by simp [nsmul_eq_mul]
  have hfrac : (∑ n ∈ Finset.range N, ∑ s ∈ T, occupancy R s n)/(N:ℝ) ≤ K := by
    apply (div_le_iff₀ hp).mpr
    simpa only [mul_comm (K:ℝ) (N:ℝ)] using htotal
  unfold OMA.CoinCesaro489584.average
  rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_comm]
  linarith

/-- Finite total distance budget for denominations along the same extracted
Cesàro subsequence used for the additive distance. -/
theorem finite_distance_budget {S : Set ℕ} (hu : UniqueSSR S) (R : ℕ → Multiset ℕ)
    (hR : ∀ n, IsShortest S n (R n)) (K : ℕ) (hK : ∀ n, (R n).card ≤ K)
    (d : ℕ × ℕ → ℝ) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hlim : ∀ i j, Tendsto (fun n => averagedDistance (realRank R) (φ n) i j)
      atTop (𝓝 (d (i,j)))) (T : Finset ℕ) (hT : ∀ s ∈ T, s ∈ S) :
    ∑ s ∈ T, d (0,s) ≤ 2*(K:ℝ) := by
  classical
  have hphi : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have hrank (n : ℕ) : 0 ≤ realRank R n ∧ realRank R n ≤ (K:ℝ) := by
    unfold realRank
    exact ⟨by positivity, by exact_mod_cast hK n⟩
  have hsingle (s : ℕ) (hs : s ∈ S) :
      Tendsto (fun j => 2*average (occupancy R s) (φ j)) atTop (𝓝 (d (0,s))) := by
    have hocc (n : ℕ) : 0 ≤ occupancy R s n ∧ occupancy R s n ≤ 1 := by
      by_cases hm : s ∈ R n <;> simp [occupancy, hm]
    have hdR := (average_shift_difference_tendsto_zero (realRank R) K hrank s).comp hphi
    have hdO := (average_shift_difference_tendsto_zero (occupancy R s) 1 hocc s).comp hphi
    have hexpr : Tendsto (fun j => averagedDistance (realRank R) (φ j) 0 s +
        (average (fun n => realRank R (n+s)) (φ j)-average (realRank R) (φ j)) -
        2*(average (fun n => occupancy R s (n+s)) (φ j)-average (occupancy R s) (φ j)))
        atTop (𝓝 (d (0,s))) := by
      simpa [Function.comp_def] using ((hlim 0 s).add hdR).sub (hdO.const_mul 2)
    apply hexpr.congr'
    filter_upwards with j
    rw [average_change_identity hu R hR s hs]
    ring
  have hsum : Tendsto (fun j => ∑ s ∈ T, 2*average (occupancy R s) (φ j))
      atTop (𝓝 (∑ s ∈ T, d (0,s))) := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert a T ha ih =>
      have hs := hsingle a (hT a (Finset.mem_insert_self _ _))
      have hrest := ih (fun s hs => hT s (Finset.mem_insert_of_mem hs))
      simpa only [Finset.sum_insert ha] using hs.add hrest
  exact le_of_tendsto_of_tendsto' hsum tendsto_const_nhds
    (fun j => finite_occupancy_bound R K hK T (φ j))

theorem denomination_distance_tends_to_zero {S : Set ℕ} (hu : UniqueSSR S)
    (R : ℕ → Multiset ℕ) (hR : ∀ n, IsShortest S n (R n))
    (K : ℕ) (hK : ∀ n, (R n).card ≤ K) (d : ℕ × ℕ → ℝ)
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hlim : ∀ i j, Tendsto (fun n => averagedDistance (realRank R) (φ n) i j)
      atTop (𝓝 (d (i,j)))) :
    ∀ e : ℝ, 0 < e → ∃ a : ℕ, ∀ s ∈ S, a ≤ s → d (0,s) < e :=
  tail_small_of_finite_budget S (fun s => d (0,s)) (2*(K:ℝ))
    (finite_distance_budget hu R hR K hK d φ hφ hlim)

end
end OMA.CoinCesaroBudget489584


/- Append to ProfileCore. The subsequence and the translation distance are
constructed from the actual integer shortest-payment lengths. -/
namespace OMA.CoinProfileFromPayments489584

open Filter Topology OMA.S_mo_489584 OMA.CoinMaximum489584
open OMA.CoinFiniteKernel489584 OMA.CoinPeriodProfile489584
open OMA.CoinProfileAssembly489584 OMA.CoinProfileEndpoints489584
open OMA.CoinCesaro489584 OMA.CoinCesaroBudget489584

theorem rareFailures_of_zero_distance (f : ℕ → ℕ) (p : ℕ)
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hz : Tendsto (fun j => averagedDistance (fun n => (f n : ℝ)) (φ j) 0 p)
      atTop (𝓝 0)) : RareFailures f p := by
  apply rareFailures_of_small_sums
  intro B hB
  let a := fun j : ℕ =>
    (∑ n ∈ Finset.range (φ j), |(f (n+p) : ℝ) - (f n : ℝ)|) / (φ j : ℝ)
  have hzero : Tendsto a atTop (𝓝 0) := by
    simpa only [a, averagedDistance, OMA.CoinCesaro489584.average, Nat.add_zero, abs_sub_comm] using hz
  have hscaled : Tendsto (fun j => (2*(B:ℝ))*a j) atTop (𝓝 0) := by
    simpa only [mul_zero] using hzero.const_mul (2*(B:ℝ))
  have hlt : ∀ᶠ j in atTop, (2*(B:ℝ))*a j < 1 :=
    (tendsto_order.1 hscaled).2 1 zero_lt_one
  have hge : ∀ᶠ j in atTop, 2*B ≤ φ j :=
    hφ.tendsto_atTop.eventually (eventually_ge_atTop (2*B))
  obtain ⟨j, hj, hv⟩ := (hge.and hlt).exists
  have hpos : 0 < (φ j : ℝ) := by exact_mod_cast (show 0 < φ j by omega)
  have hfrac : ((2*(B:ℝ))*
      (∑ n ∈ Finset.range (φ j), |(f (n+p):ℝ)-(f n:ℝ)|)) / (φ j:ℝ) < 1 := by
    simpa only [a, mul_div_assoc] using hv
  exact ⟨φ j, hj, by simpa only [one_mul] using (div_lt_iff₀ hpos).1 hfrac⟩

/-- On the bounded-length branch, the original gap and uniqueness hypotheses
produce the full period and lower-layer progression obstruction. -/
theorem bounded_payments_profile {S : Set ℕ} (hu : UniqueSSR S)
    (hgap : ∀ D : ℕ, ∃ a ∈ S, ∀ c ∈ S, a < c → a+D < c)
    (R : ℕ → Multiset ℕ) (hR : ∀ n, IsShortest S n (R n))
    (K : ℕ) (hK : ∀ n, (R n).card ≤ K) :
    ∃ p H : ℕ, 0 < p ∧ 2 ≤ H ∧ (∃ A : ℕ, ∀ s ∈ S, A ≤ s → p ∣ s) ∧
      (∃ A : ℕ, ∀ n ≥ A, (R (p*n)).card ≤ H) ∧
      ∀ u t : ℕ, 0 < t → ¬∀ j : ℕ, (R (p*(u+j*t))).card < H := by
  have hrank (n : ℕ) : 0 ≤ realRank R n ∧ realRank R n ≤ (K:ℝ) := by
    unfold realRank
    exact ⟨by positivity, by exact_mod_cast hK n⟩
  obtain ⟨d, φ, hφ, hlim, hb⟩ := exists_distance_limits (realRank R) K hrank
  obtain ⟨hrefl, hsymm, htriangle, hshift⟩ :=
    distance_properties_of_limits (realRank R) K hrank d φ hφ hlim
  let D : AdditiveDistance := {
    dist := fun i j => d (i,j)
    nonneg := fun i j => (hb i j).1
    symm := hsymm
    triangle := htriangle
    shift := hshift }
  have hrare (p : ℕ) (hp : D.dist 0 p = 0) :
      RareFailures (fun n => (R n).card) p := by
    change d (0,p) = 0 at hp
    apply rareFailures_of_zero_distance _ p φ hφ
    have h := hlim 0 p
    rw [hp] at h
    have hfun : (fun n : ℕ => ((R n).card : ℝ)) = realRank R := by
      funext n
      rfl
    rw [hfun]
    exact h
  have htail := denomination_distance_tends_to_zero hu R hR K hK d φ hφ hlim
  have hinf := denominations_unbounded_of_bounded_payments R hR K hK
  obtain ⟨p,H,hp,hdiv,⟨A,hA⟩,hprogress⟩ :=
    zero_class_profile hu hinf R hR K hK D hrefl htail hrare
  exact ⟨p,H,hp,height_at_least_two_of_unbounded_gaps hgap R hR p H A hp hA,
    hdiv,⟨A,hA⟩,hprogress⟩

/-- A direct source-level reduction, including the choice of the unique
shortest payments at every amount and the exceptional zero amount. -/
theorem binary_or_profile {S : Set ℕ} (hpos : ∀ a ∈ S, 0 < a)
    (hg : ∀ a ∈ S, ∃ b ∈ S, a < b ∧ b ≤ 2*a)
    (hgap : ∀ D : ℕ, ∃ a ∈ S, ∀ c ∈ S, a < c → a+D < c)
    (hu : UniqueSSR S) :
    S = Set.range (fun k : ℕ => 2^k) ∨
    ∃ (R : ℕ → Multiset ℕ) (K p H : ℕ), (∀ n, IsShortest S n (R n)) ∧
      (∀ n, (R n).card ≤ K) ∧ 0 < p ∧ 2 ≤ H ∧
      (∃ A : ℕ, ∀ s ∈ S, A ≤ s → p ∣ s) ∧
      (∃ A : ℕ, ∀ n ≥ A, (R (p*n)).card ≤ H) ∧
      ∀ u t : ℕ, 0 < t → ¬∀ j : ℕ, (R (p*(u+j*t))).card < H := by
  classical
  have hex (n : ℕ) : ∃ M, IsShortest S n M := by
    cases n with
    | zero => exact ⟨0, by simp [IsShortest, IsRep]⟩
    | succ n =>
      obtain ⟨M, hm, hmin, _⟩ := hu (n+1) (by omega)
      exact ⟨M, hm, hmin⟩
  choose R hR using hex
  rcases binary_or_bounded_shortest_lengths hpos hg hu R hR with hbinary | ⟨K,hK⟩
  · exact Or.inl hbinary
  · obtain ⟨p,H,hp,hH,hdiv,hbound,hprogress⟩ := bounded_payments_profile hu hgap R hR K hK
    exact Or.inr ⟨R,K,p,H,hR,hK,hp,hH,hdiv,hbound,hprogress⟩

end OMA.CoinProfileFromPayments489584

-- Append after OriginalWordGrowthSuffix, GridDisplaysSuffix, and the
-- original-unit false_of_profile_grid theorem.
open Filter
open scoped Topology

namespace OMA.CoinResolution489584

open OMA.S_mo_489584 OMA.CoinMaximum489584 OMA.CoinWordCount489584
open OMA.CoinAnalytic489584 OMA.CoinSignedRows489584

/-- In a genuine period with height q+1≥2, the factorial asymptotic for the
actual ordered words exhausts the hypotheses of the signed contradiction. -/
theorem false_of_profile_factorial_words {S : Set ℕ} (hu : UniqueSSR S)
    (hpos : ∀ s ∈ S, 0 < s) (R : ℕ → Multiset ℕ) (hR : ∀ n, IsShortest S n (R n))
    (p q A : ℕ) (hp : 0 < p) (hq : 0 < q) (hdiv : ∀ s ∈ S, A ≤ s → p ∣ s)
    (hprof : ∀ u t : ℕ, 0 < t → ¬∀ j : ℕ, (R (p*(u+j*t))).card < q+1)
    (hB : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ,
      |((orderedPrefix {s | p*s ∈ S} (q+1) n).card : ℝ) -
        ((q+1).factorial : ℝ) * (n : ℝ)| ≤ C + ε * (n : ℝ)) : False := by
  obtain ⟨_,CM,_,hcrit,_,_⟩ := original_word_growth hu hpos R hR p q (q+2) hp le_rfl hprof
  have hs : 0 < ((q+1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (q+1)
  exact false_of_profile_grid hu hpos R hR p q A CM hp hq hdiv hprof hcrit
    (eventual_signedDisplays_lower {s | p*s ∈ S} hq hs hB)

end OMA.CoinResolution489584

-- Append after all checked components and ProfileWordContradiction.
-- The binder list and conclusion below reproduce the registered proposition.
namespace OMA

open OMA.S_mo_489584 OMA.CoinProfileFromPayments489584
open OMA.CoinNormalCount489584 OMA.CoinResolution489584

theorem proof :
    ∀ S : Set ℕ, (∀ a ∈ S, 0 < a) →
      (∀ a ∈ S, ∃ b ∈ S, a < b ∧ b ≤ 2 * a) →
      (∀ D : ℕ, ∃ a ∈ S, ∀ c ∈ S, a < c → a + D < c) →
      UniqueSSR S →
      S = Set.range (fun k : ℕ => 2 ^ k) := by
  intro S hpos hg hgap hu
  rcases binary_or_profile hpos hg hgap hu with heq | ⟨R, _, p, H, hR, _, hp, hH,
    ⟨A, hdiv⟩, ⟨N, htail⟩, hprof⟩
  · exact heq
  · cases H with
    | zero => omega
    | succ q =>
      have hq : 0 < q := by omega
      have hs := factorial_word_asymptotic hu hpos R hR p q A N hp hq hdiv htail hprof
      exact (false_of_profile_factorial_words hu hpos R hR p q A hp hq hdiv hprof hs).elim

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_489584.main := OMA.proof
