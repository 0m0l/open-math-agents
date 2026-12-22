import FormalConjectures.ErdosProblems.«312»
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Count
import Mathlib.Data.Multiset.Replicate
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Multiset.Filter
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset

-- Reduction Erdos312.erdos_312.R3 of Erdős Problem 312
-- Credit: @DanieleCorso
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos312.erdos_312.R1.lean (via LTS Wiki)
-- Combines maximal-subsum excision (establishing the denominator cutoff n < exp(c*K) on all
-- remaining elements), unconditional resolution of the small-K regime (1 < K ≤ 4), prime-factor
-- compression with subsum lifting, and splitting into bounded-denominator compressed prime (`H1`)
-- and bounded-denominator compressed composite (`H2`) multisets.

namespace OMA.R_Erdos312_erdos_312_R3

/-- Bounded-denominator compressed prime multisets: every denominator is a prime `p < exp(c*K)`
with multiplicity strictly less than `p`. -/
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (K : ℝ), 1 < K → ∀ P : Multiset ℕ,
    (∀ p ∈ P, Nat.Prime p ∧ (p : ℝ) < Real.exp (c * K)) →
    (∀ p ∈ P, P.count p < p) →
    K < (P.map (fun p : ℕ => (p : ℝ)⁻¹)).sum →
    ∃ S ≤ P, 1 - Real.exp (-(c * K)) < (S.map (fun p : ℕ => (p : ℝ)⁻¹)).sum ∧
      (S.map (fun p : ℕ => (p : ℝ)⁻¹)).sum ≤ 1

/-- Bounded-denominator compressed composite multisets: every denominator is a composite
`2 ≤ n < exp(c*K)` with multiplicity strictly less than every prime divisor `p ∣ n`. -/
def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (K : ℝ), 1 < K → ∀ C : Multiset ℕ,
    (∀ n ∈ C, 2 ≤ n ∧ ¬ Nat.Prime n ∧ (n : ℝ) < Real.exp (c * K)) →
    (∀ n ∈ C, ∀ p : ℕ, Nat.Prime p → p ∣ n → C.count n < p) →
    K < (C.map (fun n : ℕ => (n : ℝ)⁻¹)).sum →
    ∃ S ≤ C, 1 - Real.exp (-(c * K)) < (S.map (fun n : ℕ => (n : ℝ)⁻¹)).sum ∧
      (S.map (fun n : ℕ => (n : ℝ)⁻¹)).sum ≤ 1

open Multiset BigOperators

private lemma mass_cons (n : ℕ) (A : Multiset ℕ) :
    ((n ::ₘ A).map (fun m : ℕ => (m : ℝ)⁻¹)).sum =
      (n : ℝ)⁻¹ + (A.map (fun m : ℕ => (m : ℝ)⁻¹)).sum := by
  simp

private lemma mass_add (A B : Multiset ℕ) :
    ((A + B).map (fun m : ℕ => (m : ℝ)⁻¹)).sum =
      (A.map (fun m : ℕ => (m : ℝ)⁻¹)).sum + (B.map (fun m : ℕ => (m : ℝ)⁻¹)).sum := by
  simp

private lemma mass_replicate (k n : ℕ) :
    ((replicate k n).map (fun m : ℕ => (m : ℝ)⁻¹)).sum = (k : ℝ) * (n : ℝ)⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [replicate_succ, mass_cons, ih, Nat.cast_succ, add_mul, one_mul, add_comm]

private lemma factor_mass_eq (p n : ℕ) (hp : 2 ≤ p) (hn : 0 < n) (hd : p ∣ n) :
    ((n / p : ℕ) : ℝ)⁻¹ = ((replicate p n).map (fun m : ℕ => (m : ℝ)⁻¹)).sum := by
  rw [mass_replicate]
  obtain ⟨q, hq⟩ := hd
  have hp0 : p ≠ 0 := by omega
  have hq0 : q ≠ 0 := by
    intro h
    rw [h, mul_zero] at hq
    omega
  rw [hq, Nat.mul_div_cancel_left q (by omega : 0 < p), Nat.cast_mul]
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp0
  rw [mul_comm (p : ℝ) (q : ℝ), mul_inv_rev, mul_inv_cancel_left₀ hpR]

private lemma merge_lift (B : Multiset ℕ) (p n : ℕ) (hp : 2 ≤ p)
    (hn : 0 < n) (hd : p ∣ n) {U : Multiset ℕ} (hU : U ≤ (n / p) ::ₘ B) :
    ∃ V : Multiset ℕ, V ≤ replicate p n + B ∧
      (V.map (fun m : ℕ => (m : ℝ)⁻¹)).sum = (U.map (fun m : ℕ => (m : ℝ)⁻¹)).sum := by
  by_cases hmem : n / p ∈ U
  · have hErase : U.erase (n / p) ≤ B := erase_le_iff_le_cons.mpr hU
    refine ⟨replicate p n + U.erase (n / p), Multiset.add_le_add_left hErase, ?_⟩
    rw [mass_add, ← factor_mass_eq p n hp hn hd, ← mass_cons, cons_erase hmem]
  · have hSub : U ≤ B := (le_cons_of_notMem hmem).mp hU
    exact ⟨U, le_trans hSub (Multiset.le_add_left B (replicate p n)), rfl⟩

/-- Prime-factor compression preserving reciprocal mass, positive denominator upper bound `N`,
and lifting every sub-multiset sum back to `A`. -/
lemma compression_exists (A : Multiset ℕ) (N : ℝ)
    (hA : ∀ n ∈ A, 0 < n ∧ (n : ℝ) < N) :
    ∃ C : Multiset ℕ,
      (∀ n ∈ C, 0 < n ∧ (n : ℝ) < N) ∧
      (C.map (fun m : ℕ => (m : ℝ)⁻¹)).sum = (A.map (fun m : ℕ => (m : ℝ)⁻¹)).sum ∧
      (∀ n p : ℕ, 2 ≤ p → p ∣ n → C.count n < p) ∧
      (∀ U : Multiset ℕ, U ≤ C →
        ∃ V : Multiset ℕ, V ≤ A ∧
          (V.map (fun m : ℕ => (m : ℝ)⁻¹)).sum = (U.map (fun m : ℕ => (m : ℝ)⁻¹)).sum) := by
  classical
  revert hA
  apply (measure (fun M : Multiset ℕ => M.card)).wf.induction (C := fun M =>
    (∀ n ∈ M, 0 < n ∧ (n : ℝ) < N) →
    ∃ C : Multiset ℕ,
      (∀ n ∈ C, 0 < n ∧ (n : ℝ) < N) ∧
      (C.map (fun m : ℕ => (m : ℝ)⁻¹)).sum = (M.map (fun m : ℕ => (m : ℝ)⁻¹)).sum ∧
      (∀ n p : ℕ, 2 ≤ p → p ∣ n → C.count n < p) ∧
      (∀ U : Multiset ℕ, U ≤ C →
        ∃ V : Multiset ℕ, V ≤ M ∧
          (V.map (fun m : ℕ => (m : ℝ)⁻¹)).sum = (U.map (fun m : ℕ => (m : ℝ)⁻¹)).sum)) A
  intro M ih hM
  by_cases hs : ∀ n p : ℕ, 2 ≤ p → p ∣ n → M.count n < p
  · exact ⟨M, hM, rfl, hs, fun U hU => ⟨U, hU, rfl⟩⟩
  obtain ⟨n, hn⟩ := not_forall.mp hs
  obtain ⟨p, hp⟩ := not_forall.mp hn
  have hp' : 2 ≤ p := by
    by_contra h
    exact hp (fun h' => (h h').elim)
  have hd : p ∣ n := by
    by_contra h
    exact hp (fun _ h' => (h h').elim)
  have hc : p ≤ count n M := le_of_not_gt (fun h => hp (fun _ _ => h))
  clear hp
  have hnMem : n ∈ M := count_pos.mp (lt_of_lt_of_le (by omega : 0 < p) hc)
  have hn0 : 0 < n := (hM n hnMem).1
  have hrep : replicate p n ≤ M := le_count_iff_replicate_le.mp hc
  obtain ⟨B, hB⟩ := Multiset.le_iff_exists_add.mp hrep
  let C' : Multiset ℕ := (n / p) ::ₘ B
  have hp0 : 0 < p := by omega
  have hC' : ∀ m ∈ C', 0 < m ∧ (m : ℝ) < N := by
    intro m hm
    rcases mem_cons.mp hm with h | h
    · subst m
      exact ⟨Nat.div_pos (Nat.le_of_dvd hn0 hd) hp0,
        lt_of_le_of_lt (by exact_mod_cast Nat.div_le_self n p) (hM n hnMem).2⟩
    · exact hM m (by rw [hB]; exact mem_add.mpr (Or.inr h))
  have hmass : (C'.map (fun m : ℕ => (m : ℝ)⁻¹)).sum = (M.map (fun m : ℕ => (m : ℝ)⁻¹)).sum := by
    rw [hB]
    simp only [C', mass_cons, mass_add, factor_mass_eq p n hp' hn0 hd]
  have hsmall : C'.card < M.card := by
    rw [hB]
    simp only [C', card_cons, card_add, card_replicate]
    omega
  obtain ⟨C, hC, hmassC, hstable, hLift⟩ := ih C' hsmall hC'
  refine ⟨C, hC, hmassC.trans hmass, hstable, ?_⟩
  intro U hU
  obtain ⟨V, hV, hmassV⟩ := hLift U hU
  obtain ⟨W, hW, hmassW⟩ := merge_lift B p n hp' hn0 hd hV
  exact ⟨W, by simpa only [hB] using hW, hmassW.trans hmassV⟩

private lemma lift_submultiset {ι : Type*} [DecidableEq ι] (a : ι → ℕ) (T : Finset ι)
    (B : Multiset ℕ) (hB : B ≤ T.val.map a) :
    ∃ S : Finset ι, S ⊆ T ∧ S.val.map a = B := by
  induction T using Finset.induction_on generalizing B with
  | empty =>
    simp at hB
    exact ⟨∅, by simp, by simp [hB]⟩
  | @insert i T hi ih =>
    rw [Finset.insert_val_of_notMem hi, Multiset.map_cons] at hB
    by_cases hb : a i ∈ B
    · have hh : B.erase (a i) ≤ T.val.map a := Multiset.erase_le_iff_le_cons.mpr hB
      obtain ⟨S, hs, heq⟩ := ih (B.erase (a i)) hh
      have hiS : i ∉ S := fun h => hi (hs h)
      refine ⟨insert i S, Finset.insert_subset_insert i hs, ?_⟩
      rw [Finset.insert_val_of_notMem hiS, Multiset.map_cons, heq, Multiset.cons_erase hb]
    · have hh : B ≤ T.val.map a := (Multiset.le_cons_of_notMem hb).mp hB
      obtain ⟨S, hs, heq⟩ := ih B hh
      exact ⟨S, hs.trans (Finset.subset_insert i T), heq⟩

private lemma mass_map_eq_sum {ι : Type*} (a : ι → ℕ) (S : Finset ι) :
    ((S.val.map a).map (fun m : ℕ => (m : ℝ)⁻¹)).sum = ∑ i ∈ S, (a i : ℝ)⁻¹ := by
  simp only [Multiset.map_map]
  rfl

private lemma filter_positive_mass (A : Multiset ℕ) :
    ((A.filter (fun m => 0 < m)).map (fun m : ℕ => (m : ℝ)⁻¹)).sum =
      (A.map (fun m : ℕ => (m : ℝ)⁻¹)).sum := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons n A ih =>
    by_cases h : 0 < n
    · rw [Multiset.filter_cons_of_pos _ h]
      simp [ih]
    · have hz : n = 0 := by omega
      subst n
      simp [ih]

private lemma greedy {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℝ)
    (δ : ℝ) (hδ : 0 < δ) (hf : ∀ i ∈ s, f i ≤ δ) (z : ℝ)
    (hz : 0 ≤ z) (hs : z ≤ ∑ i ∈ s, f i) :
    ∃ t ⊆ s, z - δ < ∑ i ∈ t, f i ∧ ∑ i ∈ t, f i ≤ z := by
  induction s using Finset.induction_on generalizing z with
  | empty =>
    simp only [Finset.sum_empty] at hs
    exact ⟨∅, by simp, by simpa using sub_neg.mpr (hs.trans_lt hδ), by simpa using hz⟩
  | @insert a s ha ih =>
    by_cases h : z < f a
    · exact ⟨∅, Finset.empty_subset _,
        by simpa using sub_neg.mpr (h.trans_le (hf a (Finset.mem_insert_self _ _))),
        by simpa using hz⟩
    · have ht : ∀ i ∈ s, f i ≤ δ := fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have hs' : z - f a ≤ ∑ i ∈ s, f i := by
        rw [Finset.sum_insert ha] at hs
        exact sub_le_iff_le_add.mpr (by simpa only [add_comm] using hs)
      obtain ⟨t, ht', htl, htu⟩ := ih ht (z - f a) (sub_nonneg.mpr (le_of_not_gt h)) hs'
      have hna : a ∉ t := fun hmem => ha (ht' hmem)
      refine ⟨insert a t, Finset.insert_subset_insert _ ht', ?_, ?_⟩
      · rw [Finset.sum_insert hna]
        have hp := add_lt_add_right htl (f a)
        have heq : f a + (z - f a - δ) = z - δ := by
          rw [← add_sub_assoc, ← add_sub_assoc, add_sub_cancel_left]
        rwa [heq] at hp
      · rw [Finset.sum_insert hna]
        simpa only [add_comm] using (le_sub_iff_add_le.mp htu)

/-- Any finite family of nonnegative integers with reciprocal sum `> 1` has a subsum in `(1/2, 1]`. -/
lemma near_half (n : ℕ) (a : Fin n → ℕ) (ht : 1 < ∑ i, (a i : ℝ)⁻¹) :
    ∃ S : Finset (Fin n), (1 / 2 : ℝ) < ∑ i ∈ S, (a i : ℝ)⁻¹ ∧
      ∑ i ∈ S, (a i : ℝ)⁻¹ ≤ 1 := by
  classical
  by_cases hone : ∃ i : Fin n, a i = 1
  · obtain ⟨i, hi⟩ := hone
    refine ⟨{i}, ?_, ?_⟩ <;> norm_num [hi]
  have hf : ∀ i ∈ (Finset.univ : Finset (Fin n)), (a i : ℝ)⁻¹ ≤ 1 / 2 := by
    intro i _
    by_cases hz : a i = 0
    · norm_num [hz]
    have hn : 2 ≤ a i := by
      have hne : a i ≠ 1 := fun h => hone ⟨i, h⟩
      omega
    simpa only [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 2) (Nat.cast_le.mpr hn)
  obtain ⟨S, _, hS, hS'⟩ := greedy Finset.univ (fun i => (a i : ℝ)⁻¹)
    (1 / 2) (by norm_num) hf 1 zero_le_one (le_of_lt ht)
  norm_num at hS
  exact ⟨S, hS, hS'⟩

/-- Maximal-subsum excision: either there is already a subsum in `(1 - ε, 1]`, or deleting a
maximal valid subsum `S₀` leaves a complement `T` of reciprocal mass `> K - 1` whose every
positive denominator satisfies `(a i : ℝ) < ε⁻¹`. -/
lemma excise_maximal_subsum {n : ℕ} (a : Fin n → ℕ) (K ε : ℝ) (hε : 0 < ε)
    (htotal : K < ∑ i : Fin n, (a i : ℝ)⁻¹) :
    (∃ S : Finset (Fin n), 1 - ε < ∑ i ∈ S, (a i : ℝ)⁻¹ ∧ ∑ i ∈ S, (a i : ℝ)⁻¹ ≤ 1) ∨
    (∃ T : Finset (Fin n),
      K - 1 < ∑ i ∈ T, (a i : ℝ)⁻¹ ∧
      ∀ i ∈ T, 0 < a i → (a i : ℝ) < ε⁻¹) := by
  classical
  let valid : Finset (Finset (Fin n)) :=
    Finset.univ.filter (fun S => ∑ i ∈ S, (a i : ℝ)⁻¹ ≤ 1)
  have hvalid_ne : valid.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    simp
  obtain ⟨S₀, hS₀mem, hS₀max⟩ :=
    Finset.exists_max_image valid (fun S => ∑ i ∈ S, (a i : ℝ)⁻¹) hvalid_ne
  have hS₀le : ∑ i ∈ S₀, (a i : ℝ)⁻¹ ≤ 1 := (Finset.mem_filter.mp hS₀mem).2
  by_cases hhit : 1 - ε < ∑ i ∈ S₀, (a i : ℝ)⁻¹
  · exact Or.inl ⟨S₀, hhit, hS₀le⟩
  right
  have hgap : ε ≤ 1 - ∑ i ∈ S₀, (a i : ℝ)⁻¹ := by
    have hle : ∑ i ∈ S₀, (a i : ℝ)⁻¹ ≤ 1 - ε := le_of_not_gt hhit
    linarith
  refine ⟨Finset.univ \ S₀, ?_, ?_⟩
  · have hsplit : ∑ i ∈ Finset.univ \ S₀, (a i : ℝ)⁻¹ + ∑ i ∈ S₀, (a i : ℝ)⁻¹ =
        ∑ i : Fin n, (a i : ℝ)⁻¹ :=
      Finset.sum_sdiff (Finset.subset_univ S₀)
    linarith
  · intro i hi hpos
    have hiNot : i ∉ S₀ := (Finset.mem_sdiff.mp hi).2
    by_contra hbig
    have hge : ε⁻¹ ≤ (a i : ℝ) := le_of_not_gt hbig
    have hinv_le : (a i : ℝ)⁻¹ ≤ ε := by
      have h1 := inv_anti₀ (inv_pos.mpr hε) hge
      simpa [inv_inv] using h1
    have hvalid_ins : insert i S₀ ∈ valid := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [Finset.sum_insert hiNot]
      linarith
    have hmax := hS₀max (insert i S₀) hvalid_ins
    rw [Finset.sum_insert hiNot] at hmax
    have hai_pos : (0 : ℝ) < (a i : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast hpos)
    linarith

theorem main : H1 → H2 → type_of% @Erdos312.erdos_312 := by
  classical
  intro h1 h2
  obtain ⟨cP, hcP, HP⟩ := h1
  obtain ⟨cC, hcC, HC⟩ := h2
  let c := min (min ((3 / 8 : ℝ) * cP) ((3 / 8 : ℝ) * cC)) (1 / 8 : ℝ)
  have hc : 0 < c := by
    dsimp [c]
    positivity
  have hcP' : c ≤ (3 / 8 : ℝ) * cP := (min_le_left _ _).trans (min_le_left _ _)
  have hcC' : c ≤ (3 / 8 : ℝ) * cC := (min_le_left _ _).trans (min_le_right _ _)
  have hc8 : c ≤ 1 / 8 := min_le_right _ _
  refine ⟨c, hc, fun K hK => ⟨0, ?_⟩⟩
  intro n a ha
  have hKpos : 0 < K := zero_lt_one.trans hK
  by_cases hsmall : K ≤ 4
  · obtain ⟨S, hS, hS'⟩ := near_half n a (hK.trans ha.2)
    have hprod : c * K ≤ 1 / 2 := by
      calc c * K ≤ (1 / 8) * K := mul_le_mul_of_nonneg_right hc8 hKpos.le
        _ ≤ (1 / 8) * 4 := mul_le_mul_of_nonneg_left hsmall (by norm_num)
        _ = 1 / 2 := by norm_num
    have hexp : (1 / 2 : ℝ) ≤ Real.exp (-(c * K)) := by
      have h1 : -(1 / 2 : ℝ) + 1 ≤ -(c * K) + 1 := add_le_add_left (neg_le_neg hprod) _
      linarith [Real.add_one_le_exp (-(c * K))]
    exact ⟨S, by linarith, hS'⟩
  have hKgt4 : 4 < K := lt_of_not_ge hsmall
  let K' : ℝ := (K - 1) / 2
  have hK'gt1 : 1 < K' := by dsimp [K']; linarith
  have hK'ge : (3 / 8 : ℝ) * K ≤ K' := by dsimp [K']; linarith
  have hcP_mul : c * K ≤ cP * K' := by
    calc c * K ≤ ((3 / 8 : ℝ) * cP) * K := mul_le_mul_of_nonneg_right hcP' hKpos.le
      _ = cP * ((3 / 8 : ℝ) * K) := by ring
      _ ≤ cP * K' := mul_le_mul_of_nonneg_left hK'ge hcP.le
  have hcC_mul : c * K ≤ cC * K' := by
    calc c * K ≤ ((3 / 8 : ℝ) * cC) * K := mul_le_mul_of_nonneg_right hcC' hKpos.le
      _ = cC * ((3 / 8 : ℝ) * K) := by ring
      _ ≤ cC * K' := mul_le_mul_of_nonneg_left hK'ge hcC.le
  have hPerr : Real.exp (-(cP * K')) ≤ Real.exp (-(c * K)) :=
    Real.exp_le_exp.mpr (neg_le_neg hcP_mul)
  have hCerr : Real.exp (-(cC * K')) ≤ Real.exp (-(c * K)) :=
    Real.exp_le_exp.mpr (neg_le_neg hcC_mul)
  have hPcut : Real.exp (c * K) ≤ Real.exp (cP * K') := Real.exp_le_exp.mpr hcP_mul
  have hCcut : Real.exp (c * K) ≤ Real.exp (cC * K') := Real.exp_le_exp.mpr hcC_mul
  rcases excise_maximal_subsum a K (Real.exp (-(c * K))) (Real.exp_pos _) ha.2 with
    hDone | ⟨T, hTmass, hTbound⟩
  · exact hDone
  let B : Multiset ℕ := (T.val.map a).filter (fun m => 0 < m)
  have hBmem : ∀ m ∈ B, 0 < m ∧ (m : ℝ) < Real.exp (c * K) := by
    intro m hm
    obtain ⟨hmT, hmpos⟩ := Multiset.mem_filter.mp hm
    obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hmT
    refine ⟨hmpos, ?_⟩
    have hiT : i ∈ T := hi
    have hlt := hTbound i hiT hmpos
    rwa [Real.exp_neg, inv_inv] at hlt
  obtain ⟨C, hCbound, hCmass, hCstable, hClift⟩ := compression_exists B (Real.exp (c * K)) hBmem
  have hCtotal : K' + K' < (C.map (fun m : ℕ => (m : ℝ)⁻¹)).sum := by
    rw [hCmass, filter_positive_mass, mass_map_eq_sum]
    have h2K' : K' + K' = K - 1 := by dsimp [K']; ring
    linarith
  have liftToFinset : ∀ U : Multiset ℕ, U ≤ C →
      ∃ S : Finset (Fin n), ∑ i ∈ S, (a i : ℝ)⁻¹ = (U.map (fun m : ℕ => (m : ℝ)⁻¹)).sum := by
    intro U hU
    obtain ⟨V, hVB, hVmass⟩ := hClift U hU
    have hVT : V ≤ T.val.map a := hVB.trans (Multiset.filter_le _ _)
    obtain ⟨S, _, hSeq⟩ := lift_submultiset a T V hVT
    refine ⟨S, ?_⟩
    rw [← mass_map_eq_sum, hSeq, hVmass]
  by_cases hOne : 1 ∈ C
  · obtain ⟨S, hSeq⟩ := liftToFinset {1} (Multiset.singleton_le.mpr hOne)
    have hS1 : ∑ i ∈ S, (a i : ℝ)⁻¹ = 1 := by simpa using hSeq
    exact ⟨S, by rw [hS1]; exact sub_lt_self _ (Real.exp_pos _), by rw [hS1]⟩
  have hCge2 : ∀ m ∈ C, 2 ≤ m := by
    intro m hm
    have hmpos := (hCbound m hm).1
    have hne1 : m ≠ 1 := fun h => hOne (h ▸ hm)
    omega
  let Cp : Multiset ℕ := C.filter Nat.Prime
  let Cc : Multiset ℕ := C.filter (fun m => ¬ Nat.Prime m)
  have hCpsub : Cp ≤ C := Multiset.filter_le _ _
  have hCcsub : Cc ≤ C := Multiset.filter_le _ _
  have hsplitMass :
      (Cp.map (fun m : ℕ => (m : ℝ)⁻¹)).sum + (Cc.map (fun m : ℕ => (m : ℝ)⁻¹)).sum =
      (C.map (fun m : ℕ => (m : ℝ)⁻¹)).sum := by
    rw [← Multiset.sum_add, ← Multiset.map_add, Multiset.filter_add_not]
  by_cases hpM : K' < (Cp.map (fun m : ℕ => (m : ℝ)⁻¹)).sum
  · have hCp_el : ∀ p ∈ Cp, Nat.Prime p ∧ (p : ℝ) < Real.exp (cP * K') := by
      intro p hp
      exact ⟨(Multiset.mem_filter.mp hp).2,
        lt_of_lt_of_le (hCbound p (Multiset.mem_of_le hCpsub hp)).2 hPcut⟩
    have hCp_cnt : ∀ p ∈ Cp, Cp.count p < p := by
      intro p hp
      have hpPrime : Nat.Prime p := (Multiset.mem_filter.mp hp).2
      exact lt_of_le_of_lt (Multiset.count_le_of_le p hCpsub)
        (hCstable p p hpPrime.two_le dvd_rfl)
    obtain ⟨U, hU, hlo, hup⟩ := HP K' hK'gt1 Cp hCp_el hCp_cnt hpM
    obtain ⟨S, hSeq⟩ := liftToFinset U (hU.trans hCpsub)
    exact ⟨S, by rw [hSeq]; linarith, by rw [hSeq]; exact hup⟩
  · have hcM : K' < (Cc.map (fun m : ℕ => (m : ℝ)⁻¹)).sum := by linarith
    have hCc_el : ∀ m ∈ Cc, 2 ≤ m ∧ ¬ Nat.Prime m ∧ (m : ℝ) < Real.exp (cC * K') := by
      intro m hm
      have hmC : m ∈ C := Multiset.mem_of_le hCcsub hm
      exact ⟨hCge2 m hmC, (Multiset.mem_filter.mp hm).2, lt_of_lt_of_le (hCbound m hmC).2 hCcut⟩
    have hCc_cnt : ∀ m ∈ Cc, ∀ p : ℕ, Nat.Prime p → p ∣ m → Cc.count m < p := by
      intro m _ p hp hd
      exact lt_of_le_of_lt (Multiset.count_le_of_le m hCcsub)
        (hCstable m p hp.two_le hd)
    obtain ⟨U, hU, hlo, hup⟩ := HC K' hK'gt1 Cc hCc_el hCc_cnt hcM
    obtain ⟨S, hSeq⟩ := liftToFinset U (hU.trans hCcsub)
    exact ⟨S, by rw [hSeq]; linarith, by rw [hSeq]; exact hup⟩

end OMA.R_Erdos312_erdos_312_R3
