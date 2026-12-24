import OMAReductions.R_oeis_a284187_R1
import Mathlib

/-!
# A bounded multiplicity criterion for the fourth aliquot image

Credit: @TheBeems

H1 isolates the odd contribution (see Erdos, Granville, Pomerance and Spiro,
On the normal behavior of the iterates of some arithmetic functions,
Theorem 5.3, and the related reduction of OEIS A284156).
H2 asks for sparsity of even values of s with an odd predecessor.
H3 concerns only finite, bounded multiplicities. Its count at m uses
inputs at most 16m and never needs an unbounded inverse search.

A missing even target must have a last odd-to-even transition. The
one-step exceptional set therefore accounts for at most four times its
cardinality up to 8x. Large fibres contribute at most (16x+1)/B targets.
The approximation argument requires no uniform rate in H3.
-/

namespace OMA.R_oeis_a284187_R1_H1_R1

open Filter Finset OMA.S_oeis_a284187
open scoped Classical

def H1 : Prop :=
  Tendsto (fun x : ℕ =>
    (((range (x + 1)).filter (fun m => Odd m ∧ ∃ n, s^[4] n = m)).card : ℝ) / x)
    atTop (nhds (1 / 2 : ℝ))

def H2 : Prop :=
  Tendsto (fun x : ℕ =>
    (((range (8 * x + 1)).filter (fun y => Even y ∧ ∃ z, Odd z ∧ s z = y)).card : ℝ) / x)
    atTop (nhds 0)

def H3 : Prop :=
  let r := fun m : ℕ => ((range (16 * m + 1)).filter (fun n => s^[4] n = m)).card
  ∀ B : ℕ, ∃ d : ℝ, Tendsto (fun x : ℕ =>
    (((range (x + 1)).filter (fun m => Even m ∧ 0 < r m ∧ r m ≤ B)).card : ℝ) / x)
    atTop (nhds d)

lemma even_input {n : ℕ} (h : Even n) : n ≤ 2 * s n := by
  rcases h with ⟨d, rfl⟩
  by_cases hd : d = 0
  · simp [hd]
  have hmem : d ∈ (d + d).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨⟨2, by omega⟩, by omega⟩
  have hs : d ≤ s (d + d) := Finset.single_le_sum (fun i _ => Nat.zero_le i) hmem
  omega

lemma inverse_bound (k n : ℕ) (hm : Even (s^[k] n)) :
    (n ≤ 2 ^ k * s^[k] n ∧ Even n) ∨
      ∃ i < k, ∃ y ≤ 2 ^ i * s^[k] n, Even y ∧ (∃ z, Odd z ∧ s z = y) ∧
        s^[i] y = s^[k] n := by
  induction k generalizing n with
  | zero =>
    left
    exact ⟨by simp, hm⟩
  | succ k ih =>
    rcases ih (s n) hm with ⟨hb, he⟩ | ⟨i, hi, y, hy, hey, ho, eq⟩
    · by_cases hn : Even n
      · left
        refine ⟨?_, hn⟩
        calc
          n ≤ 2 * s n := even_input hn
          _ ≤ 2 * (2 ^ k * s^[k] (s n)) := Nat.mul_le_mul_left 2 hb
          _ = _ := by rw [Function.iterate_succ_apply, pow_succ]; ring
      · exact Or.inr ⟨k, by omega, s n, hb, he, ⟨n, Nat.not_even_iff_odd.mp hn, rfl⟩, rfl⟩
    · exact Or.inr ⟨i, by omega, y, hy, hey, ho, eq⟩

lemma large_fibres (D T : Finset ℕ) (f : ℕ → ℕ) (B : ℕ)
    (h : ∀ m ∈ T, B < (D.filter (fun n => f n = m)).card) :
    B * T.card ≤ D.card := by
  calc
    _ = ∑ _m ∈ T, B := by rw [sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm]
    _ ≤ ∑ m ∈ T, ∑ _n ∈ D.filter (fun n => f n = m), (1 : ℕ) := by
      apply sum_le_sum
      intro m hm
      simpa using (h m hm).le
    _ = (D.filter (fun n => f n ∈ T)).card := by
      rw [sum_fiberwise_eq_sum_filter]
      simp
    _ ≤ _ := card_filter_le _ _

lemma limit_of_approximations (a b : ℕ → ℝ) (g : ℕ → ℕ → ℝ)
    (hb : Tendsto b atTop (nhds 0))
    (hg : ∀ B, ∃ d, Tendsto (g B) atTop (nhds d))
    (he : ∀ B : ℕ, 0 < B → ∀ x : ℕ, 0 < x →
      g B x ≤ a x ∧ a x ≤ g B x + b x + 17 / (B : ℝ)) :
    ∃ d, Tendsto a atTop (nhds d) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨B, hB⟩ := exists_nat_gt (68 / ε)
  have hB' : (0 : ℝ) < B := lt_trans (by positivity) hB
  have hpos : 0 < B := by exact_mod_cast hB'
  have hsmall : 17 / (B : ℝ) < ε / 4 := by
    apply (div_lt_iff₀ hB').mpr
    linarith [(div_lt_iff₀ hε).mp hB]
  obtain ⟨d, hd⟩ := hg B
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (((hd.eventually (Metric.ball_mem_nhds d (show 0 < ε / 4 by positivity))).and
      (hb.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity)))).and
        (eventually_gt_atTop (0 : ℕ)))
  have window (x : ℕ) (hx : N ≤ x) : d - ε / 4 < a x ∧ a x < d + 3 * (ε / 4) := by
    obtain ⟨⟨hxg, hxb⟩, hx0⟩ := hN x hx
    change b x < ε / 4 at hxb
    have hd' := Metric.mem_ball.mp hxg
    rw [Real.dist_eq, abs_lt] at hd'
    obtain ⟨hl, hu⟩ := he B hpos x hx0
    constructor <;> linarith
  refine ⟨N, ?_⟩
  intro x hx y hy
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [window x hx, window y hy]

set_option maxHeartbeats 1000000 in
lemma count_estimate (x B : ℕ) :
    let R := fun m : ℕ => (range (16 * m + 1)).filter (fun n => s^[4] n = m)
    let F := (range (x + 1)).filter (fun m => ∃ n, s^[4] n = m)
    let O := (range (x + 1)).filter (fun m => Odd m ∧ ∃ n, s^[4] n = m)
    let L := (range (x + 1)).filter (fun m => Even m ∧ 0 < (R m).card ∧ (R m).card ≤ B)
    let E := (range (8 * x + 1)).filter (fun y => Even y ∧ ∃ z, Odd z ∧ s z = y)
    O.card + L.card ≤ F.card ∧
      B * F.card ≤ B * (O.card + L.card + 4 * E.card) + (16 * x + 1) := by
  intro R F O L E
  let T := (range (x + 1)).filter (fun m => B < (R m).card)
  let W := (range 4).biUnion (fun i => E.image (s^[i]))
  have hd : Disjoint O L := by
    rw [disjoint_left]
    intro m ho hl
    exact (Nat.not_even_iff_odd.mpr (mem_filter.mp ho).2.1) (mem_filter.mp hl).2.1
  have hsub : O ∪ L ⊆ F := by
    intro m hm
    rcases mem_union.mp hm with ho | hl
    · obtain ⟨hmx, _, h⟩ := mem_filter.mp ho
      exact mem_filter.mpr ⟨hmx, h⟩
    · obtain ⟨hmx, _, h, _⟩ := mem_filter.mp hl
      obtain ⟨n, hn⟩ := card_pos.mp h
      exact mem_filter.mpr ⟨hmx, n, (mem_filter.mp hn).2⟩
  have hcover : F ⊆ (O ∪ L) ∪ W ∪ T := by
    intro m hm
    obtain ⟨hmx, n, hn⟩ := mem_filter.mp hm
    have hmx' : m ≤ x := Nat.le_of_lt_succ (mem_range.mp hmx)
    by_cases he : Even m
    · have he' : Even (s^[4] n) := by rwa [hn]
      rcases inverse_bound 4 n he' with ⟨hb, _⟩ | ⟨i, hi, y, hy, hey, ho, eq⟩
      · rw [hn] at hb
        have hnR : n ∈ R m := mem_filter.mpr
          ⟨mem_range.mpr (Nat.lt_succ_of_le (by simpa using hb)), hn⟩
        by_cases ht : B < (R m).card
        · exact mem_union.mpr (.inr (mem_filter.mpr ⟨hmx, ht⟩))
        · have hl : m ∈ L := mem_filter.mpr
            ⟨hmx, he, card_pos.mpr ⟨n, hnR⟩, le_of_not_gt ht⟩
          exact mem_union.mpr (.inl (mem_union.mpr (.inl (mem_union.mpr (.inr hl)))))
      · rw [hn] at hy
        have hpow : (2 : ℕ) ^ i ≤ 8 := Nat.pow_le_pow_right (by decide) (show i ≤ 3 by omega)
        have hy' := hy.trans (Nat.mul_le_mul hpow hmx')
        have hyE : y ∈ E := mem_filter.mpr
          ⟨mem_range.mpr (Nat.lt_succ_of_le hy'), hey, ho⟩
        have hmW : m ∈ W := mem_biUnion.mpr ⟨i, mem_range.mpr hi,
          mem_image.mpr ⟨y, hyE, eq.trans hn⟩⟩
        exact mem_union.mpr (.inl (mem_union.mpr (.inr hmW)))
    · have hmO : m ∈ O := mem_filter.mpr
        ⟨hmx, Nat.not_even_iff_odd.mp he, n, hn⟩
      exact mem_union.mpr (.inl (mem_union.mpr (.inl (mem_union.mpr (.inl hmO)))))
  have hw : W.card ≤ 4 * E.card := by
    calc
      _ ≤ ∑ i ∈ range 4, (E.image (s^[i])).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ range 4, E.card := sum_le_sum (fun _ _ => card_image_le)
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_id]
  have ht : B * T.card ≤ 16 * x + 1 := by
    let D := range (16 * x + 1)
    have h : B * T.card ≤ D.card := by
      apply large_fibres D T (s^[4]) B
      intro m hm
      obtain ⟨hmx, hmB⟩ := mem_filter.mp hm
      have le := Nat.le_of_lt_succ (mem_range.mp hmx)
      refine hmB.trans_le (card_le_card ?_)
      intro n hn
      obtain ⟨hn', eq⟩ := mem_filter.mp hn
      have hlt := mem_range.mp hn'
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), eq⟩
    simpa [D] using h
  have heq := card_union_of_disjoint hd
  constructor
  · rw [← heq]
    exact card_le_card hsub
  · have hh : F.card ≤ O.card + L.card + 4 * E.card + T.card := by
      have hc := card_le_card hcover
      have h₁ := card_union_le (O ∪ L) W
      have h₂ := card_union_le ((O ∪ L) ∪ W) T
      omega
    have hh' := Nat.mul_le_mul_left B hh
    rw [Nat.mul_add B _ T.card] at hh'
    exact hh'.trans (Nat.add_le_add (Nat.le_refl _) ht)

set_option maxHeartbeats 1400000 in
theorem main : H1 → H2 → H3 → OMA.R_oeis_a284187_R1.H1 := by
  intro oddHit rare trunc
  let R := fun m : ℕ => (range (16 * m + 1)).filter (fun n => s^[4] n = m)
  let F := fun x : ℕ => (range (x + 1)).filter (fun m => ∃ n, s^[4] n = m)
  let O := fun x : ℕ => (range (x + 1)).filter (fun m => Odd m ∧ ∃ n, s^[4] n = m)
  let L := fun B x : ℕ =>
    (range (x + 1)).filter (fun m => Even m ∧ 0 < (R m).card ∧ (R m).card ≤ B)
  let E := fun x : ℕ =>
    (range (8 * x + 1)).filter (fun y => Even y ∧ ∃ z, Odd z ∧ s z = y)
  let a := fun x : ℕ => ((F x).card : ℝ) / x
  let b := fun x : ℕ => (4 : ℝ) * (((E x).card : ℝ) / x)
  let g := fun B x : ℕ => ((O x).card : ℝ) / x + ((L B x).card : ℝ) / x
  have ho : Tendsto (fun x : ℕ => ((O x).card : ℝ) / x) atTop (nhds (1 / 2 : ℝ)) := oddHit
  have hr : Tendsto (fun x : ℕ => ((E x).card : ℝ) / x) atTop (nhds 0) := rare
  have hb : Tendsto b atTop (nhds 0) := by
    simpa only [b, mul_zero] using hr.const_mul (4 : ℝ)
  have hg : ∀ B, ∃ d, Tendsto (g B) atTop (nhds d) := by
    intro B
    obtain ⟨d, hd⟩ := trunc B
    exact ⟨1 / 2 + d, ho.add hd⟩
  have he : ∀ B : ℕ, 0 < B → ∀ x : ℕ, 0 < x →
      g B x ≤ a x ∧ a x ≤ g B x + b x + 17 / (B : ℝ) := by
    intro B hB x hx
    have hBr : 0 < (B : ℝ) := by exact_mod_cast hB
    have hxr : 0 < (x : ℝ) := by exact_mod_cast hx
    have est : (O x).card + (L B x).card ≤ (F x).card ∧
        B * (F x).card ≤ B * ((O x).card + (L B x).card + 4 * (E x).card) +
          (16 * x + 1) := count_estimate x B
    constructor
    · dsimp only [g, a]
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast est.1) hxr.le
    · have hi : (B : ℝ) * (F x).card ≤
          (B : ℝ) * (((O x).card : ℝ) + ((L B x).card : ℝ) + 4 * ((E x).card : ℝ)) +
          17 * (x : ℝ) := by
        have h' := est.2.trans (Nat.add_le_add (Nat.le_refl _) (show 16 * x + 1 ≤ 17 * x by omega))
        exact_mod_cast h'
      dsimp only [g, a, b]
      field_simp
      linarith
  obtain ⟨d, hd⟩ := limit_of_approximations a b g hb hg he
  refine ⟨d, hd.congr (fun x => ?_)⟩
  have eq : (F x : Set ℕ) = {m : ℕ | m ≤ x ∧ ∃ n, s^[4] n = m} := by
    ext m
    simp only [F, mem_coe, mem_filter, mem_range, Nat.lt_succ_iff, Set.mem_setOf_eq]
  dsimp only [a]
  rw [← eq, Set.ncard_coe_finset]

end OMA.R_oeis_a284187_R1_H1_R1
