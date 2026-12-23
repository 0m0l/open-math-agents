import OMAReductions.R_Erdos142_erdos_142_variants_lower_R30_H2_R3_H2_R2_H1_R1
import Mathlib.Combinatorics.Additive.Energy
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.Tactic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Real.Sqrt



open scoped Pointwise
open scoped Combinatorics.Additive
open Finset

namespace BSG

noncomputable section

/-- Number of ordered pairs in A x A with sum t. -/
def sumRep (A : Finset ℤ) (t : ℤ) : ℕ :=
  ((A ×ˢ A).filter (fun p : ℤ × ℤ => p.1 + p.2 = t)).card

/-- Number of ordered pairs in A x A with difference d. -/
def diffRep (A : Finset ℤ) (d : ℤ) : ℕ :=
  ((A ×ˢ A).filter (fun p : ℤ × ℤ => p.1 - p.2 = d)).card

/-- Elements x of A whose complement t - x lies in A. -/
def sumFiber (A : Finset ℤ) (t : ℤ) : Finset ℤ :=
  A.filter (fun x => t - x ∈ A)

lemma sumRep_le_card (A : Finset ℤ) (t : ℤ) : sumRep A t ≤ A.card := by
  rw [sumRep]
  refine Finset.card_le_card_of_injOn (fun p : ℤ × ℤ => p.1) ?_ ?_
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
    exact hp.1.1
  · intro p hp q hq h
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp hq
    ext
    · exact h
    · have h1 := hp.2
      have h2 := hq.2
      rw [show p.1 = q.1 from h] at h1
      omega

lemma sumRep_sum (A : Finset ℤ) :
    (∑ t ∈ A + A, sumRep A t) = A.card * A.card := by
  have hmap : Set.MapsTo (fun p : ℤ × ℤ => p.1 + p.2) (↑(A ×ˢ A) : Set (ℤ × ℤ)) (↑(A + A) : Set ℤ) := by
    intro p hp
    simp only [Finset.mem_coe, Finset.mem_product] at hp
    exact Finset.mem_add.mpr ⟨p.1, hp.1, p.2, hp.2, rfl⟩
  have h := Finset.card_eq_sum_card_fiberwise (s := A ×ˢ A) (t := A + A)
    (f := fun p : ℤ × ℤ => p.1 + p.2) hmap
  rw [Finset.card_product] at h
  change (∑ t ∈ A + A, ((A ×ˢ A).filter (fun p : ℤ × ℤ => p.1 + p.2 = t)).card) = A.card * A.card
  rw [← h]

lemma sumRep_sum_subset (A : Finset ℤ) (Q : Finset ℤ) (hQ : Q ⊆ A + A) :
    (∑ t ∈ Q, sumRep A t) ≤ A.card * A.card := by
  rw [← sumRep_sum A]
  exact Finset.sum_le_sum_of_subset_of_nonneg hQ (by intro x hx hxnot; exact Nat.zero_le _)

lemma sumFiber_card (A : Finset ℤ) (t : ℤ) :
    (sumFiber A t).card = sumRep A t := by
  rw [sumRep]
  refine Finset.card_bij (fun x hx => (x, t - x)) ?_ ?_ ?_
  · intro x hx
    simp only [sumFiber, Finset.mem_filter] at hx
    simp only [Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨hx.1, hx.2⟩, by ring⟩
  · intro x hx y hy hxy
    exact (Prod.ext_iff.mp hxy).1
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    refine ⟨p.1, ?_, ?_⟩
    · simp only [sumFiber, Finset.mem_filter]
      refine ⟨hp.1.1, ?_⟩
      have hsub : t - p.1 = p.2 := by linarith [hp.2]
      rw [hsub]
      exact hp.1.2
    · have hp2 : p.1 + p.2 = t := hp.2
      refine Prod.ext ?_ ?_
      · simp
      · dsimp
        linarith

lemma mem_sumFiber {A : Finset ℤ} {t x : ℤ} :
    x ∈ sumFiber A t ↔ x ∈ A ∧ t - x ∈ A := by
  simp [sumFiber]

/-- Row-cardinality double counting for a decidable relation. -/
lemma sum_row_card (S : Finset ℤ) (Q : ℤ → ℤ → Prop) [DecidableRel Q] :
    (∑ a ∈ S, (S.filter (fun b => Q a b)).card) =
      ((S ×ˢ S).filter (fun p : ℤ × ℤ => Q p.1 p.2)).card := by
  have hmap : Set.MapsTo (fun p : ℤ × ℤ => p.1)
      (↑((S ×ˢ S).filter (fun p : ℤ × ℤ => Q p.1 p.2)) : Set (ℤ × ℤ)) (↑S : Set ℤ) := by
    intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
    exact hp.1.1
  have hcard := Finset.card_eq_sum_card_fiberwise (s := (S ×ˢ S).filter (fun p : ℤ × ℤ => Q p.1 p.2))
    (t := S) (f := fun p : ℤ × ℤ => p.1) hmap
  rw [hcard]
  refine Finset.sum_congr rfl ?_
  intro a ha
  refine Finset.card_bij (fun b hb => (a, b)) ?_ ?_ ?_
  · intro b hb
    simp only [Finset.mem_filter] at hb
    refine Finset.mem_filter.mpr ⟨?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb.1⟩, hb.2⟩
  · intro b1 hb1 b2 hb2 h
    exact (Prod.ext_iff.mp h).2
  · intro p hp
    simp only [Finset.mem_filter] at hp
    have hp1 : p.1 ∈ S ∧ p.2 ∈ S := Finset.mem_product.mp hp.1.1
    have hQ : Q p.1 p.2 := hp.1.2
    have hpeq : p.1 = a := hp.2
    refine ⟨p.2, ?_, ?_⟩
    · simp only [Finset.mem_filter]
      refine ⟨hp1.2, ?_⟩
      rwa [← hpeq]
    · exact Prod.ext hpeq.symm rfl

lemma card_common_fiber_le_diffRep (A Tset : Finset ℤ) (x y : ℤ) :
    (Tset.filter (fun t => x ∈ sumFiber A t ∧ y ∈ sumFiber A t)).card ≤
      diffRep A (x - y) := by
  rw [diffRep]
  refine Finset.card_le_card_of_injOn (fun t : ℤ => (t - y, t - x)) ?_ ?_
  · intro t ht
    simp only [Finset.mem_coe, Finset.mem_filter, mem_sumFiber] at ht
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨ht.2.2.2, ht.2.1.2⟩, by ring⟩
  · intro t1 ht1 t2 ht2 h
    have h1 : t1 - y = t2 - y := (Prod.ext_iff.mp h).1
    omega

section Helpers

lemma exists_nonneg_of_sum_nonneg {s : Finset ℤ} (f : ℤ → ℝ) (hs : s.Nonempty)
    (h : 0 ≤ ∑ x ∈ s, f x) : ∃ x ∈ s, 0 ≤ f x := by
  by_contra hcon
  push_neg at hcon
  have hlt : ∑ x ∈ s, f x < ∑ x ∈ s, (0 : ℝ) :=
    Finset.sum_lt_sum_of_nonempty hs (fun x hx => hcon x hx)
  simp at hlt
  linarith

lemma exists_nonneg_of_sum_nonneg_fin {s : Finset (ℤ × ℤ)} (f : ℤ × ℤ → ℝ) (hs : s.Nonempty)
    (h : 0 ≤ ∑ x ∈ s, f x) : ∃ x ∈ s, 0 ≤ f x := by
  by_contra hcon
  push_neg at hcon
  have hlt : ∑ x ∈ s, f x < ∑ x ∈ s, (0 : ℝ) :=
    Finset.sum_lt_sum_of_nonempty hs (fun x hx => hcon x hx)
  simp at hlt
  linarith

end Helpers

/-- Set of additive quadruples with alternating sum d. -/
def quadSet (A : Finset ℤ) (d : ℤ) : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
  (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter
    (fun q : (ℤ × ℤ) × (ℤ × ℤ) => q.1.1 - q.1.2 - q.2.1 + q.2.2 = d))

lemma quadSet_card_sum_le (A : Finset ℤ) (D : Finset ℤ) :
    (∑ d ∈ D, (quadSet A d).card) ≤ A.card ^ 4 := by
  classical
  have hcard := Finset.card_sigma D (fun d => quadSet A d)
  have hcard4 : (((A ×ˢ A) ×ˢ (A ×ˢ A)) : Finset ((ℤ × ℤ) × (ℤ × ℤ))).card = A.card ^ 4 := by
    simp only [Finset.card_product]
    ring
  rw [← hcard, ← hcard4]
  refine Finset.card_le_card_of_injOn (fun x : Sigma (fun d : ℤ => ((ℤ × ℤ) × (ℤ × ℤ))) => x.2) ?_ ?_
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_sigma] at hx
    have hmem := hx.2
    simp only [quadSet, Finset.mem_filter] at hmem
    exact hmem.1
  · intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_sigma] at hx hy
    have hxval : x.2.1.1 - x.2.1.2 - x.2.2.1 + x.2.2.2 = x.1 := by
      have hmem := hx.2
      simp only [quadSet, Finset.mem_filter] at hmem
      exact hmem.2
    have hyval : y.2.1.1 - y.2.1.2 - y.2.2.1 + y.2.2.2 = y.1 := by
      have hmem := hy.2
      simp only [quadSet, Finset.mem_filter] at hmem
      exact hmem.2
    cases x with
    | mk dx qx =>
      cases y with
      | mk dy qy =>
        simp only at hxy
        subst qy
        simp only at hxval hyval
        have hdx : dx = dy := by linarith
        subst hdx
        rfl

set_option maxHeartbeats 20000000 in
lemma case_popular (A : Finset ℤ) (K s : ℝ)
    (hApos : 0 < A.card)
    (hKpos : 0 < K) (hs : 0 < s) (hsq : s ^ 2 = K)
    (P : Finset ℤ) (hPsub : P ⊆ A + A)
    (hPpop : ∀ t ∈ P, (A.card : ℝ) / s ≤ (sumRep A t : ℝ))
    (hEP : (A.card : ℝ) ^ 3 / (8 * K) ≤ ∑ t ∈ P, (sumRep A t : ℝ) ^ 2) :
    ∃ B ⊆ A, (A.card : ℝ) / (2 * s) ≤ (B.card : ℝ) ∧
      ((B - B).card : ℝ) ≤ (16384 * K ^ 3) * (B.card : ℝ) := by
  classical
  set n : ℝ := (A.card : ℝ) with hn
  have hnpos : 0 < n := by rw [hn]; exact_mod_cast hApos
  have hKpos' : 0 < K := hKpos
  have hPne : P.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h] at hEP
    simp at hEP
    have hpos : 0 < n ^ 3 / (8 * K) := by positivity
    linarith
  let Xi : Finset (ℤ × ℤ) :=
    (A ×ˢ A).filter (fun p : ℤ × ℤ => (diffRep A (p.1 - p.2) : ℝ) ≤ n / (64 * K))
  let bad : ℤ → ℕ := fun t =>
    ((sumFiber A t ×ˢ sumFiber A t).filter (fun p : ℤ × ℤ => p ∈ Xi)).card
  have hbad_eq : ∀ t : ℤ,
      bad t = (Xi.filter (fun p : ℤ × ℤ =>
        p.1 ∈ sumFiber A t ∧ p.2 ∈ sumFiber A t)).card := by
    intro t
    simp only [bad]
    congr 1
    ext p
    constructor
    · intro hp
      have hpS := (Finset.mem_filter.mp hp).1
      have hpXi := (Finset.mem_filter.mp hp).2
      exact Finset.mem_filter.mpr ⟨hpXi, Finset.mem_product.mp hpS⟩
    · intro hp
      have hpXi := (Finset.mem_filter.mp hp).1
      have hpS := (Finset.mem_filter.mp hp).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr hpS, hpXi⟩
  have hdouble : (∑ t ∈ P, (bad t : ℝ)) =
      ∑ p ∈ Xi, ((P.filter (fun t =>
        p.1 ∈ sumFiber A t ∧ p.2 ∈ sumFiber A t)).card : ℝ) := by
    calc
      (∑ t ∈ P, (bad t : ℝ)) =
          ∑ t ∈ P, ∑ p ∈ Xi, (if p.1 ∈ sumFiber A t ∧ p.2 ∈ sumFiber A t
            then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl ?_
        intro t ht
        rw [hbad_eq t]
        rw [Finset.card_filter]
        push_cast
        refine Finset.sum_congr rfl ?_
        intro p hp
        split_ifs <;> norm_num
      _ = ∑ p ∈ Xi, ∑ t ∈ P, (if p.1 ∈ sumFiber A t ∧ p.2 ∈ sumFiber A t
            then (1 : ℝ) else 0) := by
        rw [Finset.sum_comm]
      _ = ∑ p ∈ Xi, ((P.filter (fun t =>
            p.1 ∈ sumFiber A t ∧ p.2 ∈ sumFiber A t)).card : ℝ) := by
        refine Finset.sum_congr rfl ?_
        intro p hp
        rw [Finset.card_filter]
        push_cast
        refine Finset.sum_congr rfl ?_
        intro t ht
        split_ifs <;> norm_num
  have hbad_le : (∑ t ∈ P, (bad t : ℝ)) ≤ n ^ 3 / (64 * K) := by
    rw [hdouble]
    calc
      (∑ p ∈ Xi, ((P.filter (fun t =>
          p.1 ∈ sumFiber A t ∧ p.2 ∈ sumFiber A t)).card : ℝ))
          ≤ ∑ p ∈ Xi, (n / (64 * K)) := by
        refine Finset.sum_le_sum ?_
        intro p hp
        have hpXi : (diffRep A (p.1 - p.2) : ℝ) ≤ n / (64 * K) := by
          have hmem := hp
          simp only [Xi, Finset.mem_filter] at hmem
          exact hmem.2
        have hle : (P.filter (fun t =>
            p.1 ∈ sumFiber A t ∧ p.2 ∈ sumFiber A t)).card ≤
            diffRep A (p.1 - p.2) :=
          card_common_fiber_le_diffRep A P p.1 p.2
        exact le_trans (by exact_mod_cast hle) hpXi
      _ = (Xi.card : ℝ) * (n / (64 * K)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ n ^ 2 * (n / (64 * K)) := by
        have hXicard : (Xi.card : ℝ) ≤ n ^ 2 := by
          rw [hn]
          have hle : Xi.card ≤ A.card * A.card := by
            refine le_trans (Finset.card_le_card (Finset.filter_subset _ _)) ?_
            rw [Finset.card_product]
          have hle' : (Xi.card : ℝ) ≤ (A.card : ℝ) * (A.card : ℝ) := by
            exact_mod_cast hle
          simpa [pow_two] using hle'
        exact mul_le_mul_of_nonneg_right hXicard (by positivity)
      _ = n ^ 3 / (64 * K) := by
        field_simp [hKpos.ne']
  have hterm_sum : 0 ≤ ∑ t ∈ P,
      ((1 / 2 : ℝ) * (sumRep A t : ℝ) ^ 2 - 4 * (bad t : ℝ)) := by
    have hsplit : (∑ t ∈ P,
        ((1 / 2 : ℝ) * (sumRep A t : ℝ) ^ 2 - 4 * (bad t : ℝ))) =
        (1 / 2 : ℝ) * (∑ t ∈ P, (sumRep A t : ℝ) ^ 2) -
          4 * (∑ t ∈ P, (bad t : ℝ)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [hsplit]
    have hhalf : n ^ 3 / (16 * K) ≤
        (1 / 2 : ℝ) * (∑ t ∈ P, (sumRep A t : ℝ) ^ 2) := by
      have hmul := mul_le_mul_of_nonneg_left hEP (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have heq : (1 / 2 : ℝ) * (n ^ 3 / (8 * K)) = n ^ 3 / (16 * K) := by
        field_simp [hKpos.ne']
        ring
      linarith
    have hfour : 4 * (∑ t ∈ P, (bad t : ℝ)) ≤ n ^ 3 / (16 * K) := by
      have := mul_le_mul_of_nonneg_left hbad_le (by norm_num : (0 : ℝ) ≤ 4)
      have heq : (4 : ℝ) * (n ^ 3 / (64 * K)) = n ^ 3 / (16 * K) := by
        field_simp [hKpos.ne']
        ring
      linarith
    linarith
  obtain ⟨tstar, htstarP, htstar_ge⟩ :=
    exists_nonneg_of_sum_nonneg
      (fun t : ℤ => (1 / 2 : ℝ) * (sumRep A t : ℝ) ^ 2 - 4 * (bad t : ℝ))
      hPne hterm_sum
  let S : Finset ℤ := sumFiber A tstar
  have hS_card : (S.card : ℝ) = (sumRep A tstar : ℝ) := by
    simp [S, sumFiber_card]
  have hbadS : (bad tstar : ℝ) ≤ (S.card : ℝ) ^ 2 / 8 := by
    rw [hS_card]
    linarith
  have hPstar_lb : n / s ≤ (S.card : ℝ) := by
    rw [hS_card]
    exact hPpop tstar htstarP
  have hSpos : 0 < (S.card : ℝ) := lt_of_lt_of_le (div_pos hnpos hs) hPstar_lb
  have hSsubA : S ⊆ A := Finset.filter_subset _ _
  let rowBad : ℤ → Finset ℤ := fun a => S.filter (fun b : ℤ => (a, b) ∈ Xi)
  have hrow_sum : (∑ a ∈ S, ((rowBad a).card : ℝ)) = (bad tstar : ℝ) := by
    have hrow_nat : (∑ a ∈ S, (rowBad a).card) =
        ((S ×ˢ S).filter (fun p : ℤ × ℤ => (p.1, p.2) ∈ Xi)).card := by
      simpa [rowBad] using sum_row_card S (fun a b : ℤ => (a, b) ∈ Xi)
    have hbad_def : bad tstar =
        ((S ×ˢ S).filter (fun p : ℤ × ℤ => (p.1, p.2) ∈ Xi)).card := by
      simp [bad, S]
    have hrow_nat2 : (∑ a ∈ S, (rowBad a).card) = bad tstar := by
      rw [hrow_nat, ← hbad_def]
    exact_mod_cast hrow_nat2
  let condB : ℤ → Prop := fun a =>
    ((rowBad a).card : ℝ) ≤ (S.card : ℝ) / 4
  let B : Finset ℤ := S.filter condB
  let BadRows : Finset ℤ := S.filter (fun a => ¬ condB a)
  have hBsubS : B ⊆ S := Finset.filter_subset _ _
  have hBsubA : B ⊆ A := hBsubS.trans hSsubA
  have hBadSubS : BadRows ⊆ S := Finset.filter_subset _ _
  have hpart_nat : B.card + BadRows.card = S.card := by
    have h := Finset.card_filter_add_card_filter_not (s := S) condB
    simpa [B, BadRows] using h
  have hpart_real : (B.card : ℝ) + (BadRows.card : ℝ) = (S.card : ℝ) := by
    exact_mod_cast hpart_nat
  have hBsize : (S.card : ℝ) / 2 ≤ (B.card : ℝ) := by
    by_cases hBR : BadRows.Nonempty
    · have hrow_lt : ∀ a ∈ BadRows, (S.card : ℝ) / 4 < (rowBad a).card := by
        intro a ha
        have haS : a ∈ S := hBadSubS ha
        have hnot : ¬ condB a := (Finset.mem_filter.mp ha).2
        exact lt_of_not_ge hnot
      have hsum_gt : ((BadRows.card : ℝ) * ((S.card : ℝ) / 4)) <
          (∑ a ∈ BadRows, ((rowBad a).card : ℝ)) := by
        have h := Finset.sum_lt_sum_of_nonempty
          (s := BadRows) (f := fun _ : ℤ => (S.card : ℝ) / 4)
          (g := fun a : ℤ => ((rowBad a).card : ℝ)) hBR hrow_lt
        have hconst : (∑ a ∈ BadRows, ((S.card : ℝ) / 4)) =
            (BadRows.card : ℝ) * ((S.card : ℝ) / 4) := by
          simp [Finset.sum_const, nsmul_eq_mul]
        linarith
      have hsum_le : (∑ a ∈ BadRows, ((rowBad a).card : ℝ)) ≤
          (S.card : ℝ) ^ 2 / 8 := by
        have hsub : (∑ a ∈ BadRows, ((rowBad a).card : ℝ)) ≤
            ∑ a ∈ S, ((rowBad a).card : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (f := fun a : ℤ => ((rowBad a).card : ℝ)) hBadSubS
            (by intro a ha hna; positivity)
        exact hsub.trans (by rw [hrow_sum]; exact hbadS)
      have hBadRows_lt : (BadRows.card : ℝ) < (S.card : ℝ) / 2 := by
        have hSpos' := hSpos
        nlinarith [hsum_gt, hsum_le, hbadS]
      linarith
    · have hBRzero : (BadRows.card : ℝ) = 0 := by
        have hEmpty : BadRows = ∅ := Finset.not_nonempty_iff_eq_empty.mp hBR
        simp [hEmpty]
      linarith
  have hB_ge : n / (2 * s) ≤ (B.card : ℝ) := by
    have hhalf : n / (2 * s) = (n / s) / 2 := by
      field_simp [hs.ne']
    rw [hhalf]
    exact le_trans (div_le_div_of_nonneg_right hPstar_lb (by norm_num : (0 : ℝ) ≤ 2)) hBsize
  refine ⟨B, hBsubA, hB_ge, ?_⟩
  -- quadruple lower bound for every difference in B - B
  have hquad_lb : ∀ a ∈ B, ∀ a' ∈ B,
      ((S.card : ℝ) / 2) * (n / (64 * K)) ^ 2 ≤
        (quadSet A (a - a')).card := by
    intro a haB a' ha'B
    have hrowA : (rowBad a).card ≤ (S.card : ℝ) / 4 := by
      exact (Finset.mem_filter.mp haB).2
    have hrowA' : (rowBad a').card ≤ (S.card : ℝ) / 4 := by
      exact (Finset.mem_filter.mp ha'B).2
    let Good : Finset ℤ := S.filter (fun x => ¬ ((a, x) ∈ Xi) ∧ ¬ ((a', x) ∈ Xi))
    have hGood_ge : (S.card : ℝ) / 2 ≤ (Good.card : ℝ) := by
      have hcover : S ⊆ Good ∪ (rowBad a ∪ rowBad a') := by
        intro x hx
        by_cases h1 : (a, x) ∈ Xi
        · refine Finset.mem_union.mpr (Or.inr ?_)
          exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hx, h1⟩))
        · by_cases h2 : (a', x) ∈ Xi
          · refine Finset.mem_union.mpr (Or.inr ?_)
            exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hx, h2⟩))
          · refine Finset.mem_union.mpr (Or.inl ?_)
            exact Finset.mem_filter.mpr ⟨hx, h1, h2⟩
      have hcard_cover_nat : S.card ≤ Good.card + (rowBad a).card + (rowBad a').card := by
        have h1 : S.card ≤ (Good ∪ (rowBad a ∪ rowBad a')).card :=
          Finset.card_le_card hcover
        have h2 : (Good ∪ (rowBad a ∪ rowBad a')).card ≤
            Good.card + (rowBad a ∪ rowBad a').card := Finset.card_union_le _ _
        have h3 : (rowBad a ∪ rowBad a').card ≤ (rowBad a).card + (rowBad a').card :=
          Finset.card_union_le _ _
        omega
      have hcard_cover : (S.card : ℝ) ≤
          (Good.card : ℝ) + (rowBad a).card + (rowBad a').card := by
        exact_mod_cast hcard_cover_nat
      linarith
    let P1 : ℤ → Finset (ℤ × ℤ) := fun x =>
      (A ×ˢ A).filter (fun p : ℤ × ℤ => p.1 - p.2 = a - x)
    let P2 : ℤ → Finset (ℤ × ℤ) := fun x =>
      (A ×ˢ A).filter (fun p : ℤ × ℤ => p.1 - p.2 = a' - x)
    let Fib : Finset (Sigma (fun x : ℤ => ((ℤ × ℤ) × (ℤ × ℤ)))) :=
      Good.sigma (fun x => (P1 x ×ˢ P2 x))
    have hFib_card : (Good.card : ℝ) * (n / (64 * K)) ^ 2 ≤ (Fib.card : ℝ) := by
      have hcard_sigma : Fib.card = ∑ x ∈ Good, (P1 x ×ˢ P2 x).card := by
        simp [Fib, Finset.card_sigma]
      have hcast : (Fib.card : ℝ) =
          ∑ x ∈ Good, (((P1 x).card : ℝ) * ((P2 x).card : ℝ)) := by
        rw [hcard_sigma]
        push_cast
        refine Finset.sum_congr rfl ?_
        intro x hx
        rw [Finset.card_product]
        push_cast
        rfl
      rw [hcast]
      have hprod : ∀ x ∈ Good,
          (n / (64 * K)) ^ 2 ≤ ((P1 x).card : ℝ) * ((P2 x).card : ℝ) := by
        intro x hx
        have hxS : x ∈ S := (Finset.mem_filter.mp hx).1
        have hxnots := (Finset.mem_filter.mp hx).2
        have hxnot1 : ¬ ((a, x) ∈ Xi) := hxnots.1
        have hxnot2 : ¬ ((a', x) ∈ Xi) := hxnots.2
        have haA : a ∈ A := hBsubA haB
        have ha'A : a' ∈ A := hBsubA ha'B
        have hxA : x ∈ A := hSsubA hxS
        have hpairA : (a, x) ∈ A ×ˢ A := Finset.mem_product.mpr ⟨haA, hxA⟩
        have hpairA' : (a', x) ∈ A ×ˢ A := Finset.mem_product.mpr ⟨ha'A, hxA⟩
        have hb1 : (n / (64 * K)) < (diffRep A (a - x) : ℝ) := by
          have hnotle : ¬ (diffRep A (a - x) : ℝ) ≤ n / (64 * K) := by
            intro hle
            exact hxnot1 (Finset.mem_filter.mpr ⟨hpairA, hle⟩)
          exact lt_of_not_ge hnotle
        have hb2 : (n / (64 * K)) < (diffRep A (a' - x) : ℝ) := by
          have hnotle : ¬ (diffRep A (a' - x) : ℝ) ≤ n / (64 * K) := by
            intro hle
            exact hxnot2 (Finset.mem_filter.mpr ⟨hpairA', hle⟩)
          exact lt_of_not_ge hnotle
        have hc1 : (n / (64 * K)) ≤ ((P1 x).card : ℝ) := by
          exact le_of_lt (by simpa [P1, diffRep] using hb1)
        have hc2 : (n / (64 * K)) ≤ ((P2 x).card : ℝ) := by
          exact le_of_lt (by simpa [P2, diffRep] using hb2)
        have hT0 : 0 ≤ n / (64 * K) := by positivity
        have hmul : (n / (64 * K)) * (n / (64 * K)) ≤
            ((P1 x).card : ℝ) * ((P2 x).card : ℝ) :=
          mul_le_mul hc1 hc2 hT0 (le_trans hT0 hc1)
        simpa [pow_two] using hmul
      have hsum := Finset.sum_le_sum hprod
      have hsum_const : (∑ x ∈ Good, (n / (64 * K)) ^ 2) =
          (Good.card : ℝ) * (n / (64 * K)) ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
      linarith
    have hFib_le_quad : Fib.card ≤ (quadSet A (a - a')).card := by
      refine Finset.card_le_card_of_injOn (fun t : Sigma (fun x : ℤ => ((ℤ × ℤ) × (ℤ × ℤ))) => t.2) ?_ ?_
      · intro t ht
        simp only [Fib, Finset.mem_coe, Finset.mem_sigma] at ht
        have htGood : t.1 ∈ Good := ht.1
        have htPair : t.2 ∈ P1 t.1 ×ˢ P2 t.1 := ht.2
        have htProd := Finset.mem_product.mp htPair
        have hpIn : t.2.1 ∈ A ×ˢ A := (Finset.mem_filter.mp htProd.1).1
        have hpEq : t.2.1.1 - t.2.1.2 = a - t.1 := (Finset.mem_filter.mp htProd.1).2
        have hrIn : t.2.2 ∈ A ×ˢ A := (Finset.mem_filter.mp htProd.2).1
        have hrEq : t.2.2.1 - t.2.2.2 = a' - t.1 := (Finset.mem_filter.mp htProd.2).2
        simp only [Finset.mem_coe, quadSet, Finset.mem_filter]
        refine ⟨Finset.mem_product.mpr ⟨hpIn, hrIn⟩, ?_⟩
        linarith
      · intro t1 ht1 t2 ht2 h
        have h12 : t1.2 = t2.2 := h
        have ht1' : t1 ∈ Fib := ht1
        have ht2' : t2 ∈ Fib := ht2
        have ht1m := Finset.mem_sigma.mp (by simpa only [Fib, Finset.mem_coe] using ht1')
        have ht2m := Finset.mem_sigma.mp (by simpa only [Fib, Finset.mem_coe] using ht2')
        have hEq1 := (Finset.mem_filter.mp (Finset.mem_product.mp ht1m.2).1).2
        have hEq2 := (Finset.mem_filter.mp (Finset.mem_product.mp ht2m.2).1).2
        have hx : t1.1 = t2.1 := by
          rw [h12] at hEq1
          linarith
        cases t1 with
        | mk x1 y1 =>
          cases t2 with
          | mk x2 y2 =>
            simp only at hx h12
            subst x2
            subst y2
            rfl
    have hquad_ge : ((S.card : ℝ) / 2) * (n / (64 * K)) ^ 2 ≤ (Fib.card : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hGood_ge (by positivity : (0 : ℝ) ≤ (n / (64 * K)) ^ 2)
      linarith
    have hFib_le_quad_real : (Fib.card : ℝ) ≤ (quadSet A (a - a')).card := by
      exact_mod_cast hFib_le_quad
    linarith
  let L : ℝ := ((S.card : ℝ) / 2) * (n / (64 * K)) ^ 2
  have hLpos : 0 < L := by
    have h1 : 0 < (S.card : ℝ) / 2 := by linarith
    have h2 : 0 < (n / (64 * K)) ^ 2 := by
      have hT : 0 < n / (64 * K) := by positivity
      positivity
    exact mul_pos h1 h2
  have hsum_quad_le := quadSet_card_sum_le A (B - B)
  have hsum_quad_ge : ((B - B).card : ℝ) * L ≤
      ∑ d ∈ B - B, ((quadSet A d).card : ℝ) := by
    have hconst : (∑ d ∈ B - B, L) = ((B - B).card : ℝ) * L := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [← hconst]
    refine Finset.sum_le_sum ?_
    intro d hd
    obtain ⟨a, haB, a', ha'B, hdiff⟩ := Finset.mem_sub.mp hd
    -- hdiff : a - a' = d perhaps
    have hb := hquad_lb a haB a' ha'B
    rwa [hdiff] at hb
  have hsum_quad_le_real : (∑ d ∈ B - B, ((quadSet A d).card : ℝ)) ≤ n ^ 4 := by
    have h := hsum_quad_le
    have hcast : ((A.card ^ 4 : ℕ) : ℝ) = n ^ 4 := by
      rw [hn]; push_cast; ring
    rw [← hcast]
    exact_mod_cast h
  have hmul_le : ((B - B).card : ℝ) * L ≤ n ^ 4 :=
    hsum_quad_ge.trans hsum_quad_le_real
  have hdiv : ((B - B).card : ℝ) ≤ n ^ 4 / L := by
    rw [le_div_iff₀ hLpos]
    exact hmul_le
  have hL_eq : L = (S.card : ℝ) * n ^ 2 / (8192 * K ^ 2) := by
    simp only [L]
    field_simp [hKpos.ne', (by norm_num : (8192 : ℝ) ≠ 0), (by norm_num : (64 : ℝ) ≠ 0)]
    ring
  have hBS : n ^ 2 ≤ 2 * K * (B.card : ℝ) * (S.card : ℝ) := by
    have hSge : n / s ≤ (S.card : ℝ) := hPstar_lb
    have hBge : n / (2 * s) ≤ (B.card : ℝ) := hB_ge
    have hprod : (n / s) * (n / (2 * s)) ≤ (S.card : ℝ) * (B.card : ℝ) := by
      exact mul_le_mul hSge hBge (by positivity : (0 : ℝ) ≤ n / (2 * s))
        (le_trans (by positivity : (0 : ℝ) ≤ n / s) hSge)
    have hlhs : (n / s) * (n / (2 * s)) = n ^ 2 / (2 * K) := by
      field_simp [hs.ne', hKpos.ne']
      rw [hsq]
    rw [hlhs] at hprod
    have hKpos2 : 0 < 2 * K := by positivity
    have := mul_le_mul_of_nonneg_left hprod (le_of_lt hKpos2)
    field_simp [hKpos.ne'] at this
    nlinarith
  have hfinal : ((B - B).card : ℝ) ≤ 16384 * K ^ 3 * (B.card : ℝ) := by
    refine le_trans hdiv ?_
    rw [hL_eq]
    have hSpos' : 0 < (S.card : ℝ) := hSpos
    have hKpos' : 0 < K := hKpos
    have hBpos : 0 < (B.card : ℝ) := lt_of_lt_of_le (div_pos hnpos (by positivity : 0 < 2 * s)) hB_ge
    have hXpos : 0 < (S.card : ℝ) * n ^ 2 / (8192 * K ^ 2) := by positivity
    rw [div_le_iff₀ hXpos]
    have hXeq : 16384 * K ^ 3 * (B.card : ℝ) *
        ((S.card : ℝ) * n ^ 2 / (8192 * K ^ 2)) =
        2 * K * (B.card : ℝ) * (S.card : ℝ) * n ^ 2 := by
      field_simp [hKpos.ne']
      ring
    rw [hXeq]
    have hmul := mul_le_mul_of_nonneg_right hBS (sq_nonneg n)
    nlinarith [hmul]
  exact hfinal

lemma sum_col_card (S : Finset ℤ) (Q : ℤ → ℤ → Prop) [DecidableRel Q] :
    (∑ x ∈ S, (S.filter (fun a => Q a x)).card) =
      ((S ×ˢ S).filter (fun p : ℤ × ℤ => Q p.1 p.2)).card := by
  have hmap : Set.MapsTo (fun p : ℤ × ℤ => p.2)
      (↑((S ×ˢ S).filter (fun p : ℤ × ℤ => Q p.1 p.2)) : Set (ℤ × ℤ)) (↑S : Set ℤ) := by
    intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
    exact hp.1.2
  have hcard := Finset.card_eq_sum_card_fiberwise (s := (S ×ˢ S).filter (fun p : ℤ × ℤ => Q p.1 p.2))
    (t := S) (f := fun p : ℤ × ℤ => p.2) hmap
  rw [hcard]
  refine Finset.sum_congr rfl ?_
  intro x hx
  refine Finset.card_bij (fun a ha => (a, x)) ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter] at ha
    refine Finset.mem_filter.mpr ⟨?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha.1, hx⟩, ha.2⟩
  · intro a1 ha1 a2 ha2 h
    exact (Prod.ext_iff.mp h).1
  · intro p hp
    simp only [Finset.mem_filter] at hp
    have hp1 : p.1 ∈ S ∧ p.2 ∈ S := Finset.mem_product.mp hp.1.1
    have hQ : Q p.1 p.2 := hp.1.2
    have hpeq : p.2 = x := hp.2
    refine ⟨p.1, ?_, ?_⟩
    · simp only [Finset.mem_filter]
      refine ⟨hp1.1, ?_⟩
      rw [← hpeq]
      exact hQ
    · exact Prod.ext rfl hpeq.symm

lemma exists_ge_of_sum_ge {s : Finset ℤ} (f : ℤ → ℝ) (hs : s.Nonempty) (c : ℝ)
    (h : (s.card : ℝ) * c ≤ ∑ x ∈ s, f x) : ∃ x ∈ s, c ≤ f x := by
  by_contra hcon
  push Not at hcon
  have hlt : (∑ x ∈ s, f x) < ∑ x ∈ s, (fun _ : ℤ => c) x := by
    refine Finset.sum_lt_sum_of_nonempty hs ?_
    intro x hx
    exact hcon x hx
  have hconst : (∑ x ∈ s, (fun _ : ℤ => c) x) = (s.card : ℝ) * c := by
    simp [Finset.sum_const, nsmul_eq_mul]
  linarith

/-- Number of length-four paths in a relation between two vertices of A. -/
def tripleSet (A : Finset ℤ) (R : ℤ → ℤ → Prop) [DecidableRel R] (a1 a2 : ℤ) :
    Finset ((ℤ × ℤ) × ℤ) :=
  ((A ×ˢ A) ×ˢ A).filter (fun q : (ℤ × ℤ) × ℤ =>
    R a1 q.1.1 ∧ R q.1.2 q.1.1 ∧ R q.1.2 q.2 ∧ R a2 q.2)

lemma exists_lt_of_lt_sum {s : Finset ℤ} (f : ℤ → ℝ) (hs : s.Nonempty) (c : ℝ)
    (h : ∑ x ∈ s, f x < (s.card : ℝ) * c) : ∃ x ∈ s, f x < c := by
  by_contra hcon
  push Not at hcon
  have hle : (∑ x ∈ s, (fun _ : ℤ => c) x) ≤ ∑ x ∈ s, f x := by
    refine Finset.sum_le_sum ?_
    intro x hx
    exact hcon x hx
  have hconst : (∑ x ∈ s, (fun _ : ℤ => c) x) = (s.card : ℝ) * c := by
    simp [Finset.sum_const, nsmul_eq_mul]
  linarith

set_option maxHeartbeats 20000000 in
lemma path4_lemma (A : Finset ℤ) (R : ℤ → ℤ → Prop) [DecidableRel R]
    (δ : ℝ) (hδ : 0 < δ) (hApos : 0 < A.card)
    (hR : δ * (A.card : ℝ) ^ 2 ≤
      (((A ×ˢ A).filter (fun p : ℤ × ℤ => R p.1 p.2)).card : ℝ)) :
    ∃ B ⊆ A, (δ * (A.card : ℝ) / 4 ≤ (B.card : ℝ)) ∧
      ∀ a1 ∈ B, ∀ a2 ∈ B,
        ((1 / 2048 : ℝ) * δ ^ 4 * (A.card : ℝ) ^ 2 * (B.card : ℝ)) ≤
          (tripleSet A R a1 a2).card := by
  classical
  set n : ℝ := (A.card : ℝ) with hn
  have hnpos : 0 < n := by rw [hn]; exact_mod_cast hApos
  let Rset : Finset (ℤ × ℤ) := (A ×ˢ A).filter (fun p : ℤ × ℤ => R p.1 p.2)
  let N : ℤ → Finset ℤ := fun x => A.filter (fun a => R a x)
  have hNsum_nat : (∑ x ∈ A, (N x).card) = Rset.card := by
    simpa [N, Rset] using sum_col_card A R
  have hNsumR : (∑ x ∈ A, ((N x).card : ℝ)) = (Rset.card : ℝ) := by
    exact_mod_cast hNsum_nat
  have hR' : δ * n ^ 2 ≤ (Rset.card : ℝ) := by
    simpa [Rset, hn] using hR
  have hcs := sq_sum_le_card_mul_sum_sq (s := A) (f := fun x : ℤ => ((N x).card : ℝ))
  have hcs' : (Rset.card : ℝ) ^ 2 ≤ n * ∑ x ∈ A, ((N x).card : ℝ) ^ 2 := by
    rw [hNsumR] at hcs
    simpa [hn] using hcs
  have hsumN_sq : δ ^ 2 * n ^ 3 ≤ ∑ x ∈ A, ((N x).card : ℝ) ^ 2 := by
    have hdn : 0 ≤ δ * n ^ 2 := by positivity
    have hRnon : 0 ≤ (Rset.card : ℝ) := by positivity
    have hsqR : (δ * n ^ 2) ^ 2 ≤ (Rset.card : ℝ) ^ 2 := by
      nlinarith [hR', hdn, hRnon]
    have hq' : δ ^ 2 * n ^ 4 ≤ (Rset.card : ℝ) ^ 2 := by nlinarith [hsqR]
    have hmul : n * (δ ^ 2 * n ^ 3) ≤ n * ∑ x ∈ A, ((N x).card : ℝ) ^ 2 := by
      have h := le_trans hq' hcs'
      nlinarith [h]
    exact le_of_mul_le_mul_left hmul hnpos
  let theta : ℝ := δ ^ 2 * n / 32
  let Kset : ℤ → ℤ → Finset ℤ := fun a a' => A.filter (fun x => R a x ∧ R a' x)
  have hKset_symm : ∀ a a' : ℤ, Kset a a' = Kset a' a := by
    intro a a'
    simp only [Kset]
    congr 1
    funext x
    exact propext and_comm
  let Omega : Finset (ℤ × ℤ) :=
    (A ×ˢ A).filter (fun p : ℤ × ℤ => ((Kset p.1 p.2).card : ℝ) ≤ theta)
  have hOmega_symm : ∀ a b : ℤ, (a, b) ∈ Omega ↔ (b, a) ∈ Omega := by
    intro a b
    simp only [Omega, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨hp, hle⟩
      refine ⟨⟨hp.2, hp.1⟩, ?_⟩
      rwa [hKset_symm a b] at hle
    · rintro ⟨hp, hle⟩
      refine ⟨⟨hp.2, hp.1⟩, ?_⟩
      rwa [hKset_symm b a] at hle
  let badOn : ℤ → ℕ := fun x =>
    ((N x ×ˢ N x).filter (fun p : ℤ × ℤ => p ∈ Omega)).card
  have hbadOn_eq : ∀ x : ℤ,
      badOn x = (Omega.filter (fun p : ℤ × ℤ => R p.1 x ∧ R p.2 x)).card := by
    intro x
    simp only [badOn]
    congr 1
    ext p
    constructor
    · intro hp
      have hpS := (Finset.mem_filter.mp hp).1
      have hpOm := (Finset.mem_filter.mp hp).2
      have hprod := Finset.mem_product.mp hpS
      have hp1mem := Finset.mem_filter.mp hprod.1
      have hp2mem := Finset.mem_filter.mp hprod.2
      exact Finset.mem_filter.mpr ⟨hpOm, hp1mem.2, hp2mem.2⟩
    · intro hp
      have hpOm := (Finset.mem_filter.mp hp).1
      have hcond := (Finset.mem_filter.mp hp).2
      have hpOmProd := Finset.mem_product.mp (Finset.mem_filter.mp hpOm).1
      have hp1 : p.1 ∈ N x := Finset.mem_filter.mpr ⟨hpOmProd.1, hcond.1⟩
      have hp2 : p.2 ∈ N x := Finset.mem_filter.mpr ⟨hpOmProd.2, hcond.2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp1, hp2⟩, hpOm⟩
  have hdouble : (∑ x ∈ A, (badOn x : ℝ)) =
      ∑ p ∈ Omega, ((Kset p.1 p.2).card : ℝ) := by
    calc
      (∑ x ∈ A, (badOn x : ℝ)) =
          ∑ x ∈ A, ∑ p ∈ Omega, (if R p.1 x ∧ R p.2 x then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl ?_
        intro x hx
        rw [hbadOn_eq x, Finset.card_filter]
        push_cast
        refine Finset.sum_congr rfl ?_
        intro p hp
        split_ifs <;> norm_num
      _ = ∑ p ∈ Omega, ∑ x ∈ A, (if R p.1 x ∧ R p.2 x then (1 : ℝ) else 0) := by
        rw [Finset.sum_comm]
      _ = ∑ p ∈ Omega, ((Kset p.1 p.2).card : ℝ) := by
        refine Finset.sum_congr rfl ?_
        intro p hp
        rw [show ((Kset p.1 p.2).card : ℝ) =
            ∑ x ∈ A, (if R p.1 x ∧ R p.2 x then (1 : ℝ) else 0) by
          rw [show (Kset p.1 p.2).card =
              (A.filter (fun x => R p.1 x ∧ R p.2 x)).card from rfl]
          rw [Finset.card_filter]
          push_cast
          refine Finset.sum_congr rfl ?_
          intro x hx
          split_ifs <;> norm_num]
  have hbadOn_le : (∑ x ∈ A, (badOn x : ℝ)) ≤ δ ^ 2 * n ^ 3 / 32 := by
    rw [hdouble]
    calc
      (∑ p ∈ Omega, ((Kset p.1 p.2).card : ℝ)) ≤ ∑ p ∈ Omega, theta := by
        refine Finset.sum_le_sum ?_
        intro p hp
        have hpOm := hp
        simp only [Omega, Finset.mem_filter] at hpOm
        exact hpOm.2
      _ = (Omega.card : ℝ) * theta := by
        simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ n ^ 2 * theta := by
        have hOcard : (Omega.card : ℝ) ≤ n ^ 2 := by
          rw [hn]
          have hle : Omega.card ≤ A.card * A.card := by
            refine le_trans (Finset.card_le_card (Finset.filter_subset _ _)) ?_
            rw [Finset.card_product]
          have hle' : (Omega.card : ℝ) ≤ (A.card : ℝ) * (A.card : ℝ) := by
            exact_mod_cast hle
          simpa [pow_two] using hle'
        exact mul_le_mul_of_nonneg_right hOcard (by positivity)
      _ = δ ^ 2 * n ^ 3 / 32 := by
        simp only [theta]
        field_simp
  let F : ℤ → ℝ := fun x => ((N x).card : ℝ) ^ 2 - 16 * (badOn x : ℝ)
  have hsumF_eq : (∑ x ∈ A, F x) =
      (∑ x ∈ A, ((N x).card : ℝ) ^ 2) - 16 * (∑ x ∈ A, (badOn x : ℝ)) := by
    simp only [F]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hsumF_lb : n * (δ ^ 2 * n ^ 2 / 2) ≤ ∑ x ∈ A, F x := by
    rw [hsumF_eq]
    have h16 : 16 * (∑ x ∈ A, (badOn x : ℝ)) ≤ δ ^ 2 * n ^ 3 / 2 := by
      have := mul_le_mul_of_nonneg_left hbadOn_le (by norm_num : (0 : ℝ) ≤ 16)
      have heq : (16 : ℝ) * (δ ^ 2 * n ^ 3 / 32) = δ ^ 2 * n ^ 3 / 2 := by
        field_simp
        ring
      linarith
    have hleft : n * (δ ^ 2 * n ^ 2 / 2) = δ ^ 2 * n ^ 3 / 2 := by ring
    linarith
  have hAne : A.Nonempty := Finset.card_pos.mp hApos
  obtain ⟨xstar, hxstarA, hxstar_ge⟩ :=
    exists_ge_of_sum_ge F hAne (δ ^ 2 * n ^ 2 / 2) hsumF_lb
  let Astar : Finset ℤ := N xstar
  have hAstar_subA : Astar ⊆ A := Finset.filter_subset _ _
  have hAstar_ge : δ ^ 2 * n ^ 2 / 2 ≤ (Astar.card : ℝ) ^ 2 - 16 * (badOn xstar : ℝ) := by
    simpa [Astar, F] using hxstar_ge
  have hbadOn_star : (badOn xstar : ℝ) ≤ (Astar.card : ℝ) ^ 2 / 16 := by
    have hpos : 0 ≤ δ ^ 2 * n ^ 2 / 2 := by positivity
    have hbad_nonneg : 0 ≤ (badOn xstar : ℝ) := by positivity
    have h16 : 16 * (badOn xstar : ℝ) ≤ (Astar.card : ℝ) ^ 2 := by linarith
    linarith
  have hAstar_sq : δ ^ 2 * n ^ 2 / 2 ≤ (Astar.card : ℝ) ^ 2 := by
    have hbad_nonneg : 0 ≤ 16 * (badOn xstar : ℝ) := by positivity
    linarith
  have hAstar_lb : δ * n / 2 ≤ (Astar.card : ℝ) := by
    by_contra h
    have hlt : (Astar.card : ℝ) < δ * n / 2 := lt_of_not_ge h
    have ha0 : 0 ≤ (Astar.card : ℝ) := by positivity
    have hbpos : 0 < δ * n / 2 := by positivity
    have hsq_lt : (Astar.card : ℝ) ^ 2 < (δ * n / 2) ^ 2 := by
      exact sq_lt_sq' (by linarith) hlt
    have hsq_rhs : (δ * n / 2) ^ 2 = δ ^ 2 * n ^ 2 / 4 := by ring
    linarith
  let rowBad : ℤ → Finset ℤ := fun a => Astar.filter (fun a' => (a, a') ∈ Omega)
  have hrow_sum : (∑ a ∈ Astar, ((rowBad a).card : ℝ)) = (badOn xstar : ℝ) := by
    have hrow_nat : (∑ a ∈ Astar, (rowBad a).card) =
        ((Astar ×ˢ Astar).filter (fun p : ℤ × ℤ => (p.1, p.2) ∈ Omega)).card := by
      simpa [rowBad] using sum_row_card Astar (fun a b : ℤ => (a, b) ∈ Omega)
    have hbad_def : badOn xstar =
        ((Astar ×ˢ Astar).filter (fun p : ℤ × ℤ => (p.1, p.2) ∈ Omega)).card := by
      simp [badOn, Astar]
    have hrow_nat2 : (∑ a ∈ Astar, (rowBad a).card) = badOn xstar := by
      rw [hrow_nat, ← hbad_def]
    exact_mod_cast hrow_nat2
  let condB : ℤ → Prop := fun a => ((rowBad a).card : ℝ) ≤ (Astar.card : ℝ) / 4
  let B : Finset ℤ := Astar.filter condB
  let BadRows : Finset ℤ := Astar.filter (fun a => ¬ condB a)
  have hBsubAstar : B ⊆ Astar := Finset.filter_subset _ _
  have hBsubA : B ⊆ A := hBsubAstar.trans hAstar_subA
  have hBadSubAstar : BadRows ⊆ Astar := Finset.filter_subset _ _
  have hpart_nat : B.card + BadRows.card = Astar.card := by
    have h := Finset.card_filter_add_card_filter_not (s := Astar) condB
    simpa [B, BadRows] using h
  have hpart_real : (B.card : ℝ) + (BadRows.card : ℝ) = (Astar.card : ℝ) := by
    exact_mod_cast hpart_nat
  have hBsize_half : (Astar.card : ℝ) / 2 ≤ (B.card : ℝ) := by
    by_cases hBR : BadRows.Nonempty
    · have hrow_lt : ∀ a ∈ BadRows, (Astar.card : ℝ) / 4 < (rowBad a).card := by
        intro a ha
        have hnot : ¬ condB a := (Finset.mem_filter.mp ha).2
        exact lt_of_not_ge hnot
      have hsum_gt : ((BadRows.card : ℝ) * ((Astar.card : ℝ) / 4)) <
          (∑ a ∈ BadRows, ((rowBad a).card : ℝ)) := by
        have h := Finset.sum_lt_sum_of_nonempty
          (s := BadRows) (f := fun _ : ℤ => (Astar.card : ℝ) / 4)
          (g := fun a : ℤ => ((rowBad a).card : ℝ)) hBR hrow_lt
        have hconst : (∑ a ∈ BadRows, ((Astar.card : ℝ) / 4)) =
            (BadRows.card : ℝ) * ((Astar.card : ℝ) / 4) := by
          simp [Finset.sum_const, nsmul_eq_mul]
        linarith
      have hsum_le : (∑ a ∈ BadRows, ((rowBad a).card : ℝ)) ≤
          (Astar.card : ℝ) ^ 2 / 16 := by
        have hsub : (∑ a ∈ BadRows, ((rowBad a).card : ℝ)) ≤
            ∑ a ∈ Astar, ((rowBad a).card : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (f := fun a : ℤ => ((rowBad a).card : ℝ)) hBadSubAstar
            (by intro a ha hna; positivity)
        exact hsub.trans (by rw [hrow_sum]; exact hbadOn_star)
      have hAstar_pos : 0 < (Astar.card : ℝ) := lt_of_lt_of_le (by positivity) hAstar_lb
      have hBadRows_lt : (BadRows.card : ℝ) < (Astar.card : ℝ) / 4 := by
        nlinarith [hsum_gt, hsum_le]
      linarith
    · have hBRzero : (BadRows.card : ℝ) = 0 := by
        have hEmpty : BadRows = ∅ := Finset.not_nonempty_iff_eq_empty.mp hBR
        simp [hEmpty]
      linarith
  have hB_ge : δ * n / 4 ≤ (B.card : ℝ) := by
    linarith
  refine ⟨B, hBsubA, hB_ge, ?_⟩
  intro a1 ha1 a2 ha2
  have hrow1 : (rowBad a1).card ≤ (Astar.card : ℝ) / 4 := (Finset.mem_filter.mp ha1).2
  have hrow2 : (rowBad a2).card ≤ (Astar.card : ℝ) / 4 := (Finset.mem_filter.mp ha2).2
  let GoodB : Finset ℤ := Astar.filter (fun b => ¬ ((a1, b) ∈ Omega) ∧ ¬ ((a2, b) ∈ Omega))
  have hGoodB_ge : (Astar.card : ℝ) / 2 ≤ (GoodB.card : ℝ) := by
    have hcover : Astar ⊆ GoodB ∪ (rowBad a1 ∪ rowBad a2) := by
      intro b hb
      by_cases h1 : (a1, b) ∈ Omega
      · refine Finset.mem_union.mpr (Or.inr ?_)
        exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hb, h1⟩))
      · by_cases h2 : (a2, b) ∈ Omega
        · refine Finset.mem_union.mpr (Or.inr ?_)
          exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hb, h2⟩))
        · refine Finset.mem_union.mpr (Or.inl ?_)
          exact Finset.mem_filter.mpr ⟨hb, h1, h2⟩
    have hcard_cover_nat : Astar.card ≤ GoodB.card + (rowBad a1).card + (rowBad a2).card := by
      have h1 : Astar.card ≤ (GoodB ∪ (rowBad a1 ∪ rowBad a2)).card :=
        Finset.card_le_card hcover
      have h2 : (GoodB ∪ (rowBad a1 ∪ rowBad a2)).card ≤
          GoodB.card + (rowBad a1 ∪ rowBad a2).card := Finset.card_union_le _ _
      have h3 : (rowBad a1 ∪ rowBad a2).card ≤ (rowBad a1).card + (rowBad a2).card :=
        Finset.card_union_le _ _
      omega
    have hcard_cover : (Astar.card : ℝ) ≤
        (GoodB.card : ℝ) + (rowBad a1).card + (rowBad a2).card := by
      exact_mod_cast hcard_cover_nat
    linarith
  let Fib : Finset (Sigma (fun b : ℤ => (ℤ × ℤ))) :=
    GoodB.sigma (fun b => Kset a1 b ×ˢ Kset b a2)
  have hFib_card : (GoodB.card : ℝ) * theta ^ 2 ≤ (Fib.card : ℝ) := by
    have hcard_sigma : Fib.card = ∑ b ∈ GoodB, (Kset a1 b ×ˢ Kset b a2).card := by
      simp [Fib, Finset.card_sigma]
    have hcast : (Fib.card : ℝ) =
        ∑ b ∈ GoodB, (((Kset a1 b).card : ℝ) * ((Kset b a2).card : ℝ)) := by
      rw [hcard_sigma]
      push_cast
      refine Finset.sum_congr rfl ?_
      intro b hb
      rw [Finset.card_product]
      push_cast
      rfl
    rw [hcast]
    have hprod : ∀ b ∈ GoodB,
        theta ^ 2 ≤ ((Kset a1 b).card : ℝ) * ((Kset b a2).card : ℝ) := by
      intro b hb
      have hbAstar : b ∈ Astar := (Finset.mem_filter.mp hb).1
      have hbA : b ∈ A := hAstar_subA hbAstar
      have hbconds := (Finset.mem_filter.mp hb).2
      have hbnot1 : ¬ ((a1, b) ∈ Omega) := hbconds.1
      have hbnot2 : ¬ ((a2, b) ∈ Omega) := hbconds.2
      have ha1A : a1 ∈ A := hBsubA ha1
      have ha2A : a2 ∈ A := hBsubA ha2
      have hpair1 : (a1, b) ∈ A ×ˢ A := Finset.mem_product.mpr ⟨ha1A, hbA⟩
      have hpair2 : (a2, b) ∈ A ×ˢ A := Finset.mem_product.mpr ⟨ha2A, hbA⟩
      have hbnot2sym : ¬ ((b, a2) ∈ Omega) := by
        intro h; exact hbnot2 ((hOmega_symm a2 b).mpr h)
      have hpair2sym : (b, a2) ∈ A ×ˢ A := Finset.mem_product.mpr ⟨hbA, ha2A⟩
      have hb1 : theta < ((Kset a1 b).card : ℝ) := by
        have hnotle : ¬ ((Kset a1 b).card : ℝ) ≤ theta := by
          intro hle
          exact hbnot1 (Finset.mem_filter.mpr ⟨hpair1, hle⟩)
        exact lt_of_not_ge hnotle
      have hb2 : theta < ((Kset b a2).card : ℝ) := by
        have hnotle : ¬ ((Kset b a2).card : ℝ) ≤ theta := by
          intro hle
          exact hbnot2sym (Finset.mem_filter.mpr ⟨hpair2sym, hle⟩)
        exact lt_of_not_ge hnotle
      have ht_nonneg : 0 ≤ theta := by positivity
      have hc1 : theta ≤ ((Kset a1 b).card : ℝ) := le_of_lt hb1
      have hc2 : theta ≤ ((Kset b a2).card : ℝ) := le_of_lt hb2
      have hmul : theta * theta ≤ ((Kset a1 b).card : ℝ) * ((Kset b a2).card : ℝ) :=
        mul_le_mul hc1 hc2 ht_nonneg (le_trans ht_nonneg hc1)
      simpa [pow_two] using hmul
    have hsum := Finset.sum_le_sum hprod
    have hsum_const : (∑ b ∈ GoodB, theta ^ 2) = (GoodB.card : ℝ) * theta ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
    linarith
  have hFib_le_triple : Fib.card ≤ (tripleSet A R a1 a2).card := by
    refine Finset.card_le_card_of_injOn
      (fun t : Sigma (fun b : ℤ => (ℤ × ℤ)) => ((t.2.1, t.1), t.2.2)) ?_ ?_
    · intro t ht
      simp only [Fib, Finset.mem_coe, Finset.mem_sigma] at ht
      have htG : t.1 ∈ GoodB := ht.1
      have htProd : t.2 ∈ Kset a1 t.1 ×ˢ Kset t.1 a2 := ht.2
      have hpair := Finset.mem_product.mp htProd
      have hxK := Finset.mem_filter.mp hpair.1
      have hyK := Finset.mem_filter.mp hpair.2
      have htGmem := Finset.mem_filter.mp htG
      have htA : t.1 ∈ A := hAstar_subA htGmem.1
      have hxA : t.2.1 ∈ A := hxK.1
      have hyA : t.2.2 ∈ A := hyK.1
      simp only [Finset.mem_coe, tripleSet, Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨⟨hxA, htA⟩, hyA⟩, hxK.2.1, hxK.2.2, hyK.2.1, hyK.2.2⟩
    · intro t1 ht1 t2 ht2 h
      have ht1' : t1 ∈ Fib := ht1
      have ht2' : t2 ∈ Fib := ht2
      simp only [Fib, Finset.mem_coe, Finset.mem_sigma] at ht1'
      simp only [Fib, Finset.mem_coe, Finset.mem_sigma] at ht2'
      have hxeq : t1.2.1 = t2.2.1 := by
        have := congrArg (fun q : (ℤ × ℤ) × ℤ => q.1.1) h
        simpa using this
      have heq1 : t1.1 = t2.1 := by
        have := congrArg (fun q : (ℤ × ℤ) × ℤ => q.1.2) h
        simpa using this
      have hyeq : t1.2.2 = t2.2.2 := by
        have := congrArg (fun q : (ℤ × ℤ) × ℤ => q.2) h
        simpa using this
      cases t1 with
      | mk b1 xy1 =>
        cases t2 with
        | mk b2 xy2 =>
          cases xy1 with
          | mk x1 y1 =>
            cases xy2 with
            | mk x2 y2 =>
              simp only at heq1 hxeq hyeq
              subst b2
              subst x2
              subst y2
              rfl
  have hFib_le_triple_real : (Fib.card : ℝ) ≤ (tripleSet A R a1 a2).card := by
    exact_mod_cast hFib_le_triple
  have hGoodB_lb : (B.card : ℝ) / 2 ≤ (GoodB.card : ℝ) := by
    have hBleAstar : (B.card : ℝ) ≤ (Astar.card : ℝ) := by
      exact_mod_cast Finset.card_le_card hBsubAstar
    linarith
  have hmain : ((1 / 2048 : ℝ) * δ ^ 4 * n ^ 2 * (B.card : ℝ)) ≤ (Fib.card : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hGoodB_lb (by positivity : (0 : ℝ) ≤ theta ^ 2)
    have htheta2 : theta ^ 2 = δ ^ 4 * n ^ 2 / 1024 := by
      simp only [theta]
      field_simp
      ring
    have hnorm : (B.card : ℝ) / 2 * theta ^ 2 =
        (1 / 2048 : ℝ) * δ ^ 4 * n ^ 2 * (B.card : ℝ) := by
      rw [htheta2]
      field_simp
      ring
    linarith
  exact hmain.trans hFib_le_triple_real

set_option maxHeartbeats 20000000 in
lemma case_low (A : Finset ℤ) (K s : ℝ)
    (hApos : 0 < A.card)
    (hKge : 1 ≤ K) (hKpos : 0 < K) (hs : 0 < s) (hsq : s ^ 2 = K)
    (Q : Finset ℤ) (hQsub : Q ⊆ A + A)
    (hQlow : ∀ t ∈ Q, (sumRep A t : ℝ) < (A.card : ℝ) / s)
    (hEQ : (7 / 8 : ℝ) * (A.card : ℝ) ^ 3 / K ≤
      ∑ t ∈ Q, (sumRep A t : ℝ) ^ 2) :
    ∃ B ⊆ A, (A.card : ℝ) / (64 * K) ≤ (B.card : ℝ) ∧
      ((B - B).card : ℝ) ≤ (1073741824 * K ^ 6) * (B.card : ℝ) := by
  classical
  set n : ℝ := (A.card : ℝ) with hn
  have hnpos : 0 < n := by rw [hn]; exact_mod_cast hApos
  have hEQ' : (7 / 8 : ℝ) * n ^ 3 / K ≤
      ∑ t ∈ Q, (sumRep A t : ℝ) ^ 2 := by simpa [hn] using hEQ
  let x : ℤ → ℝ := fun t => (sumRep A t : ℝ) * s / n
  let T : ℝ := ∑ t ∈ Q, (x t) ^ 2
  let Ssum : ℝ := ∑ t ∈ Q, x t
  let tau : ℝ := T / (2 * Ssum)
  let Q' : Finset ℤ := Q.filter (fun t => tau ≤ x t)
  let m : ℕ := Q'.card
  let Lsum : ℝ := ∑ t ∈ Q', x t
  have hx_nonneg : ∀ t ∈ Q, 0 ≤ x t := by
    intro t ht
    simp only [x]
    positivity
  have hx_le_one : ∀ t ∈ Q, x t ≤ 1 := by
    intro t ht
    have hlt : (sumRep A t : ℝ) < n / s := by
      have h := hQlow t ht
      simpa [hn] using h
    have hpos : 0 < s / n := by positivity
    have hmul := mul_lt_mul_of_pos_right hlt hpos
    have heq : (n / s) * (s / n) = 1 := by
      field_simp [hs.ne', hnpos.ne']
    have hxeq : x t = (sumRep A t : ℝ) * (s / n) := by
      simp only [x]
      field_simp [hnpos.ne']
    rw [hxeq]
    linarith
  have hT_le_S : T ≤ Ssum := by
    refine Finset.sum_le_sum ?_
    intro t ht
    have h0 := hx_nonneg t ht
    have h1 := hx_le_one t ht
    nlinarith [sq_nonneg (x t)]
  have hT_eq : T = (K / n ^ 2) * (∑ t ∈ Q, (sumRep A t : ℝ) ^ 2) := by
    simp only [T, x]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro t ht
    field_simp [hnpos.ne']
    rw [hsq]
  have hT_ge : (7 / 8 : ℝ) * n ≤ T := by
    rw [hT_eq]
    have hmul := mul_le_mul_of_nonneg_left hEQ' (by positivity : (0 : ℝ) ≤ K / n ^ 2)
    have heq : K / n ^ 2 * ((7 / 8 : ℝ) * n ^ 3 / K) = (7 / 8 : ℝ) * n := by
      field_simp [hnpos.ne', hKpos.ne']
    linarith
  have hsumRep_Q_le : (∑ t ∈ Q, (sumRep A t : ℝ)) ≤ n ^ 2 := by
    have h := sumRep_sum_subset A Q hQsub
    have hcast : ((A.card * A.card : ℕ) : ℝ) = n ^ 2 := by
      rw [hn]
      push_cast
      ring
    rw [← hcast]
    exact_mod_cast h
  have hS_le : Ssum ≤ s * n := by
    have hSeq : Ssum = (s / n) * (∑ t ∈ Q, (sumRep A t : ℝ)) := by
      simp only [Ssum, x]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro t ht
      field_simp [hnpos.ne']
    rw [hSeq]
    calc (s / n) * (∑ t ∈ Q, (sumRep A t : ℝ)) ≤ (s / n) * (n ^ 2) := by
          exact mul_le_mul_of_nonneg_left hsumRep_Q_le (by positivity)
      _ = s * n := by field_simp [hnpos.ne']
  have hSpos : 0 < Ssum := by
    have hTpos : 0 < T := by nlinarith [hT_ge, hnpos]
    linarith [hT_le_S]
  have htau_pos : 0 < tau := by
    simp only [tau]
    exact div_pos (by nlinarith [hT_ge, hnpos]) (by positivity)
  have hL1 : (7 / 16 : ℝ) * n ≤ Lsum := by
    have hTsplit : T = (∑ t ∈ Q', (x t) ^ 2) +
        ∑ t ∈ Q.filter (fun t => ¬ tau ≤ x t), (x t) ^ 2 := by
      have h := Finset.sum_filter_add_sum_filter_not (s := Q)
        (p := fun t => tau ≤ x t) (f := fun t => (x t) ^ 2)
      simpa [T, Q'] using h.symm
    have hcomp_le : (∑ t ∈ Q.filter (fun t => ¬ tau ≤ x t), (x t) ^ 2) ≤
        tau * Ssum := by
      calc
        (∑ t ∈ Q.filter (fun t => ¬ tau ≤ x t), (x t) ^ 2)
            ≤ ∑ t ∈ Q.filter (fun t => ¬ tau ≤ x t), tau * x t := by
          refine Finset.sum_le_sum ?_
          intro t ht
          have hnot : ¬ tau ≤ x t := (Finset.mem_filter.mp ht).2
          have hlt : x t < tau := lt_of_not_ge hnot
          have h0 := hx_nonneg t (Finset.mem_filter.mp ht).1
          have hx2 : (x t) ^ 2 ≤ tau * x t := by
            nlinarith [sq_nonneg (x t), hlt, h0]
          exact hx2
        _ = tau * (∑ t ∈ Q.filter (fun t => ¬ tau ≤ x t), x t) := by
          rw [Finset.mul_sum]
        _ ≤ tau * Ssum := by
          have hsub : ∑ t ∈ Q.filter (fun t => ¬ tau ≤ x t), x t ≤ Ssum := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
            intro t ht hnt
            exact hx_nonneg t ht
          exact mul_le_mul_of_nonneg_left hsub (le_of_lt htau_pos)
    have hQ'2_lb : T / 2 ≤ ∑ t ∈ Q', (x t) ^ 2 := by
      have htauS : tau * Ssum = T / 2 := by
        simp only [tau]
        field_simp [hSpos.ne']
      linarith
    have hLsum_ge_sq : ∑ t ∈ Q', (x t) ^ 2 ≤ Lsum := by
      refine Finset.sum_le_sum ?_
      intro t ht
      have h0 := hx_nonneg t (Finset.mem_filter.mp ht).1
      have h1 := hx_le_one t (Finset.mem_filter.mp ht).1
      nlinarith [sq_nonneg (x t)]
    linarith [hT_ge]
  have hL2 : (7 / 16 : ℝ) * (m : ℝ) / s ≤ Lsum := by
    have hge_tau : (∀ t ∈ Q', tau ≤ x t) := by
      intro t ht; exact (Finset.mem_filter.mp ht).2
    have hmul_tau : (m : ℝ) * tau ≤ Lsum := by
      have hconst : (∑ t ∈ Q', tau) = (m : ℝ) * tau := by
        simp [m, Finset.sum_const, nsmul_eq_mul]
      rw [← hconst]
      exact Finset.sum_le_sum hge_tau
    have htau_lb : (7 / 16 : ℝ) / s ≤ tau := by
      have h1 : (7 / 16 : ℝ) * n / Ssum ≤ tau := by
        simp only [tau]
        rw [div_le_div_iff₀ hSpos (by positivity : 0 < 2 * Ssum)]
        have hT := hT_ge
        have hm := mul_le_mul_of_nonneg_right hT (le_of_lt hSpos)
        nlinarith [hm]
      have h2 : (7 / 16 : ℝ) / s ≤ (7 / 16 : ℝ) * n / Ssum := by
        rw [div_le_div_iff₀ hs hSpos]
        have hm := mul_le_mul_of_nonneg_left hS_le (by norm_num : (0 : ℝ) ≤ 7 / 16)
        have hright : (7 / 16 : ℝ) * (s * n) = ((7 / 16 : ℝ) * n) * s := by ring
        linarith
      exact le_trans h2 h1
    calc (7 / 16 : ℝ) * (m : ℝ) / s = (m : ℝ) * ((7 / 16 : ℝ) / s) := by ring
      _ ≤ (m : ℝ) * tau := by
        exact mul_le_mul_of_nonneg_left htau_lb (by positivity)
      _ ≤ Lsum := hmul_tau
  let R : ℤ → ℤ → Prop := fun a b => a + b ∈ Q'
  haveI : DecidableRel R := fun a b => inferInstance
  have hδpos : 0 < Lsum / (s * n) := by
    apply div_pos
    · have hL := hL1
      have hn0 := hnpos
      nlinarith
    · positivity
  let δ : ℝ := Lsum / (s * n)
  let Rset : Finset (ℤ × ℤ) := (A ×ˢ A).filter (fun p : ℤ × ℤ => R p.1 p.2)
  have hRset_nat : Rset.card = ∑ t ∈ Q', sumRep A t := by
    have hmap : Set.MapsTo (fun p : ℤ × ℤ => p.1 + p.2)
        (↑Rset : Set (ℤ × ℤ)) (↑Q' : Set ℤ) := by
      intro p hp
      simp only [Finset.mem_coe, Rset, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact hp.2
    have hcard := Finset.card_eq_sum_card_fiberwise (s := Rset) (t := Q')
      (f := fun p : ℤ × ℤ => p.1 + p.2) hmap
    rw [hcard]
    refine Finset.sum_congr rfl ?_
    intro t ht
    have hfib : (Rset.filter (fun p : ℤ × ℤ => p.1 + p.2 = t)) =
        ((A ×ˢ A).filter (fun p : ℤ × ℤ => p.1 + p.2 = t)) := by
      ext p
      simp only [Rset, R, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨⟨hpA, hpQ⟩, hpEq⟩
        exact ⟨hpA, hpEq⟩
      · rintro ⟨hpA, hpEq⟩
        exact ⟨⟨hpA, by rw [hpEq]; exact ht⟩, hpEq⟩
    rw [hfib]
    rfl
  have hRcard_eq : δ * n ^ 2 = (Rset.card : ℝ) := by
    have hcast : (Rset.card : ℝ) = ∑ t ∈ Q', (sumRep A t : ℝ) := by
      exact_mod_cast hRset_nat
    rw [hcast]
    have hsum_rep : (∑ t ∈ Q', (sumRep A t : ℝ)) = (n / s) * Lsum := by
      have hterm : ∀ t ∈ Q', (sumRep A t : ℝ) = x t * n / s := by
        intro t ht
        simp only [x]
        field_simp [hs.ne', hnpos.ne']
      rw [Finset.sum_congr rfl hterm]
      rw [← Finset.sum_div, ← Finset.sum_mul]
      ring
    rw [hsum_rep]
    simp only [δ]
    field_simp [hs.ne', hnpos.ne']
  have hRcard : δ * n ^ 2 ≤ (Rset.card : ℝ) := le_of_eq hRcard_eq
  have hRcard'' : δ * n ^ 2 ≤
      (((A ×ˢ A).filter (fun p : ℤ × ℤ => R p.1 p.2)).card : ℝ) := by
    simpa only [Rset] using hRcard
  have hRcard' : δ * (A.card : ℝ) ^ 2 ≤
      (((A ×ˢ A).filter (fun p : ℤ × ℤ => R p.1 p.2)).card : ℝ) := by
    rw [← hn]
    exact hRcard''
  obtain ⟨B, hBsubA, hBsize_delta, hTriple⟩ :=
    path4_lemma A R δ hδpos hApos hRcard'
  have hs_ge1 : 1 ≤ s := by
    by_contra h
    have hlt : s < 1 := lt_of_not_ge h
    have hsq_lt : s ^ 2 < 1 ^ 2 := sq_lt_sq' (by linarith) hlt
    rw [hsq] at hsq_lt
    norm_num at hsq_lt
    linarith
  have hs_le_K : s ≤ K := by
    have hss : s ≤ s ^ 2 := by nlinarith [hs, hs_ge1]
    rwa [hsq] at hss
  have hdelta_lb : (7 / 16 : ℝ) / s ≤ δ := by
    simp only [δ]
    rw [div_le_div_iff₀ hs (by positivity : 0 < s * n)]
    have hmul := mul_le_mul_of_nonneg_right hL1 (le_of_lt hs)
    nlinarith [hmul]
  have hB_ge : n / (64 * K) ≤ (B.card : ℝ) := by
    have hB1 : (δ * n / 4) ≤ (B.card : ℝ) := hBsize_delta
    have hlower : (7 / 16 : ℝ) / s * (n / 4) ≤ δ * (n / 4) :=
      mul_le_mul_of_nonneg_right hdelta_lb (by positivity : (0 : ℝ) ≤ n / 4)
    have hlower' : (7 / 16 : ℝ) / s * (n / 4) = 7 * n / (64 * s) := by
      field_simp [hs.ne']
      ring
    have hfrac : n / (64 * K) ≤ 7 * n / (64 * s) := by
      have hspos : 0 < 64 * s := by positivity
      have hKpos64 : 0 < 64 * K := by positivity
      rw [div_le_div_iff₀ hKpos64 hspos]
      nlinarith [hs_le_K, hnpos, hs]
    have hB1' : δ * (n / 4) ≤ (B.card : ℝ) := by
      have : δ * (n / 4) = δ * n / 4 := by ring
      linarith
    linarith
  refine ⟨B, hBsubA, hB_ge, ?_⟩
  -- representations of differences by alternating sums in Q'
  have hTriple_le_quad : ∀ a1 ∈ B, ∀ a2 ∈ B,
      (tripleSet A R a1 a2).card ≤ (quadSet Q' (a1 - a2)).card := by
    intro a1 ha1 a2 ha2
    refine Finset.card_le_card_of_injOn
      (fun q : (ℤ × ℤ) × ℤ =>
        ((a1 + q.1.1, q.1.2 + q.1.1), (a2 + q.2, q.1.2 + q.2))) ?_ ?_
    · intro q hq
      simp only [Finset.mem_coe, tripleSet, Finset.mem_filter, Finset.mem_product] at hq
      have hq1 : a1 + q.1.1 ∈ Q' := hq.2.1
      have hq2 : q.1.2 + q.1.1 ∈ Q' := hq.2.2.1
      have hq3 : q.1.2 + q.2 ∈ Q' := hq.2.2.2.1
      have hq4 : a2 + q.2 ∈ Q' := hq.2.2.2.2
      simp only [Finset.mem_coe, quadSet, Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨⟨hq1, hq2⟩, hq4, hq3⟩, ?_⟩
      ring
    · intro q1 hq1 q2 hq2 h
      have hx : q1.1.1 = q2.1.1 := by
        have := congrArg (fun p : (ℤ × ℤ) × (ℤ × ℤ) => p.1.1) h
        simp only at this
        linarith
      have hb : q1.1.2 = q2.1.2 := by
        have := congrArg (fun p : (ℤ × ℤ) × (ℤ × ℤ) => p.1.2) h
        simp only at this
        linarith
      have hy : q1.2 = q2.2 := by
        have := congrArg (fun p : (ℤ × ℤ) × (ℤ × ℤ) => p.2.1) h
        simp only at this
        linarith
      cases q1 with
      | mk p1 y1 =>
        cases q2 with
        | mk p2 y2 =>
          cases p1 with
          | mk x1 b1 =>
            cases p2 with
            | mk x2 b2 =>
              simp only at hx hb hy
              subst x2
              subst b2
              subst y2
              rfl
  let Ktr : ℝ := (1 / 2048 : ℝ) * δ ^ 4 * n ^ 2 * (B.card : ℝ)
  have hKtr_pos : 0 < Ktr := by
    have hBpos : 0 < (B.card : ℝ) := lt_of_lt_of_le (by positivity) hB_ge
    simp only [Ktr]
    positivity
  have hquad_lb : ∀ d ∈ B - B, Ktr ≤ ((quadSet Q' d).card : ℝ) := by
    intro d hd
    obtain ⟨a, haB, a', ha'B, hdiff⟩ := Finset.mem_sub.mp hd
    have h1 := hTriple a haB a' ha'B
    have h1' : Ktr ≤ (tripleSet A R a a').card := by
      simpa [Ktr] using h1
    have h2 := hTriple_le_quad a haB a' ha'B
    have h3 : Ktr ≤ (quadSet Q' (a - a')).card := le_trans h1' (by exact_mod_cast h2)
    rwa [hdiff] at h3
  have hsum_quad_le : (∑ d ∈ B - B, ((quadSet Q' d).card : ℝ)) ≤ (m : ℝ) ^ 4 := by
    have h := quadSet_card_sum_le Q' (B - B)
    have hcast : (((Q'.card) ^ 4 : ℕ) : ℝ) = (m : ℝ) ^ 4 := by
      simp only [m]
      push_cast
      rfl
    rw [← hcast]
    exact_mod_cast h
  have hBdiff_mul : ((B - B).card : ℝ) * Ktr ≤ (m : ℝ) ^ 4 := by
    have hge : ((B - B).card : ℝ) * Ktr ≤
        ∑ d ∈ B - B, ((quadSet Q' d).card : ℝ) := by
      have hconst : (∑ d ∈ B - B, Ktr) = ((B - B).card : ℝ) * Ktr := by
        simp [Finset.sum_const, nsmul_eq_mul]
      rw [← hconst]
      exact Finset.sum_le_sum hquad_lb
    exact hge.trans hsum_quad_le
  have hL1' : n / 4 ≤ Lsum := by
    have := hL1
    linarith
  have hL2' : (m : ℝ) / (4 * s) ≤ Lsum := by
    have h := hL2
    have hpos : 0 < s := hs
    have hm0 : 0 ≤ (m : ℝ) := by positivity
    -- 7/16 > 1/4
    rw [show (7 / 16 : ℝ) * (m : ℝ) / s = (7 / 16 : ℝ) * ((m : ℝ) / s) by ring] at h
    have hcoef : (1 / 4 : ℝ) ≤ 7 / 16 := by norm_num
    have hmuls : 0 ≤ (m : ℝ) / s := by positivity
    have := mul_le_mul_of_nonneg_right hcoef hmuls
    have heq : (1 / 4 : ℝ) * ((m : ℝ) / s) = (m : ℝ) / (4 * s) := by
      field_simp [hs.ne']
    linarith
  have hLpos : 0 < Lsum := lt_of_lt_of_le (by positivity) hL1'
  have hml_bound : (m : ℝ) ^ 4 * n ^ 2 ≤ 4096 * K ^ 3 * Lsum ^ 6 := by
    have hK3ge1 : 1 ≤ K ^ 3 := by
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hKge 3
      simpa using h
    have hL6pos : 0 < Lsum ^ 6 := pow_pos hLpos 6
    by_cases hmn : (m : ℝ) ≤ n
    · have hm4 : (m : ℝ) ^ 4 ≤ n ^ 4 :=
        pow_le_pow_left₀ (by positivity) hmn 4
      have hL6 : (n / 4) ^ 6 ≤ Lsum ^ 6 :=
        pow_le_pow_left₀ (by positivity) hL1' 6
      have h4096L : n ^ 6 ≤ 4096 * Lsum ^ 6 := by
        have hmul := mul_le_mul_of_nonneg_left hL6 (by norm_num : (0 : ℝ) ≤ 4096)
        have heq : (4096 : ℝ) * (n / 4) ^ 6 = n ^ 6 := by
          field_simp
          ring
        linarith
      have hm4n2 : (m : ℝ) ^ 4 * n ^ 2 ≤ n ^ 6 := by
        have hmul := mul_le_mul_of_nonneg_right hm4 (sq_nonneg n)
        nlinarith [hmul]
      have hK3pos : 0 < K ^ 3 := pow_pos hKpos 3
      have hKmul : 4096 * Lsum ^ 6 ≤ 4096 * K ^ 3 * Lsum ^ 6 := by
        have := mul_le_mul_of_nonneg_right hK3ge1 (by positivity : (0 : ℝ) ≤ 4096 * Lsum ^ 6)
        nlinarith [this]
      linarith
    · have hmn' : n ≤ (m : ℝ) := le_of_lt (lt_of_not_ge hmn)
      have hm6 : n ^ 2 ≤ (m : ℝ) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hmn' 2
        simpa using this
      have hm4n2 : (m : ℝ) ^ 4 * n ^ 2 ≤ (m : ℝ) ^ 6 := by
        have := mul_le_mul_of_nonneg_left hm6 (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 4)
        nlinarith [this]
      have hL6 : ((m : ℝ) / (4 * s)) ^ 6 ≤ Lsum ^ 6 :=
        pow_le_pow_left₀ (by positivity) hL2' 6
      have hs6 : s ^ 6 = K ^ 3 := by
        have h := pow_mul s 2 3
        norm_num at h
        rw [h, hsq]
      have hbase : ((m : ℝ) / (4 * s)) ^ 6 = (m : ℝ) ^ 6 / (4096 * K ^ 3) := by
        rw [div_pow]
        have h4s : (4 * s) ^ 6 = 4096 * s ^ 6 := by
          rw [mul_pow]
          norm_num
        rw [h4s, hs6]
      have hm6_le : (m : ℝ) ^ 6 ≤ 4096 * K ^ 3 * Lsum ^ 6 := by
        have hmul := mul_le_mul_of_nonneg_left hL6 (by positivity : (0 : ℝ) ≤ 4096 * K ^ 3)
        rw [hbase] at hmul
        field_simp [hKpos.ne', (by norm_num : (4096 : ℝ) ≠ 0)] at hmul
        linarith
      linarith
  have hdelta_pow : δ ^ 6 * n ^ 4 = Lsum ^ 6 / (K ^ 3 * n ^ 2) := by
    simp only [δ]
    have hs6 : s ^ 6 = K ^ 3 := by
      have h := pow_mul s 2 3
      norm_num at h
      rw [h, hsq]
    field_simp [hs.ne', hnpos.ne', hKpos.ne']
    rw [hs6]
  have hfinal : ((B - B).card : ℝ) ≤ 1073741824 * K ^ 6 * (B.card : ℝ) := by
    by_contra hcon
    have hgt : 1073741824 * K ^ 6 * (B.card : ℝ) < (B - B).card := by
      have hle : ¬ ((B - B).card : ℝ) ≤ 1073741824 * K ^ 6 * (B.card : ℝ) := hcon
      exact lt_of_not_ge hle
    have hKtr_eq : Ktr = (1 / 2048 : ℝ) * δ ^ 4 * n ^ 2 * (B.card : ℝ) := rfl
    have hmulgt := mul_lt_mul_of_pos_right hgt hKtr_pos
    have hlift : 1073741824 * K ^ 6 * (B.card : ℝ) * Ktr =
        (2 ^ 19 : ℝ) * K ^ 6 * δ ^ 4 * n ^ 2 * (B.card : ℝ) ^ 2 := by
      rw [hKtr_eq]
      norm_num
      ring
    have hB_ge_delta : δ * n / 4 ≤ (B.card : ℝ) := hBsize_delta
    have hBpos : 0 ≤ (B.card : ℝ) := by positivity
    have hBsq : (δ * n / 4) ^ 2 ≤ (B.card : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hB_ge_delta 2
    have hlow : (2 ^ 15 : ℝ) * K ^ 3 * Lsum ^ 6 / n ^ 2 ≤
        1073741824 * K ^ 6 * (B.card : ℝ) * Ktr := by
      rw [hlift]
      have hmul := mul_le_mul_of_nonneg_left hBsq
        (by positivity : (0 : ℝ) ≤ (2 ^ 19 : ℝ) * K ^ 6 * δ ^ 4 * n ^ 2)
      have heq : (δ * n / 4) ^ 2 = δ ^ 2 * n ^ 2 / 16 := by ring
      rw [heq] at hBsq
      have hstep : (2 ^ 19 : ℝ) * K ^ 6 * δ ^ 4 * n ^ 2 * (δ ^ 2 * n ^ 2 / 16) =
          (2 ^ 15 : ℝ) * K ^ 6 * (δ ^ 6 * n ^ 4) := by
        norm_num
        ring
      have hstep2 : (2 ^ 15 : ℝ) * K ^ 6 * (δ ^ 6 * n ^ 4) =
          (2 ^ 15 : ℝ) * K ^ 3 * Lsum ^ 6 / n ^ 2 := by
        rw [hdelta_pow]
        field_simp [hKpos.ne', hnpos.ne']
      nlinarith [mul_le_mul_of_nonneg_left hBsq (by positivity : (0:ℝ) ≤ (2^19:ℝ)*K^6*δ^4*n^2), hstep, hstep2]
    have hm4_gt : (m : ℝ) ^ 4 > (2 ^ 15 : ℝ) * K ^ 3 * Lsum ^ 6 / n ^ 2 := by
      linarith
    have hn2pos : 0 < n ^ 2 := by positivity
    have hm4_gt' : (m : ℝ) ^ 4 * n ^ 2 > (2 ^ 15 : ℝ) * K ^ 3 * Lsum ^ 6 := by
      have := mul_lt_mul_of_pos_right hm4_gt hn2pos
      have heq : (2 ^ 15 : ℝ) * K ^ 3 * Lsum ^ 6 / n ^ 2 * n ^ 2 =
          (2 ^ 15 : ℝ) * K ^ 3 * Lsum ^ 6 := by
        field_simp [hnpos.ne']
      linarith
    have hK3pos : 0 < K ^ 3 := pow_pos hKpos 3
    have hL6pos : 0 < Lsum ^ 6 := pow_pos hLpos 6
    have hbasepos : 0 < K ^ 3 * Lsum ^ 6 := mul_pos hK3pos hL6pos
    have hcontrad : (2 ^ 15 : ℝ) * K ^ 3 * Lsum ^ 6 ≤ (2 ^ 12 : ℝ) * K ^ 3 * Lsum ^ 6 := by
      linarith [hml_bound, hm4_gt']
    norm_num at hcontrad
    nlinarith [hcontrad, hbasepos]
  exact hfinal

set_option maxHeartbeats 20000000 in
theorem bsg_int : ∃ D : ℝ, 1 ≤ D ∧
    ∀ (A : Finset ℤ) (K : ℝ), 1 ≤ K →
      (A.card : ℝ) ^ 3 ≤ K * (Finset.addEnergy A A : ℝ) →
      ∃ B ⊆ A, (A.card : ℝ) ≤ D * K * (B.card : ℝ) ∧
        ((B + B).card : ℝ) ≤ (B.card : ℝ) * (D * K ^ 12) := by
  refine ⟨2 ^ 60, by norm_num, ?_⟩
  intro A K hK hEnergy
  by_cases hA0 : A.card = 0
  · refine ⟨∅, Finset.empty_subset A, ?_, ?_⟩
    · simp [hA0]
    · simp
  · have hApos : 0 < A.card := Nat.pos_of_ne_zero hA0
    have hKpos : 0 < K := by linarith
    set n : ℝ := (A.card : ℝ) with hn
    have hnpos : 0 < n := by rw [hn]; exact_mod_cast hApos
    set s : ℝ := Real.sqrt K with hsdef
    have hspos : 0 < s := by
      rw [hsdef]
      exact Real.sqrt_pos.mpr hKpos
    have hssq : s ^ 2 = K := by
      rw [hsdef]
      exact Real.sq_sqrt (le_of_lt hKpos)
    have hs_ge1 : 1 ≤ s := by
      by_contra h
      have hlt : s < 1 := lt_of_not_ge h
      have hsq_lt : s ^ 2 < 1 ^ 2 := sq_lt_sq' (by linarith) hlt
      rw [hssq] at hsq_lt
      norm_num at hsq_lt
      linarith
    have hs_le_K : s ≤ K := by
      have hss : s ≤ s ^ 2 := by nlinarith [hspos, hs_ge1]
      rwa [hssq] at hss
    have hEn : Finset.addEnergy A A = ∑ t ∈ A + A, (sumRep A t) ^ 2 := by
      rw [Finset.addEnergy_eq_sum_sq']
      rfl
    have hEnergyEq : (Finset.addEnergy A A : ℝ) =
        ∑ t ∈ A + A, (sumRep A t : ℝ) ^ 2 := by
      rw [hEn]
      push_cast
      rfl
    let P : Finset ℤ := (A + A).filter (fun t => n / s ≤ (sumRep A t : ℝ))
    let Q : Finset ℤ := (A + A).filter (fun t => ¬ n / s ≤ (sumRep A t : ℝ))
    have hPsub : P ⊆ A + A := Finset.filter_subset _ _
    have hQsub : Q ⊆ A + A := Finset.filter_subset _ _
    have hPpop : ∀ t ∈ P, (A.card : ℝ) / s ≤ (sumRep A t : ℝ) := by
      intro t ht
      have h := (Finset.mem_filter.mp ht).2
      simpa [hn] using h
    have hQlow : ∀ t ∈ Q, (sumRep A t : ℝ) < (A.card : ℝ) / s := by
      intro t ht
      have hnot := (Finset.mem_filter.mp ht).2
      have hlt : (sumRep A t : ℝ) < n / s := lt_of_not_ge hnot
      simpa [hn] using hlt
    have hsplit : (∑ t ∈ A + A, (sumRep A t : ℝ) ^ 2) =
        (∑ t ∈ P, (sumRep A t : ℝ) ^ 2) + (∑ t ∈ Q, (sumRep A t : ℝ) ^ 2) := by
      have h := Finset.sum_filter_add_sum_filter_not (s := A + A)
        (p := fun t => n / s ≤ (sumRep A t : ℝ)) (f := fun t => (sumRep A t : ℝ) ^ 2)
      simpa [P, Q] using h.symm
    have hEge : n ^ 3 / K ≤
        (∑ t ∈ P, (sumRep A t : ℝ) ^ 2) + (∑ t ∈ Q, (sumRep A t : ℝ) ^ 2) := by
      rw [← hsplit, ← hEnergyEq]
      rw [div_le_iff₀ hKpos]
      simpa [hn, mul_comm] using hEnergy
    have hK36 : K ^ 3 ≤ K ^ 6 := by
      have h := pow_le_pow_right₀ hK (by norm_num : (3 : ℕ) ≤ 6)
      exact h
    by_cases hEP : n ^ 3 / (8 * K) ≤ ∑ t ∈ P, (sumRep A t : ℝ) ^ 2
    · obtain ⟨B, hBA, hBsize, hBdiff⟩ :=
        case_popular A K s hApos hKpos hspos hssq P hPsub hPpop hEP
      have hBsize' : n / (2 * s) ≤ (B.card : ℝ) := by
        simpa [hn] using hBsize
      have hBsize_lin : n ≤ 64 * K * (B.card : ℝ) := by
        have h1 : n / (2 * K) ≤ n / (2 * s) := by
          have hpos2s : 0 < 2 * s := by positivity
          have hpos2K : 0 < 2 * K := by positivity
          rw [div_le_div_iff₀ hpos2K hpos2s]
          nlinarith [hnpos, hs_le_K, hKpos]
        have h2 : n / (2 * K) ≤ (B.card : ℝ) := le_trans h1 hBsize'
        have h3 : n / (2 * K) * (2 * K) ≤ (B.card : ℝ) * (2 * K) := by
          exact mul_le_mul_of_nonneg_right h2 (by positivity)
        have h4 : n / (2 * K) * (2 * K) = n := by field_simp [hKpos.ne']
        nlinarith [h3, h4, hKpos]
      have hBdiff' : ((B - B).card : ℝ) ≤ 16384 * K ^ 3 * (B.card : ℝ) := by
        simpa [hn] using hBdiff
      have hdiff_big : ((B - B).card : ℝ) ≤ 1073741824 * K ^ 6 * (B.card : ℝ) := by
        have hBnonneg : 0 ≤ (B.card : ℝ) := by positivity
        have hK3nonneg : 0 ≤ K ^ 3 := by positivity
        have hcoef : (16384 : ℝ) * K ^ 3 ≤ 1073741824 * K ^ 6 := by
          have h1 : (16384 : ℝ) * K ^ 3 ≤ 1073741824 * K ^ 3 := by
            have := mul_le_mul_of_nonneg_right (by norm_num : (16384 : ℝ) ≤ 1073741824) hK3nonneg
            simpa using this
          have h2 : (1073741824 : ℝ) * K ^ 3 ≤ 1073741824 * K ^ 6 := by
            have := mul_le_mul_of_nonneg_left hK36 (by norm_num : (0 : ℝ) ≤ 1073741824)
            simpa using this
          linarith
        have h := mul_le_mul_of_nonneg_right hcoef hBnonneg
        linarith
      have hBpos : 0 < (B.card : ℝ) := by
        have hpos : 0 < n / (2 * s) := by positivity
        exact lt_of_lt_of_le hpos hBsize'
      have hDsize : n ≤ 2 ^ 60 * K * (B.card : ℝ) := by
        have hD : (64 : ℝ) ≤ 2 ^ 60 := by norm_num
        have hm := mul_le_mul_of_nonneg_right hD (by positivity : (0 : ℝ) ≤ K * (B.card : ℝ))
        have hm' : 64 * (K * (B.card : ℝ)) ≤ 2 ^ 60 * (K * (B.card : ℝ)) := by simpa using hm
        nlinarith [hBsize_lin, hm']
      refine ⟨B, hBA, hDsize, ?_⟩
      -- Ruzsa triangle
      have hRuz := Finset.ruzsa_triangle_inequality_add_sub_sub B B B
      have hRuzR : ((B + B).card : ℝ) * (B.card : ℝ) ≤
          ((B - B).card : ℝ) * ((B - B).card : ℝ) := by
        exact_mod_cast hRuz
      have hsqbound : ((B - B).card : ℝ) * ((B - B).card : ℝ) ≤
          (1073741824 * K ^ 6 * (B.card : ℝ)) * (1073741824 * K ^ 6 * (B.card : ℝ)) := by
        exact mul_le_mul hdiff_big hdiff_big (by positivity) (by positivity)
      have hcomb : ((B + B).card : ℝ) * (B.card : ℝ) ≤
          ((1073741824 * K ^ 6) ^ 2) * ((B.card : ℝ) * (B.card : ℝ)) := by
        nlinarith [hRuzR, hsqbound]
      have hdiv : ((B + B).card : ℝ) ≤
          ((1073741824 * K ^ 6) ^ 2) * (B.card : ℝ) := by
        have heq : ((1073741824 * K ^ 6) ^ 2) * ((B.card : ℝ) * (B.card : ℝ)) =
            (((1073741824 * K ^ 6) ^ 2) * (B.card : ℝ)) * (B.card : ℝ) := by ring
        rw [heq] at hcomb
        exact le_of_mul_le_mul_right hcomb hBpos
      have hDval : ((1073741824 * K ^ 6) ^ 2) = 2 ^ 60 * K ^ 12 := by
        norm_num
        ring
      rw [hDval] at hdiv
      simpa [mul_assoc, mul_comm, mul_left_comm] using hdiv
    · have hEP_lt : (∑ t ∈ P, (sumRep A t : ℝ) ^ 2) < n ^ 3 / (8 * K) :=
        lt_of_not_ge hEP
      have hEQ : (7 / 8 : ℝ) * (A.card : ℝ) ^ 3 / K ≤
          ∑ t ∈ Q, (sumRep A t : ℝ) ^ 2 := by
        have hEP' : (∑ t ∈ P, (sumRep A t : ℝ) ^ 2) < n ^ 3 / (8 * K) := hEP_lt
        have hKterm : n ^ 3 / (8 * K) = (1 / 8 : ℝ) * (n ^ 3 / K) := by
          field_simp [hKpos.ne']
        have htarget : (7 / 8 : ℝ) * n ^ 3 / K ≤
            (∑ t ∈ Q, (sumRep A t : ℝ) ^ 2) := by
          have hsum := hEge
          have hrew : (7 / 8 : ℝ) * n ^ 3 / K = n ^ 3 / K - (1 / 8 : ℝ) * (n ^ 3 / K) := by
            field_simp [hKpos.ne']
            ring
          linarith
        simpa [hn] using htarget
      obtain ⟨B, hBA, hBsize, hBdiff⟩ :=
        case_low A K s hApos hK (lt_of_lt_of_le (by norm_num) hK) hspos hssq
          Q hQsub hQlow hEQ
      have hBsize' : n / (64 * K) ≤ (B.card : ℝ) := by
        simpa [hn] using hBsize
      have hBpos : 0 < (B.card : ℝ) := lt_of_lt_of_le (by positivity) hBsize'
      have hDsize : n ≤ 2 ^ 60 * K * (B.card : ℝ) := by
        have h1 : n ≤ 64 * K * (B.card : ℝ) := by
          have hm := mul_le_mul_of_nonneg_right hBsize' (by positivity : (0 : ℝ) ≤ 64 * K)
          have heq : n / (64 * K) * (64 * K) = n := by field_simp [hKpos.ne', (by norm_num : (64 : ℝ) ≠ 0)]
          nlinarith [hm, heq, hKpos]
        have hD : (64 : ℝ) ≤ 2 ^ 60 := by norm_num
        have hm := mul_le_mul_of_nonneg_right hD (by positivity : (0 : ℝ) ≤ K * (B.card : ℝ))
        have hm' : 64 * (K * (B.card : ℝ)) ≤ 2 ^ 60 * (K * (B.card : ℝ)) := by simpa using hm
        nlinarith [h1, hm']
      refine ⟨B, hBA, hDsize, ?_⟩
      have hdiff_big : ((B - B).card : ℝ) ≤ 1073741824 * K ^ 6 * (B.card : ℝ) := by
        simpa [hn] using hBdiff
      have hRuz := Finset.ruzsa_triangle_inequality_add_sub_sub B B B
      have hRuzR : ((B + B).card : ℝ) * (B.card : ℝ) ≤
          ((B - B).card : ℝ) * ((B - B).card : ℝ) := by
        exact_mod_cast hRuz
      have hsqbound : ((B - B).card : ℝ) * ((B - B).card : ℝ) ≤
          (1073741824 * K ^ 6 * (B.card : ℝ)) * (1073741824 * K ^ 6 * (B.card : ℝ)) := by
        exact mul_le_mul hdiff_big hdiff_big (by positivity) (by positivity)
      have hcomb : ((B + B).card : ℝ) * (B.card : ℝ) ≤
          ((1073741824 * K ^ 6) ^ 2) * ((B.card : ℝ) * (B.card : ℝ)) := by
        nlinarith [hRuzR, hsqbound]
      have heq : ((1073741824 * K ^ 6) ^ 2) * ((B.card : ℝ) * (B.card : ℝ)) =
          (((1073741824 * K ^ 6) ^ 2) * (B.card : ℝ)) * (B.card : ℝ) := by ring
      rw [heq] at hcomb
      have hdiv : ((B + B).card : ℝ) ≤ ((1073741824 * K ^ 6) ^ 2) * (B.card : ℝ) :=
        le_of_mul_le_mul_right hcomb hBpos
      have hDval : ((1073741824 * K ^ 6) ^ 2) = 2 ^ 60 * K ^ 12 := by
        norm_num
        ring
      rw [hDval] at hdiv
      simpa [mul_assoc, mul_comm, mul_left_comm] using hdiv

def natEmbed : ℕ ↪ ℤ := ⟨fun n => (n : ℤ), by intro a b h; exact Nat.cast_injective h⟩

lemma mem_map_natEmbed {A : Finset ℕ} {z : ℤ} :
    z ∈ A.map natEmbed ↔ ∃ a ∈ A, (a : ℤ) = z := by
  rw [Finset.mem_map]
  rfl

set_option maxHeartbeats 20000000 in
lemma addEnergy_map_natEmbed (A : Finset ℕ) :
    Finset.addEnergy (A.map natEmbed) (A.map natEmbed) = Finset.addEnergy A A := by
  classical
  rw [Finset.addEnergy, Finset.addEnergy]
  symm
  refine Finset.card_bij
    (fun (q : (ℕ × ℕ) × (ℕ × ℕ)) _ =>
      (((q.1.1 : ℤ), (q.1.2 : ℤ)), ((q.2.1 : ℤ), (q.2.2 : ℤ)))) ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_product] at hq
    obtain ⟨hqprod, hEqN⟩ := hq
    obtain ⟨⟨ha1, ha2⟩, ⟨ha3, ha4⟩⟩ := hqprod
    rw [Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · rw [Finset.mem_product]
      refine ⟨?_, ?_⟩
      · rw [Finset.mem_product]
        exact ⟨mem_map_natEmbed.mpr ⟨q.1.1, ha1, rfl⟩,
          mem_map_natEmbed.mpr ⟨q.1.2, ha2, rfl⟩⟩
      · rw [Finset.mem_product]
        exact ⟨mem_map_natEmbed.mpr ⟨q.2.1, ha3, rfl⟩,
          mem_map_natEmbed.mpr ⟨q.2.2, ha4, rfl⟩⟩
    · dsimp only
      exact_mod_cast hEqN
  · intro q1 hq1 q2 hq2 h
    have h1 := congrArg (fun p : (ℤ × ℤ) × (ℤ × ℤ) => p.1.1) h
    have h2 := congrArg (fun p : (ℤ × ℤ) × (ℤ × ℤ) => p.1.2) h
    have h3 := congrArg (fun p : (ℤ × ℤ) × (ℤ × ℤ) => p.2.1) h
    have h4 := congrArg (fun p : (ℤ × ℤ) × (ℤ × ℤ) => p.2.2) h
    simp only at h1 h2 h3 h4
    have e1 : q1.1.1 = q2.1.1 := by exact_mod_cast h1
    have e2 : q1.1.2 = q2.1.2 := by exact_mod_cast h2
    have e3 : q1.2.1 = q2.2.1 := by exact_mod_cast h3
    have e4 : q1.1.2 = q2.1.2 := e2
    have e3' : q1.2.1 = q2.2.1 := e3
    have e4' : q1.2.2 = q2.2.2 := by exact_mod_cast h4
    cases q1 with
    | mk p1 r1 =>
      cases q2 with
      | mk p2 r2 =>
        cases p1 with
        | mk a b =>
          cases p2 with
          | mk a' b' =>
            cases r1 with
            | mk c d =>
              cases r2 with
              | mk c' d' =>
                simp only at e1 e2 e3' e4'
                subst a'
                subst b'
                subst c'
                subst d'
                rfl
  · intro q hq
    rcases q with ⟨⟨z1, z2⟩, ⟨z3, z4⟩⟩
    simp only [Finset.mem_filter, Finset.mem_product, mem_map_natEmbed] at hq ⊢
    rcases hq with ⟨⟨⟨⟨a1, ha1, rfl⟩, ⟨a2, ha2, rfl⟩⟩, ⟨⟨a3, ha3, rfl⟩, ⟨a4, ha4, rfl⟩⟩⟩, heq⟩
    refine ⟨((a1, a2), (a3, a4)), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨⟨ha1, ha2⟩, ⟨ha3, ha4⟩⟩, ?_⟩
      norm_num at heq ⊢
      omega
    · simp only

lemma card_B_map_natEmbed (B : Finset ℕ) :
    (B.map natEmbed).card = B.card := Finset.card_map _

lemma add_map_natEmbed (B C : Finset ℕ) :
    (B.map natEmbed + C.map natEmbed) = (B + C).map natEmbed := by
  ext z
  simp only [mem_map_natEmbed, Finset.mem_add, Prod.exists]
  constructor
  · rintro ⟨z1, hz1, z2, hz2, rfl⟩
    rcases hz1 with ⟨b1, hb1, rfl⟩
    rcases hz2 with ⟨b2, hb2, rfl⟩
    refine ⟨b1 + b2, ⟨b1, hb1, b2, hb2, rfl⟩, ?_⟩
    push_cast
    rfl
  · rintro ⟨n, ⟨b1, hb1, b2, hb2, rfl⟩, rfl⟩
    refine ⟨(b1 : ℤ), ⟨b1, hb1, rfl⟩, (b2 : ℤ), ⟨b2, hb2, rfl⟩, ?_⟩
    push_cast
    rfl

lemma bsg_nat : ∃ D : ℝ, 1 ≤ D ∧
    ∀ (A : Finset ℕ) (K : ℝ), 1 ≤ K →
      (A.card : ℝ) ^ 3 ≤ K * (Finset.addEnergy A A : ℝ) →
      ∃ B ⊆ A, (A.card : ℝ) ≤ D * K * (B.card : ℝ) ∧
        ((B + B).card : ℝ) ≤ (B.card : ℝ) * (D * K ^ 12) := by
  obtain ⟨D, hD, hBSG⟩ := bsg_int
  refine ⟨D, hD, ?_⟩
  intro A K hK hEnergy
  let Aint : Finset ℤ := A.map natEmbed
  have hAcard : (Aint.card : ℝ) = (A.card : ℝ) := by
    simp [Aint, card_B_map_natEmbed]
  have hEnergyInt : (Aint.card : ℝ) ^ 3 ≤ K * (Finset.addEnergy Aint Aint : ℝ) := by
    have hEn : Finset.addEnergy Aint Aint = Finset.addEnergy A A := by
      simpa [Aint] using addEnergy_map_natEmbed A
    rw [hEn, hAcard]
    exact hEnergy
  obtain ⟨Bint, hBintSub, hSizeInt, hSumInt⟩ := hBSG Aint K hK hEnergyInt
  let B : Finset ℕ := A.filter (fun a : ℕ => ((a : ℤ) ∈ Bint))
  have hBsub : B ⊆ A := Finset.filter_subset _ _
  have hBimage : B.map natEmbed = Bint := by
    ext z
    simp only [mem_map_natEmbed]
    constructor
    · rintro ⟨a, haB, rfl⟩
      exact (Finset.mem_filter.mp haB).2
    · intro hz
      have hzA : z ∈ Aint := hBintSub hz
      rw [mem_map_natEmbed] at hzA
      rcases hzA with ⟨a, haA, rfl⟩
      refine ⟨a, ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨haA, hz⟩
  have hBcard : (B.card : ℝ) = (Bint.card : ℝ) := by
    rw [← hBimage]
    simp [card_B_map_natEmbed]
  rw [hAcard] at hSizeInt
  rw [← hBcard] at hSizeInt
  refine ⟨B, hBsub, hSizeInt, ?_⟩
  have hBsumCard : ((B + B).card : ℝ) = ((Bint + Bint).card : ℝ) := by
    have hsummap : (B + B).map natEmbed = Bint + Bint := by
      rw [← hBimage]
      exact (add_map_natEmbed B B).symm
    have hcard := congrArg Finset.card hsummap
    rw [card_B_map_natEmbed] at hcard
    exact_mod_cast hcard
  rw [hBsumCard, hBcard]
  exact hSumInt

end
end BSG

namespace MidR1

private lemma extract_core
    (D : ℝ) (hD1 : 1 ≤ D)
    (hBSG : ∀ (A : Finset ℕ) (K : ℝ), 1 ≤ K →
      (A.card : ℝ) ^ 3 ≤ K * (Finset.addEnergy A A : ℝ) →
      ∃ B ⊆ A, (A.card : ℝ) ≤ D * K * (B.card : ℝ) ∧
        ((B + B).card : ℝ) ≤ (B.card : ℝ) * (D * K ^ 12))
    (n : ℕ) (hnD : D < (n : ℝ))
    (N : ℕ) (K : ℝ) (A : Finset ℕ) (hK : 2 ≤ K) (hAcardN : A.card ≤ N)
    (hrich : (N : ℝ) ^ 2 / K <
      ((A ×ˢ A).filter (fun p : ℕ × ℕ => p.1 < p.2 ∧ 2 * p.2 - p.1 ∈ A)).card) :
    ∃ S : Finset ℕ, S ⊆ A ∧
      (N : ℝ) / K ^ (n + 24) ≤ (S.card : ℝ) ∧
      ((S + S).card : ℝ) ≤ K ^ (n + 24) * (S.card : ℝ) ∧
      0 < (S.card : ℝ) ∧ (S.card : ℝ) ≤ (N : ℝ) := by
  classical
  let mid : Finset (ℕ × ℕ) :=
    (A ×ˢ A).filter (fun p : ℕ × ℕ => p.1 < p.2 ∧ 2 * p.2 - p.1 ∈ A)
  have hrich' : (N : ℝ) ^ 2 / K < (mid.card : ℝ) := by
    simpa [mid] using hrich
  have hKpos : 0 < K := by linarith
  have hmid_card_le : mid.card ≤ A.card * A.card := by
    have h := Finset.card_le_card
      (Finset.filter_subset (fun p : ℕ × ℕ => p.1 < p.2 ∧ 2 * p.2 - p.1 ∈ A) (A ×ˢ A))
    simpa [mid, Finset.card_product] using h
  have hApos : 0 < A.card := by
    by_contra hA0
    have hA0' : A.card = 0 := Nat.eq_zero_of_not_pos hA0
    have hmid0 : mid.card = 0 := by
      have hle := hmid_card_le
      rw [hA0'] at hle
      omega
    have hlt0 : (N : ℝ) ^ 2 / K < 0 := by
      have htmp := hrich'
      rw [hmid0] at htmp
      simpa using htmp
    have hnonneg : 0 ≤ (N : ℝ) ^ 2 / K :=
      div_nonneg (sq_nonneg _) hKpos.le
    linarith
  have hNpos_nat : 0 < N := lt_of_lt_of_le hApos hAcardN
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast hNpos_nat
  have hAposR : 0 < (A.card : ℝ) := by exact_mod_cast hApos
  have hmid_le_A2 : (mid.card : ℝ) ≤ (A.card : ℝ) ^ 2 := by
    have hcast : ((mid.card : ℕ) : ℝ) ≤ ((A.card * A.card : ℕ) : ℝ) :=
      Nat.cast_le.mpr hmid_card_le
    push_cast at hcast
    simpa [pow_two] using hcast
  have hN2_lt_Kmid : (N : ℝ) ^ 2 < K * (mid.card : ℝ) := by
    have h := (div_lt_iff₀ hKpos).mp hrich'
    linarith [h]
  have hN2_lt_KA2 : (N : ℝ) ^ 2 < K * (A.card : ℝ) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hmid_le_A2 hKpos.le
    linarith [hN2_lt_Kmid, hmul]
  let u : Finset ℕ := A.image (fun b : ℕ => b + b)
  let E : Finset (ℕ × ℕ) := (A ×ˢ A).filter (fun p : ℕ × ℕ => p.1 + p.2 ∈ u)
  have hmid_le_E : mid.card ≤ E.card := by
    refine Finset.card_le_card_of_injOn
      (fun p : ℕ × ℕ => (p.1, 2 * p.2 - p.1)) ?_ ?_
    · intro p hp
      have hp_mem : p ∈ mid := by simpa using hp
      have hprod : p ∈ A ×ˢ A := (Finset.mem_filter.mp hp_mem).1
      have hcond : p.1 < p.2 ∧ 2 * p.2 - p.1 ∈ A := (Finset.mem_filter.mp hp_mem).2
      have haA : p.1 ∈ A := (Finset.mem_product.mp hprod).1
      have hbA : p.2 ∈ A := (Finset.mem_product.mp hprod).2
      have hcA : 2 * p.2 - p.1 ∈ A := hcond.2
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨haA, hcA⟩, ?_⟩
      refine Finset.mem_image.mpr ⟨p.2, hbA, ?_⟩
      dsimp only
      omega
    · intro p hp q hq hEq
      have hp_mem : p ∈ mid := by simpa using hp
      have hq_mem : q ∈ mid := by simpa using hq
      have hltp : p.1 < p.2 := (Finset.mem_filter.mp hp_mem).2.1
      have hltq : q.1 < q.2 := (Finset.mem_filter.mp hq_mem).2.1
      dsimp only at hEq
      have hpair := Prod.ext_iff.mp hEq
      have h1 : p.1 = q.1 := hpair.1
      have h2 : 2 * p.2 - p.1 = 2 * q.2 - q.1 := hpair.2
      have h2' : p.2 = q.2 := by omega
      exact Prod.ext h1 h2'
  have hcs : E.card ^ 2 ≤ u.card * Finset.addEnergy A A := by
    simpa [E, u] using Finset.card_sq_le_card_mul_addEnergy A A u
  have hucard : u.card ≤ A.card := by
    dsimp [u]
    exact Finset.card_image_le
  have hT2 : (E.card : ℝ) ^ 2 ≤
      (A.card : ℝ) * (Finset.addEnergy A A : ℝ) := by
    have hcsR : ((E.card ^ 2 : ℕ) : ℝ) ≤
        ((u.card * Finset.addEnergy A A : ℕ) : ℝ) := Nat.cast_le.mpr hcs
    push_cast at hcsR
    calc (E.card : ℝ) ^ 2 ≤ (u.card : ℝ) * (Finset.addEnergy A A : ℝ) := hcsR
      _ ≤ (A.card : ℝ) * (Finset.addEnergy A A : ℝ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hucard) (Nat.cast_nonneg _)
  have hN2K_lt_E : (N : ℝ) ^ 2 / K < (E.card : ℝ) :=
    lt_of_lt_of_le hrich' (by exact_mod_cast hmid_le_E)
  have hN2K_nonneg : 0 ≤ (N : ℝ) ^ 2 / K :=
    div_nonneg (sq_nonneg _) hKpos.le
  have hsq : ((N : ℝ) ^ 2 / K) ^ 2 < (E.card : ℝ) ^ 2 :=
    (sq_lt_sq₀ hN2K_nonneg (Nat.cast_nonneg E.card)).mpr hN2K_lt_E
  have hKey : ((N : ℝ) ^ 2 / K) ^ 2 <
      (A.card : ℝ) * (Finset.addEnergy A A : ℝ) :=
    hsq.trans_le hT2
  have hKey' : (N : ℝ) ^ 4 / K ^ 2 <
      (A.card : ℝ) * (Finset.addEnergy A A : ℝ) := by
    have heq : ((N : ℝ) ^ 2 / K) ^ 2 = (N : ℝ) ^ 4 / K ^ 2 := by
      field_simp [hKpos.ne']
    rwa [heq] at hKey
  have hK2pos : 0 < K ^ 2 := pow_pos hKpos 2
  have hN4_lt : (N : ℝ) ^ 4 <
      (A.card : ℝ) * (Finset.addEnergy A A : ℝ) * K ^ 2 :=
    (div_lt_iff₀ hK2pos).mp hKey'
  have ha_le_N : (A.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hAcardN
  have hA4_le_N4 : (A.card : ℝ) ^ 4 ≤ (N : ℝ) ^ 4 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) ha_le_N 4
  have hA4_lt : (A.card : ℝ) ^ 4 <
      (A.card : ℝ) * (Finset.addEnergy A A : ℝ) * K ^ 2 :=
    lt_of_le_of_lt hA4_le_N4 hN4_lt
  have hA3_le : (A.card : ℝ) ^ 3 ≤
      K ^ 2 * (Finset.addEnergy A A : ℝ) := by
    have hmul' : (A.card : ℝ) * (A.card : ℝ) ^ 3 <
        (A.card : ℝ) * ((Finset.addEnergy A A : ℝ) * K ^ 2) := by
      calc (A.card : ℝ) * (A.card : ℝ) ^ 3 = (A.card : ℝ) ^ 4 := by ring
        _ < (A.card : ℝ) * (Finset.addEnergy A A : ℝ) * K ^ 2 := hA4_lt
        _ = (A.card : ℝ) * ((Finset.addEnergy A A : ℝ) * K ^ 2) := by ring
    have h3 : (A.card : ℝ) ^ 3 ≤
        (Finset.addEnergy A A : ℝ) * K ^ 2 :=
      le_of_lt ((mul_lt_mul_iff_right₀ hAposR).mp hmul')
    nlinarith [h3]
  have hK2_ge1 : 1 ≤ K ^ 2 := by nlinarith [hK]
  obtain ⟨B, hBA, hBcard, hBdbl⟩ := hBSG A (K ^ 2) hK2_ge1 hA3_le
  have hn_lt_two : (n : ℝ) < (2 : ℝ) ^ n := by
    exact_mod_cast (Nat.lt_two_pow_self (n := n))
  have htwo_le_Kpow : (2 : ℝ) ^ n ≤ K ^ n :=
    pow_le_pow_left₀ (by norm_num) hK n
  have hD_lt_Kn : D < K ^ n :=
    lt_of_lt_of_le (lt_trans hnD hn_lt_two) htwo_le_Kpow
  have hD_K24_lt : D * K ^ 24 < K ^ (n + 24) := by
    calc D * K ^ 24 < K ^ n * K ^ 24 :=
          mul_lt_mul_of_pos_right hD_lt_Kn (pow_pos hKpos 24)
      _ = K ^ (n + 24) := by rw [pow_add]
  have hK3_le_K24 : K ^ 3 ≤ K ^ 24 :=
    pow_le_pow_right₀ (by linarith) (by norm_num : 3 ≤ 24)
  have hD_nonneg : 0 ≤ D := le_trans zero_le_one hD1
  have hD_K3_le : D * K ^ 3 ≤ D * K ^ 24 :=
    mul_le_mul_of_nonneg_left hK3_le_K24 hD_nonneg
  have hD_K3_lt : D * K ^ 3 < K ^ (n + 24) :=
    lt_of_le_of_lt hD_K3_le hD_K24_lt
  let b : ℝ := (B.card : ℝ)
  have hb_nonneg : 0 ≤ b := Nat.cast_nonneg B.card
  have hA2_le_rhs : (A.card : ℝ) ^ 2 ≤ (D * K ^ 2 * b) ^ 2 := by
    have hb_eq : (B.card : ℝ) = b := rfl
    rw [← hb_eq]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hBcard 2
  have hN2_lt_DK3bsq : (N : ℝ) ^ 2 < (D * K ^ 3 * b) ^ 2 := by
    have h1 : (N : ℝ) ^ 2 < K * (A.card : ℝ) ^ 2 := hN2_lt_KA2
    have h2 : K * (A.card : ℝ) ^ 2 ≤ K * (D * K ^ 2 * b) ^ 2 :=
      mul_le_mul_of_nonneg_left hA2_le_rhs hKpos.le
    have h3 : K * (D * K ^ 2 * b) ^ 2 ≤ (D * K ^ 3 * b) ^ 2 := by
      have hK56 : K ^ 5 ≤ K ^ 6 :=
        pow_le_pow_right₀ (by linarith) (by norm_num : 5 ≤ 6)
      have hbase : D ^ 2 * K ^ 5 ≤ D ^ 2 * K ^ 6 :=
        mul_le_mul_of_nonneg_left hK56 (sq_nonneg D)
      have hmul := mul_le_mul_of_nonneg_right hbase (sq_nonneg b)
      have heq1 : K * (D * K ^ 2 * b) ^ 2 = D ^ 2 * K ^ 5 * b ^ 2 := by ring
      have heq2 : (D * K ^ 3 * b) ^ 2 = D ^ 2 * K ^ 6 * b ^ 2 := by ring
      rwa [heq1, heq2]
    linarith [h1, h2, h3]
  have hDK3_nonneg : 0 ≤ D * K ^ 3 * b := by
    exact mul_nonneg (mul_nonneg hD_nonneg (pow_nonneg hKpos.le 3)) hb_nonneg
  have hN_lt_DK3b : (N : ℝ) < D * K ^ 3 * b :=
    (sq_lt_sq₀ (Nat.cast_nonneg N) hDK3_nonneg).mp hN2_lt_DK3bsq
  have hDK3_pos : 0 < D * K ^ 3 :=
    mul_pos (lt_of_lt_of_le zero_lt_one hD1) (pow_pos hKpos 3)
  have hbpos : 0 < b := by
    by_contra hb
    have hb0 : b = 0 := le_antisymm (not_lt.mp hb) hb_nonneg
    rw [hb0, mul_zero] at hN_lt_DK3b
    linarith
  have hsize : (N : ℝ) / K ^ (n + 24) ≤ b := by
    have hdiv1 : (N : ℝ) / K ^ (n + 24) ≤ (N : ℝ) / (D * K ^ 3) :=
      div_le_div_of_nonneg_left hNpos.le hDK3_pos (le_of_lt hD_K3_lt)
    have hdiv2 : (N : ℝ) / (D * K ^ 3) < b := by
      refine (div_lt_iff₀ hDK3_pos).mpr ?_
      simpa [mul_comm] using hN_lt_DK3b
    exact le_trans hdiv1 (le_of_lt hdiv2)
  have hKpow_eq : (K ^ 2) ^ 12 = K ^ 24 := by
    rw [← pow_mul]
  have hBdbl' : ((B + B).card : ℝ) ≤ b * (D * K ^ 24) := by
    have htmp := hBdbl
    rw [hKpow_eq] at htmp
    simpa [b] using htmp
  have hdbl : ((B + B).card : ℝ) ≤ K ^ (n + 24) * b := by
    have hDK24_le : D * K ^ 24 ≤ K ^ (n + 24) := le_of_lt hD_K24_lt
    have hmulD := mul_le_mul_of_nonneg_right hDK24_le hb_nonneg
    calc ((B + B).card : ℝ) ≤ b * (D * K ^ 24) := hBdbl'
      _ = (D * K ^ 24) * b := by ring
      _ ≤ K ^ (n + 24) * b := hmulD
  have hBcard_le_N : b ≤ (N : ℝ) := by
    have hle : B.card ≤ A.card := Finset.card_le_card hBA
    have hle' : B.card ≤ N := le_trans hle hAcardN
    dsimp [b]
    exact_mod_cast hle'
  refine ⟨B, hBA, ?_, ?_, ?_, ?_⟩
  · simpa [b] using hsize
  · simpa [b] using hdbl
  · simpa [b] using hbpos
  · simpa [b] using hBcard_le_N

end MidR1

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R30_H2_R3_H2_R2_H1_R1.H1 := by
  obtain ⟨D, hD1, hBSG⟩ := BSG.bsg_nat
  obtain ⟨n, hnD⟩ := exists_nat_gt D
  refine ⟨n + 24, ?_⟩
  intro N K A hK hAcardN hrich
  obtain ⟨S, hSA, hsize, hdbl, _, _⟩ :=
    MidR1.extract_core D hD1 hBSG n hnD N K A hK hAcardN hrich
  exact ⟨S, hSA, hsize, hdbl⟩
