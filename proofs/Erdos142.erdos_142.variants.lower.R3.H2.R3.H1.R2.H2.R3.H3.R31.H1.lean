import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R2_H2_R3_H3_R31
import Mathlib

/-!
Step H1 of the reduction Erdos142.erdos_142.variants.lower.R3.H2.R3.H1.R2.H2.R3.H3.R31

Balog-Szemeredi-Gowers for the graph of a map xi : ZMod p -> ZMod p, with a bounded Freiman kernel.

Let A be the graph of xi over the whole of ZMod p, a subset of the group (ZMod p) x (ZMod p) with
p elements. The quadruples counted in the hypothesis inject into the additive quadruples of A, so
the additive energy of A is at least c * p^3 = c * |A|^3. Balog-Szemeredi-Gowers gives a subset A'
of A with |A'| >= (c/8) |A| and |A' - A'| <= (2^24 / c^10) |A'|. Since A' lies in a graph, it is
the graph of xi over H = (first coordinates of A'), and |H| = |A'|. This gives the first two
conclusions.

For the kernel Y = { xi a + xi b - xi c - xi d : a, b, c, d in H, a + b - c - d = 0 } the map
(h, y) -> (h, xi h + y) is an injection of H x Y into 3 G - 2 G, where G is the graph of xi over
H: indeed (h, xi h + y) = (h, xi h) + (a, xi a) + (b, xi b) - ((c, xi c) + (d, xi d)). By the
Pluennecke-Ruzsa inequality (Mathlib, pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub with
m = 3 and n = 2) the set 3 G - 2 G has at most (|G - G| / |G|)^5 |G| elements, so
|H| |Y| <= K^5 |H| with K = 2^24 / c^10, and |Y| <= K^5 because H is not empty.

Source of the Balog-Szemeredi-Gowers core: the four lemmas bsg_popular_edges, bsg_good_subset,
bsg_path_count and bsg_small_diff in the section Copied below are copied from the merged
reduction file reductions/Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R3.H1.R1.H2.R1.lean of
this project (its inline proof of the Balog-Szemeredi-Gowers theorem in an arbitrary additive
commutative group); the only change is that the unused hypothesis c <= 1 of bsg_small_diff was
removed. That file is not in the import chain of this step, so the lemmas cannot be imported.
Everything in the section Graph is new.
-/

namespace OMA.S50BSG
open Finset

section Copied

open scoped Classical Pointwise

-- Begin of the block copied from
-- reductions/Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R3.H1.R1.H2.R1.lean
/-- Step 1 of Balog-Szemeredi-Gowers: extract the set `P` of popular sums and the
corresponding bipartite edge set `E ⊆ A ×ˢ A`. -/
lemma bsg_popular_edges {G : Type} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) {c : ℝ} (hA_ne : A.Nonempty) (hc_pos : 0 < c)
    (hE_A : c * (#A : ℝ) ^ 3 ≤
      (#(((A ×ˢ A) ×ˢ (A ×ˢ A)).filter
        (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)) : ℝ)) :
    ∃ (P : Finset G) (E : Finset (G × G)),
      E ⊆ A ×ˢ A ∧
      (∀ q ∈ E, q.1 + q.2 ∈ P) ∧
      (#P : ℝ) ≤ (#A : ℝ) / (c / 2) ∧
      (c / 2) * (#A : ℝ) ^ 2 ≤ (#E : ℝ) := by
  set N : ℝ := (#A : ℝ)
  have hN_pos : 0 < N := by
    rw [show N = (#A : ℝ) from rfl]
    exact_mod_cast card_pos.mpr hA_ne
  set δ : ℝ := c / 2
  have hδ_pos : 0 < δ := by positivity
  set S : Finset G := (A ×ˢ A).image (fun q => q.1 + q.2)
  let r : G → ℕ := fun s => #((A ×ˢ A).filter (fun q => q.1 + q.2 = s))
  have hr_le : ∀ s : G, (r s : ℝ) ≤ N := by
    intro s
    have hcard : r s ≤ #A := by
      refine card_le_card_of_injOn Prod.fst ?_ ?_
      · intro q hq
        exact (mem_product.mp (mem_filter.mp hq).1).1
      · intro q₁ hq₁ q₂ hq₂ hfst
        have h1 : q₁.1 + q₁.2 = s := (mem_filter.mp hq₁).2
        have h2 : q₂.1 + q₂.2 = s := (mem_filter.mp hq₂).2
        have hsnd : q₁.2 = q₂.2 := add_left_cancel (by rw [h1, ← h2, hfst])
        exact Prod.ext hfst hsnd
    change (r s : ℝ) ≤ (#A : ℝ)
    exact_mod_cast hcard
  have hr_sum : ∑ s ∈ S, (r s : ℝ) = N ^ 2 := by
    have hfib : #(A ×ˢ A) = ∑ s ∈ S, r s :=
      card_eq_sum_card_fiberwise (f := fun q : G × G => q.1 + q.2) (s := A ×ˢ A) (t := S)
        (fun q hq => mem_image_of_mem _ hq)
    have hprod : (#(A ×ˢ A) : ℝ) = N ^ 2 := by
      rw [card_product, Nat.cast_mul]
      ring
    rw [← hprod, hfib, Nat.cast_sum]
  have hr_sq_sum : ∑ s ∈ S, (r s : ℝ) ^ 2 =
      (#(((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)) : ℝ) := by
    set Q : Finset ((G × G) × (G × G)) :=
      ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)
    have hfib : #Q = ∑ s ∈ S, #(Q.filter (fun q => q.1.1 + q.1.2 = s)) :=
      card_eq_sum_card_fiberwise (f := fun q => q.1.1 + q.1.2) (s := Q) (t := S)
        (fun q hq => mem_image_of_mem _ (mem_product.mp (mem_filter.mp hq).1).1)
    have hfiber_eq : ∀ s ∈ S, #(Q.filter (fun q => q.1.1 + q.1.2 = s)) = r s * r s := by
      intro s _
      have hset : Q.filter (fun q => q.1.1 + q.1.2 = s) =
          ((A ×ˢ A).filter (fun p => p.1 + p.2 = s)) ×ˢ
            ((A ×ˢ A).filter (fun p => p.1 + p.2 = s)) := by
        ext ⟨p₁, p₂⟩
        simp only [Q, mem_filter, mem_product]
        constructor
        · rintro ⟨⟨⟨hp₁, hp₂⟩, heq⟩, hs⟩
          exact ⟨⟨hp₁, hs⟩, ⟨hp₂, heq.symm.trans hs⟩⟩
        · rintro ⟨⟨hp₁, hs₁⟩, ⟨hp₂, hs₂⟩⟩
          exact ⟨⟨⟨hp₁, hp₂⟩, hs₁.trans hs₂.symm⟩, hs₁⟩
      rw [hset, card_product]
    have hQ : #Q = ∑ s ∈ S, r s ^ 2 := by
      rw [hfib]
      refine sum_congr rfl fun s hs => ?_
      rw [hfiber_eq s hs, sq]
    rw [show (#Q : ℝ) = ∑ s ∈ S, (r s : ℝ) ^ 2 by
      rw [hQ, Nat.cast_sum]
      simp only [Nat.cast_pow]]
  set P : Finset G := S.filter (fun s => δ * N ≤ (r s : ℝ))
  set E : Finset (G × G) := (A ×ˢ A).filter (fun q => q.1 + q.2 ∈ P)
  have hsum_P_sq : δ * N ^ 3 ≤ ∑ s ∈ P, (r s : ℝ) ^ 2 := by
    have hsplit : (∑ s ∈ P, (r s : ℝ) ^ 2) +
        (∑ s ∈ S.filter (fun s => ¬ (δ * N ≤ (r s : ℝ))), (r s : ℝ) ^ 2) =
        ∑ s ∈ S, (r s : ℝ) ^ 2 :=
      sum_filter_add_sum_filter_not S (fun s => δ * N ≤ (r s : ℝ)) (fun s => (r s : ℝ) ^ 2)
    have hnotP : ∑ s ∈ S.filter (fun s => ¬ (δ * N ≤ (r s : ℝ))), (r s : ℝ) ^ 2 ≤ δ * N ^ 3 := by
      calc ∑ s ∈ S.filter (fun s => ¬ (δ * N ≤ (r s : ℝ))), (r s : ℝ) ^ 2
          ≤ ∑ s ∈ S.filter (fun s => ¬ (δ * N ≤ (r s : ℝ))), (δ * N) * (r s : ℝ) := by
            refine sum_le_sum fun s hs => ?_
            have hlt : (r s : ℝ) < δ * N := not_le.mp (mem_filter.mp hs).2
            rw [sq]
            exact mul_le_mul_of_nonneg_right hlt.le (Nat.cast_nonneg _)
        _ = (δ * N) * ∑ s ∈ S.filter (fun s => ¬ (δ * N ≤ (r s : ℝ))), (r s : ℝ) := by
            rw [← mul_sum]
        _ ≤ (δ * N) * ∑ s ∈ S, (r s : ℝ) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
              Nat.cast_nonneg _
        _ = (δ * N) * N ^ 2 := by rw [hr_sum]
        _ = δ * N ^ 3 := by ring
    have htotal : 2 * δ * N ^ 3 ≤ ∑ s ∈ S, (r s : ℝ) ^ 2 := by
      rw [hr_sq_sum]
      have h2δ : 2 * δ = c := by ring
      rw [h2δ]
      exact hE_A
    linarith
  have hsum_P : δ * N ^ 2 ≤ ∑ s ∈ P, (r s : ℝ) := by
    have hle : ∑ s ∈ P, (r s : ℝ) ^ 2 ≤ N * ∑ s ∈ P, (r s : ℝ) := by
      rw [mul_sum]
      refine sum_le_sum fun s _ => ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_right (hr_le s) (Nat.cast_nonneg _)
    nlinarith
  have hP_card : (#P : ℝ) ≤ N / δ := by
    have h1 : (#P : ℝ) * (δ * N) ≤ ∑ s ∈ P, (r s : ℝ) := by
      calc (#P : ℝ) * (δ * N)
          = ∑ _s ∈ P, (δ * N) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ s ∈ P, (r s : ℝ) := sum_le_sum fun s hs => (mem_filter.mp hs).2
    have h2 : ∑ s ∈ P, (r s : ℝ) ≤ N ^ 2 := by
      rw [← hr_sum]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
        Nat.cast_nonneg _
    rw [le_div_iff₀ hδ_pos]
    nlinarith
  have hE_card : δ * N ^ 2 ≤ (#E : ℝ) := by
    have hfib : #E = ∑ s ∈ P, #(E.filter (fun q => q.1 + q.2 = s)) :=
      card_eq_sum_card_fiberwise (f := fun q : G × G => q.1 + q.2) (s := E) (t := P)
        (fun q hq => (mem_filter.mp hq).2)
    have hEq : #E = ∑ s ∈ P, r s := by
      rw [hfib]
      refine sum_congr rfl fun s hs => ?_
      congr 1
      ext q
      simp only [E, mem_filter]
      constructor
      · rintro ⟨⟨hq, _⟩, heq⟩; exact ⟨hq, heq⟩
      · rintro ⟨hq, heq⟩; exact ⟨⟨hq, heq.symm ▸ hs⟩, heq⟩
    rw [hEq, Nat.cast_sum]
    exact hsum_P
  exact ⟨P, E, filter_subset _ _, fun _ hq => (mem_filter.mp hq).2, hP_card, hE_card⟩

/-- Step 2 of Balog-Szemeredi-Gowers: from a dense bipartite graph `E ⊆ A ×ˢ A`,
extract a dense subset `A' ⊆ A` in which every pair `(a, b)` has many common `Z`-bridges
with large codegree in `E`. -/
lemma bsg_good_subset {G : Type} [DecidableEq G]
    (A : Finset G) (E : Finset (G × G)) {δ : ℝ}
    (hA_ne : A.Nonempty) (hδ_pos : 0 < δ)
    (hE_sub : E ⊆ A ×ˢ A) (hE_card : δ * (#A : ℝ) ^ 2 ≤ (#E : ℝ)) :
    ∃ A' : Finset G, A' ⊆ A ∧
      (δ / 4) * (#A : ℝ) ≤ (#A' : ℝ) ∧
      ∀ a ∈ A', ∀ b ∈ A',
        ∃ Z : Finset G, Z ⊆ A ∧ (δ / 4) * (#A : ℝ) ≤ (#Z : ℝ) ∧
          ∀ z ∈ Z,
            (δ ^ 2 / 32) * (#A : ℝ) ≤
              (#(A.filter (fun y => (a, y) ∈ E) ∩ A.filter (fun y => (z, y) ∈ E)) : ℝ) ∧
            (δ ^ 2 / 32) * (#A : ℝ) ≤
              (#(A.filter (fun y => (b, y) ∈ E) ∩ A.filter (fun y => (z, y) ∈ E)) : ℝ) := by
  set N : ℝ := (#A : ℝ)
  have hN_pos : 0 < N := by
    rw [show N = (#A : ℝ) from rfl]
    exact_mod_cast card_pos.mpr hA_ne
  let N_R : G → Finset G := fun x => A.filter (fun y => (x, y) ∈ E)
  let X : G → Finset G := fun v => A.filter (fun x => (x, v) ∈ E)
  have hsum_X : ∑ v ∈ A, (#(X v) : ℝ) = (#E : ℝ) := by
    have hfib : #E = ∑ v ∈ A, #(E.filter (fun q => q.2 = v)) :=
      card_eq_sum_card_fiberwise (f := Prod.snd) (s := E) (t := A)
        (fun q hq => (mem_product.mp (hE_sub hq)).2)
    have hcard_eq : ∀ v ∈ A, #(E.filter (fun q => q.2 = v)) = #(X v) := by
      intro v _
      refine card_bij (fun q _ => q.1) ?_ ?_ ?_
      · intro q hq
        rcases mem_filter.mp hq with ⟨hqE, hq2⟩
        refine mem_filter.mpr ⟨(mem_product.mp (hE_sub hqE)).1, ?_⟩
        rwa [← hq2]
      · intro q₁ hq₁ q₂ hq₂ hfst
        exact Prod.ext hfst ((mem_filter.mp hq₁).2.trans (mem_filter.mp hq₂).2.symm)
      · intro x hx
        rcases mem_filter.mp hx with ⟨_, hxE⟩
        exact ⟨(x, v), mem_filter.mpr ⟨hxE, rfl⟩, rfl⟩
    rw [hfib, Nat.cast_sum]
    refine sum_congr rfl fun v hv => ?_
    exact_mod_cast (hcard_eq v hv).symm
  have hsum_X_sq : δ ^ 2 * N ^ 3 ≤ ∑ v ∈ A, (#(X v) : ℝ) ^ 2 := by
    have hcs := sum_mul_sq_le_sq_mul_sq A (fun _ => (1 : ℝ)) (fun v => (#(X v) : ℝ))
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hcs
    have hsq : (δ * N ^ 2) ^ 2 ≤ (∑ v ∈ A, (#(X v) : ℝ)) ^ 2 := by
      rw [hsum_X]
      exact pow_le_pow_left₀ (by positivity) hE_card 2
    have hcomb : (δ * N ^ 2) ^ 2 ≤ N * ∑ v ∈ A, (#(X v) : ℝ) ^ 2 := hsq.trans hcs
    nlinarith
  let bad : G → G → Prop := fun x x' => (#(N_R x ∩ N_R x') : ℝ) < (δ ^ 2 / 32) * N
  let bad_count : G → ℕ := fun v => #((X v ×ˢ X v).filter (fun q => bad q.1 q.2))
  have hbad_double : ∑ v ∈ A, bad_count v =
      ∑ q ∈ (A ×ˢ A).filter (fun q => bad q.1 q.2), #(N_R q.1 ∩ N_R q.2) := by
    have hlhs : ∀ v ∈ A, bad_count v =
        ∑ q ∈ (A ×ˢ A).filter (fun q => bad q.1 q.2),
          if q.1 ∈ X v ∧ q.2 ∈ X v then 1 else 0 := by
      intro v _
      dsimp only [bad_count]
      rw [← card_filter]
      congr 1
      ext ⟨x, x'⟩
      simp only [X, mem_filter, mem_product]
      tauto
    have hrhs : ∀ q ∈ (A ×ˢ A).filter (fun q => bad q.1 q.2),
        #(N_R q.1 ∩ N_R q.2) =
          ∑ v ∈ A, if q.1 ∈ X v ∧ q.2 ∈ X v then 1 else 0 := by
      intro ⟨x, x'⟩ hq
      have hxA : x ∈ A := (mem_product.mp (mem_filter.mp hq).1).1
      have hx'A : x' ∈ A := (mem_product.mp (mem_filter.mp hq).1).2
      rw [← card_filter]
      congr 1
      ext v
      simp only [N_R, X, mem_inter, mem_filter]
      tauto
    calc ∑ v ∈ A, bad_count v
        = ∑ v ∈ A, ∑ q ∈ (A ×ˢ A).filter (fun q => bad q.1 q.2),
            if q.1 ∈ X v ∧ q.2 ∈ X v then 1 else 0 := sum_congr rfl hlhs
      _ = ∑ q ∈ (A ×ˢ A).filter (fun q => bad q.1 q.2),
            ∑ v ∈ A, if q.1 ∈ X v ∧ q.2 ∈ X v then 1 else 0 := sum_comm
      _ = ∑ q ∈ (A ×ˢ A).filter (fun q => bad q.1 q.2), #(N_R q.1 ∩ N_R q.2) :=
            sum_congr rfl fun q hq => (hrhs q hq).symm
  have hsum_bad : ∑ v ∈ A, (bad_count v : ℝ) ≤ (δ ^ 2 / 32) * N ^ 3 := by
    rw [← Nat.cast_sum, hbad_double, Nat.cast_sum]
    calc ∑ q ∈ (A ×ˢ A).filter (fun q => bad q.1 q.2), (#(N_R q.1 ∩ N_R q.2) : ℝ)
        ≤ ∑ _q ∈ (A ×ˢ A).filter (fun q => bad q.1 q.2), ((δ ^ 2 / 32) * N) :=
          sum_le_sum fun q hq => (mem_filter.mp hq).2.le
      _ = (#((A ×ˢ A).filter (fun q => bad q.1 q.2)) : ℝ) * ((δ ^ 2 / 32) * N) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (#(A ×ˢ A) : ℝ) * ((δ ^ 2 / 32) * N) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast card_le_card (filter_subset _ _)
      _ = (δ ^ 2 / 32) * N ^ 3 := by
          rw [card_product, Nat.cast_mul]
          ring
  have hexists_v : ∃ v ∈ A, (3 / 4) * δ ^ 2 * N ^ 2 ≤
      (#(X v) : ℝ) ^ 2 - 8 * (bad_count v : ℝ) := by
    by_contra hall
    push Not at hall
    have hlt : ∑ v ∈ A, ((#(X v) : ℝ) ^ 2 - 8 * (bad_count v : ℝ)) <
        ∑ _v ∈ A, ((3 / 4) * δ ^ 2 * N ^ 2) :=
      sum_lt_sum_of_nonempty hA_ne hall
    have hrhs : ∑ _v ∈ A, ((3 / 4) * δ ^ 2 * N ^ 2) = (3 / 4) * δ ^ 2 * N ^ 3 := by
      rw [sum_const, nsmul_eq_mul]
      ring
    have hlhs : (3 / 4) * δ ^ 2 * N ^ 3 ≤
        ∑ v ∈ A, ((#(X v) : ℝ) ^ 2 - 8 * (bad_count v : ℝ)) := by
      rw [sum_sub_distrib, ← mul_sum]
      linarith [hsum_X_sq, hsum_bad]
    linarith
  obtain ⟨v, _, hv⟩ := hexists_v
  have hXv_card : (δ / 2) * N ≤ (#(X v) : ℝ) := by
    have hsq : ((δ / 2) * N) ^ 2 ≤ (#(X v) : ℝ) ^ 2 := by
      have hb0 : 0 ≤ (bad_count v : ℝ) := Nat.cast_nonneg _
      have h34 : (1 / 4) * δ ^ 2 * N ^ 2 ≤ (3 / 4) * δ ^ 2 * N ^ 2 := by nlinarith
      nlinarith
    nlinarith [sq_nonneg ((#(X v) : ℝ) - (δ / 2) * N)]
  have hXv_pos : (0 : ℝ) < (#(X v) : ℝ) := lt_of_lt_of_le (by positivity) hXv_card
  have hbad_v : (bad_count v : ℝ) ≤ (1 / 8) * (#(X v) : ℝ) ^ 2 := by
    have : (0 : ℝ) ≤ (3 / 4) * δ ^ 2 * N ^ 2 := by positivity
    linarith
  let deg_bad : G → ℕ := fun x => #((X v).filter (fun z => bad x z))
  set A' : Finset G := (X v).filter (fun x => (deg_bad x : ℝ) ≤ (1 / 4) * (#(X v) : ℝ))
  have hA'_sub_Xv : A' ⊆ X v := filter_subset _ _
  have hA'_sub : A' ⊆ A := hA'_sub_Xv.trans (filter_subset _ _)
  have hsum_deg_bad : ∑ x ∈ X v, deg_bad x = bad_count v := by
    dsimp only [bad_count, deg_bad]
    rw [card_filter, sum_product]
    refine sum_congr rfl fun x _ => ?_
    rw [card_filter]
  have hA'_card_Xv : (1 / 2) * (#(X v) : ℝ) ≤ (#A' : ℝ) := by
    set B : Finset G := (X v).filter (fun x => ¬ ((deg_bad x : ℝ) ≤ (1 / 4) * (#(X v) : ℝ)))
    have hB_le : (#B : ℝ) * ((1 / 4) * (#(X v) : ℝ)) ≤ (bad_count v : ℝ) := by
      calc (#B : ℝ) * ((1 / 4) * (#(X v) : ℝ))
          = ∑ _x ∈ B, ((1 / 4) * (#(X v) : ℝ)) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ B, (deg_bad x : ℝ) :=
            sum_le_sum fun x hx => (not_le.mp (mem_filter.mp hx).2).le
        _ ≤ ∑ x ∈ X v, (deg_bad x : ℝ) :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
              Nat.cast_nonneg _
        _ = (bad_count v : ℝ) := by rw [← Nat.cast_sum, hsum_deg_bad]
    have hB_half : (#B : ℝ) ≤ (1 / 2) * (#(X v) : ℝ) := by nlinarith
    have hpart : #A' + #B = #(X v) :=
      card_filter_add_card_filter_not _
    have hpartR : (#A' : ℝ) + (#B : ℝ) = (#(X v) : ℝ) := by exact_mod_cast hpart
    linarith
  refine ⟨A', hA'_sub, by linarith, fun a ha b hb => ?_⟩
  set Z : Finset G := (X v).filter (fun z => ¬ bad a z ∧ ¬ bad b z)
  have ha_bad : (deg_bad a : ℝ) ≤ (1 / 4) * (#(X v) : ℝ) := (mem_filter.mp ha).2
  have hb_bad : (deg_bad b : ℝ) ≤ (1 / 4) * (#(X v) : ℝ) := (mem_filter.mp hb).2
  have hdiff_sub : X v \ Z ⊆
      (X v).filter (fun z => bad a z) ∪ (X v).filter (fun z => bad b z) := by
    intro z hz
    rcases mem_sdiff.mp hz with ⟨hzX, hzZ⟩
    rw [mem_union]
    by_cases ha' : bad a z
    · exact Or.inl (mem_filter.mpr ⟨hzX, ha'⟩)
    · by_cases hb' : bad b z
      · exact Or.inr (mem_filter.mpr ⟨hzX, hb'⟩)
      · exact absurd (mem_filter.mpr ⟨hzX, ha', hb'⟩) hzZ
  have hdiff_card : #(X v \ Z) ≤ deg_bad a + deg_bad b :=
    (card_le_card hdiff_sub).trans (card_union_le _ _)
  have hdiff_cardR : (#(X v \ Z) : ℝ) ≤ (1 / 2) * (#(X v) : ℝ) := by
    have : (#(X v \ Z) : ℝ) ≤ (deg_bad a : ℝ) + (deg_bad b : ℝ) := by exact_mod_cast hdiff_card
    linarith
  have hadd : #(X v \ Z) + #Z = #(X v) :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  have haddR : (#(X v \ Z) : ℝ) + (#Z : ℝ) = (#(X v) : ℝ) := by exact_mod_cast hadd
  refine ⟨Z, (filter_subset _ _).trans (filter_subset _ _), by linarith, fun z hz => ?_⟩
  have hgood := (mem_filter.mp hz).2
  exact ⟨not_lt.mp hgood.1, not_lt.mp hgood.2⟩

/-- Step 3 of Balog-Szemeredi-Gowers: path counting from length-3 `E`-paths into `P^4`. -/
lemma bsg_path_count {G : Type} [AddCommGroup G] [DecidableEq G]
    (A P A' : Finset G) (E : Finset (G × G)) {δ : ℝ}
    (hA_ne : A.Nonempty) (hδ_pos : 0 < δ)
    (hEP : ∀ q ∈ E, q.1 + q.2 ∈ P)
    (hP_card : (#P : ℝ) ≤ (#A : ℝ) / δ)
    (hbridges : ∀ a ∈ A', ∀ b ∈ A',
      ∃ Z : Finset G, Z ⊆ A ∧ (δ / 4) * (#A : ℝ) ≤ (#Z : ℝ) ∧
        ∀ z ∈ Z,
          (δ ^ 2 / 32) * (#A : ℝ) ≤
            (#(A.filter (fun y => (a, y) ∈ E) ∩ A.filter (fun y => (z, y) ∈ E)) : ℝ) ∧
          (δ ^ 2 / 32) * (#A : ℝ) ≤
            (#(A.filter (fun y => (b, y) ∈ E) ∩ A.filter (fun y => (z, y) ∈ E)) : ℝ)) :
    (#((A' ×ˢ A').image (fun q => q.1 - q.2)) : ℝ) ≤ (4096 / δ ^ 9) * (#A : ℝ) := by
  set N : ℝ := (#A : ℝ)
  have hN_pos : 0 < N := by
    rw [show N = (#A : ℝ) from rfl]
    exact_mod_cast card_pos.mpr hA_ne
  let N_R : G → Finset G := fun x => A.filter (fun y => (x, y) ∈ E)
  set D : Finset G := (A' ×ˢ A').image (fun q => q.1 - q.2)
  let a_d : G → G := fun d =>
    if hd : d ∈ D then (Classical.choose (mem_image.mp hd)).1 else 0
  let b_d : G → G := fun d =>
    if hd : d ∈ D then (Classical.choose (mem_image.mp hd)).2 else 0
  have hab_spec : ∀ d ∈ D, a_d d ∈ A' ∧ b_d d ∈ A' ∧ a_d d - b_d d = d := by
    intro d hd
    dsimp only [a_d, b_d]
    rw [dif_pos hd, dif_pos hd]
    have hspec := Classical.choose_spec (mem_image.mp hd)
    exact ⟨(mem_product.mp hspec.1).1, (mem_product.mp hspec.1).2, hspec.2⟩
  let Z : G → Finset G := fun d =>
    if hd : d ∈ D then
      Classical.choose (hbridges (a_d d) (hab_spec d hd).1 (b_d d) (hab_spec d hd).2.1)
    else ∅
  have hZ_spec : ∀ d ∈ D, (δ / 4) * N ≤ (#(Z d) : ℝ) ∧
      ∀ z ∈ Z d,
        (δ ^ 2 / 32) * N ≤ (#(N_R (a_d d) ∩ N_R z) : ℝ) ∧
        (δ ^ 2 / 32) * N ≤ (#(N_R (b_d d) ∩ N_R z) : ℝ) := by
    intro d hd
    dsimp only [Z]
    rw [dif_pos hd]
    have hspec :=
      Classical.choose_spec (hbridges (a_d d) (hab_spec d hd).1 (b_d d) (hab_spec d hd).2.1)
    exact ⟨hspec.2.1, hspec.2.2⟩
  set T1 : Finset (Σ _ : G, G) := D.sigma Z
  set T2 : Finset (Σ _ : (Σ _ : G, G), G × G) :=
    T1.sigma (fun dz => (N_R (a_d dz.1) ∩ N_R dz.2) ×ˢ (N_R (b_d dz.1) ∩ N_R dz.2))
  have hT1_card : (#D : ℝ) * ((δ / 4) * N) ≤ (#T1 : ℝ) := by
    rw [card_sigma, Nat.cast_sum]
    calc (#D : ℝ) * ((δ / 4) * N)
        = ∑ _d ∈ D, ((δ / 4) * N) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ d ∈ D, (#(Z d) : ℝ) := sum_le_sum fun d hd => (hZ_spec d hd).1
  have hT2_lower : (#D : ℝ) * (δ ^ 5 / 4096) * N ^ 3 ≤ (#T2 : ℝ) := by
    have hstep : (#T1 : ℝ) * ((δ ^ 2 / 32) * N) ^ 2 ≤ (#T2 : ℝ) := by
      have hT2_eq : (#T2 : ℝ) = ∑ dz ∈ T1,
          (#((N_R (a_d dz.1) ∩ N_R dz.2) ×ˢ (N_R (b_d dz.1) ∩ N_R dz.2)) : ℝ) := by
        rw [show T2 = T1.sigma (fun dz =>
          (N_R (a_d dz.1) ∩ N_R dz.2) ×ˢ (N_R (b_d dz.1) ∩ N_R dz.2)) from rfl,
          card_sigma, Nat.cast_sum]
      rw [hT2_eq]
      calc (#T1 : ℝ) * ((δ ^ 2 / 32) * N) ^ 2
          = ∑ _dz ∈ T1, ((δ ^ 2 / 32) * N) ^ 2 := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ dz ∈ T1,
              (#((N_R (a_d dz.1) ∩ N_R dz.2) ×ˢ (N_R (b_d dz.1) ∩ N_R dz.2)) : ℝ) := by
            refine sum_le_sum fun dz hdz => ?_
            rcases mem_sigma.mp hdz with ⟨hd, hz⟩
            have hgood := (hZ_spec dz.1 hd).2 dz.2 hz
            rw [card_product, Nat.cast_mul, sq]
            exact mul_le_mul hgood.1 hgood.2 (by positivity) (Nat.cast_nonneg _)
    have hcomb := (mul_le_mul_of_nonneg_right hT1_card (sq_nonneg _)).trans hstep
    have halg : (#D : ℝ) * ((δ / 4) * N) * ((δ ^ 2 / 32) * N) ^ 2 =
        (#D : ℝ) * (δ ^ 5 / 4096) * N ^ 3 := by ring
    linarith
  let φ : (Σ _ : (Σ _ : G, G), G × G) → (G × G) × (G × G) :=
    fun t => ((a_d t.1.1 + t.2.1, t.1.2 + t.2.1), (t.1.2 + t.2.2, b_d t.1.1 + t.2.2))
  have hT2_upper : (#T2 : ℝ) ≤ (#P : ℝ) ^ 4 := by
    have hcard_le : #T2 ≤ #((P ×ˢ P) ×ˢ (P ×ˢ P)) := by
      refine card_le_card_of_injOn φ ?_ ?_
      · intro t ht
        rcases mem_sigma.mp ht with ⟨_, ht2⟩
        rcases mem_product.mp ht2 with ⟨hy1, hy2⟩
        rcases mem_inter.mp hy1 with ⟨hy1a, hy1z⟩
        rcases mem_inter.mp hy2 with ⟨hy2b, hy2z⟩
        have hp1 : a_d t.1.1 + t.2.1 ∈ P := hEP _ (mem_filter.mp hy1a).2
        have hp2 : t.1.2 + t.2.1 ∈ P := hEP _ (mem_filter.mp hy1z).2
        have hp3 : t.1.2 + t.2.2 ∈ P := hEP _ (mem_filter.mp hy2z).2
        have hp4 : b_d t.1.1 + t.2.2 ∈ P := hEP _ (mem_filter.mp hy2b).2
        exact mem_product.mpr
          ⟨mem_product.mpr ⟨hp1, hp2⟩, mem_product.mpr ⟨hp3, hp4⟩⟩
      · intro t ht t' ht' hφ
        have hd : t.1.1 ∈ D := (mem_sigma.mp (mem_sigma.mp ht).1).1
        have hd' : t'.1.1 ∈ D := (mem_sigma.mp (mem_sigma.mp ht').1).1
        have h1 : a_d t.1.1 + t.2.1 = a_d t'.1.1 + t'.2.1 := congrArg (fun x => x.1.1) hφ
        have h2 : t.1.2 + t.2.1 = t'.1.2 + t'.2.1 := congrArg (fun x => x.1.2) hφ
        have h3 : t.1.2 + t.2.2 = t'.1.2 + t'.2.2 := congrArg (fun x => x.2.1) hφ
        have h4 : b_d t.1.1 + t.2.2 = b_d t'.1.1 + t'.2.2 := congrArg (fun x => x.2.2) hφ
        have hdeq : t.1.1 = t'.1.1 := by
          have hab1 := (hab_spec t.1.1 hd).2.2
          have hab2 := (hab_spec t'.1.1 hd').2.2
          calc t.1.1 = a_d t.1.1 - b_d t.1.1 := hab1.symm
            _ = (a_d t.1.1 + t.2.1) - (t.1.2 + t.2.1) + (t.1.2 + t.2.2) -
                  (b_d t.1.1 + t.2.2) := by abel
            _ = (a_d t'.1.1 + t'.2.1) - (t'.1.2 + t'.2.1) + (t'.1.2 + t'.2.2) -
                  (b_d t'.1.1 + t'.2.2) := by rw [h1, h2, h3, h4]
            _ = a_d t'.1.1 - b_d t'.1.1 := by abel
            _ = t'.1.1 := hab2
        have hy1eq : t.2.1 = t'.2.1 := by
          rw [hdeq] at h1
          exact add_left_cancel h1
        have hzeq : t.1.2 = t'.1.2 := by
          rw [hy1eq] at h2
          exact add_right_cancel h2
        have hy2eq : t.2.2 = t'.2.2 := by
          rw [hzeq] at h3
          exact add_left_cancel h3
        rcases t with ⟨⟨d, z⟩, ⟨y₁, y₂⟩⟩
        rcases t' with ⟨⟨d', z'⟩, ⟨y₁', y₂'⟩⟩
        dsimp only at hdeq hzeq hy1eq hy2eq
        subst hdeq; subst hzeq; subst hy1eq; subst hy2eq
        rfl
    have hP4 : (#((P ×ˢ P) ×ˢ (P ×ˢ P)) : ℝ) = (#P : ℝ) ^ 4 := by
      simp only [card_product, Nat.cast_mul]
      ring
    rw [← hP4]
    exact_mod_cast hcard_le
  have hP4_bound : (#P : ℝ) ^ 4 ≤ (N / δ) ^ 4 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hP_card 4
  have hchain : (#D : ℝ) * (δ ^ 5 / 4096) * N ^ 3 ≤ (N / δ) ^ 4 :=
    hT2_lower.trans (hT2_upper.trans hP4_bound)
  have hfac_pos : 0 < (δ ^ 5 / 4096) * N ^ 3 := by positivity
  refine le_of_mul_le_mul_right ?_ hfac_pos
  have hrhs : (4096 / δ ^ 9) * N * ((δ ^ 5 / 4096) * N ^ 3) = (N / δ) ^ 4 := by
    have hδ_ne : δ ≠ 0 := hδ_pos.ne'
    field_simp
  rw [hrhs]
  linarith

/-- Elementary Balog-Szemeredi-Gowers theorem: large additive energy in any `AddCommGroup`
yields a dense subset `A' ⊆ A` with small difference set `|A' - A'|`. -/
lemma bsg_small_diff :
    ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (A : Finset G) (c : ℝ),
      A.Nonempty → 0 < c →
      c * (#A : ℝ) ^ 3 ≤
        (#(((A ×ˢ A) ×ˢ (A ×ˢ A)).filter
          (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)) : ℝ) →
      ∃ A' : Finset G, A' ⊆ A ∧
        (c / 8) * (#A : ℝ) ≤ (#A' : ℝ) ∧
        (#((A' ×ˢ A').image (fun q => q.1 - q.2)) : ℝ) ≤
          ((2 : ℝ) ^ 24 / c ^ 10) * (#A' : ℝ) := by
  intro G _ _ A c hA_ne hc_pos hE_A
  obtain ⟨P, E, hE_sub, hEP, hP_card, hE_card⟩ := bsg_popular_edges A hA_ne hc_pos hE_A
  have hδ_pos : 0 < c / 2 := by positivity
  obtain ⟨A', hA'_sub, hA'_card', hbridges⟩ :=
    bsg_good_subset A E hA_ne hδ_pos hE_sub hE_card
  have hA'_card : (c / 8) * (#A : ℝ) ≤ (#A' : ℝ) := by linarith
  have hDN := bsg_path_count A P A' E hA_ne hδ_pos hEP hP_card hbridges
  have hN_le : (#A : ℝ) ≤ (8 / c) * (#A' : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hA'_card (by positivity : (0 : ℝ) ≤ 8 / c)
    have heq : (8 / c) * ((c / 8) * (#A : ℝ)) = (#A : ℝ) := by
      have hc_ne : c ≠ 0 := hc_pos.ne'
      field_simp
    rwa [heq] at hmul
  have hconst : (4096 / (c / 2) ^ 9) * (8 / c) = (2 : ℝ) ^ 24 / c ^ 10 := by
    have hc_ne : c ≠ 0 := hc_pos.ne'
    field_simp
    ring
  refine ⟨A', hA'_sub, hA'_card, ?_⟩
  calc (#((A' ×ˢ A').image (fun q => q.1 - q.2)) : ℝ)
      ≤ (4096 / (c / 2) ^ 9) * (#A : ℝ) := hDN
    _ ≤ (4096 / (c / 2) ^ 9) * ((8 / c) * (#A' : ℝ)) :=
        mul_le_mul_of_nonneg_left hN_le (by positivity)
    _ = ((4096 / (c / 2) ^ 9) * (8 / c)) * (#A' : ℝ) := by ring
    _ = ((2 : ℝ) ^ 24 / c ^ 10) * (#A' : ℝ) := by rw [hconst]

-- End of the copied block.

end Copied

section Graph

open scoped Pointwise

/-- Bounded Freiman kernel: if the graph of `ξ` over `H` has doubling constant at most `K`
(for differences), then the values `ξ a + ξ b - ξ c - ξ d` over the additive quadruples
`a + b = c + d` of `H` form a set of at most `K ^ 5` elements. -/
lemma kernel_card_le {α : Type} [AddCommGroup α] [DecidableEq α] (ξ : α → α) (H : Finset α)
    (hH : H.Nonempty) (K : ℝ)
    (hK : (#((H.image (fun h => (h, ξ h)) ×ˢ H.image (fun h => (h, ξ h))).image
        (fun z => z.1 - z.2)) : ℝ) ≤ K * (#H : ℝ)) :
    (#((((H ×ˢ H) ×ˢ (H ×ˢ H)).filter
        (fun z => z.1.1 + z.1.2 - z.2.1 - z.2.2 = 0)).image
        (fun z => ξ z.1.1 + ξ z.1.2 - ξ z.2.1 - ξ z.2.2)) : ℝ) ≤ K ^ 5 := by
  set Γ : Finset (α × α) := H.image (fun h => (h, ξ h)) with hΓ
  set Y : Finset α := (((H ×ˢ H) ×ˢ (H ×ˢ H)).filter
        (fun z => z.1.1 + z.1.2 - z.2.1 - z.2.2 = 0)).image
        (fun z => ξ z.1.1 + ξ z.1.2 - ξ z.2.1 - ξ z.2.2) with hY
  have hΓcard : #Γ = #H :=
    card_image_of_injective H (fun a b hab => congrArg Prod.fst hab)
  have hHpos : (0 : ℝ) < (#H : ℝ) := by exact_mod_cast card_pos.mpr hH
  have hΓne : Γ.Nonempty := hH.image _
  have hmemΓ : ∀ h ∈ H, (h, ξ h) ∈ Γ := fun h hh => mem_image_of_mem _ hh
  have hprQ := pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub hΓne Γ 3 2
  have hprR : (#((3 : ℕ) • Γ - (2 : ℕ) • Γ) : ℝ) ≤
      ((#(Γ - Γ) : ℝ) / (#Γ : ℝ)) ^ 5 * (#Γ : ℝ) := by
    have hcast := (NNRat.cast_le (K := ℝ)).mpr hprQ
    simpa only [NNRat.cast_mul, NNRat.cast_pow, NNRat.cast_div, NNRat.cast_natCast] using hcast
  have hratio : (#(Γ - Γ) : ℝ) / (#Γ : ℝ) ≤ K := by
    rw [← image_sub_product, hΓcard, div_le_iff₀ hHpos]
    exact hK
  have hpow : ((#(Γ - Γ) : ℝ) / (#Γ : ℝ)) ^ 5 ≤ K ^ 5 :=
    pow_le_pow_left₀ (by positivity) hratio 5
  have e3 : (3 : ℕ) • Γ = Γ + Γ + Γ := by rw [succ_nsmul, two_nsmul]
  have e2 : (2 : ℕ) • Γ = Γ + Γ := two_nsmul Γ
  have hinj : #(H ×ˢ Y) ≤ #((3 : ℕ) • Γ - (2 : ℕ) • Γ) := by
    refine card_le_card_of_injOn (fun t => (t.1, ξ t.1 + t.2)) ?_ ?_
    · intro t ht
      obtain ⟨hh, hy⟩ := mem_product.mp (mem_coe.mp ht)
      obtain ⟨z, hz, hzy⟩ := mem_image.mp hy
      obtain ⟨hzm, hz0⟩ := mem_filter.mp hz
      obtain ⟨hz1, hz2⟩ := mem_product.mp hzm
      obtain ⟨ha, hb⟩ := mem_product.mp hz1
      obtain ⟨hc, hd⟩ := mem_product.mp hz2
      have key : (t.1, ξ t.1 + t.2) =
          ((t.1, ξ t.1) + (z.1.1, ξ z.1.1) + (z.1.2, ξ z.1.2)) -
            ((z.2.1, ξ z.2.1) + (z.2.2, ξ z.2.2)) := by
        refine Prod.ext ?_ ?_
        · show t.1 = t.1 + z.1.1 + z.1.2 - (z.2.1 + z.2.2)
          have h0 : t.1 + z.1.1 + z.1.2 - (z.2.1 + z.2.2) =
              t.1 + (z.1.1 + z.1.2 - z.2.1 - z.2.2) := by abel
          rw [h0, hz0, add_zero]
        · show ξ t.1 + t.2 = ξ t.1 + ξ z.1.1 + ξ z.1.2 - (ξ z.2.1 + ξ z.2.2)
          rw [← hzy]
          abel
      refine mem_coe.mpr ?_
      show (t.1, ξ t.1 + t.2) ∈ (3 : ℕ) • Γ - (2 : ℕ) • Γ
      rw [key, e3, e2]
      exact sub_mem_sub
        (add_mem_add (add_mem_add (hmemΓ _ hh) (hmemΓ _ ha)) (hmemΓ _ hb))
        (add_mem_add (hmemΓ _ hc) (hmemΓ _ hd))
    · intro t _ t' _ hEq
      have hEq' : (t.1, ξ t.1 + t.2) = (t'.1, ξ t'.1 + t'.2) := hEq
      have h12 := Prod.mk.inj hEq'
      have h1 : t.1 = t'.1 := h12.1
      have h2 : ξ t.1 + t.2 = ξ t'.1 + t'.2 := h12.2
      rw [h1] at h2
      exact Prod.ext h1 (add_left_cancel h2)
  have h1 : (#H : ℝ) * (#Y : ℝ) ≤ (#((3 : ℕ) • Γ - (2 : ℕ) • Γ) : ℝ) := by
    have h := hinj
    rw [card_product] at h
    exact_mod_cast h
  have h2 : (#H : ℝ) * (#Y : ℝ) ≤ (#H : ℝ) * K ^ 5 := by
    calc (#H : ℝ) * (#Y : ℝ) ≤ (#((3 : ℕ) • Γ - (2 : ℕ) • Γ) : ℝ) := h1
      _ ≤ ((#(Γ - Γ) : ℝ) / (#Γ : ℝ)) ^ 5 * (#Γ : ℝ) := hprR
      _ ≤ K ^ 5 * (#Γ : ℝ) := mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _)
      _ = (#H : ℝ) * K ^ 5 := by rw [hΓcard]; ring
  exact le_of_mul_le_mul_left h2 hHpos

/-- Balog-Szemeredi-Gowers for the graph of `ξ : ZMod p → ZMod p` with a bounded Freiman kernel:
the step `H1` itself. The quadruples of the hypothesis inject into the additive quadruples of the
graph of `ξ` over the whole of `ZMod p`. -/
lemma graph_bsg : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R2_H2_R3_H3_R31.H1 := by
  intro p _ ξ c hc hE
  have hppos : 0 < p := (Fact.out : p.Prime).pos
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hppos
  set A : Finset (ZMod p × ZMod p) :=
    (univ : Finset (ZMod p)).image (fun h => (h, ξ h)) with hA
  have hgraph : ∀ x ∈ A, (x.1, ξ x.1) = x := by
    intro x hx
    obtain ⟨h, -, rfl⟩ := mem_image.mp hx
    rfl
  have hmemA : ∀ h : ZMod p, (h, ξ h) ∈ A := fun h =>
    mem_image_of_mem _ (mem_univ h)
  have hAcard : #A = p := by
    rw [hA, card_image_of_injective _ (fun a b hab => congrArg Prod.fst hab),
      card_univ, ZMod.card]
  have hAne : A.Nonempty := card_pos.mp (by rw [hAcard]; exact hppos)
  have hen : c * (#A : ℝ) ^ 3 ≤
      (#(((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)) : ℝ) := by
    rw [hAcard]
    refine hE.trans (Nat.cast_le.2 (card_le_card_of_injOn
      (fun r => (((r.1, ξ r.1), (r.2.1, ξ r.2.1)), ((r.2.2.1, ξ r.2.2.1), (r.2.2.2, ξ r.2.2.2))))
      (fun r hr => ?_) ?_))
    · have h := (mem_filter.mp (mem_coe.mp hr)).2
      refine mem_coe.mpr (mem_filter.mpr ⟨?_, ?_⟩)
      · exact mem_product.mpr ⟨mem_product.mpr ⟨hmemA _, hmemA _⟩,
          mem_product.mpr ⟨hmemA _, hmemA _⟩⟩
      · exact Prod.ext h.1 h.2
    · intro r _ r' _ hEq
      have e1 : r.1 = r'.1 := congrArg (fun x => x.1.1.1) hEq
      have e2 : r.2.1 = r'.2.1 := congrArg (fun x => x.1.2.1) hEq
      have e3 : r.2.2.1 = r'.2.2.1 := congrArg (fun x => x.2.1.1) hEq
      have e4 : r.2.2.2 = r'.2.2.2 := congrArg (fun x => x.2.2.1) hEq
      exact Prod.ext e1 (Prod.ext e2 (Prod.ext e3 e4))
  obtain ⟨A', hA'sub, hA'card, hdiff⟩ := bsg_small_diff (ZMod p × ZMod p) A c hAne hc hen
  rw [hAcard] at hA'card
  have hΓ : (A'.image Prod.fst).image (fun h => (h, ξ h)) = A' := by
    ext x
    constructor
    · intro hx
      obtain ⟨h, hh, rfl⟩ := mem_image.mp hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hh
      rw [hgraph y (hA'sub hy)]
      exact hy
    · intro hx
      exact mem_image.mpr
        ⟨x.1, mem_image_of_mem _ hx, hgraph x (hA'sub hx)⟩
  have hHcard : #(A'.image Prod.fst) = #A' := by
    have h := congrArg card hΓ
    rwa [card_image_of_injective _ (fun a b hab => congrArg Prod.fst hab)] at h
  have hA'pos : (0 : ℝ) < (#A' : ℝ) := lt_of_lt_of_le (by positivity) hA'card
  have hHne : (A'.image Prod.fst).Nonempty := by
    rw [← card_pos, hHcard]
    exact_mod_cast hA'pos
  have hdiffH : (#(((A'.image Prod.fst).image (fun h => (h, ξ h)) ×ˢ
      (A'.image Prod.fst).image (fun h => (h, ξ h))).image
      (fun z => z.1 - z.2)) : ℝ) ≤
      ((2 : ℝ) ^ 24 / c ^ 10) * (#(A'.image Prod.fst) : ℝ) := by
    rw [hΓ, hHcard]
    exact hdiff
  refine ⟨A'.image Prod.fst, ?_, hdiffH, kernel_card_le ξ _ hHne _ hdiffH⟩
  rw [hHcard]
  exact hA'card

end Graph

end OMA.S50BSG

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R2_H2_R3_H3_R31.H1 := by
  exact OMA.S50BSG.graph_bsg
