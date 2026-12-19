import OMAReductions.R_Erdos723_erdos_723_variants_eq_12_R1_H1_R1_H1_R1
import Mathlib

/-!
# Extending 138 pairwise-intersecting 13-point blocks on Fin 157 to 139 blocks

This reduction lowers the open 139-block seed in `R1.H1.R1.H1.R1.H1` to a 137-block
seed (`H1`) and a residual 137-to-138 extension avoiding degree-12 points (`H2`),
while proving unconditionally inside this file both the degree-12 extension at 137
and the full 138-to-139 extension theorem for partial projective planes of order 12
on `Fin 157` (deficiency 19). This strictly eliminates the 138-block case left open
in `R1.H1.R1.H1.R1.H1.R2.H2`.

Proof overview (`extend_138_to_139`):
1. Any degree-12 point immediately yields a 139th block (`extend_at_deg_12`).
2. Otherwise, incidence moments give `∑ δ_x = 247`, `∑ δ_x^2 = 589`, `∑ δ_x(δ_x - 2) = 95`,
   `δ_x ≤ 7`, at least 78 roots (`δ_r = 2`), and minimum root-graph degree ≥ 14.
3. Explicitly construct a 19-dimensional Euclidean frame `u : Fin 157 → V`, `v0 ∈ V`
   satisfying the Gram matrix `G = 12 I + J - A^T A` and the tight frame identity
   `∑_x ⟪w, u x⟫ ⟪w', u x⟫ = 12 ⟪w, w'⟫ + ⟪w, v0⟫ ⟪w', v0⟫`.
4. Connectedness of the root graph follows in 5 lines from the tight frame identity and
   Cauchy–Schwarz (since every root has degree ≥ 14 > 10).
5. The two-distance polynomial bound forces `12 ≤ finrank ℝ W ≤ 19`. An obtuse
   simple-root basis of the generated root lattice has a connected tree diagram on
   `k ∈ [12, 19]` vertices forbidding cycles, degree ≥ 4, double forks, and affine
   tripods `Ẽ₆, Ẽ₇, Ẽ₈`, leaving only `A_k` and `D_k`.
6. Because non-adjacent roots share only 4 common holes (< 14), no signed double edge
   can occur; vertex sign-flipping and active-vertex trimming yield a connected simple
   graph `G_R` on `m ≤ 20` vertices representing `u_r = e_{i_r} + e_{j_r}`.
7. If `G_R` is nonbipartite (`13 ≤ m ≤ 19`), an odd closed walk places all `e_i ∈ W ⊆ V`
   with `⟪e_i, v0⟫ = 1` and forces every point to be all-integral or all-half-integral;
   the incidence moment and projected norm budgets force the half-integral set to be empty,
   so `e_0` yields a 139th block.
8. If `G_R` is bipartite with parts `(p, q)` (`p + q = m ≤ 20`):
   - `m ≤ 17` fails since `p * q ≤ 72 < 78`;
   - `m = 18` fails by Cauchy–Schwarz + moment bound (`2(|R| - 90)^2 + 216 ≤ 0`);
   - `m = 20` fails since `W = V` forces `(p - q)^2 = 20`;
   - `m = 19` lifts `W ≅ H` to `V ≅ ℝ^19` sending `v0 ↦ 1`; since 19 is prime and
     `0 < |p - q| < 19`, every point has integral coordinates, so `e'_0` yields a 139th block.
-/

namespace OMA.R_Erdos723_erdos_723_variants_eq_12_R1_H1_R1_H1_R1_H1_R3

open Finset
open scoped BigOperators

/-- Existence of 137 blocks of size thirteen on `Fin 157`, each pair meeting once. -/
def H1 : Prop :=
  ∃ S : Finset (Finset (Fin 157)), S.card = 137 ∧ (∀ b ∈ S, b.card = 13) ∧
    ∀ b ∈ S, ∀ c ∈ S, b ≠ c → ∃! x, x ∈ b ∧ x ∈ c

/-- Extend every 137-block seed avoiding degree twelve to 138 blocks while retaining every old block. -/
def H2 : Prop :=
  ∀ S : Finset (Finset (Fin 157)), S.card = 137 →
    (∀ b ∈ S, b.card = 13) →
    (∀ b ∈ S, ∀ c ∈ S, b ≠ c → ∃! x, x ∈ b ∧ x ∈ c) →
    (∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12) →
    ∃ T : Finset (Finset (Fin 157)), S ⊆ T ∧ T.card = 138 ∧
      (∀ b ∈ T, b.card = 13) ∧ ∀ b ∈ T, ∀ c ∈ T, b ≠ c → ∃! x, x ∈ b ∧ x ∈ c

section Incidence

lemma card_inter_one_of_existsUnique {S : Finset (Finset (Fin 157))}
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → ∃! x, x ∈ b ∧ x ∈ c)
    {b c : Finset (Fin 157)} (hb : b ∈ S) (hc : c ∈ S) (hbc : b ≠ c) :
    (b ∩ c).card = 1 := by
  apply Finset.card_eq_one_iff_existsUnique.mpr
  simpa using hmeet b hb c hc hbc

lemma extend_at_deg_12 (S : Finset (Finset (Fin 157)))
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (p : Fin 157) (hdeg : (S.filter (p ∈ ·)).card = 12) :
    ∃ N : Finset (Fin 157), N.card = 13 ∧ ∀ L ∈ S, (N ∩ L).card = 1 := by
  classical
  let D := S.filter (p ∈ ·)
  let U := D.biUnion fun L => L.erase p
  have hpencil : ∀ L ∈ D, L ∈ S ∧ p ∈ L := fun L hL => mem_filter.mp hL
  have hdisj : (D : Set (Finset (Fin 157))).PairwiseDisjoint fun L => L.erase p := by
    intro L hL M hM hne
    apply disjoint_left.mpr
    intro z hzL hzM
    have h1 := card_eq_one_iff_existsUnique.mp (hmeet L (hpencil L hL).1 M (hpencil M hM).1 hne)
    exact (mem_erase.mp hzL).1 (h1.unique
      (mem_inter.mpr ⟨(mem_erase.mp hzL).2, (mem_erase.mp hzM).2⟩)
      (mem_inter.mpr ⟨(hpencil L hL).2, (hpencil M hM).2⟩))
  have hpU : p ∉ U := by simp [U]
  refine ⟨univ \ U, ?_, ?_⟩
  · have hu : U.card = 144 := by
      rw [card_biUnion hdisj]
      have h12 : ∀ L ∈ D, (L.erase p).card = 12 := fun L hL => by
        rw [card_erase_of_mem (hpencil L hL).2, hsize L (hpencil L hL).1]
      rw [sum_congr rfl h12, sum_const, smul_eq_mul, hdeg]
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hu]
  · intro L hL
    have heq : (univ \ U) ∩ L = L \ U := by ext z; simp [and_comm]
    rw [heq]
    by_cases hpL : p ∈ L
    · suffices h : L \ U = {p} by rw [h, card_singleton]
      ext z
      by_cases hz : z = p
      · subst hz; simp [hpL, hpU]
      · have hmem : z ∈ L → z ∈ U := fun hzL =>
          mem_biUnion.mpr ⟨L, mem_filter.mpr ⟨hL, hpL⟩, mem_erase.mpr ⟨hz, hzL⟩⟩
        simpa [hz, mem_sdiff] using hmem
    · have hrestrict : (D : Set (Finset (Fin 157))).PairwiseDisjoint fun M => L ∩ M.erase p :=
        fun x hx y hy hxy => (hdisj hx hy hxy).mono inter_subset_right inter_subset_right
      have hsum : (L ∩ U).card = 12 := by
        rw [inter_biUnion, card_biUnion hrestrict]
        have heach : ∀ M ∈ D, (L ∩ M.erase p).card = 1 := fun M hM => by
          have e : L ∩ M.erase p = L ∩ M := by
            ext z; by_cases hz : z = p
            · subst hz; simp [hpL]
            · simp [hz]
          rw [e]
          exact hmeet L hL M (hpencil M hM).1 (fun h => hpL (h ▸ (hpencil M hM).2))
        rw [sum_congr rfl heach, sum_const, smul_eq_mul, hdeg]
      have h := card_sdiff_add_card_inter L U
      rw [hsum, hsize L hL] at h
      omega

lemma joined_card (S : Finset (Finset (Fin 157)))
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1) (x : Fin 157) :
    ((S.filter (x ∈ ·)).biUnion fun L => L.erase x).card = 12 * (S.filter (x ∈ ·)).card := by
  classical
  have hdisj : ((S.filter (x ∈ ·)) : Set (Finset (Fin 157))).PairwiseDisjoint
      fun L => L.erase x := by
    intro L hL M hM hne
    have hL' := mem_filter.mp hL
    have hM' := mem_filter.mp hM
    apply disjoint_left.mpr
    intro z hzL hzM
    have h1 := card_eq_one_iff_existsUnique.mp (hmeet L hL'.1 M hM'.1 hne)
    exact (mem_erase.mp hzL).1 (h1.unique
      (mem_inter.mpr ⟨(mem_erase.mp hzL).2, (mem_erase.mp hzM).2⟩)
      (mem_inter.mpr ⟨hL'.2, hM'.2⟩))
  rw [card_biUnion hdisj]
  have h12 : ∀ L ∈ S.filter (x ∈ ·), (L.erase x).card = 12 := fun L hL => by
    have hL' := mem_filter.mp hL
    rw [card_erase_of_mem hL'.2, hsize L hL'.1]
  rw [sum_congr rfl h12, sum_const, smul_eq_mul, mul_comm]

lemma deg_le_13 (S : Finset (Finset (Fin 157)))
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1) (x : Fin 157) :
    (S.filter (x ∈ ·)).card ≤ 13 := by
  have hsub : ((S.filter (x ∈ ·)).biUnion fun L => L.erase x) ⊆ univ.erase x := by
    intro y hy
    rcases mem_biUnion.mp hy with ⟨L, _, hyL⟩
    exact mem_erase.mpr ⟨(mem_erase.mp hyL).1, mem_univ _⟩
  have hle := card_le_card hsub
  rw [joined_card S hsize hmeet x, card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin] at hle
  omega

lemma holes_eq_sdiff (S : Finset (Finset (Fin 157))) (x : Fin 157) :
    univ.filter (fun y : Fin 157 => y ≠ x ∧ ∀ L ∈ S, x ∈ L → y ∉ L) =
      univ \ insert x ((S.filter (x ∈ ·)).biUnion fun L => L.erase x) := by
  ext y
  simp only [mem_filter, mem_univ, true_and, mem_sdiff, mem_insert, mem_biUnion, mem_erase,
    not_or, not_exists, not_and]
  constructor
  · rintro ⟨hyx, hno⟩
    exact ⟨hyx, fun L hL _ hyL => hno L hL.1 hL.2 hyL⟩
  · rintro ⟨hyx, hno⟩
    exact ⟨hyx, fun L hL hxL hyL => hno L ⟨hL, hxL⟩ hyx hyL⟩

lemma holes_card (S : Finset (Finset (Fin 157)))
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1) (x : Fin 157) :
    (univ.filter (fun y : Fin 157 => y ≠ x ∧ ∀ L ∈ S, x ∈ L → y ∉ L)).card =
      12 * (13 - (S.filter (x ∈ ·)).card) := by
  rw [holes_eq_sdiff, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  have hnot : x ∉ (S.filter (x ∈ ·)).biUnion fun L => L.erase x := by simp
  rw [card_insert_of_notMem hnot, joined_card S hsize hmeet x]
  have hle := deg_le_13 S hsize hmeet x
  omega

lemma sum_deg_eq (S : Finset (Finset (Fin 157))) (hsize : ∀ b ∈ S, b.card = 13) :
    ∑ x : Fin 157, (S.filter (x ∈ ·)).card = 13 * S.card := by
  simp_rw [card_filter]
  rw [sum_comm]
  have hL : ∀ L ∈ S, (∑ x : Fin 157, if x ∈ L then 1 else 0) = 13 := fun L hL => by
    rw [← card_filter, filter_mem_eq_inter, univ_inter, hsize L hL]
  rw [sum_congr rfl hL, sum_const, smul_eq_mul, mul_comm]

lemma sum_deg_mul_pred_eq (S : Finset (Finset (Fin 157)))
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1) :
    ∑ x : Fin 157, (S.filter (x ∈ ·)).card * ((S.filter (x ∈ ·)).card - 1) =
      S.card * (S.card - 1) := by
  classical
  have hmul_sub : ∀ n : ℕ, n * (n - 1) = n * n - n := fun n => by
    rw [Nat.mul_sub_left_distrib, mul_one]
  have h1 : ∀ x : Fin 157,
      (S.filter (x ∈ ·)).card * ((S.filter (x ∈ ·)).card - 1) =
        ∑ p ∈ S.offDiag, if x ∈ p.1 ∧ x ∈ p.2 then 1 else 0 := by
    intro x
    rw [hmul_sub, ← offDiag_card, ← card_filter]
    congr 1
    ext ⟨L, M⟩
    simp only [mem_offDiag, mem_filter]
    tauto
  simp_rw [h1]
  rw [sum_comm]
  have h2 : ∀ p ∈ S.offDiag, (∑ x : Fin 157, if x ∈ p.1 ∧ x ∈ p.2 then 1 else 0) = 1 := by
    rintro ⟨L, M⟩ hp
    obtain ⟨hL, hM, hne⟩ := mem_offDiag.mp hp
    have hcard : (∑ x : Fin 157, if x ∈ L ∧ x ∈ M then 1 else 0) = (L ∩ M).card := by
      rw [← card_filter]
      congr 1; ext x; simp
    rw [hcard, hmeet L hL M hM hne]
  rw [sum_congr rfl h2, sum_const, smul_eq_mul, mul_one, offDiag_card, hmul_sub]

lemma sum_delta_eq (S : Finset (Finset (Fin 157))) (hcard : S.card = 138)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1) :
    ∑ x : Fin 157, (13 - (S.filter (x ∈ ·)).card) = 247 := by
  have hsum := sum_deg_eq S hsize
  rw [hcard] at hsum
  have hle : ∀ x : Fin 157, (S.filter (x ∈ ·)).card ≤ 13 := deg_le_13 S hsize hmeet
  have hadd : (∑ x : Fin 157, (13 - (S.filter (x ∈ ·)).card)) +
      ∑ x : Fin 157, (S.filter (x ∈ ·)).card = ∑ _x : Fin 157, 13 := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ => Nat.sub_add_cancel (hle x)
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hadd
  omega

lemma sum_delta_sq_eq (S : Finset (Finset (Fin 157))) (hcard : S.card = 138)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1) :
    ∑ x : Fin 157, (13 - (S.filter (x ∈ ·)).card) ^ 2 = 589 := by
  have h1 : (∑ x : Fin 157, ((S.filter (x ∈ ·)).card : ℤ)) = 13 * 138 := by
    exact_mod_cast (hcard ▸ sum_deg_eq S hsize)
  have h2 : (∑ x : Fin 157, ((S.filter (x ∈ ·)).card : ℤ) *
      (((S.filter (x ∈ ·)).card : ℤ) - 1)) = 138 * 137 := by
    have hn := sum_deg_mul_pred_eq S hmeet
    rw [hcard] at hn
    have hcast : ∀ x : Fin 157, (((S.filter (x ∈ ·)).card * ((S.filter (x ∈ ·)).card - 1) : ℕ) : ℤ) =
        ((S.filter (x ∈ ·)).card : ℤ) * (((S.filter (x ∈ ·)).card : ℤ) - 1) := by
      intro x
      cases h : (S.filter (x ∈ ·)).card with
      | zero => simp
      | succ k => push_cast; ring
    have hz : (∑ x : Fin 157, (((S.filter (x ∈ ·)).card * ((S.filter (x ∈ ·)).card - 1) : ℕ) : ℤ)) =
        ((138 * 137 : ℕ) : ℤ) := by exact_mod_cast hn
    simp_rw [hcast] at hz
    simpa using hz
  have hsq : (∑ x : Fin 157, ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) ^ 2) = 589 := by
    have hterm : ∀ x : Fin 157, ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) ^ 2 =
        169 - 25 * ((S.filter (x ∈ ·)).card : ℤ) +
          ((S.filter (x ∈ ·)).card : ℤ) * (((S.filter (x ∈ ·)).card : ℤ) - 1) := by
      intro x
      have hle := deg_le_13 S hsize hmeet x
      rw [Nat.cast_sub hle]
      push_cast
      ring
    simp_rw [hterm, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    linarith
  exact_mod_cast hsq

lemma sum_delta_excess_eq (S : Finset (Finset (Fin 157))) (hcard : S.card = 138)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1) :
    ∑ x : Fin 157, ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) *
      (((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) - 2) = 95 := by
  have h1 : (∑ x : Fin 157, ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ)) = 247 := by
    exact_mod_cast sum_delta_eq S hcard hsize hmeet
  have h2 : (∑ x : Fin 157, ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) ^ 2) = 589 := by
    exact_mod_cast sum_delta_sq_eq S hcard hsize hmeet
  have hterm : ∀ x : Fin 157,
      ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) * (((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) - 2) =
      ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) ^ 2 -
        2 * ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) := fun _ => by ring
  simp_rw [hterm, sum_sub_distrib, ← mul_sum]
  linarith

lemma hole_delta_sum (S : Finset (Finset (Fin 157))) (hcard : S.card = 138)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1) (x : Fin 157) :
    ∑ y ∈ univ.filter (fun y : Fin 157 => y ≠ x ∧ ∀ L ∈ S, x ∈ L → y ∉ L),
        (13 - (S.filter (y ∈ ·)).card) =
      (13 - (S.filter (x ∈ ·)).card) * (31 - (13 - (S.filter (x ∈ ·)).card)) := by
  classical
  let H := univ.filter (fun y : Fin 157 => y ≠ x ∧ ∀ L ∈ S, x ∈ L → y ∉ L)
  let D := S.filter (x ∈ ·)
  let Bbar := S.filter (x ∉ ·)
  have hBbar : Bbar.card = 138 - D.card := by
    have hdisj : Disjoint D Bbar := disjoint_left.mpr fun L h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
    have hunion : D ∪ Bbar = S := by ext L; simp only [D, Bbar, mem_union, mem_filter]; tauto
    have h := congrArg Finset.card hunion
    rw [card_union_of_disjoint hdisj, hcard] at h
    omega
  have hsum_deg : ∑ y ∈ H, (S.filter (y ∈ ·)).card =
      (13 - D.card) * Bbar.card := by
    have h1 : ∀ y ∈ H, (S.filter (y ∈ ·)).card = ∑ L ∈ Bbar, if y ∈ L then 1 else 0 := by
      intro y hy
      rw [← card_filter]
      congr 1
      ext L
      simp only [mem_filter, Bbar]
      have hy' := (mem_filter.mp hy).2
      constructor
      · rintro ⟨hLS, hyL⟩
        exact ⟨⟨hLS, fun hxL => hy'.2 L hLS hxL hyL⟩, hyL⟩
      · rintro ⟨⟨hLS, _⟩, hyL⟩
        exact ⟨hLS, hyL⟩
    rw [sum_congr rfl h1, sum_comm]
    have hL : ∀ L ∈ Bbar, (∑ y ∈ H, if y ∈ L then 1 else 0) = 13 - D.card := by
      intro L hL
      obtain ⟨hLS, hxL⟩ := mem_filter.mp hL
      have hcard_eq : (∑ y ∈ H, if y ∈ L then 1 else 0) = (L ∩ H).card := by
        rw [← card_filter]; congr 1; ext y; simp [and_comm]
      rw [hcard_eq]
      let J := D.biUnion fun M => M.erase x
      have hdisj : (D : Set (Finset (Fin 157))).PairwiseDisjoint fun M => L ∩ M.erase x := by
        intro M hM K hK hne
        have hM' := mem_filter.mp hM
        have hK' := mem_filter.mp hK
        apply disjoint_left.mpr
        intro z hzM hzK
        have h1 := card_eq_one_iff_existsUnique.mp (hmeet M hM'.1 K hK'.1 hne)
        exact (mem_erase.mp (mem_inter.mp hzM).2).1 (h1.unique
          (mem_inter.mpr ⟨(mem_erase.mp (mem_inter.mp hzM).2).2,
            (mem_erase.mp (mem_inter.mp hzK).2).2⟩)
          (mem_inter.mpr ⟨hM'.2, hK'.2⟩))
      have hLJ : (L ∩ J).card = D.card := by
        rw [inter_biUnion, card_biUnion hdisj]
        have heach : ∀ M ∈ D, (L ∩ M.erase x).card = 1 := fun M hM => by
          have hM' := mem_filter.mp hM
          have e : L ∩ M.erase x = L ∩ M := by
            ext z; by_cases hz : z = x
            · subst hz; simp [hxL]
            · simp [hz]
          rw [e]
          exact hmeet L hLS M hM'.1 (fun h => hxL (h ▸ hM'.2))
        rw [sum_congr rfl heach, sum_const, smul_eq_mul, mul_one]
      have hLH : L ∩ H = L \ J := by
        ext z
        simp only [mem_inter, mem_sdiff, H, J, mem_filter, mem_univ, true_and, mem_biUnion,
          mem_erase, not_exists, not_and]
        constructor
        · rintro ⟨hzL, hzx, hno⟩
          exact ⟨hzL, fun M hM _ hzM => hno M (mem_filter.mp hM).1 (mem_filter.mp hM).2 hzM⟩
        · rintro ⟨hzL, hno⟩
          have hzx : z ≠ x := fun h => hxL (h ▸ hzL)
          exact ⟨hzL, hzx, fun M hMS hxM hzM => hno M (mem_filter.mpr ⟨hMS, hxM⟩) hzx hzM⟩
      rw [hLH]
      have hsplit := card_sdiff_add_card_inter L J
      rw [hLJ, hsize L hLS] at hsplit
      omega
    rw [sum_congr rfl hL, sum_const, smul_eq_mul, mul_comm]
  have hle : ∀ y ∈ H, (S.filter (y ∈ ·)).card ≤ 13 := fun y _ => deg_le_13 S hsize hmeet y
  have hadd : (∑ y ∈ H, (13 - (S.filter (y ∈ ·)).card)) +
      ∑ y ∈ H, (S.filter (y ∈ ·)).card = 13 * H.card := by
    rw [← sum_add_distrib, show (∑ y ∈ H, (13 - (S.filter (y ∈ ·)).card + (S.filter (y ∈ ·)).card)) =
      ∑ _y ∈ H, 13 from sum_congr rfl fun y hy => Nat.sub_add_cancel (hle y hy),
      sum_const, smul_eq_mul, mul_comm]
  have hHcard : H.card = 12 * (13 - D.card) := holes_card S hsize hmeet x
  have hDle : D.card ≤ 13 := deg_le_13 S hsize hmeet x
  rw [hsum_deg, hBbar, hHcard] at hadd
  -- Arithmetic: sum + (13 - D) * (138 - D) = 156 * (13 - D)
  have hgoal : (∑ y ∈ H, (13 - (S.filter (y ∈ ·)).card)) + (13 - D.card) * (138 - D.card) =
      (13 - D.card) * (31 - (13 - D.card)) + (13 - D.card) * (138 - D.card) := by
    rw [hadd]
    zify [hDle, show D.card ≤ 138 by omega, show 13 - D.card ≤ 31 by omega]
    ring
  exact Nat.add_right_cancel hgoal

lemma hole_delta_ge_two (S : Finset (Finset (Fin 157)))
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (hno12 : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12)
    {x y : Fin 157} (hy : y ∈ univ.filter (fun y : Fin 157 => y ≠ x ∧ ∀ L ∈ S, x ∈ L → y ∉ L)) :
    2 ≤ 13 - (S.filter (y ∈ ·)).card := by
  have hle := deg_le_13 S hsize hmeet y
  have hne12 := hno12 y
  have hne13 : (S.filter (y ∈ ·)).card ≠ 13 := by
    intro h13
    have h0 := holes_card S hsize hmeet y
    rw [h13] at h0
    simp only [Nat.sub_self, mul_zero, card_eq_zero] at h0
    have hx_in : x ∈ univ.filter (fun z : Fin 157 => z ≠ y ∧ ∀ L ∈ S, y ∈ L → z ∉ L) := by
      have hy' := (mem_filter.mp hy).2
      exact mem_filter.mpr ⟨mem_univ _, hy'.1.symm, fun L hLS hyL hxL => hy'.2 L hLS hxL hyL⟩
    rw [h0] at hx_in
    exact notMem_empty x hx_in
  omega

lemma delta_le_7 (S : Finset (Finset (Fin 157))) (hcard : S.card = 138)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (hno12 : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12) (x : Fin 157) :
    13 - (S.filter (x ∈ ·)).card ≤ 7 := by
  let H := univ.filter (fun y : Fin 157 => y ≠ x ∧ ∀ L ∈ S, x ∈ L → y ∉ L)
  have hsum := hole_delta_sum S hcard hsize hmeet x
  have hlb : 2 * H.card ≤ ∑ y ∈ H, (13 - (S.filter (y ∈ ·)).card) := by
    calc 2 * H.card = ∑ _y ∈ H, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ y ∈ H, (13 - (S.filter (y ∈ ·)).card) :=
        sum_le_sum fun y hy => hole_delta_ge_two S hsize hmeet hno12 hy
  rw [hsum, holes_card S hsize hmeet x] at hlb
  by_contra hgt
  push Not at hgt
  have h1 : 13 - (S.filter (x ∈ ·)).card ≤ 13 := Nat.sub_le _ _
  have h2 : 13 - (S.filter (x ∈ ·)).card ≤ 31 := by omega
  zify [h2] at hlb
  nlinarith

lemma card_roots_ge_78 (S : Finset (Finset (Fin 157))) (hcard : S.card = 138)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (hno12 : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12) :
    78 ≤ (univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)).card := by
  let R := univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)
  let X := univ.filter (fun x : Fin 157 => 3 ≤ 13 - (S.filter (x ∈ ·)).card)
  have hsum1 : 2 * (R.card : ℤ) + ∑ x ∈ X, ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) = 247 := by
    have htot : (∑ x : Fin 157, ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ)) = 247 := by
      exact_mod_cast sum_delta_eq S hcard hsize hmeet
    rw [← htot]
    have hpart : ∀ x : Fin 157, ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) =
        (if x ∈ R then 2 else 0) + (if x ∈ X then ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) else 0) := by
      intro x
      have hle := deg_le_13 S hsize hmeet x
      have hne12 := hno12 x
      by_cases h11 : (S.filter (x ∈ ·)).card = 11
      · have hxR : x ∈ R := mem_filter.mpr ⟨mem_univ _, h11⟩
        have hxX : x ∉ X := by simp [X, h11]
        simp [hxR, hxX, h11]
      · have hxR : x ∉ R := by simp [R, h11]
        by_cases h13 : (S.filter (x ∈ ·)).card = 13
        · have hxX : x ∉ X := by simp [X, h13]
          simp [hxR, hxX, h13]
        · have hxX : x ∈ X := by simp [X]; omega
          simp [hxR, hxX]
    have hsplit : ∑ x : Fin 157, ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) =
        2 * (R.card : ℤ) + ∑ x ∈ X, ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) := by
      have hRsum : (∑ x : Fin 157, if x ∈ R then (2 : ℤ) else 0) = 2 * (R.card : ℤ) := by
        rw [← sum_subset (subset_univ R) (fun x _ hx => if_neg hx),
          sum_congr rfl (fun x hx => if_pos hx), sum_const, nsmul_eq_mul]; ring
      have hXsum : (∑ x : Fin 157, if x ∈ X then ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) else 0) =
          ∑ x ∈ X, ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) := by
        rw [← sum_subset (subset_univ X) (fun x _ hx => if_neg hx)]
        exact sum_congr rfl fun x hx => if_pos hx
      rw [sum_congr rfl fun x _ => hpart x, sum_add_distrib, hRsum, hXsum]
    linarith
  have hsumW : ∑ x ∈ X, ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) *
      (((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) - 2) = 95 := by
    have htot := sum_delta_excess_eq S hcard hsize hmeet
    rw [← htot, ← sum_subset (subset_univ X)]
    intro x _ hxX
    have hle := deg_le_13 S hsize hmeet x
    have hne12 := hno12 x
    simp only [X, mem_filter, mem_univ, true_and, not_le] at hxX
    have h02 : 13 - (S.filter (x ∈ ·)).card = 0 ∨ 13 - (S.filter (x ∈ ·)).card = 2 := by omega
    rcases h02 with h | h <;> simp [h]
  have hex4 : ∃ x ∈ X, 4 ≤ 13 - (S.filter (x ∈ ·)).card := by
    by_contra hall
    push Not at hall
    have hall3 : ∀ x ∈ X, ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) *
        (((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) - 2) = 3 := by
      intro x hx
      have hge : 3 ≤ 13 - (S.filter (x ∈ ·)).card := (mem_filter.mp hx).2
      have hlt : 13 - (S.filter (x ∈ ·)).card < 4 := hall x hx
      have heq : 13 - (S.filter (x ∈ ·)).card = 3 := by omega
      simp [heq]
    rw [sum_congr rfl hall3, sum_const, nsmul_eq_mul] at hsumW
    omega
  obtain ⟨x0, hx0, h4⟩ := hex4
  have hdiff : 4 ≤ ∑ x ∈ X, ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) *
      (((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) - 3) := by
    have hnn : ∀ x ∈ X, (0 : ℤ) ≤ ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) *
        (((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) - 3) := by
      intro x hx
      have hge : 3 ≤ 13 - (S.filter (x ∈ ·)).card := (mem_filter.mp hx).2
      nlinarith
    have hx0_ge : (4 : ℤ) ≤ ((13 - (S.filter (x0 ∈ ·)).card : ℕ) : ℤ) *
        (((13 - (S.filter (x0 ∈ ·)).card : ℕ) : ℤ) - 3) := by nlinarith
    calc (4 : ℤ) ≤ _ := hx0_ge
      _ ≤ ∑ x ∈ X, _ := single_le_sum hnn hx0
  have hrel : ∑ x ∈ X, ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) *
      (((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) - 3) =
      95 - ∑ x ∈ X, ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) := by
    rw [← hsumW, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  change 78 ≤ R.card
  omega

lemma root_deg_ge_14 (S : Finset (Finset (Fin 157))) (hcard : S.card = 138)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (hno12 : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12)
    {r : Fin 157} (hr : (S.filter (r ∈ ·)).card = 11) :
    14 ≤ (univ.filter (fun s : Fin 157 => (S.filter (s ∈ ·)).card = 11 ∧ s ≠ r ∧
      ∀ L ∈ S, r ∈ L → s ∉ L)).card := by
  let H := univ.filter (fun y : Fin 157 => y ≠ r ∧ ∀ L ∈ S, r ∈ L → y ∉ L)
  let HR := H.filter (fun y => (S.filter (y ∈ ·)).card = 11)
  let HX := H.filter (fun y => (S.filter (y ∈ ·)).card ≠ 11)
  have hsum := hole_delta_sum S hcard hsize hmeet r
  have hHcard := holes_card S hsize hmeet r
  rw [hr] at hsum hHcard
  change ∑ y ∈ H, (13 - (S.filter (y ∈ ·)).card) = (13 - 11) * (31 - (13 - 11)) at hsum
  change H.card = 12 * (13 - 11) at hHcard
  have hXge : ∀ y ∈ HX, 3 ≤ 13 - (S.filter (y ∈ ·)).card := by
    intro y hy
    have h1 := hole_delta_ge_two S hsize hmeet hno12 (mem_filter.mp hy).1
    have h2 : (S.filter (y ∈ ·)).card ≠ 11 := (mem_filter.mp hy).2
    have h3 := deg_le_13 S hsize hmeet y
    omega
  have hsplit : ∑ y ∈ H, (13 - (S.filter (y ∈ ·)).card) =
      (∑ y ∈ HR, (13 - (S.filter (y ∈ ·)).card)) + ∑ y ∈ HX, (13 - (S.filter (y ∈ ·)).card) :=
    (sum_filter_add_sum_filter_not H (fun y => (S.filter (y ∈ ·)).card = 11) _).symm
  have hHRsum : ∑ y ∈ HR, (13 - (S.filter (y ∈ ·)).card) = 2 * HR.card := by
    have h2 : ∀ y ∈ HR, 13 - (S.filter (y ∈ ·)).card = 2 := fun y hy => by
      have := (mem_filter.mp hy).2; omega
    rw [sum_congr rfl h2, sum_const, smul_eq_mul, mul_comm]
  have hHXsum : 3 * HX.card ≤ ∑ y ∈ HX, (13 - (S.filter (y ∈ ·)).card) := by
    calc 3 * HX.card = ∑ _y ∈ HX, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ _ := sum_le_sum hXge
  have hcards : HR.card + HX.card = H.card := by
    have hdisj : Disjoint HR HX := disjoint_left.mpr fun y h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
    have hunion : HR ∪ HX = H := by ext y; simp only [HR, HX, mem_union, mem_filter]; tauto
    rw [← card_union_of_disjoint hdisj, hunion]
  have heqHR : HR = univ.filter (fun s : Fin 157 => (S.filter (s ∈ ·)).card = 11 ∧ s ≠ r ∧
      ∀ L ∈ S, r ∈ L → s ∉ L) := by
    ext s; simp only [HR, H, mem_filter, mem_univ, true_and]; tauto
  rw [← heqHR]
  omega

end Incidence

section EuclideanFrame

lemma exists_frame_138 (S : Finset (Finset (Fin 157))) (hcard : S.card = 138)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1) :
    ∃ (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
      (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
      (v0 : EuclideanSpace ℝ (Fin 157)),
      Module.finrank ℝ V = 19 ∧
      (∀ x, u x ∈ V) ∧
      v0 ∈ V ∧
      (∀ x, inner ℝ (u x) (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ)) ∧
      (∀ x y, x ≠ y → inner ℝ (u x) (u y) =
        if (∀ L ∈ S, x ∈ L → y ∉ L) then 1 else 0) ∧
      (∀ L ∈ S, ∑ x ∈ L, u x = v0) ∧
      (∑ x : Fin 157, u x = (13 : ℝ) • v0) ∧
      (∀ x, inner ℝ v0 (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ)) ∧
      inner ℝ v0 v0 = 19 ∧
      (∀ w ∈ V, ∀ w' ∈ V,
        ∑ x : Fin 157, inner ℝ w (u x) * inner ℝ w' (u x) =
          12 * inner ℝ w w' + inner ℝ w v0 * inner ℝ w' v0) := by
  classical
  -- Linear map A : EuclideanSpace ℝ (Fin 157) →ₗ[ℝ] ({L // L ∈ S} → ℝ)
  let A : EuclideanSpace ℝ (Fin 157) →ₗ[ℝ] ({L : Finset (Fin 157) // L ∈ S} → ℝ) :=
    { toFun := fun w L => ∑ p ∈ L.1, w.ofLp p
      map_add' := fun x y => by ext L; simp [sum_add_distrib]
      map_smul' := fun c x => by ext L; simp [mul_sum] }
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)) := LinearMap.ker A
  -- Point degree vector r and deficiency vector delta in ℝ
  let r : Fin 157 → ℝ := fun p => ((S.filter (p ∈ ·)).card : ℝ)
  let delta : Fin 157 → ℝ := fun p => ((13 - (S.filter (p ∈ ·)).card : ℕ) : ℝ)
  have hdelta_eq : ∀ p, delta p = 13 - r p := fun p => by
    simp only [delta, r]
    rw [Nat.cast_sub (deg_le_13 S hsize hmeet p)]
    norm_num
  have hsum_r_block : ∀ L ∈ S, ∑ p ∈ L, r p = 150 := by
    intro L hL
    have hr_sum : ∑ p ∈ L, (S.filter (p ∈ ·)).card = 150 := by
      have h1 : ∀ p ∈ L, (S.filter (p ∈ ·)).card = ∑ M ∈ S, if p ∈ M then 1 else 0 := fun p _ => by
        rw [card_filter]
      rw [sum_congr rfl h1, sum_comm]
      have hM : ∀ M ∈ S, (∑ p ∈ L, if p ∈ M then 1 else 0) = if M = L then 13 else 1 := by
        intro M hM
        have hcard' : (∑ p ∈ L, if p ∈ M then 1 else 0) = (L ∩ M).card := by
          rw [← card_filter]; rfl
        rw [hcard']
        by_cases hML : M = L
        · subst hML; simp [hsize M hM]
        · simp [hML, hmeet L hL M hM (Ne.symm hML)]
      rw [sum_congr rfl hM]
      have hsplit : ∑ M ∈ S, (if M = L then (13 : ℕ) else 1) = 12 + S.card := by
        have h1 : ∀ M ∈ S, (if M = L then (13 : ℕ) else 1) = (if M = L then 12 else 0) + 1 :=
          fun M _ => by split_ifs <;> rfl
        rw [sum_congr rfl h1, sum_add_distrib, sum_ite_eq', if_pos hL, sum_const, smul_eq_mul, mul_one]
      rw [hsplit, hcard]
    have hcast : ((∑ p ∈ L, (S.filter (p ∈ ·)).card : ℕ) : ℝ) = 150 := by exact_mod_cast hr_sum
    simpa [r] using hcast
  have hsum_r_L : ∀ L ∈ S, ∑ p ∈ L, r p = 150 := hsum_r_block
  -- Surjectivity of A gives finrank ℝ V = 19
  have hA_surj : Function.Surjective A := by
    intro b
    let sB : ℝ := ∑ L : {L // L ∈ S}, b L
    let w : EuclideanSpace ℝ (Fin 157) :=
      WithLp.toLp 2 (fun p : Fin 157 =>
        (1 / 12 : ℝ) * (∑ L : {L // L ∈ S}, if p ∈ L.1 then b L else 0) -
          (1 / 1800 : ℝ) * sB * r p)
    refine ⟨w, ?_⟩
    ext ⟨L, hL⟩
    change ∑ p ∈ L, ((1 / 12 : ℝ) * (∑ M : {M // M ∈ S}, if p ∈ M.1 then b M else 0) -
      (1 / 1800 : ℝ) * sB * r p) = b ⟨L, hL⟩
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum, hsum_r_L L hL]
    have hswap : ∑ p ∈ L, ∑ M : {M // M ∈ S}, (if p ∈ M.1 then b M else 0) =
        ∑ M : {M // M ∈ S}, (if M.1 = L then 13 * b M else b M) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro M _
      have hcard' : (∑ p ∈ L, if p ∈ M.1 then b M else 0) = ((L ∩ M.1).card : ℝ) * b M := by
        rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]; rfl
      rw [hcard']
      by_cases hML : M.1 = L
      · simp [hML, hsize L hL]
      · simp [hML, hmeet L hL M.1 M.2 (Ne.symm hML)]
    rw [hswap]
    have hsplit : ∑ M : {M // M ∈ S}, (if M.1 = L then 13 * b M else b M) =
        12 * b ⟨L, hL⟩ + sB := by
      have h1 : ∀ M : {M // M ∈ S}, (if M.1 = L then 13 * b M else b M) =
          (if M = ⟨L, hL⟩ then 12 * b M else 0) + b M := by
        intro M
        by_cases h : M = ⟨L, hL⟩
        · subst h; simp; ring
        · have hne : M.1 ≠ L := fun h1 => h (Subtype.ext h1)
          simp [h, hne]
      simp_rw [h1, sum_add_distrib, sum_ite_eq', mem_univ, if_true]
      rfl
    rw [hsplit]
    ring
  have hfinrank_V : Module.finrank ℝ V = 19 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker A
    have hrange : LinearMap.range A = ⊤ := LinearMap.range_eq_top.mpr hA_surj
    have htop : Module.finrank ℝ (LinearMap.range A) = 138 := by
      rw [hrange, finrank_top, Module.finrank_pi, Fintype.card_coe, hcard]
    have hdom : Module.finrank ℝ (EuclideanSpace ℝ (Fin 157)) = 157 := by
      rw [finrank_euclideanSpace_fin]
    have hker : Module.finrank ℝ (LinearMap.ker A) = Module.finrank ℝ V := rfl
    omega
  -- Construct y0 = 1 - (13/150) r in V
  let y0 : EuclideanSpace ℝ (Fin 157) := WithLp.toLp 2 (fun p => 1 - (13 / 150 : ℝ) * r p)
  have hy0_V : y0 ∈ V := by
    change A y0 = 0
    ext ⟨L, hL⟩
    change ∑ p ∈ L, (1 - (13 / 150 : ℝ) * r p) = 0
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hsize L hL, ← mul_sum, hsum_r_L L hL]
    norm_num
  have hsum_r : ∑ p : Fin 157, r p = 13 * 138 := by
    have h := sum_deg_eq S hsize; rw [hcard] at h
    have hcast : ((∑ p : Fin 157, (S.filter (p ∈ ·)).card : ℕ) : ℝ) = ((13 * 138 : ℕ) : ℝ) := by
      exact_mod_cast h
    simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_ofNat] at hcast
    exact hcast
  have hsum_r_sq : ∑ p : Fin 157, r p ^ 2 = 138 * 150 := by
    have h2 := sum_deg_mul_pred_eq S hmeet; rw [hcard] at h2
    have hz1 : (∑ p : Fin 157, r p) = 13 * 138 := hsum_r
    have hz2 : ∑ p : Fin 157, r p * (r p - 1) = 138 * 137 := by
      have hcast : ∀ p : Fin 157, (((S.filter (p ∈ ·)).card * ((S.filter (p ∈ ·)).card - 1) : ℕ) : ℝ) =
          r p * (r p - 1) := by
        intro p; simp only [r]
        cases h : (S.filter (p ∈ ·)).card with
        | zero => simp
        | succ k => push_cast; ring
      have hr2 : (∑ p : Fin 157, (((S.filter (p ∈ ·)).card * ((S.filter (p ∈ ·)).card - 1) : ℕ) : ℝ)) =
          ((138 * 137 : ℕ) : ℝ) := by exact_mod_cast h2
      simp_rw [hcast] at hr2
      push_cast at hr2
      linarith [hr2]
    have hsq : ∑ p : Fin 157, r p ^ 2 = ∑ p : Fin 157, (r p * (r p - 1) + r p) :=
      sum_congr rfl fun _ _ => by ring
    rw [hsq, sum_add_distrib, hz2, hz1]; norm_num
  have hinner_eq : ∀ v w : EuclideanSpace ℝ (Fin 157),
      inner ℝ v w = ∑ p : Fin 157, v.ofLp p * w.ofLp p := fun v w => by
    rw [PiLp.inner_apply]
    exact sum_congr rfl fun p _ => by simp [mul_comm]
  have hy0_sq : inner ℝ y0 y0 = 38 / 25 := by
    rw [hinner_eq]
    have hexp : ∀ p : Fin 157, y0.ofLp p * y0.ofLp p =
        1 - (26 / 150 : ℝ) * r p + (169 / 22500 : ℝ) * r p ^ 2 := fun p => by
      simp only [y0]; ring
    simp_rw [hexp, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, hsum_r, hsum_r_sq]
    norm_num
  -- Explicit orthogonal projection Pi onto V = ker A
  let Pi : EuclideanSpace ℝ (Fin 157) → EuclideanSpace ℝ (Fin 157) := fun w =>
    WithLp.toLp 2 (fun p : Fin 157 =>
      w.ofLp p - (1 / 12 : ℝ) * (∑ L ∈ S, if p ∈ L then (∑ q ∈ L, w.ofLp q) else 0) +
        (1 / 1800 : ℝ) * (∑ q : Fin 157, r q * w.ofLp q) * r p)
  have hPi_V : ∀ w, Pi w ∈ V := by
    intro w
    change A (Pi w) = 0
    ext ⟨L, hL⟩
    change ∑ p ∈ L, (w.ofLp p - (1 / 12 : ℝ) * (∑ M ∈ S, if p ∈ M then (∑ q ∈ M, w.ofLp q) else 0) +
      (1 / 1800 : ℝ) * (∑ q : Fin 157, r q * w.ofLp q) * r p) = 0
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hsum_r_L L hL]
    have hsum_rw : ∑ q : Fin 157, r q * w.ofLp q = ∑ M ∈ S, ∑ q ∈ M, w.ofLp q := by
      have h1 : ∀ q : Fin 157, r q * w.ofLp q = ∑ M ∈ S, if q ∈ M then w.ofLp q else 0 := by
        intro q
        simp only [r, card_filter, Nat.cast_sum, sum_mul]
        exact sum_congr rfl fun M _ => by split_ifs <;> simp
      simp_rw [h1]
      rw [sum_comm]
      exact sum_congr rfl fun M _ => by rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    have hswap : ∑ p ∈ L, ∑ M ∈ S, (if p ∈ M then (∑ q ∈ M, w.ofLp q) else 0) =
        12 * (∑ q ∈ L, w.ofLp q) + ∑ M ∈ S, ∑ q ∈ M, w.ofLp q := by
      rw [sum_comm]
      have hM : ∀ M ∈ S, (∑ p ∈ L, if p ∈ M then (∑ q ∈ M, w.ofLp q) else 0) =
          (if M = L then 12 * (∑ q ∈ M, w.ofLp q) else 0) + ∑ q ∈ M, w.ofLp q := by
        intro M hM
        have hcard' : (∑ p ∈ L, if p ∈ M then (∑ q ∈ M, w.ofLp q) else 0) =
            ((L ∩ M).card : ℝ) * (∑ q ∈ M, w.ofLp q) := by
          rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]; rfl
        rw [hcard']
        by_cases hML : M = L
        · subst hML; rw [inter_self, hsize M hM]; simp; ring
        · rw [hmeet L hL M hM (Ne.symm hML)]; simp [hML]
      rw [sum_congr rfl hM, sum_add_distrib, sum_ite_eq', if_pos hL]
    rw [hswap, hsum_rw]
    ring
  have hPi_fix : ∀ w ∈ V, Pi w = w := by
    intro w hw
    have hAw : ∀ L ∈ S, ∑ q ∈ L, w.ofLp q = 0 := fun L hL => by
      have h0 := congrFun hw ⟨L, hL⟩
      simpa [A] using h0
    have hrw : ∑ q : Fin 157, r q * w.ofLp q = 0 := by
      have h1 : ∀ q : Fin 157, r q * w.ofLp q = ∑ M ∈ S, if q ∈ M then w.ofLp q else 0 := by
        intro q
        simp only [r, card_filter, Nat.cast_sum, sum_mul]
        exact sum_congr rfl fun M _ => by split_ifs <;> simp
      simp_rw [h1]
      rw [sum_comm]
      exact sum_eq_zero fun M hM => by
        rw [← sum_filter, filter_mem_eq_inter, univ_inter]; exact hAw M hM
    ext p
    change w.ofLp p - (1 / 12 : ℝ) * (∑ L ∈ S, if p ∈ L then (∑ q ∈ L, w.ofLp q) else 0) +
      (1 / 1800 : ℝ) * (∑ q : Fin 157, r q * w.ofLp q) * r p = w.ofLp p
    have h0 : ∑ L ∈ S, (if p ∈ L then (∑ q ∈ L, w.ofLp q) else 0) = 0 :=
      sum_eq_zero fun L hL => by rw [hAw L hL]; simp
    rw [h0, hrw]; ring
  have hPi_symm : ∀ v w, inner ℝ (Pi v) w = inner ℝ v (Pi w) := by
    intro v w
    rw [hinner_eq, hinner_eq]
    have hblock : ∀ a b : EuclideanSpace ℝ (Fin 157),
        ∑ p : Fin 157, (∑ L ∈ S, if p ∈ L then (∑ q ∈ L, a.ofLp q) else 0) * b.ofLp p =
        ∑ L ∈ S, (∑ q ∈ L, a.ofLp q) * (∑ p ∈ L, b.ofLp p) := by
      intro a b
      have h0 : ∀ p : Fin 157,
          (∑ L ∈ S, if p ∈ L then (∑ q ∈ L, a.ofLp q) else 0) * b.ofLp p =
          ∑ L ∈ S, (if p ∈ L then (∑ q ∈ L, a.ofLp q) else 0) * b.ofLp p := fun p => sum_mul _ _ _
      simp_rw [h0]
      rw [sum_comm]
      apply sum_congr rfl
      intro L _
      have h1 : ∀ p : Fin 157, (if p ∈ L then (∑ q ∈ L, a.ofLp q) else 0) * b.ofLp p =
          if p ∈ L then (∑ q ∈ L, a.ofLp q) * b.ofLp p else 0 := fun p => by split_ifs <;> ring
      calc ∑ p : Fin 157, (if p ∈ L then (∑ q ∈ L, a.ofLp q) else 0) * b.ofLp p
          = ∑ p ∈ L, (∑ q ∈ L, a.ofLp q) * b.ofLp p := by
            simp_rw [h1, ← sum_filter, filter_mem_eq_inter, univ_inter]
        _ = (∑ q ∈ L, a.ofLp q) * ∑ p ∈ L, b.ofLp p := (mul_sum _ _ _).symm
    have hlhs : ∑ p : Fin 157, (Pi v).ofLp p * w.ofLp p =
        (∑ p : Fin 157, v.ofLp p * w.ofLp p) -
        (1 / 12 : ℝ) * (∑ L ∈ S, (∑ q ∈ L, v.ofLp q) * (∑ p ∈ L, w.ofLp p)) +
        (1 / 1800 : ℝ) * (∑ q : Fin 157, r q * v.ofLp q) * (∑ p : Fin 157, r p * w.ofLp p) := by
      have hexp : ∀ p : Fin 157, (Pi v).ofLp p * w.ofLp p =
          v.ofLp p * w.ofLp p -
          (1 / 12 : ℝ) * ((∑ L ∈ S, if p ∈ L then (∑ q ∈ L, v.ofLp q) else 0) * w.ofLp p) +
          (1 / 1800 : ℝ) * (∑ q : Fin 157, r q * v.ofLp q) * (r p * w.ofLp p) := fun p => by
        simp only [Pi]; ring
      simp_rw [hexp, sum_add_distrib, sum_sub_distrib, ← mul_sum, hblock]
    have hrhs : ∑ p : Fin 157, v.ofLp p * (Pi w).ofLp p =
        (∑ p : Fin 157, v.ofLp p * w.ofLp p) -
        (1 / 12 : ℝ) * (∑ L ∈ S, (∑ q ∈ L, w.ofLp q) * (∑ p ∈ L, v.ofLp p)) +
        (1 / 1800 : ℝ) * (∑ q : Fin 157, r q * w.ofLp q) * (∑ p : Fin 157, r p * v.ofLp p) := by
      have hexp : ∀ p : Fin 157, v.ofLp p * (Pi w).ofLp p =
          v.ofLp p * w.ofLp p -
          (1 / 12 : ℝ) * ((∑ L ∈ S, if p ∈ L then (∑ q ∈ L, w.ofLp q) else 0) * v.ofLp p) +
          (1 / 1800 : ℝ) * (∑ q : Fin 157, r q * w.ofLp q) * (r p * v.ofLp p) := fun p => by
        simp only [Pi]; ring
      simp_rw [hexp, sum_add_distrib, sum_sub_distrib, ← mul_sum, hblock]
    rw [hlhs, hrhs]
    have hcomm : ∑ L ∈ S, (∑ q ∈ L, v.ofLp q) * (∑ p ∈ L, w.ofLp p) =
        ∑ L ∈ S, (∑ q ∈ L, w.ofLp q) * (∑ p ∈ L, v.ofLp p) :=
      sum_congr rfl fun _ _ => mul_comm _ _
    rw [hcomm]
    ring
  -- Define yhat = (5 / sqrt 38) • y0, v0 = sqrt 19 • yhat, Pi_perp, u x
  let c_y : ℝ := 5 / Real.sqrt 38
  let yhat : EuclideanSpace ℝ (Fin 157) := c_y • y0
  have hyhat_V : yhat ∈ V := V.smul_mem c_y hy0_V
  have hyhat_sq : inner ℝ yhat yhat = 1 := by
    rw [inner_smul_left, inner_smul_right, hy0_sq]
    simp only [c_y, conj_trivial]
    have h38 : Real.sqrt 38 ^ 2 = 38 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt 38 ≠ 0 := by positivity
    field_simp
    nlinarith [h38]
  let v0 : EuclideanSpace ℝ (Fin 157) := Real.sqrt 19 • yhat
  have hv0_V : v0 ∈ V := V.smul_mem _ hyhat_V
  have hv0_sq : inner ℝ v0 v0 = 19 := by
    rw [inner_smul_left, inner_smul_right, hyhat_sq]
    simp only [conj_trivial, mul_one]
    exact Real.mul_self_sqrt (by norm_num)
  let Pi_perp : EuclideanSpace ℝ (Fin 157) → EuclideanSpace ℝ (Fin 157) :=
    fun w => Pi w - inner ℝ yhat w • yhat
  have hPip_V : ∀ w, Pi_perp w ∈ V := fun w => V.sub_mem (hPi_V w) (V.smul_mem _ hyhat_V)
  have hPip_orth : ∀ w, inner ℝ (Pi_perp w) yhat = 0 := fun w => by
    simp only [Pi_perp, inner_sub_left, inner_smul_left, conj_trivial, hyhat_sq, mul_one]
    rw [hPi_symm, hPi_fix yhat hyhat_V, real_inner_comm]
    ring
  let eb : Fin 157 → EuclideanSpace ℝ (Fin 157) := fun x =>
    WithLp.toLp 2 (fun p => if p = x then (1 : ℝ) else 0)
  have hinner_eb : ∀ w x, inner ℝ w (eb x) = w.ofLp x := fun w x => by
    rw [hinner_eq]
    simp [eb]
  let u : Fin 157 → EuclideanSpace ℝ (Fin 157) := fun x =>
    Real.sqrt 12 • Pi_perp (eb x) + (delta x / Real.sqrt 19) • yhat
  have hu_V : ∀ x, u x ∈ V := fun x =>
    V.add_mem (V.smul_mem _ (hPip_V _)) (V.smul_mem _ hyhat_V)
  -- Gram matrix of u
  have hGram : ∀ x y : Fin 157,
      inner ℝ (u x) (u y) = (if x = y then (12 : ℝ) else 0) + 1 -
        ((S.filter (fun L => x ∈ L ∧ y ∈ L)).card : ℝ) := by
    intro x y
    have ho1 : inner ℝ (Pi_perp (eb x)) yhat = 0 := hPip_orth (eb x)
    have ho2 : inner ℝ yhat (Pi_perp (eb y)) = 0 := by
      rw [real_inner_comm]; exact hPip_orth (eb y)
    have hsplit : inner ℝ (u x) (u y) =
        12 * inner ℝ (Pi_perp (eb x)) (Pi_perp (eb y)) + (delta x * delta y) / 19 := by
      simp only [u, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        conj_trivial, ho1, ho2, hyhat_sq, mul_zero, add_zero, zero_add, mul_one]
      have h12 : Real.sqrt 12 * Real.sqrt 12 = 12 := Real.mul_self_sqrt (by norm_num)
      have h19 : Real.sqrt 19 * Real.sqrt 19 = 19 := Real.mul_self_sqrt (by norm_num)
      have hne19 : Real.sqrt 19 ≠ 0 := by positivity
      calc Real.sqrt 12 * (Real.sqrt 12 * inner ℝ (Pi_perp (eb x)) (Pi_perp (eb y))) +
            delta y / Real.sqrt 19 * (delta x / Real.sqrt 19)
          = (Real.sqrt 12 * Real.sqrt 12) * inner ℝ (Pi_perp (eb x)) (Pi_perp (eb y)) +
            (delta x * delta y) / (Real.sqrt 19 * Real.sqrt 19) := by ring
        _ = 12 * inner ℝ (Pi_perp (eb x)) (Pi_perp (eb y)) + (delta x * delta y) / 19 := by
            rw [h12, h19]
    have hPip_dot : inner ℝ (Pi_perp (eb x)) (Pi_perp (eb y)) =
        inner ℝ (Pi (eb x)) (eb y) - inner ℝ yhat (eb x) * inner ℝ yhat (eb y) := by
      have h1 : inner ℝ (Pi_perp (eb x)) (Pi_perp (eb y)) =
          inner ℝ (Pi_perp (eb x)) (Pi (eb y)) := by
        simp only [Pi_perp, inner_sub_right, inner_smul_right, ho1, mul_zero, sub_zero]
      rw [h1]
      simp only [Pi_perp, inner_sub_left, inner_smul_left, conj_trivial]
      have ha : inner ℝ (Pi (eb x)) (Pi (eb y)) = inner ℝ (Pi (eb x)) (eb y) := by
        rw [hPi_symm (eb x) (Pi (eb y)), hPi_fix (Pi (eb y)) (hPi_V _), ← hPi_symm]
      have hb : inner ℝ yhat (Pi (eb y)) = inner ℝ yhat (eb y) := by
        rw [real_inner_comm, hPi_symm, hPi_fix yhat hyhat_V, real_inner_comm]
      rw [ha, hb]
    have hPi_eb : inner ℝ (Pi (eb x)) (eb y) =
        (if x = y then (1 : ℝ) else 0) -
        (1 / 12 : ℝ) * ((S.filter (fun L => x ∈ L ∧ y ∈ L)).card : ℝ) +
        (1 / 1800 : ℝ) * r x * r y := by
      rw [hinner_eb]
      change (eb x).ofLp y - (1 / 12 : ℝ) * (∑ L ∈ S, if y ∈ L then (∑ q ∈ L, (eb x).ofLp q) else 0) +
        (1 / 1800 : ℝ) * (∑ q : Fin 157, r q * (eb x).ofLp q) * r y = _
      have heb_y : (eb x).ofLp y = if x = y then 1 else 0 := by simp [eb, eq_comm]
      have hsum_rx : ∑ q : Fin 157, r q * (eb x).ofLp q = r x := by simp [eb]
      have hsum_L : ∑ L ∈ S, (if y ∈ L then (∑ q ∈ L, (eb x).ofLp q) else 0) =
          ((S.filter (fun L => x ∈ L ∧ y ∈ L)).card : ℝ) := by
        have hterm : ∀ L ∈ S, (if y ∈ L then (∑ q ∈ L, (eb x).ofLp q) else 0) =
            if x ∈ L ∧ y ∈ L then (1 : ℝ) else 0 := by
          intro L _
          by_cases hxL : x ∈ L <;> by_cases hyL : y ∈ L <;> simp [eb, hxL, hyL]
        rw [sum_congr rfl hterm, card_filter, Nat.cast_sum]
        exact sum_congr rfl fun _ _ => by split_ifs <;> simp
      rw [heb_y, hsum_rx, hsum_L]
    have hyhat_eb : ∀ z, inner ℝ yhat (eb z) = c_y * (1 - (13 / 150 : ℝ) * r z) := fun z => by
      rw [hinner_eb]; rfl
    have hcy_sq : c_y * c_y = 25 / 38 := by
      simp only [c_y]
      have h38 : Real.sqrt 38 * Real.sqrt 38 = 38 := Real.mul_self_sqrt (by norm_num)
      have hne : Real.sqrt 38 ≠ 0 := by positivity
      field_simp
      nlinarith [h38]
    rw [hsplit, hPip_dot, hPi_eb, hyhat_eb x, hyhat_eb y, hdelta_eq x, hdelta_eq y]
    have hprod : c_y * (1 - 13 / 150 * r x) * (c_y * (1 - 13 / 150 * r y)) =
        (c_y * c_y) * ((1 - 13 / 150 * r x) * (1 - 13 / 150 * r y)) := by ring
    rw [hprod, hcy_sq]
    split_ifs <;> ring
  have hGram_diag : ∀ x, inner ℝ (u x) (u x) = delta x := fun x => by
    rw [hGram x x, if_pos rfl, hdelta_eq x]
    have hfilt : S.filter (fun L => x ∈ L ∧ x ∈ L) = S.filter (x ∈ ·) := by
      ext L; simp
    rw [hfilt]; simp only [r]; ring
  have hGram_off : ∀ x y, x ≠ y → inner ℝ (u x) (u y) =
      if (∀ L ∈ S, x ∈ L → y ∉ L) then 1 else 0 := by
    intro x y hxy
    rw [hGram x y, if_neg hxy]
    by_cases hno : ∀ L ∈ S, x ∈ L → y ∉ L
    · have hemp : S.filter (fun L => x ∈ L ∧ y ∈ L) = ∅ := by
        ext L; simp only [mem_filter, notMem_empty, iff_false, not_and]
        exact fun hLS hxL hyL => hno L hLS hxL hyL
      rw [hemp, if_pos hno]; norm_num
    · push Not at hno
      obtain ⟨L0, hL0S, hxL0, hyL0⟩ := hno
      have hsing : S.filter (fun L => x ∈ L ∧ y ∈ L) = {L0} := by
        ext L
        simp only [mem_filter, mem_singleton]
        constructor
        · rintro ⟨hLS, hxL, hyL⟩
          by_contra hne
          have h1 := card_eq_one_iff_existsUnique.mp (hmeet L hLS L0 hL0S hne)
          exact hxy (h1.unique (mem_inter.mpr ⟨hxL, hxL0⟩) (mem_inter.mpr ⟨hyL, hyL0⟩))
        · rintro rfl; exact ⟨hL0S, hxL0, hyL0⟩
      rw [hsing, card_singleton, if_neg (by push Not; exact ⟨L0, hL0S, hxL0, hyL0⟩)]
      norm_num
  have hv0_u : ∀ x, inner ℝ v0 (u x) = delta x := fun x => by
    simp only [v0, u, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial]
    rw [real_inner_comm (Pi_perp (eb x)) yhat, hPip_orth, hyhat_sq]
    have hne : Real.sqrt 19 ≠ 0 := by positivity
    field_simp
    ring
  have hsum_L_u : ∀ L ∈ S, ∑ x ∈ L, u x = v0 := by
    intro L hL
    have hsub_zero : inner ℝ ((∑ x ∈ L, u x) - v0) ((∑ x ∈ L, u x) - v0) = 0 := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, hv0_sq]
      have h1 : inner ℝ (∑ x ∈ L, u x) v0 = 19 := by
        rw [sum_inner]
        have hterm : ∀ x ∈ L, inner ℝ (u x) v0 = 13 - r x := fun x _ => by
          rw [real_inner_comm, hv0_u, hdelta_eq]
        rw [sum_congr rfl hterm, sum_sub_distrib, sum_const, nsmul_eq_mul, hsize L hL,
          hsum_r_L L hL]
        norm_num
      have h2 : inner ℝ v0 (∑ x ∈ L, u x) = 19 := by rw [real_inner_comm]; exact h1
      have h3 : inner ℝ (∑ x ∈ L, u x) (∑ x ∈ L, u x) = 19 := by
        rw [sum_inner]
        have hterm : ∀ x ∈ L, inner ℝ (u x) (∑ y ∈ L, u y) = 13 - r x := by
          intro x hx
          rw [inner_sum]
          have hxy : ∀ y ∈ L, inner ℝ (u x) (u y) = if y = x then delta x else 0 := by
            intro y hy
            by_cases h : y = x
            · subst h; rw [if_pos rfl, hGram_diag]
            · rw [if_neg h, hGram_off x y (Ne.symm h), if_neg]
              push Not; exact ⟨L, hL, hx, hy⟩
          rw [sum_congr rfl hxy, sum_ite_eq' L x, if_pos hx, hdelta_eq]
        rw [sum_congr rfl hterm, sum_sub_distrib, sum_const, nsmul_eq_mul, hsize L hL,
          hsum_r_L L hL]
        norm_num
      linarith
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hsub_zero)
  have hsum_all_u : ∑ x : Fin 157, u x = (13 : ℝ) • v0 := by
    have hsub_zero : inner ℝ ((∑ x : Fin 157, u x) - (13 : ℝ) • v0)
        ((∑ x : Fin 157, u x) - (13 : ℝ) • v0) = 0 := by
      have hsum_delta : ∑ x : Fin 157, delta x = 247 := by
        have h := sum_delta_eq S hcard hsize hmeet
        have hc : ((∑ x : Fin 157, (13 - (S.filter (x ∈ ·)).card) : ℕ) : ℝ) = ((247 : ℕ) : ℝ) := by
          exact_mod_cast h
        simp only [Nat.cast_sum, Nat.cast_ofNat] at hc
        exact hc
      have h1 : inner ℝ (∑ x : Fin 157, u x) v0 = 247 := by
        rw [sum_inner]
        have ht : ∀ x : Fin 157, inner ℝ (u x) v0 = delta x := fun x => by
          rw [real_inner_comm]; exact hv0_u x
        rw [sum_congr rfl fun x _ => ht x, hsum_delta]
      have h2 : inner ℝ v0 (∑ x : Fin 157, u x) = 247 := by rw [real_inner_comm]; exact h1
      have h3 : inner ℝ (∑ x : Fin 157, u x) (∑ y : Fin 157, u y) = 3211 := by
        rw [sum_inner]
        have hx : ∀ x : Fin 157, inner ℝ (u x) (∑ y : Fin 157, u y) = 13 * delta x := by
          intro x
          rw [inner_sum]
          have hsplit : ∑ y : Fin 157, inner ℝ (u x) (u y) =
              inner ℝ (u x) (u x) + ∑ y ∈ univ.erase x, inner ℝ (u x) (u y) :=
            (add_sum_erase univ (fun y => inner ℝ (u x) (u y)) (mem_univ x)).symm
          rw [hsplit, hGram_diag]
          have hoff : ∑ y ∈ univ.erase x, inner ℝ (u x) (u y) =
              ((univ.filter (fun y : Fin 157 => y ≠ x ∧ ∀ L ∈ S, x ∈ L → y ∉ L)).card : ℝ) := by
            have h1' : ∀ y ∈ univ.erase x, inner ℝ (u x) (u y) =
                if (∀ L ∈ S, x ∈ L → y ∉ L) then 1 else 0 := fun y hy =>
              hGram_off x y (Ne.symm (mem_erase.mp hy).1)
            have hfeq : (univ.erase x).filter (fun y => ∀ L ∈ S, x ∈ L → y ∉ L) =
                univ.filter (fun y : Fin 157 => y ≠ x ∧ ∀ L ∈ S, x ∈ L → y ∉ L) := by
              ext y; simp [mem_erase]
            rw [sum_congr rfl h1', sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul,
              mul_one, hfeq]
          rw [hoff, holes_card S hsize hmeet x]
          simp only [delta, Nat.cast_mul, Nat.cast_ofNat]
          ring
        rw [sum_congr rfl fun x _ => hx x, ← mul_sum, hsum_delta]
        norm_num
      have h13_1 : inner ℝ (∑ x : Fin 157, u x) ((13 : ℝ) • v0) = 13 * 247 := by
        rw [inner_smul_right, h1]
      have h13_2 : inner ℝ ((13 : ℝ) • v0) (∑ x : Fin 157, u x) = 13 * 247 := by
        rw [inner_smul_left, conj_trivial, h2]
      have h13_v : inner ℝ ((13 : ℝ) • v0) ((13 : ℝ) • v0) = 169 * 19 := by
        rw [inner_smul_left, inner_smul_right, conj_trivial, hv0_sq]; norm_num
      rw [inner_sub_left, inner_sub_right, inner_sub_right, h3, h13_1, h13_2, h13_v]
      norm_num
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hsub_zero)
  -- Tight Frame Identity on V
  have htight : ∀ w ∈ V, ∀ w' ∈ V,
      ∑ x : Fin 157, inner ℝ w (u x) * inner ℝ w' (u x) =
        12 * inner ℝ w w' + inner ℝ w v0 * inner ℝ w' v0 := by
    intro w hw w' hw'
    have hwu : ∀ z ∈ V, ∀ x : Fin 157,
        inner ℝ z (u x) = Real.sqrt 12 * (Pi_perp z).ofLp x +
          (inner ℝ z v0 / 19) * delta x := by
      intro z hz x
      have h1 : inner ℝ z (Pi_perp (eb x)) = (Pi_perp z).ofLp x := by
        rw [← hinner_eb (Pi_perp z) x]
        simp only [Pi_perp, inner_sub_right, inner_sub_left, inner_smul_right, inner_smul_left,
          conj_trivial]
        rw [hPi_symm z (eb x), real_inner_comm yhat z]
        ring
      have h2 : inner ℝ z yhat = inner ℝ z v0 / Real.sqrt 19 := by
        simp only [v0, inner_smul_right]
        have hne : Real.sqrt 19 ≠ 0 := by positivity
        field_simp
      simp only [u, inner_add_right, inner_smul_right, h1, h2]
      have h19 : Real.sqrt 19 ^ 2 = 19 := Real.sq_sqrt (by norm_num)
      have hne : Real.sqrt 19 ≠ 0 := by positivity
      field_simp
      rw [h19]; ring
    have hPip_delta : ∀ z ∈ V, ∑ x : Fin 157, (Pi_perp z).ofLp x * delta x = 0 := by
      intro z hz
      have hzp : Pi_perp z ∈ V := hPip_V z
      have hAw : ∀ L ∈ S, ∑ q ∈ L, (Pi_perp z).ofLp q = 0 := fun L hL => by
        have h0 := congrFun hzp ⟨L, hL⟩; simpa [A] using h0
      have hr0 : ∑ x : Fin 157, (Pi_perp z).ofLp x * r x = 0 := by
        have h1 : ∀ x : Fin 157, (Pi_perp z).ofLp x * r x =
            ∑ L ∈ S, if x ∈ L then (Pi_perp z).ofLp x else 0 := by
          intro x
          simp only [r, card_filter, Nat.cast_sum, mul_sum]
          exact sum_congr rfl fun L _ => by split_ifs <;> simp
        simp_rw [h1]; rw [sum_comm]
        exact sum_eq_zero fun L hL => by
          rw [← sum_filter, filter_mem_eq_inter, univ_inter]; exact hAw L hL
      have hy0_0 : inner ℝ (Pi_perp z) y0 = 0 := by
        have h := hPip_orth z
        simp only [yhat, inner_smul_right] at h
        have hne : c_y ≠ 0 := by simp only [c_y]; positivity
        exact (mul_eq_zero.mp h).resolve_left hne
      have h1_0 : ∑ x : Fin 157, (Pi_perp z).ofLp x = 0 := by
        rw [hinner_eq] at hy0_0
        have hexp : ∀ x : Fin 157, (Pi_perp z).ofLp x * y0.ofLp x =
            (Pi_perp z).ofLp x - (13 / 150 : ℝ) * ((Pi_perp z).ofLp x * r x) := fun x => by
          simp only [y0]; ring
        simp_rw [hexp, sum_sub_distrib, ← mul_sum, hr0] at hy0_0
        linarith
      have hterm : ∀ x : Fin 157, (Pi_perp z).ofLp x * delta x =
          13 * (Pi_perp z).ofLp x - (Pi_perp z).ofLp x * r x := fun x => by
        rw [hdelta_eq x]; ring
      simp_rw [hterm, sum_sub_distrib, ← mul_sum, h1_0, hr0]
      norm_num
    have hdelta_sq : ∑ x : Fin 157, delta x * delta x = 589 := by
      have h := sum_delta_sq_eq S hcard hsize hmeet
      have hz : ((∑ x : Fin 157, (13 - (S.filter (x ∈ ·)).card) ^ 2 : ℕ) : ℝ) = ((589 : ℕ) : ℝ) := by
        exact_mod_cast h
      simp only [Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat] at hz
      have hsq : ∀ x : Fin 157, delta x * delta x = delta x ^ 2 := fun x => (sq (delta x)).symm
      simp_rw [hsq]
      exact hz
    have hPip_inner : inner ℝ (Pi_perp w) (Pi_perp w') =
        inner ℝ w w' - inner ℝ w v0 * inner ℝ w' v0 / 19 := by
      have h1 : inner ℝ (Pi_perp w) (Pi_perp w') = inner ℝ (Pi_perp w) (Pi w') := by
        simp only [Pi_perp, inner_sub_right, inner_smul_right, hPip_orth w, mul_zero, sub_zero]
      rw [h1, hPi_fix w' hw']
      simp only [Pi_perp, inner_sub_left, inner_smul_left, conj_trivial, hPi_fix w hw]
      have h2 : ∀ z, inner ℝ yhat z = inner ℝ z v0 / Real.sqrt 19 := fun z => by
        rw [real_inner_comm]
        simp only [v0, inner_smul_right]
        have hne : Real.sqrt 19 ≠ 0 := by positivity
        field_simp
      rw [h2 w, h2 w']
      have h19 : Real.sqrt 19 ^ 2 = 19 := Real.sq_sqrt (by norm_num)
      have hne : Real.sqrt 19 ≠ 0 := by positivity
      field_simp
      rw [h19]; ring
    have hterm : ∀ x : Fin 157, inner ℝ w (u x) * inner ℝ w' (u x) =
        12 * ((Pi_perp w).ofLp x * (Pi_perp w').ofLp x) +
        (Real.sqrt 12 * (inner ℝ w' v0 / 19)) * ((Pi_perp w).ofLp x * delta x) +
        (Real.sqrt 12 * (inner ℝ w v0 / 19)) * ((Pi_perp w').ofLp x * delta x) +
        ((inner ℝ w v0 * inner ℝ w' v0) / 361) * (delta x * delta x) := by
      intro x
      rw [hwu w hw x, hwu w' hw' x]
      have h12 : Real.sqrt 12 ^ 2 = 12 := Real.sq_sqrt (by norm_num)
      calc (Real.sqrt 12 * (Pi_perp w).ofLp x + inner ℝ w v0 / 19 * delta x) *
            (Real.sqrt 12 * (Pi_perp w').ofLp x + inner ℝ w' v0 / 19 * delta x)
          = Real.sqrt 12 ^ 2 * ((Pi_perp w).ofLp x * (Pi_perp w').ofLp x) +
            (Real.sqrt 12 * (inner ℝ w' v0 / 19)) * ((Pi_perp w).ofLp x * delta x) +
            (Real.sqrt 12 * (inner ℝ w v0 / 19)) * ((Pi_perp w').ofLp x * delta x) +
            ((inner ℝ w v0 * inner ℝ w' v0) / 361) * (delta x * delta x) := by ring
        _ = _ := by rw [h12]
    simp_rw [hterm, sum_add_distrib, ← mul_sum, hPip_delta w hw, hPip_delta w' hw', hdelta_sq]
    rw [← hinner_eq (Pi_perp w) (Pi_perp w'), hPip_inner]
    ring
  exact ⟨V, u, v0, hfinrank_V, hu_V, hv0_V, hGram_diag, hGram_off, hsum_L_u, hsum_all_u,
    hv0_u, hv0_sq, htight⟩

lemma new_block_of_unit_int (S : Finset (Finset (Fin 157)))
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
    (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (v0 : EuclideanSpace ℝ (Fin 157))
    (hsum_L : ∀ L ∈ S, ∑ x ∈ L, u x = v0)
    (hsum_all : ∑ x : Fin 157, u x = (13 : ℝ) • v0)
    (htight : ∀ w ∈ V, ∀ w' ∈ V,
      ∑ x : Fin 157, inner ℝ w (u x) * inner ℝ w' (u x) =
        12 * inner ℝ w w' + inner ℝ w v0 * inner ℝ w' v0)
    (w : EuclideanSpace ℝ (Fin 157)) (hwV : w ∈ V)
    (hw_norm : inner ℝ w w = 1) (hw_v0 : inner ℝ w v0 = 1)
    (hw_int : ∀ x : Fin 157, ∃ k : ℤ, inner ℝ w (u x) = (k : ℝ)) :
    ∃ N : Finset (Fin 157), N.card = 13 ∧ ∀ L ∈ S, (N ∩ L).card = 1 := by
  classical
  have hsum1 : ∑ x : Fin 157, inner ℝ w (u x) = 13 := by
    rw [← inner_sum, hsum_all, inner_smul_right, hw_v0]; norm_num
  have hsum2 : ∑ x : Fin 157, inner ℝ w (u x) * inner ℝ w (u x) = 13 := by
    rw [htight w hwV w hwV, hw_norm, hw_v0]; norm_num
  have hzero : ∑ x : Fin 157, inner ℝ w (u x) * (inner ℝ w (u x) - 1) = 0 := by
    have h : ∀ x : Fin 157, inner ℝ w (u x) * (inner ℝ w (u x) - 1) =
        inner ℝ w (u x) * inner ℝ w (u x) - inner ℝ w (u x) := fun _ => by ring
    simp_rw [h, sum_sub_distrib, hsum2, hsum1]; norm_num
  have hnn : ∀ x ∈ (univ : Finset (Fin 157)), 0 ≤ inner ℝ w (u x) * (inner ℝ w (u x) - 1) := by
    intro x _
    obtain ⟨k, hk⟩ := hw_int x
    rw [hk]
    have hkz : (0 : ℤ) ≤ k * (k - 1) := by
      rcases le_or_gt k 0 with h | h
      · nlinarith
      · nlinarith
    exact_mod_cast hkz
  have h01 : ∀ x : Fin 157, inner ℝ w (u x) = 0 ∨ inner ℝ w (u x) = 1 := by
    intro x
    have hx := (sum_eq_zero_iff_of_nonneg hnn).mp hzero x (mem_univ x)
    rcases mul_eq_zero.mp hx with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  let N : Finset (Fin 157) := univ.filter (fun x => inner ℝ w (u x) = 1)
  have hind : ∀ x : Fin 157, inner ℝ w (u x) = if x ∈ N then 1 else 0 := by
    intro x
    rcases h01 x with h | h
    · have : x ∉ N := by simp [N, h]
      simp [this, h]
    · have : x ∈ N := by simp [N, h]
      simp [this, h]
  refine ⟨N, ?_, ?_⟩
  · have hN : (N.card : ℝ) = 13 := by
      rw [← hsum1]
      simp_rw [hind, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hN
  · intro L hL
    have hNL : ((N ∩ L).card : ℝ) = 1 := by
      have h1 : ∑ x ∈ L, inner ℝ w (u x) = 1 := by
        rw [← inner_sum, hsum_L L hL, hw_v0]
      rw [← h1]
      simp_rw [hind, ← sum_filter]
      have heq : L.filter (· ∈ N) = N ∩ L := by ext x; simp [and_comm]
      rw [heq, sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hNL

end EuclideanFrame

section RootGraphAndRank

lemma root_graph_connected
    (S : Finset (Finset (Fin 157))) (hcard : S.card = 138)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (hno12 : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
    (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (v0 : EuclideanSpace ℝ (Fin 157))
    (huV : ∀ x, u x ∈ V)
    (hdiag : ∀ x, inner ℝ (u x) (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (hoff : ∀ x y, x ≠ y → inner ℝ (u x) (u y) = if (∀ L ∈ S, x ∈ L → y ∉ L) then 1 else 0)
    (hv0_u : ∀ x, inner ℝ v0 (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (htight : ∀ w ∈ V, ∀ w' ∈ V,
      ∑ x : Fin 157, inner ℝ w (u x) * inner ℝ w' (u x) =
        12 * inner ℝ w w' + inner ℝ w v0 * inner ℝ w' v0)
    (A B : Finset (Fin 157))
    (hR : A ∪ B = univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11))
    (hdisj : Disjoint A B)
    (horth : ∀ a ∈ A, ∀ b ∈ B, inner ℝ (u a) (u b) = 0)
    (hAne : A.Nonempty) (hBne : B.Nonempty) : False := by
  classical
  let R := univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)
  have hR' : A ∪ B = R := hR
  let X := univ.filter (fun x : Fin 157 => 3 ≤ 13 - (S.filter (x ∈ ·)).card)
  let sA : EuclideanSpace ℝ (Fin 157) := ∑ a ∈ A, u a
  let sB : EuclideanSpace ℝ (Fin 157) := ∑ b ∈ B, u b
  have hsAV : sA ∈ V := V.sum_mem fun a _ => huV a
  have hsBV : sB ∈ V := V.sum_mem fun b _ => huV b
  have hsAsB : inner ℝ sA sB = 0 := by
    simp only [sA, sB]
    rw [sum_inner]
    exact sum_eq_zero fun a ha => by rw [inner_sum]; exact sum_eq_zero fun b hb => horth a ha b hb
  have hAv0 : inner ℝ sA v0 = 2 * (A.card : ℝ) := by
    simp only [sA, sum_inner]
    have h2 : ∀ a ∈ A, inner ℝ (u a) v0 = 2 := fun a ha => by
      have haR : a ∈ R := hR' ▸ mem_union_left B ha
      rw [real_inner_comm, hv0_u, (mem_filter.mp haR).2]; norm_num
    rw [sum_congr rfl h2, sum_const, nsmul_eq_mul, mul_comm]
  have hBv0 : inner ℝ sB v0 = 2 * (B.card : ℝ) := by
    simp only [sB, sum_inner]
    have h2 : ∀ b ∈ B, inner ℝ (u b) v0 = 2 := fun b hb => by
      have hbR : b ∈ R := hR' ▸ mem_union_right A hb
      rw [real_inner_comm, hv0_u, (mem_filter.mp hbR).2]; norm_num
    rw [sum_congr rfl h2, sum_const, nsmul_eq_mul, mul_comm]
  have hu_zero : ∀ x : Fin 157, (S.filter (x ∈ ·)).card = 13 → u x = 0 := fun x hx => by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [hdiag x, hx]; norm_num
  have hA_on_B : ∀ b ∈ B, inner ℝ sA (u b) = 0 := fun b hb => by
    simp only [sA, sum_inner]
    exact sum_eq_zero fun a ha => horth a ha b hb
  have hB_on_A : ∀ a ∈ A, inner ℝ sB (u a) = 0 := fun a ha => by
    simp only [sB, sum_inner]
    exact sum_eq_zero fun b hb => by rw [real_inner_comm]; exact horth a ha b hb
  -- Cross term: ∑ x ∈ X, ⟪sA, u x⟫ * ⟪sB, u x⟫ = 4 * |A| * |B|
  have hcross : ∑ x ∈ X, inner ℝ sA (u x) * inner ℝ sB (u x) = 4 * (A.card : ℝ) * (B.card : ℝ) := by
    have htot := htight sA hsAV sB hsBV
    rw [hsAsB, hAv0, hBv0] at htot
    have hsub : ∑ x : Fin 157, inner ℝ sA (u x) * inner ℝ sB (u x) =
        ∑ x ∈ X, inner ℝ sA (u x) * inner ℝ sB (u x) := by
      rw [← sum_subset (subset_univ X)]
      intro x _ hxX
      have hle := deg_le_13 S hsize hmeet x
      have hne12 := hno12 x
      simp only [X, mem_filter, mem_univ, true_and, not_le] at hxX
      by_cases h13 : (S.filter (x ∈ ·)).card = 13
      · rw [hu_zero x h13, inner_zero_right, zero_mul]
      · have hxR : x ∈ R := by simp [R]; omega
        rw [← hR'] at hxR
        rcases mem_union.mp hxR with hxA | hxB
        · rw [hB_on_A x hxA, mul_zero]
        · rw [hA_on_B x hxB, zero_mul]
    rw [← hsub, htot]; ring
  -- Diagonal bound for A (and symmetrically for B)
  have hdiag_bound : ∀ (C D : Finset (Fin 157)),
      C ∪ D = R → Disjoint C D → (∀ c ∈ C, ∀ d ∈ D, inner ℝ (u c) (u d) = 0) →
      C.Nonempty →
      ∑ x ∈ X, inner ℝ (∑ c ∈ C, u c) (u x) ^ 2 < 4 * (C.card : ℝ) ^ 2 := by
    intro C D hCD hCDd hCDo hCne
    let sC : EuclideanSpace ℝ (Fin 157) := ∑ c ∈ C, u c
    have hsCV : sC ∈ V := V.sum_mem fun c _ => huV c
    have hCv0 : inner ℝ sC v0 = 2 * (C.card : ℝ) := by
      simp only [sC, sum_inner]
      have h2 : ∀ c ∈ C, inner ℝ (u c) v0 = 2 := fun c hc => by
        have hcR : c ∈ R := hCD ▸ mem_union_left D hc
        rw [real_inner_comm, hv0_u, (mem_filter.mp hcR).2]; norm_num
      rw [sum_congr rfl h2, sum_const, nsmul_eq_mul, mul_comm]
    have hC_on_D : ∀ d ∈ D, inner ℝ sC (u d) = 0 := fun d hd => by
      simp only [sC, sum_inner]
      exact sum_eq_zero fun c hc => hCDo c hc d hd
    have htot := htight sC hsCV sC hsCV
    rw [hCv0] at htot
    have hpart : ∑ x : Fin 157, inner ℝ sC (u x) * inner ℝ sC (u x) =
        (∑ c ∈ C, inner ℝ sC (u c) ^ 2) + ∑ x ∈ X, inner ℝ sC (u x) ^ 2 := by
      have hCX : Disjoint C X := disjoint_left.mpr fun c hc hcX => by
        have hcR : c ∈ R := hCD ▸ mem_union_left D hc
        have h11 : (S.filter (c ∈ ·)).card = 11 := (mem_filter.mp hcR).2
        have h3 : 3 ≤ 13 - (S.filter (c ∈ ·)).card := (mem_filter.mp hcX).2
        omega
      rw [← sum_union hCX, ← sum_subset (subset_univ (C ∪ X))]
      · exact sum_congr rfl fun _ _ => by ring
      · intro x _ hx
        have hle := deg_le_13 S hsize hmeet x
        have hne12 := hno12 x
        simp only [mem_union, not_or] at hx
        have hxX : x ∉ X := hx.2
        simp only [X, mem_filter, mem_univ, true_and, not_le] at hxX
        by_cases h13 : (S.filter (x ∈ ·)).card = 13
        · rw [hu_zero x h13, inner_zero_right, zero_mul]
        · have hxR : x ∈ R := by simp [R]; omega
          rw [← hCD] at hxR
          have hxD : x ∈ D := (mem_union.mp hxR).resolve_left hx.1
          rw [hC_on_D x hxD, zero_mul]
    have hsC_sq : inner ℝ sC sC = ∑ c ∈ C, inner ℝ sC (u c) := by
      simp only [sC, inner_sum]
    have hge16 : ∀ c ∈ C, (16 : ℝ) ≤ inner ℝ sC (u c) := by
      intro c hc
      have hcR : c ∈ R := hCD ▸ mem_union_left D hc
      have hc11 : (S.filter (c ∈ ·)).card = 11 := (mem_filter.mp hcR).2
      have hdeg := root_deg_ge_14 S hcard hsize hmeet hno12 hc11
      have hnb_sub : univ.filter (fun s : Fin 157 => (S.filter (s ∈ ·)).card = 11 ∧ s ≠ c ∧
          ∀ L ∈ S, c ∈ L → s ∉ L) ⊆ C.erase c := by
        intro s hs
        obtain ⟨hs11, hsc, hno⟩ := (mem_filter.mp hs).2
        have hsR : s ∈ R := mem_filter.mpr ⟨mem_univ _, hs11⟩
        rw [← hCD] at hsR
        have hsC : s ∈ C := by
          rcases mem_union.mp hsR with hsC | hsD
          · exact hsC
          · exfalso
            have h0 := hCDo c hc s hsD
            rw [hoff c s hsc.symm, if_pos hno] at h0
            norm_num at h0
        exact mem_erase.mpr ⟨hsc, hsC⟩
      have hsum_c : inner ℝ sC (u c) = 2 + ∑ a ∈ C.erase c, inner ℝ (u a) (u c) := by
        simp only [sC, sum_inner]
        rw [← add_sum_erase C (fun a => inner ℝ (u a) (u c)) hc, hdiag c, hc11]
        norm_num
      rw [hsum_c]
      have h14 : (14 : ℝ) ≤ ∑ a ∈ C.erase c, inner ℝ (u a) (u c) := by
        have hnn : ∀ a ∈ C.erase c, (0 : ℝ) ≤ inner ℝ (u a) (u c) := fun a ha => by
          rw [hoff a c (mem_erase.mp ha).1]; split_ifs <;> norm_num
        have hones : ∀ a ∈ univ.filter (fun s : Fin 157 => (S.filter (s ∈ ·)).card = 11 ∧ s ≠ c ∧
            ∀ L ∈ S, c ∈ L → s ∉ L), inner ℝ (u a) (u c) = 1 := fun a ha => by
          obtain ⟨_, hac, hno⟩ := (mem_filter.mp ha).2
          rw [real_inner_comm, hoff c a hac.symm, if_pos hno]
        calc (14 : ℝ) ≤ ((univ.filter (fun s : Fin 157 => (S.filter (s ∈ ·)).card = 11 ∧ s ≠ c ∧
              ∀ L ∈ S, c ∈ L → s ∉ L)).card : ℝ) := by exact_mod_cast hdeg
          _ = ∑ a ∈ univ.filter (fun s : Fin 157 => (S.filter (s ∈ ·)).card = 11 ∧ s ≠ c ∧
              ∀ L ∈ S, c ∈ L → s ∉ L), inner ℝ (u a) (u c) := by
              rw [sum_congr rfl hones, sum_const, nsmul_eq_mul, mul_one]
          _ ≤ ∑ a ∈ C.erase c, inner ℝ (u a) (u c) := sum_le_sum_of_subset_of_nonneg hnb_sub
              fun a ha _ => hnn a ha
      linarith
    have hdiff_pos : 0 < ∑ c ∈ C, (inner ℝ sC (u c) ^ 2 - 12 * inner ℝ sC (u c)) := by
      apply sum_pos (fun c hc => by have := hge16 c hc; nlinarith) hCne
    rw [sum_sub_distrib, ← mul_sum, ← hsC_sq] at hdiff_pos
    rw [hpart] at htot
    linarith
  have hA_lt := hdiag_bound A B hR' hdisj horth hAne
  have hB_lt := hdiag_bound B A (by rw [union_comm]; exact hR') hdisj.symm
    (fun b hb a ha => by rw [real_inner_comm]; exact horth a ha b hb) hBne
  have hCS : (∑ x ∈ X, inner ℝ sA (u x) * inner ℝ sB (u x)) ^ 2 ≤
      (∑ x ∈ X, inner ℝ sA (u x) ^ 2) * (∑ x ∈ X, inner ℝ sB (u x) ^ 2) :=
    sum_mul_sq_le_sq_mul_sq X (fun x => inner ℝ sA (u x)) (fun x => inner ℝ sB (u x))
  rw [hcross] at hCS
  have hA_nn : 0 ≤ ∑ x ∈ X, inner ℝ sA (u x) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hB_nn : 0 ≤ ∑ x ∈ X, inner ℝ sB (u x) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hAne.card_pos
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast hBne.card_pos
  nlinarith

lemma two_distance_rank_ge_12
    (R : Finset (Fin 157)) (hR78 : 78 ≤ R.card)
    (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (hdiag : ∀ r ∈ R, inner ℝ (u r) (u r) = 2)
    (hoff : ∀ r ∈ R, ∀ s ∈ R, r ≠ s → inner ℝ (u r) (u s) = 0 ∨ inner ℝ (u r) (u s) = 1) :
    12 ≤ Module.finrank ℝ (Submodule.span ℝ (u '' (R : Set (Fin 157)))) := by
  classical
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin 157)) :=
    Submodule.span ℝ (u '' (R : Set (Fin 157)))
  let k := Module.finrank ℝ W
  by_contra hk
  push Not at hk
  let b : OrthonormalBasis (Fin k) ℝ W := stdOrthonormalBasis ℝ W
  let c : {r // r ∈ R} → Fin k → ℝ := fun r i =>
    inner ℝ (b i : EuclideanSpace ℝ (Fin 157)) (u r.1)
  have hc_dot : ∀ r s : {r // r ∈ R},
      ∑ i : Fin k, c r i * c s i = inner ℝ (u r.1) (u s.1) := by
    intro r s
    have hrW : u r.1 ∈ W := Submodule.subset_span ⟨r.1, r.2, rfl⟩
    have hsW : u s.1 ∈ W := Submodule.subset_span ⟨s.1, s.2, rfl⟩
    let vr : W := ⟨u r.1, hrW⟩
    let vs : W := ⟨u s.1, hsW⟩
    have h1 := b.sum_inner_mul_inner vr vs
    have h2 : ∀ i : Fin k, inner ℝ vr (b i) * inner ℝ (b i) vs = c r i * c s i := fun i => by
      simp only [c, vr, vs, Submodule.coe_inner, real_inner_comm (u r.1)]
    simp_rw [h2] at h1
    simpa [vr, vs, Submodule.coe_inner] using h1
  let Idx := {p : Fin k × Fin k // p.1 ≤ p.2} ⊕ Fin k
  let Φ : {r // r ∈ R} → (Idx → ℝ) := fun r idx =>
    match idx with
    | Sum.inl ⟨(i, j), _⟩ => if i = j then c r i ^ 2 else 2 * c r i * c r j
    | Sum.inr i => - c r i
  let Ψ : {r // r ∈ R} → (Idx → ℝ) := fun s idx =>
    match idx with
    | Sum.inl ⟨(i, j), _⟩ => c s i * c s j
    | Sum.inr i => c s i
  have hΦΨ : ∀ r s : {r // r ∈ R},
      ∑ idx : Idx, Φ r idx * Ψ s idx =
        inner ℝ (u r.1) (u s.1) ^ 2 - inner ℝ (u r.1) (u s.1) := by
    intro r s
    rw [Fintype.sum_sum_type]
    have hlin : ∑ i : Fin k, Φ r (Sum.inr i) * Ψ s (Sum.inr i) = - inner ℝ (u r.1) (u s.1) := by
      simp only [Φ, Ψ, neg_mul, sum_neg_distrib, hc_dot]
    have hquad : ∑ p : {p : Fin k × Fin k // p.1 ≤ p.2},
        Φ r (Sum.inl p) * Ψ s (Sum.inl p) = inner ℝ (u r.1) (u s.1) ^ 2 := by
      have hsq : inner ℝ (u r.1) (u s.1) ^ 2 =
          ∑ i : Fin k, ∑ j : Fin k, (c r i * c s i) * (c r j * c s j) := by
        rw [← hc_dot r s, sq, sum_mul_sum]
      rw [hsq]
      let f : Fin k × Fin k → ℝ := fun p => (c r p.1 * c s p.1) * (c r p.2 * c s p.2)
      have hsymm : ∀ i j, f (i, j) = f (j, i) := fun i j => by simp only [f]; ring
      rw [← Fintype.sum_prod_type']
      have hsplit : ∑ p : Fin k × Fin k, f p =
          (∑ p ∈ univ.filter (fun p : Fin k × Fin k => p.1 = p.2), f p) +
          (∑ p ∈ univ.filter (fun p : Fin k × Fin k => p.1 < p.2), f p) +
          (∑ p ∈ univ.filter (fun p : Fin k × Fin k => p.2 < p.1), f p) := by
        have h1 := (sum_filter_add_sum_filter_not (univ : Finset (Fin k × Fin k))
          (fun p => p.1 = p.2) f).symm
        rw [h1]
        have h2 := (sum_filter_add_sum_filter_not (univ.filter (fun p : Fin k × Fin k => p.1 ≠ p.2))
          (fun p => p.1 < p.2) f).symm
        rw [h2, ← add_assoc]
        congr 1
        · congr 1
          apply sum_congr _ (fun _ _ => rfl)
          ext ⟨i, j⟩; simp only [mem_filter, mem_univ, true_and]; omega
        · apply sum_congr _ (fun _ _ => rfl)
          ext ⟨i, j⟩; simp only [mem_filter, mem_univ, true_and, not_lt]; omega
      have hgt : ∑ p ∈ univ.filter (fun p : Fin k × Fin k => p.2 < p.1), f p =
          ∑ p ∈ univ.filter (fun p : Fin k × Fin k => p.1 < p.2), f p := by
        apply Finset.sum_bij (fun p _ => (p.2, p.1))
        · intro ⟨i, j⟩ hp; simp only [mem_filter, mem_univ, true_and] at hp ⊢; exact hp
        · intro ⟨i1, j1⟩ _ ⟨i2, j2⟩ _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
        · intro ⟨i, j⟩ hp; exact ⟨(j, i), by simpa using hp, rfl⟩
        · intro ⟨i, j⟩ _; exact hsymm i j
      rw [hsplit, hgt]
      have hle_sum : ∑ p : {p : Fin k × Fin k // p.1 ≤ p.2}, Φ r (Sum.inl p) * Ψ s (Sum.inl p) =
          ∑ p ∈ univ.filter (fun p : Fin k × Fin k => p.1 ≤ p.2),
            if p.1 = p.2 then f p else 2 * f p := by
        apply Finset.sum_bij (fun p _ => p.1)
        · intro p _; exact mem_filter.mpr ⟨mem_univ _, p.2⟩
        · intro p1 _ p2 _ h; exact Subtype.ext h
        · intro p hp; exact ⟨⟨p, (mem_filter.mp hp).2⟩, mem_univ _, rfl⟩
        · rintro ⟨⟨i, j⟩, hij⟩ _
          simp only [Φ, Ψ, f]
          by_cases h : i = j
          · subst h; simp; ring
          · simp [h]; ring
      rw [hle_sum]
      have hle_split : ∑ p ∈ univ.filter (fun p : Fin k × Fin k => p.1 ≤ p.2),
          (if p.1 = p.2 then f p else 2 * f p) =
          (∑ p ∈ univ.filter (fun p : Fin k × Fin k => p.1 = p.2), f p) +
          ∑ p ∈ univ.filter (fun p : Fin k × Fin k => p.1 < p.2), 2 * f p := by
        rw [← sum_filter_add_sum_filter_not (univ.filter (fun p : Fin k × Fin k => p.1 ≤ p.2))
          (fun p => p.1 = p.2)]
        congr 1
        · apply sum_congr
          · ext ⟨i, j⟩; simp only [mem_filter, mem_univ, true_and]; omega
          · intro p hp; simp [(mem_filter.mp hp).2]
        · apply sum_congr
          · ext ⟨i, j⟩; simp only [mem_filter, mem_univ, true_and]; omega
          · intro p hp; simp [ne_of_lt (mem_filter.mp hp).2]
      rw [hle_split, ← mul_sum]
      ring
    rw [hquad, hlin]; ring
  have hlin_ind : LinearIndependent ℝ Φ := by
    rw [Fintype.linearIndependent_iff]
    intro g hg s
    have h0 : ∑ idx : Idx, (∑ r : {r // r ∈ R}, g r * Φ r idx) * Ψ s idx = 0 := by
      apply sum_eq_zero; intro idx _
      have hidx := congrFun hg idx
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hidx
      rw [hidx, zero_mul]
    have h1 : ∑ idx : Idx, (∑ r : {r // r ∈ R}, g r * Φ r idx) * Ψ s idx = 2 * g s := by
      simp_rw [sum_mul]
      rw [sum_comm]
      have hr : ∀ r : {r // r ∈ R},
          ∑ idx : Idx, g r * Φ r idx * Ψ s idx = if r = s then 2 * g s else 0 := by
        intro r
        have hmul : ∑ idx : Idx, g r * Φ r idx * Ψ s idx =
            g r * ∑ idx : Idx, Φ r idx * Ψ s idx := by
          rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
        rw [hmul, hΦΨ r s]
        by_cases hrs : r = s
        · subst hrs; rw [if_pos rfl, hdiag r.1 r.2]; ring
        · rw [if_neg hrs]
          rcases hoff r.1 r.2 s.1 s.2 (fun h => hrs (Subtype.ext h)) with h | h <;>
            simp [h]
      simp_rw [hr, sum_ite_eq', mem_univ, if_true]
    linarith
  have hle_card : Fintype.card {r // r ∈ R} ≤ Fintype.card Idx := by
    have h := hlin_ind.fintype_card_le_finrank
    rwa [Module.finrank_pi] at h
  have hIdx_card : Fintype.card Idx ≤ 77 := by
    have hpair : Fintype.card {p : Fin k × Fin k // p.1 ≤ p.2} ≤ k * (k + 1) / 2 := by
      have h2 : 2 * Fintype.card {p : Fin k × Fin k // p.1 ≤ p.2} = k * (k + 1) := by
        have hlt_eq : (univ.filter (fun p : Fin k × Fin k => p.1 < p.2)).card =
            (univ.filter (fun p : Fin k × Fin k => p.2 < p.1)).card := by
          apply Finset.card_bij (fun p _ => (p.2, p.1))
          · intro ⟨i, j⟩ hp; simpa using hp
          · intro ⟨i1, j1⟩ _ ⟨i2, j2⟩ _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
          · intro ⟨i, j⟩ hp; exact ⟨(j, i), by simpa using hp, rfl⟩
        have heq_card : (univ.filter (fun p : Fin k × Fin k => p.1 = p.2)).card = k := by
          have : univ.filter (fun p : Fin k × Fin k => p.1 = p.2) =
              univ.image (fun i : Fin k => (i, i)) := by
            ext ⟨i, j⟩; simp [eq_comm]
          rw [this, card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), card_univ,
            Fintype.card_fin]
        have hle_eq : (univ.filter (fun p : Fin k × Fin k => p.1 ≤ p.2)).card =
            (univ.filter (fun p : Fin k × Fin k => p.1 = p.2)).card +
            (univ.filter (fun p : Fin k × Fin k => p.1 < p.2)).card := by
          rw [← card_union_of_disjoint]
          · congr 1; ext ⟨i, j⟩; simp only [mem_union, mem_filter, mem_univ, true_and]; omega
          · exact disjoint_left.mpr fun ⟨i, j⟩ h1 h2 => by
              simp only [mem_filter, mem_univ, true_and] at h1 h2; omega
        have htot_prod : (univ.filter (fun p : Fin k × Fin k => p.1 = p.2)).card +
            (univ.filter (fun p : Fin k × Fin k => p.1 < p.2)).card +
            (univ.filter (fun p : Fin k × Fin k => p.2 < p.1)).card = k * k := by
          have hdisj1 : Disjoint (univ.filter (fun p : Fin k × Fin k => p.1 = p.2))
              (univ.filter (fun p : Fin k × Fin k => p.1 < p.2)) :=
            disjoint_left.mpr fun ⟨i, j⟩ h1 h2 => by
              simp only [mem_filter, mem_univ, true_and] at h1 h2; omega
          have hdisj2 : Disjoint ((univ.filter (fun p : Fin k × Fin k => p.1 = p.2)) ∪
              (univ.filter (fun p : Fin k × Fin k => p.1 < p.2)))
              (univ.filter (fun p : Fin k × Fin k => p.2 < p.1)) :=
            disjoint_left.mpr fun ⟨i, j⟩ h1 h2 => by
              simp only [mem_union, mem_filter, mem_univ, true_and] at h1 h2; omega
          have hunion : (univ.filter (fun p : Fin k × Fin k => p.1 = p.2)) ∪
              (univ.filter (fun p : Fin k × Fin k => p.1 < p.2)) ∪
              (univ.filter (fun p : Fin k × Fin k => p.2 < p.1)) = univ := by
            ext ⟨i, j⟩; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]; omega
          have hc := congrArg Finset.card hunion
          rw [card_union_of_disjoint hdisj2, card_union_of_disjoint hdisj1, card_univ,
            Fintype.card_prod, Fintype.card_fin] at hc
          exact hc
        have hkk : k * (k + 1) = k * k + k := by ring
        rw [Fintype.card_subtype]
        omega
      omega
    rw [Fintype.card_sum, Fintype.card_fin]
    have hk11 : k ≤ 11 := by
      change Module.finrank ℝ (Submodule.span ℝ (u '' (R : Set (Fin 157)))) ≤ 11
      omega
    have hmul : k * (k + 1) ≤ 11 * 12 := Nat.mul_le_mul hk11 (by omega)
    omega
  rw [Fintype.card_coe] at hle_card
  omega

lemma card_common_holes_roots
    (S : Finset (Finset (Fin 157)))
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
    (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (v0 : EuclideanSpace ℝ (Fin 157))
    (huV : ∀ x, u x ∈ V)
    (hdiag : ∀ x, inner ℝ (u x) (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (hoff : ∀ x y, x ≠ y → inner ℝ (u x) (u y) = if (∀ L ∈ S, x ∈ L → y ∉ L) then 1 else 0)
    (hv0_u : ∀ x, inner ℝ v0 (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (htight : ∀ w ∈ V, ∀ w' ∈ V,
      ∑ x : Fin 157, inner ℝ w (u x) * inner ℝ w' (u x) =
        12 * inner ℝ w w' + inner ℝ w v0 * inner ℝ w' v0)
    (r s : Fin 157)
    (hr : (S.filter (r ∈ ·)).card = 11) (hs : (S.filter (s ∈ ·)).card = 11)
    (hrs_orth : inner ℝ (u r) (u s) = 0) :
    ((univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)).filter
      (fun t => inner ℝ (u r) (u t) = 1 ∧ inner ℝ (u s) (u t) = 1)).card ≤ 4 := by
  classical
  let T := (univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)).filter
    (fun t => inner ℝ (u r) (u t) = 1 ∧ inner ℝ (u s) (u t) = 1)
  have htot := htight (u r) (huV r) (u s) (huV s)
  have hrv0 : inner ℝ (u r) v0 = 2 := by rw [real_inner_comm, hv0_u, hr]; norm_num
  have hsv0 : inner ℝ (u s) v0 = 2 := by rw [real_inner_comm, hv0_u, hs]; norm_num
  rw [hrs_orth, hrv0, hsv0] at htot
  have hnn : ∀ x : Fin 157, 0 ≤ inner ℝ (u r) (u x) * inner ℝ (u s) (u x) := by
    intro x
    have h1 : 0 ≤ inner ℝ (u r) (u x) := by
      by_cases h : r = x
      · subst h; rw [hdiag]; exact Nat.cast_nonneg _
      · rw [hoff r x h]; split_ifs <;> norm_num
    have h2 : 0 ≤ inner ℝ (u s) (u x) := by
      by_cases h : s = x
      · subst h; rw [hdiag]; exact Nat.cast_nonneg _
      · rw [hoff s x h]; split_ifs <;> norm_num
    exact mul_nonneg h1 h2
  have hle : (T.card : ℝ) ≤ 4 := by
    calc (T.card : ℝ)
        = ∑ _t ∈ T, (1 : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one]
      _ = ∑ t ∈ T, inner ℝ (u r) (u t) * inner ℝ (u s) (u t) :=
          sum_congr rfl fun t ht => by
            obtain ⟨_, h1, h2⟩ := mem_filter.mp ht
            rw [h1, h2, mul_one]
      _ ≤ ∑ x : Fin 157, inner ℝ (u r) (u x) * inner ℝ (u s) (u x) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ T) fun x _ _ => hnn x
      _ = 4 := by linarith
  exact_mod_cast hle

end RootGraphAndRank

section SimpleRootBasis

lemma exists_generic_functional
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
    (Φ : Finset (EuclideanSpace ℝ (Fin 157)))
    (hΦW : ∀ v ∈ Φ, v ∈ W) (hΦ0 : ∀ v ∈ Φ, v ≠ 0) :
    ∃ h ∈ W, ∀ v ∈ Φ, inner ℝ h v ≠ 0 := by
  classical
  let k := Module.finrank ℝ W
  let b : Module.Basis (Fin k) ℝ W := Module.finBasis ℝ W
  let Ppoly : EuclideanSpace ℝ (Fin 157) → Polynomial ℝ := fun v =>
    ∑ i : Fin k, Polynomial.C (inner ℝ (b i : EuclideanSpace ℝ (Fin 157)) v) * Polynomial.X ^ (i : ℕ)
  have hP_ne : ∀ v ∈ Φ, Ppoly v ≠ 0 := by
    intro v hv hp0
    have hcoeff : ∀ i : Fin k, inner ℝ (b i : EuclideanSpace ℝ (Fin 157)) v = 0 := by
      intro i
      have h0 : (Ppoly v).coeff (i : ℕ) = 0 := by rw [hp0]; simp
      simp only [Ppoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow] at h0
      have h1 : (∑ j : Fin k, if (i : ℕ) = (j : ℕ) then
          inner ℝ (b j : EuclideanSpace ℝ (Fin 157)) v else 0) =
          inner ℝ (b i : EuclideanSpace ℝ (Fin 157)) v := by
        have : ∀ j : Fin k, (if (i : ℕ) = (j : ℕ) then
            inner ℝ (b j : EuclideanSpace ℝ (Fin 157)) v else 0) =
            if j = i then inner ℝ (b j : EuclideanSpace ℝ (Fin 157)) v else 0 := fun j => by
          by_cases h : j = i
          · subst h; simp
          · have hne : (i : ℕ) ≠ (j : ℕ) := fun h1 => h (Fin.ext h1.symm)
            simp [h, hne]
        simp_rw [this, sum_ite_eq', mem_univ, if_true]
      rwa [h1] at h0
    have hv_span : (⟨v, hΦW v hv⟩ : W) = ∑ i : Fin k, b.repr ⟨v, hΦW v hv⟩ i • b i :=
      (b.sum_repr ⟨v, hΦW v hv⟩).symm
    have hv_eq : v = ∑ i : Fin k, b.repr ⟨v, hΦW v hv⟩ i • (b i : EuclideanSpace ℝ (Fin 157)) := by
      have hval := congrArg Subtype.val hv_span
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using hval
    have hvv : inner ℝ v v = 0 := by
      calc inner ℝ v v
          = inner ℝ (∑ i : Fin k, b.repr ⟨v, hΦW v hv⟩ i • (b i : EuclideanSpace ℝ (Fin 157))) v :=
              congrArg (fun z => inner ℝ z v) hv_eq
        _ = ∑ i : Fin k, inner ℝ (b.repr ⟨v, hΦW v hv⟩ i • (b i : EuclideanSpace ℝ (Fin 157))) v :=
              sum_inner _ _ _
        _ = 0 := sum_eq_zero fun i _ => by rw [inner_smul_left, hcoeff i, mul_zero]
    exact hΦ0 v hv (inner_self_eq_zero.mp hvv)
  let bad : Finset ℝ := Φ.biUnion fun v => (Ppoly v).roots.toFinset
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
  refine ⟨∑ i : Fin k, (t ^ (i : ℕ)) • (b i : EuclideanSpace ℝ (Fin 157)),
    W.sum_mem fun i _ => W.smul_mem _ (b i).2, ?_⟩
  intro v hv heq
  have heval : (Ppoly v).eval t = 0 := by
    simp only [Ppoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    rw [sum_inner] at heq
    have hterm : ∀ i : Fin k,
        inner ℝ (b i : EuclideanSpace ℝ (Fin 157)) v * t ^ (i : ℕ) =
        inner ℝ ((t ^ (i : ℕ)) • (b i : EuclideanSpace ℝ (Fin 157))) v := fun i => by
      rw [inner_smul_left]; simp [mul_comm]
    simp_rw [hterm]
    exact heq
  have hroot : t ∈ (Ppoly v).roots.toFinset :=
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hP_ne v hv)).mpr heval)
  exact ht (mem_biUnion.mpr ⟨v, hv, hroot⟩)

lemma exists_simple_root_basis
    (R : Finset (Fin 157)) (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (hdiag : ∀ r ∈ R, inner ℝ (u r) (u r) = 2)
    (hoff : ∀ r ∈ R, ∀ s ∈ R, r ≠ s → inner ℝ (u r) (u s) = 0 ∨ inner ℝ (u r) (u s) = 1)
    (hconn : ∀ A B : Finset (Fin 157), A ∪ B = R → Disjoint A B →
      (∀ a ∈ A, ∀ b ∈ B, inner ℝ (u a) (u b) = 0) → A.Nonempty → B.Nonempty → False) :
    ∃ (α : Fin (Module.finrank ℝ (Submodule.span ℝ (u '' (R : Set (Fin 157))))) →
        EuclideanSpace ℝ (Fin 157)),
      (∀ i, α i ∈ Submodule.span ℝ (u '' (R : Set (Fin 157)))) ∧
      (∀ i, inner ℝ (α i) (α i) = 2) ∧
      (∀ i j, i ≠ j → inner ℝ (α i) (α j) = 0 ∨ inner ℝ (α i) (α j) = -1) ∧
      LinearIndependent ℝ α ∧
      (∀ r ∈ R, ∃ c : Fin (Module.finrank ℝ (Submodule.span ℝ (u '' (R : Set (Fin 157))))) → ℤ,
        u r = ∑ i, (c i : ℝ) • α i) ∧
      (∀ A B : Finset (Fin (Module.finrank ℝ (Submodule.span ℝ (u '' (R : Set (Fin 157)))))),
        A ∪ B = univ → Disjoint A B →
        (∀ i ∈ A, ∀ j ∈ B, inner ℝ (α i) (α j) = 0) →
        A.Nonempty → B.Nonempty → False) := by
  classical
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin 157)) :=
    Submodule.span ℝ (u '' (R : Set (Fin 157)))
  let k := Module.finrank ℝ W
  let Λ : AddSubgroup (EuclideanSpace ℝ (Fin 157)) :=
    AddSubgroup.closure (u '' (R : Set (Fin 157)))
  have hΛW : ∀ v ∈ Λ, v ∈ W := by
    intro v hv
    refine AddSubgroup.closure_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨r, hr, rfl⟩; exact Submodule.subset_span ⟨r, hr, rfl⟩
    · exact W.zero_mem
    · intro x y _ _ hx hy; exact W.add_mem hx hy
    · intro x _ hx; exact W.neg_mem hx
  have hgen_int : ∀ r ∈ R, ∀ s ∈ R, ∃ z : ℤ, inner ℝ (u r) (u s) = (z : ℝ) := by
    intro r hr s hs
    by_cases hrs : r = s
    · subst hrs; exact ⟨2, by rw [hdiag r hr]; norm_num⟩
    · rcases hoff r hr s hs hrs with h | h
      · exact ⟨0, by simp [h]⟩
      · exact ⟨1, by simp [h]⟩
  have hΛ_int_gen : ∀ v ∈ Λ, ∀ s ∈ R, ∃ z : ℤ, inner ℝ v (u s) = (z : ℝ) := by
    intro v hv s hs
    refine AddSubgroup.closure_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨r, hr, rfl⟩; exact hgen_int r hr s hs
    · exact ⟨0, by simp⟩
    · rintro x y _ _ ⟨zx, hzx⟩ ⟨zy, hzy⟩
      exact ⟨zx + zy, by rw [inner_add_left, hzx, hzy]; push_cast; ring⟩
    · rintro x _ ⟨zx, hzx⟩
      exact ⟨-zx, by rw [inner_neg_left, hzx]; push_cast; ring⟩
  have hΛ_int : ∀ v ∈ Λ, ∀ w ∈ Λ, ∃ z : ℤ, inner ℝ v w = (z : ℝ) := by
    intro v hv w hw
    refine AddSubgroup.closure_induction ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨s, hs, rfl⟩; exact hΛ_int_gen v hv s hs
    · exact ⟨0, by simp⟩
    · rintro x y _ _ ⟨zx, hzx⟩ ⟨zy, hzy⟩
      exact ⟨zx + zy, by rw [inner_add_right, hzx, hzy]; push_cast; ring⟩
    · rintro x _ ⟨zx, hzx⟩
      exact ⟨-zx, by rw [inner_neg_right, hzx]; push_cast; ring⟩
  have hΛ_even : ∀ v ∈ Λ, ∃ z : ℤ, inner ℝ v v = (2 * z : ℝ) := by
    intro v hv
    refine AddSubgroup.closure_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨r, hr, rfl⟩; exact ⟨1, by rw [hdiag r hr]; norm_num⟩
    · exact ⟨0, by simp⟩
    · rintro x y hx hy ⟨zx, hzx⟩ ⟨zy, hzy⟩
      obtain ⟨zxy, hzxy⟩ := hΛ_int x hx y hy
      refine ⟨zx + zy + zxy, ?_⟩
      have hcomm : inner ℝ y x = inner ℝ x y := real_inner_comm x y
      rw [inner_add_left, inner_add_right, inner_add_right, hzx, hzy, hcomm, hzxy]
      push_cast; ring
    · rintro x _ ⟨zx, hzx⟩
      exact ⟨zx, by rw [inner_neg_left, inner_neg_right, neg_neg, hzx]⟩
  -- Root set Φ = {v ∈ Λ | ⟪v, v⟫ = 2} is finite
  let Φset : Set (EuclideanSpace ℝ (Fin 157)) := {v | v ∈ Λ ∧ inner ℝ v v = 2}
  have hΦ_fin : Φset.Finite := by
    let Box := {r // r ∈ R} → {z : ℤ // z ∈ Finset.Icc (-2 : ℤ) 2}
    let f : Φset → Box := fun v r =>
      let z := (hΛ_int_gen v.1 v.2.1 r.1 r.2).choose
      ⟨z, by
        have hz : inner ℝ v.1 (u r.1) = (z : ℝ) := (hΛ_int_gen v.1 v.2.1 r.1 r.2).choose_spec
        have hcs := abs_real_inner_le_norm v.1 (u r.1)
        have hsq : inner ℝ v.1 (u r.1) ^ 2 ≤ inner ℝ v.1 v.1 * inner ℝ (u r.1) (u r.1) := by
          have h1 : ‖v.1‖ ^ 2 = inner ℝ v.1 v.1 := (real_inner_self_eq_norm_sq v.1).symm
          have h2 : ‖u r.1‖ ^ 2 = inner ℝ (u r.1) (u r.1) := (real_inner_self_eq_norm_sq (u r.1)).symm
          have h3 : (|inner ℝ v.1 (u r.1)|) ^ 2 ≤ (‖v.1‖ * ‖u r.1‖) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hcs 2
          rw [sq_abs, mul_pow, h1, h2] at h3
          exact h3
        rw [v.2.2, hdiag r.1 r.2, hz] at hsq
        have hzi : z ^ 2 ≤ 4 := by exact_mod_cast (show (z : ℝ) ^ 2 ≤ 4 by linarith)
        rw [Finset.mem_Icc]
        constructor <;> nlinarith⟩
    have hfinj : Function.Injective f := by
      intro v1 v2 h
      apply Subtype.ext
      have hdiffW : v1.1 - v2.1 ∈ W := W.sub_mem (hΛW v1.1 v1.2.1) (hΛW v2.1 v2.2.1)
      have horth : ∀ r ∈ R, inner ℝ (v1.1 - v2.1) (u r) = 0 := by
        intro r hr
        have hfr := congrArg Subtype.val (congrFun h ⟨r, hr⟩)
        have h1 := (hΛ_int_gen v1.1 v1.2.1 r hr).choose_spec
        have h2 := (hΛ_int_gen v2.1 v2.2.1 r hr).choose_spec
        rw [inner_sub_left, h1, h2]
        exact sub_eq_zero.mpr (congrArg (Int.cast : ℤ → ℝ) hfr)
      have horthW : ∀ w ∈ W, inner ℝ (v1.1 - v2.1) w = 0 := by
        intro w hw
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
        · rintro _ ⟨r, hr, rfl⟩; exact horth r hr
        · simp
        · intro x y _ _ hx hy; rw [inner_add_right, hx, hy, add_zero]
        · intro c x _ hx; rw [inner_smul_right, hx, mul_zero]
      exact sub_eq_zero.mp (inner_self_eq_zero.mp (horthW (v1.1 - v2.1) hdiffW))
    have : Finite Φset := Finite.of_injective f hfinj
    exact Set.toFinite Φset
  let Φ : Finset (EuclideanSpace ℝ (Fin 157)) := hΦ_fin.toFinset
  have hmemΦ : ∀ v, v ∈ Φ ↔ v ∈ Λ ∧ inner ℝ v v = 2 := fun v => by
    simp [Φ, Φset]
  have hΦW : ∀ v ∈ Φ, v ∈ W := fun v hv => hΛW v ((hmemΦ v).mp hv).1
  have hΦ0 : ∀ v ∈ Φ, v ≠ 0 := fun v hv h0 => by
    have h2 := ((hmemΦ v).mp hv).2
    rw [h0, inner_zero_left] at h2; norm_num at h2
  obtain ⟨h, _hhW, hh_ne⟩ := exists_generic_functional W Φ hΦW hΦ0
  let Φpos : Finset (EuclideanSpace ℝ (Fin 157)) := Φ.filter (fun v => 0 < inner ℝ h v)
  let Δ : Finset (EuclideanSpace ℝ (Fin 157)) :=
    Φpos.filter (fun v => ∀ a ∈ Φpos, ∀ b ∈ Φpos, a + b ≠ v)
  have hΔ_sub : Δ ⊆ Φpos := filter_subset _ _
  have hΦpos_sub : Φpos ⊆ Φ := filter_subset _ _
  have hspan_pos : ∀ n : ℕ, ∀ v ∈ Φpos,
      (Φpos.filter (fun w => inner ℝ h w < inner ℝ h v)).card ≤ n →
      v ∈ AddSubmonoid.closure (Δ : Set (EuclideanSpace ℝ (Fin 157))) := by
    intro n
    induction n with
    | zero =>
      intro v hv hcard0
      by_cases hvΔ : v ∈ Δ
      · exact AddSubmonoid.subset_closure hvΔ
      · simp only [Δ, mem_filter, hv, true_and, not_forall, not_not] at hvΔ
        obtain ⟨a, ha, b, hb, hab⟩ := hvΔ
        have hb_pos : 0 < inner ℝ h b := (mem_filter.mp hb).2
        have ha_lt : inner ℝ h a < inner ℝ h v := by rw [← hab, inner_add_right]; linarith
        have ha_mem : a ∈ Φpos.filter (fun w => inner ℝ h w < inner ℝ h v) :=
          mem_filter.mpr ⟨ha, ha_lt⟩
        have hpos : 0 < (Φpos.filter (fun w => inner ℝ h w < inner ℝ h v)).card :=
          card_pos.mpr ⟨a, ha_mem⟩
        omega
    | succ n ih =>
      intro v hv hcardn
      by_cases hvΔ : v ∈ Δ
      · exact AddSubmonoid.subset_closure hvΔ
      · simp only [Δ, mem_filter, hv, true_and, not_forall, not_not] at hvΔ
        obtain ⟨a, ha, b, hb, hab⟩ := hvΔ
        have ha_pos : 0 < inner ℝ h a := (mem_filter.mp ha).2
        have hb_pos : 0 < inner ℝ h b := (mem_filter.mp hb).2
        have ha_lt : inner ℝ h a < inner ℝ h v := by rw [← hab, inner_add_right]; linarith
        have hb_lt : inner ℝ h b < inner ℝ h v := by rw [← hab, inner_add_right]; linarith
        have hsub_lt : ∀ x ∈ Φpos, inner ℝ h x < inner ℝ h v →
            (Φpos.filter (fun w => inner ℝ h w < inner ℝ h x)).card ≤ n := by
          intro x hx hxv
          have hss : Φpos.filter (fun w => inner ℝ h w < inner ℝ h x) ⊂
              Φpos.filter (fun w => inner ℝ h w < inner ℝ h v) := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun w hw => mem_filter.mpr ⟨(mem_filter.mp hw).1, lt_trans (mem_filter.mp hw).2 hxv⟩,
              fun heq => ?_⟩
            have hx_in : x ∈ Φpos.filter (fun w => inner ℝ h w < inner ℝ h v) :=
              mem_filter.mpr ⟨hx, hxv⟩
            rw [← heq] at hx_in
            exact lt_irrefl _ (mem_filter.mp hx_in).2
          have hlt := card_lt_card hss
          omega
        rw [← hab]
        exact AddSubmonoid.add_mem _ (ih a ha (hsub_lt a ha ha_lt)) (ih b hb (hsub_lt b hb hb_lt))
  have hΔ_gen_Λ : ∀ r ∈ R, u r ∈ AddSubgroup.closure (Δ : Set (EuclideanSpace ℝ (Fin 157))) := by
    intro r hr
    have hrΦ : u r ∈ Φ := (hmemΦ _).mpr ⟨AddSubgroup.subset_closure ⟨r, hr, rfl⟩, hdiag r hr⟩
    have hne : inner ℝ h (u r) ≠ 0 := hh_ne (u r) hrΦ
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hnegΦ : -u r ∈ Φ := (hmemΦ _).mpr
        ⟨Λ.neg_mem ((hmemΦ _).mp hrΦ).1, by rw [inner_neg_left, inner_neg_right, neg_neg, hdiag r hr]⟩
      have hneg_pos : -u r ∈ Φpos := mem_filter.mpr ⟨hnegΦ, by rw [inner_neg_right]; linarith⟩
      have hcl := hspan_pos Φpos.card (-u r) hneg_pos (card_le_card (filter_subset _ _))
      have hgrp : -u r ∈ AddSubgroup.closure (Δ : Set (EuclideanSpace ℝ (Fin 157))) :=
        AddSubmonoid.closure_le.mpr (fun x hx => AddSubgroup.subset_closure hx) hcl
      simpa using (AddSubgroup.closure (Δ : Set (EuclideanSpace ℝ (Fin 157)))).neg_mem hgrp
    · have hr_pos : u r ∈ Φpos := mem_filter.mpr ⟨hrΦ, hpos⟩
      have hcl := hspan_pos Φpos.card (u r) hr_pos (card_le_card (filter_subset _ _))
      exact AddSubmonoid.closure_le.mpr (fun x hx => AddSubgroup.subset_closure hx) hcl
  -- Obtuse angles on Δ
  have hΔ_obtuse : ∀ x ∈ Δ, ∀ y ∈ Δ, x ≠ y → inner ℝ x y = 0 ∨ inner ℝ x y = -1 := by
    intro x hx y hy hxy
    have hxΦ := hΦpos_sub (hΔ_sub hx)
    have hyΦ := hΦpos_sub (hΔ_sub hy)
    have hxΛ := ((hmemΦ x).mp hxΦ).1
    have hyΛ := ((hmemΦ y).mp hyΦ).1
    have hx2 := ((hmemΦ x).mp hxΦ).2
    have hy2 := ((hmemΦ y).mp hyΦ).2
    obtain ⟨z, hz⟩ := hΛ_int x hxΛ y hyΛ
    have hsub_pos : 0 < inner ℝ (x - y) (x - y) :=
      lt_of_le_of_ne real_inner_self_nonneg (Ne.symm (inner_self_ne_zero.mpr (sub_ne_zero.mpr hxy)))
    have hadd_ne : x + y ≠ 0 := by
      intro h0
      have hx_pos : 0 < inner ℝ h x := (mem_filter.mp (hΔ_sub hx)).2
      have hy_pos : 0 < inner ℝ h y := (mem_filter.mp (hΔ_sub hy)).2
      have hsum0 : inner ℝ h (x + y) = 0 := by rw [h0, inner_zero_right]
      rw [inner_add_right] at hsum0
      linarith
    have hadd_pos : 0 < inner ℝ (x + y) (x + y) :=
      lt_of_le_of_ne real_inner_self_nonneg (Ne.symm (inner_self_ne_zero.mpr hadd_ne))
    have hcomm : inner ℝ y x = inner ℝ x y := real_inner_comm x y
    rw [inner_sub_left, inner_sub_right, inner_sub_right, hx2, hy2, hcomm, hz] at hsub_pos
    rw [inner_add_left, inner_add_right, inner_add_right, hx2, hy2, hcomm, hz] at hadd_pos
    have hz_range : z = -1 ∨ z = 0 ∨ z = 1 := by
      have hlt : (z : ℝ) < 2 := by linarith
      have hgt : (-2 : ℝ) < (z : ℝ) := by linarith
      have hlti : z < 2 := by exact_mod_cast hlt
      have hgti : -2 < z := by exact_mod_cast hgt
      omega
    rcases hz_range with rfl | rfl | rfl
    · exact Or.inr (by simpa using hz)
    · exact Or.inl (by simpa using hz)
    · exfalso
      have hdiffΦ : x - y ∈ Φ := (hmemΦ _).mpr ⟨Λ.sub_mem hxΛ hyΛ, by
        rw [inner_sub_left, inner_sub_right, inner_sub_right, hx2, hy2, hcomm, hz]
        norm_num⟩
      have hne := hh_ne (x - y) hdiffΦ
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · have hyxΦ : y - x ∈ Φ := (hmemΦ _).mpr ⟨Λ.sub_mem hyΛ hxΛ, by
          rw [inner_sub_left, inner_sub_right, inner_sub_right, hx2, hy2, hcomm, hz]
          norm_num⟩
        have hyx_pos : y - x ∈ Φpos := mem_filter.mpr ⟨hyxΦ, by
          rw [inner_sub_right] at hneg ⊢; linarith⟩
        exact (mem_filter.mp hy).2 (y - x) hyx_pos x (hΔ_sub hx) (sub_add_cancel y x)
      · have hxy_pos : x - y ∈ Φpos := mem_filter.mpr ⟨hdiffΦ, hpos⟩
        exact (mem_filter.mp hx).2 (x - y) hxy_pos y (hΔ_sub hy) (sub_add_cancel x y)
  -- Linear independence of Δ
  have hΔ_ind : LinearIndependent ℝ (Subtype.val : {v // v ∈ Δ} → EuclideanSpace ℝ (Fin 157)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let p : EuclideanSpace ℝ (Fin 157) := ∑ x : {v // v ∈ Δ}, max (c x) 0 • x.1
    let q : EuclideanSpace ℝ (Fin 157) := ∑ x : {v // v ∈ Δ}, max (-c x) 0 • x.1
    have hpq : p = q := by
      apply sub_eq_zero.mp
      simp only [p, q, ← sum_sub_distrib, ← sub_smul]
      have hterm : ∀ x : {v // v ∈ Δ}, (max (c x) 0 - max (-c x) 0) • x.1 = c x • x.1 := by
        intro x
        rcases le_or_gt (c x) 0 with hle | hgt
        · rw [max_eq_right hle, max_eq_left (by linarith)]; congr 1; ring
        · rw [max_eq_left (le_of_lt hgt), max_eq_right (by linarith)]; congr 1; ring
      simp_rw [hterm]
      exact hc
    have hp_le0 : inner ℝ p p ≤ 0 := by
      rw [show inner ℝ p p = inner ℝ p q by rw [hpq]]
      simp only [p, q]
      rw [sum_inner]
      apply sum_nonpos; intro x _
      rw [inner_sum]
      apply sum_nonpos; intro y _
      rw [inner_smul_left, inner_smul_right, conj_trivial]
      by_cases hxy : x = y
      · subst hxy
        have hprod0 : max (c x) 0 * (max (-c x) 0 * inner ℝ x.1 x.1) = 0 := by
          rcases le_or_gt (c x) 0 with hle | hgt
          · rw [max_eq_right hle, zero_mul]
          · rw [max_eq_right (show -c x ≤ 0 by linarith), zero_mul, mul_zero]
        rw [hprod0]
      · have hne : x.1 ≠ y.1 := fun h1 => hxy (Subtype.ext h1)
        have hle : inner ℝ x.1 y.1 ≤ 0 := by
          rcases hΔ_obtuse x.1 x.2 y.1 y.2 hne with h0 | h1 <;> linarith
        exact mul_nonpos_of_nonneg_of_nonpos (le_max_right _ _)
          (mul_nonpos_of_nonneg_of_nonpos (le_max_right _ _) hle)
    have hp0 : p = 0 := inner_self_eq_zero.mp (le_antisymm hp_le0 real_inner_self_nonneg)
    have hq0 : q = 0 := hpq ▸ hp0
    have hcp0 : ∀ x : {v // v ∈ Δ}, max (c x) 0 = 0 := by
      have hhp : ∑ x : {v // v ∈ Δ}, max (c x) 0 * inner ℝ h x.1 = 0 := by
        have h0 : inner ℝ h p = 0 := by rw [hp0, inner_zero_right]
        simp only [p, inner_sum, inner_smul_right] at h0
        exact h0
      have hnn : ∀ x ∈ (univ : Finset {v // v ∈ Δ}), 0 ≤ max (c x) 0 * inner ℝ h x.1 :=
        fun x _ => mul_nonneg (le_max_right _ _) (le_of_lt (mem_filter.mp (hΔ_sub x.2)).2)
      intro x
      have hx0 := (sum_eq_zero_iff_of_nonneg hnn).mp hhp x (mem_univ x)
      exact (mul_eq_zero.mp hx0).resolve_right (ne_of_gt (mem_filter.mp (hΔ_sub x.2)).2)
    have hcn0 : ∀ x : {v // v ∈ Δ}, max (-c x) 0 = 0 := by
      have hhq : ∑ x : {v // v ∈ Δ}, max (-c x) 0 * inner ℝ h x.1 = 0 := by
        have h0 : inner ℝ h q = 0 := by rw [hq0, inner_zero_right]
        simp only [q, inner_sum, inner_smul_right] at h0
        exact h0
      have hnn : ∀ x ∈ (univ : Finset {v // v ∈ Δ}), 0 ≤ max (-c x) 0 * inner ℝ h x.1 :=
        fun x _ => mul_nonneg (le_max_right _ _) (le_of_lt (mem_filter.mp (hΔ_sub x.2)).2)
      intro x
      have hx0 := (sum_eq_zero_iff_of_nonneg hnn).mp hhq x (mem_univ x)
      exact (mul_eq_zero.mp hx0).resolve_right (ne_of_gt (mem_filter.mp (hΔ_sub x.2)).2)
    intro x
    have h1 : c x ≤ 0 := max_eq_right_iff.mp (hcp0 x)
    have h2 : -c x ≤ 0 := max_eq_right_iff.mp (hcn0 x)
    linarith
  have hΔ_span : Submodule.span ℝ (Δ : Set (EuclideanSpace ℝ (Fin 157))) = W := by
    apply le_antisymm
    · exact Submodule.span_le.mpr fun v hv => hΦW v (hΦpos_sub (hΔ_sub hv))
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨r, hr, rfl⟩
      refine AddSubgroup.closure_induction ?_ ?_ ?_ ?_ (hΔ_gen_Λ r hr)
      · intro x hx; exact Submodule.subset_span hx
      · exact Submodule.zero_mem _
      · intro x y _ _ hx hy; exact Submodule.add_mem _ hx hy
      · intro x _ hx; exact Submodule.neg_mem _ hx
  have hΔ_card : Δ.card = k := by
    have h1 := finrank_span_eq_card hΔ_ind
    have hrange : Set.range (Subtype.val : {v // v ∈ Δ} → EuclideanSpace ℝ (Fin 157)) =
        (Δ : Set (EuclideanSpace ℝ (Fin 157))) := Subtype.range_coe
    rw [hrange, hΔ_span, Fintype.card_coe] at h1
    exact h1.symm
  let e : Fin k ≃ {v // v ∈ Δ} := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hΔ_card])).symm
  let α : Fin k → EuclideanSpace ℝ (Fin 157) := fun i => (e i).1
  have hα_ind : LinearIndependent ℝ α := hΔ_ind.comp e e.injective
  have hα_Z : ∀ r ∈ R, ∃ c : Fin k → ℤ, u r = ∑ i : Fin k, (c i : ℝ) • α i := by
    intro r hr
    have hrep : ∀ v ∈ AddSubgroup.closure (Δ : Set (EuclideanSpace ℝ (Fin 157))),
        ∃ c : Fin k → ℤ, v = ∑ i : Fin k, (c i : ℝ) • α i := by
      intro v hv
      refine AddSubgroup.closure_induction ?_ ?_ ?_ ?_ hv
      · intro x hx
        refine ⟨fun i => if i = e.symm ⟨x, hx⟩ then 1 else 0, ?_⟩
        simp only [α]
        have hterm : ∀ i : Fin k, ((if i = e.symm ⟨x, hx⟩ then (1 : ℤ) else 0 : ℤ) : ℝ) • (e i).1 =
            if i = e.symm ⟨x, hx⟩ then (e i).1 else 0 := fun i => by split_ifs <;> simp
        simp_rw [hterm, sum_ite_eq', mem_univ, if_true, Equiv.apply_symm_apply]
      · exact ⟨fun _ => 0, by simp⟩
      · rintro x y _ _ ⟨cx, rfl⟩ ⟨cy, rfl⟩
        refine ⟨fun i => cx i + cy i, ?_⟩
        simp only [Int.cast_add, add_smul, sum_add_distrib]
      · rintro x _ ⟨cx, rfl⟩
        refine ⟨fun i => -cx i, ?_⟩
        simp only [Int.cast_neg, neg_smul, sum_neg_distrib]
    exact hrep (u r) (hΔ_gen_Λ r hr)
  refine ⟨α, fun i => hΦW (e i).1 (hΦpos_sub (hΔ_sub (e i).2)),
    fun i => ((hmemΦ (e i).1).mp (hΦpos_sub (hΔ_sub (e i).2))).2,
    fun i j hij => hΔ_obtuse (e i).1 (e i).2 (e j).1 (e j).2 (fun h => hij (e.injective (Subtype.ext h))),
    hα_ind, hα_Z, ?_⟩
  -- Connectedness of Dynkin graph from connectedness of H_R
  intro A B hAB hABd hABo hAne hBne
  have hsplit_r : ∀ r ∈ R, (∀ j ∈ B, inner ℝ (u r) (α j) = 0) ∨ (∀ i ∈ A, inner ℝ (u r) (α i) = 0) := by
    intro r hr
    obtain ⟨c, hc⟩ := hα_Z r hr
    let vA : EuclideanSpace ℝ (Fin 157) := ∑ i ∈ A, (c i : ℝ) • α i
    let vB : EuclideanSpace ℝ (Fin 157) := ∑ j ∈ B, (c j : ℝ) • α j
    have hur : u r = vA + vB := by
      rw [hc, ← sum_union hABd, hAB]
    have hvAB : inner ℝ vA vB = 0 := by
      simp only [vA, vB]
      rw [sum_inner]
      apply sum_eq_zero; intro i hi
      rw [inner_sum]
      apply sum_eq_zero; intro j hj
      rw [inner_smul_left, inner_smul_right, hABo i hi j hj]; simp
    have hvA_Λ : vA ∈ Λ := Λ.sum_mem fun i _ => by
      have hiΛ : α i ∈ Λ := ((hmemΦ _).mp (hΦpos_sub (hΔ_sub (e i).2))).1
      rw [Int.cast_smul_eq_zsmul ℝ (c i) (α i)]
      exact Λ.zsmul_mem hiΛ (c i)
    have hvB_Λ : vB ∈ Λ := Λ.sum_mem fun j _ => by
      have hjΛ : α j ∈ Λ := ((hmemΦ _).mp (hΦpos_sub (hΔ_sub (e j).2))).1
      rw [Int.cast_smul_eq_zsmul ℝ (c j) (α j)]
      exact Λ.zsmul_mem hjΛ (c j)
    obtain ⟨zA, hzA⟩ := hΛ_even vA hvA_Λ
    obtain ⟨zB, hzB⟩ := hΛ_even vB hvB_Λ
    have hsum2 : inner ℝ vA vA + inner ℝ vB vB = 2 := by
      have h2 := hdiag r hr
      have hcomm : inner ℝ vB vA = inner ℝ vA vB := real_inner_comm vA vB
      rw [hur, inner_add_left, inner_add_right, inner_add_right, hcomm, hvAB] at h2
      linarith
    have hzA_nn : 0 ≤ zA := by
      have : (0 : ℝ) ≤ (2 * zA : ℝ) := hzA ▸ real_inner_self_nonneg
      have : (0 : ℝ) ≤ (zA : ℝ) := by linarith
      exact_mod_cast this
    have hzB_nn : 0 ≤ zB := by
      have : (0 : ℝ) ≤ (2 * zB : ℝ) := hzB ▸ real_inner_self_nonneg
      have : (0 : ℝ) ≤ (zB : ℝ) := by linarith
      exact_mod_cast this
    have hzsum : zA + zB = 1 := by
      have : (2 * (zA + zB) : ℝ) = 2 := by linarith
      have : ((zA + zB : ℤ) : ℝ) = 1 := by push_cast; linarith
      exact_mod_cast this
    have h0 : zA = 0 ∨ zB = 0 := by omega
    rcases h0 with hA0 | hB0
    · right
      have hvA0 : vA = 0 := inner_self_eq_zero.mp (by rw [hzA, hA0]; norm_num)
      intro i hi
      rw [hur, hvA0, zero_add]
      simp only [vB, sum_inner, inner_smul_left, conj_trivial]
      exact sum_eq_zero fun j hj => by rw [real_inner_comm, hABo i hi j hj, mul_zero]
    · left
      have hvB0 : vB = 0 := inner_self_eq_zero.mp (by rw [hzB, hB0]; norm_num)
      intro j hj
      rw [hur, hvB0, add_zero]
      simp only [vA, sum_inner, inner_smul_left, conj_trivial]
      exact sum_eq_zero fun i hi => by rw [hABo i hi j hj, mul_zero]
  let RA := R.filter (fun r => ∀ j ∈ B, inner ℝ (u r) (α j) = 0)
  let RB := R.filter (fun r => ¬ ∀ j ∈ B, inner ℝ (u r) (α j) = 0)
  have hR_union : RA ∪ RB = R := by ext x; simp only [RA, RB, mem_union, mem_filter]; tauto
  have hR_disj : Disjoint RA RB := disjoint_left.mpr fun x h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
  have hRB_orthA : ∀ b ∈ RB, ∀ i ∈ A, inner ℝ (u b) (α i) = 0 := fun b hb =>
    (hsplit_r b (mem_filter.mp hb).1).resolve_left (mem_filter.mp hb).2
  have hR_orth : ∀ a ∈ RA, ∀ b ∈ RB, inner ℝ (u a) (u b) = 0 := by
    intro a ha b hb
    obtain ⟨cb, hcb⟩ := hα_Z b (mem_filter.mp hb).1
    rw [hcb, inner_sum]
    have hterm : ∀ i : Fin k, inner ℝ (u a) ((cb i : ℝ) • α i) = 0 := by
      intro i
      rw [inner_smul_right]
      have hiAB : i ∈ A ∪ B := hAB.symm ▸ mem_univ i
      rcases mem_union.mp hiAB with hiA | hiB
      · have hzero_b : ∀ x ∈ A, inner ℝ (u b) (α x) = 0 := hRB_orthA b hb
        have hvA0 : (∑ x ∈ A, (cb x : ℝ) • α x) = 0 := by
          apply (inner_self_eq_zero (𝕜 := ℝ)).mp
          have h1 : inner ℝ (u b) (∑ x ∈ A, (cb x : ℝ) • α x) = 0 := by
            rw [inner_sum]
            exact sum_eq_zero fun x hx => by rw [inner_smul_right, hzero_b x hx, mul_zero]
          have h2 : inner ℝ (∑ y ∈ B, (cb y : ℝ) • α y) (∑ x ∈ A, (cb x : ℝ) • α x) = 0 := by
            rw [sum_inner]; apply sum_eq_zero; intro y hy
            rw [inner_sum]; apply sum_eq_zero; intro x hx
            rw [inner_smul_left, inner_smul_right, real_inner_comm, hABo x hx y hy]; simp
          have hub : u b = (∑ x ∈ A, (cb x : ℝ) • α x) + ∑ y ∈ B, (cb y : ℝ) • α y := by
            rw [hcb, ← sum_union hABd, hAB]
          rw [hub, inner_add_left, h2, add_zero] at h1
          exact h1
        have hcb_i0 : (cb i : ℝ) = 0 := by
          have hlin := (Fintype.linearIndependent_iff.mp hα_ind)
            (fun x => if x ∈ A then (cb x : ℝ) else 0) (by
              have : ∑ x : Fin k, (if x ∈ A then (cb x : ℝ) else 0) • α x =
                  ∑ x ∈ A, (cb x : ℝ) • α x := by
                simp_rw [ite_smul, zero_smul, ← sum_filter, filter_mem_eq_inter, univ_inter]
                rfl
              rw [this, hvA0])
          simpa [hiA] using hlin i
        rw [hcb_i0, zero_mul]
      · rw [(mem_filter.mp ha).2 i hiB, mul_zero]
    exact sum_eq_zero fun i _ => hterm i
  have hRA_ne : RA.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    obtain ⟨i0, hi0⟩ := hAne
    have horth_all : ∀ r ∈ R, inner ℝ (u r) (α i0) = 0 := fun r hr => by
      have hrRB : r ∈ RB := by
        have := hR_union ▸ hr
        rcases mem_union.mp this with h | h
        · rw [hemp] at h; exact absurd h (notMem_empty _)
        · exact h
      exact hRB_orthA r hrRB i0 hi0
    have horthW : ∀ w ∈ W, inner ℝ w (α i0) = 0 := by
      intro w hw
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨r, hr, rfl⟩; exact horth_all r hr
      · simp
      · intro x y _ _ hx hy; rw [inner_add_left, hx, hy, add_zero]
      · intro c x _ hx; rw [inner_smul_left, hx, mul_zero]
    have h0 : inner ℝ (α i0) (α i0) = 0 :=
      horthW (α i0) (hΦW (e i0).1 (hΦpos_sub (hΔ_sub (e i0).2)))
    have h2 : inner ℝ (α i0) (α i0) = 2 := ((hmemΦ (e i0).1).mp (hΦpos_sub (hΔ_sub (e i0).2))).2
    linarith
  have hRB_ne : RB.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    obtain ⟨j0, hj0⟩ := hBne
    have horth_all : ∀ r ∈ R, inner ℝ (u r) (α j0) = 0 := fun r hr => by
      have hrRA : r ∈ RA := by
        have := hR_union ▸ hr
        rcases mem_union.mp this with h | h
        · exact h
        · rw [hemp] at h; exact absurd h (notMem_empty _)
      exact (mem_filter.mp hrRA).2 j0 hj0
    have horthW : ∀ w ∈ W, inner ℝ w (α j0) = 0 := by
      intro w hw
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨r, hr, rfl⟩; exact horth_all r hr
      · simp
      · intro x y _ _ hx hy; rw [inner_add_left, hx, hy, add_zero]
      · intro c x _ hx; rw [inner_smul_left, hx, mul_zero]
    have h0 : inner ℝ (α j0) (α j0) = 0 :=
      horthW (α j0) (hΦW (e j0).1 (hΦpos_sub (hΔ_sub (e j0).2)))
    have h2 : inner ℝ (α j0) (α j0) = 2 := ((hmemΦ (e j0).1).mp (hΦpos_sub (hΔ_sub (e j0).2))).2
    linarith
  exact hconn RA RB hR_union hR_disj hR_orth hRA_ne hRB_ne

end SimpleRootBasis

section TreeClassification

lemma affine_subgraph_contra {k m : ℕ}
    (α : Fin k → EuclideanSpace ℝ (Fin 157))
    (hdiag : ∀ i, inner ℝ (α i) (α i) = 2)
    (hoff : ∀ i j, i ≠ j → inner ℝ (α i) (α j) = 0 ∨ inner ℝ (α i) (α j) = -1)
    (hind : LinearIndependent ℝ α)
    (f : Fin m → Fin k) (w : Fin m → ℕ) (Es : List (Fin m × Fin m))
    (hfinj : Function.Injective f)
    (hwne : ∃ a : Fin m, w a ≠ 0)
    (hEnod : Es.Nodup)
    (hEadj : ∀ p ∈ Es, inner ℝ (α (f p.1)) (α (f p.2)) = -1)
    (hle : 2 * ((List.finRange m).map (fun a => w a ^ 2)).sum ≤
      (Es.map (fun p => w p.1 * w p.2)).sum) :
    False := by
  classical
  obtain ⟨a0, ha0⟩ := hwne
  let wr : Fin m → ℝ := fun a => (w a : ℝ)
  let v : EuclideanSpace ℝ (Fin 157) := ∑ a : Fin m, wr a • α (f a)
  have hv_ne : v ≠ 0 := by
    intro h0
    have hwa0 : wr a0 = 0 := (Fintype.linearIndependent_iff.mp (hind.comp f hfinj)) wr h0 a0
    exact ha0 (Nat.cast_eq_zero.mp hwa0)
  have hpos : 0 < inner ℝ v v :=
    lt_of_le_of_ne real_inner_self_nonneg (Ne.symm (inner_self_ne_zero.mpr hv_ne))
  have hexp : inner ℝ v v = ∑ a : Fin m, ∑ b : Fin m,
      wr a * wr b * inner ℝ (α (f a)) (α (f b)) := by
    simp only [v, sum_inner]
    apply sum_congr rfl; intro a _
    rw [inner_sum]
    apply sum_congr rfl; intro b _
    rw [inner_smul_left, inner_smul_right, conj_trivial]; ring
  have hbound : inner ℝ v v ≤ 2 * (∑ a : Fin m, wr a ^ 2) -
      ∑ a : Fin m, ∑ b : Fin m, if (a, b) ∈ Es then wr a * wr b else 0 := by
    rw [hexp, mul_sum, ← sum_sub_distrib]
    apply sum_le_sum; intro a _
    have hterm : ∀ b : Fin m, wr a * wr b * inner ℝ (α (f a)) (α (f b)) ≤
        (if b = a then 2 * wr a ^ 2 else 0) - if (a, b) ∈ Es then wr a * wr b else 0 := by
      intro b
      by_cases hba : b = a
      · subst hba
        have hnot : (b, b) ∉ Es := fun hm => by
          have h1 := hEadj (b, b) hm
          have h2 := hdiag (f b)
          linarith
        rw [if_pos rfl, if_neg hnot, hdiag (f b), sub_zero]; ring_nf; linarith
      · rw [if_neg hba]
        by_cases hm : (a, b) ∈ Es
        · rw [if_pos hm, hEadj (a, b) hm]; ring_nf; linarith
        · rw [if_neg hm, sub_zero]
          have hne : f a ≠ f b := fun heq => hba (hfinj heq).symm
          have hle0 : inner ℝ (α (f a)) (α (f b)) ≤ 0 := by
            rcases hoff (f a) (f b) hne with h0 | h1 <;> linarith
          have hnn : 0 ≤ wr a * wr b := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          nlinarith
    calc ∑ b : Fin m, wr a * wr b * inner ℝ (α (f a)) (α (f b))
        ≤ ∑ b : Fin m, ((if b = a then 2 * wr a ^ 2 else 0) - if (a, b) ∈ Es then wr a * wr b else 0) :=
          sum_le_sum fun b _ => hterm b
      _ = 2 * wr a ^ 2 - ∑ b : Fin m, if (a, b) ∈ Es then wr a * wr b else 0 := by
          rw [sum_sub_distrib, sum_ite_eq', if_pos (mem_univ a)]
  have hle_real : 2 * (∑ a : Fin m, wr a ^ 2) ≤
      ∑ a : Fin m, ∑ b : Fin m, if (a, b) ∈ Es then wr a * wr b else 0 := by
    have hL : ((2 * ((List.finRange m).map (fun a => w a ^ 2)).sum : ℕ) : ℝ) =
        2 * (∑ a : Fin m, wr a ^ 2) := by
      rw [← Fin.sum_univ_def (f := fun a : Fin m => w a ^ 2)]
      simp [wr]
    have hR_list : ∑ a : Fin m, ∑ b : Fin m, (if (a, b) ∈ Es then wr a * wr b else 0) =
        (Es.map (fun p => wr p.1 * wr p.2)).sum := by
      have h1 : ∑ a : Fin m, ∑ b : Fin m, (if (a, b) ∈ Es then wr a * wr b else 0) =
          ∑ p : Fin m × Fin m, if p ∈ Es.toFinset then wr p.1 * wr p.2 else 0 := by
        rw [← Fintype.sum_prod_type']
        apply sum_congr rfl; intro p _
        simp
      rw [h1, sum_ite_mem, univ_inter, List.sum_toFinset _ hEnod]
    have hcast_list : ∀ (L : List (Fin m × Fin m)),
        (((L.map (fun p => w p.1 * w p.2)).sum : ℕ) : ℝ) =
        (L.map (fun p => wr p.1 * wr p.2)).sum := by
      intro L
      induction L with
      | nil => simp
      | cons hd tl ih => simp [wr, ih]
    rw [← hL, hR_list, ← hcast_list Es]
    exact_mod_cast hle
  linarith

lemma tree_edge_dichotomy {k : ℕ} (G : SimpleGraph (Fin k)) (hG_tree : G.IsTree)
    (r : Fin k) :
    let P : (u : Fin k) → {p : G.Walk r u // p.IsPath} := fun u =>
      ⟨(hG_tree.existsUnique_path r u).choose, (hG_tree.existsUnique_path r u).choose_spec.1⟩
    ∀ (u v : Fin k) (huv : G.Adj u v),
      ((P v).1 = (P u).1.concat huv ∧ (P v).1.length = (P u).1.length + 1) ∨
      ((P u).1 = (P v).1.concat huv.symm ∧ (P u).1.length = (P v).1.length + 1) := by
  intro P u v huv
  have huniq : ∀ {x y : Fin k} (p q : G.Walk x y), p.IsPath → q.IsPath → p = q :=
    fun p q hp hq => (hG_tree.existsUnique_path _ _).unique hp hq
  by_cases hv : v ∈ (P u).1.support
  · right
    have htake : ((P u).1.takeUntil v hv).IsPath := (P u).2.takeUntil hv
    have hdrop : ((P u).1.dropUntil v hv).IsPath := (P u).2.dropUntil hv
    have h1 : (P u).1.takeUntil v hv = (P v).1 := huniq _ _ htake (P v).2
    have h2 : (P u).1.dropUntil v hv = SimpleGraph.Walk.cons huv.symm SimpleGraph.Walk.nil :=
      huniq _ _ hdrop (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [huv.ne']))
    have hspec : (P u).1 = (P v).1.append (SimpleGraph.Walk.cons huv.symm SimpleGraph.Walk.nil) := by
      rw [← h1, ← h2, SimpleGraph.Walk.take_spec]
    have hcat : (P v).1.append (SimpleGraph.Walk.cons huv.symm SimpleGraph.Walk.nil) =
        (P v).1.concat huv.symm := (SimpleGraph.Walk.concat_eq_append (P v).1 huv.symm).symm
    rw [hcat] at hspec
    exact ⟨hspec, by rw [hspec, SimpleGraph.Walk.length_concat]⟩
  · left
    have hcat_path : ((P u).1.concat huv).IsPath := (P u).2.concat hv huv
    have heq : (P v).1 = (P u).1.concat huv := huniq _ _ (P v).2 hcat_path
    exact ⟨heq, by rw [heq, SimpleGraph.Walk.length_concat]⟩

lemma simple_root_tree_props {k : ℕ} (hk : 12 ≤ k)
    (α : Fin k → EuclideanSpace ℝ (Fin 157))
    (hdiag : ∀ i, inner ℝ (α i) (α i) = 2)
    (hoff : ∀ i j, i ≠ j → inner ℝ (α i) (α j) = 0 ∨ inner ℝ (α i) (α j) = -1)
    (hind : LinearIndependent ℝ α)
    (hconn : ∀ A B : Finset (Fin k), A ∪ B = univ → Disjoint A B →
      (∀ i ∈ A, ∀ j ∈ B, inner ℝ (α i) (α j) = 0) → A.Nonempty → B.Nonempty → False)
    (G : SimpleGraph (Fin k)) [DecidableRel G.Adj]
    (hG_adj : ∀ i j, G.Adj i j ↔ inner ℝ (α i) (α j) = -1) :
    G.IsTree ∧ (∀ v : Fin k, (G.neighborFinset v).card ≤ 3) ∧
      (∀ a b : Fin k, (G.neighborFinset a).card = 3 → (G.neighborFinset b).card = 3 → a = b) := by
  classical
  have hmem_nb : ∀ {u w : Fin k}, w ∈ G.neighborFinset u ↔ G.Adj u w := fun {u w} =>
    SimpleGraph.mem_neighborFinset G u w
  -- Positive definiteness of Cartan quadratic form Q(c)
  have hQ_pos : ∀ c : Fin k → ℝ, (∃ i, c i ≠ 0) →
      0 < 2 * (∑ i : Fin k, c i ^ 2) - ∑ i : Fin k, ∑ j : Fin k,
        if G.Adj i j then c i * c j else 0 := by
    intro c ⟨i0, hi0⟩
    let v : EuclideanSpace ℝ (Fin 157) := ∑ i : Fin k, c i • α i
    have hv_ne : v ≠ 0 := by
      intro h0
      exact hi0 ((Fintype.linearIndependent_iff.mp hind) c h0 i0)
    have hpos : 0 < inner ℝ v v :=
      lt_of_le_of_ne real_inner_self_nonneg (Ne.symm (inner_self_ne_zero.mpr hv_ne))
    have hexp : inner ℝ v v = 2 * (∑ i : Fin k, c i ^ 2) -
        ∑ i : Fin k, ∑ j : Fin k, if G.Adj i j then c i * c j else 0 := by
      simp only [v, sum_inner]
      have h1 : ∀ i : Fin k, inner ℝ (c i • α i) (∑ j : Fin k, c j • α j) =
          2 * c i ^ 2 - ∑ j : Fin k, if G.Adj i j then c i * c j else 0 := by
        intro i
        rw [inner_sum]
        have hterm : ∀ j : Fin k, inner ℝ (c i • α i) (c j • α j) =
            (if j = i then 2 * c i ^ 2 else 0) - if G.Adj i j then c i * c j else 0 := by
          intro j
          rw [inner_smul_left, inner_smul_right, conj_trivial]
          by_cases hij : j = i
          · subst hij
            have hna : ¬ G.Adj j j := G.loopless.irrefl j
            rw [if_pos rfl, if_neg hna, hdiag j]; ring
          · rw [if_neg hij]
            rcases hoff i j (Ne.symm hij) with h0 | h1
            · have hna : ¬ G.Adj i j := by simp only [hG_adj, h0]; norm_num
              rw [if_neg hna, h0]; ring
            · have ha : G.Adj i j := (hG_adj i j).mpr h1
              rw [if_pos ha, h1]; ring
        simp_rw [hterm, sum_sub_distrib, sum_ite_eq', mem_univ, if_true]
      simp_rw [h1, sum_sub_distrib, ← mul_sum]
    linarith
  -- Subgraph comparison for nonnegative weights: if E ⊆ G.Adj (symmetric), then 0 < 2 ∑ c^2 - ∑_{E} c_i c_j
  have hQ_sub : ∀ (c : Fin k → ℝ), (∀ i, 0 ≤ c i) → (∃ i, c i ≠ 0) →
      ∀ (E : Finset (Fin k × Fin k)),
        (∀ p ∈ E, G.Adj p.1 p.2) →
        ∑ p ∈ E, c p.1 * c p.2 < 2 * ∑ i : Fin k, c i ^ 2 := by
    intro c hnn hne E hE
    have hlt := hQ_pos c hne
    have hle : ∑ p ∈ E, c p.1 * c p.2 ≤
        ∑ i : Fin k, ∑ j : Fin k, if G.Adj i j then c i * c j else 0 := by
      have hprod : ∑ i : Fin k, ∑ j : Fin k, (if G.Adj i j then c i * c j else 0) =
          ∑ p : Fin k × Fin k, if G.Adj p.1 p.2 then c p.1 * c p.2 else 0 :=
        (Fintype.sum_prod_type' _).symm
      rw [hprod]
      calc ∑ p ∈ E, c p.1 * c p.2
          = ∑ p ∈ E, if G.Adj p.1 p.2 then c p.1 * c p.2 else 0 :=
              sum_congr rfl fun p hp => by rw [if_pos (hE p hp)]
        _ ≤ ∑ p : Fin k × Fin k, if G.Adj p.1 p.2 then c p.1 * c p.2 else 0 :=
              sum_le_sum_of_subset_of_nonneg (subset_univ E) fun p _ _ => by
                split_ifs
                · exact mul_nonneg (hnn p.1) (hnn p.2)
                · exact le_rfl
    linarith
  -- Step 1: G is connected
  have hG_conn : G.Connected := by
    have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
    let i0 : Fin k := ⟨0, by omega⟩
    have hreach : ∀ v : Fin k, G.Reachable i0 v := by
      intro v
      by_contra hnr
      let A := univ.filter (fun x : Fin k => G.Reachable i0 x)
      let B := univ.filter (fun x : Fin k => ¬ G.Reachable i0 x)
      have hAB : A ∪ B = univ := by ext x; simp only [A, B, mem_union, mem_filter, mem_univ, true_and]; tauto
      have hABd : Disjoint A B := disjoint_left.mpr fun x h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
      have hABo : ∀ i ∈ A, ∀ j ∈ B, inner ℝ (α i) (α j) = 0 := by
        intro i hi j hj
        have hne : i ≠ j := fun h => (mem_filter.mp hj).2 (h ▸ (mem_filter.mp hi).2)
        rcases hoff i j hne with h0 | h1
        · exact h0
        · exfalso
          exact (mem_filter.mp hj).2 ((mem_filter.mp hi).2.trans (SimpleGraph.Adj.reachable ((hG_adj i j).mpr h1)))
      exact hconn A B hAB hABd hABo
        ⟨i0, mem_filter.mpr ⟨mem_univ _, SimpleGraph.Reachable.refl i0⟩⟩
        ⟨v, mem_filter.mpr ⟨mem_univ _, hnr⟩⟩
    exact SimpleGraph.Connected.mk fun u v => (hreach u).symm.trans (hreach v)
  -- Step 2: G is acyclic (no simple cycle)
  have hG_acyclic : G.IsAcyclic := by
    intro v w hw
    have hlen : 3 ≤ w.length := hw.three_le_length
    have hnodup : w.support.tail.Nodup := hw.support_nodup
    have htail_len : w.support.tail.length = w.length := by
      rw [List.length_tail, SimpleGraph.Walk.length_support]; omega
    -- Index vertices by t : Fin w.length via getVert t
    have hgv_inj : Function.Injective (fun t : Fin w.length => w.getVert t.val) := by
      intro t1 t2 heq
      -- w.support.tail has length w.length and elements [getVert 1, ..., getVert w.length]
      -- with getVert w.length = v = getVert 0!
      have hidx : ∀ t : Fin w.length,
          w.getVert t.val = w.support.tail[(t.val + w.length - 1) % w.length]'(by
            rw [htail_len]; exact Nat.mod_lt _ (by omega)) := by
        intro t
        have htail_get : ∀ j (hj : j < w.length),
            w.support.tail[j]'(by rw [htail_len]; exact hj) = w.getVert (j + 1) := by
          intro j hj
          rw [List.getElem_tail, SimpleGraph.Walk.getVert_eq_support_getElem w (by omega)]
        by_cases ht0 : t.val = 0
        · have hmod : (t.val + w.length - 1) % w.length = w.length - 1 := by
            rw [ht0, zero_add, Nat.mod_eq_of_lt (by omega)]
          simp only [hmod]
          rw [htail_get (w.length - 1) (by omega), show w.length - 1 + 1 = w.length by omega,
            SimpleGraph.Walk.getVert_length, ht0, SimpleGraph.Walk.getVert_zero]
        · have hmod : (t.val + w.length - 1) % w.length = t.val - 1 := by
            have h1 : t.val + w.length - 1 = (t.val - 1) + w.length := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          simp only [hmod]
          rw [htail_get (t.val - 1) (by omega), show t.val - 1 + 1 = t.val by omega]
      dsimp only at heq
      rw [hidx t1, hidx t2] at heq
      have hmeq := (List.Nodup.getElem_inj_iff hnodup).mp heq
      ext
      by_cases h1 : t1.val = 0 <;> by_cases h2 : t2.val = 0
      · omega
      · have m1 : (t1.val + w.length - 1) % w.length = w.length - 1 := by
          rw [h1, zero_add, Nat.mod_eq_of_lt (by omega)]
        have m2 : (t2.val + w.length - 1) % w.length = t2.val - 1 := by
          rw [show t2.val + w.length - 1 = (t2.val - 1) + w.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
      · have m1 : (t1.val + w.length - 1) % w.length = t1.val - 1 := by
          rw [show t1.val + w.length - 1 = (t1.val - 1) + w.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have m2 : (t2.val + w.length - 1) % w.length = w.length - 1 := by
          rw [h2, zero_add, Nat.mod_eq_of_lt (by omega)]
        omega
      · have m1 : (t1.val + w.length - 1) % w.length = t1.val - 1 := by
          rw [show t1.val + w.length - 1 = (t1.val - 1) + w.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have m2 : (t2.val + w.length - 1) % w.length = t2.val - 1 := by
          rw [show t2.val + w.length - 1 = (t2.val - 1) + w.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
    let S : Finset (Fin k) := univ.image (fun t : Fin w.length => w.getVert t.val)
    have hScard : S.card = w.length := by
      rw [card_image_of_injective _ hgv_inj, card_univ, Fintype.card_fin]
    let c : Fin k → ℝ := fun i => if i ∈ S then 1 else 0
    have hadj_step : ∀ t : Fin w.length,
        G.Adj (w.getVert t.val) (w.getVert ((t.val + 1) % w.length)) := by
      intro t
      by_cases hlast : t.val + 1 = w.length
      · rw [hlast, Nat.mod_self, SimpleGraph.Walk.getVert_zero]
        have h := w.adj_getVert_succ (show t.val < w.length from t.2)
        rwa [hlast, SimpleGraph.Walk.getVert_length] at h
      · rw [Nat.mod_eq_of_lt (by omega)]
        exact w.adj_getVert_succ t.2
    -- Build 2 * w.length directed edges inside S
    let f1 : Fin w.length → Fin k × Fin k := fun t =>
      (w.getVert t.val, w.getVert ((t.val + 1) % w.length))
    let f2 : Fin w.length → Fin k × Fin k := fun t =>
      (w.getVert ((t.val + 1) % w.length), w.getVert t.val)
    let E1 : Finset (Fin k × Fin k) := univ.image f1
    let E2 : Finset (Fin k × Fin k) := univ.image f2
    have hE1_card : E1.card = w.length := by
      rw [card_image_of_injective _ (fun t1 t2 h => hgv_inj (congrArg Prod.fst h)),
        card_univ, Fintype.card_fin]
    have hE2_card : E2.card = w.length := by
      rw [card_image_of_injective _ (fun t1 t2 h => hgv_inj (congrArg Prod.snd h)),
        card_univ, Fintype.card_fin]
    have hE_disj : Disjoint E1 E2 := by
      apply disjoint_left.mpr
      intro p hp1 hp2
      rcases mem_image.mp hp1 with ⟨t1, _, rfl⟩
      rcases mem_image.mp hp2 with ⟨t2, _, heq⟩
      have hfst : w.getVert ((t2.val + 1) % w.length) = w.getVert t1.val := congrArg Prod.fst heq
      have hsnd : w.getVert t2.val = w.getVert ((t1.val + 1) % w.length) := congrArg Prod.snd heq
      have eq1 : (⟨(t2.val + 1) % w.length, Nat.mod_lt _ (by omega)⟩ : Fin w.length) = t1 :=
        hgv_inj hfst
      have eq2 : t2 = ⟨(t1.val + 1) % w.length, Nat.mod_lt _ (by omega)⟩ := hgv_inj hsnd
      have v1 : (t2.val + 1) % w.length = t1.val := congrArg Fin.val eq1
      have v2 : t2.val = (t1.val + 1) % w.length := congrArg Fin.val eq2
      -- Then (t1 + 2) ≡ t1 (mod w.length), contradicting w.length ≥ 3!
      have hmod2 : (t1.val + 2) % w.length = t1.val := by
        calc (t1.val + 2) % w.length
            = ((t1.val + 1) + 1) % w.length := by rw [show t1.val + 2 = (t1.val + 1) + 1 by omega]
          _ = ((t1.val + 1) % w.length + 1) % w.length := by
                rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < w.length)]
          _ = (t2.val + 1) % w.length := by rw [← v2]
          _ = t1.val := v1
      have hlt1 : t1.val < w.length := t1.2
      by_cases hc2 : t1.val + 2 < w.length
      · rw [Nat.mod_eq_of_lt hc2] at hmod2; omega
      · have hsub : t1.val + 2 = (t1.val + 2 - w.length) + w.length := by omega
        rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hmod2; omega
    have hlt := hQ_sub c (fun i => by simp only [c]; split_ifs <;> norm_num)
      ⟨w.getVert 0, by
        have hmem : w.getVert 0 ∈ S := mem_image.mpr ⟨⟨0, by omega⟩, mem_univ _, rfl⟩
        simp only [c, if_pos hmem]; norm_num⟩ (E1 ∪ E2) (fun p hp => by
          rcases mem_union.mp hp with hp1 | hp2
          · rcases mem_image.mp hp1 with ⟨t, _, rfl⟩; exact hadj_step t
          · rcases mem_image.mp hp2 with ⟨t, _, rfl⟩; exact (hadj_step t).symm)
    have hlhs : ∑ p ∈ E1 ∪ E2, c p.1 * c p.2 = 2 * (w.length : ℝ) := by
      have h1 : ∀ p ∈ E1 ∪ E2, c p.1 * c p.2 = 1 := by
        intro p hp
        rcases mem_union.mp hp with hp1 | hp2
        · rcases mem_image.mp hp1 with ⟨t, _, rfl⟩
          have hm1 : w.getVert t.val ∈ S := mem_image.mpr ⟨t, mem_univ _, rfl⟩
          have hm2 : w.getVert ((t.val + 1) % w.length) ∈ S :=
            mem_image.mpr ⟨⟨(t.val + 1) % w.length, Nat.mod_lt _ (by omega)⟩, mem_univ _, rfl⟩
          dsimp only [f1]
          simp only [c, if_pos hm1, if_pos hm2, mul_one]
        · rcases mem_image.mp hp2 with ⟨t, _, rfl⟩
          have hm1 : w.getVert t.val ∈ S := mem_image.mpr ⟨t, mem_univ _, rfl⟩
          have hm2 : w.getVert ((t.val + 1) % w.length) ∈ S :=
            mem_image.mpr ⟨⟨(t.val + 1) % w.length, Nat.mod_lt _ (by omega)⟩, mem_univ _, rfl⟩
          dsimp only [f2]
          simp only [c, if_pos hm1, if_pos hm2, mul_one]
      rw [sum_congr rfl h1, sum_const, nsmul_eq_mul, mul_one, card_union_of_disjoint hE_disj,
        hE1_card, hE2_card]
      push_cast; ring
    have hrhs : ∑ i : Fin k, c i ^ 2 = (w.length : ℝ) := by
      have h1 : ∀ i : Fin k, c i ^ 2 = if i ∈ S then 1 else 0 := fun i => by
        simp only [c]; split_ifs <;> norm_num
      simp_rw [h1, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one, hScard]
    rw [hlhs, hrhs] at hlt
    linarith
  have hG_tree : G.IsTree := ⟨hG_conn, hG_acyclic⟩
  have huniq : ∀ {u v : Fin k} (p q : G.Walk u v), p.IsPath → q.IsPath → p = q :=
    fun p q hp hq => (hG_tree.existsUnique_path _ _).unique hp hq
  -- Helper: degree ≤ 3 (ruling out tilde D_4)
  have hdeg_le_3 : ∀ v : Fin k, (G.neighborFinset v).card ≤ 3 := by
    intro v
    by_contra hgt
    push Not at hgt
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq (show 4 ≤ (G.neighborFinset v).card by omega)
    have hv_not_T : v ∉ T := fun hvT => G.loopless.irrefl v (hmem_nb.mp (hTsub hvT))
    let c : Fin k → ℝ := fun i => if i = v then 2 else if i ∈ T then 1 else 0
    let E : Finset (Fin k × Fin k) := (T.image (fun x => (v, x))) ∪ (T.image (fun x => (x, v)))
    have hE_disj : Disjoint (T.image (fun x => (v, x))) (T.image (fun x => (x, v))) := by
      apply disjoint_left.mpr
      intro p h1 h2
      rcases mem_image.mp h1 with ⟨x, hx, rfl⟩
      rcases mem_image.mp h2 with ⟨y, hy, heq⟩
      have hyv : y = v := (Prod.mk.inj heq).1
      exact hv_not_T (hyv ▸ hy)
    have hlt := hQ_sub c (fun i => by simp only [c]; split_ifs <;> norm_num) ⟨v, by simp [c]⟩ E (by
      intro p hp
      rcases mem_union.mp hp with h1 | h2
      · rcases mem_image.mp h1 with ⟨x, hx, rfl⟩; exact hmem_nb.mp (hTsub hx)
      · rcases mem_image.mp h2 with ⟨x, hx, rfl⟩; exact (hmem_nb.mp (hTsub hx)).symm)
    have hlhs : ∑ p ∈ E, c p.1 * c p.2 = 16 := by
      rw [sum_union hE_disj, sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2),
        sum_image (fun _ _ _ _ h => (Prod.mk.inj h).1)]
      have h1 : ∀ x ∈ T, c v * c x = 2 := fun x hx => by
        have hxv : x ≠ v := fun h => hv_not_T (h ▸ hx)
        simp [c, hxv, hx]
      have h2 : ∀ x ∈ T, c x * c v = 2 := fun x hx => by rw [mul_comm]; exact h1 x hx
      rw [sum_congr rfl h1, sum_congr rfl h2, sum_const, nsmul_eq_mul, hTcard]
      norm_num
    have hrhs : ∑ i : Fin k, c i ^ 2 = 8 := by
      have hsplit : ∑ i : Fin k, c i ^ 2 = c v ^ 2 + ∑ i ∈ T, c i ^ 2 := by
        rw [← sum_subset (subset_univ (insert v T))]
        · rw [sum_insert hv_not_T]
        · intro i _ hi
          simp only [mem_insert, not_or] at hi
          simp [c, hi.1, hi.2]
      rw [hsplit]
      have hcv : c v ^ 2 = 4 := by simp [c]; norm_num
      have hT1 : ∀ i ∈ T, c i ^ 2 = 1 := fun i hi => by
        have hiv : i ≠ v := fun h => hv_not_T (h ▸ hi)
        simp [c, hiv, hi]
      rw [hcv, sum_congr rfl hT1, sum_const, nsmul_eq_mul, mul_one, hTcard]
      norm_num
    rw [hlhs, hrhs] at hlt
    linarith
  -- Helper: at most one vertex of degree 3 (ruling out double fork tilde D_m)
  have hat_most_one_deg3 : ∀ a b : Fin k,
      (G.neighborFinset a).card = 3 → (G.neighborFinset b).card = 3 → a = b := by
    intro a b ha3 hb3
    by_contra hab
    obtain ⟨p, hp⟩ := hG_conn.exists_isPath a b
    have hplen : 1 ≤ p.length := by
      cases p with
      | nil => exact absurd rfl hab
      | cons _ _ => simp
    let S : Finset (Fin k) := p.support.toFinset
    have hS_nodup : p.support.Nodup := hp.support_nodup
    have hScard : S.card = p.length + 1 := by
      rw [List.toFinset_card_of_nodup hS_nodup, SimpleGraph.Walk.length_support]
    -- Every neighbor of a other than p.getVert 1 is NOT in S
    have hna_sub : (G.neighborFinset a \ {p.getVert 1}).card ≥ 2 := by
      have h1 := card_sdiff_add_card_inter (G.neighborFinset a) {p.getVert 1}
      have h2 : (G.neighborFinset a ∩ {p.getVert 1}).card ≤ 1 := by
        exact (card_le_card inter_subset_right).trans (by simp)
      omega
    have hnb_sub : (G.neighborFinset b \ {p.getVert (p.length - 1)}).card ≥ 2 := by
      have h1 := card_sdiff_add_card_inter (G.neighborFinset b) {p.getVert (p.length - 1)}
      have h2 : (G.neighborFinset b ∩ {p.getVert (p.length - 1)}).card ≤ 1 := by
        exact (card_le_card inter_subset_right).trans (by simp)
      omega
    obtain ⟨Xa, hXa_sub, hXa_card⟩ := Finset.exists_subset_card_eq hna_sub
    obtain ⟨Xb, hXb_sub, hXb_card⟩ := Finset.exists_subset_card_eq hnb_sub
    have hXa_notS : ∀ x ∈ Xa, x ∉ S := by
      intro x hx hxS
      have hmem := mem_sdiff.mp (hXa_sub hx)
      have hax : G.Adj a x := hmem_nb.mp hmem.1
      have hx_ne1 : x ≠ p.getVert 1 := by simpa using hmem.2
      have hx_supp : x ∈ p.support := List.mem_toFinset.mp hxS
      have htake := huniq (p.takeUntil x hx_supp) (SimpleGraph.Walk.cons hax SimpleGraph.Walk.nil)
        (hp.takeUntil hx_supp) (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hax.ne]))
      have hlen1 : (p.takeUntil x hx_supp).length = 1 := by rw [htake]; rfl
      have hgv1 : p.getVert 1 = x := by
        have hspec := SimpleGraph.Walk.take_spec p hx_supp
        conv_lhs => rw [← hspec]
        rw [SimpleGraph.Walk.getVert_append]
        simp [hlen1]
      exact hx_ne1 hgv1.symm
    have hXb_notS : ∀ y ∈ Xb, y ∉ S := by
      intro y hy hyS
      have hmem := mem_sdiff.mp (hXb_sub hy)
      have hby : G.Adj b y := hmem_nb.mp hmem.1
      have hy_ne : y ≠ p.getVert (p.length - 1) := by simpa using hmem.2
      have hy_supp : y ∈ p.support := List.mem_toFinset.mp hyS
      have hdrop := huniq (p.dropUntil y hy_supp) (SimpleGraph.Walk.cons hby.symm SimpleGraph.Walk.nil)
        (hp.dropUntil hy_supp) (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hby.ne']))
      have hlen_drop : (p.dropUntil y hy_supp).length = 1 := by rw [hdrop]; rfl
      have hlen_take : (p.takeUntil y hy_supp).length = p.length - 1 := by
        have h := congrArg SimpleGraph.Walk.length (SimpleGraph.Walk.take_spec p hy_supp)
        rw [SimpleGraph.Walk.length_append, hlen_drop] at h; omega
      have hgv : p.getVert (p.length - 1) = y := by
        have hspec := SimpleGraph.Walk.take_spec p hy_supp
        conv_lhs => rw [← hspec]
        rw [SimpleGraph.Walk.getVert_append]
        simp [hlen_take]
      exact hy_ne hgv.symm
    have hX_disj : Disjoint Xa Xb := by
      apply disjoint_left.mpr
      intro z hza hzb
      have haz : G.Adj a z := hmem_nb.mp (mem_sdiff.mp (hXa_sub hza)).1
      have hbz : G.Adj b z := hmem_nb.mp (mem_sdiff.mp (hXb_sub hzb)).1
      have hpath2 : (SimpleGraph.Walk.cons haz (SimpleGraph.Walk.cons hbz.symm SimpleGraph.Walk.nil)).IsPath := by
        refine SimpleGraph.Walk.IsPath.cons
          (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hbz.ne'])) ?_
        simp [haz.ne, hab]
      have hpeq := huniq p _ hp hpath2
      have hzS : z ∈ S := by
        rw [List.mem_toFinset, hpeq]; simp
      exact hXa_notS z hza hzS
    let c : Fin k → ℝ := fun i => if i ∈ S then 2 else if i ∈ Xa ∪ Xb then 1 else 0
    -- Build directed edges: along p (2 * p.length edges) + from a to Xa (4) + from b to Xb (4)
    let Ep1 : Finset (Fin k × Fin k) :=
      univ.image (fun t : Fin p.length => (p.getVert t.val, p.getVert (t.val + 1)))
    let Ep2 : Finset (Fin k × Fin k) :=
      univ.image (fun t : Fin p.length => (p.getVert (t.val + 1), p.getVert t.val))
    let Ea1 : Finset (Fin k × Fin k) := Xa.image (fun x => (a, x))
    let Ea2 : Finset (Fin k × Fin k) := Xa.image (fun x => (x, a))
    let Eb1 : Finset (Fin k × Fin k) := Xb.image (fun y => (b, y))
    let Eb2 : Finset (Fin k × Fin k) := Xb.image (fun y => (y, b))
    have hgv_inj : Function.Injective (fun t : Fin (p.length + 1) => p.getVert t.val) := by
      intro t1 t2 heq
      dsimp only at heq
      rw [SimpleGraph.Walk.getVert_eq_support_getElem p (by omega),
        SimpleGraph.Walk.getVert_eq_support_getElem p (by omega)] at heq
      exact Fin.ext ((List.Nodup.getElem_inj_iff hS_nodup).mp heq)
    have hEp1_card : Ep1.card = p.length := by
      rw [card_image_of_injective _ (fun t1 t2 h => by
        have h1 : p.getVert t1.val = p.getVert t2.val := congrArg Prod.fst h
        have h2 := hgv_inj (a₁ := ⟨t1.val, by omega⟩) (a₂ := ⟨t2.val, by omega⟩) h1
        exact Fin.ext (Fin.mk.inj h2)), card_univ, Fintype.card_fin]
    have hEp2_card : Ep2.card = p.length := by
      rw [card_image_of_injective _ (fun t1 t2 h => by
        have h1 : p.getVert t1.val = p.getVert t2.val := congrArg Prod.snd h
        have h2 := hgv_inj (a₁ := ⟨t1.val, by omega⟩) (a₂ := ⟨t2.val, by omega⟩) h1
        exact Fin.ext (Fin.mk.inj h2)), card_univ, Fintype.card_fin]
    have hEp_disj : Disjoint Ep1 Ep2 := by
      apply disjoint_left.mpr
      intro q h1 h2
      rcases mem_image.mp h1 with ⟨t1, _, rfl⟩
      rcases mem_image.mp h2 with ⟨t2, _, heq⟩
      have h1' := Fin.mk.inj (hgv_inj (a₁ := ⟨t2.val + 1, by omega⟩) (a₂ := ⟨t1.val, by omega⟩) (congrArg Prod.fst heq))
      have h2' := Fin.mk.inj (hgv_inj (a₁ := ⟨t2.val, by omega⟩) (a₂ := ⟨t1.val + 1, by omega⟩) (congrArg Prod.snd heq))
      omega
    have haS : a ∈ S := List.mem_toFinset.mpr (SimpleGraph.Walk.start_mem_support p)
    have hbS : b ∈ S := List.mem_toFinset.mpr (SimpleGraph.Walk.end_mem_support p)
    have hE_all_disj1 : Disjoint (Ep1 ∪ Ep2) (Ea1 ∪ Ea2 ∪ (Eb1 ∪ Eb2)) := by
      apply disjoint_left.mpr
      intro q h1 h2
      have hqS : q.1 ∈ S ∧ q.2 ∈ S := by
        rcases mem_union.mp h1 with h | h <;> rcases mem_image.mp h with ⟨t, _, rfl⟩
        · exact ⟨List.mem_toFinset.mpr (SimpleGraph.Walk.getVert_mem_support p _),
            List.mem_toFinset.mpr (SimpleGraph.Walk.getVert_mem_support p _)⟩
        · exact ⟨List.mem_toFinset.mpr (SimpleGraph.Walk.getVert_mem_support p _),
            List.mem_toFinset.mpr (SimpleGraph.Walk.getVert_mem_support p _)⟩
      rcases mem_union.mp h2 with ha | hb
      · rcases mem_union.mp ha with h | h <;> rcases mem_image.mp h with ⟨x, hx, rfl⟩
        · exact hXa_notS x hx hqS.2
        · exact hXa_notS x hx hqS.1
      · rcases mem_union.mp hb with h | h <;> rcases mem_image.mp h with ⟨y, hy, rfl⟩
        · exact hXb_notS y hy hqS.2
        · exact hXb_notS y hy hqS.1
    have hEa_disj : Disjoint Ea1 Ea2 := disjoint_left.mpr fun q h1 h2 => by
      rcases mem_image.mp h1 with ⟨x, hx, rfl⟩
      rcases mem_image.mp h2 with ⟨y, hy, heq⟩
      have hya : y = a := (Prod.mk.inj heq).1
      exact hXa_notS y hy (hya ▸ haS)
    have hEb_disj : Disjoint Eb1 Eb2 := disjoint_left.mpr fun q h1 h2 => by
      rcases mem_image.mp h1 with ⟨x, hx, rfl⟩
      rcases mem_image.mp h2 with ⟨y, hy, heq⟩
      have hyb : y = b := (Prod.mk.inj heq).1
      exact hXb_notS y hy (hyb ▸ hbS)
    have hEab_disj : Disjoint (Ea1 ∪ Ea2) (Eb1 ∪ Eb2) := disjoint_left.mpr fun q h1 h2 => by
      rcases mem_union.mp h1 with h1' | h1' <;> rcases mem_image.mp h1' with ⟨x, hx, rfl⟩ <;>
        rcases mem_union.mp h2 with h2' | h2' <;> rcases mem_image.mp h2' with ⟨y, hy, heq⟩
      · exact hab (Prod.mk.inj heq).1.symm
      · have hya : y = a := (Prod.mk.inj heq).1
        exact hXb_notS y hy (hya ▸ haS)
      · have hxb : x = b := (Prod.mk.inj heq).1.symm
        exact hXa_notS x hx (hxb ▸ hbS)
      · exact hab (Prod.mk.inj heq).2.symm
    let E := (Ep1 ∪ Ep2) ∪ ((Ea1 ∪ Ea2) ∪ (Eb1 ∪ Eb2))
    have hlt := hQ_sub c (fun i => by simp only [c]; split_ifs <;> norm_num) ⟨a, by simp [c, haS]⟩ E (by
      intro q hq
      rcases mem_union.mp hq with hp' | hab'
      · rcases mem_union.mp hp' with h1 | h2
        · rcases mem_image.mp h1 with ⟨t, _, rfl⟩; exact p.adj_getVert_succ t.2
        · rcases mem_image.mp h2 with ⟨t, _, rfl⟩; exact (p.adj_getVert_succ t.2).symm
      · rcases mem_union.mp hab' with ha' | hb'
        · rcases mem_union.mp ha' with h1 | h1 <;> rcases mem_image.mp h1 with ⟨x, hx, rfl⟩
          · exact hmem_nb.mp (mem_sdiff.mp (hXa_sub hx)).1
          · exact (hmem_nb.mp (mem_sdiff.mp (hXa_sub hx)).1).symm
        · rcases mem_union.mp hb' with h1 | h1 <;> rcases mem_image.mp h1 with ⟨y, hy, rfl⟩
          · exact hmem_nb.mp (mem_sdiff.mp (hXb_sub hy)).1
          · exact (hmem_nb.mp (mem_sdiff.mp (hXb_sub hy)).1).symm)
    have hlhs : ∑ q ∈ E, c q.1 * c q.2 = 8 * (p.length : ℝ) + 16 := by
      simp only [E]
      rw [sum_union hE_all_disj1, sum_union hEp_disj, sum_union hEab_disj,
        sum_union hEa_disj, sum_union hEb_disj]
      have s1 : ∑ q ∈ Ep1, c q.1 * c q.2 = 4 * (p.length : ℝ) := by
        have h : ∀ q ∈ Ep1, c q.1 * c q.2 = 4 := fun q hq => by
          rcases mem_image.mp hq with ⟨t, _, rfl⟩
          have m1 : p.getVert t.val ∈ S := List.mem_toFinset.mpr (SimpleGraph.Walk.getVert_mem_support p _)
          have m2 : p.getVert (t.val + 1) ∈ S := List.mem_toFinset.mpr (SimpleGraph.Walk.getVert_mem_support p _)
          simp [c, m1, m2]; norm_num
        rw [sum_congr rfl h, sum_const, nsmul_eq_mul, hEp1_card]; ring
      have s2 : ∑ q ∈ Ep2, c q.1 * c q.2 = 4 * (p.length : ℝ) := by
        have h : ∀ q ∈ Ep2, c q.1 * c q.2 = 4 := fun q hq => by
          rcases mem_image.mp hq with ⟨t, _, rfl⟩
          have m1 : p.getVert t.val ∈ S := List.mem_toFinset.mpr (SimpleGraph.Walk.getVert_mem_support p _)
          have m2 : p.getVert (t.val + 1) ∈ S := List.mem_toFinset.mpr (SimpleGraph.Walk.getVert_mem_support p _)
          simp [c, m1, m2]; norm_num
        rw [sum_congr rfl h, sum_const, nsmul_eq_mul, hEp2_card]; ring
      have sa1 : ∑ q ∈ Ea1, c q.1 * c q.2 = 4 := by
        rw [sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
        have h : ∀ x ∈ Xa, c a * c x = 2 := fun x hx => by
          simp [c, haS, hXa_notS x hx, hx]
        rw [sum_congr rfl h, sum_const, nsmul_eq_mul, hXa_card]; norm_num
      have sa2 : ∑ q ∈ Ea2, c q.1 * c q.2 = 4 := by
        rw [sum_image (fun _ _ _ _ h => (Prod.mk.inj h).1)]
        have h : ∀ x ∈ Xa, c x * c a = 2 := fun x hx => by
          simp [c, haS, hXa_notS x hx, hx]
        rw [sum_congr rfl h, sum_const, nsmul_eq_mul, hXa_card]; norm_num
      have sb1 : ∑ q ∈ Eb1, c q.1 * c q.2 = 4 := by
        rw [sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
        have h : ∀ y ∈ Xb, c b * c y = 2 := fun y hy => by
          simp [c, hbS, hXb_notS y hy, hy]
        rw [sum_congr rfl h, sum_const, nsmul_eq_mul, hXb_card]; norm_num
      have sb2 : ∑ q ∈ Eb2, c q.1 * c q.2 = 4 := by
        rw [sum_image (fun _ _ _ _ h => (Prod.mk.inj h).1)]
        have h : ∀ y ∈ Xb, c y * c b = 2 := fun y hy => by
          simp [c, hbS, hXb_notS y hy, hy]
        rw [sum_congr rfl h, sum_const, nsmul_eq_mul, hXb_card]; norm_num
      rw [s1, s2, sa1, sa2, sb1, sb2]; ring
    have hrhs : ∑ i : Fin k, c i ^ 2 = 4 * (p.length : ℝ) + 8 := by
      have hSX : Disjoint S (Xa ∪ Xb) := disjoint_left.mpr fun z hzS hzX => by
        rcases mem_union.mp hzX with h | h
        · exact hXa_notS z h hzS
        · exact hXb_notS z h hzS
      rw [← sum_subset (subset_univ (S ∪ (Xa ∪ Xb)))]
      · rw [sum_union hSX]
        have hS4 : ∑ i ∈ S, c i ^ 2 = 4 * (S.card : ℝ) := by
          have h : ∀ i ∈ S, c i ^ 2 = 4 := fun i hi => by simp [c, hi]; norm_num
          rw [sum_congr rfl h, sum_const, nsmul_eq_mul]; ring
        have hX1 : ∑ i ∈ Xa ∪ Xb, c i ^ 2 = 4 := by
          have h : ∀ i ∈ Xa ∪ Xb, c i ^ 2 = 1 := fun i hi => by
            have hiS : i ∉ S := fun h => disjoint_left.mp hSX h hi
            rcases mem_union.mp hi with h | h <;> simp [c, hiS, h]
          rw [sum_congr rfl h, sum_const, nsmul_eq_mul, mul_one, card_union_of_disjoint hX_disj,
            hXa_card, hXb_card]; norm_num
        rw [hS4, hX1, hScard]; push_cast; ring
      · intro i _ hi
        simp only [mem_union, not_or] at hi
        simp [c, hi.1, hi.2.1, hi.2.2]
    rw [hlhs, hrhs] at hlt
    linarith
  exact ⟨hG_tree, hdeg_le_3, hat_most_one_deg3⟩

lemma tree_case_D_short_arms {k : ℕ} (hk : 12 ≤ k)
    (α : Fin k → EuclideanSpace ℝ (Fin 157))
    (hdiag : ∀ i, inner ℝ (α i) (α i) = 2)
    (hoff : ∀ i j, i ≠ j → inner ℝ (α i) (α j) = 0 ∨ inner ℝ (α i) (α j) = -1)
    (hind : LinearIndependent ℝ α)
    (G : SimpleGraph (Fin k)) [DecidableRel G.Adj]
    (hG_adj : ∀ i j, G.Adj i j ↔ inner ℝ (α i) (α j) = -1)
    (hG_tree : G.IsTree)
    (hdeg_le_3 : ∀ v : Fin k, (G.neighborFinset v).card ≤ 3)
    (hat_most_one_deg3 : ∀ a b : Fin k,
      (G.neighborFinset a).card = 3 → (G.neighborFinset b).card = 3 → a = b)
    (c0 : Fin k) (hc0_deg : (G.neighborFinset c0).card = 3) :
    let P : (u : Fin k) → {p : G.Walk c0 u // p.IsPath} := fun u =>
      ⟨(hG_tree.existsUnique_path c0 u).choose, (hG_tree.existsUnique_path c0 u).choose_spec.1⟩
    let arm : Fin k → Finset (Fin k) := fun u =>
      (univ.erase c0).filter (fun v => (P v).1.getVert 1 = u)
    ∃ w1 w2 w3 : Fin k, w1 ≠ w2 ∧ w1 ≠ w3 ∧ w2 ≠ w3 ∧
      G.neighborFinset c0 = {w1, w2, w3} ∧
      (arm w1).card = 1 ∧ (arm w2).card = 1 ∧ (arm w3).card = k - 3 ∧
      (∀ u ∈ G.neighborFinset c0, (arm u).image (fun v => (P v).1.length) = Finset.Icc 1 (arm u).card) ∧
      (∀ u ∈ G.neighborFinset c0, ∀ d : ℕ, ∀ v1 ∈ arm u, ∀ v2 ∈ arm u,
        (P v1).1.length = d → (P v2).1.length = d → v1 = v2) ∧
      (∀ u ∈ G.neighborFinset c0, ∀ v1 ∈ arm u, ∀ v2 ∈ arm u,
        (P v2).1.length = (P v1).1.length + 1 → G.Adj v1 v2) ∧
      (∀ u ∈ G.neighborFinset c0, u ∈ arm u ∧ (P u).1.length = 1) ∧
      (∀ v : Fin k, v ≠ c0 → (P v).1.getVert 1 ∈ G.neighborFinset c0) ∧
      (∀ x y : Fin k, x ≠ y → Disjoint (arm x) (arm y)) ∧
      (∀ u ∈ G.neighborFinset c0, ∀ v ∈ arm u,
        ∀ w : Fin k, G.Adj v w → (P w).1.length = (P v).1.length + 1 → w ∈ arm u) := by
    classical
    intro P arm
    have hmem_nb : ∀ {u w : Fin k}, w ∈ G.neighborFinset u ↔ G.Adj u w := fun {u w} =>
      SimpleGraph.mem_neighborFinset G u w
    have huniq : ∀ {u v : Fin k} (p q : G.Walk u v), p.IsPath → q.IsPath → p = q :=
      fun p q hp hq => (hG_tree.existsUnique_path _ _).unique hp hq
    have htree_edge := tree_edge_dichotomy G hG_tree
    have hother_deg : ∀ v : Fin k, v ≠ c0 → (G.neighborFinset v).card ≤ 2 := by
      intro v hvc
      have hle := hdeg_le_3 v
      have hne3 : (G.neighborFinset v).card ≠ 3 := fun h3 => hvc (hat_most_one_deg3 v c0 h3 hc0_deg)
      omega
    have hPc0 : (P c0).1.length = 0 := by
      have : (P c0).1 = SimpleGraph.Walk.nil := huniq _ _ (P c0).2 SimpleGraph.Walk.IsPath.nil
      rw [this]; rfl
    have hPlen_pos : ∀ v : Fin k, v ≠ c0 → 1 ≤ (P v).1.length := by
      intro v hv
      cases h : (P v).1 with
      | nil => exact absurd rfl hv
      | cons _ _ => simp
    -- Pick the 3 distinct neighbors of c0
    obtain ⟨u1, u2, u3, hu12, hu13, hu23, hnb_eq⟩ :
        ∃ u1 u2 u3 : Fin k, u1 ≠ u2 ∧ u1 ≠ u3 ∧ u2 ≠ u3 ∧ G.neighborFinset c0 = {u1, u2, u3} := by
      rw [Finset.card_eq_three] at hc0_deg
      exact hc0_deg
    have hfirst_nb : ∀ v : Fin k, v ≠ c0 → (P v).1.getVert 1 ∈ G.neighborFinset c0 := by
      intro v hv
      have h1 := hPlen_pos v hv
      have hadj : G.Adj c0 ((P v).1.getVert 1) := by
        have h := (P v).1.adj_getVert_succ (show 0 < (P v).1.length by omega)
        rwa [SimpleGraph.Walk.getVert_zero] at h
      exact hmem_nb.mpr hadj
    have hu_in_arm : ∀ u ∈ G.neighborFinset c0, u ∈ arm u ∧ (P u).1.length = 1 := by
      intro u hu
      have hadj : G.Adj c0 u := hmem_nb.mp hu
      have hpu : (P u).1 = SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil :=
        huniq _ _ (P u).2 (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hadj.ne]))
      refine ⟨mem_filter.mpr ⟨mem_erase.mpr ⟨hadj.ne', mem_univ _⟩, ?_⟩, ?_⟩
      · rw [hpu]; rfl
      · rw [hpu]; rfl
    -- Parent of v ∈ arm u at length d+1 (d ≥ 1) is in arm u at length d; and at most 1 child per vertex in arm u!
    have harm_step : ∀ u ∈ G.neighborFinset c0, ∀ v ∈ arm u,
        ∀ w : Fin k, G.Adj v w → (P w).1.length = (P v).1.length + 1 → w ∈ arm u := by
      intro u _ v hv w hvw hlen
      have hwc : w ≠ c0 := by intro h; subst h; rw [hPc0] at hlen; omega
      have hcat : (P w).1 = (P v).1.concat hvw := by
        rcases htree_edge c0 v w hvw with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact h1
        · change (P v).1.length = (P w).1.length + 1 at h2; omega
      have hgv1 : (P w).1.getVert 1 = (P v).1.getVert 1 := by
        rw [hcat, SimpleGraph.Walk.concat_eq_append, SimpleGraph.Walk.getVert_append]
        have hvc : v ≠ c0 := (mem_erase.mp (mem_filter.mp hv).1).1
        have hp1 := hPlen_pos v hvc
        by_cases hgt1 : 1 < (P v).1.length
        · rw [if_pos hgt1]
        · rw [if_neg hgt1]
          have heq1 : (P v).1.length = 1 := by omega
          rw [heq1, Nat.sub_self, SimpleGraph.Walk.getVert_zero]
          conv_rhs => rw [← heq1, SimpleGraph.Walk.getVert_length]
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨hwc, mem_univ _⟩, hgv1.trans (mem_filter.mp hv).2⟩
    have harm_par : ∀ u ∈ G.neighborFinset c0, ∀ v ∈ arm u, 2 ≤ (P v).1.length →
        ∃ par ∈ arm u, G.Adj par v ∧ (P par).1.length + 1 = (P v).1.length := by
      intro u _ v hv h2
      let par := (P v).1.getVert ((P v).1.length - 1)
      have hpar_adj : G.Adj par v := by
        have h := (P v).1.adj_getVert_succ (show (P v).1.length - 1 < (P v).1.length by omega)
        rwa [show (P v).1.length - 1 + 1 = (P v).1.length by omega,
          SimpleGraph.Walk.getVert_length] at h
      have hpar_len : (P par).1.length + 1 = (P v).1.length := by
        have hsupp : par ∈ (P v).1.support := SimpleGraph.Walk.getVert_mem_support _ _
        have htake : (P v).1.takeUntil par hsupp = (P par).1 :=
          huniq _ _ ((P v).2.takeUntil hsupp) (P par).2
        have hdrop : (P v).1.dropUntil par hsupp = SimpleGraph.Walk.cons hpar_adj SimpleGraph.Walk.nil :=
          huniq _ _ ((P v).2.dropUntil hsupp)
            (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hpar_adj.ne]))
        have hsp := congrArg SimpleGraph.Walk.length (SimpleGraph.Walk.take_spec (P v).1 hsupp)
        rw [SimpleGraph.Walk.length_append, htake, hdrop] at hsp
        simpa using hsp
      have hpar_ne : par ≠ c0 := by intro h; rw [h, hPc0] at hpar_len; omega
      have hcat : (P v).1 = (P par).1.concat hpar_adj := by
        rcases htree_edge c0 par v hpar_adj with ⟨h1, _⟩ | ⟨_, h2'⟩
        · exact h1
        · change (P par).1.length = (P v).1.length + 1 at h2'; omega
      have hgv1 : (P par).1.getVert 1 = (P v).1.getVert 1 := by
        have h1 : (P v).1.getVert 1 = (P par).1.getVert 1 := by
          rw [hcat, SimpleGraph.Walk.concat_eq_append, SimpleGraph.Walk.getVert_append]
          by_cases hgt1 : 1 < (P par).1.length
          · rw [if_pos hgt1]
          · rw [if_neg hgt1]
            have heq1 : (P par).1.length = 1 := by omega
            rw [heq1, Nat.sub_self, SimpleGraph.Walk.getVert_zero]
            conv_rhs => rw [← heq1, SimpleGraph.Walk.getVert_length]
        exact h1.symm
      exact ⟨par, mem_filter.mpr ⟨mem_erase.mpr ⟨hpar_ne, mem_univ _⟩, hgv1.trans (mem_filter.mp hv).2⟩,
        hpar_adj, hpar_len⟩
    -- At most one vertex in arm u at any distance d ≥ 1!
    have harm_uniq : ∀ u ∈ G.neighborFinset c0, ∀ d : ℕ, ∀ v1 ∈ arm u, ∀ v2 ∈ arm u,
        (P v1).1.length = d → (P v2).1.length = d → v1 = v2 := by
      intro u hu d
      induction d with
      | zero =>
        intro v1 hv1 _ _ h1 _
        have := hPlen_pos v1 (mem_erase.mp (mem_filter.mp hv1).1).1; omega
      | succ d ih =>
        cases d with
        | zero =>
          intro v1 hv1 v2 hv2 h1 h2
          have h1' : (P v1).1.length = 1 := h1
          have h2' : (P v2).1.length = 1 := h2
          have e1 : v1 = u := by
            have := (mem_filter.mp hv1).2
            rw [← h1', SimpleGraph.Walk.getVert_length] at this; exact this
          have e2 : v2 = u := by
            have := (mem_filter.mp hv2).2
            rw [← h2', SimpleGraph.Walk.getVert_length] at this; exact this
          rw [e1, e2]
        | succ d' =>
          intro v1 hv1 v2 hv2 h1 h2
          obtain ⟨p1, hp1, hadj1, hlen1⟩ := harm_par u hu v1 hv1 (by omega)
          obtain ⟨p2, hp2, hadj2, hlen2⟩ := harm_par u hu v2 hv2 (by omega)
          have hpeq : p1 = p2 := ih p1 hp1 p2 hp2 (by omega) (by omega)
          subst hpeq
          -- p1 ≠ c0 has degree ≤ 2, and has a neighbor of length d' (either c0 if d'=0 or par p1 if d'≥1)!
          have hp1_ne : p1 ≠ c0 := (mem_erase.mp (mem_filter.mp hp1).1).1
          have hpar0 : ∃ q0 : Fin k, G.Adj p1 q0 ∧ (P q0).1.length = d' := by
            by_cases hd0 : d' = 0
            · subst hd0
              have hp1u : p1 = u := by
                have := (mem_filter.mp hp1).2
                have hlen_p1 : (P p1).1.length = 1 := by omega
                rw [← hlen_p1, SimpleGraph.Walk.getVert_length] at this; exact this
              subst hp1u
              exact ⟨c0, (hmem_nb.mp hu).symm, hPc0⟩
            · obtain ⟨q0, _, hqadj, hqlen⟩ := harm_par u hu p1 hp1 (by omega)
              exact ⟨q0, hqadj.symm, by omega⟩
          obtain ⟨q0, hq0_adj, hq0_len⟩ := hpar0
          by_contra hv12
          have hq1 : q0 ≠ v1 := fun h => by subst h; omega
          have hq2 : q0 ≠ v2 := fun h => by subst h; omega
          have hsub3 : ({q0, v1, v2} : Finset (Fin k)) ⊆ G.neighborFinset p1 := by
            intro x hx
            simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl | rfl
            · exact hmem_nb.mpr hq0_adj
            · exact hmem_nb.mpr hadj1
            · exact hmem_nb.mpr hadj2
          have hc3 : ({q0, v1, v2} : Finset (Fin k)).card = 3 := by
            rw [card_insert_of_notMem (by simp [hq1, hq2]), card_insert_of_notMem (by simp [hv12]),
              card_singleton]
          have hle2 := hother_deg p1 hp1_ne
          have hle := card_le_card hsub3
          omega
    -- Hence v ↦ (P v).1.length maps arm u bijectively onto Icc 1 (arm u).card!
    have harm_bij : ∀ u ∈ G.neighborFinset c0,
        (arm u).image (fun v => (P v).1.length) = Finset.Icc 1 (arm u).card := by
      intro u hu
      have hinj : Set.InjOn (fun v => (P v).1.length) (arm u : Set (Fin k)) :=
        fun v1 hv1 v2 hv2 heq => harm_uniq u hu _ v1 hv1 v2 hv2 heq rfl
      have hcard_img : ((arm u).image (fun v => (P v).1.length)).card = (arm u).card :=
        card_image_of_injOn hinj
      have hdown : ∀ d, 1 ≤ d → d + 1 ∈ (arm u).image (fun v => (P v).1.length) →
          d ∈ (arm u).image (fun v => (P v).1.length) := by
        intro d hd hmem
        rcases mem_image.mp hmem with ⟨v, hv, hlen⟩
        obtain ⟨par, hpar, _, hplen⟩ := harm_par u hu v hv (by omega)
        exact mem_image.mpr ⟨par, hpar, by omega⟩
      have hge1 : ∀ x ∈ (arm u).image (fun v => (P v).1.length), 1 ≤ x := by
        intro x hx; rcases mem_image.mp hx with ⟨v, hv, rfl⟩
        exact hPlen_pos v (mem_erase.mp (mem_filter.mp hv).1).1
      -- Any downward-closed subset of ℕ≥1 of card m equals Icc 1 m!
      have hsub_icc : ∀ x ∈ (arm u).image (fun v => (P v).1.length), x ≤ (arm u).card := by
        intro x hx
        have hIcc_sub : Finset.Icc 1 x ⊆ (arm u).image (fun v => (P v).1.length) := by
          intro y hy
          obtain ⟨hy1, hyx⟩ := Finset.mem_Icc.mp hy
          have hstep : ∀ t, t ≤ x - 1 → x - t ∈ (arm u).image (fun v => (P v).1.length) := by
            intro t
            induction t with
            | zero => intro _; simpa using hx
            | succ t ih =>
              intro ht
              have hprev := ih (by omega)
              have h1 : x - (t + 1) + 1 = x - t := by omega
              exact hdown (x - (t + 1)) (by omega) (h1 ▸ hprev)
          have hxy : x - (x - y) = y := by omega
          exact hxy ▸ hstep (x - y) (by omega)
        have hc := card_le_card hIcc_sub
        rw [Nat.card_Icc, hcard_img] at hc
        omega
      apply eq_of_subset_of_card_le
      · intro x hx; exact Finset.mem_Icc.mpr ⟨hge1 x hx, hsub_icc x hx⟩
      · rw [Nat.card_Icc, hcard_img]; omega
    -- Helper: retrieve the unique vertex in arm u at distance d (1 ≤ d ≤ (arm u).card), with adjacency!
    have harm_vert : ∀ u ∈ G.neighborFinset c0, ∀ d : ℕ, 1 ≤ d → d ≤ (arm u).card →
        ∃ v ∈ arm u, (P v).1.length = d := by
      intro u hu d hd1 hd2
      have hmem : d ∈ (arm u).image (fun v => (P v).1.length) := by
        rw [harm_bij u hu]; exact Finset.mem_Icc.mpr ⟨hd1, hd2⟩
      exact mem_image.mp hmem
    have harm_adj_step : ∀ u ∈ G.neighborFinset c0, ∀ v1 ∈ arm u, ∀ v2 ∈ arm u,
        (P v2).1.length = (P v1).1.length + 1 → G.Adj v1 v2 := by
      intro u hu v1 hv1 v2 hv2 hlen
      have h1 := hPlen_pos v1 (mem_erase.mp (mem_filter.mp hv1).1).1
      obtain ⟨par, hpar, hadj, hplen⟩ := harm_par u hu v2 hv2 (by omega)
      have heq : par = v1 := harm_uniq u hu (P v1).1.length par hpar v1 hv1 (by omega) rfl
      exact heq ▸ hadj
    -- Sort the 3 neighbors (w1, w2, w3) so (arm w1).card ≤ (arm w2).card ≤ (arm w3).card
    obtain ⟨w1, w2, w3, hw12, hw13, hw23, hwnb, ha12, ha23⟩ :
        ∃ w1 w2 w3 : Fin k, w1 ≠ w2 ∧ w1 ≠ w3 ∧ w2 ≠ w3 ∧ G.neighborFinset c0 = {w1, w2, w3} ∧
          (arm w1).card ≤ (arm w2).card ∧ (arm w2).card ≤ (arm w3).card := by
      have hsort : ∀ (x y z : Fin k), x ≠ y → x ≠ z → y ≠ z → G.neighborFinset c0 = {x, y, z} →
          ∃ w1 w2 w3, w1 ≠ w2 ∧ w1 ≠ w3 ∧ w2 ≠ w3 ∧ G.neighborFinset c0 = {w1, w2, w3} ∧
            (arm w1).card ≤ (arm w2).card ∧ (arm w2).card ≤ (arm w3).card := by
        intro x y z hxy hxz hyz hset
        by_cases c1 : (arm x).card ≤ (arm y).card
        · by_cases c2 : (arm y).card ≤ (arm z).card
          · exact ⟨x, y, z, hxy, hxz, hyz, hset, c1, c2⟩
          · by_cases c3 : (arm x).card ≤ (arm z).card
            · exact ⟨x, z, y, hxz, hxy, hyz.symm, by rw [hset]; ext; simp; tauto, c3, by omega⟩
            · exact ⟨z, x, y, hxz.symm, hyz.symm, hxy, by rw [hset]; ext; simp; tauto, by omega, c1⟩
        · by_cases c2 : (arm x).card ≤ (arm z).card
          · exact ⟨y, x, z, hxy.symm, hyz, hxz, by rw [hset]; ext; simp; tauto, by omega, c2⟩
          · by_cases c3 : (arm y).card ≤ (arm z).card
            · exact ⟨y, z, x, hyz, hxy.symm, hxz.symm, by rw [hset]; ext; simp; tauto, c3, by omega⟩
            · exact ⟨z, y, x, hyz.symm, hxz.symm, hxy.symm, by rw [hset]; ext; simp; tauto, by omega, by omega⟩
      exact hsort u1 u2 u3 hu12 hu13 hu23 hnb_eq
    have hw1_nb : w1 ∈ G.neighborFinset c0 := by rw [hwnb]; simp
    have hw2_nb : w2 ∈ G.neighborFinset c0 := by rw [hwnb]; simp
    have hw3_nb : w3 ∈ G.neighborFinset c0 := by rw [hwnb]; simp
    have harm_disj : ∀ x y : Fin k, x ≠ y → Disjoint (arm x) (arm y) := fun x y hxy =>
      disjoint_left.mpr fun v hv1 hv2 => hxy ((mem_filter.mp hv1).2.symm.trans (mem_filter.mp hv2).2)
    have hsum_arms : 1 + (arm w1).card + (arm w2).card + (arm w3).card = k := by
      have hunion : arm w1 ∪ arm w2 ∪ arm w3 = univ.erase c0 := by
        ext v
        simp only [mem_union, arm, mem_filter, mem_erase, mem_univ, and_true]
        constructor
        · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
        · intro hvc
          have hmem := hfirst_nb v hvc
          rw [hwnb] at hmem
          simp only [mem_insert, mem_singleton] at hmem
          rcases hmem with h | h | h
          · exact Or.inl (Or.inl ⟨hvc, h⟩)
          · exact Or.inl (Or.inr ⟨hvc, h⟩)
          · exact Or.inr ⟨hvc, h⟩
      have hc := congrArg Finset.card hunion
      rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨harm_disj w1 w3 hw13, harm_disj w2 w3 hw23⟩),
        card_union_of_disjoint (harm_disj w1 w2 hw12), card_erase_of_mem (mem_univ c0),
        card_univ, Fintype.card_fin] at hc
      omega
    have ha1_pos : 1 ≤ (arm w1).card := card_pos.mpr ⟨w1, (hu_in_arm w1 hw1_nb).1⟩
    -- Helper: distinctness of vertices via (arm_tag, distance) coordinates!
    have hne_c_arm : ∀ u ∈ G.neighborFinset c0, ∀ v ∈ arm u, c0 ≠ v := fun _ _ _ hv h =>
      (mem_erase.mp (mem_filter.mp hv).1).1 h.symm
    have hne_arms : ∀ u1' u2', u1' ≠ u2' → ∀ v1 ∈ arm u1', ∀ v2 ∈ arm u2', v1 ≠ v2 :=
      fun u1' u2' hne v1 hv1 v2 hv2 h => disjoint_left.mp (harm_disj u1' u2' hne) hv1 (h ▸ hv2)
    let tag : Fin k → ℕ × ℕ := fun v =>
      (if v = c0 then 0 else if v ∈ arm w1 then 1 else if v ∈ arm w2 then 2 else 3, (P v).1.length)
    have htag_c0 : tag c0 = (0, 0) := by simp [tag, hPc0]
    have htag_1 : ∀ v ∈ arm w1, tag v = (1, (P v).1.length) := fun v hv => by
      simp [tag, (hne_c_arm w1 hw1_nb v hv).symm, hv]
    have htag_2 : ∀ v ∈ arm w2, tag v = (2, (P v).1.length) := fun v hv => by
      have hn1 : v ∉ arm w1 := fun h1 => disjoint_left.mp (harm_disj w1 w2 hw12) h1 hv
      simp [tag, (hne_c_arm w2 hw2_nb v hv).symm, hn1, hv]
    have htag_3 : ∀ v ∈ arm w3, tag v = (3, (P v).1.length) := fun v hv => by
      have hn1 : v ∉ arm w1 := fun h1 => disjoint_left.mp (harm_disj w1 w3 hw13) h1 hv
      have hn2 : v ∉ arm w2 := fun h2 => disjoint_left.mp (harm_disj w2 w3 hw23) h2 hv
      simp [tag, (hne_c_arm w3 hw3_nb v hv).symm, hn1, hn2]
    -- Rule out a1 ≥ 2 (Ẽ₆)
    have ha1_eq_1 : (arm w1).card = 1 := by
      by_contra hne1
      have ha1_2 : 2 ≤ (arm w1).card := by omega
      obtain ⟨x1, hx1, hx1d⟩ := harm_vert w1 hw1_nb 1 (by omega) (by omega)
      obtain ⟨x2, hx2, hx2d⟩ := harm_vert w1 hw1_nb 2 (by omega) (by omega)
      obtain ⟨y1, hy1, hy1d⟩ := harm_vert w2 hw2_nb 1 (by omega) (by omega)
      obtain ⟨y2, hy2, hy2d⟩ := harm_vert w2 hw2_nb 2 (by omega) (by omega)
      obtain ⟨z1, hz1, hz1d⟩ := harm_vert w3 hw3_nb 1 (by omega) (by omega)
      obtain ⟨z2, hz2, hz2d⟩ := harm_vert w3 hw3_nb 2 (by omega) (by omega)
      have hx1w : x1 = w1 := harm_uniq w1 hw1_nb 1 x1 hx1 w1 (hu_in_arm w1 hw1_nb).1 hx1d (hu_in_arm w1 hw1_nb).2
      have hy1w : y1 = w2 := harm_uniq w2 hw2_nb 1 y1 hy1 w2 (hu_in_arm w2 hw2_nb).1 hy1d (hu_in_arm w2 hw2_nb).2
      have hz1w : z1 = w3 := harm_uniq w3 hw3_nb 1 z1 hz1 w3 (hu_in_arm w3 hw3_nb).1 hz1d (hu_in_arm w3 hw3_nb).2
      have e_cx1 : G.Adj c0 x1 := hx1w ▸ hmem_nb.mp hw1_nb
      have e_cy1 : G.Adj c0 y1 := hy1w ▸ hmem_nb.mp hw2_nb
      have e_cz1 : G.Adj c0 z1 := hz1w ▸ hmem_nb.mp hw3_nb
      have e_x12 : G.Adj x1 x2 := harm_adj_step w1 hw1_nb x1 hx1 x2 hx2 (by omega)
      have e_y12 : G.Adj y1 y2 := harm_adj_step w2 hw2_nb y1 hy1 y2 hy2 (by omega)
      have e_z12 : G.Adj z1 z2 := harm_adj_step w3 hw3_nb z1 hz1 z2 hz2 (by omega)
      let f : Fin 7 → Fin k := ![c0, x1, x2, y1, y2, z1, z2]
      let w : Fin 7 → ℕ := ![3, 2, 1, 2, 1, 2, 1]
      let Es : List (Fin 7 × Fin 7) :=
        [(0,1),(1,0),(1,2),(2,1),(0,3),(3,0),(3,4),(4,3),(0,5),(5,0),(5,6),(6,5)]
      let tvals : Fin 7 → ℕ × ℕ := ![(0,0),(1,1),(1,2),(2,1),(2,2),(3,1),(3,2)]
      have htf : ∀ i : Fin 7, tag (f i) = tvals i := fun i => by
        fin_cases i
        · exact htag_c0
        · simp [f, tvals, htag_1 x1 hx1, hx1d]
        · simp [f, tvals, htag_1 x2 hx2, hx2d]
        · simp [f, tvals, htag_2 y1 hy1, hy1d]
        · simp [f, tvals, htag_2 y2 hy2, hy2d]
        · simp [f, tvals, htag_3 z1 hz1, hz1d]
        · simp [f, tvals, htag_3 z2 hz2, hz2d]
      have hfinj : Function.Injective f := fun a b hab => by
        have ht : tvals a = tvals b := by rw [← htf a, ← htf b, hab]
        exact (by decide : Function.Injective tvals) ht
      exact affine_subgraph_contra α hdiag hoff hind f w Es hfinj ⟨0, by decide⟩ (by decide) (by
        intro p hp
        simp only [Es, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact (hG_adj _ _).mp e_cx1
        · exact (hG_adj _ _).mp e_cx1.symm
        · exact (hG_adj _ _).mp e_x12
        · exact (hG_adj _ _).mp e_x12.symm
        · exact (hG_adj _ _).mp e_cy1
        · exact (hG_adj _ _).mp e_cy1.symm
        · exact (hG_adj _ _).mp e_y12
        · exact (hG_adj _ _).mp e_y12.symm
        · exact (hG_adj _ _).mp e_cz1
        · exact (hG_adj _ _).mp e_cz1.symm
        · exact (hG_adj _ _).mp e_z12
        · exact (hG_adj _ _).mp e_z12.symm) (by decide)
    -- Rule out a2 ≥ 3 (Ẽ₇)
    have ha2_le_2 : (arm w2).card ≤ 2 := by
      by_contra hgt2
      push Not at hgt2
      obtain ⟨x1, hx1, hx1d⟩ := harm_vert w1 hw1_nb 1 (by omega) (by omega)
      obtain ⟨y1, hy1, hy1d⟩ := harm_vert w2 hw2_nb 1 (by omega) (by omega)
      obtain ⟨y2, hy2, hy2d⟩ := harm_vert w2 hw2_nb 2 (by omega) (by omega)
      obtain ⟨y3, hy3, hy3d⟩ := harm_vert w2 hw2_nb 3 (by omega) (by omega)
      obtain ⟨z1, hz1, hz1d⟩ := harm_vert w3 hw3_nb 1 (by omega) (by omega)
      obtain ⟨z2, hz2, hz2d⟩ := harm_vert w3 hw3_nb 2 (by omega) (by omega)
      obtain ⟨z3, hz3, hz3d⟩ := harm_vert w3 hw3_nb 3 (by omega) (by omega)
      have hx1w : x1 = w1 := harm_uniq w1 hw1_nb 1 x1 hx1 w1 (hu_in_arm w1 hw1_nb).1 hx1d (hu_in_arm w1 hw1_nb).2
      have hy1w : y1 = w2 := harm_uniq w2 hw2_nb 1 y1 hy1 w2 (hu_in_arm w2 hw2_nb).1 hy1d (hu_in_arm w2 hw2_nb).2
      have hz1w : z1 = w3 := harm_uniq w3 hw3_nb 1 z1 hz1 w3 (hu_in_arm w3 hw3_nb).1 hz1d (hu_in_arm w3 hw3_nb).2
      have e_cx1 : G.Adj c0 x1 := hx1w ▸ hmem_nb.mp hw1_nb
      have e_cy1 : G.Adj c0 y1 := hy1w ▸ hmem_nb.mp hw2_nb
      have e_cz1 : G.Adj c0 z1 := hz1w ▸ hmem_nb.mp hw3_nb
      have e_y12 : G.Adj y1 y2 := harm_adj_step w2 hw2_nb y1 hy1 y2 hy2 (by omega)
      have e_y23 : G.Adj y2 y3 := harm_adj_step w2 hw2_nb y2 hy2 y3 hy3 (by omega)
      have e_z12 : G.Adj z1 z2 := harm_adj_step w3 hw3_nb z1 hz1 z2 hz2 (by omega)
      have e_z23 : G.Adj z2 z3 := harm_adj_step w3 hw3_nb z2 hz2 z3 hz3 (by omega)
      let f : Fin 8 → Fin k := ![c0, x1, y1, y2, y3, z1, z2, z3]
      let w : Fin 8 → ℕ := ![4, 2, 3, 2, 1, 3, 2, 1]
      let Es : List (Fin 8 × Fin 8) :=
        [(0,1),(1,0),(0,2),(2,0),(2,3),(3,2),(3,4),(4,3),(0,5),(5,0),(5,6),(6,5),(6,7),(7,6)]
      let tvals : Fin 8 → ℕ × ℕ := ![(0,0),(1,1),(2,1),(2,2),(2,3),(3,1),(3,2),(3,3)]
      have htf : ∀ i : Fin 8, tag (f i) = tvals i := fun i => by
        fin_cases i
        · exact htag_c0
        · simp [f, tvals, htag_1 x1 hx1, hx1d]
        · simp [f, tvals, htag_2 y1 hy1, hy1d]
        · simp [f, tvals, htag_2 y2 hy2, hy2d]
        · simp [f, tvals, htag_2 y3 hy3, hy3d]
        · simp [f, tvals, htag_3 z1 hz1, hz1d]
        · simp [f, tvals, htag_3 z2 hz2, hz2d]
        · simp [f, tvals, htag_3 z3 hz3, hz3d]
      have hfinj : Function.Injective f := fun a b hab => by
        have ht : tvals a = tvals b := by rw [← htf a, ← htf b, hab]
        exact (by decide : Function.Injective tvals) ht
      exact affine_subgraph_contra α hdiag hoff hind f w Es hfinj ⟨0, by decide⟩ (by decide) (by
        intro p hp
        simp only [Es, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact (hG_adj _ _).mp e_cx1
        · exact (hG_adj _ _).mp e_cx1.symm
        · exact (hG_adj _ _).mp e_cy1
        · exact (hG_adj _ _).mp e_cy1.symm
        · exact (hG_adj _ _).mp e_y12
        · exact (hG_adj _ _).mp e_y12.symm
        · exact (hG_adj _ _).mp e_y23
        · exact (hG_adj _ _).mp e_y23.symm
        · exact (hG_adj _ _).mp e_cz1
        · exact (hG_adj _ _).mp e_cz1.symm
        · exact (hG_adj _ _).mp e_z12
        · exact (hG_adj _ _).mp e_z12.symm
        · exact (hG_adj _ _).mp e_z23
        · exact (hG_adj _ _).mp e_z23.symm) (by decide)
    -- Rule out a2 = 2 (Ẽ₈, using k ≥ 12 => a3 ≥ 8 ≥ 5)
    have ha2_eq_1 : (arm w2).card = 1 := by
      by_contra hne1
      have ha2_2 : (arm w2).card = 2 := by omega
      have ha3_5 : 5 ≤ (arm w3).card := by omega
      obtain ⟨x1, hx1, hx1d⟩ := harm_vert w1 hw1_nb 1 (by omega) (by omega)
      obtain ⟨y1, hy1, hy1d⟩ := harm_vert w2 hw2_nb 1 (by omega) (by omega)
      obtain ⟨y2, hy2, hy2d⟩ := harm_vert w2 hw2_nb 2 (by omega) (by omega)
      obtain ⟨z1, hz1, hz1d⟩ := harm_vert w3 hw3_nb 1 (by omega) (by omega)
      obtain ⟨z2, hz2, hz2d⟩ := harm_vert w3 hw3_nb 2 (by omega) (by omega)
      obtain ⟨z3, hz3, hz3d⟩ := harm_vert w3 hw3_nb 3 (by omega) (by omega)
      obtain ⟨z4, hz4, hz4d⟩ := harm_vert w3 hw3_nb 4 (by omega) (by omega)
      obtain ⟨z5, hz5, hz5d⟩ := harm_vert w3 hw3_nb 5 (by omega) (by omega)
      have hx1w : x1 = w1 := harm_uniq w1 hw1_nb 1 x1 hx1 w1 (hu_in_arm w1 hw1_nb).1 hx1d (hu_in_arm w1 hw1_nb).2
      have hy1w : y1 = w2 := harm_uniq w2 hw2_nb 1 y1 hy1 w2 (hu_in_arm w2 hw2_nb).1 hy1d (hu_in_arm w2 hw2_nb).2
      have hz1w : z1 = w3 := harm_uniq w3 hw3_nb 1 z1 hz1 w3 (hu_in_arm w3 hw3_nb).1 hz1d (hu_in_arm w3 hw3_nb).2
      have e_cx1 : G.Adj c0 x1 := hx1w ▸ hmem_nb.mp hw1_nb
      have e_cy1 : G.Adj c0 y1 := hy1w ▸ hmem_nb.mp hw2_nb
      have e_cz1 : G.Adj c0 z1 := hz1w ▸ hmem_nb.mp hw3_nb
      have e_y12 : G.Adj y1 y2 := harm_adj_step w2 hw2_nb y1 hy1 y2 hy2 (by omega)
      have e_z12 : G.Adj z1 z2 := harm_adj_step w3 hw3_nb z1 hz1 z2 hz2 (by omega)
      have e_z23 : G.Adj z2 z3 := harm_adj_step w3 hw3_nb z2 hz2 z3 hz3 (by omega)
      have e_z34 : G.Adj z3 z4 := harm_adj_step w3 hw3_nb z3 hz3 z4 hz4 (by omega)
      have e_z45 : G.Adj z4 z5 := harm_adj_step w3 hw3_nb z4 hz4 z5 hz5 (by omega)
      let f : Fin 9 → Fin k := ![c0, x1, y1, y2, z1, z2, z3, z4, z5]
      let w : Fin 9 → ℕ := ![6, 3, 4, 2, 5, 4, 3, 2, 1]
      let Es : List (Fin 9 × Fin 9) :=
        [(0,1),(1,0),(0,2),(2,0),(2,3),(3,2),(0,4),(4,0),(4,5),(5,4),(5,6),(6,5),(6,7),(7,6),(7,8),(8,7)]
      let tvals : Fin 9 → ℕ × ℕ := ![(0,0),(1,1),(2,1),(2,2),(3,1),(3,2),(3,3),(3,4),(3,5)]
      have htf : ∀ i : Fin 9, tag (f i) = tvals i := fun i => by
        fin_cases i
        · exact htag_c0
        · simp [f, tvals, htag_1 x1 hx1, hx1d]
        · simp [f, tvals, htag_2 y1 hy1, hy1d]
        · simp [f, tvals, htag_2 y2 hy2, hy2d]
        · simp [f, tvals, htag_3 z1 hz1, hz1d]
        · simp [f, tvals, htag_3 z2 hz2, hz2d]
        · simp [f, tvals, htag_3 z3 hz3, hz3d]
        · simp [f, tvals, htag_3 z4 hz4, hz4d]
        · simp [f, tvals, htag_3 z5 hz5, hz5d]
      have hfinj : Function.Injective f := fun a b hab => by
        have ht : tvals a = tvals b := by rw [← htf a, ← htf b, hab]
        exact (by decide : Function.Injective tvals) ht
      exact affine_subgraph_contra α hdiag hoff hind f w Es hfinj ⟨0, by decide⟩ (by decide) (by
        intro p hp
        simp only [Es, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact (hG_adj _ _).mp e_cx1
        · exact (hG_adj _ _).mp e_cx1.symm
        · exact (hG_adj _ _).mp e_cy1
        · exact (hG_adj _ _).mp e_cy1.symm
        · exact (hG_adj _ _).mp e_y12
        · exact (hG_adj _ _).mp e_y12.symm
        · exact (hG_adj _ _).mp e_cz1
        · exact (hG_adj _ _).mp e_cz1.symm
        · exact (hG_adj _ _).mp e_z12
        · exact (hG_adj _ _).mp e_z12.symm
        · exact (hG_adj _ _).mp e_z23
        · exact (hG_adj _ _).mp e_z23.symm
        · exact (hG_adj _ _).mp e_z34
        · exact (hG_adj _ _).mp e_z34.symm
        · exact (hG_adj _ _).mp e_z45
        · exact (hG_adj _ _).mp e_z45.symm) (by decide)
    -- Now a1 = 1, a2 = 1, a3 = k - 3!
    have ha3_eq : (arm w3).card = k - 3 := by omega
    exact ⟨w1, w2, w3, hw12, hw13, hw23, hwnb, ha1_eq_1, ha2_eq_1, ha3_eq,
      harm_bij, harm_uniq, harm_adj_step, hu_in_arm, hfirst_nb, harm_disj, harm_step⟩

lemma tree_case_D_embedding {k : ℕ} (hk : 12 ≤ k)
    (α : Fin k → EuclideanSpace ℝ (Fin 157))
    (hdiag : ∀ i, inner ℝ (α i) (α i) = 2)
    (hoff : ∀ i j, i ≠ j → inner ℝ (α i) (α j) = 0 ∨ inner ℝ (α i) (α j) = -1)
    (hind : LinearIndependent ℝ α)
    (G : SimpleGraph (Fin k)) [DecidableRel G.Adj]
    (hG_adj : ∀ i j, G.Adj i j ↔ inner ℝ (α i) (α j) = -1)
    (hG_tree : G.IsTree)
    (hdeg_le_3 : ∀ v : Fin k, (G.neighborFinset v).card ≤ 3)
    (hat_most_one_deg3 : ∀ a b : Fin k,
      (G.neighborFinset a).card = 3 → (G.neighborFinset b).card = 3 → a = b)
    (c0 : Fin k) (hc0_deg : (G.neighborFinset c0).card = 3) :
    ∃ (m : ℕ) (_ : m ≤ k + 1) (β : Fin k → Fin m → ℤ),
      ∀ i j : Fin k, inner ℝ (α i) (α j) = ∑ t : Fin m, (β i t : ℝ) * (β j t : ℝ) := by
    classical
    let P : (u : Fin k) → {p : G.Walk c0 u // p.IsPath} := fun u =>
      ⟨(hG_tree.existsUnique_path c0 u).choose, (hG_tree.existsUnique_path c0 u).choose_spec.1⟩
    let arm : Fin k → Finset (Fin k) := fun u =>
      (univ.erase c0).filter (fun v => (P v).1.getVert 1 = u)
    have hmem_nb : ∀ {u w : Fin k}, w ∈ G.neighborFinset u ↔ G.Adj u w := fun {u w} =>
      SimpleGraph.mem_neighborFinset G u w
    have huniq : ∀ {u v : Fin k} (p q : G.Walk u v), p.IsPath → q.IsPath → p = q :=
      fun p q hp hq => (hG_tree.existsUnique_path _ _).unique hp hq
    have htree_edge := tree_edge_dichotomy G hG_tree
    obtain ⟨w1, w2, w3, hw12, hw13, hw23, hwnb, ha1_eq_1, ha2_eq_1, ha3_eq,
      harm_bij, harm_uniq, harm_adj_step, hu_in_arm, hfirst_nb, harm_disj, harm_step⟩ :=
      tree_case_D_short_arms hk α hdiag hoff hind G hG_adj hG_tree hdeg_le_3 hat_most_one_deg3 c0 hc0_deg
    have hw1_nb : w1 ∈ G.neighborFinset c0 := by rw [hwnb]; simp
    have hw2_nb : w2 ∈ G.neighborFinset c0 := by rw [hwnb]; simp
    have hw3_nb : w3 ∈ G.neighborFinset c0 := by rw [hwnb]; simp
    have hne_c_arm : ∀ u ∈ G.neighborFinset c0, ∀ v ∈ arm u, c0 ≠ v := fun _ _ _ hv h =>
      (mem_erase.mp (mem_filter.mp hv).1).1 h.symm
    have hne_arms : ∀ u1' u2', u1' ≠ u2' → ∀ v1 ∈ arm u1', ∀ v2 ∈ arm u2', v1 ≠ v2 :=
      fun u1' u2' hne v1 hv1 v2 hv2 h => disjoint_left.mp (harm_disj u1' u2' hne) hv1 (h ▸ hv2)
    have harm1_sing : arm w1 = {w1} := by
      apply eq_of_subset_of_card_le
      · intro v hv
        have hlen : (P v).1.length = 1 := by
          have hmem : (P v).1.length ∈ Finset.Icc 1 (arm w1).card := by
            rw [← harm_bij w1 hw1_nb]; exact mem_image.mpr ⟨v, hv, rfl⟩
          rw [ha1_eq_1] at hmem
          have := Finset.mem_Icc.mp hmem; omega
        exact mem_singleton.mpr (harm_uniq w1 hw1_nb 1 v hv w1 (hu_in_arm w1 hw1_nb).1 hlen (hu_in_arm w1 hw1_nb).2)
      · rw [card_singleton, ha1_eq_1]
    have harm2_sing : arm w2 = {w2} := by
      apply eq_of_subset_of_card_le
      · intro v hv
        have hlen : (P v).1.length = 1 := by
          have hmem : (P v).1.length ∈ Finset.Icc 1 (arm w2).card := by
            rw [← harm_bij w2 hw2_nb]; exact mem_image.mpr ⟨v, hv, rfl⟩
          rw [ha2_eq_1] at hmem
          have := Finset.mem_Icc.mp hmem; omega
        exact mem_singleton.mpr (harm_uniq w2 hw2_nb 1 v hv w2 (hu_in_arm w2 hw2_nb).1 hlen (hu_in_arm w2 hw2_nb).2)
      · rw [card_singleton, ha2_eq_1]
    have hv_cases : ∀ v : Fin k, c0 = v ∨ w1 = v ∨ w2 = v ∨ v ∈ arm w3 := by
      intro v
      by_cases hvc : v = c0
      · exact Or.inl hvc.symm
      · have hmem := hfirst_nb v hvc
        rw [hwnb] at hmem
        simp only [mem_insert, mem_singleton] at hmem
        rcases hmem with h1 | h2 | h3
        · have hv1 : v ∈ arm w1 := mem_filter.mpr ⟨mem_erase.mpr ⟨hvc, mem_univ _⟩, h1⟩
          rw [harm1_sing, mem_singleton] at hv1; exact Or.inr (Or.inl hv1.symm)
        · have hv2 : v ∈ arm w2 := mem_filter.mpr ⟨mem_erase.mpr ⟨hvc, mem_univ _⟩, h2⟩
          rw [harm2_sing, mem_singleton] at hv2; exact Or.inr (Or.inr (Or.inl hv2.symm))
        · exact Or.inr (Or.inr (Or.inr (mem_filter.mpr ⟨mem_erase.mpr ⟨hvc, mem_univ _⟩, h3⟩)))
    -- D_k coordinates in Fin k → ℤ:
    -- w1 ↦ e_0 + e_1, w2 ↦ e_0 - e_1, c0 ↦ -e_0 + e_2,
    -- v ∈ arm w3 (dist d ∈ 1..k-3) ↦ -e_{d+1} + e_{d+2}
    let β : Fin k → Fin k → ℤ := fun v t =>
      if v = w1 then (if t.val = 0 then 1 else if t.val = 1 then 1 else 0)
      else if v = w2 then (if t.val = 0 then 1 else if t.val = 1 then -1 else 0)
      else if v = c0 then (if t.val = 0 then -1 else if t.val = 2 then 1 else 0)
      else (if t.val = (P v).1.length + 1 then -1 else if t.val = (P v).1.length + 2 then 1 else 0)
    refine ⟨k, by omega, β, ?_⟩
    -- Helper: dot product of two standard 2-sparse vectors in Fin k → ℤ
    have hdot_two : ∀ (a1 a2 b1 b2 : ℕ) (s1 s2 r1 r2 : ℝ),
        a1 < k → a2 < k → a1 ≠ a2 → b1 < k → b2 < k → b1 ≠ b2 →
        ∑ t : Fin k, ((if t.val = a1 then s1 else if t.val = a2 then s2 else 0) *
          (if t.val = b1 then r1 else if t.val = b2 then r2 else 0)) =
        (if a1 = b1 then s1 * r1 else 0) + (if a1 = b2 then s1 * r2 else 0) +
        (if a2 = b1 then s2 * r1 else 0) + (if a2 = b2 then s2 * r2 else 0) := by
      intro a1 a2 b1 b2 s1 s2 r1 r2 ha1 ha2 ha12 hb1 hb2 hb12
      let fa1 : Fin k := ⟨a1, ha1⟩
      let fa2 : Fin k := ⟨a2, ha2⟩
      have hne : fa1 ≠ fa2 := fun h => ha12 (congrArg Fin.val h)
      rw [← sum_subset (subset_univ ({fa1, fa2} : Finset (Fin k))) (fun t _ ht => by
        simp only [mem_insert, mem_singleton, not_or] at ht
        have h1 : t.val ≠ a1 := fun h => ht.1 (Fin.ext h)
        have h2 : t.val ≠ a2 := fun h => ht.2 (Fin.ext h)
        simp [h1, h2])]
      rw [sum_insert (by simp [hne]), sum_singleton]
      simp only [fa1, fa2, if_true, if_neg ha12.symm]
      by_cases h11 : a1 = b1 <;> by_cases h12 : a1 = b2 <;>
        by_cases h21 : a2 = b1 <;> by_cases h22 : a2 = b2 <;>
        simp [h11, h12, h21, h22, hb12, hb12.symm]
    have hβ_cast : ∀ v t, (β v t : ℝ) =
        if v = w1 then (if t.val = 0 then 1 else if t.val = 1 then 1 else 0)
        else if v = w2 then (if t.val = 0 then 1 else if t.val = 1 then -1 else 0)
        else if v = c0 then (if t.val = 0 then -1 else if t.val = 2 then 1 else 0)
        else (if t.val = (P v).1.length + 1 then -1 else if t.val = (P v).1.length + 2 then 1 else 0) := by
      intro v t; simp only [β]; split_ifs <;> norm_num
    have hArm3_bounds : ∀ v ∈ arm w3, 1 ≤ (P v).1.length ∧ (P v).1.length ≤ k - 3 ∧
        v ≠ c0 ∧ v ≠ w1 ∧ v ≠ w2 := by
      intro v hv
      have hmem : (P v).1.length ∈ Finset.Icc 1 (k - 3) := by
        rw [← ha3_eq, ← harm_bij w3 hw3_nb]; exact mem_image.mpr ⟨v, hv, rfl⟩
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hmem
      exact ⟨h1, h2, (hne_c_arm w3 hw3_nb v hv).symm,
        (hne_arms w1 w3 hw13 w1 (hu_in_arm w1 hw1_nb).1 v hv).symm,
        (hne_arms w2 w3 hw23 w2 (hu_in_arm w2 hw2_nb).1 v hv).symm⟩
    have hc0_w1 : c0 ≠ w1 := hne_c_arm w1 hw1_nb w1 (hu_in_arm w1 hw1_nb).1
    have hc0_w2 : c0 ≠ w2 := hne_c_arm w2 hw2_nb w2 (hu_in_arm w2 hw2_nb).1
    have hinner_val : ∀ u v : Fin k, inner ℝ (α u) (α v) =
        if u = v then 2 else if G.Adj u v then -1 else 0 := by
      intro u v
      by_cases huv : u = v
      · subst huv; rw [if_pos rfl, hdiag]
      · rw [if_neg huv]
        rcases hoff u v huv with h0 | h1
        · have hna : ¬ G.Adj u v := by simp only [hG_adj, h0]; norm_num
          rw [if_neg hna, h0]
        · rw [if_pos ((hG_adj u v).mpr h1), h1]
    have harm3_adj_iff : ∀ v1 ∈ arm w3, ∀ v2 ∈ arm w3,
        G.Adj v1 v2 ↔ (P v1).1.length + 1 = (P v2).1.length ∨ (P v2).1.length + 1 = (P v1).1.length := by
      intro v1 hv1 v2 hv2
      constructor
      · intro hadj
        rcases htree_edge c0 v1 v2 hadj with ⟨_, h⟩ | ⟨_, h⟩
        · exact Or.inl h.symm
        · exact Or.inr h.symm
      · rintro (h | h)
        · exact harm_adj_step w3 hw3_nb v1 hv1 v2 hv2 h.symm
        · exact (harm_adj_step w3 hw3_nb v2 hv2 v1 hv1 h.symm).symm
    have hcw3_adj_iff : ∀ v ∈ arm w3, G.Adj c0 v ↔ (P v).1.length = 1 := by
      intro v hv
      constructor
      · intro hadj
        have hpv : (P v).1 = SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil :=
          huniq _ _ (P v).2 (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hadj.ne]))
        rw [hpv]; rfl
      · intro hlen
        have hv_eq : v = w3 := harm_uniq w3 hw3_nb 1 v hv w3 (hu_in_arm w3 hw3_nb).1 hlen (hu_in_arm w3 hw3_nb).2
        exact hv_eq ▸ hmem_nb.mp hw3_nb
    have hno_cross : ∀ x y : Fin k, x ∈ G.neighborFinset c0 → y ∈ G.neighborFinset c0 → x ≠ y →
        ∀ v1 ∈ arm x, ∀ v2 ∈ arm y, ¬ G.Adj v1 v2 := by
      intro x y hx hy hxy v1 hv1 v2 hv2 hadj
      rcases htree_edge c0 v1 v2 hadj with ⟨_, h⟩ | ⟨_, h⟩
      · exact disjoint_left.mp (harm_disj x y hxy) (harm_step x hx v1 hv1 v2 hadj h) hv2
      · exact disjoint_left.mp (harm_disj y x hxy.symm) (harm_step y hy v2 hv2 v1 hadj.symm h) hv1
    -- Now check all pairs (i, j) uniformly!
    intro i j
    simp_rw [hβ_cast]
    rw [hinner_val i j]
    rcases hv_cases i with rfl | rfl | rfl | hi3 <;> rcases hv_cases j with rfl | rfl | rfl | hj3
    · simp only [hc0_w1, hc0_w2, ite_false, ite_true]
      rw [hdot_two 0 2 0 2 (-1) 1 (-1) 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      norm_num
    · simp only [hc0_w1, hc0_w2, hw12, ite_false, ite_true, hmem_nb.mp hw1_nb]
      rw [hdot_two 0 2 0 1 (-1) 1 1 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      norm_num
    · simp only [hc0_w1, hc0_w2, hw12.symm, ite_false, ite_true, hmem_nb.mp hw2_nb]
      rw [hdot_two 0 2 0 1 (-1) 1 1 (-1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      norm_num
    · obtain ⟨h1, h2, hnc, hnw1, hnw2⟩ := hArm3_bounds j hj3
      simp only [hc0_w1, hc0_w2, hnc, hnc.symm, hnw1, hnw2, ite_false, ite_true, hcw3_adj_iff j hj3]
      rw [hdot_two 0 2 ((P j).1.length + 1) ((P j).1.length + 2) (-1) 1 (-1) 1
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      have h01 : 0 ≠ (P j).1.length + 1 := by omega
      have h02 : 0 ≠ (P j).1.length + 2 := by omega
      have h22 : 2 ≠ (P j).1.length + 2 := by omega
      by_cases hlen1 : (P j).1.length = 1
      · rw [if_pos hlen1, if_neg h01, if_neg h02, if_pos (by omega), if_neg h22]; norm_num
      · rw [if_neg hlen1, if_neg h01, if_neg h02, if_neg (by omega), if_neg h22]; norm_num
    · simp only [hc0_w1, hc0_w1.symm, hc0_w2, hw12, ite_false, ite_true,
        (hmem_nb.mp hw1_nb).symm]
      rw [hdot_two 0 1 0 2 1 1 (-1) 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      norm_num
    · simp only [ite_true]
      rw [hdot_two 0 1 0 1 1 1 1 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      norm_num
    · have hna : ¬ G.Adj w1 w2 := hno_cross w1 w2 hw1_nb hw2_nb hw12 w1 (hu_in_arm w1 hw1_nb).1
        w2 (hu_in_arm w2 hw2_nb).1
      simp only [hw12, hw12.symm, hna, ite_false, ite_true]
      rw [hdot_two 0 1 0 1 1 1 1 (-1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      norm_num
    · obtain ⟨h1, h2, hnc, hnw1, hnw2⟩ := hArm3_bounds j hj3
      have hna : ¬ G.Adj w1 j := hno_cross w1 w3 hw1_nb hw3_nb hw13 w1 (hu_in_arm w1 hw1_nb).1 j hj3
      simp only [hnw1, hnw1.symm, hnw2, hnc, hna, ite_false, ite_true]
      rw [hdot_two 0 1 ((P j).1.length + 1) ((P j).1.length + 2) 1 1 (-1) 1
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; norm_num
    · simp only [hc0_w1, hc0_w2, hc0_w2.symm, hw12.symm, ite_false, ite_true,
        (hmem_nb.mp hw2_nb).symm]
      rw [hdot_two 0 1 0 2 1 (-1) (-1) 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      norm_num
    · have hna : ¬ G.Adj w2 w1 := hno_cross w2 w1 hw2_nb hw1_nb hw12.symm w2 (hu_in_arm w2 hw2_nb).1
        w1 (hu_in_arm w1 hw1_nb).1
      simp only [hw12.symm, hna, ite_false, ite_true]
      rw [hdot_two 0 1 0 1 1 (-1) 1 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      norm_num
    · simp only [hw12.symm, ite_false, ite_true]
      rw [hdot_two 0 1 0 1 1 (-1) 1 (-1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      norm_num
    · obtain ⟨h1, h2, hnc, hnw1, hnw2⟩ := hArm3_bounds j hj3
      have hna : ¬ G.Adj w2 j := hno_cross w2 w3 hw2_nb hw3_nb hw23 w2 (hu_in_arm w2 hw2_nb).1 j hj3
      simp only [hw12.symm, hnw1, hnw2, hnw2.symm, hnc, hna, ite_false, ite_true]
      rw [hdot_two 0 1 ((P j).1.length + 1) ((P j).1.length + 2) 1 (-1) (-1) 1
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; norm_num
    · obtain ⟨h1, h2, hnc, hnw1, hnw2⟩ := hArm3_bounds i hi3
      have hadj : G.Adj i c0 ↔ (P i).1.length = 1 := by
        rw [G.adj_comm]; exact hcw3_adj_iff i hi3
      simp only [hc0_w1, hc0_w2, hnc, hnw1, hnw2, ite_false, ite_true, hadj]
      rw [hdot_two ((P i).1.length + 1) ((P i).1.length + 2) 0 2 (-1) 1 (-1) 1
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      have h10 : (P i).1.length + 1 ≠ 0 := by omega
      have h20 : (P i).1.length + 2 ≠ 0 := by omega
      have h22 : (P i).1.length + 2 ≠ 2 := by omega
      by_cases hlen1 : (P i).1.length = 1
      · rw [if_pos hlen1, if_neg h10, if_pos (by omega), if_neg h20, if_neg h22]; norm_num
      · rw [if_neg hlen1, if_neg h10, if_neg (by omega), if_neg h20, if_neg h22]; norm_num
    · obtain ⟨h1, h2, hnc, hnw1, hnw2⟩ := hArm3_bounds i hi3
      have hna : ¬ G.Adj i w1 := hno_cross w3 w1 hw3_nb hw1_nb hw13.symm i hi3 w1 (hu_in_arm w1 hw1_nb).1
      simp only [hnw1, hnw2, hnc, hna, ite_false, ite_true]
      rw [hdot_two ((P i).1.length + 1) ((P i).1.length + 2) 0 1 (-1) 1 1 1
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; norm_num
    · obtain ⟨h1, h2, hnc, hnw1, hnw2⟩ := hArm3_bounds i hi3
      have hna : ¬ G.Adj i w2 := hno_cross w3 w2 hw3_nb hw2_nb hw23.symm i hi3 w2 (hu_in_arm w2 hw2_nb).1
      simp only [hw12.symm, hnw1, hnw2, hnc, hna, ite_false, ite_true]
      rw [hdot_two ((P i).1.length + 1) ((P i).1.length + 2) 0 1 (-1) 1 1 (-1)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; norm_num
    · obtain ⟨hi1, hi2, hinc, hinw1, hinw2⟩ := hArm3_bounds i hi3
      obtain ⟨hj1, hj2, hjnc, hjnw1, hjnw2⟩ := hArm3_bounds j hj3
      simp only [hinc, hinw1, hinw2, hjnc, hjnw1, hjnw2, ite_false, harm3_adj_iff i hi3 j hj3]
      rw [hdot_two ((P i).1.length + 1) ((P i).1.length + 2) ((P j).1.length + 1) ((P j).1.length + 2)
        (-1) 1 (-1) 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl, if_pos rfl, if_neg (by omega), if_neg (by omega), if_pos rfl]; norm_num
      · have hne_len : (P i).1.length ≠ (P j).1.length := fun h =>
          hij (harm_uniq w3 hw3_nb _ i hi3 j hj3 h rfl)
        rw [if_neg hij]
        by_cases h1 : (P i).1.length + 1 = (P j).1.length
        · rw [if_pos (Or.inl h1), if_neg (by omega), if_neg (by omega),
            if_pos (by omega), if_neg (by omega)]; norm_num
        · by_cases h2 : (P j).1.length + 1 = (P i).1.length
          · rw [if_pos (Or.inr h2), if_neg (by omega), if_pos (by omega),
              if_neg (by omega), if_neg (by omega)]; norm_num
          · rw [if_neg (by tauto), if_neg (by omega), if_neg (by omega),
              if_neg (by omega), if_neg (by omega)]; norm_num

lemma tree_case_A_embedding {k : ℕ} (hk : 12 ≤ k)
    (α : Fin k → EuclideanSpace ℝ (Fin 157))
    (hdiag : ∀ i, inner ℝ (α i) (α i) = 2)
    (hoff : ∀ i j, i ≠ j → inner ℝ (α i) (α j) = 0 ∨ inner ℝ (α i) (α j) = -1)
    (G : SimpleGraph (Fin k)) [DecidableRel G.Adj]
    (hG_adj : ∀ i j, G.Adj i j ↔ inner ℝ (α i) (α j) = -1)
    (hG_tree : G.IsTree)
    (hall_le2 : ∀ v : Fin k, (G.neighborFinset v).card ≤ 2) :
    ∃ (m : ℕ) (_ : m ≤ k + 1) (β : Fin k → Fin m → ℤ),
      ∀ i j : Fin k, inner ℝ (α i) (α j) = ∑ t : Fin m, (β i t : ℝ) * (β j t : ℝ) := by
    classical
    have hmem_nb : ∀ {u w : Fin k}, w ∈ G.neighborFinset u ↔ G.Adj u w := fun {u w} =>
      SimpleGraph.mem_neighborFinset G u w
    have huniq : ∀ {u v : Fin k} (p q : G.Walk u v), p.IsPath → q.IsPath → p = q :=
      fun p q hp hq => (hG_tree.existsUnique_path _ _).unique hp hq
    have htree_edge := tree_edge_dichotomy G hG_tree
    -- Pick a leaf r0 maximizing path length from 0
    let z0 : Fin k := ⟨0, by omega⟩
    let P0 : (u : Fin k) → {p : G.Walk z0 u // p.IsPath} := fun u =>
      ⟨(hG_tree.existsUnique_path z0 u).choose, (hG_tree.existsUnique_path z0 u).choose_spec.1⟩
    obtain ⟨r0, _, hr0_max⟩ := exists_max_image (univ : Finset (Fin k)) (fun u => (P0 u).1.length)
      ⟨z0, mem_univ _⟩
    have hr0_deg1 : (G.neighborFinset r0).card ≤ 1 := by
      -- Every neighbor w of r0 must have (P0 w).length < (P0 r0).length, hence must be the unique penultimate vertex of P0 r0!
      have hr0_ne : r0 ≠ z0 := by
        intro h
        subst h
        -- Some neighbor of z0 exists since k ≥ 12 and G is connected
        let z1 : Fin k := ⟨1, by omega⟩
        have hz01 : z0 ≠ z1 := fun heq => by have := congrArg Fin.val heq; simp [z0, z1] at this
        have hlen_pos_ne : ∀ {u v : Fin k} (w : G.Walk u v), u ≠ v → 1 ≤ w.length := by
          intro u v w huv
          cases w with
          | nil => exact absurd rfl huv
          | cons _ _ => simp
        have hlen1 : 1 ≤ (P0 z1).1.length := hlen_pos_ne (P0 z1).1 hz01
        have hz00 : (P0 z0).1.length = 0 := by
          have : (P0 z0).1 = SimpleGraph.Walk.nil := huniq _ _ (P0 z0).2 SimpleGraph.Walk.IsPath.nil
          rw [this]; rfl
        have := hr0_max z1 (mem_univ _)
        omega
      have hlen_pos : 1 ≤ (P0 r0).1.length := by
        cases h1 : (P0 r0).1 with
        | nil => exact absurd rfl hr0_ne
        | cons _ _ => simp
      let par := (P0 r0).1.getVert ((P0 r0).1.length - 1)
      have hsub : G.neighborFinset r0 ⊆ {par} := by
        intro w hw
        have hadj : G.Adj r0 w := hmem_nb.mp hw
        rcases htree_edge z0 r0 w hadj with ⟨_, hinc⟩ | ⟨hcat, _⟩
        · exfalso
          change (P0 w).1.length = (P0 r0).1.length + 1 at hinc
          have := hr0_max w (mem_univ _); omega
        · rw [mem_singleton]
          change (P0 r0).1 = (P0 w).1.concat hadj.symm at hcat
          have hlen_w : (P0 w).1.length = (P0 r0).1.length - 1 := by
            have := congrArg SimpleGraph.Walk.length hcat
            rw [SimpleGraph.Walk.length_concat] at this; omega
          simp only [par]
          conv_rhs => rw [hcat, SimpleGraph.Walk.concat_eq_append, SimpleGraph.Walk.getVert_append]
          simp [hlen_w]
      exact (card_le_card hsub).trans (by simp)
    -- Now root the tree at leaf r0!
    let P : (u : Fin k) → {p : G.Walk r0 u // p.IsPath} := fun u =>
      ⟨(hG_tree.existsUnique_path r0 u).choose, (hG_tree.existsUnique_path r0 u).choose_spec.1⟩
    have hPr0 : (P r0).1.length = 0 := by
      have : (P r0).1 = SimpleGraph.Walk.nil := huniq _ _ (P r0).2 SimpleGraph.Walk.IsPath.nil
      rw [this]; rfl
    have hpar_ex : ∀ v : Fin k, 1 ≤ (P v).1.length →
        ∃ par : Fin k, G.Adj par v ∧ (P par).1.length + 1 = (P v).1.length := by
      intro v hv
      let par := (P v).1.getVert ((P v).1.length - 1)
      have hadj : G.Adj par v := by
        have h := (P v).1.adj_getVert_succ (show (P v).1.length - 1 < (P v).1.length by omega)
        rwa [show (P v).1.length - 1 + 1 = (P v).1.length by omega, SimpleGraph.Walk.getVert_length] at h
      have hsupp : par ∈ (P v).1.support := SimpleGraph.Walk.getVert_mem_support _ _
      have htake : (P v).1.takeUntil par hsupp = (P par).1 := huniq _ _ ((P v).2.takeUntil hsupp) (P par).2
      have hdrop : (P v).1.dropUntil par hsupp = SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil :=
        huniq _ _ ((P v).2.dropUntil hsupp)
          (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hadj.ne]))
      have hsp := congrArg SimpleGraph.Walk.length (SimpleGraph.Walk.take_spec (P v).1 hsupp)
      rw [SimpleGraph.Walk.length_append, htake, hdrop] at hsp
      exact ⟨par, hadj, by simpa using hsp⟩
    have hdist_uniq : ∀ d : ℕ, ∀ v1 v2 : Fin k, (P v1).1.length = d → (P v2).1.length = d → v1 = v2 := by
      intro d
      induction d with
      | zero =>
        intro v1 v2 h1 h2
        have e1 : v1 = r0 := by
          cases h : (P v1).1 with
          | nil => rfl
          | cons _ _ => rw [h] at h1; simp at h1
        have e2 : v2 = r0 := by
          cases h : (P v2).1 with
          | nil => rfl
          | cons _ _ => rw [h] at h2; simp at h2
        rw [e1, e2]
      | succ d ih =>
        intro v1 v2 h1 h2
        obtain ⟨p1, hadj1, hlen1⟩ := hpar_ex v1 (by omega)
        obtain ⟨p2, hadj2, hlen2⟩ := hpar_ex v2 (by omega)
        have hpeq : p1 = p2 := ih p1 p2 (by omega) (by omega)
        subst hpeq
        by_contra hv12
        cases d with
        | zero =>
          have hp1r : p1 = r0 := ih p1 r0 (by omega) hPr0
          rw [hp1r] at hadj1 hadj2
          have hsub : ({v1, v2} : Finset (Fin k)) ⊆ G.neighborFinset r0 := by
            intro x hx; simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact hmem_nb.mpr hadj1
            · exact hmem_nb.mpr hadj2
          have h2c : ({v1, v2} : Finset (Fin k)).card = 2 := by
            rw [card_insert_of_notMem (by simp [hv12]), card_singleton]
          have := card_le_card hsub; omega
        | succ d' =>
          obtain ⟨q0, hq0_adj, hq0_len⟩ := hpar_ex p1 (by omega)
          have hq1 : q0 ≠ v1 := fun h => by subst h; omega
          have hq2 : q0 ≠ v2 := fun h => by subst h; omega
          have hsub3 : ({q0, v1, v2} : Finset (Fin k)) ⊆ G.neighborFinset p1 := by
            intro x hx; simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl | rfl
            · exact hmem_nb.mpr hq0_adj.symm
            · exact hmem_nb.mpr hadj1
            · exact hmem_nb.mpr hadj2
          have hc3 : ({q0, v1, v2} : Finset (Fin k)).card = 3 := by
            rw [card_insert_of_notMem (by simp [hq1, hq2]), card_insert_of_notMem (by simp [hv12]),
              card_singleton]
          have := hall_le2 p1
          have := card_le_card hsub3; omega
    have hdist_lt : ∀ v : Fin k, (P v).1.length < k := by
      intro v
      have hinj : Function.Injective (fun u : Fin k => (P u).1.length) :=
        fun u1 u2 h => hdist_uniq _ u1 u2 h rfl
      have hcard_img : (univ.image (fun u : Fin k => (P u).1.length)).card = k := by
        rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
      have hsub : Finset.range ((P v).1.length + 1) ⊆ univ.image (fun u : Fin k => (P u).1.length) := by
        intro d hd
        have hd_le : d ≤ (P v).1.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
        have hstep : ∀ t, t ≤ (P v).1.length → (P v).1.length - t ∈ univ.image (fun u : Fin k => (P u).1.length) := by
          intro t
          induction t with
          | zero => intro _; exact mem_image.mpr ⟨v, mem_univ _, by simp⟩
          | succ t ih =>
            intro ht
            rcases mem_image.mp (ih (by omega)) with ⟨w, _, hw⟩
            obtain ⟨par, _, hplen⟩ := hpar_ex w (by omega)
            exact mem_image.mpr ⟨par, mem_univ _, by omega⟩
        have hEq : (P v).1.length - ((P v).1.length - d) = d := by omega
        exact hEq ▸ hstep ((P v).1.length - d) (by omega)
      have hc := card_le_card hsub
      rw [Finset.card_range, hcard_img] at hc
      omega
    have hadj_iff : ∀ u v : Fin k,
        G.Adj u v ↔ (P u).1.length + 1 = (P v).1.length ∨ (P v).1.length + 1 = (P u).1.length := by
      intro u v
      constructor
      · intro hadj
        rcases htree_edge r0 u v hadj with ⟨_, h⟩ | ⟨_, h⟩
        · exact Or.inl h.symm
        · exact Or.inr h.symm
      · rintro (h | h)
        · obtain ⟨par, hadj, hplen⟩ := hpar_ex v (by omega)
          have heq : par = u := hdist_uniq _ par u (by omega) rfl
          exact heq ▸ hadj
        · obtain ⟨par, hadj, hplen⟩ := hpar_ex u (by omega)
          have heq : par = v := hdist_uniq _ par v (by omega) rfl
          exact (heq ▸ hadj).symm
    -- A_k embedding into Fin (k + 1) → ℤ: v ↦ e_{d(v)} - e_{d(v)+1}
    let β : Fin k → Fin (k + 1) → ℤ := fun v t =>
      if t.val = (P v).1.length then 1 else if t.val = (P v).1.length + 1 then -1 else 0
    refine ⟨k + 1, le_rfl, β, ?_⟩
    intro i j
    have hi_lt := hdist_lt i
    have hj_lt := hdist_lt j
    have hdot : ∑ t : Fin (k + 1), (β i t : ℝ) * (β j t : ℝ) =
        (if (P i).1.length = (P j).1.length then (1 : ℝ) else 0) +
        (if (P i).1.length = (P j).1.length + 1 then -1 else 0) +
        (if (P i).1.length + 1 = (P j).1.length then -1 else 0) +
        (if (P i).1.length + 1 = (P j).1.length + 1 then 1 else 0) := by
      let fa1 : Fin (k + 1) := ⟨(P i).1.length, by omega⟩
      let fa2 : Fin (k + 1) := ⟨(P i).1.length + 1, by omega⟩
      have hne : fa1 ≠ fa2 := fun h => by have := congrArg Fin.val h; simp [fa1, fa2] at this
      rw [← sum_subset (subset_univ ({fa1, fa2} : Finset (Fin (k + 1)))) (fun t _ ht => by
        simp only [mem_insert, mem_singleton, not_or] at ht
        have h1 : t.val ≠ (P i).1.length := fun h => ht.1 (Fin.ext h)
        have h2 : t.val ≠ (P i).1.length + 1 := fun h => ht.2 (Fin.ext h)
        simp [β, h1, h2])]
      rw [sum_insert (by simp [hne]), sum_singleton]
      simp only [β, fa1, fa2, if_true, if_neg (show (P i).1.length + 1 ≠ (P i).1.length by omega)]
      by_cases h1 : (P i).1.length = (P j).1.length <;>
        by_cases h2 : (P i).1.length = (P j).1.length + 1 <;>
        by_cases h3 : (P i).1.length + 1 = (P j).1.length <;>
        simp [h1, h2, h3]
    rw [hdot]
    by_cases hij : i = j
    · subst hij
      have h2 : (P i).1.length ≠ (P i).1.length + 1 := by omega
      have h3 : (P i).1.length + 1 ≠ (P i).1.length := by omega
      rw [hdiag i, if_pos rfl, if_neg h2, if_neg h3, if_pos rfl]; norm_num
    · have hne_d : (P i).1.length ≠ (P j).1.length := fun h => hij (hdist_uniq _ i j h rfl)
      have hne_d1 : (P i).1.length + 1 ≠ (P j).1.length + 1 := by omega
      rcases hoff i j hij with h0 | h1
      · have hna : ¬ G.Adj i j := by simp only [hG_adj, h0]; norm_num
        rw [hadj_iff] at hna
        push Not at hna
        rw [h0, if_neg hne_d, if_neg hna.2.symm, if_neg hna.1, if_neg hne_d1]; norm_num
      · have ha : G.Adj i j := (hG_adj i j).mpr h1
        rw [hadj_iff] at ha
        rw [h1]
        rcases ha with ha | ha
        · have : (P i).1.length ≠ (P j).1.length + 1 := by omega
          rw [if_neg hne_d, if_neg this, if_pos ha, if_neg hne_d1]; norm_num
        · have : (P i).1.length + 1 ≠ (P j).1.length := by omega
          rw [if_neg hne_d, if_pos ha.symm, if_neg this, if_neg hne_d1]; norm_num

lemma tree_classification_AD {k : ℕ} (hk : 12 ≤ k)
    (α : Fin k → EuclideanSpace ℝ (Fin 157))
    (hdiag : ∀ i, inner ℝ (α i) (α i) = 2)
    (hoff : ∀ i j, i ≠ j → inner ℝ (α i) (α j) = 0 ∨ inner ℝ (α i) (α j) = -1)
    (hind : LinearIndependent ℝ α)
    (hconn : ∀ A B : Finset (Fin k), A ∪ B = univ → Disjoint A B →
      (∀ i ∈ A, ∀ j ∈ B, inner ℝ (α i) (α j) = 0) → A.Nonempty → B.Nonempty → False) :
    ∃ (m : ℕ) (_ : m ≤ k + 1) (β : Fin k → Fin m → ℤ),
      ∀ i j : Fin k, inner ℝ (α i) (α j) = ∑ t : Fin m, (β i t : ℝ) * (β j t : ℝ) := by
  classical
  let G : SimpleGraph (Fin k) :=
    { Adj := fun i j => inner ℝ (α i) (α j) = -1
      symm := ⟨fun i j h => by rw [real_inner_comm]; exact h⟩
      loopless := ⟨fun i h => by rw [hdiag i] at h; norm_num at h⟩ }
  have hG_adj : ∀ i j, G.Adj i j ↔ inner ℝ (α i) (α j) = -1 := fun _ _ => Iff.rfl
  obtain ⟨hG_tree, hdeg_le_3, hat_most_one_deg3⟩ :=
    simple_root_tree_props hk α hdiag hoff hind hconn G hG_adj
  by_cases hdeg3 : ∃ c0 : Fin k, (G.neighborFinset c0).card = 3
  · obtain ⟨c0, hc0_deg⟩ := hdeg3
    exact tree_case_D_embedding hk α hdiag hoff hind G hG_adj hG_tree hdeg_le_3 hat_most_one_deg3 c0 hc0_deg
  · push Not at hdeg3
    have hall_le2 : ∀ v : Fin k, (G.neighborFinset v).card ≤ 2 := fun v => by
      have := hdeg_le_3 v; have := hdeg3 v; omega
    exact tree_case_A_embedding hk α hdiag hoff G hG_adj hG_tree hall_le2

end TreeClassification

section UnsignedEdgeModel

lemma root_system_unsigned_edge_model
    (R : Finset (Fin 157)) (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (hdiag : ∀ r ∈ R, inner ℝ (u r) (u r) = 2)
    (hoff : ∀ r ∈ R, ∀ s ∈ R, r ≠ s → inner ℝ (u r) (u s) = 0 ∨ inner ℝ (u r) (u s) = 1)
    (hconn : ∀ A B : Finset (Fin 157), A ∪ B = R → Disjoint A B →
      (∀ a ∈ A, ∀ b ∈ B, inner ℝ (u a) (u b) = 0) → A.Nonempty → B.Nonempty → False)
    (hrank_lo : 12 ≤ Module.finrank ℝ (Submodule.span ℝ (u '' (R : Set (Fin 157)))))
    (hrank_hi : Module.finrank ℝ (Submodule.span ℝ (u '' (R : Set (Fin 157)))) ≤ 19)
    (hdeg14 : ∀ r ∈ R, 14 ≤ (R.filter (fun s => inner ℝ (u r) (u s) = 1)).card)
    (hcommon4 : ∀ r ∈ R, ∀ s ∈ R, r ≠ s → inner ℝ (u r) (u s) = 0 →
      (R.filter (fun t => inner ℝ (u r) (u t) = 1 ∧ inner ℝ (u s) (u t) = 1)).card ≤ 4) :
    ∃ (m0 : ℕ) (_ : m0 ≤ 20) (a b : {r // r ∈ R} → Fin m0),
      (∀ r, a r ≠ b r) ∧
      (∀ r s, r ≠ s → ({a r, b r} : Finset (Fin m0)) ≠ {a s, b s}) ∧
      (∀ i : Fin m0, ∃ r, i = a r ∨ i = b r) ∧
      (∀ r s : {r // r ∈ R},
        inner ℝ (u r.1) (u s.1) = ∑ i : Fin m0,
          (if i = a r ∨ i = b r then (1 : ℝ) else 0) *
          (if i = a s ∨ i = b s then (1 : ℝ) else 0)) := by
  classical
  obtain ⟨α, _, hα_diag, hα_off, hα_ind, hα_Z, hα_conn⟩ :=
    exists_simple_root_basis R u hdiag hoff hconn
  obtain ⟨m, hm_le, β, hβ_gram⟩ :=
    tree_classification_AD hrank_lo α hα_diag hα_off hα_ind hα_conn
  have hm20 : m ≤ 20 := by omega
  -- Transfer Gram matrix to z : {r // r ∈ R} → Fin m → ℤ
  choose c hc using fun r : {r // r ∈ R} => hα_Z r.1 r.2
  let z : {r // r ∈ R} → Fin m → ℤ := fun r t => ∑ i, c r i * β i t
  have hz_gram : ∀ r s : {r // r ∈ R},
      inner ℝ (u r.1) (u s.1) = ∑ t : Fin m, (z r t : ℝ) * (z s t : ℝ) := by
    intro r s
    rw [hc r, hc s, sum_inner]
    have h1 : ∀ i, inner ℝ ((c r i : ℝ) • α i) (∑ j, (c s j : ℝ) • α j) =
        ∑ j, (c r i : ℝ) * (c s j : ℝ) * ∑ t : Fin m, (β i t : ℝ) * (β j t : ℝ) := by
      intro i
      rw [inner_sum]
      exact sum_congr rfl fun j _ => by
        rw [inner_smul_left, inner_smul_right, conj_trivial, hβ_gram i j]; ring
    simp_rw [h1]
    have h2 : ∑ t : Fin m, (z r t : ℝ) * (z s t : ℝ) =
        ∑ t : Fin m, ∑ i, ∑ j, (c r i : ℝ) * (c s j : ℝ) * ((β i t : ℝ) * (β j t : ℝ)) := by
      apply sum_congr rfl; intro t _
      simp only [z, Int.cast_sum, Int.cast_mul]
      rw [sum_mul]
      apply sum_congr rfl; intro i _
      rw [mul_sum]
      apply sum_congr rfl; intro j _
      ring
    rw [h2]
    calc ∑ i, ∑ j, (c r i : ℝ) * (c s j : ℝ) * ∑ t : Fin m, (β i t : ℝ) * (β j t : ℝ)
        = ∑ i, ∑ j, ∑ t : Fin m, (c r i : ℝ) * (c s j : ℝ) * ((β i t : ℝ) * (β j t : ℝ)) := by
          apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; rw [mul_sum]
      _ = ∑ i, ∑ t : Fin m, ∑ j, (c r i : ℝ) * (c s j : ℝ) * ((β i t : ℝ) * (β j t : ℝ)) := by
          apply sum_congr rfl; intro i _; rw [sum_comm]
      _ = ∑ t : Fin m, ∑ i, ∑ j, (c r i : ℝ) * (c s j : ℝ) * ((β i t : ℝ) * (β j t : ℝ)) := by
          rw [sum_comm]
  -- Each z r has squared norm 2, so exact support size 2 with entries ±1!
  have hz_sq2 : ∀ r : {r // r ∈ R}, ∑ t : Fin m, z r t ^ 2 = 2 := by
    intro r
    have h := hz_gram r r
    rw [hdiag r.1 r.2] at h
    have hcast : ((∑ t : Fin m, z r t ^ 2 : ℤ) : ℝ) = 2 := by
      push_cast; simpa [sq] using h.symm
    exact_mod_cast hcast
  have hz_pm1 : ∀ r : {r // r ∈ R}, ∀ t : Fin m, z r t = 0 ∨ z r t = 1 ∨ z r t = -1 := by
    intro r t
    have hle : z r t ^ 2 ≤ 2 := by
      rw [← hz_sq2 r]
      exact single_le_sum (fun x _ => sq_nonneg (z r x)) (mem_univ t)
    have hlt2 : z r t < 2 := by nlinarith
    have hgt2 : -2 < z r t := by nlinarith
    omega
  have hz_supp2 : ∀ r : {r // r ∈ R}, (univ.filter (fun t : Fin m => z r t ≠ 0)).card = 2 := by
    intro r
    have hsum : ∑ t ∈ univ.filter (fun t : Fin m => z r t ≠ 0), z r t ^ 2 = 2 := by
      rw [← hz_sq2 r]
      exact sum_subset (subset_univ _) fun t _ ht => by
        simp only [mem_filter, mem_univ, true_and, not_not] at ht; simp [ht]
    have h1 : ∀ t ∈ univ.filter (fun t : Fin m => z r t ≠ 0), z r t ^ 2 = 1 := by
      intro t ht
      have hne : z r t ≠ 0 := (mem_filter.mp ht).2
      rcases hz_pm1 r t with h | h | h
      · exact absurd h hne
      · simp [h]
      · simp [h]
    rw [sum_congr rfl h1, sum_const, nsmul_eq_mul, mul_one] at hsum
    exact_mod_cast hsum
  -- No two distinct roots share the same 2-element support!
  have hsupp_inj : ∀ r1 r2 : {r // r ∈ R}, r1 ≠ r2 →
      univ.filter (fun t : Fin m => z r1 t ≠ 0) ≠ univ.filter (fun t : Fin m => z r2 t ≠ 0) := by
    intro r1 r2 hr12 heq
    obtain ⟨i, j, hij, hsupp1⟩ := Finset.card_eq_two.mp (hz_supp2 r1)
    have hsupp2 : univ.filter (fun t : Fin m => z r2 t ≠ 0) = {i, j} := heq.symm.trans hsupp1
    have hzero1 : ∀ t : Fin m, t ≠ i → t ≠ j → z r1 t = 0 := fun t hti htj => by
      by_contra hne
      have hm : t ∈ ({i, j} : Finset (Fin m)) := hsupp1 ▸ mem_filter.mpr ⟨mem_univ _, hne⟩
      simp [hti, htj] at hm
    have hzero2 : ∀ t : Fin m, t ≠ i → t ≠ j → z r2 t = 0 := fun t hti htj => by
      by_contra hne
      have hm : t ∈ ({i, j} : Finset (Fin m)) := hsupp2 ▸ mem_filter.mpr ⟨mem_univ _, hne⟩
      simp [hti, htj] at hm
    have hne1i : z r1 i ≠ 0 := by
      have hm : i ∈ univ.filter (fun t : Fin m => z r1 t ≠ 0) := by rw [hsupp1]; simp
      exact (mem_filter.mp hm).2
    have hne1j : z r1 j ≠ 0 := by
      have hm : j ∈ univ.filter (fun t : Fin m => z r1 t ≠ 0) := by rw [hsupp1]; simp
      exact (mem_filter.mp hm).2
    have hne2i : z r2 i ≠ 0 := by
      have hm : i ∈ univ.filter (fun t : Fin m => z r2 t ≠ 0) := by rw [hsupp2]; simp
      exact (mem_filter.mp hm).2
    have hne2j : z r2 j ≠ 0 := by
      have hm : j ∈ univ.filter (fun t : Fin m => z r2 t ≠ 0) := by rw [hsupp2]; simp
      exact (mem_filter.mp hm).2
    have hdot12 : ∑ t : Fin m, z r1 t * z r2 t = z r1 i * z r2 i + z r1 j * z r2 j := by
      rw [← sum_subset (subset_univ ({i, j} : Finset (Fin m))) (fun t _ ht => by
        simp only [mem_insert, mem_singleton, not_or] at ht; rw [hzero1 t ht.1 ht.2, zero_mul]),
        sum_insert (by simp [hij]), sum_singleton]
    have hdot12_real : inner ℝ (u r1.1) (u r2.1) = ((z r1 i * z r2 i + z r1 j * z r2 j : ℤ) : ℝ) := by
      rw [hz_gram r1 r2, ← hdot12]; push_cast; rfl
    have hdot12_0 : inner ℝ (u r1.1) (u r2.1) = 0 ∧ z r1 i * z r2 i + z r1 j * z r2 j = 0 := by
      rcases hoff r1.1 r1.2 r2.1 r2.2 (fun h => hr12 (Subtype.ext h)) with h0 | h1
      · refine ⟨h0, ?_⟩
        rw [h0] at hdot12_real; exact_mod_cast hdot12_real.symm
      · exfalso
        rw [h1] at hdot12_real
        have hz1 : z r1 i * z r2 i + z r1 j * z r2 j = 1 := by exact_mod_cast hdot12_real.symm
        have hp1 : z r1 i * z r2 i = 1 ∨ z r1 i * z r2 i = -1 := by
          rcases hz_pm1 r1 i with h|h|h <;> rcases hz_pm1 r2 i with h'|h'|h'
          · exact absurd h hne1i
          · exact absurd h hne1i
          · exact absurd h hne1i
          · exact absurd h' hne2i
          · left; rw [h, h']; norm_num
          · right; rw [h, h']; norm_num
          · exact absurd h' hne2i
          · right; rw [h, h']; norm_num
          · left; rw [h, h']; norm_num
        have hp2 : z r1 j * z r2 j = 1 ∨ z r1 j * z r2 j = -1 := by
          rcases hz_pm1 r1 j with h|h|h <;> rcases hz_pm1 r2 j with h'|h'|h'
          · exact absurd h hne1j
          · exact absurd h hne1j
          · exact absurd h hne1j
          · exact absurd h' hne2j
          · left; rw [h, h']; norm_num
          · right; rw [h, h']; norm_num
          · exact absurd h' hne2j
          · right; rw [h, h']; norm_num
          · left; rw [h, h']; norm_num
        omega
    -- Every neighbor s of r1 in R has inner (u r2) (u s) = 1!
    have hsub_nb : R.filter (fun s => inner ℝ (u r1.1) (u s) = 1) ⊆
        R.filter (fun s => inner ℝ (u r1.1) (u s) = 1 ∧ inner ℝ (u r2.1) (u s) = 1) := by
      intro s hs
      obtain ⟨hsR, hs1⟩ := mem_filter.mp hs
      refine mem_filter.mpr ⟨hsR, hs1, ?_⟩
      let sr : {r // r ∈ R} := ⟨s, hsR⟩
      have hds1 : z r1 i * z sr i + z r1 j * z sr j = 1 := by
        have h := hz_gram r1 sr
        rw [hs1] at h
        have hsum : ∑ t : Fin m, (z r1 t : ℝ) * (z sr t : ℝ) =
            ((z r1 i * z sr i + z r1 j * z sr j : ℤ) : ℝ) := by
          rw [← sum_subset (subset_univ ({i, j} : Finset (Fin m))) (fun t _ ht => by
            simp only [mem_insert, mem_singleton, not_or] at ht
            rw [hzero1 t ht.1 ht.2]; simp), sum_insert (by simp [hij]), sum_singleton]
          push_cast; ring
        rw [hsum] at h
        exact_mod_cast h.symm
      have hds2_eq : inner ℝ (u r2.1) (u s) = ((z r2 i * z sr i + z r2 j * z sr j : ℤ) : ℝ) := by
        have h := hz_gram r2 sr
        rw [← sum_subset (subset_univ ({i, j} : Finset (Fin m))) (fun t _ ht => by
          simp only [mem_insert, mem_singleton, not_or] at ht
          rw [hzero2 t ht.1 ht.2]; simp), sum_insert (by simp [hij]), sum_singleton] at h
        push_cast; exact h
      have hs_ne2 : s ≠ r2.1 := by
        intro h; subst h; rw [hdot12_0.1] at hs1; norm_num at hs1
      have hds2_ge0 : (0 : ℝ) ≤ inner ℝ (u r2.1) (u s) := by
        rcases hoff r2.1 r2.2 s hsR hs_ne2.symm with h | h <;> linarith
      rw [hds2_eq] at hds2_ge0 ⊢
      have hz_ge0 : 0 ≤ z r2 i * z sr i + z r2 j * z sr j := by exact_mod_cast hds2_ge0
      have hz_eq1 : z r2 i * z sr i + z r2 j * z sr j = 1 := by
        have h1_pm : z r1 i = 1 ∨ z r1 i = -1 := (hz_pm1 r1 i).resolve_left hne1i
        have h1j_pm : z r1 j = 1 ∨ z r1 j = -1 := (hz_pm1 r1 j).resolve_left hne1j
        have h2_pm : z r2 i = 1 ∨ z r2 i = -1 := (hz_pm1 r2 i).resolve_left hne2i
        have h2j_pm : z r2 j = 1 ∨ z r2 j = -1 := (hz_pm1 r2 j).resolve_left hne2j
        have hxor : (z sr i = 0 ∧ (z sr j = 1 ∨ z sr j = -1)) ∨
            ((z sr i = 1 ∨ z sr i = -1) ∧ z sr j = 0) := by
          rcases hz_pm1 sr i with si|si|si <;> rcases hz_pm1 sr j with sj|sj|sj
          · rw [si, sj] at hds1; norm_num at hds1
          · left; exact ⟨si, Or.inl sj⟩
          · left; exact ⟨si, Or.inr sj⟩
          · right; exact ⟨Or.inl si, sj⟩
          · rcases h1_pm with a|a <;> rcases h1j_pm with b|b <;>
              (rw [a, b, si, sj] at hds1; norm_num at hds1)
          · rcases h1_pm with a|a <;> rcases h1j_pm with b|b <;>
              (rw [a, b, si, sj] at hds1; norm_num at hds1)
          · right; exact ⟨Or.inr si, sj⟩
          · rcases h1_pm with a|a <;> rcases h1j_pm with b|b <;>
              (rw [a, b, si, sj] at hds1; norm_num at hds1)
          · rcases h1_pm with a|a <;> rcases h1j_pm with b|b <;>
              (rw [a, b, si, sj] at hds1; norm_num at hds1)
        rcases hxor with ⟨si0, sj_pm⟩ | ⟨si_pm, sj0⟩
        · rw [si0, mul_zero, zero_add] at hz_ge0 ⊢
          rcases h2j_pm with a|a <;> rcases sj_pm with b|b <;>
            (rw [a, b] at hz_ge0 ⊢; omega)
        · rw [sj0, mul_zero, add_zero] at hz_ge0 ⊢
          rcases h2_pm with a|a <;> rcases si_pm with b|b <;>
            (rw [a, b] at hz_ge0 ⊢; omega)
      rw [hz_eq1]; norm_num
    have h14 := hdeg14 r1.1 r1.2
    have h4 := hcommon4 r1.1 r1.2 r2.1 r2.2 (fun h => hr12 (Subtype.ext h)) hdot12_0.1
    have hle := card_le_card hsub_nb
    omega
  -- Consistent sign at every active coordinate!
  have hsign_eq : ∀ t : Fin m, ∀ r1 r2 : {r // r ∈ R},
      z r1 t ≠ 0 → z r2 t ≠ 0 → z r1 t = z r2 t := by
    intro t r1 r2 h1 h2
    by_cases hr12 : r1 = r2
    · rw [hr12]
    · obtain ⟨i1, j1, hij1, hsupp1⟩ := Finset.card_eq_two.mp (hz_supp2 r1)
      obtain ⟨i2, j2, hij2, hsupp2⟩ := Finset.card_eq_two.mp (hz_supp2 r2)
      -- Intersection of the two supports is strictly {t}
      have ht1 : t ∈ ({i1, j1} : Finset (Fin m)) := hsupp1 ▸ mem_filter.mpr ⟨mem_univ _, h1⟩
      have ht2 : t ∈ ({i2, j2} : Finset (Fin m)) := hsupp2 ▸ mem_filter.mpr ⟨mem_univ _, h2⟩
      have hinter_eq : (univ.filter (fun x : Fin m => z r1 x ≠ 0)) ∩
          (univ.filter (fun x : Fin m => z r2 x ≠ 0)) = {t} := by
        apply eq_of_subset_of_card_le
        · have hne_supp := hsupp_inj r1 r2 hr12
          have hcard_lt : ((univ.filter (fun x : Fin m => z r1 x ≠ 0)) ∩
              (univ.filter (fun x : Fin m => z r2 x ≠ 0))).card < 2 := by
            have hle := card_le_card (inter_subset_left (s₁ := univ.filter (fun x => z r1 x ≠ 0))
              (s₂ := univ.filter (fun x => z r2 x ≠ 0)))
            rw [hz_supp2 r1] at hle
            by_contra hge
            have heq2 : ((univ.filter (fun x : Fin m => z r1 x ≠ 0)) ∩
                (univ.filter (fun x : Fin m => z r2 x ≠ 0))).card = 2 := by omega
            have hsub1 := eq_of_subset_of_card_le inter_subset_left (by rw [hz_supp2 r1, heq2])
            have hsub2 := eq_of_subset_of_card_le inter_subset_right (by rw [hz_supp2 r2, heq2])
            exact hne_supp (hsub1.symm.trans hsub2)
          have ht_in : t ∈ (univ.filter (fun x : Fin m => z r1 x ≠ 0)) ∩
              (univ.filter (fun x : Fin m => z r2 x ≠ 0)) :=
            mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h1⟩, mem_filter.mpr ⟨mem_univ _, h2⟩⟩
          have hcard1 : ((univ.filter (fun x : Fin m => z r1 x ≠ 0)) ∩
              (univ.filter (fun x : Fin m => z r2 x ≠ 0))).card = 1 := by
            have := card_pos.mpr ⟨t, ht_in⟩; omega
          obtain ⟨w, hw⟩ := card_eq_one.mp hcard1
          rw [hw] at ht_in ⊢
          have htw : t = w := mem_singleton.mp ht_in
          rw [htw]
        · rw [card_singleton]
          exact card_pos.mpr ⟨t, mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h1⟩, mem_filter.mpr ⟨mem_univ _, h2⟩⟩⟩
      have hdot : inner ℝ (u r1.1) (u r2.1) = ((z r1 t * z r2 t : ℤ) : ℝ) := by
        rw [hz_gram r1 r2]
        rw [← sum_subset (subset_univ ({t} : Finset (Fin m))) (fun x _ hx => by
          have hxt : x ≠ t := by simpa using hx
          by_contra hne
          have h1' : z r1 x ≠ 0 := fun h => hne (by simp [h])
          have h2' : z r2 x ≠ 0 := fun h => hne (by simp [h])
          have hm : x ∈ ({t} : Finset (Fin m)) := hinter_eq ▸
            mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h1'⟩, mem_filter.mpr ⟨mem_univ _, h2'⟩⟩
          exact hxt (mem_singleton.mp hm)), sum_singleton]
        push_cast; rfl
      have hge0 : (0 : ℝ) ≤ inner ℝ (u r1.1) (u r2.1) := by
        rcases hoff r1.1 r1.2 r2.1 r2.2 (fun h => hr12 (Subtype.ext h)) with h | h <;> linarith
      rw [hdot] at hge0
      have hz_ge0 : 0 ≤ z r1 t * z r2 t := by exact_mod_cast hge0
      rcases (hz_pm1 r1 t).resolve_left h1 with ha|ha <;>
        rcases (hz_pm1 r2 t).resolve_left h2 with hb|hb
      · rw [ha, hb]
      · rw [ha, hb] at hz_ge0; norm_num at hz_ge0
      · rw [ha, hb] at hz_ge0; norm_num at hz_ge0
      · rw [ha, hb]
  -- Trim to active vertices V0 and flip signs!
  let V0 : Finset (Fin m) := univ.filter (fun t : Fin m => ∃ r : {r // r ∈ R}, z r t ≠ 0)
  let m0 : ℕ := V0.card
  have hm0_le : m0 ≤ 20 := by
    have : V0.card ≤ m := (card_le_card (subset_univ V0)).trans (by simp)
    omega
  let eV : Fin m0 ≃ {t : Fin m // t ∈ V0} := (Fintype.equivFinOfCardEq (by simp [m0])).symm
  let σ : Fin m → ℤ := fun t =>
    if h : ∃ r : {r // r ∈ R}, z r t ≠ 0 then z h.choose t else 1
  have hσ_sq : ∀ t : Fin m, σ t * σ t = 1 := by
    intro t
    by_cases h : ∃ r : {r // r ∈ R}, z r t ≠ 0
    · simp only [σ, dif_pos h]
      rcases hz_pm1 h.choose t with h0 | h1 | h1
      · exact absurd h0 h.choose_spec
      · simp [h1]
      · simp [h1]
    · simp only [σ, dif_neg h, mul_one]
  have hflip : ∀ (r : {r // r ∈ R}) (t : Fin m),
      σ t * z r t = if z r t ≠ 0 then 1 else 0 := by
    intro r t
    by_cases hne : z r t ≠ 0
    · have hex : ∃ s : {s // s ∈ R}, z s t ≠ 0 := ⟨r, hne⟩
      simp only [σ, dif_pos hex, if_pos hne]
      rw [hsign_eq t hex.choose r hex.choose_spec hne]
      rcases hz_pm1 r t with h0 | h1 | h1
      · exact absurd h0 hne
      · simp [h1]
      · simp [h1]
    · push Not at hne; simp [hne]
  -- Extract the 2 active endpoints (a r, b r) in Fin m0 for each root r
  have hsupp_V0 : ∀ r : {r // r ∈ R},
      (univ.filter (fun i : Fin m0 => z r (eV i).1 ≠ 0)).card = 2 := by
    intro r
    have hcard_eq : (univ.filter (fun i : Fin m0 => z r (eV i).1 ≠ 0)).card =
        (univ.filter (fun t : Fin m => z r t ≠ 0)).card := by
      apply Finset.card_bij (fun i _ => (eV i).1)
      · intro i hi; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
      · intro i1 _ i2 _ h; exact eV.injective (Subtype.ext h)
      · intro t ht
        have htV : t ∈ V0 := mem_filter.mpr ⟨mem_univ _, r, (mem_filter.mp ht).2⟩
        refine ⟨eV.symm ⟨t, htV⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
        · simpa [Equiv.apply_symm_apply] using (mem_filter.mp ht).2
        · simp [Equiv.apply_symm_apply]
    rw [hcard_eq, hz_supp2 r]
  choose a b hab hsupp_ab using fun r : {r // r ∈ R} => Finset.card_eq_two.mp (hsupp_V0 r)
  refine ⟨m0, hm0_le, a, b, hab, ?_, ?_, ?_⟩
  · -- Distinct edges
    intro r1 r2 hr12 heq
    apply hsupp_inj r1 r2 hr12
    ext t
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro h1
      have htV : t ∈ V0 := mem_filter.mpr ⟨mem_univ _, r1, h1⟩
      let i := eV.symm ⟨t, htV⟩
      have hi1 : i ∈ ({a r1, b r1} : Finset (Fin m0)) := by
        rw [← hsupp_ab r1]; exact mem_filter.mpr ⟨mem_univ _, by simpa [i] using h1⟩
      rw [heq, ← hsupp_ab r2] at hi1
      simpa [i] using (mem_filter.mp hi1).2
    · intro h2
      have htV : t ∈ V0 := mem_filter.mpr ⟨mem_univ _, r2, h2⟩
      let i := eV.symm ⟨t, htV⟩
      have hi2 : i ∈ ({a r2, b r2} : Finset (Fin m0)) := by
        rw [← hsupp_ab r2]; exact mem_filter.mpr ⟨mem_univ _, by simpa [i] using h2⟩
      rw [← heq, ← hsupp_ab r1] at hi2
      simpa [i] using (mem_filter.mp hi2).2
  · -- Every vertex in Fin m0 is active
    intro i
    obtain ⟨r, hr⟩ := (mem_filter.mp (eV i).2).2
    have hi : i ∈ ({a r, b r} : Finset (Fin m0)) := by
      rw [← hsupp_ab r]; exact mem_filter.mpr ⟨mem_univ _, hr⟩
    exact ⟨r, by simpa using hi⟩
  · -- Exact Gram match
    intro r s
    rw [hz_gram r s]
    have hstep1 : ∑ t : Fin m, (z r t : ℝ) * (z s t : ℝ) =
        ∑ t ∈ V0, ((σ t * z r t : ℤ) : ℝ) * ((σ t * z s t : ℤ) : ℝ) := by
      rw [← sum_subset (subset_univ V0) (fun t _ ht => by
        simp only [V0, mem_filter, mem_univ, true_and, not_exists, not_not] at ht
        rw [ht r]; simp)]
      apply sum_congr rfl; intro t _
      have hsq : ((σ t * σ t : ℤ) : ℝ) = 1 := by rw [hσ_sq t]; norm_num
      push_cast at hsq ⊢
      calc (z r t : ℝ) * (z s t : ℝ)
          = ((σ t : ℝ) * (σ t : ℝ)) * ((z r t : ℝ) * (z s t : ℝ)) := by rw [hsq, one_mul]
        _ = (σ t : ℝ) * (z r t : ℝ) * ((σ t : ℝ) * (z s t : ℝ)) := by ring
    rw [hstep1]
    apply Finset.sum_bij (fun t ht => eV.symm ⟨t, ht⟩)
    · intro _ _; exact mem_univ _
    · intro t1 h1 t2 h2 heq
      exact congrArg Subtype.val (eV.symm.injective heq)
    · intro i _; exact ⟨(eV i).1, (eV i).2, by simp⟩
    · intro t ht
      rw [hflip r t, hflip s t]
      have hm : ∀ (w : {r // r ∈ R}),
          (z w t ≠ 0) ↔ (eV.symm ⟨t, ht⟩ = a w ∨ eV.symm ⟨t, ht⟩ = b w) := by
        intro w
        have h1 : eV.symm ⟨t, ht⟩ ∈ ({a w, b w} : Finset (Fin m0)) ↔
            eV.symm ⟨t, ht⟩ ∈ univ.filter (fun i : Fin m0 => z w (eV i).1 ≠ 0) := by
          rw [hsupp_ab w]
        simpa [Equiv.apply_symm_apply] using h1.symm
      by_cases hr : z r t ≠ 0 <;> by_cases hs : z s t ≠ 0 <;>
        simp [hr, hs, (hm r).mp, (hm s).mp, mt (hm r).mpr, mt (hm s).mpr]

end UnsignedEdgeModel

section EdgeModelWalks

lemma edge_model_gram_eq {m0 : ℕ}
    (R : Finset (Fin 157)) (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (a b : {r // r ∈ R} → Fin m0)
    (hgram : ∀ r s : {r // r ∈ R},
      inner ℝ (u r.1) (u s.1) = ∑ i : Fin m0,
        (if i = a r ∨ i = b r then (1 : ℝ) else 0) *
        (if i = a s ∨ i = b s then (1 : ℝ) else 0))
    (c1 c2 : {r // r ∈ R} → ℝ) :
    inner ℝ (∑ r : {r // r ∈ R}, c1 r • u r.1) (∑ s : {r // r ∈ R}, c2 s • u s.1) =
      ∑ i : Fin m0,
        (∑ r : {r // r ∈ R}, if i = a r ∨ i = b r then c1 r else 0) *
        (∑ s : {r // r ∈ R}, if i = a s ∨ i = b s then c2 s else 0) := by
  rw [sum_inner]
  have h1 : ∀ r : {r // r ∈ R},
      inner ℝ (c1 r • u r.1) (∑ s : {r // r ∈ R}, c2 s • u s.1) =
        ∑ s : {r // r ∈ R}, c1 r * c2 s *
          ∑ i : Fin m0, (if i = a r ∨ i = b r then (1 : ℝ) else 0) *
            (if i = a s ∨ i = b s then (1 : ℝ) else 0) := by
    intro r
    rw [inner_sum]
    apply sum_congr rfl; intro s _
    rw [inner_smul_left, inner_smul_right, conj_trivial, hgram r s]; ring
  simp_rw [h1]
  have h2 : ∑ i : Fin m0,
      (∑ r : {r // r ∈ R}, if i = a r ∨ i = b r then c1 r else 0) *
      (∑ s : {r // r ∈ R}, if i = a s ∨ i = b s then c2 s else 0) =
      ∑ i : Fin m0, ∑ r : {r // r ∈ R}, ∑ s : {r // r ∈ R},
        c1 r * c2 s * ((if i = a r ∨ i = b r then (1 : ℝ) else 0) *
          (if i = a s ∨ i = b s then (1 : ℝ) else 0)) := by
    apply sum_congr rfl; intro i _
    rw [sum_mul]
    apply sum_congr rfl; intro r _
    rw [mul_sum]
    apply sum_congr rfl; intro s _
    by_cases hr : i = a r ∨ i = b r <;> by_cases hs : i = a s ∨ i = b s <;>
      simp [hr, hs]
  rw [h2]
  calc ∑ r : {r // r ∈ R}, ∑ s : {r // r ∈ R}, c1 r * c2 s *
        ∑ i : Fin m0, (if i = a r ∨ i = b r then (1 : ℝ) else 0) *
          (if i = a s ∨ i = b s then (1 : ℝ) else 0)
      = ∑ r : {r // r ∈ R}, ∑ s : {r // r ∈ R}, ∑ i : Fin m0,
          c1 r * c2 s * ((if i = a r ∨ i = b r then (1 : ℝ) else 0) *
            (if i = a s ∨ i = b s then (1 : ℝ) else 0)) := by
        apply sum_congr rfl; intro r _; apply sum_congr rfl; intro s _; rw [mul_sum]
    _ = ∑ r : {r // r ∈ R}, ∑ i : Fin m0, ∑ s : {r // r ∈ R},
          c1 r * c2 s * ((if i = a r ∨ i = b r then (1 : ℝ) else 0) *
            (if i = a s ∨ i = b s then (1 : ℝ) else 0)) := by
        apply sum_congr rfl; intro r _; rw [sum_comm]
    _ = ∑ i : Fin m0, ∑ r : {r // r ∈ R}, ∑ s : {r // r ∈ R},
          c1 r * c2 s * ((if i = a r ∨ i = b r then (1 : ℝ) else 0) *
            (if i = a s ∨ i = b s then (1 : ℝ) else 0)) := by
        rw [sum_comm]

lemma edge_model_T_eq_of_S_eq {m0 : ℕ}
    (R : Finset (Fin 157)) (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (a b : {r // r ∈ R} → Fin m0)
    (hgram : ∀ r s : {r // r ∈ R},
      inner ℝ (u r.1) (u s.1) = ∑ i : Fin m0,
        (if i = a r ∨ i = b r then (1 : ℝ) else 0) *
        (if i = a s ∨ i = b s then (1 : ℝ) else 0))
    (c1 c2 : {r // r ∈ R} → ℝ)
    (hS : ∀ i : Fin m0,
      (∑ r : {r // r ∈ R}, if i = a r ∨ i = b r then c1 r else 0) =
      (∑ r : {r // r ∈ R}, if i = a r ∨ i = b r then c2 r else 0)) :
    (∑ r : {r // r ∈ R}, c1 r • u r.1) = ∑ r : {r // r ∈ R}, c2 r • u r.1 := by
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  have hsub : (∑ r : {r // r ∈ R}, c1 r • u r.1) - (∑ r : {r // r ∈ R}, c2 r • u r.1) =
      ∑ r : {r // r ∈ R}, (c1 r - c2 r) • u r.1 := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun r _ => (sub_smul _ _ _).symm
  rw [hsub, edge_model_gram_eq R u a b hgram]
  apply sum_eq_zero; intro i _
  have h0 : (∑ r : {r // r ∈ R}, if i = a r ∨ i = b r then c1 r - c2 r else 0) = 0 := by
    have hsp : ∀ r : {r // r ∈ R},
        (if i = a r ∨ i = b r then c1 r - c2 r else 0) =
        (if i = a r ∨ i = b r then c1 r else 0) - (if i = a r ∨ i = b r then c2 r else 0) :=
      fun r => by split_ifs <;> ring
    simp_rw [hsp, sum_sub_distrib, hS i, sub_self]
  rw [h0, mul_zero]

lemma walk_alt_in_range_S {m0 : ℕ}
    (R : Finset (Fin 157)) (a b : {r // r ∈ R} → Fin m0) (_hab : ∀ r, a r ≠ b r)
    (G : SimpleGraph (Fin m0))
    (hG : ∀ x y, G.Adj x y ↔ ∃ r : {r // r ∈ R}, (a r = x ∧ b r = y) ∨ (a r = y ∧ b r = x))
    {x y : Fin m0} (w : G.Walk x y) :
    ∃ c : {r // r ∈ R} → ℝ, ∀ t : Fin m0,
      (∑ r : {r // r ∈ R}, if t = a r ∨ t = b r then c r else 0) =
        (if t = x then (1 : ℝ) else 0) - ((-1 : ℝ) ^ w.length) * (if t = y then (1 : ℝ) else 0) := by
  classical
  induction w with
  | nil =>
    refine ⟨fun _ => 0, fun t => ?_⟩
    simp
  | @cons u v z hadj w' ih =>
    obtain ⟨r0, hr0⟩ := (hG u v).mp hadj
    obtain ⟨c', hc'⟩ := ih
    let c : {r // r ∈ R} → ℝ := fun r => (if r = r0 then 1 else 0) - c' r
    refine ⟨c, fun t => ?_⟩
    have hsp : ∀ r : {r // r ∈ R},
        (if t = a r ∨ t = b r then c r else 0) =
        (if r = r0 then (if t = a r0 ∨ t = b r0 then (1 : ℝ) else 0) else 0) -
        (if t = a r ∨ t = b r then c' r else 0) := fun r => by
      simp only [c]
      by_cases hrr : r = r0
      · subst hrr; split_ifs <;> ring
      · split_ifs <;> simp
    simp_rw [hsp, sum_sub_distrib, sum_ite_eq', mem_univ, if_true, hc' t]
    have huv : u ≠ v := hadj.ne
    have hedge : (if t = a r0 ∨ t = b r0 then (1 : ℝ) else 0) =
        (if t = u then (1 : ℝ) else 0) + (if t = v then (1 : ℝ) else 0) := by
      rcases hr0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
        by_cases htu : t = u <;> by_cases htv : t = v
        · exact absurd (htu.symm.trans htv) huv
        · simp [htu, huv]
        · simp [htv, huv.symm]
        · simp [htu, htv]
      · rw [h1, h2]
        by_cases htu : t = u <;> by_cases htv : t = v
        · exact absurd (htu.symm.trans htv) huv
        · simp [htu, huv]
        · simp [htv, huv.symm]
        · simp [htu, htv]
    rw [hedge, SimpleGraph.Walk.length_cons, pow_succ]
    ring

lemma walk_alt_int {m0 : ℕ}
    (R : Finset (Fin 157)) (a b : {r // r ∈ R} → Fin m0)
    (G : SimpleGraph (Fin m0))
    (hG : ∀ x y, G.Adj x y ↔ ∃ r : {r // r ∈ R}, (a r = x ∧ b r = y) ∨ (a r = y ∧ b r = x))
    (g : Fin m0 → ℝ) (hg : ∀ r : {r // r ∈ R}, ∃ k : ℤ, g (a r) + g (b r) = (k : ℝ))
    {x y : Fin m0} (w : G.Walk x y) :
    ∃ k : ℤ, g x - ((-1 : ℝ) ^ w.length) * g y = (k : ℝ) := by
  induction w with
  | nil => exact ⟨0, by simp⟩
  | @cons u v z hadj w' ih =>
    obtain ⟨r0, hr0⟩ := (hG u v).mp hadj
    obtain ⟨k1, hk1⟩ := hg r0
    obtain ⟨k2, hk2⟩ := ih
    have huv : g u + g v = (k1 : ℝ) := by
      rcases hr0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rwa [← h1, ← h2]
      · rw [add_comm, ← h1, ← h2]; exact hk1
    refine ⟨k1 - k2, ?_⟩
    rw [SimpleGraph.Walk.length_cons, pow_succ]
    push_cast
    linarith

lemma walk_alt_zero {m0 : ℕ}
    (R : Finset (Fin 157)) (a b : {r // r ∈ R} → Fin m0)
    (G : SimpleGraph (Fin m0))
    (hG : ∀ x y, G.Adj x y ↔ ∃ r : {r // r ∈ R}, (a r = x ∧ b r = y) ∨ (a r = y ∧ b r = x))
    (g : Fin m0 → ℝ) (hg : ∀ r : {r // r ∈ R}, g (a r) + g (b r) = 0)
    {x y : Fin m0} (w : G.Walk x y) :
    g x = ((-1 : ℝ) ^ w.length) * g y := by
  induction w with
  | nil => simp
  | @cons u v z hadj w' ih =>
    obtain ⟨r0, hr0⟩ := (hG u v).mp hadj
    have huv : g u + g v = 0 := by
      rcases hr0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h1, ← h2]; exact hg r0
      · rw [add_comm, ← h1, ← h2]; exact hg r0
    rw [SimpleGraph.Walk.length_cons, pow_succ]
    linarith

lemma edge_model_connected {m0 : ℕ}
    (R : Finset (Fin 157)) (hRne : R.Nonempty)
    (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (hconn : ∀ A B : Finset (Fin 157), A ∪ B = R → Disjoint A B →
      (∀ x ∈ A, ∀ y ∈ B, inner ℝ (u x) (u y) = 0) → A.Nonempty → B.Nonempty → False)
    (a b : {r // r ∈ R} → Fin m0)
    (hactive : ∀ i : Fin m0, ∃ r, i = a r ∨ i = b r)
    (hgram : ∀ r s : {r // r ∈ R},
      inner ℝ (u r.1) (u s.1) = ∑ i : Fin m0,
        (if i = a r ∨ i = b r then (1 : ℝ) else 0) *
        (if i = a s ∨ i = b s then (1 : ℝ) else 0))
    (G : SimpleGraph (Fin m0))
    (hG : ∀ x y, G.Adj x y ↔ ∃ r : {r // r ∈ R}, (a r = x ∧ b r = y) ∨ (a r = y ∧ b r = x)) :
    G.Connected := by
  classical
  obtain ⟨r0, hr0⟩ := hRne
  let i0 : Fin m0 := a ⟨r0, hr0⟩
  have : Nonempty (Fin m0) := ⟨i0⟩
  have hreach : ∀ v : Fin m0, G.Reachable i0 v := by
    intro v
    by_contra hnr
    let U1 := univ.filter (fun x : Fin m0 => G.Reachable i0 x)
    let U2 := univ.filter (fun x : Fin m0 => ¬ G.Reachable i0 x)
    let A := R.filter (fun r => ∃ hr : r ∈ R, a ⟨r, hr⟩ ∈ U1)
    let B := R.filter (fun r => ∃ hr : r ∈ R, a ⟨r, hr⟩ ∈ U2)
    have hab_same : ∀ r : {r // r ∈ R}, a r ∈ U1 ↔ b r ∈ U1 := by
      intro r
      have hadj : G.Adj (a r) (b r) := (hG _ _).mpr ⟨r, Or.inl ⟨rfl, rfl⟩⟩
      simp only [U1, mem_filter, mem_univ, true_and]
      exact ⟨fun h => h.trans hadj.reachable, fun h => h.trans hadj.symm.reachable⟩
    have hAB : A ∪ B = R := by
      ext r
      simp only [A, B, U1, U2, mem_union, mem_filter, mem_univ, true_and]
      constructor
      · rintro (⟨hr, _⟩ | ⟨hr, _⟩) <;> exact hr
      · intro hr
        by_cases h : G.Reachable i0 (a ⟨r, hr⟩)
        · exact Or.inl ⟨hr, hr, h⟩
        · exact Or.inr ⟨hr, hr, h⟩
    have hABd : Disjoint A B := disjoint_left.mpr fun r h1 h2 => by
      obtain ⟨hr, _, ha1⟩ := mem_filter.mp h1
      obtain ⟨_, _, ha2⟩ := mem_filter.mp h2
      exact (mem_filter.mp ha2).2 (mem_filter.mp ha1).2
    have hABo : ∀ x ∈ A, ∀ y ∈ B, inner ℝ (u x) (u y) = 0 := by
      intro x hx y hy
      obtain ⟨hxR, _, hax1⟩ := mem_filter.mp hx
      obtain ⟨hyR, _, hay2⟩ := mem_filter.mp hy
      have hbx1 : b ⟨x, hxR⟩ ∈ U1 := (hab_same ⟨x, hxR⟩).mp hax1
      have hby2 : b ⟨y, hyR⟩ ∈ U2 := by
        simp only [U2, mem_filter, mem_univ, true_and]
        intro hby1
        exact (mem_filter.mp hay2).2 (mem_filter.mp ((hab_same ⟨y, hyR⟩).mpr
          (mem_filter.mpr ⟨mem_univ _, hby1⟩))).2
      rw [hgram ⟨x, hxR⟩ ⟨y, hyR⟩]
      apply sum_eq_zero; intro i _
      by_cases hx' : i = a ⟨x, hxR⟩ ∨ i = b ⟨x, hxR⟩
      · have hi1 : i ∈ U1 := by rcases hx' with rfl | rfl <;> assumption
        have hy' : ¬ (i = a ⟨y, hyR⟩ ∨ i = b ⟨y, hyR⟩) := by
          rintro (rfl | rfl)
          · exact (mem_filter.mp hay2).2 (mem_filter.mp hi1).2
          · exact (mem_filter.mp hby2).2 (mem_filter.mp hi1).2
        simp [hx', hy']
      · simp [hx']
    have hAne : A.Nonempty := ⟨r0, mem_filter.mpr ⟨hr0, hr0, mem_filter.mpr ⟨mem_univ _, SimpleGraph.Reachable.refl i0⟩⟩⟩
    have hBne : B.Nonempty := by
      obtain ⟨rv, hrv⟩ := hactive v
      refine ⟨rv.1, mem_filter.mpr ⟨rv.2, rv.2, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩⟩
      intro ha1
      rcases hrv with rfl | rfl
      · exact hnr ha1
      · exact hnr (mem_filter.mp ((hab_same rv).mp (mem_filter.mpr ⟨mem_univ _, ha1⟩))).2
    exact hconn A B hAB hABd hABo hAne hBne
  exact SimpleGraph.Connected.mk fun x y => (hreach x).symm.trans (hreach y)

end EdgeModelWalks

section NonbipartiteElimination

lemma extend_of_nonbipartite
    (S : Finset (Finset (Fin 157))) (hcard : S.card = 138)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (hno12 : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
    (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (v0 : EuclideanSpace ℝ (Fin 157))
    (hdimV : Module.finrank ℝ V = 19)
    (huV : ∀ x, u x ∈ V)
    (hdiag : ∀ x, inner ℝ (u x) (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (hoff : ∀ x y, x ≠ y → inner ℝ (u x) (u y) = if (∀ L ∈ S, x ∈ L → y ∉ L) then 1 else 0)
    (hsum_L : ∀ L ∈ S, ∑ x ∈ L, u x = v0)
    (hsum_all : ∑ x : Fin 157, u x = (13 : ℝ) • v0)
    (hv0_u : ∀ x, inner ℝ v0 (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (htight : ∀ w ∈ V, ∀ w' ∈ V,
      ∑ x : Fin 157, inner ℝ w (u x) * inner ℝ w' (u x) =
        12 * inner ℝ w w' + inner ℝ w v0 * inner ℝ w' v0)
    {m0 : ℕ}
    (a b : {r // r ∈ univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)} → Fin m0)
    (hab : ∀ r, a r ≠ b r)
    (hdist : ∀ r s, r ≠ s → ({a r, b r} : Finset (Fin m0)) ≠ {a s, b s})
    (hgram : ∀ r s,
      inner ℝ (u r.1) (u s.1) = ∑ i : Fin m0,
        (if i = a r ∨ i = b r then (1 : ℝ) else 0) *
        (if i = a s ∨ i = b s then (1 : ℝ) else 0))
    (G : SimpleGraph (Fin m0))
    (hG : ∀ x y, G.Adj x y ↔ ∃ r, (a r = x ∧ b r = y) ∨ (a r = y ∧ b r = x))
    (hG_conn : G.Connected)
    (w0 : Fin m0) (w_odd : G.Walk w0 w0) (hodd : Odd w_odd.length) :
    ∃ N : Finset (Fin 157), N.card = 13 ∧ ∀ L ∈ S, (N ∩ L).card = 1 := by
  classical
  let R := univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)
  let X := univ.filter (fun x : Fin 157 => 3 ≤ 13 - (S.filter (x ∈ ·)).card)
  have hR78 : 78 ≤ R.card := card_roots_ge_78 S hcard hsize hmeet hno12
  -- Step 1: Every standard basis vector e_i is in range S_map, giving orthonormal f_i ∈ V!
  have hS_basis : ∀ i : Fin m0, ∃ c : {r // r ∈ R} → ℝ,
      ∀ t : Fin m0, (∑ r : {r // r ∈ R}, if t = a r ∨ t = b r then c r else 0) =
        if t = i then (1 : ℝ) else 0 := by
    obtain ⟨c0, hc0⟩ := walk_alt_in_range_S R a b hab G hG w_odd
    have hpow0 : (-1 : ℝ) ^ w_odd.length = -1 := hodd.neg_one_pow
    intro i
    obtain ⟨wi⟩ := hG_conn i w0
    obtain ⟨ci, hci⟩ := walk_alt_in_range_S R a b hab G hG wi
    let s : ℝ := (-1 : ℝ) ^ wi.length
    refine ⟨fun r => ci r + (s / 2) * c0 r, fun t => ?_⟩
    have hsp : ∀ r : {r // r ∈ R},
        (if t = a r ∨ t = b r then ci r + s / 2 * c0 r else 0) =
        (if t = a r ∨ t = b r then ci r else 0) +
          (s / 2) * (if t = a r ∨ t = b r then c0 r else 0) := fun r => by split_ifs <;> ring
    simp_rw [hsp, sum_add_distrib, ← mul_sum, hci t, hc0 t, hpow0]
    simp only [s]
    ring
  choose c_e hc_e using hS_basis
  let f : Fin m0 → EuclideanSpace ℝ (Fin 157) := fun i =>
    ∑ r : {r // r ∈ R}, c_e i r • u r.1
  have hfV : ∀ i : Fin m0, f i ∈ V := fun i =>
    V.sum_mem fun r _ => V.smul_mem _ (huV r.1)
  have hf_orth : ∀ i j : Fin m0, inner ℝ (f i) (f j) = if i = j then 1 else 0 := by
    intro i j
    simp only [f]
    rw [edge_model_gram_eq R u a b hgram]
    have hterm : ∀ t : Fin m0,
        (∑ r : {r // r ∈ R}, if t = a r ∨ t = b r then c_e i r else 0) *
        (∑ s : {r // r ∈ R}, if t = a s ∨ t = b s then c_e j s else 0) =
        if t = i then (if i = j then (1 : ℝ) else 0) else 0 := fun t => by
      rw [hc_e i t, hc_e j t]
      by_cases hti : t = i
      · subst hti; split_ifs <;> norm_num
      · simp [hti]
    simp_rw [hterm, sum_ite_eq', mem_univ, if_true]
  have hu_eq : ∀ r : {r // r ∈ R}, u r.1 = f (a r) + f (b r) := by
    intro r
    have hL : u r.1 = ∑ s : {s // s ∈ R}, (if s = r then (1 : ℝ) else 0) • u s.1 := by
      simp
    have hR : f (a r) + f (b r) = ∑ s : {s // s ∈ R}, (c_e (a r) s + c_e (b r) s) • u s.1 := by
      simp only [f, ← sum_add_distrib]
      exact sum_congr rfl fun s _ => (add_smul _ _ _).symm
    rw [hL, hR]
    apply edge_model_T_eq_of_S_eq R u a b hgram
    intro i
    have hsp1 : (∑ s : {s // s ∈ R}, if i = a s ∨ i = b s then (if s = r then (1 : ℝ) else 0) else 0) =
        if i = a r ∨ i = b r then 1 else 0 := by
      have h1 : ∀ s : {s // s ∈ R},
          (if i = a s ∨ i = b s then (if s = r then (1 : ℝ) else 0) else 0) =
          if s = r then (if i = a r ∨ i = b r then 1 else 0) else 0 := fun s => by
        by_cases hsr : s = r
        · subst hsr; simp
        · simp [hsr]
      simp_rw [h1, sum_ite_eq', mem_univ, if_true]
    have hsp2 : (∑ s : {s // s ∈ R}, if i = a s ∨ i = b s then c_e (a r) s + c_e (b r) s else 0) =
        (if i = a r then (1 : ℝ) else 0) + (if i = b r then (1 : ℝ) else 0) := by
      have h1 : ∀ s : {s // s ∈ R},
          (if i = a s ∨ i = b s then c_e (a r) s + c_e (b r) s else 0) =
          (if i = a s ∨ i = b s then c_e (a r) s else 0) +
          (if i = a s ∨ i = b s then c_e (b r) s else 0) := fun s => by split_ifs <;> ring
      simp_rw [h1, sum_add_distrib, hc_e (a r) i, hc_e (b r) i]
    rw [hsp1, hsp2]
    by_cases ha' : i = a r <;> by_cases hb' : i = b r
    · exact absurd (ha'.symm.trans hb') (hab r)
    · simp [ha', hab r]
    · simp [hb', (hab r).symm]
    · simp [ha', hb']
  -- Step 2: 13 ≤ m0 ≤ 19
  have hm0_le_19 : m0 ≤ 19 := by
    have hlin : LinearIndependent ℝ (fun i : Fin m0 => (⟨f i, hfV i⟩ : V)) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg j
      have h0 : inner ℝ (∑ i : Fin m0, g i • f i) (f j) = 0 := by
        have hval : (∑ i : Fin m0, g i • f i) = 0 := by
          have := congrArg Subtype.val hg
          simpa using this
        rw [hval, inner_zero_left]
      rw [sum_inner] at h0
      have hterm : ∀ i : Fin m0, inner ℝ (g i • f i) (f j) = if i = j then g j else 0 := fun i => by
        rw [inner_smul_left, conj_trivial, hf_orth i j]
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      simp_rw [hterm, sum_ite_eq', mem_univ, if_true] at h0
      exact h0
    have hle := hlin.fintype_card_le_finrank
    rw [Fintype.card_fin, hdimV] at hle
    exact hle
  have hm0_ge_13 : 13 ≤ m0 := by
    have hedge_le : 2 * R.card ≤ m0 * (m0 - 1) := by
      let P_lt := univ.filter (fun p : Fin m0 × Fin m0 => p.1 < p.2)
      have hinj : Function.Injective (fun r : {r // r ∈ R} =>
          if a r < b r then (a r, b r) else (b r, a r)) := by
        intro r1 r2 heq
        by_contra hr12
        apply hdist r1 r2 hr12
        by_cases h1 : a r1 < b r1 <;> by_cases h2 : a r2 < b r2
        · simp only [if_pos h1, if_pos h2, Prod.mk.injEq] at heq; rw [heq.1, heq.2]
        · simp only [if_pos h1, if_neg h2, Prod.mk.injEq] at heq; rw [heq.1, heq.2, pair_comm]
        · simp only [if_neg h1, if_pos h2, Prod.mk.injEq] at heq; rw [← heq.1, ← heq.2, pair_comm]
        · simp only [if_neg h1, if_neg h2, Prod.mk.injEq] at heq; rw [heq.1, heq.2]
      have hR_le : R.card ≤ P_lt.card := by
        have h1 : (univ.image (fun r : {r // r ∈ R} =>
            if a r < b r then (a r, b r) else (b r, a r))) ⊆ P_lt := by
          intro p hp
          rcases mem_image.mp hp with ⟨r, _, rfl⟩
          simp only [P_lt, mem_filter, mem_univ, true_and]
          by_cases h : a r < b r
          · simp [h]
          · have hne := hab r
            have hlt : b r < a r := lt_of_le_of_ne (not_lt.mp h) hne.symm
            simpa [h] using hlt
        have hc := card_le_card h1
        rw [card_image_of_injective _ hinj, card_univ, Fintype.card_coe] at hc
        exact hc
      have hP_card : 2 * P_lt.card = m0 * (m0 - 1) := by
        have hgt_eq : (univ.filter (fun p : Fin m0 × Fin m0 => p.2 < p.1)).card = P_lt.card := by
          apply Finset.card_bij (fun p _ => (p.2, p.1))
          · intro ⟨i, j⟩ hp; simpa [P_lt] using hp
          · intro ⟨i1, j1⟩ _ ⟨i2, j2⟩ _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
          · intro ⟨i, j⟩ hp; exact ⟨(j, i), by simpa [P_lt] using hp, rfl⟩
        have heq_card : (univ.filter (fun p : Fin m0 × Fin m0 => p.1 = p.2)).card = m0 := by
          have : univ.filter (fun p : Fin m0 × Fin m0 => p.1 = p.2) =
              univ.image (fun i : Fin m0 => (i, i)) := by ext ⟨i, j⟩; simp [eq_comm]
          rw [this, card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), card_univ,
            Fintype.card_fin]
        have hdisj1 : Disjoint (univ.filter (fun p : Fin m0 × Fin m0 => p.1 = p.2)) P_lt :=
          disjoint_left.mpr fun ⟨i, j⟩ h1 h2 => by
            simp only [P_lt, mem_filter, mem_univ, true_and] at h1 h2; omega
        have hdisj2 : Disjoint ((univ.filter (fun p : Fin m0 × Fin m0 => p.1 = p.2)) ∪ P_lt)
            (univ.filter (fun p : Fin m0 × Fin m0 => p.2 < p.1)) :=
          disjoint_left.mpr fun ⟨i, j⟩ h1 h2 => by
            simp only [P_lt, mem_union, mem_filter, mem_univ, true_and] at h1 h2; omega
        have hunion : (univ.filter (fun p : Fin m0 × Fin m0 => p.1 = p.2)) ∪ P_lt ∪
            (univ.filter (fun p : Fin m0 × Fin m0 => p.2 < p.1)) = univ := by
          ext ⟨i, j⟩; simp only [P_lt, mem_union, mem_filter, mem_univ, true_and, iff_true]; omega
        have hc := congrArg Finset.card hunion
        rw [card_union_of_disjoint hdisj2, card_union_of_disjoint hdisj1, heq_card, hgt_eq,
          card_univ, Fintype.card_prod, Fintype.card_fin] at hc
        have hmul : m0 * (m0 - 1) + m0 = m0 * m0 := by
          cases m0 with
          | zero => simp
          | succ n => simp [Nat.mul_succ]
        omega
      omega
    by_contra hlt
    push Not at hlt
    have hm12 : m0 ≤ 12 := by omega
    have hmul : m0 * (m0 - 1) ≤ 12 * 11 := Nat.mul_le_mul hm12 (by omega)
    omega
  -- Step 3: ⟪f i, v0⟫ = 1 for all i : Fin m0
  have hf_v0 : ∀ i : Fin m0, inner ℝ (f i) v0 = 1 := by
    let g : Fin m0 → ℝ := fun i => inner ℝ (f i) v0 - 1
    have hg : ∀ r : {r // r ∈ R}, g (a r) + g (b r) = 0 := fun r => by
      simp only [g]
      have hsum : inner ℝ (f (a r)) v0 + inner ℝ (f (b r)) v0 = inner ℝ (u r.1) v0 := by
        rw [hu_eq r, inner_add_left]
      have hv2 : inner ℝ (u r.1) v0 = 2 := by
        rw [real_inner_comm, hv0_u, (mem_filter.mp r.2).2]; norm_num
      linarith
    have hw0_eq := walk_alt_zero R a b G hG g hg w_odd
    rw [hodd.neg_one_pow] at hw0_eq
    have hg0 : g w0 = 0 := by linarith
    intro i
    obtain ⟨wi⟩ := hG_conn i w0
    have hi_eq := walk_alt_zero R a b G hG g hg wi
    rw [hg0, mul_zero] at hi_eq
    linarith
  -- Step 4: Bessel's inequality for {f i}
  have hbessel : ∀ z : EuclideanSpace ℝ (Fin 157),
      ∑ i : Fin m0, inner ℝ (f i) z ^ 2 ≤ inner ℝ z z := by
    intro z
    let proj : EuclideanSpace ℝ (Fin 157) := ∑ i : Fin m0, inner ℝ (f i) z • f i
    have hnn : (0 : ℝ) ≤ inner ℝ (z - proj) (z - proj) := real_inner_self_nonneg
    have hzp : inner ℝ z proj = ∑ i : Fin m0, inner ℝ (f i) z ^ 2 := by
      simp only [proj, inner_sum]
      exact sum_congr rfl fun i _ => by rw [inner_smul_right, real_inner_comm z (f i)]; ring
    have hpz : inner ℝ proj z = ∑ i : Fin m0, inner ℝ (f i) z ^ 2 := by
      rw [real_inner_comm]; exact hzp
    have hpp : inner ℝ proj proj = ∑ i : Fin m0, inner ℝ (f i) z ^ 2 := by
      simp only [proj, sum_inner]
      apply sum_congr rfl; intro i _
      rw [inner_sum]
      have ht : ∀ j : Fin m0, inner ℝ (inner ℝ (f i) z • f i) (inner ℝ (f j) z • f j) =
          if j = i then inner ℝ (f i) z ^ 2 else 0 := fun j => by
        rw [inner_smul_left, inner_smul_right, conj_trivial, hf_orth i j]
        by_cases hji : j = i
        · subst hji; simp; ring
        · simp [hji, Ne.symm hji]
      simp_rw [ht, sum_ite_eq', mem_univ, if_true]
    rw [inner_sub_left, inner_sub_right, inner_sub_right, hzp, hpz, hpp] at hnn
    linarith
  -- Step 5: All-integral vs all-half-integral dichotomy for every point x : Fin 157
  have hdich : ∀ x : Fin 157,
      (∀ i : Fin m0, ∃ k : ℤ, inner ℝ (f i) (u x) = (k : ℝ)) ∨
      (∀ i : Fin m0, ∃ k : ℤ, 2 * inner ℝ (f i) (u x) = (2 * k + 1 : ℤ)) := by
    intro x
    let g : Fin m0 → ℝ := fun i => inner ℝ (f i) (u x)
    have hg : ∀ r : {r // r ∈ R}, ∃ k : ℤ, g (a r) + g (b r) = (k : ℝ) := fun r => by
      have hsum : g (a r) + g (b r) = inner ℝ (u r.1) (u x) := by
        simp only [g]; rw [← inner_add_left, ← hu_eq r]
      rw [hsum]
      by_cases hrx : r.1 = x
      · subst hrx; exact ⟨2, by rw [hdiag, (mem_filter.mp r.2).2]; norm_num⟩
      · rw [hoff r.1 x hrx]
        split_ifs
        · exact ⟨1, by norm_num⟩
        · exact ⟨0, by norm_num⟩
    obtain ⟨k0, hk0⟩ := walk_alt_int R a b G hG g hg w_odd
    rw [hodd.neg_one_pow] at hk0
    have h2g0 : 2 * g w0 = (k0 : ℝ) := by linarith
    rcases Int.even_or_odd k0 with ⟨m, hm⟩ | ⟨m, hm⟩
    · left
      have hg0_int : g w0 = (m : ℝ) := by
        rw [hm] at h2g0; push_cast at h2g0; linarith
      intro i
      obtain ⟨wi⟩ := hG_conn i w0
      obtain ⟨ki, hki⟩ := walk_alt_int R a b G hG g hg wi
      rcases Nat.even_or_odd wi.length with hev | hod
      · rw [hev.neg_one_pow, one_mul, hg0_int] at hki
        exact ⟨ki + m, by push_cast; linarith⟩
      · rw [hod.neg_one_pow, hg0_int] at hki
        exact ⟨ki - m, by push_cast; linarith⟩
    · right
      have hg0_half : 2 * g w0 = ((2 * m + 1 : ℤ) : ℝ) := by
        rw [hm] at h2g0; exact h2g0
      intro i
      obtain ⟨wi⟩ := hG_conn i w0
      obtain ⟨ki, hki⟩ := walk_alt_int R a b G hG g hg wi
      rcases Nat.even_or_odd wi.length with hev | hod
      · rw [hev.neg_one_pow, one_mul] at hki
        refine ⟨m + ki, ?_⟩
        push_cast at hg0_half ⊢
        linarith
      · rw [hod.neg_one_pow] at hki
        refine ⟨ki - m - 1, ?_⟩
        push_cast at hg0_half ⊢
        linarith
  -- Step 6: Show H_half = ∅, then extract the 139th block from f w0!
  let H_half : Finset (Fin 157) := univ.filter (fun x : Fin 157 =>
    ¬ ∀ i : Fin m0, ∃ k : ℤ, inner ℝ (f i) (u x) = (k : ℝ))
  have hH_half_spec : ∀ y ∈ H_half, ∀ i : Fin m0,
      ∃ k : ℤ, 2 * inner ℝ (f i) (u y) = (2 * k + 1 : ℤ) := fun y hy =>
    (hdich y).resolve_left (mem_filter.mp hy).2
  have hH_empty : H_half = ∅ := by
    by_contra hne
    have hHne : H_half.Nonempty := nonempty_iff_ne_empty.mpr hne
    have hsq_ge : ∀ y ∈ H_half, ∀ i : Fin m0, (1 / 4 : ℝ) ≤ inner ℝ (f i) (u y) ^ 2 := by
      intro y hy i
      obtain ⟨k, hk⟩ := hH_half_spec y hy i
      have hz : (1 : ℤ) ≤ (2 * k + 1) ^ 2 := by
        rcases le_or_gt k (-1) with h | h <;> nlinarith
      have hr : (1 : ℝ) ≤ ((2 * k + 1 : ℤ) : ℝ) ^ 2 := by exact_mod_cast hz
      rw [← hk] at hr
      nlinarith
    have hsum_ge : ∀ y ∈ H_half, (m0 : ℝ) / 4 ≤ ∑ i : Fin m0, inner ℝ (f i) (u y) ^ 2 := by
      intro y hy
      calc (m0 : ℝ) / 4 = ∑ _i : Fin m0, (1 / 4 : ℝ) := by
            rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        _ ≤ ∑ i : Fin m0, inner ℝ (f i) (u y) ^ 2 := sum_le_sum fun i _ => hsq_ge y hy i
    have hdelta_ge_m0 : ∀ y ∈ H_half, (m0 : ℝ) / 4 ≤ ((13 - (S.filter (y ∈ ·)).card : ℕ) : ℝ) := by
      intro y hy
      calc (m0 : ℝ) / 4 ≤ ∑ i : Fin m0, inner ℝ (f i) (u y) ^ 2 := hsum_ge y hy
        _ ≤ inner ℝ (u y) (u y) := hbessel (u y)
        _ = ((13 - (S.filter (y ∈ ·)).card : ℕ) : ℝ) := hdiag y
    have hdelta_ge_4 : ∀ y ∈ H_half, 4 ≤ 13 - (S.filter (y ∈ ·)).card := by
      intro y hy
      have h1 := hdelta_ge_m0 y hy
      have hm13 : (13 : ℝ) ≤ (m0 : ℝ) := by exact_mod_cast hm0_ge_13
      have hgt3 : (3 : ℝ) < ((13 - (S.filter (y ∈ ·)).card : ℕ) : ℝ) := by linarith
      have hn : 3 < 13 - (S.filter (y ∈ ·)).card := by exact_mod_cast hgt3
      omega
    have hH_sub_X : H_half ⊆ X := fun y hy =>
      mem_filter.mpr ⟨mem_univ _, by have := hdelta_ge_4 y hy; omega⟩
    obtain ⟨x0, hx0H, hx0_min⟩ := exists_min_image H_half
      (fun y => 13 - (S.filter (y ∈ ·)).card) hHne
    let t0 : ℕ := 13 - (S.filter (x0 ∈ ·)).card
    have ht0_ge4 : 4 ≤ t0 := hdelta_ge_4 x0 hx0H
    have ht0_le7 : t0 ≤ 7 := delta_le_7 S hcard hsize hmeet hno12 x0
    -- Every block L containing x0 contains another point yL ∈ (L.erase x0) ∩ H_half!
    have hex_other : ∀ L ∈ S.filter (x0 ∈ ·), ∃ y ∈ L, y ≠ x0 ∧ y ∈ H_half := by
      intro L hL
      by_contra hnone
      push Not at hnone
      have hall_int : ∀ y ∈ L.erase x0, ∃ k : ℤ, inner ℝ (f w0) (u y) = (k : ℝ) := by
        intro y hy
        have hyL : y ∈ L := (mem_erase.mp hy).2
        have hyne : y ≠ x0 := (mem_erase.mp hy).1
        have hnotH : y ∉ H_half := hnone y hyL hyne
        have hint : ∀ i : Fin m0, ∃ k : ℤ, inner ℝ (f i) (u y) = (k : ℝ) := by
          simpa [H_half] using hnotH
        exact hint w0
      choose ky hky using fun y : {y // y ∈ L.erase x0} => hall_int y.1 y.2
      have hsumL : ∑ y ∈ L, inner ℝ (f w0) (u y) = 1 := by
        rw [← inner_sum, hsum_L L (mem_filter.mp hL).1, hf_v0 w0]
      rw [← add_sum_erase L (fun y => inner ℝ (f w0) (u y)) (mem_filter.mp hL).2] at hsumL
      have hsum_er : ∑ y ∈ L.erase x0, inner ℝ (f w0) (u y) =
          ((∑ y : {y // y ∈ L.erase x0}, ky y : ℤ) : ℝ) := by
        rw [Int.cast_sum]
        symm
        apply Finset.sum_bij (fun y _ => y.1)
        · intro y _; exact y.2
        · intro y1 _ y2 _ h; exact Subtype.ext h
        · intro y hy; exact ⟨⟨y, hy⟩, mem_univ _, rfl⟩
        · intro y _; exact (hky y).symm
      obtain ⟨k0, hk0⟩ := hH_half_spec x0 hx0H w0
      have h2eq : ((2 * k0 + 1 : ℤ) : ℝ) = ((2 * (1 - ∑ y : {y // y ∈ L.erase x0}, ky y) : ℤ) : ℝ) := by
        rw [hsum_er] at hsumL
        rw [← hk0]; push_cast at hsumL ⊢; linarith
      have hz : 2 * k0 + 1 = 2 * (1 - ∑ y : {y // y ∈ L.erase x0}, ky y) := by exact_mod_cast h2eq
      omega
    choose yL hyL_mem hyL_ne hyL_H using fun L : {L // L ∈ S.filter (x0 ∈ ·)} => hex_other L.1 L.2
    have hyL_inj : Function.Injective yL := by
      intro L1 L2 heq
      by_contra hneL
      have h1 := card_eq_one_iff_existsUnique.mp (hmeet L1.1 (mem_filter.mp L1.2).1
        L2.1 (mem_filter.mp L2.2).1 (fun h => hneL (Subtype.ext h)))
      have hy_in : yL L1 ∈ L1.1 ∩ L2.1 := mem_inter.mpr ⟨hyL_mem L1, heq ▸ hyL_mem L2⟩
      have hx_in : x0 ∈ L1.1 ∩ L2.1 := mem_inter.mpr ⟨(mem_filter.mp L1.2).2, (mem_filter.mp L2.2).2⟩
      exact hyL_ne L1 (h1.unique hy_in hx_in)
    have hH_card_ge : 14 - t0 ≤ H_half.card := by
      have hsub : insert x0 (univ.image yL) ⊆ H_half := by
        intro z hz
        rcases mem_insert.mp hz with rfl | himg
        · exact hx0H
        · rcases mem_image.mp himg with ⟨L, _, rfl⟩; exact hyL_H L
      have hx0_not : x0 ∉ univ.image yL := by
        intro h; rcases mem_image.mp h with ⟨L, _, hL⟩; exact hyL_ne L hL
      have hc := card_le_card hsub
      rw [card_insert_of_notMem hx0_not, card_image_of_injective _ hyL_inj, card_univ,
        Fintype.card_coe] at hc
      have hle13 := deg_le_13 S hsize hmeet x0
      omega
    -- Excess moment bound forces t0 = 4!
    have ht0_bound : (14 - t0 : ℤ) * (t0 : ℤ) * ((t0 : ℤ) - 2) ≤ 95 := by
      have hsumX : ∑ y ∈ X, ((13 - (S.filter (y ∈ ·)).card : ℕ) : ℤ) *
          (((13 - (S.filter (y ∈ ·)).card : ℕ) : ℤ) - 2) = 95 := by
        rw [← sum_delta_excess_eq S hcard hsize hmeet, ← sum_subset (subset_univ X)]
        intro y _ hyX
        have hle := deg_le_13 S hsize hmeet y
        have hne12 := hno12 y
        simp only [X, mem_filter, mem_univ, true_and, not_le] at hyX
        have h02 : 13 - (S.filter (y ∈ ·)).card = 0 ∨ 13 - (S.filter (y ∈ ·)).card = 2 := by omega
        rcases h02 with h | h <;> simp [h]
      have hnn : ∀ y ∈ X, (0 : ℤ) ≤ ((13 - (S.filter (y ∈ ·)).card : ℕ) : ℤ) *
          (((13 - (S.filter (y ∈ ·)).card : ℕ) : ℤ) - 2) := fun y hy => by
        have h3 : 3 ≤ 13 - (S.filter (y ∈ ·)).card := (mem_filter.mp hy).2
        nlinarith
      have hterm_ge : ∀ y ∈ H_half, (t0 : ℤ) * ((t0 : ℤ) - 2) ≤
          ((13 - (S.filter (y ∈ ·)).card : ℕ) : ℤ) *
            (((13 - (S.filter (y ∈ ·)).card : ℕ) : ℤ) - 2) := fun y hy => by
        have hmin : t0 ≤ 13 - (S.filter (y ∈ ·)).card := hx0_min y hy
        have hminz : (t0 : ℤ) ≤ ((13 - (S.filter (y ∈ ·)).card : ℕ) : ℤ) := by exact_mod_cast hmin
        nlinarith
      have hc1 : ((14 - t0 : ℕ) : ℤ) ≤ (H_half.card : ℤ) := by exact_mod_cast hH_card_ge
      have h14 : ((14 - t0 : ℕ) : ℤ) = 14 - (t0 : ℤ) := by omega
      have h0 : (0 : ℤ) ≤ (t0 : ℤ) * ((t0 : ℤ) - 2) := by nlinarith
      calc (14 - (t0 : ℤ)) * (t0 : ℤ) * ((t0 : ℤ) - 2)
          = (14 - (t0 : ℤ)) * ((t0 : ℤ) * ((t0 : ℤ) - 2)) := by ring
        _ ≤ (H_half.card : ℤ) * ((t0 : ℤ) * ((t0 : ℤ) - 2)) := by nlinarith
        _ = ∑ _y ∈ H_half, (t0 : ℤ) * ((t0 : ℤ) - 2) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ y ∈ H_half, ((13 - (S.filter (y ∈ ·)).card : ℕ) : ℤ) *
              (((13 - (S.filter (y ∈ ·)).card : ℕ) : ℤ) - 2) := sum_le_sum hterm_ge
        _ ≤ ∑ y ∈ X, ((13 - (S.filter (y ∈ ·)).card : ℕ) : ℤ) *
              (((13 - (S.filter (y ∈ ·)).card : ℕ) : ℤ) - 2) :=
            sum_le_sum_of_subset_of_nonneg hH_sub_X fun y hy _ => hnn y hy
        _ = 95 := hsumX
    have ht0_eq_4 : t0 = 4 := by
      have : t0 = 4 ∨ t0 = 5 ∨ t0 = 6 ∨ t0 = 7 := by omega
      rcases this with h | h | h | h
      · exact h
      · rw [h] at ht0_bound; norm_num at ht0_bound
      · rw [h] at ht0_bound; norm_num at ht0_bound
      · rw [h] at ht0_bound; norm_num at ht0_bound
    have hH10 : 10 ≤ H_half.card := by omega
    have hm0_le_16 : m0 ≤ 16 := by
      have h1 := hdelta_ge_m0 x0 hx0H
      have h2 : ((13 - (S.filter (x0 ∈ ·)).card : ℕ) : ℝ) = 4 := by
        change (t0 : ℝ) = 4; rw [ht0_eq_4]; norm_num
      rw [h2] at h1
      have h3 : (m0 : ℝ) ≤ 16 := by linarith
      exact_mod_cast h3
    -- 2 * |R| ≥ 192
    have h2R_ge_192 : 192 ≤ 2 * R.card := by
      have hsum1 : 2 * (R.card : ℤ) + ∑ x ∈ X, ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) = 247 := by
        have htot : (∑ x : Fin 157, ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ)) = 247 := by
          exact_mod_cast sum_delta_eq S hcard hsize hmeet
        have hpart : ∀ x : Fin 157, ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) =
            (if x ∈ R then 2 else 0) + (if x ∈ X then ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) else 0) := by
          intro x
          have hle := deg_le_13 S hsize hmeet x; have hne12 := hno12 x
          by_cases h11 : (S.filter (x ∈ ·)).card = 11
          · have hxR : x ∈ R := mem_filter.mpr ⟨mem_univ _, h11⟩
            have hxX : x ∉ X := by simp [X, h11]
            simp [hxR, hxX, h11]
          · have hxR : x ∉ R := by simp [R, h11]
            by_cases h13 : (S.filter (x ∈ ·)).card = 13
            · have hxX : x ∉ X := by simp [X, h13]
              simp [hxR, hxX, h13]
            · have hxX : x ∈ X := by simp [X]; omega
              simp [hxR, hxX]
        have hRsum : (∑ x : Fin 157, if x ∈ R then (2 : ℤ) else 0) = 2 * (R.card : ℤ) := by
          rw [← sum_subset (subset_univ R) (fun x _ hx => if_neg hx),
            sum_congr rfl (fun x hx => if_pos hx), sum_const, nsmul_eq_mul]; ring
        have hXsum : (∑ x : Fin 157, if x ∈ X then ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) else 0) =
            ∑ x ∈ X, ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) := by
          rw [← sum_subset (subset_univ X) (fun x _ hx => if_neg hx)]
          exact sum_congr rfl fun x hx => if_pos hx
        have hsplit : ∑ x : Fin 157, ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) =
            2 * (R.card : ℤ) + ∑ x ∈ X, ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) := by
          rw [sum_congr rfl fun x _ => hpart x, sum_add_distrib, hRsum, hXsum]
        linarith
      have hsumX : ∑ x ∈ X, ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) *
          (((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) - 2) = 95 := by
        rw [← sum_delta_excess_eq S hcard hsize hmeet, ← sum_subset (subset_univ X)]
        intro x _ hxX
        have hle := deg_le_13 S hsize hmeet x; have hne12 := hno12 x
        simp only [X, mem_filter, mem_univ, true_and, not_le] at hxX
        have h02 : 13 - (S.filter (x ∈ ·)).card = 0 ∨ 13 - (S.filter (x ∈ ·)).card = 2 := by omega
        rcases h02 with h | h <;> simp [h]
      have hdiff40 : (40 : ℤ) ≤ ∑ x ∈ X, ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) *
          (((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) - 3) := by
        have hnn : ∀ x ∈ X, (0 : ℤ) ≤ ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) *
            (((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) - 3) := fun x hx => by
          have h3 : 3 ≤ 13 - (S.filter (x ∈ ·)).card := (mem_filter.mp hx).2; nlinarith
        have h4 : ∀ y ∈ H_half, (4 : ℤ) ≤ ((13 - (S.filter (y ∈ ·)).card : ℕ) : ℤ) *
            (((13 - (S.filter (y ∈ ·)).card : ℕ) : ℤ) - 3) := fun y hy => by
          have hge4 : 4 ≤ 13 - (S.filter (y ∈ ·)).card := hdelta_ge_4 y hy; nlinarith
        calc (40 : ℤ) ≤ 4 * (H_half.card : ℤ) := by omega
          _ = ∑ _y ∈ H_half, (4 : ℤ) := by rw [sum_const, nsmul_eq_mul]; ring
          _ ≤ ∑ y ∈ H_half, _ := sum_le_sum h4
          _ ≤ ∑ x ∈ X, _ := sum_le_sum_of_subset_of_nonneg hH_sub_X fun x hx _ => hnn x hx
      have hrel : ∑ x ∈ X, ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) *
          (((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) - 3) =
          95 - ∑ x ∈ X, ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) := by
        rw [← hsumX, ← sum_sub_distrib]
        exact sum_congr rfl fun _ _ => by ring
      omega
    -- Projected norm budget contradiction: 10 * (m0 / 4) ≤ 13 * m0 - 2 * |R| ≤ 13 * m0 - 192!
    have hbudget : ∑ x ∈ X, ∑ i : Fin m0, inner ℝ (f i) (u x) ^ 2 =
        13 * (m0 : ℝ) - 2 * (R.card : ℝ) := by
      have htot : ∑ i : Fin m0, ∑ x : Fin 157, inner ℝ (f i) (u x) ^ 2 = 13 * (m0 : ℝ) := by
        have hi : ∀ i : Fin m0, ∑ x : Fin 157, inner ℝ (f i) (u x) ^ 2 = 13 := fun i => by
          have ht := htight (f i) (hfV i) (f i) (hfV i)
          rw [hf_orth i i, if_pos rfl, hf_v0 i] at ht
          have hsq : ∀ x : Fin 157, inner ℝ (f i) (u x) ^ 2 = inner ℝ (f i) (u x) * inner ℝ (f i) (u x) :=
            fun _ => sq _
          simp_rw [hsq, ht]; norm_num
        rw [sum_congr rfl fun i _ => hi i, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      rw [sum_comm] at htot
      have hu_zero : ∀ x : Fin 157, (S.filter (x ∈ ·)).card = 13 → u x = 0 := fun x hx =>
        (inner_self_eq_zero (𝕜 := ℝ)).mp (by rw [hdiag x, hx]; norm_num)
      have hRX_disj : Disjoint R X := disjoint_left.mpr fun x h1 h2 => by
        have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
      have hsplit : ∑ x : Fin 157, ∑ i : Fin m0, inner ℝ (f i) (u x) ^ 2 =
          (∑ r ∈ R, ∑ i : Fin m0, inner ℝ (f i) (u r) ^ 2) +
          ∑ x ∈ X, ∑ i : Fin m0, inner ℝ (f i) (u x) ^ 2 := by
        rw [← sum_union hRX_disj, ← sum_subset (subset_univ (R ∪ X))]
        intro x _ hx
        simp only [mem_union, not_or] at hx
        have hle := deg_le_13 S hsize hmeet x; have hne12 := hno12 x
        have h13 : (S.filter (x ∈ ·)).card = 13 := by
          simp only [R, X, mem_filter, mem_univ, true_and, not_le] at hx; omega
        exact sum_eq_zero fun i _ => by rw [hu_zero x h13, inner_zero_right]; norm_num
      have hR_val : ∑ r ∈ R, ∑ i : Fin m0, inner ℝ (f i) (u r) ^ 2 = 2 * (R.card : ℝ) := by
        have hr2 : ∀ r ∈ R, ∑ i : Fin m0, inner ℝ (f i) (u r) ^ 2 = 2 := by
          intro r hr
          let rr : {r // r ∈ R} := ⟨r, hr⟩
          have ht : ∀ i : Fin m0, inner ℝ (f i) (u r) ^ 2 =
              if i = a rr ∨ i = b rr then 1 else 0 := fun i => by
            have h1 : inner ℝ (f i) (u r) = (if i = a rr then (1 : ℝ) else 0) +
                (if i = b rr then (1 : ℝ) else 0) := by
              change inner ℝ (f i) (u rr.1) = _
              rw [hu_eq rr, inner_add_right, hf_orth i (a rr), hf_orth i (b rr)]
            rw [h1]
            by_cases ha' : i = a rr <;> by_cases hb' : i = b rr
            · exact absurd (ha'.symm.trans hb') (hab rr)
            · simp [ha', hab rr]
            · simp [hb', (hab rr).symm]
            · simp [ha', hb']
          simp_rw [ht]
          rw [← sum_subset (subset_univ ({a rr, b rr} : Finset (Fin m0))) (fun i _ hi => by
            simp only [mem_insert, mem_singleton, not_or] at hi; simp [hi.1, hi.2]),
            sum_insert (by simp [hab rr]), sum_singleton]
          simp; norm_num
        rw [sum_congr rfl hr2, sum_const, nsmul_eq_mul]; ring
      linarith
    have hlow : (10 : ℝ) * ((m0 : ℝ) / 4) ≤ ∑ x ∈ X, ∑ i : Fin m0, inner ℝ (f i) (u x) ^ 2 := by
      have hH10r : (10 : ℝ) ≤ (H_half.card : ℝ) := by exact_mod_cast hH10
      calc (10 : ℝ) * ((m0 : ℝ) / 4)
          ≤ (H_half.card : ℝ) * ((m0 : ℝ) / 4) := by nlinarith
        _ = ∑ _y ∈ H_half, (m0 : ℝ) / 4 := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ y ∈ H_half, ∑ i : Fin m0, inner ℝ (f i) (u y) ^ 2 := sum_le_sum hsum_ge
        _ ≤ ∑ x ∈ X, ∑ i : Fin m0, inner ℝ (f i) (u x) ^ 2 :=
            sum_le_sum_of_subset_of_nonneg hH_sub_X fun x _ _ =>
              sum_nonneg fun i _ => sq_nonneg _
    have h192r : (192 : ℝ) ≤ 2 * (R.card : ℝ) := by exact_mod_cast h2R_ge_192
    have hm16r : (m0 : ℝ) ≤ 16 := by exact_mod_cast hm0_le_16
    linarith
  -- Extract 139th block from f w0!
  have hfw0_int : ∀ x : Fin 157, ∃ k : ℤ, inner ℝ (f w0) (u x) = (k : ℝ) := by
    intro x
    have hx_not : x ∉ H_half := by rw [hH_empty]; exact notMem_empty x
    have hall : ∀ i : Fin m0, ∃ k : ℤ, inner ℝ (f i) (u x) = (k : ℝ) := by
      simpa [H_half] using hx_not
    exact hall w0
  exact new_block_of_unit_int S V u v0 hsum_L hsum_all htight (f w0) (hfV w0)
    (by rw [hf_orth w0 w0, if_pos rfl]) (hf_v0 w0) hfw0_int

end NonbipartiteElimination

section BipartiteElimination

lemma bipartite_partition_of_no_odd_walk {m0 : ℕ}
    (G : SimpleGraph (Fin m0)) (hG_conn : G.Connected) (i0 : Fin m0)
    (hno_odd : ∀ (v : Fin m0) (w : G.Walk v v), ¬ Odd w.length) :
    ∃ A0 B0 : Finset (Fin m0),
      i0 ∈ A0 ∧ A0 ∪ B0 = univ ∧ Disjoint A0 B0 ∧
      (∀ x y : Fin m0, G.Adj x y → (x ∈ A0 ∧ y ∈ B0) ∨ (x ∈ B0 ∧ y ∈ A0)) ∧
      (∀ (x : Fin m0) (w : G.Walk x i0),
        (-1 : ℝ) ^ w.length = if x ∈ A0 then (1 : ℝ) else -1) := by
  classical
  let A0 : Finset (Fin m0) := univ.filter (fun v => ∃ w : G.Walk i0 v, Even w.length)
  let B0 : Finset (Fin m0) := univ.filter (fun v => ¬ ∃ w : G.Walk i0 v, Even w.length)
  have hi0 : i0 ∈ A0 := mem_filter.mpr ⟨mem_univ _, SimpleGraph.Walk.nil, by simp⟩
  have hunion : A0 ∪ B0 = univ := by
    ext v; simp only [A0, B0, mem_union, mem_filter, mem_univ, true_and]; tauto
  have hdisj : Disjoint A0 B0 :=
    disjoint_left.mpr fun v h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
  have hadj_bip : ∀ x y : Fin m0, G.Adj x y → (x ∈ A0 ∧ y ∈ B0) ∨ (x ∈ B0 ∧ y ∈ A0) := by
    intro x y hxy
    by_cases hx : x ∈ A0
    · left
      refine ⟨hx, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
      rintro ⟨wy, hwy⟩
      obtain ⟨wx, hwx⟩ := (mem_filter.mp hx).2
      let wloop : G.Walk i0 i0 := (wx.concat hxy).append wy.reverse
      have hlen : wloop.length = wx.length + 1 + wy.length := by
        simp [wloop, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_concat,
          SimpleGraph.Walk.length_reverse]
      have hodd : Odd wloop.length := by
        rcases hwx with ⟨a, ha⟩; rcases hwy with ⟨b, hb⟩
        exact ⟨a + b, by omega⟩
      exact hno_odd i0 wloop hodd
    · right
      have hxB : x ∈ B0 := mem_filter.mpr ⟨mem_univ _, fun h => hx (mem_filter.mpr ⟨mem_univ _, h⟩)⟩
      refine ⟨hxB, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
      obtain ⟨wx⟩ := hG_conn i0 x
      have hwx_odd : Odd wx.length := by
        rcases Nat.even_or_odd wx.length with hev | hod
        · exact absurd ⟨wx, hev⟩ (mem_filter.mp hxB).2
        · exact hod
      refine ⟨wx.concat hxy, ?_⟩
      rw [SimpleGraph.Walk.length_concat]
      rcases hwx_odd with ⟨a, ha⟩
      exact ⟨a + 1, by omega⟩
  have hwalk_sgn : ∀ (x : Fin m0) (w : G.Walk x i0),
      (-1 : ℝ) ^ w.length = if x ∈ A0 then (1 : ℝ) else -1 := by
    intro x w
    by_cases hx : x ∈ A0
    · rw [if_pos hx]
      obtain ⟨wx, hwx⟩ := (mem_filter.mp hx).2
      have hloop := hno_odd i0 (wx.append w)
      rw [SimpleGraph.Walk.length_append] at hloop
      have hev : Even w.length := by
        rcases Nat.even_or_odd w.length with h | h
        · exact h
        · exfalso
          rcases hwx with ⟨a, ha⟩; rcases h with ⟨b, hb⟩
          exact hloop ⟨a + b, by omega⟩
      exact hev.neg_one_pow
    · rw [if_neg hx]
      have hnot : ¬ Even w.length := fun hev =>
        hx (mem_filter.mpr ⟨mem_univ _, w.reverse, by rw [SimpleGraph.Walk.length_reverse]; exact hev⟩)
      have hod : Odd w.length := (Nat.even_or_odd w.length).resolve_left hnot
      exact hod.neg_one_pow
  exact ⟨A0, B0, hi0, hunion, hdisj, hadj_bip, hwalk_sgn⟩

lemma bipartite_contradiction_le_17 {m0 : ℕ} (hm0 : m0 ≤ 17)
    (R : Finset (Fin 157)) (hR78 : 78 ≤ R.card)
    (a b : {r // r ∈ R} → Fin m0)
    (hdist : ∀ r s, r ≠ s → ({a r, b r} : Finset (Fin m0)) ≠ {a s, b s})
    (A0 B0 : Finset (Fin m0)) (hunion : A0 ∪ B0 = univ) (hdisj : Disjoint A0 B0)
    (hbip : ∀ r : {r // r ∈ R}, (a r ∈ A0 ∧ b r ∈ B0) ∨ (a r ∈ B0 ∧ b r ∈ A0)) : False := by
  classical
  let f : {r // r ∈ R} → Fin m0 × Fin m0 := fun r =>
    if a r ∈ A0 then (a r, b r) else (b r, a r)
  have hf_mem : ∀ r : {r // r ∈ R}, f r ∈ A0 ×ˢ B0 := by
    intro r
    rcases hbip r with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · simp only [f, if_pos ha, mem_product]; exact ⟨ha, hb⟩
    · have hna : a r ∉ A0 := fun h => disjoint_left.mp hdisj h ha
      simp only [f, if_neg hna, mem_product]; exact ⟨hb, ha⟩
  have hf_inj : Function.Injective f := by
    intro r1 r2 heq
    by_contra hne
    apply hdist r1 r2 hne
    by_cases h1 : a r1 ∈ A0 <;> by_cases h2 : a r2 ∈ A0
    · simp only [f, if_pos h1, if_pos h2, Prod.mk.injEq] at heq; rw [heq.1, heq.2]
    · simp only [f, if_pos h1, if_neg h2, Prod.mk.injEq] at heq; rw [heq.1, heq.2, pair_comm]
    · simp only [f, if_neg h1, if_pos h2, Prod.mk.injEq] at heq; rw [← heq.1, ← heq.2, pair_comm]
    · simp only [f, if_neg h1, if_neg h2, Prod.mk.injEq] at heq; rw [heq.1, heq.2]
  have hR_le : R.card ≤ A0.card * B0.card := by
    have hsub : univ.image f ⊆ A0 ×ˢ B0 := fun p hp => by
      rcases mem_image.mp hp with ⟨r, _, rfl⟩; exact hf_mem r
    have hc := card_le_card hsub
    rw [card_image_of_injective _ hf_inj, card_univ, Fintype.card_coe, card_product] at hc
    exact hc
  have hsum : A0.card + B0.card = m0 := by
    have hc := congrArg Finset.card hunion
    rw [card_union_of_disjoint hdisj, card_univ, Fintype.card_fin] at hc
    exact hc
  have hpq : 4 * (A0.card * B0.card) ≤ (A0.card + B0.card) ^ 2 := by
    zify; nlinarith [sq_nonneg ((A0.card : ℤ) - (B0.card : ℤ))]
  nlinarith

lemma bipartite_contradiction_18
    (S : Finset (Finset (Fin 157))) (hcard : S.card = 138)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (hno12 : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12)
    (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (hoff : ∀ x y, x ≠ y → inner ℝ (u x) (u y) = if (∀ L ∈ S, x ∈ L → y ∉ L) then 1 else 0)
    {m0 : ℕ} (hm0 : m0 = 18)
    (a b : {r // r ∈ univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)} → Fin m0)
    (hab : ∀ r, a r ≠ b r)
    (hdist : ∀ r s, r ≠ s → ({a r, b r} : Finset (Fin m0)) ≠ {a s, b s})
    (hgram : ∀ r s,
      inner ℝ (u r.1) (u s.1) = ∑ i : Fin m0,
        (if i = a r ∨ i = b r then (1 : ℝ) else 0) *
        (if i = a s ∨ i = b s then (1 : ℝ) else 0))
    (A0 B0 : Finset (Fin m0)) (hunion : A0 ∪ B0 = univ) (hdisj : Disjoint A0 B0)
    (hbip : ∀ r, (a r ∈ A0 ∧ b r ∈ B0) ∨ (a r ∈ B0 ∧ b r ∈ A0)) : False := by
  classical
  let R := univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)
  let X := univ.filter (fun x : Fin 157 => 3 ≤ 13 - (S.filter (x ∈ ·)).card)
  have hR78 : 78 ≤ R.card := card_roots_ge_78 S hcard hsize hmeet hno12
  have hsum_pq : A0.card + B0.card = 18 := by
    have hc := congrArg Finset.card hunion
    rw [card_union_of_disjoint hdisj, card_univ, Fintype.card_fin] at hc
    omega
  have hRne : R.Nonempty := card_pos.mp (by omega)
  obtain ⟨r0, hr0⟩ := hRne
  have hp_pos : 1 ≤ A0.card := by
    rcases hbip ⟨r0, hr0⟩ with ⟨ha, _⟩ | ⟨_, hb⟩
    · exact card_pos.mpr ⟨_, ha⟩
    · exact card_pos.mpr ⟨_, hb⟩
  have hq_pos : 1 ≤ B0.card := by
    rcases hbip ⟨r0, hr0⟩ with ⟨_, hb⟩ | ⟨ha, _⟩
    · exact card_pos.mpr ⟨_, hb⟩
    · exact card_pos.mpr ⟨_, ha⟩
  let d : Fin m0 → ℕ := fun i => (univ.filter (fun r : {r // r ∈ R} => i = a r ∨ i = b r)).card
  have hsum_A : ∑ i ∈ A0, d i = R.card := by
    have h1 : ∀ i ∈ A0, d i = ∑ r : {r // r ∈ R}, if i = a r ∨ i = b r then 1 else 0 := fun i _ => by
      simp only [d, card_filter]
    rw [sum_congr rfl h1, sum_comm]
    have h2 : ∀ r : {r // r ∈ R}, (∑ i ∈ A0, if i = a r ∨ i = b r then 1 else 0) = 1 := by
      intro r
      rcases hbip r with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have hnb : b r ∉ A0 := fun h => disjoint_left.mp hdisj h hb
        have ht : ∀ i ∈ A0, (if i = a r ∨ i = b r then (1 : ℕ) else 0) = if i = a r then 1 else 0 :=
          fun i hi => by
            have hib : i ≠ b r := fun h => hnb (h ▸ hi)
            simp [hib]
        rw [sum_congr rfl ht, sum_ite_eq', if_pos ha]
      · have hna : a r ∉ A0 := fun h => disjoint_left.mp hdisj h ha
        have ht : ∀ i ∈ A0, (if i = a r ∨ i = b r then (1 : ℕ) else 0) = if i = b r then 1 else 0 :=
          fun i hi => by
            have hia : i ≠ a r := fun h => hna (h ▸ hi)
            simp [hia]
        rw [sum_congr rfl ht, sum_ite_eq', if_pos hb]
    rw [sum_congr rfl fun r _ => h2 r, sum_const, card_univ, Fintype.card_coe, smul_eq_mul, mul_one]
  have hsum_B : ∑ i ∈ B0, d i = R.card := by
    have h1 : ∀ i ∈ B0, d i = ∑ r : {r // r ∈ R}, if i = a r ∨ i = b r then 1 else 0 := fun i _ => by
      simp only [d, card_filter]
    rw [sum_congr rfl h1, sum_comm]
    have h2 : ∀ r : {r // r ∈ R}, (∑ i ∈ B0, if i = a r ∨ i = b r then 1 else 0) = 1 := by
      intro r
      rcases hbip r with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have hna : a r ∉ B0 := fun h => disjoint_left.mp hdisj ha h
        have ht : ∀ i ∈ B0, (if i = a r ∨ i = b r then (1 : ℕ) else 0) = if i = b r then 1 else 0 :=
          fun i hi => by
            have hia : i ≠ a r := fun h => hna (h ▸ hi)
            simp [hia]
        rw [sum_congr rfl ht, sum_ite_eq', if_pos hb]
      · have hnb : b r ∉ B0 := fun h => disjoint_left.mp hdisj hb h
        have ht : ∀ i ∈ B0, (if i = a r ∨ i = b r then (1 : ℕ) else 0) = if i = a r then 1 else 0 :=
          fun i hi => by
            have hib : i ≠ b r := fun h => hnb (h ▸ hi)
            simp [hib]
        rw [sum_congr rfl ht, sum_ite_eq', if_pos ha]
    rw [sum_congr rfl fun r _ => h2 r, sum_const, card_univ, Fintype.card_coe, smul_eq_mul, mul_one]
  -- Lower bound via Cauchy-Schwarz: (2/9) * |R|^2 ≤ ∑ d_i^2
  have hlb : (2 / 9 : ℝ) * (R.card : ℝ) ^ 2 ≤ ∑ i : Fin m0, (d i : ℝ) ^ 2 := by
    have hCS_A : ((R.card : ℝ)) ^ 2 ≤ (A0.card : ℝ) * ∑ i ∈ A0, (d i : ℝ) ^ 2 := by
      have hcs := sum_mul_sq_le_sq_mul_sq A0 (fun _ => (1 : ℝ)) (fun i => (d i : ℝ))
      have h1 : ∑ i ∈ A0, (1 : ℝ) * (d i : ℝ) = (R.card : ℝ) := by
        simp only [one_mul]; exact_mod_cast hsum_A
      have h2 : ∑ _i ∈ A0, (1 : ℝ) ^ 2 = (A0.card : ℝ) := by
        simp [sum_const, nsmul_eq_mul]
      rw [h1, h2] at hcs; exact hcs
    have hCS_B : ((R.card : ℝ)) ^ 2 ≤ (B0.card : ℝ) * ∑ i ∈ B0, (d i : ℝ) ^ 2 := by
      have hcs := sum_mul_sq_le_sq_mul_sq B0 (fun _ => (1 : ℝ)) (fun i => (d i : ℝ))
      have h1 : ∑ i ∈ B0, (1 : ℝ) * (d i : ℝ) = (R.card : ℝ) := by
        simp only [one_mul]; exact_mod_cast hsum_B
      have h2 : ∑ _i ∈ B0, (1 : ℝ) ^ 2 = (B0.card : ℝ) := by
        simp [sum_const, nsmul_eq_mul]
      rw [h1, h2] at hcs; exact hcs
    have hsplit : ∑ i : Fin m0, (d i : ℝ) ^ 2 =
        (∑ i ∈ A0, (d i : ℝ) ^ 2) + ∑ i ∈ B0, (d i : ℝ) ^ 2 := by
      rw [← sum_union hdisj, hunion]
    have hp_r : (0 : ℝ) < (A0.card : ℝ) := by exact_mod_cast hp_pos
    have hq_r : (0 : ℝ) < (B0.card : ℝ) := by exact_mod_cast hq_pos
    have hpq_sum : (A0.card : ℝ) + (B0.card : ℝ) = 18 := by exact_mod_cast hsum_pq
    have hpq_le : (A0.card : ℝ) * (B0.card : ℝ) ≤ 81 := by
      nlinarith [sq_nonneg ((A0.card : ℝ) - (B0.card : ℝ))]
    have hinv : (2 / 9 : ℝ) ≤ 1 / (A0.card : ℝ) + 1 / (B0.card : ℝ) := by
      rw [div_add_div _ _ (ne_of_gt hp_r) (ne_of_gt hq_r)]
      rw [div_le_div_iff₀ (by norm_num) (mul_pos hp_r hq_r)]
      nlinarith
    have hA_div : (R.card : ℝ) ^ 2 / (A0.card : ℝ) ≤ ∑ i ∈ A0, (d i : ℝ) ^ 2 :=
      (div_le_iff₀ hp_r).mpr (by linarith)
    have hB_div : (R.card : ℝ) ^ 2 / (B0.card : ℝ) ≤ ∑ i ∈ B0, (d i : ℝ) ^ 2 :=
      (div_le_iff₀ hq_r).mpr (by linarith)
    rw [hsplit]
    have hR2_nn : (0 : ℝ) ≤ (R.card : ℝ) ^ 2 := sq_nonneg _
    have hmul := mul_le_mul_of_nonneg_left hinv hR2_nn
    have hrew : (R.card : ℝ) ^ 2 * (1 / (A0.card : ℝ) + 1 / (B0.card : ℝ)) =
        (R.card : ℝ) ^ 2 / (A0.card : ℝ) + (R.card : ℝ) ^ 2 / (B0.card : ℝ) := by ring
    linarith
  -- Upper bound via incidence moments: ∑ d_i^2 ≤ 40 * |R| - 1824
  have hsum_d2_eq : ∑ i : Fin m0, d i ^ 2 = ∑ r : {r // r ∈ R}, (d (a r) + d (b r)) := by
    have h1 : ∀ i : Fin m0, d i ^ 2 = ∑ r : {r // r ∈ R}, if i = a r ∨ i = b r then d i else 0 := by
      intro i
      rw [sq, ← sum_filter, sum_const, smul_eq_mul]
    simp_rw [h1]
    rw [sum_comm]
    apply sum_congr rfl; intro r _
    rw [← sum_subset (subset_univ ({a r, b r} : Finset (Fin m0))) (fun i _ hi => by
      simp only [mem_insert, mem_singleton, not_or] at hi; simp [hi.1, hi.2]),
      sum_insert (by simp [hab r]), sum_singleton]
    simp
  have hd_edge : ∀ r : {r // r ∈ R},
      d (a r) + d (b r) = 2 + (R.filter (fun s => s ≠ r.1 ∧ ∀ L ∈ S, r.1 ∈ L → s ∉ L)).card := by
    intro r
    let Fa := (univ.erase r).filter (fun s : {s // s ∈ R} => a r = a s ∨ a r = b s)
    let Fb := (univ.erase r).filter (fun s : {s // s ∈ R} => b r = a s ∨ b r = b s)
    have hFa_card : Fa.card + 1 = d (a r) := by
      have hr_in : r ∈ univ.filter (fun s : {s // s ∈ R} => a r = a s ∨ a r = b s) :=
        mem_filter.mpr ⟨mem_univ _, Or.inl rfl⟩
      have heq : Fa = (univ.filter (fun s : {s // s ∈ R} => a r = a s ∨ a r = b s)).erase r := by
        ext s; simp only [Fa, mem_filter, mem_erase, mem_univ, true_and]; tauto
      rw [heq, card_erase_of_mem hr_in]
      have hpos : 1 ≤ d (a r) := card_pos.mpr ⟨r, hr_in⟩
      dsimp only [d] at hpos ⊢
      omega
    have hFb_card : Fb.card + 1 = d (b r) := by
      have hr_in : r ∈ univ.filter (fun s : {s // s ∈ R} => b r = a s ∨ b r = b s) :=
        mem_filter.mpr ⟨mem_univ _, Or.inr rfl⟩
      have heq : Fb = (univ.filter (fun s : {s // s ∈ R} => b r = a s ∨ b r = b s)).erase r := by
        ext s; simp only [Fb, mem_filter, mem_erase, mem_univ, true_and]; tauto
      rw [heq, card_erase_of_mem hr_in]
      have hpos : 1 ≤ d (b r) := card_pos.mpr ⟨r, hr_in⟩
      dsimp only [d] at hpos ⊢
      omega
    have hFab_disj : Disjoint Fa Fb := by
      apply disjoint_left.mpr; intro s hs1 hs2
      have hne : s ≠ r := (mem_erase.mp (mem_filter.mp hs1).1).1
      have ha_s := (mem_filter.mp hs1).2
      have hb_s := (mem_filter.mp hs2).2
      apply hdist s r hne
      rcases ha_s with h1 | h1 <;> rcases hb_s with h2 | h2
      · exact absurd (h1.trans h2.symm) (hab r)
      · rw [← h1, ← h2]
      · rw [← h1, ← h2, pair_comm]
      · exact absurd (h1.trans h2.symm) (hab r)
    have hbij : (Fa ∪ Fb).card = (R.filter (fun s => s ≠ r.1 ∧ ∀ L ∈ S, r.1 ∈ L → s ∉ L)).card := by
      apply Finset.card_bij (fun s _ => s.1)
      · intro s hs
        have hs_ne : s ≠ r := by
          rcases mem_union.mp hs with h | h <;> exact (mem_erase.mp (mem_filter.mp h).1).1
        have hs_ne1 : s.1 ≠ r.1 := fun h => hs_ne (Subtype.ext h)
        have hdot : inner ℝ (u r.1) (u s.1) = 1 := by
          rw [hgram r s]
          rcases mem_union.mp hs with ha1 | hb1
          · have ha_s := (mem_filter.mp ha1).2
            have hb_not : ¬ (b r = a s ∨ b r = b s) := fun h =>
              disjoint_left.mp hFab_disj ha1 (mem_filter.mpr ⟨mem_erase.mpr ⟨hs_ne, mem_univ _⟩, h⟩)
            rw [← sum_subset (subset_univ ({a r} : Finset (Fin m0))) (fun i _ hi => by
              have hia : i ≠ a r := by simpa using hi
              by_cases hib : i = b r
              · subst hib; simp [hb_not]
              · simp [hia, hib]), sum_singleton]
            simp [ha_s]
          · have hb_s := (mem_filter.mp hb1).2
            have ha_not : ¬ (a r = a s ∨ a r = b s) := fun h =>
              disjoint_left.mp hFab_disj (mem_filter.mpr ⟨mem_erase.mpr ⟨hs_ne, mem_univ _⟩, h⟩) hb1
            rw [← sum_subset (subset_univ ({b r} : Finset (Fin m0))) (fun i _ hi => by
              have hib : i ≠ b r := by simpa using hi
              by_cases hia : i = a r
              · subst hia; simp [ha_not]
              · simp [hia, hib]), sum_singleton]
            simp [hb_s]
        rw [hoff r.1 s.1 hs_ne1.symm] at hdot
        have hno : ∀ L ∈ S, r.1 ∈ L → s.1 ∉ L := by
          by_contra h; rw [if_neg h] at hdot; norm_num at hdot
        exact mem_filter.mpr ⟨s.2, hs_ne1, hno⟩
      · intro s1 _ s2 _ h; exact Subtype.ext h
      · intro s hs
        obtain ⟨hsR, hsne, hno⟩ := mem_filter.mp hs
        let sr : {s // s ∈ R} := ⟨s, hsR⟩
        have hsr_ne : sr ≠ r := fun h => hsne (congrArg Subtype.val h)
        have hdot : inner ℝ (u r.1) (u sr.1) = 1 := by
          rw [hoff r.1 s hsne.symm, if_pos hno]
        rw [hgram r sr] at hdot
        have hex : (a r = a sr ∨ a r = b sr) ∨ (b r = a sr ∨ b r = b sr) := by
          by_contra hneither
          push Not at hneither
          have h0 : ∑ i : Fin m0, (if i = a r ∨ i = b r then (1 : ℝ) else 0) *
              (if i = a sr ∨ i = b sr then (1 : ℝ) else 0) = 0 :=
            sum_eq_zero fun i _ => by
              by_cases h1 : i = a r
              · subst h1; simp [hneither.1.1, hneither.1.2]
              · by_cases h2 : i = b r
                · subst h2; simp [hneither.2.1, hneither.2.2]
                · simp [h1, h2]
          linarith
        refine ⟨sr, ?_, rfl⟩
        rcases hex with h | h
        · exact mem_union_left Fb (mem_filter.mpr ⟨mem_erase.mpr ⟨hsr_ne, mem_univ _⟩, h⟩)
        · exact mem_union_right Fa (mem_filter.mpr ⟨mem_erase.mpr ⟨hsr_ne, mem_univ _⟩, h⟩)
    rw [card_union_of_disjoint hFab_disj] at hbij
    omega
  -- Now relate ∑_{r ∈ R} (2 + |H_r ∩ R|) to ∑_{y ∈ X} |H_y ∩ R| and bound from below!
  have hHR_plus_HX : ∀ r ∈ R,
      (R.filter (fun s => s ≠ r ∧ ∀ L ∈ S, r ∈ L → s ∉ L)).card +
      (X.filter (fun y => y ≠ r ∧ ∀ L ∈ S, r ∈ L → y ∉ L)).card = 24 := by
    intro r hr
    let H := univ.filter (fun y : Fin 157 => y ≠ r ∧ ∀ L ∈ S, r ∈ L → y ∉ L)
    have hHcard : H.card = 24 := by
      have h := holes_card S hsize hmeet r; rw [(mem_filter.mp hr).2] at h; exact h
    have hdisj_RX : Disjoint (R.filter (fun s => s ≠ r ∧ ∀ L ∈ S, r ∈ L → s ∉ L))
        (X.filter (fun y => y ≠ r ∧ ∀ L ∈ S, r ∈ L → y ∉ L)) :=
      disjoint_left.mpr fun y h1 h2 => by
        have := (mem_filter.mp (mem_filter.mp h1).1).2
        have := (mem_filter.mp (mem_filter.mp h2).1).2
        omega
    have hunion_RX : (R.filter (fun s => s ≠ r ∧ ∀ L ∈ S, r ∈ L → s ∉ L)) ∪
        (X.filter (fun y => y ≠ r ∧ ∀ L ∈ S, r ∈ L → y ∉ L)) = H := by
      ext y
      simp only [H, R, X, mem_union, mem_filter, mem_univ, true_and]
      constructor
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
      · intro hy
        have hge2 := hole_delta_ge_two S hsize hmeet hno12 (mem_filter.mpr ⟨mem_univ _, hy⟩)
        have hle13 := deg_le_13 S hsize hmeet y
        by_cases h11 : (S.filter (y ∈ ·)).card = 11
        · exact Or.inl ⟨h11, hy⟩
        · exact Or.inr ⟨by omega, hy⟩
    rw [← card_union_of_disjoint hdisj_RX, hunion_RX, hHcard]
  have hsum_HX_eq : ∑ r ∈ R, (X.filter (fun y => y ≠ r ∧ ∀ L ∈ S, r ∈ L → y ∉ L)).card =
      ∑ y ∈ X, (R.filter (fun r => r ≠ y ∧ ∀ L ∈ S, y ∈ L → r ∉ L)).card := by
    simp_rw [card_filter]
    rw [sum_comm]
    apply sum_congr rfl; intro y _
    apply sum_congr rfl; intro r _
    have hiff : (y ≠ r ∧ ∀ L ∈ S, r ∈ L → y ∉ L) ↔ (r ≠ y ∧ ∀ L ∈ S, y ∈ L → r ∉ L) :=
      ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, fun L hLS hyL hrL => h2 L hLS hrL hyL⟩,
       fun ⟨h1, h2⟩ => ⟨h1.symm, fun L hLS hrL hyL => h2 L hLS hyL hrL⟩⟩
    by_cases h : y ≠ r ∧ ∀ L ∈ S, r ∈ L → y ∉ L
    · rw [if_pos h, if_pos (hiff.mp h)]
    · rw [if_neg h, if_neg (mt hiff.mpr h)]
  have hweighted_10R : ∑ y ∈ X, (13 - (S.filter (y ∈ ·)).card - 2) *
      (R.filter (fun r => r ≠ y ∧ ∀ L ∈ S, y ∈ L → r ∉ L)).card = 10 * R.card := by
    have hswap : ∑ y ∈ X, (13 - (S.filter (y ∈ ·)).card - 2) *
        (R.filter (fun r => r ≠ y ∧ ∀ L ∈ S, y ∈ L → r ∉ L)).card =
        ∑ r ∈ R, ∑ y ∈ X.filter (fun y => y ≠ r ∧ ∀ L ∈ S, r ∈ L → y ∉ L),
          (13 - (S.filter (y ∈ ·)).card - 2) := by
      have h1 : ∀ y ∈ X, (13 - (S.filter (y ∈ ·)).card - 2) *
          (R.filter (fun r => r ≠ y ∧ ∀ L ∈ S, y ∈ L → r ∉ L)).card =
          ∑ r ∈ R, if y ≠ r ∧ ∀ L ∈ S, r ∈ L → y ∉ L then (13 - (S.filter (y ∈ ·)).card - 2) else 0 := by
        intro y _
        have h2 : (R.filter (fun r => r ≠ y ∧ ∀ L ∈ S, y ∈ L → r ∉ L)).card =
            (R.filter (fun r => y ≠ r ∧ ∀ L ∈ S, r ∈ L → y ∉ L)).card := by
          congr 1; ext r; simp only [mem_filter]
          exact ⟨fun ⟨hr, h1, h2⟩ => ⟨hr, h1.symm, fun L hLS hrL hyL => h2 L hLS hyL hrL⟩,
            fun ⟨hr, h1, h2⟩ => ⟨hr, h1.symm, fun L hLS hyL hrL => h2 L hLS hrL hyL⟩⟩
        rw [h2, ← sum_filter, sum_const, smul_eq_mul, mul_comm]
      rw [sum_congr rfl h1, sum_comm]
      exact sum_congr rfl fun r _ => (sum_filter _ _).symm
    rw [hswap]
    have hr10 : ∀ r ∈ R, ∑ y ∈ X.filter (fun y => y ≠ r ∧ ∀ L ∈ S, r ∈ L → y ∉ L),
        (13 - (S.filter (y ∈ ·)).card - 2) = 10 := by
      intro r hr
      let H := univ.filter (fun y : Fin 157 => y ≠ r ∧ ∀ L ∈ S, r ∈ L → y ∉ L)
      have hHsum : ∑ y ∈ H, (13 - (S.filter (y ∈ ·)).card) = 58 := by
        have h := hole_delta_sum S hcard hsize hmeet r; rw [(mem_filter.mp hr).2] at h; exact h
      have hHcard : H.card = 24 := by
        have h := holes_card S hsize hmeet r; rw [(mem_filter.mp hr).2] at h; exact h
      have hsub : X.filter (fun y => y ≠ r ∧ ∀ L ∈ S, r ∈ L → y ∉ L) ⊆ H := fun y hy =>
        mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2⟩
      have hH10 : ∑ y ∈ H, (13 - (S.filter (y ∈ ·)).card - 2) = 10 := by
        have hadd : (∑ y ∈ H, (13 - (S.filter (y ∈ ·)).card - 2)) + 2 * H.card =
            ∑ y ∈ H, (13 - (S.filter (y ∈ ·)).card) := by
          rw [show 2 * H.card = ∑ _y ∈ H, 2 by rw [sum_const, smul_eq_mul, mul_comm], ← sum_add_distrib]
          exact sum_congr rfl fun y hy => Nat.sub_add_cancel (hole_delta_ge_two S hsize hmeet hno12 hy)
        omega
      rw [← hH10]
      exact sum_subset hsub fun y hy hyX => by
        have hge2 := hole_delta_ge_two S hsize hmeet hno12 hy
        have hnotX : y ∉ X := fun h => hyX (mem_filter.mpr ⟨h, (mem_filter.mp hy).2⟩)
        simp only [X, mem_filter, mem_univ, true_and, not_le] at hnotX
        omega
    rw [sum_congr rfl hr10, sum_const, smul_eq_mul, mul_comm]
  -- Moment identity: ∑_{y ∈ X} δ_y (δ_y - 3) = 2 * |R| - 152
  have hmom : ((∑ y ∈ X, (13 - (S.filter (y ∈ ·)).card) * (13 - (S.filter (y ∈ ·)).card - 3) : ℕ) : ℤ) =
      2 * (R.card : ℤ) - 152 := by
    have hsum1 : 2 * (R.card : ℤ) + ∑ x ∈ X, ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) = 247 := by
      have htot : (∑ x : Fin 157, ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ)) = 247 := by
        exact_mod_cast sum_delta_eq S hcard hsize hmeet
      have hpart : ∀ x : Fin 157, ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) =
          (if x ∈ R then 2 else 0) + (if x ∈ X then ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) else 0) := by
        intro x
        have hle := deg_le_13 S hsize hmeet x; have hne12 := hno12 x
        by_cases h11 : (S.filter (x ∈ ·)).card = 11
        · have hxR : x ∈ R := mem_filter.mpr ⟨mem_univ _, h11⟩
          have hxX : x ∉ X := by simp [X, h11]
          simp [hxR, hxX, h11]
        · have hxR : x ∉ R := by simp [R, h11]
          by_cases h13 : (S.filter (x ∈ ·)).card = 13
          · have hxX : x ∉ X := by simp [X, h13]
            simp [hxR, hxX, h13]
          · have hxX : x ∈ X := by simp [X]; omega
            simp [hxR, hxX]
      have hRsum : (∑ x : Fin 157, if x ∈ R then (2 : ℤ) else 0) = 2 * (R.card : ℤ) := by
        rw [← sum_subset (subset_univ R) (fun x _ hx => if_neg hx),
          sum_congr rfl (fun x hx => if_pos hx), sum_const, nsmul_eq_mul]; ring
      have hXsum : (∑ x : Fin 157, if x ∈ X then ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) else 0) =
          ∑ x ∈ X, ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) := by
        rw [← sum_subset (subset_univ X) (fun x _ hx => if_neg hx)]
        exact sum_congr rfl fun x hx => if_pos hx
      have hsplit : ∑ x : Fin 157, ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) =
          2 * (R.card : ℤ) + ∑ x ∈ X, ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) := by
        rw [sum_congr rfl fun x _ => hpart x, sum_add_distrib, hRsum, hXsum]
      linarith
    have hsumX : ∑ x ∈ X, ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) *
        (((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) - 2) = 95 := by
      rw [← sum_delta_excess_eq S hcard hsize hmeet, ← sum_subset (subset_univ X)]
      intro x _ hxX
      have hle := deg_le_13 S hsize hmeet x; have hne12 := hno12 x
      simp only [X, mem_filter, mem_univ, true_and, not_le] at hxX
      have h02 : 13 - (S.filter (x ∈ ·)).card = 0 ∨ 13 - (S.filter (x ∈ ·)).card = 2 := by omega
      rcases h02 with h | h <;> simp [h]
    have hcast : ∀ y ∈ X, (((13 - (S.filter (y ∈ ·)).card) * (13 - (S.filter (y ∈ ·)).card - 3) : ℕ) : ℤ) =
        ((13 - (S.filter (y ∈ ·)).card : ℕ) : ℤ) * (((13 - (S.filter (y ∈ ·)).card : ℕ) : ℤ) - 2) -
          ((13 - (S.filter (y ∈ ·)).card : ℕ) : ℤ) := by
      intro y hy
      have h3 : 3 ≤ 13 - (S.filter (y ∈ ·)).card := (mem_filter.mp hy).2
      rw [Nat.cast_mul, Nat.cast_sub h3]; push_cast; ring
    rw [Nat.cast_sum, sum_congr rfl hcast, sum_sub_distrib, hsumX]
    linarith
  -- Bound ∑_{y ∈ X} |H_y ∩ R| ≥ 1824 - 14 * |R|
  have hHyR_lb : (1824 : ℤ) - 14 * (R.card : ℤ) ≤
      ((∑ y ∈ X, (R.filter (fun r => r ≠ y ∧ ∀ L ∈ S, y ∈ L → r ∉ L)).card : ℕ) : ℤ) := by
    have h10 : 10 * R.card ≤ (∑ y ∈ X, (R.filter (fun r => r ≠ y ∧ ∀ L ∈ S, y ∈ L → r ∉ L)).card) +
        12 * ∑ y ∈ X, (13 - (S.filter (y ∈ ·)).card) * (13 - (S.filter (y ∈ ·)).card - 3) := by
      rw [← hweighted_10R, mul_sum, ← sum_add_distrib]
      apply sum_le_sum; intro y hy
      have h3 : 3 ≤ 13 - (S.filter (y ∈ ·)).card := (mem_filter.mp hy).2
      have hcap : (R.filter (fun r => r ≠ y ∧ ∀ L ∈ S, y ∈ L → r ∉ L)).card ≤
          12 * (13 - (S.filter (y ∈ ·)).card) := by
        rw [← holes_card S hsize hmeet y]
        exact card_le_card fun r hr => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hr).2⟩
      have hsplit : 13 - (S.filter (y ∈ ·)).card - 2 = 1 + (13 - (S.filter (y ∈ ·)).card - 3) := by omega
      rw [hsplit, add_mul, one_mul]
      have hmul : (13 - (S.filter (y ∈ ·)).card - 3) *
          (R.filter (fun r => r ≠ y ∧ ∀ L ∈ S, y ∈ L → r ∉ L)).card ≤
          (13 - (S.filter (y ∈ ·)).card - 3) * (12 * (13 - (S.filter (y ∈ ·)).card)) :=
        Nat.mul_le_mul_left _ hcap
      have hcomm : (13 - (S.filter (y ∈ ·)).card - 3) * (12 * (13 - (S.filter (y ∈ ·)).card)) =
          12 * ((13 - (S.filter (y ∈ ·)).card) * (13 - (S.filter (y ∈ ·)).card - 3)) := by ring
      omega
    have h10z : (10 * (R.card : ℤ)) ≤
        ((∑ y ∈ X, (R.filter (fun r => r ≠ y ∧ ∀ L ∈ S, y ∈ L → r ∉ L)).card : ℕ) : ℤ) +
        12 * ((∑ y ∈ X, (13 - (S.filter (y ∈ ·)).card) * (13 - (S.filter (y ∈ ·)).card - 3) : ℕ) : ℤ) := by
      exact_mod_cast h10
    linarith [hmom]
  -- Hence ∑ d_i^2 ≤ 40 * |R| - 1824!
  have hub : (∑ i : Fin m0, (d i : ℝ) ^ 2) ≤ 40 * (R.card : ℝ) - 1824 := by
    have hnat : (∑ i : Fin m0, d i ^ 2) +
        (∑ y ∈ X, (R.filter (fun r => r ≠ y ∧ ∀ L ∈ S, y ∈ L → r ∉ L)).card) = 26 * R.card := by
      rw [hsum_d2_eq, ← hsum_HX_eq]
      have hbij : ∑ r : {r // r ∈ R}, (d (a r) + d (b r)) =
          ∑ r ∈ R, (2 + (R.filter (fun s => s ≠ r ∧ ∀ L ∈ S, r ∈ L → s ∉ L)).card) := by
        rw [sum_congr rfl fun r _ => hd_edge r]
        apply Finset.sum_bij (fun r _ => r.1)
        · intro r _; exact r.2
        · intro r1 _ r2 _ h; exact Subtype.ext h
        · intro r hr; exact ⟨⟨r, hr⟩, mem_univ _, rfl⟩
        · intro _ _; rfl
      rw [hbij, ← sum_add_distrib]
      have h26 : ∀ r ∈ R,
          2 + (R.filter (fun s => s ≠ r ∧ ∀ L ∈ S, r ∈ L → s ∉ L)).card +
            (X.filter (fun y => y ≠ r ∧ ∀ L ∈ S, r ∈ L → y ∉ L)).card = 26 := fun r hr => by
        have := hHR_plus_HX r hr; omega
      rw [sum_congr rfl h26, sum_const, smul_eq_mul, mul_comm]
    have hz : ((∑ i : Fin m0, d i ^ 2 : ℕ) : ℤ) +
        ((∑ y ∈ X, (R.filter (fun r => r ≠ y ∧ ∀ L ∈ S, y ∈ L → r ∉ L)).card : ℕ) : ℤ) =
        26 * (R.card : ℤ) := by exact_mod_cast hnat
    have hz_le : ((∑ i : Fin m0, d i ^ 2 : ℕ) : ℤ) ≤ 40 * (R.card : ℤ) - 1824 := by linarith
    have hr_le : ((∑ i : Fin m0, d i ^ 2 : ℕ) : ℝ) ≤ 40 * (R.card : ℝ) - 1824 := by
      exact_mod_cast hz_le
    simpa [Nat.cast_sum, Nat.cast_pow] using hr_le
  -- Combine: (2/9) * R^2 ≤ 40 * R - 1824 <=> 2 * (R - 90)^2 + 216 ≤ 0!
  nlinarith [sq_nonneg ((R.card : ℝ) - 90)]

lemma bipartite_hyperplane_in_range_S {m0 : ℕ}
    (R : Finset (Fin 157)) (a b : {r // r ∈ R} → Fin m0) (hab : ∀ r, a r ≠ b r)
    (G : SimpleGraph (Fin m0))
    (hG : ∀ x y, G.Adj x y ↔ ∃ r : {r // r ∈ R}, (a r = x ∧ b r = y) ∨ (a r = y ∧ b r = x))
    (hG_conn : G.Connected)
    (A0 : Finset (Fin m0)) (i0 : Fin m0) (_hi0 : i0 ∈ A0)
    (hwalk_sgn : ∀ (x : Fin m0) (w : G.Walk x i0),
      (-1 : ℝ) ^ w.length = if x ∈ A0 then (1 : ℝ) else -1)
    (z : Fin m0 → ℝ)
    (hz : ∑ i : Fin m0, z i * (if i ∈ A0 then (1 : ℝ) else -1) = 0) :
    ∃ c : {r // r ∈ R} → ℝ, ∀ t : Fin m0,
      (∑ r : {r // r ∈ R}, if t = a r ∨ t = b r then c r else 0) = z t := by
  classical
  have hex : ∀ i : Fin m0, ∃ c : {r // r ∈ R} → ℝ, ∀ t : Fin m0,
      (∑ r : {r // r ∈ R}, if t = a r ∨ t = b r then c r else 0) =
        (if t = i then (1 : ℝ) else 0) -
          (if i ∈ A0 then (1 : ℝ) else -1) * (if t = i0 then (1 : ℝ) else 0) := by
    intro i
    obtain ⟨w⟩ := hG_conn i i0
    obtain ⟨c, hc⟩ := walk_alt_in_range_S R a b hab G hG w
    refine ⟨c, fun t => ?_⟩
    rw [hc t, hwalk_sgn i w]
  choose c_i hc_i using hex
  refine ⟨fun r => ∑ i : Fin m0, z i * c_i i r, fun t => ?_⟩
  have h1 : ∀ r : {r // r ∈ R},
      (if t = a r ∨ t = b r then ∑ i : Fin m0, z i * c_i i r else 0) =
      ∑ i : Fin m0, z i * (if t = a r ∨ t = b r then c_i i r else 0) := fun r => by
    split_ifs
    · rfl
    · simp
  simp_rw [h1]
  rw [sum_comm]
  have h2 : ∀ i : Fin m0,
      (∑ r : {r // r ∈ R}, z i * (if t = a r ∨ t = b r then c_i i r else 0)) =
      (if i = t then z t else 0) -
        (z i * (if i ∈ A0 then (1 : ℝ) else -1)) * (if t = i0 then (1 : ℝ) else 0) := fun i => by
    rw [← mul_sum, hc_i i t]
    by_cases hit : i = t
    · subst hit; rw [if_pos rfl, if_pos rfl]; ring
    · rw [if_neg hit, if_neg (Ne.symm hit)]; ring
  simp_rw [h2, sum_sub_distrib, sum_ite_eq', mem_univ, if_true, ← sum_mul, hz, zero_mul, sub_zero]

lemma bipartite_contradiction_20
    (S : Finset (Finset (Fin 157)))
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
    (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (v0 : EuclideanSpace ℝ (Fin 157))
    (hdimV : Module.finrank ℝ V = 19)
    (huV : ∀ x, u x ∈ V)
    (hv0V : v0 ∈ V)
    (hv0_u : ∀ x, inner ℝ v0 (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (hv0_sq : inner ℝ v0 v0 = 19)
    {m0 : ℕ} (hm0 : m0 = 20)
    (a b : {r // r ∈ univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)} → Fin m0)
    (hab : ∀ r, a r ≠ b r)
    (hgram : ∀ r s,
      inner ℝ (u r.1) (u s.1) = ∑ i : Fin m0,
        (if i = a r ∨ i = b r then (1 : ℝ) else 0) *
        (if i = a s ∨ i = b s then (1 : ℝ) else 0))
    (G : SimpleGraph (Fin m0))
    (hG : ∀ x y, G.Adj x y ↔ ∃ r, (a r = x ∧ b r = y) ∨ (a r = y ∧ b r = x))
    (hG_conn : G.Connected)
    (A0 B0 : Finset (Fin m0)) (i0 : Fin m0) (hi0 : i0 ∈ A0)
    (hunion : A0 ∪ B0 = univ) (hdisj : Disjoint A0 B0)
    (hbip : ∀ r, (a r ∈ A0 ∧ b r ∈ B0) ∨ (a r ∈ B0 ∧ b r ∈ A0))
    (hwalk_sgn : ∀ (x : Fin m0) (w : G.Walk x i0),
      (-1 : ℝ) ^ w.length = if x ∈ A0 then (1 : ℝ) else -1) : False := by
  classical
  let R := univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin 157)) := Submodule.span ℝ (u '' (R : Set (Fin 157)))
  have hW_le_V : W ≤ V := Submodule.span_le.mpr (by rintro _ ⟨x, _, rfl⟩; exact huV x)
  let sgn : Fin m0 → ℝ := fun i => if i ∈ A0 then 1 else -1
  have hsgn_sq : ∀ i : Fin m0, sgn i * sgn i = 1 := fun i => by simp only [sgn]; split_ifs <;> norm_num
  have hsgn_edge : ∀ r : {r // r ∈ R}, sgn (a r) + sgn (b r) = 0 := fun r => by
    rcases hbip r with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have hnb : b r ∉ A0 := fun h => disjoint_left.mp hdisj h hb
      simp [sgn, ha, hnb]
    · have hna : a r ∉ A0 := fun h => disjoint_left.mp hdisj h ha
      simp [sgn, hna, hb]
  -- Build 19 linearly independent vectors in W corresponding to e_j - sgn j • e_i0 (j ≠ i0)!
  have hex_j : ∀ j : {j : Fin m0 // j ≠ i0}, ∃ c : {r // r ∈ R} → ℝ, ∀ t : Fin m0,
      (∑ r : {r // r ∈ R}, if t = a r ∨ t = b r then c r else 0) =
        (if t = j.1 then (1 : ℝ) else 0) - sgn j.1 * (if t = i0 then (1 : ℝ) else 0) := by
    intro j
    apply bipartite_hyperplane_in_range_S R a b hab G hG hG_conn A0 i0 hi0 hwalk_sgn
    change ∑ t : Fin m0,
        ((if t = j.1 then (1 : ℝ) else 0) - sgn j.1 * (if t = i0 then (1 : ℝ) else 0)) * sgn t = 0
    have h1 : ∀ t : Fin m0,
        ((if t = j.1 then (1 : ℝ) else 0) - sgn j.1 * (if t = i0 then (1 : ℝ) else 0)) * sgn t =
        (if t = j.1 then sgn j.1 else 0) - (if t = i0 then sgn j.1 * sgn i0 else 0) := fun t => by
      by_cases h1 : t = j.1 <;> by_cases h2 : t = i0
      · exact absurd (h1.symm.trans h2) j.2
      · subst h1; simp [h2]
      · subst h2; simp [h1]
      · simp [h1, h2]
    simp_rw [h1, sum_sub_distrib, sum_ite_eq', mem_univ, if_true]
    simp [sgn, hi0]
  choose cj hcj using hex_j
  let wj : {j : Fin m0 // j ≠ i0} → EuclideanSpace ℝ (Fin 157) := fun j =>
    ∑ r : {r // r ∈ R}, cj j r • u r.1
  have hwj_W : ∀ j, wj j ∈ W := fun j =>
    W.sum_mem fun r _ => W.smul_mem _ (Submodule.subset_span ⟨r.1, r.2, rfl⟩)
  have hwj_ind : LinearIndependent ℝ (fun j : {j : Fin m0 // j ≠ i0} => (⟨wj j, hwj_W j⟩ : W)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j0
    have hval : (∑ j : {j : Fin m0 // j ≠ i0}, g j • wj j) = 0 := by
      have := congrArg Subtype.val hg; simpa using this
    have hcomb : (∑ j : {j : Fin m0 // j ≠ i0}, g j • wj j) =
        ∑ r : {r // r ∈ R}, (∑ j : {j : Fin m0 // j ≠ i0}, g j * cj j r) • u r.1 := by
      simp only [wj, smul_sum, smul_smul]
      rw [sum_comm]
      exact sum_congr rfl fun r _ => by rw [Finset.sum_smul]
    have h0 : inner ℝ (∑ r : {r // r ∈ R}, (∑ j : {j : Fin m0 // j ≠ i0}, g j * cj j r) • u r.1)
        (∑ r : {r // r ∈ R}, (∑ j : {j : Fin m0 // j ≠ i0}, g j * cj j r) • u r.1) = 0 := by
      rw [← hcomb, hval, inner_zero_left]
    rw [edge_model_gram_eq R u a b hgram] at h0
    have hsq_nn : ∀ t ∈ (univ : Finset (Fin m0)), (0 : ℝ) ≤
        (∑ r : {r // r ∈ R}, if t = a r ∨ t = b r then ∑ j, g j * cj j r else 0) *
        (∑ s : {s // s ∈ R}, if t = a s ∨ t = b s then ∑ j, g j * cj j s else 0) :=
      fun _ _ => mul_self_nonneg _
    have ht0 := (sum_eq_zero_iff_of_nonneg hsq_nn).mp h0 j0.1 (mem_univ _)
    have hzero : (∑ r : {r // r ∈ R}, if j0.1 = a r ∨ j0.1 = b r then ∑ j, g j * cj j r else 0) = 0 :=
      mul_self_eq_zero.mp ht0
    have heval : (∑ r : {r // r ∈ R}, if j0.1 = a r ∨ j0.1 = b r then ∑ j, g j * cj j r else 0) =
        g j0 := by
      have h1 : ∀ r : {r // r ∈ R},
          (if j0.1 = a r ∨ j0.1 = b r then ∑ j, g j * cj j r else 0) =
          ∑ j : {j : Fin m0 // j ≠ i0}, g j * (if j0.1 = a r ∨ j0.1 = b r then cj j r else 0) :=
        fun r => by split_ifs <;> simp
      simp_rw [h1]
      rw [sum_comm]
      have h2 : ∀ j : {j : Fin m0 // j ≠ i0},
          (∑ r : {r // r ∈ R}, g j * (if j0.1 = a r ∨ j0.1 = b r then cj j r else 0)) =
          if j = j0 then g j0 else 0 := fun j => by
        rw [← mul_sum, hcj j j0.1, if_neg j0.2, mul_zero, sub_zero]
        by_cases hjj : j = j0
        · subst hjj; simp
        · have hne : j0.1 ≠ j.1 := fun h => hjj (Subtype.ext h.symm)
          simp [hjj, hne]
      simp_rw [h2, sum_ite_eq', mem_univ, if_true]
    linarith
  have hW_eq_V : W = V := by
    have hcard_j : Fintype.card {j : Fin m0 // j ≠ i0} = 19 := by
      rw [Fintype.card_subtype]
      have heq : (univ.filter (fun j : Fin m0 => j ≠ i0)) = univ.erase i0 := by
        ext j; simp [mem_erase]
      rw [heq, card_erase_of_mem (mem_univ i0), card_univ, Fintype.card_fin]; omega
    have h19 : 19 ≤ Module.finrank ℝ W := by
      have := hwj_ind.fintype_card_le_finrank; omega
    have hle : Module.finrank ℝ W ≤ Module.finrank ℝ V := Submodule.finrank_mono hW_le_V
    exact Submodule.eq_of_le_of_finrank_eq hW_le_V (by omega)
  -- Project 1_20 onto H: z1 t = 1 - ((p - q) / 20) * sgn t
  let p : ℤ := (A0.card : ℤ)
  let q : ℤ := (B0.card : ℤ)
  have hsum_sgn : ∑ i : Fin m0, sgn i = ((p - q : ℤ) : ℝ) := by
    rw [← hunion, sum_union hdisj]
    have hA : ∑ i ∈ A0, sgn i = (A0.card : ℝ) := by
      have h1 : ∀ i ∈ A0, sgn i = 1 := fun i hi => by simp [sgn, hi]
      rw [sum_congr rfl h1, sum_const, nsmul_eq_mul, mul_one]
    have hB : ∑ i ∈ B0, sgn i = -(B0.card : ℝ) := by
      have h1 : ∀ i ∈ B0, sgn i = -1 := fun i hi => by
        have hna : i ∉ A0 := fun h => disjoint_left.mp hdisj h hi
        simp [sgn, hna]
      rw [sum_congr rfl h1, sum_const, nsmul_eq_mul]; ring
    rw [hA, hB]; simp only [p, q]; push_cast; ring
  let z1 : Fin m0 → ℝ := fun i => 1 - (((p - q : ℤ) : ℝ) / 20) * sgn i
  have hz1_orth : ∑ i : Fin m0, z1 i * sgn i = 0 := by
    have h1 : ∀ i : Fin m0, z1 i * sgn i = sgn i - ((p - q : ℤ) : ℝ) / 20 := fun i => by
      simp only [z1]
      calc (1 - ((p - q : ℤ) : ℝ) / 20 * sgn i) * sgn i
          = sgn i - ((p - q : ℤ) : ℝ) / 20 * (sgn i * sgn i) := by ring
        _ = sgn i - ((p - q : ℤ) : ℝ) / 20 := by rw [hsgn_sq i, mul_one]
    simp_rw [h1, sum_sub_distrib, hsum_sgn, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hm0]
    push_cast; ring
  obtain ⟨c1, hc1⟩ := bipartite_hyperplane_in_range_S R a b hab G hG hG_conn A0 i0 hi0 hwalk_sgn z1 hz1_orth
  let w1 : EuclideanSpace ℝ (Fin 157) := ∑ r : {r // r ∈ R}, c1 r • u r.1
  have hw1_W : w1 ∈ W := W.sum_mem fun r _ => W.smul_mem _ (Submodule.subset_span ⟨r.1, r.2, rfl⟩)
  have hw1_eq_v0 : w1 = v0 := by
    have hdiff_W : w1 - v0 ∈ W := W.sub_mem hw1_W (hW_eq_V.symm ▸ hv0V)
    have horth_r : ∀ r : {r // r ∈ R}, inner ℝ (w1 - v0) (u r.1) = 0 := by
      intro r
      rw [inner_sub_left]
      have hw1_r : inner ℝ w1 (u r.1) = 2 := by
        have hur : u r.1 = ∑ s : {s // s ∈ R}, (if s = r then (1 : ℝ) else 0) • u s.1 := by simp
        rw [hur]
        simp only [w1]
        rw [edge_model_gram_eq R u a b hgram]
        have hterm : ∀ i : Fin m0,
            (∑ s : {s // s ∈ R}, if i = a s ∨ i = b s then c1 s else 0) *
            (∑ s : {s // s ∈ R}, if i = a s ∨ i = b s then (if s = r then (1 : ℝ) else 0) else 0) =
            if i = a r ∨ i = b r then z1 i else 0 := fun i => by
          rw [hc1 i]
          have h2 : (∑ s : {s // s ∈ R}, if i = a s ∨ i = b s then (if s = r then (1 : ℝ) else 0) else 0) =
              if i = a r ∨ i = b r then 1 else 0 := by
            have h3 : ∀ s : {s // s ∈ R},
                (if i = a s ∨ i = b s then (if s = r then (1 : ℝ) else 0) else 0) =
                if s = r then (if i = a r ∨ i = b r then 1 else 0) else 0 := fun s => by
              by_cases hsr : s = r
              · subst hsr; simp
              · simp [hsr]
            simp_rw [h3, sum_ite_eq', mem_univ, if_true]
          rw [h2]; split_ifs <;> ring
        simp_rw [hterm]
        rw [← sum_subset (subset_univ ({a r, b r} : Finset (Fin m0))) (fun i _ hi => by
          simp only [mem_insert, mem_singleton, not_or] at hi; simp [hi.1, hi.2]),
          sum_insert (by simp [hab r]), sum_singleton]
        simp only [or_true, true_or, ↓reduceIte, z1]
        have h0 := hsgn_edge r
        linear_combination -(((p - q : ℤ) : ℝ) / 20) * h0
      have hv0_r : inner ℝ v0 (u r.1) = 2 := by rw [hv0_u, (mem_filter.mp r.2).2]; norm_num
      linarith
    have horth_W : ∀ z ∈ W, inner ℝ (w1 - v0) z = 0 := by
      intro z hz
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨r, hr, rfl⟩; exact horth_r ⟨r, hr⟩
      · simp
      · intro x y _ _ hx hy; rw [inner_add_right, hx, hy, add_zero]
      · intro c x _ hx; rw [inner_smul_right, hx, mul_zero]
    exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp (horth_W (w1 - v0) hdiff_W))
  -- Squared norms give 19 = 20 - (p - q)^2 / 20 => (p - q)^2 = 20, impossible in ℤ!
  have hnorm_w1 : inner ℝ w1 w1 = 20 - ((p - q : ℤ) : ℝ) ^ 2 / 20 := by
    simp only [w1]
    rw [edge_model_gram_eq R u a b hgram]
    have h1 : ∀ i : Fin m0,
        (∑ r : {r // r ∈ R}, if i = a r ∨ i = b r then c1 r else 0) *
        (∑ s : {s // s ∈ R}, if i = a s ∨ i = b s then c1 s else 0) =
        1 - (2 * ((p - q : ℤ) : ℝ) / 20) * sgn i + ((p - q : ℤ) : ℝ) ^ 2 / 400 := fun i => by
      rw [hc1 i]
      simp only [z1]
      have hsq := hsgn_sq i
      calc (1 - ((p - q : ℤ) : ℝ) / 20 * sgn i) * (1 - ((p - q : ℤ) : ℝ) / 20 * sgn i)
          = 1 - (2 * ((p - q : ℤ) : ℝ) / 20) * sgn i +
              ((p - q : ℤ) : ℝ) ^ 2 / 400 * (sgn i * sgn i) := by ring
        _ = 1 - (2 * ((p - q : ℤ) : ℝ) / 20) * sgn i + ((p - q : ℤ) : ℝ) ^ 2 / 400 := by
            rw [hsq, mul_one]
    simp_rw [h1, sum_add_distrib, sum_sub_distrib, ← mul_sum, hsum_sgn, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, hm0]
    push_cast; ring
  rw [hw1_eq_v0, hv0_sq] at hnorm_w1
  have h20r : (((p - q) ^ 2 : ℤ) : ℝ) = ((20 : ℤ) : ℝ) := by
    push_cast at hnorm_w1 ⊢; linarith
  have h20z : (p - q) ^ 2 = 20 := by exact_mod_cast h20r
  rcases le_or_gt (p - q) 4 with hle4 | hgt4
  · rcases le_or_gt (p - q) (-5) with hle5 | hgt5
    · nlinarith
    · nlinarith
  · nlinarith

lemma extend_of_bipartite_19
    (S : Finset (Finset (Fin 157))) (hcard : S.card = 138)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (hno12 : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
    (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (v0 : EuclideanSpace ℝ (Fin 157))
    (hdimV : Module.finrank ℝ V = 19)
    (huV : ∀ x, u x ∈ V)
    (hv0V : v0 ∈ V)
    (hdiag : ∀ x, inner ℝ (u x) (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (hoff : ∀ x y, x ≠ y → inner ℝ (u x) (u y) = if (∀ L ∈ S, x ∈ L → y ∉ L) then 1 else 0)
    (hsum_L : ∀ L ∈ S, ∑ x ∈ L, u x = v0)
    (hsum_all : ∑ x : Fin 157, u x = (13 : ℝ) • v0)
    (hv0_u : ∀ x, inner ℝ v0 (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (hv0_sq : inner ℝ v0 v0 = 19)
    (htight : ∀ w ∈ V, ∀ w' ∈ V,
      ∑ x : Fin 157, inner ℝ w (u x) * inner ℝ w' (u x) =
        12 * inner ℝ w w' + inner ℝ w v0 * inner ℝ w' v0)
    {m0 : ℕ} (hm0 : m0 = 19)
    (a b : {r // r ∈ univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)} → Fin m0)
    (hab : ∀ r, a r ≠ b r)
    (hgram : ∀ r s,
      inner ℝ (u r.1) (u s.1) = ∑ i : Fin m0,
        (if i = a r ∨ i = b r then (1 : ℝ) else 0) *
        (if i = a s ∨ i = b s then (1 : ℝ) else 0))
    (G : SimpleGraph (Fin m0))
    (hG : ∀ x y, G.Adj x y ↔ ∃ r, (a r = x ∧ b r = y) ∨ (a r = y ∧ b r = x))
    (hG_conn : G.Connected)
    (A0 B0 : Finset (Fin m0)) (i0 : Fin m0) (hi0 : i0 ∈ A0)
    (hunion : A0 ∪ B0 = univ) (hdisj : Disjoint A0 B0)
    (hbip : ∀ r, (a r ∈ A0 ∧ b r ∈ B0) ∨ (a r ∈ B0 ∧ b r ∈ A0))
    (hwalk_sgn : ∀ (x : Fin m0) (w : G.Walk x i0),
      (-1 : ℝ) ^ w.length = if x ∈ A0 then (1 : ℝ) else -1) :
    ∃ N : Finset (Fin 157), N.card = 13 ∧ ∀ L ∈ S, (N ∩ L).card = 1 := by
  classical
  let R := univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)
  have hR78 : 78 ≤ R.card := card_roots_ge_78 S hcard hsize hmeet hno12
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin 157)) := Submodule.span ℝ (u '' (R : Set (Fin 157)))
  have hW_le_V : W ≤ V := Submodule.span_le.mpr (by rintro _ ⟨x, _, rfl⟩; exact huV x)
  let sgn : Fin m0 → ℝ := fun i => if i ∈ A0 then 1 else -1
  let sgnZ : Fin m0 → ℤ := fun i => if i ∈ A0 then 1 else -1
  have hsgn_cast : ∀ i : Fin m0, (sgnZ i : ℝ) = sgn i := fun i => by
    simp only [sgnZ, sgn]; split_ifs <;> norm_num
  have hsgn_sq : ∀ i : Fin m0, sgn i * sgn i = 1 := fun i => by simp only [sgn]; split_ifs <;> norm_num
  have hsgnZ_sq : ∀ i : Fin m0, sgnZ i * sgnZ i = 1 := fun i => by simp only [sgnZ]; split_ifs <;> norm_num
  have hsgn_edge : ∀ r : {r // r ∈ R}, sgn (a r) + sgn (b r) = 0 := fun r => by
    rcases hbip r with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have hnb : b r ∉ A0 := fun h => disjoint_left.mp hdisj h hb
      simp [sgn, ha, hnb]
    · have hna : a r ∉ A0 := fun h => disjoint_left.mp hdisj h ha
      simp [sgn, hna, hb]
  have hpq_sum : A0.card + B0.card = 19 := by
    have hc := congrArg Finset.card hunion
    rw [card_union_of_disjoint hdisj, card_univ, Fintype.card_fin] at hc; omega
  obtain ⟨r0, hr0⟩ := card_pos.mp (show 0 < R.card by omega)
  have hp_pos : 1 ≤ A0.card := by
    rcases hbip ⟨r0, hr0⟩ with ⟨ha, _⟩ | ⟨_, hb⟩
    · exact card_pos.mpr ⟨_, ha⟩
    · exact card_pos.mpr ⟨_, hb⟩
  have hq_pos : 1 ≤ B0.card := by
    rcases hbip ⟨r0, hr0⟩ with ⟨_, hb⟩ | ⟨ha, _⟩
    · exact card_pos.mpr ⟨_, hb⟩
    · exact card_pos.mpr ⟨_, ha⟩
  let p : ℤ := (A0.card : ℤ)
  let q : ℤ := (B0.card : ℤ)
  have hsum_sgn : ∑ i : Fin m0, sgn i = ((p - q : ℤ) : ℝ) := by
    rw [← hunion, sum_union hdisj]
    have hA : ∑ i ∈ A0, sgn i = (A0.card : ℝ) := by
      have h1 : ∀ i ∈ A0, sgn i = 1 := fun i hi => by simp [sgn, hi]
      rw [sum_congr rfl h1, sum_const, nsmul_eq_mul, mul_one]
    have hB : ∑ i ∈ B0, sgn i = -(B0.card : ℝ) := by
      have h1 : ∀ i ∈ B0, sgn i = -1 := fun i hi => by
        have hna : i ∉ A0 := fun h => disjoint_left.mp hdisj h hi; simp [sgn, hna]
      rw [sum_congr rfl h1, sum_const, nsmul_eq_mul]; ring
    rw [hA, hB]; simp only [p, q]; push_cast; ring
  -- Step 1: finrank W ≤ 18 < 19 = finrank V, so pick unit η_raw ∈ V orthogonal to W!
  have hW_lt_V : W < V := by
    have hex_j : ∀ j : {j : Fin m0 // j ≠ i0}, ∃ c : {r // r ∈ R} → ℝ, ∀ t : Fin m0,
        (∑ r : {r // r ∈ R}, if t = a r ∨ t = b r then c r else 0) =
          (if t = j.1 then (1 : ℝ) else 0) - sgn j.1 * (if t = i0 then (1 : ℝ) else 0) := by
      intro j
      apply bipartite_hyperplane_in_range_S R a b hab G hG hG_conn A0 i0 hi0 hwalk_sgn
      change ∑ t : Fin m0,
          ((if t = j.1 then (1 : ℝ) else 0) - sgn j.1 * (if t = i0 then (1 : ℝ) else 0)) * sgn t = 0
      have h1 : ∀ t : Fin m0,
          ((if t = j.1 then (1 : ℝ) else 0) - sgn j.1 * (if t = i0 then (1 : ℝ) else 0)) * sgn t =
          (if t = j.1 then sgn j.1 else 0) - (if t = i0 then sgn j.1 * sgn i0 else 0) := fun t => by
        by_cases h1 : t = j.1 <;> by_cases h2 : t = i0
        · exact absurd (h1.symm.trans h2) j.2
        · subst h1; simp [h2]
        · subst h2; simp [h1]
        · simp [h1, h2]
      simp_rw [h1, sum_sub_distrib, sum_ite_eq', mem_univ, if_true]
      simp [sgn, hi0]
    choose cj hcj using hex_j
    let wj : {j : Fin m0 // j ≠ i0} → EuclideanSpace ℝ (Fin 157) := fun j =>
      ∑ r : {r // r ∈ R}, cj j r • u r.1
    have hW_le_span : W ≤ Submodule.span ℝ (Set.range wj) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨r, hr, rfl⟩
      let rr : {r // r ∈ R} := ⟨r, hr⟩
      let z : Fin m0 → ℝ := fun t => if t = a rr ∨ t = b rr then 1 else 0
      have hur_eq : u rr.1 = ∑ j : {j : Fin m0 // j ≠ i0}, z j.1 • wj j := by
        have hL : u rr.1 = ∑ s : {s // s ∈ R}, (if s = rr then (1 : ℝ) else 0) • u s.1 := by simp
        have hR : (∑ j : {j : Fin m0 // j ≠ i0}, z j.1 • wj j) =
            ∑ s : {s // s ∈ R}, (∑ j : {j : Fin m0 // j ≠ i0}, z j.1 * cj j s) • u s.1 := by
          simp only [wj, smul_sum, smul_smul]; rw [sum_comm]
          exact sum_congr rfl fun s _ => by rw [Finset.sum_smul]
        rw [hL, hR]
        apply edge_model_T_eq_of_S_eq R u a b hgram
        intro t
        have hS1 : (∑ s : {s // s ∈ R}, if t = a s ∨ t = b s then (if s = rr then (1 : ℝ) else 0) else 0) =
            z t := by
          have h1 : ∀ s : {s // s ∈ R},
              (if t = a s ∨ t = b s then (if s = rr then (1 : ℝ) else 0) else 0) =
              if s = rr then z t else 0 := fun s => by
            by_cases hsr : s = rr
            · subst hsr; simp [z]
            · simp [hsr]
          simp_rw [h1, sum_ite_eq', mem_univ, if_true]
        have hS2 : (∑ s : {s // s ∈ R}, if t = a s ∨ t = b s then ∑ j, z j.1 * cj j s else 0) =
            ∑ j : {j : Fin m0 // j ≠ i0}, z j.1 * ((if t = j.1 then (1 : ℝ) else 0) -
              sgn j.1 * (if t = i0 then (1 : ℝ) else 0)) := by
          have h1 : ∀ s : {s // s ∈ R},
              (if t = a s ∨ t = b s then ∑ j, z j.1 * cj j s else 0) =
              ∑ j : {j : Fin m0 // j ≠ i0}, z j.1 * (if t = a s ∨ t = b s then cj j s else 0) :=
            fun s => by split_ifs <;> simp
          simp_rw [h1]; rw [sum_comm]
          exact sum_congr rfl fun j _ => by rw [← mul_sum, hcj j t]
        rw [hS1, hS2]
        by_cases hti0 : t = i0
        · subst t
          have hsum_z : ∑ i : Fin m0, z i * sgn i = 0 := by
            rw [← sum_subset (subset_univ ({a rr, b rr} : Finset (Fin m0))) (fun i _ hi => by
              simp only [mem_insert, mem_singleton, not_or] at hi; simp [z, hi.1, hi.2]),
              sum_insert (by simp [hab rr]), sum_singleton]
            simp only [z, or_true, true_or, ↓reduceIte, one_mul]
            exact hsgn_edge rr
          have hsplit : ∑ i : Fin m0, z i * sgn i =
              z i0 * sgn i0 + ∑ j : {j : Fin m0 // j ≠ i0}, z j.1 * sgn j.1 := by
            rw [← add_sum_erase univ (fun i => z i * sgn i) (mem_univ i0)]
            congr 1
            symm
            apply Finset.sum_bij (fun j _ => j.1)
            · intro j _; exact mem_erase.mpr ⟨j.2, mem_univ _⟩
            · intro j1 _ j2 _ h; exact Subtype.ext h
            · intro i hi; exact ⟨⟨i, (mem_erase.mp hi).1⟩, mem_univ _, rfl⟩
            · intro _ _; rfl
          trans -(∑ j : {j : Fin m0 // j ≠ i0}, z j.1 * sgn j.1)
          · have hsgn0 : sgn i0 = 1 := by simp [sgn, hi0]
            rw [hsgn0, mul_one] at hsplit
            linarith
          · rw [← sum_neg_distrib]
            exact sum_congr rfl fun j _ => by simp [j.2.symm]
        · have hterm : ∀ j : {j : Fin m0 // j ≠ i0},
              z j.1 * ((if t = j.1 then (1 : ℝ) else 0) - sgn j.1 * (if t = i0 then (1 : ℝ) else 0)) =
              if j = ⟨t, hti0⟩ then z t else 0 := fun j => by
            rw [if_neg hti0, mul_zero, sub_zero]
            by_cases hjt : j = ⟨t, hti0⟩
            · subst hjt; simp
            · have hne : t ≠ j.1 := fun h => hjt (Subtype.ext h.symm)
              simp [hjt, hne]
          simp_rw [hterm, sum_ite_eq', mem_univ, if_true]
      rw [hur_eq]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have hfin_le : Module.finrank ℝ W ≤ 18 := by
      have h1 : Module.finrank ℝ W ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range wj)) :=
        Submodule.finrank_mono hW_le_span
      have h2 : Module.finrank ℝ (Submodule.span ℝ (Set.range wj)) ≤
          Fintype.card {j : Fin m0 // j ≠ i0} := by
        calc Module.finrank ℝ (Submodule.span ℝ (Set.range wj))
            ≤ (Set.range wj).toFinset.card := finrank_span_le_card _
          _ = (univ.image wj).card := by congr 1; ext v; simp
          _ ≤ univ.card := card_image_le
          _ = Fintype.card {j : Fin m0 // j ≠ i0} := card_univ
      have h3 : Fintype.card {j : Fin m0 // j ≠ i0} = 18 := by
        rw [Fintype.card_subtype]
        have heq : (univ.filter (fun j : Fin m0 => j ≠ i0)) = univ.erase i0 := by
          ext j; simp [mem_erase]
        rw [heq, card_erase_of_mem (mem_univ i0), card_univ, Fintype.card_fin]; omega
      omega
    exact lt_of_le_of_ne hW_le_V (fun heq => by rw [heq, hdimV] at hfin_le; omega)
  have hex_eta_raw : ∃ η0 : EuclideanSpace ℝ (Fin 157),
      η0 ∈ V ∧ inner ℝ η0 η0 = 1 ∧ ∀ w ∈ W, inner ℝ w η0 = 0 := by
    have hne_sub : ∃ x ∈ V, x ∉ W := by
      by_contra hall; push Not at hall
      exact hW_lt_V.ne (le_antisymm hW_le_V hall)
    obtain ⟨x0, hx0V, hx0W⟩ := hne_sub
    let bw : OrthonormalBasis (Fin (Module.finrank ℝ W)) ℝ W := stdOrthonormalBasis ℝ W
    let proj : EuclideanSpace ℝ (Fin 157) :=
      ∑ k : Fin (Module.finrank ℝ W), inner ℝ (bw k : EuclideanSpace ℝ (Fin 157)) x0 •
        (bw k : EuclideanSpace ℝ (Fin 157))
    have hprojW : proj ∈ W := W.sum_mem fun k _ => W.smul_mem _ (bw k).2
    let η1 : EuclideanSpace ℝ (Fin 157) := x0 - proj
    have hη1V : η1 ∈ V := V.sub_mem hx0V (hW_le_V hprojW)
    have hη1_ne : η1 ≠ 0 := fun h0 => hx0W (by
      have : x0 = proj := sub_eq_zero.mp h0; rw [this]; exact hprojW)
    have hη1_orth : ∀ w ∈ W, inner ℝ w η1 = 0 := by
      intro w hw
      have hbw_orth : ∀ k : Fin (Module.finrank ℝ W),
          inner ℝ (bw k : EuclideanSpace ℝ (Fin 157)) η1 = 0 := by
        intro k
        simp only [η1, inner_sub_right]
        have hp : inner ℝ (bw k : EuclideanSpace ℝ (Fin 157)) proj =
            inner ℝ (bw k : EuclideanSpace ℝ (Fin 157)) x0 := by
          simp only [proj, inner_sum]
          have ht : ∀ j : Fin (Module.finrank ℝ W),
              inner ℝ (bw k : EuclideanSpace ℝ (Fin 157))
                (inner ℝ (bw j : EuclideanSpace ℝ (Fin 157)) x0 • (bw j : EuclideanSpace ℝ (Fin 157))) =
              if j = k then inner ℝ (bw k : EuclideanSpace ℝ (Fin 157)) x0 else 0 := fun j => by
            rw [inner_smul_right]
            have hbi : inner ℝ (bw k : EuclideanSpace ℝ (Fin 157)) (bw j : EuclideanSpace ℝ (Fin 157)) =
                if k = j then 1 else 0 := by
              have := bw.orthonormal.2
              by_cases hkj : k = j
              · subst hkj; rw [if_pos rfl]
                have h1 : ‖bw k‖ ^ 2 = 1 := by rw [bw.orthonormal.1 k]; norm_num
                rwa [← real_inner_self_eq_norm_sq, Submodule.coe_inner] at h1
              · rw [if_neg hkj]
                have h0 := bw.orthonormal.2 hkj
                simpa [Submodule.coe_inner] using h0
            rw [hbi]
            by_cases hjk : j = k
            · subst hjk; simp
            · simp [hjk, Ne.symm hjk]
          simp_rw [ht, sum_ite_eq', mem_univ, if_true]
        rw [hp, sub_self]
      have hw_rep : w = ∑ k : Fin (Module.finrank ℝ W),
          inner ℝ (bw k : EuclideanSpace ℝ (Fin 157)) w • (bw k : EuclideanSpace ℝ (Fin 157)) := by
        have hrep := bw.sum_repr ⟨w, hw⟩
        have hval := congrArg Subtype.val hrep.symm
        simpa [OrthonormalBasis.repr_apply_apply, Submodule.coe_inner] using hval
      rw [hw_rep, sum_inner]
      exact sum_eq_zero fun k _ => by rw [inner_smul_left, conj_trivial, hbw_orth k, mul_zero]
    let nrm : ℝ := Real.sqrt (inner ℝ η1 η1)
    have hpos : 0 < inner ℝ η1 η1 :=
      lt_of_le_of_ne real_inner_self_nonneg (Ne.symm (inner_self_ne_zero.mpr hη1_ne))
    have hnrm_pos : 0 < nrm := Real.sqrt_pos.mpr hpos
    refine ⟨(1 / nrm) • η1, V.smul_mem _ hη1V, ?_, fun w hw => by
      rw [inner_smul_right, hη1_orth w hw, mul_zero]⟩
    rw [inner_smul_left, inner_smul_right, conj_trivial]
    have hsq : nrm ^ 2 = inner ℝ η1 η1 := Real.sq_sqrt (le_of_lt hpos)
    have hne : nrm ≠ 0 := ne_of_gt hnrm_pos
    field_simp
    linarith [hsq]
  obtain ⟨η_raw, hηr_V, hηr_sq, hηr_orth⟩ := hex_eta_raw
  -- Step 2: Project each e_i onto H = νᗮ and pull back to w_i ∈ W!
  have hex_wi : ∀ i : Fin m0, ∃ c : {r // r ∈ R} → ℝ, ∀ t : Fin m0,
      (∑ r : {r // r ∈ R}, if t = a r ∨ t = b r then c r else 0) =
        (if t = i then (1 : ℝ) else 0) - (sgn i / 19) * sgn t := by
    intro i
    apply bipartite_hyperplane_in_range_S R a b hab G hG hG_conn A0 i0 hi0 hwalk_sgn
    change ∑ t : Fin m0, ((if t = i then (1 : ℝ) else 0) - (sgn i / 19) * sgn t) * sgn t = 0
    have h1 : ∀ t : Fin m0,
        ((if t = i then (1 : ℝ) else 0) - (sgn i / 19) * sgn t) * sgn t =
        (if t = i then sgn i else 0) - sgn i / 19 := fun t => by
      have hsq := hsgn_sq t
      by_cases hti : t = i
      · subst hti; rw [if_pos rfl, if_pos rfl]; linear_combination -(sgn t / 19) * hsq
      · rw [if_neg hti, if_neg hti]; linear_combination -(sgn i / 19) * hsq
    simp_rw [h1, sum_sub_distrib, sum_ite_eq', mem_univ, if_true, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, hm0]
    push_cast; ring
  choose ci hci using hex_wi
  let wi : Fin m0 → EuclideanSpace ℝ (Fin 157) := fun i =>
    ∑ r : {r // r ∈ R}, ci i r • u r.1
  have hwi_W : ∀ i : Fin m0, wi i ∈ W := fun i =>
    W.sum_mem fun r _ => W.smul_mem _ (Submodule.subset_span ⟨r.1, r.2, rfl⟩)
  have hwi_gram : ∀ i j : Fin m0,
      inner ℝ (wi i) (wi j) = (if i = j then (1 : ℝ) else 0) - (sgn i * sgn j) / 19 := by
    intro i j
    simp only [wi]
    rw [edge_model_gram_eq R u a b hgram]
    have h1 : ∀ t : Fin m0,
        (∑ r : {r // r ∈ R}, if t = a r ∨ t = b r then ci i r else 0) *
        (∑ s : {s // s ∈ R}, if t = a s ∨ t = b s then ci j s else 0) =
        (if t = i then (if i = j then (1 : ℝ) else 0) else 0) -
        (if t = i then sgn j * sgn i / 19 else 0) -
        (if t = j then sgn i * sgn j / 19 else 0) +
        (sgn i * sgn j) / 361 := fun t => by
      rw [hci i t, hci j t]
      have hsq := hsgn_sq t
      by_cases hti : t = i <;> by_cases htj : t = j
      · subst hti; subst htj; simp; linear_combination (sgn t * sgn t / 361) * hsq
      · subst hti
        have hij : t ≠ j := htj
        simp [hij]; linear_combination (sgn t * sgn j / 361) * hsq
      · subst htj
        simp [hti]; linear_combination (sgn i * sgn t / 361) * hsq
      · simp [hti, htj]; linear_combination (sgn i * sgn j / 361) * hsq
    simp_rw [h1, sum_add_distrib, sum_sub_distrib, sum_ite_eq', mem_univ, if_true,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hm0]
    push_cast; ring
  have hwi_edge : ∀ r : {r // r ∈ R}, wi (a r) + wi (b r) = u r.1 := by
    intro r
    have hL : wi (a r) + wi (b r) = ∑ s : {s // s ∈ R}, (ci (a r) s + ci (b r) s) • u s.1 := by
      simp only [wi, ← sum_add_distrib]
      exact sum_congr rfl fun s _ => (add_smul _ _ _).symm
    have hR : u r.1 = ∑ s : {s // s ∈ R}, (if s = r then (1 : ℝ) else 0) • u s.1 := by simp
    rw [hL, hR]
    apply edge_model_T_eq_of_S_eq R u a b hgram
    intro t
    have h1 : (∑ s : {s // s ∈ R}, if t = a s ∨ t = b s then ci (a r) s + ci (b r) s else 0) =
        (if t = a r then (1 : ℝ) else 0) + (if t = b r then (1 : ℝ) else 0) := by
      have hs : ∀ s : {s // s ∈ R},
          (if t = a s ∨ t = b s then ci (a r) s + ci (b r) s else 0) =
          (if t = a s ∨ t = b s then ci (a r) s else 0) +
          (if t = a s ∨ t = b s then ci (b r) s else 0) := fun s => by split_ifs <;> ring
      simp_rw [hs, sum_add_distrib, hci (a r) t, hci (b r) t]
      have h0 := hsgn_edge r
      linear_combination -(sgn t / 19) * h0
    have h2 : (∑ s : {s // s ∈ R}, if t = a s ∨ t = b s then (if s = r then (1 : ℝ) else 0) else 0) =
        if t = a r ∨ t = b r then 1 else 0 := by
      have hs : ∀ s : {s // s ∈ R},
          (if t = a s ∨ t = b s then (if s = r then (1 : ℝ) else 0) else 0) =
          if s = r then (if t = a r ∨ t = b r then 1 else 0) else 0 := fun s => by
        by_cases hsr : s = r
        · subst hsr; simp
        · simp [hsr]
      simp_rw [hs, sum_ite_eq', mem_univ, if_true]
    rw [h1, h2]
    by_cases ha' : t = a r <;> by_cases hb' : t = b r
    · exact absurd (ha'.symm.trans hb') (hab r)
    · simp [ha', hab r]
    · simp [hb', (hab r).symm]
    · simp [ha', hb']
  -- Step 3: Fix sign of η so inner ℝ v0 η = (p - q) / √19, and build orthonormal basis f of V!
  let w_sum : EuclideanSpace ℝ (Fin 157) := ∑ i : Fin m0, wi i
  have hw_sum_W : w_sum ∈ W := W.sum_mem fun i _ => hwi_W i
  have hv0_sub_orth : ∀ w ∈ W, inner ℝ w (v0 - w_sum) = 0 := by
    have horth_r : ∀ r : {r // r ∈ R}, inner ℝ (u r.1) (v0 - w_sum) = 0 := by
      intro r
      rw [inner_sub_right]
      have h1 : inner ℝ (u r.1) v0 = 2 := by
        rw [real_inner_comm, hv0_u, (mem_filter.mp r.2).2]; norm_num
      have h2 : inner ℝ (u r.1) w_sum = 2 := by
        rw [← hwi_edge r, inner_add_left]
        have heach : ∀ i : Fin m0, inner ℝ (wi i) w_sum = 1 - sgn i * ((p - q : ℤ) : ℝ) / 19 := by
          intro i
          simp only [w_sum, inner_sum]
          simp_rw [hwi_gram i, sum_sub_distrib, sum_ite_eq, mem_univ, if_true]
          have h3 : ∑ j : Fin m0, sgn i * sgn j / 19 = sgn i * ((p - q : ℤ) : ℝ) / 19 := by
            have h4 : ∀ j : Fin m0, sgn i * sgn j / 19 = (sgn i / 19) * sgn j := fun _ => by ring
            simp_rw [h4, ← mul_sum, hsum_sgn]; ring
          rw [h3]
        rw [heach (a r), heach (b r)]
        have h0 := hsgn_edge r
        linear_combination -(((p - q : ℤ) : ℝ) / 19) * h0
      linarith
    intro w hw
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨r, hr, rfl⟩; exact horth_r ⟨r, hr⟩
    · simp
    · intro x y _ _ hx hy; rw [inner_add_left, hx, hy, add_zero]
    · intro c x _ hx; rw [inner_smul_left, conj_trivial, hx, mul_zero]
  -- Helper: any unit η ∈ V orthogonal to W yields an orthonormal basis f_η of V!
  have horth_basis : ∀ (η : EuclideanSpace ℝ (Fin 157)),
      η ∈ V → inner ℝ η η = 1 → (∀ w ∈ W, inner ℝ w η = 0) →
      let f : Fin m0 → EuclideanSpace ℝ (Fin 157) := fun i => wi i + (sgn i / Real.sqrt 19) • η
      (∀ i, f i ∈ V) ∧
      (∀ i j, inner ℝ (f i) (f j) = if i = j then 1 else 0) ∧
      (∀ z ∈ V, ∑ i : Fin m0, inner ℝ (f i) z ^ 2 = inner ℝ z z) := by
    intro η hηV hηsq hηW f
    have hfV : ∀ i, f i ∈ V := fun i => V.add_mem (hW_le_V (hwi_W i)) (V.smul_mem _ hηV)
    have hfort : ∀ i j : Fin m0, inner ℝ (f i) (f j) = if i = j then 1 else 0 := by
      intro i j
      simp only [f, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        conj_trivial, hwi_gram i j, hηsq, mul_one]
      have ho1 : inner ℝ (wi i) η = 0 := hηW (wi i) (hwi_W i)
      have ho2 : inner ℝ η (wi j) = 0 := by rw [real_inner_comm]; exact hηW (wi j) (hwi_W j)
      rw [ho1, ho2]
      have h19 : Real.sqrt 19 * Real.sqrt 19 = 19 := Real.mul_self_sqrt (by norm_num)
      have hprod : (sgn i / Real.sqrt 19) * (sgn j / Real.sqrt 19) = sgn i * sgn j / 19 := by
        rw [div_mul_div_comm, h19]
      linear_combination hprod
    have hparseval : ∀ z ∈ V, ∑ i : Fin m0, inner ℝ (f i) z ^ 2 = inner ℝ z z := by
      have hlin : LinearIndependent ℝ (fun i : Fin m0 => (⟨f i, hfV i⟩ : V)) := by
        rw [Fintype.linearIndependent_iff]
        intro g hg j
        have h0 : inner ℝ (∑ i : Fin m0, g i • f i) (f j) = 0 := by
          have hval : (∑ i : Fin m0, g i • f i) = 0 := by
            have := congrArg Subtype.val hg; simpa using this
          rw [hval, inner_zero_left]
        rw [sum_inner] at h0
        have ht : ∀ i : Fin m0, inner ℝ (g i • f i) (f j) = if i = j then g j else 0 := fun i => by
          rw [inner_smul_left, conj_trivial, hfort i j]
          by_cases hij : i = j
          · subst hij; simp
          · simp [hij]
        simp_rw [ht, sum_ite_eq', mem_univ, if_true] at h0
        exact h0
      have hspan_top : Submodule.span ℝ (Set.range (fun i : Fin m0 => (⟨f i, hfV i⟩ : V))) = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        rw [finrank_span_eq_card hlin, Fintype.card_fin, hm0, hdimV]
      intro z hz
      have hmem : (⟨z, hz⟩ : V) ∈ Submodule.span ℝ (Set.range (fun i : Fin m0 => (⟨f i, hfV i⟩ : V))) := by
        rw [hspan_top]; trivial
      have hex_c : ∃ c : Fin m0 → ℝ, z = ∑ i : Fin m0, c i • f i := by
        rw [Submodule.mem_span_range_iff_exists_fun] at hmem
        obtain ⟨c, hc⟩ := hmem
        exact ⟨c, by have := congrArg Subtype.val hc; simpa using this.symm⟩
      obtain ⟨c, hc⟩ := hex_c
      have hci_eq : ∀ i : Fin m0, inner ℝ (f i) z = c i := fun i => by
        rw [hc, inner_sum]
        have ht : ∀ j : Fin m0, inner ℝ (f i) (c j • f j) = if j = i then c i else 0 := fun j => by
          rw [inner_smul_right, hfort i j]
          by_cases hji : j = i
          · subst hji; simp
          · simp [hji, Ne.symm hji]
        simp_rw [ht, sum_ite_eq', mem_univ, if_true]
      simp_rw [hci_eq]
      rw [hc, sum_inner]
      apply sum_congr rfl; intro i _
      rw [inner_sum]
      have ht : ∀ j : Fin m0, inner ℝ (c i • f i) (c j • f j) = if j = i then c i ^ 2 else 0 :=
        fun j => by
          rw [inner_smul_left, inner_smul_right, conj_trivial, hfort i j]
          by_cases hji : j = i
          · subst hji; simp; ring
          · simp [hji, Ne.symm hji]
      simp_rw [ht, sum_ite_eq', mem_univ, if_true]
    exact ⟨hfV, hfort, hparseval⟩
  have hηr_v0_sq : inner ℝ η_raw v0 ^ 2 = ((p - q : ℤ) : ℝ) ^ 2 / 19 := by
    obtain ⟨_, _, hpars⟩ := horth_basis η_raw hηr_V hηr_sq hηr_orth
    have hdiff_V : v0 - w_sum ∈ V := V.sub_mem hv0V (hW_le_V hw_sum_W)
    have hp_eq := hpars (v0 - w_sum) hdiff_V
    have hLHS : ∑ i : Fin m0, inner ℝ (wi i + (sgn i / Real.sqrt 19) • η_raw) (v0 - w_sum) ^ 2 =
        inner ℝ η_raw v0 ^ 2 := by
      have ht : ∀ i : Fin m0,
          inner ℝ (wi i + (sgn i / Real.sqrt 19) • η_raw) (v0 - w_sum) ^ 2 =
          inner ℝ η_raw v0 ^ 2 / 19 := fun i => by
        rw [inner_add_left, inner_smul_left, conj_trivial, hv0_sub_orth (wi i) (hwi_W i), zero_add,
          inner_sub_right, real_inner_comm w_sum η_raw, hηr_orth w_sum hw_sum_W, sub_zero]
        have h19 : Real.sqrt 19 ^ 2 = 19 := Real.sq_sqrt (by norm_num)
        have hne : Real.sqrt 19 ≠ 0 := by positivity
        have hsq := hsgn_sq i
        field_simp
        rw [h19]
        linear_combination (19 * inner ℝ η_raw v0 ^ 2) * hsq
      simp_rw [ht, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hm0]
      push_cast; ring
    have hRHS : inner ℝ (v0 - w_sum) (v0 - w_sum) = ((p - q : ℤ) : ℝ) ^ 2 / 19 := by
      have hw_sum_sq : inner ℝ w_sum w_sum = 19 - ((p - q : ℤ) : ℝ) ^ 2 / 19 := by
        simp only [w_sum, sum_inner]
        have heach : ∀ i : Fin m0, inner ℝ (wi i) (∑ j : Fin m0, wi j) =
            1 - sgn i * ((p - q : ℤ) : ℝ) / 19 := fun i => by
          rw [inner_sum]
          simp_rw [hwi_gram i, sum_sub_distrib, sum_ite_eq, mem_univ, if_true]
          have h3 : ∑ j : Fin m0, sgn i * sgn j / 19 = sgn i * ((p - q : ℤ) : ℝ) / 19 := by
            have h4 : ∀ j : Fin m0, sgn i * sgn j / 19 = (sgn i / 19) * sgn j := fun _ => by ring
            simp_rw [h4, ← mul_sum, hsum_sgn]; ring
          rw [h3]
        simp_rw [heach, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hm0]
        have h3 : ∑ i : Fin m0, sgn i * ((p - q : ℤ) : ℝ) / 19 = ((p - q : ℤ) : ℝ) ^ 2 / 19 := by
          have h4 : ∀ i : Fin m0, sgn i * ((p - q : ℤ) : ℝ) / 19 =
              (((p - q : ℤ) : ℝ) / 19) * sgn i := fun _ => by ring
          simp_rw [h4, ← mul_sum, hsum_sgn]; ring
        rw [h3]; push_cast; ring
      have hvw : inner ℝ w_sum v0 = inner ℝ w_sum w_sum := by
        have h0 := hv0_sub_orth w_sum hw_sum_W
        rw [inner_sub_right] at h0; linarith
      rw [inner_sub_left, inner_sub_right, inner_sub_right, hv0_sq, real_inner_comm w_sum v0, hvw,
        hw_sum_sq]
      ring
    linarith
  let η : EuclideanSpace ℝ (Fin 157) :=
    if inner ℝ η_raw v0 = ((p - q : ℤ) : ℝ) / Real.sqrt 19 then η_raw else -η_raw
  have hηV : η ∈ V := by simp only [η]; split_ifs; exact hηr_V; exact V.neg_mem hηr_V
  have hηsq : inner ℝ η η = 1 := by
    simp only [η]
    split_ifs
    · exact hηr_sq
    · rw [inner_neg_left, inner_neg_right, neg_neg]; exact hηr_sq
  have hηW : ∀ w ∈ W, inner ℝ w η = 0 := fun w hw => by
    simp only [η]; split_ifs; exact hηr_orth w hw; rw [inner_neg_right, hηr_orth w hw, neg_zero]
  have hη_v0 : inner ℝ η v0 = ((p - q : ℤ) : ℝ) / Real.sqrt 19 := by
    have h19 : Real.sqrt 19 ^ 2 = 19 := Real.sq_sqrt (by norm_num)
    have hsq_eq : inner ℝ η_raw v0 ^ 2 = (((p - q : ℤ) : ℝ) / Real.sqrt 19) ^ 2 := by
      rw [div_pow, h19]; exact hηr_v0_sq
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with hpos | hneg
    · simp only [η, if_pos hpos]; exact hpos
    · simp only [η]
      split_ifs with h
      · exact h
      · rw [inner_neg_left, hneg, neg_neg]
  let f : Fin m0 → EuclideanSpace ℝ (Fin 157) := fun i => wi i + (sgn i / Real.sqrt 19) • η
  obtain ⟨hfV, hfort, hpars⟩ := horth_basis η hηV hηsq hηW
  change ∀ i, f i ∈ V at hfV
  change ∀ i j, inner ℝ (f i) (f j) = if i = j then 1 else 0 at hfort
  change ∀ z ∈ V, ∑ i : Fin m0, inner ℝ (f i) z ^ 2 = inner ℝ z z at hpars
  have hf_edge : ∀ r : {r // r ∈ R}, f (a r) + f (b r) = u r.1 := fun r => by
    simp only [f]
    have h0 := hsgn_edge r
    have hcancel : (sgn (a r) / Real.sqrt 19) • η + (sgn (b r) / Real.sqrt 19) • η = 0 := by
      rw [← add_smul, show sgn (a r) / Real.sqrt 19 + sgn (b r) / Real.sqrt 19 = 0 by
        rw [← add_div, h0, zero_div], zero_smul]
    calc wi (a r) + (sgn (a r) / Real.sqrt 19) • η + (wi (b r) + (sgn (b r) / Real.sqrt 19) • η)
        = (wi (a r) + wi (b r)) +
            ((sgn (a r) / Real.sqrt 19) • η + (sgn (b r) / Real.sqrt 19) • η) := by abel
      _ = u r.1 := by rw [hwi_edge r, hcancel, add_zero]
  have hf_v0 : ∀ i : Fin m0, inner ℝ (f i) v0 = 1 := by
    intro i
    simp only [f, inner_add_left, inner_smul_left, conj_trivial, hη_v0]
    have hwi_v0 : inner ℝ (wi i) v0 = 1 - sgn i * ((p - q : ℤ) : ℝ) / 19 := by
      have h0 := hv0_sub_orth (wi i) (hwi_W i)
      rw [inner_sub_right] at h0
      have hws : inner ℝ (wi i) w_sum = 1 - sgn i * ((p - q : ℤ) : ℝ) / 19 := by
        simp only [w_sum, inner_sum]
        simp_rw [hwi_gram i, sum_sub_distrib, sum_ite_eq, mem_univ, if_true]
        have h3 : ∑ j : Fin m0, sgn i * sgn j / 19 = sgn i * ((p - q : ℤ) : ℝ) / 19 := by
          have h4 : ∀ j : Fin m0, sgn i * sgn j / 19 = (sgn i / 19) * sgn j := fun _ => by ring
          simp_rw [h4, ← mul_sum, hsum_sgn]; ring
        rw [h3]
      linarith
    rw [hwi_v0]
    have h19 : Real.sqrt 19 ^ 2 = 19 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt 19 ≠ 0 := by positivity
    field_simp
    rw [h19]; ring
  have hsum_f_eq_v0 : ∑ i : Fin m0, f i = v0 := by
    have hdiff_V : (∑ i : Fin m0, f i) - v0 ∈ V := V.sub_mem (V.sum_mem fun i _ => hfV i) hv0V
    have hp0 := hpars ((∑ i : Fin m0, f i) - v0) hdiff_V
    have hzero : ∑ i : Fin m0, inner ℝ (f i) ((∑ j : Fin m0, f j) - v0) ^ 2 = 0 := by
      apply sum_eq_zero; intro i _
      rw [inner_sub_right, inner_sum, hf_v0 i]
      have h1 : ∑ j : Fin m0, inner ℝ (f i) (f j) = 1 := by
        simp_rw [hfort i, sum_ite_eq, mem_univ, if_true]
      rw [h1, sub_self]; norm_num
    rw [hzero] at hp0
    exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp hp0.symm)
  -- Step 4: Primality of 19 forces every inner ℝ (f i) (u x) to be an integer!
  have hall_int : ∀ x : Fin 157, ∃ k : ℤ, inner ℝ (f i0) (u x) = (k : ℝ) := by
    intro x
    let y : Fin m0 → ℝ := fun i => inner ℝ (f i) (u x)
    have hy_edge : ∀ r : {r // r ∈ R}, ∃ k : ℤ, y (a r) + y (b r) = (k : ℝ) := fun r => by
      have hsum : y (a r) + y (b r) = inner ℝ (u r.1) (u x) := by
        simp only [y]; rw [← inner_add_left, hf_edge r]
      rw [hsum]
      by_cases hrx : r.1 = x
      · subst hrx; exact ⟨2, by rw [hdiag, (mem_filter.mp r.2).2]; norm_num⟩
      · rw [hoff r.1 x hrx]
        split_ifs
        · exact ⟨1, by norm_num⟩
        · exact ⟨0, by norm_num⟩
    have hy_shift : ∀ i : Fin m0, ∃ m : ℤ, y i = sgn i * y i0 + (m : ℝ) := by
      intro i
      obtain ⟨wi_walk⟩ := hG_conn i i0
      obtain ⟨m, hm⟩ := walk_alt_int R a b G hG y hy_edge wi_walk
      rw [hwalk_sgn i wi_walk] at hm
      exact ⟨m, by simp only [sgn]; linarith⟩
    choose mv hmv using hy_shift
    -- Sum y i = inner v0 (u x) = delta x, while ∑ sgn i = p - q!
    have hsum_y : ∑ i : Fin m0, y i = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ) := by
      have h1 : ∑ i : Fin m0, y i = inner ℝ (∑ i : Fin m0, f i) (u x) := by
        simp only [y, sum_inner]
      rw [h1, hsum_f_eq_v0, hv0_u x]
    have hD_rel : ((p - q : ℤ) : ℝ) * y i0 =
        ((((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) - ∑ i : Fin m0, mv i : ℤ) : ℝ) := by
      have h1 : ∑ i : Fin m0, y i = ((p - q : ℤ) : ℝ) * y i0 + ((∑ i : Fin m0, mv i : ℤ) : ℝ) := by
        rw [sum_congr rfl fun i _ => hmv i, sum_add_distrib, ← sum_mul, hsum_sgn, Int.cast_sum]
      rw [hsum_y] at h1
      push_cast at h1 ⊢; linarith
    let D : ℕ := (p - q).natAbs
    have hD_bounds : 1 ≤ D ∧ D ≤ 17 := by
      have hodd : p - q ≠ 0 := by omega
      have hle : p - q ≤ 17 ∧ -17 ≤ p - q := by omega
      constructor <;> omega
    let c_raw : ℤ := if 0 ≤ p - q
      then ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) - ∑ i : Fin m0, mv i
      else -(((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) - ∑ i : Fin m0, mv i)
    have hDy : (D : ℝ) * y i0 = (c_raw : ℝ) := by
      by_cases hnn : 0 ≤ p - q
      · have hD_eq : (D : ℤ) = p - q := Int.natAbs_of_nonneg hnn
        have hDr : (D : ℝ) = ((p - q : ℤ) : ℝ) := by exact_mod_cast hD_eq
        simp only [c_raw, if_pos hnn]; rw [hDr]; exact hD_rel
      · have hD_eq : (D : ℤ) = -(p - q) := by omega
        have hDr : (D : ℝ) = -((p - q : ℤ) : ℝ) := by exact_mod_cast hD_eq
        simp only [c_raw, if_neg hnn]; rw [hDr]; push_cast at hD_rel ⊢; linarith
    -- Reduce fraction c_raw / D = c' / D' with gcd(|c'|, D') = 1
    let g : ℕ := Nat.gcd c_raw.natAbs D
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
    let D' : ℕ := D / g
    let c' : ℤ := c_raw / (g : ℤ)
    have hD'_mul : D' * g = D := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
    have hc'_mul : c' * (g : ℤ) = c_raw :=
      Int.ediv_mul_cancel (Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _))
    have hD'_pos : 1 ≤ D' := by
      by_contra h0
      have hD'0 : D' = 0 := Nat.lt_one_iff.mp (not_le.mp h0)
      rw [hD'0, zero_mul] at hD'_mul
      omega
    have hD'_le17 : D' ≤ 17 := by
      have : D' ≤ D := Nat.div_le_self D g; omega
    have hD'y : (D' : ℝ) * y i0 = (c' : ℝ) := by
      have hg_ne : (g : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hg_pos)
      have h1 : (D' : ℝ) * (g : ℝ) * y i0 = (c' : ℝ) * (g : ℝ) := by
        have hD_cast : (D' : ℝ) * (g : ℝ) = (D : ℝ) := by exact_mod_cast hD'_mul
        have hc_cast : (c' : ℝ) * (g : ℝ) = (c_raw : ℝ) := by exact_mod_cast hc'_mul
        rw [hD_cast, hc_cast]; exact hDy
      nlinarith [mul_right_cancel₀ hg_ne (show (D' : ℝ) * y i0 * (g : ℝ) = (c' : ℝ) * (g : ℝ) by linarith)]
    have hcop : Nat.Coprime c'.natAbs D' := by
      have hnatAbs_c' : c'.natAbs = c_raw.natAbs / g := by
        have hmul : c'.natAbs * g = c_raw.natAbs := by
          have := congrArg Int.natAbs hc'_mul
          simpa [Int.natAbs_mul] using this
        exact Nat.eq_div_of_mul_eq_left (ne_of_gt hg_pos) hmul
      rw [hnatAbs_c']
      exact Nat.coprime_div_gcd_div_gcd hg_pos
    have hD'_eq_1 : D' = 1 := by
      by_contra hne1
      have hD'_ge2 : 2 ≤ D' := by omega
      let ℓ : ℕ := D'.minFac
      have hℓ_prime : Nat.Prime ℓ := Nat.minFac_prime (by omega)
      have hℓ_dvd_D' : ℓ ∣ D' := Nat.minFac_dvd D'
      have hℓ_le17 : ℓ ≤ 17 := (Nat.le_of_dvd (by omega) hℓ_dvd_D').trans hD'_le17
      -- Show (D' : ℤ) ∣ 19 * c'^2 using Parseval: ∑ (D' * y i)^2 = D'^2 * delta x
      let Y : Fin m0 → ℤ := fun i => sgnZ i * c' + (D' : ℤ) * mv i
      have hY_real : ∀ i : Fin m0, (Y i : ℝ) = (D' : ℝ) * y i := fun i => by
        simp only [Y, Int.cast_add, Int.cast_mul, Int.cast_natCast, hsgn_cast i]
        rw [hmv i]; linear_combination -sgn i * hD'y
      have hsum_Y_sq : ∑ i : Fin m0, Y i ^ 2 =
          (D' : ℤ) ^ 2 * ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) := by
        have hreal : ((∑ i : Fin m0, Y i ^ 2 : ℤ) : ℝ) =
            (((D' : ℤ) ^ 2 * ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) : ℤ) : ℝ) := by
          rw [Int.cast_sum]
          have h1 : ∀ i : Fin m0, ((Y i ^ 2 : ℤ) : ℝ) = (D' : ℝ) ^ 2 * y i ^ 2 := fun i => by
            push_cast; rw [hY_real i]; ring
          simp_rw [h1, ← mul_sum]
          have hparse : ∑ i : Fin m0, y i ^ 2 = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ) := by
            have hp := hpars (u x) (huV x)
            rw [hdiag x] at hp
            exact hp
          rw [hparse]; push_cast; ring
        exact_mod_cast hreal
      have hsum_Y_mod : ∑ i : Fin m0, Y i ^ 2 = 19 * c' ^ 2 +
          (D' : ℤ) * ∑ i : Fin m0, (2 * sgnZ i * c' * mv i + (D' : ℤ) * mv i ^ 2) := by
        have h1 : ∀ i : Fin m0, Y i ^ 2 =
            c' ^ 2 + (D' : ℤ) * (2 * sgnZ i * c' * mv i + (D' : ℤ) * mv i ^ 2) := fun i => by
          simp only [Y]
          have hsq := hsgnZ_sq i
          calc (sgnZ i * c' + (D' : ℤ) * mv i) ^ 2
              = (sgnZ i * sgnZ i) * c' ^ 2 +
                  (D' : ℤ) * (2 * sgnZ i * c' * mv i + (D' : ℤ) * mv i ^ 2) := by ring
            _ = c' ^ 2 + (D' : ℤ) * (2 * sgnZ i * c' * mv i + (D' : ℤ) * mv i ^ 2) := by
                rw [hsq, one_mul]
        calc ∑ i : Fin m0, Y i ^ 2
            = ∑ i : Fin m0, (c' ^ 2 + (D' : ℤ) * (2 * sgnZ i * c' * mv i + (D' : ℤ) * mv i ^ 2)) :=
              sum_congr rfl fun i _ => h1 i
          _ = (∑ _i : Fin m0, c' ^ 2) +
              ∑ i : Fin m0, (D' : ℤ) * (2 * sgnZ i * c' * mv i + (D' : ℤ) * mv i ^ 2) :=
              sum_add_distrib
          _ = 19 * c' ^ 2 +
              (D' : ℤ) * ∑ i : Fin m0, (2 * sgnZ i * c' * mv i + (D' : ℤ) * mv i ^ 2) := by
              have hm0Z : (m0 : ℤ) = 19 := by exact_mod_cast hm0
              rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hm0Z, ← mul_sum]
      have hD'_dvd : (D' : ℤ) ∣ 19 * c' ^ 2 := by
        refine ⟨(D' : ℤ) * ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) -
          ∑ i : Fin m0, (2 * sgnZ i * c' * mv i + (D' : ℤ) * mv i ^ 2), ?_⟩
        linarith
      have hℓ_dvd_Z : (ℓ : ℤ) ∣ 19 * c' ^ 2 := (Int.ofNat_dvd.mpr hℓ_dvd_D').trans hD'_dvd
      have hℓ_dvd_nat : ℓ ∣ 19 * c'.natAbs ^ 2 := by
        have h1 : ℓ ∣ (19 * c' ^ 2).natAbs := Int.ofNat_dvd_left.mp hℓ_dvd_Z
        simpa [Int.natAbs_mul, Int.natAbs_pow] using h1
      rcases hℓ_prime.dvd_mul.mp hℓ_dvd_nat with h19 | hc2
      · have h19_prime : Nat.Prime 19 := by norm_num
        have hcases := (Nat.dvd_prime h19_prime).mp h19
        rcases hcases with h1 | h19eq
        · exact hℓ_prime.ne_one h1
        · omega
      · have hℓ_c' : ℓ ∣ c'.natAbs := hℓ_prime.dvd_of_dvd_pow hc2
        have hℓ_1 : ℓ ∣ 1 := by
          rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd hℓ_c' hℓ_dvd_D'
        exact hℓ_prime.ne_one (Nat.dvd_one.mp hℓ_1)
    rw [hD'_eq_1] at hD'y
    exact ⟨c', by simpa using hD'y⟩
  exact new_block_of_unit_int S V u v0 hsum_L hsum_all htight (f i0) (hfV i0)
    (by rw [hfort i0 i0, if_pos rfl]) (hf_v0 i0) hall_int

end BipartiteElimination

section MainAssembly

lemma extend_138_to_139 (S : Finset (Finset (Fin 157))) (hcard : S.card = 138)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1) :
    ∃ N : Finset (Fin 157), N.card = 13 ∧ ∀ L ∈ S, (N ∩ L).card = 1 := by
  classical
  by_cases hdeg12 : ∃ p : Fin 157, (S.filter (p ∈ ·)).card = 12
  · obtain ⟨p, hp⟩ := hdeg12
    exact extend_at_deg_12 S hsize hmeet p hp
  · push Not at hdeg12
    obtain ⟨V, u, v0, hdimV, huV, hv0V, hdiag, hoff, hsum_L, hsum_all, hv0_u, hv0_sq, htight⟩ :=
      exists_frame_138 S hcard hsize hmeet
    let R : Finset (Fin 157) := univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)
    have hR78 : 78 ≤ R.card := card_roots_ge_78 S hcard hsize hmeet hdeg12
    have hRne : R.Nonempty := card_pos.mp (by omega)
    have hR_diag : ∀ r ∈ R, inner ℝ (u r) (u r) = 2 := fun r hr => by
      rw [hdiag r, (mem_filter.mp hr).2]; norm_num
    have hR_off : ∀ r ∈ R, ∀ s ∈ R, r ≠ s → inner ℝ (u r) (u s) = 0 ∨ inner ℝ (u r) (u s) = 1 := by
      intro r _ s _ hrs
      rw [hoff r s hrs]; split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl
    have hR_conn : ∀ A B : Finset (Fin 157), A ∪ B = R → Disjoint A B →
        (∀ x ∈ A, ∀ y ∈ B, inner ℝ (u x) (u y) = 0) → A.Nonempty → B.Nonempty → False :=
      fun A B hAB hABd hABo hAne hBne =>
        root_graph_connected S hcard hsize hmeet hdeg12 V u v0 huV hdiag hoff hv0_u htight
          A B hAB hABd hABo hAne hBne
    have hrank_lo : 12 ≤ Module.finrank ℝ (Submodule.span ℝ (u '' (R : Set (Fin 157)))) :=
      two_distance_rank_ge_12 R hR78 u hR_diag hR_off
    have hrank_hi : Module.finrank ℝ (Submodule.span ℝ (u '' (R : Set (Fin 157)))) ≤ 19 := by
      have hle : Submodule.span ℝ (u '' (R : Set (Fin 157))) ≤ V :=
        Submodule.span_le.mpr (by rintro _ ⟨x, _, rfl⟩; exact huV x)
      have := Submodule.finrank_mono hle; omega
    have hdeg14 : ∀ r ∈ R, 14 ≤ (R.filter (fun s => inner ℝ (u r) (u s) = 1)).card := by
      intro r hr
      have h14 := root_deg_ge_14 S hcard hsize hmeet hdeg12 (mem_filter.mp hr).2
      have heq : R.filter (fun s => inner ℝ (u r) (u s) = 1) =
          univ.filter (fun s : Fin 157 => (S.filter (s ∈ ·)).card = 11 ∧ s ≠ r ∧
            ∀ L ∈ S, r ∈ L → s ∉ L) := by
        ext s
        simp only [R, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨hs11, h1⟩
          have hsr : s ≠ r := by
            intro h; subst h; rw [hdiag s, hs11] at h1; norm_num at h1
          rw [hoff r s hsr.symm] at h1
          have hno : ∀ L ∈ S, r ∈ L → s ∉ L := by
            by_contra h; rw [if_neg h] at h1; norm_num at h1
          exact ⟨hs11, hsr, hno⟩
        · rintro ⟨hs11, hsr, hno⟩
          exact ⟨hs11, by rw [hoff r s hsr.symm, if_pos hno]⟩
      rw [heq]; exact h14
    have hcommon4 : ∀ r ∈ R, ∀ s ∈ R, r ≠ s → inner ℝ (u r) (u s) = 0 →
        (R.filter (fun t => inner ℝ (u r) (u t) = 1 ∧ inner ℝ (u s) (u t) = 1)).card ≤ 4 :=
      fun r hr s hs _ h0 =>
        card_common_holes_roots S V u v0 huV hdiag hoff hv0_u htight r s
          (mem_filter.mp hr).2 (mem_filter.mp hs).2 h0
    obtain ⟨m0, hm0_le, a, b, hab, hdist, hactive, hgram⟩ :=
      root_system_unsigned_edge_model R u hR_diag hR_off hR_conn hrank_lo hrank_hi hdeg14 hcommon4
    let G : SimpleGraph (Fin m0) :=
      { Adj := fun x y => ∃ r : {r // r ∈ R}, (a r = x ∧ b r = y) ∨ (a r = y ∧ b r = x)
        symm := ⟨fun x y ⟨r, h⟩ => ⟨r, h.symm⟩⟩
        loopless := ⟨fun x ⟨r, h⟩ => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact hab r (h1.trans h2.symm)⟩ }
    have hG : ∀ x y, G.Adj x y ↔ ∃ r : {r // r ∈ R}, (a r = x ∧ b r = y) ∨ (a r = y ∧ b r = x) :=
      fun _ _ => Iff.rfl
    have hG_conn : G.Connected := edge_model_connected R hRne u hR_conn a b hactive hgram G hG
    by_cases hodd : ∃ (w0 : Fin m0) (w_odd : G.Walk w0 w0), Odd w_odd.length
    · obtain ⟨w0, w_odd, hodd_len⟩ := hodd
      exact extend_of_nonbipartite S hcard hsize hmeet hdeg12 V u v0 hdimV huV hdiag hoff
        hsum_L hsum_all hv0_u htight a b hab hdist hgram G hG hG_conn w0 w_odd hodd_len
    · push Not at hodd
      obtain ⟨r0, hr0⟩ := hRne
      let i0 : Fin m0 := a ⟨r0, hr0⟩
      obtain ⟨A0, B0, hi0, hunion, hdisj, hadj_bip, hwalk_sgn⟩ :=
        bipartite_partition_of_no_odd_walk G hG_conn i0 hodd
      have hbip : ∀ r : {r // r ∈ R}, (a r ∈ A0 ∧ b r ∈ B0) ∨ (a r ∈ B0 ∧ b r ∈ A0) := fun r =>
        hadj_bip (a r) (b r) ((hG _ _).mpr ⟨r, Or.inl ⟨rfl, rfl⟩⟩)
      have hcases : m0 ≤ 17 ∨ m0 = 18 ∨ m0 = 19 ∨ m0 = 20 := by omega
      rcases hcases with h17 | h18 | h19 | h20
      · exact False.elim (bipartite_contradiction_le_17 h17 R hR78 a b hdist A0 B0 hunion hdisj hbip)
      · exact False.elim (bipartite_contradiction_18 S hcard hsize hmeet hdeg12 u hoff h18
          a b hab hdist hgram A0 B0 hunion hdisj hbip)
      · exact extend_of_bipartite_19 S hcard hsize hmeet hdeg12 V u v0 hdimV huV hv0V hdiag hoff
          hsum_L hsum_all hv0_u hv0_sq htight h19 a b hab hgram G hG hG_conn
          A0 B0 i0 hi0 hunion hdisj hbip hwalk_sgn
      · exact False.elim (bipartite_contradiction_20 S V u v0 hdimV huV hv0V hv0_u hv0_sq h20
          a b hab hgram G hG hG_conn A0 B0 i0 hi0 hunion hdisj hbip hwalk_sgn)

end MainAssembly

theorem main : H1 → H2 → OMA.R_Erdos723_erdos_723_variants_eq_12_R1_H1_R1_H1_R1.H1 := by
  classical
  rintro ⟨S, hScard, hSsize, hSmeet⟩ h2
  have hSmeet_card : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1 :=
    fun b hb c hc hbc => card_inter_one_of_existsUnique hSmeet hb hc hbc
  have hexT : ∃ T : Finset (Finset (Fin 157)), T.card = 138 ∧ (∀ b ∈ T, b.card = 13) ∧
      ∀ b ∈ T, ∀ c ∈ T, b ≠ c → ∃! x, x ∈ b ∧ x ∈ c := by
    by_cases h12 : ∃ p : Fin 157, (S.filter (p ∈ ·)).card = 12
    · obtain ⟨p, hp⟩ := h12
      obtain ⟨M, hMcard, hMmeet⟩ := extend_at_deg_12 S hSsize hSmeet_card p hp
      have hMnot : M ∉ S := by
        intro hMS
        have h1 := hMmeet M hMS
        rw [inter_self, hMcard] at h1
        omega
      refine ⟨insert M S, ?_, ?_, ?_⟩
      · rw [card_insert_of_notMem hMnot, hScard]
      · intro b hb
        rcases mem_insert.mp hb with rfl | hbS
        · exact hMcard
        · exact hSsize b hbS
      · intro b hb c hc hbc
        rcases mem_insert.mp hb with rfl | hbS <;> rcases mem_insert.mp hc with rfl | hcS
        · exact absurd rfl hbc
        · simpa using Finset.card_eq_one_iff_existsUnique.mp (hMmeet c hcS)
        · have h1 := hMmeet b hbS
          rw [inter_comm] at h1
          simpa using Finset.card_eq_one_iff_existsUnique.mp h1
        · exact hSmeet b hbS c hcS hbc
    · push Not at h12
      obtain ⟨T, _, hTcard, hTsize, hTmeet⟩ := h2 S hScard hSsize hSmeet h12
      exact ⟨T, hTcard, hTsize, hTmeet⟩
  obtain ⟨T, hTcard, hTsize, hTmeet⟩ := hexT
  have hTmeet_card : ∀ b ∈ T, ∀ c ∈ T, b ≠ c → (b ∩ c).card = 1 :=
    fun b hb c hc hbc => card_inter_one_of_existsUnique hTmeet hb hc hbc
  obtain ⟨N, hNcard, hNmeet⟩ := extend_138_to_139 T hTcard hTsize hTmeet_card
  have hNnot : N ∉ T := by
    intro hNT
    have h1 := hNmeet N hNT
    rw [inter_self, hNcard] at h1
    omega
  refine ⟨insert N T, ?_, ?_, ?_⟩
  · rw [card_insert_of_notMem hNnot, hTcard]
  · intro b hb
    rcases mem_insert.mp hb with rfl | hbT
    · exact hNcard
    · exact hTsize b hbT
  · intro b hb c hc hbc
    rcases mem_insert.mp hb with rfl | hbT <;> rcases mem_insert.mp hc with rfl | hcT
    · exact absurd rfl hbc
    · simpa using Finset.card_eq_one_iff_existsUnique.mp (hNmeet c hcT)
    · have h1 := hNmeet b hbT
      rw [inter_comm] at h1
      simpa using Finset.card_eq_one_iff_existsUnique.mp h1
    · exact hTmeet b hbT c hcT hbc

end OMA.R_Erdos723_erdos_723_variants_eq_12_R1_H1_R1_H1_R1_H1_R3
