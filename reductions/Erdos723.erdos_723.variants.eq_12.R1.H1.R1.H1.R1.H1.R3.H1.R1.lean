import OMAReductions.R_Erdos723_erdos_723_variants_eq_12_R1_H1_R1_H1_R1_H1_R3
import Mathlib

/- Order 12. Reduce the 137-block seed to existence at 135 and
   the remaining 135-to-136 extension without a degree-twelve point.
   This file proves the full 136-to-137 step. It adapts the R3 frame
   and root classification from PR 101570 and the 137-block proof.
   The disconnected equality case uses three orthogonal roots.
   A signed incidence count excludes fractional thirds. -/
namespace OMA.R_Erdos723_erdos_723_variants_eq_12_R1_H1_R1_H1_R1_H1_R3_H1_R1

def H1 : Prop :=
  ∃ S : Finset (Finset (Fin 157)), S.card = 135 ∧ (∀ b ∈ S, b.card = 13) ∧
    ∀ b ∈ S, ∀ c ∈ S, b ≠ c → ∃! x, x ∈ b ∧ x ∈ c

def H2 : Prop :=
  ∀ S : Finset (Finset (Fin 157)), S.card = 135 →
    (∀ b ∈ S, b.card = 13) →
    (∀ b ∈ S, ∀ c ∈ S, b ≠ c → ∃! x, x ∈ b ∧ x ∈ c) →
    (∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12) →
    ∃ T : Finset (Finset (Fin 157)), S ⊆ T ∧ T.card = 136 ∧
      (∀ b ∈ T, b.card = 13) ∧ ∀ b ∈ T, ∀ c ∈ T, b ≠ c → ∃! x, x ∈ b ∧ x ∈ c

-- Seed136Triangle
namespace Seed136Frame
open Finset

/- A symmetric loopless relation of degree ten on 21 points has a triangle. -/
theorem triangle21 {α : Type} [DecidableEq α] (C : Finset α) (size : C.card = 21)
    (N : α → Finset α) (sub : ∀ x, N x ⊆ C) (reg : ∀ x ∈ C, (N x).card = 10)
    (sym : ∀ x ∈ C, ∀ y ∈ N x, x ∈ N y) (irr : ∀ x, x ∉ N x) :
    ∃ a ∈ C, ∃ b ∈ N a, ∃ c ∈ N a, c ∈ N b := by
  classical
  by_contra! no
  have dis (x) (hx : x ∈ C) (y) (hy : y ∈ N x) : Disjoint (N x) (N y) :=
    disjoint_left.mpr fun _ h => no x hx y hy _ h
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < C.card by omega)
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (N a).card by rw [reg a ha]; decide)
  have bc := sub a hb
  have dab := dis a ha b hb
  have un : N a ∪ N b ⊆ C := union_subset (sub a) (sub b)
  have rem : (C \ (N a ∪ N b)).card = 1 := by
    rw [card_sdiff_of_subset un,card_union_of_disjoint dab,reg a ha,reg b bc,size]
  obtain ⟨z,hz⟩ := card_eq_one.mp rem
  have h := mem_sdiff.mp (show z ∈ C \ (N a ∪ N b) by simp [hz])
  have cover : N z ⊆ N a ∪ N b := by
    intro w hw
    by_contra hn
    have eq : w ∈ C \ (N a ∪ N b) := mem_sdiff.mpr ⟨sub z hw,hn⟩
    rw [hz,mem_singleton] at eq
    exact irr z (eq ▸ hw)
  have nz := reg z h.1
  have hit (x y) (hx : x ∈ C) (hy : y ∈ C) (hxy : y ∈ N x)
      (miss : z ∉ N x) (cov : N z ⊆ N x ∪ N y) : (N z ∩ N y).card ≤ 1 := by
    obtain ⟨p,hp,hpx⟩ : ∃ p ∈ N z, p ∈ N x := by
      by_contra! bad
      have ss : N z ⊆ N y := fun p hp => (mem_union.mp (cov hp)).resolve_left (bad p hp)
      have eq := eq_of_subset_of_card_le ss (by rw [reg y hy,nz])
      have m : x ∈ N z := eq.symm ▸ sym x hx y hxy
      exact miss (sym z h.1 x m)
    have pd := dis x hx p hpx
    have pz := dis z h.1 p hp
    have big : (N x ∪ N p).card = 20 := by
      rw [card_union_of_disjoint pd,reg x hx,reg p (sub x hpx)]
    have small : N z ∩ N y ⊆ C \ (N x ∪ N p) := by
      intro q hq
      obtain ⟨qz,qy⟩ := mem_inter.mp hq
      exact mem_sdiff.mpr ⟨sub z qz,fun bad =>
        (mem_union.mp bad).elim (fun qx => disjoint_left.mp (dis x hx y hxy) qx qy)
          (fun qp => disjoint_left.mp pz qz qp)⟩
    apply (card_le_card small).trans
    rw [card_sdiff_of_subset (union_subset (sub x) (sub p)),big,size]
  have l := hit a b ha bc hb (fun hz' => h.2 (mem_union_left _ hz')) cover
  have r := hit b a bc ha (sym a ha b hb) (fun hz' => h.2 (mem_union_right _ hz'))
    (by rw [union_comm]; exact cover)
  have bound := card_union_le (N z ∩ N a) (N z ∩ N b)
  rw [← inter_union_distrib_left,inter_eq_left.mpr cover] at bound
  omega
end Seed136Frame

-- Seed136Triple

namespace Seed136Frame

/- Three mutually orthogonal roots extract an integral direction directly
from the component weight. No root lattice classification is needed. -/
theorem triple_direction
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
    (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (v w : EuclideanSpace ℝ (Fin 157))
    (hw : w ∈ V) (hu : ∀ x, u x ∈ V)
    (hww : inner ℝ w w = 7/4) (hwv : inner ℝ w v = 7/2)
    (hwu : ∀ x, ∃ k : ℤ, 2 * inner ℝ w (u x) = (k : ℝ))
    (hpair : ∀ x y, ∃ k : ℤ, inner ℝ (u x) (u y) = (k : ℝ))
    (a b c : Fin 157)
    (haa : inner ℝ (u a) (u a) = 2)
    (hbb : inner ℝ (u b) (u b) = 2)
    (hcc : inner ℝ (u c) (u c) = 2)
    (hva : inner ℝ v (u a) = 2)
    (hvb : inner ℝ v (u b) = 2)
    (hvc : inner ℝ v (u c) = 2)
    (hwa : inner ℝ w (u a) = 1)
    (hwb : inner ℝ w (u b) = 1)
    (hwc : inner ℝ w (u c) = 1)
    (hab : inner ℝ (u a) (u b) = 0)
    (hac : inner ℝ (u a) (u c) = 0)
    (hbc : inner ℝ (u b) (u c) = 0) :
    ∃ t ∈ V, inner ℝ t t = 1 ∧ inner ℝ t v = 1 ∧
      ∀ x, ∃ k : ℤ, inner ℝ t (u x) = (k : ℝ) := by
  let t := (2 : ℝ) • w - u a - u b - u c
  have ht : t ∈ V := V.sub_mem (V.sub_mem (V.sub_mem (V.smul_mem _ hw) (hu a)) (hu b)) (hu c)
  have ip : ∀ y, inner ℝ t y =
      2 * inner ℝ w y - inner ℝ (u a) y - inner ℝ (u b) y - inner ℝ (u c) y := by
    intro y
    simp only [t,inner_sub_left,real_inner_smul_left]
  refine ⟨t, ht, ?_, ?_, ?_⟩
  · rw [ip, ← real_inner_comm w t, ← real_inner_comm (u a) t, ← real_inner_comm (u b) t,
        ← real_inner_comm (u c) t, ip, ip, ip, ip]
    rw [← real_inner_comm (u a) w, ← real_inner_comm (u b) w, ← real_inner_comm (u c) w,
        ← real_inner_comm (u b) (u a), ← real_inner_comm (u c) (u a), ← real_inner_comm (u c) (u b)]
    rw [hww,hwa,hwb,hwc,haa,hbb,hcc,hab,hac,hbc]
    norm_num
  · rw [ip,← real_inner_comm (u a) v,← real_inner_comm (u b) v,← real_inner_comm (u c) v]
    norm_num [hwv,hva,hvb,hvc]
  · intro x
    obtain ⟨k,hk⟩ := hwu x
    obtain ⟨i,hi⟩ := hpair a x
    obtain ⟨j,hj⟩ := hpair b x
    obtain ⟨l,hl⟩ := hpair c x
    exact ⟨k-i-j-l, by rw [ip,hk,hi,hj,hl]; push_cast; rfl⟩

end Seed136Frame

-- Seed136Frame
/- Adapted from the Left to Solve R3 reduction (PR 101570).
   https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/reductions/Erdos723.erdos_723.variants.eq_12.R1.H1.R1.H1.R1.H1.R3.lean
   Standalone check with the original (∀ S : Finset (Finset (Fin 157)), S.card = 136 →
    (∀ b ∈ S, b.card = 13) →
    (∀ b ∈ S, ∀ c ∈ S, b ≠ c → ∃! x, x ∈ b ∧ x ∈ c) →
    (∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12) →
    ∃ T : Finset (Finset (Fin 157)), S ⊆ T ∧ T.card = 137 ∧
      (∀ b ∈ T, b.card = 13) ∧ ∀ b ∈ T, ∀ c ∈ T, b ≠ c → ∃! x, x ∈ b ∧ x ∈ c) definition and dimension-independent
   helpers. The new seed has deficiency 21 and the frame uses 148 = 136+12. -/
namespace Seed136Frame
open Finset
open scoped BigOperators
/- Extend every 136-block seed avoiding degree twelve to 137 blocks while retaining every old block. -/


section Incidence

lemma card_inter_one_of_existsUnique {S : Finset (Finset (Fin 157))}
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → ∃! x, x ∈ b ∧ x ∈ c)
    {b c : Finset (Fin 157)} (hb : b ∈ S) (hc : c ∈ S) (hbc : b ≠ c) :
    (b ∩ c).card = 1 := by
  apply Finset.card_eq_one_iff_existsUnique.mpr
  simpa using hmeet b hb c hc hbc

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

lemma sum_delta_eq (S : Finset (Finset (Fin 157))) (hcard : S.card = 136)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1) :
    ∑ x : Fin 157, (13 - (S.filter (x ∈ ·)).card) = 273 := by
  have hsum := sum_deg_eq S hsize
  rw [hcard] at hsum
  have hle : ∀ x : Fin 157, (S.filter (x ∈ ·)).card ≤ 13 := deg_le_13 S hsize hmeet
  have hadd : (∑ x : Fin 157, (13 - (S.filter (x ∈ ·)).card)) +
      ∑ x : Fin 157, (S.filter (x ∈ ·)).card = ∑ _x : Fin 157, 13 := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ => Nat.sub_add_cancel (hle x)
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hadd
  omega

lemma sum_delta_sq_eq (S : Finset (Finset (Fin 157))) (hcard : S.card = 136)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1) :
    ∑ x : Fin 157, (13 - (S.filter (x ∈ ·)).card) ^ 2 = 693 := by
  have h1 : (∑ x : Fin 157, ((S.filter (x ∈ ·)).card : ℤ)) = 13 * 136 := by
    exact_mod_cast (hcard ▸ sum_deg_eq S hsize)
  have h2 : (∑ x : Fin 157, ((S.filter (x ∈ ·)).card : ℤ) *
      (((S.filter (x ∈ ·)).card : ℤ) - 1)) = 136 * 135 := by
    have hn := sum_deg_mul_pred_eq S hmeet
    rw [hcard] at hn
    have hcast : ∀ x : Fin 157, (((S.filter (x ∈ ·)).card * ((S.filter (x ∈ ·)).card - 1) : ℕ) : ℤ) =
        ((S.filter (x ∈ ·)).card : ℤ) * (((S.filter (x ∈ ·)).card : ℤ) - 1) := by
      intro x
      cases h : (S.filter (x ∈ ·)).card with
      | zero => simp
      | succ k => push_cast; ring
    have hz : (∑ x : Fin 157, (((S.filter (x ∈ ·)).card * ((S.filter (x ∈ ·)).card - 1) : ℕ) : ℤ)) =
        ((136 * 135 : ℕ) : ℤ) := by exact_mod_cast hn
    simp_rw [hcast] at hz
    simpa using hz
  have hsq : (∑ x : Fin 157, ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) ^ 2) = 693 := by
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

lemma sum_delta_excess_eq (S : Finset (Finset (Fin 157))) (hcard : S.card = 136)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1) :
    ∑ x : Fin 157, ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) *
      (((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) - 2) = 147 := by
  have h1 : (∑ x : Fin 157, ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ)) = 273 := by
    exact_mod_cast sum_delta_eq S hcard hsize hmeet
  have h2 : (∑ x : Fin 157, ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) ^ 2) = 693 := by
    exact_mod_cast sum_delta_sq_eq S hcard hsize hmeet
  have hterm : ∀ x : Fin 157,
      ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) * (((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) - 2) =
      ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) ^ 2 -
        2 * ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) := fun _ => by ring
  simp_rw [hterm, sum_sub_distrib, ← mul_sum]
  linarith

lemma hole_delta_sum (S : Finset (Finset (Fin 157))) (hcard : S.card = 136)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1) (x : Fin 157) :
    ∑ y ∈ univ.filter (fun y : Fin 157 => y ≠ x ∧ ∀ L ∈ S, x ∈ L → y ∉ L),
        (13 - (S.filter (y ∈ ·)).card) =
      (13 - (S.filter (x ∈ ·)).card) * (33 - (13 - (S.filter (x ∈ ·)).card)) := by
  classical
  let H := univ.filter (fun y : Fin 157 => y ≠ x ∧ ∀ L ∈ S, x ∈ L → y ∉ L)
  let D := S.filter (x ∈ ·)
  let Bbar := S.filter (x ∉ ·)
  have hBbar : Bbar.card = 136 - D.card := by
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
  -- Arithmetic: sum + (13 - D) * (136 - D) = 156 * (13 - D)
  have hgoal : (∑ y ∈ H, (13 - (S.filter (y ∈ ·)).card)) + (13 - D.card) * (136 - D.card) =
      (13 - D.card) * (33 - (13 - D.card)) + (13 - D.card) * (136 - D.card) := by
    rw [hadd]
    zify [hDle, show D.card ≤ 136 by omega, show 13 - D.card ≤ 33 by omega]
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

lemma delta_le_9 (S : Finset (Finset (Fin 157))) (hcard : S.card = 136)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (hno12 : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12) (x : Fin 157) :
    13 - (S.filter (x ∈ ·)).card ≤ 9 := by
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
  have h2 : 13 - (S.filter (x ∈ ·)).card ≤ 33 := by omega
  zify [h2] at hlb
  nlinarith

lemma card_roots_ge_63 (S : Finset (Finset (Fin 157))) (hcard : S.card = 136)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (hno12 : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12) :
    63 ≤ (univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)).card := by
  let R := univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)
  let X := univ.filter (fun x : Fin 157 => 3 ≤ 13 - (S.filter (x ∈ ·)).card)
  have hsum1 : 2 * (R.card : ℤ) + ∑ x ∈ X, ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) = 273 := by
    have htot : (∑ x : Fin 157, ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ)) = 273 := by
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
      (((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) - 2) = 147 := by
    have htot := sum_delta_excess_eq S hcard hsize hmeet
    rw [← htot, ← sum_subset (subset_univ X)]
    intro x _ hxX
    have hle := deg_le_13 S hsize hmeet x
    have hne12 := hno12 x
    simp only [X, mem_filter, mem_univ, true_and, not_le] at hxX
    have h02 : 13 - (S.filter (x ∈ ·)).card = 0 ∨ 13 - (S.filter (x ∈ ·)).card = 2 := by omega
    rcases h02 with h | h <;> simp [h]
  have hdiff : 0 ≤ ∑ x ∈ X, ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) *
      (((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) - 3) := by
    apply sum_nonneg
    intro x hx
    have hge : 3 ≤ 13 - (S.filter (x ∈ ·)).card := (mem_filter.mp hx).2
    apply mul_nonneg <;> omega
  have hrel : ∑ x ∈ X, ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) *
      (((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) - 3) =
      147 - ∑ x ∈ X, ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) := by
    rw [← hsumW, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  change 63 ≤ R.card
  omega

lemma root_deg_ge_10 (S : Finset (Finset (Fin 157))) (hcard : S.card = 136)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (hno12 : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12)
    {r : Fin 157} (hr : (S.filter (r ∈ ·)).card = 11) :
    10 ≤ (univ.filter (fun s : Fin 157 => (S.filter (s ∈ ·)).card = 11 ∧ s ≠ r ∧
      ∀ L ∈ S, r ∈ L → s ∉ L)).card := by
  let H := univ.filter (fun y : Fin 157 => y ≠ r ∧ ∀ L ∈ S, r ∈ L → y ∉ L)
  let HR := H.filter (fun y => (S.filter (y ∈ ·)).card = 11)
  let HX := H.filter (fun y => (S.filter (y ∈ ·)).card ≠ 11)
  have hsum := hole_delta_sum S hcard hsize hmeet r
  have hHcard := holes_card S hsize hmeet r
  rw [hr] at hsum hHcard
  change ∑ y ∈ H, (13 - (S.filter (y ∈ ·)).card) = (13 - 11) * (33 - (13 - 11)) at hsum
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

lemma exists_frame_136 (S : Finset (Finset (Fin 157))) (hcard : S.card = 136)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1) :
    ∃ (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
      (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
      (v0 : EuclideanSpace ℝ (Fin 157)),
      Module.finrank ℝ V = 21 ∧
      (∀ x, u x ∈ V) ∧
      v0 ∈ V ∧
      (∀ x, inner ℝ (u x) (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ)) ∧
      (∀ x y, x ≠ y → inner ℝ (u x) (u y) =
        if (∀ L ∈ S, x ∈ L → y ∉ L) then 1 else 0) ∧
      (∀ L ∈ S, ∑ x ∈ L, u x = v0) ∧
      (∑ x : Fin 157, u x = (13 : ℝ) • v0) ∧
      (∀ x, inner ℝ v0 (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ)) ∧
      inner ℝ v0 v0 = 21 ∧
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
  have hsum_r_block : ∀ L ∈ S, ∑ p ∈ L, r p = 148 := by
    intro L hL
    have hr_sum : ∑ p ∈ L, (S.filter (p ∈ ·)).card = 148 := by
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
    have hcast : ((∑ p ∈ L, (S.filter (p ∈ ·)).card : ℕ) : ℝ) = 148 := by exact_mod_cast hr_sum
    simpa [r] using hcast
  have hsum_r_L : ∀ L ∈ S, ∑ p ∈ L, r p = 148 := hsum_r_block
  -- Surjectivity of A gives finrank ℝ V = 21
  have hA_surj : Function.Surjective A := by
    intro b
    let sB : ℝ := ∑ L : {L // L ∈ S}, b L
    let w : EuclideanSpace ℝ (Fin 157) :=
      WithLp.toLp 2 (fun p : Fin 157 =>
        (1 / 12 : ℝ) * (∑ L : {L // L ∈ S}, if p ∈ L.1 then b L else 0) -
          (1 / 1776 : ℝ) * sB * r p)
    refine ⟨w, ?_⟩
    ext ⟨L, hL⟩
    change ∑ p ∈ L, ((1 / 12 : ℝ) * (∑ M : {M // M ∈ S}, if p ∈ M.1 then b M else 0) -
      (1 / 1776 : ℝ) * sB * r p) = b ⟨L, hL⟩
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
  have hfinrank_V : Module.finrank ℝ V = 21 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker A
    have hrange : LinearMap.range A = ⊤ := LinearMap.range_eq_top.mpr hA_surj
    have htop : Module.finrank ℝ (LinearMap.range A) = 136 := by
      rw [hrange, finrank_top, Module.finrank_pi, Fintype.card_coe, hcard]
    have hdom : Module.finrank ℝ (EuclideanSpace ℝ (Fin 157)) = 157 := by
      rw [finrank_euclideanSpace_fin]
    have hker : Module.finrank ℝ (LinearMap.ker A) = Module.finrank ℝ V := rfl
    omega
  -- Construct y0 = 1 - (13/148) r in V
  let y0 : EuclideanSpace ℝ (Fin 157) := WithLp.toLp 2 (fun p => 1 - (13 / 148 : ℝ) * r p)
  have hy0_V : y0 ∈ V := by
    change A y0 = 0
    ext ⟨L, hL⟩
    change ∑ p ∈ L, (1 - (13 / 148 : ℝ) * r p) = 0
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hsize L hL, ← mul_sum, hsum_r_L L hL]
    norm_num
  have hsum_r : ∑ p : Fin 157, r p = 13 * 136 := by
    have h := sum_deg_eq S hsize; rw [hcard] at h
    have hcast : ((∑ p : Fin 157, (S.filter (p ∈ ·)).card : ℕ) : ℝ) = ((13 * 136 : ℕ) : ℝ) := by
      exact_mod_cast h
    simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_ofNat] at hcast
    exact hcast
  have hsum_r_sq : ∑ p : Fin 157, r p ^ 2 = 136 * 148 := by
    have h2 := sum_deg_mul_pred_eq S hmeet; rw [hcard] at h2
    have hz1 : (∑ p : Fin 157, r p) = 13 * 136 := hsum_r
    have hz2 : ∑ p : Fin 157, r p * (r p - 1) = 136 * 135 := by
      have hcast : ∀ p : Fin 157, (((S.filter (p ∈ ·)).card * ((S.filter (p ∈ ·)).card - 1) : ℕ) : ℝ) =
          r p * (r p - 1) := by
        intro p; simp only [r]
        cases h : (S.filter (p ∈ ·)).card with
        | zero => simp
        | succ k => push_cast; ring
      have hr2 : (∑ p : Fin 157, (((S.filter (p ∈ ·)).card * ((S.filter (p ∈ ·)).card - 1) : ℕ) : ℝ)) =
          ((136 * 135 : ℕ) : ℝ) := by exact_mod_cast h2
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
  have hy0_sq : inner ℝ y0 y0 = 37296 / 21904 := by
    rw [hinner_eq]
    have hexp : ∀ p : Fin 157, y0.ofLp p * y0.ofLp p =
        1 - (26 / 148 : ℝ) * r p + (169 / 21904 : ℝ) * r p ^ 2 := fun p => by
      simp only [y0]; ring
    simp_rw [hexp, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, hsum_r, hsum_r_sq]
    norm_num
  -- Explicit orthogonal projection Pi onto V = ker A
  let Pi : EuclideanSpace ℝ (Fin 157) → EuclideanSpace ℝ (Fin 157) := fun w =>
    WithLp.toLp 2 (fun p : Fin 157 =>
      w.ofLp p - (1 / 12 : ℝ) * (∑ L ∈ S, if p ∈ L then (∑ q ∈ L, w.ofLp q) else 0) +
        (1 / 1776 : ℝ) * (∑ q : Fin 157, r q * w.ofLp q) * r p)
  have hPi_V : ∀ w, Pi w ∈ V := by
    intro w
    change A (Pi w) = 0
    ext ⟨L, hL⟩
    change ∑ p ∈ L, (w.ofLp p - (1 / 12 : ℝ) * (∑ M ∈ S, if p ∈ M then (∑ q ∈ M, w.ofLp q) else 0) +
      (1 / 1776 : ℝ) * (∑ q : Fin 157, r q * w.ofLp q) * r p) = 0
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
      (1 / 1776 : ℝ) * (∑ q : Fin 157, r q * w.ofLp q) * r p = w.ofLp p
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
        (1 / 1776 : ℝ) * (∑ q : Fin 157, r q * v.ofLp q) * (∑ p : Fin 157, r p * w.ofLp p) := by
      have hexp : ∀ p : Fin 157, (Pi v).ofLp p * w.ofLp p =
          v.ofLp p * w.ofLp p -
          (1 / 12 : ℝ) * ((∑ L ∈ S, if p ∈ L then (∑ q ∈ L, v.ofLp q) else 0) * w.ofLp p) +
          (1 / 1776 : ℝ) * (∑ q : Fin 157, r q * v.ofLp q) * (r p * w.ofLp p) := fun p => by
        simp only [Pi]; ring
      simp_rw [hexp, sum_add_distrib, sum_sub_distrib, ← mul_sum, hblock]
    have hrhs : ∑ p : Fin 157, v.ofLp p * (Pi w).ofLp p =
        (∑ p : Fin 157, v.ofLp p * w.ofLp p) -
        (1 / 12 : ℝ) * (∑ L ∈ S, (∑ q ∈ L, w.ofLp q) * (∑ p ∈ L, v.ofLp p)) +
        (1 / 1776 : ℝ) * (∑ q : Fin 157, r q * w.ofLp q) * (∑ p : Fin 157, r p * v.ofLp p) := by
      have hexp : ∀ p : Fin 157, v.ofLp p * (Pi w).ofLp p =
          v.ofLp p * w.ofLp p -
          (1 / 12 : ℝ) * ((∑ L ∈ S, if p ∈ L then (∑ q ∈ L, w.ofLp q) else 0) * v.ofLp p) +
          (1 / 1776 : ℝ) * (∑ q : Fin 157, r q * w.ofLp q) * (r p * v.ofLp p) := fun p => by
        simp only [Pi]; ring
      simp_rw [hexp, sum_add_distrib, sum_sub_distrib, ← mul_sum, hblock]
    rw [hlhs, hrhs]
    have hcomm : ∑ L ∈ S, (∑ q ∈ L, v.ofLp q) * (∑ p ∈ L, w.ofLp p) =
        ∑ L ∈ S, (∑ q ∈ L, w.ofLp q) * (∑ p ∈ L, v.ofLp p) :=
      sum_congr rfl fun _ _ => mul_comm _ _
    rw [hcomm]
    ring
  -- Define yhat = (148 / sqrt 37296) • y0, v0 = sqrt 21 • yhat, Pi_perp, u x
  let c_y : ℝ := 148 / Real.sqrt 37296
  let yhat : EuclideanSpace ℝ (Fin 157) := c_y • y0
  have hyhat_V : yhat ∈ V := V.smul_mem c_y hy0_V
  have hyhat_sq : inner ℝ yhat yhat = 1 := by
    rw [inner_smul_left, inner_smul_right, hy0_sq]
    simp only [c_y, conj_trivial]
    have h38 : Real.sqrt 37296 ^ 2 = 37296 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt 37296 ≠ 0 := by positivity
    field_simp
    nlinarith [h38]
  let v0 : EuclideanSpace ℝ (Fin 157) := Real.sqrt 21 • yhat
  have hv0_V : v0 ∈ V := V.smul_mem _ hyhat_V
  have hv0_sq : inner ℝ v0 v0 = 21 := by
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
    Real.sqrt 12 • Pi_perp (eb x) + (delta x / Real.sqrt 21) • yhat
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
        12 * inner ℝ (Pi_perp (eb x)) (Pi_perp (eb y)) + (delta x * delta y) / 21 := by
      simp only [u, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        conj_trivial, ho1, ho2, hyhat_sq, mul_zero, add_zero, zero_add, mul_one]
      have h12 : Real.sqrt 12 * Real.sqrt 12 = 12 := Real.mul_self_sqrt (by norm_num)
      have h19 : Real.sqrt 21 * Real.sqrt 21 = 21 := Real.mul_self_sqrt (by norm_num)
      have hne19 : Real.sqrt 21 ≠ 0 := by positivity
      calc Real.sqrt 12 * (Real.sqrt 12 * inner ℝ (Pi_perp (eb x)) (Pi_perp (eb y))) +
            delta y / Real.sqrt 21 * (delta x / Real.sqrt 21)
          = (Real.sqrt 12 * Real.sqrt 12) * inner ℝ (Pi_perp (eb x)) (Pi_perp (eb y)) +
            (delta x * delta y) / (Real.sqrt 21 * Real.sqrt 21) := by ring
        _ = 12 * inner ℝ (Pi_perp (eb x)) (Pi_perp (eb y)) + (delta x * delta y) / 21 := by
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
        (1 / 1776 : ℝ) * r x * r y := by
      rw [hinner_eb]
      change (eb x).ofLp y - (1 / 12 : ℝ) * (∑ L ∈ S, if y ∈ L then (∑ q ∈ L, (eb x).ofLp q) else 0) +
        (1 / 1776 : ℝ) * (∑ q : Fin 157, r q * (eb x).ofLp q) * r y = _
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
    have hyhat_eb : ∀ z, inner ℝ yhat (eb z) = c_y * (1 - (13 / 148 : ℝ) * r z) := fun z => by
      rw [hinner_eb]; rfl
    have hcy_sq : c_y * c_y = 21904 / 37296 := by
      simp only [c_y]
      have h38 : Real.sqrt 37296 * Real.sqrt 37296 = 37296 := Real.mul_self_sqrt (by norm_num)
      have hne : Real.sqrt 37296 ≠ 0 := by positivity
      field_simp
      nlinarith [h38]
    rw [hsplit, hPip_dot, hPi_eb, hyhat_eb x, hyhat_eb y, hdelta_eq x, hdelta_eq y]
    have hprod : c_y * (1 - 13 / 148 * r x) * (c_y * (1 - 13 / 148 * r y)) =
        (c_y * c_y) * ((1 - 13 / 148 * r x) * (1 - 13 / 148 * r y)) := by ring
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
    have hne : Real.sqrt 21 ≠ 0 := by positivity
    field_simp
    ring
  have hsum_L_u : ∀ L ∈ S, ∑ x ∈ L, u x = v0 := by
    intro L hL
    have hsub_zero : inner ℝ ((∑ x ∈ L, u x) - v0) ((∑ x ∈ L, u x) - v0) = 0 := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, hv0_sq]
      have h1 : inner ℝ (∑ x ∈ L, u x) v0 = 21 := by
        rw [sum_inner]
        have hterm : ∀ x ∈ L, inner ℝ (u x) v0 = 13 - r x := fun x _ => by
          rw [real_inner_comm, hv0_u, hdelta_eq]
        rw [sum_congr rfl hterm, sum_sub_distrib, sum_const, nsmul_eq_mul, hsize L hL,
          hsum_r_L L hL]
        norm_num
      have h2 : inner ℝ v0 (∑ x ∈ L, u x) = 21 := by rw [real_inner_comm]; exact h1
      have h3 : inner ℝ (∑ x ∈ L, u x) (∑ x ∈ L, u x) = 21 := by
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
      have hsum_delta : ∑ x : Fin 157, delta x = 273 := by
        have h := sum_delta_eq S hcard hsize hmeet
        have hc : ((∑ x : Fin 157, (13 - (S.filter (x ∈ ·)).card) : ℕ) : ℝ) = ((273 : ℕ) : ℝ) := by
          exact_mod_cast h
        simp only [Nat.cast_sum, Nat.cast_ofNat] at hc
        exact hc
      have h1 : inner ℝ (∑ x : Fin 157, u x) v0 = 273 := by
        rw [sum_inner]
        have ht : ∀ x : Fin 157, inner ℝ (u x) v0 = delta x := fun x => by
          rw [real_inner_comm]; exact hv0_u x
        rw [sum_congr rfl fun x _ => ht x, hsum_delta]
      have h2 : inner ℝ v0 (∑ x : Fin 157, u x) = 273 := by rw [real_inner_comm]; exact h1
      have h3 : inner ℝ (∑ x : Fin 157, u x) (∑ y : Fin 157, u y) = 3549 := by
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
      have h13_1 : inner ℝ (∑ x : Fin 157, u x) ((13 : ℝ) • v0) = 13 * 273 := by
        rw [inner_smul_right, h1]
      have h13_2 : inner ℝ ((13 : ℝ) • v0) (∑ x : Fin 157, u x) = 13 * 273 := by
        rw [inner_smul_left, conj_trivial, h2]
      have h13_v : inner ℝ ((13 : ℝ) • v0) ((13 : ℝ) • v0) = 169 * 21 := by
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
          (inner ℝ z v0 / 21) * delta x := by
      intro z hz x
      have h1 : inner ℝ z (Pi_perp (eb x)) = (Pi_perp z).ofLp x := by
        rw [← hinner_eb (Pi_perp z) x]
        simp only [Pi_perp, inner_sub_right, inner_sub_left, inner_smul_right, inner_smul_left,
          conj_trivial]
        rw [hPi_symm z (eb x), real_inner_comm yhat z]
        ring
      have h2 : inner ℝ z yhat = inner ℝ z v0 / Real.sqrt 21 := by
        simp only [v0, inner_smul_right]
        have hne : Real.sqrt 21 ≠ 0 := by positivity
        field_simp
      simp only [u, inner_add_right, inner_smul_right, h1, h2]
      have h19 : Real.sqrt 21 ^ 2 = 21 := Real.sq_sqrt (by norm_num)
      have hne : Real.sqrt 21 ≠ 0 := by positivity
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
            (Pi_perp z).ofLp x - (13 / 148 : ℝ) * ((Pi_perp z).ofLp x * r x) := fun x => by
          simp only [y0]; ring
        simp_rw [hexp, sum_sub_distrib, ← mul_sum, hr0] at hy0_0
        linarith
      have hterm : ∀ x : Fin 157, (Pi_perp z).ofLp x * delta x =
          13 * (Pi_perp z).ofLp x - (Pi_perp z).ofLp x * r x := fun x => by
        rw [hdelta_eq x]; ring
      simp_rw [hterm, sum_sub_distrib, ← mul_sum, h1_0, hr0]
      norm_num
    have hdelta_sq : ∑ x : Fin 157, delta x * delta x = 693 := by
      have h := sum_delta_sq_eq S hcard hsize hmeet
      have hz : ((∑ x : Fin 157, (13 - (S.filter (x ∈ ·)).card) ^ 2 : ℕ) : ℝ) = ((693 : ℕ) : ℝ) := by
        exact_mod_cast h
      simp only [Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat] at hz
      have hsq : ∀ x : Fin 157, delta x * delta x = delta x ^ 2 := fun x => (sq (delta x)).symm
      simp_rw [hsq]
      exact hz
    have hPip_inner : inner ℝ (Pi_perp w) (Pi_perp w') =
        inner ℝ w w' - inner ℝ w v0 * inner ℝ w' v0 / 21 := by
      have h1 : inner ℝ (Pi_perp w) (Pi_perp w') = inner ℝ (Pi_perp w) (Pi w') := by
        simp only [Pi_perp, inner_sub_right, inner_smul_right, hPip_orth w, mul_zero, sub_zero]
      rw [h1, hPi_fix w' hw']
      simp only [Pi_perp, inner_sub_left, inner_smul_left, conj_trivial, hPi_fix w hw]
      have h2 : ∀ z, inner ℝ yhat z = inner ℝ z v0 / Real.sqrt 21 := fun z => by
        rw [real_inner_comm]
        simp only [v0, inner_smul_right]
        have hne : Real.sqrt 21 ≠ 0 := by positivity
        field_simp
      rw [h2 w, h2 w']
      have h19 : Real.sqrt 21 ^ 2 = 21 := Real.sq_sqrt (by norm_num)
      have hne : Real.sqrt 21 ≠ 0 := by positivity
      field_simp
      rw [h19]; ring
    have hterm : ∀ x : Fin 157, inner ℝ w (u x) * inner ℝ w' (u x) =
        12 * ((Pi_perp w).ofLp x * (Pi_perp w').ofLp x) +
        (Real.sqrt 12 * (inner ℝ w' v0 / 21)) * ((Pi_perp w).ofLp x * delta x) +
        (Real.sqrt 12 * (inner ℝ w v0 / 21)) * ((Pi_perp w').ofLp x * delta x) +
        ((inner ℝ w v0 * inner ℝ w' v0) / 441) * (delta x * delta x) := by
      intro x
      rw [hwu w hw x, hwu w' hw' x]
      have h12 : Real.sqrt 12 ^ 2 = 12 := Real.sq_sqrt (by norm_num)
      calc (Real.sqrt 12 * (Pi_perp w).ofLp x + inner ℝ w v0 / 21 * delta x) *
            (Real.sqrt 12 * (Pi_perp w').ofLp x + inner ℝ w' v0 / 21 * delta x)
          = Real.sqrt 12 ^ 2 * ((Pi_perp w).ofLp x * (Pi_perp w').ofLp x) +
            (Real.sqrt 12 * (inner ℝ w' v0 / 21)) * ((Pi_perp w).ofLp x * delta x) +
            (Real.sqrt 12 * (inner ℝ w v0 / 21)) * ((Pi_perp w').ofLp x * delta x) +
            ((inner ℝ w v0 * inner ℝ w' v0) / 441) * (delta x * delta x) := by ring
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

/- Remaining geometric obligation. A single direction works for every point. -/


theorem extend_of_direction (direction : (∀ (S : Finset (Finset (Fin 157))), S.card = 136 →
    (∀ b ∈ S, b.card = 13) →
    (∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1) →
    (∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12) →
    ∀ (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
      (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
      (v0 : EuclideanSpace ℝ (Fin 157)),
      (Module.finrank ℝ V = 21 ∧
      (∀ x, u x ∈ V) ∧
      v0 ∈ V ∧
      (∀ x, inner ℝ (u x) (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ)) ∧
      (∀ x y, x ≠ y → inner ℝ (u x) (u y) =
        if (∀ L ∈ S, x ∈ L → y ∉ L) then 1 else 0) ∧
      (∀ L ∈ S, ∑ x ∈ L, u x = v0) ∧
      (∑ x : Fin 157, u x = (13 : ℝ) • v0) ∧
      (∀ x, inner ℝ v0 (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ)) ∧
      inner ℝ v0 v0 = 21 ∧
      (∀ w ∈ V, ∀ w' ∈ V,
        ∑ x : Fin 157, inner ℝ w (u x) * inner ℝ w' (u x) =
          12 * inner ℝ w w' + inner ℝ w v0 * inner ℝ w' v0)) →
      ∃ w ∈ V, inner ℝ w w = 1 ∧ inner ℝ w v0 = 1 ∧
        ∀ x : Fin 157, ∃ k : ℤ, inner ℝ w (u x) = (k : ℝ))) : (∀ S : Finset (Finset (Fin 157)), S.card = 136 →
    (∀ b ∈ S, b.card = 13) →
    (∀ b ∈ S, ∀ c ∈ S, b ≠ c → ∃! x, x ∈ b ∧ x ∈ c) →
    (∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12) →
    ∃ T : Finset (Finset (Fin 157)), S ⊆ T ∧ T.card = 137 ∧
      (∀ b ∈ T, b.card = 13) ∧ ∀ b ∈ T, ∀ c ∈ T, b ≠ c → ∃! x, x ∈ b ∧ x ∈ c) := by
  classical
  intro S hc hs hm hn
  have meet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1 :=
    fun _ hb _ hd h => card_inter_one_of_existsUnique hm hb hd h
  obtain ⟨V,u,v,F⟩ := exists_frame_136 S hc hs meet
  obtain ⟨w,hw,h1,h2,hi⟩ := direction S hc hs meet hn V u v F
  obtain ⟨_,_,_,_,_,lines,total,_,_,tight⟩ := F
  obtain ⟨N,size,cross⟩ := new_block_of_unit_int S V u v lines total tight w hw h1 h2 hi
  have fresh : N ∉ S := by
    intro mem
    have bad := cross N mem
    rw [inter_self, size] at bad
    omega
  refine ⟨insert N S, subset_insert _ _, ?_, ?_, ?_⟩
  · rw [card_insert_of_notMem fresh, hc]
  · intro b hb
    rcases mem_insert.mp hb with rfl | hb
    · exact size
    · exact hs b hb
  · intro b hb c hd h
    rcases mem_insert.mp hb with rfl | hbS <;> rcases mem_insert.mp hd with rfl | hdS
    · exact absurd rfl h
    · simpa using card_eq_one_iff_existsUnique.mp (cross c hdS)
    · have eq := cross b hbS
      rw [inter_comm] at eq
      simpa using card_eq_one_iff_existsUnique.mp eq
    · exact hm b hbS c hdS h

end Seed136Frame

-- Seed136Rank
/- Adapted from the R3 two-distance argument (PR 101570).
   The entrywise square of the Gram matrix equals G + 2I. Thus the
   quadratic features alone are independent, saving k dimensions. -/
namespace Seed136Frame
open Finset
lemma two_distance_rank_ge_11
    (R : Finset (Fin 157)) (hR56 : 56 ≤ R.card)
    (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (hdiag : ∀ r ∈ R, inner ℝ (u r) (u r) = 2)
    (hoff : ∀ r ∈ R, ∀ s ∈ R, r ≠ s → inner ℝ (u r) (u s) = 0 ∨ inner ℝ (u r) (u s) = 1) :
    11 ≤ Module.finrank ℝ (Submodule.span ℝ (u '' (R : Set (Fin 157)))) := by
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
  let Idx := {p : Fin k × Fin k // p.1 ≤ p.2}
  let Φ : {r // r ∈ R} → (Idx → ℝ) := fun r p => c r p.val.1 * c r p.val.2
  have hlin_ind : LinearIndependent ℝ Φ := by
    rw [Fintype.linearIndependent_iff]
    intro g hg s
    have vanish (i j : Fin k) : ∑ r, g r * (c r i * c r j) = 0 := by
      have upper (a b : Fin k) (hab : a ≤ b) : ∑ r, g r * (c r a * c r b) = 0 := by
        have hi := congrFun hg (⟨(a,b),hab⟩ : Idx)
        simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Φ] using hi
      rcases le_total i j with h|h
      · exact upper i j h
      · simpa only [mul_comm (c _ j) (c _ i)] using upper j i h
    let v := ∑ r, g r • u r.val
    have eqn (t : {r // r ∈ R}) : inner ℝ v (u t.val) + 2*g t = 0 := by
      have zero : ∑ r, g r * inner ℝ (u r.val) (u t.val) ^ 2 = 0 := by
        simp_rw [← hc_dot, sq, sum_mul_sum, mul_sum]
        rw [sum_comm]
        apply sum_eq_zero
        intro i _
        rw [sum_comm]
        apply sum_eq_zero
        intro j _
        calc
          _ = (∑ r, g r * (c r i * c r j)) * (c t i * c t j) := by
            rw [sum_mul]
            exact sum_congr rfl fun _ _ => by ring
          _ = 0 := by rw [vanish, zero_mul]
      have hsq (r : {r // r ∈ R}) :
          g r * inner ℝ (u r.val) (u t.val) ^ 2 =
          g r * inner ℝ (u r.val) (u t.val) + if r = t then 2*g t else 0 := by
        by_cases hr : r = t
        · subst r
          rw [if_pos rfl, hdiag t.val t.property]
          ring
        · rw [if_neg hr]
          rcases hoff _ r.property _ t.property (fun h => hr (Subtype.ext h)) with h|h <;> simp [h]
      simp_rw [hsq, sum_add_distrib, sum_ite_eq', mem_univ, if_true] at zero
      simpa only [v, sum_inner, real_inner_smul_left] using zero
    have total : inner ℝ v v + 2 * ∑ r, (g r)^2 = 0 := by
      conv => lhs; lhs; rhs; unfold v
      rw [inner_sum, mul_sum, ← sum_add_distrib]
      apply sum_eq_zero
      intro t _
      rw [real_inner_smul_right]
      nlinarith [congrArg (fun x : ℝ => g t * x) (eqn t)]
    have le : (g s)^2 ≤ ∑ r, (g r)^2 :=
      single_le_sum (f := fun r => (g r)^2) (fun _ _ => sq_nonneg _) (mem_univ s)
    nlinarith [real_inner_self_nonneg (x := v)]
  have hle_card : Fintype.card {r // r ∈ R} ≤ Fintype.card Idx := by
    have h := hlin_ind.fintype_card_le_finrank
    rwa [Module.finrank_pi] at h
  have hIdx_card : Fintype.card Idx ≤ 55 := by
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
    change Fintype.card {p : Fin k × Fin k // p.1 ≤ p.2} ≤ 55
    have hk10 : k ≤ 10 := by
      change Module.finrank ℝ (Submodule.span ℝ (u '' (R : Set (Fin 157)))) ≤ 10
      omega
    have hmul : k * (k + 1) ≤ 10 * 11 := Nat.mul_le_mul hk10 (by omega)
    omega
  rw [Fintype.card_coe] at hle_card
  omega

end Seed136Frame

-- Seed136Tree
/- Adapted from the R3 tree classification (Left to Solve PR 101570).
   The same proof works with the lower rank hypothesis relaxed to 11. -/
namespace Seed136Frame
open Finset
open scoped BigOperators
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

lemma simple_root_tree_props {k : ℕ} (hk : 11 ≤ k)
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

lemma tree_case_D_short_arms {k : ℕ} (hk : 11 ≤ k)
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
    -- Rule out a2 = 2 (Ẽ₈, using k ≥ 11 => a3 ≥ 7 ≥ 5)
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

lemma tree_case_D_embedding {k : ℕ} (hk : 11 ≤ k)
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

lemma tree_case_A_embedding {k : ℕ} (hk : 11 ≤ k)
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
        -- Some neighbor of z0 exists since k ≥ 11 and G is connected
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

lemma tree_classification_AD {k : ℕ} (hk : 11 ≤ k)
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

end Seed136Frame

-- Seed136Graph

/- Adapted from the root graph, unsigned edge model and assembly in
   https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/reductions/Erdos723.erdos_723.variants.eq_12.R1.H1.R1.H1.R1.H1.R3.lean
   Seed136Tree is the rank-11 variant of the simple basis and tree classification section. -/
namespace Seed136Frame
open Finset
open scoped BigOperators

section RootGraphAndRank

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
section UnsignedEdgeModel

lemma root_system_unsigned_edge_model
    (R : Finset (Fin 157)) (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (hdiag : ∀ r ∈ R, inner ℝ (u r) (u r) = 2)
    (hoff : ∀ r ∈ R, ∀ s ∈ R, r ≠ s → inner ℝ (u r) (u s) = 0 ∨ inner ℝ (u r) (u s) = 1)
    (hconn : ∀ A B : Finset (Fin 157), A ∪ B = R → Disjoint A B →
      (∀ a ∈ A, ∀ b ∈ B, inner ℝ (u a) (u b) = 0) → A.Nonempty → B.Nonempty → False)
    (hrank_lo : 11 ≤ Module.finrank ℝ (Submodule.span ℝ (u '' (R : Set (Fin 157)))))
    (hrank_hi : Module.finrank ℝ (Submodule.span ℝ (u '' (R : Set (Fin 157)))) ≤ 21)
    (hdeg12 : ∀ r ∈ R, 10 ≤ (R.filter (fun s => inner ℝ (u r) (u s) = 1)).card)
    (hcommon4 : ∀ r ∈ R, ∀ s ∈ R, r ≠ s → inner ℝ (u r) (u s) = 0 →
      (R.filter (fun t => inner ℝ (u r) (u t) = 1 ∧ inner ℝ (u s) (u t) = 1)).card ≤ 4) :
    ∃ (m0 : ℕ) (_ : m0 ≤ 22) (a b : {r // r ∈ R} → Fin m0),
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
  have hm21 : m ≤ 22 := by omega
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
    have h12 := hdeg12 r1.1 r1.2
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
  have hm0_le : m0 ≤ 22 := by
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
theorem connected_model
    (S : Finset (Finset (Fin 157))) (hcard : S.card = 136)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (hdeg12 : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
    (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (v0 : EuclideanSpace ℝ (Fin 157))
    (hdimV : Module.finrank ℝ V = 21)
    (huV : ∀ x, u x ∈ V)
    (hdiag : ∀ x, inner ℝ (u x) (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (hoff : ∀ x y, x ≠ y → inner ℝ (u x) (u y) = if (∀ L ∈ S, x ∈ L → y ∉ L) then 1 else 0)
    (hv0_u : ∀ x, inner ℝ v0 (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (htight : ∀ w ∈ V, ∀ w' ∈ V,
      ∑ x : Fin 157, inner ℝ w (u x) * inner ℝ w' (u x) =
        12 * inner ℝ w w' + inner ℝ w v0 * inner ℝ w' v0)
    (hR_conn : ∀ A B : Finset (Fin 157),
       A ∪ B = univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11) → Disjoint A B →
       (∀ x ∈ A, ∀ y ∈ B, inner ℝ (u x) (u y) = 0) → A.Nonempty → B.Nonempty → False)
    : let R := univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)
      ∃ (m : ℕ) (_ : m ≤ 22) (a b : {r // r ∈ R} → Fin m) (G : SimpleGraph (Fin m)),
        (∀ r, a r ≠ b r) ∧
        (∀ r s, r ≠ s → ({a r, b r} : Finset (Fin m)) ≠ {a s, b s}) ∧
        (∀ i, ∃ r, i = a r ∨ i = b r) ∧
        (∀ r s : {r // r ∈ R}, inner ℝ (u r.1) (u s.1) = ∑ i : Fin m,
          (if i = a r ∨ i = b r then (1 : ℝ) else 0) *
          (if i = a s ∨ i = b s then (1 : ℝ) else 0)) ∧
        (∀ x y, G.Adj x y ↔ ∃ r, (a r = x ∧ b r = y) ∨ (a r = y ∧ b r = x)) ∧
        G.Connected := by
    classical
    let R : Finset (Fin 157) := univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)
    have hR63 : 63 ≤ R.card := card_roots_ge_63 S hcard hsize hmeet hdeg12
    have hRne : R.Nonempty := card_pos.mp (by omega)
    have hR_diag : ∀ r ∈ R, inner ℝ (u r) (u r) = 2 := fun r hr => by
      rw [hdiag r, (mem_filter.mp hr).2]; norm_num
    have hR_off : ∀ r ∈ R, ∀ s ∈ R, r ≠ s → inner ℝ (u r) (u s) = 0 ∨ inner ℝ (u r) (u s) = 1 := by
      intro r _ s _ hrs
      rw [hoff r s hrs]; split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl
    have hrank_lo : 11 ≤ Module.finrank ℝ (Submodule.span ℝ (u '' (R : Set (Fin 157)))) :=
      two_distance_rank_ge_11 R (by omega) u hR_diag hR_off
    have hrank_hi : Module.finrank ℝ (Submodule.span ℝ (u '' (R : Set (Fin 157)))) ≤ 21 := by
      have hle : Submodule.span ℝ (u '' (R : Set (Fin 157))) ≤ V :=
        Submodule.span_le.mpr (by rintro _ ⟨x, _, rfl⟩; exact huV x)
      have := Submodule.finrank_mono hle; omega
    have hdeg12 : ∀ r ∈ R, 10 ≤ (R.filter (fun s => inner ℝ (u r) (u s) = 1)).card := by
      intro r hr
      have h12 := root_deg_ge_10 S hcard hsize hmeet hdeg12 (mem_filter.mp hr).2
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
      rw [heq]; exact h12
    have hcommon4 : ∀ r ∈ R, ∀ s ∈ R, r ≠ s → inner ℝ (u r) (u s) = 0 →
        (R.filter (fun t => inner ℝ (u r) (u t) = 1 ∧ inner ℝ (u s) (u t) = 1)).card ≤ 4 :=
      fun r hr s hs _ h0 =>
        card_common_holes_roots S V u v0 huV hdiag hoff hv0_u htight r s
          (mem_filter.mp hr).2 (mem_filter.mp hs).2 h0
    obtain ⟨m0, hm0_le, a, b, hab, hdist, hactive, hgram⟩ :=
      root_system_unsigned_edge_model R u hR_diag hR_off hR_conn hrank_lo hrank_hi hdeg12 hcommon4
    let G : SimpleGraph (Fin m0) :=
      { Adj := fun x y => ∃ r : {r // r ∈ R}, (a r = x ∧ b r = y) ∨ (a r = y ∧ b r = x)
        symm := ⟨fun x y ⟨r, h⟩ => ⟨r, h.symm⟩⟩
        loopless := ⟨fun x ⟨r, h⟩ => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact hab r (h1.trans h2.symm)⟩ }
    have hG : ∀ x y, G.Adj x y ↔ ∃ r : {r // r ∈ R}, (a r = x ∧ b r = y) ∨ (a r = y ∧ b r = x) :=
      fun _ _ => Iff.rfl
    have hG_conn : G.Connected := edge_model_connected R hRne u hR_conn a b hactive hgram G hG
    exact ⟨m0, hm0_le, a, b, G, hab, hdist, hactive, hgram, hG, hG_conn⟩

end Seed136Frame

-- Seed136Projection
namespace Seed136Frame
open Finset

lemma high_mass (S : Finset (Finset (Fin 157))) (hc : S.card = 136)
    (hs : ∀ b ∈ S, b.card = 13)
    (hm : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (hn : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12) (x : Fin 157) :
    let d := fun y : Fin 157 => 13 - (S.filter (y ∈ ·)).card
    (∑ y, if d y ≤ 2 then 0 else d y) + 6*(12*d x) ≤ 273+2*(d x*(33-d x)) := by
  intro d
  let H := univ.filter (fun y : Fin 157 => y ≠ x ∧ ∀ L ∈ S, x ∈ L → y ∉ L)
  have he : ∀ y : Fin 157, (if d y ≤ 2 then 0 else d y) + (if y ∈ H then 6 else 0)
      ≤ d y + (if y ∈ H then 2*d y else 0) := by
    intro y
    by_cases hy : y ∈ H
    · have h : 2 ≤ d y := hole_delta_ge_two S hs hm hn hy
      rw [if_pos hy, if_pos hy]
      split <;> omega
    · rw [if_neg hy, if_neg hy]
      split <;> omega
  have h := sum_le_sum (s := univ) fun y _ => he y
  have hu : univ.filter (fun y => y ∈ H) = H := by ext; simp
  have size : H.card = 12*d x := holes_card S hs hm x
  have mass : ∑ y ∈ H, d y = d x*(33-d x) := hole_delta_sum S hc hs hm x
  have total : ∑ y, d y = 273 := sum_delta_eq S hc hs hm
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter, hu, sum_const,
      smul_eq_mul, size, total, ← mul_sum, mass] at h
  omega

theorem residual_bound {ι : Type} [Fintype ι] (d : ι → ℕ) (z : ι → ℝ) (h : ℝ)
    (rangeD : ∀ i, d i ≤ 9 ∧ d i ≠ 1)
    (high : ∀ x, (∑ y, if d y ≤ 2 then 0 else d y) + 6*(12*d x) ≤ 273+2*(d x*(33-d x)))
    (zero : ∀ i, d i ≤ 2 → z i = 0)
    (budget : ∑ i, (d i : ℝ) * (d i - 2 : ℝ) = 147)
    (mass : ∑ i, z i = 13*h)
    (moment : ∑ i, (d i : ℝ) * z i = 33*h)
    (tight : ∑ i, z i ^ 2 = 12*h+h^2) : 5*h < 9 := by
  by_contra! bad
  let w := fun (a b : ℝ) i => if d i ≤ 2 then 0 else a-b*d i
  have cs (a b : ℝ) : ((13*a-33*b)*h)^2 ≤ (∑ i, w a b i ^ 2)*(12*h+h^2) := by
    have eq : ∀ i, w a b i * z i = a*z i - b*(d i*z i) := by
      intro i
      unfold w
      split
      · rename_i low; rw [zero i low]; ring
      · ring
    have t := sum_mul_sq_le_sq_mul_sq univ (w a b) z
    simp_rw [eq] at t
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum, mass, moment, tight] at t
    rw [show (13*a-33*b)*h = a*(13*h)-b*(33*h) by ring]
    exact t
  have finish (a b cap : ℝ) (bound : ∑ i, w a b i ^ 2 ≤ cap)
      (gap : 69*cap < 9*(13*a-33*b)^2) (nn : 0 ≤ cap) : False := by
    have hpos : 0 < h := by linarith
    have u := (cs a b).trans (mul_le_mul_of_nonneg_right bound (by positivity))
    have t := mul_lt_mul_of_pos_right gap (sq_pos_of_pos hpos)
    nlinarith only [t,u,mul_nonneg (mul_nonneg nn hpos.le) (sub_nonneg.mpr bad)]
  by_cases low : ∀ i, d i ≤ 7
  · apply finish 39 10 (55/2*147) _ (by norm_num) (by norm_num)
    rw [← budget, mul_sum]
    apply sum_le_sum
    intro i _
    have := low i
    have := (rangeD i).2
    unfold w
    interval_cases d i <;> norm_num at *
  let f := fun i => if d i ≤ 2 then 0 else d i
  have big (m : ℕ) (c : ℝ) (bound : ∑ i, f i ≤ m)
      (gap : 69*(c*m) < 9*(13*5-33*1:ℝ)^2) (nn : 0 ≤ c)
      (point : ∀ i, w 5 1 i ^ 2 ≤ c*(f i : ℝ)) : False := by
    apply finish 5 1 (c*m) _ gap (by positivity)
    apply le_trans (sum_le_sum (s := univ) fun i _ => point i)
    rw [← mul_sum, ← Nat.cast_sum]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast bound) nn
  by_cases nine : ∃ i, d i = 9
  · obtain ⟨i,hi⟩ := nine
    have t := high i
    rw [hi] at t
    apply big 57 2 (by unfold f; omega) (by norm_num) (by norm_num)
    intro j
    have hj := (rangeD j).1
    unfold f w
    interval_cases d j <;> norm_num
  push Not at nine low
  obtain ⟨i,hi⟩ := low
  have t := high i
  have ei : d i = 8 := by have := rangeD i; have := nine i; omega
  rw [ei] at t
  apply big 97 (4/3) (by unfold f; omega) (by norm_num) (by norm_num)
  intro j
  have hj : d j ≤ 8 := by have := rangeD j; have := nine j; omega
  unfold f w
  interval_cases d j <;> norm_num
/- Any vector in the frame orthogonal to the roots with the projection
identity satisfies the bound. This applies to v0 minus its root projection. -/
theorem frame_residual
    (S : Finset (Finset (Fin 157))) (hcard : S.card = 136)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (hno12 : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
    (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (v0 : EuclideanSpace ℝ (Fin 157))
    (hdiag : ∀ x, inner ℝ (u x) (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (hv0_u : ∀ x, inner ℝ v0 (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (htight : ∀ w ∈ V, ∀ w' ∈ V,
      ∑ x : Fin 157, inner ℝ w (u x) * inner ℝ w' (u x) =
        12 * inner ℝ w w' + inner ℝ w v0 * inner ℝ w' v0)
    (hv : v0 ∈ V) (hv2 : inner ℝ v0 v0 = 21)
    (total : ∑ x : Fin 157, u x = (13 : ℝ) • v0)
    (w : EuclideanSpace ℝ (Fin 157)) (hw : w ∈ V)
    (proj : inner ℝ w v0 = inner ℝ w w)
    (orth : ∀ x, (S.filter (x ∈ ·)).card = 11 → inner ℝ w (u x) = 0) :
    5 * inner ℝ w w < 9 := by
  let d := fun x : Fin 157 => 13 - (S.filter (x ∈ ·)).card
  have rangeD (x) : d x ≤ 9 ∧ d x ≠ 1 := by
    refine ⟨delta_le_9 S hcard hsize hmeet hno12 x, ?_⟩
    have := hno12 x
    unfold d
    omega
  apply residual_bound d (fun x => inner ℝ w (u x)) _ rangeD (high_mass S hcard hsize hmeet hno12)
  · intro x small
    have ne := (rangeD x).2
    by_cases hx : d x = 0
    · have he : inner ℝ (u x) (u x) = 0 := by
        rw [hdiag, show 13 - (S.filter (x ∈ ·)).card = 0 from hx]
        norm_num
      rw [inner_self_eq_zero.mp he, inner_zero_right]
    · apply orth
      unfold d at *
      omega
  · unfold d
    exact_mod_cast sum_delta_excess_eq S hcard hsize hmeet
  · rw [← inner_sum, total, inner_smul_right, proj]
  · have ht := htight v0 hv w hw
    rw [hv2, real_inner_comm w v0, proj] at ht
    simp_rw [hv0_u] at ht
    unfold d
    linarith
  · simp_rw [sq]
    rw [htight w hw w hw, proj]

end Seed136Frame

-- Seed136Axes
namespace Seed136Frame
open Finset

theorem axis_error
    (S : Finset (Finset (Fin 157))) (hcard : S.card = 136)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (hno12 : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
    (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (v0 : EuclideanSpace ℝ (Fin 157))
    (huV : ∀ x, u x ∈ V)
    (hdiag : ∀ x, inner ℝ (u x) (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (hsum_all : ∑ x : Fin 157, u x = (13 : ℝ) • v0)
    (hv0_u : ∀ x, inner ℝ v0 (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (htight : ∀ w ∈ V, ∀ w' ∈ V,
      ∑ x : Fin 157, inner ℝ w (u x) * inner ℝ w' (u x) =
        12 * inner ℝ w w' + inner ℝ w v0 * inner ℝ w' v0)
    {m0 : ℕ}
    (a b : {r // r ∈ univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)} → Fin m0)
    (hab : ∀ r, a r ≠ b r)
    (hgram : ∀ r s,
      inner ℝ (u r.1) (u s.1) = ∑ i : Fin m0,
        (if i = a r ∨ i = b r then (1 : ℝ) else 0) *
        (if i = a s ∨ i = b s then (1 : ℝ) else 0))
    (hv : v0 ∈ V) (hv2 : inner ℝ v0 v0 = 21) :
    ∃ y : Fin m0 → ℝ, 5 * (∑ i, (y i*y i - 2*y i + 1)) < 5*(m0:ℝ)-96 ∧
      ∀ s : Fin m0 → ℝ, (∀ r, s (a r) + s (b r) = 0) → ∑ i, s i * y i = 0 := by
  classical
  let R := univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)
  let T : ({r // r ∈ R} → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 157) :=
    { toFun := fun c => ∑ r, c r • u r.val
      map_add' := by intros; simp [add_smul, sum_add_distrib]
      map_smul' := by intros; simp [smul_sum, mul_smul] }
  let W := LinearMap.range T
  let p := W.starProjection v0
  have hp : p ∈ W := W.starProjection_apply_mem v0
  obtain ⟨c,hc⟩ := (show ∃ c, T c = p from hp)
  change ∑ r, c r • u r.val = p at hc
  have hpV : p ∈ V := by
    rw [← hc]
    exact V.sum_mem fun r _ => V.smul_mem _ (huV _)
  have perp := (Submodule.mem_orthogonal' W _).mp (W.sub_starProjection_mem_orthogonal v0)
  have po : inner ℝ (v0-p) p = 0 := perp p hp
  have proj : inner ℝ (v0-p) v0 = inner ℝ (v0-p) (v0-p) := by
    rw [inner_sub_right, po, sub_zero]
  have ort (x : Fin 157) (hx : (S.filter (x ∈ ·)).card = 11) :
      inner ℝ (v0-p) (u x) = 0 := by
    apply perp
    let r : {r // r ∈ R} := ⟨x, mem_filter.mpr ⟨mem_univ _,hx⟩⟩
    refine ⟨fun i => if i = r then 1 else 0, ?_⟩
    simp [T, ite_smul, r]
  have bound := frame_residual S hcard hsize hmeet hno12 V u v0 hdiag hv0_u htight hv hv2
    hsum_all _ (V.sub_mem hv hpV) proj ort
  let y : Fin m0 → ℝ := fun i => ∑ r, if i = a r ∨ i = b r then c r else 0
  have norm : inner ℝ p p = ∑ i, y i * y i := by
    rw [← hc]
    exact edge_model_gram_eq R u a b hgram c c
  have mass : ∑ i, y i = inner ℝ v0 p := by
    unfold y
    rw [sum_comm, ← hc, inner_sum]
    apply sum_congr rfl
    intro r _
    have hr := (mem_filter.mp r.property).2
    rw [inner_smul_right, hv0_u, hr]
    have he : (univ.filter fun i => i = a r ∨ i = b r) = {a r,b r} := by ext; simp
    rw [← sum_filter, he, sum_pair (hab r)]
    norm_num
    ring
  refine ⟨y, ?_, ?_⟩
  · rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← norm, mass, sum_const,
        card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [inner_sub_left] at po
    rw [← proj, inner_sub_left, hv2, real_inner_comm v0 p] at bound
    linarith
  · intro s hs
    unfold y
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro r _
    have he : (univ.filter fun i => i = a r ∨ i = b r) = {a r,b r} := by ext; simp
    simp_rw [mul_ite, mul_zero]
    rw [← sum_filter, he, sum_pair (hab r), ← add_mul, hs, zero_mul]

theorem axes_lower
    (S : Finset (Finset (Fin 157))) (hcard : S.card = 136)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (hno12 : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
    (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (v0 : EuclideanSpace ℝ (Fin 157))
    (huV : ∀ x, u x ∈ V)
    (hdiag : ∀ x, inner ℝ (u x) (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (hsum_all : ∑ x : Fin 157, u x = (13 : ℝ) • v0)
    (hv0_u : ∀ x, inner ℝ v0 (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (htight : ∀ w ∈ V, ∀ w' ∈ V,
      ∑ x : Fin 157, inner ℝ w (u x) * inner ℝ w' (u x) =
        12 * inner ℝ w w' + inner ℝ w v0 * inner ℝ w' v0)
    {m0 : ℕ}
    (a b : {r // r ∈ univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)} → Fin m0)
    (hab : ∀ r, a r ≠ b r)
    (hgram : ∀ r s,
      inner ℝ (u r.1) (u s.1) = ∑ i : Fin m0,
        (if i = a r ∨ i = b r then (1 : ℝ) else 0) *
        (if i = a s ∨ i = b s then (1 : ℝ) else 0))
    (hv : v0 ∈ V) (hv2 : inner ℝ v0 v0 = 21) : 20 ≤ m0 := by
  obtain ⟨y,h,_⟩ := axis_error S hcard hsize hmeet hno12 V u v0 huV hdiag hsum_all hv0_u htight a b hab hgram hv hv2
  have err : 0 ≤ ∑ i, (y i*y i - 2*y i + 1) :=
    sum_nonneg fun i _ => by nlinarith [sq_nonneg (y i - 1)]
  by_contra! small
  have : (m0 : ℝ) ≤ 19 := by exact_mod_cast (show m0 ≤ 19 by omega)
  linarith

theorem split_sizes
    (S : Finset (Finset (Fin 157))) (hcard : S.card = 136)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (hno12 : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
    (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (v0 : EuclideanSpace ℝ (Fin 157))
    (huV : ∀ x, u x ∈ V)
    (hdiag : ∀ x, inner ℝ (u x) (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (hsum_all : ∑ x : Fin 157, u x = (13 : ℝ) • v0)
    (hv0_u : ∀ x, inner ℝ v0 (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (htight : ∀ w ∈ V, ∀ w' ∈ V,
      ∑ x : Fin 157, inner ℝ w (u x) * inner ℝ w' (u x) =
        12 * inner ℝ w w' + inner ℝ w v0 * inner ℝ w' v0)
    {m0 : ℕ}
    (a b : {r // r ∈ univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)} → Fin m0)
    (hab : ∀ r, a r ≠ b r)
    (hgram : ∀ r s,
      inner ℝ (u r.1) (u s.1) = ∑ i : Fin m0,
        (if i = a r ∨ i = b r then (1 : ℝ) else 0) *
        (if i = a s ∨ i = b s then (1 : ℝ) else 0))
    (hv : v0 ∈ V) (hv2 : inner ℝ v0 v0 = 21)
    (hm : m0 = 20 ∨ m0 = 21)
    (A0 B0 : Finset (Fin m0))
    (hunion : A0 ∪ B0 = univ) (hdisj : Disjoint A0 B0)
    (hbip : ∀ r, (a r ∈ A0 ∧ b r ∈ B0) ∨ (a r ∈ B0 ∧ b r ∈ A0)) :
    (A0.card + B0.card = 20 ∧ 9 ≤ A0.card ∧ A0.card ≤ 11) ∨
    (A0.card + B0.card = 21 ∧ 8 ≤ A0.card ∧ A0.card ≤ 13) := by
  classical
  obtain ⟨y,h,orth⟩ := axis_error S hcard hsize hmeet hno12 V u v0 huV hdiag hsum_all hv0_u htight a b hab hgram hv hv2
  let R := univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)
  let sgn : Fin m0 → ℝ := fun i => if i ∈ A0 then 1 else -1
  have hsgn_sq : ∀ i : Fin m0, sgn i * sgn i = 1 := fun i => by simp only [sgn]; split_ifs <;> norm_num
  have hsgn_edge : ∀ r : {r // r ∈ R}, sgn (a r) + sgn (b r) = 0 := fun r => by
    rcases hbip r with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have hnb : b r ∉ A0 := fun h => disjoint_left.mp hdisj h hb
      simp [sgn, ha, hnb]
    · have hna : a r ∉ A0 := fun h => disjoint_left.mp hdisj h ha
      simp [sgn, hna, hb]
  have hpq_sum : A0.card + B0.card = m0 := by
    have hc := congrArg Finset.card hunion
    rw [card_union_of_disjoint hdisj, card_univ, Fintype.card_fin] at hc; omega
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
  have hz := orth sgn hsgn_edge
  have test (t : ℝ) : 0 ≤ (∑ i, (y i*y i - 2*y i + 1)) -
      2*t*((p-q : ℤ):ℝ) + (m0:ℝ)*t^2 := by
    have nn : 0 ≤ ∑ i, ((y i*y i - 2*y i + 1) + 2*t*(sgn i*y i) -
        2*t*sgn i + t^2) := by
      apply sum_nonneg
      intro i _
      nlinarith [sq_nonneg (y i - 1 + t*sgn i),
        congrArg (fun x : ℝ => t^2*x) (hsgn_sq i)]
    rw [sum_add_distrib, sum_sub_distrib, sum_add_distrib, ← mul_sum, hz,
        ← mul_sum, hsum_sgn, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at nn
    linarith
  rcases hm with hm|hm
  · have both : (-4:ℝ) < ((p-q : ℤ):ℝ) ∧ ((p-q : ℤ):ℝ) < 4 := by
      have hmR : (m0:ℝ) = 20 := by exact_mod_cast hm
      rw [hmR] at h
      have l := test (-1/5)
      have r := test (1/5)
      rw [hmR] at l r
      norm_num at l r h ⊢
      constructor <;> linarith
    have : -4 < p-q ∧ p-q < 4 := by exact_mod_cast both
    unfold p q at this
    omega
  · have both : (-7:ℝ) < ((p-q : ℤ):ℝ) ∧ ((p-q : ℤ):ℝ) < 7 := by
      have hmR : (m0:ℝ) = 21 := by exact_mod_cast hm
      rw [hmR] at h
      have l := test (-1/3)
      have r := test (1/3)
      rw [hmR] at l r
      norm_num at l r h ⊢
      constructor <;> linarith
    have : -7 < p-q ∧ p-q < 7 := by exact_mod_cast both
    unfold p q at this
    omega

end Seed136Frame

-- Seed136Upper
/- Upper bound adapted from R3 PR 101570, using dimension 21. -/
namespace Seed136Frame
open Finset
open scoped BigOperators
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

lemma bipartite_contradiction_22
    (S : Finset (Finset (Fin 157)))
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
    (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (v0 : EuclideanSpace ℝ (Fin 157))
    (hdimV : Module.finrank ℝ V = 21)
    (huV : ∀ x, u x ∈ V)
    (hv0V : v0 ∈ V)
    (hv0_u : ∀ x, inner ℝ v0 (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (hv0_sq : inner ℝ v0 v0 = 21)
    {m0 : ℕ} (hm0 : m0 = 22)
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
  -- Build 21 linearly independent vectors in W corresponding to e_j - sgn j • e_i0 (j ≠ i0)!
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
    have hcard_j : Fintype.card {j : Fin m0 // j ≠ i0} = 21 := by
      rw [Fintype.card_subtype]
      have heq : (univ.filter (fun j : Fin m0 => j ≠ i0)) = univ.erase i0 := by
        ext j; simp [mem_erase]
      rw [heq, card_erase_of_mem (mem_univ i0), card_univ, Fintype.card_fin]; omega
    have h21 : 21 ≤ Module.finrank ℝ W := by
      have := hwj_ind.fintype_card_le_finrank; omega
    have hle : Module.finrank ℝ W ≤ Module.finrank ℝ V := Submodule.finrank_mono hW_le_V
    exact Submodule.eq_of_le_of_finrank_eq hW_le_V (by omega)
  -- Project 1_22 onto H: z1 t = 1 - ((p - q) / 22) * sgn t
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
  let z1 : Fin m0 → ℝ := fun i => 1 - (((p - q : ℤ) : ℝ) / 22) * sgn i
  have hz1_orth : ∑ i : Fin m0, z1 i * sgn i = 0 := by
    have h1 : ∀ i : Fin m0, z1 i * sgn i = sgn i - ((p - q : ℤ) : ℝ) / 22 := fun i => by
      simp only [z1]
      calc (1 - ((p - q : ℤ) : ℝ) / 22 * sgn i) * sgn i
          = sgn i - ((p - q : ℤ) : ℝ) / 22 * (sgn i * sgn i) := by ring
        _ = sgn i - ((p - q : ℤ) : ℝ) / 22 := by rw [hsgn_sq i, mul_one]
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
        linear_combination -(((p - q : ℤ) : ℝ) / 22) * h0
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
  -- Squared norms give 21 = 22 - (p - q)^2 / 22 => (p - q)^2 = 22, impossible in ℤ!
  have hnorm_w1 : inner ℝ w1 w1 = 22 - ((p - q : ℤ) : ℝ) ^ 2 / 22 := by
    simp only [w1]
    rw [edge_model_gram_eq R u a b hgram]
    have h1 : ∀ i : Fin m0,
        (∑ r : {r // r ∈ R}, if i = a r ∨ i = b r then c1 r else 0) *
        (∑ s : {s // s ∈ R}, if i = a s ∨ i = b s then c1 s else 0) =
        1 - (2 * ((p - q : ℤ) : ℝ) / 22) * sgn i + ((p - q : ℤ) : ℝ) ^ 2 / 484 := fun i => by
      rw [hc1 i]
      simp only [z1]
      have hsq := hsgn_sq i
      calc (1 - ((p - q : ℤ) : ℝ) / 22 * sgn i) * (1 - ((p - q : ℤ) : ℝ) / 22 * sgn i)
          = 1 - (2 * ((p - q : ℤ) : ℝ) / 22) * sgn i +
              ((p - q : ℤ) : ℝ) ^ 2 / 484 * (sgn i * sgn i) := by ring
        _ = 1 - (2 * ((p - q : ℤ) : ℝ) / 22) * sgn i + ((p - q : ℤ) : ℝ) ^ 2 / 484 := by
            rw [hsq, mul_one]
    simp_rw [h1, sum_add_distrib, sum_sub_distrib, ← mul_sum, hsum_sgn, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, hm0]
    push_cast; ring
  rw [hw1_eq_v0, hv0_sq] at hnorm_w1
  have h22r : (((p - q) ^ 2 : ℤ) : ℝ) = ((22 : ℤ) : ℝ) := by
    push_cast at hnorm_w1 ⊢; linarith
  have h22z : (p - q) ^ 2 = 22 := by exact_mod_cast h22r
  rcases le_or_gt (p - q) 4 with hle4 | hgt4
  · rcases le_or_gt (p - q) (-5) with hle5 | hgt5
    · nlinarith
    · nlinarith
  · nlinarith

theorem axes_upper
    (S : Finset (Finset (Fin 157)))
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
    (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (v0 : EuclideanSpace ℝ (Fin 157))
    (hdimV : Module.finrank ℝ V = 21)
    (huV : ∀ x, u x ∈ V)
    (hv0V : v0 ∈ V)
    (hv0_u : ∀ x, inner ℝ v0 (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (hv0_sq : inner ℝ v0 v0 = 21)
    {m0 : ℕ} (hm0 : m0 = 22)
    (a b : {r // r ∈ univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)} → Fin m0)
    (hab : ∀ r, a r ≠ b r)
    (hgram : ∀ r s,
      inner ℝ (u r.1) (u s.1) = ∑ i : Fin m0,
        (if i = a r ∨ i = b r then (1 : ℝ) else 0) *
        (if i = a s ∨ i = b s then (1 : ℝ) else 0))
    (G : SimpleGraph (Fin m0))
    (hG : ∀ x y, G.Adj x y ↔ ∃ r, (a r = x ∧ b r = y) ∨ (a r = y ∧ b r = x))
    (hG_conn : G.Connected)
    : False := by
  classical
  let R := univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)
  by_cases odd : ∃ (i : Fin m0) (w : G.Walk i i), Odd w.length
  · obtain ⟨w0, w_odd, hodd⟩ := odd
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
    -- Step 2: 13 ≤ m0 ≤ 21
    have hm0_le_21 : m0 ≤ 21 := by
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
    omega
  · push Not at odd
    let i0 : Fin m0 := ⟨0, by omega⟩
    obtain ⟨A,B,hi,hu,hd,hcross,hs⟩ := bipartite_partition_of_no_odd_walk G hG_conn i0 odd
    apply bipartite_contradiction_22 S V u v0 hdimV huV hv0V hv0_u hv0_sq hm0 a b hab hgram
      G hG hG_conn A B i0 hi hu hd _ hs
    intro r
    exact hcross _ _ ((hG _ _).mpr ⟨r,Or.inl ⟨rfl,rfl⟩⟩)

end Seed136Frame

-- Seed136Narrow
namespace Seed136Frame
open Finset

/- Every qualifying connected frame admits a connected edge model on 20 or 21 axes. -/
theorem narrow_model
    (S : Finset (Finset (Fin 157))) (hcard : S.card = 136)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (hdeg12 : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
    (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (v0 : EuclideanSpace ℝ (Fin 157))
    (hdimV : Module.finrank ℝ V = 21)
    (huV : ∀ x, u x ∈ V)
    (hdiag : ∀ x, inner ℝ (u x) (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (hoff : ∀ x y, x ≠ y → inner ℝ (u x) (u y) = if (∀ L ∈ S, x ∈ L → y ∉ L) then 1 else 0)
    (hv0_u : ∀ x, inner ℝ v0 (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (htight : ∀ w ∈ V, ∀ w' ∈ V,
      ∑ x : Fin 157, inner ℝ w (u x) * inner ℝ w' (u x) =
        12 * inner ℝ w w' + inner ℝ w v0 * inner ℝ w' v0)
    (hv : v0 ∈ V) (hv2 : inner ℝ v0 v0 = 21)
    (total : ∑ x : Fin 157, u x = (13 : ℝ) • v0)
    (hR_conn : ∀ A B : Finset (Fin 157),
       A ∪ B = univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11) → Disjoint A B →
       (∀ x ∈ A, ∀ y ∈ B, inner ℝ (u x) (u y) = 0) → A.Nonempty → B.Nonempty → False)
    : let R := univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)
      ∃ (m : ℕ) (_ : m = 20 ∨ m = 21) (a b : {r // r ∈ R} → Fin m) (G : SimpleGraph (Fin m)),
        (∀ r, a r ≠ b r) ∧
        (∀ r s, r ≠ s → ({a r, b r} : Finset (Fin m)) ≠ {a s, b s}) ∧
        (∀ i, ∃ r, i = a r ∨ i = b r) ∧
        (∀ r s : {r // r ∈ R}, inner ℝ (u r.1) (u s.1) = ∑ i : Fin m,
          (if i = a r ∨ i = b r then (1 : ℝ) else 0) *
          (if i = a s ∨ i = b s then (1 : ℝ) else 0)) ∧
        (∀ x y, G.Adj x y ↔ ∃ r, (a r = x ∧ b r = y) ∨ (a r = y ∧ b r = x)) ∧
        G.Connected := by
  obtain ⟨m,le,a,b,G,ab,dist,active,gram,adj,conn⟩ :=
    connected_model S hcard hsize hmeet hdeg12 V u v0 hdimV huV hdiag hoff hv0_u htight hR_conn
  have lo := axes_lower S hcard hsize hmeet hdeg12 V u v0 huV hdiag total hv0_u htight
    a b ab gram hv hv2
  have ne : m ≠ 22 := fun eq =>
    axes_upper S V u v0 hdimV huV hv hv0_u hv2 eq a b ab gram G adj conn
  exact ⟨m,by omega,a,b,G,ab,dist,active,gram,adj,conn⟩

end Seed136Frame

-- Seed136Odd
/- Adapted from PR 101570. The unused axis at size 20 is integral.
   At size 21 the odd coordinate count excludes half-integers. -/
namespace Seed136Frame
open Finset

theorem odd_direction
    (S : Finset (Finset (Fin 157))) (_hcard : S.card = 136)
    (_hsize : ∀ b ∈ S, b.card = 13)
    (_hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (_hno12 : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
    (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (v0 : EuclideanSpace ℝ (Fin 157))
    (huV : ∀ x, u x ∈ V)
    (hdiag : ∀ x, inner ℝ (u x) (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (hoff : ∀ x y, x ≠ y → inner ℝ (u x) (u y) = if (∀ L ∈ S, x ∈ L → y ∉ L) then 1 else 0)
    (_hsum_L : ∀ L ∈ S, ∑ x ∈ L, u x = v0)
    (hv0_u : ∀ x, inner ℝ v0 (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    {m0 : ℕ} (size : m0 = 20 ∨ m0 = 21) (hv : v0 ∈ V) (vv : inner ℝ v0 v0 = 21)
    (a b : {r // r ∈ univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)} → Fin m0)
    (hab : ∀ r, a r ≠ b r)
    (hgram : ∀ r s,
      inner ℝ (u r.1) (u s.1) = ∑ i : Fin m0,
        (if i = a r ∨ i = b r then (1 : ℝ) else 0) *
        (if i = a s ∨ i = b s then (1 : ℝ) else 0))
    (G : SimpleGraph (Fin m0))
    (hG : ∀ x y, G.Adj x y ↔ ∃ r, (a r = x ∧ b r = y) ∨ (a r = y ∧ b r = x))
    (hG_conn : G.Connected)
    (w0 : Fin m0) (w_odd : G.Walk w0 w0) (hodd : Odd w_odd.length) :
    ∃ w ∈ V, inner ℝ w w = 1 ∧ inner ℝ w v0 = 1 ∧
      ∀ x, ∃ k : ℤ, inner ℝ w (u x) = (k : ℝ) := by
  classical
  let R := univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)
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
  let w := v0 - ∑ i, f i
  have wv : inner ℝ w v0 = 21 - (m0:ℝ) := by
    simp only [w,inner_sub_left,vv,sum_inner,hf_v0,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  have ww : inner ℝ w w = 21 - (m0:ℝ) := by
    have wf (i : Fin m0) : inner ℝ w (f i) = 0 := by
      rw [real_inner_comm]
      simp [w,inner_sub_right,hf_v0,inner_sum,hf_orth]
    conv => lhs; rhs; unfold w
    rw [inner_sub_right,wv,inner_sum]
    simp [wf]
  have twice (x : Fin 157) (half : ∀ i, ∃ k : ℤ,
      2 * inner ℝ (f i) (u x) = (2 * k + 1 : ℤ)) :
      ∃ l : ℤ, 2 * inner ℝ w (u x) = 2*(l:ℝ) - m0 := by
    choose k hk using half
    refine ⟨((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) - ∑ i, k i, ?_⟩
    unfold w
    rw [inner_sub_left,hv0_u,sum_inner,mul_sub, mul_sum]
    simp_rw [hk]
    push_cast
    rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rcases size with h|h
  · refine ⟨w, V.sub_mem hv (V.sum_mem fun i _ => hfV i), by rw [ww,h]; norm_num,
       by norm_num [wv,h], ?_⟩
    intro x
    rcases hdich x with whole|half
    · choose k hk using whole
      refine ⟨((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) - ∑ i, k i, ?_⟩
      simp [w,inner_sub_left,hv0_u,sum_inner,hk]
    obtain ⟨l,hl⟩ := twice x half
    refine ⟨l-10, ?_⟩
    rw [h] at hl
    push_cast at hl ⊢
    linarith
  · refine ⟨f w0, hfV w0, by rw [hf_orth w0 w0, if_pos rfl], hf_v0 w0, ?_⟩
    intro x
    rcases hdich x with whole|half
    · exact whole w0
    obtain ⟨l,hl⟩ := twice x half
    have wz : w = 0 := inner_self_eq_zero (𝕜 := ℝ) |>.mp (by rw [ww,h]; norm_num)
    rw [wz,inner_zero_left,h] at hl
    have eq : (2:ℝ)*l = 21 := by push_cast at hl; linarith
    have : (2:ℤ)*l = 21 := by exact_mod_cast eq
    omega

end Seed136Frame

-- Seed136Disconnected

/- The equality case of the root graph bound, directly on the integer
   incidence matrix. A split into two nonempty orthogonal parts forces
   degree ten throughout and proportional counts on every old block.
   This step alone does not classify the components or give a new line. -/

namespace Seed136Frame
open Finset

private lemma root_weight_sum
    (S : Finset (Finset (Fin 157)))
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (R : Finset (Fin 157)) (w : Fin 157 → ℤ)
    (hw : ∑ y ∈ R, w y = 0)
    (x : Fin 157) (hx : x ∈ R) (hdeg : (S.filter (x ∈ ·)).card = 11)
    (heq : ∀ y ∈ R, y ≠ x → (∀ L ∈ S, x ∈ L → y ∉ L) → w y = w x) :
    (∑ L ∈ S.filter (x ∈ ·), ∑ y ∈ R, if y ∈ L then w y else 0) =
      (10 - ((R.filter (fun y => y ≠ x ∧ ∀ L ∈ S, x ∈ L → y ∉ L)).card : ℤ)) * w x := by
  classical
  let D := S.filter (x ∈ ·)
  let H := fun y => y ≠ x ∧ ∀ L ∈ S, x ∈ L → y ∉ L
  have hterm : ∀ y ∈ R, (∑ L ∈ D, if y ∈ L then w y else 0) =
      w y + (if y = x then 10 * w x else 0) - (if H y then w x else 0) := by
    intro y hy
    by_cases h : y = x
    · subst y
      have hconst : ∀ L ∈ D, (if x ∈ L then w x else 0) = w x :=
        fun L hL => if_pos (mem_filter.mp hL).2
      rw [sum_congr rfl hconst, sum_const, nsmul_eq_mul]
      simp only [D, hdeg, H, ne_eq, not_true_eq_false, false_and, if_false, if_true]
      norm_num
      ring
    rw [if_neg h]
    by_cases hH : H y
    · rw [if_pos hH, heq y hy h hH.2, add_zero, sub_self]
      exact sum_eq_zero fun L hL => if_neg (hH.2 L (mem_filter.mp hL).1 (mem_filter.mp hL).2)
    rw [if_neg hH, add_zero, sub_zero]
    have hex : ∃ L ∈ S, x ∈ L ∧ y ∈ L := by
      by_contra! hn
      exact hH ⟨h, hn⟩
    obtain ⟨M,hM,hxM,hyM⟩ := hex
    have hM' : M ∈ D := mem_filter.mpr ⟨hM,hxM⟩
    rw [sum_eq_single_of_mem M hM', if_pos hyM]
    intro L hL hLM
    apply if_neg
    intro hyL
    have h1 := card_eq_one_iff_existsUnique.mp (hmeet L (mem_filter.mp hL).1 M hM hLM)
    exact h (h1.unique (mem_inter.mpr ⟨hyL,hyM⟩)
      (mem_inter.mpr ⟨(mem_filter.mp hL).2,hxM⟩))
  rw [sum_comm, sum_congr rfl hterm, sum_sub_distrib, sum_add_distrib, hw, sum_ite_eq',
    if_pos hx, ← sum_filter, sum_const, nsmul_eq_mul]
  ring

/- Components are encoded by a nontrivial cut. No assumption of connectivity
inside either side is used. -/
lemma root_cut_equality
    (S : Finset (Finset (Fin 157))) (hcard : S.card = 136)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (hno12 : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12)
    (A B : Finset (Fin 157))
    (hR : A ∪ B = univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11))
    (hdisj : Disjoint A B)
    (hjoin : ∀ a ∈ A, ∀ b ∈ B, ∃ L ∈ S, a ∈ L ∧ b ∈ L)
    (hA : A.Nonempty) (hB : B.Nonempty) :
    (∀ x ∈ A ∪ B, (univ.filter (fun y : Fin 157 => (S.filter (y ∈ ·)).card = 11 ∧
      y ≠ x ∧ ∀ L ∈ S, x ∈ L → y ∉ L)).card = 10) ∧
    (∀ L ∈ S, (A ∩ L).card * B.card = (B ∩ L).card * A.card) := by
  classical
  let R := A ∪ B
  let w := fun x => if x ∈ A then (B.card : ℤ) else -(A.card : ℤ)
  let I := fun L : Finset (Fin 157) => ∑ y ∈ R, if y ∈ L then w y else 0
  let N := fun x : Fin 157 => R.filter (fun y => y ≠ x ∧ ∀ L ∈ S, x ∈ L → y ∉ L)
  have hsum : ∀ L : Finset (Fin 157),
      I L = ((A ∩ L).card : ℤ) * B.card - ((B ∩ L).card : ℤ) * A.card := by
    intro L
    have h1 : ∀ y ∈ A, (if y ∈ L then w y else 0) =
        (if y ∈ L then (B.card : ℤ) else 0) := fun y hy => by simp [w,hy]
    have h2 : ∀ y ∈ B, (if y ∈ L then w y else 0) =
        (if y ∈ L then -(A.card : ℤ) else 0) := fun y hy => by
          simp [w, disjoint_right.mp hdisj hy]
    simp only [I, R, sum_union hdisj]
    rw [sum_congr rfl h1, sum_congr rfl h2, ← sum_filter, ← sum_filter,
      filter_mem_eq_inter, filter_mem_eq_inter, sum_const, sum_const, nsmul_eq_mul,
      nsmul_eq_mul]
    ring
  have hw : ∑ y ∈ R, w y = 0 := by
    have h := hsum univ
    simp only [I, mem_univ, if_true, inter_univ] at h
    rw [h]; ring
  have hN : ∀ x, N x = univ.filter (fun y : Fin 157 => (S.filter (y ∈ ·)).card = 11 ∧
      y ≠ x ∧ ∀ L ∈ S, x ∈ L → y ∉ L) := fun x => by simp only [N,R,hR,filter_filter]
  have hr : ∀ x ∈ R, (S.filter (x ∈ ·)).card = 11 := by
    intro x hx
    rw [show R = _ from hR] at hx
    exact (mem_filter.mp hx).2
  have hbalance : ∀ x ∈ R, (∑ L ∈ S.filter (x ∈ ·), I L) =
      (10 - ((N x).card : ℤ)) * w x := by
    intro x hx
    apply root_weight_sum S hmeet R w hw x hx (hr x hx)
    intro y hy _ hn
    have iffA : y ∈ A ↔ x ∈ A := by
      constructor
      · intro hyA
        by_contra h
        obtain ⟨L,hL,hyL,hxL⟩ := hjoin y hyA x ((mem_union.mp hx).resolve_left h)
        exact hn L hL hxL hyL
      · intro hxA
        by_contra h
        obtain ⟨L,hL,hxL,hyL⟩ := hjoin x hxA y ((mem_union.mp hy).resolve_left h)
        exact hn L hL hxL hyL
    simp only [w, iffA]
  let E := fun x => (((N x).card : ℤ) - 10) * w x ^ 2
  have hE : ∀ x ∈ R, 0 ≤ E x := by
    intro x hx
    have hn : 10 ≤ (N x).card := by
      rw [hN]; exact root_deg_ge_10 S hcard hsize hmeet hno12 (hr x hx)
    exact mul_nonneg (by omega) (sq_nonneg _)
  have hform : (∑ L ∈ S, I L ^ 2) = -∑ x ∈ R, E x := by
    calc
      _ = ∑ L ∈ S, ∑ x ∈ R, if x ∈ L then w x * I L else 0 := by
        refine sum_congr rfl fun L _ => ?_
        rw [sq]
        conv => lhs; lhs; unfold I
        rw [sum_mul]
        simp only [ite_mul, zero_mul]
      _ = _ := by
        rw [sum_comm, ← sum_neg_distrib]
        refine sum_congr rfl fun x hx => ?_
        rw [← sum_filter, ← mul_sum, hbalance x hx]
        unfold E
        ring
  have hz : (∑ L ∈ S, I L ^ 2) = 0 :=
    le_antisymm (by rw [hform]; exact neg_nonpos.mpr (sum_nonneg hE))
      (sum_nonneg fun _ _ => sq_nonneg _)
  have hez : ∑ x ∈ R, E x = 0 := by linarith
  constructor
  · intro x hx
    have he := (sum_eq_zero_iff_of_nonneg hE).mp hez x hx
    have hn : w x ≠ 0 := by
      have ha := hA.card_pos
      have hb := hB.card_pos
      unfold w
      split <;> omega
    have hh := (mul_eq_zero.mp he).resolve_right (pow_ne_zero 2 hn)
    rw [← hN]
    omega
  · intro L hL
    have h := (sum_eq_zero_iff_of_nonneg (fun L _ => sq_nonneg (I L))).mp hz L hL
    have hi : I L = 0 := by nlinarith
    rw [hsum, sub_eq_zero] at hi
    exact_mod_cast hi

/- Sharpness at every root leaves no unjoined point of deficit at least four. -/
lemma sharp_root_degree_deficit_le_three (S : Finset (Finset (Fin 157))) (hcard : S.card = 136)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (hno12 : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12)
    (hsharp : ∀ r : Fin 157, (S.filter (r ∈ ·)).card = 11 →
      (univ.filter (fun s : Fin 157 => (S.filter (s ∈ ·)).card = 11 ∧ s ≠ r ∧
        ∀ L ∈ S, r ∈ L → s ∉ L)).card = 10)
    (x : Fin 157) : 13 - (S.filter (x ∈ ·)).card ≤ 3 := by
  by_contra! hx
  let U := univ.filter (fun y : Fin 157 => y ≠ x ∧ ∀ L ∈ S, x ∈ L → y ∉ L)
  have hge : ∀ y ∈ U, 3 ≤ 13 - (S.filter (y ∈ ·)).card := by
    intro r hu
    have h2 := hole_delta_ge_two S hsize hmeet hno12 hu
    by_contra! hlt
    have hr : (S.filter (r ∈ ·)).card = 11 := by omega
    let H := univ.filter (fun y : Fin 157 => y ≠ r ∧ ∀ L ∈ S, r ∈ L → y ∉ L)
    let HR := H.filter (fun y => (S.filter (y ∈ ·)).card = 11)
    let HX := H.filter (fun y => (S.filter (y ∈ ·)).card ≠ 11)
    have hsum := hole_delta_sum S hcard hsize hmeet r
    have hHcard := holes_card S hsize hmeet r
    rw [hr] at hsum hHcard
    change ∑ y ∈ H, (13 - (S.filter (y ∈ ·)).card) = (13 - 11) * (33 - (13 - 11)) at hsum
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
    have hten := hsharp r hr
    rw [← heqHR] at hten
    have hxH : x ∈ HX := by
      obtain ⟨hrx,hn⟩ := (mem_filter.mp hu).2
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hrx.symm,
        fun L hL hrL hxL => hn L hL hxL hrL⟩, by omega⟩
    have hlt' : (∑ _y ∈ HX, 3) < ∑ y ∈ HX, (13 - (S.filter (y ∈ ·)).card) :=
      sum_lt_sum hXge ⟨x,hxH,hx⟩
    rw [sum_const, smul_eq_mul] at hlt'
    omega
  have hlb : 3 * U.card ≤ ∑ y ∈ U, (13 - (S.filter (y ∈ ·)).card) := by
    calc 3 * U.card = ∑ _y ∈ U, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ _ := sum_le_sum hge
  rw [hole_delta_sum S hcard hsize hmeet x, holes_card S hsize hmeet x] at hlb
  have hlt := Nat.mul_lt_mul_of_pos_left
    (show 33 - (13 - (S.filter (x ∈ ·)).card) < 36 by omega)
    (show 0 < 13 - (S.filter (x ∈ ·)).card by omega)
  omega

/- The disconnected profile is determined by the first two deficit moments. -/
lemma root_cut_profile
    (S : Finset (Finset (Fin 157))) (hcard : S.card = 136)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (hno12 : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12)
    (A B : Finset (Fin 157))
    (hR : A ∪ B = univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11))
    (hdisj : Disjoint A B)
    (hjoin : ∀ a ∈ A, ∀ b ∈ B, ∃ L ∈ S, a ∈ L ∧ b ∈ L)
    (hA : A.Nonempty) (hB : B.Nonempty) :
    (∀ x : Fin 157, 13 - (S.filter (x ∈ ·)).card ≤ 3) ∧
    (A ∪ B).card = 63 ∧
    (univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 10)).card = 49 := by
  have heq := (root_cut_equality S hcard hsize hmeet hno12 A B hR hdisj hjoin hA hB).1
  rw [hR] at heq
  have h3 := sharp_root_degree_deficit_le_three S hcard hsize hmeet hno12
    (fun r hr => heq r (mem_filter.mpr ⟨mem_univ _,hr⟩))
  refine ⟨h3, ?_⟩
  let d := fun x => 13 - (S.filter (x ∈ ·)).card
  have hp : ∀ x, d x = 2 * (if (S.filter (x ∈ ·)).card = 11 then 1 else 0) +
      3 * (if (S.filter (x ∈ ·)).card = 10 then 1 else 0) := by
    intro x
    have := h3 x
    have := hno12 x
    unfold d
    split_ifs <;> omega
  have hq : ∀ x, d x ^ 2 = 4 * (if (S.filter (x ∈ ·)).card = 11 then 1 else 0) +
      9 * (if (S.filter (x ∈ ·)).card = 10 then 1 else 0) := by
    intro x
    rw [hp]
    split_ifs <;> first | rfl | omega
  have h1 : ∑ x : Fin 157, d x = 273 := sum_delta_eq S hcard hsize hmeet
  have h2 : ∑ x : Fin 157, d x ^ 2 = 693 := sum_delta_sq_eq S hcard hsize hmeet
  simp_rw [hp, sum_add_distrib, ← mul_sum] at h1
  simp_rw [hq, sum_add_distrib, ← mul_sum] at h2
  rw [hR, card_filter, card_filter]
  omega

end Seed136Frame

-- Seed136Cases
namespace Seed136Frame
open Finset

/- Residual target: a single direction integral on all points
for bipartite edge models with the permitted part sizes. -/




theorem reduce_cases (cut : (∀ (S : Finset (Finset (Fin 157))), S.card = 136 →
    (∀ b ∈ S, b.card = 13) →
    (∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1) →
    (∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12) →
    ∀ (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
      (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
      (v0 : EuclideanSpace ℝ (Fin 157)),
      (Module.finrank ℝ V = 21 ∧
      (∀ x, u x ∈ V) ∧
      v0 ∈ V ∧
      (∀ x, inner ℝ (u x) (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ)) ∧
      (∀ x y, x ≠ y → inner ℝ (u x) (u y) =
        if (∀ L ∈ S, x ∈ L → y ∉ L) then 1 else 0) ∧
      (∀ L ∈ S, ∑ x ∈ L, u x = v0) ∧
      (∑ x : Fin 157, u x = (13 : ℝ) • v0) ∧
      (∀ x, inner ℝ v0 (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ)) ∧
      inner ℝ v0 v0 = 21 ∧
      (∀ w ∈ V, ∀ w' ∈ V,
        ∑ x : Fin 157, inner ℝ w (u x) * inner ℝ w' (u x) =
          12 * inner ℝ w w' + inner ℝ w v0 * inner ℝ w' v0)) →
      ∀ A B : Finset (Fin 157),
      A ∪ B = univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11) →
      Disjoint A B → A.Nonempty → B.Nonempty →
      (∀ a ∈ A, ∀ b ∈ B, ∃ L ∈ S, a ∈ L ∧ b ∈ L) →
      (∀ x : Fin 157, 13 - (S.filter (x ∈ ·)).card ≤ 3) →
      (A ∪ B).card = 63 →
      (univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 10)).card = 49 →
      (∀ x ∈ A ∪ B, (univ.filter (fun y : Fin 157 => (S.filter (y ∈ ·)).card = 11 ∧
        y ≠ x ∧ ∀ L ∈ S, x ∈ L → y ∉ L)).card = 10) →
      (∀ L ∈ S, (A ∩ L).card * B.card = (B ∩ L).card * A.card) →
      ∃ w ∈ V, inner ℝ w w = 1 ∧ inner ℝ w v0 = 1 ∧
        ∀ x, ∃ k : ℤ, inner ℝ w (u x) = (k : ℝ))) (remaining : (∀ (S : Finset (Finset (Fin 157))), S.card = 136 →
    (∀ b ∈ S, b.card = 13) →
    (∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1) →
    (∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12) →
    ∀ (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
      (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
      (v0 : EuclideanSpace ℝ (Fin 157)),
      (Module.finrank ℝ V = 21 ∧
      (∀ x, u x ∈ V) ∧
      v0 ∈ V ∧
      (∀ x, inner ℝ (u x) (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ)) ∧
      (∀ x y, x ≠ y → inner ℝ (u x) (u y) =
        if (∀ L ∈ S, x ∈ L → y ∉ L) then 1 else 0) ∧
      (∀ L ∈ S, ∑ x ∈ L, u x = v0) ∧
      (∑ x : Fin 157, u x = (13 : ℝ) • v0) ∧
      (∀ x, inner ℝ v0 (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ)) ∧
      inner ℝ v0 v0 = 21 ∧
      (∀ w ∈ V, ∀ w' ∈ V,
        ∑ x : Fin 157, inner ℝ w (u x) * inner ℝ w' (u x) =
          12 * inner ℝ w w' + inner ℝ w v0 * inner ℝ w' v0)) →
      let R := univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)
      ∀ (m : ℕ), (m = 20 ∨ m = 21) →
      ∀ (a b : {r // r ∈ R} → Fin m) (G : SimpleGraph (Fin m)),
        (∀ r, a r ≠ b r) →
        (∀ r s, r ≠ s → ({a r, b r} : Finset (Fin m)) ≠ {a s, b s}) →
        (∀ i, ∃ r, i = a r ∨ i = b r) →
        (∀ r s : {r // r ∈ R}, inner ℝ (u r.1) (u s.1) = ∑ i : Fin m,
          (if i = a r ∨ i = b r then (1 : ℝ) else 0) *
          (if i = a s ∨ i = b s then (1 : ℝ) else 0)) →
        (∀ x y, G.Adj x y ↔ ∃ r, (a r = x ∧ b r = y) ∨ (a r = y ∧ b r = x)) →
        G.Connected →
        ∀ (A B : Finset (Fin m)) (i : Fin m), i ∈ A → A ∪ B = univ → Disjoint A B →
        (∀ r, (a r ∈ A ∧ b r ∈ B) ∨ (a r ∈ B ∧ b r ∈ A)) →
        (∀ (x : Fin m) (w : G.Walk x i),
          (-1 : ℝ) ^ w.length = if x ∈ A then (1 : ℝ) else -1) →
        ((A.card + B.card = 20 ∧ 9 ≤ A.card ∧ A.card ≤ 11) ∨
          (A.card + B.card = 21 ∧ 8 ≤ A.card ∧ A.card ≤ 13)) →
        ∃ w ∈ V, inner ℝ w w = 1 ∧ inner ℝ w v0 = 1 ∧
          ∀ x, ∃ k : ℤ, inner ℝ w (u x) = (k : ℝ))) : (∀ S : Finset (Finset (Fin 157)), S.card = 136 →
    (∀ b ∈ S, b.card = 13) →
    (∀ b ∈ S, ∀ c ∈ S, b ≠ c → ∃! x, x ∈ b ∧ x ∈ c) →
    (∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12) →
    ∃ T : Finset (Finset (Fin 157)), S ⊆ T ∧ T.card = 137 ∧
      (∀ b ∈ T, b.card = 13) ∧ ∀ b ∈ T, ∀ c ∈ T, b ≠ c → ∃! x, x ∈ b ∧ x ∈ c) := by
  classical
  apply extend_of_direction
  intro S hc hs hm hn V u v F
  have bip := remaining S hc hs hm hn V u v F
  have splitCase := cut S hc hs hm hn V u v F
  obtain ⟨dim,hu,hv,diag,off,lines,total,vu,vv,tight⟩ := F
  by_cases connected : ∀ A B : Finset (Fin 157),
      A ∪ B = univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11) → Disjoint A B →
      (∀ a ∈ A, ∀ b ∈ B, inner ℝ (u a) (u b) = 0) → A.Nonempty → B.Nonempty → False
  swap
  · push Not at connected
    obtain ⟨A,B,hR,disj,orth,ha,hb,_⟩ := connected
    have join : ∀ a ∈ A, ∀ b ∈ B, ∃ L ∈ S, a ∈ L ∧ b ∈ L := by
      intro a h b k
      have ne : a ≠ b := by rintro rfl; exact disjoint_left.mp disj h k
      have eq := orth a h b k
      rw [off a b ne] at eq
      by_contra! absent
      rw [if_pos absent] at eq
      norm_num at eq
    obtain ⟨lo,n,m⟩ := root_cut_profile S hc hs hm hn A B hR disj join ha hb
    obtain ⟨deg,prop⟩ := root_cut_equality S hc hs hm hn A B hR disj join ha hb
    exact splitCase A B hR disj ha hb join lo n m deg prop
  obtain ⟨m,sz,a,b,G,ab,dist,active,gram,adj,conn⟩ :=
    narrow_model S hc hs hm hn V u v dim hu diag off vu tight hv vv total connected
  by_cases odd : ∃ (i : Fin m) (w : G.Walk i i), Odd w.length
  · obtain ⟨i,w,ho⟩ := odd
    exact odd_direction S hc hs hm hn V u v hu diag off lines vu sz hv vv
      a b ab gram G adj conn i w ho
  push Not at odd
  let i : Fin m := ⟨0,by omega⟩
  obtain ⟨A,B,hi,cover,disj,cross,sign⟩ := bipartite_partition_of_no_odd_walk G conn i odd
  have edge := fun r => cross (a r) (b r) ((adj _ _).mpr ⟨r,Or.inl ⟨rfl,rfl⟩⟩)
  have sizes := split_sizes S hc hs hm hn V u v hu diag total vu tight a b ab gram hv vv
    sz A B cover disj edge
  exact bip m sz a b G ab dist active gram adj conn A B i hi cover disj edge sign sizes

end Seed136Frame

-- Seed136Shifts
namespace Seed136Frame
open Finset


theorem residues {m : ℕ} (hm : m = 20 ∨ m = 21)
    (R : Finset (Fin 157)) (a b : {r // r ∈ R} → Fin m)
    (G : SimpleGraph (Fin m))
    (adj : ∀ x y, G.Adj x y ↔ ∃ r, (a r = x ∧ b r = y) ∨ (a r = y ∧ b r = x))
    (conn : G.Connected) (A B : Finset (Fin m)) (i : Fin m)
    (walk : ∀ (x : Fin m) (w : G.Walk x i),
          (-1 : ℝ) ^ w.length = if x ∈ A then (1 : ℝ) else -1)
    (bal20 : m = 20 → (∑ j, (Sum.elim (fun i : Fin m => if i ∈ A then (1:ℤ) else -1) (fun _ : Fin (21-m) => (B.card:ℤ)-A.card)) j) = 0)
    (y : (Fin m ⊕ Fin (21-m)) → ℝ) (d : ℕ) (mass : ∑ j, y j = d)
    (edge : ∀ r, ∃ k : ℤ, y (.inl (a r)) + y (.inl (b r)) = k) :
    ∃ (t : ℝ) (z : (Fin m ⊕ Fin (21-m)) → ℤ), |t| ≤ 1/2 ∧ ∀ j, y j = (z j : ℝ) + t * (Sum.elim (fun i : Fin m => if i ∈ A then (1:ℤ) else -1) (fun _ : Fin (21-m) => (B.card:ℤ)-A.card)) j := by
  let t := y (.inl i) - (round (y (.inl i)) : ℝ)
  have left (j : Fin m) : ∃ k : ℤ, y (.inl j) - t * (Sum.elim (fun i : Fin m => if i ∈ A then (1:ℤ) else -1) (fun _ : Fin (21-m) => (B.card:ℤ)-A.card)) (.inl j) = k := by
    obtain ⟨w⟩ := conn j i
    obtain ⟨k,h⟩ := walk_alt_int R a b G adj (fun l => y (.inl l)) edge w
    refine ⟨k + round (y (.inl i)) * (Sum.elim (fun i : Fin m => if i ∈ A then (1:ℤ) else -1) (fun _ : Fin (21-m) => (B.card:ℤ)-A.card)) (.inl j), ?_⟩
    rw [walk j w] at h
    simp only [ Sum.elim_inl,t]
    split_ifs at h ⊢ <;> push_cast <;> linarith
  choose k hk using left
  have all (j : (Fin m ⊕ Fin (21-m))) : ∃ n : ℤ, y j - t * (Sum.elim (fun i : Fin m => if i ∈ A then (1:ℤ) else -1) (fun _ : Fin (21-m) => (B.card:ℤ)-A.card)) j = n := by
    cases j with
    | inl l => exact ⟨_,hk l⟩
    | inr l =>
      have h20 : m = 20 := by have := l.isLt; omega
      have total : ∑ j, (y j - t * (Sum.elim (fun i : Fin m => if i ∈ A then (1:ℤ) else -1) (fun _ : Fin (21-m) => (B.card:ℤ)-A.card)) j) = (d : ℝ) := by
        rw [sum_sub_distrib, mass, ← mul_sum, ← Int.cast_sum, bal20 h20]
        simp
      rw [Fintype.sum_sum_type, sum_congr rfl (fun j _ => hk j)] at total
      have single : (univ : Finset (Fin (21-m))) = {l} := by
        ext x
        simp only [mem_univ, mem_singleton, true_iff]
        exact Fin.ext (by omega)
      rw [single, sum_singleton] at total
      refine ⟨(d : ℤ) - ∑ j, k j, ?_⟩
      push_cast
      linarith
  choose z hz using all
  exact ⟨t,z,abs_sub_round _,fun j => by linarith [hz j]⟩
theorem fifths {ι : Type} [Fintype ι] (s z : ι → ℤ) (a : ℝ) (d : ℕ)
    (card : Fintype.card ι = 21)
    (sign : ∀ i, s i = 1 ∨ s i = -1)
    (imb : |∑ i, s i| = 1 ∨ |∑ i, s i| = 5)
    (half : |a| ≤ 1/2)
    (mass : ∑ i, ((z i : ℝ) + a * s i) = d)
    (norm : ∑ i, ((z i : ℝ) + a * s i)^2 = d) : a = 0 := by
  rw [sum_add_distrib, ← mul_sum, ← Int.cast_sum, ← Int.cast_sum] at mass
  obtain ⟨k,hk⟩ : ∃ k : ℤ, 5*a = (k:ℝ) := by
    have cases : (∑ i, s i) = 1 ∨ (∑ i, s i) = -1 ∨
        (∑ i, s i) = 5 ∨ (∑ i, s i) = -5 := by
      rcases le_total 0 (∑ i, s i) with hn|hn
      · rw [abs_of_nonneg hn] at imb
        omega
      · rw [abs_of_nonpos hn] at imb
        omega
    rcases cases with h|h|h|h <;> rw [h] at mass <;> push_cast at mass
    · exact ⟨5*((d:ℤ)-∑ i, z i), by push_cast; linarith⟩
    · exact ⟨5*((∑ i, z i)-(d:ℤ)), by push_cast; linarith⟩
    · exact ⟨(d:ℤ)-∑ i, z i, by push_cast; linarith⟩
    · exact ⟨(∑ i, z i)-(d:ℤ), by push_cast; linarith⟩
  have bds : -2 ≤ k ∧ k ≤ 2 := by
    rcases abs_le.mp half with ⟨l,r⟩
    have t : (-5:ℝ) ≤ 2*k ∧ 2*(k:ℝ) ≤ 5 := by constructor <;> linarith
    have : -5 ≤ 2*k ∧ 2*k ≤ 5 := by exact_mod_cast t
    omega
  have scaled : ∑ i, (5*z i + k*s i)^2 = 25*(d:ℤ) := by
    have eq : ∑ i, (5*(z i:ℝ) + (k:ℝ)*s i)^2 = 25*(d:ℝ) := by
      rw [← hk, ← norm, mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    exact_mod_cast eq
  have term (i : ι) : (5*z i + k*s i)^2 =
      5*(5*z i^2 + 2*k*s i*z i) + k^2 := by
    rcases sign i with e|e <;> rw [e] <;> ring
  simp_rw [term, sum_add_distrib, ← mul_sum, sum_const, card_univ, card,
      nsmul_eq_mul] at scaled
  have zero : k = 0 := by
    have md : 5 ∣ 21*k^2 := by
      refine ⟨5*d - ∑ i, (5*z i^2 + 2*k*s i*z i), ?_⟩
      push_cast at *
      linarith
    obtain ⟨kl,ku⟩ := bds
    interval_cases k <;> norm_num at *
  rw [zero, Int.cast_zero] at hk
  linarith

end Seed136Frame

-- Seed136Isometry

namespace Seed136Frame

/- Families with equal real Gram matrices are carried into one another by an
ambient linear isometry when the ambient spaces have equal finite dimension.
The vectors can be dependent and neither family needs to span. -/
theorem match_gram {E F : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {ι : Type} [Fintype ι] (u : ι → E) (v : ι → F)
    (dim : Module.finrank ℝ E = Module.finrank ℝ F)
    (gram : ∀ i j, inner ℝ (u i) (u j) = inner ℝ (v i) (v j)) :
    ∃ e : E ≃ₗᵢ[ℝ] F, ∀ i, e (u i) = v i := by
  classical
  let f : (ι → ℝ) →ₗ[ℝ] E :=
    { toFun := fun c => ∑ i, c i • u i
      map_add' := by intros; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.smul_sum, mul_smul] }
  let g : (ι → ℝ) →ₗ[ℝ] F :=
    { toFun := fun c => ∑ i, c i • v i
      map_add' := by intros; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.smul_sum, mul_smul] }
  have norms (c : ι → ℝ) : ‖g c‖ = ‖f c‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [f, g, LinearMap.coe_mk, AddHom.coe_mk, sum_inner, inner_sum,
      real_inner_smul_left, inner_smul_right, gram]
  obtain ⟨q,hq⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  have right (x : LinearMap.range f) : f (q x) = x.val := by
    exact congrArg Subtype.val (LinearMap.congr_fun hq x)
  let t : E ≃ₗᵢ[ℝ] F := (stdOrthonormalBasis ℝ E).repr.trans
    ((stdOrthonormalBasis ℝ F).reindex (finCongr dim.symm)).repr.symm
  let L : LinearMap.range f →ₗᵢ[ℝ] E :=
    { toLinearMap := t.symm.toLinearEquiv.toLinearMap.comp (g.comp q)
      norm_map' := by
        intro x
        change ‖t.symm (g (q x))‖ = ‖x‖
        rw [t.symm.norm_map, norms, right]
        rfl }
  refine ⟨(L.extend.toLinearIsometryEquiv rfl).trans t, ?_⟩
  intro i
  let c : ι → ℝ := fun j => if j = i then 1 else 0
  have hf : f c = u i := by simp [f, c, ite_smul]
  have hg : g c = v i := by simp [g, c, ite_smul]
  let x := f.rangeRestrict c
  have same : g (q x) = g c := by
    have zero := norms (q x - c)
    rw [map_sub, map_sub, right, show x.val = f c from rfl, sub_self,
      norm_zero, norm_eq_zero, sub_eq_zero] at zero
    exact zero
  change t (L.extend (u i)) = v i
  rw [← hf, show f c = x.val from rfl, L.extend_apply]
  change t (t.symm (g (q x))) = v i
  rw [t.apply_symm_apply, same, hg]

end Seed136Frame

-- Seed136Coords

namespace Seed136Frame
open Finset

/- Match the roots and the distinguished vector simultaneously. Coordinates
in the second summand are zero on the roots and one on the distinguished vector. -/
theorem coords {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ} {ι : Type} [Fintype ι]
    (dim : Module.finrank ℝ E = 21) (hm : m = 20 ∨ m = 21)
    (v : E) (u : ι → E) (a b : ι → Fin m) (ab : ∀ r, a r ≠ b r)
    (vv : inner ℝ v v = 21) (vu : ∀ r, inner ℝ v (u r) = 2)
    (gram : ∀ r s, inner ℝ (u r) (u s) = ∑ i : Fin m,
      (if i = a r ∨ i = b r then (1 : ℝ) else 0) *
      (if i = a s ∨ i = b s then (1 : ℝ) else 0)) :
    ∃ e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m ⊕ Fin (21-m)),
      (∀ i, e v i = 1) ∧ ∀ r x, inner ℝ (u r) x = e x (.inl (a r)) + e x (.inl (b r)) := by
  classical
  let I := Fin m ⊕ Fin (21-m)
  let one : EuclideanSpace ℝ I := WithLp.toLp 2 (fun _ => (1 : ℝ))
  let root : ι → EuclideanSpace ℝ I := fun r => WithLp.toLp 2
    (Sum.elim (fun i => if i = a r ∨ i = b r then (1 : ℝ) else 0) (fun _ => 0))
  have count : Fintype.card I = 21 := by
    simp only [I, Fintype.card_sum, Fintype.card_fin]
    omega
  have evaluate (r : ι) (x : EuclideanSpace ℝ I) :
      inner ℝ (root r) x = x (.inl (a r)) + x (.inl (b r)) := by
    rw [PiLp.inner_apply, Fintype.sum_sum_type]
    simp only [root, Sum.elim_inl, Sum.elim_inr,
      sum_const_zero, add_zero, RCLike.inner_apply, conj_trivial, mul_ite, mul_one, mul_zero]
    have he : (univ.filter (fun i => i = a r ∨ i = b r)) = {a r,b r} := by ext; simp
    rw [← sum_filter, he, sum_pair (ab r)]
  let src : Option ι → E := fun i => Option.elim i v u
  let dst : Option ι → EuclideanSpace ℝ I := fun i => Option.elim i one root
  have dims : Module.finrank ℝ E = Module.finrank ℝ (EuclideanSpace ℝ I) := by
    rw [dim, finrank_euclideanSpace, count]
  have equal (i j : Option ι) : inner ℝ (src i) (src j) = inner ℝ (dst i) (dst j) := by
    cases i <;> cases j
    · change inner ℝ v v = inner ℝ one one
      rw [vv, PiLp.inner_apply]
      simp [one, count]
    · rename_i r
      change inner ℝ v (u r) = inner ℝ one (root r)
      rw [vu, real_inner_comm (root r) one, evaluate]
      norm_num [one]
    · rename_i r
      change inner ℝ (u r) v = inner ℝ (root r) one
      rw [real_inner_comm v (u r), vu, evaluate]
      norm_num [one]
    · rename_i r s
      change inner ℝ (u r) (u s) = inner ℝ (root r) (root s)
      rw [gram, PiLp.inner_apply, Fintype.sum_sum_type]
      simp only [root, Sum.elim_inl, Sum.elim_inr,
        sum_const_zero, add_zero, RCLike.inner_apply, conj_trivial, mul_zero]
      apply sum_congr rfl
      intro i _
      rw [mul_comm]
  obtain ⟨e, he⟩ := match_gram src dst dims equal
  refine ⟨e, ?_, ?_⟩
  · intro i
    rw [show e v = one from he none]
  · intro r x
    rw [← e.inner_map_map, show e (u r) = root r from he (some r), evaluate]

end Seed136Frame

-- Seed136Reduction
namespace Seed136Frame
open Finset



private theorem dot_real {ι : Type} [Fintype ι] (x y : EuclideanSpace ℝ ι) :
    inner ℝ x y = ∑ i, x i * y i := by
  rw [PiLp.inner_apply]
  exact sum_congr rfl fun i _ => by simp [mul_comm]

theorem reduce_splits (hard : (∀ (S : Finset (Finset (Fin 157))), S.card = 136 →
    (∀ b ∈ S, b.card = 13) →
    (∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1) →
    (∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12) →
    ∀ (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
      (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
      (v0 : EuclideanSpace ℝ (Fin 157)),
      (Module.finrank ℝ V = 21 ∧
      (∀ x, u x ∈ V) ∧
      v0 ∈ V ∧
      (∀ x, inner ℝ (u x) (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ)) ∧
      (∀ x y, x ≠ y → inner ℝ (u x) (u y) =
        if (∀ L ∈ S, x ∈ L → y ∉ L) then 1 else 0) ∧
      (∀ L ∈ S, ∑ x ∈ L, u x = v0) ∧
      (∑ x : Fin 157, u x = (13 : ℝ) • v0) ∧
      (∀ x, inner ℝ v0 (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ)) ∧
      inner ℝ v0 v0 = 21 ∧
      (∀ w ∈ V, ∀ w' ∈ V,
        ∑ x : Fin 157, inner ℝ w (u x) * inner ℝ w' (u x) =
          12 * inner ℝ w w' + inner ℝ w v0 * inner ℝ w' v0)) →
      let R := univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)
      ∀ (m : ℕ), (m = 20 ∨ m = 21) →
      ∀ (a b : {r // r ∈ R} → Fin m) (G : SimpleGraph (Fin m)),
        (∀ r, a r ≠ b r) →
        (∀ r s, r ≠ s → ({a r, b r} : Finset (Fin m)) ≠ {a s, b s}) →
        (∀ i, ∃ r, i = a r ∨ i = b r) →
        (∀ r s : {r // r ∈ R}, inner ℝ (u r.1) (u s.1) = ∑ i : Fin m,
          (if i = a r ∨ i = b r then (1 : ℝ) else 0) *
          (if i = a s ∨ i = b s then (1 : ℝ) else 0)) →
        (∀ x y, G.Adj x y ↔ ∃ r, (a r = x ∧ b r = y) ∨ (a r = y ∧ b r = x)) →
        G.Connected →
        ∀ (A B : Finset (Fin m)) (i : Fin m), i ∈ A → A ∪ B = univ → Disjoint A B →
        (∀ r, (a r ∈ A ∧ b r ∈ B) ∨ (a r ∈ B ∧ b r ∈ A)) →
        (∀ (x : Fin m) (w : G.Walk x i),
          (-1 : ℝ) ^ w.length = if x ∈ A then (1 : ℝ) else -1) →
        ((A.card + B.card = 20 ∧ (A.card = 9 ∨ A.card = 11)) ∨
          (A.card + B.card = 21 ∧ (A.card = 9 ∨ A.card = 12))) →
        ∃ w ∈ V, inner ℝ w w = 1 ∧ inner ℝ w v0 = 1 ∧
          ∀ x, ∃ k : ℤ, inner ℝ w (u x) = (k : ℝ))) : (∀ (S : Finset (Finset (Fin 157))), S.card = 136 →
    (∀ b ∈ S, b.card = 13) →
    (∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1) →
    (∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12) →
    ∀ (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
      (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
      (v0 : EuclideanSpace ℝ (Fin 157)),
      (Module.finrank ℝ V = 21 ∧
      (∀ x, u x ∈ V) ∧
      v0 ∈ V ∧
      (∀ x, inner ℝ (u x) (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ)) ∧
      (∀ x y, x ≠ y → inner ℝ (u x) (u y) =
        if (∀ L ∈ S, x ∈ L → y ∉ L) then 1 else 0) ∧
      (∀ L ∈ S, ∑ x ∈ L, u x = v0) ∧
      (∑ x : Fin 157, u x = (13 : ℝ) • v0) ∧
      (∀ x, inner ℝ v0 (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ)) ∧
      inner ℝ v0 v0 = 21 ∧
      (∀ w ∈ V, ∀ w' ∈ V,
        ∑ x : Fin 157, inner ℝ w (u x) * inner ℝ w' (u x) =
          12 * inner ℝ w w' + inner ℝ w v0 * inner ℝ w' v0)) →
      let R := univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)
      ∀ (m : ℕ), (m = 20 ∨ m = 21) →
      ∀ (a b : {r // r ∈ R} → Fin m) (G : SimpleGraph (Fin m)),
        (∀ r, a r ≠ b r) →
        (∀ r s, r ≠ s → ({a r, b r} : Finset (Fin m)) ≠ {a s, b s}) →
        (∀ i, ∃ r, i = a r ∨ i = b r) →
        (∀ r s : {r // r ∈ R}, inner ℝ (u r.1) (u s.1) = ∑ i : Fin m,
          (if i = a r ∨ i = b r then (1 : ℝ) else 0) *
          (if i = a s ∨ i = b s then (1 : ℝ) else 0)) →
        (∀ x y, G.Adj x y ↔ ∃ r, (a r = x ∧ b r = y) ∨ (a r = y ∧ b r = x)) →
        G.Connected →
        ∀ (A B : Finset (Fin m)) (i : Fin m), i ∈ A → A ∪ B = univ → Disjoint A B →
        (∀ r, (a r ∈ A ∧ b r ∈ B) ∨ (a r ∈ B ∧ b r ∈ A)) →
        (∀ (x : Fin m) (w : G.Walk x i),
          (-1 : ℝ) ^ w.length = if x ∈ A then (1 : ℝ) else -1) →
        ((A.card + B.card = 20 ∧ 9 ≤ A.card ∧ A.card ≤ 11) ∨
          (A.card + B.card = 21 ∧ 8 ≤ A.card ∧ A.card ≤ 13)) →
        ∃ w ∈ V, inner ℝ w w = 1 ∧ inner ℝ w v0 = 1 ∧
          ∀ x, ∃ k : ℤ, inner ℝ w (u x) = (k : ℝ)) := by
  classical
  intro S hc hs hm hn V u v F R m sz a b G ab _dist _active gram adj conn
    A B i hi cover disj _cross walk sizes
  have countAB := congrArg Finset.card cover
  rw [card_union_of_disjoint disj, card_univ, Fintype.card_fin] at countAB
  by_cases rem : (A.card + B.card = 20 ∧ (A.card = 9 ∨ A.card = 11)) ∨
          (A.card + B.card = 21 ∧ (A.card = 9 ∨ A.card = 12))
  · exact hard S hc hs hm hn V u v F m sz a b G ab _dist _active gram adj conn
      A B i hi cover disj _cross walk rem
  obtain ⟨dim,hu,hv,diag,off,_lines,_total,vu,vv,_tight⟩ := F
  let U : Fin 157 → V := fun x => ⟨u x, hu x⟩
  let v' : V := ⟨v,hv⟩
  let d := fun x : Fin 157 => 13 - (S.filter (x ∈ ·)).card
  have root (r : {r // r ∈ R}) : inner ℝ v' (U r.val) = 2 := by
    change inner ℝ v (u r.val) = 2
    rw [vu, (mem_filter.mp r.property).2]
    norm_num
  obtain ⟨e,ev,edge⟩ := coords dim sz v' (fun r : {r // r ∈ R} => U r.val) a b ab vv root gram
  let Y : Fin 157 → (Fin m ⊕ Fin (21-m)) → ℝ := fun x j => e (U x) j
  have pair (x y : Fin 157) : (∑ j, Y x j * Y y j) = inner ℝ (u x) (u y) := by
    exact (dot_real (e (U x)) (e (U y))).symm.trans (e.inner_map_map (U x) (U y))
  have intG (x y : Fin 157) : ∃ k : ℤ, inner ℝ (u x) (u y) = k := by
    by_cases h : x = y
    · subst y
      exact ⟨(d x : ℤ),by rw [diag]; simp [d]⟩
    rw [off x y h]
    split
    · exact ⟨1,by norm_num⟩
    · exact ⟨0,by norm_num⟩
  have mass (x : Fin 157) : ∑ j, Y x j = (d x : ℝ) := by
    have h := e.inner_map_map v' (U x)
    rw [dot_real] at h
    simp_rw [ev, one_mul] at h
    exact h.trans (vu x)
  have norm (x : Fin 157) : ∑ j, (Y x j)^2 = (d x : ℝ) := by
    simp_rw [sq]
    exact (pair x x).trans (diag x)
  have edges (x : Fin 157) (r : {r // r ∈ R}) :
      ∃ k : ℤ, Y x (.inl (a r)) + Y x (.inl (b r)) = k := by
    obtain ⟨k,hk⟩ := intG r.val x
    exact ⟨k,(edge r (U x)).symm.trans hk⟩
  have left : ∑ j : Fin m, (Sum.elim (fun i : Fin m => if i ∈ A then (1:ℤ) else -1) (fun _ : Fin (21-m) => (B.card:ℤ)-A.card)) (.inl j) = (A.card : ℤ) - B.card := by
    rw [← cover, sum_union disj]
    have ha : ∀ j ∈ A, (Sum.elim (fun i : Fin m => if i ∈ A then (1:ℤ) else -1) (fun _ : Fin (21-m) => (B.card:ℤ)-A.card)) (.inl j) = 1 := fun j hj => by simp [hj]
    have hb : ∀ j ∈ B, (Sum.elim (fun i : Fin m => if i ∈ A then (1:ℤ) else -1) (fun _ : Fin (21-m) => (B.card:ℤ)-A.card)) (.inl j) = -1 := fun j hj => by
      have no : j ∉ A := fun ha => disjoint_left.mp disj ha hj
      simp [no]
    rw [sum_congr rfl ha, sum_congr rfl hb, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    ring
  have count : ∑ j, (Sum.elim (fun i : Fin m => if i ∈ A then (1:ℤ) else -1) (fun _ : Fin (21-m) => (B.card:ℤ)-A.card)) j =
      (A.card : ℤ) - B.card + ((21-m:ℕ):ℤ)*((B.card:ℤ)-A.card) := by
    rw [Fintype.sum_sum_type, left]
    simp [Sum.elim_inl,Sum.elim_inr]; ring
  have bal (h : m = 20) : ∑ j, (Sum.elim (fun i : Fin m => if i ∈ A then (1:ℤ) else -1) (fun _ : Fin (21-m) => (B.card:ℤ)-A.card)) j = 0 := by rw [count,show 21-m=1 by omega]; norm_num
  choose t z half shift using fun x => residues sz R a b G adj conn A B i walk bal
    (Y x) (d x) (mass x) (edges x)
  have good : ∃ j : (Fin m ⊕ Fin (21-m)), ∀ x, ∃ k : ℤ, Y x j = k := by
    rcases sz with h|h
    · let j : Fin (21-m) := ⟨0,by omega⟩
      refine ⟨.inr j,fun x => ⟨z x (.inr j),?_⟩⟩
      have equal : A.card = B.card := by omega
      simp [shift, equal]
    have card : Fintype.card ((Fin m ⊕ Fin (21-m))) = 21 := by
      simp [h]
    have sign (j : (Fin m ⊕ Fin (21-m))) : (Sum.elim (fun i : Fin m => if i ∈ A then (1:ℤ) else -1) (fun _ : Fin (21-m) => (B.card:ℤ)-A.card)) j = 1 ∨ (Sum.elim (fun i : Fin m => if i ∈ A then (1:ℤ) else -1) (fun _ : Fin (21-m) => (B.card:ℤ)-A.card)) j = -1 := by
      cases j with
      | inl j => simp [Sum.elim_inl,Sum.elim_inr]; exact Classical.em _
      | inr j => have := j.isLt; omega
    have imb : |∑ j, (Sum.elim (fun i : Fin m => if i ∈ A then (1:ℤ) else -1) (fun _ : Fin (21-m) => (B.card:ℤ)-A.card)) j| = 1 ∨ |∑ j, (Sum.elim (fun i : Fin m => if i ∈ A then (1:ℤ) else -1) (fun _ : Fin (21-m) => (B.card:ℤ)-A.card)) j| = 5 := by
      rw [count,show 21-m=0 by omega]
      norm_num
      rw [abs_eq (by norm_num : (0:ℤ) ≤ 1), abs_eq (by norm_num : (0:ℤ) ≤ 5)]
      omega
    refine ⟨.inl i,fun x => ⟨z x (.inl i),?_⟩⟩
    have ht := fifths ((Sum.elim (fun i : Fin m => if i ∈ A then (1:ℤ) else -1) (fun _ : Fin (21-m) => (B.card:ℤ)-A.card))) (z x) (t x) (d x) card sign imb (half x)
      (by simpa only [shift] using mass x) (by simpa only [shift] using norm x)
    simp [shift,ht]
  obtain ⟨j,intj⟩ := good
  let w : (Fin m ⊕ Fin (21-m)) → ℝ := fun l => if l=j then 1 else 0
  have ww : ∑ l, w l*w l = 1 := by simp [w]
  have wv : ∑ l, w l = 1 := by simp [w]
  have wi (x) : ∃ k : ℤ, ∑ l, w l * Y x l = k := by simpa [w,ite_mul] using intj x
  let W : EuclideanSpace ℝ ((Fin m ⊕ Fin (21-m))) := WithLp.toLp 2 w
  let q := e.symm W
  have eq : e q = W := e.apply_symm_apply W
  refine ⟨q.val,q.property,?_,?_,?_⟩
  · change inner ℝ q q = 1
    rw [← e.inner_map_map, eq, dot_real]
    exact ww
  · change inner ℝ q v' = 1
    rw [← e.inner_map_map, eq, dot_real]
    simp_rw [ev,mul_one]
    exact wv
  · intro x
    change ∃ k : ℤ, inner ℝ q (U x) = (k:ℝ)
    rw [← e.inner_map_map, eq, dot_real]
    exact wi x

theorem reduce_136 (cut : (∀ (S : Finset (Finset (Fin 157))), S.card = 136 →
    (∀ b ∈ S, b.card = 13) →
    (∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1) →
    (∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12) →
    ∀ (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
      (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
      (v0 : EuclideanSpace ℝ (Fin 157)),
      (Module.finrank ℝ V = 21 ∧
      (∀ x, u x ∈ V) ∧
      v0 ∈ V ∧
      (∀ x, inner ℝ (u x) (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ)) ∧
      (∀ x y, x ≠ y → inner ℝ (u x) (u y) =
        if (∀ L ∈ S, x ∈ L → y ∉ L) then 1 else 0) ∧
      (∀ L ∈ S, ∑ x ∈ L, u x = v0) ∧
      (∑ x : Fin 157, u x = (13 : ℝ) • v0) ∧
      (∀ x, inner ℝ v0 (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ)) ∧
      inner ℝ v0 v0 = 21 ∧
      (∀ w ∈ V, ∀ w' ∈ V,
        ∑ x : Fin 157, inner ℝ w (u x) * inner ℝ w' (u x) =
          12 * inner ℝ w w' + inner ℝ w v0 * inner ℝ w' v0)) →
      ∀ A B : Finset (Fin 157),
      A ∪ B = univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11) →
      Disjoint A B → A.Nonempty → B.Nonempty →
      (∀ a ∈ A, ∀ b ∈ B, ∃ L ∈ S, a ∈ L ∧ b ∈ L) →
      (∀ x : Fin 157, 13 - (S.filter (x ∈ ·)).card ≤ 3) →
      (A ∪ B).card = 63 →
      (univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 10)).card = 49 →
      (∀ x ∈ A ∪ B, (univ.filter (fun y : Fin 157 => (S.filter (y ∈ ·)).card = 11 ∧
        y ≠ x ∧ ∀ L ∈ S, x ∈ L → y ∉ L)).card = 10) →
      (∀ L ∈ S, (A ∩ L).card * B.card = (B ∩ L).card * A.card) →
      ∃ w ∈ V, inner ℝ w w = 1 ∧ inner ℝ w v0 = 1 ∧
        ∀ x, ∃ k : ℤ, inner ℝ w (u x) = (k : ℝ))) (hard : (∀ (S : Finset (Finset (Fin 157))), S.card = 136 →
    (∀ b ∈ S, b.card = 13) →
    (∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1) →
    (∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12) →
    ∀ (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
      (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
      (v0 : EuclideanSpace ℝ (Fin 157)),
      (Module.finrank ℝ V = 21 ∧
      (∀ x, u x ∈ V) ∧
      v0 ∈ V ∧
      (∀ x, inner ℝ (u x) (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ)) ∧
      (∀ x y, x ≠ y → inner ℝ (u x) (u y) =
        if (∀ L ∈ S, x ∈ L → y ∉ L) then 1 else 0) ∧
      (∀ L ∈ S, ∑ x ∈ L, u x = v0) ∧
      (∑ x : Fin 157, u x = (13 : ℝ) • v0) ∧
      (∀ x, inner ℝ v0 (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ)) ∧
      inner ℝ v0 v0 = 21 ∧
      (∀ w ∈ V, ∀ w' ∈ V,
        ∑ x : Fin 157, inner ℝ w (u x) * inner ℝ w' (u x) =
          12 * inner ℝ w w' + inner ℝ w v0 * inner ℝ w' v0)) →
      let R := univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)
      ∀ (m : ℕ), (m = 20 ∨ m = 21) →
      ∀ (a b : {r // r ∈ R} → Fin m) (G : SimpleGraph (Fin m)),
        (∀ r, a r ≠ b r) →
        (∀ r s, r ≠ s → ({a r, b r} : Finset (Fin m)) ≠ {a s, b s}) →
        (∀ i, ∃ r, i = a r ∨ i = b r) →
        (∀ r s : {r // r ∈ R}, inner ℝ (u r.1) (u s.1) = ∑ i : Fin m,
          (if i = a r ∨ i = b r then (1 : ℝ) else 0) *
          (if i = a s ∨ i = b s then (1 : ℝ) else 0)) →
        (∀ x y, G.Adj x y ↔ ∃ r, (a r = x ∧ b r = y) ∨ (a r = y ∧ b r = x)) →
        G.Connected →
        ∀ (A B : Finset (Fin m)) (i : Fin m), i ∈ A → A ∪ B = univ → Disjoint A B →
        (∀ r, (a r ∈ A ∧ b r ∈ B) ∨ (a r ∈ B ∧ b r ∈ A)) →
        (∀ (x : Fin m) (w : G.Walk x i),
          (-1 : ℝ) ^ w.length = if x ∈ A then (1 : ℝ) else -1) →
        ((A.card + B.card = 20 ∧ (A.card = 9 ∨ A.card = 11)) ∨
          (A.card + B.card = 21 ∧ (A.card = 9 ∨ A.card = 12))) →
        ∃ w ∈ V, inner ℝ w w = 1 ∧ inner ℝ w v0 = 1 ∧
          ∀ x, ∃ k : ℤ, inner ℝ w (u x) = (k : ℝ))) : (∀ S : Finset (Finset (Fin 157)), S.card = 136 →
    (∀ b ∈ S, b.card = 13) →
    (∀ b ∈ S, ∀ c ∈ S, b ≠ c → ∃! x, x ∈ b ∧ x ∈ c) →
    (∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12) →
    ∃ T : Finset (Finset (Fin 157)), S ⊆ T ∧ T.card = 137 ∧
      (∀ b ∈ T, b.card = 13) ∧ ∀ b ∈ T, ∀ c ∈ T, b ≠ c → ∃! x, x ∈ b ∧ x ∈ c) :=
  reduce_cases cut (reduce_splits hard)
end Seed136Frame

-- Extend136

/- Arithmetic lemmas for EXTEND136.md. These do not assume a Lean
   formalization of the frame construction or the ADE classification. -/
namespace Extend136

theorem costs (d r : Int) (lo : 3 ≤ d) (hi : d ≤ 9) (hr : 0 ≤ r) :
    (r ≤ d - 3 → (5 - 3*r - d) % 2 = 0 →
      (d = 3 ∧ r = 0) ∨ 3*d*(d-2) - (5-3*r)^2 ≥ 20) ∧
    (r ≤ d - 4 → (-2 + 3*r - d) % 2 = 0 →
      3*d*(d-2) - (-2+3*r)^2 ≥ 20) := by
  have finite : ∀ i j : Fin 10,
      let x : Int := i.val
      let y : Int := j.val
      3 ≤ x →
      (y ≤ x - 3 → (5 - 3*y - x) % 2 = 0 →
       (x = 3 ∧ y = 0) ∨ 3*x*(x-2) - (5-3*y)^2 ≥ 20) ∧
      (y ≤ x - 4 → (-2 + 3*y - x) % 2 = 0 →
       3*x*(x-2) - (-2+3*y)^2 ≥ 20) := by decide
  by_cases h : r ≤ d - 3
  · have a := finite ⟨d.toNat, by omega⟩ ⟨r.toNat, by omega⟩
    simp only [Int.toNat_of_nonneg (show 0 ≤ d by omega), Int.toNat_of_nonneg hr] at a
    exact a lo
  · constructor <;> intro h' <;> omega

theorem shifts (P M : Nat) (s : ((P : Int) - M) % 3 = 0)
    (q : (P + M) % 3 = 0) : P % 3 = 0 ∧ M % 3 = 0 := by
  omega

theorem remaining (P M k : Nat) (special : k ≤ 4) (subset : k ≤ P)
    (pos : P % 3 = 0) (neg : M % 3 = 0)
    (budget : 20*(P+M) ≤ 180+36*k)
    (companions : k > 0 → 20+k ≤ 2*M+P) :
    (k = 0 ∧ (P+M = 0 ∨ P+M = 3 ∨ P+M = 6 ∨ P+M = 9)) ∨
      (k = 4 ∧ P = 6 ∧ M = 9) := by omega

theorem repeated_pair {Point Block : Type}
    (on : Point → Block → Prop)
    (p q : Point) (unique : ∀ l m, on p l → on q l → on p m → on q m → l = m)
    (x y : Point) (apart : ∀ l, on x l → on y l → False)
    (hx : ∃ l, on x l ∧ on p l ∧ on q l)
    (hy : ∃ m, on y m ∧ on p m ∧ on q m) : False := by
  obtain ⟨l, xl, pl, ql⟩ := hx
  obtain ⟨m, ym, pm, qm⟩ := hy
  have eq := unique l m pl ql pm qm
  subst m
  exact apart l xl ym

-- A point can cover at most one block per opposite companion
-- plus one per two remaining same-sign companions.
theorem no_special (P M : Nat) (pos : P % 3 = 0) (neg : M % 3 = 0)
    (budget : 20*(P+M) ≤ 180)
    (plus : P > 0 → M + (P-1)/2 ≤ 5 → 48*P ≤ 147)
    (minus : M > 0 → P + (M-1)/2 ≤ 5 → 48*M ≤ 147)
    (tiny : P+M ≤ 3 → P+M = 0) (few : P+M ≤ 6 → 48*(P+M) ≤ 147) : P+M = 0 := by
  omega

theorem forced_pair (positive negative : Nat)
    (other : positive ≤ 2) (opposite : negative ≤ 9)
    (cover : 20 ≤ positive + 2*negative) :
    positive = 2 ∧ negative = 9 := by omega

theorem pad_count (n budget : Nat)
    (low : 3*n + budget = 147)
    (high : 1024*63 ≤ 11*(252*n+16*budget)) : 18 ≤ n := by omega

end Extend136

-- Seed136Cost
namespace Seed136Frame
open Finset

lemma shift_cost {ι : Type} [Fintype ι] (s z : ι → ℤ) (d : ℕ) (t : ℤ)
    (sign : ∀ j, s j = 1 ∨ s j = -1)
    (hd : d ≤ 9) (rangeT : -1 ≤ t ∧ t ≤ 1)
    (mass : ∑ j, z j = (d:ℤ)-t)
    (norm : 9*(∑ j, z j^2)+6*t*(∑ j, s j*z j)+21*t^2=9*(d:ℤ))
    (modZero : t = 0 → (∑ j, s j*z j) % 3 = 0) :
    let y := (∑ j, s j*z j)+7*t
    (y+t)%3 = 0 ∧ (t ≠ 0 → d ≤ 3 → t = 1 ∧ d = 3) ∧
    (20*(if t=0 then 0 else 1) ≤ 3*(d:ℤ)*(d-2:ℤ)-y^2 + 36*(if t=1 ∧ d=3 then 1 else 0)) ∧
    (t=1 → d=3 → (∀ j, z j=0 ∨ z j=1) ∧ (∑ j, z j)=2 ∧ (∑ j, s j*z j) = -2) := by
  classical
  intro y
  have each (j : ι) : 0 ≤ z j^2-z j := by
    rcases le_or_gt (z j) 0 with h|h
    · nlinarith
    · have : 1 ≤ z j := by omega
      nlinarith
  have lo := sum_nonneg (s := univ) (fun j _ => each j)
  have even : 2 ∣ ∑ j, (z j^2-z j) := by
    apply dvd_sum
    intro j _
    rw [sq, ← mul_sub_one]
    rcases Int.even_or_odd (z j) with ⟨k,h⟩|⟨k,h⟩
    · exact dvd_mul_of_dvd_left (by omega) _
    · exact dvd_mul_of_dvd_right (by omega) _
  obtain ⟨r,hr⟩ := even
  have nr : 0 ≤ r := by omega
  rw [sum_sub_distrib,mass] at hr
  have parity : 2 ∣ (∑ j, s j*z j) - ∑ j, z j := by
    rw [← sum_sub_distrib]
    apply dvd_sum
    intro j _
    rcases sign j with h|h <;> rw [h] <;> omega
  rw [mass] at parity
  have plus : (∑ j, s j*z j) ≤ ∑ j, z j^2 := by
    apply sum_le_sum
    intro j _
    rcases sign j with h|h
    · rw [h,one_mul]; linarith [each j]
    rw [h,neg_one_mul]
    rcases le_or_gt (z j) (-1) with g|g
    · nlinarith
    · have : 0 ≤ z j := by omega
      nlinarith
  have minus : -(∑ j, s j*z j) ≤ ∑ j, z j^2 := by
    rw [← sum_neg_distrib]
    apply sum_le_sum
    intro j _
    rcases sign j with h|h
    · rw [h,one_mul]
      rcases le_or_gt (z j) (-1) with g|g
      · nlinarith
      · have : 0 ≤ z j := by omega
        nlinarith
    rw [h,neg_one_mul,neg_neg]; linarith [each j]
  rcases show t = 0 ∨ t = 1 ∨ t = -1 by omega with h|h|h
  · subst t
    norm_num at norm
    have mm := modZero rfl
    have hy : y = ∑ j, s j*z j := by simp [y]
    have hy1 : -(d:ℤ) ≤ y := by omega
    have hy2 : y ≤ d := by omega
    refine ⟨by omega,by simp,?_,by simp⟩
    norm_num
    by_cases small : d ≤ 2
    · have : y = 0 := by omega
      have hn : d ≠ 1 := by omega
      rw [this]; interval_cases d <;> norm_num at *
    have dl : (3:ℤ) ≤ d := by omega
    nlinarith [mul_nonneg (sub_nonneg.mpr hy2) (sub_nonneg.mpr hy1)]
  · subst t
    norm_num at norm
    have hy : y=5-3*r := by unfold y; omega
    have dr : r ≤ (d:ℤ)-3 := by omega
    have cost := (Extend136.costs d r (by omega) (by omega) nr).1 dr (by omega)
    refine ⟨by omega,by omega,?_,?_⟩
    · rw [hy]
      by_cases q : d = 3
      · have : r = 0 := by omega
        subst d; subst r; norm_num
      rw [if_neg (by decide : ¬ (1:ℤ) = 0),if_neg (by simp [q] : ¬ ((1:ℤ) = 1 ∧ d = 3))]
      omega
    · intro _ eq
      have hz : ∑ j, (z j^2-z j) = 0 := by rw [sum_sub_distrib,mass]; omega
      refine ⟨?_,by omega,by omega⟩
      intro j
      have h1 := (sum_eq_zero_iff_of_nonneg (fun j _ => each j)).mp hz j (mem_univ _)
      rw [sq, ← mul_sub_one, mul_eq_zero] at h1
      omega
  · subst t
    norm_num at norm
    have hy : y= -2+3*r := by unfold y; omega
    have dr : r ≤ (d:ℤ)-4 := by omega
    have cost := (Extend136.costs d r (by omega) (by omega) nr).2 dr (by omega)
    refine ⟨by omega,by omega,?_,by norm_num⟩
    rw [hy]
    norm_num
    linarith

end Seed136Frame

-- Seed136Pairs

namespace Seed136Frame
open Finset

/- The shifted triples have disjoint binary supports and are mutually
unjoined. Weight each coordinate by one minus its sign to count the
available negative axes without explicitly choosing the pairs. -/
theorem special_pairs {ι : Type} [Fintype ι]
    (S : Finset (Finset (Fin 157))) (K : Finset (Fin 157))
    (s : ι → ℤ) (z : Fin 157 → ι → ℤ)
    (card : Fintype.card ι = 21)
    (sign : ∀ j, s j = 1 ∨ s j = -1) (sumS : ∑ j, s j = 3)
    (binary : ∀ x ∈ K, ∀ j, z x j = 0 ∨ z x j = 1)
    (mass : ∀ x ∈ K, ∑ j, z x j = 2)
    (dot : ∀ x ∈ K, ∑ j, s j*z x j = -2)
    (gram : ∀ x ∈ K, ∀ y ∈ K, x ≠ y →
      (∑ j, (3*z x j+s j)*(3*z y j+s j)) =
        if (∀ L ∈ S, x ∈ L → y ∉ L) then 9 else 0) :
    K.card ≤ 4 ∧ ∀ b ∈ S, (b ∩ K).card ≤ 1 := by
  classical
  have pair (x : Fin 157) (hx : x ∈ K) (y : Fin 157) (hy : y ∈ K) (ne : x ≠ y) :
      (∀ L ∈ S, x ∈ L → y ∉ L) ∧ ∀ j, z x j * z y j = 0 := by
    have expand (j : ι) : (3*z x j+s j)*(3*z y j+s j) =
        9*(z x j*z y j) + 3*(s j*z x j) + 3*(s j*z y j) + 1 := by
      rcases sign j with h|h <;> rw [h] <;> ring
    have g := gram x hx y hy ne
    simp_rw [expand, sum_add_distrib, ← mul_sum, dot x hx, dot y hy,
      sum_const, card_univ, card] at g
    have nn (j : ι) (_ : j ∈ univ) : 0 ≤ z x j*z y j :=
      mul_nonneg (by rcases binary x hx j with h|h <;> simp [h])
        (by rcases binary y hy j with h|h <;> simp [h])
    have total := sum_nonneg nn
    have absent : ∀ L ∈ S, x ∈ L → y ∉ L := by
      by_contra bad
      rw [if_neg bad] at g
      norm_num at g
      linarith
    rw [if_pos absent] at g
    norm_num at g
    refine ⟨absent, fun j => ?_⟩
    have le := single_le_sum nn (mem_univ j)
    linarith [nn j (mem_univ j)]
  have used (j : ι) : ∑ x ∈ K, z x j ≤ 1 := by
    by_cases some : ∃ x ∈ K, z x j = 1
    · obtain ⟨x,hx,one⟩ := some
      rw [sum_eq_single_of_mem x hx, one]
      intro y hy ne
      simpa [one] using (pair x hx y hy ne.symm).2 j
    push Not at some
    have zero : ∀ x ∈ K, z x j = 0 := fun x hx =>
      (binary x hx j).resolve_right (some x hx)
    rw [sum_eq_zero zero]
    norm_num
  have weight (x : Fin 157) (hx : x ∈ K) : ∑ j, (1 - s j)*z x j = 4 := by
    simp_rw [sub_mul, one_mul, sum_sub_distrib, mass x hx, dot x hx]
    norm_num
  constructor
  · have cap := sum_le_sum (s := univ) (fun j _ =>
      mul_le_mul_of_nonneg_left (used j)
        (show 0 ≤ 1 - s j by rcases sign j with h|h <;> simp [h]))
    simp_rw [mul_sum, mul_one] at cap
    rw [sum_comm, sum_congr rfl weight, sum_sub_distrib, sumS, sum_const, sum_const,
      card_univ, card, nsmul_eq_mul, nsmul_eq_mul] at cap
    omega
  · intro b hb
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨xb,xk⟩ := mem_inter.mp hx
    obtain ⟨yb,yk⟩ := mem_inter.mp hy
    by_contra ne
    exact (pair x xk y yk ne).1 b hb xb yb

end Seed136Frame

-- Seed136Companions

/- The order-12 incidence argument for third-integral shifts in EXTEND136.md.
   P and M are the two shift classes. K consists of the positive shifts of
   deficit three. No geometry beyond the explicit hypotheses is used. -/
namespace Seed136Companions
open Finset

variable {α : Type*} [DecidableEq α] {S : Finset (Finset α)} {P M K : Finset α}


/- The blocks through x cannot reuse any companion outside x. -/
lemma incidence_le
    (meet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    {x : α} {A : Finset α} (hx : x ∉ A) :
    ∑ b ∈ S.filter (x ∈ ·), (b ∩ A).card ≤ A.card := by
  classical
  have hd : ((S.filter (x ∈ ·)) : Set (Finset α)).PairwiseDisjoint
      fun b => b ∩ A := by
    intro b hb c hc hbc
    obtain ⟨hb', xb⟩ := mem_filter.mp hb
    obtain ⟨hc', xc⟩ := mem_filter.mp hc
    apply disjoint_left.mpr
    intro y hy hy'
    have h := card_eq_one_iff_existsUnique.mp (meet b hb' c hc' hbc)
    have eq : y = x := h.unique
      (mem_inter.mpr ⟨(mem_inter.mp hy).1, (mem_inter.mp hy').1⟩)
      (mem_inter.mpr ⟨xb, xc⟩)
    exact hx (eq ▸ (mem_inter.mp hy).2)
  rw [← card_biUnion hd]
  exact card_le_card (by
    intro y hy
    obtain ⟨b, _, h⟩ := mem_biUnion.mp hy
    exact (mem_inter.mp h).2)

/- A block through x either meets M or contains two other positive
    companions. The special set K can also be chosen to be just {x}. -/
lemma companions
    (meet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (shift : ∀ b ∈ S, (b ∩ P).card % 3 = (b ∩ M).card % 3)
    (dis : Disjoint P M) (sub : K ⊆ P)
    (apart : ∀ b ∈ S, (b ∩ K).card ≤ 1)
    {x : α} (hx : x ∈ K) :
    2 * (S.filter (x ∈ ·)).card + K.card ≤ 2 * M.card + P.card := by
  have hm := incidence_le meet (disjoint_left.mp dis (sub hx))
  have hp := incidence_le (x := x) (A := P \ K) meet
    (fun h => (mem_sdiff.mp h).2 hx)
  have h : ∑ _b ∈ S.filter (x ∈ ·), 2 ≤
      ∑ b ∈ S.filter (x ∈ ·), (2 * (b ∩ M).card + (b ∩ (P \ K)).card) := by
    apply sum_le_sum
    intro b hb
    obtain ⟨hb', xb⟩ := mem_filter.mp hb
    have hs := shift b hb'
    have hpos : 0 < (b ∩ P).card := card_pos.mpr ⟨x, mem_inter.mpr ⟨xb, sub hx⟩⟩
    have ha := apart b hb'
    have hdiff : b ∩ (P \ K) = (b ∩ P) \ (b ∩ K) := by ext; simp; tauto
    rw [hdiff, card_sdiff_of_subset (inter_subset_inter (Subset.refl b) sub)]
    omega
  rw [sum_const, smul_eq_mul, sum_add_distrib, ← mul_sum] at h
  rw [card_sdiff_of_subset sub] at hp
  have hsub := card_le_card sub
  omega

/- Ten old blocks through a special point and nine negatives give a
    block avoiding M. Both remaining positives must be on that block. -/
lemma pair_block
    (meet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (shift : ∀ b ∈ S, (b ∩ P).card % 3 = (b ∩ M).card % 3)
    (dis : Disjoint P M) (sub : K ⊆ P)
    (apart : ∀ b ∈ S, (b ∩ K).card ≤ 1)
    (kp : (P \ K).card = 2) (mc : M.card = 9)
    {x : α} (hx : x ∈ K) (deg : (S.filter (x ∈ ·)).card = 10) :
    ∃ b ∈ S, x ∈ b ∧ P \ K ⊆ b := by
  have hm := incidence_le meet (disjoint_left.mp dis (sub hx))
  have he : ∃ b ∈ S.filter (x ∈ ·), (b ∩ M).card = 0 := by
    by_contra! h
    have hle : ∑ _b ∈ S.filter (x ∈ ·), 1 ≤ ∑ b ∈ S.filter (x ∈ ·), (b ∩ M).card :=
      sum_le_sum fun b hb => Nat.one_le_iff_ne_zero.mpr (h b hb)
    rw [sum_const, smul_eq_mul, mul_one] at hle
    omega
  obtain ⟨b, hb, he⟩ := he
  obtain ⟨hb', xb⟩ := mem_filter.mp hb
  refine ⟨b,hb',xb,?_⟩
  have hs := shift b hb'
  have hpos : 0 < (b ∩ P).card := card_pos.mpr ⟨x, mem_inter.mpr ⟨xb, sub hx⟩⟩
  have ha := apart b hb'
  have heq : b ∩ (P \ K) = P \ K := by
    apply eq_of_subset_of_card_le inter_subset_right
    have hdiff : b ∩ (P \ K) = (b ∩ P) \ (b ∩ K) := by ext; simp; tauto
    rw [hdiff, card_sdiff_of_subset (inter_subset_inter (Subset.refl b) sub)]
    omega
  exact fun y hy => (mem_inter.mp (heq.symm ▸ hy : y ∈ b ∩ (P \ K))).1

theorem no_four_special
    (meet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (shift : ∀ b ∈ S, (b ∩ P).card % 3 = (b ∩ M).card % 3)
    (dis : Disjoint P M) (sub : K ⊆ P)
    (apart : ∀ b ∈ S, (b ∩ K).card ≤ 1)
    (special : ∀ x ∈ K, (S.filter (x ∈ ·)).card = 10)
    (kc : K.card = 4) (pc : P.card = 6) (mc : M.card = 9) : False := by
  have kp : (P \ K).card = 2 := by rw [card_sdiff_of_subset sub, kc, pc]
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (show 1 < K.card by omega)
  obtain ⟨b,hb,xb,hbp⟩ := pair_block meet shift dis sub apart kp mc hx (special x hx)
  obtain ⟨c,hc,yc,hcp⟩ := pair_block meet shift dis sub apart kp mc hy (special y hy)
  have eq : b = c := by
    by_contra hne
    have hle := card_le_card (subset_inter hbp hcp)
    rw [meet b hb c hc hne, kp] at hle
    omega
  subst c
  have hgt : 1 < (b ∩ K).card :=
    one_lt_card.mpr ⟨x, mem_inter.mpr ⟨xb,hx⟩, y, mem_inter.mpr ⟨yc,hy⟩, hxy⟩
  exact (not_lt.mpr (apart b hb)) hgt

/- Each point needs distinct companions, including those of larger
    deficit. Every block contains at most one copy of the point. -/
lemma point_companions
    (meet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (shift : ∀ b ∈ S, (b ∩ P).card % 3 = (b ∩ M).card % 3)
    (dis : Disjoint P M) {x : α} (hx : x ∈ P) :
    2 * (S.filter (x ∈ ·)).card + 1 ≤ 2 * M.card + P.card := by
  have hsub : ({x} : Finset α) ⊆ P := singleton_subset_iff.mpr hx
  have ha : ∀ b ∈ S, (b ∩ ({x} : Finset α)).card ≤ 1 := fun b _ => by
    simpa using card_le_card (inter_subset_right (s₁ := b) (s₂ := ({x} : Finset α)))
  simpa using companions meet shift dis hsub ha (mem_singleton_self x)


/- Six points on at most five blocks each would exceed the entire
    deficit budget for 136 blocks. -/
lemma few_low_degree {A U : Finset α}
    (budget : ∑ x ∈ U, (((13 - (S.filter (x ∈ ·)).card) * (11 - (S.filter (x ∈ ·)).card)) : ℕ) ≤ 147)
    (sub : A ⊆ U) (low : ∀ x ∈ A, (S.filter (x ∈ ·)).card ≤ 5) : A.card ≤ 3 := by
  have h : ∑ _x ∈ A, 48 ≤ ∑ x ∈ A, (((13 - (S.filter (x ∈ ·)).card) * (11 - (S.filter (x ∈ ·)).card)) : ℕ) := by
    apply sum_le_sum
    intro x hx
    have hx' := low x hx
    exact Nat.mul_le_mul (show 8 ≤ 13 - (S.filter (x ∈ ·)).card by omega)
      (show 6 ≤ 11 - (S.filter (x ∈ ·)).card by omega)
  have hu := sum_le_sum_of_subset (f := fun x => (13 - (S.filter (x ∈ ·)).card) * (11 - (S.filter (x ∈ ·)).card)) sub
  rw [sum_const, smul_eq_mul] at h
  omega

/- Under the two budget bounds, separation of deficit-three
    positives rules out every nonempty pair of fractional classes. -/
theorem no_shifts
    (meet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (shift : ∀ b ∈ S, (b ∩ P).card % 3 = (b ∩ M).card % 3)
    (dis : Disjoint P M) (sub : K ⊆ P)
    (apart : ∀ b ∈ S, (b ∩ K).card ≤ 1)
    (special : ∀ x ∈ K, (S.filter (x ∈ ·)).card = 10)
    (bound : K.card ≤ 4) (pc : P.card % 3 = 0) (mc : M.card % 3 = 0)
    (weight : 20 * (P.card + M.card) ≤ 180 + 36 * K.card)
    (lower : ∀ x ∈ P ∪ M, 4 ≤ (S.filter (x ∈ ·)).card)
    (budget : ∑ x ∈ P ∪ M, (((13 - (S.filter (x ∈ ·)).card) * (11 - (S.filter (x ∈ ·)).card)) : ℕ) ≤ 147) : P.card + M.card = 0 := by
  by_cases hk : 0 < K.card
  · obtain ⟨x,hx⟩ := card_pos.mp hk
    have h := companions meet shift dis sub apart hx
    rw [special x hx] at h
    have hsub := card_le_card sub
    exact (no_four_special meet shift dis sub apart special (by omega) (by omega)
      (by omega)).elim
  have hp := fun x hx => point_companions meet shift dis (x := x) hx
  have hm := fun x hx =>
    point_companions meet (fun b hb => (shift b hb).symm) dis.symm (x := x) hx
  have ps : P.card ≤ 3 := by
    by_contra! h
    apply not_le_of_gt h
    apply few_low_degree budget subset_union_left
    intro x hx
    have h' := hp x hx
    omega
  have ms : M.card ≤ 3 := by
    by_contra! h
    apply not_le_of_gt h
    apply few_low_degree budget subset_union_right
    intro x hx
    have h' := hm x hx
    omega
  have total : (P ∪ M).card ≤ 3 := by
    apply few_low_degree budget (Subset.refl _)
    intro x hx
    rcases mem_union.mp hx with h|h
    · have h' := hp x h
      omega
    · have h' := hm x h
      omega
  rw [card_union_of_disjoint dis] at total
  by_contra hne
  obtain ⟨x,hx⟩ := card_pos.mp
    (show 0 < (P ∪ M).card by rw [card_union_of_disjoint dis]; omega)
  have hmin := lower x hx
  rcases mem_union.mp hx with h|h
  · have h' := hp x h
    omega
  · have h' := hm x h
    omega

end Seed136Companions

-- Seed136Totals

/- Passing from the scalar moment identities for third-integral coordinates
   to the finite incidence contradiction in Seed136Companions. -/
namespace Seed136Frame
open Finset

private lemma signed_card (t : Fin 157 → ℤ) (rangeT : ∀ x, -1 ≤ t x ∧ t x ≤ 1)
    (b : Finset (Fin 157)) :
    (∑ x ∈ b, t x) =
    ((b.filter fun x => t x = 1).card : ℤ) - ((b.filter fun x => t x = -1).card : ℤ) := by
  rw [natCast_card_filter, natCast_card_filter, ← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  have h := rangeT x
  split_ifs <;> omega

private lemma squared_card (t : Fin 157 → ℤ) (rangeT : ∀ x, -1 ≤ t x ∧ t x ≤ 1) :
    (∑ x, t x ^ 2) =
    ((univ.filter fun x => t x = 1).card : ℤ) +
    ((univ.filter fun x => t x = -1).card : ℤ) := by
  rw [natCast_card_filter, natCast_card_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  have h := rangeT x
  have h' : t x = -1 ∨ t x = 0 ∨ t x = 1 := by omega
  rcases h' with a|a|a <;> norm_num [a]

private lemma totals_mod (t y : Fin 157 → ℤ)
    (rangeT : ∀ x, -1 ≤ t x ∧ t x ≤ 1)
    (modY : ∀ x, (y x + t x) % 3 = 0)
    (mass : ∑ x, y x = 39) (norm : ∑ x, (y x)^2 = 261) :
    (univ.filter fun x => t x = 1).card % 3 = 0 ∧
    (univ.filter fun x => t x = -1).card % 3 = 0 := by
  have h : ∀ x, (3 : ℤ) ∣ y x + t x := fun x => Int.dvd_of_emod_eq_zero (modY x)
  have h1 : (3 : ℤ) ∣ ∑ x, (y x + t x) := dvd_sum fun x _ => h x
  have h2 : (3 : ℤ) ∣ ∑ x, (y x ^ 2 - t x ^ 2) := by
    apply dvd_sum
    intro x _
    rw [sq_sub_sq]
    exact dvd_mul_of_dvd_left (h x) _
  rw [sum_add_distrib, mass, signed_card t rangeT] at h1
  rw [sum_sub_distrib, norm, squared_card t rangeT] at h2
  omega

private lemma totals_budget {S : Finset (Finset (Fin 157))}
    (d : Fin 157 → ℕ) (hd : ∀ x, d x = 13 - (S.filter (x ∈ ·)).card)
    (budget : ∑ x, (d x:ℤ)*(d x-2:ℤ) = 147) (ne : ∀ x, d x ≠ 1)
    (U : Finset (Fin 157)) :
    ∑ x ∈ U, (((13 - (S.filter (x ∈ ·)).card) * (11 - (S.filter (x ∈ ·)).card)) : ℕ) ≤ 147 := by
  have h : (∑ x, ((((13 - (S.filter (x ∈ ·)).card) * (11 - (S.filter (x ∈ ·)).card)) : ℕ) : ℤ)) = 147 := by
    rw [← budget]
    apply sum_congr rfl
    intro x _
    have he : (((13 - (S.filter (x ∈ ·)).card) * (11 - (S.filter (x ∈ ·)).card)) : ℕ) = d x * (d x - 2) := by
      rw [hd x, Nat.sub_sub]
      congr 1
      omega
    rw [he]
    by_cases hz : d x = 0
    · simp [hz]
    have hn := ne x
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ d x)]
    norm_num
  have h' : (∑ x, (((13 - (S.filter (x ∈ ·)).card) * (11 - (S.filter (x ∈ ·)).card)) : ℕ)) = 147 := by exact_mod_cast h
  exact le_trans (sum_le_sum_of_subset (subset_univ U)) h'.le

theorem totals {S : Finset (Finset (Fin 157))}
    (d : Fin 157 → ℕ) (t y : Fin 157 → ℤ)
    (meet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (hd : ∀ x, d x = 13 - (S.filter (x ∈ ·)).card)
    (upper : ∀ x, d x ≤ 9) (rangeT : ∀ x, -1 ≤ t x ∧ t x ≤ 1)
    (lines : ∀ b ∈ S, (∑ x ∈ b, t x) % 3 = 0)
    (modY : ∀ x, (y x + t x) % 3 = 0)
    (mass : ∑ x, y x = 39) (norm : ∑ x, (y x)^2 = 261)
    (budget : ∑ x, (d x:ℤ)*(d x-2:ℤ) = 147) (ne : ∀ x, d x ≠ 1)
    (special : ∀ x, t x ≠ 0 → d x ≤ 3 → t x = 1 ∧ d x = 3)
    (weight : ∀ x, 20*(if t x = 0 then 0 else 1) ≤
      3*(d x:ℤ)*(d x-2:ℤ)-y x^2 + 36*(if t x = 1 ∧ d x = 3 then 1 else 0))
    (bound : (univ.filter fun x => t x = 1 ∧ d x = 3).card ≤ 4)
    (apart : ∀ b ∈ S, (b ∩ (univ.filter fun x => t x = 1 ∧ d x = 3)).card ≤ 1) :
    ∀ x, t x = 0 := by
  let P := univ.filter fun x => t x = 1
  let M := univ.filter fun x => t x = -1
  let K := univ.filter fun x => t x = 1 ∧ d x = 3
  have shift : ∀ b ∈ S, (b ∩ P).card % 3 = (b ∩ M).card % 3 := by
    intro b hb
    have l := lines b hb
    rw [signed_card t rangeT] at l
    have hp : b ∩ P = b.filter fun x => t x = 1 := by ext; simp [P]
    have hm : b ∩ M = b.filter fun x => t x = -1 := by ext; simp [M]
    rw [hp, hm]
    omega
  have dis : Disjoint P M := by
    apply disjoint_left.mpr
    intro x hx hm
    have hp : t x = 1 := (mem_filter.mp hx).2
    have hn : t x = -1 := (mem_filter.mp hm).2
    omega
  have sub : K ⊆ P := fun _ hx => mem_filter.mpr
    ⟨mem_univ _,(mem_filter.mp hx).2.1⟩
  have sp : ∀ x ∈ K, (S.filter (x ∈ ·)).card = 10 := by
    intro x hx
    have he : d x = 3 := (mem_filter.mp hx).2.2
    rw [hd x] at he
    omega
  have lo : ∀ x ∈ P ∪ M, 4 ≤ (S.filter (x ∈ ·)).card := by
    intro x _
    have hu := upper x
    rw [hd x] at hu
    omega
  have wt : 20 * (P.card + M.card) ≤ 180 + 36 * K.card := by
    have h : ∑ x, (20 : ℤ) * (t x)^2 ≤
        ∑ x, (3 * ((d x:ℤ) * (d x - 2:ℤ)) - y x^2 +
          36 * (if t x = 1 ∧ d x = 3 then 1 else 0)) := by
      apply sum_le_sum
      intro x _
      rw [← mul_assoc]
      have ht := rangeT x
      have he : (t x)^2 = (if t x = 0 then 0 else 1 : ℤ) := by
        have h' : t x = -1 ∨ t x = 0 ∨ t x = 1 := by omega
        rcases h' with a|a|a <;> norm_num [a]
      rw [he]
      exact weight x
    rw [← mul_sum, squared_card t rangeT, sum_add_distrib, sum_sub_distrib,
      ← mul_sum, budget, norm, ← mul_sum, sum_boole] at h
    unfold P M K
    omega
  obtain ⟨hp,hm⟩ := totals_mod t y rangeT modY mass norm
  have zero := Seed136Companions.no_shifts meet shift dis sub apart sp bound hp hm wt lo
    (totals_budget d hd budget ne (P ∪ M))
  intro x
  by_contra hx
  have hs := special x hx
  have ht := rangeT x
  have he : x ∈ P ∪ M := by simp [P,M]; omega
  have hpos := card_pos.mpr (show (P ∪ M).Nonempty from ⟨x,he⟩)
  rw [card_union_of_disjoint dis] at hpos
  omega

end Seed136Frame

-- Seed136Scale

namespace Seed136Frame
open Finset

/- In the 12+9 orientation the common signed shift is a multiple of
one third. Clear denominators in the squared norm and sign pairing. -/
theorem scale_thirds {ι : Type} [Fintype ι] (s z : ι → ℤ) (a : ℝ) (d : ℕ) (Y : ι → ℝ)
    (card : Fintype.card ι = 21) (sign : ∀ j, s j = 1 ∨ s j = -1)
    (sumS : ∑ j, s j = 3) (shift : ∀ j, Y j = (z j:ℝ)+a*s j)
    (half : |a| ≤ 1/2) (mass : ∑ j, Y j = d) (norm : ∑ j, (Y j)^2 = d) :
    ∃ t : ℤ, -1 ≤ t ∧ t ≤ 1 ∧ (∀ j, 3*Y j = ((3*z j+t*s j:ℤ):ℝ)) ∧
      (∑ j, z j) = (d:ℤ)-t ∧
      9*(∑ j, z j^2)+6*t*(∑ j, s j*z j)+21*t^2=9*(d:ℤ) ∧
      (∑ j, (s j:ℝ)*Y j) = (((∑ j, s j*z j)+7*t:ℤ):ℝ) := by
  let t : ℤ := (d : ℤ) - ∑ j, z j
  have ht : (t : ℝ) = 3*a := by
    have hs : ∑ j, (s j:ℝ) = 3 := by exact_mod_cast sumS
    simp_rw [shift] at mass
    rw [sum_add_distrib, ← mul_sum, hs] at mass
    unfold t
    push_cast
    linarith
  have hb : -2 < t ∧ t < 2 := by
    have h := abs_le.mp half
    have hr : (-2:ℝ) < t ∧ (t:ℝ) < 2 := by constructor <;> linarith
    exact_mod_cast hr
  have scaled : ∀ j, 3 * Y j = ((3*z j+t*s j:ℤ):ℝ) := by
    intro j
    rw [shift]
    push_cast
    rw [ht]
    ring
  have hsqr : ∀ j, s j ^ 2 = 1 := by
    intro j
    rcases sign j with h|h <;> norm_num [h]
  refine ⟨t, by omega, by omega, scaled, by unfold t; omega, ?_, ?_⟩
  · have eq : ∀ j, (3*z j+t*s j)^2 =
        9*z j^2+6*t*(s j*z j)+t^2 := by
      intro j
      calc
        _ = 9*z j^2+6*t*(s j*z j)+t^2*(s j)^2 := by ring
        _ = _ := by rw [hsqr, mul_one]
    have sq : (∑ j, (3*z j+t*s j)^2) = 9*(d:ℤ) := by
      have hr : (∑ j, (((3*z j+t*s j:ℤ):ℝ))^2) = 9*(d:ℝ) := by
        simp_rw [← scaled, mul_pow]
        rw [← mul_sum, norm]
        ring
      exact_mod_cast hr
    simp_rw [eq] at sq
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
      sum_const, card_univ, card, nsmul_eq_mul] at sq
    norm_num at sq
    exact sq
  · have eq : ∀ j, (s j:ℝ)*Y j = ((s j*z j:ℤ):ℝ) + a := by
      intro j
      rw [shift]
      push_cast
      rcases sign j with h|h <;> rw [h] <;> norm_num
      ring
    simp_rw [eq]
    rw [sum_add_distrib, sum_const, card_univ, card, nsmul_eq_mul]
    push_cast
    rw [ht]
    ring

end Seed136Frame

-- Seed136Thirds
namespace Seed136Frame
open Finset

theorem integral_thirds {ι : Type} [Fintype ι]
    (S : Finset (Finset (Fin 157))) (hc : S.card = 136)
    (hs : ∀ b ∈ S, b.card = 13)
    (hm : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (hn : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12)
    (d : Fin 157 → ℕ) (hd : ∀ x, d x = 13 - (S.filter (x ∈ ·)).card)
    (Y : Fin 157 → ι → ℝ) (s : ι → ℤ)
    (card : Fintype.card ι = 21) (sign : ∀ j, s j = 1 ∨ s j = -1)
    (sumS : ∑ j, s j = 3)
    (z : Fin 157 → ι → ℤ) (a : Fin 157 → ℝ)
    (shift : ∀ x j, Y x j = (z x j:ℝ)+a x*s j)
    (half : ∀ x, |a x| ≤ 1/2)
    (mass : ∀ x, ∑ j, Y x j = d x) (norm : ∀ x, ∑ j, (Y x j)^2 = d x)
    (pair : ∀ x y, x ≠ y → ∑ j, Y x j * Y y j =
      if (∀ L ∈ S, x ∈ L → y ∉ L) then 1 else 0)
    (block : ∀ L ∈ S, ∀ j, ∑ x ∈ L, Y x j = 1)
    (mom : (∑ x, ∑ j, (s j:ℝ)*Y x j) = 39 ∧ (∑ x, (∑ j, (s j:ℝ)*Y x j)^2) = 261) :
    ∀ x j, ∃ n : ℤ, Y x j = n := by
  classical
  choose t lo hi scaled zm zn sy using fun x =>
    scale_thirds s (z x) (a x) (d x) (Y x) card sign sumS (shift x) (half x) (mass x) (norm x)
  have done (zero : ∀ x, t x = 0) : ∀ x j, ∃ n : ℤ, Y x j = n := by
    intro x j
    have h := scaled x j
    rw [zero x] at h
    push_cast at h
    exact ⟨z x j, by linarith⟩
  by_cases zero : ∀ x, t x = 0
  · exact done zero
  push Not at zero
  obtain ⟨p,hp⟩ := zero
  have gram (x y) (ne : x ≠ y) :
      ∑ j, (3*z x j+t x*s j)*(3*z y j+t y*s j) =
        if (∀ L ∈ S, x ∈ L → y ∉ L) then (9:ℤ) else 0 := by
    have eq : (∑ j, ((3*z x j+t x*s j : ℤ):ℝ)*((3*z y j+t y*s j : ℤ):ℝ)) =
        9*∑ j, Y x j * Y y j := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      rw [← scaled,← scaled]; ring
    rw [pair x y ne] at eq
    split_ifs at eq ⊢ <;> norm_num only [mul_one,mul_zero] at eq <;> exact_mod_cast eq
  have mod0 (x) (hx : t x = 0) : (∑ j, s j*z x j)%3 = 0 := by
    have eq := gram x p (by rintro rfl; contradiction)
    have exp (j) : (3*z x j+t x*s j)*(3*z p j+t p*s j) =
        9*(z x j*z p j)+3*t p*(s j*z x j) := by rw [hx]; ring
    simp_rw [exp,sum_add_distrib,← mul_sum] at eq
    rcases show t p = 1 ∨ t p = -1 by have := lo p; have := hi p; omega with h|h <;>
      rw [h] at eq <;> split_ifs at eq <;> omega
  have upper (x) : d x ≤ 9 := by rw [hd]; exact delta_le_9 S hc hs hm hn x
  have costs (x) := shift_cost s (z x) (d x) (t x) sign (upper x) ⟨lo x,hi x⟩ (zm x) (zn x) (mod0 x)
  let K := univ.filter fun x => t x = 1 ∧ d x = 3
  have hk (x) (h : x ∈ K) := (mem_filter.mp h).2
  have spec (x) (h : x ∈ K) := (costs x).2.2.2 (hk x h).1 (hk x h).2
  have sp := special_pairs S K s z card sign sumS (fun x h => (spec x h).1)
    (fun x h => (spec x h).2.1) (fun x h => (spec x h).2.2)
    (by
      intro x hx y hy ne
      have eq := gram x y ne
      rw [(hk x hx).1,(hk y hy).1] at eq
      simpa only [one_mul] using eq)
  have line (b) (hb : b ∈ S) : (∑ x ∈ b, t x)%3=0 := by
    obtain ⟨j⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card ι by omega)
    have e : (∑ x ∈ b, (3*z x j+t x*s j)) = (3:ℤ) := by
      have eq : (∑ x ∈ b, ((3*z x j+t x*s j:ℤ):ℝ)) = 3 := by
        simp_rw [← scaled,← mul_sum,block b hb,mul_one]
      exact_mod_cast eq
    rw [sum_add_distrib,← mul_sum,← sum_mul] at e
    rcases sign j with h|h <;> rw [h] at e <;> omega
  let y := fun x => (∑ j, s j*z x j)+7*t x
  have m1 := mom.1
  have m2 := mom.2
  simp_rw [sy] at m1 m2
  apply done
  exact totals d t y hm hd upper (fun x => ⟨lo x,hi x⟩) line (fun x => (costs x).1)
    (by unfold y; exact_mod_cast m1) (by unfold y; exact_mod_cast m2)
    (by simp_rw [hd]; exact sum_delta_excess_eq S hc hs hm)
    (by intro x; rw [hd]; have := hn x; omega)
    (fun x => (costs x).2.1) (fun x => (costs x).2.2.1) sp.1 sp.2

end Seed136Frame

-- Seed136Moment

namespace Seed136Frame
open Finset

/- Pull the sign vector back to the frame to compute both moments
of the signed coordinate sums. -/
theorem sign_moments {ι : Type} [Fintype ι] {E : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) (v : E) (u : Fin 157 → E)
    (s : ι → ℤ) (card : Fintype.card ι = 21)
    (sign : ∀ j, s j = 1 ∨ s j = -1) (sumS : ∑ j, s j = 3)
    (ev : ∀ j, e v j = 1) (total : ∑ x, u x = (13:ℝ) • v)
    (tight : ∀ w : E, ∑ x, inner ℝ w (u x) * inner ℝ w (u x) =
      12 * inner ℝ w w + inner ℝ w v * inner ℝ w v) :
    (∑ x, ∑ j, (s j:ℝ)*e (u x) j) = 39 ∧
    (∑ x, (∑ j, (s j:ℝ)*e (u x) j)^2) = 261 := by
  let W : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun j => (s j : ℝ))
  let w : E := e.symm W
  have ew : e w = W := e.apply_symm_apply W
  have pair (y : E) : (∑ j, (s j : ℝ) * e y j) = inner ℝ w y := by
    rw [← e.inner_map_map, ew, PiLp.inner_apply]
    exact sum_congr rfl fun j _ => by simp [W, mul_comm]
  have wv : inner ℝ w v = 3 := by
    rw [← pair]
    simp_rw [ev, mul_one]
    rw [← Int.cast_sum, sumS]
    norm_num
  have ww : inner ℝ w w = 21 := by
    have square (j : ι) : (s j : ℝ) * e w j = 1 := by
      rw [ew]
      change (s j : ℝ) * s j = 1
      rcases sign j with h|h <;> norm_num [h]
    rw [← pair]
    simp [square, card]
  constructor
  · simp_rw [pair]
    rw [← inner_sum, total, inner_smul_right, wv]
    norm_num
  · simp_rw [pair, sq]
    rw [tight, ww, wv]
    norm_num

end Seed136Frame

-- Seed136Transfer
namespace Seed136Frame
open Finset

theorem transfer {ι : Type} [Fintype ι] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Finset (Finset (Fin 157))) (hc : S.card = 136)
    (hs : ∀ b ∈ S, b.card = 13)
    (hm : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (hn : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12)
    (d : Fin 157 → ℕ) (hd : ∀ x, d x = 13 - (S.filter (x ∈ ·)).card)
    (v : E) (u : Fin 157 → E)
    (diag : ∀ x, inner ℝ (u x) (u x) = d x)
    (off : ∀ x y, x ≠ y → inner ℝ (u x) (u y) =
      if (∀ L ∈ S, x ∈ L → y ∉ L) then 1 else 0)
    (vu : ∀ x, inner ℝ v (u x) = d x)
    (lines : ∀ L ∈ S, ∑ x ∈ L, u x = v)
    (total : ∑ x, u x = (13:ℝ) • v)
    (tight : ∀ w : E, ∑ x, inner ℝ w (u x) * inner ℝ w (u x) =
      12 * inner ℝ w w + inner ℝ w v * inner ℝ w v)
    (e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) (ev : ∀ j, e v j = 1)
    (card : Fintype.card ι = 21)
    (ok : (∃ j, ∀ x, ∃ k : ℤ, e (u x) j = k) ∨
      ∃ (s : ι → ℤ) (z : Fin 157 → ι → ℤ) (a : Fin 157 → ℝ),
       (∀ j, s j = 1 ∨ s j = -1) ∧ (∑ j, s j) = 3 ∧
       (∀ x j, e (u x) j = (z x j:ℝ)+a x*s j)) :
    ∃ w : E, inner ℝ w w = 1 ∧ inner ℝ w v = 1 ∧
      ∀ x, ∃ k : ℤ, inner ℝ w (u x) = (k : ℝ) := by
  classical
  have dot (x y : E) : ∑ j, e x j * e y j = inner ℝ x y := by
    rw [← e.inner_map_map, PiLp.inner_apply]
    exact sum_congr rfl fun j _ => by simp [mul_comm]
  have good : ∃ j, ∀ x, ∃ k : ℤ, e (u x) j = k := by
    rcases ok with ok|⟨s,z,a,sign,sumS,shift⟩
    · exact ok
    let r (x) := round (a x)
    let Z (x j) := z x j+r x*s j
    let A (x) := a x-(r x:ℝ)
    have sh (x j) : e (u x) j = (Z x j:ℝ)+A x*s j := by
      rw [shift]; unfold Z A; push_cast; ring
    obtain ⟨j⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card ι by omega)
    refine ⟨j,fun x => integral_thirds S hc hs hm hn d hd (fun y i => e (u y) i) s
        card sign sumS Z A sh (fun y => abs_sub_round _) ?_ ?_ ?_ ?_
        (sign_moments e v u s card sign sumS ev total tight) x j⟩
    · intro y; simpa only [ev,one_mul] using (dot v (u y)).trans (vu y)
    · intro y; simp_rw [sq]; exact (dot (u y) (u y)).trans (diag y)
    · intro y w ne; exact (dot (u y) (u w)).trans (off y w ne)
    · intro L hL i
      let f : E →+ ℝ := { toFun := fun q => e q i, map_zero' := by simp, map_add' := by intros; simp }
      change ∑ x ∈ L, f (u x) = 1
      rw [← map_sum,lines L hL]; exact ev i
  obtain ⟨j,hj⟩ := good
  let W : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i => if i=j then 1 else 0)
  let w := e.symm W
  have eq : e w = W := e.apply_symm_apply W
  have pick (x : E) : inner ℝ w x = e x j := by
    rw [← dot,eq]; simp [W,ite_mul]
  refine ⟨w,?_,by rw [pick,ev],fun x => by rw [pick]; exact hj x⟩
  rw [pick,eq]; simp [W]

end Seed136Frame

-- Seed136Pad

namespace Seed136Frame
open Finset

private lemma pad_gap (n : ℤ) : n = 0 ∨ n = 1 ∨ 2 ≤ n ^ 2 - n := by
  rcases show n ≤ -1 ∨ n = 0 ∨ n = 1 ∨ 2 ≤ n by omega with h|h|h|h
  · right; right; nlinarith
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · right; right; nlinarith

/- A padded sign has at most one extra unit of cost, since
    2 |k| ≤ k² + 1 on the padded coordinate. -/
private lemma pad_cost {ι : Type} [Fintype ι] (p : ι) (t z : ι → ℤ)
    (pad : t p = -2) (sign : ∀ i, i ≠ p → t i = 1 ∨ t i = -1) :
    |∑ i, t i * z i| ≤ (∑ i, z i ^ 2) + 1 := by
  classical
  have h : ∀ i, |t i * z i| ≤ z i ^ 2 + (if i = p then 1 else 0) := by
    intro i
    by_cases hi : i = p
    · subst i
      simp only [pad, ↓reduceIte]
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (z p - 1), sq_nonneg (z p + 1)]
    · have h₁ := pad_gap (z i)
      have h₂ := pad_gap (-z i)
      rw [neg_sq] at h₂
      rw [if_neg hi, abs_le]
      rcases sign i hi with hs|hs <;> rw [hs] <;> constructor <;> nlinarith
  apply (abs_sum_le_sum_abs _ _).trans
  simpa [sum_add_distrib] using (sum_le_sum (s := univ) fun i _ => h i)

/- A deficit-three vector in the padded 11+9 model is binary either
    directly or after one reflection, using the same integral part z. -/
theorem pad_three {ι : Type} [Fintype ι] (p : ι) (t z : ι → ℤ) (a : ℝ)
    (card : Fintype.card ι = 21) (pad : t p = -2)
    (sign : ∀ i, i ≠ p → t i = 1 ∨ t i = -1)
    (bal : ∑ i, t i = 0) (half : |a| ≤ 1/2)
    (mass : ∑ i, ((z i : ℝ) + a * t i) = 3)
    (norm : ∑ i, ((z i : ℝ) + a * t i)^2 = 3) :
    let u := fun i => (z i : ℝ) + a * t i
    (∀ i, z i = 0 ∨ z i = 1) ∧
    (a = 0 ∨ 12*a = -((∑ i, t i * z i : ℤ) : ℝ)) ∧
    ((∀ i, u i = z i) ∨
      (∀ i, u i - (∑ j, (t j : ℝ) * u j) / 12 * t i = z i)) := by
  classical
  let q := ∑ i, z i ^ 2
  let b := ∑ i, t i * z i
  have sz : ∑ i, z i = 3 := by
    rw [sum_add_distrib, ← mul_sum, ← Int.cast_sum, ← Int.cast_sum, bal] at mass
    simp only [Int.cast_zero, mul_zero, add_zero] at mass
    exact_mod_cast mass
  have st : ∑ i, (t i : ℝ)^2 = 24 := by
    have sq (i : ι) : (t i : ℝ)^2 = 1 + (if i = p then 3 else 0) := by
      by_cases h : i = p
      · subst i; norm_num [pad]
      · rcases sign i h with he|he <;> norm_num [he, h]
    simp_rw [sq, sum_add_distrib]
    simp [card]
    norm_num
  have expand (i : ι) :
      ((z i : ℝ) + a * t i)^2 = ((z i ^ 2 : ℤ) : ℝ) +
        2*a*((t i * z i : ℤ) : ℝ) + a^2 * (t i : ℝ)^2 := by
    push_cast
    ring
  simp_rw [expand] at norm
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, st,
      ← Int.cast_sum, ← Int.cast_sum] at norm
  change (q : ℝ) + 2*a*b + a^2*24 = 3 at norm
  have binary (i : ι) : z i = 0 ∨ z i = 1 := by
    by_contra! bad
    have gap : 2 ≤ q - 3 := by
      rw [← sz]
      unfold q
      rw [← sum_sub_distrib]
      refine (((pad_gap _).resolve_left bad.1).resolve_left bad.2).trans
        (single_le_sum (f := fun j => z j ^ 2 - z j) ?_ (mem_univ i))
      intro j _
      rcases pad_gap (z j) with h|h|h
      · simp [h]
      · simp [h]
      · omega
    have gap' : (2 : ℝ) ≤ (q : ℝ) - 3 := by exact_mod_cast gap
    have bound : |(b : ℝ)| ≤ (q : ℝ) + 1 := by
      exact_mod_cast pad_cost p t z pad sign
    have lo : -(a * (b : ℝ)) ≤ |a| * ((q : ℝ) + 1) :=
      calc
        _ ≤ |a * (b : ℝ)| := neg_le_abs _
        _ ≤ _ := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left bound (abs_nonneg _)
    have aux := mul_nonneg (sub_nonneg.mpr gap') (sub_nonneg.mpr half)
    nlinarith only [aux, norm, lo, sq_nonneg (4*|a|-1), sq_abs a]
  have eq : q = 3 := by
    apply Eq.trans _ sz
    exact sum_congr rfl fun i _ => by rcases binary i with h|h <;> simp [h]
  rw [eq] at norm
  norm_num at norm
  have h : a * (12*a + (b : ℝ)) = 0 := by linarith
  refine ⟨binary, ?_⟩
  rcases mul_eq_zero.mp h with h|h
  · exact ⟨Or.inl h, Or.inl fun i => by simp [h]⟩
  refine ⟨Or.inr (eq_neg_of_add_eq_zero_left h), Or.inr ?_⟩
  have cross : (∑ j, (t j : ℝ) * ((z j : ℝ) + a * t j)) = 12*a := by
    have ex (j : ι) : (t j : ℝ) * ((z j : ℝ) + a * t j) =
        ((t j * z j : ℤ) : ℝ) + a * (t j : ℝ)^2 := by push_cast; ring
    simp_rw [ex, sum_add_distrib, ← mul_sum, st, ← Int.cast_sum]
    change (b : ℝ) + a*24 = 12*a
    linarith
  intro i
  rw [cross]
  ring

end Seed136Frame

-- Seed136Turn

namespace Seed136Frame
open Finset
open scoped InnerProductSpace

/- Reflect the whole frame across the hyperplane normal to the padded
sign vector. Its coordinate sum vanishes, so the all-ones vector is fixed. -/
theorem turn {ι : Type} [Fintype ι] (t : ι → ℤ)
    (bal : ∑ j, t j = 0) (sq : ∑ j, (t j)^2 = 24) :
    ∃ R : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι,
      (∀ x j, R x j = x j - (∑ k, (t k:ℝ) * x k) / 12 * (t j:ℝ)) ∧
      (∀ x, (∀ j, x j = 1) → ∀ j, R x j = 1) := by
  let u : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun j => (t j : ℝ))
  let K : Submodule ℝ (EuclideanSpace ℝ ι) := Submodule.span ℝ {u}
  have pairing (x : EuclideanSpace ℝ ι) :
      inner ℝ u x = ∑ k, (t k:ℝ) * x k := by
    rw [PiLp.inner_apply]
    apply sum_congr rfl
    intro j _
    simp [u, RCLike.inner_apply, mul_comm]
  have hu : ‖u‖ ^ 2 = 24 := by
    rw [← real_inner_self_eq_norm_sq, pairing]
    change ∑ k, (t k:ℝ) * (t k:ℝ) = 24
    simp_rw [← pow_two]
    exact_mod_cast sq
  have act (x : EuclideanSpace ℝ ι) (j : ι) :
      Kᗮ.reflection x j = x j - (∑ k, (t k:ℝ) * x k) / 12 * (t j:ℝ) := by
    rw [Submodule.reflection_orthogonal_apply]
    unfold K
    rw [Submodule.reflection_singleton_apply, pairing, RCLike.ofReal_real_eq_id, id_eq, hu, two_smul]
    simp [u]
    ring
  refine ⟨Kᗮ.reflection, act, ?_⟩
  intro x hx j
  rw [act]
  simp_rw [hx, mul_one, ← Int.cast_sum, bal]
  norm_num

end Seed136Frame

-- Seed136OrientPad

namespace Seed136Frame
open Finset

private theorem pad_capacity {ι : Type} [Fintype ι] (p : ι) (Q : Finset ι)
    (F : Finset (Fin 157)) (Y : Fin 157 → ι → ℝ)
    (gram : ∀ x y, x ≠ y → ∑ j, Y x j * Y y j ≤ 1)
    (away : p ∉ Q)
    (rows : ∀ x ∈ F, (∀ j, Y x j = 0 ∨ Y x j = 1) ∧
      Y x p = 1 ∧ (∑ j ∈ Q, Y x j) = 2) : 2 * F.card ≤ Q.card := by
  classical
  have col (j : ι) (hj : j ∈ Q) : ∑ x ∈ F, Y x j ≤ 1 := by
    by_cases some : ∃ x ∈ F, Y x j = 1
    · obtain ⟨x,hx,xj⟩ := some
      rw [sum_eq_single_of_mem x hx, xj]
      intro y hy ne
      rcases (rows y hy).1 j with zero|yj
      · exact zero
      have nn (i : ι) : 0 ≤ Y x i * Y y i := by
        rcases (rows x hx).1 i with h|h <;> rcases (rows y hy).1 i with k|k <;> simp [h,k]
      have h := (sum_le_sum_of_subset_of_nonneg (subset_univ ({p,j} : Finset ι))
        (fun i _ _ => nn i)).trans (gram x y ne.symm)
      have pj : p ≠ j := by rintro rfl; contradiction
      rw [sum_pair pj, (rows x hx).2.1, (rows y hy).2.1, xj, yj] at h
      norm_num at h
    push Not at some
    rw [sum_eq_zero (fun x hx => ((rows x hx).1 j).resolve_right (some x hx))]
    norm_num
  have h := sum_le_sum col
  rw [sum_comm, sum_congr rfl (fun x hx => (rows x hx).2.2), sum_const, sum_const,
    nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_comm] at h
  exact_mod_cast h

private theorem pad_class {ι : Type} [Fintype ι] (p : ι) (s : ι → ℤ)
    (pad : s p = -2) (sign : ∀ j, j ≠ p → s j = 1 ∨ s j = -1)
    (y : ι → ℝ) (bin : ∀ j, y j = 0 ∨ y j = 1) (mass : ∑ j, y j = 3)
    (bad : ¬ ∃ b : ℤ, (∑ j, (s j:ℝ)*y j) = b ∧ (|b| = 1 ∨ |b| = 2 ∨ |b| = 3)) :
    y p = 1 ∧ ((∑ j, (s j:ℝ)*y j) = 0 ∨
        (∑ j ∈ univ.filter (fun i => s i = -1), y j) = 2) := by
  classical
  let N := univ.filter (fun i => s i = -1)
  let T := N.filter (fun j => y j = 1)
  have count : ∑ j ∈ N, y j = (T.card : ℝ) := by
    have eq (j : ι) : y j = if y j = 1 then (1:ℝ) else 0 := by
      rcases bin j with h|h <;> simp [h]
    rw [sum_congr rfl (fun j _ => eq j), ← sum_filter]
    simp [T]
  have bound : (T.card : ℝ) + y p ≤ 3 := by
    have np : p ∉ N := by simp [N, pad]
    have h := sum_le_sum_of_subset_of_nonneg (subset_univ (insert p N))
      (f := y) (fun j _ _ => by rcases bin j with h|h <;> simp [h])
    rw [sum_insert np, count, mass] at h
    linarith
  have eq (j : ι) : (s j:ℝ)*y j = y j -
      2*(if s j = -1 then y j else 0) - (if j = p then 3*y p else 0) := by
    by_cases h : j = p
    · subst j; norm_num [pad]; ring
    · rcases sign j h with k|k <;> norm_num [h,k] ; ring
  have dot : (∑ j, (s j:ℝ)*y j) = 3 - 2*T.card - 3*y p := by
    simp_rw [eq, sum_sub_distrib, ← mul_sum]
    rw [mass, ← sum_filter, count]
    simp
  rcases bin p with hp|hp
  · rw [hp] at bound dot
    have small : T.card ≤ 3 := by simpa using bound
    exfalso
    apply bad
    refine ⟨3 - 2*(T.card:ℤ), by push_cast; linarith, ?_⟩
    interval_cases T.card <;> norm_num
  refine ⟨hp, ?_⟩
  rw [hp] at bound dot
  have small : T.card ≤ 2 := by exact_mod_cast (show (T.card:ℝ) ≤ 2 by linarith)
  rcases show T.card = 0 ∨ T.card = 1 ∨ T.card = 2 by omega with h|h|h
  · left; rw [dot, h]; norm_num
  · exfalso; apply bad; exact ⟨-2, by rw [dot,h]; norm_num, by norm_num⟩
  · right; change (∑ j ∈ N, y j) = 2; rw [count,h]; norm_num

/- Count every available pad-using triple in the first orientation.
Those that remain in the second must use two negative axes, since triples
with signed sum zero are fixed by reflection. -/
theorem orient_pad {ι : Type} [Fintype ι] (D : Finset (Fin 157))
    (p : ι) (s : ι → ℤ) (Y : Bool → Fin 157 → ι → ℝ)
    (card : Fintype.card ι = 21) (pad : s p = -2)
    (sign : ∀ j, j ≠ p → s j = 1 ∨ s j = -1) (sumS : ∑ j, s j = 0)
    (many : 18 ≤ D.card)
    (gram : ∀ o x y, x ≠ y → ∑ j, Y o x j * Y o y j ≤ 1)
    (choose : ∀ x ∈ D, ∃ o, (∀ j, Y o x j = 0 ∨ Y o x j = 1) ∧
      (∑ j, Y o x j) = 3 ∧
      ((∑ j, (s j:ℝ)*Y o x j) = 0 → ∀ j, Y false x j = Y true x j)) :
    ∃ o x, x ∈ D ∧ (∀ j, Y o x j = 0 ∨ Y o x j = 1) ∧
      (∑ j, Y o x j) = 3 ∧ ∃ b : ℤ, (∑ j, (s j:ℝ)*Y o x j) = b ∧
        (|b| = 1 ∨ |b| = 2 ∨ |b| = 3) := by
  classical
  by_contra allbad
  let F := D.filter (fun x => (∀ j, Y false x j = 0 ∨ Y false x j = 1) ∧
    (∑ j, Y false x j) = 3)
  let N := univ.filter (fun i => s i = -1)
  have classify (x : Fin 157) (hx : x ∈ D) (o : Bool)
      (bin : ∀ j, Y o x j = 0 ∨ Y o x j = 1) (mass : ∑ j, Y o x j = 3) :=
    pad_class p s pad sign (Y o x) bin mass (fun h => allbad ⟨o,x,hx,bin,mass,h⟩)
  have frows (x : Fin 157) (hx : x ∈ F) :
      (∀ j, Y false x j = 0 ∨ Y false x j = 1) ∧ Y false x p = 1 ∧
        (∑ j ∈ univ.erase p, Y false x j) = 2 := by
    obtain ⟨hd,bin,mass⟩ := mem_filter.mp hx
    have hp := (classify x hd false bin mass).1
    refine ⟨bin,hp,?_⟩
    have h := sum_erase_add _ (Y false x) (mem_univ p)
    linarith
  have fcap := pad_capacity p (univ.erase p) F (Y false) (gram false)
    (notMem_erase _ _) frows
  rw [card_erase_of_mem (mem_univ p), card_univ, card] at fcap
  have trows (x : Fin 157) (hx : x ∈ D \ F) :
      (∀ j, Y true x j = 0 ∨ Y true x j = 1) ∧ Y true x p = 1 ∧
        (∑ j ∈ N, Y true x j) = 2 := by
    obtain ⟨hd,hno⟩ := mem_sdiff.mp hx
    obtain ⟨o,bin,mass,fixed⟩ := choose x hd
    cases o with
    | false => exact (hno (mem_filter.mpr ⟨hd,bin,mass⟩)).elim
    | true =>
      obtain ⟨hp,alt⟩ := classify x hd true bin mass
      refine ⟨bin,hp,alt.resolve_left ?_⟩
      intro zero
      apply hno
      refine mem_filter.mpr ⟨hd,?_⟩
      rw [show Y false x = Y true x from funext (fixed zero)]
      exact ⟨bin,mass⟩
  have tcap := pad_capacity p N (D \ F) (Y true) (gram true) (by simp [N,pad]) trows
  have count : N.card = 9 := by
    have eq (j : ι) : 1 - s j =
        (if s j = -1 then 2 else 0) + (if j = p then 3 else 0) := by
      by_cases h : j = p
      · subst j; norm_num [pad]
      · rcases sign j h with k|k <;> norm_num [h,k]
    have h := sum_congr (s₁ := univ) rfl fun j _ => eq j
    rw [sum_sub_distrib, sumS, sum_add_distrib, ← sum_filter, sum_const,
      sum_const, nsmul_eq_mul, nsmul_eq_mul, card_univ, card] at h
    simp at h
    unfold N
    omega
  have sub : F ⊆ D := filter_subset _ _
  rw [card_sdiff_of_subset sub] at tcap
  omega

end Seed136Frame

-- Seed136Denom

namespace Seed136Frame
open Finset

/- Pair with one binary point. Its signed weight clears all shift
denominators. If that weight divides two, the padded axis is integral. -/
theorem denom {ι : Type} [Fintype ι] (s : ι → ℤ) (p : ι) (pad : s p = -2)
    (u : Fin 157 → ι → ℝ) (z : Fin 157 → ι → ℤ) (a : Fin 157 → ℝ)
    (shift : ∀ x j, u x j = (z x j : ℝ) + a x * s j)
    (pair : ∀ x y, ∃ k : ℤ, ∑ j, u x j * u y j = k)
    (x : Fin 157) (bin : ∀ j, u x j = 0 ∨ u x j = 1) (b : ℤ)
    (dot : (∑ j, (s j : ℝ) * u x j) = b)
    (small : |b| = 1 ∨ |b| = 2 ∨ |b| = 3) :
    (∀ y, ∃ k : ℤ, u y p = k) ∨ (∀ y, ∃ k : ℤ, 3 * a y = k) := by
  classical
  let t : ι → ℤ := fun j => if u x j = 0 then 0 else 1
  have ht : ∀ j, (t j : ℝ) = u x j := by
    intro j
    rcases bin j with h | h <;> simp [t, h]
  have cleared : ∀ y, ∃ k : ℤ, (b : ℝ) * a y = k := by
    intro y
    obtain ⟨k,hk⟩ := pair x y
    refine ⟨k - ∑ j, t j * z y j, ?_⟩
    rw [← dot, Int.cast_sub, ← hk, Int.cast_sum, sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [Int.cast_mul, ht, shift y j]
    ring
  have pos : ∀ n : ℕ, |b| = (n : ℤ) → ∀ y, ∃ k : ℤ, (n : ℝ) * a y = k := by
    intro n he y
    obtain ⟨k,hk⟩ := cleared y
    rcases (abs_eq (by positivity : (0 : ℤ) ≤ n)).mp he with h | h
    · rw [h, Int.cast_natCast] at hk
      exact ⟨k,hk⟩
    · rw [h, Int.cast_neg, Int.cast_natCast, neg_mul] at hk
      exact ⟨-k, by rw [Int.cast_neg, ← hk, neg_neg]⟩
  rcases small with h | h | h
  · left
    intro y
    obtain ⟨k,hk⟩ := pos 1 (by simpa using h) y
    norm_num at hk
    exact ⟨z y p - 2 * k, by rw [shift, pad, hk]; push_cast; ring⟩
  · left
    intro y
    obtain ⟨k,hk⟩ := pos 2 (by simpa using h) y
    norm_num at hk
    refine ⟨z y p - k, ?_⟩
    rw [shift, pad, Int.cast_sub, ← hk]
    push_cast
    ring
  · right
    simpa using pos 3 (by simpa using h)

end Seed136Frame

-- Seed136Both
namespace Seed136Frame
open Finset

theorem both {ι : Type} [Fintype ι] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : E) (u : Fin 157 → E) (d : Fin 157 → ℕ)
    (diag : ∀ x, inner ℝ (u x) (u x) = d x)
    (vu : ∀ x, inner ℝ v (u x) = d x)
    (intG : ∀ x y, ∃ k : ℤ, inner ℝ (u x) (u y) = k)
    (le : ∀ x y, x ≠ y → inner ℝ (u x) (u y) ≤ 1)
    (e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) (ev : ∀ j, e v j = 1)
    (card : Fintype.card ι = 21)
    (s : ι → ℤ) (z : Fin 157 → ι → ℤ) (a : Fin 157 → ℝ)
    (shift : ∀ x j, e (u x) j = (z x j:ℝ)+a x*s j)
    (half : ∀ x, |a x| ≤ 1/2)
    (p : ι) (pad : s p = -2) (sign : ∀ j, j ≠ p → s j = 1 ∨ s j = -1)
    (bal : ∑ j, s j = 0)
    (many : 18 ≤ (univ.filter fun x => d x = 3).card) :
    ∃ f : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι, (∀ j, f v j = 1) ∧
      ((∃ j, ∀ x, ∃ k : ℤ, f (u x) j = k) ∨
      ∃ (s' : ι → ℤ) (z' : Fin 157 → ι → ℤ) (a' : Fin 157 → ℝ),
       (∀ j, s' j = 1 ∨ s' j = -1) ∧ (∑ j, s' j) = 3 ∧
       (∀ x j, f (u x) j = (z' x j:ℝ)+a' x*s' j)) := by
  classical
  have ss : ∑ j, (s j)^2 = 24 := by
    have eq (j) : (s j)^2 = 1+(if j=p then 3 else 0) := by
      by_cases h : j=p
      · subst j; norm_num [pad]
      rcases sign j h with g|g <;> norm_num [g,h]
    simp [eq,sum_add_distrib,card]
  obtain ⟨R,act,fixes⟩ := turn s bal ss
  let F (o : Bool) := if o then e.trans R else e
  have fv (o) (j) : F o v j = 1 := by cases o; exact ev j; exact fixes _ ev j
  let Y (o : Bool) (x : Fin 157) (j) := F o (u x) j
  have dot (o) (x y : E) : ∑ j, F o x j * F o y j = inner ℝ x y := by
    rw [← (F o).inner_map_map, PiLp.inner_apply]
    exact sum_congr rfl fun j _ => by simp [mul_comm]
  have mass (o x) : ∑ j, Y o x j = (d x:ℝ) := by
    simpa only [Y,fv,one_mul] using (dot o v (u x)).trans (vu x)
  have norm (x) : ∑ j, (Y false x j)^2 = (d x:ℝ) := by
    simp_rw [sq]; exact (dot false (u x) (u x)).trans (diag x)
  have row (x j) : Y false x j = (z x j:ℝ)+a x*s j := shift x j
  let b (x) := ∑ j, (s j:ℝ)*Y false x j
  have turned (x j) : Y true x j = Y false x j - b x / 12 * s j := act _ _
  let D := univ.filter fun x => d x = 3
  have choose (x) (hx : x ∈ D) : ∃ o, (∀ j, Y o x j = 0 ∨ Y o x j = 1) ∧
      (∑ j, Y o x j) = 3 ∧ ((∑ j, (s j:ℝ)*Y o x j) = 0 → ∀ j, Y false x j = Y true x j) := by
    have dx := (mem_filter.mp hx).2
    have ma (o) : ∑ j, Y o x j = 3 := by rw [mass,dx]; norm_num
    have nm : ∑ j, (Y false x j)^2 = 3 := by rw [norm,dx]; norm_num
    obtain ⟨bin,_,alt⟩ := pad_three p s (z x) (a x) card pad sign bal (half x)
      (by simpa only [row] using ma false) (by simpa only [row] using nm)
    obtain ⟨o,ok⟩ : ∃ o, ∀ j, Y o x j = z x j := by
      rcases alt with orig|rev
      · exact ⟨false,fun j => (row x j).trans (orig j)⟩
      refine ⟨true,fun j => ?_⟩
      rw [turned]; unfold b; simp_rw [row]; exact rev j
    refine ⟨o,fun j => ?_,ma o,?_⟩
    · rw [ok]; rcases bin j with h|h <;> norm_num [h]
    intro h j
    cases o
    · rw [turned,show b x = 0 from h]; ring
    · have eq : ∑ j, (s j:ℝ)*Y true x j = b x - b x / 12 * 24 := by
        have sr : ∑ j, (s j:ℝ)^2 = 24 := by exact_mod_cast ss
        have id (j) : (s j:ℝ)*Y true x j = (s j:ℝ)*Y false x j-b x/12*(s j:ℝ)^2 := by
          rw [turned]; ring
        simp_rw [id, sum_sub_distrib, ← mul_sum,sr]; rfl
      have bz : b x = 0 := by linarith
      rw [turned,bz];ring
  obtain ⟨o,x,_,bin,_,k,hk,small⟩ := orient_pad D p s Y card pad sign bal many
    (fun o x y h => (dot o (u x) (u y)).trans_le (le x y h)) choose
  let A (y) := if o then a y-b y/12 else a y
  have sh (y j) : Y o y j = (z y j:ℝ)+A y*s j := by
    unfold A
    split
    · rename_i h; rw [h,turned,row];ring
    · rename_i h; rw [Bool.eq_false_iff.mpr h,row]
  have pair (x y) : ∃ k : ℤ, ∑ j, Y o x j * Y o y j = k := by
    obtain ⟨l,hl⟩ := intG x y
    exact ⟨l,(dot o (u x) (u y)).trans hl⟩
  refine ⟨F o,fv o,?_⟩
  rcases denom s p pad (Y o) z A sh pair x bin k hk small with yes|third
  · exact Or.inl ⟨p,yes⟩
  choose n hn using third
  right
  refine ⟨fun j => s j + if j=p then 3 else 0,
    fun y j => z y j - if j=p then n y else 0,A,?_,?_,?_⟩
  · intro j; by_cases hj : j=p
    · subst j; norm_num [pad]
    simpa [hj] using sign j hj
  · simp [sum_add_distrib,bal]
  intro y j
  change Y o y j = _
  rw [sh]
  by_cases hj : j=p
  · simp only [hj,if_true]; push_cast; linarith [hn y]
  simp [hj]

end Seed136Frame

-- Seed136Many

namespace Seed136Frame
open Finset

/- A root-orthogonal residual of squared norm at least 6/5 forces at
least eighteen threes. At each three the bound needs a correction of
252−3·16 = 204 after multiplying the squared weights by 63. -/
theorem residual_many {ι : Type} [Fintype ι] (d : ι → ℕ) (z : ι → ℝ) (h : ℝ)
    (rangeD : ∀ i, d i ≤ 9 ∧ d i ≠ 1)
    (zero : ∀ i, d i ≤ 2 → z i = 0)
    (budget : ∑ i, (d i : ℝ) * (d i - 2 : ℝ) = 147)
    (mass : ∑ i, z i = 13*h)
    (moment : ∑ i, (d i : ℝ) * z i = 33*h)
    (tight : ∑ i, z i ^ 2 = 12*h+h^2)
    (large : 6 ≤ 5*h) : 18 ≤ (univ.filter (fun i => d i = 3)).card := by
  let w : ι → ℝ := fun i => if d i ≤ 2 then 0 else 5-d i
  have eq (i : ι) : w i * z i = 5*z i - d i*z i := by
    unfold w
    split
    · rename_i low; rw [zero i low]; ring
    · ring
  have cs := sum_mul_sq_le_sq_mul_sq univ w z
  simp_rw [eq] at cs
  rw [sum_sub_distrib, ← mul_sum, mass, moment, tight] at cs
  have cap (i : ι) : 63 * w i ^ 2 ≤ 16*((d i : ℝ)*(d i - 2 : ℝ)) +
      (if d i = 3 then (204:ℝ) else 0) := by
    obtain ⟨le,ne⟩ := rangeD i
    unfold w
    interval_cases d i <;> norm_num at *
  have upper := sum_le_sum (s := univ) fun i _ => cap i
  rw [← mul_sum, sum_add_distrib, ← mul_sum, budget, ← sum_filter, sum_const,
    nsmul_eq_mul] at upper
  by_contra! few
  have cnt : ((univ.filter (fun i => d i = 3)).card : ℝ) ≤ 17 :=
    by exact_mod_cast (show (univ.filter (fun i => d i = 3)).card ≤ 17 by omega)
  have pos : 0 < h := by linarith
  have ub : ∑ i, w i ^ 2 ≤ (5820:ℝ)/63 := by linarith
  have u := cs.trans (mul_le_mul_of_nonneg_right ub (by positivity))
  nlinarith only [u, mul_nonneg pos.le (sub_nonneg.mpr large), pos]

theorem frame_many
    (S : Finset (Finset (Fin 157))) (hcard : S.card = 136)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (hno12 : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
    (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (v0 : EuclideanSpace ℝ (Fin 157))
    (hdiag : ∀ x, inner ℝ (u x) (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (hv0_u : ∀ x, inner ℝ v0 (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (htight : ∀ w ∈ V, ∀ w' ∈ V,
      ∑ x : Fin 157, inner ℝ w (u x) * inner ℝ w' (u x) =
        12 * inner ℝ w w' + inner ℝ w v0 * inner ℝ w' v0)
    (hv : v0 ∈ V) (hv2 : inner ℝ v0 v0 = 21)
    (total : ∑ x : Fin 157, u x = (13 : ℝ) • v0)
    (w : EuclideanSpace ℝ (Fin 157)) (hw : w ∈ V)
    (proj : inner ℝ w v0 = inner ℝ w w)
    (orth : ∀ x, (S.filter (x ∈ ·)).card = 11 → inner ℝ w (u x) = 0)
    (large : 6 ≤ 5 * inner ℝ w w) :
    18 ≤ (univ.filter (fun x : Fin 157 => 13 - (S.filter (x ∈ ·)).card = 3)).card := by
  let d := fun x : Fin 157 => 13 - (S.filter (x ∈ ·)).card
  have rangeD (x) : d x ≤ 9 ∧ d x ≠ 1 := by
    refine ⟨delta_le_9 S hcard hsize hmeet hno12 x, ?_⟩
    have := hno12 x
    unfold d
    omega
  apply residual_many d (fun x => inner ℝ w (u x)) (inner ℝ w w) rangeD
  · intro x small
    have ne := (rangeD x).2
    by_cases hx : d x = 0
    · have he : inner ℝ (u x) (u x) = 0 := by
        rw [hdiag, show 13 - (S.filter (x ∈ ·)).card = 0 from hx]
        norm_num
      rw [inner_self_eq_zero.mp he, inner_zero_right]
    · apply orth
      unfold d at *
      omega
  · unfold d
    exact_mod_cast sum_delta_excess_eq S hcard hsize hmeet
  · rw [← inner_sum, total, inner_smul_right, proj]
  · have ht := htight v0 hv w hw
    rw [hv2, real_inner_comm w v0, proj] at ht
    simp_rw [hv0_u] at ht
    unfold d
    linarith
  · simp_rw [sq]
    rw [htight w hw w hw, proj]

  · exact large

theorem split_many
    (S : Finset (Finset (Fin 157))) (hcard : S.card = 136)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (hno12 : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
    (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (v0 : EuclideanSpace ℝ (Fin 157))
    (huV : ∀ x, u x ∈ V)
    (hdiag : ∀ x, inner ℝ (u x) (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (hsum_all : ∑ x : Fin 157, u x = (13 : ℝ) • v0)
    (hv0_u : ∀ x, inner ℝ v0 (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (htight : ∀ w ∈ V, ∀ w' ∈ V,
      ∑ x : Fin 157, inner ℝ w (u x) * inner ℝ w' (u x) =
        12 * inner ℝ w w' + inner ℝ w v0 * inner ℝ w' v0)
    {m0 : ℕ}
    (a b : {r // r ∈ univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)} → Fin m0)
    (hab : ∀ r, a r ≠ b r)
    (hgram : ∀ r s,
      inner ℝ (u r.1) (u s.1) = ∑ i : Fin m0,
        (if i = a r ∨ i = b r then (1 : ℝ) else 0) *
        (if i = a s ∨ i = b s then (1 : ℝ) else 0))
    (hv : v0 ∈ V) (hv2 : inner ℝ v0 v0 = 21)
    (hm : m0 = 20)
    (A0 B0 : Finset (Fin m0))
    (hunion : A0 ∪ B0 = univ) (hdisj : Disjoint A0 B0)
    (hbip : ∀ r, (a r ∈ A0 ∧ b r ∈ B0) ∨ (a r ∈ B0 ∧ b r ∈ A0))
    (side : A0.card = 9 ∨ A0.card = 11) :
    18 ≤ (univ.filter (fun x : Fin 157 => 13 - (S.filter (x ∈ ·)).card = 3)).card := by
  classical
  let R := univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)
  let T : ({r // r ∈ R} → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 157) :=
    { toFun := fun c => ∑ r, c r • u r.val
      map_add' := by intros; simp [add_smul, sum_add_distrib]
      map_smul' := by intros; simp [smul_sum, mul_smul] }
  let W := LinearMap.range T
  let p := W.starProjection v0
  have hp : p ∈ W := W.starProjection_apply_mem v0
  obtain ⟨c,hc⟩ := (show ∃ c, T c = p from hp)
  change ∑ r, c r • u r.val = p at hc
  have hpV : p ∈ V := by
    rw [← hc]
    exact V.sum_mem fun r _ => V.smul_mem _ (huV _)
  have perp := (Submodule.mem_orthogonal' W _).mp (W.sub_starProjection_mem_orthogonal v0)
  have po : inner ℝ (v0-p) p = 0 := perp p hp
  have proj : inner ℝ (v0-p) v0 = inner ℝ (v0-p) (v0-p) := by
    rw [inner_sub_right, po, sub_zero]
  have ort (x : Fin 157) (hx : (S.filter (x ∈ ·)).card = 11) :
      inner ℝ (v0-p) (u x) = 0 := by
    apply perp
    let r : {r // r ∈ R} := ⟨x, mem_filter.mpr ⟨mem_univ _,hx⟩⟩
    refine ⟨fun i => if i = r then 1 else 0, ?_⟩
    simp [T, ite_smul, r]
  apply frame_many S hcard hsize hmeet hno12 V u v0 hdiag hv0_u htight hv hv2
    hsum_all _ (V.sub_mem hv hpV) proj ort
  let y : Fin m0 → ℝ := fun i => ∑ r, if i = a r ∨ i = b r then c r else 0
  have norm : inner ℝ p p = ∑ i, y i * y i := by
    rw [← hc]
    exact edge_model_gram_eq R u a b hgram c c
  have mass : ∑ i, y i = inner ℝ v0 p := by
    unfold y
    rw [sum_comm, ← hc, inner_sum]
    apply sum_congr rfl
    intro r _
    have hr := (mem_filter.mp r.property).2
    rw [inner_smul_right, hv0_u, hr]
    have he : (univ.filter fun i => i = a r ∨ i = b r) = {a r,b r} := by ext; simp
    rw [← sum_filter, he, sum_pair (hab r)]
    norm_num
    ring
  have bound : (∑ i, (y i*y i - 2*y i + 1)) = inner ℝ (v0-p) (v0-p) - 1 := by
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← norm, mass, sum_const,
        card_univ, Fintype.card_fin, nsmul_eq_mul, hm]
    rw [inner_sub_left] at po
    rw [← proj, inner_sub_left, hv2, real_inner_comm v0 p]
    push_cast
    linarith
  have orth : ∀ s : Fin m0 → ℝ, (∀ r, s (a r) + s (b r) = 0) →
      ∑ i, s i * y i = 0 := by
    intro s hs
    unfold y
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro r _
    have he : (univ.filter fun i => i = a r ∨ i = b r) = {a r,b r} := by ext; simp
    simp_rw [mul_ite, mul_zero]
    rw [← sum_filter, he, sum_pair (hab r), ← add_mul, hs, zero_mul]

  let sgn : Fin m0 → ℝ := fun i => if i ∈ A0 then 1 else -1
  have hsgn_sq : ∀ i : Fin m0, sgn i * sgn i = 1 := fun i => by simp only [sgn]; split_ifs <;> norm_num
  have hsgn_edge : ∀ r : {r // r ∈ R}, sgn (a r) + sgn (b r) = 0 := fun r => by
    rcases hbip r with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have hnb : b r ∉ A0 := fun h => disjoint_left.mp hdisj h hb
      simp [sgn, ha, hnb]
    · have hna : a r ∉ A0 := fun h => disjoint_left.mp hdisj h ha
      simp [sgn, hna, hb]
  have hpq_sum : A0.card + B0.card = m0 := by
    have hc := congrArg Finset.card hunion
    rw [card_union_of_disjoint hdisj, card_univ, Fintype.card_fin] at hc; omega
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
  have hz := orth sgn hsgn_edge
  have test (t : ℝ) : 0 ≤ (∑ i, (y i*y i - 2*y i + 1)) -
      2*t*((p-q : ℤ):ℝ) + (m0:ℝ)*t^2 := by
    have nn : 0 ≤ ∑ i, ((y i*y i - 2*y i + 1) + 2*t*(sgn i*y i) -
        2*t*sgn i + t^2) := by
      apply sum_nonneg
      intro i _
      nlinarith [sq_nonneg (y i - 1 + t*sgn i),
        congrArg (fun x : ℝ => t^2*x) (hsgn_sq i)]
    rw [sum_add_distrib, sum_sub_distrib, sum_add_distrib, ← mul_sum, hz,
        ← mul_sum, hsum_sgn, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at nn
    linarith
  have l := test (-1/10)
  have r := test (1/10)
  rw [bound,hm] at l r
  unfold p q at l r
  have left : A0.card = 9 ∧ B0.card = 11 ∨ A0.card = 11 ∧ B0.card = 9 := by omega
  rcases left with ⟨ha,hb⟩|⟨ha,hb⟩ <;> rw [ha,hb] at l r <;> push_cast at l r <;> linarith

end Seed136Frame

-- Seed136Connected
namespace Seed136Frame
open Finset
private theorem dot_connected {ι : Type} [Fintype ι] (x y : EuclideanSpace ℝ ι) :
    inner ℝ x y = ∑ i, x i * y i := by
  rw [PiLp.inner_apply]
  exact sum_congr rfl fun i _ => by simp [mul_comm]

theorem hard_splits : (∀ (S : Finset (Finset (Fin 157))), S.card = 136 →
    (∀ b ∈ S, b.card = 13) →
    (∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1) →
    (∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12) →
    ∀ (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
      (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
      (v0 : EuclideanSpace ℝ (Fin 157)),
      (Module.finrank ℝ V = 21 ∧
      (∀ x, u x ∈ V) ∧
      v0 ∈ V ∧
      (∀ x, inner ℝ (u x) (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ)) ∧
      (∀ x y, x ≠ y → inner ℝ (u x) (u y) =
        if (∀ L ∈ S, x ∈ L → y ∉ L) then 1 else 0) ∧
      (∀ L ∈ S, ∑ x ∈ L, u x = v0) ∧
      (∑ x : Fin 157, u x = (13 : ℝ) • v0) ∧
      (∀ x, inner ℝ v0 (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ)) ∧
      inner ℝ v0 v0 = 21 ∧
      (∀ w ∈ V, ∀ w' ∈ V,
        ∑ x : Fin 157, inner ℝ w (u x) * inner ℝ w' (u x) =
          12 * inner ℝ w w' + inner ℝ w v0 * inner ℝ w' v0)) →
      let R := univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)
      ∀ (m : ℕ), (m = 20 ∨ m = 21) →
      ∀ (a b : {r // r ∈ R} → Fin m) (G : SimpleGraph (Fin m)),
        (∀ r, a r ≠ b r) →
        (∀ r s, r ≠ s → ({a r, b r} : Finset (Fin m)) ≠ {a s, b s}) →
        (∀ i, ∃ r, i = a r ∨ i = b r) →
        (∀ r s : {r // r ∈ R}, inner ℝ (u r.1) (u s.1) = ∑ i : Fin m,
          (if i = a r ∨ i = b r then (1 : ℝ) else 0) *
          (if i = a s ∨ i = b s then (1 : ℝ) else 0)) →
        (∀ x y, G.Adj x y ↔ ∃ r, (a r = x ∧ b r = y) ∨ (a r = y ∧ b r = x)) →
        G.Connected →
        ∀ (A B : Finset (Fin m)) (i : Fin m), i ∈ A → A ∪ B = univ → Disjoint A B →
        (∀ r, (a r ∈ A ∧ b r ∈ B) ∨ (a r ∈ B ∧ b r ∈ A)) →
        (∀ (x : Fin m) (w : G.Walk x i),
          (-1 : ℝ) ^ w.length = if x ∈ A then (1 : ℝ) else -1) →
        ((A.card + B.card = 20 ∧ (A.card = 9 ∨ A.card = 11)) ∨
          (A.card + B.card = 21 ∧ (A.card = 9 ∨ A.card = 12))) →
        ∃ w ∈ V, inner ℝ w w = 1 ∧ inner ℝ w v0 = 1 ∧
          ∀ x, ∃ k : ℤ, inner ℝ w (u x) = (k : ℝ)) := by
  classical
  intro S hc hs hm hn V u v F R m sz a b G ab _dist _active gram adj conn
    A B i hi cover disj cross walk rem
  have countAB := congrArg Finset.card cover
  rw [card_union_of_disjoint disj, card_univ, Fintype.card_fin] at countAB
  obtain ⟨dim,hu,hv,diag,off,lines,total,vu,vv,tight⟩ := F
  let U : Fin 157 → V := fun x => ⟨u x, hu x⟩
  let v' : V := ⟨v,hv⟩
  let d := fun x : Fin 157 => 13 - (S.filter (x ∈ ·)).card
  have root (r : {r // r ∈ R}) : inner ℝ v' (U r.val) = 2 := by
    change inner ℝ v (u r.val) = 2
    rw [vu, (mem_filter.mp r.property).2]
    norm_num
  obtain ⟨e,ev,edge⟩ := coords dim sz v' (fun r : {r // r ∈ R} => U r.val) a b ab vv root gram
  let Y : Fin 157 → (Fin m ⊕ Fin (21-m)) → ℝ := fun x j => e (U x) j
  have intG (x y : Fin 157) : ∃ k : ℤ, inner ℝ (u x) (u y) = k := by
    by_cases h : x = y
    · subst y
      exact ⟨(d x : ℤ),by rw [diag]; simp [d]⟩
    rw [off x y h]
    split
    · exact ⟨1,by norm_num⟩
    · exact ⟨0,by norm_num⟩
  have mass (x : Fin 157) : ∑ j, Y x j = (d x : ℝ) := by
    have h := e.inner_map_map v' (U x)
    rw [dot_connected] at h
    simp_rw [ev, one_mul] at h
    exact h.trans (vu x)
  have edges (x : Fin 157) (r : {r // r ∈ R}) :
      ∃ k : ℤ, Y x (.inl (a r)) + Y x (.inl (b r)) = k := by
    obtain ⟨k,hk⟩ := intG r.val x
    exact ⟨k,(edge r (U x)).symm.trans hk⟩
  have left : ∑ j : Fin m, (Sum.elim (fun i : Fin m => if i ∈ A then (1:ℤ) else -1) (fun _ : Fin (21-m) => (B.card:ℤ)-A.card)) (.inl j) = (A.card : ℤ) - B.card := by
    rw [← cover, sum_union disj]
    have ha : ∀ j ∈ A, (Sum.elim (fun i : Fin m => if i ∈ A then (1:ℤ) else -1) (fun _ : Fin (21-m) => (B.card:ℤ)-A.card)) (.inl j) = 1 := fun j hj => by simp [hj]
    have hb : ∀ j ∈ B, (Sum.elim (fun i : Fin m => if i ∈ A then (1:ℤ) else -1) (fun _ : Fin (21-m) => (B.card:ℤ)-A.card)) (.inl j) = -1 := fun j hj => by
      have no : j ∉ A := fun ha => disjoint_left.mp disj ha hj
      simp [no]
    rw [sum_congr rfl ha, sum_congr rfl hb, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    ring
  have count : ∑ j, (Sum.elim (fun i : Fin m => if i ∈ A then (1:ℤ) else -1) (fun _ : Fin (21-m) => (B.card:ℤ)-A.card)) j =
      (A.card : ℤ) - B.card + ((21-m:ℕ):ℤ)*((B.card:ℤ)-A.card) := by
    rw [Fintype.sum_sum_type, left]
    simp [Sum.elim_inl,Sum.elim_inr]; ring
  have bal (h : m = 20) : ∑ j, (Sum.elim (fun i : Fin m => if i ∈ A then (1:ℤ) else -1) (fun _ : Fin (21-m) => (B.card:ℤ)-A.card)) j = 0 := by rw [count,show 21-m=1 by omega]; norm_num
  choose t z half shift using fun x => residues sz R a b G adj conn A B i walk bal
    (Y x) (d x) (mass x) (edges x)
  have card : Fintype.card ((Fin m ⊕ Fin (21-m))) = 21 := by
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]; omega
  let c : ℤ := if A.card < B.card then -1 else 1
  let s (j) := c * (Sum.elim (fun i : Fin m => if i ∈ A then (1:ℤ) else -1) (fun _ : Fin (21-m) => (B.card:ℤ)-A.card)) j
  let a' (x) := (c:ℝ) * t x
  have sh (x j) : e (U x) j = (z x j:ℝ)+a' x*s j := by
    change Y x j = _
    rw [shift]
    unfold a' s c
    split <;> push_cast <;> ring
  have ha (x) : |a' x| ≤ 1/2 := by
    unfold a' c
    split <;> simpa using half x
  have si (j) : s (.inl j) = 1 ∨ s (.inl j) = -1 := by
    simp only [s,c,Sum.elim_inl]; split_ifs <;> norm_num
  have tot : ∑ x, U x = (13:ℝ) • v' := by
    apply Subtype.ext
    simpa [U,v',Submodule.coe_sum] using total
  have bl (L) (h : L ∈ S) : ∑ x ∈ L, U x = v' := by
    apply Subtype.ext
    simpa [U,v',Submodule.coe_sum] using lines L h
  have tt (w : V) : ∑ x, inner ℝ w (U x)*inner ℝ w (U x) =
      12*inner ℝ w w + inner ℝ w v' * inner ℝ w v' := tight w w.property w w.property
  have get := transfer (ι := (Fin m ⊕ Fin (21-m))) S hc hs hm hn d (fun _ => rfl) v' U diag off vu bl tot tt
  suffices out : ∃ w : V, inner ℝ w w = 1 ∧ inner ℝ w v' = 1 ∧
      ∀ x, ∃ l : ℤ, inner ℝ w (U x) = (l:ℝ) by
    obtain ⟨w,hw,hv0,hint⟩ := out
    exact ⟨w.val,w.property,hw,hv0,hint⟩
  rcases sz with h20|h21
  · let p : (Fin m ⊕ Fin (21-m)) := .inr ⟨0,by omega⟩
    have pad : s p = -2 := by
      simp only [p,s,c,Sum.elim_inr]
      split <;> omega
    have sign (j) (ne : j ≠ p) : s j = 1 ∨ s j = -1 := by
      cases j with
      | inl j => exact si j
      | inr j =>
        have eq : j.val = 0 := by have := j.isLt; omega
        exact (ne (congrArg Sum.inr (Fin.ext eq))).elim
    have ss : ∑ j, s j = 0 := by unfold s; rw [← mul_sum,bal h20,mul_zero]
    have many := split_many S hc hs hm hn V u v hu diag total vu tight a b ab gram hv vv
      h20 A B cover disj cross (by omega)
    have le (x y) (h : x ≠ y) : inner ℝ (U x) (U y) ≤ 1 := by
      change inner ℝ (u x) (u y) ≤ 1
      rw [off x y h]; split <;> norm_num
    obtain ⟨f,fv,ok⟩ := both v' U d diag vu intG le e ev card s z a' sh ha p pad sign ss many
    exact get f fv card ok
  · apply get e ev card
    right
    refine ⟨s,z,a',?_,?_,sh⟩
    · intro j
      cases j with
      | inl j => exact si j
      | inr j => have := j.isLt; omega
    unfold s c
    rw [← mul_sum,count,show 21-m = 0 by omega]
    split <;> omega

theorem reduce_to_cut (cut : (∀ (S : Finset (Finset (Fin 157))), S.card = 136 →
    (∀ b ∈ S, b.card = 13) →
    (∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1) →
    (∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12) →
    ∀ (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
      (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
      (v0 : EuclideanSpace ℝ (Fin 157)),
      (Module.finrank ℝ V = 21 ∧
      (∀ x, u x ∈ V) ∧
      v0 ∈ V ∧
      (∀ x, inner ℝ (u x) (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ)) ∧
      (∀ x y, x ≠ y → inner ℝ (u x) (u y) =
        if (∀ L ∈ S, x ∈ L → y ∉ L) then 1 else 0) ∧
      (∀ L ∈ S, ∑ x ∈ L, u x = v0) ∧
      (∑ x : Fin 157, u x = (13 : ℝ) • v0) ∧
      (∀ x, inner ℝ v0 (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ)) ∧
      inner ℝ v0 v0 = 21 ∧
      (∀ w ∈ V, ∀ w' ∈ V,
        ∑ x : Fin 157, inner ℝ w (u x) * inner ℝ w' (u x) =
          12 * inner ℝ w w' + inner ℝ w v0 * inner ℝ w' v0)) →
      ∀ A B : Finset (Fin 157),
      A ∪ B = univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11) →
      Disjoint A B → A.Nonempty → B.Nonempty →
      (∀ a ∈ A, ∀ b ∈ B, ∃ L ∈ S, a ∈ L ∧ b ∈ L) →
      (∀ x : Fin 157, 13 - (S.filter (x ∈ ·)).card ≤ 3) →
      (A ∪ B).card = 63 →
      (univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 10)).card = 49 →
      (∀ x ∈ A ∪ B, (univ.filter (fun y : Fin 157 => (S.filter (y ∈ ·)).card = 11 ∧
        y ≠ x ∧ ∀ L ∈ S, x ∈ L → y ∉ L)).card = 10) →
      (∀ L ∈ S, (A ∩ L).card * B.card = (B ∩ L).card * A.card) →
      ∃ w ∈ V, inner ℝ w w = 1 ∧ inner ℝ w v0 = 1 ∧
        ∀ x, ∃ k : ℤ, inner ℝ w (u x) = (k : ℝ))) : (∀ S : Finset (Finset (Fin 157)), S.card = 136 →
    (∀ b ∈ S, b.card = 13) →
    (∀ b ∈ S, ∀ c ∈ S, b ≠ c → ∃! x, x ∈ b ∧ x ∈ c) →
    (∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12) →
    ∃ T : Finset (Finset (Fin 157)), S ⊆ T ∧ T.card = 137 ∧
      (∀ b ∈ T, b.card = 13) ∧ ∀ b ∈ T, ∀ c ∈ T, b ≠ c → ∃! x, x ∈ b ∧ x ∈ c) := reduce_136 cut hard_splits

end Seed136Frame

-- Seed136CutSize

/- The disconnected branch has 63 roots and constant root proportions
   on all old blocks. The eleven blocks on any root cannot all contain
   nine roots, since their remaining roots would all be distinct. -/
namespace Seed136Frame
open Finset

/- The degree sum 148 is the incidence count from Seed136Frame. -/
lemma root_count_on_block

    (S : Finset (Finset (Fin 157))) (hcard : S.card = 136)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (hno12 : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12)
    (h3 : ∀ x : Fin 157, 13 - (S.filter (x ∈ ·)).card ≤ 3)
    (R : Finset (Fin 157))
    (hR : R = univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11))
    (L : Finset (Fin 157)) (hL : L ∈ S) :
    (R ∩ L).card = 0 ∨ (R ∩ L).card = 3 ∨ (R ∩ L).card = 6 ∨ (R ∩ L).card = 9 := by
  have hr_sum : ∑ p ∈ L, (S.filter (p ∈ ·)).card = 148 := by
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

  have hpart : ∀ x ∈ L, (S.filter (x ∈ ·)).card +
      2 * (if x ∈ R then 1 else 0) +
      3 * (if (S.filter (x ∈ ·)).card = 10 then 1 else 0) = 13 := by
    intro x _
    have hbound := h3 x
    have hle := deg_le_13 S hsize hmeet x
    have hne := hno12 x
    simp only [hR, mem_filter, mem_univ, true_and]
    split_ifs <;> omega
  have he := sum_congr rfl hpart
  rw [sum_add_distrib, sum_add_distrib, hr_sum, ← mul_sum, ← mul_sum,
    ← card_filter, filter_mem_eq_inter, inter_comm L R,
    sum_const, smul_eq_mul, hsize L hL] at he
  omega

/- Every root lies on a block with three or six roots. -/
lemma root_small_block

    (S : Finset (Finset (Fin 157))) (hcard : S.card = 136)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (hno12 : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12)
    (h3 : ∀ x : Fin 157, 13 - (S.filter (x ∈ ·)).card ≤ 3)
    (R : Finset (Fin 157))
    (hR : R = univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11))
    (h63 : R.card = 63)
    (x : Fin 157) (hx : x ∈ R) :
    ∃ L ∈ S, x ∈ L ∧ ((R ∩ L).card = 3 ∨ (R ∩ L).card = 6) := by
  by_contra! h
  let D := S.filter (x ∈ ·)
  let F := fun L : Finset (Fin 157) => (R ∩ L).erase x
  have h11 : D.card = 11 := (mem_filter.mp (hR ▸ hx : x ∈ univ.filter
    (fun y : Fin 157 => (S.filter (y ∈ ·)).card = 11))).2
  have h8 : ∀ L ∈ D, (F L).card = 8 := by
    intro L hL
    obtain ⟨hLS,hxL⟩ := mem_filter.mp hL
    have hr := root_count_on_block S hcard hsize hmeet hno12 h3 R hR L hLS
    have hno := h L hLS hxL
    have hx' : x ∈ R ∩ L := mem_inter.mpr ⟨hx,hxL⟩
    have hpos := card_pos.mpr (show (R ∩ L).Nonempty from ⟨x,hx'⟩)
    unfold F
    rw [card_erase_of_mem hx']
    omega
  have hd : (D : Set (Finset (Fin 157))).PairwiseDisjoint F := by
    intro L hL M hM hne
    obtain ⟨hLS,hxL⟩ := mem_filter.mp hL
    obtain ⟨hMS,hxM⟩ := mem_filter.mp hM
    apply disjoint_left.mpr
    intro y hyL hyM
    have hu := card_eq_one_iff_existsUnique.mp (hmeet L hLS M hMS hne)
    exact (mem_erase.mp hyL).1 (hu.unique
      (mem_inter.mpr ⟨(mem_inter.mp (mem_erase.mp hyL).2).2,
        (mem_inter.mp (mem_erase.mp hyM).2).2⟩)
      (mem_inter.mpr ⟨hxL,hxM⟩))
  have hs : D.biUnion F ⊆ R.erase x := by
    intro y hy
    obtain ⟨L,_,hyL⟩ := mem_biUnion.mp hy
    exact mem_erase.mpr ⟨(mem_erase.mp hyL).1,(mem_inter.mp (mem_erase.mp hyL).2).1⟩
  have hle := card_le_card hs
  rw [card_biUnion hd, sum_congr rfl h8, sum_const, smul_eq_mul, h11,
    card_erase_of_mem hx, h63] at hle
  omega

/- Any nontrivial cut in the unjoined-root graph has parts of sizes 21 and 42. -/
lemma root_cut_size
    (S : Finset (Finset (Fin 157))) (hcard : S.card = 136)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (hno12 : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12)
    (A B : Finset (Fin 157))
    (hR : A ∪ B = univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11))
    (hdisj : Disjoint A B)
    (hjoin : ∀ a ∈ A, ∀ b ∈ B, ∃ L ∈ S, a ∈ L ∧ b ∈ L)
    (hA : A.Nonempty) (hB : B.Nonempty) :
    (A.card = 21 ∧ B.card = 42) ∨ (A.card = 42 ∧ B.card = 21) := by
  obtain ⟨h3,h63,_⟩ := root_cut_profile S hcard hsize hmeet hno12 A B hR hdisj hjoin hA hB
  obtain ⟨x,hx⟩ := hA
  obtain ⟨L,hL,_,hcount⟩ := root_small_block S hcard hsize hmeet hno12 h3 (A ∪ B)
    hR h63 x (mem_union_left B hx)
  have hp := (root_cut_equality S hcard hsize hmeet hno12 A B hR hdisj hjoin
    ⟨x,hx⟩ hB).2 L hL
  have hsum : ((A ∪ B) ∩ L).card = (A ∩ L).card + (B ∩ L).card := by
    have hd : Disjoint (A ∩ L) (B ∩ L) :=
      disjoint_left.mpr fun _ ha hb => disjoint_left.mp hdisj (mem_inter.mp ha).1 (mem_inter.mp hb).1
    rw [union_inter_distrib_right, card_union_of_disjoint hd]
  rw [card_union_of_disjoint hdisj] at h63
  have he : ((A ∪ B) ∩ L).card * A.card = (A ∩ L).card * 63 := by
    rw [hsum, add_mul, ← hp, ← mul_add, h63]
  have ha := card_pos.mpr (show A.Nonempty from ⟨x,hx⟩)
  have hb := hB.card_pos
  rcases hcount with h | h <;> rw [h] at he <;> omega


/- The smaller side of a nontrivial cut is a connected component. -/
lemma root_cut_small_connected
    (S : Finset (Finset (Fin 157))) (hcard : S.card = 136)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (hno12 : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12)
    (A B : Finset (Fin 157))
    (hR : A ∪ B = univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11))
    (hdisj : Disjoint A B)
    (hjoin : ∀ a ∈ A, ∀ b ∈ B, ∃ L ∈ S, a ∈ L ∧ b ∈ L)
    (h21 : A.card = 21)
    (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (hoff : ∀ x y, x ≠ y → inner ℝ (u x) (u y) = if (∀ L ∈ S, x ∈ L → y ∉ L) then 1 else 0) :
    ∀ C D : Finset (Fin 157), C ∪ D = A → Disjoint C D →
      (∀ c ∈ C, ∀ d ∈ D, inner ℝ (u c) (u d) = 0) → C.Nonempty → D.Nonempty → False := by
  intro C D hCD hd orth hc hdne
  have hsub : ∀ c ∈ C, c ∈ A := fun c h => hCD ▸ mem_union_left D h
  have hdis : Disjoint C (D ∪ B) := by
    apply disjoint_left.mpr
    intro c h k
    rcases mem_union.mp k with kd | kb
    · exact disjoint_left.mp hd h kd
    · exact disjoint_left.mp hdisj (hsub c h) kb
  have hcover : C ∪ (D ∪ B) = univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11) :=
    by rw [← union_assoc,hCD,hR]
  have hjoin' : ∀ c ∈ C, ∀ d ∈ D ∪ B, ∃ L ∈ S, c ∈ L ∧ d ∈ L := by
    intro c h d k
    rcases mem_union.mp k with kd | kb
    · have ne : c ≠ d := by rintro rfl; exact disjoint_left.mp hd h kd
      have q := orth c h d kd
      by_contra! hn
      rw [hoff c d ne, if_pos hn] at q
      norm_num at q
    · exact hjoin c (hsub c h) d kb
  have hsize' := root_cut_size S hcard hsize hmeet hno12 C (D ∪ B)
    hcover hdis hjoin' hc (hdne.mono (subset_union_left))
  have he := congrArg Finset.card hCD
  rw [card_union_of_disjoint hd] at he
  have hp := hdne.card_pos
  omega

/- For a 21-root component, the sum divided by twelve pairs to one
on its roots and has squared norm 7/4. -/
lemma root_cut_weight
    (S : Finset (Finset (Fin 157))) (hcard : S.card = 136)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (hno12 : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12)
    (A B : Finset (Fin 157))
    (hR : A ∪ B = univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11))
    (hdisj : Disjoint A B)
    (hjoin : ∀ a ∈ A, ∀ b ∈ B, ∃ L ∈ S, a ∈ L ∧ b ∈ L)
    (h21 : A.card = 21)
    (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (hoff : ∀ x y, x ≠ y → inner ℝ (u x) (u y) = if (∀ L ∈ S, x ∈ L → y ∉ L) then 1 else 0)
    (hdiag : ∀ x, inner ℝ (u x) (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ)) :
    let w := (1 / 12 : ℝ) • ∑ c ∈ A, u c
    (∀ x ∈ A, inner ℝ w (u x) = 1) ∧ inner ℝ w w = 7 / 4 ∧
    (∀ x ∈ A, (A.filter (fun y => inner ℝ (u x) (u y) = 1)).card = 10) := by
  intro w
  have neA : A.Nonempty := card_pos.mp (by omega)
  have neB : B.Nonempty := by
    have hb := card_roots_ge_63 S hcard hsize hmeet hno12
    rw [← hR, card_union_of_disjoint hdisj] at hb
    exact card_pos.mp (by omega)
  have hreg := (root_cut_equality S hcard hsize hmeet hno12 A B hR hdisj hjoin neA neB).1
  have hA : ∀ x ∈ A, (S.filter (x ∈ ·)).card = 11 := by
    intro x hx
    have h := mem_union_left B hx
    rw [hR] at h
    exact (mem_filter.mp h).2
  have degree : ∀ x ∈ A, (A.filter (fun y => inner ℝ (u x) (u y) = 1)).card = 10 := by
    intro x hx
    rw [← hreg x (mem_union_left B hx)]
    congr 1
    ext y
    simp only [mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨hy,he⟩
      have hne : y ≠ x := by
        rintro rfl
        rw [hdiag, hA y hy] at he
        norm_num at he
      refine ⟨hA y hy,hne,?_⟩
      rw [hoff x y hne.symm] at he
      split_ifs at he with h
      · exact h
      · norm_num at he
    · rintro ⟨hy,hne,hn⟩
      have hmem : y ∈ A ∪ B := by rw [hR]; exact mem_filter.mpr ⟨mem_univ _,hy⟩
      have hya : y ∈ A := by
        apply (mem_union.mp hmem).resolve_right
        intro hyb
        obtain ⟨L,hL,hxL,hyL⟩ := hjoin x hx y hyb
        exact hn L hL hxL hyL
      exact ⟨hya, by rw [hoff x y hne.symm, if_pos hn]⟩
  have hw : ∀ x ∈ A, inner ℝ w (u x) = 1 := by
    intro x hx
    have he : ∀ y ∈ A, inner ℝ (u x) (u y) =
        (if y = x then 2 else 0) + (if inner ℝ (u x) (u y) = 1 then 1 else 0) := by
      intro y _
      by_cases hy : y = x
      · subst y
        rw [hdiag, hA x hx]
        norm_num
      rw [hoff x y (Ne.symm hy)]
      split <;> simp
    dsimp only [w]
    rw [real_inner_comm,real_inner_smul_right, inner_sum, sum_congr rfl he,
      sum_add_distrib, sum_ite_eq', if_pos hx, ← sum_filter, sum_const,
      nsmul_eq_mul, degree x hx]
    norm_num
  refine ⟨hw, ?_, degree⟩
  change inner ℝ w ((1 / 12 : ℝ) • ∑ c ∈ A, u c) = _
  rw [real_inner_smul_right, inner_sum, sum_congr rfl hw, sum_const, nsmul_eq_mul,h21]
  norm_num

/- The half-integral pairings on the threes follow by zero variance.
Together with the previous lemma this gives integer pairings of 2w
against every frame point. -/
lemma root_cut_half_pairings
    (S : Finset (Finset (Fin 157))) (hcard : S.card = 136)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (hno12 : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12)
    (A B : Finset (Fin 157))
    (hR : A ∪ B = univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11))
    (hdisj : Disjoint A B)
    (hjoin : ∀ a ∈ A, ∀ b ∈ B, ∃ L ∈ S, a ∈ L ∧ b ∈ L)
    (h21 : A.card = 21)
    (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (hoff : ∀ x y, x ≠ y → inner ℝ (u x) (u y) = if (∀ L ∈ S, x ∈ L → y ∉ L) then 1 else 0)
    (hdiag : ∀ x, inner ℝ (u x) (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ)) 
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
    (v : EuclideanSpace ℝ (Fin 157))
    (hu : ∀ x, u x ∈ V)
    (htotal : ∑ x : Fin 157, u x = (13 : ℝ) • v)
    (hvu : ∀ x, inner ℝ v (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (htight : ∀ a ∈ V, ∀ b ∈ V, ∑ x : Fin 157, inner ℝ a (u x) * inner ℝ b (u x) =
        12 * inner ℝ a b + inner ℝ a v * inner ℝ b v) :
    let w := (1 / 12 : ℝ) • ∑ c ∈ A, u c
    inner ℝ w v = 7/2 ∧ ∀ x : Fin 157, inner ℝ w (u x) =
      if x ∈ A then 1 else if (S.filter (x ∈ ·)).card = 10 then 1/2 else 0 := by
  intro w
  obtain ⟨hon,hww,_⟩ := root_cut_weight S hcard hsize hmeet hno12 A B hR hdisj hjoin h21 u hoff hdiag
  have hA : ∀ x ∈ A, (S.filter (x ∈ ·)).card = 11 := by
    intro x hx
    have h := mem_union_left B hx
    rw [hR] at h
    exact (mem_filter.mp h).2
  have hwv : inner ℝ w v = 7/2 := by
    have he : ∀ x ∈ A, inner ℝ v (u x) = 2 := fun x hx => by
      rw [hvu, hA x hx]; norm_num
    dsimp only [w]
    rw [real_inner_comm,real_inner_smul_right,inner_sum,sum_congr rfl he,
      sum_const,nsmul_eq_mul,h21]
    norm_num
  have hB : B.Nonempty := by
    have hb := card_roots_ge_63 S hcard hsize hmeet hno12
    rw [← hR, card_union_of_disjoint hdisj] at hb
    exact card_pos.mp (by omega)
  obtain ⟨hle,_,hn⟩ := root_cut_profile S hcard hsize hmeet hno12 A B hR hdisj hjoin
    (card_pos.mp (by omega)) hB
  let X := univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 10)
  have hout : ∀ x ∉ X, inner ℝ w (u x) = if x ∈ A then 1 else 0 := by
    intro x hx
    by_cases ha : x ∈ A
    · rw [if_pos ha]; exact hon x ha
    rw [if_neg ha]
    by_cases hr : (S.filter (x ∈ ·)).card = 11
    · have hmem : x ∈ A ∪ B := by rw [hR]; exact mem_filter.mpr ⟨mem_univ _,hr⟩
      have hb := (mem_union.mp hmem).resolve_left ha
      dsimp only [w]
      rw [real_inner_smul_left,sum_inner]
      have hz : ∀ y ∈ A, inner ℝ (u y) (u x) = 0 := by
        intro y hy
        have ne : y ≠ x := by rintro rfl; exact ha hy
        obtain ⟨L,hL,hyL,hxL⟩ := hjoin y hy x hb
        rw [hoff y x ne, if_neg (fun h => h L hL hyL hxL)]
      rw [sum_eq_zero hz,mul_zero]
    have h13 : (S.filter (x ∈ ·)).card = 13 := by
      simp only [X,mem_filter,mem_univ,true_and] at hx
      have := hle x
      have := hno12 x
      have := deg_le_13 S hsize hmeet x
      omega
    have hz : u x = 0 := by
      apply (inner_self_eq_zero (𝕜 := ℝ)).mp
      rw [hdiag,h13]; norm_num
    rw [hz,inner_zero_right]
  have hwV : w ∈ V := V.smul_mem _ (V.sum_mem fun x _ => hu x)
  have hsum := htight w hwV w hwV
  change inner ℝ w w = 7/4 at hww
  rw [hww,hwv] at hsum
  have ht : ∑ x : Fin 157, inner ℝ w (u x) = 13 * (7/2) := by
    rw [← inner_sum, htotal,real_inner_smul_right,hwv]
  have var : ∑ x ∈ X, (inner ℝ w (u x) - 1/2)^2 = 0 := by
    have hs : ∑ x ∈ X, (inner ℝ w (u x) * inner ℝ w (u x) - inner ℝ w (u x)) =
        ∑ x : Fin 157, (inner ℝ w (u x) * inner ℝ w (u x) - inner ℝ w (u x)) := by
      refine sum_subset (subset_univ X) ?_
      intro x _ hx
      rw [hout x hx]
      split <;> norm_num
    have he : ∀ x ∈ X, (inner ℝ w (u x) - 1/2)^2 =
        (inner ℝ w (u x) * inner ℝ w (u x) - inner ℝ w (u x)) + 1/4 :=
      fun _ _ => by ring
    change X.card = 49 at hn
    rw [sum_congr rfl he, sum_add_distrib,hs, sum_sub_distrib,hsum,ht,sum_const,
      nsmul_eq_mul,hn]
    norm_num
  refine ⟨hwv,?_⟩
  intro x
  by_cases h : (S.filter (x ∈ ·)).card = 10
  · have ha : x ∉ A := fun hx => by have := hA x hx; omega
    rw [if_neg ha,if_pos h]
    have hx : x ∈ X := mem_filter.mpr ⟨mem_univ _,h⟩
    have hz := (sum_eq_zero_iff_of_nonneg (fun y _ => sq_nonneg (inner ℝ w (u y) - 1/2))).mp var x hx
    nlinarith
  · rw [if_neg h]
    exact hout x (fun hx => h (mem_filter.mp hx).2)

end Seed136Frame

-- Seed136Solved

namespace Seed136Frame
open Finset

theorem cut_direction : (∀ (S : Finset (Finset (Fin 157))), S.card = 136 →
    (∀ b ∈ S, b.card = 13) →
    (∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1) →
    (∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12) →
    ∀ (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
      (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
      (v0 : EuclideanSpace ℝ (Fin 157)),
      (Module.finrank ℝ V = 21 ∧
      (∀ x, u x ∈ V) ∧
      v0 ∈ V ∧
      (∀ x, inner ℝ (u x) (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ)) ∧
      (∀ x y, x ≠ y → inner ℝ (u x) (u y) =
        if (∀ L ∈ S, x ∈ L → y ∉ L) then 1 else 0) ∧
      (∀ L ∈ S, ∑ x ∈ L, u x = v0) ∧
      (∑ x : Fin 157, u x = (13 : ℝ) • v0) ∧
      (∀ x, inner ℝ v0 (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ)) ∧
      inner ℝ v0 v0 = 21 ∧
      (∀ w ∈ V, ∀ w' ∈ V,
        ∑ x : Fin 157, inner ℝ w (u x) * inner ℝ w' (u x) =
          12 * inner ℝ w w' + inner ℝ w v0 * inner ℝ w' v0)) →
      ∀ A B : Finset (Fin 157),
      A ∪ B = univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11) →
      Disjoint A B → A.Nonempty → B.Nonempty →
      (∀ a ∈ A, ∀ b ∈ B, ∃ L ∈ S, a ∈ L ∧ b ∈ L) →
      (∀ x : Fin 157, 13 - (S.filter (x ∈ ·)).card ≤ 3) →
      (A ∪ B).card = 63 →
      (univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 10)).card = 49 →
      (∀ x ∈ A ∪ B, (univ.filter (fun y : Fin 157 => (S.filter (y ∈ ·)).card = 11 ∧
        y ≠ x ∧ ∀ L ∈ S, x ∈ L → y ∉ L)).card = 10) →
      (∀ L ∈ S, (A ∩ L).card * B.card = (B ∩ L).card * A.card) →
      ∃ w ∈ V, inner ℝ w w = 1 ∧ inner ℝ w v0 = 1 ∧
        ∀ x, ∃ k : ℤ, inner ℝ w (u x) = (k : ℝ)) := by
  classical
  intro S hc hs hm hn V u v F A B hR hd ha hb join _ _ _ _ _
  obtain ⟨dim,hu,hv,diag,off,lines,total,vu,vv,tight⟩ := F
  obtain ⟨C,D,union,dis,joint,size⟩ :
      ∃ C D : Finset (Fin 157),
        C ∪ D = univ.filter (fun x => (S.filter (x ∈ ·)).card = 11) ∧ Disjoint C D ∧
        (∀ x ∈ C, ∀ y ∈ D, ∃ L ∈ S, x ∈ L ∧ y ∈ L) ∧ C.card = 21 := by
    rcases root_cut_size S hc hs hm hn A B hR hd join ha hb with l|r
    · exact ⟨A,B,hR,hd,join,l.1⟩
    refine ⟨B,A,by rw [union_comm,hR],hd.symm,?_,r.2⟩
    intro x hx y hy
    obtain ⟨L,hL,hyL,hxL⟩ := join y hy x hx
    exact ⟨L,hL,hxL,hyL⟩
  let w := (1 / 12 : ℝ) • ∑ c ∈ C, u c
  have hw : w ∈ V := V.smul_mem _ (V.sum_mem fun x _ => hu x)
  obtain ⟨one,ww,ten⟩ := root_cut_weight S hc hs hm hn C D union dis joint size u off diag
  obtain ⟨wv,wx⟩ := root_cut_half_pairings S hc hs hm hn C D union dis joint size
      u off diag V v hu total vu tight
  have wu (x) : ∃ k : ℤ, 2 * inner ℝ w (u x) = k := by
    unfold w
    rw [wx]
    split
    · exact ⟨2,by norm_num⟩
    split
    · exact ⟨1,by norm_num⟩
    exact ⟨0,by norm_num⟩
  have pair (x y) : ∃ k : ℤ, inner ℝ (u x) (u y) = k := by
    by_cases h : x=y
    · subst y
      rw [diag]
      exact ⟨_,(Int.cast_natCast _).symm⟩
    rw [off x y h]
    split
    · exact ⟨1,by norm_num⟩
    exact ⟨0,by norm_num⟩
  have deg (x) (hx : x ∈ C) : (S.filter (x ∈ ·)).card = 11 := by
    have hr := mem_union_left D hx
    rw [union] at hr
    exact (mem_filter.mp hr).2
  have du (x) (hx : x ∈ C) : inner ℝ (u x) (u x) = 2 := by rw [diag,deg x hx]; norm_num
  have dv (x) (hx : x ∈ C) : inner ℝ v (u x) = 2 := by rw [vu,deg x hx]; norm_num
  let N := fun x => C.filter fun y => inner ℝ (u x) (u y) = 0
  have sub (x) : N x ⊆ C := filter_subset _ _
  have reg (x) (hx : x ∈ C) : (N x).card = 10 := by
    let U := C.filter fun y => inner ℝ (u x) (u y) = 1
    have m : U.card = 10 := ten x hx
    have eq : C.filter (fun y => inner ℝ (u x) (u y) ≠ 1) = insert x (N x) := by
      ext y
      by_cases h : x = y
      · subst y; simp only [mem_filter,du x hx]; simp [hx]
      simp only [mem_filter, mem_insert, N, off x y h, Ne.symm h]
      split <;> simp
    have hi : x ∉ N x := by intro h; have he := (mem_filter.mp h).2; linarith [du x hx]
    have count := card_filter_add_card_filter_not (s := C) (fun y => inner ℝ (u x) (u y) = 1)
    rw [eq,card_insert_of_notMem hi,size] at count
    unfold U at m
    omega
  have sy (x) (hx : x ∈ C) (y) (hy : y ∈ N x) : x ∈ N y :=
    mem_filter.mpr ⟨hx, by rw [real_inner_comm]; exact (mem_filter.mp hy).2⟩
  have ir (x) : x ∉ N x := by
    intro h
    have := (mem_filter.mp h).2
    linarith [du x (sub x h)]
  obtain ⟨a,aa,b,ab,c,ac,bc⟩ := triangle21 C size N sub reg sy ir
  have bb := sub a ab
  have cc := sub a ac
  exact triple_direction V u v w hw hu ww wv wu pair a b c
    (du a aa) (du b bb) (du c cc) (dv a aa) (dv b bb) (dv c cc)
    (one a aa) (one b bb) (one c cc)
    (mem_filter.mp ab).2 (mem_filter.mp ac).2 (mem_filter.mp bc).2

theorem solved : (∀ S : Finset (Finset (Fin 157)), S.card = 136 →
    (∀ b ∈ S, b.card = 13) →
    (∀ b ∈ S, ∀ c ∈ S, b ≠ c → ∃! x, x ∈ b ∧ x ∈ c) →
    (∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12) →
    ∃ T : Finset (Finset (Fin 157)), S ⊆ T ∧ T.card = 137 ∧
      (∀ b ∈ T, b.card = 13) ∧ ∀ b ∈ T, ∀ c ∈ T, b ≠ c → ∃! x, x ∈ b ∧ x ∈ c) := reduce_to_cut cut_direction
end Seed136Frame

-- Seed136Complete
namespace Seed136Frame
open Finset
/- Degree-twelve case from the upstream R3 reduction, PR 101570.
   https://github.com/lefttosolve2/open-math-agents/pull/101570 -/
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

theorem extend_136_to_137
    (S : Finset (Finset (Fin 157))) (hc : S.card = 136)
    (hs : ∀ b ∈ S, b.card = 13)
    (hm : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → ∃! x, x ∈ b ∧ x ∈ c) :
    ∃ T : Finset (Finset (Fin 157)), S ⊆ T ∧ T.card = 137 ∧
      (∀ b ∈ T, b.card = 13) ∧ ∀ b ∈ T, ∀ c ∈ T, b ≠ c → ∃! x, x ∈ b ∧ x ∈ c := by
  classical
  by_cases hn : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12
  · exact solved S hc hs hm hn
  push Not at hn
  obtain ⟨p,hp⟩ := hn
  obtain ⟨N,size,cross⟩ := extend_at_deg_12 S hs
    (fun _ hb _ hd h => card_inter_one_of_existsUnique hm hb hd h) p hp
  have fresh : N ∉ S := by
    intro mem
    have bad := cross N mem
    rw [inter_self, size] at bad
    omega
  refine ⟨insert N S, subset_insert _ _, ?_, ?_, ?_⟩
  · rw [card_insert_of_notMem fresh, hc]
  · intro b hb
    rcases mem_insert.mp hb with rfl | hb
    · exact size
    · exact hs b hb
  · intro b hb c hd h
    rcases mem_insert.mp hb with rfl | hbS <;> rcases mem_insert.mp hd with rfl | hdS
    · exact absurd rfl h
    · simpa using card_eq_one_iff_existsUnique.mp (cross c hdS)
    · have eq := cross b hbS
      rw [inter_comm] at eq
      simpa using card_eq_one_iff_existsUnique.mp eq
    · exact hm b hbS c hdS h


end Seed136Frame


open Finset
theorem main : H1 → H2 → OMA.R_Erdos723_erdos_723_variants_eq_12_R1_H1_R1_H1_R1_H1_R3.H1 := by
  classical
  rintro ⟨S,hc,hs,hm⟩ ext
  have more : ∃ T : Finset (Finset (Fin 157)), S ⊆ T ∧ T.card = 136 ∧
      (∀ b ∈ T, b.card = 13) ∧ ∀ b ∈ T, ∀ c ∈ T, b ≠ c → ∃! x, x ∈ b ∧ x ∈ c := by
    by_cases hn : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12
    · exact ext S hc hs hm hn
    push Not at hn
    obtain ⟨p,hp⟩ := hn
    obtain ⟨N,size,cross⟩ := Seed136Frame.extend_at_deg_12 S hs
      (fun _ hb _ hd h => Seed136Frame.card_inter_one_of_existsUnique hm hb hd h) p hp
    have fresh : N ∉ S := by
      intro mem
      have bad := cross N mem
      rw [inter_self, size] at bad
      omega
    refine ⟨insert N S, subset_insert _ _, ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem fresh, hc]
    · intro b hb
      rcases mem_insert.mp hb with rfl | hb
      · exact size
      · exact hs b hb
    · intro b hb c hd h
      rcases mem_insert.mp hb with rfl | hbS <;> rcases mem_insert.mp hd with rfl | hdS
      · exact absurd rfl h
      · simpa using card_eq_one_iff_existsUnique.mp (cross c hdS)
      · have eq := cross b hbS
        rw [inter_comm] at eq
        simpa using card_eq_one_iff_existsUnique.mp eq
      · exact hm b hbS c hdS h
  
  
  obtain ⟨T,_,ct,st,mt⟩ := more
  obtain ⟨U,_,cu,su,mu⟩ := Seed136Frame.extend_136_to_137 T ct st mt
  exact ⟨U,cu,su,mu⟩

end OMA.R_Erdos723_erdos_723_variants_eq_12_R1_H1_R1_H1_R1_H1_R3_H1_R1
