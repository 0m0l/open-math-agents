import OMAStatements.S_oeis_a350191
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Proof by @wtho704 (statement PR #21848, task-desk DONE #98534), golfed.
The conjecture is Václav Kotěšovec's.

On a triangle of side 3m+1 every rook has coordinate sum 3m. In each
direction k different line numbers have sum at least 0+...+(k-1), with
equality exactly for those k initial lines. At k=2m+1 the three bounds
exhaust the whole coordinate sum, so every rook is in the central hexagon.
A two-piece construction attains this number for every m. The occupied
coordinate ranges also fix the center of any congruence.
-/

open Finset OMA.S_oeis_a350191

namespace OMA.TriangularRooks

theorem mT {p : Cell} {d : ℕ} : p ∈ triangle d ↔ p.1 + p.2.1 + p.2.2 = d := by
  simp only [triangle, mem_filter, mem_product, mem_range]; omega

theorem mP {s : Placement} {b : Finset Cell} : s ∈ placements b ↔ s ⊆ b ∧ Nonattacking s := by
  classical simp [placements]

theorem least (s : Finset ℕ) : (∑ x ∈ range #s, x) ≤ ∑ x ∈ s, x ∧
    ((∑ x ∈ s, x) = ∑ x ∈ range #s, x → s = range #s) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s hab ih =>
    have hn : a ∉ s := fun h => (hab a h).false
    have : #s ≤ a := by simpa using card_le_card fun x hx => mem_range.mpr (hab x hx)
    rw [card_insert_of_notMem hn, sum_insert hn, sum_range_succ]
    refine ⟨by omega, fun h => ?_⟩
    rw [range_add_one, ← ih.2 (by omega), show a = #s by omega]

theorem key {m : ℕ} {s : Placement} (hs : s ∈ placements (triangle (3 * m))) :
    #s ≤ 2 * m + 1 ∧ (#s = 2 * m + 1 → ∀ i, s.image (line i) = range (2 * m + 1)) := by
  obtain ⟨hb, hn⟩ := mP.mp hs
  have L (i : Fin 3) : (∑ x ∈ range #s, x) ≤ ∑ p ∈ s, line i p ∧
      ((∑ p ∈ s, line i p) = ∑ x ∈ range #s, x → s.image (line i) = range #s) := by
    have := least (s.image (line i)); rwa [card_image_of_injOn (hn i), sum_image (hn i)] at this
  have ht : (∑ p ∈ s, line 0 p) + (∑ p ∈ s, line 1 p) + (∑ p ∈ s, line 2 p) = #s * (3 * m) := by
    rw [← sum_add_distrib, ← sum_add_distrib]; exact sum_const_nat fun p hp => mT.mp (hb hp)
  have hd := sum_range_id_mul_two #s
  have := (L 0).1; have := (L 1).1; have := (L 2).1
  refine ⟨?_, fun hc i => hc ▸ (L i).2 ?_⟩
  · by_contra! h
    nlinarith [Nat.mul_lt_mul_of_pos_left (show 2 * m < #s - 1 by omega) (by omega : 0 < #s)]
  · rw [hc, show 2 * m + 1 - 1 = 2 * m by omega] at hd
    have : #s * (3 * m) = 3 * ∑ x ∈ range #s, x := by rw [hc]; nlinarith only [hd]
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    all_goals omega

def rook (m x : ℕ) : Cell :=
  if x ≤ m then (x, x + m, 2 * m - 2 * x) else (x, x - m - 1, 4 * m + 1 - 2 * x)

theorem rinj {m x y : ℕ} (hx : x ∈ range (2 * m + 1)) (hy : y ∈ range (2 * m + 1)) (i : Fin 3)
    (h : line i (rook m x) = line i (rook m y)) : rook m x = rook m y := by
  simp only [mem_range] at hx hy
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  all_goals by_cases h1 : x ≤ m <;> by_cases h2 : y ≤ m <;>
    simp [line, rook, h1, h2] at h ⊢ <;> omega

theorem same (m : ℕ) : maximumPlacements (placements (triangle (3 * m))) =
    (placements (hexagon m)).filter fun s => #s = 2 * m + 1 := by
  classical
  have A : (range (2 * m + 1)).image (rook m) ∈ placements (triangle (3 * m)) := by
    refine mP.mpr ⟨?_, fun i p hp q hq e => ?_⟩
    · simp only [subset_iff, mem_image, mem_range, mT]
      rintro _ ⟨x, hx, rfl⟩; unfold rook; split <;> simp only <;> omega
    · simp only [coe_image, Set.mem_image, mem_coe] at hp hq
      obtain ⟨x, hx, rfl⟩ := hp; obtain ⟨y, hy, rfl⟩ := hq
      exact rinj hx hy i e
  have hA : #((range (2 * m + 1)).image (rook m)) = 2 * m + 1 := by
    rw [card_image_of_injOn, card_range]
    intro x hx y hy e
    have := congrArg (line 0) (rinj hx hy 0 (congrArg (line 0) e))
    unfold rook at this; split_ifs at this <;> simpa [line] using this
  ext s
  simp only [maximumPlacements, mem_filter, mP, hexagon, subset_iff] at *
  constructor
  · rintro ⟨hs, hmax⟩
    have hc : #s = 2 * m + 1 := by have := hmax _ A; have := (key (mP.mpr hs)).1; omega
    refine ⟨⟨fun p hp => ⟨hs.1 hp, fun i => ?_⟩, hs.2⟩, hc⟩
    have h := mem_image_of_mem (line i) hp
    rw [(key (mP.mpr hs)).2 hc i, mem_range] at h
    omega
  · rintro ⟨⟨hb, hn⟩, hc⟩
    exact ⟨⟨fun _ hp => (hb hp).1, hn⟩, fun t ht => hc ▸ (key (mP.mpr ht)).1⟩

end OMA.TriangularRooks

open OMA.TriangularRooks

theorem OMA.solution : type_of% @OMA.S_oeis_a350191.main := by
  classical
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [triangleCount, hexCount, show 3 * (m + 1) - 2 - 1 = 3 * m by omega, same, classCount]
  refine congrArg card (image_congr fun s hs => filter_congr fun t ht => ⟨fun ⟨σ, f, sh, hm⟩ => ⟨σ, f, ?_⟩, fun ⟨σ, f, hm⟩ => ⟨σ, f, _, hm⟩⟩)
  obtain ⟨hs, hc⟩ := mem_filter.mp hs
  have hb := (mP.mp (mem_filter.mp ht).1).1
  have K := (key (mP.mpr ⟨fun _ hp => (mem_filter.mp ((mP.mp hs).1 hp)).1, (mP.mp hs).2⟩)).2 hc
  convert hm
  rename_i i
  have hit (v : ℕ) (hv : v ≤ 2 * m) : ∃ p ∈ s, line (σ i) p = v :=
    mem_image.mp (K _ ▸ mem_range.mpr (by omega))
  obtain ⟨a, ha, ha0⟩ := hit 0 (Nat.zero_le _)
  obtain ⟨b, hbb, hbt⟩ := hit (2 * m) le_rfl
  obtain ⟨q, hq, hqa⟩ := hm.1 a ha
  obtain ⟨r, hr, hrb⟩ := hm.1 b hbb
  have hqv := hqa i
  have hrv := hrb i
  have hqu := (mem_filter.mp (hb hq)).2 i
  have hru := (mem_filter.mp (hb hr)).2 i
  cases f <;> simp [ha0, hbt] at hqv hrv ⊢ <;> omega
