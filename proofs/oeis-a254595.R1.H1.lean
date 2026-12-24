import OMAReductions.R_oeis_a254595_R1
import Mathlib

namespace A254595H1
open Finset

def pent (z : ℕ) : ℕ := z * (3 * z - 1) / 2

def sxy (p : ℕ × ℕ) : ℕ := p.1 * (p.1 + 1) + p.2 * (3 * p.2 + 1) / 2

theorem pent_lt (z : ℕ) : pent z < pent (z + 1) := by
  unfold pent
  rcases Nat.eq_zero_or_pos z with rfl | hz
  · norm_num
  · obtain ⟨w, rfl⟩ : ∃ w, z = w + 1 := ⟨z - 1, by omega⟩
    have e1 : (w + 1) * (3 * (w + 1) - 1) = 3 * w * w + 5 * w + 2 := by
      rw [show 3 * (w + 1) - 1 = 3 * w + 2 by omega]; ring
    have e2 : (w + 1 + 1) * (3 * (w + 1 + 1) - 1) = 3 * w * w + 11 * w + 10 := by
      rw [show 3 * (w + 1 + 1) - 1 = 3 * w + 5 by omega]; ring
    rw [e1, e2]; omega

theorem pent_mono : StrictMono pent := strictMono_nat_of_lt_succ pent_lt

theorem sq_le_pent (z : ℕ) : z * z ≤ pent z := by
  unfold pent
  rcases Nat.eq_zero_or_pos z with rfl | hz
  · simp
  · rw [Nat.le_div_iff_mul_le (by norm_num)]
    obtain ⟨w, rfl⟩ : ∃ w, z = w + 1 := ⟨z - 1, by omega⟩
    rw [show 3 * (w + 1) - 1 = 3 * w + 2 by omega]
    nlinarith

def pmask (B : ℕ) : ℕ := (List.range B).foldr (fun z acc => acc ||| (1 <<< pent z)) 0

theorem pmask_bit (B r : ℕ) : (pmask B).testBit r = true ↔ ∃ z < B, pent z = r := by
  unfold pmask
  have key : ∀ L : List ℕ, (L.foldr (fun z acc => acc ||| (1 <<< pent z)) 0).testBit r = true ↔
      ∃ z ∈ L, pent z = r := by
    intro L
    induction L with
    | nil => simp
    | cons c L ih =>
      rw [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true, ih, Nat.shiftLeft_eq, one_mul,
        Nat.testBit_two_pow, decide_eq_true_eq]
      simp only [List.mem_cons, exists_eq_or_imp]
      exact Or.comm
  rw [key]; simp [List.mem_range]

def F (m B : ℕ) : Finset (ℕ × ℕ) :=
  (range B ×ˢ range B).filter (fun p => sxy p ≤ m ∧ (pmask B).testBit (m - sxy p) = true)

theorem ways_eq (m B : ℕ) (hB : m < B * B) : OMA.S_oeis_a254595.ways m = (F m B).card := by
  unfold OMA.S_oeis_a254595.ways
  set S := {t : ℕ × ℕ × ℕ | t.1 * (t.1 + 1) + t.2.1 * (3 * t.2.1 + 1) / 2 +
    t.2.2 * (3 * t.2.2 - 1) / 2 = m}
  have hlt : ∀ x, x * x ≤ m → x < B := by
    intro x hx
    by_contra h; push_neg at h
    have := Nat.mul_le_mul h h; omega
  have hinj : Set.InjOn (fun t : ℕ × ℕ × ℕ => (t.1, t.2.1)) S := by
    rintro ⟨x, y, z⟩ h1 ⟨x', y', z'⟩ h2 he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    simp only [S, Set.mem_setOf_eq] at h1 h2
    have : pent z = pent z' := by unfold pent; omega
    rw [pent_mono.injective this]
  change S.ncard = (F m B).card
  rw [← Set.ncard_image_of_injOn hinj, ← Set.ncard_coe_finset]
  congr 1
  ext ⟨x, y⟩
  simp only [Set.mem_image, S, Set.mem_setOf_eq, Prod.exists, Prod.mk.injEq, F, Finset.mem_coe, Finset.mem_filter,
    mem_product, mem_range]
  have hs : sxy (x, y) = x * (x + 1) + y * (3 * y + 1) / 2 := rfl
  rw [pmask_bit, hs]
  constructor
  · rintro ⟨a, b, z, h, rfl, rfl⟩
    have hz := sq_le_pent z
    have hpz : pent z = z * (3 * z - 1) / 2 := rfl
    have hy : a * a ≤ a * (a + 1) := Nat.mul_le_mul_left _ (by omega)
    have hb : b * b ≤ b * (3 * b + 1) / 2 := by
      rw [Nat.le_div_iff_mul_le (by norm_num)]; nlinarith
    refine ⟨⟨hlt a (by omega), hlt b (by omega)⟩, by omega, z, hlt z (by omega), by omega⟩
  · rintro ⟨⟨hx, hy⟩, hs, z, hz, hpz⟩
    exact ⟨x, y, z, by unfold pent at hpz; omega, rfl, rfl⟩

def tbl : List (ℕ × ℕ) := [(1, 2), (2, 2), (9, 4), (7, 3), (14, 4), (37, 7), (64, 9), (68, 9), (57, 8), (119, 11), (112, 11), (168, 13), (194, 14), (147, 13), (267, 17), (259, 17), (222, 15), (477, 22), (427, 21), (404, 21), (519, 23), (652, 26), (567, 24), (497, 23), (512, 23), (749, 28), (722, 27), (719, 27), (952, 31), (1209, 35), (904, 31), (1139, 34), (1267, 36), (1184, 35), (1069, 33), (1737, 42), (1594, 40), (1667, 41), (1734, 42), (2077, 46), (1799, 43), (1659, 41), (1729, 42), (1814, 43), (1762, 42), (1862, 44), (2577, 51), (2444, 50), (2997, 55), (2072, 46), (2457, 50), (2842, 54), (3029, 56), (3249, 58), (3094, 56), (3589, 60), (3999, 64), (4208, 65), (3479, 59), (3232, 57), (4362, 67), (3914, 63), (4492, 68), (4219, 65), (4074, 64), (5052, 72), (3942, 63), (4739, 69), (5047, 72), (4579, 68), (4942, 71), (5447, 74), (5572, 75), (4954, 71), (6557, 81), (5894, 77), (6734, 83), (5272, 73), (5619, 75), (7483, 87), (7924, 90), (7112, 85), (7274, 86), (6727, 83), (5759, 76), (7959, 90), (8099, 90), (7714, 88), (8912, 95), (8289, 92), (7449, 87), (9114, 96), (8407, 92), (9672, 99), (8034, 90), (9464, 98), (10134, 101), (10487, 103), (9584, 98), (9352, 97)]

def ok (n : ℕ) : Bool :=
  let q := tbl.getD (n - 1) (0, 0)
  0 < q.1 && q.1 < q.2 * q.2 && (F q.1 q.2).card == n

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t1 : ∀ n < 41, 1 ≤ n → ok n = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t2 : ∀ n < 71, 41 ≤ n → ok n = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t3 : ∀ n < 101, 71 ≤ n → ok n = true := by decide +kernel

end A254595H1

open A254595H1 in
theorem OMA.solution : OMA.R_oeis_a254595_R1.H1 := by
  intro n hn hn0
  have h : ok n = true := by
    rcases Nat.lt_or_ge n 41 with h1 | h1
    · exact t1 n h1 (by omega)
    rcases Nat.lt_or_ge n 71 with h2 | h2
    · exact t2 n h2 h1
    · exact t3 n (by omega) h2
  unfold ok at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  exact ⟨_, h1, by rw [ways_eq _ _ h2, h3]⟩
