import OMAReductions.R_oeis_a399743_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_oeis_a399743_R1_H1_R1_H3_R1_H1

open Finset

private theorem five_mul_choose_le (n k : ℕ) (h : 6 * (k + 1) ≤ n + 1) :
    5 * n.choose k ≤ n.choose (k + 1) := by
  refine Nat.le_of_mul_le_mul_right (c := k + 1) ?_ (by omega)
  calc
    5 * n.choose k * (k + 1) = n.choose k * (5 * (k + 1)) := by ring
    _ ≤ n.choose k * (n - k) := Nat.mul_le_mul_left _ (by omega)
    _ = n.choose (k + 1) * (k + 1) := (Nat.choose_succ_right_eq n k).symm

private theorem error_bounds (n k : ℕ) (d : ℕ → ℤ) (hk : k ≤ (n + 1) / 6)
    (hd : ∀ i < k, (d i).natAbs ≤ 2) :
    (-(n.choose k : ℤ) < 2 * ∑ i ∈ range k, d i * (n.choose i : ℤ)) ∧
    (2 * ∑ i ∈ range k, d i * (n.choose i : ℤ) < (n.choose k : ℤ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨lo, hi⟩ := ih (by omega) (fun i h => hd i (by omega))
    have growth : 5 * (n.choose k : ℤ) ≤ (n.choose (k + 1) : ℤ) := by
      exact_mod_cast five_mul_choose_le n k (by omega)
    have hdk := hd k (by omega)
    have pos : 0 ≤ (n.choose k : ℤ) := by positivity
    have dl := mul_le_mul_of_nonneg_right (show (-2 : ℤ) ≤ d k by omega) pos
    have du := mul_le_mul_of_nonneg_right (show d k ≤ (2 : ℤ) by omega) pos
    rw [sum_range_succ]
    constructor <;> linarith

private theorem leading_digit (n k : ℕ) (d : ℕ → ℤ) (hk : k ≤ (n + 1) / 6)
    (hkn : k ≤ n) (hd : ∀ i < k, (d i).natAbs ≤ 2) :
    (2 * (∑ i ∈ range (k + 1), d i * (n.choose i : ℤ)) + (n.choose k : ℤ)) /
      (2 * (n.choose k : ℤ)) = d k := by
  obtain ⟨lo, hi⟩ := error_bounds n k d hk hd
  have hw : 0 < (n.choose k : ℤ) := by exact_mod_cast Nat.choose_pos hkn
  apply (Int.ediv_eq_iff_of_pos (by positivity)).2
  rw [sum_range_succ]
  constructor <;> linarith

private theorem decode_of_representation (n len : ℕ) (d : ℕ → ℤ)
    (hcut : len ≤ (n + 1) / 6 + 1) (hlen_n : len ≤ n + 1)
    (hd : ∀ k < len, (d k).natAbs ≤ 2) (tail : List ℤ) :
    (List.range len).foldr (fun k (s : ℤ × List ℤ) =>
      let w : ℤ := n.choose k
      let q := (2 * s.1 + w) / (2 * w)
      (s.1 - q * w, q :: s.2)) ((∑ k ∈ range len, d k * (n.choose k : ℤ)), tail) =
        (0, (List.range len).map d ++ tail) := by
  induction len generalizing tail with
  | zero => simp
  | succ k ih =>
    have hq := leading_digit n k d (by omega) (by omega) (fun i hi => hd i (by omega))
    rw [List.range_succ, List.foldr_append]
    simp only [List.foldr_cons, List.foldr_nil, hq]
    rw [sum_range_succ, add_sub_cancel_right]
    rw [ih (by omega) (by omega) (fun i hi => hd i (by omega))]
    simp

private theorem decode_witness (n len : ℕ) (T : ℤ) (tail : List ℤ) :
    ∃ (r : ℤ) (d : ℕ → ℤ),
      (List.range len).foldr (fun k (s : ℤ × List ℤ) =>
        let w : ℤ := n.choose k
        let q := (2 * s.1 + w) / (2 * w)
        (s.1 - q * w, q :: s.2)) (T, tail) = (r, (List.range len).map d ++ tail) ∧
      r + ∑ k ∈ range len, d k * (n.choose k : ℤ) = T := by
  induction len generalizing T tail with
  | zero => exact ⟨T, fun _ => 0, by simp, by simp⟩
  | succ k ih =>
    let w : ℤ := n.choose k
    let q := (2 * T + w) / (2 * w)
    obtain ⟨r, d, hdec, hsum⟩ := ih (T - q * w) (q :: tail)
    let d' (i : ℕ) := if i = k then q else d i
    have dm : (List.range k).map d' = (List.range k).map d := by
      apply List.map_congr_left
      intro i hi
      simp [d', ne_of_lt (List.mem_range.mp hi)]
    have ds : ∑ i ∈ range k, d' i * (n.choose i : ℤ) = ∑ i ∈ range k, d i * (n.choose i : ℤ) := by
      apply sum_congr rfl
      intro i hi
      simp [d', ne_of_lt (mem_range.mp hi)]
    refine ⟨r, d', ?_, ?_⟩
    · rw [List.range_succ, List.foldr_append]
      simp only [List.foldr_cons, List.foldr_nil]
      change _ = _ at hdec
      rw [show (((T - (2 * T + (n.choose k : ℤ)) / (2 * (n.choose k : ℤ)) * (n.choose k : ℤ)),
        ((2 * T + (n.choose k : ℤ)) / (2 * (n.choose k : ℤ))) :: tail) : ℤ × List ℤ) = (T - q * w, q :: tail) by rfl]
      rw [hdec]
      simp [dm, d']
    · rw [sum_range_succ, ds]
      simp [d', ← add_assoc, hsum, w]

private theorem decode_conserves (n len : ℕ) (T : ℤ) :
    let s := (List.range len).foldr (fun k (s : ℤ × List ℤ) =>
      let w : ℤ := n.choose k
      let q := (2 * s.1 + w) / (2 * w)
      (s.1 - q * w, q :: s.2)) (T, [])
    s.2.length = len ∧
      s.1 + ∑ k ∈ range len, (s.2[k]?.getD 0) * (n.choose k : ℤ) = T := by
  obtain ⟨r, d, hdec, hsum⟩ := decode_witness n len T []
  dsimp only
  rw [hdec]
  simp only [List.append_nil, List.length_map, List.length_range, true_and]
  convert hsum using 2
  apply sum_congr rfl
  intro k hk
  simp [List.getElem?_eq_getElem (by simpa using mem_range.mp hk :
    k < ((List.range len).map d).length)]

private theorem decode_zero (n len : ℕ) (hl : 0 < len) (T : ℤ) :
    ((List.range len).foldr (fun k (s : ℤ × List ℤ) =>
      let w : ℤ := n.choose k
      let q := (2 * s.1 + w) / (2 * w)
      (s.1 - q * w, q :: s.2)) (T, [])).1 = 0 := by
  cases len with
  | zero => omega
  | succ k =>
    rw [List.range_succ_eq_map, List.foldr_cons]
    simp only [Nat.choose_zero_right, Nat.cast_one, mul_one]
    omega

theorem prove_h1 : OMA.R_oeis_a399743_R1_H1_R1_H3_R1.H1 := by
  intro m target B
  let cut := (2 * m + 1) / 6 + 1
  have hpos : 0 < cut := by dsimp [cut]; omega
  have hlen : cut ≤ 2 * m + 1 := by dsimp [cut]; omega
  let s := (List.range cut).foldr (fun k (s : ℤ × List ℤ) =>
    let w : ℤ := (2 * m).choose k
    let q := (2 * s.1 + w) / (2 * w)
    (s.1 - q * w, q :: s.2)) (target, [])
  change ((∀ k < cut, (s.2[k]?.getD 0).natAbs ≤ 2) ∧
    (∑ k ∈ range cut, (s.2[k]?.getD 0).natAbs) ≤ B) ↔
    (∃ d : ℕ → ℤ,
      (∀ k < cut, (d k).natAbs ≤ 2) ∧
      (∑ k ∈ range cut, d k * ((2 * m).choose k : ℤ)) = target ∧
      (∑ k ∈ range cut, (d k).natAbs) ≤ B)
  constructor
  · rintro ⟨hcap, hcost⟩
    refine ⟨fun k => s.2[k]?.getD 0, hcap, ?_, hcost⟩
    have hz : s.1 = 0 := decode_zero (2 * m) cut hpos target
    have hcons := (decode_conserves (2 * m) cut target).2
    change s.1 + ∑ k ∈ range cut, (s.2[k]?.getD 0) * ((2 * m).choose k : ℤ) = target at hcons
    rw [hz, zero_add] at hcons
    exact hcons
  · rintro ⟨d, hd_cap, hd_sum, hd_cost⟩
    have hs_eq : s = (0, (List.range cut).map d) := by
      dsimp only [s]
      rw [← hd_sum]
      simpa only [List.append_nil] using
        decode_of_representation (2 * m) cut d le_rfl hlen hd_cap []
    have hget (k : ℕ) (hk : k < cut) : s.2[k]?.getD 0 = d k := by
      rw [hs_eq]
      simp [List.getElem?_eq_getElem (by simpa using hk : k < ((List.range cut).map d).length)]
    refine ⟨fun k hk => ?_, ?_⟩
    · rw [hget k hk]
      exact hd_cap k hk
    · have hsum_eq : (∑ k ∈ range cut, (s.2[k]?.getD 0).natAbs) =
          ∑ k ∈ range cut, (d k).natAbs := by
        apply sum_congr rfl
        intro k hk
        rw [hget k (mem_range.mp hk)]
      rw [hsum_eq]
      exact hd_cost

end OMA.P_oeis_a399743_R1_H1_R1_H3_R1_H1

theorem OMA.solution : OMA.R_oeis_a399743_R1_H1_R1_H3_R1.H1 :=
  OMA.P_oeis_a399743_R1_H1_R1_H3_R1_H1.prove_h1
