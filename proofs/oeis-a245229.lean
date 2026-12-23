import OMAStatements.S_oeis_a245229

namespace CubeCert

def next (bits : ℕ) : List ℕ → ℕ
  | [] => 0
  | d :: ds => (bits <<< d ^ 3) ||| next bits ds

def dp : ℕ → ℕ
  | 0 => 1
  | k + 1 => next (dp k) (List.range' 1 20)

lemma next_spec (bits n : ℕ) (ds : List ℕ) :
    (next bits ds).testBit n = true ↔
      ∃ d ∈ ds, d ^ 3 ≤ n ∧ bits.testBit (n - d ^ 3) = true := by
  induction ds with
  | nil => simp [next]
  | cons d ds ih =>
    simp [next, Nat.testBit_or, Nat.testBit_shiftLeft, ih]

lemma one_bit (n : ℕ) : (1 : ℕ).testBit n = true ↔ n = 0 := by
  cases n with
  | zero => decide
  | succ n =>
    have h : 1 < 2 ^ (n + 1) := by have := pow_pos (show 0 < 2 by decide) n; rw [pow_succ]; omega
    simp [Nat.testBit_eq_false_of_lt h]

lemma dp_spec (k n : ℕ) : (dp k).testBit n = true ↔
    ∃ L : List ℕ, L.length = k ∧ (∀ x ∈ L, 1 ≤ x ∧ x ≤ 20) ∧
      (L.map (fun x => x ^ 3)).sum = n := by
  induction k generalizing n with
  | zero =>
    simp only [dp, one_bit]
    constructor
    · intro h; subst n; exact ⟨[], by simp⟩
    · rintro ⟨L, h, _, hs⟩
      have : L = [] := List.length_eq_zero_iff.mp h
      simp [this] at hs
      omega
  | succ k ih =>
    simp only [dp, next_spec, List.mem_range']
    constructor
    · rintro ⟨d, hd, hdn, hb⟩
      obtain ⟨L, hlen, hbounds, hsum⟩ := (ih _).1 hb
      refine ⟨d :: L, by simp [hlen], ?_, ?_⟩
      · intro x hx; simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · omega
        · exact hbounds x hx
      · simp only [List.map_cons, List.sum_cons, hsum]; omega
    · rintro ⟨L, hlen, hbounds, hsum⟩
      cases L with
      | nil => simp at hlen
      | cons d ds =>
        have hd := hbounds d (by simp)
        have hrest : ∀ x ∈ ds, 1 ≤ x ∧ x ≤ 20 := by
          intro x hx; exact hbounds x (by simp [hx])
        have heq : d^3 + (ds.map (fun x => x^3)).sum = n := by simpa using hsum
        refine ⟨d, ?_, ?_, ?_⟩
        · exact ⟨d - 1, by omega, by omega⟩
        · omega
        ·
          apply (ih _).2
          refine ⟨ds, by simpa using hlen, hrest, ?_⟩
          omega
end CubeCert

open OMA.S_oeis_a245229

lemma sumCubes_iff_bit (k n : ℕ) (hn : n ≤ 8042) :
    sumCubes k n ↔ (CubeCert.dp k).testBit n = true := by
  rw [CubeCert.dp_spec]
  constructor
  · rintro ⟨L, hlen, hpos, hsum⟩
    refine ⟨L, hlen, ?_, hsum⟩
    intro x hx
    have hpow : x ^ 3 ≤ n := by
      rw [← hsum]
      exact List.le_sum_of_mem (List.mem_map.mpr ⟨x, hx, rfl⟩)
    have hbound : x ≤ 20 := by
      by_contra hc
      have ht : 21 ^ 3 ≤ x ^ 3 := Nat.pow_le_pow_left (by omega) 3
      norm_num at ht
      omega
    exact ⟨hpos x hx, hbound⟩
  · rintro ⟨L, hlen, hbound, hsum⟩
    exact ⟨L, hlen, (fun x hx => (hbound x hx).1), hsum⟩
namespace CubeCert

def low : ℕ := dp 0 ||| dp 1 ||| dp 2 ||| dp 3 ||| dp 4 ||| dp 5 ||| dp 6
def mask : ℕ := (dp 7 ^^^ (dp 7 &&& low)) % 2 ^ 8043

lemma mask_spec (n : ℕ) (hn : n < 8043) : mask.testBit n = true ↔
    (dp 7).testBit n = true ∧ ∀ j ∈ Finset.range 7, (dp j).testBit n = false := by
  have small : (∀ j ∈ Finset.range 7, (dp j).testBit n = false) ↔
      (dp 0).testBit n = false ∧ (dp 1).testBit n = false ∧ (dp 2).testBit n = false ∧
      (dp 3).testBit n = false ∧ (dp 4).testBit n = false ∧ (dp 5).testBit n = false ∧
      (dp 6).testBit n = false := by
    constructor
    · intro h; exact ⟨h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide),
        h 4 (by decide), h 5 (by decide), h 6 (by decide)⟩
    · intro h j hj
      have hj' : j < 7 := Finset.mem_range.mp hj
      interval_cases j <;> tauto
  rw [small]
  simp only [mask, low, Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_and,
    Nat.testBit_or, hn, decide_true, Bool.true_and]
  generalize (dp 7).testBit n = b7
  generalize (dp 6).testBit n = b6
  generalize (dp 5).testBit n = b5
  generalize (dp 4).testBit n = b4
  generalize (dp 3).testBit n = b3
  generalize (dp 2).testBit n = b2
  generalize (dp 1).testBit n = b1
  generalize (dp 0).testBit n = b0
  cases b7 <;> cases b6 <;> cases b5 <;> cases b4 <;> cases b3 <;> cases b2 <;> cases b1 <;> cases b0 <;> decide
end CubeCert
namespace CubeCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma prime_bits : mask.bitIndices.filter (fun n => decide n.Prime) =
    [7,47,61,103,113,211,223,229,311,337,401,419,491,787,1021,1453,1489,1697,2039,3659,4703,5279] := by
  have hc : mask.bitIndices = [7, 14, 21, 42, 47, 49, 61, 77, 85, 87, 103, 106, 111, 112, 113, 122, 140, 148, 159, 166, 174, 178, 185, 204, 211, 223, 229, 230, 237, 276, 292, 295, 300, 302, 311, 327, 329, 337, 340, 356, 363, 390, 393, 401, 412, 419, 427, 438, 446, 453, 465, 491, 510, 518, 553, 616, 634, 635, 644, 670, 671, 679, 735, 787, 806, 833, 850, 852, 894, 913, 950, 958, 976, 1021, 1122, 1148, 1174, 1175, 1210, 1236, 1239, 1300, 1337, 1452, 1453, 1454, 1489, 1580, 1634, 1671, 1679, 1697, 1912, 1938, 1957, 1965, 2039, 2110, 2166, 2183, 2299, 2426, 2660, 3020, 3172, 3452, 3659, 3685, 3964, 4306, 4369, 4388, 4703, 4775, 4882, 4982, 5279, 5305, 5306, 5818, 8042] := by decide +kernel
  rw [hc]
  decide

lemma prime_mask (n : ℕ) : n.Prime ∧ mask.testBit n = true ↔ n ∈ shown := by
  have h : n ∈ mask.bitIndices.filter (fun k => decide k.Prime) ↔ n ∈ shown := by
    rw [prime_bits]
    simp [shown]
  simpa only [List.mem_filter, Nat.mem_bitIndices, decide_eq_true_eq, and_comm] using h
end CubeCert

theorem OMA.solution : type_of% @OMA.S_oeis_a245229.main := by
  intro hyp
  ext n
  simp only [Set.mem_ofPred_eq]
  by_cases hn : n ≤ 8042
  · have hbits : inA018890 n ↔ (CubeCert.dp 7).testBit n = true ∧
          ∀ j ∈ Finset.range 7, (CubeCert.dp j).testBit n = false := by
      unfold inA018890
      rw [sumCubes_iff_bit 7 n hn]
      constructor
      · rintro ⟨h7, hl⟩
        refine ⟨h7, ?_⟩
        intro j hj
        have hj7 : j < 7 := Finset.mem_range.mp hj
        have hjfalse : ¬ (CubeCert.dp j).testBit n = true := by
          intro h
          exact hl j hj7 ((sumCubes_iff_bit j n hn).2 h)
        cases h : (CubeCert.dp j).testBit n <;> simp_all
      · rintro ⟨h7, hl⟩
        refine ⟨h7, ?_⟩
        intro j hj hs
        have hb := (sumCubes_iff_bit j n hn).1 hs
        have hf := hl j (Finset.mem_range.mpr hj)
        simp_all
    rw [← CubeCert.prime_mask n]
    rw [CubeCert.mask_spec n (by omega), ← hbits]
  · have hnnot : ¬ inA018890 n := fun h => hn (hyp.2 n h)
    have hnshown : n ∉ shown := by simp [shown]; omega
    simp [hnnot, hnshown]