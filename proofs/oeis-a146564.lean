import OMAStatements.S_oeis_a146564
import Mathlib.Tactic.Ring

open OMA.S_oeis_a146564

namespace OMA.P_oeis_a146564

lemma memB (n b : ℕ) (hn : 1 ≤ n) :
    (0 < b ∧ ∃ c : ℕ, b < c ∧ (1 : ℚ) / n = 1 / b - 1 / c) ↔
      (0 < b ∧ b < n ∧ (n - b) ∣ n * b) := by
  have hn0 : 0 < n := by omega
  have hnq : 0 < (n : ℚ) := by exact_mod_cast hn0
  have ratio {c : ℕ} (hb : 0 < b) (hc : 0 < c) :
      (1 : ℚ) / n = 1 / b - 1 / c ↔ ((n : ℚ) - b) * c = n * b := by
    have hbq : (b : ℚ) ≠ 0 := by positivity
    have hcq : (c : ℚ) ≠ 0 := by positivity
    rw [div_sub_div _ _ hbq hcq, div_eq_div_iff hnq.ne' (mul_ne_zero hbq hcq)]
    constructor <;> intro h <;> linear_combination -h
  constructor
  · rintro ⟨hb, c, hbc, h⟩
    have hc : 0 < c := hb.trans hbc
    have h := (ratio hb hc).1 h
    have hp : 0 < ((n : ℚ) - b) * c := h.symm ▸ mul_pos hnq (by positivity)
    have hbq := sub_pos.mp ((mul_pos_iff_of_pos_right (by positivity : 0 < (c : ℚ))).mp hp)
    have hbn : b < n := by exact_mod_cast hbq
    refine ⟨hb, hbn, c, ?_⟩
    have hd : ((n - b : ℕ) : ℚ) * c = ((n * b : ℕ) : ℚ) := by
      simpa only [Nat.cast_sub hbn.le, Nat.cast_mul] using h
    exact_mod_cast hd.symm
  · rintro ⟨hb, hbn, c, hc⟩
    have hc0 : 0 < c := Nat.pos_of_ne_zero (fun h => by simp [h, hn0.ne', hb.ne'] at hc)
    have hd : ((n - b : ℕ) : ℚ) * c = ((n * b : ℕ) : ℚ) := by exact_mod_cast hc.symm
    rw [Nat.cast_sub hbn.le, Nat.cast_mul] at hd
    have h := hd
    have h' : ((c : ℚ) - b) * n = b * c := by linear_combination h
    have hp : 0 < ((c : ℚ) - b) * n := h'.symm ▸ mul_pos (by positivity) (by positivity)
    have hbc := sub_pos.mp ((mul_pos_iff_of_pos_right hnq).mp hp)
    exact ⟨hb, c, by exact_mod_cast hbc, (ratio hb hc0).2 h⟩

lemma dvd_iff_big (d n : ℕ) :
    (((d + n : ℕ) : ℤ) - n) ∣ ((d + n : ℕ) : ℤ) * n ↔ d ∣ n ^ 2 := by
  have e1 : (((d + n : ℕ) : ℤ) - n) = (d : ℤ) := by push_cast; ring
  have e2 : ((d + n : ℕ) : ℤ) * n = (d : ℤ) * n + ((n ^ 2 : ℕ) : ℤ) := by push_cast; ring
  rw [e1, e2, dvd_add_right (dvd_mul_right _ _)]
  exact Int.natCast_dvd_natCast

lemma dvd_iff_small (k n : ℕ) (hk : k < n) :
    (((k : ℤ) - n) ∣ (k : ℤ) * n) ↔ (n - k) ∣ n * k := by
  have e1 : ((k : ℤ) - n) = -(((n - k : ℕ) : ℤ)) := by rw [Nat.cast_sub hk.le]; ring
  have e2 : (k : ℤ) * n = ((n * k : ℕ) : ℤ) := by push_cast; ring
  rw [e1, e2, neg_dvd]
  exact Int.natCast_dvd_natCast

lemma setEq (n : ℕ) (hn : 1 ≤ n) :
    {k : ℕ | 0 < k ∧ k ≠ n ∧ ((k : ℤ) - n) ∣ (k : ℤ) * n} =
      (fun d => d + n) '' ((n ^ 2).divisors : Set ℕ) ∪
        {b : ℕ | 0 < b ∧ ∃ c : ℕ, b < c ∧ (1 : ℚ) / n = 1 / b - 1 / c} := by
  ext k
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_image, Finset.mem_coe, Nat.mem_divisors]
  constructor
  · rintro ⟨hk0, hkn, hdvd⟩
    rcases lt_or_gt_of_ne hkn with hlt | hgt
    · right
      rw [memB n k hn]
      exact ⟨hk0, hlt, (dvd_iff_small k n hlt).1 hdvd⟩
    · left
      refine ⟨k - n, ⟨?_, pow_ne_zero 2 (by omega)⟩, by omega⟩
      have hk : k = (k - n) + n := by omega
      rw [hk] at hdvd
      exact (dvd_iff_big (k - n) n).1 hdvd
  · rintro (⟨d, ⟨hd, hn2⟩, rfl⟩ | hb)
    · have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hn2)
      exact ⟨by omega, by omega, (dvd_iff_big d n).2 hd⟩
    · rw [memB n k hn] at hb
      obtain ⟨hb0, hlt, hdv⟩ := hb
      exact ⟨hb0, by omega, (dvd_iff_small k n hlt).2 hdv⟩

lemma disj (n : ℕ) (hn : 1 ≤ n) :
    Disjoint ((fun d => d + n) '' ((n ^ 2).divisors : Set ℕ))
      {b : ℕ | 0 < b ∧ ∃ c : ℕ, b < c ∧ (1 : ℚ) / n = 1 / b - 1 / c} := by
  rw [Set.disjoint_left]
  rintro x ⟨d, _, rfl⟩ hx
  rw [Set.mem_ofPred_eq, memB n (d + n) hn] at hx
  exact absurd hx.2.1 (by omega)

lemma fin2 (n : ℕ) (hn : 1 ≤ n) :
    {b : ℕ | 0 < b ∧ ∃ c : ℕ, b < c ∧ (1 : ℚ) / n = 1 / b - 1 / c}.Finite := by
  apply (Set.finite_Iio n).subset
  intro b hb
  rw [Set.mem_ofPred_eq, memB n b hn] at hb
  exact hb.2.1

end OMA.P_oeis_a146564

open OMA.P_oeis_a146564 in
theorem OMA.solution : type_of% @OMA.S_oeis_a146564.main := by
  intro n hn
  unfold a A048691 A063647
  rw [setEq n hn, Set.ncard_union_eq (disj n hn) ((Finset.finite_toSet _).image _) (fin2 n hn),
    Set.ncard_image_of_injective _ (add_left_injective n)]
  rw [Set.ncard_coe_finset]
