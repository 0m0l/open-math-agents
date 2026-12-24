import OMAReductions.R_OeisA4290_conjecture_R1_H1_R1_H3_R1_H4_R1

/-!
# Repeating decimal binary blocks

A decimal binary block is a list of zeroes and ones in little-endian order.
-/

namespace DecimalBlocks

open Finset

private def geom (b k : ℕ) : ℕ := ∑ i ∈ range k, b^i

private theorem geom_succ (b k : ℕ) : geom b (k+1) = 1 + b * geom b k := by
  simp only [geom, sum_range_succ', pow_zero, pow_succ', mul_sum, add_comm]

private theorem geom_add (b s t : ℕ) : geom b (s+t) = geom b s + b^s * geom b t := by
  simp only [geom, sum_range_add, pow_add, mul_sum]

private theorem geom10 (k : ℕ) : geom 10 k = (10^k-1)/9 := by
  simpa [geom] using Nat.geomSum_eq (m := 10) (by decide) k

private theorem nine_mul_geom10 (k : ℕ) : 9 * geom 10 k = 10^k - 1 := by
  rw [geom10]
  exact Nat.mul_div_cancel' (by simpa using Nat.sub_one_dvd_pow_sub_one 10 k)

private theorem binary_eval (l : List ℕ) (h : ∀ x ∈ l, x ≤ 1) :
    ∀ d ∈ Nat.digits 10 (Nat.ofDigits 10 l), d = 0 ∨ d = 1 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    intro d hd
    have := h x (by simp)
    rw [Nat.ofDigits_cons] at hd
    by_cases h0 : x = 0 ∧ Nat.ofDigits 10 xs = 0
    · simp [h0] at hd
    rw [Nat.digits_add 10 (by norm_num) _ _ (by omega) (not_and_or.1 h0)] at hd
    rcases List.mem_cons.1 hd with rfl | hd
    · omega
    · exact ih (fun t ht => h t (by simp [ht])) d hd

private def fixedBlock (b k : ℕ) : List ℕ :=
  Nat.digits 10 b ++ List.replicate (k - (Nat.digits 10 b).length) 0

private theorem fixed_value (b k : ℕ) : Nat.ofDigits 10 (fixedBlock b k) = b := by
  simp [fixedBlock, Nat.ofDigits_append_replicate_zero, Nat.ofDigits_digits]

private theorem fixed_length (b k : ℕ) (h : b < 10^k) :
    (fixedBlock b k).length = k := by
  have hl := (Nat.digits_length_le_iff (by decide : 1 < 10) b).mpr h
  simp [fixedBlock]
  omega

private theorem fixed_binary {b k : ℕ} (h : ∀ d ∈ Nat.digits 10 b, d = 0 ∨ d = 1) :
    ∀ d ∈ fixedBlock b k, d ≤ 1 := fun d hd => by
  rcases List.mem_append.1 hd with hd | hd
  · have := h d hd; omega
  · simp [(List.mem_replicate.1 hd).2]

private theorem short_geom (m b : ℕ) (hm : 0 < m) (h : Nat.Coprime m b) :
    ∃ r : ℕ, 0 < r ∧ r ≤ m ∧ m ∣ geom b r := by
  obtain ⟨i, hi, j, hj, hne, he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (t := range m)
    (s := range (m + 1)) (f := fun i => geom b i % m) (by simp) (fun i _ => by simp [Nat.mod_lt _ hm])
  wlog hij : i < j generalizing i j
  · exact this j hj i hi hne.symm he.symm (by omega)
  have : geom b i + b ^ i * geom b (j - i) ≡ geom b i + 0 [MOD m] := by
    rw [← geom_add, Nat.add_sub_cancel' hij.le, add_zero]; exact he.symm
  exact ⟨j - i, by omega, by simp at hj; omega,
    (h.pow_right i).dvd_of_dvd_mul_left (Nat.modEq_zero_iff_dvd.1 (Nat.ModEq.add_left_cancel' _ this))⟩

private theorem repeat_value (l : List ℕ) (k r : ℕ) (hl : l.length = k) :
    Nat.ofDigits 10 (List.replicate r l).flatten = Nat.ofDigits 10 l * geom (10^k) r := by
  induction r with
  | zero => simp [geom]
  | succ r ih =>
    rw [List.replicate_succ, List.flatten_cons, Nat.ofDigits_append, hl, ih, geom_succ]
    ring

private theorem repeat_binary (l : List ℕ) (r : ℕ) (h : ∀ x ∈ l, x ≤ 1) :
    ∀ x ∈ (List.replicate r l).flatten, x ≤ 1 := fun x hx => by
  obtain ⟨l', hm, hx⟩ := List.mem_flatten.1 hx
  exact h x ((List.mem_replicate.1 hm).2 ▸ hx)

private theorem geom_blocks (k r : ℕ) : geom 10 (k*r) = geom 10 k * geom (10^k) r := by
  induction r with
  | zero => simp [geom]
  | succ r ih =>
    rw [show k*(r+1) = k + k*r by ring, geom_add, ih, geom_succ]
    ring

theorem repeated_multiple (d q k : ℕ) (hd : 0 < d) (hd9 : d ≤ 9) (hq : 0 < q)
    (hsize : q ≤ (10^k-1)/9) (hn : d*q < 10^k-1)
    (hbin : ∀ x ∈ Nat.digits 10 q, x = 0 ∨ x = 1) :
    ∃ m < (10^(9*k)-1)/9, 0 < m ∧ (d*q) ∣ m ∧
      ∀ x ∈ Nat.digits 10 m, x = 0 ∨ x = 1 := by
  by_cases hc : Nat.Coprime d 10
  · obtain ⟨r, hr, hrd, hdiv⟩ := short_geom d (10^k) hd (hc.pow_right k)
    rw [← geom10] at hsize
    have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp [geom] at hsize; omega)
    let w := (List.replicate r (fixedBlock q k)).flatten
    have hval : Nat.ofDigits 10 w = q * geom (10^k) r := by
      rw [repeat_value _ k r (fixed_length q k (by rw [geom10] at hsize; omega)), fixed_value]
    have hg : 0 < geom (10^k) r := by
      rw [← Nat.succ_pred_eq_of_pos hr, geom_succ]; omega
    refine ⟨Nat.ofDigits 10 w, ?_, by rw [hval]; positivity,
      by rw [hval, mul_comm d]; exact Nat.mul_dvd_mul_left q hdiv,
      binary_eval w (repeat_binary _ r (fixed_binary hbin))⟩
    rw [← geom10, hval]
    rcases (by omega : d = 9 ∨ d ≤ 8) with rfl | h8
    · calc q * geom (10 ^ k) r < geom 10 k * geom (10 ^ k) r :=
            Nat.mul_lt_mul_of_pos_right (by have := nine_mul_geom10 k; omega) hg
        _ ≤ _ := geom_blocks k r ▸ sum_le_sum_of_subset (range_mono (by nlinarith))
    · exact (Nat.mul_le_mul_right _ hsize).trans_lt (geom_blocks k r ▸ sum_lt_sum_of_subset (i := k * r) (range_mono (by nlinarith))
        (mem_range.2 (by nlinarith)) (by simp) (by positivity) fun _ _ _ => Nat.zero_le _)
  have hd3000 : d ∣ 3000 := by
    interval_cases d <;> first | decide | exact False.elim (hc (by decide))
  have hl := fixed_length q k (by omega)
  let w := List.replicate 3 0 ++ (List.replicate 3 (fixedBlock q k)).flatten
  have hval : Nat.ofDigits 10 w = 1000 * (q * geom (10^k) 3) := by
    simp only [w, Nat.ofDigits_append, Nat.ofDigits_replicate_zero, List.length_replicate,
      repeat_value _ k 3 hl, fixed_value]; norm_num
  have hbits : ∀ x ∈ w, x ≤ 1 := fun x hx => by
    rcases List.mem_append.1 hx with hx | hx
    · simp [(List.mem_replicate.1 hx).2]
    · exact repeat_binary _ 3 (fixed_binary hbin) x hx
  refine ⟨_, ?_, by rw [hval, show 3 = 2 + 1 by rfl, geom_succ]; positivity, ?_, binary_eval w hbits⟩
  · rw [← geom10]
    refine (Nat.ofDigits_lt_base_pow_length (by decide) fun x hx => by have := hbits x hx; omega).trans_le
      (single_le_sum (fun i _ => Nat.zero_le _) (mem_range.2 ?_))
    have : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hsize; omega)
    simp [w, hl]; omega
  · have : 3 ∣ geom (10^k) 3 := by
      simp [geom, sum_range_succ, Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod]
    obtain ⟨z, hz⟩ := this
    rw [hval, hz]
    exact (Nat.mul_dvd_mul_right hd3000 q).trans ⟨z, by ring⟩

end DecimalBlocks

theorem OMA.solution : OMA.R_OeisA4290_conjecture_R1_H1_R1_H3_R1_H4_R1.H3 := DecimalBlocks.repeated_multiple
