import OMAReductions.R_Erdos257_erdos_257_R1_H1_R1

/-! Divisor expansion and binary shifts of the series. -/
private lemma multiples (a : ℕ) :
    (∑' i : ℕ, if a ∣ i + 1 then (1 : ℝ) / 2 ^ (i + 1) else 0) =
      1 / (2 ^ a - 1 : ℝ) := by
  by_cases ha : a = 0
  · simp [ha]
  have hp : 0 < a := Nat.pos_of_ne_zero ha
  let g := fun k : ℕ => a * (k + 1) - 1
  have hg (k : ℕ) : g k + 1 = a * (k + 1) :=
    Nat.sub_add_cancel (Nat.mul_pos hp (Nat.succ_pos k))
  have hi : Function.Injective g := by
    intro i j h
    have e := Nat.eq_of_mul_eq_mul_left hp ((hg i).symm.trans ((congrArg Nat.succ h).trans (hg j)))
    omega
  apply HasSum.tsum_eq
  refine (hi.hasSum_iff ?_).mp ?_
  · intro i h
    apply if_neg
    rintro ⟨k,hk⟩
    cases k with
    | zero => simp at hk
    | succ k => exact h ⟨k, by rw [show g k = a * (k + 1) - 1 from rfl, ← hk]; omega⟩
  · have h2 : (1 : ℝ) < 2 ^ a := one_lt_pow₀ (by norm_num) ha
    have hs := (hasSum_geometric_of_lt_one (by positivity : (0 : ℝ) ≤ (2 ^ a)⁻¹)
      (inv_lt_one_of_one_lt₀ h2)).mul_right ((2 : ℝ) ^ a)⁻¹
    simp only [Function.comp_def, hg, dvd_mul_right, if_true, pow_mul, one_div]
    simp only [← pow_succ] at hs
    simp only [inv_pow] at hs
    have he : (1 - ((2 : ℝ) ^ a)⁻¹)⁻¹ * ((2 : ℝ) ^ a)⁻¹ = (2 ^ a - 1 : ℝ)⁻¹ := by
      rw [← mul_inv, sub_mul, one_mul, inv_mul_cancel₀ (by positivity)]
    rw [he] at hs
    exact hs

theorem OMA.solution : OMA.R_Erdos257_erdos_257_R1_H1_R1.H1 := by
  classical
  intro A n L
  let d := fun i : ℕ => (A ∩ ↑(Nat.divisors (i + 1))).ncard
  let f := fun i a : ℕ => if a ∈ A ∧ a ∣ i + 1 then (1 : ℝ) / 2 ^ (i + 1) else 0
  have col (i : ℕ) : HasSum (f i) ((d i : ℝ) / 2 ^ (i + 1)) := by
    let s := (i + 1).divisors.filter (· ∈ A)
    have mem (a : ℕ) : a ∈ s ↔ a ∈ A ∧ a ∣ i + 1 := by
      simp [s, Nat.mem_divisors, and_comm]
    have hd : d i = s.card := by
      have e : A ∩ ↑(Nat.divisors (i + 1)) = (s : Set ℕ) := by
        ext a
        simp [mem, Nat.mem_divisors]
      simp [d, e]
    have he : ∑ a ∈ s, f i a = (d i : ℝ) / 2 ^ (i + 1) := by
      rw [Finset.sum_congr (s₂ := s) (g := fun _ => (1 : ℝ) / 2 ^ (i + 1)) rfl
        (fun a ha => if_pos ((mem a).mp ha))]
      simp [hd, div_eq_mul_inv]
    rw [← he]
    exact hasSum_sum_of_ne_finset_zero fun a ha => if_neg (mt (mem a).mpr ha)
  have summ : Summable fun i : ℕ => (d i : ℝ) / 2 ^ (i + 1) := by
    have h := summable_pow_mul_geometric_of_norm_lt_one 1
      (show ‖(2 : ℝ)⁻¹‖ < 1 by norm_num)
    apply Summable.of_nonneg_of_le (fun i => by positivity) _ ((summable_nat_add_iff 1).mpr h)
    intro i
    have hd : d i ≤ i + 1 := by
      exact (Set.ncard_le_ncard Set.inter_subset_right (Finset.finite_toSet _)).trans
        (by rw [Set.ncard_coe_finset]; exact Nat.card_divisors_le_self _)
    simp only [pow_one, inv_pow, div_eq_mul_inv]
    gcongr
  have hs : Summable (Function.uncurry f) := by
    refine (summable_prod_of_nonneg (fun p => ?_)).mpr ⟨fun i => (col i).summable, ?_⟩
    · change 0 ≤ f p.1 p.2
      unfold f
      split <;> positivity
    · exact summ.congr fun i => (col i).tsum_eq.symm
  have eq : (∑' a : A, (1 : ℝ) / (2 ^ a.val - 1)) =
      ∑' i : ℕ, (d i : ℝ) / 2 ^ (i + 1) := by
    rw [tsum_subtype A (fun a : ℕ => (1 : ℝ) / (2 ^ a - 1))]
    refine Eq.trans ?_ (hs.tsum_comm.trans (tsum_congr fun i => (col i).tsum_eq))
    apply tsum_congr
    intro a
    by_cases ha : a ∈ A
    · simpa [f, ha] using (multiples a).symm
    · simp [f, ha]
  rw [eq]
  let tail := fun k : ℕ => ∑' i : ℕ, (d (k + i) : ℝ) / 2 ^ (i + 1)
  let block := fun k m : ℕ => ∑ i ∈ Finset.range m, d (k + i) * 2 ^ (m - (i + 1))
  have scale (k i : ℕ) : (2 : ℝ) ^ k * ((d (k + i) : ℝ) / 2 ^ (k + i + 1)) =
      (d (k + i) : ℝ) / 2 ^ (i + 1) := by
    rw [Nat.add_assoc, pow_add]
    field_simp
  have splitSum (k m : ℕ) : (2 : ℝ) ^ m * tail k = (block k m : ℝ) + tail (k + m) := by
    have ht : Summable fun i : ℕ => (d (k + i) : ℝ) / 2 ^ (i + 1) := by
      refine (((summable_nat_add_iff k).mpr summ).mul_left ((2 : ℝ) ^ k)).congr fun i => ?_
      rw [Nat.add_comm i k]
      exact scale k i
    unfold tail
    rw [← ht.sum_add_tsum_nat_add m, mul_add, Finset.mul_sum, ← tsum_mul_left]
    congr 1
    · simp only [block, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      apply Finset.sum_congr rfl
      intro i hi
      have h : i + 1 ≤ m := Finset.mem_range.mp hi
      rw [show (2 : ℝ) ^ m = 2 ^ (m - (i + 1)) * 2 ^ (i + 1) by
        rw [← pow_add, Nat.sub_add_cancel h]]
      field_simp
    · apply tsum_congr
      intro i
      rw [Nat.add_comm i m, ← Nat.add_assoc k, Nat.add_assoc m, pow_add]
      field_simp
  refine ⟨block 0 n, ?_⟩
  have h := splitSum 0 n
  simp only [tail, Nat.zero_add] at h
  rw [pow_add, mul_comm ((2 : ℝ) ^ n), mul_assoc, h, mul_add, add_assoc]
  exact congrArg (_ + ·) (splitSum n L)
