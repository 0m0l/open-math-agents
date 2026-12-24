import OMAStatements.S_mo_48561

namespace OMA.TunnellProof

open OMA.S_mo_48561

private theorem mem_axis_of_natAbs_le {n : ℕ} {x : ℤ} (h : x.natAbs ≤ n.sqrt) :
    x ∈ axis n := by
  have habs : |x| ≤ (n.sqrt : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast h
  obtain ⟨hl, hu⟩ := abs_le.mp habs
  have hnonneg : 0 ≤ x + (n.sqrt : ℤ) := by omega
  have hcast := Int.toNat_of_nonneg hnonneg
  apply Finset.mem_map.mpr
  refine ⟨(x + (n.sqrt : ℤ)).toNat, Finset.mem_range.mpr ?_, ?_⟩
  · omega
  · change ((x + (n.sqrt : ℤ)).toNat : ℤ) - n.sqrt = x
    omega

private theorem mem_ordinates_iff {n a b c : ℕ} (hb : 0 < b) (p : ℤ × ℤ) (y : ℤ) :
    y ∈ ordinates n a b c p ↔ energy a b c p.1 y p.2 = n := by
  simp only [ordinates, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨And.right, fun hy => ⟨?_, hy⟩⟩
  have hsub : n - (a * p.1.natAbs ^ 2 + c * p.2.natAbs ^ 2) = b * y.natAbs ^ 2 := by
    unfold energy at hy
    omega
  rw [hsub, Nat.mul_div_cancel_left _ hb, Nat.sqrt_eq']
  exact Int.natAbs_eq y

private def reorder : (Σ _ : ℤ × ℤ, ℤ) ≃ Triple where
  toFun t := (t.1.1, t.2, t.1.2)
  invFun t := ⟨(t.1, t.2.2), t.2.1⟩
  left_inv := by
    rintro ⟨⟨x, z⟩, y⟩
    rfl
  right_inv := by
    rintro ⟨x, y, z⟩
    rfl

private theorem count_eq (n a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    count n a b c = (representations n a b c).ncard := by
  have hset :
      ↑(((pairs n).sigma (ordinates n a b c)).map reorder.toEmbedding) =
        representations n a b c := by
    ext ⟨x, y, z⟩
    rw [Finset.mem_coe, Finset.mem_map_equiv, Finset.mem_sigma]
    change (x, z) ∈ pairs n ∧ y ∈ ordinates n a b c (x, z) ↔ energy a b c x y z = n
    rw [mem_ordinates_iff hb]
    refine ⟨And.right, fun h => ⟨?_, h⟩⟩
    apply Finset.mem_product.mpr
    change x ∈ axis n ∧ z ∈ axis n
    have hx := Nat.le_mul_of_pos_left (x.natAbs ^ 2) ha
    have hz := Nat.le_mul_of_pos_left (z.natAbs ^ 2) hc
    unfold energy at h
    exact ⟨mem_axis_of_natAbs_le (Nat.le_sqrt'.mpr (by omega)),
      mem_axis_of_natAbs_le (Nat.le_sqrt'.mpr (by omega))⟩
  rw [← hset, Set.ncard_coe_finset, Finset.card_map, Finset.card_sigma, count]

private theorem probes_le (n : ℕ) (hn : 0 < n) : 2 * (pairs n).card ≤ 18 * n := by
  have hs : 0 < n.sqrt := Nat.sqrt_pos.mpr hn
  have h : 2 * n.sqrt + 1 ≤ 3 * n.sqrt := by omega
  simp only [pairs, Finset.card_product, axis, Finset.card_map, Finset.card_range]
  calc
    2 * ((2 * n.sqrt + 1) * (2 * n.sqrt + 1))
        = 2 * (2 * n.sqrt + 1) ^ 2 := by rw [pow_two]
    _ ≤ 2 * (3 * n.sqrt) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2)
    _ = 18 * n.sqrt ^ 2 := by ring
    _ ≤ 18 * n := Nat.mul_le_mul_left _ (Nat.sqrt_le' n)

private theorem test_iff (n : ℕ) : test n = true ↔ criterion n := by
  by_cases h : n % 2 = 1 <;> simp [test, criterion, h, count_eq]

end OMA.TunnellProof

open OMA.S_mo_48561 OMA.TunnellProof in
theorem OMA.solution : type_of% @OMA.S_mo_48561.main := by
  refine ⟨count_eq, probes_le, test_iff, ?_, ?_⟩
  · intro n _ necessary hfalse hcongruent
    have htrue := (test_iff n).mpr (necessary hcongruent)
    simp [hfalse] at htrue
  · intro n _ iff_criterion
    exact (test_iff n).trans iff_criterion.symm
