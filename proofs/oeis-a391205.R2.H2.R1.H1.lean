import OMAReductions.R_oeis_a391205_R2_H2_R1

/-! Decimal-block isolation is reused from the three-digit proof. -/

open OMA.R_oeis_a391205_R2 Finset

private abbrev Positions := Σ _ : ℕ, Σ _ : ℕ, ℕ

private def terms (k : ℕ) : Finset Positions :=
  (range (k + 1)).sigma fun i =>
    (range (k - i + 1)).sigma fun j => range (k - i - j + 1)

private theorem mem_terms {k : ℕ} {u : Positions} :
    u ∈ terms k ↔ u.1 + u.2.1 + u.2.2 ≤ k := by
  simp only [terms, mem_sigma, mem_range]
  omega

private def coeff (a b c d k : ℕ) (u : Positions) : ℕ :=
  k.choose u.1 * (k - u.1).choose u.2.1 * (k - u.1 - u.2.1).choose u.2.2 *
    a ^ u.1 * b ^ u.2.1 * c ^ u.2.2 * d ^ (k - u.1 - u.2.1 - u.2.2)

private def place (p q r : ℕ) (u : Positions) : ℕ :=
  u.1 * r + u.2.1 * q + u.2.2 * p

private theorem expansion (a b c d p q r k : ℕ) :
    (a * 10 ^ r + b * 10 ^ q + c * 10 ^ p + d) ^ k =
      ∑ u ∈ terms k, coeff a b c d k u * 10 ^ place p q r u := by
  rw [show a * 10 ^ r + b * 10 ^ q + c * 10 ^ p + d =
    a * 10 ^ r + (b * 10 ^ q + (c * 10 ^ p + d)) by ring]
  simp only [terms, sum_sigma]
  rw [add_pow]
  apply sum_congr rfl
  intro i _
  rw [add_pow]
  simp only [mul_sum, sum_mul]
  apply sum_congr rfl
  intro j _
  rw [add_pow]
  simp only [mul_sum, sum_mul]
  apply sum_congr rfl
  intro l _
  simp only [coeff, place, Nat.cast_id, mul_pow, ← pow_mul, pow_add]
  ring

private theorem coefficient_budget {a b c d k : ℕ}
    (ha : a ≤ 9) (hb : b ≤ 9) (hc : c ≤ 9) (hd : d ≤ 9) (hk : k ≤ 7) :
    (∑ u ∈ terms k, coeff a b c d k u) < 10 ^ 11 := by
  have eq := expansion a b c d 0 0 0 k
  simp [place] at eq
  rw [← eq]
  exact ((Nat.pow_le_pow_left (by omega : a + b + c + d ≤ 36) k).trans
    (Nat.pow_le_pow_right (by decide : 0 < 36) hk)).trans_lt (by decide)

/-- A coefficient separated from its neighbors occupies its own decimal block. -/
private theorem isolated {ι : Type} [DecidableEq ι] (s : Finset ι) (f ex : ι → ℕ)
    {u : ι} (hu : u ∈ s) {w : ℕ} (budget : (∑ t ∈ s, f t) < 10 ^ w)
    (far : ∀ t ∈ s, t ≠ u → ex t + w ≤ ex u ∨ ex u + w ≤ ex t)
    (hit : 7 ∈ Nat.digits 10 (f u)) :
    7 ∈ Nat.digits 10 (∑ t ∈ s, f t * 10 ^ ex t) := by
  let low := (s.erase u).filter fun t => ex t < ex u
  let high := (s.erase u).filter fun t => ¬ ex t < ex u
  let l := ∑ t ∈ low, f t * 10 ^ ex t
  let h := ∑ t ∈ high, f t * 10 ^ (ex t - (ex u + w))
  have coeff_lt : f u < 10 ^ w := (single_le_sum (f := f) (fun _ _ => Nat.zero_le _) hu).trans_lt budget
  have hfarLow (t : ι) (ht : t ∈ low) : ex t + w ≤ ex u := by
    obtain ⟨he, hlt⟩ := mem_filter.mp ht
    obtain ⟨hne, ht'⟩ := mem_erase.mp he
    exact (far t ht' hne).resolve_right (by omega)
  have hfarHigh (t : ι) (ht : t ∈ high) : ex u + w ≤ ex t := by
    obtain ⟨he, hlt⟩ := mem_filter.mp ht
    obtain ⟨hne, ht'⟩ := mem_erase.mp he
    have alt := far t ht' hne
    by_cases hw : w = 0
    · omega
    · exact alt.resolve_left (by omega)
  have low_lt : l < 10 ^ ex u := by
    by_cases hw : w ≤ ex u
    · have hsum : (∑ t ∈ low, f t) < 10 ^ w := by
        exact (sum_le_sum_of_subset_of_nonneg
          (fun t ht => mem_of_mem_erase (mem_filter.mp ht).1) (fun _ _ _ => Nat.zero_le _)).trans_lt budget
      calc
        l ≤ ∑ t ∈ low, f t * 10 ^ (ex u - w) := sum_le_sum fun t ht =>
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by have := hfarLow t ht; omega))
        _ = (∑ t ∈ low, f t) * 10 ^ (ex u - w) := by rw [sum_mul]
        _ < 10 ^ w * 10 ^ (ex u - w) :=
          Nat.mul_lt_mul_of_pos_right hsum (by positivity)
        _ = 10 ^ ex u := by rw [← pow_add]; congr 1; omega
    · have he : low = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro t ht
        have := hfarLow t ht
        omega
      simp [l, he]
  have high_eq : (∑ t ∈ high, f t * 10 ^ ex t) = 10 ^ (ex u + w) * h := by
    unfold h
    rw [mul_sum]
    apply sum_congr rfl
    intro t ht
    have eq : ex u + w + (ex t - (ex u + w)) = ex t := by have := hfarHigh t ht; omega
    conv_lhs => rw [← eq, pow_add]
    ring
  have eq : (∑ t ∈ s, f t * 10 ^ ex t) = l + 10 ^ ex u * (f u + 10 ^ w * h) := by
    rw [← sum_erase_add _ _ hu, ← sum_filter_add_sum_filter_not (s := s.erase u)
      (p := fun t => ex t < ex u)]
    change l + (∑ t ∈ high, f t * 10 ^ ex t) + f u * 10 ^ ex u = _
    rw [high_eq, pow_add]
    ring
  rw [eq, append_block low_lt, append_block coeff_lt]
  exact Or.inr (Or.inl hit)

private theorem digit_case {a : ℕ} (h : a ∈ Icc 1 9) :
    (∃ i : Fin 3, a = 2 ^ i.val) ∨ (∃ k : Fin 8, 7 ∈ Nat.digits 10 (a ^ k.val)) := by
  have ⟨hl, hu⟩ := mem_Icc.mp h
  interval_cases a <;> decide

private def mixedTerms : Finset (ℕ × Positions) :=
  {⟨7, ⟨0, 0, 1⟩⟩, ⟨7, ⟨0, 4, 1⟩⟩, ⟨7, ⟨6, 1, 0⟩⟩,
   ⟨7, ⟨2, 0, 3⟩⟩, ⟨7, ⟨1, 3, 1⟩⟩, ⟨6, ⟨1, 2, 2⟩⟩}

private theorem mixed_bounds {t : ℕ × Positions} (ht : t ∈ mixedTerms) :
    t.1 ≤ 7 ∧ t.2 ∈ terms t.1 := by
  simp only [mixedTerms, mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem mixed_cert : ∀ a b c d : Fin 3,
    ∃ t ∈ mixedTerms,
      7 ∈ Nat.digits 10 (coeff (2 ^ a.val) (2 ^ b.val) (2 ^ c.val) (2 ^ d.val) t.1 t.2) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a391205_R2_H2_R1.H1 := by
  intro a b c d p q r ha hb hc hd _ _ _ gap
  have lift {k : ℕ} {u : Positions} (hk : k ≤ 7) (hu : u ∈ terms k)
      (hit : 7 ∈ Nat.digits 10 (coeff a b c d k u)) :
      ∃ s : ℕ, s ≤ 7 ∧ 7 ∈ Nat.digits 10 ((a * 10 ^ r + b * 10 ^ q + c * 10 ^ p + d) ^ s) := by
    refine ⟨k, hk, ?_⟩
    rw [expansion]
    have budget := coefficient_budget (mem_Icc.mp ha).2 (mem_Icc.mp hb).2
      (mem_Icc.mp hc).2 (mem_Icc.mp hd).2 hk
    apply isolated (terms k) _ _ hu budget _ hit
    intro t ht hne
    have distinct : t.1 ≠ u.1 ∨ t.2.1 ≠ u.2.1 ∨ t.2.2 ≠ u.2.2 := by
      by_contra! h
      exact hne (Sigma.ext h.1 (heq_of_eq (Sigma.ext h.2.1 (heq_of_eq h.2.2))))
    exact gap _ _ _ _ _ _ ((mem_terms.mp ht).trans hk) ((mem_terms.mp hu).trans hk) distinct
  rcases digit_case ha with ⟨av, rfl⟩ | ⟨k, hit⟩
  swap
  · apply lift (k := k.val) (u := ⟨k.val, 0, 0⟩) (by omega) (mem_terms.mpr (by simp))
    simpa [coeff] using hit
  rcases digit_case hb with ⟨bv, rfl⟩ | ⟨k, hit⟩
  swap
  · apply lift (k := k.val) (u := ⟨0, k.val, 0⟩) (by omega) (mem_terms.mpr (by simp))
    simpa [coeff] using hit
  rcases digit_case hc with ⟨cv, rfl⟩ | ⟨k, hit⟩
  swap
  · apply lift (k := k.val) (u := ⟨0, 0, k.val⟩) (by omega) (mem_terms.mpr (by simp))
    simpa [coeff] using hit
  rcases digit_case hd with ⟨dv, rfl⟩ | ⟨k, hit⟩
  swap
  · apply lift (k := k.val) (u := ⟨0, 0, 0⟩) (by omega) (mem_terms.mpr (by simp))
    simpa [coeff] using hit
  obtain ⟨t, ht, hit⟩ := mixed_cert av bv cv dv
  exact lift (mixed_bounds ht).1 (mixed_bounds ht).2 hit
