import OMAStatements.S_mo_435527

open scoped BigOperators

namespace OMA.S_mo_435527

private noncomputable def average {α : Type*} (f : α → ℝ) (s : Finset α) : ℝ :=
  (∑ x ∈ s, f x) / s.card

/-- Deleting a least-weight element does not decrease the average. -/
private theorem exists_average_subset {α : Type*} (f : α → ℝ) (s : Finset α)
    (m : ℕ) (hm : 0 < m) (hms : m ≤ s.card) :
    ∃ t ⊆ s, t.card = m ∧ average f s ≤ average f t := by
  classical
  by_cases heq : s.card = m
  · exact ⟨s, Finset.Subset.rfl, heq, le_rfl⟩
  have hs : s.Nonempty := Finset.card_pos.mp (hm.trans_le hms)
  obtain ⟨a, ha, hmin⟩ := s.exists_min_image f hs
  have hcard := s.card_erase_of_mem ha
  have hmErase : m ≤ (s.erase a).card := by omega
  have hspos : 0 < (s.card : ℝ) := by exact_mod_cast hs.card_pos
  have htpos : 0 < ((s.erase a).card : ℝ) := by exact_mod_cast hm.trans_le hmErase
  have hcardReal : ((s.erase a).card : ℝ) + 1 = s.card := by
    exact_mod_cast (show (s.erase a).card + 1 = s.card by omega)
  have hsum := Finset.sum_erase_add s f ha
  have hle : ((s.erase a).card : ℝ) * f a ≤ ∑ x ∈ s.erase a, f x := by
    simpa using
      (Finset.sum_le_sum (s := s.erase a) fun x hx => hmin x (Finset.mem_of_mem_erase hx))
  have havg : average f s ≤ average f (s.erase a) := by
    apply (div_le_div_iff₀ hspos htpos).2
    rw [← hsum, ← hcardReal]
    nlinarith only [hle]
  obtain ⟨t, ht, htcard, htavg⟩ := exists_average_subset f (s.erase a) m hm hmErase
  exact ⟨t, ht.trans (Finset.erase_subset a s), htcard, havg.trans htavg⟩
termination_by s.card
decreasing_by omega

private theorem density_rows {n : ℕ} (edge : Fin n → Fin n → Bool)
    (X Y : Finset (Fin n)) :
    density edge X Y =
      average (fun x => average (fun y => if edge x y then 1 else 0) Y) X := by
  unfold density average
  rw [Finset.sum_product, ← Finset.sum_div, div_div, mul_comm (Y.card : ℝ)]

private theorem density_columns {n : ℕ} (edge : Fin n → Fin n → Bool)
    (X Y : Finset (Fin n)) :
    density edge X Y =
      average (fun y => average (fun x => if edge x y then 1 else 0) X) Y := by
  unfold density average
  rw [Finset.sum_product, Finset.sum_comm, ← Finset.sum_div, div_div]

/-- For weights in the unit interval, the average changes by at most
the fraction of elements removed. -/
private theorem average_subset_bound {α : Type*} (f : α → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) {t s : Finset α} (hts : t ⊆ s)
    (ht : 0 < t.card) :
    |average f t - average f s| ≤ ((s.card : ℝ) - t.card) / s.card := by
  classical
  have htpos : 0 < (t.card : ℝ) := by exact_mod_cast ht
  have hspos : 0 < (s.card : ℝ) := by exact_mod_cast ht.trans_le (Finset.card_le_card hts)
  have hsplit : (∑ x ∈ s \ t, f x) + ∑ x ∈ t, f x = ∑ x ∈ s, f x :=
    Finset.sum_sdiff hts
  have hgap : ((s \ t).card : ℝ) = (s.card : ℝ) - t.card := by
    rw [Finset.card_sdiff_of_subset hts, Nat.cast_sub (Finset.card_le_card hts)]
  have hsumNonneg (u : Finset α) : 0 ≤ ∑ x ∈ u, f x :=
    Finset.sum_nonneg fun x _ => (hf x).1
  have hsumLe (u : Finset α) : ∑ x ∈ u, f x ≤ (u.card : ℝ) := by
    simpa using (Finset.sum_le_sum (s := u) fun x _ => (hf x).2)
  have hat0 : 0 ≤ average f t := div_nonneg (hsumNonneg t) htpos.le
  have hat1 : average f t ≤ 1 := (div_le_iff₀ htpos).2 (by simpa using hsumLe t)
  have hscale : average f t * (t.card : ℝ) = ∑ x ∈ t, f x :=
    div_mul_cancel₀ _ htpos.ne'
  have hid :
      (average f t - average f s) * (s.card : ℝ) =
        average f t * ((s \ t).card : ℝ) - ∑ x ∈ s \ t, f x := by
    have hscaleS : average f s * (s.card : ℝ) = ∑ x ∈ s, f x :=
      div_mul_cancel₀ _ hspos.ne'
    rw [sub_mul, hscaleS, ← hsplit, hgap, mul_sub, hscale]
    ring
  apply (le_div_iff₀ hspos).2
  have habs :
      |average f t - average f s| * (s.card : ℝ) =
        |(average f t - average f s) * (s.card : ℝ)| := by
    rw [abs_mul, abs_of_pos hspos]
  rw [habs, hid, ← hgap, abs_le]
  have hnonneg := mul_nonneg hat0 (Nat.cast_nonneg ((s \ t).card))
  have hupper := mul_le_mul_of_nonneg_right hat1 (Nat.cast_nonneg ((s \ t).card))
  constructor <;> linarith only [hnonneg, hupper, hsumNonneg (s \ t), hsumLe (s \ t)]

end OMA.S_mo_435527

open OMA.S_mo_435527

theorem OMA.solution : type_of% @OMA.S_mo_435527.main := by
  intro n hn edge ε hε hε₁
  let q := ⌈ε * n⌉₊
  let k := ⌊ε ^ 2 * n / 8⌋₊
  let m := sideSize ε n
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hrpos : 0 < ε * (n : ℝ) := mul_pos hε hnpos
  have hq : ε * n ≤ (q : ℝ) := Nat.le_ceil _
  have hqn : q ≤ n := Nat.ceil_le.mpr (by nlinarith only [mul_nonneg (sub_nonneg.mpr hε₁) hnpos.le])
  have hqm : q ≤ m := le_min hqn (Nat.le_add_right q k)
  have hmn : m ≤ n := min_le_left _ _
  have hmqk : m ≤ q + k := min_le_right _ _
  have hrm : ε * n ≤ (m : ℝ) := hq.trans (by exact_mod_cast hqm)
  have hmpos : 0 < (m : ℝ) := hrpos.trans_le hrm
  have hm : 0 < m := by exact_mod_cast hmpos
  have hmUniv : m ≤ (Finset.univ : Finset (Fin n)).card := by simpa using hmn
  obtain ⟨X, _, hX, hXavg⟩ :=
    exists_average_subset
      (fun x : Fin n => average (fun y : Fin n => if edge x y then 1 else 0) Finset.univ)
      Finset.univ m hm hmUniv
  obtain ⟨Y, _, hY, hYavg⟩ :=
    exists_average_subset
      (fun y : Fin n => average (fun x : Fin n => if edge x y then 1 else 0) X)
      Finset.univ m hm hmUniv
  have hD₁ : density edge Finset.univ Finset.univ ≤ density edge X Finset.univ := by
    simpa only [density_rows] using hXavg
  have hD₂ : density edge X Finset.univ ≤ density edge X Y := by
    simpa only [density_columns] using hYavg
  have hroom (hεhalf : ε ≤ 1 / 2) (hlarge : 8 ≤ ε ^ 2 * n) : q < m := by
    have hk : 1 ≤ k := Nat.le_floor (by norm_num; linarith)
    have hqN : q ≤ n - 1 := Nat.ceil_le.mpr (by
      rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
      have hnReal : (2 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith only [mul_nonneg (sub_nonneg.mpr hεhalf) hnpos.le, hnReal])
    exact lt_min (by omega) (by omega)
  refine ⟨X, Y, hX, hY, by simpa only [hX] using hrm, hD₁.trans hD₂, ?_, ?_⟩
  · intro hεhalf hlarge
    exact ⟨hX.symm ▸ hroom hεhalf hlarge, hY.symm ▸ hroom hεhalf hlarge⟩
  intro A hAX B hBY hA hB
  have hApos : 0 < A.card := by exact_mod_cast hrpos.trans_le hA
  have hBpos : 0 < B.card := by exact_mod_cast hrpos.trans_le hB
  have hAk : (A.card : ℝ) ≤ m := by
    exact_mod_cast (show A.card ≤ m by simpa only [hX] using Finset.card_le_card hAX)
  have hBk : (B.card : ℝ) ≤ m := by
    exact_mod_cast (show B.card ≤ m by simpa only [hY] using Finset.card_le_card hBY)
  have gap (a : ℕ) (ha : ε * n ≤ (a : ℝ)) : (m : ℝ) - a ≤ ε * m / 8 := by
    have hqa : q ≤ a := Nat.ceil_le.mpr ha
    have hma : m ≤ a + k := hmqk.trans (Nat.add_le_add_right hqa _)
    have hmaReal : (m : ℝ) ≤ (a : ℝ) + k := by exact_mod_cast hma
    have hk : (k : ℝ) ≤ ε ^ 2 * n / 8 := Nat.floor_le (by positivity)
    nlinarith only [hmaReal, hk, mul_nonneg hε.le (sub_nonneg.mpr hrm)]
  have hnum : (m : ℝ) * m - (A.card : ℝ) * B.card ≤ ε * ((m : ℝ) * m) / 4 := by
    calc
      _ = ((m : ℝ) - A.card) * m + (A.card : ℝ) * ((m : ℝ) - B.card) := by ring
      _ ≤ (ε * m / 8) * m + (m : ℝ) * (ε * m / 8) :=
        add_le_add (mul_le_mul_of_nonneg_right (gap A.card hA) hmpos.le)
          (mul_le_mul hAk (gap B.card hB) (sub_nonneg.mpr hBk) hmpos.le)
      _ = _ := by ring
  have hsub : A ×ˢ B ⊆ X ×ˢ Y := Finset.product_subset_product hAX hBY
  have hAB : 0 < (A ×ˢ B).card := by
    rw [Finset.card_product]
    exact Nat.mul_pos hApos hBpos
  have havg := average_subset_bound
    (fun p : Fin n × Fin n => if edge p.1 p.2 then 1 else 0)
    (fun p => by split <;> norm_num) hsub hAB
  have hden : |density edge A B - density edge X Y| ≤
      ((m : ℝ) * m - (A.card : ℝ) * B.card) / ((m : ℝ) * m) := by
    simpa only [density, average, Finset.card_product, Nat.cast_mul, hX, hY] using havg
  have hquarter : ((m : ℝ) * m - (A.card : ℝ) * B.card) / ((m : ℝ) * m) ≤ ε / 4 := by
    apply (div_le_iff₀ (mul_pos hmpos hmpos)).2
    linear_combination hnum
  exact (hden.trans hquarter).trans_lt (by linarith)
