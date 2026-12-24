import OMAStatements.S_mo_435527

open OMA.S_mo_435527
open scoped BigOperators

namespace OMA.P_mo_435527

lemma select_sum {α : Type*} [DecidableEq α] (f : α → ℝ) (c : ℝ)
    (k : ℕ) (s : Finset α) (hk : k ≤ s.card)
    (h : c * s.card ≤ ∑ x ∈ s, f x) :
    ∃ t ⊆ s, t.card = k ∧ c * t.card ≤ ∑ x ∈ t, f x := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases he : s.card = k
    · exact ⟨s, Finset.Subset.refl _, he, h⟩
    by_cases hx : ∃ x ∈ s, f x ≤ c
    · obtain ⟨x, hx, hfx⟩ := hx
      have hc : (s.erase x).card + 1 = s.card := by
        rw [Finset.card_erase_of_mem hx]
        have := Finset.card_pos.mpr ⟨x, hx⟩
        omega
      have hc' : ((s.erase x).card : ℝ) + 1 = s.card := by exact_mod_cast hc
      have hs := Finset.sum_erase_add s f hx
      obtain ⟨t, ht, htcard, htval⟩ := ih (s.erase x)
        (Finset.erase_ssubset hx) (by omega) (by
          rw [← hc', mul_add, mul_one] at h
          linarith)
      exact ⟨t, ht.trans (Finset.erase_subset _ _), htcard, htval⟩
    · obtain ⟨t, ht, htcard⟩ := Finset.exists_subset_card_eq hk
      refine ⟨t, ht, htcard, ?_⟩
      calc
        c * t.card = ∑ _x ∈ t, c := by simp [mul_comm]
        _ ≤ ∑ x ∈ t, f x := Finset.sum_le_sum fun x hxt => by
          by_contra! hh
          exact hx ⟨x, ht hxt, hh.le⟩

lemma avg_close {α : Type*} [DecidableEq α] (f : α → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) {s t : Finset α}
    (hst : t ⊆ s) (ht : 0 < t.card) :
    |(∑ x ∈ t, f x) / t.card - (∑ x ∈ s, f x) / s.card| ≤
      ((s.card : ℝ) - t.card) / s.card := by
  have hs : 0 < s.card := ht.trans_le (Finset.card_le_card hst)
  have hp : 0 < (s.card : ℝ) := by exact_mod_cast hs
  have hq : 0 < (t.card : ℝ) := by exact_mod_cast ht
  let d := (∑ x ∈ t, f x) / t.card
  let D := (∑ x ∈ s, f x) / s.card
  have hd0 : 0 ≤ d := div_nonneg (Finset.sum_nonneg fun x _ => (hf x).1) hq.le
  have hd1 : d ≤ 1 := by
    apply (div_le_iff₀ hq).2
    simpa using (Finset.sum_le_sum fun x (_ : x ∈ t) => (hf x).2)
  have hmul : d * t.card = ∑ x ∈ t, f x := div_mul_cancel₀ _ hq.ne'
  have hMul : D * s.card = ∑ x ∈ s, f x := div_mul_cancel₀ _ hp.ne'
  have hdiff := Finset.sum_sdiff (s₁ := t) (s₂ := s) hst (f := f)
  have h0 : 0 ≤ ∑ x ∈ s \ t, f x := Finset.sum_nonneg fun x _ => (hf x).1
  have h1 : ∑ x ∈ s \ t, f x ≤ (s.card : ℝ) - t.card := by
    calc
      _ ≤ ∑ _x ∈ s \ t, (1 : ℝ) := Finset.sum_le_sum fun x _ => (hf x).2
      _ = _ := by simp [Finset.cast_card_sdiff hst]
  have hc : (t.card : ℝ) ≤ s.card := by exact_mod_cast Finset.card_le_card hst
  have hlow := mul_nonneg (sub_nonneg.mpr hc) hd0
  have hhigh := mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hd1)
  change |d - D| ≤ _
  rw [abs_le]
  constructor
  · rw [← neg_div, div_le_iff₀ hp]
    nlinarith
  · rw [le_div_iff₀ hp]
    nlinarith

end OMA.P_mo_435527

open OMA.P_mo_435527

theorem OMA.solution : type_of% @OMA.S_mo_435527.main := by
  intro n hn edge ε he he1
  classical
  let k := sideSize ε n
  let U : Finset (Fin n) := Finset.univ
  let f : Fin n → Fin n → ℝ := fun i j => if edge i j then 1 else 0
  let d := density edge U U
  have hU : U.card = n := by simp [U]
  have hn0 : 0 < (n : ℝ) := by positivity
  have ht0 : 0 < ε * n := mul_pos he hn0
  have hc : ⌈ε * n⌉₊ ≤ n := Nat.ceil_le.mpr (by nlinarith)
  have hk1 : k ≤ n := min_le_left _ _
  have hkc : ⌈ε * n⌉₊ ≤ k := le_min hc (Nat.le_add_right _ _)
  have hkε : ε * n ≤ (k : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hkc)
  have hk0 : 0 < (k : ℝ) := ht0.trans_le hkε
  have hkU : k ≤ U.card := by rwa [hU]
  have hd : d * ((n : ℝ) * n) = ∑ p ∈ U ×ˢ U, f p.1 p.2 := by
    unfold d density
    rw [hU]
    exact div_mul_cancel₀ _ (by positivity)
  have hrow : (d * n) * U.card ≤ ∑ i ∈ U, ∑ j ∈ U, f i j := by
    rw [hU, ← Finset.sum_product']
    nlinarith [hd]
  obtain ⟨X, hX, hXc, hXv⟩ := select_sum (fun i => ∑ j ∈ U, f i j)
    (d * n) k U hkU hrow
  have hcol : (d * k) * U.card ≤ ∑ j ∈ U, ∑ i ∈ X, f i j := by
    rw [hU, ← Finset.sum_product_right', Finset.sum_product']
    rw [hXc] at hXv
    nlinarith
  obtain ⟨Y, hY, hYc, hYv⟩ := select_sum (fun j => ∑ i ∈ X, f i j)
    (d * k) k U hkU hcol
  refine ⟨X, Y, hXc, hYc, by rwa [hXc], ?_, ?_, ?_⟩
  · change d ≤ density edge X Y
    unfold density
    rw [hXc, hYc, ← Finset.sum_product_right'] at *
    apply (le_div_iff₀ (mul_pos hk0 hk0)).2
    nlinarith
  · intro he2 h8
    have hc' : ⌈ε * n⌉₊ < n := by
      have hh : ε * n ≤ ((n - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
        have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith [mul_nonneg (sub_nonneg.mpr he2) hn0.le]
      have := Nat.ceil_le.mpr hh
      omega
    have hf : 1 ≤ ⌊ε ^ 2 * n / 8⌋₊ := Nat.le_floor (by push_cast; linarith)
    rw [hXc, hYc]
    change ⌈ε * n⌉₊ < min n _ ∧ ⌈ε * n⌉₊ < min n _
    exact ⟨lt_min hc' (by omega), lt_min hc' (by omega)⟩
  · intro A hA B hB hAc hBc
    have ha : (A.card : ℝ) ≤ k := by exact_mod_cast (hXc ▸ Finset.card_le_card hA)
    have hb : (B.card : ℝ) ≤ k := by exact_mod_cast (hYc ▸ Finset.card_le_card hB)
    have ha0 : 0 < (A.card : ℝ) := ht0.trans_le hAc
    have hb0 : 0 < (B.card : ℝ) := ht0.trans_le hBc
    have hkap : k ≤ ⌈ε * n⌉₊ + ⌊ε ^ 2 * n / 8⌋₊ := min_le_right _ _
    have hfloor := Nat.floor_le (show 0 ≤ ε ^ 2 * n / 8 by positivity)
    have hda : (k : ℝ) - A.card ≤ ε ^ 2 * n / 8 := by
      have hceil := Nat.ceil_le.mpr hAc
      have hh : k ≤ A.card + ⌊ε ^ 2 * n / 8⌋₊ := hkap.trans (Nat.add_le_add_right hceil _)
      have hh' : (k : ℝ) ≤ A.card + (⌊ε ^ 2 * n / 8⌋₊ : ℝ) := by exact_mod_cast hh
      linarith
    have hdb : (k : ℝ) - B.card ≤ ε ^ 2 * n / 8 := by
      have hceil := Nat.ceil_le.mpr hBc
      have hh : k ≤ B.card + ⌊ε ^ 2 * n / 8⌋₊ := hkap.trans (Nat.add_le_add_right hceil _)
      have hh' : (k : ℝ) ≤ B.card + (⌊ε ^ 2 * n / 8⌋₊ : ℝ) := by exact_mod_cast hh
      linarith
    have hprod : 0 < (A ×ˢ B).card := by
      rw [Finset.card_product]
      exact Nat.mul_pos (by exact_mod_cast ha0) (by exact_mod_cast hb0)
    have hclose := avg_close (fun p : Fin n × Fin n => f p.1 p.2)
      (fun p => by unfold f; split <;> norm_num)
      (Finset.product_subset_product hA hB) hprod
    simp only [Finset.card_product, Nat.cast_mul, hXc, hYc] at hclose
    unfold density
    rw [hXc, hYc]
    apply hclose.trans_lt
    apply (div_lt_iff₀ (mul_pos hk0 hk0)).2
    have hda' : (k : ℝ) - A.card ≤ ε * k / 8 := by
      nlinarith [mul_le_mul_of_nonneg_left hkε he.le]
    have hdb' : (k : ℝ) - B.card ≤ ε * k / 8 := by
      nlinarith [mul_le_mul_of_nonneg_left hkε he.le]
    have h1 := mul_le_mul_of_nonneg_right hda' hk0.le
    have h2 := mul_le_mul_of_nonneg_right hdb' hk0.le
    have h3 := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)
    have h4 := mul_pos he (mul_pos hk0 hk0)
    nlinarith
