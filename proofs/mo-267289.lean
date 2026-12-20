import OMAStatements.S_mo_267289
import Mathlib

open FirstOrder Language Filter
open OMA.S_mo_267289

theorem OMA.solution : type_of% @OMA.S_mo_267289.main := by
  intro L V M N _ _ _ len s hs b d hb bound overhead hT
  classical
  have hwrap_inj : Function.Injective (wrap : L.Formula V → L.Formula V) := by
    intro p q h
    simp only [wrap, BoundedFormula.imp.injEq, and_true] at h
    exact h.2
  have hnot : ∀ p : L.Formula V, ¬ (∀ v : V → M, (wrap p).Realize v) := by
    intro p h
    have := h (fun _ => Classical.arbitrary M)
    simp [wrap, Formula.Realize] at this
    exact this (fun h => False.elim h)
  have hsubc : ∀ n, common M N (s n) ⊆ s n := fun n => Finset.filter_subset _ _
  have hkey : ∀ n, (s n).card + (common M N (s (n + d))).card ≤ (s (n + d)).card := by
    intro n
    have hsub : (s n).image wrap ⊆ s (n + d) \ common M N (s (n + d)) := by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
      rw [Finset.mem_sdiff]
      constructor
      · rw [hs]
        have := (hs n p).1 hp
        have := overhead p
        omega
      · intro hc
        unfold common at hc
        rw [Finset.mem_filter] at hc
        exact hnot p hc.2.1
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hwrap_inj, Finset.card_sdiff_of_subset (hsubc _)] at h1
    have := Finset.card_le_card (hsubc (n + d))
    omega
  set q : ℕ := 2 * b ^ d with hq
  have hbd : 0 < b ^ d := pow_pos hb d
  have hq2 : 2 ≤ q := by rw [hq]; omega
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq2
  have hlt : (1 : ℝ) - 1 / q < 1 := by
    have : (0 : ℝ) < 1 / q := by positivity
    linarith
  have hev := hT.eventually (lt_mem_nhds hlt)
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.1 hev
  have hpos : ∀ n ≥ N0, 0 < (s n).card := by
    intro n hn
    have hr := hN0 n hn
    rcases Nat.eq_zero_or_pos (s n).card with h0 | h0
    · rw [h0] at hr
      simp only [Nat.cast_zero, div_zero] at hr
      have : (1 : ℝ) / q ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      linarith
    · exact h0
  have hstep : ∀ n ≥ N0, q * (s n).card ≤ (s (n + d)).card := by
    intro n hn
    have hr := hN0 (n + d) (by omega)
    have hk := hkey n
    have ha : (0 : ℝ) < (s (n + d)).card := by exact_mod_cast hpos (n + d) (by omega)
    rw [lt_div_iff₀ ha] at hr
    have hk' : ((s n).card : ℝ) + (common M N (s (n + d))).card ≤ (s (n + d)).card := by
      exact_mod_cast hk
    have hq0 : (0 : ℝ) < q := by linarith
    have h3 : ((s (n + d)).card : ℝ) - (common M N (s (n + d))).card <
        (s (n + d)).card / q := by
      have : (1 - 1 / (q : ℝ)) * (s (n + d)).card =
          (s (n + d)).card - (s (n + d)).card / q := by ring
      linarith
    rw [lt_div_iff₀ hq0] at h3
    have h4 : ((q * (s n).card : ℕ) : ℝ) < (s (n + d)).card := by
      push_cast
      nlinarith
    exact_mod_cast h4.le
  have hgrow : ∀ t : ℕ, q ^ t ≤ (s (N0 + t * d)).card := by
    intro t
    induction t with
    | zero => simpa using hpos N0 le_rfl
    | succ t ih =>
      have := hstep (N0 + t * d) (by omega)
      rw [show N0 + (t + 1) * d = N0 + t * d + d by ring, pow_succ]
      calc q ^ t * q = q * q ^ t := by ring
        _ ≤ q * (s (N0 + t * d)).card := Nat.mul_le_mul_left _ ih
        _ ≤ _ := this
  set t : ℕ := b ^ (N0 + 1) with ht
  have h1 := le_trans (hgrow t) (bound (N0 + t * d))
  have h2 : b ^ (N0 + t * d + 1) = b ^ (N0 + 1) * (b ^ d) ^ t := by
    rw [← pow_mul, ← pow_add]; congr 1; ring
  rw [h2, hq, mul_pow] at h1
  have h3 : 2 ^ t ≤ b ^ (N0 + 1) :=
    Nat.le_of_mul_le_mul_right h1 (pow_pos hbd t)
  have h4 := Nat.lt_two_pow_self (n := t)
  omega
