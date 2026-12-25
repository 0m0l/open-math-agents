import OMAStatements.S_mo_356217
import Mathlib

open OMA.S_mo_356217

theorem OMA.solution : type_of% @OMA.S_mo_356217.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n Ln t s hn
    have heq : blowupPair n Ln t s = Ln - t * s ^ (n - 1) := by
      unfold blowupPair
      rw [mul_assoc, show (-s) ^ (n - 1) * (-1 : ℝ) ^ (n - 1) = ((-s) * (-1)) ^ (n - 1) from (mul_pow _ _ _).symm]
      simp [sub_eq_add_neg]
    exact ⟨heq, by rw [heq]; constructor <;> intro h <;> linarith⟩
  · intro n Ln B A hn hLn hBne hAne hBnn hAnn hBbd hle
    have hstep1 : ∀ s ∈ A, sSup B * s ^ (n - 1) ≤ Ln := by
      intro s hs
      have hspow : 0 ≤ s ^ (n - 1) := pow_nonneg (hAnn s hs) _
      by_cases hsz : s ^ (n - 1) = 0
      · rw [hsz, mul_zero]; exact le_of_lt hLn
      · have hpos : 0 < s ^ (n - 1) := lt_of_le_of_ne hspow (Ne.symm hsz)
        have hsup : sSup B ≤ Ln / s ^ (n - 1) := by
          refine csSup_le hBne fun t ht => ?_
          exact (le_div_iff₀ hpos).mpr (hle t ht s hs)
        exact (le_div_iff₀ hpos).mp hsup
    have hsig_nn : 0 ≤ sSup B := by
      obtain ⟨t, ht⟩ := hBne
      exact le_trans (hBnn t ht) (le_csSup hBbd ht)
    have hmain : sSup B * (sSup A) ^ (n - 1) ≤ Ln := by
      by_cases hA_bd : BddAbove A
      · by_cases hsz : sSup B = 0
        · rw [hsz, zero_mul]; exact le_of_lt hLn
        · have hpos : 0 < sSup B := lt_of_le_of_ne hsig_nn (Ne.symm hsz)
          have hpow_le : ∀ s ∈ A, s ^ (n - 1) ≤ Ln / sSup B := fun s hs => by
            have := hstep1 s hs
            exact (le_div_iff₀' hpos).mpr this
          have hAsup_le : (sSup A) ^ (n - 1) ≤ Ln / sSup B := by
            by_cases hn1 : n = 1
            · subst hn1; simp only [Nat.sub_self, pow_zero]
              obtain ⟨s, hs⟩ := hAne
              simpa using hpow_le s hs
            · have hpos_exp : 0 < n - 1 := by omega
              have hroot_le : ∀ s ∈ A, s ≤ (Ln / sSup B) ^ ((n - 1 : ℕ) : ℝ)⁻¹ := by
                intro s hs
                have hrhs_nn : 0 ≤ Ln / sSup B := le_trans (pow_nonneg (hAnn s hs) _) (hpow_le s hs)
                have h1 := Real.rpow_le_rpow (pow_nonneg (hAnn s hs) _) (hpow_le s hs)
                  (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) (n - 1)))
                rw [← Real.rpow_natCast s (n - 1), ← Real.rpow_mul (hAnn s hs),
                  mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hpos_exp.ne'), Real.rpow_one] at h1
                exact h1
              have hAsup_nn : 0 ≤ sSup A := by
                obtain ⟨s, hs⟩ := hAne
                exact le_trans (hAnn s hs) (le_csSup hA_bd hs)
              have hsub := csSup_le hAne hroot_le
              have hrhs_nn : 0 ≤ Ln / sSup B := div_nonneg (le_of_lt hLn) hsig_nn
              have h2 := Real.rpow_le_rpow hAsup_nn hsub (Nat.cast_nonneg (α := ℝ) (n - 1))
              rw [← Real.rpow_mul hrhs_nn, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hpos_exp.ne'),
                Real.rpow_one, Real.rpow_natCast] at h2
              exact h2
          exact (le_div_iff₀' hpos).mp hAsup_le
      · rw [Real.sSup_of_not_bddAbove hA_bd]
        by_cases hn1 : n = 1
        · subst hn1; simp only [Nat.sub_self, pow_zero, mul_one]
          obtain ⟨s, hs⟩ := hAne
          simpa using hstep1 s hs
        · simp [zero_pow (by omega : n - 1 ≠ 0), le_of_lt hLn]
    refine ⟨hmain, fun hsub hAbd => ?_⟩
    have hAle : sSup A ≤ sSup B := csSup_le_csSup hBbd hAne hsub
    have hAsup_nn : 0 ≤ sSup A := by
      obtain ⟨s, hs⟩ := hAne; exact le_trans (hAnn s hs) (le_csSup hAbd hs)
    calc (sSup A) ^ n = sSup A * (sSup A) ^ (n - 1) := by
          rw [← pow_succ', show n - 1 + 1 = n by omega]
      _ ≤ sSup B * (sSup A) ^ (n - 1) := mul_le_mul_of_nonneg_right hAle (pow_nonneg hAsup_nn _)
      _ ≤ Ln := hmain
  · intro X _ n Ln sig eps hn hsignn hepsnn hle hsig_bd heps_bd hprod
    have heps_inf_nn : 0 ≤ sInf (Set.range eps) :=
      le_csInf (Set.range_nonempty eps) fun _ ⟨x, hx⟩ => hx ▸ hepsnn x
    have hprod_inf : ∀ x : X, sig x * (sInf (Set.range eps)) ^ (n - 1) ≤ Ln := fun x => by
      have he : sInf (Set.range eps) ≤ eps x := csInf_le heps_bd ⟨x, rfl⟩
      calc sig x * (sInf (Set.range eps)) ^ (n - 1)
          ≤ sig x * (eps x) ^ (n - 1) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ heps_inf_nn he _) (hsignn x)
        _ ≤ Ln := hprod x
    have hglobal : sSup (Set.range sig) * (sInf (Set.range eps)) ^ (n - 1) ≤ Ln := by
      by_cases hz : (sInf (Set.range eps)) ^ (n - 1) = 0
      · rw [hz, mul_zero]
        obtain ⟨x⟩ := ‹Nonempty X›
        exact le_trans (mul_nonneg (hsignn x) (pow_nonneg (hepsnn x) _)) (hprod x)
      · have hpos : 0 < (sInf (Set.range eps)) ^ (n - 1) :=
          lt_of_le_of_ne (pow_nonneg heps_inf_nn _) (Ne.symm hz)
        exact (le_div_iff₀ hpos).mp (csSup_le (Set.range_nonempty sig) fun _ ⟨x, hx⟩ => by
          rw [← hx]; exact (le_div_iff₀ hpos).mpr (hprod_inf x))
    have heps_le_sig : sInf (Set.range eps) ≤ sSup (Set.range sig) := by
      obtain ⟨x⟩ := ‹Nonempty X›
      calc sInf (Set.range eps) ≤ eps x := csInf_le heps_bd ⟨x, rfl⟩
        _ ≤ sig x := hle x
        _ ≤ sSup (Set.range sig) := le_csSup hsig_bd ⟨x, rfl⟩
    refine ⟨hglobal, ?_, fun c hc hcle => ?_⟩
    · calc (sInf (Set.range eps)) ^ n
          = sInf (Set.range eps) * (sInf (Set.range eps)) ^ (n - 1) := by
            rw [← pow_succ', show n - 1 + 1 = n by omega]
        _ ≤ sSup (Set.range sig) * (sInf (Set.range eps)) ^ (n - 1) :=
            mul_le_mul_of_nonneg_right heps_le_sig (pow_nonneg heps_inf_nn _)
        _ ≤ Ln := hglobal
    · have hsig_nn : 0 ≤ sSup (Set.range sig) := by
        obtain ⟨x⟩ := ‹Nonempty X›; exact le_trans (hsignn x) (le_csSup hsig_bd ⟨x, rfl⟩)
      have hcpos : 0 < c ^ (n - 1) := pow_pos hc _
      have hmul : sSup (Set.range sig) * c ^ (n - 1) ≤ Ln :=
        le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_of_lt hc) hcle _) hsig_nn) hglobal
      exact (le_div_iff₀ hcpos).mpr hmul
  · intro n _; simp
  · intro r
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [delPezzoPair, antiCan]
    · intro hr; simp [delPezzoPair, antiCan]; omega
    · intro i; simp [delPezzoPair, antiCan, excDiv]
    · intro i; simp [delPezzoPair, antiCan]
    · intro i j hij
      simp only [delPezzoPair, antiCan, mul_one, mul_ite, mul_neg, mul_zero]
      have hsum : ∑ k : Fin r, (if k = i ∨ k = j then (1 : ℤ) else 0) = 2 := by
        have : (Finset.univ.filter fun k : Fin r => k = i ∨ k = j) = {i, j} := by
          ext k; simp
        rw [Finset.sum_boole, this, Finset.card_pair hij]; norm_num
      have hneg' : ∑ k : Fin r, (if k = i ∨ k = j then -(-1 : ℤ) else 0) = 2 := by
        simpa using hsum
      rw [hneg']; norm_num
  · refine ⟨by simp [delPezzoPair, antiCan], by simp [delPezzoPair, antiCan],
      fun s h1 h2 => by linarith⟩
