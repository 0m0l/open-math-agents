import OMAStatements.S_mo_227924

namespace OMA.S_mo_227924_Proof

open OMA.S_mo_227924

private lemma e_zero (c : ℕ) : e c 0 = 1 := by
  simp [e]

private lemma Kl_zero_zero (c : ℕ) (A : Finset (ZMod c)ˣ) :
    Kl c 0 0 A = (A.card : ℂ) := by
  simp [Kl, e_zero]

private theorem disproof_aux : ¬ (type_of% @OMA.S_mo_227924.main) := by
  rintro ⟨C, hC⟩
  let M : ℕ := max 5 ((Nat.ceil (max C 0) + 2) ^ 2)
  obtain ⟨p, hpM, hp⟩ := Nat.exists_infinite_primes M
  have : Fact p.Prime := ⟨hp⟩
  have hp5 : 5 ≤ p := le_trans (le_max_left _ _) hpM
  have hp1 : 1 ≤ p := by omega
  have hpC : (Nat.ceil (max C 0) + 2) ^ 2 ≤ p := le_trans (le_max_right _ _) hpM
  have hcard : (Finset.univ : Finset (ZMod p)ˣ).card = p - 1 := by
    rw [Finset.card_univ, ZMod.card_units_eq_totient, Nat.totient_prime hp]
  have hsqrt_ge2 : (2 : ℝ) ≤ Real.sqrt (p : ℝ) := by
    have h4 : (2 : ℝ) ^ 2 ≤ (p : ℝ) := by
      have : (4 : ℕ) ≤ p := by omega
      exact_mod_cast this
    exact (Real.le_sqrt (by norm_num) (by positivity)).mpr h4
  have hsqrt_geC : max C 0 + 2 ≤ Real.sqrt (p : ℝ) := by
    have h1 : (Nat.ceil (max C 0) + 2 : ℝ) ≤ Real.sqrt (p : ℝ) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      exact_mod_cast hpC
    have h2 : max C 0 ≤ (Nat.ceil (max C 0) : ℝ) := Nat.le_ceil (max C 0)
    linarith
  have hp_sq : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) :=
    Real.mul_self_sqrt (by positivity)
  have hcard_ge_sqrt : Real.sqrt (p : ℝ) ≤ ((Finset.univ : Finset (ZMod p)ˣ).card : ℝ) := by
    rw [hcard]
    have hsub : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hp1
    rw [hsub]
    nlinarith
  have hsym : ∃ K : ZMod p, ∀ x ∈ (Finset.univ : Finset (ZMod p)ˣ),
      IsUnit (K - (x : ZMod p)) → ∃ q ∈ (Finset.univ : Finset (ZMod p)ˣ),
        (q : ZMod p) = K - (x : ZMod p) := by
    refine ⟨0, fun x _ hx => ⟨hx.unit, Finset.mem_univ _, hx.unit_spec⟩⟩
  have hbound := hC p hp1 0 0 Finset.univ hsym hcard_ge_sqrt
  rw [Kl_zero_zero, Complex.norm_natCast, hcard] at hbound
  have hsub : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hp1
  rw [hsub] at hbound
  have hC_le : C ≤ max C 0 := le_max_left _ _
  have hpos : (0 : ℝ) ≤ Real.sqrt (p : ℝ) := Real.sqrt_nonneg _
  nlinarith

end OMA.S_mo_227924_Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_227924.main) :=
  OMA.S_mo_227924_Proof.disproof_aux
