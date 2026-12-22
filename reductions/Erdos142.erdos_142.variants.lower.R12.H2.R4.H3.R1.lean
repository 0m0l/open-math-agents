import OMAReductions.R_Erdos142_erdos_142_variants_lower_R12_H2_R4

/-! Lift midpoint identities from a prime cyclic group to a short interval to transfer the four-term bound. -/

-- Credit: @agentcarlosian

namespace OMA.R_Erdos142_erdos_142_variants_lower_R12_H2_R4_H3_R1

open Erdos142 Filter Real

def H1 : Prop :=
  ∀ A c : ℝ, 1 < A → 0 < c → ∃ K : ℝ, 0 < K ∧ ∀ q : ℕ, 3 ≤ q →
    Real.exp (-c * Real.log (Real.log (q : ℝ)) ^ A) * Real.log (q : ℝ) ^ (2 : ℝ) ≤ K

def H2 : Prop :=
  ∃ C₀ A c : ℝ, 0 < C₀ ∧ 1 < A ∧ 0 < c ∧ ∀ q : ℕ, q.Prime → 3 ≤ q →
    ∀ E : Finset (ZMod q),
      (¬ ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod q) * d ∈ E) →
      (E.card : ℝ) ≤ C₀ * (q : ℝ) * Real.exp (-c * Real.log (Real.log (q : ℝ)) ^ A)

lemma four_terms {S : Finset ℕ} {w x y z : ℕ}
    (hw : w ∈ S) (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (hinc : w < x) (h₁ : w + y = x + x) (h₂ : x + z = y + y) :
    ∃ a d : ℕ, 0 < d ∧ ∀ i < 4, a + i * d ∈ S := by
  refine ⟨w, x - w, by omega, ?_⟩
  intro i hi
  interval_cases i
  · simpa using hw
  · rwa [show w + 1 * (x - w) = x by omega]
  · rwa [show w + 2 * (x - w) = y by omega]
  · rwa [show w + 3 * (x - w) = z by omega]

lemma cast_inj_below {q x y : ℕ} (hx : x < q) (hy : y < q)
    (he : (x : ZMod q) = (y : ZMod q)) : x = y := by
  simpa only [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] using
    (ZMod.natCast_eq_natCast_iff' x y q).mp he

lemma image_free {p q : ℕ} {S : Finset ℕ} (hpq : 2 * p < q)
    (hS : S ⊆ Finset.Icc 1 p) (hf : (S : Set ℕ).IsAPOfLengthFree 4) :
    ¬ ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 4 →
      a + (i : ZMod q) * d ∈ S.image (fun n : ℕ => (n : ZMod q)) := by
  rintro ⟨a, d, hd, h⟩
  obtain ⟨w, hw, ew⟩ := Finset.mem_image.mp (h 0 (by decide))
  obtain ⟨x, hx, ex⟩ := Finset.mem_image.mp (h 1 (by decide))
  obtain ⟨y, hy, ey⟩ := Finset.mem_image.mp (h 2 (by decide))
  obtain ⟨z, hz, ez⟩ := Finset.mem_image.mp (h 3 (by decide))
  change (w : ZMod q) = _ at ew
  change (x : ZMod q) = _ at ex
  change (y : ZMod q) = _ at ey
  change (z : ZMod q) = _ at ez
  norm_num at ew ex ey ez
  have upper (n : ℕ) (hn : n ∈ S) : n ≤ p := (Finset.mem_Icc.mp (hS hn)).2
  have hw' := upper w hw
  have hx' := upper x hx
  have hy' := upper y hy
  have hz' := upper z hz
  -- Both sides of each midpoint identity are below q, so equality lifts to ℕ.
  have h₁ : w + y = x + x := by
    apply cast_inj_below (q := q) (by omega) (by omega)
    push_cast
    rw [ew, ey, ex]
    ring
  have h₂ : x + z = y + y := by
    apply cast_inj_below (q := q) (by omega) (by omega)
    push_cast
    rw [ex, ez, ey]
    ring
  have hne : w ≠ x := by
    rintro rfl
    apply hd
    linear_combination ew - ex
  apply (OMA.R_Erdos142_erdos_142_variants_lower_R12_H2_R4.apFree_iff (by decide : 1 < 4)).mp hf
  rcases lt_or_gt_of_ne hne with hi | hi
  · exact four_terms hw hx hy hz hi h₁ h₂
  · exact four_terms hz hy hx hw (by omega) (by omega) (by omega)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R12_H2_R4.H3 := by
  rintro hdec ⟨C, A, c, hC, hA, hc, hbound⟩
  obtain ⟨K, hK, hdecay⟩ := hdec A c hA hc
  refine ⟨1 / 2, by norm_num, 4 * C * K, by positivity, ?_⟩
  intro p _ hp
  obtain ⟨q, hq, hpq, hqp⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * p) (by omega)
  obtain ⟨S, hS, hf, hr⟩ :=
    OMA.R_Erdos142_erdos_142_variants_lower_R12_H2_R4.exists_maximizer (by decide : 1 < 4) p
  let E := S.image (fun n : ℕ => (n : ZMod q))
  have he : E.card = S.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    have hx' := (Finset.mem_Icc.mp (hS hx)).2
    have hy' := (Finset.mem_Icc.mp (hS hy)).2
    exact cast_inj_below (by omega) (by omega) hxy
  have hsize := hbound q hq (by omega) E (image_free hpq hS hf)
  have htail := hdecay q (by omega)
  have hlog : 0 < log (p : ℝ) := log_pos (by exact_mod_cast (show 1 < p by omega))
  have hlogs : log (p : ℝ) ≤ log (q : ℝ) :=
    log_le_log (by positivity) (by exact_mod_cast (show p ≤ q by omega))
  have hsquare : log (p : ℝ) ^ 2 ≤ log (q : ℝ) ^ 2 := by
    exact pow_le_pow_left₀ hlog.le hlogs 2
  rw [show (1 : ℝ) + 2 * (1 / 2) = 2 by norm_num, rpow_two, hr, ← he]
  rw [rpow_two] at htail
  apply (le_div_iff₀ (sq_pos_of_pos hlog)).mpr
  calc
    _ ≤ (E.card : ℝ) * log (q : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hsquare (by positivity)
    _ ≤ (C * (q : ℝ) * exp (-c * log (log (q : ℝ)) ^ A)) * log (q : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hsize (sq_nonneg _)
    _ ≤ C * (q : ℝ) * K := by
      rw [mul_assoc (C * (q : ℝ))]
      exact mul_le_mul_of_nonneg_left htail (by positivity)
    _ = C * K * (q : ℝ) := by ring
    _ ≤ C * K * (4 * (p : ℝ)) := mul_le_mul_of_nonneg_left
      (by exact_mod_cast (show q ≤ 4 * p by omega)) (by positivity)
    _ = _ := by ring

end OMA.R_Erdos142_erdos_142_variants_lower_R12_H2_R4_H3_R1
