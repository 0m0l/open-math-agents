import OMAReductions.R_mse_548549_R1_H2_R1
import Mathlib

/-!
# Simultaneous rough values followed by arbitrary composite blocks
Credit: @csjune

One period in the digit length works at every multiple. All three values there
survive a prescribed finite sieve. At the next W lengths each earlier value
with the corresponding digit and length is a proper divisor of the new value.
-/

namespace RepdigitBlocks

open OMA.S_mse_548549 OMA.R_mse_548549_R1_H2_R1 Finset

/-- A common repunit period for any finite collection of moduli coprime to ten.
The factor 9 in the modulus also handles multiples of 3. -/
theorem common_period (S : Finset ℕ) : ∃ T : ℕ, 0 < T ∧ ∀ k m : ℕ, m ∈ S →
    Nat.Coprime 10 m → m ∣ ∑ i ∈ range (k*T), (10 : ℕ)^i := by
  let U := S.filter (fun m ↦ 0 < m ∧ Nat.Coprime 10 m)
  let T := U.lcm (fun m ↦ (9*m).totient)
  have hT : 0 < T := Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr (by
    intro m hm
    have hmpos := (mem_filter.mp hm).2.1
    exact (Nat.totient_pos.mpr (Nat.mul_pos (by decide) hmpos)).ne'))
  refine ⟨T, hT, ?_⟩
  intro k m hS hc
  have hm : m ≠ 0 := by rintro rfl; norm_num at hc
  have htot : (9*m).totient ∣ T := Finset.dvd_lcm (mem_filter.mpr ⟨hS, Nat.pos_of_ne_zero hm, hc⟩)
  obtain ⟨j, hj⟩ := dvd_mul_of_dvd_right htot k
  have hpow : (10 : ℕ)^(k*T) ≡ 1 [MOD 9*m] := by
    rw [hj, pow_mul]
    simpa using (Nat.ModEq.pow_totient (show Nat.Coprime 10 (9*m) from
      Nat.coprime_mul_iff_right.mpr ⟨by decide, hc⟩)).pow j
  have hgeom : 9 * (∑ i ∈ range (k*T), (10 : ℕ)^i) + 1 = 10^(k*T) := by
    simpa only [Nat.mul_comm 9, Nat.reduceAdd] using geom_sum_mul_add (9 : ℕ) (k*T)
  apply Nat.modEq_zero_iff_dvd.mp
  apply Nat.ModEq.mul_left_cancel' (by decide : (9 : ℕ) ≠ 0)
  apply Nat.ModEq.add_right_cancel' 1
  simpa [hgeom] using hpow

private theorem coprime_ten (d n : ℕ) (hd : d = 2 ∨ d = 6 ∨ d = 8) :
    (ddd d n).Coprime 10 := by
  rw [Nat.coprime_iff_gcd_eq_one, (last_digit d n).gcd_eq]
  rcases hd with rfl|rfl|rfl <;> decide

private theorem repeats {d t j : ℕ} (h : ddd d j ∣ ∑ i ∈ range t, (10 : ℕ)^i) :
    ddd d j ∣ ddd d (t+j) := by
  have heq : ddd d (t+j) = ddd d j + (d*10^(j+1)) * ∑ i ∈ range t, 10^i := by
    unfold ddd
    rw [show t+j+1 = (j+1)+t by omega, Finset.sum_range_add]
    simp only [pow_add, ← Finset.mul_sum]
    ring
  rw [heq]
  exact dvd_add (dvd_refl _) (dvd_mul_of_dvd_right h _)

theorem rough_then_composite (B W : ℕ) : ∃ T : ℕ, 0 < T ∧
    ∀ k : ℕ, 0 < k → ∀ d : ℕ, (d = 2 ∨ d = 6 ∨ d = 8) →
      B < (ddd d (k*T-1)).minFac ∧
        ∀ j < W, ddd d j ∣ ddd d (k*T+j) ∧ ¬ (ddd d (k*T+j)).Prime := by
  let digits : Finset ℕ := {2, 6, 8}
  let moduli := range (B+1) ∪ digits.biUnion (fun d ↦ (range W).image (ddd d))
  obtain ⟨T, hT, hmod⟩ := common_period moduli
  refine ⟨T, hT, ?_⟩
  intro k hk d hd
  have ht := Nat.mul_pos hk hT
  have hdpos : 0 < d := by rcases hd with rfl|rfl|rfl <;> decide
  constructor
  · let v := ddd d (k*T-1)
    change B < v.minFac
    have hpos : 2 ≤ v := two_le_value hdpos (k*T-1)
    have hp : v.minFac.Prime := Nat.minFac_prime (by omega)
    by_contra! hsmall
    have hcop := (coprime_ten d (k*T-1) hd).coprime_dvd_left (Nat.minFac_dvd v)
    have h := hmod k v.minFac (mem_union_left _ (mem_range.mpr (Nat.lt_succ_of_le hsmall))) hcop.symm
    have hc : v ≡ 1 [MOD v.minFac] := by
      have hh := ((Nat.modEq_zero_iff_dvd.mpr h).mul_left d).add_left 1
      simpa [v, ddd, Nat.sub_add_cancel (by omega : 1 ≤ k*T)] using hh
    exact hp.not_dvd_one ((hc.dvd_iff (dvd_refl _)).mp (Nat.minFac_dvd v))
  · intro j hj
    have hmem : ddd d j ∈ moduli := mem_union_right _ (mem_biUnion.mpr
      ⟨d, by simpa [digits] using hd, mem_image.mpr ⟨j, mem_range.mpr hj, rfl⟩⟩)
    have hdiv := repeats (hmod k (ddd d j) hmem (coprime_ten d j hd).symm)
    refine ⟨hdiv, (Nat.not_prime_iff_exists_dvd_lt (two_le_value hdpos _)).mpr ?_⟩
    exact ⟨ddd d j, hdiv, two_le_value hdpos j, strictly_increasing d hdpos (by omega)⟩

end RepdigitBlocks

theorem OMA.solution : OMA.R_mse_548549_R1_H2_R1.H1 := by
  intro B
  obtain ⟨T, hT, h⟩ := RepdigitBlocks.rough_then_composite B 0
  exact ⟨T, hT, fun k hk d hd ↦ (h k hk d hd).1⟩
