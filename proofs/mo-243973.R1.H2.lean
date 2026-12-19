import OMAReductions.R_mo_243973_R1
import Mathlib

/-!
The rationals with denominator prime to `p` form the local ring `ℤ_(p)`.

* Valuation subring: if `p ∣ den x` then `p ∤ num x` (lowest terms), and the denominator of
  `x⁻¹ = den x / num x` divides `num x`, so `x⁻¹` lies in the subring.
* Residue map: compose the inclusion into the `p`-adic integers `ℤ_[p]`
  (`Padic.norm_rat_le_one`) with `PadicInt.toZMod`. It is surjective on the natural numbers.
  An element whose numerator is prime to `p` is a unit; an element whose numerator is
  divisible by `p` is `p` times an element of the subring, so it maps to `0`.
* Dimension one: the kernel of the residue map is a nonzero prime ideal. A nonzero prime
  ideal `P` contains the numerator of any of its nonzero elements, hence `p ^ k * m` with `m`
  prime to `p` a unit, hence `p`, hence every multiple of `p`; units are not in `P`.
  So `P` equals the kernel.
-/

namespace OMA.Mo243973Aux

open OMA.S_mo_243973

theorem mem_padicSubring {p : ℕ} [Fact p.Prime] (x : ℚ) :
    x ∈ padicSubring p ↔ ¬ p ∣ x.den :=
  Iff.rfl

theorem den_div_dvd (a b : ℤ) : ((((a : ℚ) / b).den : ℕ) : ℤ) ∣ b := by
  rw [← Rat.divInt_eq_div]
  exact Rat.den_dvd a b

/-- If `p` does not divide the numerator, the inverse lies in the subring. -/
theorem inv_mem_padic {p : ℕ} [Fact p.Prime] {x : ℚ} (h : ¬ (p : ℤ) ∣ x.num) :
    x⁻¹ ∈ padicSubring p := by
  rw [mem_padicSubring]
  intro hd
  have hx : x⁻¹ = ((x.den : ℤ) : ℚ) / (x.num : ℚ) := by
    rw [Int.cast_natCast, ← inv_div, Rat.num_div_den]
  have h1 : ((x⁻¹.den : ℕ) : ℤ) ∣ x.num := by
    rw [hx]
    exact den_div_dvd _ _
  exact h (dvd_trans (Int.natCast_dvd_natCast.mpr hd) h1)

/-- If `p` divides the numerator of an element of the subring, dividing by `p` stays inside. -/
theorem div_mem {p : ℕ} [Fact p.Prime] {x : ℚ} (hx : x ∈ padicSubring p)
    (h : (p : ℤ) ∣ x.num) : x / p ∈ padicSubring p := by
  obtain ⟨c, hc⟩ := h
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hd0 : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  have hxe : x / p = (c : ℚ) / ((x.den : ℤ) : ℚ) := by
    rw [Int.cast_natCast]
    conv_lhs => rw [← Rat.num_div_den x, hc]
    rw [div_div, div_eq_div_iff (mul_ne_zero hd0 hp0) hd0]
    push_cast
    ring
  rw [mem_padicSubring] at hx ⊢
  intro hd
  have h1 : (((x / p).den : ℕ) : ℤ) ∣ (x.den : ℤ) := by
    rw [hxe]
    exact den_div_dvd _ _
  exact hx (Int.natCast_dvd_natCast.mp (dvd_trans (Int.natCast_dvd_natCast.mpr hd) h1))

/-- An element whose numerator is prime to `p` is a unit of the subring. -/
theorem isUnit_of_not_dvd {p : ℕ} [Fact p.Prime] (y : padicSubring p)
    (h : ¬ (p : ℤ) ∣ (y : ℚ).num) : IsUnit y := by
  have hy0 : (y : ℚ) ≠ 0 := by
    intro h0
    apply h
    rw [h0, Rat.num_zero]
    exact dvd_zero _
  exact isUnit_iff_exists_inv.mpr
    ⟨⟨(y : ℚ)⁻¹, inv_mem_padic h⟩, Subtype.ext (mul_inv_cancel₀ hy0)⟩

/-- The inclusion of the subring into the `p`-adic integers. -/
noncomputable def toZp (p : ℕ) [Fact p.Prime] : padicSubring p →+* ℤ_[p] where
  toFun x := ⟨((x : ℚ) : ℚ_[p]), Padic.norm_rat_le_one ((mem_padicSubring _).mp x.2)⟩
  map_one' := by apply PadicInt.ext; simp
  map_mul' x y := by
    apply PadicInt.ext
    simp
    rfl
  map_zero' := by apply PadicInt.ext; simp
  map_add' x y := by
    apply PadicInt.ext
    simp
    rfl

end OMA.Mo243973Aux

open OMA.S_mo_243973 OMA.Mo243973Aux in
theorem OMA.solution : OMA.R_mo_243973_R1.H2 := by
  intro p _
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  obtain ⟨π₀, hπ₀⟩ : ∃ π₀ : padicSubring p →+* ZMod p, π₀ = PadicInt.toZMod.comp (toZp p) :=
    ⟨_, rfl⟩
  have hpV : ((p : padicSubring p) : ℚ) = (p : ℚ) := by simp
  have hπp : π₀ (p : padicSubring p) = 0 := by
    rw [map_natCast, ZMod.natCast_self]
  -- Multiples of `p` map to zero.
  have hdvd0 : ∀ y : padicSubring p, (p : ℤ) ∣ (y : ℚ).num → π₀ y = 0 := by
    intro y hy
    have hy' : y = (p : padicSubring p) * ⟨(y : ℚ) / p, div_mem y.2 hy⟩ := by
      apply Subtype.ext
      simp only [Subring.coe_mul, hpV]
      rw [mul_comm]
      exact (div_mul_cancel₀ _ hp0).symm
    rw [hy', map_mul, hπp, zero_mul]
  have hunit : ∀ y : padicSubring p, π₀ y ≠ 0 → IsUnit y := by
    intro y hy
    by_cases hd : (p : ℤ) ∣ (y : ℚ).num
    · exact absurd (hdvd0 y hd) hy
    · exact isUnit_of_not_dvd y hd
  have hres : IsResidueMap (padicSubring p) π₀ := by
    unfold IsResidueMap
    refine ⟨fun z => ⟨(z.val : padicSubring p), ?_⟩, fun x => ⟨fun h hu => ?_, fun hnu => ?_⟩⟩
    · rw [map_natCast, ZMod.natCast_zmod_val]
    · exact (hu.map π₀).ne_zero h
    · by_contra h
      exact hnu (hunit x h)
  refine ⟨?_, ?_, π₀, hres⟩
  · -- every rational or its inverse lies in the subring
    unfold IsValSubring
    intro x
    by_cases h : p ∣ x.den
    · right
      apply inv_mem_padic
      intro hnum
      have h1 : p ∣ x.num.natAbs := Int.ofNat_dvd_left.mp hnum
      have h2 := Nat.dvd_gcd h1 h
      rw [Nat.Coprime.gcd_eq_one x.reduced] at h2
      exact hp.not_dvd_one h2
    · left
      exact h
  · -- the prime ideals are `⊥` and the kernel of the residue map
    unfold HasDim1
    refine ⟨RingHom.ker π₀, RingHom.ker_isPrime π₀, ?_, ?_⟩
    · rw [bot_lt_iff_ne_bot]
      intro hbot
      have hmem : (p : padicSubring p) ∈ RingHom.ker π₀ := RingHom.mem_ker.mpr hπp
      rw [hbot, Ideal.mem_bot] at hmem
      have h0 : ((p : padicSubring p) : ℚ) = 0 := by
        rw [hmem]
        rfl
      rw [hpV] at h0
      exact hp0 h0
    · intro P hP
      by_cases hbot : P = ⊥
      · exact Or.inl hbot
      right
      -- `p` lies in every nonzero prime ideal.
      have hpP : (p : padicSubring p) ∈ P := by
        obtain ⟨x, hxP, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
        have hxq : (x : ℚ) ≠ 0 := fun h => hx0 (Subtype.ext h)
        have hnum : (x : ℚ).num ≠ 0 := Rat.num_ne_zero.mpr hxq
        have hintP : (((x : ℚ).num : ℤ) : padicSubring p) ∈ P := by
          have hcast : (((x : ℚ).num : ℤ) : padicSubring p) =
              (((x : ℚ).den : ℕ) : padicSubring p) * x := by
            apply Subtype.ext
            simp only [Subring.coe_mul, SubringClass.coe_intCast, SubringClass.coe_natCast]
            rw [mul_comm]
            exact (Rat.mul_den_eq_num _).symm
          rw [hcast]
          exact P.mul_mem_left _ hxP
        have habsP : (((x : ℚ).num.natAbs : ℕ) : padicSubring p) ∈ P := by
          have hcast : (((x : ℚ).num.natAbs : ℕ) : padicSubring p) =
              ((((x : ℚ).num.natAbs : ℕ) : ℤ) : padicSubring p) :=
            (Int.cast_natCast _).symm
          rw [hcast]
          rcases Int.natAbs_eq (x : ℚ).num with h | h
          · rw [← h]
            exact hintP
          · have h' : (((x : ℚ).num.natAbs : ℕ) : ℤ) = -(x : ℚ).num := by omega
            rw [h', Int.cast_neg]
            exact P.neg_mem hintP
        obtain ⟨k, m, hm, hkm⟩ := Nat.exists_eq_pow_mul_and_not_dvd
          (Int.natAbs_ne_zero.mpr hnum) p hp.one_lt.ne'
        have hmu : IsUnit (m : padicSubring p) := by
          apply isUnit_of_not_dvd
          intro hd
          apply hm
          have hcm : ((m : padicSubring p) : ℚ) = (m : ℚ) := by simp
          rw [hcm, Rat.num_natCast] at hd
          exact Int.natCast_dvd_natCast.mp hd
        have hpk : (p : padicSubring p) ^ k * (m : padicSubring p) ∈ P := by
          have he : (p : padicSubring p) ^ k * (m : padicSubring p) =
              (((x : ℚ).num.natAbs : ℕ) : padicSubring p) := by
            rw [hkm]
            push_cast
            ring
          rw [he]
          exact habsP
        exact hP.mem_of_pow_mem k ((Ideal.mul_unit_mem_iff_mem P hmu).mp hpk)
      apply le_antisymm
      · intro x hx
        rw [RingHom.mem_ker]
        by_contra h
        exact hP.ne_top (Ideal.eq_top_of_isUnit_mem P hx (hunit x h))
      · intro y hy
        rw [RingHom.mem_ker] at hy
        have hd : (p : ℤ) ∣ (y : ℚ).num := by
          by_contra hd
          exact ((isUnit_of_not_dvd y hd).map π₀).ne_zero hy
        have hy' : y = (p : padicSubring p) * ⟨(y : ℚ) / p, div_mem y.2 hd⟩ := by
          apply Subtype.ext
          simp only [Subring.coe_mul, hpV]
          rw [mul_comm]
          exact (div_mul_cancel₀ _ hp0).symm
        rw [hy']
        exact P.mul_mem_right _ hpP
