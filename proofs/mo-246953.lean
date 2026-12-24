import OMAStatements.S_mo_246953
import Mathlib

private lemma gal_zmod_equiv (p n : ℕ) [Fact p.Prime] (hn : 1 ≤ n) :
    Nonempty ((GaloisField p n ≃ₐ[ZMod p] GaloisField p n) ≃* Multiplicative (ZMod n)) := by
  haveI : NeZero n := ⟨by omega⟩
  have hfin : Module.finrank (ZMod p) (GaloisField p n) = n := GaloisField.finrank p (by omega)
  let F : GaloisField p n ≃ₐ[ZMod p] GaloisField p n :=
    FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) (GaloisField p n)
  have hord : orderOf F = n := by
    rw [FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic, hfin]
  have hpow_bij : Function.Bijective (fun k : Fin n ↦ F ^ (k.1)) := by
    have hb := FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow (ZMod p) (GaloisField p n)
    refine ⟨fun a b hab ↦ ?_, fun g ↦ ?_⟩
    · have := hb.1 (a₁ := ⟨a.1, by omega⟩) (a₂ := ⟨b.1, by omega⟩) hab
      exact Fin.ext (Fin.mk.inj this)
    · obtain ⟨k, hk⟩ := hb.2 g
      exact ⟨⟨k.1, by omega⟩, hk⟩
  let φ : Multiplicative (ZMod n) →* (GaloisField p n ≃ₐ[ZMod p] GaloisField p n) :=
    { toFun := fun x ↦ F ^ (Multiplicative.toAdd x).val
      map_one' := by simp
      map_mul' := fun x y ↦ by
        rw [← pow_add, toAdd_mul, ZMod.val_add]
        have hmod := pow_mod_orderOf F ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val)
        rw [hord] at hmod
        exact hmod }
  have hφ_bij : Function.Bijective φ := by
    constructor
    · intro x y hxy
      have := hpow_bij.1 (a₁ := ⟨(Multiplicative.toAdd x).val, (Multiplicative.toAdd x).val_lt⟩)
        (a₂ := ⟨(Multiplicative.toAdd y).val, (Multiplicative.toAdd y).val_lt⟩) hxy
      have hv : (Multiplicative.toAdd x).val = (Multiplicative.toAdd y).val := congrArg Fin.val this
      exact Multiplicative.toAdd.injective (ZMod.val_injective n hv)
    · intro g
      obtain ⟨k, hk⟩ := hpow_bij.2 g
      refine ⟨Multiplicative.ofAdd (k.1 : ZMod n), ?_⟩
      change F ^ ((k.1 : ZMod n).val) = g
      dsimp only at hk; rw [ZMod.val_natCast_of_lt k.2, hk]
  exact ⟨(MulEquiv.ofBijective φ hφ_bij).symm⟩

theorem OMA.solution : type_of% @OMA.S_mo_246953.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p q n _ _ hn
    obtain ⟨ep⟩ := gal_zmod_equiv p n hn
    obtain ⟨eq_⟩ := gal_zmod_equiv q n hn
    exact ⟨⟨ep⟩, ⟨ep.trans eq_.symm⟩⟩
  · intro p q n hp hq hn hne
    refine ⟨fun e ↦ ?_⟩
    have hc := Nat.card_congr e.toEquiv
    rw [GaloisField.card p n (by omega), GaloisField.card q n (by omega)] at hc
    have hpow : p = q := Nat.pow_left_injective (by omega : n ≠ 0) hc
    exact hne hpow
  · have hclass : ∀ σ : ℂ ≃ₐ[ℝ] ℂ, σ = AlgEquiv.refl ∨ σ = Complex.conjAe := fun σ ↦ by
      have hsq : σ Complex.I ^ 2 = -1 := by
        rw [← map_pow, Complex.I_sq, map_neg, map_one]
      have hcases : σ Complex.I = Complex.I ∨ σ Complex.I = -Complex.I := by
        have hf : (σ Complex.I - Complex.I) * (σ Complex.I + Complex.I) = 0 := by
          linear_combination hsq - Complex.I_sq
        rcases mul_eq_zero.mp hf with h1 | h2
        · exact Or.inl (sub_eq_zero.mp h1)
        · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
      rcases hcases with hpos | hneg
      · left; ext z
        change σ z = z
        rw [← Complex.re_add_im z, map_add, map_mul, hpos,
          show σ (z.re : ℂ) = (z.re : ℂ) from σ.commutes z.re,
          show σ (z.im : ℂ) = (z.im : ℂ) from σ.commutes z.im]
      · right; ext z
        change σ z = starRingEnd ℂ z
        rw [← Complex.re_add_im z, map_add, map_mul, map_add, map_mul, hneg,
          show σ (z.re : ℂ) = (z.re : ℂ) from σ.commutes z.re,
          show σ (z.im : ℂ) = (z.im : ℂ) from σ.commutes z.im,
          Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
    have hne : (AlgEquiv.refl : ℂ ≃ₐ[ℝ] ℂ) ≠ Complex.conjAe := fun h ↦ by
      have hI : Complex.I = starRingEnd ℂ Complex.I :=
        congrArg (fun σ : ℂ ≃ₐ[ℝ] ℂ ↦ σ Complex.I) h
      rw [Complex.conj_I] at hI
      have him := congrArg Complex.im hI
      norm_num at him
    have hcard : Nat.card (ℂ ≃ₐ[ℝ] ℂ) = 2 := by
      classical
      let e : Bool ≃ (ℂ ≃ₐ[ℝ] ℂ) :=
        { toFun := fun b ↦ if b then Complex.conjAe else AlgEquiv.refl
          invFun := fun σ ↦ decide (σ = Complex.conjAe)
          left_inv := fun b ↦ by cases b <;> simp [hne]
          right_inv := fun σ ↦ by
            rcases hclass σ with rfl | rfl <;> simp [hne] }
      rw [← Nat.card_congr e, Nat.card_eq_fintype_card]; decide
    exact ⟨hclass, hne, hcard⟩
  · intro n d hn hd
    haveI : NeZero n := ⟨by omega⟩
    let k := n / d
    have hdk : d * k = n := Nat.mul_div_cancel' hd
    have hk_pos : 0 < k := by
      by_contra h0; push_neg at h0
      have : k = 0 := Nat.eq_zero_of_le_zero h0
      rw [this, mul_zero] at hdk; omega
    have hd_pos : 0 < d := by
      by_contra h0; push_neg at h0
      have : d = 0 := Nat.eq_zero_of_le_zero h0
      rw [this, zero_mul] at hdk; omega
    let H0 : AddSubgroup (ZMod n) := AddSubgroup.zmultiples (k : ZMod n)
    have hH0_card : Nat.card H0 = d := by
      rw [Nat.card_zmultiples]
      have hord : addOrderOf (k : ZMod n) = d := by
        rw [ZMod.addOrderOf_coe k (by omega)]
        rw [Nat.gcd_eq_right ⟨d, by linarith⟩]
        exact Nat.div_eq_of_eq_mul_left hk_pos hdk.symm
      exact hord
    refine ⟨H0, hH0_card, fun H hH ↦ ?_⟩
    have hsub : H ≤ H0 := fun x hx ↦ by
      have hord_dvd : addOrderOf x ∣ d := by
        have hx' : addOrderOf (⟨x, hx⟩ : H) ∣ Nat.card H := addOrderOf_dvd_natCard (⟨x, hx⟩ : H)
        rw [hH] at hx'
        simpa [AddSubgroup.addOrderOf_coe] using hx'
      have hdx : d • x = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp hord_dvd
      have hmod : n ∣ d * x.val := by
        have : ((d * x.val : ℕ) : ZMod n) = 0 := by
          rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul]; exact hdx
        exact (ZMod.natCast_eq_zero_iff (d * x.val) n).mp this
      have hkdvd : k ∣ x.val := by
        have : d * k ∣ d * x.val := by rwa [hdk]
        exact (mul_dvd_mul_iff_left hd_pos.ne').mp this
      obtain ⟨t, ht⟩ := hkdvd
      refine ⟨(t : ℤ), ?_⟩
      change (t : ℤ) • (k : ZMod n) = x
      rw [zsmul_eq_mul, Int.cast_natCast, ← Nat.cast_mul, mul_comm t k, ← ht, ZMod.natCast_zmod_val]
    exact AddSubgroup.eq_of_le_of_card_ge hsub (by rw [hH, hH0_card])
