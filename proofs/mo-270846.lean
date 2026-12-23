import OMAStatements.S_mo_270846
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

open OMA.S_mo_270846

private def prodFinAddEquiv (n : ℕ) : ℤ × (Fin n → ℤ) ≃+ (Fin (n + 1) → ℤ) where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, Fin.tail f)
  left_inv p := by ext <;> simp
  right_inv f := by
    ext i
    refine Fin.cases ?_ ?_ i
    · simp
    · intro j; simp [Fin.tail]
  map_add' p q := by
    ext i
    refine Fin.cases ?_ ?_ i
    · simp
    · intro j; simp

theorem OMA.solution : type_of% @OMA.S_mo_270846.main := by
  intro g hg H0 H1 H2 H3 K0 K1 _ _ _ _ _ _ i1 d1 i2 p2
    hi1_inj hex1 hex_d1 hex_i2 hex2 hp2_surj hH0 hH3 hK0 hK1
  have he_ne : ((2 : ℤ) - 2 * (g : ℤ)) ≠ 0 := by omega
  have h2g2_pos : 0 < 2 * g - 2 := by omega
  haveI : NeZero (2 * g - 2) := ⟨h2g2_pos.ne'⟩
  -- (1) H1 ≃+ (Fin (2 * g) → ℤ)
  have hi1_surj : Function.Surjective i1 := by
    intro x
    have h0 : ((2 : ℤ) - 2 * (g : ℤ)) * d1 x = 0 := (hex_d1 (d1 x)).mpr ⟨x, rfl⟩
    have hd0 : d1 x = 0 := (mul_eq_zero.mp h0).resolve_left he_ne
    exact (hex1 x).mp hd0
  let eH1 : H1 ≃+ (Fin (2 * g) → ℤ) := (AddEquiv.ofBijective i1 ⟨hi1_inj, hi1_surj⟩).symm
  -- (2) H2 ≃+ (Fin (2 * g) → ℤ) × ZMod (2 * g - 2)
  let basis (j : Fin (2 * g)) : Fin (2 * g) → ℤ := fun k => if k = j then 1 else 0
  have hv_ex : ∀ j : Fin (2 * g), ∃ v : H2, p2 v = basis j := fun j => hp2_surj (basis j)
  let v : Fin (2 * g) → H2 := fun j => Classical.choose (hv_ex j)
  have hv_spec : ∀ j : Fin (2 * g), p2 (v j) = basis j := fun j => Classical.choose_spec (hv_ex j)
  let sec : (Fin (2 * g) → ℤ) →+ H2 :=
    { toFun := fun y => ∑ j : Fin (2 * g), y j • v j
      map_zero' := by simp
      map_add' := fun y₁ y₂ => by
        simp only [Pi.add_apply, add_zsmul, Finset.sum_add_distrib] }
  have hp2_sec : ∀ y : Fin (2 * g) → ℤ, p2 (sec y) = y := by
    intro y
    ext k
    change (p2 (∑ j : Fin (2 * g), y j • v j)) k = y k
    rw [map_sum, Finset.sum_apply]
    have hterm : ∀ j : Fin (2 * g), (p2 (y j • v j)) k = if k = j then y j else 0 := by
      intro j
      rw [map_zsmul, hv_spec j, Pi.smul_apply, zsmul_eq_mul]
      simp [basis]
    simp_rw [hterm]
    simp
  have hi2_zero : i2 ((2 * g - 2 : ℕ) : ℤ) = 0 := by
    rw [hex_i2]
    refine ⟨-1, ?_⟩
    omega
  let j2 : ZMod (2 * g - 2) →+ H2 := ZMod.lift (2 * g - 2) ⟨i2, hi2_zero⟩
  have hj2_cast : ∀ m : ℤ, j2 (m : ZMod (2 * g - 2)) = i2 m := fun m =>
    ZMod.lift_coe (2 * g - 2) ⟨i2, hi2_zero⟩ m
  have hp2_j2 : ∀ a : ZMod (2 * g - 2), p2 (j2 a) = 0 := by
    intro a
    obtain ⟨m, rfl⟩ := ZMod.intCast_surjective a
    rw [hj2_cast m]
    exact (hex2 (i2 m)).mpr ⟨m, rfl⟩
  have hj2_inj : Function.Injective j2 := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨m, rfl⟩ := ZMod.intCast_surjective a
    rw [hj2_cast m, hex_i2] at ha
    rcases ha with ⟨n, hn⟩
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    refine ⟨-n, ?_⟩
    have hcast : ((2 * g - 2 : ℕ) : ℤ) = 2 * (g : ℤ) - 2 := by omega
    rw [hcast, ← hn]
    ring
  let ψ : (Fin (2 * g) → ℤ) × ZMod (2 * g - 2) →+ H2 :=
    { toFun := fun p => sec p.1 + j2 p.2
      map_zero' := by simp
      map_add' := fun p q => by
        simp only [Prod.fst_add, Prod.snd_add, map_add]
        abel }
  have hψ_apply : ∀ (y : Fin (2 * g) → ℤ) (a : ZMod (2 * g - 2)), ψ (y, a) = sec y + j2 a :=
    fun _ _ => rfl
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨y, a⟩ h
    rw [hψ_apply] at h
    have hy : y = 0 := by
      have hp := congr_arg p2 h
      rw [map_add, map_zero, hp2_sec, hp2_j2, add_zero] at hp
      exact hp
    subst hy
    rw [map_zero, zero_add] at h
    have ha : a = 0 := hj2_inj (by rwa [map_zero])
    subst ha
    rfl
  have hψ_surj : Function.Surjective ψ := by
    intro x
    have hker : p2 (x - sec (p2 x)) = 0 := by
      rw [map_sub, hp2_sec, sub_self]
    obtain ⟨m, hm⟩ := (hex2 (x - sec (p2 x))).mp hker
    refine ⟨(p2 x, (m : ZMod (2 * g - 2))), ?_⟩
    rw [hψ_apply, hj2_cast m, hm, add_sub_cancel]
  let eH2 : H2 ≃+ (Fin (2 * g) → ℤ) × ZMod (2 * g - 2) :=
    (AddEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩).symm
  -- (3) K0 and K1 via Atiyah-Hirzebruch collapse
  rcases hH0 with ⟨eH0⟩
  rcases hH3 with ⟨eH3⟩
  rcases hK0 with ⟨eK0⟩
  rcases hK1 with ⟨eK1⟩
  let eK0_res : K0 ≃+ (Fin (2 * g + 1) → ℤ) × ZMod (2 * g - 2) :=
    eK0.trans ((eH0.prodCongr eH2).trans
      ((AddEquiv.prodAssoc).symm.trans
        ((prodFinAddEquiv (2 * g)).prodCongr (AddEquiv.refl _))))
  let eK1_res : K1 ≃+ (Fin (2 * g + 1) → ℤ) :=
    eK1.trans ((eH1.prodCongr eH3).trans
      ((AddEquiv.prodComm).trans (prodFinAddEquiv (2 * g))))
  exact ⟨⟨eH1⟩, ⟨eH2⟩, ⟨eK0_res⟩, ⟨eK1_res⟩⟩
