import OMAStatements.S_mo_296276
import Mathlib
namespace OMA.S_mo_296276

theorem n3 : ‖(3 : ℚ_[3])‖ = 1 / 3 := by
  have := Padic.norm_p (p := 3)
  simpa using this

theorem n2 : ‖(2 : ℚ_[3])‖ = 1 := by
  have := (Padic.norm_natCast_eq_one_iff (p := 3) (n := 2)).2 (by decide)
  simpa using this

theorem n5 : ‖(5 : ℚ_[3])‖ = 1 := by
  have := (Padic.norm_natCast_eq_one_iff (p := 3) (n := 5)).2 (by decide)
  simpa using this

theorem n6 : ‖(6 : ℚ_[3])‖ = 1 / 3 := by
  have : (6 : ℚ_[3]) = 2 * 3 := by norm_num
  rw [this, norm_mul, n2, n3, one_mul]

theorem nsq (r : ℚ_[3]) : ‖r‖ ^ 2 ≠ 1 / 3 := by
  by_cases hr : r = 0
  · subst hr; norm_num
  · rw [Padic.norm_eq_zpow_neg_valuation hr]
    intro h
    have h' : ((3 : ℕ) : ℝ) ^ (-r.valuation * 2) = ((3 : ℕ) : ℝ) ^ (-1 : ℤ) := by
      rw [zpow_mul, zpow_ofNat, h]; norm_num
    have := zpow_right_injective₀ (a := ((3 : ℕ) : ℝ)) (by norm_num) (by norm_num) h'
    omega

theorem not_sq3 (r : ℚ_[3]) : r ^ 2 ≠ 3 := by
  intro h
  apply nsq r
  rw [← norm_pow, h, n3]

theorem not_sq6 (r : ℚ_[3]) : r ^ 2 ≠ 6 := by
  intro h
  apply nsq r
  rw [← norm_pow, h, n6]

theorem not_sq2 (t : ℚ_[3]) : t ^ 2 ≠ 2 := by
  intro h
  have hn : ‖t‖ = 1 := by
    have : ‖t‖ ^ 2 = 1 := by rw [← norm_pow, h, n2]
    have h0 : 0 ≤ ‖t‖ := norm_nonneg t
    nlinarith
  let t' : ℤ_[3] := ⟨t, le_of_eq hn⟩
  have ht' : t' ^ 2 = 2 := by
    apply PadicInt.ext
    rw [PadicInt.coe_pow]
    exact h.trans (by norm_cast)
  have := congrArg PadicInt.toZMod ht'
  rw [map_pow, map_ofNat] at this
  revert this
  generalize PadicInt.toZMod t' = z
  revert z
  decide

theorem c3 : ((3 : ℤ_[3]) : ℚ_[3]) = 3 := by push_cast; rfl
theorem c6 : ((6 : ℤ_[3]) : ℚ_[3]) = 6 := by push_cast; rfl


theorem trop (d : ℤ_[3]) (h : ∀ i : Fin 3, ‖(![1 - (d : ℚ_[3]), -2, 1] : Fin 3 → ℚ_[3]) i‖ = 1) :
    weightedTrop d = {(0, 2)} := by
  have hs : ∀ w, initialSupport d w = {i | ∀ j : Fin 3, (i.val : ℝ) * w ≤ j.val * w} := by
    intro w; ext i; simp only [initialSupport, Set.mem_setOf_eq, h, Real.log_one, neg_zero, zero_add]
  ext ⟨w, m⟩
  simp only [weightedTrop, hs, Set.mem_setOf_eq, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨i, j, hi, hj, hij, hall, hm⟩
    have hij' : (i.val : ℝ) < j.val := by exact_mod_cast hij
    have hw : w = 0 := by
      have a := hi j
      have b := hj i
      have : ((j.val : ℝ) - i.val) * w = 0 := by linarith
      rcases mul_eq_zero.1 this with h1 | h1
      · linarith
      · exact h1
    subst hw
    have h0 := (hall 0 (fun j => by simp)).1
    have h2 := (hall 2 (fun j => by simp)).2
    have hi0 : i = 0 := le_antisymm h0 (Fin.zero_le _)
    have hj2 : j = 2 := le_antisymm (Fin.le_last _) h2
    subst hi0; subst hj2
    exact ⟨rfl, by simpa using hm⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨0, 2, fun j => by simp, fun j => by simp, by decide,
      fun k _ => ⟨Fin.zero_le _, Fin.le_last _⟩, rfl⟩

theorem iso_of_eq {a a' : ZMod 3} (h : a = a') :
    Nonempty (QuadraticAlgebra (ZMod 3) a 0 ≃ₐ[ZMod 3] QuadraticAlgebra (ZMod 3) a' 0) := by
  subst h; exact ⟨AlgEquiv.refl⟩

theorem unit_of (z : ℤ_[3]) (h : ‖(z : ℚ_[3])‖ = 1) : IsUnit z := PadicInt.isUnit_iff.2 h

end OMA.S_mo_296276

open OMA.S_mo_296276 in
theorem OMA.solution : type_of% @OMA.S_mo_296276.main := by
  dsimp only
  have f3 : Fact (∀ r : ℚ_[3], r ^ 2 ≠ ((3 : ℤ_[3]) : ℚ_[3]) + 0 * r) :=
    ⟨fun r => by rw [c3, zero_mul, add_zero]; exact not_sq3 r⟩
  have f6 : Fact (∀ r : ℚ_[3], r ^ 2 ≠ ((6 : ℤ_[3]) : ℚ_[3]) + 0 * r) :=
    ⟨fun r => by rw [c6, zero_mul, add_zero]; exact not_sq6 r⟩
  refine ⟨inferInstance, inferInstance, ?_, ?_, ?_, trop 3 ?_, trop 6 ?_, ?_⟩
  · rw [QuadraticAlgebra.isUnit_iff_norm_isUnit, QuadraticAlgebra.norm_def]
    apply unit_of
    push_cast
    rw [c3, show (1 : ℚ_[3]) * 1 + 0 * 1 * 1 - 3 * 1 * 1 = -2 by norm_num, norm_neg, n2]
  · rw [QuadraticAlgebra.isUnit_iff_norm_isUnit, QuadraticAlgebra.norm_def]
    apply unit_of
    push_cast
    rw [c6, show (1 : ℚ_[3]) * 1 + 0 * 1 * 1 - 6 * 1 * 1 = -5 by norm_num, norm_neg, n5]
  · have h : PadicInt.toZMod (3 : ℤ_[3]) = PadicInt.toZMod 6 := by
      rw [map_ofNat, map_ofNat]; decide
    exact iso_of_eq h
  · intro i
    fin_cases i
    · show ‖(1 : ℚ_[3]) - ((3 : ℤ_[3]) : ℚ_[3])‖ = 1
      rw [c3, show (1 : ℚ_[3]) - 3 = -2 by norm_num, norm_neg, n2]
    · show ‖(-2 : ℚ_[3])‖ = 1
      rw [norm_neg, n2]
    · show ‖(1 : ℚ_[3])‖ = 1
      exact norm_one
  · intro i
    fin_cases i
    · show ‖(1 : ℚ_[3]) - ((6 : ℤ_[3]) : ℚ_[3])‖ = 1
      rw [c6, show (1 : ℚ_[3]) - 6 = -5 by norm_num, norm_neg, n5]
    · show ‖(-2 : ℚ_[3])‖ = 1
      rw [norm_neg, n2]
    · show ‖(1 : ℚ_[3])‖ = 1
      exact norm_one
  · rintro ⟨φ⟩
    set u := φ QuadraticAlgebra.omega with hu_def
    have hu : u * u = ⟨((3 : ℤ_[3]) : ℚ_[3]), 0⟩ := by
      rw [hu_def, ← map_mul, QuadraticAlgebra.omega_mul_omega_eq_mk]
      exact φ.commutes _
    have hre := congrArg QuadraticAlgebra.re hu
    have him := congrArg QuadraticAlgebra.im hu
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, c3, c6] at hre him
    have hpq : u.re * u.im = 0 := by linear_combination him / 2
    rcases mul_eq_zero.1 hpq with h0 | h0
    · rw [h0] at hre
      apply not_sq2 (2 * u.im)
      linear_combination (2 / 3 : ℚ_[3]) * hre
    · rw [h0] at hre
      apply not_sq3 u.re
      linear_combination hre
