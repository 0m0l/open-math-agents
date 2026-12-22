import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R2
import Mathlib

/-!
Assume that three divides the sum. Splitting the relatively prime factors of the
fifth power gives the norm of a fifth power in the Eisenstein integers. Its second
coordinate has the form d times a quartic, equal to 27 times a fifth power.
Reduction modulo 25 forces five to divide d. The quartic divided by five then
factors over the golden integers. Repeated fifth-power extraction there produces
a strictly smaller, nonzero second coordinate and contradicts strong induction.
-/


-- Golden quadratic arithmetic from main, proofs/Erdos672.erdos_672.variants.oblath.R1.H4.R1.H1.lean.
-- Pedro Bessa and Hanan Beer, Apache-2.0.
section
open NumberField QuadraticAlgebra

namespace RamGold

/- Section 1: Euclidean Structure and Units of `ℤ[(1 + √5)/2]` -/

abbrev R := QuadraticAlgebra ℤ 1 1

lemma five_dvd_of_sq_dvd {x : ℤ} (h : (5 : ℤ) ∣ x ^ 2) : (5 : ℤ) ∣ x :=
  Int.Prime.dvd_pow' Nat.prime_five h

lemma not_isUnit_five : ¬ IsUnit (5 : ℤ) := by
  rw [Int.isUnit_iff]
  omega

lemma norm_eq_zero_aux : ∀ n : ℕ, ∀ x y : ℤ, y.natAbs = n →
    (2 * x + y) ^ 2 = 5 * y ^ 2 → x = 0 ∧ y = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x y hn h
    have h5a : (5 : ℤ) ∣ (2 * x + y) := five_dvd_of_sq_dvd (h ▸ dvd_mul_right 5 _)
    obtain ⟨k, hk⟩ := h5a
    have hy2 : y ^ 2 = 5 * k ^ 2 := by
      have h25 : 25 * k ^ 2 = 5 * y ^ 2 := by
        calc 25 * k ^ 2 = (5 * k) ^ 2 := by ring
          _ = 5 * y ^ 2 := by rw [← hk, h]
      linarith
    have h5y : (5 : ℤ) ∣ y := five_dvd_of_sq_dvd (hy2 ▸ dvd_mul_right 5 _)
    obtain ⟨y1, rfl⟩ := h5y
    have h5x : (5 : ℤ) ∣ x := by
      have h2x : (5 : ℤ) ∣ 2 * x := ⟨k - y1, by omega⟩
      rcases Int.Prime.dvd_mul' Nat.prime_five h2x with h2 | hx
      · norm_num at h2
      · exact hx
    obtain ⟨x1, rfl⟩ := h5x
    by_cases hy0 : y1 = 0
    · subst hy0
      simp at h
      exact ⟨by omega, rfl⟩
    · have h1 : (2 * x1 + y1) ^ 2 = 5 * y1 ^ 2 := by
        have : 25 * (2 * x1 + y1) ^ 2 = 25 * (5 * y1 ^ 2) := by linear_combination h
        linarith
      have hlt : y1.natAbs < n := by
        rw [← hn, Int.natAbs_mul]
        have hypos : 0 < y1.natAbs := Int.natAbs_pos.mpr hy0
        have h5 : (5 : ℤ).natAbs = 5 := rfl
        rw [h5]
        omega
      obtain ⟨hx1, hy1⟩ := ih _ hlt x1 y1 rfl h1
      exact ⟨by simp [hx1], by simp [hy1]⟩

lemma R_norm_eq_zero {z : R} (hz : z.norm = 0) : z = 0 := by
  have h4 : (2 * z.re + z.im) ^ 2 = 5 * z.im ^ 2 := by
    have : z.re * z.re + 1 * z.re * z.im - 1 * z.im * z.im = 0 := hz
    linear_combination 4 * this
  obtain ⟨hre, him⟩ := norm_eq_zero_aux _ z.re z.im rfl h4
  ext <;> simp [hre, him]

instance : NoZeroDivisors R where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} hab := by
    have hn : a.norm * b.norm = 0 := by
      rw [← map_mul, hab, QuadraticAlgebra.norm_zero]
    rcases mul_eq_zero.mp hn with ha | hb
    · exact Or.inl (R_norm_eq_zero ha)
    · exact Or.inr (R_norm_eq_zero hb)

instance : IsDomain R := NoZeroDivisors.to_isDomain R

def nearestDiv (N d : ℤ) : ℤ :=
  let Ns := if 0 ≤ d then N else -N
  (2 * Ns + |d|) / (2 * |d|)

lemma nearestDiv_spec (N : ℤ) {d : ℤ} (hd : d ≠ 0) :
    4 * (N - nearestDiv N d * d) ^ 2 ≤ d ^ 2 := by
  dsimp [nearestDiv]
  set Ns := if 0 ≤ d then N else -N
  have hd_pos : 0 < |d| := abs_pos.mpr hd
  have h2d : 0 < 2 * |d| := by omega
  set q := (2 * Ns + |d|) / (2 * |d|)
  set r := (2 * Ns + |d|) % (2 * |d|)
  have hdiv : 2 * |d| * q + r = 2 * Ns + |d| := Int.mul_ediv_add_emod (2 * Ns + |d|) (2 * |d|)
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hr1 : r < 2 * |d| := Int.emod_lt_of_pos _ h2d
  have hdiff : (N - q * d) ^ 2 = (Ns - q * |d|) ^ 2 := by
    by_cases h : 0 ≤ d
    · simp [Ns, h, abs_of_nonneg h]
    · have h' : d < 0 := lt_of_not_ge h
      simp [Ns, h, abs_of_neg h']
      ring
  rw [hdiff]
  have heq : 2 * (Ns - q * |d|) = r - |d| := by linear_combination -hdiv
  have hlin1 : -|d| ≤ 2 * (Ns - q * |d|) := by omega
  have hlin2 : 2 * (Ns - q * |d|) ≤ |d| := by omega
  have hsq : (2 * (Ns - q * |d|)) ^ 2 ≤ |d| ^ 2 := by nlinarith
  have habs : |d| ^ 2 = d ^ 2 := sq_abs d
  nlinarith

def R_div (a b : R) : R :=
  if b = 0 then 0 else
    let d := b.norm
    let num := a * star b
    ⟨nearestDiv num.re d, nearestDiv num.im d⟩

instance : EuclideanDomain R where
  quotient := R_div
  quotient_zero a := by simp [R_div]
  remainder a b := a - R_div a b * b
  quotient_mul_add_remainder_eq a b := by ring
  r a b := a.norm.natAbs < b.norm.natAbs
  r_wellFounded := InvImage.wf (fun z : R => z.norm.natAbs) wellFounded_lt
  remainder_lt a {b} hb := by
    have hd : b.norm ≠ 0 := fun h => hb (R_norm_eq_zero h)
    have hq : R_div a b = ⟨nearestDiv (a * star b).re b.norm, nearestDiv (a * star b).im b.norm⟩ := by
      simp [R_div, hb]
    set q := R_div a b
    set rem := a - q * b
    set d := b.norm
    set X := (a * star b).re - q.re * d
    set Y := (a * star b).im - q.im * d
    have hX : 4 * X ^ 2 ≤ d ^ 2 := by
      dsimp only [X]
      rw [hq]
      exact nearestDiv_spec _ hd
    have hY : 4 * Y ^ 2 ≤ d ^ 2 := by
      dsimp only [Y]
      rw [hq]
      exact nearestDiv_spec _ hd
    have hrem_mul : rem * star b = ⟨X, Y⟩ := by
      have hbb : b * star b = algebraMap ℤ R d := (algebraMap_norm_eq_mul_star b).symm
      calc rem * star b = a * star b - q * (b * star b) := by ring
        _ = a * star b - q * algebraMap ℤ R d := by rw [hbb]
        _ = ⟨X, Y⟩ := by ext <;> simp [X, Y]
    have hnorm_prod : rem.norm * d = X * X + 1 * X * Y - 1 * Y * Y := by
      have := congr_arg QuadraticAlgebra.norm hrem_mul
      rw [map_mul, QuadraticAlgebra.norm_star] at this
      exact this
    have hd2_pos : 1 ≤ d ^ 2 := by
      have : 0 < d ^ 2 := sq_pos_of_ne_zero hd
      omega
    have hup : rem.norm * d < d ^ 2 := by
      have : 16 * (rem.norm * d) = 20 * X ^ 2 - 4 * (X - 2 * Y) ^ 2 := by
        rw [hnorm_prod]; ring
      nlinarith [sq_nonneg (X - 2 * Y)]
    have hlo : -(d ^ 2) < rem.norm * d := by
      have : 16 * (rem.norm * d) = 4 * (2 * X + Y) ^ 2 - 20 * Y ^ 2 := by
        rw [hnorm_prod]; ring
      nlinarith [sq_nonneg (2 * X + Y)]
    have habs_lt : (rem.norm * d).natAbs < (d ^ 2).natAbs := by
      rw [← Int.ofNat_lt, Int.natCast_natAbs, Int.natCast_natAbs,
        abs_of_pos (show 0 < d ^ 2 by omega), abs_lt]
      exact ⟨hlo, hup⟩
    rw [Int.natAbs_mul, sq, Int.natAbs_mul] at habs_lt
    exact Nat.lt_of_mul_lt_mul_right habs_lt
  mul_left_not_lt a {b} hb := by
    rw [map_mul, Int.natAbs_mul]
    have hbn : b.norm ≠ 0 := fun h => hb (R_norm_eq_zero h)
    have hb1 : 1 ≤ b.norm.natAbs := Int.natAbs_pos.mpr hbn
    exact not_lt.mpr (Nat.le_mul_of_pos_right _ hb1)

def ω₀ : R := ⟨0, 1⟩
def ω_inv : R := ⟨-1, 1⟩

lemma ω₀_mul_inv : ω₀ * ω_inv = 1 := by
  ext <;> simp [ω₀, ω_inv]

lemma isUnit_ω₀ : IsUnit ω₀ :=
  ⟨⟨ω₀, ω_inv, ω₀_mul_inv, by rw [mul_comm]; exact ω₀_mul_inv⟩, rfl⟩

lemma isUnit_ω_inv : IsUnit ω_inv :=
  ⟨⟨ω_inv, ω₀, by rw [mul_comm]; exact ω₀_mul_inv, ω₀_mul_inv⟩, rfl⟩

lemma unit_form_neg {v : R}
    (hv : ∃ r ∈ Finset.range 5, ∃ η : R, IsUnit η ∧ v = ω₀ ^ r * η ^ 5) :
    ∃ r ∈ Finset.range 5, ∃ η : R, IsUnit η ∧ -v = ω₀ ^ r * η ^ 5 := by
  obtain ⟨r, hr, η, hη, rfl⟩ := hv
  exact ⟨r, hr, -η, hη.neg, by ring⟩

lemma unit_form_mul_ω₀ {v : R}
    (hv : ∃ r ∈ Finset.range 5, ∃ η : R, IsUnit η ∧ v = ω₀ ^ r * η ^ 5) :
    ∃ r ∈ Finset.range 5, ∃ η : R, IsUnit η ∧ ω₀ * v = ω₀ ^ r * η ^ 5 := by
  obtain ⟨r, hr, η, hη, rfl⟩ := hv
  rw [Finset.mem_range] at hr
  interval_cases r
  · exact ⟨1, by simp, η, hη, by ring⟩
  · exact ⟨2, by simp, η, hη, by ring⟩
  · exact ⟨3, by simp, η, hη, by ring⟩
  · exact ⟨4, by simp, η, hη, by ring⟩
  · exact ⟨0, by simp, ω₀ * η, isUnit_ω₀.mul hη, by ring⟩

lemma unit_form_mul_inv {v : R}
    (hv : ∃ r ∈ Finset.range 5, ∃ η : R, IsUnit η ∧ v = ω₀ ^ r * η ^ 5) :
    ∃ r ∈ Finset.range 5, ∃ η : R, IsUnit η ∧ ω_inv * v = ω₀ ^ r * η ^ 5 := by
  obtain ⟨r, hr, η, hη, rfl⟩ := hv
  rw [Finset.mem_range] at hr
  interval_cases r
  · refine ⟨4, by simp, ω_inv * η, isUnit_ω_inv.mul hη, ?_⟩
    have h4 : ω₀ ^ 4 * ω_inv ^ 5 = ω_inv := by
      calc ω₀ ^ 4 * ω_inv ^ 5 = (ω₀ * ω_inv) ^ 4 * ω_inv := by ring
        _ = ω_inv := by rw [ω₀_mul_inv]; ring
    calc ω_inv * (ω₀ ^ 0 * η ^ 5) = ω_inv * η ^ 5 := by ring
      _ = (ω₀ ^ 4 * ω_inv ^ 5) * η ^ 5 := by rw [h4]
      _ = ω₀ ^ 4 * (ω_inv * η) ^ 5 := by ring
  · refine ⟨0, by simp, η, hη, ?_⟩
    calc ω_inv * (ω₀ ^ 1 * η ^ 5) = (ω₀ * ω_inv) * η ^ 5 := by ring
      _ = ω₀ ^ 0 * η ^ 5 := by rw [ω₀_mul_inv]; ring
  · refine ⟨1, by simp, η, hη, ?_⟩
    calc ω_inv * (ω₀ ^ 2 * η ^ 5) = (ω₀ * ω_inv) * (ω₀ ^ 1 * η ^ 5) := by ring
      _ = ω₀ ^ 1 * η ^ 5 := by rw [ω₀_mul_inv]; ring
  · refine ⟨2, by simp, η, hη, ?_⟩
    calc ω_inv * (ω₀ ^ 3 * η ^ 5) = (ω₀ * ω_inv) * (ω₀ ^ 2 * η ^ 5) := by ring
      _ = ω₀ ^ 2 * η ^ 5 := by rw [ω₀_mul_inv]; ring
  · refine ⟨3, by simp, η, hη, ?_⟩
    calc ω_inv * (ω₀ ^ 4 * η ^ 5) = (ω₀ * ω_inv) * (ω₀ ^ 3 * η ^ 5) := by ring
      _ = ω₀ ^ 3 * η ^ 5 := by rw [ω₀_mul_inv]; ring

set_option maxHeartbeats 2000000 in
lemma unit_form_aux : ∀ n : ℕ, ∀ u : R, u.re.natAbs + u.im.natAbs = n →
    (u.norm = 1 ∨ u.norm = -1) →
    ∃ r ∈ Finset.range 5, ∃ η : R, IsUnit η ∧ u = ω₀ ^ r * η ^ 5 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u hn hnorm
    set x := u.re
    set y := u.im
    have hu : u = ⟨x, y⟩ := (QuadraticAlgebra.mk_eta u).symm
    have hxy : x * x + 1 * x * y - 1 * y * y = 1 ∨ x * x + 1 * x * y - 1 * y * y = -1 := hnorm
    by_cases hy0 : y = 0
    · rcases hxy with h1 | h1
      · rw [hy0] at h1
        have hx1 : x = 1 ∨ x = -1 := sq_eq_one_iff.mp (by linarith)
        rcases hx1 with hx1 | hx1
        · exact ⟨0, by simp, 1, isUnit_one, by rw [hu, hx1, hy0]; ext <;> simp⟩
        · refine ⟨0, by simp, -1, isUnit_one.neg, ?_⟩
          rw [show (-1 : R) ^ 5 = -1 by ring, hu, hx1, hy0]
          ext <;> simp
      · exfalso
        rw [hy0] at h1
        nlinarith [sq_nonneg x]
    · by_cases hx0 : x = 0
      · rcases hxy with h1 | h1
        · exfalso
          rw [hx0] at h1
          nlinarith [sq_nonneg y]
        · rw [hx0] at h1
          have hy1 : y = 1 ∨ y = -1 := sq_eq_one_iff.mp (by linarith)
          rcases hy1 with hy1 | hy1
          · exact ⟨1, by simp, 1, isUnit_one, by rw [hu, hx0, hy1]; ext <;> simp [ω₀]⟩
          · refine ⟨1, by simp, -1, isUnit_one.neg, ?_⟩
            rw [show (-1 : R) ^ 5 = -1 by ring, hu, hx0, hy1]
            ext <;> simp [ω₀]
      · rcases lt_or_gt_of_ne hx0 with hxneg | hxpos <;>
        rcases lt_or_gt_of_ne hy0 with hyneg | hypos
        · set u' := ω_inv * (-u)
          have hu'_eq : u' = ⟨x - y, -x⟩ := by
            dsimp [u']; rw [hu]; ext
            · simp [ω_inv]; ring
            · simp [ω_inv]
          have hxley : y ≤ x := by
            by_contra hlt
            have := not_le.mp hlt
            rcases hxy with h1 | h1 <;> nlinarith
          have hlt : u'.re.natAbs + u'.im.natAbs < n := by
            rw [← hn, hu'_eq]; dsimp only; omega
          have hu'_norm : u'.norm = 1 ∨ u'.norm = -1 := by
            have hinv_n : ω_inv.norm = -1 := by decide
            rw [map_mul, QuadraticAlgebra.norm_neg, hinv_n]
            rcases hnorm with h | h <;> rw [h] <;> simp
          have h1 := unit_form_neg (unit_form_mul_ω₀ (ih _ hlt u' rfl hu'_norm))
          have heq : -(ω₀ * u') = u := by
            dsimp [u']
            calc -(ω₀ * (ω_inv * -u)) = (ω₀ * ω_inv) * u := by ring
              _ = u := by rw [ω₀_mul_inv, one_mul]
          rwa [heq] at h1
        · set u' := ω₀ * (-u)
          have hu'_eq : u' = ⟨-y, -x - y⟩ := by
            dsimp [u']; rw [hu]; ext
            · simp [ω₀]
            · simp [ω₀]; ring
          have hy_le : y ≤ -x := by
            by_contra hlt
            have := not_le.mp hlt
            rcases hxy with h1 | h1 <;> nlinarith
          have hlt : u'.re.natAbs + u'.im.natAbs < n := by
            rw [← hn, hu'_eq]; dsimp only; omega
          have hu'_norm : u'.norm = 1 ∨ u'.norm = -1 := by
            have hω_n : ω₀.norm = -1 := by decide
            rw [map_mul, QuadraticAlgebra.norm_neg, hω_n]
            rcases hnorm with h | h <;> rw [h] <;> simp
          have h1 := unit_form_neg (unit_form_mul_inv (ih _ hlt u' rfl hu'_norm))
          have heq : -(ω_inv * u') = u := by
            dsimp [u']
            calc -(ω_inv * (ω₀ * -u)) = (ω₀ * ω_inv) * u := by ring
              _ = u := by rw [ω₀_mul_inv, one_mul]
          rwa [heq] at h1
        · set u' := ω₀ * u
          have hu'_eq : u' = ⟨y, x + y⟩ := by
            dsimp [u']; rw [hu]; ext <;> simp [ω₀]
          have hxy_ge : 0 ≤ x + y := by
            by_contra hlt
            have := not_le.mp hlt
            rcases hxy with h1 | h1 <;> nlinarith
          have hlt : u'.re.natAbs + u'.im.natAbs < n := by
            rw [← hn, hu'_eq]; dsimp only; omega
          have hu'_norm : u'.norm = 1 ∨ u'.norm = -1 := by
            have hω_n : ω₀.norm = -1 := by decide
            rw [map_mul, hω_n]
            rcases hnorm with h | h <;> rw [h] <;> simp
          have h1 := unit_form_mul_inv (ih _ hlt u' rfl hu'_norm)
          have heq : ω_inv * u' = u := by
            dsimp [u']
            calc ω_inv * (ω₀ * u) = (ω₀ * ω_inv) * u := by ring
              _ = u := by rw [ω₀_mul_inv, one_mul]
          rwa [heq] at h1
        · set u' := ω_inv * u
          have hu'_eq : u' = ⟨-x + y, x⟩ := by
            dsimp [u']; rw [hu]; ext <;> simp [ω_inv]
          have hxley : x ≤ y := by
            by_contra hlt
            have := not_le.mp hlt
            rcases hxy with h1 | h1 <;> nlinarith
          have hlt : u'.re.natAbs + u'.im.natAbs < n := by
            rw [← hn, hu'_eq]; dsimp only; omega
          have hu'_norm : u'.norm = 1 ∨ u'.norm = -1 := by
            have hinv_n : ω_inv.norm = -1 := by decide
            rw [map_mul, hinv_n]
            rcases hnorm with h | h <;> rw [h] <;> simp
          have h1 := unit_form_mul_ω₀ (ih _ hlt u' rfl hu'_norm)
          have heq : ω₀ * u' = u := by
            dsimp [u']
            calc ω₀ * (ω_inv * u) = (ω₀ * ω_inv) * u := by ring
              _ = u := by rw [ω₀_mul_inv, one_mul]
          rwa [heq] at h1

lemma unit_form (u : R) (hu : IsUnit u) :
    ∃ r ∈ Finset.range 5, ∃ η : R, IsUnit η ∧ u = ω₀ ^ r * η ^ 5 := by
  have hn : IsUnit u.norm := QuadraticAlgebra.isUnit_iff_norm_isUnit.mp hu
  exact unit_form_aux _ u rfl (Int.isUnit_iff.mp hn)

/- Section 2: Dirichlet's 1825 Lemma and Second-Case Infinite Descent -/

lemma mk_pow5 (c d : ℤ) :
    (⟨c, d⟩ : R) ^ 5 =
      ⟨c ^ 5 + 10 * c ^ 3 * d ^ 2 + 10 * c ^ 2 * d ^ 3 + 10 * c * d ^ 4 + 3 * d ^ 5,
       5 * d * (c ^ 4 + 2 * c ^ 3 * d + 4 * c ^ 2 * d ^ 2 + 3 * c * d ^ 3 + d ^ 4)⟩ := by
  ext <;> simp [pow_succ, pow_zero] <;> ring

end RamGold
end

-- Eisenstein coordinates from main, proofs/Erdos672.erdos_672.variants.oblath.lean.
-- Credit @aqron7 and @yuyongsh, Apache-2.0.
open NumberField IsCyclotomicExtension.Rat.Three

namespace RamEis

/-- The third cyclotomic field. -/
abbrev K3 := CyclotomicField 3 ℚ

instance oma_ne3 : NeZero ((3 : ℕ) : ℚ) := ⟨by norm_num⟩

instance oma_cyc3 : IsCyclotomicExtension {3} ℚ K3 := CyclotomicField.isCyclotomicExtension 3 ℚ

instance oma_pid : IsPrincipalIdealRing (𝓞 K3) := IsCyclotomicExtension.Rat.three_pid K3

lemma hζ3 : IsPrimitiveRoot (IsCyclotomicExtension.zeta 3 ℚ K3) 3 :=
  IsCyclotomicExtension.zeta_spec 3 ℚ K3

/-- The Eisenstein unit `ω`. -/
noncomputable abbrev ω : 𝓞 K3 := hζ3.toInteger

lemma ω_sq : ω ^ 2 = -ω - 1 := eta_sq hζ3

lemma ω_cube : ω ^ 3 = 1 := hζ3.toInteger_cube_eq_one

/-- Integer coordinates in the basis `1, ω` are unique. -/
lemma coord_zero {a b : ℤ} (h : (a : 𝓞 K3) + b * ω = 0) : a = 0 ∧ b = 0 := by
  have hn : ((a ^ 2 - a * b + b ^ 2 : ℤ) : 𝓞 K3) = 0 := by
    have : ((a ^ 2 - a * b + b ^ 2 : ℤ) : 𝓞 K3) = ((a : 𝓞 K3) + b * ω) * (a + b * ω ^ 2) := by
      push_cast
      linear_combination (-(b : 𝓞 K3) ^ 2 * ω - (a : 𝓞 K3) * b + (b : 𝓞 K3) ^ 2) * ω_sq
    rw [this, h, zero_mul]
  have hz : a ^ 2 - a * b + b ^ 2 = 0 := by exact_mod_cast hn
  constructor <;> nlinarith [sq_nonneg (a - b), sq_nonneg a, sq_nonneg b]

lemma coord_eq {a b c d : ℤ} (h : (a : 𝓞 K3) + b * ω = c + d * ω) : a = c ∧ b = d := by
  have := coord_zero (a := a - c) (b := b - d) (by push_cast; linear_combination h)
  omega

/-- Every element of `𝓞 K3` has integer coordinates. -/
lemma exists_coord (x : 𝓞 K3) : ∃ a b : ℤ, x = a + b * ω := by
  obtain ⟨f, rfl⟩ := hζ3.integralPowerBasis.exists_eq_aeval' x
  rw [IsPrimitiveRoot.integralPowerBasis_gen]
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, b, ha⟩ := hp
    obtain ⟨c, d, hc⟩ := hq
    exact ⟨a + c, b + d, by rw [map_add, ha, hc]; push_cast; ring⟩
  | monomial n c =>
    rw [Polynomial.aeval_monomial]
    induction n with
    | zero => exact ⟨c, 0, by simp⟩
    | succ n ih =>
      obtain ⟨a, b, hab⟩ := ih
      refine ⟨-b, a - b, ?_⟩
      rw [pow_succ, ← mul_assoc, hab]
      push_cast
      linear_combination (b : 𝓞 K3) * ω_sq

end RamEis



namespace Ram

def SupportedPower (v : ℤ) : Prop := ∃ i j : ℕ, ∃ w : ℤ, 3^i * 5^j * v = w^5

theorem support_split {v q : ℤ} (h : SupportedPower (v*q))
    (hc : IsCoprime q v) (h3 : IsCoprime q 3) (h5 : IsCoprime q 5) :
    SupportedPower v ∧ ∃ w : ℤ, q = w^5 := by
  obtain ⟨i,j,w,hw⟩ := h
  have h' : (3^i*5^j*v)*q = w^5 := by linear_combination hw
  have hcop : IsCoprime q (3^i*5^j*v) := (h3.pow_right.mul_right h5.pow_right).mul_right hc
  obtain ⟨u, hu⟩ := Int.eq_pow_of_mul_eq_pow_odd_left hcop.symm (by decide : Odd 5) h'
  refine ⟨⟨i,j,u,hu⟩, ?_⟩
  exact Int.eq_pow_of_mul_eq_pow_odd_left hcop (by decide : Odd 5) (by simpa only [mul_comm q] using h')

theorem supp_sq {v : ℤ} (h : SupportedPower v) : SupportedPower (v^2) := by
  obtain ⟨i,j,w,hw⟩ := h
  refine ⟨i+i,j+j,w^2, ?_⟩
  rw [pow_add, pow_add, show (w^2)^5 = (w^5)^2 by ring, ← hw]
  ring

theorem supp_strip_five {v : ℤ} (h : SupportedPower (5*v)) : SupportedPower v := by
  obtain ⟨i,j,w,hw⟩ := h
  exact ⟨i,j+1,w,by rw [pow_succ]; linear_combination hw⟩

theorem cop_conj {R : Type*} [CommRing R] {u v : R}
    (h : IsCoprime (u*v) ((u-v)^2)) : IsCoprime u v := by
  obtain ⟨x,y,h⟩ := h
  exact ⟨x*v+y*(u-2*v),y*v,by linear_combination h⟩

theorem primitive_root_coords {m n c d U V : ℤ} (h : IsCoprime m n)
    (hm : m = c^5 + d*U) (hn : n = d*V) : IsCoprime c d := by
  have hc := h.of_isCoprime_of_dvd_right (show d ∣ n from ⟨V,hn⟩)
  rw [hm] at hc
  exact hc.of_add_mul_left_left.of_isCoprime_of_dvd_left (dvd_pow_self c (by decide : 5 ≠ 0))

theorem cop_of_unit_mod {a p : ℤ} (hp : Prime p) (h : ¬ p ∣ a) : IsCoprime a p :=
  ((hp.irreducible.isRelPrime_iff_not_dvd.mpr h).isCoprime).symm

end Ram

section
open QuadraticAlgebra Ram

namespace RamGold

def quart (a b : ℤ) := a^4 + 2*a^3*b + 4*a^2*b^2 + 3*a*b^3 + b^4
def normG (m n : ℤ) := m^2+m*n-n^2

theorem gold_extract {m n w : ℤ} (hc : IsCoprime m n) (hn : (5:ℤ) ∣ n)
    (hw : normG m n = w^5) :
    ∃ c d : ℤ, IsCoprime c d ∧ n = 5*d*quart c d ∧ ¬ (5:ℤ) ∣ normG c d := by
  let u : R := ⟨m,n⟩
  let v : R := star u
  have hnorm : u.norm = normG m n := by simp [u, normG, QuadraticAlgebra.norm_def]; ring
  have hprod : u*v = ((normG m n : ℤ) : R) := by
    rw [← hnorm]; simpa [v] using (algebraMap_norm_eq_mul_star u).symm
  have hdiff : (u-v)^2 = ((5*n^2 : ℤ) : R) := by
    ext <;> simp [u,v,pow_two] <;> ring
  have hNn : IsCoprime (normG m n) n := by
    rw [show normG m n = m^2 + n*(m-n) by dsimp [normG]; ring]
    exact hc.pow_left.add_mul_left_left _
  have hN5 := hNn.of_isCoprime_of_dvd_right hn
  have hcop : IsCoprime u v := by
    apply cop_conj
    rw [hprod,hdiff]
    exact (hN5.mul_right (hNn.pow_right (n := 2))).intCast
  have hprod5 : u*v = (w:R)^5 := by rw [hprod,hw]; push_cast; rfl
  obtain ⟨g,e,he⟩ := exists_associated_pow_of_mul_eq_pow' hcop hprod5
  obtain ⟨k,hk,η,-,hη⟩ := unit_form e e.isUnit
  let t := g*η
  have ht : u = ω₀^k * t^5 := by rw [← he,hη]; dsimp [t]; ring
  obtain ⟨c,d,ht'⟩ : ∃ c d : ℤ, t = (⟨c,d⟩ : R) := ⟨t.re,t.im,rfl⟩
  rw [ht'] at ht
  have htg := ht
  rw [mk_pow5, mul_assoc (5:ℤ) d] at ht
  obtain ⟨v₀, hv₀⟩ := hn
  have hm5 : ¬ (5:ℤ) ∣ m := by
    intro h
    exact not_isUnit_five (hc.isUnit_of_dvd' h ⟨v₀,hv₀⟩)
  let A := c^5 + 10*c^3*d^2 + 10*c^2*d^3 + 10*c*d^4 + 3*d^5
  let B := d*quart c d
  change u = ω₀^k * (⟨A,5*B⟩ : R) at ht
  have hre := congrArg QuadraticAlgebra.re ht
  have him := congrArg QuadraticAlgebra.im ht
  have hk0 : k = 0 := by
    rw [Finset.mem_range] at hk
    interval_cases k
    · rfl
    all_goals simp [ω₀,u,pow_succ] at hre him
    all_goals omega
  subst k
  simp [u] at hre him
  have hc' : IsCoprime c d := by
    apply primitive_root_coords hc (U := 10*c^3*d+10*c^2*d^2+10*c*d^3+3*d^4)
      (V := 5*quart c d)
    · dsimp [A] at hre; linear_combination hre
    · dsimp [B] at him; linear_combination him
  refine ⟨c,d,hc', by dsimp [B] at him; linear_combination him, ?_⟩
  have hnorm_eq : normG m n = (normG c d)^5 := by
    simp only [pow_zero,one_mul] at htg
    have heq := congrArg (fun z : R => z.norm) htg
    change u.norm = ((⟨c,d⟩:R)^5).norm at heq
    rw [hnorm, map_pow] at heq
    convert heq using 1
    simp [normG,QuadraticAlgebra.norm_def]
    ring
  intro hd
  exact not_isUnit_five (hN5.isUnit_of_dvd' (hnorm_eq ▸ dvd_pow hd (by decide : 5 ≠ 0)) (dvd_refl _))

end RamGold
end


section
open Ram

namespace RamGold

theorem five_not_quart {c d : ℤ} (h : ¬ (5:ℤ) ∣ normG c d) : ¬ (5:ℤ) ∣ quart c d := by
  rintro ⟨w,hw⟩
  apply h
  apply (show Prime (5:ℤ) by norm_num).dvd_of_dvd_pow (n := 2)
  exact ⟨w - c^2*d^2-c*d^3, by dsimp [normG,quart] at *; linear_combination hw⟩

theorem quart_cop_three {c d : ℤ} (hc : IsCoprime c d) : IsCoprime (quart c d) 3 := by
  apply cop_of_unit_mod (by norm_num)
  intro h
  have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd (quart c d) 3).mpr h
  rw [quart] at hh
  push_cast at hh
  have chk : ∀ p q : ZMod 3, p^4+2*p^3*q+4*p^2*q^2+3*p*q^3+q^4=0 → p=0 ∧ q=0 := by decide
  obtain ⟨h1,h2⟩ := chk _ _ hh
  have := hc.isUnit_of_dvd' ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp h1)
    ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp h2)
  exact (show Prime (3:ℤ) by norm_num).not_isUnit this

theorem shrink {c d b : ℤ} (hb : b ≠ 0) (hd : b^2 = 5*d*quart c d) :
    d.natAbs < b.natAbs := by
  have hq : 5*d^4 ≤ 16*quart c d := by
    dsimp [quart]
    nlinarith only [sq_nonneg ((2*c+d)^2), sq_nonneg ((2*c+d)*d)]
  have hd0 : d ≠ 0 := by rintro rfl; simp at hd; contradiction
  have hd4 : 1 ≤ d^4 := by have := sq_pos_of_ne_zero hd0; nlinarith [sq_nonneg (d^2-1)]
  have hq0 : 0 < quart c d := by omega
  have hdpos : 0 < d := by by_contra! hh; have := mul_nonpos_of_nonpos_of_nonneg (show 5*d ≤ 0 by omega) hq0.le; nlinarith [sq_pos_of_ne_zero hb]
  have hdp : 1 ≤ d := by omega
  have h2 : d ≤ d^4 := by nlinarith [sq_nonneg (d-1),sq_nonneg (d^2-1)]
  have : d^2 < b^2 := by nlinarith [mul_nonneg (show 0 ≤ 5*quart c d - d - 1 by omega) hdpos.le]
  rw [← Int.ofNat_lt, Int.natCast_natAbs, Int.natCast_natAbs]; exact sq_lt_sq.mp this

theorem descend : ∀ s : ℕ, ∀ c d : ℤ, d.natAbs = s → IsCoprime c d →
    (5:ℤ) ∣ d → d ≠ 0 → SupportedPower (d * quart c d) → False := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro c d hs hc hd hd0 h
    have hqd : IsCoprime (quart c d) d := by
      rw [show quart c d = c^4+d*(2*c^3+4*c^2*d+3*c*d^2+d^3) by dsimp [quart]; ring]
      exact hc.pow_left.add_mul_left_left _
    obtain ⟨hsupp,w,hw⟩ := support_split h hqd (quart_cop_three hc) (hqd.of_isCoprime_of_dvd_right hd)
    let m := c^2+d*(c+d)
    have hmd : IsCoprime m d := hc.pow_left.add_mul_left_left _
    have hnorm : normG m (d^2) = w^5 := by rw [← hw]; dsimp [m,normG,quart]; ring
    obtain ⟨C,D,hCD,hDD,hN⟩ := gold_extract hmd.pow_right (dvd_pow hd (by decide)) hnorm
    have hD0 : D ≠ 0 := by rintro rfl; simp at hDD; contradiction
    have h5D : (5:ℤ) ∣ D := by
      obtain ⟨k,hk⟩ := hd
      have he : D*quart C D = 5*k^2 := by rw [hk] at hDD; linarith only [hDD]
      exact ((show Prime (5:ℤ) by norm_num).dvd_or_dvd (show (5:ℤ) ∣ D*quart C D from ⟨_,he⟩)).resolve_right (five_not_quart hN)
    have hnext := supp_sq hsupp
    rw [hDD,mul_assoc] at hnext
    exact ih _ (hs ▸ shrink hd0 hDD) C D rfl hCD h5D hD0 (supp_strip_five hnext)

end RamGold
end


section
open NumberField IsCyclotomicExtension.Rat.Three Ram

namespace RamEis

def form (c d : ℤ) := 5*c^4-10*c^3*d+5*c*d^3-d^4

theorem eis_extract {m n w : ℤ} (hc : IsCoprime m n) (h3n : (3:ℤ) ∣ n)
    (hw : m^2-m*n+n^2 = w^5) :
    ∃ c d : ℤ, IsCoprime c d ∧ n = d*form c d ∧ (3:ℤ) ∣ d := by
  let u : 𝓞 K3 := m+n*ω
  let v : 𝓞 K3 := m+n*ω^2
  let N := m^2-m*n+n^2
  have hprod : u*v = (N : 𝓞 K3) := by
    dsimp [u,v,N]; push_cast
    linear_combination ((m:𝓞 K3)*n + n^2*(ω-1)) * ω_sq
  have hdiff : (u-v)^2 = ((-3*n^2:ℤ):𝓞 K3) := by
    dsimp [u,v]; push_cast
    linear_combination (n:𝓞 K3)^2*(ω^2-3*ω+3) * ω_sq
  have hNn : IsCoprime N n := by
    change IsCoprime (m^2-m*n+n^2) n
    rw [show m^2-m*n+n^2=m^2+n*(n-m) by ring]
    exact hc.pow_left.add_mul_left_left _
  have hcop : IsCoprime u v := by
    apply cop_conj
    rw [hprod,hdiff]
    exact ((hNn.of_isCoprime_of_dvd_right h3n).neg_right.mul_right (hNn.pow_right (n := 2))).intCast
  have he : u*v=(w:𝓞 K3)^5 := by rw [hprod,show N=w^5 from hw]; push_cast; rfl
  obtain ⟨g,e,he⟩ := exists_associated_pow_of_mul_eq_pow' hcop he
  have he6 : (e : 𝓞 K3)^6 = 1 := by
    have hm := Units.mem hζ3 e
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
    have h6 : ω^6=1 := by rw [show 6=3*2 by rfl,pow_mul,ω_cube]; norm_num
    rcases hm with h|h|h|h|h|h <;> subst h <;> simp [(show Even 6 by decide).neg_pow, ← pow_mul, h6, show ω^12=1 by rw [show 12=6*2 by rfl,pow_mul,h6]; norm_num]
  obtain ⟨c,d,hcd⟩ := exists_coord (g*(e:𝓞 K3)^5)
  have hu : u = ((c:𝓞 K3)+d*ω)^5 := by
    rw [← hcd,mul_pow,← pow_mul,show 5*5=6*4+1 by rfl,pow_succ (e:𝓞 K3) (6*4),pow_mul,he6]
    simpa using he.symm
  have hfull : (m : 𝓞 K3)+n*ω =
      ((c^5+d*(-10*c^3*d+10*c^2*d^2-d^4):ℤ):𝓞 K3) + ((d*form c d : ℤ):𝓞 K3)*ω := by
    rw [← show u = (m:𝓞 K3)+n*ω from rfl,hu]
    dsimp [form]; push_cast
    linear_combination (10*(c:𝓞 K3)^3*d^2+10*c^2*d^3*(ω-1)+5*c*d^4*(ω^2-ω)+d^5*(ω^3-ω^2+1))*ω_sq
  obtain ⟨hm,hn⟩ := coord_eq hfull
  have hprim := primitive_root_coords hc hm hn
  refine ⟨c,d,hprim,hn,?_⟩
  have hn0 := (ZMod.intCast_zmod_eq_zero_iff_dvd n 3).mpr h3n
  have hmc : ¬ (m : ZMod 3) = 0 := by
    intro h
    exact (show Prime (3:ℤ) by norm_num).not_isUnit (hc.isUnit_of_dvd' ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp h) h3n)
  rw [hn,form] at hn0
  rw [hm] at hmc
  push_cast at hn0 hmc
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
  have chk : ∀ C D : ZMod 3, D*(5*C^4-10*C^3*D+5*C*D^3-D^4)=0 →
      C^5+D*(-10*C^3*D+10*C^2*D^2-D^4)≠0 → D=0 := by decide
  exact chk _ _ hn0 hmc

end RamEis
end


private theorem ramified_split {x y z : ℤ} (hxy : IsCoprime x y)
    (he : x ^ 3 + y ^ 3 = z ^ 5) (hs : 0 < x + y) (hd : (3 : ℤ) ∣ x + y) :
    ∃ a b : ℤ, 0 < a ∧ x + y = 81 * a ^ 5 ∧
      (x - y) ^ 2 = 4 * b ^ 5 - 2187 * a ^ 10 := by
  obtain ⟨k, hk⟩ := hd
  let s := x + y
  let B := x ^ 2 + s * (k - x)
  have hsk : s = 3 * k := hk
  have hy : y = 3 * k - x := by omega
  have hsx : IsCoprime s x := by
    simpa [s, add_comm] using hxy.symm.add_mul_left_left (1 : ℤ)
  have hsB : IsCoprime s B := by
    exact ((by simpa [pow_two] using hsx.mul_right hsx : IsCoprime s (x ^ 2))).add_mul_left_right _
  have hc : IsCoprime (3 * s) B :=
    (hsB.of_isCoprime_of_dvd_left ⟨k, hsk⟩).mul_left hsB
  have hB : 4 * B = (x - y) ^ 2 + 3 * k ^ 2 := by
    dsimp [B, s]
    rw [hy]
    ring
  have heB : (3 * s) * B = z ^ 5 := by
    rw [← he, hy]
    dsimp [B, s]
    rw [hy]
    ring
  obtain ⟨b, hb⟩ := Int.eq_pow_of_mul_eq_pow_odd_left hc.symm (by decide : Odd 5) (by simpa only [mul_comm B (3 * s)] using heB)
  obtain ⟨r, hr⟩ := Int.eq_pow_of_mul_eq_pow_odd_left hc (by decide : Odd 5) heB
  have h3 : Prime (3 : ℤ) := by norm_num
  obtain ⟨a, ha⟩ := h3.dvd_of_dvd_pow (show (3 : ℤ) ∣ r ^ 5 by rw [← hr]; exact dvd_mul_right _ _)
  have hs5 : s = 81 * a ^ 5 := by rw [ha] at hr; linarith only [hr]
  have ha0 : 0 < a := by
    by_contra! hn
    have := Odd.pow_nonpos (by decide : Odd 5) hn
    dsimp [s] at hs5
    omega
  refine ⟨a, b, ha0, hs5, ?_⟩
  have hk5 : k = 27 * a ^ 5 := by linarith only [hsk, hs5]
  rw [hk5, hb] at hB
  linarith only [hB]

section
open Ram RamGold RamEis

private theorem five_div_second {c d a : ℤ} (he : d*form c d = 27*a^5) : (5:ℤ) ∣ d := by
  have hcast : (d:ZMod 25)*(5*(c:ZMod 25)^4-10*(c:ZMod 25)^3*d+5*(c:ZMod 25)*d^3-(d:ZMod 25)^4) = 27*(a:ZMod 25)^5 := by
    have hh := congrArg (fun t : ℤ => (t : ZMod 25)) he
    simp only [form, Int.cast_mul, Int.cast_pow, Int.cast_sub, Int.cast_add, Int.cast_ofNat] at hh
    exact hh
  have htab : ∀ x y : ZMod 25, y*(5*x^4-10*x^3*y+5*x*y^3-y^4) ∈
      ([0,27,27*7,27*18,27*24] : List (ZMod 25)) → 5*y = 0 := by decide
  have hpow : ∀ x : ZMod 25, 27*x^5 ∈ ([0,27,27*7,27*18,27*24] : List (ZMod 25)) := by decide
  have hz := htab (c:ZMod 25) (d:ZMod 25) (hcast ▸ hpow _)
  have hz' : ((5*d:ℤ):ZMod 25)=0 := by push_cast; exact hz
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hz'
  omega

private theorem eisen_to_gold {c d a : ℤ} (hc : IsCoprime c d) (h3 : (3:ℤ) ∣ d)
    (ha : a ≠ 0) (he : d*form c d = 27*a^5) : False := by
  have h5 := five_div_second he
  have hd0 : d ≠ 0 := by rintro rfl; simp [ha] at he
  obtain ⟨k,hk⟩ := h5
  let P := c^2+d*(-c-k)
  let L := -(15*k^2)
  let q := normG P L
  have hq : q = c^4 + d*(-2*c^3+25*c*k^2-25*k^3) := by dsimp [q,normG,P,L]; rw [hk]; ring
  have hq' : form c d = 5*q := by rw [hq,hk]; dsimp [form]; ring
  have hqd : IsCoprime q d := by rw [hq]; exact hc.pow_left.add_mul_left_left _
  have hq5 := hqd.of_isCoprime_of_dvd_right (show (5:ℤ) ∣ d from ⟨k,hk⟩)
  have hq3 := hqd.of_isCoprime_of_dvd_right h3
  have hdk : (5*d)*q = 27*a^5 := by rw [hq'] at he; linear_combination he
  have hs : SupportedPower ((5*d)*q) := ⟨2,0,3*a,by rw [hdk]; ring⟩
  obtain ⟨hgd,w,hw⟩ := support_split hs (hq5.mul_right hqd) hq3 hq5
  have hPk : IsCoprime P d := hc.pow_left.add_mul_left_left _
  have hPL : IsCoprime P L := by
    have hP3 := hPk.of_isCoprime_of_dvd_right h3
    have hP5 := hPk.of_isCoprime_of_dvd_right (show (5:ℤ) ∣ d from ⟨k,hk⟩)
    have hPkk := hPk.of_isCoprime_of_dvd_right (show k ∣ d from ⟨5,by omega⟩)
    exact ((hP3.mul_right hP5).mul_right hPkk.pow_right).neg_right
  have hL5 : (5:ℤ) ∣ L := ⟨-3*k^2, by dsimp [L]; ring⟩
  obtain ⟨C,D,hCD,hD,hN⟩ := gold_extract hPL hL5 hw
  have hDQ : D*quart C D = -3*k^2 := by dsimp [L] at hD; linarith only [hD]
  have hk0 : k ≠ 0 := by rintro rfl; omega
  have hD0 : D ≠ 0 := by rintro rfl; simp [hk0] at hDQ
  have h5a : (5:ℤ) ∣ a := by
    apply (show Prime (5:ℤ) by norm_num).dvd_of_dvd_pow (n := 5)
    exact (show IsCoprime (5:ℤ) 27 by decide).dvd_of_dvd_mul_left ⟨d*q,by linear_combination -hdk⟩
  obtain ⟨u,hu⟩ := h5a
  have h5k : (5:ℤ) ∣ k := by
    have hdq : (5:ℤ) ∣ k*q := ⟨675*u^5, by rw [hk,hu] at hdk; linarith only [hdk]⟩
    exact hq5.symm.dvd_of_dvd_mul_right hdq
  have h5D : (5:ℤ) ∣ D := by
    obtain ⟨z,hz⟩ := h5k
    have hdiv : (5:ℤ) ∣ D*quart C D := ⟨-15*z^2, by rw [hDQ,hz]; ring⟩
    exact ((show Prime (5:ℤ) by norm_num).dvd_or_dvd hdiv).resolve_right (five_not_quart hN)
  have hgood := supp_strip_five hgd
  rw [hk] at hgood
  obtain ⟨i,j,z,hz⟩ := supp_sq (supp_strip_five hgood)
  have hnew : SupportedPower (D*quart C D) := by
    refine ⟨i+4,j,-3*z,?_⟩
    rw [pow_add,hDQ]
    linear_combination -243*hz
  exact descend _ C D rfl hCD h5D hD0 hnew
end



theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R2.H2 := by
  intro x y z hxy _ _ he hs hd
  obtain ⟨a,b,ha,hsum,hcurve⟩ := ramified_split hxy he hs hd
  let n := 27*a^5
  have hn : x+y = 3*n := by dsimp [n]; linear_combination hsum
  have hy : y = 3*n-x := by omega
  have hxn : IsCoprime x n := by
    have hxs : IsCoprime x (x+y) := by simpa [add_comm] using hxy.add_mul_left_right (1:ℤ)
    exact hxs.of_isCoprime_of_dvd_right ⟨3,by omega⟩
  have hmn : IsCoprime (x-n) n := by
    simpa [sub_eq_add_neg] using hxn.add_mul_left_left (-1:ℤ)
  have hnorm : (x-n)^2-(x-n)*n+n^2=b^5 := by
    rw [hy] at hcurve
    dsimp [n] at *
    linarith only [hcurve]
  obtain ⟨C,D,hCD,hD,h3⟩ := RamEis.eis_extract hmn (show (3:ℤ) ∣ n from ⟨9*a^5,by dsimp [n]; ring⟩) hnorm
  exact eisen_to_gold hCD h3 ha.ne' hD.symm
