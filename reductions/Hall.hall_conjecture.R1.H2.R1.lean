import OMAReductions.R_Hall_hall_conjecture_R1
import Mathlib

/-!
Write y/x in lowest terms a/b. The common factor g contributes a cubic
weight to the squared error after cancellation. A violation forces the
error below b, so g is recovered from the quotient of a² by b³.
The two estimates concern opposite ends of the residue interval.
-/
namespace OMA.R_Hall_hall_conjecture_R1_H2_R1

def H1 : Prop :=
  ∃ C : ℕ, ∀ a b : ℕ, a.Coprime b →
    let q := a^2 / b^3
    let r := a^2 % b^3
    0 < q → 0 < r → q^3 * r^2 < b → b < C^2 * (q^3 * r^2)

def H2 : Prop :=
  ∃ C : ℕ, ∀ a b : ℕ, a.Coprime b →
    let q := a^2 / b^3 + 1
    let r := b^3 - a^2 % b^3
    0 < r → q^3 * r^2 < b → b < C^2 * (q^3 * r^2)

private lemma recover (b g t : ℕ) (hg : 0 < g)
    (hs : g^3 * t^2 < b) :
    t < b^3 := by
  have hu : 1 ≤ g^3 := Nat.one_le_pow _ _ hg
  have hv : t ≤ g^3 * t^2 := by
    simpa using Nat.mul_le_mul hu (Nat.le_self_pow (by decide : 2 ≠ 0) t)
  exact lt_of_lt_of_le (hv.trans_lt hs) (Nat.le_self_pow (by decide : 3 ≠ 0) b)

theorem main : H1 → H2 → OMA.R_Hall_hall_conjecture_R1.H2 := by
  rintro ⟨C, hc⟩ ⟨D, hd⟩
  let M := C + D + 2
  have hm : 2 ≤ M := by unfold M; omega
  refine ⟨M, hm, ?_⟩
  intro x y hx _ hne _
  let g := y.gcd x
  let a := y / g
  let b := x / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_right y (by omega)
  have hab : a.Coprime b := Nat.coprime_div_gcd_div_gcd hg
  have ex : x = g*b := (Nat.mul_div_cancel' (Nat.gcd_dvd_right y x)).symm
  have ey : y = g*a := (Nat.mul_div_cancel' (Nat.gcd_dvd_left y x)).symm
  let z := (a : ℤ)^2 - (g : ℤ)*b^3
  have he : (y : ℤ)^2 - (x : ℤ)^3 = (g : ℤ)^2 * z := by
    rw [ey, ex, Nat.cast_mul, Nat.cast_mul]
    unfold z
    ring
  have hz : z ≠ 0 := by
    intro h
    apply hne
    exact sub_eq_zero.mp (by rw [he, h, mul_zero])
  let t := z.natAbs
  have ht : 0 < t := Int.natAbs_pos.mpr hz
  have bound : b < M^2 * (g^3 * t^2) := by
    by_cases hs : g^3 * t^2 < b
    · have hl := recover b g t hg hs
      have hv := Nat.mod_add_div (a^2) (b^3)
      rcases lt_or_gt_of_ne hz with hn | hp
      · have eq : a^2 + t = g*b^3 := by
          have hz' : (t : ℤ) = -z := by simp [t, abs_of_neg hn]
          unfold z at hz'
          exact_mod_cast (show (a : ℤ)^2 + (t : ℤ) = (g : ℤ)*b^3 by omega)
        have hq : a^2 / b^3 = g-1 := by
          apply Nat.div_eq_of_lt_le
          · rw [Nat.sub_mul, one_mul]
            omega
          · rw [Nat.sub_add_cancel hg]
            omega
        rw [hq, mul_comm (b^3), Nat.sub_mul, one_mul] at hv
        have hgb : b^3 ≤ g*b^3 := Nat.le_mul_of_pos_left _ hg
        have hr : b^3 - a^2 % b^3 = t := by omega
        have h := hd a b hab
        dsimp only at h
        rw [hq, Nat.sub_add_cancel hg, hr] at h
        exact (h ht hs).trans_le (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
          (show D ≤ M by unfold M; omega) 2))
      · have eq : a^2 = g*b^3 + t := by
          have hz' : (t : ℤ) = z := by simp [t, abs_of_pos hp]
          unfold z at hz'
          exact_mod_cast (show (a : ℤ)^2 = (g : ℤ)*b^3 + (t : ℤ) by omega)
        have hq : a^2 / b^3 = g := by
          apply Nat.div_eq_of_lt_le
          · omega
          · rw [add_mul, one_mul]
            omega
        rw [hq, mul_comm (b^3)] at hv
        have hr : a^2 % b^3 = t := by omega
        have h := hc a b hab
        dsimp only at h
        rw [hq, hr] at h
        exact (h hg ht hs).trans_le (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
          (show C ≤ M by unfold M; omega) 2))
    · have hv : 1 < M^2 := by nlinarith
      exact (le_of_not_gt hs).trans_lt (by
        simpa using Nat.mul_lt_mul_of_pos_right hv (show 0 < g^3 * t^2 by positivity))
  have sq : (t : ℤ)^2 = z^2 := by simp [t]
  rw [he, ex, Nat.cast_mul]
  have lift : (b : ℤ) < (M : ℤ)^2 * ((g : ℤ)^3 * (t : ℤ)^2) := by exact_mod_cast bound
  rw [sq] at lift
  calc
    _ < (g : ℤ) * ((M : ℤ)^2 * ((g : ℤ)^3 * z^2)) :=
      mul_lt_mul_of_pos_left lift (by positivity)
    _ = _ := by ring

end OMA.R_Hall_hall_conjecture_R1_H2_R1
