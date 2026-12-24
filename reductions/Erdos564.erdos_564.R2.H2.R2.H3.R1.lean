import OMAReductions.R_Erdos564_erdos_564_R2_H2_R2
import Mathlib

/-! A finite extraction estimate and the remaining comparison of two
four-colour Ramsey thresholds. The comparison is only needed when the
smaller target is below the chosen linear scale. -/
namespace OMA.R_Erdos564_erdos_564_R2_H2_R2_H3_R1
open Filter

def H1 : Prop :=
  ∀ m r s q : ℕ, 4*q+7 ≤ r → 4*q+7 ≤ s →
    (∀ f : Finset (Fin m) → Fin 4,
      ∃ S : Finset (Fin m), ∃ b : Fin 4,
        S.card = (if b.val < 2 then r else s) ∧
        ∀ e : Finset (Fin m), e ⊆ S → e.card = 3 → f e = b) →
    ∀ f : Finset (Fin m) → Fin 4, ∃ U : Finset (Fin m), U.card = 2^q ∧
      ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, ∀ z' ∈ U,
        x < y → y < z → y < z' → f {x,y,z} = f {x,y,z'}

def H2 : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ᶠ r : ℕ in atTop, ∀ m s : ℕ, r ≤ s^2 → s < r/C →
    (∀ f : Finset (Fin m) → Fin 4,
      ∃ S : Finset (Fin m), ∃ b : Fin 4,
        S.card = (if b.val < 2 then r else s) ∧
        ∀ e : Finset (Fin m), e ⊆ S → e.card = 3 → f e = b) →
    ∀ f : Finset (Fin m) → Fin 4,
      ∃ S : Finset (Fin m), ∃ b : Fin 4,
        S.card = r/C ∧ ∀ e : Finset (Fin m), e ⊆ S → e.card = 3 → f e = b

theorem main : H1 → H2 → OMA.R_Erdos564_erdos_564_R2_H2_R2.H3 := by
  rintro extract ⟨C,hC,h⟩
  have hpos : (0:ℝ) < C := by exact_mod_cast hC
  refine ⟨1/(8*(C:ℝ)),by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop (22*C)] with r hcomp hr
  intro m s hrs hforce f
  let k := r/C
  let q := k/8+1
  have hk : 22 ≤ k := (Nat.le_div_iff_mul_le hC).mpr hr
  have hl : 4*q+7 ≤ k := by unfold q;omega
  have hq : (1/(8*(C:ℝ)))*r ≤ q := by
    have hu : r < (k+1)*C := (Nat.div_lt_iff_lt_mul hC).mp (Nat.lt_succ_self _)
    have hh : k+1 ≤ 8*q := by unfold q;omega
    have hh' := hu.le.trans (Nat.mul_le_mul_right C hh)
    have he : (r:ℝ) ≤ 8*q*C := by exact_mod_cast hh'
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith
  have hU : ∃ U : Finset (Fin m), U.card = 2^q ∧
      ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, ∀ z' ∈ U,
        x < y → y < z → y < z' → f {x,y,z} = f {x,y,z'} := by
    by_cases hsk : s < k
    · apply extract m k k q hl hl _ f
      simpa only [ite_self] using hcomp m s hrs hsk hforce
    · exact extract m r s q (hl.trans (Nat.div_le_self _ _)) (hl.trans (by omega)) hforce f
  obtain ⟨U,hu,hc⟩ := hU
  refine ⟨U,?_,hc⟩
  rw [hu,Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hq

end OMA.R_Erdos564_erdos_564_R2_H2_R2_H3_R1
