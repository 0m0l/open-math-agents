import OMAStatements.S_mo_116969
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open OMA.S_mo_116969

theorem OMA.solution : type_of% @OMA.S_mo_116969.main := by
  intro F _ a b c d h
  have right (y : F × F) :
      (∀ z, weil (diff a b c d z) y = 0) ↔ diff a b c d y = 0 := by
    rcases y with ⟨u,v⟩
    simp only [diff, weil, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]
    constructor
    · intro k
      have e := k (1,0)
      have f := k (0,1)
      simp only [mul_one, mul_zero, add_zero, zero_add] at e f
      constructor
      · linear_combination u*h - b*e + (1+a)*f
      · linear_combination v*h - (1+d)*e + c*f
    · rintro ⟨e,f⟩ ⟨r,s⟩
      have g : a*v-c*u = 0 := by linear_combination v*h + c*e - (1+a)*f
      have j : b*v-d*u = 0 := by linear_combination -u*h + (1+d)*e - b*f
      linear_combination r*g + s*j
  refine ⟨?_, right, ?_, ?_⟩
  · rintro ⟨u,v⟩
    constructor
    · intro k
      by_cases det : a*d-b*c = 0
      · have e := k (d,-c) (by
          apply Prod.ext <;> simp [diff]
          · linear_combination det
          · ring)
        have f := k (-b,a) (by
          apply Prod.ext <;> simp [diff]
          · ring
          · linear_combination det)
        simp only [weil] at e f
        have tr : a+d = 0 := by linear_combination h - det
        by_cases ha : a = 0
        · by_cases hb : b = 0
          · by_cases hc : c = 0
            · have hd : d = 0 := by linear_combination tr - ha
              subst a; subst b; subst c; subst d
              have ku := k (0,1) (by simp [diff])
              have kv := k (1,0) (by simp [diff])
              simp [weil] at ku kv
              exact ⟨0, by simp [diff, ku, kv]⟩
            · refine ⟨(v/c,0), ?_⟩
              apply Prod.ext
              · change a * (v/c) + b * 0 = u
                rw [ha, zero_mul, mul_zero, zero_add]
                apply (mul_left_cancel₀ hc)
                linear_combination e + v*tr - v*ha
              · change c * (v/c) + d * 0 = v
                rw [mul_zero, add_zero]
                field_simp
          · refine ⟨(0,u/b), ?_⟩
            apply Prod.ext <;> simp only [diff, mul_zero, zero_add] <;> field_simp
            linear_combination u*tr - f
        · refine ⟨(u/a,0), ?_⟩
          apply Prod.ext <;> simp only [diff, mul_zero, add_zero] <;> field_simp
          linear_combination -e - v*tr
      · refine ⟨((d*u-b*v)/(a*d-b*c),(a*v-c*u)/(a*d-b*c)), ?_⟩
        apply Prod.ext <;> simp only [diff] <;>
          rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff det] <;> ring
    · rintro ⟨z,hz⟩ y hy
      rw [← hz]
      exact (right y).mpr hy z
  · intro S
    have all : sameDegreeOrth S = Set.univ := Set.ext fun _ => by simp [sameDegreeOrth]
    rw [all, eq_comm]
  · intro eq
    have mem : ((1,0) : F × F) ∈ Set.range (diff (0 : F) 0 0 0) := by
      rw [← eq]
      simp [sameDegreeOrth]
    obtain ⟨z,hz⟩ := mem
    simpa [diff] using congrArg Prod.fst hz
