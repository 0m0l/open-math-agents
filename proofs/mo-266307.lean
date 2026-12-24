import OMAStatements.S_mo_266307
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open OMA.S_mo_266307

namespace OMA.P_mo_266307

private theorem factor {K : Type} [Field K] (s x y d e f : K) (hs : s ≠ 0) :
    x^2 - s^2*y^2 + 2*d*x + 2*e*y + f =
      (x + d + s*(y - e/s^2)) * (x + d - s*(y - e/s^2)) -
        (s^2*(d^2-f)-e^2)/s^2 := by
  field_simp [hs] <;> ring

end OMA.P_mo_266307

open OMA.P_mo_266307

theorem OMA.solution : type_of% @OMA.S_mo_266307.main := by
  intro K _ _ _ D E F hbase
  have htwo : (2 : K) ≠ 0 := by exact two_ne_zero
  have forward : parametrization D E F '' source D E F ⊆ chart D E F := by
    rintro p ⟨⟨s,v,t⟩, hst, rfl⟩
    change s ≠ 0 ∧ disc D E F (s^2) v ≠ 0 ∧ t ≠ 0 at hst
    obtain ⟨hs, hd, ht⟩ := hst
    let d := valAt D (s^2) v
    let e := valAt E (s^2) v
    let f := valAt F (s^2) v
    let w := disc D E F (s^2) v / s^2 / t
    let x := (t+w)/2-d
    let y := (t-w)/(2*s)+e/s^2
    change s^2 ≠ 0 ∧ disc D E F (s^2) v ≠ 0 ∧
      x^2 - s^2*y^2 + 2*d*x + 2*e*y + f = 0
    refine ⟨pow_ne_zero _ hs, hd, ?_⟩
    have hplus : x + d + s*(y - e/s^2) = t := by
      dsimp only [x, y]
      field_simp [htwo, hs] <;> ring
    have hminus : x + d - s*(y - e/s^2) = w := by
      dsimp only [x, y]
      field_simp [htwo, hs] <;> ring
    rw [factor s x y d e f hs, hplus, hminus]
    change t * w - disc D E F (s^2) v / s^2 = 0
    dsimp only [w]
    field_simp [hs, ht] <;> ring
  refine ⟨Set.Subset.antisymm forward ?_, ?_⟩
  · rintro ⟨u,v,x,y⟩ h
    change u ≠ 0 ∧ disc D E F u v ≠ 0 ∧
      x^2 - u*y^2 + 2*valAt D u v*x + 2*valAt E u v*y + valAt F u v = 0 at h
    obtain ⟨s, hsquare⟩ := IsAlgClosed.exists_pow_nat_eq u zero_lt_two
    subst u
    obtain ⟨hu, hd, heq⟩ := h
    have hs : s ≠ 0 := by
      intro hz
      apply hu
      simp [hz]
    let d := valAt D (s^2) v
    let e := valAt E (s^2) v
    let f := valAt F (s^2) v
    let t := x + d + s*(y - e/s^2)
    let w := x + d - s*(y - e/s^2)
    change x^2 - s^2*y^2 + 2*d*x + 2*e*y + f = 0 at heq
    have hprod : t * w = disc D E F (s^2) v / s^2 := by
      rw [factor s x y d e f hs] at heq
      exact sub_eq_zero.mp heq
    have ht : t ≠ 0 := by
      intro hz
      rw [hz, zero_mul] at hprod
      exact (div_ne_zero hd hu) hprod.symm
    have hw : disc D E F (s^2) v / s^2 / t = w := by
      apply (div_eq_iff ht).2
      rw [mul_comm]
      exact hprod.symm
    refine ⟨(s,v,t), ⟨hs, hd, ht⟩, ?_⟩
    change (s^2,v,(t+disc D E F (s^2) v / s^2 / t)/2-d,
      (t-disc D E F (s^2) v / s^2 / t)/(2*s)+e/s^2) = (s^2,v,x,y)
    rw [hw]
    have hx : (t+w)/2-d = x := by
      dsimp only [t, w]
      field_simp [htwo, hs] <;> ring
    have hy : (t-w)/(2*s)+e/s^2 = y := by
      dsimp only [t, w]
      field_simp [htwo, hs] <;> ring
    rw [hx, hy]
  · obtain ⟨u,v,hu,hd⟩ := hbase
    obtain ⟨s, hsquare⟩ := IsAlgClosed.exists_pow_nat_eq u zero_lt_two
    subst u
    have hs : s ≠ 0 := by
      intro hz
      apply hu
      simp [hz]
    exact ⟨parametrization D E F (s,v,1),
      forward ⟨(s,v,1), ⟨hs, hd, one_ne_zero⟩, rfl⟩⟩
