import OMAStatements.S_mo_445837
import Mathlib.Tactic

open OMA.S_mo_445837

namespace OMA.P_mo_445837

lemma quarticDisc_eq {R : Type*} [CommRing R] (b c e : R) :
    depressedQuarticDisc (-2 * b) (-8 * e) (b ^ 2 - 4 * c) =
      4096 * cubicDisc b c (e ^ 2) := by
  unfold depressedQuarticDisc cubicDisc
  ring

lemma doubling {k : Type*} [Field k] (a2 a1 a0 x y m d e : k)
    (hy : y ^ 2 = monicCubic a2 a1 a0 x)
    (hm : m * (2 * y) = 3 * x ^ 2 + 2 * a2 * x + a1)
    (hd : d = m ^ 2 - a2 - 2 * x)
    (he : e = -(m * (d - x) + y)) :
    e ^ 2 = monicCubic a2 a1 a0 d ∧
    washingtonQuartic (3 * d + a2) (3 * d ^ 2 + 2 * a2 * d + a1) e m = 0 ∧
    ∀ θ : k, monicCubic a2 a1 a0 θ = 0 → θ ≠ x →
      d - θ = ((m * (θ - x) + y) / (θ - x)) ^ 2 := by
  have hfactor (t : k) : monicCubic a2 a1 a0 t - (m * (t - x) + y) ^ 2 =
      (t - x) ^ 2 * (t - d) := by
    unfold monicCubic at hy ⊢
    linear_combination -hy - (t - x) * hm + (t - x) ^ 2 * hd
  have hb : 3 * d + a2 = m ^ 2 + 2 * (d - x) := by
    linear_combination hd
  have hc : 3 * d ^ 2 + 2 * a2 * d + a1 =
      2 * m * y + 2 * m ^ 2 * (d - x) + (d - x) ^ 2 := by
    linear_combination -hm + 2 * (d - x) * hd
  refine ⟨?_, ?_, ?_⟩
  · have h := hfactor d
    rw [sub_self, mul_zero, sub_eq_zero] at h
    rw [he, neg_sq]
    exact h.symm
  · rw [washingtonQuartic, hb, hc, he]
    ring
  · intro θ hθ hne
    have h := hfactor θ
    rw [hθ] at h
    rw [div_pow, eq_div_iff (pow_ne_zero 2 (sub_ne_zero.mpr hne))]
    linear_combination h

end OMA.P_mo_445837

open OMA.P_mo_445837

theorem OMA.solution : type_of% @OMA.S_mo_445837.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R _ a2 a1 a0 d e h
    dsimp only
    have hdisc : cubicDisc (3 * d + a2) (3 * d ^ 2 + 2 * a2 * d + a1) (e ^ 2) =
        cubicDisc a2 a1 a0 := by
      rw [h]
      unfold monicCubic cubicDisc
      ring
    refine ⟨?_, hdisc, ?_⟩
    · intro x
      rw [h]
      unfold monicCubic
      ring
    · rw [quarticDisc_eq, hdisc]
  · intro R _ a2 a1 a0 d e h
    dsimp only
    intro x
    unfold ferrariResolvent
    unfold monicCubic at h ⊢
    linear_combination -64 * h
  · intro S _ θ1 θ2 θ3 d u1 u2 u3 h1 h2 h3
    dsimp only
    have hθ1 : θ1 = d - u1 ^ 2 := by linear_combination h1
    have hθ2 : θ2 = d - u2 ^ 2 := by linear_combination h2
    have hθ3 : θ3 = d - u3 ^ 2 := by linear_combination h3
    simp only [hθ1, hθ2, hθ3, monicCubic, washingtonQuartic]
    refine ⟨?_, ?_, ?_⟩
    · ring
    · intro x
      ring
    · ring
  · intro S _ a2 a1 a0 d1 d2 d3 l μ θ h2 h1 h0 hθ
    unfold monicCubic at hθ
    linear_combination θ ^ 2 * h2 + θ * h1 + h0 - hθ
  · intro k _ h2 a2 a1 a0 x y hy hy0
    let m := (3 * x ^ 2 + 2 * a2 * x + a1) / (2 * y)
    let d := m ^ 2 - a2 - 2 * x
    let e := -(m * (d - x) + y)
    have hm : m * (2 * y) = 3 * x ^ 2 + 2 * a2 * x + a1 :=
      (eq_div_iff (mul_ne_zero h2 hy0)).mp rfl
    exact doubling a2 a1 a0 x y m d e hy hm rfl rfl
