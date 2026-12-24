import OMAStatements.S_mo_352598
import Mathlib.Tactic

namespace OMA.P_mo_352598
open OMA.S_mo_352598

theorem iter_formula (m : Nat) (K L D : Int) :
    iterTrans m (K, L, D) = (K, L + 2 * (m : Int) * K, D - (m : Int) * L - (m : Int) * (m : Int) * K) := by
  induction m with
  | zero => simp [iterTrans]
  | succ n ih =>
    simp only [iterTrans, ih, refl1, refl0, Prod.mk.injEq]
    push_cast
    refine ⟨trivial, by ring, by ring⟩

end OMA.P_mo_352598

open OMA.S_mo_352598 in
/-- Direct integer computations: closed-form dot action by induction, injectivity via adjugate identities, explicit kernel vectors at the critical level. -/
theorem OMA.solution : type_of% @OMA.S_mo_352598.main := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · simp only [bilin2, alpha1, alpha0, delta, rho]; norm_num
  · rintro ⟨k, l, d⟩
    simp only [IsNonCritical, bilin2, wtAdd, wtSmul, rho, delta]
    constructor
    · intro h hk
      apply h 1 one_ne_zero
      subst hk; ring
    · intro hk m hm h
      apply hk
      have : m * (k + 2) = 0 := by linarith
      rcases mul_eq_zero.mp this with h1 | h1
      · exact absurd h1 hm
      · linarith
  · rintro ⟨a, b, c⟩ ⟨x, y, z⟩
    simp only [refl1, refl0, bilin2, Prod.mk.injEq]
    refine ⟨⟨trivial, by ring, trivial⟩, ⟨trivial, by ring, by ring⟩, by ring, by ring⟩
  · intro m k ell d
    simp only [dotIterTrans, wtAdd, wtSub, rho]
    rw [OMA.P_mo_352598.iter_formula]
    simp only [Prod.mk.injEq]
    refine ⟨by ring, by ring, by ring⟩
  · rintro ⟨k, l, d⟩ hnc m hm r h
    have hk : k ≠ -2 := by
      intro hk; apply hnc 1 one_ne_zero
      simp only [bilin2, wtAdd, wtSmul, rho, delta]; subst hk; ring
    simp only [dotIterTrans, wtAdd, wtSub, rho, wtSmul, delta] at h
    rw [OMA.P_mo_352598.iter_formula] at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨-, h2, -⟩ := h
    have : (m : Int) * (k + 2) = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h1
    · have : (1 : Int) ≤ m := by exact_mod_cast hm
      linarith
    · exact hk (by linarith)
  · intro m
    simp only [dotIterTrans, wtAdd, wtSub, rho, wtSmul, delta]
    rw [OMA.P_mo_352598.iter_formula]
    simp only [Prod.mk.injEq]
    refine ⟨by ring, by ring, by ring⟩
  · rintro k ell hk ⟨v0, v1⟩ h
    simp only [singOp1, Prod.mk.injEq] at h ⊢
    obtain ⟨h0, h1⟩ := h
    have hk' : k + 2 ≠ 0 := fun h => hk (by linarith)
    have e1 : (k + 2) * v1 = 0 := by linear_combination h0 + h1
    have hv1 : v1 = 0 := (mul_eq_zero.mp e1).resolve_left hk'
    subst hv1
    exact ⟨by linarith, rfl⟩
  · rintro k ell hk ⟨v0, v1, v2, v3, v4, v5⟩ h
    simp only [singOp2, Prod.mk.injEq] at h ⊢
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
    have hk' : -32 * (k + 2) ≠ 0 := by
      intro h; apply hk; linarith
    have e0 : -32 * (k + 2) * v0 = 0 := by
      linear_combination (16*(-ell + k - 1))*h0 + (16*(-ell + k)*(ell + 3))*h1 + (8*(-ell + k)*(ell + 2)*(-ell + k - 1))*h2 + (-16*(ell + 3))*h3 + (16*(ell + 2)*(-ell + k - 1))*h4 + (-8*(-ell + k)*(ell + 2)*(ell + 3))*h5
    have e1 : -32 * (k + 2) * v1 = 0 := by
      linear_combination (-8)*h0 + (8*(-ell + k))*h1 + (-8)*h3 + (-8*(ell + 2))*h4
    have e2 : -32 * (k + 2) * v2 = 0 := by
      linear_combination (-32)*h0 + (32*(-ell + k))*h1 + (16*(-ell + k)*(-ell + k - 1))*h2 + (-32)*h3 + (32*(-ell + k))*h4 + (-16*(-ell + k)*(ell + 3))*h5
    have e3 : -32 * (k + 2) * v3 = 0 := by
      linear_combination (-32)*h0 + (-32*(ell + 2))*h1 + (-16*(ell + 2)*(-ell + k - 1))*h2 + (-32)*h3 + (-32*(ell + 2))*h4 + (16*(ell + 2)*(ell + 3))*h5
    have e4 : -32 * (k + 2) * v4 = 0 := by
      linear_combination (16*(-ell + k - 1))*h2 + (-16*(ell + 3))*h5
    have e5 : -32 * (k + 2) * v5 = 0 := by
      linear_combination (-16)*h2 + (-16)*h5
    exact ⟨(mul_eq_zero.mp e0).resolve_left hk', (mul_eq_zero.mp e1).resolve_left hk',
      (mul_eq_zero.mp e2).resolve_left hk', (mul_eq_zero.mp e3).resolve_left hk',
      (mul_eq_zero.mp e4).resolve_left hk', (mul_eq_zero.mp e5).resolve_left hk'⟩
  · intro h
    apply h 1 one_ne_zero
    simp only [bilin2, wtAdd, wtSmul, rho, delta]; norm_num
  · exact ⟨(1, 1), by decide, by decide⟩
  · refine ⟨(6, 1, 4, 4, 0, 0), (6, 3, 0, 0, 6, 2), by decide, by decide, ?_⟩
    intro c₁ c₂ h
    simp only [linComb6, Prod.mk.injEq] at h
    omega
