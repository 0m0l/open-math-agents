import OMAStatements.S_mo_425995
import Mathlib

open OMA.S_mo_425995

namespace OMA.P_mo_425995

variable {K : Type} [Field K]

lemma affine_ne_one {a u v : K} (huv : u ≠ v) (ha : a ≠ v) :
    (a - u) / (a - v) ≠ 1 := by
  intro h
  have e := (div_eq_one_iff_eq (sub_ne_zero.mpr ha)).mp h
  apply huv
  linear_combination -e

lemma cubic_ne {x y : K} (h : y ^ 2 = x ^ 2 * (x + 1))
    (hp : (x,y) ≠ (0,0)) : x ≠ 0 := by
  intro hx
  have hy : y = 0 := by
    simpa [hx] using h
  exact hp (by simp [hx, hy])

lemma cubic_signs {x y : K} (h : y ^ 2 = x ^ 2 * (x + 1)) (hx : x ≠ 0) :
    y + x ≠ 0 ∧ y - x ≠ 0 := by
  have e : (y + x) * (y - x) = x ^ 3 := by linear_combination h
  have nz : (y + x) * (y - x) ≠ 0 := e ▸ pow_ne_zero 3 hx
  exact ⟨fun a => nz (by rw [a, zero_mul]), fun a => nz (by rw [a, mul_zero])⟩

lemma cubic_forward (h2 : (2 : K) ≠ 0) {x y : K}
    (h : y ^ 2 = x ^ 2 * (x + 1)) (hx : x ≠ 0) :
    y + x ≠ 0 ∧ nodalCubicAbel (x,y) ≠ 0 ∧
    nodalCubicAbel (x,y) ≠ 1 ∧ nodalCubicAbelInv (nodalCubicAbel (x,y)) = (x,y) := by
  obtain ⟨hp, hm⟩ := cubic_signs h hx
  let z := (y - x) / (y + x)
  have hd : 1 - z = 2*x/(y+x) := by dsimp [z]; field_simp; ring
  have hs : 1 + z = 2*y/(y+x) := by dsimp [z]; field_simp; ring
  have hzx : 1 - z ≠ 0 := by rw [hd]; exact div_ne_zero (mul_ne_zero h2 hx) hp
  have hx' : 4*z/(1-z)^2 = x := calc
    _ = (y^2-x^2)/x^2 := by dsimp [z] at hd ⊢; rw [hd]; field_simp; ring
    _ = x := by field_simp; linear_combination h
  have hy' : 4*z*(1+z)/(1-z)^3 = y := calc
    _ = (4*z/(1-z)^2)*(y/x) := by
      have he : (1+z)*x = (1-z)*y := by rw [hs, hd]; ring
      field_simp
      linear_combination 4*z*he
    _ = y := by rw [hx']; field_simp
  refine ⟨hp, div_ne_zero hm hp, ?_, ?_⟩
  · intro e
    exact hzx (by change z = 1 at e; rw [e, sub_self])
  · exact Prod.ext hx' hy'

end OMA.P_mo_425995

open OMA.P_mo_425995

theorem OMA.solution : type_of% @OMA.S_mo_425995.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro K _ u v huv
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro p
      cases p with
      | none => simp [nodalAbelMap]
      | some a => exact div_ne_zero (sub_ne_zero.mpr a.2.1) (sub_ne_zero.mpr a.2.2)
    · intro p q h
      cases p with
      | none =>
        cases q with
        | none => rfl
        | some b => exact False.elim (affine_ne_one huv b.2.2 h.symm)
      | some a =>
        cases q with
        | none => exact False.elim (affine_ne_one huv a.2.2 h)
        | some b =>
          change (a.val-u)/(a.val-v) = (b.val-u)/(b.val-v) at h
          have e := (div_eq_div_iff (sub_ne_zero.mpr a.2.2) (sub_ne_zero.mpr b.2.2)).mp h
          have f : (a.val-b.val)*(u-v) = 0 := by linear_combination e
          have g : a.val = b.val := sub_eq_zero.mp ((mul_eq_zero.mp f).resolve_right (sub_ne_zero.mpr huv))
          exact congrArg some (Subtype.ext g)
    · intro z hz
      refine ⟨fun e => e.symm, ?_⟩
      intro h1
      have hn : z-1 ≠ 0 := sub_ne_zero.mpr h1
      have hvu : v-u ≠ 0 := sub_ne_zero.mpr (Ne.symm huv)
      have hu : nodalAbelInvVal u v z-u = z*(v-u)/(z-1) := by
        unfold nodalAbelInvVal
        field_simp
        ring
      have hv : nodalAbelInvVal u v z-v = (v-u)/(z-1) := by
        unfold nodalAbelInvVal
        field_simp
        ring
      refine ⟨sub_ne_zero.mp (hu ▸ div_ne_zero (mul_ne_zero hz hvu) hn),
        sub_ne_zero.mp (hv ▸ div_ne_zero hvu hn), ?_⟩
      rw [hu, hv]
      field_simp
    · intro a b c ha hav hb hbv hc
      constructor
      · intro h
        have e := (div_eq_div_iff (sub_ne_zero.mpr hb.symm) (sub_ne_zero.mpr hbv.symm)).mp
          (mul_left_cancel₀ hc h)
        have f : (a-b)*(u-v) = 0 := by linear_combination e
        exact sub_eq_zero.mp ((mul_eq_zero.mp f).resolve_right (sub_ne_zero.mpr huv))
      · rintro rfl
        simp [sub_ne_zero.mpr ha.symm, sub_ne_zero.mpr hav.symm]
    · intro t1 t2 h1 h2 h12
      have e1 := sub_ne_zero.mpr h1
      have e2 := sub_ne_zero.mpr h2
      have e12 := sub_ne_zero.mpr h12
      refine ⟨?_, div_ne_zero (sub_ne_zero.mpr huv) (mul_ne_zero e1 e2)⟩
      field_simp
      ring
  · intro K _ h2
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro t
      unfold OnNodalCubic nodalCubicNorm
      dsimp
      ring
    · intro t
      constructor
      · intro h
        have e : t^2-1 = 0 := congrArg Prod.fst h
        have f : (t-1)*(t+1) = 0 := by linear_combination e
        rcases mul_eq_zero.mp f with f | f
        · exact Or.inl (sub_eq_zero.mp f)
        · right
          linear_combination f
      · rintro (rfl | rfl) <;> simp [nodalCubicNorm]
    · rintro ⟨x,y⟩ h hp
      change y^2 = x^2*(x+1) at h
      have hx := cubic_ne h hp
      have e : (y/x)^2-1 = x := by field_simp; linear_combination h
      refine ⟨hx, Prod.ext e ?_⟩
      change y/x*((y/x)^2-1) = y
      rw [e]
      field_simp
    · rintro ⟨x,y⟩ h hp
      exact cubic_forward h2 h (cubic_ne h hp)
    · intro z hz h1
      have hn : 1-z ≠ 0 := sub_ne_zero.mpr h1.symm
      have h4 : (4 : K) ≠ 0 := by
        have e : (4 : K) = 2*2 := by ring
        rw [e]; exact mul_ne_zero h2 h2
      have h8 : (8 : K) ≠ 0 := by
        have e : (8 : K) = 2*4 := by ring
        rw [e]; exact mul_ne_zero h2 h4
      refine ⟨?_, ?_, ?_⟩
      · unfold OnNodalCubic nodalCubicAbelInv
        dsimp
        field_simp
        ring
      · intro h
        exact div_ne_zero (mul_ne_zero h4 hz) (pow_ne_zero 2 hn) (congrArg Prod.fst h)
      · unfold nodalCubicAbel nodalCubicAbelInv
        dsimp
        have e : 4*z*(1+z)/(1-z)^3 + 4*z/(1-z)^2 = 8*z/(1-z)^3 := by
          field_simp
          ring
        rw [e]
        field_simp
        ring
  · intro S J JT alpha atilde proj h hInj s t e
    apply hInj
    rw [← h s, ← h t, e]
  · intro K _ h2 x y z h
    have h4 : (4 : K) ≠ 0 := by
      rw [show (4 : K) = 2*2 by ring]
      exact mul_ne_zero h2 h2
    obtain ⟨hx,hy,hz⟩ := h
    exact ⟨by simpa [h4] using hx, by simpa [h4] using hy, by simpa [h4] using hz⟩
  · intro x y z h
    unfold OnFermatQuartic at h
    have hx : 0 ≤ x^4 := by positivity
    have hy : 0 ≤ y^4 := by positivity
    have hz : 0 ≤ z^4 := by positivity
    have ex : x^4 = 0 := by linarith
    have ey : y^4 = 0 := by linarith
    have ez : z^4 = 0 := by linarith
    exact ⟨by simpa using ex, by simpa using ey, by simpa using ez⟩
