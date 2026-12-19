import OMAStatements.S_mo_416120
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_416120.main := by
  classical
  intro E _ _ I hIb hInorm hQ
  letI : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
  let g : E → E → ℝ := fun x y => (inner ℂ x y : ℂ).re
  let J : E →ₗ[ℝ] E :=
    { toFun := fun x => (Complex.I : ℂ) • x
      map_add' := by
        intro x y
        exact smul_add _ _ _
      map_smul' := by
        intro c x
        change (Complex.I : ℂ) • (c • x) = c • ((Complex.I : ℂ) • x)
        exact smul_comm _ _ _ }
  let f : E →ₗᵢ[ℝ] E :=
    { toLinearMap := I
      norm_map' := hInorm }
  have hg_self (x : E) : g x x = ‖x‖ ^ 2 := by
    exact real_inner_self_eq_norm_sq x
  have hg (x y : E) : g (I x) (I y) = g x y := by
    exact f.inner_map_map x y
  have hg_add (u v : E) :
      g (u + v) (u + v) = g u u + 2 * g u v + g v v := by
    exact real_inner_add_add_self u v
  have hg_sub (u v : E) :
      g (u - v) (u - v) = g u u - 2 * g u v + g v v := by
    exact real_inner_sub_sub_self u v
  have hJnorm (x : E) : ‖J x‖ = ‖x‖ := by
    change ‖(Complex.I : ℂ) • x‖ = ‖x‖
    rw [norm_smul, Complex.norm_I, one_mul]
  let e : E ≃ₗ[ℝ] E := LinearEquiv.ofBijective I hIb
  let A : E →ₗ[ℝ] E := e.symm.toLinearMap.comp (J.comp I)
  have hIA (y : E) : I (A y) = J (I y) := by
    change I (e.symm (J (I y))) = J (I y)
    exact e.apply_symm_apply _
  have hAnorm (y : E) : ‖A y‖ = ‖y‖ := by
    calc
      ‖A y‖ = ‖I (A y)‖ := (hInorm (A y)).symm
      _ = ‖J (I y)‖ := by rw [hIA]
      _ = ‖I y‖ := hJnorm _
      _ = ‖y‖ := hInorm y
  have hsq (x y : E) :
      (g (I x) (J (I y))) ^ 2 = (g x (J y)) ^ 2 := by
    have h := hQ x y
    change g (I x) (I x) * g (I y) (I y) - (g (I x) (I y)) ^ 2
        + 3 * (g (I x) (J (I y))) ^ 2
      = g x x * g y y - (g x y) ^ 2 + 3 * (g x (J y)) ^ 2 at h
    rw [hg x x, hg y y, hg x y] at h
    nlinarith
  have habs (x y : E) :
      |g (I x) (J (I y))| = |g x (J y)| := by
    have h := hsq x y
    have h' : |g (I x) (J (I y))| ^ 2 = |g x (J y)| ^ 2 := by
      simpa only [sq_abs] using h
    nlinarith [abs_nonneg (g (I x) (J (I y))), abs_nonneg (g x (J y))]
  have hzero {v : E} (hv : g v v = 0) : v = 0 := by
    have hn : ‖v‖ = 0 := by
      apply sq_eq_zero_iff.mp
      rw [← hg_self]
      exact hv
    exact norm_eq_zero.mp hn
  have hAcase (y : E) : A y = J y ∨ A y = -J y := by
    have h := habs (A y) y
    rw [hIA] at h
    rw [hg_self, hJnorm, hInorm, abs_of_nonneg (sq_nonneg ‖y‖)] at h
    have habs' : |g (A y) (J y)| = ‖y‖ ^ 2 := h.symm
    have hAA : g (A y) (A y) = ‖y‖ ^ 2 := by
      rw [hg_self, hAnorm]
    have hJJ : g (J y) (J y) = ‖y‖ ^ 2 := by
      rw [hg_self, hJnorm]
    rcases (abs_eq (sq_nonneg ‖y‖)).mp habs' with hpos | hneg
    · left
      have hz : g (A y - J y) (A y - J y) = 0 := by
        rw [hg_sub, hAA, hpos, hJJ]
        ring
      exact sub_eq_zero.mp (hzero hz)
    · right
      have hz : g (A y + J y) (A y + J y) = 0 := by
        rw [hg_add, hAA, hneg, hJJ]
        ring
      have hv : A y + J y = 0 := hzero hz
      calc
        A y = (A y + J y) - J y := by simp
        _ = -J y := by rw [hv, zero_sub]
  have hneg_self {v : E} (h : -v = v) : v = 0 := by
    have h2 : (2 : ℝ) • v = 0 := by
      calc
        (2 : ℝ) • v = v + v := two_smul ℝ v
        _ = -v + v := (congrArg (fun w : E => w + v) h).symm
        _ = 0 := neg_add_cancel v
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have hJ_eq_zero {y : E} (h : J y = 0) : y = 0 := by
    change (Complex.I : ℂ) • y = 0 at h
    exact (smul_eq_zero.mp h).resolve_left Complex.I_ne_zero
  have hglobal : (∀ y, A y = J y) ∨ (∀ y, A y = -J y) := by
    by_cases hp : ∃ y : E, y ≠ 0 ∧ A y = J y
    · left
      obtain ⟨a, ha0, ha⟩ := hp
      intro y
      rcases hAcase y with hy | hy
      · exact hy
      · by_cases hy0 : y = 0
        · subst y
          simp
        · exfalso
          rcases hAcase (a + y) with hs | hs
          · have heq : J a - J y = J a + J y := by
              calc
                J a - J y = A (a + y) := by
                  simp only [map_add, ha, hy, sub_eq_add_neg]
                _ = J (a + y) := hs
                _ = J a + J y := by rw [map_add]
            have hny : -J y = J y := by
              apply add_left_cancel (a := J a)
              simpa only [sub_eq_add_neg] using heq
            exact hy0 (hJ_eq_zero (hneg_self hny))
          · have heq : J a - J y = -J a - J y := by
              calc
                J a - J y = A (a + y) := by
                  simp only [map_add, ha, hy, sub_eq_add_neg]
                _ = -J (a + y) := hs
                _ = -J a - J y := by
                  simp only [map_add, neg_add, sub_eq_add_neg]
            have hna : J a = -J a := by
              apply add_right_cancel (b := -J y)
              simpa only [sub_eq_add_neg] using heq
            have hna' : -J a = J a := by
              have h' := congrArg (fun v : E => -v) hna
              simpa using h'
            exact ha0 (hJ_eq_zero (hneg_self hna'))
    · right
      intro y
      rcases hAcase y with hy | hy
      · by_cases hy0 : y = 0
        · subst y
          simp
        · exact (hp ⟨y, hy0, hy⟩).elim
      · exact hy
  have hJI :
      (∀ x, I (J x) = J (I x)) ∨ (∀ x, I (J x) = -J (I x)) := by
    rcases hglobal with hplus | hminus
    · left
      intro x
      have hx := hIA x
      rw [hplus x] at hx
      exact hx
    · right
      intro x
      have hx := hIA x
      rw [hminus x, map_neg] at hx
      have hx' := congrArg (fun v : E => -v) hx
      simpa using hx'
  have hreal (r : ℝ) (x : E) : (r : ℂ) • x = r • x := by
    calc
      (r : ℂ) • x = (r • (1 : ℂ)) • x := by simp
      _ = r • ((1 : ℂ) • x) := smul_assoc _ _ _
      _ = r • x := by simp
  have hdecompC (z : ℂ) (x : E) :
      z • x = (z.re : ℂ) • x + (z.im : ℂ) • J x := by
    calc
      z • x = ((z.re : ℂ) + (z.im : ℂ) * Complex.I) • x := by
        rw [Complex.re_add_im]
      _ = (z.re : ℂ) • x + (z.im : ℂ) • J x := by
        rw [add_smul, mul_smul]
        rfl
  have hdecomp (z : ℂ) (x : E) :
      z • x = z.re • x + z.im • J x := by
    simpa only [hreal] using hdecompC z x
  have hIexpand (z : ℂ) (x : E) :
      I (z • x) = z.re • I x + z.im • I (J x) := by
    rw [hdecomp, map_add, map_smul, map_smul]
  rcases hJI with hlin | hanti
  · left
    intro z x
    calc
      I (z • x) = z.re • I x + z.im • I (J x) := hIexpand z x
      _ = z.re • I x + z.im • J (I x) := by rw [hlin]
      _ = z • I x := by rw [hdecomp]
  · right
    intro z x
    calc
      I (z • x) = z.re • I x + z.im • I (J x) := hIexpand z x
      _ = z.re • I x - z.im • J (I x) := by
        rw [hanti, smul_neg, sub_eq_add_neg]
      _ = (starRingEnd ℂ) z • I x := by
        rw [hdecomp]
        simp [sub_eq_add_neg]
