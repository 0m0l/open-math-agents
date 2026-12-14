import OMAStatements.S_mo_482961
import Mathlib

namespace OMA.W243

section
variable {E : Type} [AddCommGroup E] [Module ℂ E] (c : InnerProductSpace.Core ℂ E)

theorem L1 (x y : E) : c.inner (x + y) (x + y)
    = c.inner x x + c.inner x y + c.inner y x + c.inner y y :=
  @InnerProductSpace.Core.inner_add_add_self ℂ E _ _ _ c.toCore x y

theorem L2 (x y : E) : c.inner (x - y) (x - y)
    = c.inner x x - c.inner x y - c.inner y x + c.inner y y :=
  @InnerProductSpace.Core.inner_sub_sub_self ℂ E _ _ _ c.toCore x y

theorem Lsym (x y : E) : RCLike.re (c.inner x y) = RCLike.re (c.inner y x) :=
  @InnerProductSpace.Core.inner_re_symm ℂ E _ _ _ c.toCore x y

theorem Lsub (x y z : E) : c.inner (x - y) z = c.inner x z - c.inner y z :=
  @InnerProductSpace.Core.inner_sub_left ℂ E _ _ _ c.toCore x y z

theorem Lnn (x : E) : 0 ≤ RCLike.re (c.inner x x) := c.re_inner_nonneg x

theorem LCS (x y : E) : ‖c.inner x y‖ ^ 2 ≤ RCLike.re (c.inner x x) * RCLike.re (c.inner y y) := by
  have h1 := @InnerProductSpace.Core.inner_mul_inner_self_le ℂ E _ _ _ c.toCore x y
  have h2 := @InnerProductSpace.Core.norm_inner_symm ℂ E _ _ _ c.toCore x y
  change ‖c.inner x y‖ * ‖c.inner y x‖ ≤ _ at h1
  change ‖c.inner x y‖ = ‖c.inner y x‖ at h2
  rw [← h2] at h1
  rw [sq]; exact h1

theorem Lpolar (x y : E) : RCLike.re (c.inner (x + y) (x + y)) - RCLike.re (c.inner (x - y) (x - y))
    = 4 * RCLike.re (c.inner x y) := by
  rw [L1, L2]
  have := Lsym c x y
  simp only [map_add, map_sub] at *
  linarith

theorem Lpara (x y : E) : RCLike.re (c.inner (x + y) (x + y)) + RCLike.re (c.inner (x - y) (x - y))
    = 2 * (RCLike.re (c.inner x x) + RCLike.re (c.inner y y)) := by
  rw [L1, L2]
  simp only [map_add, map_sub]
  ring

end

theorem aux : type_of% @OMA.S_mo_482961.main := by
  intro X H c cn k kn ε _hcomp hk hkn heq hε hlim z w
  obtain ⟨a, b, ha, hb, hab⟩ := heq 0
  have hsq : ∀ (d : InnerProductSpace.Core ℂ H) (x : H),
      OMA.S_mo_482961.nrm d x ^ 2 = RCLike.re (d.inner x x) :=
    fun d x => Real.sq_sqrt (Lnn d x)
  have h0 : ∀ x : H, a ^ 2 * RCLike.re (c.inner x x) ≤ RCLike.re ((cn 0).inner x x) := by
    intro x
    have h1 := (hab x).1
    have h2 : (a * OMA.S_mo_482961.nrm c x) ^ 2 ≤ OMA.S_mo_482961.nrm (cn 0) x ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg ha.le (Real.sqrt_nonneg _)) h1 2
    rw [mul_pow, hsq, hsq] at h2
    exact h2
  have hd : ∀ (n : ℕ) (x : H), |RCLike.re ((cn n).inner x x) - RCLike.re ((cn 0).inner x x)|
      ≤ ε n * RCLike.re (c.inner x x) := by
    intro n x
    have := hε n x
    rw [hsq, hsq, hsq] at this
    exact this
  have ha2 : 0 < a ^ 2 := by positivity
  set K := RCLike.re (c.inner (k w) (k w)) with hK
  set M := 4 * K / (a ^ 2) ^ 2 with hM
  have hev : ∀ᶠ n in Filter.atTop, ε n ≤ a ^ 2 / 2 :=
    hlim.eventually_le_const (by positivity)
  have hbound : ∀ᶠ n in Filter.atTop,
      ‖((kn n w : H) : X → ℂ) z - ((kn 0 w : H) : X → ℂ) z‖
        ≤ Real.sqrt (RCLike.re (c.inner (k z) (k z)) * (|ε n| * M / a ^ 2)) := by
    filter_upwards [hev] with n hn
    set x := kn n w with hx
    set e := kn n w - kn 0 w with he
    have hPe := Lnn c e
    have hPx := Lnn c x
    -- bound on P x
    have hxM : RCLike.re (c.inner x x) ≤ M := by
      have h1 : RCLike.re ((cn n).inner x x) = RCLike.re (c.inner (k w) x) := by
        rw [hkn n w x, hk w x]
      have h2 := LCS c (k w) x
      have h3 : RCLike.re (c.inner (k w) x) ≤ ‖c.inner (k w) x‖ := RCLike.re_le_norm _
      have h4 := hd n x
      have h5 := h0 x
      have h6 := (abs_le.mp h4).1
      set q := RCLike.re (c.inner x x) with hq
      set r := ‖c.inner (k w) x‖ with hr
      have hr0 : 0 ≤ r := norm_nonneg _
      have h7 : a ^ 2 / 2 * q ≤ r := by nlinarith
      have h8 : (a ^ 2 / 2 * q) ^ 2 ≤ r ^ 2 :=
        pow_le_pow_left₀ (by positivity) h7 2
      rcases eq_or_lt_of_le hPx with h9 | h9
      · rw [← h9, hM]
        have : 0 ≤ K := Lnn c (k w)
        positivity
      · have h10 : (a ^ 2) ^ 2 / 4 * q * q ≤ K * q := by nlinarith
        have h11 : (a ^ 2) ^ 2 / 4 * q ≤ K := le_of_mul_le_mul_right h10 h9
        rw [hM, le_div_iff₀ (by positivity)]
        linarith
    -- main estimate
    have hmain : a ^ 2 * RCLike.re (c.inner e e) ≤ |ε n| * M := by
      have h1 : RCLike.re ((cn 0).inner e e)
          = RCLike.re ((cn 0).inner x e) - RCLike.re ((cn n).inner x e) := by
        have hs := Lsub (cn 0) x (kn 0 w) e
        have hn' : (cn n).inner x e = (e : X → ℂ) w := hkn n w e
        rw [hkn 0 w e] at hs
        rw [hs, hn']; simp
      have p0 := Lpolar (cn 0) x e
      have pn := Lpolar (cn n) x e
      have d1 := (abs_le.mp (hd n (x + e))).1
      have d2 := (abs_le.mp (hd n (x - e))).2
      have pp := Lpara c x e
      have h5 := h0 e
      have hA := Lnn c (x + e)
      have hB := Lnn c (x - e)
      have hle : ε n ≤ |ε n| := le_abs_self _
      have hM0 : 0 ≤ M := le_trans hPx hxM
      have e1 : ε n * RCLike.re (c.inner e e) ≤ a ^ 2 / 2 * RCLike.re (c.inner e e) :=
        mul_le_mul_of_nonneg_right hn hPe
      have e2 : ε n * RCLike.re (c.inner x x) ≤ |ε n| * M := by
        calc ε n * RCLike.re (c.inner x x) ≤ |ε n| * RCLike.re (c.inner x x) :=
              mul_le_mul_of_nonneg_right hle hPx
          _ ≤ |ε n| * M := mul_le_mul_of_nonneg_left hxM (abs_nonneg _)
      have e3 : ε n * (RCLike.re (c.inner (x + e) (x + e)) + RCLike.re (c.inner (x - e) (x - e)))
          = 2 * (ε n * RCLike.re (c.inner x x)) + 2 * (ε n * RCLike.re (c.inner e e)) := by
        rw [pp]; ring
      have e4 : 0 ≤ |ε n| * M := mul_nonneg (abs_nonneg _) hM0
      nlinarith
    have hval : ((kn n w : H) : X → ℂ) z - ((kn 0 w : H) : X → ℂ) z = c.inner (k z) e := by
      rw [hk z e, he]; simp
    rw [hval]
    apply Real.le_sqrt_of_sq_le
    refine le_trans (LCS c (k z) e) ?_
    apply mul_le_mul_of_nonneg_left _ (Lnn c (k z))
    rw [le_div_iff₀ ha2]
    linarith
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun n => norm_nonneg _) hbound ?_
  have h1 : Filter.Tendsto (fun n => RCLike.re (c.inner (k z) (k z)) * (|ε n| * M / a ^ 2))
      Filter.atTop (nhds (RCLike.re (c.inner (k z) (k z)) * (|(0:ℝ)| * M / a ^ 2))) :=
    ((hlim.abs.mul_const M).div_const _).const_mul _
  have h2 := (Real.continuous_sqrt.tendsto _).comp h1
  simpa [Function.comp_def] using h2

end OMA.W243

theorem OMA.solution : type_of% @OMA.S_mo_482961.main := OMA.W243.aux
