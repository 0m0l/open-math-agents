import OMAStatements.S_mo_489640
import Mathlib

/-! Alternating contracting and expanding horizontal multipliers, combined with
a smooth approximation to the jump on the vertical axis. The alternating
stable-dimension idea is due to Pietro Majer and Jaap Eldering. -/

open OMA.S_mo_489640 Filter Topology
open scoped ContDiff

private noncomputable def height (e x : ℝ) : ℝ := x^2 / (x^2+e)
private noncomputable def step (e c : ℝ) (p : Plane) : Plane := (c*p.1, height e p.1)

private theorem height_smooth {e : ℝ} (he : 0 < e) : ContDiff ℝ ∞ (height e) := by
  unfold height
  apply ContDiff.div
  · fun_prop
  · fun_prop
  · intro x
    positivity

private theorem horizontal (e c : ℝ) (p : Plane) (k : ℕ) :
    ((step e c)^[k] p).1 = c^k * p.1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change c * ((step e c)^[k] p).1 = _
    rw [ih,pow_succ]
    ring

private theorem stable_iff {e c : ℝ} (he : 0 < e) (p : Plane) :
    p ∈ stable (step e c) ↔ p.1 = 0 ∨ |c| < 1 := by
  constructor
  · intro hp
    by_cases hx : p.1 = 0
    · exact Or.inl hx
    right
    have hh := (continuous_fst.tendsto (0:Plane)).comp hp
    have tx : Tendsto (fun k : ℕ ↦ c^k * p.1) atTop (𝓝 0) := by
      change Tendsto (fun k : ℕ ↦ ((step e c)^[k] p).1) atTop (𝓝 (0:ℝ)) at hh
      simpa only [horizontal] using hh
    have hpow := tx.div_const p.1
    exact tendsto_pow_atTop_nhds_zero_iff.mp (by simpa [hx] using hpow)
  · intro h
    have tx : Tendsto (fun k : ℕ ↦ c^k * p.1) atTop (𝓝 0) := by
      rcases h with h|h
      · simp [h]
      · simpa using (tendsto_pow_atTop_nhds_zero_iff.mpr h).mul_const p.1
    have hv := ((height_smooth he).continuous.tendsto 0).comp tx
    have tv : Tendsto (fun k : ℕ ↦ ((step e c)^[k+1] p).2) atTop (𝓝 0) := by
      simpa [Function.iterate_succ_apply',step,horizontal,Function.comp_def,height] using hv
    change Tendsto (fun k : ℕ ↦ (step e c)^[k] p) atTop (𝓝 (0:Plane))
    have first : Tendsto (fun k : ℕ ↦ ((step e c)^[k] p).1) atTop (𝓝 0) := by simpa only [horizontal] using tx
    exact first.prodMk_nhds ((Filter.tendsto_add_atTop_iff_nat 1).mp tv)

private theorem point_fixed {e c : ℝ} (hc : c ≠ 1) (p : Plane) : step e c p = p ↔ p = 0 := by
  constructor
  · intro h
    have hx : c*p.1 = p.1 := congrArg Prod.fst h
    have hz : p.1 = 0 := by
      rcases mul_eq_zero.mp (show (c-1)*p.1 = 0 by linarith) with h | h
      · exact (hc (by linarith)).elim
      · exact h
    have hy : height e p.1 = p.2 := congrArg Prod.snd h
    exact Prod.ext hz (by simpa [height,hz] using hy.symm)
  · rintro rfl
    simp [step,height]

theorem OMA.solution : type_of% @OMA.S_mo_489640.main := by
  let e (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)
  let c (n : ℕ) : ℝ := if Even n then -1 + e n else -1 - e n
  have pos (n) : 0 < e n := by dsimp [e]; positivity
  have le (n) : e n ≤ 1 := by
    dsimp [e]
    exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have small : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have coef : Tendsto c atTop (𝓝 (-1)) := by
    apply Filter.Tendsto.if'
    · simpa using (tendsto_const_nhds (x := (-1:ℝ))).add small
    · simpa using (tendsto_const_nhds (x := (-1:ℝ))).sub small
  refine ⟨fun n ↦ step (e n) (c n), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    exact (contDiff_const.mul contDiff_fst).prodMk ((height_smooth (pos n)).comp contDiff_fst)
  · intro p
    apply Filter.Tendsto.prodMk_nhds
    · simpa [step,limitMap] using coef.mul_const p.1
    · change Tendsto (fun n ↦ p.1^2 / (p.1^2+e n)) _ (𝓝 (if p.1 = 0 then 0 else 1))
      split_ifs with hx
      · simp [hx]
      · have hn : p.1^2 ≠ 0 := pow_ne_zero _ hx
        have hq : Tendsto (fun n ↦ p.1^2 / (p.1^2 + e n)) atTop (𝓝 (p.1^2 / (p.1^2 + 0))) :=
          (tendsto_const_nhds (x:=p.1^2)).div ((tendsto_const_nhds (x:=p.1^2)).add small)
            (by simpa using hn)
        rw [add_zero, div_self hn] at hq
        exact hq
  · intro con
    let p (n : ℕ) : Plane := (e n,0)
    have lim : Tendsto p atTop (𝓝 (0:Plane)) := small.prodMk_nhds tendsto_const_nhds
    have jump := (continuous_snd.continuousAt.comp (x:=0) con).tendsto.comp lim
    have wrong : Tendsto (fun _ : ℕ ↦ (1:ℝ)) atTop (𝓝 0) := by
      simpa [Function.comp_def,p,limitMap,ne_of_gt (pos _)] using jump
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds wrong)
  · intro p
    constructor
    · intro h
      have xx : -p.1 = p.1 := congrArg Prod.fst h
      have hx : p.1=0 := by linarith
      have yy := congrArg Prod.snd h
      exact Prod.ext hx (by simpa [limitMap,hx] using yy.symm)
    · rintro rfl
      simp [limitMap]
  · intro n p
    apply point_fixed
    dsimp [c]
    split_ifs <;> linarith [pos n,le n]
  · intro n
    apply Set.eq_univ_of_forall
    intro p
    apply (stable_iff (pos _) p).mpr
    right
    simp only [c,even_two_mul,ite_true,abs_lt]
    constructor <;> linarith [pos (2*n),le (2*n)]
  · intro n
    ext p
    rw [stable_iff (pos _) p]
    change _ ↔ p.1 = 0
    have h : ¬Even (2*n+1) := by simp
    have cbad : ¬ |c (2*n+1)| < 1 := by
      simp only [c,if_neg h,abs_lt]
      intro hr
      linarith [pos (2*n+1),hr.1]
    simp [cbad]
