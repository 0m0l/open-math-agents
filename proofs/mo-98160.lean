import OMAStatements.S_mo_98160
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting

-- Credit: @NotAnonymous33

/-!
# Smooth subduction and split differentials need not give manifold pullbacks

Source: David Roberts, https://mathoverflow.net/questions/98160.

Use the countable product of F(z,t) = ‖z‖² - exp(t). A global smooth
section is explicit and the vertical derivative never vanishes.
In the pullback over zero all complex coordinates are nonzero.
Run the nth unit circle once between 1/(n+2) and 1/(n+1), holding
the other coordinates fixed. This is a smooth product plot, even
at zero. Every short initial return ending at 1/(n+1) already winds
in coordinate n. A contraction would admit a continuous logarithm on
its parameter plane. The three constant edges force zero logarithm,
while the lifted winding edge ends at 2πi.
-/

namespace SplitMap

open OMA.S_mo_98160 Set
open scoped ContDiff
noncomputable section

def F (p : Block) : ℝ := ‖p.1‖^2 - Real.exp p.2

def sect (y : ℝ) : Block := ((↑(y+1) : ℂ), Real.log ((y+1)^2-y))

lemma quad (y : ℝ) : 0 < (y+1)^2-y := by
  nlinarith [sq_nonneg (y+1/2)]

lemma regular : ContDiff ℝ ∞ F :=
  (contDiff_fst.norm_sq ℝ).sub contDiff_snd.exp

lemma section_smooth : ContDiff ℝ ∞ sect := by
  unfold sect
  apply ContDiff.prodMk
  · exact Complex.ofRealCLM.contDiff.comp (contDiff_id.add contDiff_const)
  · apply ContDiff.log (by fun_prop)
    exact fun y => (quad y).ne'

lemma section_right : Function.RightInverse sect F := by
  intro y
  simp only [F, sect, Real.exp_log (quad y), Complex.norm_real, Real.norm_eq_abs, sq_abs]
  ring

lemma split_at (p : Block) : ∃ L : ℝ →L[ℝ] Block,
    Function.RightInverse L (fderiv ℝ F p) := by
  let u : Block := (0,1)
  have h : HasDerivAt (fun t : ℝ => (p.1,t)) u p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' _)
  have h' : HasDerivAt (fun t : ℝ => F (p.1,t)) (-Real.exp p.2) p.2 :=
    (Real.hasDerivAt_exp p.2).const_sub (‖p.1‖^2)
  have hd : fderiv ℝ F p u = -Real.exp p.2 :=
    (((regular.differentiable (by simp)) p).hasFDerivAt.comp_hasDerivAt (l := F) p.2 h).unique h'
  let w := (-Real.exp p.2)⁻¹ • u
  have hw : fderiv ℝ F p w = 1 := by
    unfold w
    rw [map_smul, hd, smul_eq_mul,
      inv_mul_cancel₀ (neg_ne_zero.mpr (Real.exp_pos _).ne')]
  refine ⟨(ContinuousLinearMap.id ℝ ℝ).smulRight w, ?_⟩
  intro x
  change fderiv ℝ F p (x • w) = x
  rw [map_smul,hw,smul_eq_mul,mul_one]

def phase (n : ℕ) (s : ℝ) : ℝ :=
  Real.smoothTransition (((n:ℝ)+1)*(((n:ℝ)+2)*s-1))

def angle (n : ℕ) (s : ℝ) : ℂ :=
  (↑(2 * Real.pi * phase n s) : ℂ) * Complex.I

def path (s : ℝ) : Source :=
  fun n => (Complex.exp (angle n s), 0)

def time (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)

lemma angle_smooth (n : ℕ) : ContDiff ℝ ∞ (angle n) := by
  have h : ContDiff ℝ ∞ (phase n) := Real.smoothTransition.contDiff.comp (by fun_prop)
  exact (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul h)).mul contDiff_const

lemma path_smooth (n : ℕ) : ContDiff ℝ ∞ (fun s => path s n) := by
  have hh := angle_smooth n
  unfold path
  fun_prop

lemma path_mem (s : ℝ) : path s ∈ fiber F := by
  intro n
  simp only [F, path, angle, Complex.norm_exp_ofReal_mul_I, Real.exp_zero, one_pow, sub_self]

lemma at_zero (n : ℕ) : angle n 0 = 0 := by
  have h : phase n 0 = 0 := Real.smoothTransition.zero_of_nonpos (by
    have := Nat.cast_nonneg (α := ℝ) n
    linarith)
  simp [angle,h]

lemma at_time {n j : ℕ} (h : n ≤ j) :
    angle j (time n) = 2 * Real.pi * Complex.I := by
  have he : phase j (time n) = 1 := by
    apply Real.smoothTransition.one_of_one_le
    unfold time
    have hj : (n:ℝ) ≤ j := by exact_mod_cast h
    have h₀ := Nat.cast_nonneg (α := ℝ) n
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr hj) (Nat.cast_nonneg (α := ℝ) j)]
  simp [angle,he]

lemma returns (n : ℕ) : path (time n) = path 0 := by
  funext j
  by_cases h : n ≤ j
  · simp [path,at_time h,at_zero,Complex.exp_two_pi_mul_I]
  · have he : phase j (time n) = 0 := by
      apply Real.smoothTransition.zero_of_nonpos
      apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
      have hj : (j:ℝ)+1 ≤ n := by exact_mod_cast Nat.lt_of_not_ge h
      unfold time
      field_simp
      linarith
    have hz : angle j (time n) = 0 := by simp [angle, he]
    simp [path,hz,at_zero]


lemma constant_lift (g : ℝ → ℂ) (hg : Continuous g) (he : ∀ s, Complex.exp (g s) = 1)
    (h₀ : g 0 = 0) : ∀ s, g s = 0 := by
  let one : C(ℝ,ℂ) := ⟨fun _ => 1,continuous_const⟩
  obtain ⟨f, _, hu⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
      one (a₀ := (0:ℝ)) (e₀ := 0) Complex.exp_zero (fun _ => one_ne_zero)
  have h₁ : (⟨g,hg⟩ : C(ℝ,ℂ)) = f := hu _ ⟨h₀, funext he⟩
  have h₂ : (⟨fun _ => 0,continuous_const⟩ : C(ℝ,ℂ)) = f :=
    hu _ ⟨rfl, funext (fun _ => Complex.exp_zero)⟩
  intro s
  exact DFunLike.congr_fun (h₁.trans h₂.symm) s

set_option maxHeartbeats 780000 in
lemma winds (n : ℕ) : ¬ contracts F path (time n) := by
  rintro ⟨H,hc,hf,hs,he,hb⟩
  let q : C(ℝ × ℝ,ℂ) := ⟨fun u => (H u n).1, (continuous_apply n |>.comp hc).fst⟩
  have hn : ∀ p, q p ∈ ({0} : Set ℂ)ᶜ := by
    intro p
    change (H p n).1 ≠ 0
    intro hz
    have h : ‖(H p n).1‖^2 - Real.exp (H p n).2 = 0 := hf p n
    rw [hz,norm_zero] at h
    linarith [Real.exp_pos (H p n).2]
  have hp : (path 0 n).1 = 1 := by simp [path,at_zero]
  have hq (t : ℝ) : q (t,0) = 1 ∧ q (t,1) = 1 := by
    change (H (t,0) n).1 = 1 ∧ (H (t,1) n).1 = 1
    rw [(hb t).1, (hb t).2]
    exact ⟨hp,hp⟩
  obtain ⟨L,⟨hz,hl⟩,_⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    q (a₀ := (0,0)) (e₀ := 0) (Complex.exp_zero.trans (hq 0).1.symm) hn
  have hL (u) : Complex.exp (L u) = q u := congrFun hl u
  have left (t : ℝ) : L (t,0) = 0 :=
    constant_lift (fun t => L (t,0)) (by fun_prop)
      (fun s => (hL _).trans (hq s).1) hz t
  have top (s : ℝ) : L (1,s) = 0 := by
    apply constant_lift (fun r => L (1,r)) (by fun_prop) _ (left 1) s
    intro r
    rw [hL]
    change (H (1,r) n).1 = 1
    rw [he,hp]
  have right : L (0,1) = 0 := by
    have h := constant_lift (fun t => L (1-t,1)) (by fun_prop)
      (fun t => (hL _).trans (hq _).2) (by simpa using top 1) 1
    simpa using h
  let a := fun s => angle n (time n * Real.smoothTransition s)
  have ha : Continuous a := (angle_smooth n).continuous.comp
    (continuous_const.mul Real.smoothTransition.continuous)
  have ha₀ : a 0 = 0 := by simp [a,at_zero]
  have ha₁ : a 1 = 2 * Real.pi * Complex.I := by simpa [a] using at_time (le_refl n)
  have hbot (s : ℝ) : Complex.exp (L (0,s) - a s) = 1 := by
    rw [Complex.exp_sub, hL]
    change (H (0,s) n).1 / _ = 1
    rw [hs]
    exact div_self (Complex.exp_ne_zero (a s))
  have h := constant_lift (fun s => L (0,s) - a s) (by fun_prop)
    hbot (by rw [hz,ha₀,sub_self]) 1
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [right, ha₁, zero_sub, neg_eq_zero] at h
  exact (mul_ne_zero (mul_ne_zero two_ne_zero hπ) Complex.I_ne_zero) h

end
end SplitMap

open SplitMap in
theorem OMA.solution : type_of% @OMA.S_mo_98160.main := by
  refine ⟨F, sect, regular, section_smooth, section_right, split_at, path,
    path_smooth, path_mem, ?_⟩
  intro ε hε
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hε
  exact ⟨time n, by unfold time; positivity, hn, returns n, winds n⟩
