import OMAStatements.S_mo_44753
import Mathlib

open Filter OMA.S_mo_44753
open scoped Topology

namespace OMA.P_mo_44753

-- Before a cancellation, the coefficients are the value and derivative at zero.
private theorem regular {f : Expr} {a b : ℂ} {used : Bool} (h : DualEval f a b used) :
    used = false → f.eval 0 = a ∧ HasDerivAt f.eval b 0 := by
  induction h with
  | var =>
    intro _
    exact ⟨rfl, hasDerivAt_id 0⟩
  | const c =>
    intro _
    exact ⟨rfl, hasDerivAt_const 0 c⟩
  | add hf hg ihf ihg =>
    intro hu
    obtain ⟨huf, hug⟩ := Bool.or_eq_false_iff.mp hu
    obtain ⟨hvf, hdf⟩ := ihf huf
    obtain ⟨hvg, hdg⟩ := ihg hug
    exact ⟨by simp only [Expr.eval, hvf, hvg], hdf.add hdg⟩
  | neg hf ih =>
    intro hu
    obtain ⟨hv, hd⟩ := ih hu
    exact ⟨by simp only [Expr.eval, hv], hd.neg⟩
  | mul hf hg ihf ihg =>
    intro hu
    obtain ⟨huf, hug⟩ := Bool.or_eq_false_iff.mp hu
    obtain ⟨hvf, hdf⟩ := ihf huf
    obtain ⟨hvg, hdg⟩ := ihg hug
    exact ⟨by simp only [Expr.eval, hvf, hvg],
      by simpa only [Expr.eval, hvf, hvg] using hdf.fun_mul hdg⟩
  | div hf hg hc ihf ihg =>
    intro hu
    obtain ⟨huf, hug⟩ := Bool.or_eq_false_iff.mp hu
    obtain ⟨hvf, hdf⟩ := ihf huf
    obtain ⟨hvg, hdg⟩ := ihg hug
    exact ⟨by simp only [Expr.eval, hvf, hvg],
      by simpa only [Expr.eval, hvf, hvg] using hdf.fun_div hdg (hvg ▸ hc)⟩
  | cancel =>
    intro hu
    cases hu
  | exp hf ih =>
    intro hu
    obtain ⟨hv, hd⟩ := ih hu
    exact ⟨by simp only [Expr.eval, hv], by simpa only [Expr.eval, hv] using hd.cexp⟩
  | log hf ha ih =>
    intro hu
    obtain ⟨hv, hd⟩ := ih hu
    exact ⟨by simp only [Expr.eval, hv],
      by simpa only [Expr.eval, hv] using hd.clog (hv ▸ ha)⟩

private theorem cancel_limit {f g : ℂ → ℂ} {b d : ℂ} (hvf : f 0 = 0) (hvg : g 0 = 0)
    (hdf : HasDerivAt f b 0) (hdg : HasDerivAt g d 0) (hd : d ≠ 0) :
    Tendsto (fun z => f z / g z) (𝓝[≠] 0) (𝓝 (b / d)) := by
  have hsf : Tendsto (fun z => f z / z) (𝓝[≠] 0) (𝓝 b) := by
    simpa only [zero_add, hvf, sub_zero, smul_eq_mul, inv_mul_eq_div] using hdf.tendsto_slope_zero
  have hsg : Tendsto (fun z => g z / z) (𝓝[≠] 0) (𝓝 d) := by
    simpa only [zero_add, hvg, sub_zero, smul_eq_mul, inv_mul_eq_div] using hdg.tendsto_slope_zero
  have hne : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ≠ 0 := self_mem_nhdsWithin
  exact (hsf.div hsg hd).congr' (hne.mono fun z hz => div_div_div_cancel_right₀ hz _ _)

theorem correct {f : Expr} {a b : ℂ} {used : Bool} (h : DualEval f a b used) :
    (∀ᶠ z in 𝓝[≠] (0 : ℂ), f.DefinedAt z) ∧ Tendsto f.eval (𝓝[≠] 0) (𝓝 a) := by
  induction h with
  | var =>
    exact ⟨Eventually.of_forall fun _ => trivial, tendsto_id.mono_left nhdsWithin_le_nhds⟩
  | const =>
    exact ⟨Eventually.of_forall fun _ => trivial, tendsto_const_nhds⟩
  | add hf hg ihf ihg =>
    exact ⟨ihf.1.and ihg.1, ihf.2.add ihg.2⟩
  | neg hf ih =>
    exact ⟨ih.1, ih.2.neg⟩
  | mul hf hg ihf ihg =>
    exact ⟨ihf.1.and ihg.1, ihf.2.mul ihg.2⟩
  | div hf hg hc ihf ihg =>
    exact ⟨ihf.1.and (ihg.1.and (ihg.2.eventually_ne hc)), ihf.2.div ihg.2 hc⟩
  | cancel hf hg hd ihf ihg =>
    obtain ⟨hvf, hdf⟩ := regular hf rfl
    obtain ⟨hvg, hdg⟩ := regular hg rfl
    have hne : ∀ᶠ z in 𝓝[≠] (0 : ℂ), _ ≠ (0 : ℂ) := hdg.eventually_ne hd
    exact ⟨ihf.1.and (ihg.1.and hne), cancel_limit hvf hvg hdf hdg hd⟩
  | exp hf ih =>
    exact ⟨ih.1, Complex.continuous_exp.continuousAt.tendsto.comp ih.2⟩
  | log hf ha ih =>
    exact ⟨ih.1.and (ih.2.eventually (Complex.isOpen_slitPlane.eventually_mem ha)), ih.2.clog ha⟩

end OMA.P_mo_44753

theorem OMA.solution : type_of% @OMA.S_mo_44753.main := by
  intro f a b used h
  exact OMA.P_mo_44753.correct h
