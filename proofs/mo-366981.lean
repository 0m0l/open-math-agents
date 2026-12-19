import OMAStatements.S_mo_366981
import Mathlib
open OMA.S_mo_366981 Set Filter Topology
private def line (s t : ℂ) : X := ((1,s),(0,t))
private lemma lc (s : ℂ) : Continuous (line s) := by unfold line; fun_prop
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_366981.main) := by
  intro h
  let U : Set X := {x | x.1.1 ≠ 0}
  let f : X → ℂ := fun x => x.1.2 / x.1.1
  have ho : IsOpen U := isOpen_ne_fun (by fun_prop) continuous_const
  have hf : DifferentiableOn ℂ f U := by
    intro x hx
    dsimp [f]
    fun_prop (disch := exact hx)
  have hi : invOn (U ∩ Y) f := by
    intro g x hg hx hy
    have hd : x.1.1*x.2.2-x.1.2*x.2.1 = 0 := hx.2
    apply (div_eq_div_iff hy.1 hx.1).2
    dsimp [mul]
    linear_combination g.1.2 * hd
  obtain ⟨V,hV,hp,_,F,hF,hI,he⟩ := h U ho (by simp [U,p]) f hf hi
  have near : ∀ᶠ s : ℂ in 𝓝 0, line s 0 ∈ V := (show Continuous (fun s : ℂ => line s 0) by unfold line; fun_prop).continuousAt (hV.mem_nhds hp)
  have punct : ∀ᶠ s : ℂ in 𝓝[≠] 0, s ≠ 0 := self_mem_nhdsWithin
  obtain ⟨s,hs,hs0⟩ := ((near.filter_mono nhdsWithin_le_nhds).and punct).exists
  have A : ∀ᶠ t in 𝓝 (0:ℂ), line 0 t ∈ V := (lc 0).continuousAt (hV.mem_nhds hp)
  have B : ∀ᶠ t in 𝓝 (0:ℂ), line s t ∈ V := (lc s).continuousAt (hV.mem_nhds hs)
  have e : ∀ᶠ t in 𝓝[≠] (0:ℂ), F (line 0 t) = F (line s t) := by
    filter_upwards [A.filter_mono nhdsWithin_le_nhds,B.filter_mono nhdsWithin_le_nhds,punct] with t ha hb ht
    let g : X := ((1,s/t),(0,1))
    have m : mul g (line 0 t) = line s t := by simp [mul,g,line,div_mul_cancel₀ _ ht]
    exact (m ▸ hI g (line 0 t) (by simp [g,det]) ha (m.symm ▸ hb)).symm
  have lim (a : ℂ) (ha : line a 0 ∈ V) : Tendsto (fun t => F (line a t)) (𝓝[≠] 0) (𝓝 (F (line a 0))) := ((hF.continuousOn.continuousAt (hV.mem_nhds ha)).comp (lc a).continuousAt).continuousWithinAt
  have eq := tendsto_nhds_unique ((lim 0 hp).congr' e) (lim s hs)
  have val (a : ℂ) (ha : line a 0 ∈ V) : F (line a 0) = a := by
    have yy : line a 0 ∈ Y := by simp [Y,det,line]
    simpa [f,line] using he (x := line a 0) ⟨ha,yy⟩
  exact hs0 ((val s hs).symm.trans (eq.symm.trans (val 0 hp)))
