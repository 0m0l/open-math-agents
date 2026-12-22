import OMAStatements.S_mo_378384
import Mathlib
open OMA.S_mo_378384 Set
theorem OMA.solution : type_of% @OMA.S_mo_378384.main := by
  have hv : Prod.swap '' horizontal = vertical := by ext ⟨x,y⟩; simp [horizontal,vertical, Set.image_swap_prod]
  refine ⟨hv, ?_, ?_⟩
  · let e := Homeomorph.prodComm Circle Circle
    change e '' (interior horizontal)ᶜ = _
    rw [e.image_compl, e.image_interior]
    exact congrArg (fun s => (interior s)ᶜ) hv
  rintro ⟨H,h0,-,h1⟩
  let F : C(unitInterval × Circle,Circle) := ⟨fun p => (H (unitInterval.symm p.1,(p.2,1))).1, by fun_prop⟩
  have hr (z : Circle) : 0 ≤ ((F (0,z) : Circle) : ℂ).re := by
    have h : H (1,(z,1)) ∈ vertical := h1 ▸ mem_image_of_mem _ (show (z,1) ∈ horizontal by simp [horizontal, semicircle])
    simpa [F,semicircle] using h.1
  let f : C(Circle,ℝ) := ⟨fun z => Complex.arg (F (0,z)), continuous_iff_continuousAt.mpr fun z =>
    (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.mpr (by
      by_contra! hn
      exact Circle.coe_ne_zero (F (0,z)) (Complex.ext (le_antisymm hn.1 (hr z)) hn.2)))).comp
      (f := fun w : Circle => (F (0,w) : ℂ)) (by fun_prop)⟩
  have hf : ∀ z, F (0,z) = Circle.exp (f z) := fun z => by simp [f]
  let L := Circle.isCoveringMap_exp.liftHomotopy F f hf
  let g : Circle → ℝ := fun z => L (1,z)
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hs (z : Circle) : Circle.exp (g z) = z := by
    have hh := Circle.isCoveringMap_exp.liftHomotopy_lifts F f hf
    simpa [g,L,F,h0,Function.comp_def] using congrFun hh (1,z)
  obtain ⟨m,hm,hmax⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hg.continuousOn
  have he : g ∘ Circle.exp = id := by
    apply Circle.isCoveringMap_exp.eq_of_comp_eq (a := g m) (hg.comp Circle.exp.continuous) continuous_id
    · exact funext fun x => hs _
    · exact congrArg g (hs m)
  have h : g (Circle.exp (g m + 1)) ≤ g m := hmax (mem_univ _)
  have he' : g (Circle.exp (g m + 1)) = g m + 1 := congrFun he _
  linarith
