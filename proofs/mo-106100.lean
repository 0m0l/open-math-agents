import OMAStatements.S_mo_106100
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_106100.main) := by
  intro h
  dsimp only at h
  have h1 := h (a := ((1 : ℂ), (0 : ℂ))) rfl
  rw [SetLike.mem_coe] at h1
  generalize hq : ((1 : ℂ), (0 : ℂ)) = q at h1
  have key : q.1 = q.2 := by
    clear hq h
    induction h1 using Submodule.span_induction with
    | mem p hp =>
      obtain ⟨c, v, -, hev, hd, rfl⟩ := hp
      have hev' : (fun t => (c t).im) =ᶠ[nhds 0] fun _ => (0 : ℝ) := by
        filter_upwards [hev] with t ht
        obtain ⟨g, -, hg⟩ := ht
        rw [hg, ← Complex.ofReal_div, Complex.ofReal_im]
      have hd' : HasDerivAt (fun t => (c t).im) v.im 0 := by
        have := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd
        exact this
      have h0' : HasDerivAt (fun t => (c t).im) 0 0 :=
        (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev'
      have him := hd'.unique h0'
      apply Complex.ext <;> simp [him]
    | zero => rfl
    | add x y _ _ hx hy => simp [hx, hy]
    | smul a x _ hx => simp [hx]
  rw [← hq] at key
  simp at key
