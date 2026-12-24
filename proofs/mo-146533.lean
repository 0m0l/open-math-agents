import OMAStatements.S_mo_146533
import Mathlib
open OMA.S_mo_146533 Filter Topology

 theorem OMA.solution : type_of% @OMA.S_mo_146533.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold act shear
    fun_prop
  · intro p
    simp [act, shear]
  · intro g h p
    ext <;> simp [act, shear] <;> ring
  · intro g
    simp [act, shear, Prod.ext_iff]
  · rfl
  · intro g hg p hp
    simpa [S, act, hg] using hp
  · intro g ⟨q, ⟨p, hp, he⟩, hq⟩
    have hp' : p.1 = 0 := hp
    have hq' : q.1 = 0 := hq
    have := congrArg Prod.fst he
    simpa [act, hp', hq'] using this
  · refine ⟨Homeomorph.refl M, ?_, ?_, ?_⟩
    · intro t p
      simp [act, shear]
    · exact contDiff_id
    · exact contDiff_id
  · intro b
    have hf := hasFDerivAt_fst (𝕜 := ℝ) (p := (0 : N))
    have hs := hasFDerivAt_snd (𝕜 := ℝ) (p := (0 : N))
    have hh := hf.prodMk (hs.add ((hf.pow 2).const_mul b))
    have heq : HasFDerivAt (shear b) (ContinuousLinearMap.id ℝ N) 0 := by
      convert hh using 1 <;> ext p <;> simp [shear]
    exact heq.fderiv
  · rintro ⟨W, hW, h0, h⟩
    have hc : ContinuousAt (fun s : ℝ => (0, (s, (0 : ℝ))) : ℝ → M) 0 := by fun_prop
    have he : ∀ᶠ s : ℝ in 𝓝 0, (0, (s, (0 : ℝ))) ∈ W :=
      hc.preimage_mem_nhds (hW.mem_nhds h0)
    have hz : (fun s : ℝ => s) =ᶠ[𝓝 0] (fun _ => (0 : ℝ)) := by
      filter_upwards [he] with s hs
      obtain ⟨t, v, hv, hp⟩ := h _ hs
      have hv1 := congrArg (fun p : M => p.2.2) (hv 1)
      have hp1 := congrArg (fun p : M => p.2.1) hp
      dsimp [act, shear] at hv1 hp1
      nlinarith [sq_nonneg v.2.1]
    have hd := hz.deriv_eq
    simpa using hd
