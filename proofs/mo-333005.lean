import OMAStatements.S_mo_333005
import Mathlib
open scoped NumberField

theorem OMA.solution : type_of% @OMA.S_mo_333005.main := by
  classical
  intro k K _ _ _ _ _ Hk HK _ _ _ _ _ _ _ _ ak aK
  let f := algebraMap (𝓞 k) (𝓞 K)
  let extI (I : nonZeroDivisors (Ideal (𝓞 k))) : nonZeroDivisors (Ideal (𝓞 K)) :=
    ⟨I.val.map f, mem_nonZeroDivisors_iff_ne_zero.mpr (Ideal.map_ne_bot_of_ne_bot (nonZeroDivisors.coe_ne_zero I))⟩
  have compat (I J : nonZeroDivisors (Ideal (𝓞 k))) (h : ClassGroup.mk0 I = ClassGroup.mk0 J) :
      ClassGroup.mk0 (extI I) = ClassGroup.mk0 (extI J) := by
    obtain ⟨x,y,hx,hy,he⟩ := ClassGroup.mk0_eq_mk0_iff.mp h
    apply ClassGroup.mk0_eq_mk0_iff.mpr
    refine ⟨f x, f y, (map_ne_zero_iff f (FaithfulSMul.algebraMap_injective _ _)).mpr hx, (map_ne_zero_iff f (FaithfulSMul.algebraMap_injective _ _)).mpr hy, ?_⟩
    simpa [extI, Ideal.map_mul, Ideal.map_span] using congrArg (Ideal.map f) he
  let rep (c : ClassGroup (𝓞 k)) := (ClassGroup.mk0_surjective c).choose
  have hr (c : ClassGroup (𝓞 k)) : ClassGroup.mk0 (rep c) = c := (ClassGroup.mk0_surjective c).choose_spec
  let g (c : ClassGroup (𝓞 k)) := ClassGroup.mk0 (extI (rep c))
  have hg (I : nonZeroDivisors (Ideal (𝓞 k))) : g (ClassGroup.mk0 I) = ClassGroup.mk0 (extI I) := compat _ _ (hr _)
  let G : ClassGroup (𝓞 k) →* ClassGroup (𝓞 K) :=
    { toFun := g
      map_one' := by
        have h1 : extI 1 = 1 := by
          apply Subtype.ext
          simp [extI, Ideal.map_top]
        simpa [h1] using hg 1 <;> assumption
      map_mul' := by
        intro a b
        obtain ⟨I,rfl⟩ := ClassGroup.mk0_surjective a
        obtain ⟨J,rfl⟩ := ClassGroup.mk0_surjective b
        rw [← map_mul, hg, hg, hg, ← map_mul]
        congr 1
        apply Subtype.ext
        exact Ideal.map_mul _ _ _ }
  refine ⟨aK.toMonoidHom.comp (G.comp ak.symm.toMonoidHom), ?_⟩
  intro I J h
  change aK (g (ak.symm (ak _))) = _
  rw [ak.symm_apply_apply, hg]
  exact congrArg (fun i => aK (ClassGroup.mk0 i)) (Subtype.ext h.symm)
