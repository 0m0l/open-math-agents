import OMAStatements.S_mo_193755

open OMA.S_mo_193755

theorem OMA.solution : type_of% @OMA.S_mo_193755.main := by
  classical
  intro r P Q _ _ A forget sectionMap kernel generators hk he hs hg hc
  have hconj : ∀ b x, kernel (A b x) =
      sectionMap b * kernel x * (sectionMap b)⁻¹ := by
    intro b
    have hb : b ∈ Subgroup.closure generators := by rw [hg]; trivial
    induction hb using Subgroup.closure_induction with
    | mem b hb =>
      have h : kernel.comp (A b).toMonoidHom =
          (MulAut.conj (sectionMap b)).toMonoidHom.comp kernel := by
        apply FreeGroup.ext_hom
        intro i
        exact hc b hb i
      intro x
      exact DFunLike.congr_fun h x
    | one => simp
    | mul b c hb hh ihb ihc =>
      intro x
      rw [map_mul, MulAut.mul_apply, ihb, ihc, map_mul, mul_inv_rev]
      group
    | inv b hb ih =>
      intro x
      have h := ih (A b⁻¹ x)
      rw [map_inv, ← MulAut.mul_apply, mul_inv_cancel, MulAut.one_apply] at h
      rw [map_inv A, map_inv sectionMap, inv_inv]
      calc
        kernel ((A b)⁻¹ x) = (sectionMap b)⁻¹ *
            (sectionMap b * kernel ((A b)⁻¹ x) * (sectionMap b)⁻¹) *
            sectionMap b := by group
        _ = _ := by rw [← h]
  constructor
  · have hr (z : Pullback A) : A z.val.1 = z.val.2.right := z.property
    let f : Pullback A →* Q :=
      { toFun := fun z => kernel z.val.2.left * sectionMap z.val.1
        map_one' := by simp
        map_mul' := by
          intro z w
          change kernel (z.val.2.left * z.val.2.right w.val.2.left) *
              sectionMap (z.val.1 * w.val.1) =
            (kernel z.val.2.left * sectionMap z.val.1) *
              (kernel w.val.2.left * sectionMap w.val.1)
          rw [← hr z, map_mul, hconj, map_mul]
          group }
    have hf (z : Pullback A) : forget (f z) = z.val.1 := by
      change forget (kernel z.val.2.left * sectionMap z.val.1) = _
      rw [map_mul, hs, (he _).2 ⟨_, rfl⟩, one_mul]
    have inj : Function.Injective f := by
      intro z w h
      have hb : z.val.1 = w.val.1 := by rw [← hf z, h, hf]
      have hx : z.val.2.left = w.val.2.left := by
        apply hk
        change kernel z.val.2.left * sectionMap z.val.1 =
            kernel w.val.2.left * sectionMap w.val.1 at h
        rw [hb] at h
        exact mul_right_cancel h
      apply Subtype.ext
      exact Prod.ext hb (SemidirectProduct.ext hx (by rw [← hr z, ← hr w, hb]))
    have surj : Function.Surjective f := by
      intro q
      have h : forget (q * (sectionMap (forget q))⁻¹) = 1 := by
        simp [hs]
      obtain ⟨x, hx⟩ := (he _).1 h
      refine ⟨⟨(forget q, ⟨x, A (forget q)⟩), rfl⟩, ?_⟩
      change kernel x * sectionMap (forget q) = q
      rw [hx]
      group
    let e := MulEquiv.ofBijective f ⟨inj, surj⟩
    refine ⟨e.symm, ?_, ?_, ?_⟩
    · intro q
      have h := hf (e.symm q)
      change forget (e (e.symm q)) = _ at h
      rw [e.apply_symm_apply] at h
      exact h.symm
    · intro x
      let z : Pullback A := ⟨(1, ⟨x, 1⟩), by change A 1 = 1; simp⟩
      have hz : e z = kernel x := by
        change kernel x * sectionMap 1 = kernel x
        simp
      rw [← hz, e.symm_apply_apply]
    · intro b
      let z : Pullback A := ⟨(b, ⟨1, A b⟩), rfl⟩
      have hz : e z = sectionMap b := by
        change kernel 1 * sectionMap b = sectionMap b
        simp
      rw [← hz, e.symm_apply_apply]
  · intro artin i adjacent ha I
    refine ⟨kernel (FreeGroup.of i), ?_⟩
    intro h
    have hgen := DFunLike.congr_fun (ha.symm.trans h) (FreeGroup.of (some i))
    change (lastArtinGenerator i).comp (lastArtinGenerator i)
      (FreeGroup.of (some i)) = holAction (I (kernel (FreeGroup.of i)))
      (FreeGroup.of (some i)) at hgen
    simp [lastArtinGenerator, holAction] at hgen
    let a := Equiv.swap (0 : Fin 3) 1
    let b := Equiv.swap (1 : Fin 3) 2
    let f : NewFree (r + 2) →* Equiv.Perm (Fin 3) :=
      FreeGroup.lift (fun | some _ => a | none => b)
    let g : NewFree (r + 2) →* Equiv.Perm (Fin 3) :=
      FreeGroup.lift (fun | some _ => a | none => 1)
    have heq : f.comp (oldInclusion (r+2)) = g.comp (oldInclusion (r+2)) := by
      apply FreeGroup.ext_hom
      intro j
      simp [oldInclusion, f, g]
    have heval := DFunLike.congr_fun heq
      ((I (kernel (FreeGroup.of i))).right (FreeGroup.of i))
    have hf := congrArg f hgen
    have hg := congrArg g hgen
    simp [f, a, b] at hf
    simp [g, a] at hg
    have hbad : b⁻¹ * a * b = a := by
      change _ = _ at heval
      simpa [f, g, a, b] using hf.trans (heval.trans hg.symm)
    have hne : b⁻¹ * a * b ≠ a := by
      dsimp [a, b]
      decide
    exact hne hbad
