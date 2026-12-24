import OMAStatements.S_mo_264208

open OMA.S_mo_264208

theorem OMA.solution : type_of% @OMA.S_mo_264208.main := by
  intro T G _ _ M
  have zeroIndex (k : ℤ) (g : G k) (hg : M.fibre k g = alpha) : k = 0 := by
    have h := M.commutator k g (0 : Fin 3)
    rw [hg] at h
    simpa [alpha] using h
  refine ⟨zeroIndex, ?_⟩
  let F (g : G 0) : T → Vec := fun x => M.normalize (M.velocity 0 g x)
  let b : T → Vec := fun _ => M.normalize (fun i => (alpha i : ℝ))
  have joinBase (g : G 0) (hg : M.fibre 0 g = alpha) :
      JoinedIn (fields M) b (F g) := by
    obtain ⟨l, path, hl⟩ := M.linearize g
    have col (i : Fin 3) : M.H g i 0 = alpha i := by
      rw [← M.column g i, hg]
    have hb : F l = b := by
      funext x
      change M.normalize (M.velocity 0 l x) = M.normalize (fun i => (alpha i : ℝ))
      congr 1
      funext i
      rw [hl x i, col i]
    rw [← hb]
    have hp := path.map (f := F) M.transport
    apply hp.mono
    rintro f ⟨h, hh, rfl⟩
    change M.H h = M.H g at hh
    refine ⟨0, h, ?_, rfl⟩
    funext i
    rw [M.column h i, hh, col i]
  have hid : M.fibre 0 M.identity = alpha := by
    funext i
    rw [M.column M.identity i, M.idColumn i]
  refine ⟨b, (joinBase M.identity hid).source_mem, ?_⟩
  rintro f ⟨k, g, hg, rfl⟩
  obtain rfl := zeroIndex k g hg
  exact joinBase g hg
