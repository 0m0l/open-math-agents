import OMAStatements.S_mo_270791

open OMA.S_mo_270791

variable {K : Type} [AddCommGroup K]

private theorem killsSpan (l : K →ₗ[ℤ] ℤ) (es : List K)
    (h : ∀ e ∈ es, l e = 0) (x : K) (hx : Generated es x) : l x = 0 := by
  induction es generalizing x with
  | nil => rw [Generated] at hx; rw [hx,map_zero]
  | cons e es ih =>
    obtain ⟨a,y,hy,rfl⟩ := hx
    rw [map_add,map_smul,h e (by simp),ih (fun f hf => h f (by simp [hf])) y hy,
      smul_zero,add_zero]

private theorem projectEuler (chi : K → K →ₗ[ℤ] ℤ) (es : List K)
    (h : Exceptional chi es) (x : K) :
    ∃! y, Generated es y ∧ Orth chi es (x - y) := by
  induction es generalizing x with
  | nil =>
    exact ⟨0,⟨rfl,fun e he => by simp at he⟩,fun y hy => hy.1⟩
  | cons e es ih =>
    obtain ⟨diag,off,tail⟩ := h
    obtain ⟨y,⟨gy,oy⟩,uniq⟩ := ih tail (x - chi e x • e)
    refine ⟨chi e x • e + y, ⟨⟨_,_,gy,rfl⟩,?_⟩,?_⟩
    · intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · simp [map_sub,map_add,map_smul,diag,killsSpan _ es off y gy]
      · rw [← sub_sub]
        exact oy f hf
    · rintro z ⟨⟨a,t,gt,rfl⟩,oz⟩
      have ha := oz e (by simp)
      simp [map_sub,map_add,map_smul,diag,killsSpan _ es off t gt] at ha
      have ea : chi e x = a := sub_eq_zero.mp ha
      subst a
      have et := uniq t ⟨gt,fun f hf => by
        rw [sub_sub]; exact oz f (List.mem_cons_of_mem _ hf)⟩
      rw [et]

theorem OMA.solution : type_of% @OMA.S_mo_270791.main := by
  intro K _ chi es h
  refine ⟨projectEuler chi es h, ?_⟩
  intro rank x
  constructor
  · intro ox
    obtain ⟨n,hn,gn⟩ := rank x
    have gz : Generated es (0 : K) := by
      obtain ⟨_,_,g⟩ := rank 0
      simpa using g
    refine ⟨n,hn,(projectEuler chi es h (n • x)).unique ⟨gn,?_⟩ ⟨gz,?_⟩⟩
    · intro e _
      simp
    · intro e he
      simp [map_smul,ox e he]
  · rintro ⟨n,hn,hx⟩ e he
    have hz := congrArg (chi e) hx
    rw [map_smul,map_zero,smul_eq_mul] at hz
    exact (mul_eq_zero.mp hz).resolve_left hn
