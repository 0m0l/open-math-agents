import OMAStatements.S_mo_161863

open OMA.S_mo_161863

theorem OMA.solution : type_of% @OMA.S_mo_161863.main := by
  intro X _ _ 𝒰 P hP
  have idem (z : X) : P (P z) = P z :=
    congrArg (fun T : X →L[ℝ] X => T z) hP
  let F : boundedSeq X →ₗ[ℝ] boundedSeq X :=
    { toFun := fun x => ⟨fun n => P (x.val n), by
        obtain ⟨C, hC⟩ := x.property
        exact ⟨‖P‖ * C, fun n => (P.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (hC n) (norm_nonneg P))⟩⟩
      map_add' := fun x y => Subtype.ext (funext fun n => map_add P (x.val n) (y.val n))
      map_smul' := fun c x => Subtype.ext (funext fun n => map_smul P c (x.val n)) }
  let N := nullSeq X 𝒰
  have hN : N ≤ N.comap F := by
    intro x hx
    change Filter.Tendsto (fun n => ‖x.val n‖) 𝒰 (nhds 0) at hx
    change Filter.Tendsto (fun n => ‖P (x.val n)‖) 𝒰 (nhds 0)
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => P.le_opNorm (x.val n))
      (by simpa using hx.const_mul ‖P‖)
  let Q := N.mapQ N F hN
  refine ⟨Q, fun x => ⟨F x, fun _ => rfl, rfl⟩, ?_, ?_⟩
  · apply LinearMap.ext
    intro q
    obtain ⟨x, rfl⟩ := N.mkQ_surjective q
    change N.mkQ (F (F x)) = N.mkQ (F x)
    exact congrArg N.mkQ (Subtype.ext (funext fun n => idem (x.val n)))
  · intro q
    constructor
    · rintro ⟨r, rfl⟩
      obtain ⟨x, rfl⟩ := N.mkQ_surjective r
      exact ⟨F x, fun n => ⟨x.val n, rfl⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      have fixed : F x = x := by
        apply Subtype.ext
        funext n
        change P (x.val n) = x.val n
        obtain ⟨z, hz⟩ := hx n
        rw [← hz]
        exact idem z
      exact ⟨N.mkQ x, congrArg N.mkQ fixed⟩
