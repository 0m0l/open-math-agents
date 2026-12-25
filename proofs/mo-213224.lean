import OMAStatements.S_mo_213224

open OMA.S_mo_213224

theorem OMA.solution : type_of% @OMA.S_mo_213224.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R M _ _ _ pi
    exact ⟨LinearMap.ker_eq_bot.symm, (Submodule.ker_mkQ _).symm,
      Submodule.mkQ_surjective _⟩
  · intro R _ _ r pi hpi
    let I : Ideal R := Ideal.span {pi}
    let f : (Fin r → R) →ₗ[R] (Fin r → R ⧸ I) :=
      LinearMap.pi fun i => (Submodule.mkQ I).comp (LinearMap.proj i)
    have hker : LinearMap.ker f = LinearMap.range (mulPi (M := Fin r → R) pi) := by
      ext x
      constructor
      · intro hx
        have h (i : Fin r) : pi ∣ x i := by
          apply Ideal.mem_span_singleton.mp
          apply (Submodule.Quotient.mk_eq_zero I).mp
          exact congrFun (LinearMap.mem_ker.mp hx) i
        choose y hy using h
        exact ⟨y, funext hy |>.symm⟩
      · rintro ⟨y, rfl⟩
        apply LinearMap.mem_ker.mpr
        funext i
        apply (Submodule.Quotient.mk_eq_zero I).mpr
        exact Ideal.mem_span_singleton.mpr ⟨y i, rfl⟩
    have hsurj : Function.Surjective f := by
      intro x
      choose y hy using fun i => Submodule.mkQ_surjective I (x i)
      exact ⟨y, funext hy⟩
    refine ⟨?_, ⟨?_⟩⟩
    · intro x y h
      funext i
      exact mul_left_cancel₀ hpi (congrFun h i)
    · rw [← hker]
      exact f.quotKerEquivOfSurjective hsurj
  · intro K _ r
    simp [Module.finrank_pi]
  · intro R _ pi hproper
    let I : Ideal R := Ideal.span {pi}
    have hz (x : R ⧸ I) : pi • x = 0 := by
      obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective I x
      rw [← map_smul]
      apply (Submodule.Quotient.mk_eq_zero I).mpr
      exact Ideal.mem_span_singleton.mpr ⟨a, rfl⟩
    refine ⟨?_, hz, ?_, ?_⟩
    · intro hinj
      apply hproper
      exact (Submodule.Quotient.mk_eq_zero I).mp
        (hinj (a₁ := I.mkQ 1) (a₂ := 0) ((hz _).trans (hz _).symm))
    · constructor
      intro f g
      have hu : IsUnit (algebraMap R (Localization.Away pi) pi) :=
        IsLocalization.Away.algebraMap_isUnit pi
      have hf (k : Localization.Away pi →ₗ[R] R ⧸ I) (x : Localization.Away pi) :
          k x = 0 := by
        obtain ⟨u, hu⟩ := hu
        let y := (↑u⁻¹ : Localization.Away pi) * x
        have he : pi • y = x := by
          rw [Algebra.smul_def, ← hu]
          simp [y, ← mul_assoc]
        rw [← he, map_smul, hz]
      ext x
      rw [hf f, hf g]
    · intro m x
      exact ⟨0, fun h => h.trans (hz 0)⟩
  · intro Ps Peta h
    have he : Ps = Peta := by
      apply Polynomial.eq_of_infinite_eval_eq
      refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℚ))).mono ?_
      rintro _ ⟨n, rfl⟩
      exact h n
    subst Peta
    exact ⟨rfl, rfl, rfl⟩
  · intro Hs Heta _ _ _ _ phi pairS pairE hS clS hE clE hh hp
    rw [map_sub, LinearMap.sub_apply, ← hh, hp, sub_eq_zero]
