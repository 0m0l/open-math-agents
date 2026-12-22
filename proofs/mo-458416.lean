import OMAStatements.S_mo_458416

open OMA.S_mo_458416

universe u

lemma simple_quot_indec (A : Type u) [CommRing A] (m : Ideal A) [m.IsMaximal] :
    IsIndecomposableModule A (A ⧸ m) := by
  have : IsSimpleModule A (A ⧸ m) :=
    (isSimpleModule_iff_quot_maximal (R := A) (M := A ⧸ m)).mpr
      ⟨m, inferInstance, ⟨LinearEquiv.refl _ _⟩⟩
  refine ⟨inferInstance, ?_⟩
  intro p q hpq
  rcases eq_bot_or_eq_top p with h | h
  · exact Or.inl h
  · right
    rw [h] at hpq
    simpa using hpq.inf_eq_bot

lemma key_idem (A : Type u) [CommRing A] [IsNoetherianRing A] (m : Ideal A) [m.IsMaximal]
    (h : Module.Projective A (A ⧸ m) ∨ Module.Injective A (A ⧸ m)) :
    ∃ r : A, r - 1 ∈ m ∧ ∀ x ∈ m, r * x = 0 := by
  rcases h with hp | hi
  · obtain ⟨s, hs⟩ := Module.projective_lifting_property
      (Submodule.mkQ m) (LinearMap.id : A ⧸ m →ₗ[A] A ⧸ m) (Submodule.mkQ_surjective m)
    refine ⟨s 1, ?_, ?_⟩
    · have h1 : Submodule.mkQ m (s 1) = 1 := by
        have := congrArg (fun f => f 1) hs
        simpa using this
      have : Ideal.Quotient.mk m (s 1 - 1) = 0 := by
        have h2 : Ideal.Quotient.mk m (s 1) = 1 := h1
        simp [h2]
      exact Ideal.Quotient.eq_zero_iff_mem.mp this
    · intro x hx
      have : x • (s 1) = s (x • (1 : A ⧸ m)) := (s.map_smul x 1).symm
      have h0 : x • (1 : A ⧸ m) = 0 := by
        rw [Algebra.smul_def]; simp [(Ideal.Quotient.eq_zero_iff_mem).mpr hx]
      rw [h0, map_zero] at this
      simpa [smul_eq_mul, mul_comm] using this
  · have hle : m ≤ m * m := by
      intro z hz
      by_contra hzm
      set y : A ⧸ (m * m) := Ideal.Quotient.mk (m * m) z with hy
      have hy0 : y ≠ 0 := by
        intro h0
        exact hzm (Ideal.Quotient.eq_zero_iff_mem.mp h0)
      have hker : m ≤ LinearMap.ker (LinearMap.toSpanSingleton A (A ⧸ (m * m)) y) := by
        intro x hx
        simp only [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
        have : x * z ∈ m * m := Ideal.mul_mem_mul hx hz
        rw [hy, Algebra.smul_def]
        simpa using Ideal.Quotient.eq_zero_iff_mem.mpr this
      let ι : A ⧸ m →ₗ[A] A ⧸ (m * m) :=
        Submodule.liftQ m (LinearMap.toSpanSingleton A (A ⧸ (m * m)) y) hker
      have hι : Function.Injective ι := by
        rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
        intro a ha
        obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective m a
        by_contra hne
        have ha' : a ∉ m := fun hm => hne ((Submodule.Quotient.mk_eq_zero m).mpr hm)
        let _ := Ideal.Quotient.field m
        obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective
          (Ideal.Quotient.mk m a)⁻¹
        have hba : b * a - 1 ∈ m := by
          have : Ideal.Quotient.mk m a ≠ 0 := fun h0 => ha' (Ideal.Quotient.eq_zero_iff_mem.mp h0)
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hb, inv_mul_cancel₀ this,
            map_one, sub_self]
        have h1 : a • y = 0 := by
          have : ι (Submodule.Quotient.mk a) = a • y := Submodule.liftQ_apply _ _ _
          rw [← this]; exact ha
        have h2 : (b * a - 1) • y = 0 := by
          have : (b * a - 1) * z ∈ m * m := Ideal.mul_mem_mul hba hz
          rw [hy, Algebra.smul_def]
          simpa using Ideal.Quotient.eq_zero_iff_mem.mpr this
        have h3 : y = 0 := by
          have : y = (b * a) • y - (b * a - 1) • y := by
            rw [sub_smul, one_smul]; abel
          rw [this, h2, mul_smul, h1]; simp
        exact hy0 h3
      obtain ⟨ρ, hρ⟩ := Module.Injective.extension_property A (A ⧸ m) (A ⧸ m) (A ⧸ (m * m)) ι hι
        LinearMap.id
      have e1 : ρ (ι 1) = 1 := by
        have := congrArg (fun f => f 1) hρ
        simpa using this
      have e2 : ι 1 = y := by
        show ι (Submodule.Quotient.mk 1) = y
        rw [show ι (Submodule.Quotient.mk 1) = (1 : A) • y from Submodule.liftQ_apply _ _ _, one_smul]
      have e3 : y = z • (1 : A ⧸ (m * m)) := by
        rw [hy, Algebra.smul_def]; simp
      have e4 : ρ y = 0 := by
        rw [e3, ρ.map_smul, Algebra.smul_def]
        have : algebraMap A (A ⧸ m) z = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hz
        rw [this, zero_mul]
      rw [e2, e4] at e1
      exact zero_ne_one e1
    have hfg : m.FG := IsNoetherian.noetherian m
    obtain ⟨r, hr, hr0⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul m m hfg
      (by rw [smul_eq_mul]; exact hle)
    exact ⟨r, hr, fun x hx => by simpa using hr0 x hx⟩

theorem OMA.solution : type_of% @OMA.S_mo_458416.main := by
  intro A _ _
  constructor
  · intro H
    have hr : ∀ m : Ideal A, m.IsMaximal → ∃ r : A, r ∉ m ∧ ∀ x ∈ m, r * x = 0 := by
      intro m hm
      obtain ⟨r, hr1, hr0⟩ := key_idem A m (H (A ⧸ m) (simple_quot_indec A m))
      refine ⟨r, fun hrm => hm.ne_top ?_, hr0⟩
      have : (1 : A) = r - (r - 1) := by ring
      rw [Ideal.eq_top_iff_one, this]
      exact m.sub_mem hrm hr1
    have hk : Ring.KrullDimLE 0 A := by
      refine Ring.krullDimLE_zero_iff.mpr fun p hp => ?_
      obtain ⟨m, hm, hpm⟩ := Ideal.exists_le_maximal p hp.ne_top
      obtain ⟨r, hrm, hr0⟩ := hr m hm
      have hmp : m ≤ p := fun x hx =>
        (hp.mem_or_mem (by rw [hr0 x hx]; exact p.zero_mem : r * x ∈ p)).resolve_left
          (fun hrp => hrm (hpm hrp))
      rw [le_antisymm hpm hmp]
      exact hm
    have : IsArtinianRing A := isArtinianRing_iff_krullDimLE_zero.mpr hk
    rw [IsArtinianRing.isSemisimpleRing_iff_jacobson, Ring.jacobson_eq_sInf_isMaximal]
    rw [eq_bot_iff]
    intro x hx
    by_contra hx0
    have hne : LinearMap.ker (LinearMap.toSpanSingleton A A x) ≠ ⊤ := by
      intro htop
      have : (1 : A) ∈ LinearMap.ker (LinearMap.toSpanSingleton A A x) := by rw [htop]; trivial
      simp at this
      exact hx0 (by simpa using this)
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    have hxm : x ∈ m := (Submodule.mem_sInf.mp hx) m hm
    obtain ⟨r, hrm, hr0⟩ := hr m hm
    apply hrm
    apply hle
    simpa using hr0 x hxm
  · intro _ M _ _ _ _
    exact Or.inl (Module.projective_of_isSemisimpleRing A M)
