import OMAStatements.S_mo_309773
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_309773.main := by
  intro k A₀ A₁ A₂ _ _ _ _ _ _ _ d₀ d₁ hd X hX
  set K := LinearMap.ker (OMA.S_mo_309773.barD k A₁ A₂ d₁ X) with hK
  set Bd := OMA.S_mo_309773.boundaries k A₀ A₁ A₂ d₀ d₁ with hBd
  have hmem : ∀ b : K, ((b.val.2 : X) : A₁) ∈ LinearMap.ker d₁ := fun b => b.property
  let g : K →ₗ[k] LinearMap.ker d₁ :=
    LinearMap.codRestrict (LinearMap.ker d₁)
      (X.subtype.comp ((LinearMap.snd k k X).comp K.subtype)) hmem
  let Φ : K →ₗ[k] k × (LinearMap.ker d₁ ⧸ Bd) :=
    LinearMap.prod ((LinearMap.fst k k X).comp K.subtype) (Bd.mkQ.comp g)
  have hd0 : ∀ a, d₁ (d₀ a) = 0 := fun a => LinearMap.congr_fun hd a
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro b hb
    have h1 : b.val.1 = 0 := congrArg Prod.fst hb
    have h2 : Bd.mkQ (g b) = 0 := congrArg Prod.snd hb
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h2
    have h3 : ((b.val.2 : X) : A₁) ∈ LinearMap.range d₀ := h2
    have h4 : ((b.val.2 : X) : A₁) = 0 :=
      (Submodule.disjoint_def.1 hX.disjoint) _ h3 (b.val.2).2
    apply Subtype.ext
    apply Prod.ext
    · exact h1
    · exact Subtype.ext h4
  have hsurj : Function.Surjective Φ := by
    rintro ⟨c, q⟩
    induction q using Submodule.Quotient.induction_on with
    | H y =>
      have hy : (y : A₁) ∈ LinearMap.range d₀ ⊔ X := by rw [hX.sup_eq_top]; trivial
      obtain ⟨r, hr, x, hx, hrx⟩ := Submodule.mem_sup.1 hy
      obtain ⟨a, rfl⟩ := hr
      have hdx : d₁ x = 0 := by
        have e : x = (y : A₁) - d₀ a := by rw [← hrx]; abel
        rw [e, map_sub, hd0, sub_zero]
        exact y.2
      refine ⟨⟨(c, ⟨x, hx⟩), hdx⟩, ?_⟩
      apply Prod.ext
      · rfl
      · show Submodule.Quotient.mk (⟨x, _⟩ : LinearMap.ker d₁) = Submodule.Quotient.mk y
        rw [Submodule.Quotient.eq]
        show ((⟨x, hdx⟩ : LinearMap.ker d₁) - y : A₁) ∈ LinearMap.range d₀
        refine ⟨-a, ?_⟩
        rw [map_neg]
        simp only [Submodule.coe_sub]
        rw [← hrx]
        abel
  exact ⟨LinearEquiv.ofBijective Φ ⟨hinj, hsurj⟩, fun b => rfl⟩
