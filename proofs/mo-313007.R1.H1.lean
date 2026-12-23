import OMAReductions.R_mo_313007_R1

-- Credit: @bigdegenenergy

open CategoryTheory CategoryTheory.Abelian OMA.S_mo_313007

private theorem essential_injective_top {A M : Type} [Ring A] [AddCommGroup M] [Module A M]
    (P : Submodule A M) (hP : IsEssential P) [Module.Injective A P] : P = ⊤ := by
  obtain ⟨r, hr⟩ := Module.Injective.out P.subtype Subtype.val_injective (LinearMap.id : P →ₗ[A] P)
  have hd : LinearMap.ker r ⊓ P = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    have hz : r x = 0 := hx.1
    have he : r x = (⟨x, hx.2⟩ : P) := hr ⟨x, hx.2⟩
    simpa only [Submodule.mem_bot, Submodule.coe_zero] using congrArg Subtype.val (he.symm.trans hz)
  have hk : LinearMap.ker r = ⊥ := by
    by_contra hn
    exact hP _ hn hd
  have hinj := LinearMap.ker_eq_bot.mp hk
  apply top_unique
  intro x _
  have he : r (r x : M) = r x := hr (r x)
  have hx : (r x : M) = x := hinj he
  exact hx ▸ (r x).property

private theorem vanishing_range_of_essential {A M N : Type} [Ring A]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (f : M →ₗ[A] N) (h : IsEssential (LinearMap.range f)) (hf : f = 0) : Subsingleton N := by
  have hb : LinearMap.range f = ⊥ := LinearMap.range_eq_bot.mpr hf
  have ht : (⊤ : Submodule A N) = ⊥ := by
    by_contra hn
    exact h ⊤ hn (by rw [hb, inf_bot_eq])
  have hz (x : N) : x = 0 := by
    have hx : x ∈ (⊤ : Submodule A N) := Submodule.mem_top
    simpa only [ht, Submodule.mem_bot] using hx
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

theorem OMA.solution : OMA.R_mo_313007_R1.H1 := by
  intro A _ hExt I ι d hI i hi
  obtain ⟨hι, h₀, h, hInj, _, he⟩ := hI
  let q := (d 0).rangeRestrict
  have hq : Function.Exact ι q := by
    apply LinearMap.exact_iff.mpr
    rw [show LinearMap.ker q = LinearMap.ker (d 0) from (d 0).ker_rangeRestrict]
    exact LinearMap.exact_iff.mp h₀
  let S := ModuleCat.shortComplexOfCompEqZero ι q hq.linearMap_comp_eq_zero
  have hS : S.ShortExact := ModuleCat.shortComplex_shortExact S hq hι (d 0).surjective_rangeRestrict
  have : Injective S.X₂ := (Module.injective_iff_injective_object A (I 0)).mp (hInj 0)
  have hC : Injective (ModuleCat.of A (LinearMap.range (d 0))) := by
    apply injective_iff_subsingleton_ext_one.mpr
    intro X
    refine ⟨fun e e' => ?_⟩
    have hz (x : Ext X S.X₃ 1) : x = 0 := by
      have hc : x.comp hS.extClass (rfl : 1 + 1 = 2) = 0 := (hExt X).elim _ _
      obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₃ X hS x (rfl : 1 + 1 = 2) hc
      rw [Ext.eq_zero_of_injective y, Ext.zero_comp]
    exact (hz e).trans (hz e').symm
  have : Module.Injective A (LinearMap.range (d 0)) :=
    (Module.injective_iff_injective_object A (LinearMap.range (d 0))).mpr hC
  have hr : LinearMap.range (d 0) = ⊤ := essential_injective_top _ (he 0)
  have hzero : ∀ k : ℕ, d (k + 1) = 0 := by
    intro k
    induction k with
    | zero =>
      have hk := LinearMap.exact_iff.mp (h 0)
      rw [hr] at hk
      exact LinearMap.ker_eq_top.mp hk
    | succ k ih =>
      have : Subsingleton (I (k + 2)) := vanishing_range_of_essential _ (he (k + 1)) ih
      exact Subsingleton.elim _ _
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, i = k + 2 := ⟨i - 2, by omega⟩
  exact vanishing_range_of_essential _ (he (k + 1)) (hzero k)
