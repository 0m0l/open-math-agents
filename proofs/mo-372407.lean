import OMAStatements.S_mo_372407
import Mathlib


namespace X372

/-- finitely many orbits on all tuples indexed by any finite type -/
def FO {H α : Type*} [Group H] (ρ : H →* Equiv.Perm α) : Prop :=
  ∀ (ι : Type) [Fintype ι], ∃ R : Finset (ι → α), ∀ x : ι → α, ∃ y ∈ R, ∃ h : H, ∀ j, x j = ρ h (y j)

theorem fo_of_olig {H : Type*} [Group H] (ρ : H →* Equiv.Perm ℕ)
    (hR : ∀ n : ℕ, ∃ R : Finset (Fin n ↪ ℕ), ∀ x : Fin n ↪ ℕ, ∃ y ∈ R, ∃ h : H, ∀ j, x j = ρ h (y j)) :
    FO ρ := by
  classical
  intro ι _
  choose R hR using hR
  refine ⟨(Finset.range (Fintype.card ι + 1)).biUnion (fun m => (R m).biUnion
    (fun y => (Finset.univ : Finset (ι → Fin m)).image (fun c => ⇑y ∘ c))), ?_⟩
  intro x
  set S := Finset.image x Finset.univ with hS
  set f := S.equivFin
  let c : ι → Fin S.card := fun j => f ⟨x j, Finset.mem_image_of_mem x (Finset.mem_univ j)⟩
  let e : Fin S.card ↪ ℕ := ⟨fun t => (f.symm t : ℕ), fun a b hab => f.symm.injective (Subtype.ext hab)⟩
  obtain ⟨y, hy, h, hh⟩ := hR S.card e
  refine ⟨⇑y ∘ c, ?_, h, fun j => ?_⟩
  · simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨S.card, ?_, y, hy, c, rfl⟩
    have := Finset.card_image_le (s := (Finset.univ : Finset ι)) (f := x)
    rw [Finset.card_univ, ← hS] at this
    omega
  · have := hh (c j)
    simp only [Function.comp_apply]
    rw [← this]
    change x j = ((f.symm (f ⟨x j, Finset.mem_image_of_mem x (Finset.mem_univ j)⟩) : S) : ℕ)
    rw [Equiv.symm_apply_apply]

theorem fo_finite {K : Type*} [Group K] [Finite K] (ρ : K →* Equiv.Perm K) : FO ρ := by
  classical
  intro ι _
  have := Fintype.ofFinite K
  refine ⟨Finset.univ, fun x => ⟨x, Finset.mem_univ _, 1, fun j => by simp⟩⟩


theorem fo_prod {K Q α β : Type*} [Group K] [Group Q] [Inhabited α] [Inhabited β]
    (ρK : K →* Equiv.Perm α) (ρQ : Q →* Equiv.Perm β) (hK : FO ρK) (hQ : FO ρQ) :
    FO ((Equiv.Perm.sumCongrHom α β).comp (ρK.prodMap ρQ)) := by
  classical
  intro ι _
  choose RK hRK using fun (L : Finset ι) => hK {j // j ∈ L}
  choose RQ hRQ using fun (L : Finset ι) => hQ {j // j ∉ L}
  let comb : (L : Finset ι) → ({j // j ∈ L} → α) × ({j // j ∉ L} → β) → ι → α ⊕ β :=
    fun L p j => if h : j ∈ L then Sum.inl (p.1 ⟨j, h⟩) else Sum.inr (p.2 ⟨j, h⟩)
  refine ⟨Finset.univ.biUnion (fun L => (RK L ×ˢ RQ L).image (comb L)), ?_⟩
  intro x
  let L : Finset ι := Finset.univ.filter (fun j => (x j).isLeft)
  let xl : {j // j ∈ L} → α := fun j => Sum.elim id (fun _ => default) (x j)
  let xr : {j // j ∉ L} → β := fun j => Sum.elim (fun _ => default) id (x j)
  obtain ⟨yl, hyl, k, hk⟩ := hRK L xl
  obtain ⟨yr, hyr, q, hq⟩ := hRQ L xr
  refine ⟨comb L (yl, yr), ?_, (k, q), fun j => ?_⟩
  · simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_product]
    exact ⟨L, (yl, yr), ⟨hyl, hyr⟩, rfl⟩
  · by_cases hj : j ∈ L
    · have hl : (x j).isLeft := by simpa [L] using hj
      obtain ⟨a, ha⟩ := Sum.isLeft_iff.mp hl
      have := hk ⟨j, hj⟩
      simp only [xl, ha, Sum.elim_inl, id] at this
      simp [comb, dif_pos hj, ha, this]
    · have hl : ¬ (x j).isLeft := by simpa [L] using hj
      obtain ⟨b, hb⟩ := Sum.isRight_iff.mp (by simpa using hl)
      have := hq ⟨j, hj⟩
      simp only [xr, hb, Sum.elim_inr, id] at this
      simp [comb, dif_neg hj, hb, this]

theorem fo_transfer {H H' γ : Type*} [Group H] [Group H'] (E : H ≃* H') (ρ : H →* Equiv.Perm γ)
    (hfo : FO ρ) : FO (ρ.comp E.symm.toMonoidHom) := by
  intro ι _
  obtain ⟨R, hR⟩ := hfo ι
  refine ⟨R, fun x => ?_⟩
  obtain ⟨y, hy, h, hh⟩ := hR x
  exact ⟨y, hy, E h, fun j => by simpa using hh j⟩

theorem olig_of_fo {H γ : Type*} [Group H] (ρ : H →* Equiv.Perm γ) (hinj : Function.Injective ρ)
    (hfo : FO ρ) (e : γ ≃ ℕ) : OMA.S_mo_372407.Oligomorphic H := by
  classical
  let ρ' : H →* Equiv.Perm ℕ :=
    { toFun := fun h => (e.symm.trans (ρ h)).trans e
      map_one' := by ext; simp
      map_mul' := by intro a b; ext; simp }
  have hρ' : ∀ h z, ρ' h z = e (ρ h (e.symm z)) := fun _ _ => rfl
  refine ⟨ρ', ?_, ?_⟩
  · intro a b hab
    apply hinj
    ext z
    have := congrArg (fun σ : Equiv.Perm ℕ => σ (e z)) hab
    simpa [hρ'] using this
  · intro n
    obtain ⟨R', hR'⟩ := hfo (Fin n)
    have hfin : ({y : Fin n ↪ ℕ | ⇑y ∈ R'.image (fun y' => e ∘ y')} : Set _).Finite :=
      (R'.image _).finite_toSet.preimage DFunLike.coe_injective.injOn
    refine ⟨hfin.toFinset, fun x => ?_⟩
    obtain ⟨y', hy', h, hh⟩ := hR' (fun j => e.symm (x j))
    have yinj : Function.Injective (fun j => e (y' j)) := by
      intro a b hab
      apply x.injective
      have h1 := hh a
      have h2 := hh b
      have : y' a = y' b := e.injective hab
      rw [this, ← h2] at h1
      simpa using h1
    refine ⟨⟨fun j => e (y' j), yinj⟩, ?_, h, fun j => ?_⟩
    · rw [hfin.mem_toFinset]
      simp only [Set.mem_ofPred_eq, Finset.mem_image]
      exact ⟨y', hy', rfl⟩
    · simp only [Function.Embedding.coeFn_mk, hρ', Equiv.symm_apply_apply]
      rw [← hh j, Equiv.apply_symm_apply]

theorem assemble {K Q G α β : Type*} [Group K] [Group Q] [Group G] [Inhabited α] [Inhabited β]
    (ρ1 : K →* Equiv.Perm α) (ρ2 : Q →* Equiv.Perm β) (h1 : Function.Injective ρ1)
    (h2 : Function.Injective ρ2) (f1 : FO ρ1) (f2 : FO ρ2) (E : K × Q ≃* G) (e : α ⊕ β ≃ ℕ) :
    OMA.S_mo_372407.Oligomorphic G := by
  refine olig_of_fo _ ?_ (fo_transfer E _ (fo_prod ρ1 ρ2 f1 f2)) e
  refine (Equiv.Perm.sumCongrHom_injective.comp ?_).comp E.symm.injective
  rintro ⟨a1, a2⟩ ⟨b1, b2⟩ hab
  have e1 := congrArg Prod.fst hab
  have e2 := congrArg Prod.snd hab
  exact Prod.ext (h1 (a₁ := a1) (a₂ := b1) e1) (h2 (a₁ := a2) (a₂ := b2) e2)

end X372

theorem OMA.solution : type_of% @OMA.S_mo_372407.main := by
  intro K G Q _ _ _ _ _ _ i p hi hp hrange hQ hK hsplit
  obtain ⟨s, hs, hcomm⟩ := hsplit
  obtain ⟨ρQ, hρQ, hRQ⟩ := hQ
  have hps : ∀ q, p (s q) = q := fun q => by
    have := congrArg (fun f => f q) hs
    simpa using this
  have hpi : ∀ k, p (i k) = 1 := fun k => by
    have : i k ∈ p.ker := hrange ▸ MonoidHom.mem_range.mpr ⟨k, rfl⟩
    exact this
  let φ : K × Q →* G := i.noncommCoprod s hcomm
  have hφ : ∀ k q, φ (k, q) = i k * s q := fun _ _ => rfl
  have φbij : Function.Bijective φ := by
    constructor
    · rw [injective_iff_map_eq_one]
      rintro ⟨k, q⟩ h
      rw [hφ] at h
      have hq : q = 1 := by
        have := congrArg p h
        rwa [map_mul, hpi, hps, one_mul, map_one] at this
      subst hq
      rw [map_one, mul_one] at h
      have hk : k = 1 := hi (h.trans (map_one i).symm)
      rw [hk]; rfl
    · intro g
      have hmem : g * (s (p g))⁻¹ ∈ i.range := by
        rw [hrange, MonoidHom.mem_ker, map_mul, map_inv, hps, mul_inv_cancel]
      obtain ⟨k, hk⟩ := hmem
      exact ⟨(k, p g), by rw [hφ, hk, inv_mul_cancel_right]⟩
  let E : K × Q ≃* G := MulEquiv.ofBijective φ φbij
  rcases hK with hKf | ⟨ρK, hρK, hRK⟩
  · let ρK : K →* Equiv.Perm K := MulAction.toPermHom K K
    have hρK : Function.Injective ρK := by
      intro a b hab
      have := congrArg (fun σ : Equiv.Perm K => σ 1) hab
      simpa [ρK] using this
    have : Inhabited K := ⟨1⟩
    exact X372.assemble ρK ρQ hρK hρQ (X372.fo_finite ρK) (X372.fo_of_olig ρQ hRQ) E
      (nonempty_equiv_of_countable).some
  · exact X372.assemble ρK ρQ hρK hρQ (X372.fo_of_olig ρK hRK) (X372.fo_of_olig ρQ hRQ) E
      Equiv.natSumNatEquivNat
