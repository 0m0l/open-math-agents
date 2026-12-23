import OMAStatements.S_mo_372407
open OMA.S_mo_372407
namespace OMAAux_S_mo_372407
lemma full_cov (H : Type*) [Group H] (ρ : H →* Equiv.Perm ℕ)
    (h : ∀ n : ℕ, ∃ R : Finset (Fin n ↪ ℕ),
      ∀ x : Fin n ↪ ℕ, ∃ y ∈ R, ∃ h : H, ∀ j, x j = ρ h (y j)) (n : ℕ) :
    ∃ R : Set (Fin n → ℕ), R.Finite ∧ ∀ x : Fin n → ℕ, ∃ y ∈ R, ∃ h : H, ∀ j, x j = ρ h (y j) := by
  choose R hR using h
  refine ⟨⋃ m ∈ Set.Iic n, ⋃ σ : Fin n → Fin m, (fun e : Fin m ↪ ℕ => ⇑e ∘ σ) '' (R m : Set _), ?_, ?_⟩
  · refine (Set.finite_Iic n).biUnion fun m _ => ?_
    exact Set.finite_iUnion fun σ => (R m).finite_toSet.image _
  · intro x
    classical
    let S := Finset.univ.image x
    let m := S.card
    have hm : m ≤ n := Finset.card_image_le.trans (by simp)
    let e : Fin m ↪ ℕ := (S.equivFin.symm.toEmbedding).trans (Function.Embedding.subtype _)
    let σ : Fin n → Fin m := fun j => S.equivFin ⟨x j, Finset.mem_image_of_mem x (Finset.mem_univ j)⟩
    have hx : ∀ j, x j = e (σ j) := fun j => by simp [e, σ]
    obtain ⟨y, hy, h, hh⟩ := hR m e
    refine ⟨⇑y ∘ σ, ?_, h, fun j => by rw [hx j, hh]; rfl⟩
    exact Set.mem_biUnion hm (Set.mem_iUnion.mpr ⟨σ, ⟨y, hy, rfl⟩⟩)
lemma transfer_cov {A G α : Type*} [Group A] [Group G] [Countable α] [Infinite α]
    (ψ : A ≃* G) (π : A →* Equiv.Perm α) (hπ : Function.Injective π)
    (hR : ∀ n : ℕ, ∃ R : Set (Fin n → α), R.Finite ∧ ∀ x : Fin n → α, ∃ y ∈ R, ∃ h, ∀ j, x j = π h (y j)) :
    ∃ ρ : G →* Equiv.Perm ℕ, Function.Injective ρ ∧
      ∀ n : ℕ, ∃ R : Finset (Fin n ↪ ℕ),
        ∀ x : Fin n ↪ ℕ, ∃ y ∈ R, ∃ h : G, ∀ j, x j = ρ h (y j) := by
  obtain ⟨d⟩ := nonempty_denumerable α
  let e : α ≃ ℕ := Denumerable.eqv α
  let ρ : G →* Equiv.Perm ℕ := (e.permCongrHom.toMonoidHom.comp π).comp ψ.symm.toMonoidHom
  have hρ : ∀ (h : A) (a : ℕ), ρ (ψ h) a = e (π h (e.symm a)) := by
    intro h a
    show e (π (ψ.symm (ψ h)) (e.symm a)) = _
    rw [ψ.symm_apply_apply]
  refine ⟨ρ, ?_, fun n => ?_⟩
  · exact (e.permCongrHom.injective.comp hπ).comp ψ.symm.injective
  · obtain ⟨R, hRf, h⟩ := hR n
    have hf : {y : Fin n ↪ ℕ | (fun j => e.symm (y j)) ∈ R}.Finite := by
      refine hRf.preimage (f := fun (y : Fin n ↪ ℕ) j => e.symm (y j)) ?_
      intro a _ b _ hab
      exact DFunLike.ext _ _ fun j => e.symm.injective (congrFun hab j)
    refine ⟨hf.toFinset, fun x => ?_⟩
    obtain ⟨y, hy, g, hg⟩ := h (fun j => e.symm (x j))
    have hyinj : Function.Injective y := by
      intro a b hab
      have : e.symm (x a) = e.symm (x b) := by rw [hg a, hg b, hab]
      exact x.injective (e.symm.injective this)
    let y' : Fin n ↪ ℕ := ⟨fun j => e (y j), e.injective.comp hyinj⟩
    refine ⟨y', ?_, ψ g, fun j => ?_⟩
    · rw [Set.Finite.mem_toFinset]
      show (fun j => e.symm (e (y j))) ∈ R
      simpa using hy
    · rw [hρ]
      show x j = e (π g (e.symm (e (y j))))
      rw [e.symm_apply_apply, ← hg, e.apply_symm_apply]
theorem main_aux :
    ∀ (K G Q : Type*) [Group K] [Group G] [Group Q]
      [Countable K] [Countable G] [Countable Q]
      (i : K →* G) (p : G →* Q),
      Function.Injective i → Function.Surjective p → i.range = p.ker →
      Oligomorphic Q → (Finite K ∨ Oligomorphic K) →
      (∃ s : Q →* G, p.comp s = MonoidHom.id Q ∧
        ∀ k q, Commute (i k) (s q)) → Oligomorphic G  := by
  intro K G Q _ _ _ _ _ _ i p hi hp hex hQ hK ⟨s, hs, hcomm⟩
  let φ : K × Q →* G :=
    { toFun := fun x => i x.1 * s x.2
      map_one' := by simp
      map_mul' := fun x y => by
        show i (x.1 * y.1) * s (x.2 * y.2) = i x.1 * s x.2 * (i y.1 * s y.2)
        rw [map_mul, map_mul, mul_assoc, mul_assoc, ← mul_assoc (i y.1), (hcomm y.1 x.2).eq, mul_assoc] }
  have hps : ∀ q, p (s q) = q := fun q => DFunLike.congr_fun hs q
  have hpi : ∀ k, p (i k) = 1 := fun k => by
    have : i k ∈ p.ker := hex ▸ ⟨k, rfl⟩
    exact this
  have hφ : Function.Bijective φ := by
    constructor
    · rintro ⟨k, q⟩ ⟨k', q'⟩ h
      have h' : i k * s q = i k' * s q' := h
      have hq : q = q' := by
        have := congrArg p h'
        rwa [map_mul, map_mul, hpi, hpi, one_mul, one_mul, hps, hps] at this
      subst hq
      rw [hi (mul_right_cancel h')]
    · intro g
      have : g * (s (p g))⁻¹ ∈ i.range := by
        rw [hex, MonoidHom.mem_ker, map_mul, map_inv, hps, mul_inv_cancel]
      obtain ⟨k, hk⟩ := this
      refine ⟨(k, p g), ?_⟩
      show i k * s (p g) = g
      rw [hk, inv_mul_cancel_right]
  let ψ : K × Q ≃* G := MulEquiv.ofBijective φ hφ
  obtain ⟨ρQ, hQi, hQo⟩ := hQ
  have FQ := full_cov Q ρQ hQo
  rcases hK with hKf | ⟨ρK, hKi, hKo⟩
  · let π : K × Q →* Equiv.Perm (ℕ × K) :=
      { toFun := fun x => Equiv.prodCongr (ρQ x.2) (Equiv.mulLeft x.1)
        map_one' := by
          ext a <;> simp
        map_mul' := fun x y => by
          ext a <;> simp [mul_assoc] }
    refine transfer_cov (α := ℕ × K) ψ π ?_ ?_
    · intro x y h
      have h1 : ∀ a : ℕ × K, π x a = π y a := fun a => by rw [h]
      have e1 : x.1 = y.1 := by
        have := congrArg Prod.snd (h1 (0, 1))
        simpa [π] using this
      have e2 : x.2 = y.2 := by
        refine hQi (Equiv.ext fun a => ?_)
        exact congrArg Prod.fst (h1 (a, 1))
      exact Prod.ext e1 e2
    · intro n
      obtain ⟨R, hRf, hR⟩ := FQ n
      refine ⟨(fun z : (Fin n → ℕ) × (Fin n → K) => fun j => (z.1 j, z.2 j)) '' (R ×ˢ Set.univ),
        (hRf.prod Set.finite_univ).image _, fun x => ?_⟩
      obtain ⟨y, hy, q, hq⟩ := hR (fun j => (x j).1)
      refine ⟨fun j => (y j, (x j).2), ⟨(y, fun j => (x j).2), ⟨hy, Set.mem_univ _⟩, rfl⟩, (1, q), fun j => ?_⟩
      exact Prod.ext (hq j) (by simp [π])
  · have FK := full_cov K ρK hKo
    let π : K × Q →* Equiv.Perm (ℕ ⊕ ℕ) :=
      { toFun := fun x => Equiv.sumCongr (ρK x.1) (ρQ x.2)
        map_one' := by
          ext a
          cases a <;> simp
        map_mul' := fun x y => by
          ext a
          cases a <;> simp }
    refine transfer_cov (α := ℕ ⊕ ℕ) ψ π ?_ ?_
    · intro x y h
      have h1 : ∀ a : ℕ ⊕ ℕ, π x a = π y a := fun a => by rw [h]
      have e1 : x.1 = y.1 := by
        refine hKi (Equiv.ext fun a => ?_)
        exact Sum.inl_injective (h1 (Sum.inl a))
      have e2 : x.2 = y.2 := by
        refine hQi (Equiv.ext fun a => ?_)
        exact Sum.inr_injective (h1 (Sum.inr a))
      exact Prod.ext e1 e2
    · intro n
      obtain ⟨R, hRf, hR⟩ := FK n
      obtain ⟨T, hTf, hT⟩ := FQ n
      refine ⟨(fun z : (Fin n → ℕ) × (Fin n → ℕ) × (Fin n → Bool) => fun j =>
          if z.2.2 j then Sum.inl (z.1 j) else Sum.inr (z.2.1 j)) '' (R ×ˢ (T ×ˢ Set.univ)),
        (hRf.prod (hTf.prod Set.finite_univ)).image _, fun x => ?_⟩
      obtain ⟨y, hy, k, hk⟩ := hR (fun j => Sum.elim id (fun _ => 0) (x j))
      obtain ⟨z, hz, q, hq⟩ := hT (fun j => Sum.elim (fun _ => 0) id (x j))
      refine ⟨_, ⟨(y, z, fun j => (x j).isLeft), ⟨hy, hz, Set.mem_univ _⟩, rfl⟩, (k, q), fun j => ?_⟩
      have hk' := hk j
      have hq' := hq j
      rcases hx : x j with a | a
      · rw [hx] at hk'
        simp [π, hx]
        simpa using hk'
      · rw [hx] at hq'
        simp [π, hx]
        simpa using hq'
end OMAAux_S_mo_372407

theorem OMA.solution : type_of% @OMA.S_mo_372407.main := by exact @OMAAux_S_mo_372407.main_aux
