import OMAStatements.S_mo_127293

/-!
Proof of OMA.S_mo_127293.main.

`X_j ↦ ∑_{f i = j} X_i` sends a non-face monomial `∏_{j ∈ τ} X_j` of `Δ'` to
`∑_{p} ∏_{j ∈ τ} X_{p j}` (`Finset.prod_sum`), and every summand is the monomial of
`σ = {p j}`, whose image under `f` is `τ`; since `f` is simplicial, `σ` is a non-face of `Δ`.
So the map descends to the quotients (`Ideal.Quotient.liftₐ`). Uniqueness, the identity law and
the composition law follow from the extensionality of algebra maps out of a quotient of a
polynomial ring, the last one after regrouping `∑_{g j = k} ∑_{f i = j}` fiberwise.
-/

namespace OMA.P_mo_127293

open OMA.S_mo_127293 MvPolynomial

lemma hom_ext (K : Type*) [Field K] {n : ℕ} (Δ : FinSimplicialComplex n) {S : Type*}
    [CommRing S] [Algebra K S] (φ ψ : StanleyReisnerRing K Δ →ₐ[K] S)
    (h : ∀ j, φ (Ideal.Quotient.mkₐ K (stanleyReisnerIdeal K Δ) (X j)) =
      ψ (Ideal.Quotient.mkₐ K (stanleyReisnerIdeal K Δ) (X j))) : φ = ψ :=
  Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun j => h j)

lemma key (K : Type*) [Field K] {n m : ℕ} (Δ : FinSimplicialComplex n)
    (Δ' : FinSimplicialComplex m) (f : Fin n → Fin m) (hf : IsSimplicialMap Δ Δ' f)
    (τ : Finset (Fin m)) (hτ : τ ∉ Δ'.faces) :
    (∏ j ∈ τ, ∑ i ∈ Finset.univ.filter (fun i : Fin n => f i = j), (X i : MvPolynomial (Fin n) K))
      ∈ stanleyReisnerIdeal K Δ := by
  classical
  rw [Finset.prod_sum]
  refine Ideal.sum_mem _ fun p hp => ?_
  rw [Finset.mem_pi] at hp
  have hpf : ∀ (j : Fin m) (hj : j ∈ τ), f (p j hj) = j := fun j hj => by
    have := hp j hj
    simpa using this
  set σ : Finset (Fin n) := τ.attach.image (fun x => p x.1 x.2) with hσ
  have hinj : Set.InjOn (fun x : {x // x ∈ τ} => p x.1 x.2) (τ.attach : Set {x // x ∈ τ}) := by
    intro x _ y _ hxy
    apply Subtype.ext
    have h1 := hpf x.1 x.2
    have h2 := hpf y.1 y.2
    simp only at hxy
    rw [← h1, ← h2, hxy]
  have hprod : (∏ x ∈ τ.attach, (X (p x.1 x.2) : MvPolynomial (Fin n) K)) = faceMonomial K σ := by
    rw [faceMonomial, hσ, Finset.prod_image hinj]
  rw [hprod]
  apply Ideal.subset_span
  refine ⟨σ, ?_, rfl⟩
  intro hσmem
  apply hτ
  have himg : σ.image f = τ := by
    ext j
    simp only [hσ, Finset.mem_image, Finset.mem_attach, true_and]
    constructor
    · rintro ⟨i, ⟨x, rfl⟩, rfl⟩
      rw [hpf x.1 x.2]; exact x.2
    · intro hj
      exact ⟨p j hj, ⟨⟨j, hj⟩, rfl⟩, hpf j hj⟩
  rw [← himg]
  exact hf σ hσmem

end OMA.P_mo_127293

open OMA.P_mo_127293 OMA.S_mo_127293 MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_127293.main := by
  intro K _
  refine ⟨?_, ?_, ?_⟩
  · intro n m Δ Δ' f hf
    classical
    let P : MvPolynomial (Fin m) K →ₐ[K] StanleyReisnerRing K Δ :=
      aeval fun j => ∑ i ∈ Finset.univ.filter (fun i : Fin n => f i = j),
        Ideal.Quotient.mkₐ K (stanleyReisnerIdeal K Δ) (X i)
    have hP : ∀ a ∈ stanleyReisnerIdeal K Δ', P a = 0 := by
      intro a ha
      have hle : stanleyReisnerIdeal K Δ' ≤ RingHom.ker P := by
        rw [stanleyReisnerIdeal, Ideal.span_le]
        rintro q ⟨τ, hτ, rfl⟩
        rw [SetLike.mem_coe, RingHom.mem_ker]
        have e : P (faceMonomial K τ) = Ideal.Quotient.mkₐ K (stanleyReisnerIdeal K Δ)
            (∏ j ∈ τ, ∑ i ∈ Finset.univ.filter (fun i : Fin n => f i = j), X i) := by
          simp [P, faceMonomial, map_prod, map_sum]
        rw [e, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
        exact key K Δ Δ' f hf τ hτ
      exact hle ha
    refine ⟨Ideal.Quotient.liftₐ _ P hP, fun j => ?_, fun ψ hψ => ?_⟩
    · have := AlgHom.congr_fun (Ideal.Quotient.liftₐ_comp _ P hP) (X j)
      rw [AlgHom.comp_apply] at this
      rw [this]
      simp [P]
    · apply hom_ext K Δ'
      intro j
      rw [hψ j]
      have := AlgHom.congr_fun (Ideal.Quotient.liftₐ_comp _ P hP) (X j)
      rw [AlgHom.comp_apply] at this
      rw [this]
      simp [P]
  · intro n Δ φ hφ
    apply hom_ext K Δ
    intro j
    rw [hφ j]
    simp [Finset.filter_eq']
  · intro n m l Δ Δ' Δ'' f g φf φg φgf hf hg hgf
    classical
    apply hom_ext K Δ''
    intro k
    rw [hgf k, AlgHom.comp_apply, hg k, map_sum]
    simp_rw [hf]
    symm
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter (fun i : Fin n => g (f i) = k))
      (t := Finset.univ.filter (fun j : Fin m => g j = k)) (g := f)]
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_filter] at hj
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h; exact ⟨by rw [h]; exact hj.2, h⟩
      · rintro ⟨_, h⟩; exact h
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi
