import OMAStatements.S_wp_birch_tate_conjecture

-- Reduction wp-birch-tate-conjecture.R1 of Birch–Tate conjecture
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- The statement bundles four assertions about a totally real number field F in any universe.
-- The split separates the three classical theorems it presupposes from the conjectural formula,
-- and states all four for number fields F : Type only:
--   H1 (elementary, known): w_2(F) exists, that is, there is a largest N such that the Galois
--       group of F(zeta_N) over F has exponent dividing two.
--   H2 (known, Hecke): the Dedekind zeta function of F continues holomorphically to the plane
--       minus the point 1, so its value at -1 is defined.
--   H3 (known, Garland and Quillen): K_2 of the ring of integers of F is finite.
--   H4 (the open core): the Birch–Tate formula #K_2(O_F) = |w_2(F) zeta_F(-1)|, for every N and z
--       with the two defining properties. It asserts no existence and no finiteness.
-- main lowers a number field F : Type u to F0 := Shrink F : Type through a basis over the
-- rationals, applies the four hypotheses to F0, and carries each part back along the ring
-- isomorphism F = F0: the stable Steinberg presentation and its center (kTwo_equiv), the
-- Dedekind zeta function through the ideals of each norm (dedekindZeta_congr), and the
-- cyclotomic levels through the uniqueness of cyclotomic extensions (levels_eq).

open OMA.S_wp_birch_tate_conjecture

namespace OMA.R_wp_birch_tate_conjecture_R1

def H1 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F],
    ∃ N : ℕ+, IsGreatest (cyclotomicLevels F) N

def H2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F],
    ∃ z : ℂ, IsDedekindValueAtMinusOne F z

def H3 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F],
    Finite (KTwo (NumberField.RingOfIntegers F))

def H4 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F] (N : ℕ+) (z : ℂ),
    IsGreatest (cyclotomicLevels F) N → IsDedekindValueAtMinusOne F z →
      (Nat.card (KTwo (NumberField.RingOfIntegers F)) : ℝ) = ‖((N : ℕ) : ℂ) * z‖

section KTwoTransport

variable {R S : Type*} [Ring R] [Ring S]

lemma map_x (f : R ≃+* S) (g : Generator R → Generator S)
    (hg : ∀ t : Generator R, g t = ⟨t.row, t.col, t.different, f t.entry⟩)
    (i j : ℕ) (h : i ≠ j) (a : R) :
    FreeGroup.map g (x i j h a) = x i j h (f a) := by
  simp [x, hg]

lemma relators_map_subset (f : R ≃+* S) (g : Generator R → Generator S)
    (hg : ∀ t : Generator R, g t = ⟨t.row, t.col, t.different, f t.entry⟩) :
    FreeGroup.map g '' steinbergRelators R ⊆ steinbergRelators S := by
  rintro _ ⟨w, hw, rfl⟩
  rcases hw with ⟨i, j, h, a, b, rfl⟩ | ⟨i, j, k, l, hij, hkl, a, b, hil, hjk, rfl⟩ |
    ⟨i, j, k, hij, hjk, hik, a, b, rfl⟩
  · left
    exact ⟨i, j, h, f a, f b, by
      simp only [map_mul, map_inv, map_x f g hg, map_add]⟩
  · right; left
    exact ⟨i, j, k, l, hij, hkl, f a, f b, hil, hjk, by
      simp only [commutatorElement_def, map_mul, map_inv, map_x f g hg]⟩
  · right; right
    exact ⟨i, j, k, hij, hjk, hik, f a, f b, by
      simp only [commutatorElement_def, map_mul, map_inv, map_x f g hg]⟩

/-- A ring isomorphism induces an isomorphism of the centers of the stable Steinberg groups. -/
lemma kTwo_equiv (f : R ≃+* S) : Nonempty (KTwo R ≃* KTwo S) := by
  let g : Generator R ≃ Generator S :=
    { toFun := fun t => ⟨t.row, t.col, t.different, f t.entry⟩
      invFun := fun t => ⟨t.row, t.col, t.different, f.symm t.entry⟩
      left_inv := fun t => by cases t; simp
      right_inv := fun t => by cases t; simp }
  have h1 : FreeGroup.freeGroupCongr g '' steinbergRelators R ⊆ steinbergRelators S :=
    relators_map_subset f g (fun _ => rfl)
  have h2 : FreeGroup.freeGroupCongr g.symm '' steinbergRelators S ⊆ steinbergRelators R :=
    relators_map_subset f.symm g.symm (fun _ => rfl)
  have h : FreeGroup.freeGroupCongr g '' steinbergRelators R = steinbergRelators S := by
    apply Set.Subset.antisymm h1
    intro w hw
    refine ⟨FreeGroup.freeGroupCongr g.symm w, h2 ⟨w, hw, rfl⟩, ?_⟩
    rw [← FreeGroup.freeGroupCongr_symm]
    exact MulEquiv.apply_symm_apply _ _
  exact ⟨Subgroup.centerCongr
    ((PresentedGroup.equivPresentedGroup (steinbergRelators R) g).trans
      (h ▸ MulEquiv.refl _))⟩

end KTwoTransport

section ZetaTransport

open NumberField

lemma dedekindZeta_congr {F₁ F₂ : Type*} [Field F₁] [Field F₂] [NumberField F₁] [NumberField F₂]
    (e : F₁ ≃+* F₂) (s : ℂ) : dedekindZeta F₁ s = dedekindZeta F₂ s := by
  unfold dedekindZeta
  congr 1
  funext n
  let f : 𝓞 F₁ ≃+* 𝓞 F₂ := RingOfIntegers.mapRingEquiv e
  have hnorm : ∀ I : Ideal (𝓞 F₁), Ideal.absNorm (I.map f) = Ideal.absNorm I := by
    intro I
    rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply,
      Submodule.cardQuot_apply]
    exact (Nat.card_congr (Ideal.quotientEquiv I (I.map f) f rfl).toEquiv).symm
  have hnorm' : ∀ J : Ideal (𝓞 F₂), Ideal.absNorm (J.map f.symm) = Ideal.absNorm J := by
    intro J
    rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply,
      Submodule.cardQuot_apply]
    exact (Nat.card_congr (Ideal.quotientEquiv J (J.map f.symm) f.symm rfl).toEquiv).symm
  congr 1
  refine Nat.card_congr
    { toFun := fun I => ⟨I.1.map f, (hnorm I.1).trans I.2⟩
      invFun := fun J => ⟨J.1.map f.symm, (hnorm' J.1).trans J.2⟩
      left_inv := fun I => Subtype.ext ?_
      right_inv := fun J => Subtype.ext ?_ }
  · show (I.1.map f).map f.symm = I.1
    rw [Ideal.map_symm, Ideal.comap_map_of_bijective _ f.bijective]
  · show (J.1.map f.symm).map f = J.1
    rw [Ideal.map_symm, Ideal.map_comap_of_surjective _ f.surjective]

lemma isDedekindValue_congr {F₁ F₂ : Type*} [Field F₁] [Field F₂] [NumberField F₁]
    [NumberField F₂] (e : F₁ ≃+* F₂) (z : ℂ) (h : IsDedekindValueAtMinusOne F₁ z) :
    IsDedekindValueAtMinusOne F₂ z := by
  obtain ⟨Z, hd, hz, h1⟩ := h
  exact ⟨Z, hd, fun s hs => (hz s hs).trans (dedekindZeta_congr e s), h1⟩

end ZetaTransport

section LevelTransport

lemma levels_subset {F₁ F₂ : Type*} [Field F₁] [Field F₂] [CharZero F₁] [CharZero F₂]
    (e : F₁ ≃+* F₂) : cyclotomicLevels F₁ ⊆ cyclotomicLevels F₂ := by
  intro n hn τ
  let _ : Algebra F₁ (CyclotomicField (n : ℕ) F₂) :=
    ((algebraMap F₂ (CyclotomicField (n : ℕ) F₂)).comp e.toRingHom).toAlgebra
  have hmap : ∀ a : F₁, algebraMap F₁ (CyclotomicField (n : ℕ) F₂) a =
      algebraMap F₂ (CyclotomicField (n : ℕ) F₂) (e a) := fun _ => rfl
  have hcyc : IsCyclotomicExtension {(n : ℕ)} F₁ (CyclotomicField (n : ℕ) F₂) := by
    refine ⟨fun ha ha' => IsCyclotomicExtension.exists_isPrimitiveRoot F₂ _ ha ha', fun y => ?_⟩
    have hy := IsCyclotomicExtension.adjoin_roots (S := {(n : ℕ)}) (A := F₂) y
    induction hy using Algebra.adjoin_induction with
    | mem z hz => exact Algebra.subset_adjoin hz
    | algebraMap r =>
      have : algebraMap F₂ (CyclotomicField (n : ℕ) F₂) r =
          algebraMap F₁ (CyclotomicField (n : ℕ) F₂) (e.symm r) := by
        rw [hmap, e.apply_symm_apply]
      rw [this]
      exact Subalgebra.algebraMap_mem _ _
    | add a b _ _ ha hb => exact Subalgebra.add_mem _ ha hb
    | mul a b _ _ ha hb => exact Subalgebra.mul_mem _ ha hb
  let ψ : CyclotomicField (n : ℕ) F₁ ≃ₐ[F₁] CyclotomicField (n : ℕ) F₂ :=
    IsCyclotomicExtension.algEquiv {(n : ℕ)} F₁ _ _
  let τ' : CyclotomicField (n : ℕ) F₂ ≃ₐ[F₁] CyclotomicField (n : ℕ) F₂ :=
    AlgEquiv.ofRingEquiv (f := τ.toRingEquiv) (fun a => by
      rw [hmap]
      exact τ.commutes (e a))
  have hσ := hn (ψ.trans (τ'.trans ψ.symm))
  ext y
  have h2 := DFunLike.congr_fun hσ (ψ.symm y)
  simp only [pow_two, AlgEquiv.mul_apply, AlgEquiv.one_apply, AlgEquiv.trans_apply,
    AlgEquiv.apply_symm_apply] at h2
  have h3 := ψ.symm.injective h2
  show τ (τ y) = y
  exact h3

lemma levels_eq {F₁ F₂ : Type*} [Field F₁] [Field F₂] [CharZero F₁] [CharZero F₂]
    (e : F₁ ≃+* F₂) : cyclotomicLevels F₁ = cyclotomicLevels F₂ :=
  Set.Subset.antisymm (levels_subset e) (levels_subset e.symm)

end LevelTransport

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_wp_birch_tate_conjecture.main := by
  intro h1 h2 h3 h4
  intro F _ _ _
  let eFin : F ≃ (Fin (Module.finrank ℚ F) → ℚ) := (Module.finBasis ℚ F).equivFun.toEquiv
  have : Small.{0} F := small_of_injective eFin.injective
  let F₀ : Type := Shrink.{0} F
  let eEq : F ≃ F₀ := equivShrink F
  let _ : Field F₀ := eEq.symm.field
  let e : F ≃+* F₀ :=
    { toEquiv := eEq
      map_mul' := fun a b => by
        show eEq (a * b) = eEq (eEq.symm (eEq a) * eEq.symm (eEq b))
        simp
      map_add' := fun a b => by
        show eEq (a + b) = eEq (eEq.symm (eEq a) + eEq.symm (eEq b))
        simp }
  have : NumberField F₀ := NumberField.of_ringEquiv F F₀ e
  have : NumberField.IsTotallyReal F₀ := NumberField.IsTotallyReal.ofRingEquiv e
  obtain ⟨N, hN⟩ := h1 F₀
  obtain ⟨z, hz⟩ := h2 F₀
  obtain ⟨k⟩ := kTwo_equiv (NumberField.RingOfIntegers.mapRingEquiv e)
  have hfin := h3 F₀
  have hN' : IsGreatest (cyclotomicLevels F) N := by rw [levels_eq e]; exact hN
  refine ⟨N, z, hN', isDedekindValue_congr e.symm z hz, ?_, ?_⟩
  · exact Finite.of_equiv _ k.symm.toEquiv
  · rw [Nat.card_congr k.toEquiv]
    exact h4 F₀ N z hN hz

end OMA.R_wp_birch_tate_conjecture_R1
