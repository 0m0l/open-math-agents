import Mathlib

/-!
# How big can a family of pairwise intersecting affine spaces be?

Source: https://mathoverflow.net/questions/188681
Credit: @kent234535
-/

namespace OMA.S_mo_188681

section Zariski

/-- A set in projective space is Zariski-closed if it is the common zero locus
of a family of homogeneous polynomials. -/
def IsProjZariskiClosed (K : Type) [Field K] (I : Type) [Fintype I]
    (Z : Set (Projectivization K (I → K))) : Prop :=
  ∃ S : Set (MvPolynomial I K),
    (∀ f ∈ S, ∃ d : ℕ, MvPolynomial.IsHomogeneous f d) ∧
    Z = { p : Projectivization K (I → K) | ∀ f ∈ S, MvPolynomial.eval p.rep f = 0 }

/-- Zariski topology on projective space `ℙ(I → K)`. -/
def projZariskiTopology (K : Type) [Field K] (I : Type) [Fintype I] :
    TopologicalSpace (Projectivization K (I → K)) :=
  have empty_closed : IsProjZariskiClosed K I ∅ := by
    refine ⟨{MvPolynomial.C 1}, ?_, ?_⟩
    · intro f hf
      rw [Set.mem_singleton_iff] at hf
      subst hf
      exact ⟨0, MvPolynomial.isHomogeneous_C I (1 : K)⟩
    · ext p
      simp
  have sInter_closed :
      ∀ A : Set (Set (Projectivization K (I → K))),
        (∀ Z ∈ A, IsProjZariskiClosed K I Z) → IsProjZariskiClosed K I (⋂₀ A) := by
    classical
    intro A hA
    choose S hShom hSZ using fun Z (hZ : Z ∈ A) => hA Z hZ
    refine ⟨⋃ Z : A, S Z.1 Z.2, ?_, ?_⟩
    · intro f hf
      rw [Set.mem_iUnion] at hf
      rcases hf with ⟨⟨Z, hZ⟩, hf⟩
      exact hShom Z hZ f hf
    · ext p
      simp only [Set.mem_sInter, Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists]
      constructor
      · intro hp f ⟨Z, hZ, hf⟩
        have hpZ : p ∈ Z := hp Z hZ
        rw [hSZ Z hZ] at hpZ
        exact hpZ f hf
      · intro hp Z hZ
        rw [hSZ Z hZ]
        intro f hf
        exact hp f ⟨Z, hZ, hf⟩
  have union_closed :
      ∀ Z₁ : Set (Projectivization K (I → K)), IsProjZariskiClosed K I Z₁ →
        ∀ Z₂ : Set (Projectivization K (I → K)), IsProjZariskiClosed K I Z₂ →
          IsProjZariskiClosed K I (Z₁ ∪ Z₂) := by
    intro Z₁ h₁ Z₂ h₂
    rcases h₁ with ⟨S₁, h₁hom, rfl⟩
    rcases h₂ with ⟨S₂, h₂hom, rfl⟩
    refine ⟨{ h : MvPolynomial I K | ∃ f ∈ S₁, ∃ g ∈ S₂, h = f * g }, ?_, ?_⟩
    · rintro h ⟨f, hf, g, hg, rfl⟩
      rcases h₁hom f hf with ⟨d₁, hd₁⟩
      rcases h₂hom g hg with ⟨d₂, hd₂⟩
      exact ⟨d₁ + d₂, hd₁.mul hd₂⟩
    · ext p
      simp only [Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · rintro (hp₁ | hp₂) h ⟨f, hf, g, hg, rfl⟩
        · simp [MvPolynomial.eval_mul, hp₁ f hf]
        · simp [MvPolynomial.eval_mul, hp₂ g hg]
      · intro hp
        by_contra hnot
        rw [not_or] at hnot
        rcases hnot with ⟨hnot₁, hnot₂⟩
        push Not at hnot₁ hnot₂
        rcases hnot₁ with ⟨f, hf, hfp⟩
        rcases hnot₂ with ⟨g, hg, hgp⟩
        have hmul := hp (f * g) ⟨f, hf, g, hg, rfl⟩
        rw [MvPolynomial.eval_mul] at hmul
        exact mul_ne_zero hfp hgp hmul
  TopologicalSpace.ofClosed
    { Z | IsProjZariskiClosed K I Z }
    empty_closed
    sInter_closed
    union_closed

end Zariski

section Grassmannian

/-- The Grassmannian `Gr(r, N)` of `r`-dimensional subspaces of `K^N`. -/
def Grassmannian (K : Type) [Field K] (r N : ℕ) : Type :=
  { W : Submodule K (Fin N → K) // Module.finrank K W = r }

/-- Strictly increasing `r`-tuples in `Fin N`, indexing Plücker coordinates. -/
def PluckerIdx (r N : ℕ) : Type :=
  { f : Fin r → Fin N // StrictMono f }

instance instFintypePluckerIdx (r N : ℕ) : Fintype (PluckerIdx r N) :=
  Subtype.fintype (fun f : Fin r → Fin N => StrictMono f)

noncomputable def pluckerVec {K : Type} [Field K] {r N : ℕ}
    (W : Grassmannian K r N) : PluckerIdx r N → K :=
  let b := Module.finBasisOfFinrankEq K W.1 W.2
  fun I => Matrix.det (fun i j => (b i).1 (I.1 j))

/-- Plücker embedding `Gr(r, N) → ℙ(PluckerIdx r N → K)`. -/
noncomputable def pluckerMap (K : Type) [Field K] (r N : ℕ) :
    Grassmannian K r N → Projectivization K (PluckerIdx r N → K) := fun W =>
  have hne : pluckerVec W ≠ 0 := by
    classical
    let b := Module.finBasisOfFinrankEq K W.1 W.2
    let M : Matrix (Fin r) (Fin N) K := fun i j => (b i).1 j
    let cols : Fin N → (Fin r → K) := fun j i => M i j
    have hspan : Submodule.span K (Set.range cols) = ⊤ := by
      by_contra hlt
      have hlt' : Submodule.span K (Set.range cols) < ⊤ := lt_top_iff_ne_top.mpr hlt
      rcases Submodule.exists_le_ker_of_lt_top _ hlt' with ⟨φ, hφ0, hφle⟩
      let c : Fin r → K := fun i => φ (Pi.single i 1)
      have hc_ne : c ≠ 0 := by
        intro hc
        have hci : ∀ i : Fin r, φ (Pi.single i (1 : K)) = 0 := congrFun hc
        apply hφ0
        apply LinearMap.ext
        intro x
        have hx : x = ∑ i : Fin r, x i • Pi.single i (1 : K) := by
          ext k
          simp [Pi.single_apply]
        rw [hx, map_sum]
        simp [map_smul, hci]
      have hcomb : ∑ i : Fin r, c i • b i = 0 := by
        apply Subtype.ext
        ext j
        simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, Submodule.coe_zero, Pi.zero_apply]
        have hcol_mem : cols j ∈ φ.ker := hφle (Submodule.subset_span ⟨j, rfl⟩)
        rw [LinearMap.mem_ker] at hcol_mem
        have hcol_eq : cols j = ∑ i : Fin r, M i j • Pi.single i (1 : K) := by
          ext i
          simp [cols, Pi.single_apply]
        rw [hcol_eq, map_sum] at hcol_mem
        simpa [c, M, smul_eq_mul, mul_comm] using hcol_mem
      have hind := b.linearIndependent
      rw [Fintype.linearIndependent_iff] at hind
      have hzero := hind c hcomb
      exact hc_ne (funext hzero)
    rcases exists_linearIndependent K (Set.range cols) with ⟨s, hs_sub, hs_span, hs_ind⟩
    rw [hspan] at hs_span
    have : Finite s := hs_ind.finite
    let : Fintype s := Fintype.ofFinite s
    let e_s : s ≃ Fin (Fintype.card s) := Fintype.equivFin s
    have hcard : Fintype.card s = r := by
      have hb_s : Module.Basis s K (Fin r → K) := Module.Basis.mk hs_ind (by
        simpa [Subtype.range_coe] using hs_span.ge)
      have hr := Module.finrank_eq_card_basis hb_s
      simpa [Module.finrank_fin_fun] using hr.symm
    choose idx hidx using fun x : s => hs_sub x.2
    let g : Fin r → Fin N := fun k => idx ((e_s.symm (Fin.cast hcard.symm k)))
    have hg_inj : Function.Injective g := by
      intro a b hab
      have h1 : cols (g a) = cols (g b) := congrArg cols hab
      have h2 : (e_s.symm (Fin.cast hcard.symm a)).1 = (e_s.symm (Fin.cast hcard.symm b)).1 := by
        rw [← hidx _, ← hidx _, h1]
      have h3 := Subtype.ext h2
      have h4 := e_s.symm.injective h3
      exact Fin.cast_injective _ h4
    let S : Finset (Fin N) := Finset.univ.image g
    have hScard : S.card = r := by
      rw [Finset.card_image_of_injective _ hg_inj, Finset.card_fin]
    let I : PluckerIdx r N := ⟨S.orderEmbOfFin hScard, (S.orderEmbOfFin hScard).strictMono⟩
    intro hzero
    have hdet0 : Matrix.det (fun i j => (b i).1 (I.1 j)) = 0 := by
      have := congrFun hzero I
      simpa [pluckerVec, b] using this
    have hmem_range : ∀ k : Fin r, I.1 k ∈ Set.range g := by
      intro k
      have hk : I.1 k ∈ S := Finset.orderEmbOfFin_mem S hScard k
      simpa [S] using hk
    choose σ hσ using hmem_range
    have hσ_inj : Function.Injective σ := by
      intro a b hab
      apply I.2.injective
      rw [← hσ a, ← hσ b, hab]
    let σe : Equiv.Perm (Fin r) := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσ_inj)
    have hsub_ind : LinearIndependent K (fun k : Fin r => cols (I.1 k)) := by
      have hind_g : LinearIndependent K (fun k : Fin r => cols (g k)) := by
        have hcomp : (fun k : Fin r => cols (g k)) =
            Subtype.val ∘ (fun k : Fin r => e_s.symm (Fin.cast hcard.symm k)) := by
          ext k i
          simp [g, hidx]
        rw [hcomp]
        exact hs_ind.comp _ (e_s.symm.injective.comp (Fin.cast_injective _))
      have hcomp2 : (fun k : Fin r => cols (I.1 k)) = (fun k : Fin r => cols (g k)) ∘ σe := by
        ext k i
        simp [σe, hσ]
      rw [hcomp2]
      exact hind_g.comp σe σe.injective
    have hcol_sub : (Matrix.of (fun i j => (b i).1 (I.1 j))).col = fun k : Fin r => cols (I.1 k) := rfl
    rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdet0 with ⟨v, hv0, hmv⟩
    apply hv0
    ext k
    have hlin : ∑ j : Fin r, v j • cols (I.1 j) = 0 := by
      ext i
      have := congrFun hmv i
      simpa [Matrix.mulVec, dotProduct, cols, mul_comm] using this
    rw [Fintype.linearIndependent_iff] at hsub_ind
    exact hsub_ind v hlin k
  Projectivization.mk K (pluckerVec W) hne

/-- Zariski topology on the Grassmannian `Gr(r, N)` induced by the Plücker embedding. -/
noncomputable instance instTopologicalSpaceGrassmannian (K : Type) [Field K] (r N : ℕ) :
    TopologicalSpace (Grassmannian K r N) :=
  TopologicalSpace.induced (pluckerMap K r N) (projZariskiTopology K (PluckerIdx r N))

end Grassmannian

/-- Does every closed irreducible base-point-free `k`-dimensional family `X ⊆ Gr(k+1, 2k+2)`
of pairwise-intersecting `k`-planes in `ℙ^{2k+1}` over an algebraically closed field of
characteristic `0` lie in some hyperplane `ℙ^{2k}`? -/
theorem main :
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K]
      (k : ℕ), 1 ≤ k →
      ∀ (X : Set (Grassmannian K (k + 1) (2 * k + 2))),
        IsClosed X →
        IsIrreducible X →
        topologicalKrullDim X = (k : WithBot ℕ∞) →
        (⨅ W ∈ X, W.1) = ⊥ →
        (∀ W₁ ∈ X, ∀ W₂ ∈ X, W₁.1 ⊓ W₂.1 ≠ ⊥) →
        ∃ H : Submodule K (Fin (2 * k + 2) → K),
          Module.finrank K H = 2 * k + 1 ∧ ∀ W ∈ X, W.1 ≤ H := by
  sorry

end OMA.S_mo_188681
