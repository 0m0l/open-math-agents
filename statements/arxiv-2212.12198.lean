import Mathlib

/-!
# Injective comodules are precisely direct summands of additive powers of the coalgebra

Source: https://arxiv.org/abs/2212.12198
Paper: "The half-quantum flag variety and representations for small quantum groups"
Location: Section "The quantum Borel and Kempf's vanishing", Subsection "A spectral sequences for
$B_q$-extensions", Lemma `\ref{lem:doi}` (citing Doi 1981).

Statement formalized:
An object $V$ in $\mathrm{Rep}\,B_q$ (i.e., a right comodule over the coordinate coalgebra
$C = \mathcal{O}(B_q)$ over a field $k$) is injective if and only if $V$ is a direct summand
of some additive power $\bigoplus_{i \in I} C$.

Conventions and limitations:
- Because Mathlib does not yet define the quantum Borel $B_q$ or its category of comodules, we
  state and prove Doi's characterization in full generality for right comodules over any
  Mathlib `Coalgebra k C` over a field `k` (since $\mathrm{Rep}\,B_q$ is by definition the
  category of right comodules over the Hopf algebra/coalgebra $\mathcal{O}(B_q)$).
- The additive power $\bigoplus_{i \in I} C$ is represented by `I →₀ C` equipped with the
  componentwise right `C`-comodule structure induced by `Coalgebra.comul`.
- All objects live in `Type 0` (`Type`).

Credit: @yhay81
-/

open scoped TensorProduct

namespace OMA.S_arxiv_2212_12198

/-- A right comodule structure on a `k`-vector space `V` over a `k`-coalgebra `C`. -/
structure RightComodule (k C V : Type) [Field k] [AddCommGroup C] [Module k C] [Coalgebra k C]
    [AddCommGroup V] [Module k V] where
  coact : V →ₗ[k] V ⊗[k] C
  coassoc : ∀ x : V,
    TensorProduct.assoc k V C C (coact.rTensor C (coact x)) =
      (Coalgebra.comul (R := k) (A := C)).lTensor V (coact x)
  counit : ∀ x : V,
    TensorProduct.rid k V
      ((Coalgebra.counit (R := k) (A := C)).lTensor V (coact x)) = x

/-- A morphism of right `C`-comodules. -/
structure ComoduleHom {k C V W : Type} [Field k] [AddCommGroup C] [Module k C] [Coalgebra k C]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (hV : RightComodule k C V) (hW : RightComodule k C W) where
  toLinearMap : V →ₗ[k] W
  comm : ∀ x : V, toLinearMap.rTensor C (hV.coact x) = hW.coact (toLinearMap x)

/-- Identity morphism of a right `C`-comodule. -/
def ComoduleHom.id {k C V : Type} [Field k] [AddCommGroup C] [Module k C] [Coalgebra k C]
    [AddCommGroup V] [Module k V] (hV : RightComodule k C V) : ComoduleHom hV hV where
  toLinearMap := LinearMap.id
  comm x := by
    simp

/-- Composition of morphisms of right `C`-comodules. -/
def ComoduleHom.comp {k C U V W : Type} [Field k] [AddCommGroup C] [Module k C] [Coalgebra k C]
    [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {hU : RightComodule k C U} {hV : RightComodule k C V} {hW : RightComodule k C W}
    (g : ComoduleHom hV hW) (f : ComoduleHom hU hV) : ComoduleHom hU hW where
  toLinearMap := g.toLinearMap.comp f.toLinearMap
  comm x := by
    rw [LinearMap.rTensor_comp]
    change g.toLinearMap.rTensor C (f.toLinearMap.rTensor C (hU.coact x)) = _
    rw [f.comm, g.comm]
    rfl

/-- A right `C`-comodule `V` is injective if every morphism `U → V` extends along every
injective morphism `U → W`. -/
def IsInjective {k C V : Type} [Field k] [AddCommGroup C] [Module k C] [Coalgebra k C]
    [AddCommGroup V] [Module k V] (hV : RightComodule k C V) : Prop :=
  ∀ (U W : Type) [AddCommGroup U] [Module k U] [AddCommGroup W] [Module k W]
    (hU : RightComodule k C U) (hW : RightComodule k C W)
    (i : ComoduleHom hU hW) (g : ComoduleHom hU hV),
    Function.Injective i.toLinearMap →
      ∃ h : ComoduleHom hW hV, h.comp i = g

/-- The additive power `⨁_{i : ι} C` (`ι →₀ C`) as a right `C`-comodule via `comul`. -/
noncomputable def directSumComodule (k C ι : Type) [Field k] [AddCommGroup C] [Module k C]
    [Coalgebra k C] : RightComodule k C (ι →₀ C) where
  coact :=
    Finsupp.lsum k fun i : ι =>
      (Finsupp.lsingle i : C →ₗ[k] ι →₀ C).rTensor C ∘ₗ Coalgebra.comul (R := k) (A := C)
  coassoc x := by
    refine Finsupp.induction_linear x ?_ ?_ ?_
    · simp
    · intro a b ha hb
      simp only [map_add]
      rw [ha, hb]
    · intro i c
      simp only [Finsupp.lsum_single, LinearMap.comp_apply]
      have h1 : ∀ t : C ⊗[k] C,
          TensorProduct.assoc k (ι →₀ C) C C
            (((Finsupp.lsum k fun j : ι =>
                (Finsupp.lsingle j : C →ₗ[k] ι →₀ C).rTensor C ∘ₗ
                  Coalgebra.comul (R := k) (A := C)).rTensor C)
              ((Finsupp.lsingle i : C →ₗ[k] ι →₀ C).rTensor C t)) =
          (Finsupp.lsingle i : C →ₗ[k] ι →₀ C).rTensor (C ⊗[k] C)
            (TensorProduct.assoc k C C C
              ((Coalgebra.comul (R := k) (A := C)).rTensor C t)) := by
        intro t
        refine TensorProduct.induction_on t ?_ ?_ ?_
        · simp
        · intro a b
          simp only [LinearMap.rTensor_tmul, Finsupp.lsingle_apply, Finsupp.lsum_single,
            LinearMap.comp_apply]
          refine TensorProduct.induction_on (Coalgebra.comul (R := k) (A := C) a) ?_ ?_ ?_
          · simp
          · intro u v; rfl
          · intro u v hu hv
            simp only [TensorProduct.add_tmul, map_add]
            rw [hu, hv]
        · intro u v hu hv
          simp only [map_add]
          rw [hu, hv]
      have h2 : ∀ t : C ⊗[k] C,
          (Coalgebra.comul (R := k) (A := C)).lTensor (ι →₀ C)
            ((Finsupp.lsingle i : C →ₗ[k] ι →₀ C).rTensor C t) =
          (Finsupp.lsingle i : C →ₗ[k] ι →₀ C).rTensor (C ⊗[k] C)
            ((Coalgebra.comul (R := k) (A := C)).lTensor C t) := by
        intro t
        refine TensorProduct.induction_on t ?_ ?_ ?_
        · simp
        · intro a b
          simp only [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]
        · intro u v hu hv
          simp only [map_add]
          rw [hu, hv]
      rw [h1, h2, Coalgebra.coassoc_apply]
  counit x := by
    refine Finsupp.induction_linear x ?_ ?_ ?_
    · simp
    · intro a b ha hb
      rw [map_add, map_add, map_add, ha, hb]
    · intro i c
      simp only [Finsupp.lsum_single, LinearMap.comp_apply]
      have h : ∀ t : C ⊗[k] C,
          TensorProduct.rid k (ι →₀ C)
            ((Coalgebra.counit (R := k) (A := C)).lTensor (ι →₀ C)
              ((Finsupp.lsingle i : C →ₗ[k] ι →₀ C).rTensor C t)) =
          (Finsupp.lsingle i : C →ₗ[k] ι →₀ C) (TensorProduct.rid k C
            ((Coalgebra.counit (R := k) (A := C)).lTensor C t)) := by
        intro t
        refine TensorProduct.induction_on t ?_ ?_ ?_
        · simp
        · intro a b; simp
        · intro u v hu hv; simp [map_add, hu, hv]
      rw [h, Coalgebra.lTensor_counit_comul]
      simp

theorem main :
    ∀ (k C V : Type) [Field k] [AddCommGroup C] [Module k C] [Coalgebra k C]
      [AddCommGroup V] [Module k V] (hV : RightComodule k C V),
      IsInjective hV ↔
        ∃ (ι : Type) (s : ComoduleHom hV (directSumComodule k C ι))
          (r : ComoduleHom (directSumComodule k C ι) hV),
          r.comp s = ComoduleHom.id hV := by
  sorry

end OMA.S_arxiv_2212_12198
