import Mathlib

/-!
# Independence of Abel-Jacobi trivial cycle classes from choice of resolution

Source: https://arxiv.org/abs/2404.10465
Paper: "The Beauville--Voisin--Franchetta conjecture and LLSS eightfolds"
Location: Section 1, unnumbered Proposition immediately following Definition `\ref{AJ}`(ii).

Statement formalized:
For a projective variety $X$ over $\mathbb{C}$ with rational-coefficient Chow groups $\mathrm{CH}_*(X)$,
and an adequate equivalence relation $\mathrm{CH}_*^{AJ} \subset \mathrm{CH}_*$ on smooth projective
varieties (stable under correspondences), define for any resolution of singularities
$r : \widetilde{X} \to X$ the subgroup
$$\mathrm{CH}_*^{AJ}(X) := \operatorname{im}\bigl(\mathrm{CH}_*^{AJ}(\widetilde{X}) \xrightarrow{r_*} \mathrm{CH}_*(X)\bigr) \subset \mathrm{CH}_*(X).$$
The proposition states that $\mathrm{CH}_*^{AJ}(X)$ does not depend on the choice of resolution
$\widetilde{X} \to X$.

Conventions and limitations:
- Because Mathlib does not yet formalize projective varieties, Chow groups, or the Griffiths
  intermediate Jacobian, projective varieties, smooth projective varieties, rational-coefficient
  Chow groups/rings, proper push-forwards, pull-backs, correspondences, and common domination of
  resolutions are axiomatized via `ChowAJData` (following the paper's Conventions and the exact
  facts cited in the proof: the projection formula, $f_* f^* = \deg(f)\,\mathrm{id}$ for generically
  finite dominant morphisms $f : V \to W$, and stability of the adequate equivalence relation `AJ`
  under correspondences).
- We omit the grading on $\mathrm{CH}_*$ and $\mathrm{CH}^*$; since proper push-forward preserves
  cycle dimension and pull-back preserves codimension, the ungraded statement matches the paper's
  direct sum $\mathrm{CH}_*^{AJ}(X)$ (for birational morphisms between resolutions, $\dim V = \dim W$
  and $\deg(f) = 1$, and more generally we assume `IsGenFinDom f → 0 < deg f` over $\mathbb{Q}$).
- The concrete fact that Abel-Jacobi equivalence is an adequate equivalence relation (cited in the
  paper as Saito Example 1.11) is taken as the field `corr_mem_AJ`.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2404_10465

/-- Axiomatization of rational-coefficient Chow groups on projective varieties, Chow rings on
smooth projective varieties, proper push-forwards, pull-backs, correspondences, an adequate
equivalence relation `AJ`, and common domination of resolutions by generically finite dominant
morphisms. -/
structure ChowAJData (Obj : Type) (Hom : Obj → Obj → Type)
    (SmObj : Type) (SmHom : SmObj → SmObj → Type)
    (CH : Obj → Type) [∀ X, AddCommGroup (CH X)] [∀ X, Module ℚ (CH X)]
    (CHSm : SmObj → Type) [∀ V, CommRing (CHSm V)] [∀ V, Algebra ℚ (CHSm V)] where
  comp : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z
  inc : SmObj → Obj
  incHom : ∀ {V W}, SmHom V W → Hom (inc V) (inc W)
  idSm : ∀ V, SmHom V V
  compSm : ∀ {U V W}, SmHom V W → SmHom U V → SmHom U W
  prodSm : SmObj → SmObj → SmObj
  fstSm : ∀ V W, SmHom (prodSm V W) V
  sndSm : ∀ V W, SmHom (prodSm V W) W
  prodMkSm : ∀ {U V W}, SmHom U V → SmHom U W → SmHom U (prodSm V W)
  fst_prodMk : ∀ {U V W} (f : SmHom U V) (g : SmHom U W), compSm (fstSm V W) (prodMkSm f g) = f
  snd_prodMk : ∀ {U V W} (f : SmHom U V) (g : SmHom U W), compSm (sndSm V W) (prodMkSm f g) = g
  toCH : ∀ V, CHSm V ≃ₗ[ℚ] CH (inc V)
  push : ∀ {X Y}, Hom X Y → (CH X →ₗ[ℚ] CH Y)
  push_comp : ∀ {X Y Z} (g : Hom Y Z) (f : Hom X Y), push (comp g f) = (push g).comp (push f)
  push_incHom_comp : ∀ {U V W} (g : SmHom V W) (f : SmHom U V),
    comp (incHom g) (incHom f) = incHom (compSm g f)
  push_idSm : ∀ V, push (incHom (idSm V)) = LinearMap.id
  pullSm : ∀ {V W}, SmHom V W → (CHSm W →+* CHSm V)
  pullSm_id : ∀ V, pullSm (idSm V) = RingHom.id (CHSm V)
  pullSm_comp : ∀ {U V W} (g : SmHom V W) (f : SmHom U V),
    pullSm (compSm g f) = (pullSm f).comp (pullSm g)
  proj_formula : ∀ {V W} (f : SmHom V W) (a : CHSm V) (b : CHSm W),
    (toCH W).symm (push (incHom f) (toCH V (a * pullSm f b))) =
      (toCH W).symm (push (incHom f) (toCH V a)) * b
  IsGenFinDom : ∀ {V W}, SmHom V W → Prop
  deg : ∀ {V W}, SmHom V W → ℕ
  deg_pos : ∀ {V W} (f : SmHom V W), IsGenFinDom f → 0 < deg f
  push_one_deg : ∀ {V W} (f : SmHom V W), IsGenFinDom f →
    (toCH W).symm (push (incHom f) (toCH V 1)) = (deg f : ℚ) • (1 : CHSm W)
  AJ : ∀ V : SmObj, Submodule ℚ (CHSm V)
  corr_mem_AJ : ∀ {V W : SmObj} (α : CHSm (prodSm V W)) (v : CHSm V),
    v ∈ AJ V →
      (toCH W).symm (push (incHom (sndSm V W)) (toCH (prodSm V W) (α * pullSm (fstSm V W) v))) ∈
        AJ W
  IsRes : ∀ {X : Obj} (V : SmObj), Hom (inc V) X → Prop
  res_dom : ∀ {X : Obj} {V₁ V₂ : SmObj} {r₁ : Hom (inc V₁) X} {r₂ : Hom (inc V₂) X},
    IsRes V₁ r₁ → IsRes V₂ r₂ →
      ∃ (Z : SmObj) (f₁ : SmHom Z V₁) (f₂ : SmHom Z V₂),
        IsGenFinDom f₁ ∧ IsGenFinDom f₂ ∧
        comp r₁ (incHom f₁) = comp r₂ (incHom f₂)

/-- The image of `AJ V` in `CH X` under a resolution `r : V → X`. -/
def CHAJ {Obj : Type} {Hom : Obj → Obj → Type}
    {SmObj : Type} {SmHom : SmObj → SmObj → Type}
    {CH : Obj → Type} [∀ X, AddCommGroup (CH X)] [∀ X, Module ℚ (CH X)]
    {CHSm : SmObj → Type} [∀ V, CommRing (CHSm V)] [∀ V, Algebra ℚ (CHSm V)]
    (D : ChowAJData Obj Hom SmObj SmHom CH CHSm)
    {X : Obj} (V : SmObj) (r : Hom (D.inc V) X) : Submodule ℚ (CH X) :=
  (D.AJ V).map ((D.push r).comp (D.toCH V).toLinearMap)

theorem main :
    ∀ (Obj : Type) (Hom : Obj → Obj → Type)
      (SmObj : Type) (SmHom : SmObj → SmObj → Type)
      (CH : Obj → Type) [∀ X, AddCommGroup (CH X)] [∀ X, Module ℚ (CH X)]
      (CHSm : SmObj → Type) [∀ V, CommRing (CHSm V)] [∀ V, Algebra ℚ (CHSm V)]
      (D : ChowAJData Obj Hom SmObj SmHom CH CHSm)
      (X : Obj) (V₁ V₂ : SmObj) (r₁ : Hom (D.inc V₁) X) (r₂ : Hom (D.inc V₂) X),
      D.IsRes V₁ r₁ → D.IsRes V₂ r₂ → CHAJ D V₁ r₁ = CHAJ D V₂ r₂ := by
  sorry

end OMA.S_arxiv_2404_10465
