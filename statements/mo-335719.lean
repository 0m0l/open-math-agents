import Mathlib.Logic.Basic

/-!
# Open restriction and Fourier transform on irreducible subquotients of perverse cohomologies

Source: https://mathoverflow.net/questions/335719

Let `D^b_c(X)` carry the perverse t-structure with finite-length abelian heart `Perv(X)`.
1. For an open embedding `j : U -> X`, the t-exact Serre quotient functor `j^* : Perv(X) -> Perv(U)`
   whose kernel consists of perverse sheaves supported on `X \ U` maps the irreducible perverse
   subquotients of the perverse cohomologies of any object `K` in `D^b_c(X)` surjectively onto
   those of `j^* K`: it sends to zero precisely the irreducible subquotients supported on `X \ U`,
   and induces a bijection (up to isomorphism) from those whose support intersects `U` onto the
   irreducible perverse subquotients of the perverse cohomologies of `j^* K`.
2. For a t-exact Fourier-Sato / Fourier-Deligne equivalence `F`, `F` induces a bijection
   (up to isomorphism) between the irreducible perverse subquotients of the perverse cohomologies
   of `K` and those of `F(K)`.
-/

namespace OMA.S_mo_335719

/-- An abelian category heart (such as `Perv(X)`) equipped with isomorphism, zero objects,
    and short exact sequences `0 -> A -> B -> C -> 0`. -/
structure FiniteLengthHeart where
  Obj : Type
  Iso : Obj → Obj → Prop
  iso_refl : ∀ A, Iso A A
  iso_symm : ∀ {A B}, Iso A B → Iso B A
  iso_trans : ∀ {A B C}, Iso A B → Iso B C → Iso A C
  IsZero : Obj → Prop
  isZero_iso : ∀ {A B}, Iso A B → IsZero A → IsZero B
  SES : Obj → Obj → Obj → Prop
  ses_iso : ∀ {A A' B B' C C'},
    Iso A A' → Iso B B' → Iso C C' → SES A B C → SES A' B' C'
  ses_zero_right : ∀ {A B C}, SES A B C → IsZero C → Iso A B

/-- An object `S` in `H` is simple (irreducible) if it is nonzero and every short exact
    sequence `0 -> A -> S -> C -> 0` has either `A = 0` or `C = 0`. -/
def IsSimple (H : FiniteLengthHeart) (S : H.Obj) : Prop :=
  ¬ H.IsZero S ∧ ∀ A C, H.SES A S C → H.IsZero A ∨ H.IsZero C

/-- A Jordan-Holder composition series of `M` in `H` with simple composition factors `l`. -/
inductive CompSeries (H : FiniteLengthHeart) : H.Obj → List H.Obj → Prop where
  | nil {M : H.Obj} : H.IsZero M → CompSeries H M []
  | cons {A M S : H.Obj} {l : List H.Obj} :
      IsSimple H S → H.SES A M S → CompSeries H A l → CompSeries H M (S :: l)

/-- Membership of an isomorphism class `S` among a list `l` of composition factors. -/
def HasFactor (H : FiniteLengthHeart) (l : List H.Obj) (S : H.Obj) : Prop :=
  ∃ S', List.Mem S' l ∧ H.Iso S' S

/-- Finite-length and Jordan-Holder uniqueness for an abelian heart `H`: every object admits
    a composition series, and the set of isomorphism classes of composition factors is
    independent of the chosen series. -/
def IsFiniteLength (H : FiniteLengthHeart) : Prop :=
  (∀ M : H.Obj, ∃ l : List H.Obj, CompSeries H M l) ∧
  (∀ M l₁ l₂, CompSeries H M l₁ → CompSeries H M l₂ →
    ∀ S, HasFactor H l₁ S ↔ HasFactor H l₂ S)

/-- `S` is an irreducible subquotient (composition factor) of `M` in `H`. -/
def IsIrredSubquotient (H : FiniteLengthHeart) (M S : H.Obj) : Prop :=
  ∃ l : List H.Obj, CompSeries H M l ∧ HasFactor H l S

/-- A bounded derived category of constructible sheaves equipped with the perverse t-structure
    and perverse cohomology functors `^p H^k`. -/
structure PerverseDerived where
  DObj : Type
  heart : FiniteLengthHeart
  finiteLength : IsFiniteLength heart
  pH : Int → DObj → heart.Obj

/-- `S` is an irreducible perverse subquotient of some perverse cohomology `^p H^k(K)`. -/
def IsPervSubquot (D : PerverseDerived) (K : D.DObj) (S : D.heart.Obj) : Prop :=
  ∃ k : Int, IsIrredSubquotient D.heart (D.pH k K) S

/-- Open restriction `j^* : D^b_c(X) -> D^b_c(U)` for an open subset `U subset X`:
    a t-exact functor inducing an exact Serre quotient `Perv(X) -> Perv(U)` whose kernel
    is the subcategory of perverse sheaves supported on `X \ U`, with unique intermediate
    extension on simple objects whose support meets `U`. -/
structure OpenRestriction (DX DU : PerverseDerived) where
  SupportedOnComplement : DX.heart.Obj → Prop
  jStarD : DX.DObj → DU.DObj
  jStar : DX.heart.Obj → DU.heart.Obj
  t_exact : ∀ k K, DU.heart.Iso (jStar (DX.pH k K)) (DU.pH k (jStarD K))
  map_iso : ∀ {A B}, DX.heart.Iso A B → DU.heart.Iso (jStar A) (jStar B)
  exact : ∀ {A B C}, DX.heart.SES A B C → DU.heart.SES (jStar A) (jStar B) (jStar C)
  zero_iff_supp : ∀ M, DU.heart.IsZero (jStar M) ↔ SupportedOnComplement M
  supp_of_zero : ∀ M, DX.heart.IsZero M → SupportedOnComplement M
  lift_ses : ∀ M A' C', DU.heart.SES A' (jStar M) C' →
    ∃ A C, DX.heart.SES A M C ∧ DU.heart.Iso (jStar A) A' ∧ DU.heart.Iso (jStar C) C'
  ic_unique : ∀ S₁ S₂,
    IsSimple DX.heart S₁ → IsSimple DX.heart S₂ →
    ¬ SupportedOnComplement S₁ → ¬ SupportedOnComplement S₂ →
    DU.heart.Iso (jStar S₁) (jStar S₂) → DX.heart.Iso S₁ S₂

/-- A t-exact Fourier-Sato / Fourier-Deligne equivalence on perverse sheaves. -/
structure FourierTransform (DE DEdual : PerverseDerived) where
  F_D : DE.DObj → DEdual.DObj
  F : DE.heart.Obj → DEdual.heart.Obj
  Finv : DEdual.heart.Obj → DE.heart.Obj
  t_exact : ∀ k K, DEdual.heart.Iso (F (DE.pH k K)) (DEdual.pH k (F_D K))
  F_iso : ∀ {A B}, DE.heart.Iso A B → DEdual.heart.Iso (F A) (F B)
  Finv_iso : ∀ {A B}, DEdual.heart.Iso A B → DE.heart.Iso (Finv A) (Finv B)
  F_exact : ∀ {A B C}, DE.heart.SES A B C → DEdual.heart.SES (F A) (F B) (F C)
  Finv_exact : ∀ {A B C}, DEdual.heart.SES A B C → DE.heart.SES (Finv A) (Finv B) (Finv C)
  Finv_F : ∀ M, DE.heart.Iso (Finv (F M)) M
  F_Finv : ∀ N, DEdual.heart.Iso (F (Finv N)) N
  F_zero : ∀ M, DE.heart.IsZero M → DEdual.heart.IsZero (F M)
  Finv_zero : ∀ N, DEdual.heart.IsZero N → DE.heart.IsZero (Finv N)

/-- Both questions in MO 335719 have affirmative answers:
    1. Open restriction `j^*` sends to zero precisely the irreducible perverse subquotients of
       perverse cohomologies supported on `X \ U`, and induces a bijection (up to isomorphism)
       from those whose support intersects `U` onto the irreducible perverse subquotients of
       the perverse cohomologies of `j^* K`.
    2. The Fourier-Sato / Fourier-Deligne transform induces a bijection (up to isomorphism)
       between the irreducible perverse subquotients of the perverse cohomologies of `K` and
       those of `F(K)`. -/
theorem main :
    (∀ (DX DU : PerverseDerived) (R : OpenRestriction DX DU) (K : DX.DObj),
      (∀ S, IsPervSubquot DX K S →
        (DU.heart.IsZero (R.jStar S) ↔ R.SupportedOnComplement S)) ∧
      (∀ S, IsPervSubquot DX K S → ¬ R.SupportedOnComplement S →
        IsPervSubquot DU (R.jStarD K) (R.jStar S)) ∧
      (∀ T, IsPervSubquot DU (R.jStarD K) T →
        ∃ S, IsPervSubquot DX K S ∧ ¬ R.SupportedOnComplement S ∧
          DU.heart.Iso (R.jStar S) T) ∧
      (∀ S₁ S₂, IsPervSubquot DX K S₁ → IsPervSubquot DX K S₂ →
        ¬ R.SupportedOnComplement S₁ → ¬ R.SupportedOnComplement S₂ →
        (DU.heart.Iso (R.jStar S₁) (R.jStar S₂) ↔ DX.heart.Iso S₁ S₂))) ∧
    (∀ (DE DEdual : PerverseDerived) (FT : FourierTransform DE DEdual) (K : DE.DObj),
      (∀ S, IsPervSubquot DE K S →
        IsPervSubquot DEdual (FT.F_D K) (FT.F S)) ∧
      (∀ T, IsPervSubquot DEdual (FT.F_D K) T →
        ∃ S, IsPervSubquot DE K S ∧ DEdual.heart.Iso (FT.F S) T) ∧
      (∀ S₁ S₂, IsPervSubquot DE K S₁ → IsPervSubquot DE K S₂ →
        (DEdual.heart.Iso (FT.F S₁) (FT.F S₂) ↔ DE.heart.Iso S₁ S₂))) := by
  sorry

end OMA.S_mo_335719
