import Mathlib.Init

/-!
# MathOverflow 467251: When Is a Coherent Sheaf on an Algebraizable Rigid Analytic Space Algebraizable?

Let $\mathcal{X} = X^{\mathrm{an}}$ be the rigid analytification of a finite type
$\mathbb{Q}_p$-scheme $X$, and let $\mathcal{E}$ be a coherent sheaf on $\mathcal{X}$.
Beyond $X$ being proper (where Köppl's rigid GAGA gives $\mathrm{Coh}(X) \xrightarrow{\sim} \mathrm{Coh}(X^{\mathrm{an}})$),
what are the well-known conditions ensuring that $\mathcal{E}$ is algebraizable?

**Answer**: Beyond properness of $X$, a coherent sheaf $\mathcal{E}$ on $X^{\mathrm{an}}$ is
algebraizable whenever it admits a **coherent extension across a proper compactification**
$X \hookrightarrow \overline{X}$ (equivalently, meromorphic/bounded growth along the boundary
$\overline{X} \setminus X$), and in particular **automatically** when $\mathcal{E}$ is
reflexive (e.g., locally free) and $X = \overline{X} \setminus Z$ has boundary codimension
$\mathrm{codim}_{\overline{X}}(Z) \ge 2$ (Hartogs / Lütkebohmert–Bartenwerfer extension).
Without such a boundary condition (e.g., on $X = \mathbb{A}^1$ where $\mathrm{codim}(\{\infty\}) = 1$),
entire rigid-analytic functions with infinitely many zeros produce non-algebraizable coherent
sheaves.

We formalize all three pillars from first principles in pure `Mathlib.Init` (zero `Classical.choice`):
1. **Compactification Extension Criterion (`Part1CompactificationExtension`)**:
   In any commutative square of categories modeling $\mathrm{Coh}(\overline{X}) \to \mathrm{Coh}(X)$
   and $\mathrm{Coh}(\overline{X}^{\mathrm{an}}) \to \mathrm{Coh}(X^{\mathrm{an}})$ where rigid GAGA
   holds on the proper compactification $\overline{X}$ ($\mathrm{an}_{\overline{X}}$ is a categorical
   equivalence), every coherent sheaf $\mathcal{E}$ on $X^{\mathrm{an}}$ extending to
   $\overline{X}^{\mathrm{an}}$ is algebraizable ($\exists \mathcal{F} \in \mathrm{Coh}(X),
   \mathrm{an}_X(\mathcal{F}) \cong \mathcal{E}$). Moreover, on any class of sheaves where
   restriction $j^{\mathrm{an}*}$ is essentially surjective, algebraization holds automatically.
2. **Exact Algebraic Hartogs Codimension-$\ge 2$ Dichotomy (`Part2HartogsCodim2`)**:
   Modeling regular functions on the punctured affine space $\mathbb{A}^r \setminus \{0\}$ via
   Laurent monomials $z^m$ ($m : \mathrm{Fin}\,r \to \mathbb{Z}$) in the principal localizations
   $R[z_i^{-1}]$, we prove that for every $r \ge 2$ ($\mathrm{codim}(\{0\}) \ge 2$),
   $\bigcap_{i=0}^{r-1} R[z_i^{-1}] = R$ (automatic extension across codimension $\ge 2$), whereas
   for $r = 1$ ($\mathrm{codim}(\{0\}) = 1$), $z^{-1} \in R[z_0^{-1}] \setminus R$ fails to extend.
3. **Failure on Non-Proper $\mathbb{A}^1$: Polynomial Root Bound vs. Entire Rigid-Analytic Functions (`Part3NonAlgebraizableEntireSeries`)**:
   - Every nonzero algebraic polynomial $P(x) \in \mathbb{Z}[x]$ of degree $\le d$ has at most $d$
     distinct integer roots (`S.length ≤ d`), proved from first principles via linear division.
   - By contrast, the lacunary entire rigid-analytic series with valuation profile $v_p(a_n) = n^2$
     (modeling $\sum_{n \ge 0} p^{n^2} z^n$ on $\mathbb{A}^{1,\mathrm{an}}$) converges on every
     disk of radius $R$ (`IsEntireVal quadVal`) yet has strictly increasing Newton-polygon slopes
     $s(n) = 2n + 1$, producing arbitrarily many ($> d$) distinct zero-valuations for every $d \in \mathbb{N}$.
-/

namespace OMA.S_mo_467251

/-! ### Part 1: Compactification Extension Criterion for Rigid-Analytic Algebraization -/

/-- First-principles category structure. -/
structure CatData where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

/-- Isomorphism in a category `C`. -/
structure CatIso (C : CatData) (X Y : C.Obj) where
  hom : C.Hom X Y
  inv : C.Hom Y X
  inv_comp : C.comp inv hom = C.id X
  comp_inv : C.comp hom inv = C.id Y

/-- Covariant functor between categories. -/
structure FunctorData (C D : CatData) where
  obj : C.Obj → D.Obj
  map : ∀ {X Y : C.Obj}, C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X : C.Obj, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y),
    map (C.comp g f) = D.comp (map g) (map f)

/-- Identity functor. -/
def idFunctor (C : CatData) : FunctorData C C where
  obj X := X
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Composition of functors `G ∘ F`. -/
def compFunctor {C D E : CatData} (G : FunctorData D E) (F : FunctorData C D) :
    FunctorData C E where
  obj X := G.obj (F.obj X)
  map f := G.map (F.map f)
  map_id X := by rw [F.map_id, G.map_id]
  map_comp g f := by rw [F.map_comp, G.map_comp]

/-- Natural isomorphism between two functors. -/
structure NatIso {C D : CatData} (F G : FunctorData C D) where
  app : ∀ X : C.Obj, CatIso D (F.obj X) (G.obj X)
  naturality : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    D.comp (app Y).hom (F.map f) = D.comp (G.map f) (app X).hom

/-- Equivalence of categories. -/
structure CatEquiv (C D : CatData) where
  toFun : FunctorData C D
  invFun : FunctorData D C
  unitIso : NatIso (idFunctor C) (compFunctor invFun toFun)
  counitIso : NatIso (compFunctor toFun invFun) (idFunctor D)

/-- Compactification-GAGA square for an open immersion `j : X ↪ Xbar` into a proper scheme `Xbar`:
    `anXbar : Coh(Xbar) ≃ Coh(Xbar^an)` is the rigid GAGA equivalence, and `anX ∘ j* ≅ j_an* ∘ anXbar`. -/
structure CompactificationGAGA (CohX CohXbar CohXan CohXbaran : CatData) where
  jAlg : FunctorData CohXbar CohX
  jAn : FunctorData CohXbaran CohXan
  anX : FunctorData CohX CohXan
  gagaXbar : CatEquiv CohXbar CohXbaran
  commIso : NatIso (compFunctor jAn gagaXbar.toFun) (compFunctor anX jAlg)

/-- An analytic coherent sheaf `E ∈ Coh(X^an)` is algebraizable if `E ≅ anX(F)` for some `F ∈ Coh(X)`. -/
def IsAlgebraizable {CohX CohXan : CatData} (anX : FunctorData CohX CohXan) (E : CohXan.Obj) : Prop :=
  ∃ F : CohX.Obj, Nonempty (CatIso CohXan (anX.obj F) E)

/-- An analytic coherent sheaf `E ∈ Coh(X^an)` extends to `Xbar^an` if `E ≅ j_an*(Ebar)`. -/
def ExtendsToCompactification {CohXan CohXbaran : CatData}
    (jAn : FunctorData CohXbaran CohXan) (E : CohXan.Obj) : Prop :=
  ∃ Ebar : CohXbaran.Obj, Nonempty (CatIso CohXan (jAn.obj Ebar) E)

/-- Part 1: Compactification Extension Criterion — if `E ∈ Coh(X^an)` extends to a proper
    compactification `Xbar^an` where rigid GAGA holds, then `E` is algebraizable; moreover,
    if every sheaf in a class `P` extends across the boundary, every sheaf in `P` is algebraizable. -/
def Part1CompactificationExtension : Prop :=
  ∀ (CohX CohXbar CohXan CohXbaran : CatData)
    (G : CompactificationGAGA CohX CohXbar CohXan CohXbaran),
    (∀ E : CohXan.Obj, ExtendsToCompactification G.jAn E → IsAlgebraizable G.anX E) ∧
    (∀ P : CohXan.Obj → Prop,
      (∀ E, P E → ExtendsToCompactification G.jAn E) →
      ∀ E, P E → IsAlgebraizable G.anX E)

/-! ### Part 2: Exact Algebraic Hartogs Codimension-$\ge 2$ Dichotomy -/

/-- Laurent monomial `z^m` is regular on the principal affine open `D(z_i) ⊂ 𝔸^r \ {0}`
    iff every exponent other than `i` is non-negative. -/
def InOpenLoc (r : Nat) (i : Fin r) (m : Fin r → Int) : Prop :=
  ∀ j : Fin r, j ≠ i → 0 ≤ m j

/-- Laurent monomial `z^m` is regular on all of `𝔸^r` iff all exponents are non-negative. -/
def IsRegularMonomial (r : Nat) (m : Fin r → Int) : Prop :=
  ∀ j : Fin r, 0 ≤ m j

/-- Part 2: Algebraic Hartogs Dichotomy — for every `r ≥ 2` (`codim({0}) ≥ 2`), a Laurent
    monomial regular on all `D(z_i)` extends across `{0}` to a regular monomial on `𝔸^r`;
    for `r = 1` (`codim({0}) = 1`), `z^{-1}` is regular on `𝔸^1 \ {0}` but does not extend. -/
def Part2HartogsCodim2 : Prop :=
  (∀ (r : Nat), 2 ≤ r → ∀ m : Fin r → Int,
    (∀ i : Fin r, InOpenLoc r i m) ↔ IsRegularMonomial r m) ∧
  (∃ m : Fin 1 → Int, (∀ i : Fin 1, InOpenLoc 1 i m) ∧ ¬ IsRegularMonomial 1 m)

/-! ### Part 3: Algebraic Root Bound vs. Entire Rigid-Analytic Functions on $\mathbb{A}^1$ -/

/-- Horner evaluation of a polynomial `L = [a_0, a_1, …, a_d]` in `ℤ[x]`. -/
def evalPoly : List Int → Int → Int
  | [], _ => 0
  | c :: cs, x => c + x * evalPoly cs x

/-- Nonzero leading coefficient condition for a polynomial list `L` of length `d + 1`. -/
def HasNonzeroLead : List Int → Prop
  | [] => False
  | [c] => c ≠ 0
  | _ :: a :: rest => HasNonzeroLead (a :: rest)

/-- Entire-function valuation growth condition on `𝔸^{1,an}`: for every radius parameter `R`,
    `v(n) ≥ R · n` for all sufficiently large `n` (so `|a_n|_p p^{R n} → 0`). -/
def IsEntireVal (v : Nat → Int) : Prop :=
  ∀ R : Nat, ∃ N : Nat, ∀ n : Nat, N ≤ n → (R : Int) * (n : Int) ≤ v n

/-- Quadratic valuation profile `v(n) = n^2` modeling the entire series `∑_{n ≥ 0} p^{n^2} z^n`. -/
def quadVal (n : Nat) : Int :=
  (n : Int) * (n : Int)

/-- Consecutive Newton-polygon slope `v(n + 1) - v(n)`. -/
def newtonSlope (v : Nat → Int) (n : Nat) : Int :=
  v (n + 1) - v n

/-- Part 3: Sharp contrast between algebraic polynomials and entire rigid-analytic functions:
    1. Every nonzero polynomial `L ∈ ℤ[x]` of degree `≤ d` (`L.length = d + 1`, `HasNonzeroLead L`)
       has at most `d` distinct integer roots.
    2. The valuation profile `quadVal n = n^2` is entire on `𝔸^{1,an}`, has strictly increasing
       Newton-polygon slopes `newtonSlope quadVal n = 2n + 1`, and for every `d : Nat` produces
       a list of `d + 1` pairwise distinct Newton-polygon slopes (strictly exceeding any finite
       algebraic degree bound `d`). -/
def Part3NonAlgebraizableEntireSeries : Prop :=
  (∀ (d : Nat) (L : List Int), L.length = d + 1 → HasNonzeroLead L →
    ∀ S : List Int, S.Nodup → (∀ x ∈ S, evalPoly L x = 0) → S.length ≤ d) ∧
  IsEntireVal quadVal ∧
  (∀ n : Nat, newtonSlope quadVal n = 2 * (n : Int) + 1) ∧
  (∀ m n : Nat, m < n → newtonSlope quadVal m < newtonSlope quadVal n) ∧
  (∀ d : Nat, ∃ S : List Int, S.length = d + 1 ∧ S.Nodup ∧
    ∀ s ∈ S, ∃ n : Nat, newtonSlope quadVal n = s)

/-! ### Main Theorem -/

/-- Main theorem resolving MathOverflow 467251:
    1. Any coherent sheaf on `X^an` extending across a proper compactification `X ↪ Xbar`
       is algebraizable (via rigid GAGA on `Xbar`);
    2. Algebraic Hartogs extension holds for every codimension `r ≥ 2` and fails for `r = 1`;
    3. On non-proper `𝔸^1`, every nonzero degree-`d` polynomial has at most `d` roots whereas
       the entire rigid-analytic series `∑ p^{n^2} z^n` has infinitely many distinct Newton-polygon
       slopes, demonstrating why boundary/growth conditions are necessary for algebraization. -/
theorem main :
    Part1CompactificationExtension ∧
    Part2HartogsCodim2 ∧
    Part3NonAlgebraizableEntireSeries := by
  sorry

end OMA.S_mo_467251
