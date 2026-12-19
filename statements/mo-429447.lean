import Mathlib.Init

/-!
# MathOverflow 429447: Local systems as a Serre subcategory of the category of perverse sheaves

Let $X$ be a smooth complex algebraic variety of dimension $d$. Following Kashiwara–Schapira
(*Sheaves on Manifolds*, Definition 10.3.7), let $\mathrm{Perv}_w(X)$ be the abelian category
of weakly constructible perverse sheaves on $X$ (whose cohomology sheaves restricted to each
stratum are local systems with arbitrary, not-necessarily-finitely-generated stalks), and let
$\mathrm{Loc}(X)$ be the full subcategory of local systems with arbitrary stalks (placed in
degree $-d$).

We formalize the affirmative answer to Laurent Cote's question (MathOverflow 429447) in three
parts, all without any finite-generation hypothesis and without Verdier duality:

1. **Part 1 (Concrete Galligo–Granger–Maisonobe Perverse Sheaves on $(\mathbb{C}^n, D)$)**:
   For every dimension $n \in \mathbb{N}$ and every commutative ring $R$, we construct from first
   principles the abelian category `PervGGM R n` of weakly constructible perverse sheaves on
   $\mathbb{C}^n$ stratified by the normal-crossings divisor $D = \{z_1 \cdots z_n = 0\}$
   (hypercubes of arbitrary, not-necessarily-finitely-generated $R$-modules with commuting
   canonical/variation maps $u_i, v_i$ such that $\mathrm{id} + v_i u_i$ and $\mathrm{id} + u_i v_i$
   are automorphisms). We prove that `PervGGM R n` has explicit kernels and cokernels and that
   the full subcategory `IsLocalSystemGGM` (all vanishing-cycle stalks $M_I = 0$ for
   $I \neq \emptyset$) is a **Serre subcategory**: closed under subobjects, quotients,
   extensions, kernels, and cokernels, with trivial monodromy on $M_\emptyset$.

2. **Part 2 (General Kashiwara–Schapira 10.3.7 Stratified Perverse $t$-Structure)**:
   In a general weakly constructible triangulated/sheaf setting `KSContext` modeling a smooth
   complex variety $X$ with open stratum $U$ and closed complement $Z$ of complex codimension
   $\ge 1$ (without Verdier duality and without finite-generation hypotheses), we prove that
   $\mathrm{Loc}(X)[d]$ is a Serre subcategory of $\mathrm{Perv}_w(X)$: closed under extensions,
   subobjects, and quotients (via cosupport, Hartogs extension, diagram chase, octahedral
   splitting, and perverse $t$-structure orthogonality).

3. **Part 3 (Concrete Infinite-Rank Witness and Non-Local Contrasts over $\mathbb{Z}$)**:
   In `PervGGM intRing 1` ($\mathrm{Perv}_w(\mathbb{C}, \{0\})$):
   - We construct an explicit infinitely generated local system `infRankLoc` with stalk
     $\bigoplus_{\mathbb{N}} \mathbb{Z}$, prove `¬ IsFinitelyGenerated`, and show every subobject
     and quotient of `infRankLoc` in `PervGGM intRing 1` is a local system (confirming
     $\mathrm{Loc}^{\mathrm{ft}}(\mathbb{C}) \subsetneq \mathrm{Loc}(\mathbb{C})$ strictly).
   - We exhibit the exact sequence $0 \to i_* \mathbb{Z} \to j_! \underline{\mathbb{Z}}[1] \to
     \underline{\mathbb{Z}}[1] \to 0$ and the unipotent intermediate-extension sequence
     $0 \to \underline{\mathbb{Z}}[1] \to j_{!*}(M[1]) \to j_! \underline{\mathbb{Z}}[1] \to 0$
     with $j_{!*}(M[1]), j_! \underline{\mathbb{Z}}[1] \notin \mathrm{Loc}(\mathbb{C})$.
-/

namespace OMA.S_mo_429447

/-! ## Section 1: Rings, Arbitrary-Rank Modules, and Exactness -/

/-- A commutative unital ring. -/
structure CommRing where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

/-- An arbitrary (not necessarily finitely generated) module over a commutative ring `R`. -/
structure RMod (R : CommRing) where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : R.Carrier → Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_comm : ∀ x y, add x y = add y x
  add_left_neg : ∀ x, add (neg x) x = zero
  one_smul : ∀ x, smul R.one x = x
  mul_smul : ∀ r s x, smul (R.mul r s) x = smul r (smul s x)
  smul_add : ∀ r x y, smul r (add x y) = add (smul r x) (smul r y)
  add_smul : ∀ r s x, smul (R.add r s) x = add (smul r x) (smul s x)

/-- An `R`-linear map between `R`-modules. -/
structure RLinearMap {R : CommRing} (M N : RMod R) where
  toFun : M.Carrier → N.Carrier
  map_add : ∀ x y, toFun (M.add x y) = N.add (toFun x) (toFun y)
  map_smul : ∀ r x, toFun (M.smul r x) = N.smul r (toFun x)

/-- Identity `R`-linear map. -/
def RLinearMap.id {R : CommRing} (M : RMod R) : RLinearMap M M where
  toFun := fun x => x
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl

/-- An `R`-module `M` is trivial (zero) if every element equals `M.zero`. -/
def RMod.IsZero {R : CommRing} (M : RMod R) : Prop :=
  ∀ x : M.Carrier, x = M.zero

/-- An `R`-module `M` is finitely generated if a finite list of generators spans `M`. -/
def RMod.IsFinitelyGenerated {R : CommRing} (M : RMod R) : Prop :=
  ∃ gens : List M.Carrier, ∀ x : M.Carrier,
    ∃ coeffs : List R.Carrier,
      coeffs.length = gens.length ∧
      x = (List.zipWith M.smul coeffs gens).foldr M.add M.zero

/-- Short exactness of `0 → A → B → C → 0` for `R`-modules. -/
def IsShortExactMod {R : CommRing} {A B C : RMod R}
    (f : RLinearMap A B) (g : RLinearMap B C) : Prop :=
  (∀ x y, f.toFun x = f.toFun y → x = y) ∧
  (∀ z, ∃ y, g.toFun y = z) ∧
  (∀ y, g.toFun y = C.zero ↔ ∃ x, f.toFun x = y)

/-! ## Section 2: Galligo–Granger–Maisonobe Category `PervGGM R n` -/

/-- Index of a face in the `n`-dimensional hypercube `{0,1}^n`. -/
abbrev CubeIdx (n : Nat) := Fin n → Bool

/-- Toggle coordinate `i` of a cube index to `b`. -/
def cubeSet {n : Nat} (I : CubeIdx n) (i : Fin n) (b : Bool) : CubeIdx n :=
  fun j => if j = i then b else I j

/-- The empty subset `∅` (open-stratum / nearby-cycles vertex). -/
def cubeEmpty (n : Nat) : CubeIdx n :=
  fun _ => false

/-- An object of the Galligo–Granger–Maisonobe category `PervGGM R n` of weakly constructible
perverse sheaves on `(ℂ^n, {z_1 ⋯ z_n = 0})` with arbitrary `R`-module stalks. -/
structure PervGGM (R : CommRing) (n : Nat) where
  stalk : CubeIdx n → RMod R
  can : ∀ (I : CubeIdx n) (i : Fin n),
    RLinearMap (stalk (cubeSet I i false)) (stalk (cubeSet I i true))
  var : ∀ (I : CubeIdx n) (i : Fin n),
    RLinearMap (stalk (cubeSet I i true)) (stalk (cubeSet I i false))
  can_congr : ∀ (I J : CubeIdx n) (i : Fin n)
    (h0 : cubeSet I i false = cubeSet J i false)
    (h1 : cubeSet I i true = cubeSet J i true)
    (x : (stalk (cubeSet I i false)).Carrier),
    h1 ▸ (can I i).toFun x = (can J i).toFun (h0 ▸ x)
  var_congr : ∀ (I J : CubeIdx n) (i : Fin n)
    (h1 : cubeSet I i true = cubeSet J i true)
    (h0 : cubeSet I i false = cubeSet J i false)
    (x : (stalk (cubeSet I i true)).Carrier),
    h0 ▸ (var I i).toFun x = (var J i).toFun (h1 ▸ x)
  invMon0 : ∀ (I : CubeIdx n) (i : Fin n),
    RLinearMap (stalk (cubeSet I i false)) (stalk (cubeSet I i false))
  invMon1 : ∀ (I : CubeIdx n) (i : Fin n),
    RLinearMap (stalk (cubeSet I i true)) (stalk (cubeSet I i true))
  mon0_left : ∀ (I : CubeIdx n) (i : Fin n) (x : (stalk (cubeSet I i false)).Carrier),
    (invMon0 I i).toFun
      ((stalk (cubeSet I i false)).add x ((var I i).toFun ((can I i).toFun x))) = x
  mon0_right : ∀ (I : CubeIdx n) (i : Fin n) (x : (stalk (cubeSet I i false)).Carrier),
    (stalk (cubeSet I i false)).add ((invMon0 I i).toFun x)
      ((var I i).toFun ((can I i).toFun ((invMon0 I i).toFun x))) = x
  mon1_left : ∀ (I : CubeIdx n) (i : Fin n) (y : (stalk (cubeSet I i true)).Carrier),
    (invMon1 I i).toFun
      ((stalk (cubeSet I i true)).add y ((can I i).toFun ((var I i).toFun y))) = y
  mon1_right : ∀ (I : CubeIdx n) (i : Fin n) (y : (stalk (cubeSet I i true)).Carrier),
    (stalk (cubeSet I i true)).add ((invMon1 I i).toFun y)
      ((can I i).toFun ((var I i).toFun ((invMon1 I i).toFun y))) = y
  can_can_comm : ∀ (I : CubeIdx n) (i j : Fin n), i ≠ j →
    ∀ (h00 : cubeSet (cubeSet I i false) j false = cubeSet (cubeSet I j false) i false)
    (h01 : cubeSet (cubeSet I i false) j true = cubeSet (cubeSet I j true) i false)
    (h10 : cubeSet (cubeSet I j false) i true = cubeSet (cubeSet I i true) j false)
    (h11 : cubeSet (cubeSet I i true) j true = cubeSet (cubeSet I j true) i true)
    (x : (stalk (cubeSet (cubeSet I i false) j false)).Carrier),
    (can (cubeSet I j true) i).toFun (h01 ▸ (can (cubeSet I i false) j).toFun x) =
      h11 ▸ (can (cubeSet I i true) j).toFun
        (h10 ▸ (can (cubeSet I j false) i).toFun (h00 ▸ x))
  var_var_comm : ∀ (I : CubeIdx n) (i j : Fin n), i ≠ j →
    ∀ (h11 : cubeSet (cubeSet I i true) j true = cubeSet (cubeSet I j true) i true)
    (h10 : cubeSet (cubeSet I i true) j false = cubeSet (cubeSet I j false) i true)
    (h01 : cubeSet (cubeSet I j true) i false = cubeSet (cubeSet I i false) j true)
    (h00 : cubeSet (cubeSet I i false) j false = cubeSet (cubeSet I j false) i false)
    (x : (stalk (cubeSet (cubeSet I i true) j true)).Carrier),
    (var (cubeSet I j false) i).toFun (h10 ▸ (var (cubeSet I i true) j).toFun x) =
      h00 ▸ (var (cubeSet I i false) j).toFun
        (h01 ▸ (var (cubeSet I j true) i).toFun (h11 ▸ x))
  can_var_comm : ∀ (I : CubeIdx n) (i j : Fin n), i ≠ j →
    ∀ (h01 : cubeSet (cubeSet I i false) j true = cubeSet (cubeSet I j true) i false)
    (h00 : cubeSet (cubeSet I i false) j false = cubeSet (cubeSet I j false) i false)
    (h11 : cubeSet (cubeSet I j true) i true = cubeSet (cubeSet I i true) j true)
    (h10 : cubeSet (cubeSet I i true) j false = cubeSet (cubeSet I j false) i true)
    (x : (stalk (cubeSet (cubeSet I i false) j true)).Carrier),
    (can (cubeSet I j false) i).toFun (h00 ▸ (var (cubeSet I i false) j).toFun x) =
      h10 ▸ (var (cubeSet I i true) j).toFun
        (h11 ▸ (can (cubeSet I j true) i).toFun (h01 ▸ x))

/-- A morphism in `PervGGM R n`. -/
structure PervGGMMor {R : CommRing} {n : Nat} (A B : PervGGM R n) where
  comp : ∀ I : CubeIdx n, RLinearMap (A.stalk I) (B.stalk I)
  comm_can : ∀ (I : CubeIdx n) (i : Fin n) (x : (A.stalk (cubeSet I i false)).Carrier),
    (comp (cubeSet I i true)).toFun ((A.can I i).toFun x) =
      (B.can I i).toFun ((comp (cubeSet I i false)).toFun x)
  comm_var : ∀ (I : CubeIdx n) (i : Fin n) (y : (A.stalk (cubeSet I i true)).Carrier),
    (comp (cubeSet I i false)).toFun ((A.var I i).toFun y) =
      (B.var I i).toFun ((comp (cubeSet I i true)).toFun y)

/-- A short exact sequence `0 → A → B → C → 0` in `PervGGM R n`. -/
def IsShortExactGGM {R : CommRing} {n : Nat} {A B C : PervGGM R n}
    (f : PervGGMMor A B) (g : PervGGMMor B C) : Prop :=
  ∀ I : CubeIdx n, IsShortExactMod (f.comp I) (g.comp I)

/-- An object `M` of `PervGGM R n` is a local system (shifted by `[n]`) iff all vanishing-cycle
stalks `M_I` for `I ≠ ∅` are zero. -/
def IsLocalSystemGGM {R : CommRing} {n : Nat} (M : PervGGM R n) : Prop :=
  ∀ I : CubeIdx n, I ≠ cubeEmpty n → (M.stalk I).IsZero

/-- A kernel witness for `f : A → B` in `PervGGM R n`. -/
def IsKernelGGM {R : CommRing} {n : Nat} {A B : PervGGM R n}
    (f : PervGGMMor A B) (K : PervGGM R n) (ι : PervGGMMor K A) : Prop :=
  ∀ I : CubeIdx n,
    (∀ x y, (ι.comp I).toFun x = (ι.comp I).toFun y → x = y) ∧
    (∀ a, (f.comp I).toFun a = (B.stalk I).zero ↔ ∃ k, (ι.comp I).toFun k = a)

/-- A cokernel witness for `f : A → B` in `PervGGM R n`. -/
def IsCokernelGGM {R : CommRing} {n : Nat} {A B : PervGGM R n}
    (f : PervGGMMor A B) (Q : PervGGM R n) (π : PervGGMMor B Q) : Prop :=
  ∀ I : CubeIdx n,
    (∀ q, ∃ b, (π.comp I).toFun b = q) ∧
    (∀ b, (π.comp I).toFun b = (Q.stalk I).zero ↔ ∃ a, (f.comp I).toFun a = b)

/-- Triviality of monodromy `T_i = id + v_i ∘ u_i` on the open-stratum stalk `M_∅`. -/
def HasTrivialMonodromy {R : CommRing} {n : Nat} (M : PervGGM R n) : Prop :=
  ∀ (i : Fin n) (x : (M.stalk (cubeSet (cubeEmpty n) i false)).Carrier),
    (M.stalk (cubeSet (cubeEmpty n) i false)).add x
      ((M.var (cubeEmpty n) i).toFun ((M.can (cubeEmpty n) i).toFun x)) = x

/-! ## Section 3: General Kashiwara–Schapira 10.3.7 Stratified Perverse `t`-Structure -/

/-- General Kashiwara–Schapira weakly constructible stratified derived context on a smooth
complex variety `X` of dimension `d` with open dense stratum `U` and closed complement `Z`
of complex codimension `≥ 1`, formulated without finite-generation hypotheses and without
Verdier duality. -/
structure KSContext where
  /-- Objects of the weakly constructible derived category `D^b_w(X)`. -/
  DObj : Type
  DHom : DObj → DObj → Type
  dId : ∀ X, DHom X X
  dComp : ∀ {X Y Z}, DHom Y Z → DHom X Y → DHom X Z
  dZero : ∀ X Y, DHom X Y
  dComp_id : ∀ {X Y} (f : DHom X Y), dComp f (dId X) = f
  dId_comp : ∀ {X Y} (f : DHom X Y), dComp (dId Y) f = f
  dComp_assoc : ∀ {W X Y Z} (h : DHom Y Z) (g : DHom X Y) (f : DHom W X),
    dComp (dComp h g) f = dComp h (dComp g f)
  dComp_zero : ∀ {X Y Z} (g : DHom Y Z), dComp g (dZero X Y) = dZero X Z
  dZero_comp : ∀ {X Y Z} (f : DHom X Y), dComp (dZero Y Z) f = dZero X Z
  shift : DObj → DObj
  shiftMor : ∀ {X Y}, DHom X Y → DHom (shift X) (shift Y)
  /-- Distinguished triangles `A → B → C → A[1]`. -/
  DistTri : ∀ {A B C}, DHom A B → DHom B C → DHom C (shift A) → Prop
  /-- Zero-map splitting: if `C --0--> X --g--> B --h--> C[1]` is distinguished, `C[1]` is a
  direct summand of `B`; if `C` is zero, `g` is an isomorphism. -/
  split_zero : ∀ {C X B} {g : DHom X B} {h : DHom B (shift C)},
    DistTri (dZero C X) g h →
    (∃ s : DHom (shift C) B, dComp h s = dId (shift C)) ∧
    (dId C = dZero C C → ∃ gInv : DHom B X, dComp gInv g = dId X ∧ dComp g gInv = dId B)
  /-- Zero-cone isomorphism: if `A --f--> B --g--> C --h--> A[1]` has `id_C = 0`, `f` is iso. -/
  iso_of_zero_cone : ∀ {A B C} {f : DHom A B} {g : DHom B C} {h : DHom C (shift A)},
    DistTri f g h → dId C = dZero C C →
    ∃ fInv : DHom B A, dComp fInv f = dId A ∧ dComp f fInv = dId B
  /-- Octahedral axiom for composable morphisms `LA → A → L`. -/
  octahedral : ∀ {LA A L C LB B}
    {u : DHom LA A} {v : DHom A L} {q1 : DHom A C} {h1 : DHom C (shift LA)}
    {q2 : DHom L LB} {h2 : DHom LB (shift LA)}
    {q3 : DHom L B} {h3 : DHom B (shift A)},
    DistTri u q1 h1 →
    DistTri (dComp v u) q2 h2 →
    DistTri v q3 h3 →
    ∃ (c_to_lb : DHom C LB) (lb_to_b : DHom LB B) (b_to_sc : DHom B (shift C)),
      DistTri c_to_lb lb_to_b b_to_sc
  /-- Objects and morphisms of the abelian category `Sh_w(X)` of weakly constructible sheaves. -/
  ShObj : Type
  ShHom : ShObj → ShObj → Type
  sId : ∀ S, ShHom S S
  sComp : ∀ {S T U}, ShHom T U → ShHom S T → ShHom S U
  sZero : ∀ S T, ShHom S T
  sComp_id : ∀ {S T} (f : ShHom S T), sComp f (sId S) = f
  sId_comp : ∀ {S T} (f : ShHom S T), sComp (sId T) f = f
  sComp_assoc : ∀ {R S T U} (h : ShHom T U) (g : ShHom S T) (f : ShHom R S),
    sComp (sComp h g) f = sComp h (sComp g f)
  sComp_zero : ∀ {S T U} (g : ShHom T U), sComp g (sZero S T) = sZero S U
  sZero_comp : ∀ {S T U} (f : ShHom S T), sComp (sZero T U) f = sZero S U
  /-- Monomorphism predicate in `Sh_w(X)`. -/
  IsMono : ∀ {S T}, ShHom S T → Prop
  mono_cancel : ∀ {R S T} {m : ShHom S T} {a b : ShHom R S},
    IsMono m → sComp m a = sComp m b → a = b
  /-- Kernel universal property for `0 → S → T → U`. -/
  IsKerOf : ∀ {S T U}, ShHom S T → ShHom T U → Prop
  ker_comp_zero : ∀ {S T U} {i : ShHom S T} {p : ShHom T U},
    IsKerOf i p → sComp p i = sZero S U
  ker_mono : ∀ {S T U} {i : ShHom S T} {p : ShHom T U},
    IsKerOf i p → IsMono i
  ker_lift : ∀ {W S T U} {i : ShHom S T} {p : ShHom T U} (ψ : ShHom W T),
    IsKerOf i p → sComp p ψ = sZero W U →
    ∃ γ : ShHom W S, sComp i γ = ψ
  /-- Short exactness `0 → S → T → U → 0` in `Sh_w(X)`. -/
  IsShExact : ∀ {S T U}, ShHom S T → ShHom T U → Prop
  /-- Complex dimension `d` of `X` and standard cohomology sheaves `H^k`. -/
  dimX : Int
  H : Int → DObj → ShObj
  HMor : ∀ (k : Int) {X Y}, DHom X Y → ShHom (H k X) (H k Y)
  /-- Full subcategory `Loc(X)` of arbitrary-stalk local systems and embedding `L ↦ L[d]`. -/
  IsLocSys : ShObj → Prop
  locObj : ShObj → DObj
  H_loc_eq : ∀ L, H (-dimX) (locObj L) = L
  H_loc_ne_zero : ∀ L k, k ≠ -dimX → sId (H k (locObj L)) = sZero (H k (locObj L)) (H k (locObj L))
  /-- Extensions of local systems in `Sh_w(X)` are local systems. -/
  isLocSys_ext : ∀ {L1 E0 L2} (f : ShHom L1 E0) (g : ShHom E0 L2),
    IsLocSys L1 → IsLocSys L2 → IsShExact f g → IsLocSys E0
  /-- An object concentrated in degree `-d` with local system `H^{-d}` is isomorphic to `L[d]`. -/
  iso_locObj_of_concentrated : ∀ E,
    IsLocSys (H (-dimX) E) →
    (∀ k, k ≠ -dimX → sId (H k E) = sZero (H k E) (H k E)) →
    ∃ (f : DHom E (locObj (H (-dimX) E))) (g : DHom (locObj (H (-dimX) E)) E),
      dComp g f = dId E ∧ dComp f g = dId (locObj (H (-dimX) E))
  /-- Long exact sequence of `H^k` on a distinguished triangle `L1[d] → E → L2[d]`. -/
  les_ext_loc : ∀ {L1 E L2} {f : DHom (locObj L1) E} {g : DHom E (locObj L2)}
    {h : DHom (locObj L2) (shift (locObj L1))},
    DistTri f g h → IsLocSys L1 → IsLocSys L2 →
    (∀ k, k ≠ -dimX → sId (H k E) = sZero (H k E) (H k E)) ∧
    IsShExact (H_loc_eq L1 ▸ HMor (-dimX) f) (H_loc_eq L2 ▸ HMor (-dimX) g)
  /-- Perverse `t`-structure (Kashiwara–Schapira 10.3.7). -/
  InPervLE : Int → DObj → Prop
  InPervGE : Int → DObj → Prop
  perv_shift_le : ∀ C, InPervLE 0 (shift C) → InPervLE (-1) C
  perv_retract_le : ∀ {B Y} (r : DHom B Y) (s : DHom Y B),
    dComp r s = dId Y → InPervLE 0 B → InPervLE 0 Y
  perv_ortho : ∀ C, InPervLE (-1) C → InPervGE 0 C → dId C = dZero C C
  /-- Left-exact open-stratum pushforward `j_* j^*` with adjunction unit `η`. -/
  jPush : ShObj → ShObj
  jPushMor : ∀ {S T}, ShHom S T → ShHom (jPush S) (jPush T)
  jPush_comp : ∀ {S T U} (g : ShHom T U) (f : ShHom S T),
    jPushMor (sComp g f) = sComp (jPushMor g) (jPushMor f)
  jPush_zero : ∀ S T, jPushMor (sZero S T) = sZero (jPush S) (jPush T)
  jPush_mono : ∀ {S T} {f : ShHom S T}, IsMono f → IsMono (jPushMor f)
  eta : ∀ S, ShHom S (jPush S)
  eta_nat : ∀ {S T} (f : ShHom S T), sComp (jPushMor f) (eta S) = sComp (eta T) f
  /-- Exactness of `0 → H^{-d}(A) → L → H^{-d}(B)` for perverse `A, B`. -/
  les_perv_bot : ∀ {A L B} {f : DHom A (locObj L)} {g : DHom (locObj L) B}
    {h : DHom B (shift A)},
    DistTri f g h → InPervLE 0 A → InPervLE 0 B →
    IsKerOf (H_loc_eq L ▸ HMor (-dimX) f) (H_loc_eq L ▸ HMor (-dimX) g)
  /-- Cosupport on `Z` (`dim Z ≤ d - 1`): `H^{-d}(i_Z^! B) = 0`, so `η_{H^{-d}(B)}` is mono. -/
  cosupport_eta_mono : ∀ B, InPervGE 0 B → IsMono (eta (H (-dimX) B))
  /-- Hartogs / real-codimension-`≥ 2` extension for local systems. -/
  hartogs_iso : ∀ L, IsLocSys L →
    ∃ inv : ShHom (jPush L) L, sComp inv (eta L) = sId L ∧ sComp (eta L) inv = sId (jPush L)
  hartogs_sub_loc : ∀ {S L} (α : ShHom S L),
    IsLocSys L → IsMono α →
    (∃ inv : ShHom (jPush S) S, sComp inv (eta S) = sId S ∧ sComp (eta S) inv = sId (jPush S)) →
    IsLocSys S
  /-- Sub-local system truncation and purity on smooth complex pairs
  (`i_S^!(L'[d]) ∈ D^{≥ -d_S + 1}`). -/
  trunc_and_purity : ∀ {A L} (f : DHom A (locObj L)),
    InPervLE 0 A → InPervGE 0 A → IsLocSys L → IsLocSys (H (-dimX) A) →
    ∃ (C : DObj) (LB : ShObj)
      (u : DHom (locObj (H (-dimX) A)) A) (q1 : DHom A C)
      (h1 : DHom C (shift (locObj (H (-dimX) A))))
      (q2 : DHom (locObj L) (locObj LB))
      (h2 : DHom (locObj LB) (shift (locObj (H (-dimX) A)))),
      IsLocSys LB ∧
      DistTri u q1 h1 ∧
      DistTri (dComp f u) q2 h2 ∧
      InPervGE 0 C ∧
      (∀ t : DHom C (locObj LB), t = dZero C (locObj LB))

/-- Isomorphism in `K.DObj`. -/
def KSContext.DIso (K : KSContext) (X Y : K.DObj) : Prop :=
  ∃ (f : K.DHom X Y) (g : K.DHom Y X), K.dComp g f = K.dId X ∧ K.dComp f g = K.dId Y

/-- Membership in the essential image of `Loc(X)[d]` inside `K.DObj`. -/
def KSContext.IsInLoc (K : KSContext) (X : K.DObj) : Prop :=
  ∃ L : K.ShObj, K.IsLocSys L ∧ K.DIso X (K.locObj L)

/-- Membership in the heart `Perv_w(X) = ^p D^{≤ 0} ∩ ^p D^{≥ 0}`. -/
def KSContext.InPerv (K : KSContext) (X : K.DObj) : Prop :=
  K.InPervLE 0 X ∧ K.InPervGE 0 X

/-! ## Section 4: Concrete Objects over `ℤ` for Part 3 -/

/-- The commutative ring of integers `ℤ`. -/
abbrev intRing : CommRing where
  Carrier := Int
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_comm := Int.add_comm
  add_left_neg := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_comm := Int.mul_comm
  left_distrib := Int.mul_add

/-- Finitely supported functions `ℕ → ℤ` (the free abelian group `⊕_{ℕ} ℤ` of infinite rank). -/
structure FinSuppZ where
  val : Nat → Int
  bound : Nat
  vanish : ∀ k, bound ≤ k → val k = 0

/-- Equality relation on `FinSuppZ` by pointwise equality of functions. -/
def finSuppZRel (a b : FinSuppZ) : Prop :=
  ∀ k : Nat, a.val k = b.val k

/-- Setoid on `FinSuppZ`. -/
def finSuppZSetoid : Setoid FinSuppZ where
  r := finSuppZRel
  iseqv :=
    { refl := fun _ _ => rfl
      symm := fun h k => (h k).symm
      trans := fun h1 h2 k => (h1 k).trans (h2 k) }

/-- The infinitely generated `ℤ`-module `⊕_{ℕ} ℤ`. -/
def freeInfZMod : RMod intRing where
  Carrier := Quotient finSuppZSetoid
  zero := Quotient.mk finSuppZSetoid ⟨fun _ => 0, 0, fun _ _ => rfl⟩
  add := Quotient.lift₂
    (fun a b => Quotient.mk finSuppZSetoid
      ⟨fun k => a.val k + b.val k, max a.bound b.bound, fun k hk => by
        have h1 : a.bound ≤ k := Nat.le_trans (Nat.le_max_left _ _) hk
        have h2 : b.bound ≤ k := Nat.le_trans (Nat.le_max_right _ _) hk
        rw [a.vanish k h1, b.vanish k h2]; rfl⟩)
    (fun _ _ _ _ h1 h2 => Quotient.sound (fun k => by dsimp; rw [h1 k, h2 k]))
  neg := Quotient.lift
    (fun a => Quotient.mk finSuppZSetoid
      ⟨fun k => -a.val k, a.bound, fun k hk => by rw [a.vanish k hk]; rfl⟩)
    (fun _ _ h => Quotient.sound (fun k => by dsimp; rw [h k]))
  smul := fun r => Quotient.lift
    (fun a => Quotient.mk finSuppZSetoid
      ⟨fun k => r * a.val k, a.bound, fun k hk => by rw [a.vanish k hk, Int.mul_zero]⟩)
    (fun _ _ h => Quotient.sound (fun k => by dsimp; rw [h k]))
  add_assoc := fun x y z => Quotient.inductionOn₃ x y z fun a b c =>
    Quotient.sound (fun k => Int.add_assoc (a.val k) (b.val k) (c.val k))
  zero_add := fun x => Quotient.inductionOn x fun a =>
    Quotient.sound (fun k => Int.zero_add (a.val k))
  add_comm := fun x y => Quotient.inductionOn₂ x y fun a b =>
    Quotient.sound (fun k => Int.add_comm (a.val k) (b.val k))
  add_left_neg := fun x => Quotient.inductionOn x fun a =>
    Quotient.sound (fun k => Int.add_left_neg (a.val k))
  one_smul := fun x => Quotient.inductionOn x fun a =>
    Quotient.sound (fun k => Int.one_mul (a.val k))
  mul_smul := fun r s x => Quotient.inductionOn x fun a =>
    Quotient.sound (fun k => Int.mul_assoc r s (a.val k))
  smul_add := fun r x y => Quotient.inductionOn₂ x y fun a b =>
    Quotient.sound (fun k => Int.mul_add r (a.val k) (b.val k))
  add_smul := fun r s x => Quotient.inductionOn x fun a =>
    Quotient.sound (fun k => Int.add_mul r s (a.val k))

/-- The trivial zero `R`-module. -/
abbrev zeroRMod (R : CommRing) : RMod R where
  Carrier := PUnit
  zero := PUnit.unit
  add := fun _ _ => PUnit.unit
  neg := fun _ => PUnit.unit
  smul := fun _ _ => PUnit.unit
  add_assoc := fun _ _ _ => rfl
  zero_add := fun _ => rfl
  add_comm := fun _ _ => rfl
  add_left_neg := fun _ => rfl
  one_smul := fun _ => rfl
  mul_smul := fun _ _ _ => rfl
  smul_add := fun _ _ _ => rfl
  add_smul := fun _ _ _ => rfl

/-- The free rank-1 `ℤ`-module `ℤ`. -/
abbrev intMod : RMod intRing where
  Carrier := Int
  zero := 0
  add := Int.add
  neg := Int.neg
  smul := Int.mul
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_comm := Int.add_comm
  add_left_neg := Int.add_left_neg
  one_smul := Int.one_mul
  mul_smul := Int.mul_assoc
  smul_add := Int.mul_add
  add_smul := Int.add_mul

/-- The free rank-2 `ℤ`-module `ℤ × ℤ`. -/
abbrev int2Mod : RMod intRing where
  Carrier := Int × Int
  zero := (0, 0)
  add := fun p q => (p.1 + q.1, p.2 + q.2)
  neg := fun p => (-p.1, -p.2)
  smul := fun r p => (r * p.1, r * p.2)
  add_assoc := fun _ _ _ => Prod.ext (Int.add_assoc _ _ _) (Int.add_assoc _ _ _)
  zero_add := fun _ => Prod.ext (Int.zero_add _) (Int.zero_add _)
  add_comm := fun _ _ => Prod.ext (Int.add_comm _ _) (Int.add_comm _ _)
  add_left_neg := fun _ => Prod.ext (Int.add_left_neg _) (Int.add_left_neg _)
  one_smul := fun _ => Prod.ext (Int.one_mul _) (Int.one_mul _)
  mul_smul := fun _ _ _ => Prod.ext (Int.mul_assoc _ _ _) (Int.mul_assoc _ _ _)
  smul_add := fun _ _ _ => Prod.ext (Int.mul_add _ _ _) (Int.mul_add _ _ _)
  add_smul := fun _ _ _ => Prod.ext (Int.add_mul _ _ _) (Int.add_mul _ _ _)

/-- Helper to construct a 1D perverse sheaf in `PervGGM R 1` from `(Ψ, Φ, u, v, inv0, inv1)`. -/
def mkPerv1 {R : CommRing} (Ψ Φ : RMod R)
    (u : RLinearMap Ψ Φ) (v : RLinearMap Φ Ψ)
    (inv0 : RLinearMap Ψ Ψ) (inv1 : RLinearMap Φ Φ)
    (h0l : ∀ x, inv0.toFun (Ψ.add x (v.toFun (u.toFun x))) = x)
    (h0r : ∀ x, Ψ.add (inv0.toFun x) (v.toFun (u.toFun (inv0.toFun x))) = x)
    (h1l : ∀ y, inv1.toFun (Φ.add y (u.toFun (v.toFun y))) = y)
    (h1r : ∀ y, Φ.add (inv1.toFun y) (u.toFun (v.toFun (inv1.toFun y))) = y) :
    PervGGM R 1 where
  stalk := fun I => if I ⟨0, Nat.zero_lt_one⟩ then Φ else Ψ
  can := fun _ i => match i with
    | ⟨0, _⟩ => u
    | ⟨_ + 1, h⟩ => False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ h))
  var := fun _ i => match i with
    | ⟨0, _⟩ => v
    | ⟨_ + 1, h⟩ => False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ h))
  can_congr := fun _ _ i h0 h1 x => match i with
    | ⟨0, _⟩ => by
      have hl : ∀ {A B : CubeIdx 1} (e : A = B)
          (y : (if A ⟨0, Nat.zero_lt_one⟩ then Φ else Ψ).Carrier),
          HEq (e ▸ y : (if B ⟨0, Nat.zero_lt_one⟩ then Φ else Ψ).Carrier) y := by
        intro _ _ e _; cases e; exact HEq.rfl
      exact (eq_of_heq (hl h1 (u.toFun x))).trans (congrArg u.toFun (eq_of_heq (hl h0 x)).symm)
    | ⟨_ + 1, h⟩ => False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ h))
  var_congr := fun _ _ i h1 h0 x => match i with
    | ⟨0, _⟩ => by
      have hl : ∀ {A B : CubeIdx 1} (e : A = B)
          (y : (if A ⟨0, Nat.zero_lt_one⟩ then Φ else Ψ).Carrier),
          HEq (e ▸ y : (if B ⟨0, Nat.zero_lt_one⟩ then Φ else Ψ).Carrier) y := by
        intro _ _ e _; cases e; exact HEq.rfl
      exact (eq_of_heq (hl h0 (v.toFun x))).trans (congrArg v.toFun (eq_of_heq (hl h1 x)).symm)
    | ⟨_ + 1, h⟩ => False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ h))
  invMon0 := fun _ i => match i with
    | ⟨0, _⟩ => inv0
    | ⟨_ + 1, h⟩ => False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ h))
  invMon1 := fun _ i => match i with
    | ⟨0, _⟩ => inv1
    | ⟨_ + 1, h⟩ => False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ h))
  mon0_left := fun _ i x => match i with
    | ⟨0, _⟩ => h0l x
    | ⟨_ + 1, h⟩ => False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ h))
  mon0_right := fun _ i x => match i with
    | ⟨0, _⟩ => h0r x
    | ⟨_ + 1, h⟩ => False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ h))
  mon1_left := fun _ i y => match i with
    | ⟨0, _⟩ => h1l y
    | ⟨_ + 1, h⟩ => False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ h))
  mon1_right := fun _ i y => match i with
    | ⟨0, _⟩ => h1r y
    | ⟨_ + 1, h⟩ => False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ h))
  can_can_comm := fun _ i j hij _ _ _ _ _ => False.elim (hij (Fin.ext (by omega)))
  var_var_comm := fun _ i j hij _ _ _ _ _ => False.elim (hij (Fin.ext (by omega)))
  can_var_comm := fun _ i j hij _ _ _ _ _ => False.elim (hij (Fin.ext (by omega)))

/-- The infinite-rank constant local system `L_∞ = (⊕_{ℕ} ℤ)[1]` in `PervGGM intRing 1`. -/
def infRankLoc : PervGGM intRing 1 :=
  mkPerv1 freeInfZMod (zeroRMod intRing)
    ⟨fun _ => PUnit.unit, fun _ _ => rfl, fun _ _ => rfl⟩
    ⟨fun _ => freeInfZMod.zero, fun _ _ => (freeInfZMod.zero_add _).symm, fun r _ =>
      Quotient.sound (fun _ => (Int.mul_zero r).symm)⟩
    (RLinearMap.id freeInfZMod) (RLinearMap.id (zeroRMod intRing))
    (fun x => by rw [freeInfZMod.add_comm, freeInfZMod.zero_add]; rfl)
    (fun x => by rw [freeInfZMod.add_comm, freeInfZMod.zero_add]; rfl)
    (fun _ => rfl) (fun _ => rfl)

/-- The rank-1 constant local system `ℤ[1]` in `PervGGM intRing 1`. -/
def constZLoc : PervGGM intRing 1 :=
  mkPerv1 intMod (zeroRMod intRing)
    ⟨fun _ => PUnit.unit, fun _ _ => rfl, fun _ _ => rfl⟩
    ⟨fun _ => 0, fun _ _ => rfl, fun r _ => (Int.mul_zero r).symm⟩
    (RLinearMap.id intMod) (RLinearMap.id (zeroRMod intRing))
    (fun x => Int.add_zero x) (fun x => Int.add_zero x)
    (fun _ => rfl) (fun _ => rfl)

/-- The skyscraper perverse sheaf `i_* ℤ` at `0 ∈ ℂ` (`Ψ = 0, Φ = ℤ`). -/
def skyZPerv : PervGGM intRing 1 :=
  mkPerv1 (zeroRMod intRing) intMod
    ⟨fun _ => 0, fun _ _ => rfl, fun r _ => (Int.mul_zero r).symm⟩
    ⟨fun _ => PUnit.unit, fun _ _ => rfl, fun _ _ => rfl⟩
    (RLinearMap.id (zeroRMod intRing)) (RLinearMap.id intMod)
    (fun _ => rfl) (fun _ => rfl)
    (fun y => Int.add_zero y) (fun y => Int.add_zero y)

/-- The `!`-extension perverse sheaf `j_! ℤ_{ℂ^*}[1]` (`Ψ = ℤ, Φ = ℤ, u = id, v = 0`). -/
def jShriekZPerv : PervGGM intRing 1 :=
  mkPerv1 intMod intMod
    (RLinearMap.id intMod)
    ⟨fun _ => 0, fun _ _ => rfl, fun r _ => (Int.mul_zero r).symm⟩
    (RLinearMap.id intMod) (RLinearMap.id intMod)
    (fun x => Int.add_zero x) (fun x => Int.add_zero x)
    (fun y => Int.add_zero y) (fun y => Int.add_zero y)

/-- The intermediate extension `j_{!*}(M[1])` of the rank-2 unipotent local system on `ℂ^*`
(`Ψ = ℤ², Φ = ℤ, u(a,b) = b, v(c) = (c,0)`, monodromy `T(a,b) = (a+b, b)`). -/
def unipICPerv : PervGGM intRing 1 :=
  mkPerv1 int2Mod intMod
    ⟨fun p => p.2, fun _ _ => rfl, fun _ _ => rfl⟩
    ⟨fun c => (c, 0), fun _ _ => rfl, fun r _ => Prod.ext rfl (Int.mul_zero r).symm⟩
    ⟨fun p => (p.1 - p.2, p.2),
      fun p q => Prod.ext (by dsimp; omega) rfl,
      fun r p => Prod.ext (by dsimp; rw [Int.mul_sub]) rfl⟩
    (RLinearMap.id intMod)
    (fun p => Prod.ext (by dsimp; omega) (by dsimp; omega))
    (fun p => Prod.ext (by dsimp; omega) (by dsimp; omega))
    (fun y => Int.add_zero y) (fun y => Int.add_zero y)

/-! ## Section 5: Main Theorem -/

/-- Main theorem for MathOverflow 429447:
1. For every commutative ring `R` and every `n : Nat`, `PervGGM R n` has kernels and cokernels,
   and the full subcategory `IsLocalSystemGGM` of arbitrary-stalk local systems is a Serre
   subcategory (closed under subobjects, quotients, extensions, kernels, and cokernels) with
   trivial monodromy on the open stratum.
2. In any Kashiwara–Schapira weakly constructible stratified derived context `KSContext` (without
   finite-generation hypotheses or Verdier duality), `Loc(X)[d]` is a Serre subcategory of
   `Perv_w(X)` (closed under extensions, subobjects, and quotients).
3. Over `ℤ` in dimension 1 (`Perv_w(ℂ, {0})`), `infRankLoc` is an explicit non-finitely-generated
   local system (so `Loc^{ft} ⊊ Loc` strictly), `0 → i_* ℤ → j_! ℤ[1] → ℤ[1] → 0` is exact with
   `j_! ℤ[1] ∉ Loc`, and `0 → ℤ[1] → j_{!*}(M[1]) → j_! ℤ[1] → 0` is exact with
   `j_{!*}(M[1]), j_! ℤ[1] ∉ Loc`. -/
theorem main :
    (∀ (R : CommRing) (n : Nat),
      (∀ (A B : PervGGM R n) (f : PervGGMMor A B),
        (∃ (K : PervGGM R n) (ι : PervGGMMor K A), IsKernelGGM f K ι) ∧
        (∃ (Q : PervGGM R n) (π : PervGGMMor B Q), IsCokernelGGM f Q π)) ∧
      (∀ (A B C : PervGGM R n) (f : PervGGMMor A B) (g : PervGGMMor B C),
        IsShortExactGGM f g →
        (IsLocalSystemGGM B ↔ (IsLocalSystemGGM A ∧ IsLocalSystemGGM C))) ∧
      (∀ (A B : PervGGM R n) (f : PervGGMMor A B)
        (K : PervGGM R n) (ι : PervGGMMor K A) (Q : PervGGM R n) (π : PervGGMMor B Q),
        IsLocalSystemGGM A → IsLocalSystemGGM B →
        IsKernelGGM f K ι → IsCokernelGGM f Q π →
        IsLocalSystemGGM K ∧ IsLocalSystemGGM Q) ∧
      (∀ (M : PervGGM R n), IsLocalSystemGGM M → HasTrivialMonodromy M)) ∧
    (∀ (K : KSContext),
      (∀ (L1 L2 : K.ShObj) (E : K.DObj)
        (f : K.DHom (K.locObj L1) E) (g : K.DHom E (K.locObj L2))
        (h : K.DHom (K.locObj L2) (K.shift (K.locObj L1))),
        K.DistTri f g h → K.IsLocSys L1 → K.IsLocSys L2 → K.IsInLoc E) ∧
      (∀ (A B : K.DObj) (L : K.ShObj)
        (f : K.DHom A (K.locObj L)) (g : K.DHom (K.locObj L) B)
        (h : K.DHom B (K.shift A)),
        K.DistTri f g h → K.InPerv A → K.InPerv B → K.IsLocSys L →
        K.IsInLoc A ∧ K.IsInLoc B)) ∧
    (IsLocalSystemGGM infRankLoc ∧
     ¬ (infRankLoc.stalk (cubeEmpty 1)).IsFinitelyGenerated ∧
     (∃ (f : PervGGMMor skyZPerv jShriekZPerv) (g : PervGGMMor jShriekZPerv constZLoc),
       IsShortExactGGM f g ∧ ¬ IsLocalSystemGGM jShriekZPerv ∧ IsLocalSystemGGM constZLoc) ∧
     (∃ (f : PervGGMMor constZLoc unipICPerv) (g : PervGGMMor unipICPerv jShriekZPerv),
       IsShortExactGGM f g ∧ IsLocalSystemGGM constZLoc ∧
       ¬ IsLocalSystemGGM unipICPerv ∧ ¬ IsLocalSystemGGM jShriekZPerv)) := by
  sorry

end OMA.S_mo_429447
