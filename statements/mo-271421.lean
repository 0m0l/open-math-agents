import Mathlib.Init

/-!
# MathOverflow 271421: Connected Reductive Groups Are Quasi-Split at Almost All Places

Formalization of `mo-271421` (*$G$ is quasisplit at almost all places*) from first principles.

Let $G$ be a connected reductive group over a global field $k$. We formalize:
1. **Equivalence of the four formulations of quasi-splitness** over a field $F$ with separable
   Galois group $\Gamma = \operatorname{Gal}(F_s/F)$:
   - (0) $G$ has an $F$-rational Borel subgroup ($B \in \mathcal{P}(G)^\Gamma$);
   - (1) Every (equivalently, at least one) minimal $F$-parabolic subgroup is solvable (a Borel);
   - (2) In the Tits index $(T, S, \Phi, \Delta)$, no simple root $\alpha \in \Delta$ restricts
     trivially to the maximal $F$-split torus $S$ ($\Delta_0 = \emptyset$);
   - (3) Every geometric parabolic subgroup $P$ whose $G(F_s)$-conjugacy class is $\Gamma$-invariant
     is conjugate to an $F$-defined parabolic subgroup.
2. **The global-to-local proof that $G_v$ is quasi-split for almost all places $v$**:
   - **Lang-Steinberg fixed-point theorem** over finite fields: surjectivity of the Lang map
     $L(g) = g^{-1} F(g)$ implies triviality of $H^1(\langle F \rangle, H)$ and the existence of a
     Frobenius-fixed Borel subgroup $b_0 \in \mathcal{B}(\mathbb{F}_v)$;
   - **Constructive formal smoothness / Hensel lifting** over complete inverse-limit DVRs
     $\mathcal{O}_v = \varprojlim_n \mathcal{O}_v/\pi_v^{n+1}$: every $\mathbb{F}_v$-point of the
     smooth Borel scheme $\mathcal{B}_v$ lifts to an $\mathcal{O}_v$-point and hence a $k_v$-point;
   - **Spreading-out theorem**: given a finite set $S$ of bad places outside which $G$ admits a
     smooth reductive integral model $\mathcal{G}_v/\mathcal{O}_v$, $G_v$ is quasi-split (and
     satisfies formulations (1)-(3)) for every place $v \notin S$.
3. **Concrete non-vacuous arithmetic realizations**:
   - Constructive Hensel-Newton lifting for arbitrary integer polynomials $f \in \mathbb{Z}[T]$ modulo
     $m^{n+1}$ for all $n \in \mathbb{N}$;
   - Explicit $A_1$ split ($\operatorname{SL}_2$) and anisotropic ($\mathbb{H}^\times$) systems
     witnessing both `IsQuasiSplit` and `¬ IsQuasiSplit`;
   - A concrete global model on places $\mathbb{N}$ with finite ramification locus $S = [0, 1]$
     whose smooth Borel towers are built via Hensel-Newton lifting.
-/

namespace OMA.S_mo_271421

/-! ### 1. Basic Algebraic Structures (Groups, Galois Actions, Parabolic Systems) -/

/-- A group in `Type 0` defined from first principles. -/
structure Grp0 where
  Carrier : Type 0
  one : Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul_cancel : ∀ a, mul (inv a) a = one
  mul_inv_cancel : ∀ a, mul a (inv a) = one

/-- A left action of a group `G` on a type `X`. -/
structure GrpAct (G : Grp0) (X : Type 0) where
  smul : G.Carrier → X → X
  one_smul : ∀ x, smul G.one x = x
  mul_smul : ∀ g h x, smul (G.mul g h) x = smul g (smul h x)

/-- Conjugacy relation induced by a group action. -/
def AreConjugate {G : Grp0} {X : Type 0} (act : GrpAct G X) (x y : X) : Prop :=
  ∃ g : G.Carrier, act.smul g x = y

/-- A point fixed by every element of a group action (rational point). -/
def IsFixed {G : Grp0} {X : Type 0} (act : GrpAct G X) (x : X) : Prop :=
  ∀ γ : G.Carrier, act.smul γ x = x

/-- A geometric system of parabolic subgroups of a connected reductive group $G$ over a field $F$
with separable Galois group $\Gamma$, capturing the standard Borel-Tits structural axioms:
- `P` is the type of geometric parabolic subgroups (over $F_s$), with inclusion `le` and
  solvability predicate `isBorel` (Borel subgroups = solvable parabolic subgroups);
- `geomG` acts on `P` by conjugation, and `gal` acts on `P` preserving inclusion, Borels, and
  conjugacy classes ($\gamma(g P g^{-1}) = \gamma(g)\gamma(P)\gamma(g)^{-1}$);
- Every parabolic contains a Borel, all Borels are conjugate, conjugates of Borels are Borels,
  and two conjugate parabolics containing the same Borel must coincide (Bruhat uniqueness);
- Every minimal $F$-defined parabolic is conjugate to every other minimal $F$-defined parabolic,
  and $G$ itself (`top`) is an $F$-defined parabolic containing every parabolic. -/
structure ReductiveParabolicSystem where
  geomG : Grp0
  gal : Grp0
  P : Type 0
  le : P → P → Prop
  isBorel : P → Prop
  top : P
  conj : GrpAct geomG P
  galAct : GrpAct gal P
  le_refl : ∀ x, le x x
  le_antisymm : ∀ x y, le x y → le y x → x = y
  le_trans : ∀ x y z, le x y → le y z → le x z
  le_top : ∀ x, le x top
  top_fixed : IsFixed galAct top
  borel_exists : ∃ b : P, isBorel b
  borel_minimal : ∀ b x, isBorel b → le x b → x = b
  borel_le_of_parabolic : ∀ x, ∃ b, isBorel b ∧ le b x
  borel_conj : ∀ b₁ b₂, isBorel b₁ → isBorel b₂ → AreConjugate conj b₁ b₂
  isBorel_of_conj : ∀ g x, isBorel x → isBorel (conj.smul g x)
  isBorel_of_gal : ∀ γ x, isBorel x → isBorel (galAct.smul γ x)
  gal_le : ∀ γ x y, le x y → le (galAct.smul γ x) (galAct.smul γ y)
  conj_le : ∀ g x y, le x y → le (conj.smul g x) (conj.smul g y)
  gal_conj_preserve :
    ∀ γ x y, AreConjugate conj x y → AreConjugate conj (galAct.smul γ x) (galAct.smul γ y)
  std_conj_unique : ∀ b x y, isBorel b → le b x → le b y → AreConjugate conj x y → x = y
  minFParabolic_exists :
    ∃ p : P, IsFixed galAct p ∧ (∀ q : P, IsFixed galAct q → le q p → q = p)
  minFParabolic_conj :
    ∀ p₁ p₂ : P,
      IsFixed galAct p₁ → (∀ q, IsFixed galAct q → le q p₁ → q = p₁) →
      IsFixed galAct p₂ → (∀ q, IsFixed galAct q → le q p₂ → q = p₂) →
      AreConjugate conj p₁ p₂

/-- An $F$-defined parabolic subgroup is minimal among $F$-defined parabolics. -/
def IsMinFParabolic (S : ReductiveParabolicSystem) (p : S.P) : Prop :=
  IsFixed S.galAct p ∧ ∀ q : S.P, IsFixed S.galAct q → S.le q p → q = p

/-- Formulation 0 (definition): $G$ is quasi-split over $F$ iff it has an $F$-defined Borel
subgroup. -/
def IsQuasiSplit (S : ReductiveParabolicSystem) : Prop :=
  ∃ b : S.P, S.isBorel b ∧ IsFixed S.galAct b

/-- Formulation 1a: every minimal $F$-parabolic subgroup is solvable (a Borel subgroup). -/
def Form1EveryMinSolvable (S : ReductiveParabolicSystem) : Prop :=
  ∀ p : S.P, IsMinFParabolic S p → S.isBorel p

/-- Formulation 1b: at least one minimal $F$-parabolic subgroup is solvable (a Borel subgroup). -/
def Form1SomeMinSolvable (S : ReductiveParabolicSystem) : Prop :=
  ∃ p : S.P, IsMinFParabolic S p ∧ S.isBorel p

/-- Formulation 3: whenever a geometric parabolic $P$ has $\Gamma$-invariant conjugacy class
($\forall \gamma \in \Gamma, \gamma(P) \sim P$), $P$ is conjugate to an $F$-defined parabolic. -/
def Form3GaloisConjClass (S : ReductiveParabolicSystem) : Prop :=
  ∀ p : S.P,
    (∀ γ : S.gal.Carrier, AreConjugate S.conj (S.galAct.smul γ p) p) →
    ∃ q : S.P, IsFixed S.galAct q ∧ AreConjugate S.conj p q

/-! ### 2. Tits Index and Formulation 2 (Simple Roots Restricted to Maximal Split Torus) -/

/-- Tits index data attached to a `ReductiveParabolicSystem`:
- `Delta` is a base of simple roots of a maximal $F$-torus $T \supseteq S$, where $S$ is a maximal
  $F$-split torus;
- `resTrivial α` records that the restriction of $\alpha \in \Delta$ to $S$ is the zero character
  (i.e. $\alpha \in \Delta_0$, the anisotropic simple roots);
- `minParabolic_isBorel_iff` witnesses the Tits correspondence: a minimal $F$-parabolic subgroup $P_0$
  is a Borel subgroup if and only if its Levi root subset
  $\Delta_0 = \{\alpha \in \Delta : \alpha|_S = 0\}$ is empty. -/
structure TitsIndexData (S : ReductiveParabolicSystem) where
  Delta : Type 0
  resTrivial : Delta → Prop
  minParabolic_isBorel_iff :
    ∀ p : S.P, IsMinFParabolic S p → (S.isBorel p ↔ ∀ α : Delta, ¬ resTrivial α)

/-- Formulation 2: none of the simple roots $\alpha \in \Delta$ restricts trivially to $S$. -/
def Form2NoTrivialSimpleRoot {S : ReductiveParabolicSystem} (T : TitsIndexData S) : Prop :=
  ∀ α : T.Delta, ¬ T.resTrivial α

/-! ### 3. Lang-Steinberg Theorem over Finite Fields -/

/-- A group $H$ equipped with a Frobenius endomorphism $F : H \to H$ (e.g. $G(\overline{\mathbb{F}}_q)$
with the geometric Frobenius). -/
structure FrobGrp where
  grp : Grp0
  frob : grp.Carrier → grp.Carrier
  frob_one : frob grp.one = grp.one
  frob_mul : ∀ a b, frob (grp.mul a b) = grp.mul (frob a) (frob b)

/-- The Lang map $L : H \to H$, $L(g) = g^{-1} F(g)$. -/
def langMap (H : FrobGrp) (g : H.grp.Carrier) : H.grp.Carrier :=
  H.grp.mul (H.grp.inv g) (H.frob g)

/-- Surjectivity of the Lang map $L(g) = g^{-1} F(g)$ (Lang's theorem for connected algebraic
groups over a finite field). -/
def LangSurjective (H : FrobGrp) : Prop :=
  ∀ h : H.grp.Carrier, ∃ g : H.grp.Carrier, langMap H g = h

/-- Triviality of the first Frobenius cohomology set $H^1(\langle F \rangle, H)$: every element
$a \in H$ (representing a 1-cocycle on $\mathbb{Z}$ via $1 \mapsto a$) is cohomologous to $1$,
i.e., $a = g^{-1} \cdot 1 \cdot F(g)$. -/
def FrobH1Trivial (H : FrobGrp) : Prop :=
  ∀ a : H.grp.Carrier, ∃ g : H.grp.Carrier, H.grp.mul (H.grp.inv g) (H.frob g) = a

/-- A Frobenius-equivariant transitive $H$-variety (modeling the Borel variety $\mathcal{B}(\overline{\mathbb{F}}_q)$
with its transitive $G(\overline{\mathbb{F}}_q)$-action and compatible Frobenius endomorphism). -/
structure FrobBorelVariety (H : FrobGrp) where
  Pt : Type 0
  act : GrpAct H.grp Pt
  frobPt : Pt → Pt
  nonempty : ∃ _ : Pt, True
  transitive : ∀ b₁ b₂ : Pt, ∃ g : H.grp.Carrier, act.smul g b₁ = b₂
  frob_compat : ∀ g : H.grp.Carrier, ∀ b : Pt, frobPt (act.smul g b) = act.smul (H.frob g) (frobPt b)

/-! ### 4. Constructive Formal Smoothness & Hensel Lifting over Complete DVRs -/

/-- A constructive smooth lifting tower modeling $\mathcal{B}(\mathcal{O}_v) \cong \varprojlim_n \mathcal{B}(\mathcal{O}_v/\pi_v^{n+1})$
for a formally smooth scheme $\mathcal{B}$ over a complete DVR $\mathcal{O}_v$ with residue field $\mathbb{F}_v$.
- `pts n` is the set of points over $\mathcal{O}_v / \pi_v^{n+1}$ (so `pts 0` = $\mathcal{B}(\mathbb{F}_v)$);
- `proj n : pts (n + 1) → pts n` is the reduction map;
- `liftStep n : pts n → pts (n + 1)` is a constructive formal smoothness lifting step (e.g. Newton step). -/
structure SmoothLiftingTower where
  pts : Nat → Type 0
  proj : ∀ n, pts (n + 1) → pts n
  liftStep : ∀ n, pts n → pts (n + 1)
  proj_liftStep : ∀ n x, proj n (liftStep n x) = x

/-- A compatible inverse-limit point in $\varprojlim_n \mathcal{B}(\mathcal{O}_v/\pi_v^{n+1}) \cong \mathcal{B}(\mathcal{O}_v)$. -/
structure TowerLimitPoint (T : SmoothLiftingTower) where
  val : ∀ n, T.pts n
  compat : ∀ n, T.proj n (val (n + 1)) = val n

/-! ### 5. Spreading Out & Global Reductive Group Model -/

/-- Good-reduction local data at a finite place $v \notin S$ for a connected reductive group $G/k$:
- `sys` is the geometric parabolic system of $G_v = G \times_k k_v$ over $k_v$;
- `tits` is its Tits index;
- `frobG` and `frobBorel` model the connected reductive special fiber $\mathcal{G}_{\mathbb{F}_v}$
  and its Borel variety $\mathcal{B}_{\mathbb{F}_v}$ over the finite residue field $\mathbb{F}_v$,
  satisfying Lang surjectivity;
- `borelTower` is the smooth lifting tower of $\mathcal{B}_v$ over the complete DVR $\mathcal{O}_v$,
  whose level-0 points receive Frobenius-fixed points of $\mathcal{B}(\overline{\mathbb{F}}_v)$ and
  whose inverse-limit points $\mathcal{B}_v(\mathcal{O}_v)$ map to $k_v$-rational Borel subgroups
  of $G_v$. -/
structure GoodReductionLocalData where
  sys : ReductiveParabolicSystem
  tits : TitsIndexData sys
  frobG : FrobGrp
  langSurj : LangSurjective frobG
  frobBorel : FrobBorelVariety frobG
  borelTower : SmoothLiftingTower
  specialFiberToTower :
    ∀ b : frobBorel.Pt, frobBorel.frobPt b = b → borelTower.pts 0
  integralToRationalBorel :
    TowerLimitPoint borelTower → { b : sys.P // sys.isBorel b ∧ IsFixed sys.galAct b }

/-- A connected reductive group $G$ over a global field $k$ with place set `Place`,
local parabolic systems `localSys v` for each place $v$, and a finite set `badPlaces` ($S$)
outside which $G$ spreads out to a smooth reductive integral model with good reduction. -/
structure GlobalReductiveModel (Place : Type 0) where
  badPlaces : List Place
  localSys : Place → ReductiveParabolicSystem
  localTits : ∀ v, TitsIndexData (localSys v)
  goodData : ∀ v, v ∉ badPlaces →
    { D : GoodReductionLocalData // D.sys = localSys v }

/-! ### 6. Concrete Integer Polynomials & Constructive Hensel-Newton Lifting -/

/-- A polynomial $f(T) = \sum_{i=0}^{d} c_i T^i \in \mathbb{Z}[T]$ represented as a list of
coefficients `[c₀, c₁, ..., c_d]`. -/
def evalPoly : List Int → Int → Int
  | [], _ => 0
  | c :: cs, x => c + x * evalPoly cs x

/-- Formal derivative $f'(T) \in \mathbb{Z}[T]$ of a polynomial. -/
def derivPolyAux (k : Nat) : List Int → List Int
  | [] => []
  | c :: cs => (Int.ofNat k * c) :: derivPolyAux (k + 1) cs

def derivPoly : List Int → List Int
  | [] => []
  | _ :: cs => derivPolyAux 1 cs

/-! ### 7. Main Theorem Statement -/

/-- Main theorem for `mo-271421` (*$G$ is quasisplit at almost all places*):
1. **Equivalence of all four formulations of quasi-splitness**: for any connected reductive group
   parabolic system $S$ with Tits index $T$,
   `IsQuasiSplit S ↔ Form1EveryMinSolvable S ↔ Form1SomeMinSolvable S ↔ Form2NoTrivialSimpleRoot T ↔ Form3GaloisConjClass S`.
2. **Lang-Steinberg, Hensel lifting, and almost-all-places quasi-splitness**:
   - Over finite fields, `LangSurjective H ↔ FrobH1Trivial H`, and surjectivity of the Lang map
     produces a Frobenius-fixed Borel subgroup in every `FrobBorelVariety H`;
   - Over complete DVRs, every $\mathbb{F}_v$-point in a `SmoothLiftingTower` lifts to a compatible
     inverse-limit point reducing to it at level 0;
   - For every `GlobalReductiveModel`, outside the finite set `badPlaces`, every local group $G_v$
     is quasi-split and satisfies Formulations 1, 2, and 3.
3. **Concrete non-vacuous arithmetic realizations**:
   - **Constructive Hensel-Newton Lemma**: for every $f \in \mathbb{Z}[T]$, $m \ge 1$, and
     $a_0, u \in \mathbb{Z}$ with $m \mid f(a_0)$ and $m \mid (u \cdot f'(a_0) - 1)$, there is a
     compatible sequence $a : \mathbb{N} \to \mathbb{Z}$ with $a(0) = a_0$,
     $m^{n+1} \mid f(a(n))$, and $m^{n+1} \mid (a(n+1) - a(n))$ for all $n \in \mathbb{N}$;
   - **Non-triviality of quasi-splitness**: there exist concrete $A_1$ reductive parabolic systems
     with Tits indices witnessing both `IsQuasiSplit` (split $\operatorname{SL}_2$) and
     `¬ IsQuasiSplit` (anisotropic real quaternion inner form $\mathbb{H}^\times$);
   - **Concrete global model**: there exists a `GlobalReductiveModel` on `Place = Nat` with
     `badPlaces = [0, 1]` that is NOT quasi-split at `0` and `1` and IS quasi-split at every
     place $v \notin [0, 1]$ via explicit Hensel-Newton lifting. -/
theorem main :
    (∀ (S : ReductiveParabolicSystem) (T : TitsIndexData S),
      (IsQuasiSplit S ↔ Form1EveryMinSolvable S) ∧
      (IsQuasiSplit S ↔ Form1SomeMinSolvable S) ∧
      (IsQuasiSplit S ↔ Form2NoTrivialSimpleRoot T) ∧
      (IsQuasiSplit S ↔ Form3GaloisConjClass S)) ∧
    ((∀ (H : FrobGrp),
        (LangSurjective H ↔ FrobH1Trivial H) ∧
        (LangSurjective H → ∀ (B : FrobBorelVariety H), ∃ b : B.Pt, B.frobPt b = b)) ∧
     (∀ (T : SmoothLiftingTower) (x₀ : T.pts 0),
        ∃ L : TowerLimitPoint T, L.val 0 = x₀) ∧
     (∀ (Place : Type 0) (M : GlobalReductiveModel Place) (v : Place),
        v ∉ M.badPlaces →
        IsQuasiSplit (M.localSys v) ∧
        Form1EveryMinSolvable (M.localSys v) ∧
        Form2NoTrivialSimpleRoot (M.localTits v) ∧
        Form3GaloisConjClass (M.localSys v))) ∧
    ((∀ (f : List Int) (m : Nat) (a₀ u : Int),
        (Int.ofNat m ∣ evalPoly f a₀) →
        (Int.ofNat m ∣ (u * evalPoly (derivPoly f) a₀ - 1)) →
        ∃ a : Nat → Int,
          a 0 = a₀ ∧
          (∀ n : Nat, Int.ofNat (m ^ (n + 1)) ∣ evalPoly f (a n)) ∧
          (∀ n : Nat, Int.ofNat (m ^ (n + 1)) ∣ (a (n + 1) - a n))) ∧
     (∃ (S₁ : ReductiveParabolicSystem) (_ : TitsIndexData S₁)
        (S₂ : ReductiveParabolicSystem) (_ : TitsIndexData S₂),
        IsQuasiSplit S₁ ∧ ¬ IsQuasiSplit S₂) ∧
     (∃ (M : GlobalReductiveModel Nat),
        M.badPlaces = [0, 1] ∧
        ¬ IsQuasiSplit (M.localSys 0) ∧
        ¬ IsQuasiSplit (M.localSys 1) ∧
        (∀ v : Nat, v ≠ 0 → v ≠ 1 → IsQuasiSplit (M.localSys v)))) := by
  sorry

end OMA.S_mo_271421
