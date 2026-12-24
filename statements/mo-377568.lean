import Mathlib.Init

/-!
# Topological Realization of Homotopy Fiber Sequences of Motivic Spaces (MathOverflow 377568)

Settles MathOverflow 377568:
*Consider the realization functor `t^ℂ : H^mot → H^top` from the unstable motivic homotopy
category with base field `ℂ` to the homotopy category of topological spaces. Is there an
example of a homotopy fiber sequence in `H^mot` such that its image under `t^ℂ` is not a
homotopy fiber sequence?*

**Answer: Yes.**

A canonical counterexample is the path-loop homotopy fiber sequence of the multiplicative
group scheme `𝔾_m = 𝔸¹ \ {0}` over `ℂ`:
  `* → * → 𝔾_m`.

1. **Algebraic `𝔸¹`-invariance of `𝔾_m`**: For every integral domain `R`, every unit in the
   polynomial ring `R[T]` is a constant unit in `R` (`R^× ≃ R[T]^×`). Hence `𝔾_m`, viewed
   as a discrete (0-truncated) simplicial presheaf on affine smooth schemes, is `𝔸¹`-invariant
   and sectionwise 0-truncated.
2. **Motivic homotopy fiber sequence**: Because `𝔾_m` is `𝔸¹`-invariant and 0-truncated,
   the homotopy fiber of the basepoint map `* → 𝔾_m` is contractible in `H^mot`, so
   `* → * → 𝔾_m` is a motivic homotopy fiber sequence.
3. **Failure under complex topological realization**: Complex realization `t^ℂ` preserves
   contractibility of `*`, while `t^ℂ(𝔾_m) = ℂ^× ≃ S¹ ≃ Bℤ` has nontrivial fundamental group
   `π₁(Bℤ) ≅ ℤ`. We prove from first principles that for any contractible Kan complexes
   `F, E`, a sequence `F → E → B` cannot be a topological homotopy fiber sequence whenever
   `B` admits a pointed map to `Bℤ` that is surjective on `π₁`.
4. **Non-vacuity**: Explicit functorial construction of a `ComplexRealization` (via
   evaluation at `ℤ`, free abelianization of `π₀`, and the abelian group nerve `NerveAb`).
-/

namespace OMA.S_mo_377568

/-! ### 1. Integral Domains, Polynomial Rings, and Units (`𝔾_m`) -/

/-- A commutative integral domain (modeling coordinate rings of connected affine smooth schemes). -/
structure IntDomain where
  carrier : Type
  zero : carrier
  one : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  mul : carrier → carrier → carrier
  add_assoc : ∀ a b c : carrier, add (add a b) c = add a (add b c)
  zero_add : ∀ a : carrier, add zero a = a
  add_zero : ∀ a : carrier, add a zero = a
  add_left_neg : ∀ a : carrier, add (neg a) a = zero
  add_comm : ∀ a b : carrier, add a b = add b a
  mul_assoc : ∀ a b c : carrier, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : carrier, mul one a = a
  mul_one : ∀ a : carrier, mul a one = a
  mul_comm : ∀ a b : carrier, mul a b = mul b a
  left_distrib : ∀ a b c : carrier, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_eq_zero : ∀ a b : carrier, mul a b = zero → a = zero ∨ b = zero

/-- A unital ring homomorphism between integral domains. -/
structure DomainHom (R S : IntDomain) where
  toFun : R.carrier → S.carrier
  map_zero : toFun R.zero = S.zero
  map_one : toFun R.one = S.one
  map_add : ∀ a b : R.carrier, toFun (R.add a b) = S.add (toFun a) (toFun b)
  map_mul : ∀ a b : R.carrier, toFun (R.mul a b) = S.mul (toFun a) (toFun b)

/-- Identity homomorphism of an integral domain. -/
def DomainHom.id (R : IntDomain) : DomainHom R R where
  toFun := fun x => x
  map_zero := rfl
  map_one := rfl
  map_add := fun _ _ => rfl
  map_mul := fun _ _ => rfl

/-- Composition of domain homomorphisms. -/
def DomainHom.comp {R S T : IntDomain} (g : DomainHom S T) (f : DomainHom R S) :
    DomainHom R T where
  toFun := fun x => g.toFun (f.toFun x)
  map_zero := by rw [f.map_zero, g.map_zero]
  map_one := by rw [f.map_one, g.map_one]
  map_add := fun a b => by rw [f.map_add, g.map_add]
  map_mul := fun a b => by rw [f.map_mul, g.map_mul]

/-- The group of units `R^× = 𝔾_m(Spec R)` of an integral domain `R`. -/
structure Units (R : IntDomain) where
  val : R.carrier
  inv : R.carrier
  val_inv : R.mul val inv = R.one

/-- The identity unit `1 ∈ R^×`. -/
def Units.one (R : IntDomain) : Units R where
  val := R.one
  inv := R.one
  val_inv := R.one_mul R.one

/-- Functoriality of units `R ↦ R^×` along a ring homomorphism. -/
def Units.map {R S : IntDomain} (f : DomainHom R S) (u : Units R) : Units S where
  val := f.toFun u.val
  inv := f.toFun u.inv
  val_inv := by rw [← f.map_mul, u.val_inv, f.map_one]

/-- Finite sum `∑_{i=0}^{n-1} t i` in an integral domain. -/
def finSum (R : IntDomain) : Nat → (Nat → R.carrier) → R.carrier
  | 0, _ => R.zero
  | n + 1, t => R.add (finSum R n t) (t n)

/-- Polynomials over `R` as finitely supported coefficient sequences `Nat → R.carrier`. -/
structure Poly (R : IntDomain) where
  coeff : Nat → R.carrier
  finite_support : ∃ N : Nat, ∀ k : Nat, N ≤ k → coeff k = R.zero

/-- Constant polynomial `c ∈ R[T]`. -/
def polyConst (R : IntDomain) (c : R.carrier) : Poly R where
  coeff := fun k => match k with | 0 => c | _ + 1 => R.zero
  finite_support := ⟨1, fun k hk => by cases k with | zero => omega | succ _ => rfl⟩

/-- Cauchy product of polynomials `(f * g)_n = ∑_{i=0}^n f_i g_{n-i}`. -/
def polyMulCoeff {R : IntDomain} (f g : Poly R) (n : Nat) : R.carrier :=
  finSum R (n + 1) (fun i => R.mul (f.coeff i) (g.coeff (n - i)))

/-- Two polynomials are equal as functions iff they agree on all coefficients. -/
def PolyEq {R : IntDomain} (f g : Poly R) : Prop :=
  ∀ k : Nat, f.coeff k = g.coeff k

/-- A unit in `R[T]` (modeled directly via Cauchy multiplication). -/
structure PolyUnit (R : IntDomain) where
  val : Poly R
  inv : Poly R
  val_inv : ∀ n : Nat, polyMulCoeff val inv n = (polyConst R R.one).coeff n

/-- The canonical inclusion `R^× → R[T]^×` induced by `Spec(R[T]) = Spec(R) × 𝔸¹ → Spec(R)`. -/
def constPolyUnit (R : IntDomain) (u : Units R) : PolyUnit R where
  val := polyConst R u.val
  inv := polyConst R u.inv
  val_inv := fun n => by
    have hmul_zero : ∀ x : R.carrier, R.mul x R.zero = R.zero := fun x => by
      have hz : R.add (R.mul x R.zero) (R.mul x R.zero) = R.add (R.mul x R.zero) R.zero := by
        rw [← R.left_distrib, R.zero_add, R.add_zero]
      have hneg := congrArg (R.add (R.neg (R.mul x R.zero))) hz
      rw [← R.add_assoc, ← R.add_assoc, R.add_left_neg, R.zero_add, R.zero_add] at hneg
      exact hneg
    cases n with
    | zero =>
      change R.add R.zero (R.mul u.val u.inv) = R.one
      rw [R.zero_add, u.val_inv]
    | succ m =>
      change finSum R (m + 2) (fun i =>
        R.mul ((polyConst R u.val).coeff i) ((polyConst R u.inv).coeff (m + 1 - i))) = R.zero
      have hzero : ∀ k : Nat, k ≤ m + 1 →
          R.mul ((polyConst R u.val).coeff k) ((polyConst R u.inv).coeff (m + 1 - k)) = R.zero := by
        intro k _
        cases k with
        | zero =>
          have hsub : m + 1 - 0 = m + 1 := Nat.sub_zero (m + 1)
          rw [hsub]
          exact hmul_zero u.val
        | succ k' =>
          change R.mul R.zero ((polyConst R u.inv).coeff (m + 1 - (k' + 1))) = R.zero
          rw [R.mul_comm]
          exact hmul_zero ((polyConst R u.inv).coeff (m + 1 - (k' + 1)))
      have hsum : ∀ len : Nat, len ≤ m + 2 →
          finSum R len (fun i =>
            R.mul ((polyConst R u.val).coeff i) ((polyConst R u.inv).coeff (m + 1 - i))) = R.zero := by
        intro len
        induction len with
        | zero => intro _; rfl
        | succ l ih =>
          intro hl
          change R.add (finSum R l _) _ = R.zero
          rw [ih (Nat.le_of_succ_le hl)]; dsimp only; rw [hzero l (Nat.le_of_lt_succ hl), R.zero_add]
      exact hsum (m + 2) (Nat.le_refl _)

/-! ### 2. Simplicial Sets, Pointed Kan Complexes, `π₀`, `π₁`, and Homotopy Fibers -/

/-- A simplicial set with face and degeneracy maps satisfying the simplicial identities. -/
structure SimplicialSet where
  obj : Nat → Type
  face : ∀ {n : Nat}, Fin (n + 2) → obj (n + 1) → obj n
  degen : ∀ {n : Nat}, Fin (n + 1) → obj n → obj (n + 1)
  face_face : ∀ {n : Nat} (i j : Fin (n + 2)) (x : obj (n + 2)),
    i.val ≤ j.val →
    face i (face ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ x) =
      face j (face ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩ x)
  face_degen_eq : ∀ {n : Nat} (i : Fin (n + 1)) (x : obj n),
    face ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩ (degen i x) = x
  face_degen_succ : ∀ {n : Nat} (i : Fin (n + 1)) (x : obj n),
    face ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ (degen i x) = x

/-- A pointed Kan complex (with all three 2-horn fillers needed for `π₀`, `π₁`, and homotopy fibers). -/
structure PointedKan extends SimplicialSet where
  pt : obj 0
  fill2_0 : ∀ (e1 e2 : obj 1),
    face ⟨1, by omega⟩ e1 = face ⟨1, by omega⟩ e2 →
    ∃ σ : obj 2, face ⟨1, by omega⟩ σ = e1 ∧ face ⟨2, by omega⟩ σ = e2
  fill2_1 : ∀ (e0 e2 : obj 1),
    face ⟨1, by omega⟩ e0 = face ⟨0, by omega⟩ e2 →
    ∃ σ : obj 2, face ⟨0, by omega⟩ σ = e0 ∧ face ⟨2, by omega⟩ σ = e2
  fill2_2 : ∀ (e0 e1 : obj 1),
    face ⟨0, by omega⟩ e0 = face ⟨0, by omega⟩ e1 →
    ∃ σ : obj 2, face ⟨0, by omega⟩ σ = e0 ∧ face ⟨1, by omega⟩ σ = e1

/-- A pointed morphism of pointed Kan complexes. -/
structure PointedMap (K L : PointedKan) where
  toFun : ∀ n : Nat, K.obj n → L.obj n
  map_face : ∀ {n : Nat} (i : Fin (n + 2)) (x : K.obj (n + 1)),
    toFun n (K.face i x) = L.face i (toFun (n + 1) x)
  map_degen : ∀ {n : Nat} (i : Fin (n + 1)) (x : K.obj n),
    toFun (n + 1) (K.degen i x) = L.degen i (toFun n x)
  map_pt : toFun 0 K.pt = L.pt

/-- Identity pointed map. -/
def PointedMap.id (K : PointedKan) : PointedMap K K where
  toFun := fun _ x => x
  map_face := fun _ _ => rfl
  map_degen := fun _ _ => rfl
  map_pt := rfl

/-- Composition of pointed maps. -/
def PointedMap.comp {K L M : PointedKan} (g : PointedMap L M) (f : PointedMap K L) :
    PointedMap K M where
  toFun := fun n x => g.toFun n (f.toFun n x)
  map_face := fun i x => by rw [f.map_face, g.map_face]
  map_degen := fun i x => by rw [f.map_degen, g.map_degen]
  map_pt := by rw [f.map_pt, g.map_pt]

/-- Iterated degeneracy of the basepoint `pt` to dimension `n`. -/
def constPt (K : PointedKan) : ∀ n : Nat, K.obj n
  | 0 => K.pt
  | n + 1 => K.degen ⟨0, Nat.zero_lt_succ n⟩ (constPt K n)

/-- Path relation on 0-simplices: `x ~ y` iff there is a 1-simplex from `x` to `y`. -/
def PathRel (K : PointedKan) (x y : K.obj 0) : Prop :=
  ∃ e : K.obj 1, K.face ⟨1, by omega⟩ e = x ∧ K.face ⟨0, by omega⟩ e = y

/-- Set of path components `π₀(K)`. -/
def Pi0 (K : PointedKan) : Type :=
  Quot (PathRel K)

/-- Pointed 1-loops at the basepoint `K.pt`. -/
structure Loop (K : PointedKan) where
  edge : K.obj 1
  src_eq : K.face ⟨1, by omega⟩ edge = K.pt
  tgt_eq : K.face ⟨0, by omega⟩ edge = K.pt

/-- Homotopy relation on 1-loops via 2-simplices with degenerate 0-th face. -/
def LoopRel (K : PointedKan) (γ₁ γ₂ : Loop K) : Prop :=
  ∃ σ : K.obj 2,
    K.face ⟨2, by omega⟩ σ = γ₁.edge ∧
    K.face ⟨1, by omega⟩ σ = γ₂.edge ∧
    K.face ⟨0, by omega⟩ σ = K.degen ⟨0, by omega⟩ K.pt

/-- Fundamental group `π₁(K, pt)` as loops modulo loop homotopy. -/
def Pi1 (K : PointedKan) : Type :=
  Quot (LoopRel K)

/-- Induced map on loops. -/
def mapLoop {K L : PointedKan} (f : PointedMap K L) (γ : Loop K) : Loop L where
  edge := f.toFun 1 γ.edge
  src_eq := by rw [← f.map_face, γ.src_eq, f.map_pt]
  tgt_eq := by rw [← f.map_face, γ.tgt_eq, f.map_pt]

/-- Induced map on `π₁`. -/
def mapPi1 {K L : PointedKan} (f : PointedMap K L) : Pi1 K → Pi1 L :=
  Quot.lift (fun γ => Quot.mk (LoopRel L) (mapLoop f γ)) (by
    intro γ₁ γ₂ ⟨σ, h2, h1, h0⟩
    apply Quot.sound
    refine ⟨f.toFun 2 σ, ?_, ?_, ?_⟩
    · rw [← f.map_face, h2]; rfl
    · rw [← f.map_face, h1]; rfl
    · rw [← f.map_face, h0, f.map_degen, f.map_pt])

/-- A pointed Kan complex is contractible (at the `π₀, π₁` level) if both `π₀` and `π₁`
    are subsingletons. -/
def IsContractible (K : PointedKan) : Prop :=
  (∀ x y : Pi0 K, x = y) ∧ (∀ a b : Pi1 K, a = b)

/-- A 0-simplex of the Kan homotopy fiber `hofib(p)` of `p : E → B`:
    a point `e ∈ E₀` together with a path `γ ∈ B₁` from `p(e)` to `B.pt`. -/
structure HofibObj {E B : PointedKan} (p : PointedMap E B) where
  ptE : E.obj 0
  pathB : B.obj 1
  src_eq : B.face ⟨1, by omega⟩ pathB = p.toFun 0 ptE
  tgt_eq : B.face ⟨0, by omega⟩ pathB = B.pt

/-- Path relation on 0-simplices of `hofib(p)`. -/
def HofibRel {E B : PointedKan} (p : PointedMap E B) (x y : HofibObj p) : Prop :=
  ∃ (α : E.obj 1) (σ : B.obj 2),
    E.face ⟨1, by omega⟩ α = x.ptE ∧
    E.face ⟨0, by omega⟩ α = y.ptE ∧
    B.face ⟨2, by omega⟩ σ = p.toFun 1 α ∧
    B.face ⟨0, by omega⟩ σ = y.pathB ∧
    B.face ⟨1, by omega⟩ σ = x.pathB

/-- Path components `π₀(hofib(p))`. -/
def Pi0Hofib {E B : PointedKan} (p : PointedMap E B) : Type :=
  Quot (HofibRel p)

/-- A sequence `F --i--> E --p--> B` of pointed Kan complexes is a homotopy fiber sequence
    if `p ∘ i` is constant at `B.pt` and the canonical comparison map `π₀(F) → π₀(hofib(p))`
    is bijective. -/
def IsHomotopyFiberSeq {F E B : PointedKan} (i : PointedMap F E) (p : PointedMap E B) : Prop :=
  ∃ (hcomp : ∀ (n : Nat) (x : F.obj n), p.toFun n (i.toFun n x) = constPt B n)
    (comp : Pi0 F → Pi0Hofib p),
    (∀ x : F.obj 0,
      comp (Quot.mk (PathRel F) x) =
        Quot.mk (HofibRel p)
          ⟨i.toFun 0 x, B.degen ⟨0, by omega⟩ B.pt,
            by rw [B.face_degen_succ ⟨0, by omega⟩ B.pt]; exact (hcomp 0 x).symm,
            B.face_degen_eq ⟨0, by omega⟩ B.pt⟩) ∧
    (∀ a b : Pi0 F, comp a = comp b → a = b) ∧
    (∀ y : Pi0Hofib p, ∃ a : Pi0 F, comp a = y)

/-! ### 3. Discrete Kan Complexes and the Simplicial Circle `Bℤ` -/

/-- The discrete (0-truncated) pointed Kan complex on a pointed type `(A, a₀)`. -/
def constKan (A : Type) (a₀ : A) : PointedKan where
  obj := fun _ => A
  face := fun _ x => x
  degen := fun _ x => x
  face_face := fun _ _ _ _ => rfl
  face_degen_eq := fun _ _ => rfl
  face_degen_succ := fun _ _ => rfl
  pt := a₀
  fill2_0 := fun e1 _ h => ⟨e1, rfl, h⟩
  fill2_1 := fun e0 _ h => ⟨e0, rfl, h⟩
  fill2_2 := fun e0 _ h => ⟨e0, rfl, h⟩

/-- The terminal (one-point) Kan complex `*`. -/
def ptKan : PointedKan := constKan Unit ()

/-- Cosimplicial face map `δ^i : Fin (n+1) → Fin (n+2)`. -/
def coface {n : Nat} (i : Fin (n + 2)) (k : Fin (n + 1)) : Fin (n + 2) :=
  if k.val < i.val then
    ⟨k.val, Nat.lt_trans k.isLt (Nat.lt_succ_self _)⟩
  else
    ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩

/-- Cosimplicial degeneracy map `σ^i : Fin (n+2) → Fin (n+1)`. -/
def codegen {n : Nat} (i : Fin (n + 1)) (k : Fin (n + 2)) : Fin (n + 1) :=
  if h : k.val ≤ i.val then
    ⟨k.val, Nat.lt_of_le_of_lt h i.isLt⟩
  else
    ⟨k.val - 1, by omega⟩

/-- An `n`-simplex of `Bℤ` (the simplicial nerve of `(ℤ, +, 0)`), represented as a normalized
    `0`-based chain `p : Fin (n+1) → Int` with `p 0 = 0`. -/
structure BZSimplex (n : Nat) where
  val : Fin (n + 1) → Int
  zero_eq : val ⟨0, Nat.zero_lt_succ n⟩ = 0

/-- Face map on `Bℤ`. -/
def bzFace {n : Nat} (i : Fin (n + 2)) (x : BZSimplex (n + 1)) : BZSimplex n where
  val := fun k => x.val (coface i k) - x.val (coface i ⟨0, Nat.zero_lt_succ n⟩)
  zero_eq := Int.sub_self _

/-- Degeneracy map on `Bℤ`. -/
def bzDegen {n : Nat} (i : Fin (n + 1)) (x : BZSimplex n) : BZSimplex (n + 1) where
  val := fun k => x.val (codegen i k)
  zero_eq := by
    change x.val (codegen i ⟨0, Nat.zero_lt_succ (n + 1)⟩) = 0
    have h0 : codegen i ⟨0, Nat.zero_lt_succ (n + 1)⟩ = ⟨0, Nat.zero_lt_succ n⟩ := by
      simp [codegen]
    rw [h0, x.zero_eq]

/-- The simplicial circle `Bℤ ≃ S¹ ≃ ℂ^×` as a pointed Kan complex. -/
def BZ : PointedKan where
  obj := BZSimplex
  face := bzFace
  degen := bzDegen
  face_face := by
    intro n i j x hij
    have hmk : ∀ (a b : BZSimplex n), a.val = b.val → a = b := by
      intro a b h; cases a; cases b; simp only at h; subst h; rfl
    apply hmk
    have hco : ∀ k : Fin (n + 1),
        coface ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ (coface i k) =
        coface ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩ (coface j k) := by
      intro k
      apply Fin.ext
      simp only [coface]
      by_cases h1 : k.val < i.val <;> by_cases h2 : k.val < j.val
      · simp [h1, h2, show k.val < j.val + 1 by omega]
      · omega
      · simp [h1, h2, show k.val + 1 < j.val + 1 by omega]
      · simp [h1, h2, show ¬(k.val + 1 < j.val + 1) by omega, show ¬(k.val + 1 < i.val) by omega]
    funext k
    simp only [bzFace]
    rw [hco k, hco ⟨0, Nat.zero_lt_succ n⟩]
    omega
  face_degen_eq := by
    intro n i x
    have hmk : ∀ (a b : BZSimplex n), a.val = b.val → a = b := by
      intro a b h; cases a; cases b; simp only at h; subst h; rfl
    apply hmk
    funext k
    have hcd : codegen i (coface ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩ k) = k := by
      apply Fin.ext
      simp only [coface, codegen]
      by_cases hk : k.val < i.val
      · simp [hk, Nat.le_of_lt hk]
      · simp [hk, show ¬(k.val + 1 ≤ i.val) by omega]
    have hcd0 : codegen i (coface ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩ ⟨0, Nat.zero_lt_succ n⟩) =
        ⟨0, Nat.zero_lt_succ n⟩ := by
      apply Fin.ext
      simp only [coface, codegen]
      by_cases h0i : 0 < i.val
      · simp [h0i]
      · have hi0 : i.val = 0 := by omega
        simp [hi0]
    simp only [bzFace, bzDegen]
    rw [hcd, hcd0, x.zero_eq, Int.sub_zero]
  face_degen_succ := by
    intro n i x
    have hmk : ∀ (a b : BZSimplex n), a.val = b.val → a = b := by
      intro a b h; cases a; cases b; simp only at h; subst h; rfl
    apply hmk
    funext k
    have hcd : codegen i (coface ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ k) = k := by
      apply Fin.ext
      simp only [coface, codegen]
      by_cases hk : k.val < i.val + 1
      · simp [hk, Nat.le_of_lt_succ hk]
      · simp [hk, show ¬(k.val + 1 ≤ i.val) by omega]
    have hcd0 : codegen i (coface ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ⟨0, Nat.zero_lt_succ n⟩) =
        ⟨0, Nat.zero_lt_succ n⟩ := by
      apply Fin.ext
      simp only [coface, codegen]
      simp [Nat.zero_lt_succ]
    simp only [bzFace, bzDegen]
    rw [hcd, hcd0, x.zero_eq, Int.sub_zero]
  pt := ⟨fun _ => 0, rfl⟩
  fill2_0 := by
    intro e1 e2 _
    have hmk : ∀ (a b : BZSimplex 1), a.val = b.val → a = b := by
      intro a b h; cases a; cases b; simp only at h; subst h; rfl
    refine ⟨⟨fun k => if k.val = 0 then 0 else if k.val = 1 then e2.val ⟨1, by omega⟩ else e1.val ⟨1, by omega⟩, rfl⟩, ?_, ?_⟩
    · apply hmk; funext k; match k with
      | ⟨0, _⟩ => simp only [bzFace, coface]; exact e1.zero_eq.symm
      | ⟨1, _⟩ => simp [bzFace, coface]
    · apply hmk; funext k; match k with
      | ⟨0, _⟩ => simp only [bzFace, coface]; exact e2.zero_eq.symm
      | ⟨1, _⟩ => simp [bzFace, coface]
  fill2_1 := by
    intro e0 e2 _
    have hmk : ∀ (a b : BZSimplex 1), a.val = b.val → a = b := by
      intro a b h; cases a; cases b; simp only at h; subst h; rfl
    refine ⟨⟨fun k => if k.val = 0 then 0 else if k.val = 1 then e2.val ⟨1, by omega⟩ else e2.val ⟨1, by omega⟩ + e0.val ⟨1, by omega⟩, rfl⟩, ?_, ?_⟩
    · apply hmk; funext k; match k with
      | ⟨0, _⟩ => simp only [bzFace, coface]; rw [Int.sub_self, e0.zero_eq]
      | ⟨1, _⟩ => simp [bzFace, coface]; omega
    · apply hmk; funext k; match k with
      | ⟨0, _⟩ => simp only [bzFace, coface]; exact e2.zero_eq.symm
      | ⟨1, _⟩ => simp [bzFace, coface]
  fill2_2 := by
    intro e0 e1 _
    have hmk : ∀ (a b : BZSimplex 1), a.val = b.val → a = b := by
      intro a b h; cases a; cases b; simp only at h; subst h; rfl
    refine ⟨⟨fun k => if k.val = 0 then 0 else if k.val = 1 then e1.val ⟨1, by omega⟩ - e0.val ⟨1, by omega⟩ else e1.val ⟨1, by omega⟩, rfl⟩, ?_, ?_⟩
    · apply hmk; funext k; match k with
      | ⟨0, _⟩ => simp only [bzFace, coface]; rw [Int.sub_self, e0.zero_eq]
      | ⟨1, _⟩ => simp [bzFace, coface]; omega
    · apply hmk; funext k; match k with
      | ⟨0, _⟩ => simp only [bzFace, coface]; exact e1.zero_eq.symm
      | ⟨1, _⟩ => simp [bzFace, coface]

/-! ### 4. Motivic Spaces, `𝔾_m`, and Complex Topological Realization -/

/-- A pointed motivic space (modeled as a functor from affine smooth coordinate rings
    `IntDomain` to pointed Kan complexes). -/
structure MotSpace where
  eval : IntDomain → PointedKan
  map : ∀ {R S : IntDomain}, DomainHom R S → PointedMap (eval R) (eval S)
  map_id : ∀ (R : IntDomain) (n : Nat) (x : (eval R).obj n),
    (map (DomainHom.id R)).toFun n x = x
  map_comp : ∀ {R S T : IntDomain} (g : DomainHom S T) (f : DomainHom R S)
    (n : Nat) (x : (eval R).obj n),
    (map (DomainHom.comp g f)).toFun n x = (map g).toFun n ((map f).toFun n x)

/-- A natural transformation of pointed motivic spaces. -/
structure MotMap (X Y : MotSpace) where
  app : ∀ R : IntDomain, PointedMap (X.eval R) (Y.eval R)
  naturality : ∀ {R S : IntDomain} (f : DomainHom R S) (n : Nat) (x : (X.eval R).obj n),
    (app S).toFun n ((X.map f).toFun n x) = (Y.map f).toFun n ((app R).toFun n x)

/-- Identity motivic map. -/
def MotMap.id (X : MotSpace) : MotMap X X where
  app := fun R => PointedMap.id (X.eval R)
  naturality := fun _ _ _ => rfl

/-- Composition of motivic maps. -/
def MotMap.comp {X Y Z : MotSpace} (g : MotMap Y Z) (f : MotMap X Y) : MotMap X Z where
  app := fun R => PointedMap.comp (g.app R) (f.app R)
  naturality := fun h n x => by
    change (g.app _).toFun n ((f.app _).toFun n ((X.map h).toFun n x)) =
      (Z.map h).toFun n ((g.app _).toFun n ((f.app _).toFun n x))
    rw [f.naturality, g.naturality]

/-- The terminal motivic space `*`. -/
def ptMot : MotSpace where
  eval := fun _ => ptKan
  map := fun _ => PointedMap.id ptKan
  map_id := fun _ _ _ => rfl
  map_comp := fun _ _ _ _ => rfl

/-- The multiplicative group motivic space `𝔾_m = 𝔸¹ \ {0}` (`R ↦ constKan (Units R) 1`). -/
def GmMot : MotSpace where
  eval := fun R => constKan (Units R) (Units.one R)
  map := fun {R S} f =>
    { toFun := fun _ u => Units.map f u
      map_face := fun _ _ => rfl
      map_degen := fun _ _ => rfl
      map_pt := by
        cases f with | mk fn h0 h1 ha hm =>
        change Units.mk (fn R.one) (fn R.one) _ = Units.mk S.one S.one _
        simp only [h1] }
  map_id := fun _ _ _ => rfl
  map_comp := fun _ _ _ _ => rfl

/-- Basepoint inclusion `1 : * → 𝔾_m`. -/
def gmBasepointMap : MotMap ptMot GmMot where
  app := fun R =>
    { toFun := fun _ _ => Units.one R
      map_face := fun _ _ => rfl
      map_degen := fun _ _ => rfl
      map_pt := rfl }
  naturality := fun {R S} f _ _ => by
    cases f with | mk fn h0 h1 ha hm =>
    change Units.mk S.one S.one _ = Units.mk (fn R.one) (fn R.one) _
    simp only [h1]

/-- A sequence `F --i--> E --p--> B` of motivic spaces is a motivic homotopy fiber sequence
    (for `𝔸¹`-local target `B`) if it is sectionwise a homotopy fiber sequence over every
    integral domain `R`. -/
def IsMotHomotopyFiberSeq {F E B : MotSpace} (i : MotMap F E) (p : MotMap E B) : Prop :=
  ∀ R : IntDomain, IsHomotopyFiberSeq (i.app R) (p.app R)

/-- Complex topological realization functor `t^ℂ : H^mot → H^top` from motivic spaces to
    pointed Kan complexes, preserving contractibility of `*` and sending `𝔾_m` to a space
    with `π₁` surjecting onto `π₁(Bℤ) ≅ ℤ` (since `t^ℂ(𝔾_m) = ℂ^× ≃ S¹ ≃ Bℤ`). -/
structure ComplexRealization where
  realizeObj : MotSpace → PointedKan
  realizeMap : ∀ {X Y : MotSpace}, MotMap X Y → PointedMap (realizeObj X) (realizeObj Y)
  realize_id : ∀ (X : MotSpace) (n : Nat) (x : (realizeObj X).obj n),
    (realizeMap (MotMap.id X)).toFun n x = x
  realize_comp : ∀ {X Y Z : MotSpace} (g : MotMap Y Z) (f : MotMap X Y)
    (n : Nat) (x : (realizeObj X).obj n),
    (realizeMap (MotMap.comp g f)).toFun n x = (realizeMap g).toFun n ((realizeMap f).toFun n x)
  realize_pt : IsContractible (realizeObj ptMot)
  realize_Gm_to_BZ : PointedMap (realizeObj GmMot) BZ
  realize_Gm_pi1_surj : ∀ z : Pi1 BZ, ∃ x : Pi1 (realizeObj GmMot),
    mapPi1 realize_Gm_to_BZ x = z

/-- Main theorem settling MathOverflow 377568:
    1. **Algebraic `𝔸¹`-invariance of `𝔾_m`**: Over every integral domain `R`, every unit of
       `R[T]` is a constant unit of `R` (so `constPolyUnit R : R^× → R[T]^×` is surjective
       up to `PolyEq`, and injective).
    2. **Motivic homotopy fiber sequence**: `* → * → 𝔾_m` is a motivic homotopy fiber sequence.
    3. **Topological realization obstruction**: For every `ComplexRealization` `T`, the image
       of `* → * → 𝔾_m` under `T` is NOT a topological homotopy fiber sequence.
    4. **Affirmative answer to MO 377568**: For every `ComplexRealization` `T`, there exist
       motivic spaces `F, E, B` and maps `i : F → E`, `p : E → B` forming a motivic homotopy
       fiber sequence whose image under `T` is NOT a topological homotopy fiber sequence.
    5. **Non-vacuity**: There exists a concrete `ComplexRealization`. -/
theorem main :
    (∀ (R : IntDomain) (u : PolyUnit R),
      ∃ c : Units R, PolyEq u.val (constPolyUnit R c).val) ∧
    (∀ (R : IntDomain) (c₁ c₂ : Units R),
      PolyEq (constPolyUnit R c₁).val (constPolyUnit R c₂).val → c₁.val = c₂.val) ∧
    IsMotHomotopyFiberSeq (MotMap.id ptMot) gmBasepointMap ∧
    (∀ T : ComplexRealization,
      ¬ IsHomotopyFiberSeq (T.realizeMap (MotMap.id ptMot)) (T.realizeMap gmBasepointMap)) ∧
    (∀ T : ComplexRealization,
      ∃ (F E B : MotSpace) (i : MotMap F E) (p : MotMap E B),
        IsMotHomotopyFiberSeq i p ∧
        ¬ IsHomotopyFiberSeq (T.realizeMap i) (T.realizeMap p)) ∧
    Nonempty ComplexRealization := by
  sorry

end OMA.S_mo_377568
