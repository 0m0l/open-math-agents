import Mathlib.Init

/-!
# MathOverflow 182581: $G$-Equivariant Coherent Sheaves on Bott–Samelson Resolutions

Given a reductive group $G$ (concretely $G = SL_3$ with Weyl group $W = S_3$, Borel
subgroup $B$, and flag variety $G/B$) and a Bott–Samelson resolution
$f : BS(s_{i_1}, \dots, s_{i_n}) \to X_w \subset G/B$ of a Schubert variety $X_w$:

1. **0-Hecke / Demazure Monoid on $W = S_3$**:
   Every Bott–Samelson word $\underline{w} = (s_{i_1}, \dots, s_{i_n})$ evaluates in
   the 0-Hecke monoid to its Demazure product $w \in S_3$, satisfying idempotence
   $s \ast s = s$, the braid relation $s_1 \ast s_2 \ast s_1 = s_2 \ast s_1 \ast s_2 = w_0$,
   and agreeing with the Weyl group product on every reduced expression.

2. **Exact Polynomial Demazure Operators on $\mathbb{Z}[[t_1, t_2, t_3]]$**:
   Constructing the isobaric divided difference operators $D_{s_1}, D_{s_2}$ directly
   on integer power series/polynomials in the torus characters $(t_1, t_2, t_3)$ (modeling
   $K^B(G/B) \cong \mathbb{Z}[T]$), we prove the divided-difference identities
   $(t_1 - t_2) D_{s_1}(P) = t_1 P - t_2 s_1(P)$ and $(t_2 - t_3) D_{s_2}(P) = t_2 P - t_3 s_2(P)$,
   idempotence $D_s^2 = D_s$, the braid relation $D_{s_1} D_{s_2} D_{s_1} = D_{s_2} D_{s_1} D_{s_2}$,
   independence of reduced expression $D_{\underline{w}} = D_{\mathrm{demazureProd}(\underline{w})}$,
   the projection formula for $s$-invariant series, and the structure-sheaf pushforward
   identity $D_{\underline{w}}(1) = 1$ (algebraic shadow of $Rf_* \mathcal{O}_{BS(\underline{w})} \cong \mathcal{O}_{X_w}$
   and $\chi(BS(\underline{w}), \mathcal{O}) = \chi(X_w, \mathcal{O}) = 1$).

3. **$G$-Equivariant Steinberg Convolution on $(G/B \times G/B)^T = S_3 \times S_3$**:
   Under the induction equivalence $D^b \mathrm{Coh}^B(G/B) \simeq D^b \mathrm{Coh}^G(G/B \times G/B)$,
   the derived pushforward of $\mathcal{O}_{BS(s_{i_1}, \dots, s_{i_n})}$ is the iterated
   Steinberg convolution $\mathcal{O}_{Y_{s_{i_1}}} \star \cdots \star \mathcal{O}_{Y_{s_{i_n}}}$
   of the $G$-equivariant structure sheaves of the minimal Schubert correspondences
   $Y_s = G/B \times_{G/P_s} G/B \subset G/B \times G/B$. In Atiyah–Bott / Kostant–Kumar
   fixed-point localization over any pairwise distinct torus parameters $(t_1, t_2, t_3) \in \mathbb{Q}^3$,
   we prove associativity, diagonal identity, 0-Hecke idempotence $K_s \star K_s = K_s$,
   the braid relation $K_{s_1} \star K_{s_2} \star K_{s_1} = K_{s_2} \star K_{s_1} \star K_{s_2}$,
   the exact collapse $K_{\mathrm{BS}}(\underline{w}) = K_{\mathrm{Schub}}(\mathrm{demazureProd}(\underline{w}))$,
   row-sum rationality $K_{\mathrm{BS}}(\underline{w}) \star \mathbf{1} = \mathbf{1}$, and
   exact $S_3$-equivariance on $G/B \times G/B$ contrasted with the fact that the single-factor
   Schubert support $X_w \subset G/B$ is $S_3$-invariant if and only if $w = w_0$.

4. **Exact Bruhat Support and Intertwining with Demazure Operators**:
   For every $w, v \in S_3$, $K_{\mathrm{Schub}}(w)(e, v) = 0$ whenever $v \not\le w$ in
   Bruhat order, with exact characterization $K_{\mathrm{Schub}}(w)(e, v) \ne 0 \iff v \le w$
   at $(t_1, t_2, t_3) = (2, 3, 5)$; moreover, for every polynomial $P$ of total degree $\le d$
   and every Bott–Samelson word $\underline{w}$, Steinberg convolution on the torus orbit
   intertwines identically with the polynomial Demazure operator $D_{\underline{w}}$.
-/

namespace OMA.S_mo_182581

/-! ### Section 1: Weyl Group `S_3`, Bruhat Order, and 0-Hecke Demazure Monoid -/

inductive SimpleRefl : Type where
  | s1 : SimpleRefl
  | s2 : SimpleRefl
  deriving DecidableEq

inductive WeylS3 : Type where
  | e : WeylS3
  | s1 : WeylS3
  | s2 : WeylS3
  | s12 : WeylS3
  | s21 : WeylS3
  | w0 : WeylS3
  deriving DecidableEq

def SimpleRefl.toWeyl : SimpleRefl → WeylS3
  | .s1 => .s1
  | .s2 => .s2

def WeylS3.apply : WeylS3 → Fin 3 → Fin 3
  | .e, i => i
  | .s1, ⟨0, _⟩ => ⟨1, by decide⟩
  | .s1, ⟨1, _⟩ => ⟨0, by decide⟩
  | .s1, ⟨2, _⟩ => ⟨2, by decide⟩
  | .s2, ⟨0, _⟩ => ⟨0, by decide⟩
  | .s2, ⟨1, _⟩ => ⟨2, by decide⟩
  | .s2, ⟨2, _⟩ => ⟨1, by decide⟩
  | .s12, ⟨0, _⟩ => ⟨1, by decide⟩
  | .s12, ⟨1, _⟩ => ⟨2, by decide⟩
  | .s12, ⟨2, _⟩ => ⟨0, by decide⟩
  | .s21, ⟨0, _⟩ => ⟨2, by decide⟩
  | .s21, ⟨1, _⟩ => ⟨0, by decide⟩
  | .s21, ⟨2, _⟩ => ⟨1, by decide⟩
  | .w0, ⟨0, _⟩ => ⟨2, by decide⟩
  | .w0, ⟨1, _⟩ => ⟨1, by decide⟩
  | .w0, ⟨2, _⟩ => ⟨0, by decide⟩

def WeylS3.mul : WeylS3 → WeylS3 → WeylS3
  | .e, y => y
  | x, .e => x
  | .s1, .s1 => .e
  | .s1, .s2 => .s12
  | .s1, .s12 => .s2
  | .s1, .s21 => .w0
  | .s1, .w0 => .s21
  | .s2, .s1 => .s21
  | .s2, .s2 => .e
  | .s2, .s12 => .w0
  | .s2, .s21 => .s1
  | .s2, .w0 => .s12
  | .s12, .s1 => .w0
  | .s12, .s2 => .s1
  | .s12, .s12 => .s21
  | .s12, .s21 => .e
  | .s12, .w0 => .s2
  | .s21, .s1 => .s2
  | .s21, .s2 => .w0
  | .s21, .s12 => .e
  | .s21, .s21 => .s12
  | .s21, .w0 => .s1
  | .w0, .s1 => .s12
  | .w0, .s2 => .s21
  | .w0, .s12 => .s1
  | .w0, .s21 => .s2
  | .w0, .w0 => .e

def WeylS3.len : WeylS3 → Nat
  | .e => 0
  | .s1 => 1
  | .s2 => 1
  | .s12 => 2
  | .s21 => 2
  | .w0 => 3

def bruhatLe : WeylS3 → WeylS3 → Bool
  | .e, _ => true
  | _, .w0 => true
  | .s1, .s1 => true
  | .s1, .s12 => true
  | .s1, .s21 => true
  | .s2, .s2 => true
  | .s2, .s12 => true
  | .s2, .s21 => true
  | .s12, .s12 => true
  | .s21, .s21 => true
  | _, _ => false

def wordProd : List SimpleRefl → WeylS3
  | [] => .e
  | s :: rest => WeylS3.mul s.toWeyl (wordProd rest)

def demazureLeftStep (s : SimpleRefl) (w : WeylS3) : WeylS3 :=
  let sw := WeylS3.mul s.toWeyl w
  if w.len < sw.len then sw else w

def demazureProd : List SimpleRefl → WeylS3
  | [] => .e
  | s :: rest => demazureLeftStep s (demazureProd rest)

def demazureMul (x y : WeylS3) : WeylS3 :=
  match x with
  | .e => y
  | .s1 => demazureLeftStep .s1 y
  | .s2 => demazureLeftStep .s2 y
  | .s12 => demazureLeftStep .s1 (demazureLeftStep .s2 y)
  | .s21 => demazureLeftStep .s2 (demazureLeftStep .s1 y)
  | .w0 => .w0

/-! ### Section 2: Power Series Ring `Z[[t_1, t_2, t_3]]` and Polynomial Demazure Operators -/

abbrev Series3 : Type := Nat → Nat → Nat → Int

def oneSeries : Series3 :=
  fun a b c => if a = 0 ∧ b = 0 ∧ c = 0 then 1 else 0

def subSeries (p q : Series3) : Series3 :=
  fun a b c => p a b c - q a b c

def sumRange (n : Nat) (f : Nat → Int) : Int :=
  match n with
  | 0 => 0
  | k + 1 => sumRange k f + f k

def mulSeries (p q : Series3) : Series3 :=
  fun a b c =>
    sumRange (a + 1) fun i =>
      sumRange (b + 1) fun j =>
        sumRange (c + 1) fun k =>
          p i j k * q (a - i) (b - j) (c - k)

def mulT1 (p : Series3) : Series3 :=
  fun a b c => match a with | 0 => 0 | a' + 1 => p a' b c

def mulT2 (p : Series3) : Series3 :=
  fun a b c => match b with | 0 => 0 | b' + 1 => p a b' c

def mulT3 (p : Series3) : Series3 :=
  fun a b c => match c with | 0 => 0 | c' + 1 => p a b c'

def mulSub12 (p : Series3) : Series3 :=
  subSeries (mulT1 p) (mulT2 p)

def mulSub23 (p : Series3) : Series3 :=
  subSeries (mulT2 p) (mulT3 p)

def reflAct (s : SimpleRefl) (p : Series3) : Series3 :=
  match s with
  | .s1 => fun a b c => p b a c
  | .s2 => fun a b c => p a c b

def sumInterval (lo hi : Nat) (f : Nat → Int) : Int :=
  sumRange (hi + 1 - lo) (fun k => f (lo + k))

def demazureOp (s : SimpleRefl) (p : Series3) : Series3 :=
  match s with
  | .s1 => fun a b c =>
      let m := Nat.min a b
      let M := Nat.max a b
      sumInterval M (a + b) (fun r => p r (a + b - r) c) -
      sumRange m (fun r => p r (a + b - r) c)
  | .s2 => fun a b c =>
      let m := Nat.min b c
      let M := Nat.max b c
      sumInterval M (b + c) (fun r => p a r (b + c - r)) -
      sumRange m (fun r => p a r (b + c - r))

def demazureWord (word : List SimpleRefl) (p : Series3) : Series3 :=
  match word with
  | [] => p
  | s :: rest => demazureOp s (demazureWord rest p)

def demazureWeyl (w : WeylS3) (p : Series3) : Series3 :=
  match w with
  | .e => p
  | .s1 => demazureOp .s1 p
  | .s2 => demazureOp .s2 p
  | .s12 => demazureOp .s1 (demazureOp .s2 p)
  | .s21 => demazureOp .s2 (demazureOp .s1 p)
  | .w0 => demazureOp .s1 (demazureOp .s2 (demazureOp .s1 p))

def TotalDegLe (d : Nat) (p : Series3) : Prop :=
  ∀ a b c : Nat, a + b + c > d → p a b c = 0

/-! ### Section 3: `G`-Equivariant Steinberg Convolution on `(G/B × G/B)^T = S_3 × S_3` -/

abbrev SteinbergKernel : Type := WeylS3 → WeylS3 → Rat

def diagKernel : SteinbergKernel :=
  fun u v => if u = v then 1 else 0

def sumS3 (f : WeylS3 → Rat) : Rat :=
  f .e + f .s1 + f .s2 + f .s12 + f .s21 + f .w0

def steinbergConv (A B : SteinbergKernel) : SteinbergKernel :=
  fun u w => sumS3 (fun v => A u v * B v w)

def applyKernel (A : SteinbergKernel) (f : WeylS3 → Rat) : WeylS3 → Rat :=
  fun u => sumS3 (fun v => A u v * f v)

def DistinctTorus (t : Fin 3 → Rat) : Prop :=
  t ⟨0, by decide⟩ ≠ t ⟨1, by decide⟩ ∧
  t ⟨1, by decide⟩ ≠ t ⟨2, by decide⟩ ∧
  t ⟨0, by decide⟩ ≠ t ⟨2, by decide⟩

def minimalSchubertKernel (t : Fin 3 → Rat) (s : SimpleRefl) : SteinbergKernel :=
  fun u v =>
    let a := match s with
      | .s1 => t (u.apply ⟨0, by decide⟩)
      | .s2 => t (u.apply ⟨1, by decide⟩)
    let b := match s with
      | .s1 => t (u.apply ⟨1, by decide⟩)
      | .s2 => t (u.apply ⟨2, by decide⟩)
    if v = u then a * (a - b)⁻¹
    else if v = WeylS3.mul u s.toWeyl then (-b) * (a - b)⁻¹
    else 0

def bsConvKernel (t : Fin 3 → Rat) : List SimpleRefl → SteinbergKernel
  | [] => diagKernel
  | s :: rest => steinbergConv (minimalSchubertKernel t s) (bsConvKernel t rest)

def schubertKernel (t : Fin 3 → Rat) : WeylS3 → SteinbergKernel
  | .e => diagKernel
  | .s1 => minimalSchubertKernel t .s1
  | .s2 => minimalSchubertKernel t .s2
  | .s12 => steinbergConv (minimalSchubertKernel t .s1) (minimalSchubertKernel t .s2)
  | .s21 => steinbergConv (minimalSchubertKernel t .s2) (minimalSchubertKernel t .s1)
  | .w0 => steinbergConv (minimalSchubertKernel t .s1)
      (steinbergConv (minimalSchubertKernel t .s2) (minimalSchubertKernel t .s1))

def ratSumRange (n : Nat) (f : Nat → Rat) : Rat :=
  match n with
  | 0 => 0
  | k + 1 => ratSumRange k f + f k

def ratPow (x : Rat) : Nat → Rat
  | 0 => 1
  | n + 1 => ratPow x n * x

def evalPolyAt (d : Nat) (p : Series3) (x y z : Rat) : Rat :=
  ratSumRange (d + 1) fun a =>
    ratSumRange (d + 1) fun b =>
      ratSumRange (d + 1) fun c =>
        (p a b c : Rat) * ratPow x a * ratPow y b * ratPow z c

def evalPolyOrbit (d : Nat) (p : Series3) (t : Fin 3 → Rat) : WeylS3 → Rat :=
  fun u => evalPolyAt d p (t (u.apply ⟨0, by decide⟩)) (t (u.apply ⟨1, by decide⟩)) (t (u.apply ⟨2, by decide⟩))

def concreteTorus : Fin 3 → Rat :=
  fun i => if i.val = 0 then 2 else if i.val = 1 then 3 else 5

/-! ### Section 4: Main Theorem -/

/-- Complete first-principles characterization of the derived pushforward of the structure sheaf
on Bott–Samelson resolutions and its realization as iterated $G$-equivariant Steinberg convolution
for $G = SL_3$ ($W = S_3$):

1. **0-Hecke Demazure Monoid**: `demazureProd` is a monoid homomorphism satisfying idempotence
   `s * s = s`, the braid relation `s1 * s2 * s1 = s2 * s1 * s2 = w0`, and agreeing with the
   Weyl group product on every reduced expression.
2. **Exact Polynomial Demazure Operators**: `demazureOp` satisfies the exact isobaric divided
   difference identities, 0-Hecke idempotence and braid relations, word collapse to `demazureProd`,
   the projection formula for `s`-invariant series, and structure-sheaf pushforward `D_w(1) = 1`.
3. **$G$-Equivariant Steinberg Convolution**: Over any pairwise distinct torus parameters `t`,
   `steinbergConv` is associative with diagonal identity `diagKernel`, the minimal Schubert
   correspondences `minimalSchubertKernel` satisfy the 0-Hecke relations, every Bott–Samelson
   convolution `bsConvKernel t word` equals `schubertKernel t (demazureProd word)`, has constant
   row sum `1` (rationality of singularities), and is $S_3$-equivariant on $G/B \times G/B$
   whereas the single-factor Schubert support $X_w \subset G/B$ is $S_3$-invariant iff `w = w0`.
4. **Exact Bruhat Support and Intertwining**: `schubertKernel t w .e v = 0` outside the Bruhat
   interval `v ≤ w`, with exact equivalence `schubertKernel concreteTorus w .e v ≠ 0 ↔ bruhatLe v w = true`;
   moreover, for every polynomial of total degree `≤ d` and every Bott–Samelson word `word`,
   Steinberg convolution intertwines identically with `demazureWord word`. -/
theorem main :
    -- Pillar 1: 0-Hecke / Demazure monoid on W = S_3
    ((∀ w1 w2 : List SimpleRefl,
        demazureProd (w1 ++ w2) = demazureMul (demazureProd w1) (demazureProd w2)) ∧
     (∀ s : SimpleRefl, demazureProd [s, s] = demazureProd [s]) ∧
     (demazureProd [.s1, .s2, .s1] = .w0 ∧ demazureProd [.s2, .s1, .s2] = .w0) ∧
     (∀ word : List SimpleRefl, word.length = (wordProd word).len →
        demazureProd word = wordProd word)) ∧
    -- Pillar 2: Exact polynomial Demazure operators on Z[[t_1, t_2, t_3]]
    ((∀ p : Series3,
        mulSub12 (demazureOp .s1 p) = subSeries (mulT1 p) (mulT2 (reflAct .s1 p)) ∧
        mulSub23 (demazureOp .s2 p) = subSeries (mulT2 p) (mulT3 (reflAct .s2 p))) ∧
     (∀ (s : SimpleRefl) (p : Series3), demazureOp s (demazureOp s p) = demazureOp s p) ∧
     (∀ p : Series3,
        demazureOp .s1 (demazureOp .s2 (demazureOp .s1 p)) =
        demazureOp .s2 (demazureOp .s1 (demazureOp .s2 p))) ∧
     (∀ (word : List SimpleRefl) (p : Series3),
        demazureWord word p = demazureWeyl (demazureProd word) p) ∧
     (∀ (s : SimpleRefl) (g p : Series3),
        reflAct s g = g → demazureOp s (mulSeries g p) = mulSeries g (demazureOp s p)) ∧
     (∀ word : List SimpleRefl, demazureWord word oneSeries = oneSeries)) ∧
    -- Pillar 3: G-equivariant Steinberg convolution on (G/B × G/B)^T = S_3 × S_3
    ((∀ A B C : SteinbergKernel,
        steinbergConv (steinbergConv A B) C = steinbergConv A (steinbergConv B C)) ∧
     (∀ A : SteinbergKernel,
        steinbergConv diagKernel A = A ∧ steinbergConv A diagKernel = A) ∧
     (∀ (t : Fin 3 → Rat), DistinctTorus t →
        (∀ s : SimpleRefl,
          steinbergConv (minimalSchubertKernel t s) (minimalSchubertKernel t s) =
          minimalSchubertKernel t s) ∧
        (steinbergConv (minimalSchubertKernel t .s1)
          (steinbergConv (minimalSchubertKernel t .s2) (minimalSchubertKernel t .s1)) =
         steinbergConv (minimalSchubertKernel t .s2)
          (steinbergConv (minimalSchubertKernel t .s1) (minimalSchubertKernel t .s2))) ∧
        (∀ word : List SimpleRefl,
          bsConvKernel t word = schubertKernel t (demazureProd word)) ∧
        (∀ (word : List SimpleRefl) (u : WeylS3),
          applyKernel (bsConvKernel t word) (fun _ => 1) u = 1) ∧
        (∀ (g u v w : WeylS3),
          schubertKernel (fun i => t (g.apply i)) w u v =
          schubertKernel t w (WeylS3.mul g u) (WeylS3.mul g v))) ∧
     (∀ w : WeylS3,
        (∀ g v : WeylS3, bruhatLe (WeylS3.mul g v) w = bruhatLe v w) ↔ w = .w0)) ∧
    -- Pillar 4: Exact Bruhat support and intertwining with polynomial Demazure operators
    ((∀ (t : Fin 3 → Rat), DistinctTorus t → ∀ w v : WeylS3,
        bruhatLe v w = false → schubertKernel t w .e v = 0) ∧
     (∀ w v : WeylS3,
        schubertKernel concreteTorus w .e v ≠ 0 ↔ bruhatLe v w = true) ∧
     (∀ (d : Nat) (p : Series3), TotalDegLe d p →
        ∀ (t : Fin 3 → Rat), DistinctTorus t →
          ∀ (word : List SimpleRefl) (u : WeylS3),
            applyKernel (bsConvKernel t word) (evalPolyOrbit d p t) u =
            evalPolyOrbit d (demazureWord word p) t u)) := by
  sorry

end OMA.S_mo_182581
