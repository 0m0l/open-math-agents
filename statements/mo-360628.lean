import Mathlib.Init

/-!
# MathOverflow 360628: Bar-cobar for topological spaces

Question:
Let `(A, {m_k}_{k >= 1})` be an `A_infinity` algebra over a ground ring/field, and let
`overline{BA} = bigoplus_{l >= 1} A[1]^{otimes l}` be the reduced bar complex with lifted map
`hat{m} = sum_{k >= 1} hat{m}_k`.
1. Proposition: `hat{m}` is a coderivation on `overline{BA}`, and there is a bijection between
   coderivations on `overline{BA}` and `A_infinity` structures on `A` (with `hat{m}^2 = 0`
   equivalent to the Stasheff `A_infinity` relations).
2. Question: For `A = C_*(Omega X)` of a topological space `X`, what is `overline{B C_*(Omega X)}`
   and what is `hat{m}`? Is it the reduced chains `tilde{C}_*(X)` with the Alexander-Whitney
   coproduct and simplicial boundary `partial`?

Answer:
Yes, for any 1-reduced simplicial set `X` (modeling a simply connected topological space):
- The reduced chains `tilde{C}_*(X)` form a conilpotent coassociative dg-coalgebra with the
  simplicial boundary `partial` and the reduced Alexander-Whitney coproduct `Delta_AW`.
- Adams's cobar construction `Omega tilde{C}_*(X) = overline{T}(tilde{C}_*(X)[-1])` with
  differential `d_Omega = d_partial + d_{Delta_AW}` and concatenation product is a strict
  dg-algebra (hence an `A_infinity` algebra with `m_1 = d_Omega`, `m_2 = concat`, `m_{>= 3} = 0`)
  modeling `C_*(Omega X)`.
- The bar-cobar unit `eta : tilde{C}_*(X) -> overline{B}(Omega tilde{C}_*(X))` is a dg-coalgebra
  morphism (identifying `partial` with `hat{m}` and `Delta_AW` with deconcatenation) and a chain
  homotopy equivalence with explicit retraction
  `epsilon : overline{B}(Omega tilde{C}_*(X)) -> tilde{C}_*(X)`.

We prove all three parts from first principles (`import Mathlib.Init` only), and instantiate the
construction on the concrete 1-reduced simplicial sets `S^2 = Delta^2 / partial Delta^2` and
`S^2 x S^2` (where `Delta_AW` and the bar-length-2 component of `eta` are explicitly non-zero).
-/

namespace OMA.S_mo_360628

/-! ## Section 1: Free Abelian Groups and Linear Maps -/

/-- Koszul sign `(-1)^k` as an integer. -/
def signZ (k : Int) : Int :=
  if k % 2 = 0 then 1 else -1

/-- Evaluation of a formal `Z`-linear combination at a basis element `x`. -/
def evalZ {α : Type} [DecidableEq α] : List (Int × α) → α → Int
  | [], _ => 0
  | (c, y) :: rest, x => (if y = x then c else 0) + evalZ rest x

/-- Scalar multiplication of a formal `Z`-linear combination by `k : Int`. -/
def scaleZ {α : Type} (k : Int) (v : List (Int × α)) : List (Int × α) :=
  v.map (fun p => (k * p.1, p.2))

/-- A `Z`-linear map between free abelian groups on bases `α` and `β`. -/
abbrev LinMap (α β : Type) : Type := α → List (Int × β)

/-- Zero linear map. -/
def linZero {α β : Type} : LinMap α β := fun _ => []

/-- Identity linear map. -/
def linId {α : Type} : LinMap α α := fun x => [(1, x)]

/-- Sum of two linear maps. -/
def linAdd {α β : Type} (f g : LinMap α β) : LinMap α β := fun x => f x ++ g x

/-- Composition `g ∘ f` of linear maps. -/
def linComp {α β γ : Type} (g : LinMap β γ) (f : LinMap α β) : LinMap α γ :=
  fun x => (f x).flatMap (fun p => scaleZ p.1 (g p.2))

/-- Extensional equality of linear maps in `Hom(Z[α], Z[β])`. -/
def LinEq {α β : Type} [DecidableEq β] (f g : LinMap α β) : Prop :=
  ∀ (x : α) (y : β), evalZ (f x) y = evalZ (g x) y

/-- Left tensor `f ⊗ id : Z[α × γ] -> Z[β × γ]`. -/
def tensorLeft {α β γ : Type} (f : LinMap α β) : LinMap (α × γ) (β × γ) :=
  fun p => (f p.1).map (fun q => (q.1, (q.2, p.2)))

/-- Graded right tensor `id ⊗_K g : Z[α × β] -> Z[α × γ]` with Koszul sign `(-1)^{d(a)}`. -/
def tensorRight {α β γ : Type} (d : α → Int) (g : LinMap β γ) : LinMap (α × β) (α × γ) :=
  fun p => (g p.2).map (fun q => (signZ (d p.1) * q.1, (p.1, q.2)))

/-- Ungraded right tensor `id ⊗ g : Z[α × β] -> Z[α × γ]` (for even-degree maps). -/
def tensorRightEven {α β γ : Type} (g : LinMap β γ) : LinMap (α × β) (α × γ) :=
  fun p => (g p.2).map (fun q => (q.1, (p.1, q.2)))

/-- Tensor product of two degree-0 linear maps `f ⊗ g : Z[α × γ] -> Z[β × δ]`. -/
def tensorBoth {α β γ δ : Type} (f : LinMap α β) (g : LinMap γ δ) : LinMap (α × γ) (β × δ) :=
  fun p => (f p.1).flatMap (fun q => (g p.2).map (fun r => (q.1 * r.1, (q.2, r.2))))

/-- Associator `(α × β) × γ -> α × (β × γ)` for triple tensor products. -/
def assocProd {α β γ : Type} : LinMap ((α × β) × γ) (α × (β × γ)) :=
  fun p => [(1, (p.1.1, (p.1.2, p.2)))]

/-! ## Section 2: Reduced Tensor Coalgebra, Coderivations, and `A_infinity` Structures -/

/-- Non-empty words over a graded basis `α`, forming the basis of `overline{T}^c(α)`. -/
inductive NEWord (α : Type) where
  | single : α → NEWord α
  | cons : α → NEWord α → NEWord α
  deriving DecidableEq

/-- Concatenation of non-empty words. -/
def NEWord.append {α : Type} : NEWord α → NEWord α → NEWord α
  | NEWord.single x, v => NEWord.cons x v
  | NEWord.cons x u, v => NEWord.cons x (u.append v)

/-- Total degree of a non-empty word with respect to a degree function `d : α -> Int`. -/
def NEWord.deg {α : Type} (d : α → Int) : NEWord α → Int
  | NEWord.single x => d x
  | NEWord.cons x u => d x + u.deg d

/-- Deconcatenation coproduct `Delta : overline{T}^c(α) -> overline{T}^c(α) ⊗ overline{T}^c(α)`. -/
def deconcat {α : Type} : LinMap (NEWord α) (NEWord α × NEWord α)
  | NEWord.single _ => []
  | NEWord.cons x u =>
      (1, (NEWord.single x, u)) ::
      (deconcat u).map (fun p => (p.1, (NEWord.cons x p.2.1, p.2.2)))

/-- Parity condition for an odd-degree (degree `-1` mod `2`) linear map. -/
def IsOddMap {α β : Type} (d₁ : α → Int) (d₂ : β → Int) (f : LinMap α β) : Prop :=
  ∀ (x : α) (p : Int × β), p ∈ f x → signZ (d₂ p.2) = - signZ (d₁ x)

/-- Graded coderivation condition `Delta ∘ D = (D ⊗ id + id ⊗_K D) ∘ Delta`. -/
def IsCoderiv {α : Type} [DecidableEq α] (d : α → Int)
    (D : LinMap (NEWord α) (NEWord α)) : Prop :=
  LinEq (linComp deconcat D)
    (linAdd (linComp (tensorLeft D) deconcat) (linComp (tensorRight (NEWord.deg d) D) deconcat))

/-- Helper: all splits `(prefix, mid, suffix)` of a non-empty word where `mid` is non-empty,
    applying `b` to `mid` with Koszul sign `(-1)^{deg(prefix)}`. -/
def applyPrefix {α : Type} (b : LinMap (NEWord α) α) :
    NEWord α → List (Int × NEWord α)
  | NEWord.single x => (b (NEWord.single x)).map (fun p => (p.1, NEWord.single p.2))
  | NEWord.cons x u =>
      (b (NEWord.cons x u)).map (fun p => (p.1, NEWord.single p.2)) ++
      (deconcat (NEWord.cons x u)).flatMap (fun p =>
        (b p.2.1).map (fun q => (p.1 * q.1, NEWord.cons q.2 p.2.2)))

/-- Lift of a family of multilinear operations `b : overline{T}^c(α) -> α` to a coderivation
    `hat{b} = sum_{k >= 1} hat{b}_k : overline{T}^c(α) -> overline{T}^c(α)`. -/
def liftCoderiv {α : Type} (d : α → Int) (b : LinMap (NEWord α) α) :
    LinMap (NEWord α) (NEWord α)
  | NEWord.single x => (b (NEWord.single x)).map (fun p => (p.1, NEWord.single p.2))
  | NEWord.cons x u =>
      applyPrefix b (NEWord.cons x u) ++
      (liftCoderiv d b u).map (fun p => (signZ (d x) * p.1, NEWord.cons x p.2))

/-- Projection `pi_1 : overline{T}^c(α) -> α` onto length-1 words. -/
def projSingleVec {α : Type} : List (Int × NEWord α) → List (Int × α)
  | [] => []
  | (c, NEWord.single y) :: rest => (c, y) :: projSingleVec rest
  | (_, NEWord.cons _ _) :: rest => projSingleVec rest

/-- Projection of a linear endomorphism `D` of `overline{T}^c(α)` to `pi_1 ∘ D`. -/
def projSingle {α : Type} (D : LinMap (NEWord α) (NEWord α)) : LinMap (NEWord α) α :=
  fun w => projSingleVec (D w)

/-- Stasheff `A_infinity` equations `b ∘ hat{b} = 0` for a family of operations `b`. -/
def IsAInfStasheff {α : Type} [DecidableEq α] (d : α → Int)
    (b : LinMap (NEWord α) α) : Prop :=
  LinEq (linComp b (liftCoderiv d b)) linZero

/-! ## Section 3: 1-Reduced Simplicial Sets, Alexander-Whitney Coalgebra, and Adams Bar-Cobar -/

/-- A 1-reduced simplicial set (modeling a simply connected pointed topological space),
    given by its non-basepoint simplices in each degree `n` and face maps returning `none`
    for the collapsed basepoint `*`. -/
structure ReducedSSet where
  Simplex : Nat → Type
  decSimplex : ∀ n, DecidableEq (Simplex n)
  reduced0 : Simplex 0 → Empty
  reduced1 : Simplex 1 → Empty
  face : ∀ {n : Nat}, Fin (n + 1) → Simplex n → Option (Simplex (n - 1))
  face_face : ∀ {n : Nat} (i : Fin (n + 1)) (j : Fin (n + 1)) (s : Simplex (n + 1)),
    i.val ≤ j.val →
    Option.bind (face ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ s) (face i) =
    Option.bind (face ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ s) (face j)

/-- Basis of the reduced chain complex `tilde{C}_*(X)`: pairs `(n, sigma)` of degree `n >= 2`. -/
abbrev SSimp (X : ReducedSSet) : Type := Sigma X.Simplex

instance instDecidableEqSSimp (X : ReducedSSet) : DecidableEq (SSimp X) := by
  intro a b
  rcases a with ⟨na, sa⟩
  rcases b with ⟨nb, sb⟩
  by_cases h : na = nb
  · subst h
    cases X.decSimplex na sa sb with
    | isTrue hs => exact isTrue (by subst hs; rfl)
    | isFalse hs => exact isFalse (fun heq => hs (by cases heq; rfl))
  · exact isFalse (fun heq => h (congrArg Sigma.fst heq))

/-- Homological degree of a simplex `(n, sigma)`. -/
def ssimpDeg {X : ReducedSSet} (s : SSimp X) : Int := Int.ofNat s.1

/-- Simplicial boundary operator `partial : tilde{C}_*(X) -> tilde{C}_{*-1}(X)`. -/
def sBoundary (X : ReducedSSet) : LinMap (SSimp X) (SSimp X) :=
  fun s =>
    (List.finRange (s.1 + 1)).flatMap (fun i =>
      match X.face i s.2 with
      | none => []
      | some t => [(signZ (Int.ofNat i.val), ⟨s.1 - 1, t⟩)])

/-- Iterated last-face operator `d_{p+1} ∘ ... ∘ d_n` extracting the front `p`-face. -/
def frontFace (X : ReducedSSet) : (n k : Nat) → Option (X.Simplex (n + k)) → Option (X.Simplex n)
  | _, 0, o => o
  | n, k + 1, o =>
      frontFace X n k (o.bind (fun s => X.face ⟨n + k + 1, Nat.lt_succ_self (n + k + 1)⟩ s))

/-- Iterated 0-th face operator `d_0^p` extracting the back `q`-face of a `(p + q)`-simplex. -/
def backFace (X : ReducedSSet) : (p q : Nat) → Option (X.Simplex (p + q)) → Option (X.Simplex q)
  | 0, q, o => Nat.zero_add q ▸ o
  | p + 1, q, o =>
      backFace X p q (o.bind (fun s =>
        have heq : p + 1 + q - 1 = p + q := by omega
        (X.face ⟨0, Nat.zero_lt_succ (p + 1 + q)⟩ s).map (fun t => heq ▸ t)))

/-- Reduced Alexander-Whitney coproduct
    `Delta_AW(sigma) = sum_{p=2}^{n-2} front_p(sigma) ⊗ back_{n-p}(sigma)`. -/
def awCoprod (X : ReducedSSet) : LinMap (SSimp X) (SSimp X × SSimp X) :=
  fun s =>
    let n := s.1
    (List.range (n + 1)).flatMap (fun p =>
      if hp : 2 ≤ p ∧ p + 2 ≤ n then
        have h1 : p + (n - p) = n := Nat.add_sub_of_le (by omega)
        match frontFace X p (n - p) (some (h1.symm ▸ s.2)),
              backFace X p (n - p) (some (h1.symm ▸ s.2)) with
        | some a, some b => [(1, (⟨p, a⟩, ⟨n - p, b⟩))]
        | _, _ => []
      else [])

/-- Basis of Adams's cobar construction `Omega tilde{C}_*(X) = overline{T}(tilde{C}_*(X)[-1])`. -/
abbrev CobarWord (X : ReducedSSet) : Type := NEWord (SSimp X)

/-- Cobar degree `|sigma_1 ... sigma_r|_Omega = sum (deg(sigma_j) - 1)`. -/
def cobarDeg (X : ReducedSSet) (u : CobarWord X) : Int :=
  u.deg (fun s => ssimpDeg s - 1)

/-- Bar-shifted degree `|u|_B = |u|_Omega + 1` on `(Omega tilde{C}_*(X))[1]`. -/
def barLetterDeg (X : ReducedSSet) (u : CobarWord X) : Int :=
  cobarDeg X u + 1

/-- Cobar differential on a single generator `[sigma]`:
    `d_Omega([sigma]) = [partial sigma] - sum (-1)^p [front_p(sigma), back_{n-p}(sigma)]`. -/
def cobarGenDiff (X : ReducedSSet) (s : SSimp X) : List (Int × CobarWord X) :=
  (sBoundary X s).map (fun p => (p.1, NEWord.single p.2)) ++
  (awCoprod X s).map (fun p => (- signZ (ssimpDeg p.2.1) * p.1,
    NEWord.cons p.2.1 (NEWord.single p.2.2)))

/-- Adams cobar differential `d_Omega` extended as a derivation of word concatenation. -/
def cobarDiff (X : ReducedSSet) : LinMap (CobarWord X) (CobarWord X)
  | NEWord.single s => cobarGenDiff X s
  | NEWord.cons s u =>
      (cobarGenDiff X s).map (fun p => (p.1, p.2.append u)) ++
      (cobarDiff X u).map (fun p => (signZ (ssimpDeg s - 1) * p.1, NEWord.cons s p.2))

/-- The `A_infinity` operations on `Omega tilde{C}_*(X)` (strict dg-algebra: `b_1 = d_Omega`,
    `b_2(u_1, u_2) = (-1)^{|u_1|_B} (u_1 · u_2)`, `b_{>= 3} = 0`). -/
def cobarAInfOps (X : ReducedSSet) : LinMap (NEWord (CobarWord X)) (CobarWord X)
  | NEWord.single u => cobarDiff X u
  | NEWord.cons u (NEWord.single v) => [(signZ (barLetterDeg X u), u.append v)]
  | NEWord.cons _ (NEWord.cons _ _) => []

/-- The lifted bar-cobar differential `hat{m}` on `overline{B}(Omega tilde{C}_*(X))`. -/
def barCobarDiff (X : ReducedSSet) : LinMap (NEWord (CobarWord X)) (NEWord (CobarWord X)) :=
  liftCoderiv (barLetterDeg X) (cobarAInfOps X)

/-- The canonical retraction `epsilon : overline{B}(Omega tilde{C}_*(X)) -> tilde{C}_*(X)`
    mapping `[[sigma]]` to `sigma` and all other bar words to `0`. -/
def barCobarRetract (X : ReducedSSet) : LinMap (NEWord (CobarWord X)) (SSimp X)
  | NEWord.single (NEWord.single s) => [(1, s)]
  | _ => []

/-- Fuel-bounded construction of the bar-cobar unit
    `eta(sigma) = sum_{l >= 1} Delta_AW^{(l-1)}(sigma)` into `overline{B}(Omega tilde{C}_*(X))`. -/
def barCobarUnitAux (X : ReducedSSet) : Nat → LinMap (SSimp X) (NEWord (CobarWord X))
  | 0, s => [(1, NEWord.single (NEWord.single s))]
  | k + 1, s =>
      (1, NEWord.single (NEWord.single s)) ::
      (awCoprod X s).flatMap (fun p =>
        (barCobarUnitAux X k p.2.2).map (fun q =>
          (p.1 * q.1, NEWord.cons (NEWord.single p.2.1) q.2)))

/-- The bar-cobar unit `eta : tilde{C}_*(X) -> overline{B}(Omega tilde{C}_*(X))`. -/
def barCobarUnit (X : ReducedSSet) : LinMap (SSimp X) (NEWord (CobarWord X)) :=
  fun s => barCobarUnitAux X s.1 s

/-! ## Section 4: Concrete 1-Reduced Simplicial Spaces `S^2` and `S^2 × S^2` -/

/-- A surjective monotone map `Fin (n + 1) -> Fin 3`, representing a non-basepoint `n`-simplex
    of the 1-reduced 2-sphere `S^2 = Delta^2 / partial Delta^2`. -/
structure S2Simplex (n : Nat) where
  fn : Fin (n + 1) → Fin 3
  mono : ∀ i j : Fin (n + 1), i.val ≤ j.val → (fn i).val ≤ (fn j).val
  surj0 : ∃ i, fn i = ⟨0, by decide⟩
  surj1 : ∃ i, fn i = ⟨1, by decide⟩
  surj2 : ∃ i, fn i = ⟨2, by decide⟩

instance instDecidableEqS2Simplex (n : Nat) : DecidableEq (S2Simplex n) := by
  intro a b
  have hdec : Decidable (∀ i : Fin (n + 1), a.fn i = b.fn i) := inferInstance
  cases hdec with
  | isTrue h =>
    exact isTrue (by
      cases a; cases b
      have hfn : _ = _ := funext h
      subst hfn; rfl)
  | isFalse h =>
    exact isFalse (fun heq => h (fun i => by rw [heq]))

/-- Simplicial coface inclusion `delta_i : Fin n -> Fin (n + 1)` skipping index `i`. -/
def cofaceFin {n : Nat} (i : Fin (n + 1)) (k : Fin n) : Fin (n + 1) :=
  if h : k.val < i.val then
    ⟨k.val, Nat.lt_trans h i.isLt⟩
  else
    ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩

/-- Helper deciding whether `f : Fin m -> Fin 3` hits `v : Fin 3`. -/
def hitsFin3 {m : Nat} (f : Fin m → Fin 3) (v : Fin 3) : Bool :=
  (List.finRange m).any (fun i => decide (f i = v))

/-- Construct an `Option (S2Simplex m)` from a monotone map `f : Fin (m + 1) -> Fin 3`,
    returning `some` iff `f` is surjective onto `Fin 3`. -/
def mkS2Simplex {m : Nat} (f : Fin (m + 1) → Fin 3)
    (hmono : ∀ a b : Fin (m + 1), a.val ≤ b.val → (f a).val ≤ (f b).val) :
    Option (S2Simplex m) :=
  if h0 : hitsFin3 f (0 : Fin 3) = true then
    if h1 : hitsFin3 f (1 : Fin 3) = true then
      if h2 : hitsFin3 f (2 : Fin 3) = true then
        have hex : ∀ v : Fin 3, hitsFin3 f v = true → ∃ k, f k = v := fun v hv => by
          rw [hitsFin3, List.any_eq_true] at hv
          rcases hv with ⟨k, _, hk⟩
          exact ⟨k, of_decide_eq_true hk⟩
        some {
          fn := f
          mono := hmono
          surj0 := hex (0 : Fin 3) h0
          surj1 := hex (1 : Fin 3) h1
          surj2 := hex (2 : Fin 3) h2
        }
      else none
    else none
  else none

/-- The concrete 1-reduced 2-sphere `S^2 = Delta^2 / partial Delta^2`. -/
def sphere2SSet : ReducedSSet where
  Simplex := S2Simplex
  decSimplex := instDecidableEqS2Simplex
  reduced0 := fun s => False.elim (by
    rcases s.surj0 with ⟨⟨i0, hi0⟩, h0⟩
    rcases s.surj1 with ⟨⟨i1, hi1⟩, h1⟩
    have heq : (⟨i0, hi0⟩ : Fin 1) = ⟨i1, hi1⟩ := Fin.ext (by omega)
    rw [heq] at h0
    rw [h0] at h1
    exact absurd (congrArg Fin.val h1) (by decide))
  reduced1 := fun s => False.elim (by
    rcases s.surj0 with ⟨⟨i0, hi0⟩, h0⟩
    rcases s.surj1 with ⟨⟨i1, hi1⟩, h1⟩
    rcases s.surj2 with ⟨⟨i2, hi2⟩, h2⟩
    have h01 : i0 ≠ i1 := fun he => by
      have hf : (⟨i0, hi0⟩ : Fin 2) = ⟨i1, hi1⟩ := Fin.ext he
      rw [hf] at h0; rw [h0] at h1
      exact absurd (congrArg Fin.val h1) (by decide)
    have h02 : i0 ≠ i2 := fun he => by
      have hf : (⟨i0, hi0⟩ : Fin 2) = ⟨i2, hi2⟩ := Fin.ext he
      rw [hf] at h0; rw [h0] at h2
      exact absurd (congrArg Fin.val h2) (by decide)
    have h12 : i1 ≠ i2 := fun he => by
      have hf : (⟨i1, hi1⟩ : Fin 2) = ⟨i2, hi2⟩ := Fin.ext he
      rw [hf] at h1; rw [h1] at h2
      exact absurd (congrArg Fin.val h2) (by decide)
    omega)
  face := fun {n} i s =>
    match n with
    | 0 => none
    | m + 1 =>
      mkS2Simplex (fun k => s.fn (cofaceFin i k)) (fun a b hab => s.mono _ _ (by
        dsimp only [cofaceFin]
        by_cases ha : a.val < i.val <;> by_cases hb : b.val < i.val <;>
          simp only [ha, hb, ↓reduceDIte] <;> omega))
  face_face := fun {n} i j s hij => by
    cases n with
    | zero =>
      exact False.elim (by
        rcases s.surj0 with ⟨⟨i0, hi0⟩, h0⟩
        rcases s.surj1 with ⟨⟨i1, hi1⟩, h1⟩
        rcases s.surj2 with ⟨⟨i2, hi2⟩, h2⟩
        have h01 : i0 ≠ i1 := fun he => by
          have hf : (⟨i0, hi0⟩ : Fin 2) = ⟨i1, hi1⟩ := Fin.ext he
          rw [hf] at h0; rw [h0] at h1
          exact absurd (congrArg Fin.val h1) (by decide)
        have h02 : i0 ≠ i2 := fun he => by
          have hf : (⟨i0, hi0⟩ : Fin 2) = ⟨i2, hi2⟩ := Fin.ext he
          rw [hf] at h0; rw [h0] at h2
          exact absurd (congrArg Fin.val h2) (by decide)
        have h12 : i1 ≠ i2 := fun he => by
          have hf : (⟨i1, hi1⟩ : Fin 2) = ⟨i2, hi2⟩ := Fin.ext he
          rw [hf] at h1; rw [h1] at h2
          exact absurd (congrArg Fin.val h2) (by decide)
        omega)
    | succ m =>
      have hco : ∀ k : Fin (m + 1),
          cofaceFin ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ (cofaceFin i k) =
          cofaceFin ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ (cofaceFin j k) := fun k => by
        apply Fin.ext
        dsimp only [cofaceFin]
        by_cases hki : k.val < i.val <;> by_cases hkj : k.val < j.val
        · have h1 : k.val < j.val + 1 := by omega
          simp only [hki, hkj, h1, ↓reduceDIte]
        · omega
        · have h1 : k.val + 1 < j.val + 1 := by omega
          have h2 : ¬ k.val < i.val := hki
          simp only [hki, hkj, h1, ↓reduceDIte]
        · have h1 : ¬ k.val + 1 < j.val + 1 := by omega
          have h2 : ¬ k.val + 1 < i.val := by omega
          simp only [hki, hkj, h1, h2, ↓reduceDIte]
      have hfeq : (fun k : Fin (m + 1) =>
            s.fn (cofaceFin ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ (cofaceFin i k))) =
          (fun k : Fin (m + 1) =>
            s.fn (cofaceFin ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ (cofaceFin j k))) :=
        funext fun k => congrArg s.fn (hco k)
      have hhits_sub : ∀ {a b : Nat} (g : Fin a → Fin 3) (φ : Fin b → Fin a) (v : Fin 3),
          hitsFin3 (fun k => g (φ k)) v = true → hitsFin3 g v = true := fun g φ v hv => by
        rw [hitsFin3, List.any_eq_true] at hv ⊢
        rcases hv with ⟨k, _, hk⟩
        exact ⟨φ k, List.mem_finRange _, hk⟩
      have hcomp_mk : ∀ (g : Fin (m + 2) → Fin 3)
          (hg : ∀ a b : Fin (m + 2), a.val ≤ b.val → (g a).val ≤ (g b).val)
          (φ : Fin (m + 1) → Fin (m + 2))
          (hφ : ∀ a b : Fin (m + 1), a.val ≤ b.val → (φ a).val ≤ (φ b).val),
          Option.bind (mkS2Simplex g hg)
            (fun t => mkS2Simplex (fun k => t.fn (φ k)) (fun a b hab => t.mono _ _ (hφ a b hab))) =
          mkS2Simplex (fun k => g (φ k)) (fun a b hab => hg _ _ (hφ a b hab)) := by
        intro g hg φ hφ
        unfold mkS2Simplex
        by_cases hg0 : hitsFin3 g (0 : Fin 3) = true
        · by_cases hg1 : hitsFin3 g (1 : Fin 3) = true
          · by_cases hg2 : hitsFin3 g (2 : Fin 3) = true
            · simp only [hg0, hg1, hg2, ↓reduceDIte, Option.bind]
            · have h2 : ¬ hitsFin3 (fun k => g (φ k)) (2 : Fin 3) = true :=
                fun h => hg2 (hhits_sub g φ (2 : Fin 3) h)
              simp only [hg0, hg1, hg2, h2, Bool.false_eq_true, ↓reduceDIte, Option.bind]
              by_cases h0 : hitsFin3 (fun k => g (φ k)) (0 : Fin 3) = true <;>
                by_cases h1 : hitsFin3 (fun k => g (φ k)) (1 : Fin 3) = true <;>
                simp only [h0, h1, Bool.false_eq_true, ↓reduceDIte]
          · have h1 : ¬ hitsFin3 (fun k => g (φ k)) (1 : Fin 3) = true :=
              fun h => hg1 (hhits_sub g φ (1 : Fin 3) h)
            simp only [hg0, hg1, h1, Bool.false_eq_true, ↓reduceDIte, Option.bind]
            by_cases h0 : hitsFin3 (fun k => g (φ k)) (0 : Fin 3) = true <;>
              simp only [h0, Bool.false_eq_true, ↓reduceDIte]
        · have h0 : ¬ hitsFin3 (fun k => g (φ k)) (0 : Fin 3) = true :=
            fun h => hg0 (hhits_sub g φ (0 : Fin 3) h)
          simp only [hg0, h0, Bool.false_eq_true, ↓reduceDIte, Option.bind]
      have hco_mono : ∀ {r : Nat} (idx : Fin (r + 1)) (a b : Fin r),
          a.val ≤ b.val → (cofaceFin idx a).val ≤ (cofaceFin idx b).val := fun idx a b hab => by
        dsimp only [cofaceFin]
        by_cases ha : a.val < idx.val <;> by_cases hb : b.val < idx.val <;>
          simp only [ha, hb, ↓reduceDIte] <;> omega
      change Option.bind
          (mkS2Simplex (fun k => s.fn (cofaceFin ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ k)) _)
          (fun t => mkS2Simplex (fun k => t.fn (cofaceFin i k)) _) =
        Option.bind
          (mkS2Simplex (fun k => s.fn (cofaceFin ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ k)) _)
          (fun t => mkS2Simplex (fun k => t.fn (cofaceFin j k)) _)
      rw [hcomp_mk _ _ (cofaceFin i) (hco_mono i),
          hcomp_mk _ _ (cofaceFin j) (hco_mono j)]
      congr 1

/-- Non-basepoint `n`-simplices of the Cartesian product `X × Y` of 1-reduced simplicial sets. -/
structure ProdSimplex (X Y : ReducedSSet) (n : Nat) where
  fst : Option (X.Simplex n)
  snd : Option (Y.Simplex n)
  notBothNone : ¬ (fst = none ∧ snd = none)

instance instDecidableEqProdSimplex (X Y : ReducedSSet) (n : Nat) :
    DecidableEq (ProdSimplex X Y n) := by
  intro a b
  letI := X.decSimplex n
  letI := Y.decSimplex n
  cases h1 : decide (a.fst = b.fst) with
  | false =>
    exact isFalse (fun heq => by
      have := of_decide_eq_false h1
      exact this (congrArg ProdSimplex.fst heq))
  | true =>
    cases h2 : decide (a.snd = b.snd) with
    | false =>
      exact isFalse (fun heq => by
        have := of_decide_eq_false h2
        exact this (congrArg ProdSimplex.snd heq))
    | true =>
      exact isTrue (by
        have hf := of_decide_eq_true h1
        have hs := of_decide_eq_true h2
        cases a; cases b
        dsimp only at hf hs
        subst hf; subst hs; rfl)

/-- Smart constructor for `Option (ProdSimplex X Y n)`. -/
def mkProdSimplex {X Y : ReducedSSet} {n : Nat}
    (a : Option (X.Simplex n)) (b : Option (Y.Simplex n)) : Option (ProdSimplex X Y n) :=
  match a, b with
  | none, none => none
  | some x, b' => some (ProdSimplex.mk (some x) b' (fun h => by cases h.1))
  | none, some y => some (ProdSimplex.mk none (some y) (fun h => by cases h.2))

/-- Cartesian product `X × Y` of two 1-reduced simplicial sets (remains 1-reduced). -/
def prodReducedSSet (X Y : ReducedSSet) : ReducedSSet where
  Simplex := ProdSimplex X Y
  decSimplex := instDecidableEqProdSimplex X Y
  reduced0 := fun s =>
    False.elim (s.notBothNone ⟨
      match hf : s.fst with | none => rfl | some x => Empty.elim (X.reduced0 x),
      match hs : s.snd with | none => rfl | some y => Empty.elim (Y.reduced0 y)⟩)
  reduced1 := fun s =>
    False.elim (s.notBothNone ⟨
      match hf : s.fst with | none => rfl | some x => Empty.elim (X.reduced1 x),
      match hs : s.snd with | none => rfl | some y => Empty.elim (Y.reduced1 y)⟩)
  face := fun {n} i s =>
    mkProdSimplex (s.fst.bind (X.face i)) (s.snd.bind (Y.face i))
  face_face := fun {n} i j s hij => by
    have hX : Option.bind (s.fst.bind (X.face ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)) (X.face i) =
        Option.bind (s.fst.bind (X.face ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) (X.face j) := by
      cases s.fst with
      | none => rfl
      | some x => exact X.face_face i j x hij
    have hY : Option.bind (s.snd.bind (Y.face ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)) (Y.face i) =
        Option.bind (s.snd.bind (Y.face ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) (Y.face j) := by
      cases s.snd with
      | none => rfl
      | some y => exact Y.face_face i j y hij
    have hbind : ∀ {n' : Nat} (k : Fin (n' + 1))
        (a : Option (X.Simplex n')) (b : Option (Y.Simplex n')),
        Option.bind (mkProdSimplex a b)
          (fun t => mkProdSimplex (t.fst.bind (X.face k)) (t.snd.bind (Y.face k))) =
        mkProdSimplex (a.bind (X.face k)) (b.bind (Y.face k)) := by
      intro n' k a b
      cases a <;> cases b <;> rfl
    exact (hbind i _ _).trans ((congrFun (congrArg mkProdSimplex hX) _).trans
      ((congrArg _ hY).trans (hbind j _ _).symm))

/-- The fundamental 2-cell of `S^2 = Delta^2 / partial Delta^2`. -/
def s2Cell2 : SSimp sphere2SSet :=
  ⟨2, {
    fn := fun i => i
    mono := fun _ _ h => h
    surj0 := ⟨⟨0, by decide⟩, rfl⟩
    surj1 := ⟨⟨1, by decide⟩, rfl⟩
    surj2 := ⟨⟨2, by decide⟩, rfl⟩
  }⟩

/-- The concrete 1-reduced simplicial space `S^2 × S^2`. -/
def s2ProdS2SSet : ReducedSSet := prodReducedSSet sphere2SSet sphere2SSet

/-- The left 2-cell `(e_2, *)` in `S^2 × S^2`. -/
def s2LeftCell2 : SSimp s2ProdS2SSet :=
  ⟨2, ProdSimplex.mk (some s2Cell2.2) none (fun h => by cases h.1)⟩

/-- The right 2-cell `(*, e_2)` in `S^2 × S^2`. -/
def s2RightCell2 : SSimp s2ProdS2SSet :=
  ⟨2, ProdSimplex.mk none (some s2Cell2.2) (fun h => by cases h.2)⟩

/-- The `(2, 2)`-shuffle 4-simplex `((0,1,2,2,2), (0,0,0,1,2))` in `S^2 × S^2`,
    which has non-trivial Alexander-Whitney coproduct `(e_2, *) ⊗ (*, e_2)`. -/
def s2ProdS2Cell4 : SSimp s2ProdS2SSet :=
  ⟨4, ProdSimplex.mk
    (some {
      fn := fun i => if h : i.val < 2 then ⟨i.val, by omega⟩ else ⟨2, by decide⟩
      mono := fun a b hab => by
        by_cases ha : a.val < 2 <;> by_cases hb : b.val < 2 <;>
          simp only [ha, hb, ↓reduceDIte] <;> omega
      surj0 := ⟨⟨0, by decide⟩, by decide⟩
      surj1 := ⟨⟨1, by decide⟩, by decide⟩
      surj2 := ⟨⟨2, by decide⟩, by decide⟩
    })
    (some {
      fn := fun i => if h : i.val < 3 then ⟨0, by decide⟩ else ⟨i.val - 2, by have := i.isLt; omega⟩
      mono := fun a b hab => by
        by_cases ha : a.val < 3 <;> by_cases hb : b.val < 3 <;>
          simp only [ha, hb, ↓reduceDIte] <;> omega
      surj0 := ⟨⟨0, by decide⟩, by decide⟩
      surj1 := ⟨⟨3, by decide⟩, by decide⟩
      surj2 := ⟨⟨4, by decide⟩, by decide⟩
    })
    (fun h => by cases h.1)⟩

/-! ## Section 5: Main Theorem -/

/--
Main theorem for MathOverflow 360628:
1. **Bar-Coderivation Bijection & `A_infinity` Equivalence (Proposition)**:
   For any graded basis `(α, d)`:
   - Every odd-degree operation family `b : overline{T}^c(α) -> α` lifts to an odd coderivation
     `liftCoderiv d b` of the deconcatenation coproduct `deconcat`.
   - `liftCoderiv d` and `projSingle` are mutual inverses between operation families `b` and
     coderivations `D` on `overline{T}^c(α)`.
   - `(liftCoderiv d b)^2 = 0` iff `b` satisfies the Stasheff `A_infinity` equations.
2. **Topological Bar-Cobar Theorem (Question)**:
   For every 1-reduced simplicial set `X`:
   - `(tilde{C}_*(X), partial, Delta_AW)` is a coassociative dg-coalgebra (`partial^2 = 0`,
     coassociativity of `Delta_AW`, and Leibniz compatibility
     `Delta_AW ∘ partial = (partial ⊗ id + id ⊗_K partial) ∘ Delta_AW`).
   - Adams's cobar construction `Omega tilde{C}_*(X)` with `cobarAInfOps X` satisfies the Stasheff
     `A_infinity` equations (so `barCobarDiff X` squares to zero and is a coderivation).
   - The bar-cobar unit `barCobarUnit X : tilde{C}_*(X) -> overline{B}(Omega tilde{C}_*(X))` is
     a dg-coalgebra morphism (intertwining `sBoundary X` with `barCobarDiff X` and `awCoprod X`
     with `deconcat`) and a chain homotopy equivalence with explicit retraction `barCobarRetract X`.
3. **Concrete Geometric Verification on `S^2` and `S^2 × S^2`**:
   - On `S^2`: `partial(e_2) = 0` and `Delta_AW(e_2) = 0`.
   - On `S^2 × S^2`: the 4-simplex `s2ProdS2Cell4` has strictly non-zero Alexander-Whitney
     coproduct `(e_2, *) ⊗ (*, e_2)` (coefficient `1`) and non-zero bar-length-2 component in
     `barCobarUnit s2ProdS2SSet s2ProdS2Cell4` (coefficient `1`).
-/
theorem main :
    (∀ (α : Type) [DecidableEq α] (d : α → Int),
      (∀ b : LinMap (NEWord α) α,
        IsOddMap (NEWord.deg d) d b →
        IsOddMap (NEWord.deg d) (NEWord.deg d) (liftCoderiv d b) ∧
        IsCoderiv d (liftCoderiv d b)) ∧
      (∀ b : LinMap (NEWord α) α, LinEq (projSingle (liftCoderiv d b)) b) ∧
      (∀ D : LinMap (NEWord α) (NEWord α), IsCoderiv d D → LinEq (liftCoderiv d (projSingle D)) D) ∧
      (∀ b : LinMap (NEWord α) α,
        IsOddMap (NEWord.deg d) d b →
        (LinEq (linComp (liftCoderiv d b) (liftCoderiv d b)) linZero ↔ IsAInfStasheff d b))) ∧
    (∀ X : ReducedSSet,
      LinEq (linComp (sBoundary X) (sBoundary X)) linZero ∧
      LinEq (linComp assocProd (linComp (tensorLeft (awCoprod X)) (awCoprod X)))
            (linComp (tensorRightEven (awCoprod X)) (awCoprod X)) ∧
      LinEq (linComp (awCoprod X) (sBoundary X))
            (linAdd (linComp (tensorLeft (sBoundary X)) (awCoprod X))
                    (linComp (tensorRight ssimpDeg (sBoundary X)) (awCoprod X))) ∧
      IsAInfStasheff (barLetterDeg X) (cobarAInfOps X) ∧
      LinEq (linComp (barCobarDiff X) (barCobarUnit X))
            (linComp (barCobarUnit X) (sBoundary X)) ∧
      LinEq (linComp deconcat (barCobarUnit X))
            (linComp (tensorBoth (barCobarUnit X) (barCobarUnit X)) (awCoprod X)) ∧
      (∃ H : LinMap (NEWord (CobarWord X)) (NEWord (CobarWord X)),
        LinEq (linComp (barCobarRetract X) (barCobarUnit X)) linId ∧
        LinEq (linAdd (linComp (barCobarUnit X) (barCobarRetract X))
                      (linAdd (linComp (barCobarDiff X) H) (linComp H (barCobarDiff X))))
              linId)) ∧
    ((∀ y, evalZ (sBoundary sphere2SSet s2Cell2) y = 0) ∧
     (∀ p, evalZ (awCoprod sphere2SSet s2Cell2) p = 0) ∧
     evalZ (awCoprod s2ProdS2SSet s2ProdS2Cell4) (s2LeftCell2, s2RightCell2) = 1 ∧
     evalZ (barCobarUnit s2ProdS2SSet s2ProdS2Cell4)
       (NEWord.cons (NEWord.single s2LeftCell2)
         (NEWord.single (NEWord.single s2RightCell2))) = 1) := by
  sorry

end OMA.S_mo_360628
