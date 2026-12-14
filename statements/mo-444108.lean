import Mathlib.Logic.Equiv.Defs

/-!
# Convolution algebra of a simplicial set (MathOverflow #444108)

Given a finite 2-truncated simplicial set `X = (X_1, X_2, d_0, d_1, d_2)`, the push-pull
convolution of two functions `f, g : X_1 → Int` is defined by
`(f ⋆ g)(x) = ∑_{Δ ∈ X_2, d_1(Δ) = x} f(d_0(Δ)) * g(d_2(Δ))`.

We establish:
1. Bilinearity of `⋆` and the exact delta-basis multiplicity formula `(δ_a ⋆ δ_b)(x) = mult X a b x`.
2. Exact 2-Segal associativity criterion: `⋆` is associative if and only if for all `a, b, c, x`,
   `∑_u mult X a b u * mult X u c x = ∑_v mult X a v x * mult X b c v`.
3. Left-multiplication endomorphism representation `L_f(g) = f ⋆ g`: `L_f` is always linear in
   both `f` and `g`, and `L_{f ⋆ g} = L_f ∘ L_g` for all `f, g` if and only if `⋆` is associative.
4. Finite category / groupoid nerves: for any finite category `C`, the nerve 2-skeleton
   `nerveSimp2 C` yields an associative and unital convolution algebra (recovering the groupoid
   convolution algebra).
5. Concrete non-degenerate positive (`Z/2Z` groupoid nerve) and negative (2-simplex non-associative
   simplicial skeleton) witnesses.
-/

namespace OMA.S_mo_444108

/-- Kronecker delta on `Fin n` valued in `Int`. -/
def delta {n : Nat} (a x : Fin n) : Int :=
  if a = x then 1 else 0

/-- Finite sum of `Int`-valued functions on `Fin n`. -/
def finSum : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => finSum (fun i : Fin n => f i.castSucc) + f (Fin.last n)

/-- A finite 2-truncated simplicial set (1-simplices, 2-simplices, and face maps `d0, d1, d2`). -/
structure Simp2 where
  n1 : Nat
  n2 : Nat
  d0 : Fin n2 → Fin n1
  d1 : Fin n2 → Fin n1
  d2 : Fin n2 → Fin n1

/-- Push-pull convolution `(f ⋆ g)(x) = ∑_{Δ : d1(Δ) = x} f(d0(Δ)) * g(d2(Δ))`. -/
def conv (X : Simp2) (f g : Fin X.n1 → Int) (x : Fin X.n1) : Int :=
  finSum (fun t : Fin X.n2 => delta (X.d1 t) x * (f (X.d0 t) * g (X.d2 t)))

/-- Number of 2-simplices `Δ` with `d0(Δ) = a`, `d2(Δ) = b`, `d1(Δ) = x`. -/
def mult (X : Simp2) (a b x : Fin X.n1) : Int :=
  finSum (fun t : Fin X.n2 => delta (X.d1 t) x * (delta a (X.d0 t) * delta b (X.d2 t)))

/-- Pointwise addition of functions `Fin n → Int`. -/
def fnAdd {n : Nat} (f g : Fin n → Int) : Fin n → Int :=
  fun x => f x + g x

/-- Pointwise scalar multiplication of functions `Fin n → Int`. -/
def fnSmul {n : Nat} (c : Int) (f : Fin n → Int) : Fin n → Int :=
  fun x => c * f x

/-- Left-multiplication endomorphism `L_f(g) = f ⋆ g`. -/
def leftMul (X : Simp2) (f : Fin X.n1 → Int) : (Fin X.n1 → Int) → (Fin X.n1 → Int) :=
  fun g => conv X f g

/-- The 2-Segal / simplicial associativity condition on composition multiplicities. -/
def IsTwoSegalCount (X : Simp2) : Prop :=
  ∀ a b c x : Fin X.n1,
    finSum (fun u : Fin X.n1 => mult X a b u * mult X u c x) =
    finSum (fun v : Fin X.n1 => mult X a v x * mult X b c v)

/-- A finite groupoid (or group) with `n` morphisms, here specialized to a finite monoid
(1-object finite category) whose nerve is a finite `Simp2`. -/
structure FinMonoid where
  n : Nat
  e : Fin n
  mul : Fin n → Fin n → Fin n
  mul_assoc : ∀ a b c : Fin n, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : Fin n, mul e a = a
  mul_one : ∀ a : Fin n, mul a e = a

/-- Encode a pair `(a, b) : Fin n × Fin n` as `Fin (n * n)`. -/
def pairToFin {n : Nat} (a b : Fin n) : Fin (n * n) :=
  ⟨a.val * n + b.val, by
    have ha : a.val + 1 ≤ n := a.isLt
    have hb : b.val < n := b.isLt
    have h1 : a.val * n + b.val < a.val * n + n := Nat.add_lt_add_left hb (a.val * n)
    have h2 : a.val * n + n = (a.val + 1) * n := (Nat.succ_mul a.val n).symm
    have h3 : (a.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n ha
    exact Nat.lt_of_lt_of_le (h2 ▸ h1) h3⟩

/-- Decode `t : Fin (n * n)` to its first coordinate `t / n : Fin n`. -/
def finFst {n : Nat} (t : Fin (n * n)) : Fin n :=
  ⟨t.val / n, by
    cases n with
    | zero => exact False.elim (Nat.not_lt_zero _ t.isLt)
    | succ m => exact Nat.div_lt_of_lt_mul t.isLt⟩

/-- Decode `t : Fin (n * n)` to its second coordinate `t % n : Fin n`. -/
def finSnd {n : Nat} (t : Fin (n * n)) : Fin n :=
  ⟨t.val % n, by
    cases n with
    | zero => exact False.elim (Nat.not_lt_zero _ t.isLt)
    | succ m => exact Nat.mod_lt t.val (Nat.succ_pos m)⟩

/-- The nerve 2-skeleton of a finite monoid (1-object finite category / groupoid). -/
def nerveSimp2 (M : FinMonoid) : Simp2 where
  n1 := M.n
  n2 := M.n * M.n
  d0 := finFst
  d2 := finSnd
  d1 := fun t => M.mul (finFst t) (finSnd t)

/-- Positive witness: the cyclic group `Z/2Z` as a finite monoid (1-object groupoid). -/
def z2Monoid : FinMonoid where
  n := 2
  e := ⟨0, by decide⟩
  mul := fun a b =>
    match a.val, b.val with
    | 0, 0 => ⟨0, by decide⟩
    | 0, 1 => ⟨1, by decide⟩
    | 1, 0 => ⟨1, by decide⟩
    | _, _ => ⟨0, by decide⟩
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide

/-- Negative witness: a finite 2-truncated simplicial set with 3 edges and 2 triangles
whose convolution product is non-associative. -/
def nonAssocSimp2 : Simp2 where
  n1 := 3
  n2 := 2
  d0 := fun t => match t.val with | 0 => ⟨0, by decide⟩ | _ => ⟨1, by decide⟩
  d2 := fun _ => ⟨0, by decide⟩
  d1 := fun t => match t.val with | 0 => ⟨1, by decide⟩ | _ => ⟨2, by decide⟩

/-- Main theorem for MathOverflow #444108:
1. Bilinearity and exact delta-basis multiplicity formula for simplicial convolution `⋆`.
2. Exact 2-Segal iff characterization of associativity of `⋆`.
3. Left-multiplication endomorphism representation: `L_{f ⋆ g} = L_f ∘ L_g` iff `⋆` is associative.
4. Nerve of any finite monoid / 1-object groupoid gives an associative unital convolution algebra.
5. Concrete positive (`z2Monoid` nerve) and negative (`nonAssocSimp2`) witnesses. -/
theorem main :
    (∀ (X : Simp2) (f1 f2 g1 g2 : Fin X.n1 → Int) (c : Int),
      conv X (fnAdd f1 f2) g1 = fnAdd (conv X f1 g1) (conv X f2 g1) ∧
      conv X f1 (fnAdd g1 g2) = fnAdd (conv X f1 g1) (conv X f1 g2) ∧
      conv X (fnSmul c f1) g1 = fnSmul c (conv X f1 g1) ∧
      conv X f1 (fnSmul c g1) = fnSmul c (conv X f1 g1) ∧
      ∀ a b x : Fin X.n1, conv X (delta a) (delta b) x = mult X a b x) ∧
    (∀ (X : Simp2),
      (∀ f g h : Fin X.n1 → Int, conv X (conv X f g) h = conv X f (conv X g h)) ↔
      IsTwoSegalCount X) ∧
    (∀ (X : Simp2),
      (∀ f g : Fin X.n1 → Int, leftMul X (conv X f g) = fun h => leftMul X f (leftMul X g h)) ↔
      (∀ f g h : Fin X.n1 → Int, conv X (conv X f g) h = conv X f (conv X g h))) ∧
    (∀ (M : FinMonoid),
      (∀ f g h : Fin (nerveSimp2 M).n1 → Int,
        conv (nerveSimp2 M) (conv (nerveSimp2 M) f g) h =
        conv (nerveSimp2 M) f (conv (nerveSimp2 M) g h)) ∧
      (∀ f : Fin (nerveSimp2 M).n1 → Int,
        conv (nerveSimp2 M) (delta M.e) f = f ∧
        conv (nerveSimp2 M) f (delta M.e) = f)) ∧
    ((conv (nerveSimp2 z2Monoid) (delta ⟨1, by decide⟩) (delta ⟨1, by decide⟩) ⟨0, by decide⟩ = 1 ∧
      conv (nerveSimp2 z2Monoid) (delta ⟨1, by decide⟩) (delta ⟨1, by decide⟩) ⟨1, by decide⟩ = 0) ∧
     (¬ (∀ f g h : Fin nonAssocSimp2.n1 → Int,
          conv nonAssocSimp2 (conv nonAssocSimp2 f g) h =
          conv nonAssocSimp2 f (conv nonAssocSimp2 g h)) ∧
      ¬ (∀ f g : Fin nonAssocSimp2.n1 → Int,
          leftMul nonAssocSimp2 (conv nonAssocSimp2 f g) =
          fun h => leftMul nonAssocSimp2 f (leftMul nonAssocSimp2 g h)))) := by
  sorry

end OMA.S_mo_444108
