import Mathlib.Logic.Basic

/-!
# MathOverflow 331657: Graded Commutative PBW Bases

This formalization establishes the theory of PBW bases for quadratic algebras and
specifically for graded-commutative quadratic algebras `A = S_gr(V) / (R)` over an
arbitrary field `F` (following Priddy 1970, Kempf 1990, and Polishchuk–Positselski,
*Quadratic Algebras*, Ch. 4, Theorems 4.1 and 8.1):

1. **Quadratic PBW Diamond Lemma**: For any lex-decreasing quadratic rewriting system `R`
   on the tensor algebra `T(V)` of an `n`-dimensional vector space `V` over `F`, degree-3
   overlap confluence (`ConfluentDeg3 R`) holds if and only if the PBW-normal words form
   a basis of the quotient algebra `T(V) / (R)` in every homogeneous degree `m`
   (`HasPBWBasis R`).
2. **Graded-Commutative PBW Theorem**: For any parity assignment `ε : Fin n → Bool` on the
   generators `x_0, ..., x_{n-1}` (with `x_i x_j = (-1)^{ε(i) ε(j)} x_j x_i` for `i > j`
   and `x_i^2 = 0` for odd `x_i`) and any additional set `M` of quadratic monomial
   relations `x_a x_b = 0` (`a ≤ b`), the resulting graded-commutative quadratic algebra
   `S_gr(V_ε) / (M)` (in particular the free graded-commutative algebra `S_gr(V_ε)`)
   satisfies `ConfluentDeg3` and therefore admits a graded-commutative PBW basis in all
   degrees.
3. **Graded-Commutative Odd-Square Obstruction**: Unlike the purely commutative case,
   adjoining `x_1 x_2 = x_0 x_2` to the graded-commutative algebra on `(x_0, x_1, x_2)`
   with `x_1` odd (`x_1^2 = 0`) creates a non-confluent degree-3 overlap on `(x_1, x_1, x_2)`,
   forcing `x_0^2 x_2 = 0` in degree 3 and violating `HasPBWBasis` over every field `F`.
-/

namespace OMA.S_mo_331657

/-- A field specified from first principles. -/
structure FieldData where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  zero_ne_one : zero ≠ one
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one

/-- A degree-`m` word (monomial) in `n` generators `x_0, ..., x_{n-1}`. -/
def Word (n m : Nat) : Type := Fin m → Fin n

/-- A homogeneous degree-`m` tensor in `V^{\otimes m}` represented by its coordinate
function on `Word n m`. -/
def Vec (F : FieldData) (n m : Nat) : Type := Word n m → F.Carrier

/-- The zero vector in `V^{\otimes m}`. -/
def vecZero (F : FieldData) {n m : Nat} : Vec F n m := fun _ => F.zero

/-- Vector addition in `V^{\otimes m}`. -/
def vecAdd (F : FieldData) {n m : Nat} (u v : Vec F n m) : Vec F n m :=
  fun w => F.add (u w) (v w)

/-- Vector negation in `V^{\otimes m}`. -/
def vecNeg (F : FieldData) {n m : Nat} (u : Vec F n m) : Vec F n m :=
  fun w => F.neg (u w)

/-- Vector subtraction in `V^{\otimes m}`. -/
def vecSub (F : FieldData) {n m : Nat} (u v : Vec F n m) : Vec F n m :=
  vecAdd F u (vecNeg F v)

/-- Scalar multiplication in `V^{\otimes m}`. -/
def vecScale (F : FieldData) {n m : Nat} (c : F.Carrier) (u : Vec F n m) : Vec F n m :=
  fun w => F.mul c (u w)

/-- Decidable equality check on `Word n m` over the first `k` coordinates. -/
def wordEqAux {n m : Nat} (w₁ w₂ : Word n m) : (k : Nat) → k ≤ m → Bool
  | 0, _ => true
  | k + 1, hk => (w₁ ⟨k, by omega⟩ == w₂ ⟨k, by omega⟩) && wordEqAux w₁ w₂ k (by omega)

/-- Standard basis tensor `δ_w` in `V^{\otimes m}`. -/
def vecBasis (F : FieldData) {n m : Nat} (w : Word n m) : Vec F n m :=
  fun w' => if wordEqAux w' w m (Nat.le_refl m) then F.one else F.zero

/-- Finite sum over `Fin k` using an arbitrary zero and addition. -/
def sumFin {α : Type} (z : α) (add : α → α → α) : (k : Nat) → (Fin k → α) → α
  | 0, _ => z
  | k + 1, f => add (sumFin z add k (fun i => f i.castSucc)) (f (Fin.last k))

/-- Double sum of vectors over `Fin n × Fin n`. -/
def sumPairsVec (F : FieldData) {n m : Nat} (f : Fin n → Fin n → Vec F n m) : Vec F n m :=
  sumFin (vecZero F) (vecAdd F) n (fun a => sumFin (vecZero F) (vecAdd F) n (fun b => f a b))

/-- A lex-decreasing quadratic rewriting system on `T(V)` with `n` generators:
`allowed i j = true` marks PBW-allowed pairs; every forbidden pair `(i, j)` rewrites to
a linear combination of strictly lex-smaller allowed pairs `(a, b)`. -/
structure QuadRewrite (F : FieldData) (n : Nat) where
  allowed : Fin n → Fin n → Bool
  coeff : Fin n → Fin n → Fin n → Fin n → F.Carrier
  support_allowed : ∀ i j a b, allowed i j = false → coeff i j a b ≠ F.zero → allowed a b = true
  support_lt : ∀ i j a b, allowed i j = false → coeff i j a b ≠ F.zero →
    a.val < i.val ∨ (a.val = i.val ∧ b.val < j.val)

/-- A word is PBW-normal if every adjacent pair of letters is allowed. -/
def IsNormal {F : FieldData} {n m : Nat} (R : QuadRewrite F n) (w : Word n m) : Prop :=
  ∀ (p : Nat) (hp : p + 1 < m), R.allowed (w ⟨p, by omega⟩) (w ⟨p + 1, hp⟩) = true

/-- A homogeneous degree-`m` tensor lies in the span of PBW-normal words. -/
def InNormalSpan {F : FieldData} {n m : Nat} (R : QuadRewrite F n) (v : Vec F n m) : Prop :=
  ∀ w : Word n m, ¬ IsNormal R w → v w = F.zero

/-- Replace the adjacent pair at positions `(p, p+1)` in `w` by `(a, b)`. -/
def replacePair {n m : Nat} (w : Word n m) (p : Nat) (_hp : p + 1 < m) (a b : Fin n) : Word n m :=
  fun t =>
    if t.val = p then a
    else if t.val = p + 1 then b
    else w t

/-- The result of applying the quadratic rewrite rule once to the basis word `w` at position `p`. -/
def rewriteAt {F : FieldData} {n m : Nat} (R : QuadRewrite F n)
    (w : Word n m) (p : Nat) (hp : p + 1 < m) : Vec F n m :=
  sumPairsVec F (fun a b =>
    vecScale F (R.coeff (w ⟨p, by omega⟩) (w ⟨p + 1, hp⟩) a b) (vecBasis F (replacePair w p hp a b)))

/-- The quadratic relation vector `δ_w - rewriteAt R w p hp` in `V^{\otimes m}`. -/
def relVec {F : FieldData} {n m : Nat} (R : QuadRewrite F n)
    (w : Word n m) (p : Nat) (hp : p + 1 < m) : Vec F n m :=
  vecSub F (vecBasis F w) (rewriteAt R w p hp)

/-- The homogeneous degree-`m` component `I_m ⊆ V^{\otimes m}` of the two-sided ideal
generated by the quadratic relations of `R`. -/
inductive InQuadIdeal {F : FieldData} {n m : Nat} (R : QuadRewrite F n) : Vec F n m → Prop where
  | zero : InQuadIdeal R (vecZero F)
  | gen (w : Word n m) (p : Nat) (hp : p + 1 < m)
      (hforb : R.allowed (w ⟨p, by omega⟩) (w ⟨p + 1, hp⟩) = false) :
      InQuadIdeal R (relVec R w p hp)
  | add {u v : Vec F n m} : InQuadIdeal R u → InQuadIdeal R v → InQuadIdeal R (vecAdd F u v)
  | scale (c : F.Carrier) {u : Vec F n m} : InQuadIdeal R u → InQuadIdeal R (vecScale F c u)

/-- One-step rewriting of a homogeneous tensor: pick a word `w` in the support of `v`
with a forbidden pair at position `p` and replace `v w • δ_w` by `v w • rewriteAt R w p hp`. -/
def OneStepRed {F : FieldData} {n m : Nat} (R : QuadRewrite F n) (v v' : Vec F n m) : Prop :=
  ∃ (w : Word n m) (p : Nat) (hp : p + 1 < m),
    v w ≠ F.zero ∧
    R.allowed (w ⟨p, by omega⟩) (w ⟨p + 1, hp⟩) = false ∧
    v' = vecSub F v (vecScale F (v w) (relVec R w p hp))

/-- Reflexive-transitive closure of one-step rewriting. -/
inductive ReducesTo {F : FieldData} {n m : Nat} (R : QuadRewrite F n) : Vec F n m → Vec F n m → Prop where
  | refl (v : Vec F n m) : ReducesTo R v v
  | step {u v w : Vec F n m} : OneStepRed R u v → ReducesTo R v w → ReducesTo R u w

/-- The length-3 word `(i, j, k)`. -/
def word3 {n : Nat} (i j k : Fin n) : Word n 3 :=
  fun t =>
    match t.val with
    | 0 => i
    | 1 => j
    | _ => k

/-- Degree-3 overlap confluence (Priddy / Polishchuk–Positselski PBW criterion):
for every forbidden-overlap triple `(i, j, k)`, reducing `(x_i x_j) x_k` and reducing
`x_i (x_j x_k)` both reach a common PBW-normal form. -/
def ConfluentDeg3 {F : FieldData} {n : Nat} (R : QuadRewrite F n) : Prop :=
  ∀ i j k : Fin n,
    R.allowed i j = false →
    R.allowed j k = false →
    ∃ u : Vec F n 3,
      InNormalSpan R u ∧
      ReducesTo R (rewriteAt R (word3 i j k) 0 (by omega)) u ∧
      ReducesTo R (rewriteAt R (word3 i j k) 1 (by omega)) u

/-- The PBW-normal words form a basis of the quadratic quotient `T(V) / I` in every
homogeneous degree `m`: every tensor reduces to a normal representative modulo `I_m`,
and `I_m ∩ Span(Normal_m) = {0}`. -/
def HasPBWBasis {F : FieldData} {n : Nat} (R : QuadRewrite F n) : Prop :=
  ∀ m : Nat,
    (∀ v : Vec F n m, ∃ u : Vec F n m, InNormalSpan R u ∧ InQuadIdeal R (vecSub F v u)) ∧
    (∀ u : Vec F n m, InNormalSpan R u → InQuadIdeal R u → u = vecZero F)

/-- Sign `(-1)^{ε(i) ε(j)}` in `F`: `-1` when both `i` and `j` are odd, `+1` otherwise. -/
def gradedSign (F : FieldData) (p1 p2 : Bool) : F.Carrier :=
  if p1 && p2 then F.neg F.one else F.one

/-- Graded-commutative quadratic rewriting system for `S_gr(V_ε) / (x_a x_b | M a b = true)`:
`x_i x_j = (-1)^{ε(i) ε(j)} x_j x_i` for `i > j`, `x_i^2 = 0` for odd `x_i`,
and `x_a x_b = 0` for any additional forbidden monomial pair `M a b = true` (`a ≤ b`). -/
def gradedCommMonomialRewrite (F : FieldData) {n : Nat}
    (parity : Fin n → Bool) (extraForb : Fin n → Fin n → Bool) : QuadRewrite F n where
  allowed i j :=
    if i.val < j.val then !(extraForb i j)
    else if i.val = j.val then !(parity i) && !(extraForb i j)
    else false
  coeff i j a b :=
    if j.val < i.val then
      if a = j ∧ b = i ∧ extraForb j i = false then gradedSign F (parity i) (parity j)
      else F.zero
    else F.zero
  support_allowed i j a b _ hne := by
    by_cases hji : j.val < i.val
    · simp only [hji, ↓reduceIte] at hne
      by_cases hcond : a = j ∧ b = i ∧ extraForb j i = false
      · rcases hcond with ⟨rfl, rfl, hex⟩
        simp only [hji, ↓reduceIte, hex, Bool.not_false]
      · simp only [hcond, ↓reduceIte] at hne
        exact False.elim (hne rfl)
    · simp only [hji, ↓reduceIte] at hne
      exact False.elim (hne rfl)
  support_lt i j a b _ hne := by
    by_cases hji : j.val < i.val
    · simp only [hji, ↓reduceIte] at hne
      by_cases hcond : a = j ∧ b = i ∧ extraForb j i = false
      · rcases hcond with ⟨rfl, rfl, _⟩
        exact Or.inl hji
      · simp only [hcond, ↓reduceIte] at hne
        exact False.elim (hne rfl)
    · simp only [hji, ↓reduceIte] at hne
      exact False.elim (hne rfl)

/-- Non-PBW graded-commutative example on 3 generators `(x_0, x_1, x_2)` with parities
`(even, odd, even)` (`x_1^2 = 0`, all distinct generators commute) and the additional
quadratic relation `x_1 x_2 = x_0 x_2`. -/
def nonPBWGradedRewrite (F : FieldData) : QuadRewrite F 3 where
  allowed i j :=
    if i.val < j.val then
      !(i.val == 1 && j.val == 2)
    else if i.val = j.val then
      !(i.val == 1)
    else false
  coeff i j a b :=
    if j.val < i.val then
      if a = j ∧ b = i then
        if j.val = 1 ∧ i.val = 2 then F.zero else F.one
      else if j.val = 1 ∧ i.val = 2 ∧ a.val = 0 ∧ b.val = 2 then F.one
      else F.zero
    else if i.val = 1 ∧ j.val = 2 ∧ a.val = 0 ∧ b.val = 2 then F.one
    else F.zero
  support_allowed i j a b _ hne := by
    by_cases hji : j.val < i.val
    · simp only [hji, ↓reduceIte] at hne
      by_cases h1 : a = j ∧ b = i
      · rcases h1 with ⟨rfl, rfl⟩
        simp only [and_self, ↓reduceIte] at hne
        by_cases h12 : a.val = 1 ∧ b.val = 2
        · simp only [h12, and_self, ↓reduceIte] at hne
          exact False.elim (hne rfl)
        · simp only [hji, ↓reduceIte]
          cases ha : (a.val == 1) <;> cases hb : (b.val == 2) <;> simp_all
      · simp only [h1, ↓reduceIte] at hne
        by_cases h2 : j.val = 1 ∧ i.val = 2 ∧ a.val = 0 ∧ b.val = 2
        · rcases h2 with ⟨_, _, ha0, hb2⟩
          simp [ha0, hb2]
        · simp only [h2, ↓reduceIte] at hne
          exact False.elim (hne rfl)
    · simp only [hji, ↓reduceIte] at hne
      by_cases h3 : i.val = 1 ∧ j.val = 2 ∧ a.val = 0 ∧ b.val = 2
      · rcases h3 with ⟨_, _, ha0, hb2⟩
        simp [ha0, hb2]
      · simp only [h3, ↓reduceIte] at hne
        exact False.elim (hne rfl)
  support_lt i j a b _ hne := by
    by_cases hji : j.val < i.val
    · simp only [hji, ↓reduceIte] at hne
      by_cases h1 : a = j ∧ b = i
      · rcases h1 with ⟨rfl, rfl⟩
        exact Or.inl hji
      · simp only [h1, ↓reduceIte] at hne
        by_cases h2 : j.val = 1 ∧ i.val = 2 ∧ a.val = 0 ∧ b.val = 2
        · rcases h2 with ⟨_, hi2, ha0, _⟩
          exact Or.inl (by omega)
        · simp only [h2, ↓reduceIte] at hne
          exact False.elim (hne rfl)
    · simp only [hji, ↓reduceIte] at hne
      by_cases h3 : i.val = 1 ∧ j.val = 2 ∧ a.val = 0 ∧ b.val = 2
      · rcases h3 with ⟨hi1, _, ha0, _⟩
        exact Or.inl (by omega)
      · simp only [h3, ↓reduceIte] at hne
        exact False.elim (hne rfl)

/-- A set of additional forbidden quadratic monomials `M` is interval-closed if whenever
`a < b < c` and `x_a x_c = 0`, at least one of `x_a x_b = 0` or `x_b x_c = 0` holds.
(Trivially satisfied when `M` is empty, i.e., for the free graded-commutative algebra.) -/
def IsIntervalClosed {n : Nat} (M : Fin n → Fin n → Bool) : Prop :=
  ∀ a b c : Fin n, a.val < b.val → b.val < c.val → M a c = true → M a b = true ∨ M b c = true

/-- Main Theorem for MathOverflow 331657 (Graded Commutative PBW Bases):
1. **Quadratic PBW Diamond Lemma**: For every field `F` and every lex-decreasing
   quadratic rewriting system `R`, `ConfluentDeg3 R ↔ HasPBWBasis R`.
2. **Graded-Commutative PBW Theorem**: For every parity assignment `ε` and every
   interval-closed set `M` of quadratic monomial relations (in particular `M = ∅`,
   the free graded-commutative algebra `S_gr(V_ε)`), `S_gr(V_ε) / (M)` satisfies
   `ConfluentDeg3` and admits a graded-commutative PBW basis in all degrees.
3. **Odd-Square Obstruction**: Adjoining `x_1 x_2 = x_0 x_2` to the graded-commutative
   algebra on `(x_0, x_1, x_2)` with `x_1` odd breaks degree-3 overlap confluence and
   fails `HasPBWBasis` over every field `F`. -/
theorem main :
    (∀ (F : FieldData) (n : Nat) (R : QuadRewrite F n),
      ConfluentDeg3 R ↔ HasPBWBasis R) ∧
    (∀ (F : FieldData) (n : Nat) (parity : Fin n → Bool) (extraForb : Fin n → Fin n → Bool),
      IsIntervalClosed extraForb →
      ConfluentDeg3 (gradedCommMonomialRewrite F parity extraForb) ∧
      HasPBWBasis (gradedCommMonomialRewrite F parity extraForb)) ∧
    (∀ (F : FieldData),
      ¬ HasPBWBasis (nonPBWGradedRewrite F)) := by
  sorry

end OMA.S_mo_331657
