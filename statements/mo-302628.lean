import Mathlib.Init

namespace OMA.S_mo_302628

/-- An abelian group equipped with an involutive automorphism `conj` and a `conj`-fixed element
`negOne` of order dividing 2, modelling `W_ℂ = ℂˣ` with complex conjugation and `-1`. -/
structure ConjAbGrp (G : Type) where
  one : G
  mul : G → G → G
  inv : G → G
  conj : G → G
  negOne : G
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_comm : ∀ a b, mul a b = mul b a
  inv_mul : ∀ a, mul (inv a) a = one
  conj_mul : ∀ a b, conj (mul a b) = mul (conj a) (conj b)
  conj_invol : ∀ a, conj (conj a) = a
  conj_negOne : conj negOne = negOne
  negOne_sq : mul negOne negOne = one

/-- Elements of the real Weil group `W_ℝ = G ⊔ j · G`: `(false, z)` represents `z ∈ G` and
`(true, z)` represents `j · z`. -/
abbrev WeilElem (G : Type) := Bool × G

/-- Identity element of `W_ℝ`. -/
def weilOne {G : Type} (cg : ConjAbGrp G) : WeilElem G :=
  (false, cg.one)

/-- The canonical element `j ∈ W_ℝ` satisfying `j² = -1` and `j z j⁻¹ = conj z`. -/
def weilJ {G : Type} (cg : ConjAbGrp G) : WeilElem G :=
  (true, cg.one)

/-- Inclusion `W_ℂ ↪ W_ℝ` (whose restriction on representations defines archimedean base change
`BC_{ℂ/ℝ}`). -/
def weilIncl {G : Type} (z : G) : WeilElem G :=
  (false, z)

/-- Group multiplication in `W_ℝ = G ⊔ j · G` with `z · j = j · conj z` and `j² = negOne`. -/
def weilMul {G : Type} (cg : ConjAbGrp G) : WeilElem G → WeilElem G → WeilElem G
  | (false, a), (false, b) => (false, cg.mul a b)
  | (false, a), (true, b) => (true, cg.mul (cg.conj a) b)
  | (true, a), (false, b) => (true, cg.mul a b)
  | (true, a), (true, b) => (false, cg.mul cg.negOne (cg.mul (cg.conj a) b))

/-- Group inverse in `W_ℝ`. -/
def weilInv {G : Type} (cg : ConjAbGrp G) : WeilElem G → WeilElem G
  | (false, a) => (false, cg.inv a)
  | (true, a) => (true, cg.mul cg.negOne (cg.conj (cg.inv a)))

/-- Gaussian integers `ℤ[i]` represented as pairs `(re, im)`. -/
abbrev GaussInt := Int × Int

/-- Zero in `ℤ[i]`. -/
def gZero : GaussInt := (0, 0)

/-- One in `ℤ[i]`. -/
def gOne : GaussInt := (1, 0)

/-- Negation in `ℤ[i]`. -/
def gNeg (a : GaussInt) : GaussInt := (-a.1, -a.2)

/-- Addition in `ℤ[i]`. -/
def gAdd (a b : GaussInt) : GaussInt := (a.1 + b.1, a.2 + b.2)

/-- Multiplication in `ℤ[i]`. -/
def gMul (a b : GaussInt) : GaussInt :=
  (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)

/-- `2 × 2` matrices over `ℤ[i]`. -/
structure Mat2G where
  a : GaussInt
  b : GaussInt
  c : GaussInt
  d : GaussInt

/-- `2 × 2` identity matrix over `ℤ[i]`. -/
def matId : Mat2G := ⟨gOne, gZero, gZero, gOne⟩

/-- `2 × 2` matrix multiplication over `ℤ[i]`. -/
def matMul (M N : Mat2G) : Mat2G :=
  ⟨gAdd (gMul M.a N.a) (gMul M.b N.c), gAdd (gMul M.a N.b) (gMul M.b N.d),
   gAdd (gMul M.c N.a) (gMul M.d N.c), gAdd (gMul M.c N.b) (gMul M.d N.d)⟩

/-- Scalar multiplication of a `2 × 2` matrix over `ℤ[i]`. -/
def matScale (s : GaussInt) (M : Mat2G) : Mat2G :=
  ⟨gMul s M.a, gMul s M.b, gMul s M.c, gMul s M.d⟩

/-- Action of a `2 × 2` matrix on a column vector in `ℤ[i]²`. -/
def matApply (M : Mat2G) (v : GaussInt × GaussInt) : GaussInt × GaussInt :=
  (gAdd (gMul M.a v.1) (gMul M.b v.2), gAdd (gMul M.c v.1) (gMul M.d v.2))

/-- A `1`-dimensional character of `W_ℂ` valued in `ℤ[i]`. -/
def IsWCChar {G : Type} (cg : ConjAbGrp G) (χ : G → GaussInt) : Prop :=
  χ cg.one = gOne ∧ ∀ x y, χ (cg.mul x y) = gMul (χ x) (χ y)

/-- Conjugate character `χ^σ(z) = χ(conj z)` of `W_ℂ`. -/
def conjChar {G : Type} (cg : ConjAbGrp G) (χ : G → GaussInt) : G → GaussInt :=
  fun z => χ (cg.conj z)

/-- A `1`-dimensional character of `W_ℝ` valued in `ℤ[i]`. -/
def IsWRChar {G : Type} (cg : ConjAbGrp G) (ψ : WeilElem G → GaussInt) : Prop :=
  ψ (weilOne cg) = gOne ∧ ∀ u v, ψ (weilMul cg u v) = gMul (ψ u) (ψ v)

/-- The quadratic sign character `sgn : W_ℝ → {±1}` trivial on `W_ℂ` and `-1` on `j · W_ℂ`. -/
def weilSgn {G : Type} : WeilElem G → GaussInt
  | (false, _) => gOne
  | (true, _) => gNeg gOne

/-- Explicit `2`-dimensional induced Weil representation `Ind_{W_ℂ}^{W_ℝ}(χ) : W_ℝ → GL₂(ℤ[i])`,
parametrizing `GL₂(ℝ)` discrete series L-parameters. -/
def indRep {G : Type} (cg : ConjAbGrp G) (χ : G → GaussInt) : WeilElem G → Mat2G
  | (false, z) => ⟨χ z, gZero, gZero, χ (cg.conj z)⟩
  | (true, z) => ⟨gZero, gMul (χ cg.negOne) (χ (cg.conj z)), χ z, gZero⟩

/-- The cyclic `4`-element subgroup `{1, i, -1, -i} ⊂ ℂˣ` with complex conjugation `k ↦ -k mod 4`. -/
def unit4Grp : ConjAbGrp (Fin 4) where
  one := ⟨0, by decide⟩
  mul a b := ⟨(a.val + b.val) % 4, Nat.mod_lt _ (by decide)⟩
  inv a := ⟨(4 - a.val) % 4, Nat.mod_lt _ (by decide)⟩
  conj a := ⟨(4 - a.val) % 4, Nat.mod_lt _ (by decide)⟩
  negOne := ⟨2, by decide⟩
  mul_assoc a b c := Fin.ext (by show ((a.val + b.val) % 4 + c.val) % 4 = (a.val + (b.val + c.val) % 4) % 4; omega)
  one_mul a := Fin.ext (by show (0 + a.val) % 4 = a.val; omega)
  mul_comm a b := Fin.ext (by show (a.val + b.val) % 4 = (b.val + a.val) % 4; omega)
  inv_mul a := Fin.ext (by show ((4 - a.val) % 4 + a.val) % 4 = 0; omega)
  conj_mul a b := Fin.ext (by show (4 - (a.val + b.val) % 4) % 4 = ((4 - a.val) % 4 + (4 - b.val) % 4) % 4; omega)
  conj_invol a := Fin.ext (by show (4 - (4 - a.val) % 4) % 4 = a.val; omega)
  conj_negOne := rfl
  negOne_sq := rfl

/-- The faithful `1`-dimensional character `k ↦ i^k` on `{1, i, -1, -i}`. -/
def unit4Char : Fin 4 → GaussInt
  | ⟨0, _⟩ => (1, 0)
  | ⟨1, _⟩ => (0, 1)
  | ⟨2, _⟩ => (-1, 0)
  | ⟨3, _⟩ => (0, -1)

/-- Explicit archimedean base change recipe `BC_{ℂ/ℝ}` for `GL₁` and `GL₂` via Weil group
L-parameters:
1. `W_ℝ = G ⊔ j · G` is a group with `j² = -1` and `j z j⁻¹ = conj z`.
2. Every `1`-dimensional character `ψ` of `W_ℝ` has conjugation-invariant base change
   `ψ(conj z) = ψ(z)`, and twisting by `sgn` preserves `BC_{ℂ/ℝ}`:
   `(ψ · sgn)|_{W_ℂ} = ψ|_{W_ℂ}`.
3. For any `W_ℂ`-character `χ`, `indRep cg χ = Ind_{W_ℂ}^{W_ℝ}(χ)` is a genuine `2`-dimensional
   Weil representation whose base change `BC_{ℂ/ℝ}` splits diagonally as `χ ⊕ χ^σ`, is self-twisted
   by `sgn` via `diag(1, -1)`, and is conjugate to `indRep cg (conjChar cg χ)`.
4. Irreducibility vs. base-change splitting: whenever `χ ≠ χ^σ`, `indRep cg χ` admits no nonzero
   common eigenvector over `W_ℝ`, whereas its base change `BC_{ℂ/ℝ}(indRep cg χ)` splits into the
   invariant eigenlines `(1, 0)` and `(0, 1)`; witnessed explicitly by `unit4Char` on `unit4Grp`. -/
theorem main :
    (∀ {G : Type} (cg : ConjAbGrp G) (u v w : WeilElem G) (z : G),
      weilMul cg (weilMul cg u v) w = weilMul cg u (weilMul cg v w) ∧
      weilMul cg (weilOne cg) u = u ∧
      weilMul cg (weilInv cg u) u = weilOne cg ∧
      weilMul cg (weilJ cg) (weilJ cg) = weilIncl cg.negOne ∧
      weilMul cg (weilMul cg (weilJ cg) (weilIncl z)) (weilInv cg (weilJ cg)) =
        weilIncl (cg.conj z)) ∧
    (∀ {G : Type} (cg : ConjAbGrp G) (ψ : WeilElem G → GaussInt),
      IsWRChar cg ψ →
      (∀ z : G, ψ (weilIncl (cg.conj z)) = ψ (weilIncl z)) ∧
      IsWRChar cg (fun w => gMul (ψ w) (weilSgn w)) ∧
      (∀ z : G, gMul (ψ (weilIncl z)) (weilSgn (weilIncl z)) = ψ (weilIncl z))) ∧
    (∀ {G : Type} (cg : ConjAbGrp G) (χ : G → GaussInt),
      IsWCChar cg χ →
      (indRep cg χ (weilOne cg) = matId ∧
        ∀ u v, indRep cg χ (weilMul cg u v) = matMul (indRep cg χ u) (indRep cg χ v)) ∧
      (∀ z : G, indRep cg χ (weilIncl z) = ⟨χ z, gZero, gZero, conjChar cg χ z⟩) ∧
      (let D : Mat2G := ⟨gOne, gZero, gZero, gNeg gOne⟩
       ∀ w, matMul (matMul D (indRep cg χ w)) D = matScale (weilSgn w) (indRep cg χ w)) ∧
      (let P : Mat2G := ⟨gZero, χ cg.negOne, gOne, gZero⟩
       let Pinv : Mat2G := ⟨gZero, gOne, χ cg.negOne, gZero⟩
       matMul P Pinv = matId ∧
       ∀ w, matMul (matMul P (indRep cg χ w)) Pinv = indRep cg (conjChar cg χ) w) ∧
      ((∃ z : G, χ z ≠ conjChar cg χ z) →
        ∀ v : GaussInt × GaussInt, v ≠ (gZero, gZero) →
          ¬ ∀ w : WeilElem G, ∃ lam : GaussInt,
            matApply (indRep cg χ w) v = (gMul lam v.1, gMul lam v.2))) ∧
    (IsWCChar unit4Grp unit4Char ∧
      ∃ z : Fin 4, unit4Char z ≠ conjChar unit4Grp unit4Char z) := by
  sorry

end OMA.S_mo_302628
