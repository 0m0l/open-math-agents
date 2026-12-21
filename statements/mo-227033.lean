import Mathlib.Algebra.Group.Defs

/-!
# Restriction of `H³(M₂₄, U(1))` to `M₁₂ ⋊ ℤ₂` and Outer Automorphism Invariance (mo-227033)

Let `G` be a group (in particular `M₂₄`), `H ≤ G` a subgroup (in particular the maximal
subgroup `M₁₂ ⋊ ℤ₂` of index `[M₂₄ : M₁₂ ⋊ ℤ₂] = 244823040 / 190080 = 1288`), and `A`
an abelian group with trivial `G`-action (in particular `U(1)`).

We formalize from first principles the group cohomology theory governing restriction of
3-cocycles and the independence of the choice of outer automorphism `φ`:
1. **3-Cocycles, 3-Coboundaries, and Functorial Restriction**:
   Every 3-coboundary `dβ` is a 3-cocycle (`d² = 0`), cohomologous 3-cocycles form an
   equivalence relation, and pullback `pullback3 f` along any group homomorphism `f : H → G`
   preserves 3-cocycles, 3-coboundaries, and cohomology classes, and is strictly functorial.
2. **Inner Automorphism Invariance of `H³(G, A)` (Prism Homotopy)**:
   For any group `G`, abelian group `A`, 3-cocycle `α`, and element `c : G`, the conjugated
   3-cocycle `pullback3 (inn c) α` is cohomologous to `α` via the explicit 2-cochain
   `β_c(x, y) = -(α(c, x, y) - α(c x c⁻¹, c, y) + α(c x c⁻¹, c y c⁻¹, c))`.
   Consequently, conjugate subgroup embeddings `j₂(h) = c · j₁(h) · c⁻¹` induce the exact
   same restriction class `Res(α)` in `H³(H, A)`.
3. **Semidirect Product `K ⋊_φ ℤ₂` Independence of Outer Automorphism Choice**:
   For any group `K` (such as `M₁₂`) and involutive automorphisms `φ₁, φ₂ : Aut(K)`:
   - If `φ₂ = ψ ∘ φ₁ ∘ ψ⁻¹` for some `ψ ∈ Aut(K)`, then `K ⋊_{φ₂} ℤ₂ ≅ K ⋊_{φ₁} ℤ₂`.
   - If `φ₂(k) = c · φ₁(k) · c⁻¹` with `c · φ₁(c) = 1` (same coset in `Out(K)`), there is an
     explicit group isomorphism `K ⋊_{φ₂} ℤ₂ ≅ K ⋊_{φ₁} ℤ₂` restricting to `id_K` on `K`.
4. **Transfer–Restriction Kernel Bound for `[M₂₄ : M₁₂ ⋊ ℤ₂] = 1288` on `H³(M₂₄, U(1)) ≅ ℤ₁₂`**:
   Since `244823040 = 1288 * 190080` and `gcd(1288, 3) = 1`, any restriction homomorphism
   `Res : ℤ/12ℤ → B` satisfying the transfer–restriction identity `Cor ∘ Res = 1288 · id`
   has `ker(Res) ⊆ (ℤ/12ℤ)[4]` (only 2-primary elements can vanish) and is injective on the
   3-primary subgroup `ℤ/3ℤ ⊆ ℤ/12ℤ`.
-/

namespace OMA.S_mo_227033

/-- A group homomorphism `f : H → G` between multiplicative groups. -/
structure GrpHom (H G : Type) [Group H] [Group G] where
  toFun : H → G
  map_mul : ∀ x y, toFun (x * y) = toFun x * toFun y

/-- Composition of group homomorphisms. -/
def GrpHom.comp {H K G : Type} [Group H] [Group K] [Group G]
    (g : GrpHom K G) (f : GrpHom H K) : GrpHom H G where
  toFun x := g.toFun (f.toFun x)
  map_mul x y := by rw [f.map_mul, g.map_mul]

/-- Inner automorphism `x ↦ c * x * c⁻¹` of a group `G`. -/
def innerAut {G : Type} [Group G] (c : G) : GrpHom G G where
  toFun x := c * x * c⁻¹
  map_mul x y := by
    calc c * (x * y) * c⁻¹
        = (c * x) * (y * c⁻¹) := by rw [← mul_assoc c x y, mul_assoc (c * x) y c⁻¹]
      _ = (c * x) * (c⁻¹ * c * (y * c⁻¹)) := by rw [inv_mul_cancel, one_mul]
      _ = (c * x * c⁻¹) * (c * y * c⁻¹) := by
          rw [mul_assoc c⁻¹ c (y * c⁻¹), ← mul_assoc (c * x) c⁻¹, ← mul_assoc c y c⁻¹]

/-- A 3-cocycle `α : G³ → A` with coefficients in a trivial `G`-module `A`:
`α(y, z, w) + α(x, y z, w) + α(x, y, z) = α(x y, z, w) + α(x, y, z w)`. -/
structure Cocycle3 (G A : Type) [Group G] [AddCommGroup A] where
  fn : G → G → G → A
  cocycle : ∀ x y z w,
    fn y z w + fn x (y * z) w + fn x y z = fn (x * y) z w + fn x y (z * w)

/-- The 3-coboundary `(dβ)(x, y, z) = β(y, z) - β(x y, z) + β(x, y z) - β(x, y)`
associated to a 2-cochain `β : G² → A`. -/
def coboundary3Fn {G A : Type} [Group G] [AddCommGroup A] (β : G → G → A)
    (x y z : G) : A :=
  β y z - β (x * y) z + β x (y * z) - β x y

/-- Two 3-cocycles `α₁, α₂` are cohomologous if `α₁ - α₂` is a 3-coboundary `dβ`. -/
def Cohomologous3 {G A : Type} [Group G] [AddCommGroup A]
    (α₁ α₂ : Cocycle3 G A) : Prop :=
  ∃ β : G → G → A, ∀ x y z, α₁.fn x y z - α₂.fn x y z = coboundary3Fn β x y z

/-- Pullback / restriction of a 3-cocycle along a group homomorphism `f : H → G`. -/
def pullback3 {H G A : Type} [Group H] [Group G] [AddCommGroup A]
    (f : GrpHom H G) (α : Cocycle3 G A) : Cocycle3 H A where
  fn x y z := α.fn (f.toFun x) (f.toFun y) (f.toFun z)
  cocycle x y z w := by
    rw [f.map_mul x y, f.map_mul y z, f.map_mul z w]
    exact α.cocycle (f.toFun x) (f.toFun y) (f.toFun z) (f.toFun w)

/-- An involutive automorphism `φ` of a group `K` (`φ² = id`). -/
structure InvolAut (K : Type) [Group K] where
  toHom : GrpHom K K
  involution : ∀ k, toHom.toFun (toHom.toFun k) = k

/-- Semidirect product `K ⋊_φ ℤ₂` with carrier `K × Bool` (`false = 0`, `true = 1`). -/
structure SemiDirectZ2 (K : Type) [Group K] (φ : InvolAut K) where
  fst : K
  snd : Bool

/-- Action of `Bool` (`ℤ₂`) on `K` via `φ`. -/
def actZ2 {K : Type} [Group K] (φ : InvolAut K) : Bool → K → K
  | false, k => k
  | true, k => φ.toHom.toFun k

/-- Multiplication on `K ⋊_φ ℤ₂`: `(k₁, h₁) * (k₂, h₂) = (k₁ * h₁(k₂), h₁ ⊕ h₂)`. -/
def semiMul {K : Type} [Group K] {φ : InvolAut K}
    (p q : SemiDirectZ2 K φ) : SemiDirectZ2 K φ :=
  ⟨p.fst * actZ2 φ p.snd q.fst, xor p.snd q.snd⟩

/-- Cyclic group `ℤ/12ℤ` modeling `H³(M₂₄, U(1))`. -/
inductive Z12 where
  | c0 | c1 | c2 | c3 | c4 | c5 | c6 | c7 | c8 | c9 | c10 | c11
  deriving DecidableEq

/-- Integer value `0..11` of an element of `ℤ/12ℤ`. -/
def Z12.toNat : Z12 → ℕ
  | .c0 => 0 | .c1 => 1 | .c2 => 2 | .c3 => 3
  | .c4 => 4 | .c5 => 5 | .c6 => 6 | .c7 => 7
  | .c8 => 8 | .c9 => 9 | .c10 => 10 | .c11 => 11

/-- Projection `ℕ → ℤ/12ℤ` modulo `12`. -/
def Z12.ofMod12 (n : ℕ) : Z12 :=
  match n % 12 with
  | 0 => .c0 | 1 => .c1 | 2 => .c2 | 3 => .c3
  | 4 => .c4 | 5 => .c5 | 6 => .c6 | 7 => .c7
  | 8 => .c8 | 9 => .c9 | 10 => .c10 | _ => .c11

/-- Addition on `ℤ/12ℤ`. -/
def Z12.add (a b : Z12) : Z12 :=
  Z12.ofMod12 (a.toNat + b.toNat)

/-- Negation on `ℤ/12ℤ`. -/
def Z12.neg (a : Z12) : Z12 :=
  Z12.ofMod12 (12 - a.toNat)

/-- `AddCommGroup` instance on `ℤ/12ℤ`. -/
instance : AddCommGroup Z12 where
  add := Z12.add
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero := .c0
  zero_add a := by cases a <;> rfl
  add_zero a := by cases a <;> rfl
  nsmul := @nsmulRec Z12 ⟨.c0⟩ ⟨Z12.add⟩
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  neg := Z12.neg
  zsmul := @zsmulRec Z12 ⟨.c0⟩ ⟨Z12.add⟩ ⟨Z12.neg⟩ (@nsmulRec Z12 ⟨.c0⟩ ⟨Z12.add⟩)
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  neg_add_cancel a := by cases a <;> rfl
  add_comm a b := by cases a <;> cases b <;> rfl

/-- Main theorem for `mo-227033`:
1. **3-Coboundary & Functorial Restriction**: Every 3-coboundary `dβ` is a 3-cocycle;
   `Cohomologous3` is reflexive, symmetric, and transitive; `pullback3` preserves
   `Cohomologous3` and satisfies `pullback3 (g.comp f) α = pullback3 f (pullback3 g α)`.
2. **Inner Automorphism Invariance & Conjugate Embedding Independence**:
   For any `G`, `A`, `α : Cocycle3 G A`, and `c : G`, `Cohomologous3 (pullback3 (innerAut c) α) α`;
   consequently, if `j₁, j₂ : GrpHom H G` satisfy `∀ h, j₂.toFun h = c * j₁.toFun h * c⁻¹`,
   then `Cohomologous3 (pullback3 j₂ α) (pullback3 j₁ α)`.
3. **Semidirect Product Independence of Outer Automorphism Choice**:
   For any group `K` and involutive automorphisms `φ₁, φ₂ : InvolAut K`:
   - If `φ₂` is conjugate to `φ₁` via a group isomorphism `ψ, ψ⁻¹` of `K`, there is a
     bijective homomorphism `(SemiDirectZ2 K φ₂, semiMul) ≃ (SemiDirectZ2 K φ₁, semiMul)`.
   - If `φ₂(k) = c * φ₁(k) * c⁻¹` with `c * φ₁(c) = 1`, there is a bijective homomorphism
     `(SemiDirectZ2 K φ₂, semiMul) ≃ (SemiDirectZ2 K φ₁, semiMul)` fixing every `(k, false)`.
4. **Transfer–Restriction Bound for `[M₂₄ : M₁₂ ⋊ ℤ₂] = 1288` on `H³(M₂₄, U(1)) ≅ ℤ/12ℤ`**:
   `244823040 = 1288 * 190080`, and for any abelian group `B` and homomorphisms
   `res : Z12 → B`, `cor : B → Z12` with `∀ x, cor (res x) = 1288 • x`,
   every `x : Z12` with `res x = 0` satisfies `4 • x = 0` (i.e. `x ∈ {0, 3, 6, 9}`),
   and `res` is injective on the 3-primary subgroup `{0, 4, 8} ⊆ Z12`. -/
theorem main :
    (∀ (G A : Type) [Group G] [AddCommGroup A],
      (∀ β : G → G → A, ∃ α : Cocycle3 G A, α.fn = coboundary3Fn β) ∧
      (∀ α : Cocycle3 G A, Cohomologous3 α α) ∧
      (∀ α₁ α₂ : Cocycle3 G A, Cohomologous3 α₁ α₂ → Cohomologous3 α₂ α₁) ∧
      (∀ α₁ α₂ α₃ : Cocycle3 G A,
        Cohomologous3 α₁ α₂ → Cohomologous3 α₂ α₃ → Cohomologous3 α₁ α₃) ∧
      (∀ (H : Type) [Group H] (f : GrpHom H G) (α₁ α₂ : Cocycle3 G A),
        Cohomologous3 α₁ α₂ → Cohomologous3 (pullback3 f α₁) (pullback3 f α₂)) ∧
      (∀ (H K : Type) [Group H] [Group K] (f : GrpHom H K) (g : GrpHom K G) (α : Cocycle3 G A),
        pullback3 (g.comp f) α = pullback3 f (pullback3 g α))) ∧
    (∀ (G A : Type) [Group G] [AddCommGroup A] (α : Cocycle3 G A) (c : G),
      Cohomologous3 (pullback3 (innerAut c) α) α ∧
      ∀ (H : Type) [Group H] (j₁ j₂ : GrpHom H G),
        (∀ h, j₂.toFun h = c * j₁.toFun h * c⁻¹) →
        Cohomologous3 (pullback3 j₂ α) (pullback3 j₁ α)) ∧
    (∀ (K : Type) [Group K] (φ₁ φ₂ : InvolAut K),
      ((∃ (ψ ψinv : GrpHom K K),
          (∀ k, ψinv.toFun (ψ.toFun k) = k) ∧
          (∀ k, ψ.toFun (ψinv.toFun k) = k) ∧
          (∀ k, φ₂.toHom.toFun k = ψ.toFun (φ₁.toHom.toFun (ψinv.toFun k)))) →
        ∃ (F : SemiDirectZ2 K φ₂ → SemiDirectZ2 K φ₁)
          (G : SemiDirectZ2 K φ₁ → SemiDirectZ2 K φ₂),
          (∀ p, G (F p) = p) ∧ (∀ q, F (G q) = q) ∧
          (∀ p q, F (semiMul p q) = semiMul (F p) (F q))) ∧
      ((∃ c : K,
          c * φ₁.toHom.toFun c = 1 ∧
          ∀ k, φ₂.toHom.toFun k = c * φ₁.toHom.toFun k * c⁻¹) →
        ∃ (F : SemiDirectZ2 K φ₂ → SemiDirectZ2 K φ₁)
          (G : SemiDirectZ2 K φ₁ → SemiDirectZ2 K φ₂),
          (∀ p, G (F p) = p) ∧ (∀ q, F (G q) = q) ∧
          (∀ k, F ⟨k, false⟩ = ⟨k, false⟩) ∧
          (∀ p q, F (semiMul p q) = semiMul (F p) (F q)))) ∧
    (244823040 = 1288 * 190080 ∧
      ∀ (B : Type) [AddCommGroup B] (res : Z12 → B) (cor : B → Z12),
        (∀ x y, res (x + y) = res x + res y) →
        (∀ u v, cor (u + v) = cor u + cor v) →
        (∀ x : Z12, cor (res x) = (1288 : ℕ) • x) →
        (∀ x : Z12, res x = 0 → (4 : ℕ) • x = 0) ∧
        (∀ x y : Z12, (3 : ℕ) • x = 0 → (3 : ℕ) • y = 0 → res x = res y → x = y)) := by
  sorry

end OMA.S_mo_227033
