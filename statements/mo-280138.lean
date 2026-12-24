import Mathlib

/-!
# Characterisation of Frobenius algebras via sequences

Source: https://mathoverflow.net/questions/280138
Credit: @pankajarm

What is stated: Question 1 asks whether the map `psi` sending a commutative Frobenius algebra `A`
(connected, given by quiver and relations, over a fixed field `K`, which the question allows to be
finite) to the sequence `f_A(n) = dim Omega^n(S)` of dimensions of the syzygies of its simple module
`S` is injective. The answer is no, already for `K = F_2`. `main` says, for the two four-dimensional
`F_2`-algebras `Alg 0 = F_2[x,y]/(x^2, y^2)` and `Alg 1 = F_2[x,y]/(x^2 + x y, y^2)`:
(1) they are not isomorphic as `F_2`-algebras;
(2) each is a local ring (so connected, with a unique simple module) and a Frobenius algebra: there is
    a linear form `lam` such that the bilinear form `lam (x * y)` is non-degenerate;
(3) for each of them, every syzygy sequence of a simple module has `dim Omega^n(S) = 2 n + 1` for all
    `n`. So `f_{Alg 0} = f_{Alg 1}` although the algebras are not isomorphic.
Reading choices: `Alg e` is the algebra with `F_2`-basis `1, x, y, s` (coordinates `a, b, c, d`) and
products `x y = s`, `y^2 = 0`, `x^2 = e s`, `x s = y s = s^2 = 0`; for `e = 0` this is
`F_2[x,y]/(x^2, y^2)` and for `e = 1` it is `F_2[x,y]/(x^2 + x y, y^2)`, with `s = x y`. The parameter
`e` ranges over `ZMod 2`, so `forall e` means exactly these two algebras. `Omega(M)` is the kernel of
a projective cover of `M` (`IsProjectiveCover`: a surjection from a projective module whose kernel is
superfluous), and a syzygy sequence (`IsSyzygySequence`) is a family `M 0, M 1, ...` with `M 0` simple,
projective covers `P n -> M n`, and `M (n+1)` isomorphic to the kernel of the `n`-th cover; so
`M n = Omega^n(S)`, with `Omega^0(S) = S` (the sequence displayed in the question starts at `n = 1`).
Dimensions are over `F_2`. The statement is about every such sequence; that one exists (projective
covers exist over Artinian rings) is standard and is not part of the statement.
Asks left out: the description of the image of `psi`, Question 2 (the same for the bimodule syzygies
of `A` over the enveloping algebra) and Question 3 (how to modify the maps).
-/

namespace OMA.S_mo_280138

/-- The algebra with `F_2`-basis `1, x, y, s`: an element is `a + b x + c y + d s`. -/
structure Alg (e : ZMod 2) where
  a : ZMod 2
  b : ZMod 2
  c : ZMod 2
  d : ZMod 2
deriving DecidableEq, Fintype

instance (e : ZMod 2) : Zero (Alg e) := ⟨⟨0, 0, 0, 0⟩⟩

instance (e : ZMod 2) : One (Alg e) := ⟨⟨1, 0, 0, 0⟩⟩

instance (e : ZMod 2) : Add (Alg e) :=
  ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩⟩

instance (e : ZMod 2) : Neg (Alg e) := ⟨fun x => ⟨-x.a, -x.b, -x.c, -x.d⟩⟩

instance (e : ZMod 2) : Mul (Alg e) :=
  ⟨fun x y => ⟨x.a * y.a, x.a * y.b + x.b * y.a, x.a * y.c + x.c * y.a,
    x.a * y.d + x.d * y.a + x.b * y.c + x.c * y.b + e * (x.b * y.b)⟩⟩

instance (e : ZMod 2) : CommRing (Alg e) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc := by
    rintro ⟨a1, b1, c1, d1⟩ ⟨a2, b2, c2, d2⟩ ⟨a3, b3, c3, d3⟩
    have ha : ∀ x y : Alg e, x + y = ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩ := fun _ _ => rfl
    simp only [ha, Alg.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  zero_add := by
    rintro ⟨a1, b1, c1, d1⟩
    have ha : ∀ x y : Alg e, x + y = ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩ := fun _ _ => rfl
    have hz : (0 : Alg e) = ⟨0, 0, 0, 0⟩ := rfl
    simp only [ha, hz, Alg.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  add_zero := by
    rintro ⟨a1, b1, c1, d1⟩
    have ha : ∀ x y : Alg e, x + y = ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩ := fun _ _ => rfl
    have hz : (0 : Alg e) = ⟨0, 0, 0, 0⟩ := rfl
    simp only [ha, hz, Alg.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  add_comm := by
    rintro ⟨a1, b1, c1, d1⟩ ⟨a2, b2, c2, d2⟩
    have ha : ∀ x y : Alg e, x + y = ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩ := fun _ _ => rfl
    simp only [ha, Alg.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  neg_add_cancel := by
    rintro ⟨a1, b1, c1, d1⟩
    have ha : ∀ x y : Alg e, x + y = ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩ := fun _ _ => rfl
    have hz : (0 : Alg e) = ⟨0, 0, 0, 0⟩ := rfl
    have hn : ∀ x : Alg e, -x = ⟨-x.a, -x.b, -x.c, -x.d⟩ := fun _ => rfl
    simp only [ha, hz, hn, Alg.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  left_distrib := by
    rintro ⟨a1, b1, c1, d1⟩ ⟨a2, b2, c2, d2⟩ ⟨a3, b3, c3, d3⟩
    have ha : ∀ x y : Alg e, x + y = ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩ := fun _ _ => rfl
    have hm : ∀ x y : Alg e, x * y = ⟨x.a * y.a, x.a * y.b + x.b * y.a, x.a * y.c + x.c * y.a,
      x.a * y.d + x.d * y.a + x.b * y.c + x.c * y.b + e * (x.b * y.b)⟩ := fun _ _ => rfl
    simp only [ha, hm, Alg.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  right_distrib := by
    rintro ⟨a1, b1, c1, d1⟩ ⟨a2, b2, c2, d2⟩ ⟨a3, b3, c3, d3⟩
    have ha : ∀ x y : Alg e, x + y = ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩ := fun _ _ => rfl
    have hm : ∀ x y : Alg e, x * y = ⟨x.a * y.a, x.a * y.b + x.b * y.a, x.a * y.c + x.c * y.a,
      x.a * y.d + x.d * y.a + x.b * y.c + x.c * y.b + e * (x.b * y.b)⟩ := fun _ _ => rfl
    simp only [ha, hm, Alg.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  zero_mul := by
    rintro ⟨a1, b1, c1, d1⟩
    have hm : ∀ x y : Alg e, x * y = ⟨x.a * y.a, x.a * y.b + x.b * y.a, x.a * y.c + x.c * y.a,
      x.a * y.d + x.d * y.a + x.b * y.c + x.c * y.b + e * (x.b * y.b)⟩ := fun _ _ => rfl
    have hz : (0 : Alg e) = ⟨0, 0, 0, 0⟩ := rfl
    simp only [hm, hz, Alg.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  mul_zero := by
    rintro ⟨a1, b1, c1, d1⟩
    have hm : ∀ x y : Alg e, x * y = ⟨x.a * y.a, x.a * y.b + x.b * y.a, x.a * y.c + x.c * y.a,
      x.a * y.d + x.d * y.a + x.b * y.c + x.c * y.b + e * (x.b * y.b)⟩ := fun _ _ => rfl
    have hz : (0 : Alg e) = ⟨0, 0, 0, 0⟩ := rfl
    simp only [hm, hz, Alg.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  mul_assoc := by
    rintro ⟨a1, b1, c1, d1⟩ ⟨a2, b2, c2, d2⟩ ⟨a3, b3, c3, d3⟩
    have hm : ∀ x y : Alg e, x * y = ⟨x.a * y.a, x.a * y.b + x.b * y.a, x.a * y.c + x.c * y.a,
      x.a * y.d + x.d * y.a + x.b * y.c + x.c * y.b + e * (x.b * y.b)⟩ := fun _ _ => rfl
    simp only [hm, Alg.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  one_mul := by
    rintro ⟨a1, b1, c1, d1⟩
    have hm : ∀ x y : Alg e, x * y = ⟨x.a * y.a, x.a * y.b + x.b * y.a, x.a * y.c + x.c * y.a,
      x.a * y.d + x.d * y.a + x.b * y.c + x.c * y.b + e * (x.b * y.b)⟩ := fun _ _ => rfl
    have ho : (1 : Alg e) = ⟨1, 0, 0, 0⟩ := rfl
    simp only [hm, ho, Alg.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  mul_one := by
    rintro ⟨a1, b1, c1, d1⟩
    have hm : ∀ x y : Alg e, x * y = ⟨x.a * y.a, x.a * y.b + x.b * y.a, x.a * y.c + x.c * y.a,
      x.a * y.d + x.d * y.a + x.b * y.c + x.c * y.b + e * (x.b * y.b)⟩ := fun _ _ => rfl
    have ho : (1 : Alg e) = ⟨1, 0, 0, 0⟩ := rfl
    simp only [hm, ho, Alg.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  mul_comm := by
    rintro ⟨a1, b1, c1, d1⟩ ⟨a2, b2, c2, d2⟩
    have hm : ∀ x y : Alg e, x * y = ⟨x.a * y.a, x.a * y.b + x.b * y.a, x.a * y.c + x.c * y.a,
      x.a * y.d + x.d * y.a + x.b * y.c + x.c * y.b + e * (x.b * y.b)⟩ := fun _ _ => rfl
    simp only [hm, Alg.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

instance (e : ZMod 2) : Algebra (ZMod 2) (Alg e) where
  smul k x := ⟨k * x.a, k * x.b, k * x.c, k * x.d⟩
  algebraMap :=
    { toFun := fun k => ⟨k, 0, 0, 0⟩
      map_one' := rfl
      map_mul' := by
        intro k l
        have hm : ∀ x y : Alg e, x * y = ⟨x.a * y.a, x.a * y.b + x.b * y.a, x.a * y.c + x.c * y.a,
          x.a * y.d + x.d * y.a + x.b * y.c + x.c * y.b + e * (x.b * y.b)⟩ := fun _ _ => rfl
        show (⟨k * l, 0, 0, 0⟩ : Alg e) = ⟨k, 0, 0, 0⟩ * ⟨l, 0, 0, 0⟩
        rw [hm]
        congr 1 <;> simp
      map_zero' := rfl
      map_add' := by
        intro k l
        have ha : ∀ x y : Alg e, x + y = ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩ := fun _ _ => rfl
        show (⟨k + l, 0, 0, 0⟩ : Alg e) = ⟨k, 0, 0, 0⟩ + ⟨l, 0, 0, 0⟩
        rw [ha]
        congr 1 }
  commutes' := by
    rintro k ⟨a1, b1, c1, d1⟩
    have hm : ∀ x y : Alg e, x * y = ⟨x.a * y.a, x.a * y.b + x.b * y.a, x.a * y.c + x.c * y.a,
          x.a * y.d + x.d * y.a + x.b * y.c + x.c * y.b + e * (x.b * y.b)⟩ := fun _ _ => rfl
    show (⟨k, 0, 0, 0⟩ : Alg e) * ⟨a1, b1, c1, d1⟩ = ⟨a1, b1, c1, d1⟩ * ⟨k, 0, 0, 0⟩
    rw [hm, hm]
    congr 1 <;> simp [mul_comm]
  smul_def' := by
    rintro k ⟨a1, b1, c1, d1⟩
    have hm : ∀ x y : Alg e, x * y = ⟨x.a * y.a, x.a * y.b + x.b * y.a, x.a * y.c + x.c * y.a,
          x.a * y.d + x.d * y.a + x.b * y.c + x.c * y.b + e * (x.b * y.b)⟩ := fun _ _ => rfl
    show (⟨k * a1, k * b1, k * c1, k * d1⟩ : Alg e) = ⟨k, 0, 0, 0⟩ * ⟨a1, b1, c1, d1⟩
    rw [hm]
    congr 1 <;> simp

/-- `π : P → M` is a projective cover: `P` is projective, `π` is onto, and the kernel is superfluous. -/
def IsProjectiveCover {A P M : Type} [CommRing A] [AddCommGroup P] [Module A P]
    [AddCommGroup M] [Module A M] (π : P →ₗ[A] M) : Prop :=
  Module.Projective A P ∧ Function.Surjective π ∧
    ∀ N : Submodule A P, N ⊔ LinearMap.ker π = ⊤ → N = ⊤

/-- `M n` is the `n`-th syzygy of the simple module `M 0`: `M (n+1)` is the kernel of a projective
cover `π n : P n → M n`. -/
def IsSyzygySequence {A : Type} [CommRing A] {M P : ℕ → Type}
    [∀ n, AddCommGroup (M n)] [∀ n, Module A (M n)]
    [∀ n, AddCommGroup (P n)] [∀ n, Module A (P n)]
    (π : ∀ n, P n →ₗ[A] M n) : Prop :=
  IsSimpleModule A (M 0) ∧ (∀ n, IsProjectiveCover (π n)) ∧
    ∀ n, Nonempty (M (n + 1) ≃ₗ[A] LinearMap.ker (π n))

theorem main :
    (¬ Nonempty (Alg 0 ≃ₐ[ZMod 2] Alg 1)) ∧
    ∀ e : ZMod 2,
      IsLocalRing (Alg e) ∧
      (∃ lam : Alg e →ₗ[ZMod 2] ZMod 2, ∀ x : Alg e, x ≠ 0 → ∃ y : Alg e, lam (x * y) ≠ 0) ∧
      ∀ (M P : ℕ → Type) [∀ n, AddCommGroup (M n)] [∀ n, Module (Alg e) (M n)]
        [∀ n, Module (ZMod 2) (M n)] [∀ n, IsScalarTower (ZMod 2) (Alg e) (M n)]
        [∀ n, AddCommGroup (P n)] [∀ n, Module (Alg e) (P n)]
        (π : ∀ n, P n →ₗ[Alg e] M n),
        IsSyzygySequence π → ∀ n, Module.finrank (ZMod 2) (M n) = 2 * n + 1 := by sorry

end OMA.S_mo_280138
