import Mathlib

/-!
# Derived brick objects of cyclic Nakayama algebras

Source: https://mathoverflow.net/questions/511777

The yes-or-no question is whether every brick object in the bounded derived
category of finite right modules over the cyclic path algebra truncated at
length `t` is a shift of a brick module, for an algebraically closed field
and `1 ≤ t ≤ s`, where `s` is the number of vertices. The separate request
for a classification is outside this claim.

We use the bounded-above projective complex model from the question. A module
is a finite-dimensional representation of the oriented cycle with all paths
of length `t` acting as zero. Vertex spaces are given in chosen finite bases.
Projectivity is the lifting property against pointwise surjections. The
cochain maps of degree `n` use the differential sign of the shift by `n`.
The brick conditions say the scalar map on endomorphisms modulo homotopy is
bijective and every negative degree map is null-homotopic. In a bounded
derived category, an object with cohomology in at most one degree is a shift
of that cohomology module by truncation. For a brick object that module is a
brick, since the stalk embedding is fully faithful and a brick is nonzero.
-/

namespace OMA.S_mo_511777

universe u

def next {s : ℕ} (v : Fin s) : Fin s :=
  ⟨(v.val + 1) % s, Nat.mod_lt _ (Nat.zero_lt_of_lt v.isLt)⟩

def walk {s : ℕ} (v : Fin s) : ℕ → Fin s
  | 0 => v
  | n + 1 => next (walk v n)

structure Cycle (k : Type u) [Field k] (s : ℕ) where
  basis : Fin s → Type
  finiteBasis (v : Fin s) : Finite (basis v)
  arrow (v : Fin s) : (basis v → k) →ₗ[k] (basis (next v) → k)

def Cycle.path {k : Type u} [Field k] {s : ℕ} (M : Cycle k s) (v : Fin s) :
    (n : ℕ) → (M.basis v → k) →ₗ[k] (M.basis (walk v n) → k)
  | 0 => LinearMap.id
  | n + 1 => (M.arrow (walk v n)).comp (M.path v n)

structure Rep (k : Type u) [Field k] (s t : ℕ) extends Cycle k s where
  relation (v : Fin s) : toCycle.path v t = 0

variable {k : Type u} [Field k] {s t : ℕ}

abbrev Rep.V (M : Rep k s t) (v : Fin s) := M.basis v → k

structure Rep.Hom (M N : Rep k s t) where
  app (v : Fin s) : M.V v →ₗ[k] N.V v
  comm (v : Fin s) (x : M.V v) : app (next v) (M.arrow v x) = N.arrow v (app v x)

def Rep.Projective (P : Rep k s t) : Prop :=
  ∀ (M N : Rep k s t) (p : M.Hom N), (∀ v, Function.Surjective (p.app v)) →
    ∀ f : P.Hom N, ∃ g : P.Hom M, ∀ v x, p.app v (g.app v x) = f.app v x

structure Complex (k : Type u) [Field k] (s t : ℕ) where
  X : ℤ → Rep k s t
  d (i j : ℤ) (h : j = i + 1) : (X i).Hom (X j)
  sq (i j l : ℤ) (h : j = i + 1) (h' : l = j + 1) (v : Fin s) (x : (X i).V v) :
    (d j l h').app v ((d i j h).app v x) = 0

def Complex.ExactAt (C : Complex k s t) (i : ℤ) : Prop :=
  ∀ (v : Fin s) (x : (C.X i).V v), (C.d i (i + 1) rfl).app v x = 0 →
    ∃ y : (C.X (i - 1)).V v, (C.d (i - 1) i (by omega)).app v y = x

def Complex.Bounded (C : Complex k s t) : Prop :=
  (∃ b : ℤ, ∀ i > b, ∀ v : Fin s, Subsingleton ((C.X i).V v)) ∧
  (∃ a b : ℤ, ∀ i : ℤ, i < a ∨ b < i → C.ExactAt i)

def shiftSign (k : Type u) [Field k] (n : ℤ) : k := (-1 : k) ^ n.natAbs

structure GradedMap (C : Complex k s t) (n : ℤ) where
  app (i j : ℤ) (h : j = i + n) : (C.X i).Hom (C.X j)
  comm (i i' j j' : ℤ) (hi : i' = i + 1) (hj : j' = j + 1)
      (h : j = i + n) (h' : j' = i' + n) (v : Fin s) (x : (C.X i).V v) :
    (app i' j' h').app v ((C.d i i' hi).app v x) =
      shiftSign k n • (C.d j j' hj).app v ((app i j h).app v x)

def GradedMap.zero (C : Complex k s t) (n : ℤ) : GradedMap C n where
  app _ _ _ := ⟨fun _ => 0, by simp⟩
  comm := by simp

def GradedMap.scalar (C : Complex k s t) (c : k) : GradedMap C 0 where
  app i j h :=
    (show i = j from by omega) ▸
      (⟨fun _ => c • LinearMap.id, by simp⟩ : (C.X i).Hom (C.X i))
  comm := by
    intro i i' j j' hi hj h h' v x
    have hj₀ : j = i := by omega
    have hj₁ : j' = i' := by omega
    cases hj₀
    cases hj₁
    simp [shiftSign]

def GradedMap.Homotopic {C : Complex k s t} {n : ℤ} (f g : GradedMap C n) : Prop :=
  ∃ H : ∀ i j : ℤ, j = i + n - 1 → (C.X i).Hom (C.X j),
    ∀ (i j : ℤ) (h : j = i + n) (v : Fin s) (x : (C.X i).V v),
      (f.app i j h).app v x =
        (g.app i j h).app v x +
        (shiftSign k n • (C.d (j - 1) j (by omega)).app v
          ((H i (j - 1) (by omega)).app v x) +
          (H (i + 1) j (by omega)).app v ((C.d i (i + 1) rfl).app v x))

def Complex.Brick (C : Complex k s t) : Prop :=
  (∀ f : GradedMap C 0, ∃! c : k, f.Homotopic (GradedMap.scalar C c)) ∧
  (∀ n : ℤ, n < 0 → ∀ f : GradedMap C n, f.Homotopic (GradedMap.zero C n))

theorem main :
    ∀ (k : Type u) [Field k] [IsAlgClosed k] (s t : ℕ),
      0 < t → t ≤ s → ∀ C : Complex k s t,
      (∀ i : ℤ, (C.X i).Projective) → C.Bounded → C.Brick →
      ∃ q : ℤ, ∀ i : ℤ, i ≠ q → C.ExactAt i := by sorry

end OMA.S_mo_511777
