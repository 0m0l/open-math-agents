import Mathlib

/-!
# Weyl group orbits of diagonal matrices and cocharacters in SO_{2n+1}

Source: https://mathoverflow.net/questions/484987 (final comment on the
question, by David Loeffler: for `SO_{2n+1}`, a cocharacter / element of the
split maximal torus is determined up to the Weyl group action by the unordered
multiset of its `2n + 1` diagonal matrix entries, because the entries pair up
into `{x, x⁻¹}` together with one leftover `1`).

Concretely, for any `n : ℕ` and any commutative ring `R`, define the split
symmetric bilinear form matrix `splitForm n R : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) R`
given by the antidiagonal permutation `j = rev i = 2 * n - i`, and for any
`t : Fin n → Rˣ`, define the diagonal torus matrix
`torusMat t : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) R`
with entries `t i` at `i < n`, `1` at `n`, and `(t (2 * n - i))⁻¹` at `i > n`.

We define the signed-permutation Weyl group action of `B_n = (ℤ/2)^n ⋊ S_n` on
`Fin n → G` (for any commutative group `G`, applied both to `G = Rˣ` and to
`G = Multiplicative ℤ` for cocharacters `Fin n → ℤ`):
`SameWeylOrbit s t := ∃ (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool), ∀ i, s i = if ε i then t (σ i) else (t (σ i))⁻¹`.

We state:
1. For every `t : Fin n → Rˣ`, `torusMat t` lies in `SO(splitForm n R)`:
   `(torusMat t)ᵀ * splitForm n R * torusMat t = splitForm n R` and
   `(torusMat t).det = 1`.
2. Every Weyl group element `(σ, ε)` is realized by conjugation by an explicit
   matrix `w ∈ SO(splitForm n R)`:
   `wᵀ * splitForm n R * w = splitForm n R`, `w.det = 1`, `w * wᵀ = 1`, and
   `w * torusMat t * wᵀ = torusMat (fun i => if ε i then t (σ i) else (t (σ i))⁻¹)`.
3. For any commutative group `G` (in particular `G = Rˣ` for torus elements)
   and `s, t : Fin n → G`, `SameWeylOrbit s t` holds iff the unordered multisets
   of `2n + 1` diagonal entries coincide:
   `({1} : Multiset G) + ∑ i : Fin n, ({s i, (s i)⁻¹} : Multiset G) = {1} + ∑ i : Fin n, {t i, (t i)⁻¹}`.
4. For cocharacters `λ, μ : Fin n → ℤ` (corresponding to `z ↦ torusMat (fun i => z ^ λ i)`),
   `λ` and `μ` lie in the same signed-permutation Weyl orbit iff
   `({0} : Multiset ℤ) + ∑ i : Fin n, ({λ i, -λ i} : Multiset ℤ) = {0} + ∑ i : Fin n, {μ i, -μ i}`.

What is not stated: the global-to-archimedean Langlands parameter construction
and Buzzard-Gee conjecture in the question body.

Credit: @yhay81
-/

namespace OMA.S_mo_484987

def revIdx (n : ℕ) (i : Fin (2 * n + 1)) : Fin (2 * n + 1) :=
  ⟨2 * n - i.1, by omega⟩

def splitForm (n : ℕ) (R : Type*) [CommRing R] :
    Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) R :=
  Matrix.of fun i j => if j = revIdx n i then 1 else 0

def torusDiag (n : ℕ) {R : Type*} [CommRing R] (t : Fin n → Rˣ)
    (i : Fin (2 * n + 1)) : R :=
  if h1 : i.1 < n then (t ⟨i.1, h1⟩ : R)
  else if h2 : n < i.1 then ((t ⟨2 * n - i.1, by omega⟩)⁻¹ : Rˣ)
  else 1

def torusMat (n : ℕ) {R : Type*} [CommRing R] (t : Fin n → Rˣ) :
    Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) R :=
  Matrix.diagonal (torusDiag n t)

def SameWeylOrbit {n : ℕ} {G : Type*} [CommGroup G] (s t : Fin n → G) : Prop :=
  ∃ (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool),
    ∀ i, s i = if ε i then t (σ i) else (t (σ i))⁻¹

def SameCocharOrbit {n : ℕ} (lam mu : Fin n → ℤ) : Prop :=
  ∃ (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool),
    ∀ i, lam i = if ε i then mu (σ i) else -mu (σ i)

theorem main :
    ∀ (n : ℕ) (R : Type*) [CommRing R],
      (∀ t : Fin n → Rˣ,
        (torusMat n t).transpose * splitForm n R * torusMat n t = splitForm n R ∧
        (torusMat n t).det = 1) ∧
      (∀ (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool),
        ∃ w : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) R,
          w.transpose * splitForm n R * w = splitForm n R ∧
          w.det = 1 ∧
          w * w.transpose = 1 ∧
          ∀ t : Fin n → Rˣ,
            w * torusMat n t * w.transpose =
              torusMat n (fun i => if ε i then t (σ i) else (t (σ i))⁻¹)) ∧
      (∀ (s t : Fin n → Rˣ),
        SameWeylOrbit s t ↔
          (({1} : Multiset Rˣ) + ∑ i : Fin n, ({s i, (s i)⁻¹} : Multiset Rˣ) =
            {1} + ∑ i : Fin n, ({t i, (t i)⁻¹} : Multiset Rˣ))) ∧
      (∀ (lam mu : Fin n → ℤ),
        SameCocharOrbit lam mu ↔
          (({0} : Multiset ℤ) + ∑ i : Fin n, ({lam i, -lam i} : Multiset ℤ) =
            {0} + ∑ i : Fin n, ({mu i, -mu i} : Multiset ℤ))) := by
  sorry

end OMA.S_mo_484987
