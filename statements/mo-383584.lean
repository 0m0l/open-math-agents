import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.DualNumber
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Divided powers of a deformation class in Hochschild cohomology

Formalization of MathOverflow problem `mo-383584`.

Let `A` be a unital associative `k`-algebra over a field `k`. A first-order flat deformation
of `A` over `k[ε]/(ε²)` is determined by a `k`-bilinear map `h : C²(A, A)` representing a
class `[h] ∈ HH²(A)`. We formalize the Hochschild cochain complex `(C•(A, A), δ, ⌣)` on
native `MultilinearMap k (fun _ : Fin n => A) A` and establish:

1. **First-order deformations & characteristic-`p` obstruction**:
   - `h` defines an associative first-order deformation on `A × A` (modeling `A[ε]/(ε²)`)
     if and only if `h` is a Hochschild `2`-cocycle (`IsHochschildCocycle h`).
   - Over a field `k` of positive characteristic `p > 0`, if `h` admits a divided power
     system `h^{[m]} ∈ HH^{2m}(A)` (`HasDividedPowers h`), then its `p`-fold cup power
     `h^{⌣p}` must be a Hochschild coboundary (`[h]^{⌣p} = 0` in `HH^{2p}(A)`).
2. **Realization of the obstruction**: Over any field `k` of characteristic `p > 0`, the
   flat deformation `k[ε, t]/(ε² - t)` of `A = DualNumber k ≅ k[ε]/(ε²)` yields a genuine
   Hochschild `2`-cocycle `dualDefCocycle k` whose `p`-fold cup power is non-trivial in
   `HH^{2p}(A)`, hence `¬ HasDividedPowers (dualDefCocycle k)`.
3. **Additional structure inducing divided powers**: Over any field `k` (in particular, any
   positive characteristic `p`) and any commutative `k`-algebra `A`, if a deformation class
   `h = ∑ r, D_r ⌣ E_r` arises from a finite sum of cup products of `k`-derivations admitting
   second-order Hasse–Schmidt lifts (`IsHasseSchmidt2`), then `h` is a Hochschild `2`-cocycle
   and canonically admits divided powers `HasDividedPowers h` (via the Pfaffian cup sums
   `h^{[m]} = ∑_{|S|=m} ⌣_{r ∈ S} (D_r ⌣ E_r)`).
-/

namespace OMA.S_mo_383584

open scoped BigOperators

/-- The face map inserting `x i * x (i + 1)` at position `i` in `Fin (n + 1) → A`. -/
def faceMul {A : Type*} [Mul A] {n : ℕ} (i : Fin n) (x : Fin (n + 1) → A) : Fin n → A :=
  fun j =>
    if (j : ℕ) < (i : ℕ) then
      x ⟨j, Nat.lt_trans j.isLt (Nat.lt_succ_self n)⟩
    else if (j : ℕ) = (i : ℕ) then
      x ⟨i, Nat.lt_trans i.isLt (Nat.lt_succ_self n)⟩ * x ⟨(i : ℕ) + 1, Nat.succ_lt_succ i.isLt⟩
    else
      x ⟨(j : ℕ) + 1, Nat.succ_lt_succ j.isLt⟩

/-- The Hochschild coboundary `δ : C^n(A, A) → C^{n+1}(A, A)` on functions `(Fin n → A) → A`. -/
def hochschildDiff {A : Type*} [Ring A] {n : ℕ} (f : (Fin n → A) → A) :
    (Fin (n + 1) → A) → A :=
  fun x =>
    x 0 * f (fun j => x j.succ) +
    ∑ i : Fin n, ((-1 : ℤ) ^ ((i : ℕ) + 1)) • f (faceMul i x) +
    ((-1 : ℤ) ^ (n + 1)) • (f (fun j => x j.castSucc) * x (Fin.last n))

/-- A `k`-multilinear Hochschild `n`-cochain `f` is a cocycle if `δ f = 0`. -/
def IsHochschildCocycle {k A : Type*} [Field k] [Ring A] [Algebra k A] {n : ℕ}
    (f : MultilinearMap k (fun _ : Fin n => A) A) : Prop :=
  hochschildDiff (fun x => f x) = 0

/-- A `k`-multilinear Hochschild `(n + 1)`-cochain `f` is a coboundary if `f = δ g` for some
`k`-multilinear `n`-cochain `g`. -/
def IsHochschildCoboundary {k A : Type*} [Field k] [Ring A] [Algebra k A] {n : ℕ}
    (f : MultilinearMap k (fun _ : Fin (n + 1) => A) A) : Prop :=
  ∃ g : MultilinearMap k (fun _ : Fin n => A) A,
    hochschildDiff (fun x => g x) = fun x => f x

/-- Two `(n + 1)`-cochains are cohomologous in `HH^{n+1}(A)` if their difference is a coboundary. -/
def Cohomologous {k A : Type*} [Field k] [Ring A] [Algebra k A] {n : ℕ}
    (f₁ f₂ : MultilinearMap k (fun _ : Fin (n + 1) => A) A) : Prop :=
  IsHochschildCoboundary (f₁ - f₂)

/-- The Hochschild cup product `f ⌣ g ∈ C^{m+n}(A, A)` of multilinear cochains. -/
def hochschildCup {k A : Type*} [Field k] [Ring A] [Algebra k A] {m n : ℕ}
    (f : MultilinearMap k (fun _ : Fin m => A) A)
    (g : MultilinearMap k (fun _ : Fin n => A) A) :
    MultilinearMap k (fun _ : Fin (m + n) => A) A where
  toFun x := f (fun i => x (Fin.castAdd n i)) * g (fun j => x (Fin.natAdd m j))
  map_update_add' := by
    intro _ x idx a b
    by_cases h : (idx : ℕ) < m
    · let i₀ : Fin m := ⟨idx, h⟩
      have hL : ∀ c : A, (fun i : Fin m => Function.update x idx c (Fin.castAdd n i)) =
          Function.update (fun i : Fin m => x (Fin.castAdd n i)) i₀ c := by
        intro c
        funext i
        by_cases hi : i = i₀
        · subst hi
          have hidx : Fin.castAdd n i₀ = idx := Fin.ext rfl
          simp [hidx]
        · have hidx : Fin.castAdd n i ≠ idx := fun heq => hi (Fin.ext (by simpa [i₀] using congr_arg Fin.val heq))
          simp [hi, hidx]
      have hR : ∀ c : A, (fun j : Fin n => Function.update x idx c (Fin.natAdd m j)) =
          fun j : Fin n => x (Fin.natAdd m j) := by
        intro c
        funext j
        have hne : Fin.natAdd m j ≠ idx := by
          intro heq
          have hv := congr_arg Fin.val heq
          simp only [Fin.val_natAdd] at hv
          omega
        simp [hne]
      rw [hL (a + b), hL a, hL b, hR (a + b), hR a, hR b, f.map_update_add, add_mul]
    · let j₀ : Fin n := ⟨(idx : ℕ) - m, by omega⟩
      have hL : ∀ c : A, (fun i : Fin m => Function.update x idx c (Fin.castAdd n i)) =
          fun i : Fin m => x (Fin.castAdd n i) := by
        intro c
        funext i
        have hne : Fin.castAdd n i ≠ idx := by
          intro heq
          have hv := congr_arg Fin.val heq
          simp only [Fin.val_castAdd] at hv
          omega
        simp [hne]
      have hR : ∀ c : A, (fun j : Fin n => Function.update x idx c (Fin.natAdd m j)) =
          Function.update (fun j : Fin n => x (Fin.natAdd m j)) j₀ c := by
        intro c
        funext j
        by_cases hj : j = j₀
        · subst hj
          have hidx : Fin.natAdd m j₀ = idx := Fin.ext (by simp only [Fin.val_natAdd, j₀]; omega)
          simp [hidx]
        · have hidx : Fin.natAdd m j ≠ idx := by
            intro heq
            apply hj
            apply Fin.ext
            have hv := congr_arg Fin.val heq
            simp only [Fin.val_natAdd] at hv
            simp only [j₀]
            omega
          simp [hj, hidx]
      rw [hL (a + b), hL a, hL b, hR (a + b), hR a, hR b, g.map_update_add, mul_add]
  map_update_smul' := by
    intro _ x idx r a
    by_cases h : (idx : ℕ) < m
    · let i₀ : Fin m := ⟨idx, h⟩
      have hL : ∀ c : A, (fun i : Fin m => Function.update x idx c (Fin.castAdd n i)) =
          Function.update (fun i : Fin m => x (Fin.castAdd n i)) i₀ c := by
        intro c
        funext i
        by_cases hi : i = i₀
        · subst hi
          have hidx : Fin.castAdd n i₀ = idx := Fin.ext rfl
          simp [hidx]
        · have hidx : Fin.castAdd n i ≠ idx := fun heq => hi (Fin.ext (by simpa [i₀] using congr_arg Fin.val heq))
          simp [hi, hidx]
      have hR : ∀ c : A, (fun j : Fin n => Function.update x idx c (Fin.natAdd m j)) =
          fun j : Fin n => x (Fin.natAdd m j) := by
        intro c
        funext j
        have hne : Fin.natAdd m j ≠ idx := by
          intro heq
          have hv := congr_arg Fin.val heq
          simp only [Fin.val_natAdd] at hv
          omega
        simp [hne]
      rw [hL (r • a), hL a, hR (r • a), hR a, f.map_update_smul, smul_mul_assoc]
    · let j₀ : Fin n := ⟨(idx : ℕ) - m, by omega⟩
      have hL : ∀ c : A, (fun i : Fin m => Function.update x idx c (Fin.castAdd n i)) =
          fun i : Fin m => x (Fin.castAdd n i) := by
        intro c
        funext i
        have hne : Fin.castAdd n i ≠ idx := by
          intro heq
          have hv := congr_arg Fin.val heq
          simp only [Fin.val_castAdd] at hv
          omega
        simp [hne]
      have hR : ∀ c : A, (fun j : Fin n => Function.update x idx c (Fin.natAdd m j)) =
          Function.update (fun j : Fin n => x (Fin.natAdd m j)) j₀ c := by
        intro c
        funext j
        by_cases hj : j = j₀
        · subst hj
          have hidx : Fin.natAdd m j₀ = idx := Fin.ext (by simp only [Fin.val_natAdd, j₀]; omega)
          simp [hidx]
        · have hidx : Fin.natAdd m j ≠ idx := by
            intro heq
            apply hj
            apply Fin.ext
            have hv := congr_arg Fin.val heq
            simp only [Fin.val_natAdd] at hv
            simp only [j₀]
            omega
          simp [hj, hidx]
      rw [hL (r • a), hL a, hR (r • a), hR a, g.map_update_smul, mul_smul_comm]

/-- The `m`-fold Hochschild cup power `h^{⌣m} ∈ C^{2m}(A, A)` of a `2`-cochain `h`. -/
def hochschildCupPow {k A : Type*} [Field k] [Ring A] [Algebra k A]
    (h : MultilinearMap k (fun _ : Fin 2 => A) A) :
    (m : ℕ) → MultilinearMap k (fun _ : Fin (2 * m) => A) A
  | 0 => MultilinearMap.constOfIsEmpty k (fun _ : Fin 0 => A) (1 : A)
  | m + 1 => hochschildCup (hochschildCupPow h m) h

/-- A Hochschild `2`-cocycle `h` admits divided powers `h^{[m]} ∈ HH^{2m}(A)` if there is a
sequence of `2m`-cocycles `dp m` with `dp 0 = 1`, `[dp 1] = [h]`, and
`[dp m] ⌣ [dp n] = C(m + n, m) · [dp (m + n)]` in `HH^{2(m+n)}(A)` for all `m, n` with
`0 < m + n`. -/
def HasDividedPowers {k A : Type*} [Field k] [Ring A] [Algebra k A]
    (h : MultilinearMap k (fun _ : Fin 2 => A) A) : Prop :=
  ∃ dp : ∀ m : ℕ, MultilinearMap k (fun _ : Fin (2 * m) => A) A,
    (∀ m : ℕ, IsHochschildCocycle (dp m)) ∧
    dp 0 = MultilinearMap.constOfIsEmpty k (fun _ : Fin 0 => A) (1 : A) ∧
    Cohomologous (dp 1) h ∧
    ∀ m n : ℕ, (hmn : 0 < m + n) →
      Cohomologous (n := 2 * (m + n) - 1)
        ((hochschildCup (dp m) (dp n)).domDomCongr (finCongr (by omega)))
        (((Nat.choose (m + n) m : k) • dp (m + n)).domDomCongr (finCongr (by omega)))

/-- The first-order deformed multiplication on `A × A` (modeling `A[ε]/(ε²)`) induced by `h`. -/
def firstOrderMul {k A : Type*} [Field k] [Ring A] [Algebra k A]
    (h : MultilinearMap k (fun _ : Fin 2 => A) A) (x y : A × A) : A × A :=
  (x.1 * y.1, x.1 * y.2 + x.2 * y.1 + h ![x.1, y.1])

/-- The flat deformation `2`-cocycle of `DualNumber k ≅ k[ε]/(ε²)` coming from
`k[ε, t]/(ε² - t)`, sending `((a₀, a₁), (b₀, b₁)) ↦ (a₁ b₁, 0)`. -/
def dualDefCocycle (k : Type*) [Field k] :
    MultilinearMap k (fun _ : Fin 2 => DualNumber k) (DualNumber k) where
  toFun x := TrivSqZeroExt.inl ((x 0).snd * (x 1).snd)
  map_update_add' := by
    intro _ x idx a b
    fin_cases idx <;>
      simp [TrivSqZeroExt.snd_add, add_mul, mul_add, TrivSqZeroExt.inl_add]
  map_update_smul' := by
    intro _ x idx r a
    fin_cases idx <;>
      (apply TrivSqZeroExt.ext <;> simp [TrivSqZeroExt.snd_smul, mul_assoc, mul_left_comm])

/-- A pair `(D₁, D₂)` of `k`-linear endomorphisms of `A` is a second-order Hasse–Schmidt
derivation if `D₁` is a `k`-derivation and `D₂(ab) = a D₂(b) + D₁(a) D₁(b) + D₂(a) b`. -/
def IsHasseSchmidt2 {k A : Type*} [Field k] [Ring A] [Algebra k A]
    (D₁ D₂ : A →ₗ[k] A) : Prop :=
  (∀ a b : A, D₁ (a * b) = a * D₁ b + D₁ a * b) ∧
  (∀ a b : A, D₂ (a * b) = a * D₂ b + D₁ a * D₁ b + D₂ a * b)

/-- The Hochschild `1`-cochain associated to a `k`-linear endomorphism `D : A →ₗ[k] A`. -/
def linToCochain1 {k A : Type*} [Field k] [Ring A] [Algebra k A] (D : A →ₗ[k] A) :
    MultilinearMap k (fun _ : Fin 1 => A) A where
  toFun x := D (x 0)
  map_update_add' := by
    intro _ x idx a b
    fin_cases idx
    simp [map_add]
  map_update_smul' := by
    intro _ x idx r a
    fin_cases idx
    simp [map_smul]

theorem main :
    (∀ {k A : Type*} [Field k] [Ring A] [Algebra k A]
      (h : MultilinearMap k (fun _ : Fin 2 => A) A),
      (∀ x y z : A × A,
        firstOrderMul h (firstOrderMul h x y) z = firstOrderMul h x (firstOrderMul h y z)) ↔
      IsHochschildCocycle h) ∧
    (∀ {k A : Type*} [Field k] [Ring A] [Algebra k A] (p : ℕ) [CharP k p]
      (hp : 0 < p) (h : MultilinearMap k (fun _ : Fin 2 => A) A),
      IsHochschildCocycle h →
      HasDividedPowers h →
      IsHochschildCoboundary (n := 2 * p - 1)
        ((hochschildCupPow h p).domDomCongr (finCongr (by omega)))) ∧
    (∀ {k : Type*} [Field k] (p : ℕ) [CharP k p],
      0 < p →
      IsHochschildCocycle (dualDefCocycle k) ∧
      ¬ HasDividedPowers (dualDefCocycle k)) ∧
    (∀ {k A : Type*} [Field k] [CommRing A] [Algebra k A] {N : ℕ}
      (D₁ D₂ E₁ E₂ : Fin N → (A →ₗ[k] A)),
      (∀ r : Fin N, IsHasseSchmidt2 (D₁ r) (D₂ r)) →
      (∀ r : Fin N, IsHasseSchmidt2 (E₁ r) (E₂ r)) →
      let h : MultilinearMap k (fun _ : Fin 2 => A) A :=
        ∑ r : Fin N, hochschildCup (linToCochain1 (D₁ r)) (linToCochain1 (E₁ r))
      IsHochschildCocycle h ∧ HasDividedPowers h) := by
  sorry

end OMA.S_mo_383584
