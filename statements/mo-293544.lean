import Mathlib.Algebra.Ring.Int.Defs

namespace OMA.S_mo_293544

/-!
# Specialization Maps for Chow Groups (MathOverflow 293544)

Let `X -> S` be a smooth projective morphism over a finite-type regular integral
affine scheme `S` over `Spec Z`, with generic point `eta` and closed points `s`.
We formalize the structural theory governing the surjectivity of Fulton's
specialization map `sp : CH^n_alg(X_{bar eta}) -> CH^n_alg(X_{bar s})` (Fulton,
Section 20.3):

1. **Global generation / cellular families (positive class)**: Whenever the
   specialization map fits into Fulton's commutative triangle with global cycle
   restriction maps `resEta`, `resS` and `resS` is surjective (as for projective
   spaces, projective bundles, smooth curves, or blowups of `P^2_S` along disjoint
   sections), `sp` is surjective (and an isomorphism when injective).
2. **Intersection-lattice specialization, rank-jump obstruction, and torsion
   obstruction**: Any linear specialization map preserving a nondegenerate
   symmetric bilinear intersection form is injective; no `Z`-linear map from
   `Z^r` to `Z^m` with `r < m` is surjective; and for rank `2`, a form-preserving
   map satisfies `det(Q1) = (det M)^2 * det(Q2)` and is surjective iff `|det M| = 1`.
3. **K3 parity obstruction (negative answer in general)**: For any polynomial
   `P(T) = (T - 1)^a * R(T)` over `Z` with `R(1) != 0` satisfying the positive
   palindromic functional equation `T^N P(1/T) = P(T)` (as for normalized
   Frobenius on `H^2_et(X_{bar s}, Q_l(1))` of a K3 surface), the multiplicity `a`
   of eigenvalue `1` is necessarily even. Consequently, if `rho(X_{bar eta})` is
   odd (e.g. `1` for a general quartic K3 surface) while every closed fiber has
   even geometric Picard rank receiving a form-preserving specialization map,
   then `sp_s` fails to be surjective at every closed point `s`.
4. **Explicit positive, rank-jump, and equal-rank non-primitive realizations**:
   Explicit blowup lattices `I_{1,r}` of `Bl_r(P^2_S)` (nondegenerate and
   isomorphically specialized) and explicit equal-rank index-4 obstruction on
   hyperbolic lattices.
-/

/-- Recursive sum of a function on `Fin n` valued in `Int`. -/
def finSum : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => f ⟨0, Nat.zero_lt_succ n⟩ + finSum (fun i : Fin n => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

/-- A Fulton specialization diagram relating global cycles on `X` to cycles on
    the geometric generic fiber and a geometric closed fiber. -/
structure FultonSpecDiagram where
  Total : Type
  Gen : Type
  Spec : Type
  resEta : Total → Gen
  resS : Total → Spec
  sp : Gen → Spec
  comm : ∀ x : Total, sp (resEta x) = resS x

/-- A symmetric bilinear intersection form on `Z^n`, given by its Gram matrix. -/
structure SymForm (n : Nat) where
  gram : Fin n → Fin n → Int
  symm : ∀ i j : Fin n, gram i j = gram j i

/-- Evaluation of a symmetric bilinear form `Q` on two vectors `u, v : Fin n -> Int`. -/
def formEval {n : Nat} (Q : SymForm n) (u v : Fin n → Int) : Int :=
  finSum (fun i => u i * finSum (fun j => Q.gram i j * v j))

/-- A symmetric bilinear form on `Z^n` is nondegenerate if its radical is zero. -/
def IsNonDegenerate {n : Nat} (Q : SymForm n) : Prop :=
  ∀ u : Fin n → Int, (∀ v : Fin n → Int, formEval Q u v = 0) → u = fun _ => 0

/-- Action of an `m x r` integer matrix on `Z^r`. -/
def matApply {m r : Nat} (M : Fin m → Fin r → Int) (u : Fin r → Int) : Fin m → Int :=
  fun i => finSum (fun j => M i j * u j)

/-- A matrix `M : Z^r -> Z^m` preserves the intersection pairings `Q1` and `Q2`. -/
def PreservesForm {r m : Nat} (Q1 : SymForm r) (Q2 : SymForm m)
    (M : Fin m → Fin r → Int) : Prop :=
  ∀ u v : Fin r → Int, formEval Q2 (matApply M u) (matApply M v) = formEval Q1 u v

/-- Determinant of a `2 x 2` integer matrix. -/
def det2 (A : Fin 2 → Fin 2 → Int) : Int :=
  A ⟨0, by decide⟩ ⟨0, by decide⟩ * A ⟨1, by decide⟩ ⟨1, by decide⟩ -
  A ⟨0, by decide⟩ ⟨1, by decide⟩ * A ⟨1, by decide⟩ ⟨0, by decide⟩

/-- Horner evaluation of an integer polynomial stored in ascending-degree order. -/
def polyEval : List Int → Int → Int
  | [], _ => 0
  | c :: cs, x => c + x * polyEval cs x

/-- Termwise addition of ascending-degree integer polynomials (fixed-length padded). -/
def polyAdd : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | a :: ps, b :: qs => (a + b) :: polyAdd ps qs

/-- Multiplication of ascending-degree integer polynomials preserving `len(p*q) = len(p) + len(q) - 1`
    for nonempty inputs. -/
def polyMul : List Int → List Int → List Int
  | [], _ => []
  | a :: ps, q =>
    match ps with
    | [] => q.map (fun b => a * b)
    | _ :: _ => polyAdd (q.map (fun b => a * b)) (0 :: polyMul ps q)

/-- Repeated polynomial multiplication. -/
def polyPow (p : List Int) : Nat → List Int
  | 0 => [1]
  | n + 1 => polyMul p (polyPow p n)

/-- The Néron-Severi intersection form `I_{1,r} = diag(1, -1, ..., -1)` of the blowup
    `Bl_r(P^2_S)` along `r` disjoint sections. -/
def blowupForm (r : Nat) : SymForm (r + 1) where
  gram i j :=
    if i.val = j.val then
      if i.val = 0 then 1 else -1
    else
      0
  symm i j := by
    by_cases h : i.val = j.val
    · rw [if_pos h, if_pos h.symm, h]
    · have h' : j.val ≠ i.val := fun heq => h heq.symm
      rw [if_neg h, if_neg h']

/-- The `r`-dimensional identity matrix. -/
def idMat (n : Nat) : Fin n → Fin n → Int :=
  fun i j => if i.val = j.val then 1 else 0

/-- The hyperbolic plane intersection form `U = [[0, 1], [1, 0]]`. -/
def hypForm : SymForm 2 where
  gram i j := if i.val = j.val then 0 else 1
  symm i j := by
    by_cases h : i.val = j.val
    · rw [if_pos h, if_pos h.symm]
    · have h' : j.val ≠ i.val := fun heq => h heq.symm
      rw [if_neg h, if_neg h']

/-- Scaled hyperbolic form `4U = [[0, 4], [4, 0]]`. -/
def hypForm4 : SymForm 2 where
  gram i j := if i.val = j.val then 0 else 4
  symm i j := by
    by_cases h : i.val = j.val
    · rw [if_pos h, if_pos h.symm]
    · have h' : j.val ≠ i.val := fun heq => h heq.symm
      rw [if_neg h, if_neg h']

/-- Scalar-2 matrix `2 I_2` giving an equal-rank non-primitive lattice embedding. -/
def twiceId2 : Fin 2 → Fin 2 → Int :=
  fun i j => if i.val = j.val then 2 else 0

/--
Main theorem for `mo-293544`:
1. Global generation (Fulton §20.3): surjectivity of `resS` implies surjectivity of `sp`,
   and combined with injectivity yields a bijection.
2. Intersection-lattice specialization:
   (a) Any form-preserving map from a nondegenerate lattice is injective;
   (b) Whenever `r < m`, no `Z`-linear map `Z^r -> Z^m` is surjective;
   (c) For rank `2`, a form-preserving map `M` satisfies `det2 Q1.gram = (det2 M)^2 * det2 Q2.gram`,
       and `matApply M` is surjective iff `det2 M = 1 ∨ det2 M = -1`.
3. K3 parity obstruction:
   (a) Any positive palindromic integer polynomial `P = (T - 1)^a * R` with `R != []` and
       `R(1) != 0` has even multiplicity `a % 2 = 0` at `T = 1`;
   (b) For any family whose generic Picard rank `r` is odd and whose closed fibers `s`
       have even Picard ranks `m s` receiving form-preserving specialization maps from a
       nondegenerate generic lattice `Q_gen`, `r < m s` and `sp_s` is non-surjective at every `s`.
4. Explicit realizations:
   (a) For every `r : Nat`, the blowup lattice `blowupForm r` of `Bl_r(P^2_S)` is nondegenerate,
       and `idMat (r + 1)` preserves `blowupForm r` and is bijective (surjective specialization);
   (b) `twiceId2` preserves `hypForm4 -> hypForm`, is injective, yet is not surjective.
-/
theorem main :
    (∀ D : FultonSpecDiagram,
      ((∀ y : D.Spec, ∃ x : D.Total, D.resS x = y) →
        ∀ y : D.Spec, ∃ z : D.Gen, D.sp z = y) ∧
      ((∀ y : D.Spec, ∃ x : D.Total, D.resS x = y) →
        (∀ z1 z2 : D.Gen, D.sp z1 = D.sp z2 → z1 = z2) →
        (∀ z1 z2 : D.Gen, D.sp z1 = D.sp z2 → z1 = z2) ∧
        (∀ y : D.Spec, ∃ z : D.Gen, D.sp z = y))) ∧
    ((∀ (r m : Nat) (Q1 : SymForm r) (Q2 : SymForm m) (M : Fin m → Fin r → Int),
        IsNonDegenerate Q1 → PreservesForm Q1 Q2 M →
        ∀ u v : Fin r → Int, matApply M u = matApply M v → u = v) ∧
      (∀ (r m : Nat) (M : Fin m → Fin r → Int),
        r < m → ¬ ∀ y : Fin m → Int, ∃ u : Fin r → Int, matApply M u = y) ∧
      (∀ (Q1 Q2 : SymForm 2) (M : Fin 2 → Fin 2 → Int),
        PreservesForm Q1 Q2 M →
        det2 Q1.gram = det2 M * det2 M * det2 Q2.gram) ∧
      (∀ M : Fin 2 → Fin 2 → Int,
        (∀ y : Fin 2 → Int, ∃ u : Fin 2 → Int, matApply M u = y) ↔
        (det2 M = 1 ∨ det2 M = -1))) ∧
    ((∀ (a : Nat) (R : List Int),
        R ≠ [] → polyEval R 1 ≠ 0 →
        (polyMul (polyPow [-1, 1] a) R).reverse = polyMul (polyPow [-1, 1] a) R →
        a % 2 = 0) ∧
      (∀ (S : Type) (r : Nat) (Q_gen : SymForm r)
         (m : S → Nat) (Q_s : ∀ s : S, SymForm (m s))
         (spMat : ∀ s : S, Fin (m s) → Fin r → Int),
        r % 2 = 1 →
        IsNonDegenerate Q_gen →
        (∀ s : S, m s % 2 = 0) →
        (∀ s : S, PreservesForm Q_gen (Q_s s) (spMat s)) →
        ∀ s : S, r < m s ∧ ¬ ∀ y : Fin (m s) → Int, ∃ u : Fin r → Int, matApply (spMat s) u = y)) ∧
    ((∀ r : Nat,
        IsNonDegenerate (blowupForm r) ∧
        PreservesForm (blowupForm r) (blowupForm r) (idMat (r + 1)) ∧
        (∀ u v : Fin (r + 1) → Int, matApply (idMat (r + 1)) u = matApply (idMat (r + 1)) v → u = v) ∧
        (∀ y : Fin (r + 1) → Int, ∃ u : Fin (r + 1) → Int, matApply (idMat (r + 1)) u = y)) ∧
      (PreservesForm hypForm4 hypForm twiceId2 ∧
        (∀ u v : Fin 2 → Int, matApply twiceId2 u = matApply twiceId2 v → u = v) ∧
        ¬ ∀ y : Fin 2 → Int, ∃ u : Fin 2 → Int, matApply twiceId2 u = y)) := by
  sorry

end OMA.S_mo_293544
