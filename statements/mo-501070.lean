import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Statement of `mo-501070`: Representations of the Iwahori–Hecke Algebra of Type `A_{n-1}`

Reference: https://mathoverflow.net/questions/501070

Let `λ ⊢ n`, let `χ_λ` be the corresponding irreducible character of the symmetric group `S_n`,
and let `q^{ℓ(w)/2} C'_w = ∑_{x ≤ w} P_{x, w}(q) T_x` be the polynomial-normalized Kazhdan–Lusztig
basis element in the Iwahori–Hecke algebra `H_q(S_n)` of type `A_{n-1}` over `ℤ[q]`.

The MathOverflow question asks:
1. How to lift the irreducible characters `χ_λ` of `S_n` directly to characters `χ_λ^q` of the
   Iwahori–Hecke algebra `H_q(S_n)`.
2. How to compute `χ_λ^q(q^{ℓ(w)/2} C'_w)` and calculate `χ_λ^q(T_x)` recursively via a
   `q`-analogue of the Murnaghan–Nakayama rule.

Our main theorem formalizes seven independent pillars answering both questions:
1. **Hecke algebra `H_q(S_n)` (all `n`)**: associativity, unitality, quadratic relation
   `T_s^2 = (q - 1) T_s + q`, distant commutation, braid relation, and `q = 1` specialization
   to the group algebra `ℤ[S_n]`.
2. **Starkey / Geck–Pfeiffer trace reduction (all `n`)**: for any trace `τ` on `H_q(S_n)`,
   length-preserving conjugation invariance `ℓ(s w s) = ℓ(w) → τ(T_{s w s}) = τ(T_w)`,
   length-dropping reduction `ℓ(s w s) < ℓ(w) → τ(T_w) = (q - 1) τ(T_{s w}) + q τ(T_{s w s})`,
   and `q = 1` specialization to a class function on `S_n`.
3. **All-`n` representation lifts**: explicit `ℤ[q]`-lifts of `χ_{(n)}`, `χ_{(1^n)}`, and
   `χ_{(n-1, 1)}` via the trivial, sign, and `q`-permutation matrix representations of `H_q(S_n)`,
   together with their exact `q = 1` specializations (`1`, `sgn(w)`, and `fix(w) - 1`).
4. **Ram's `q`-Murnaghan–Nakayama rule**: recursive broken-border-strip character formula
   `ramMNChar lam μ`, its `q = 1` specialization to the classical Murnaghan–Nakayama rule
   `classicalMNChar`, and exact all-`n`, all-composition closed forms for `[n]`, `[1^n]`, and
   `[n - 1, 1]`.
5. **Complete character tables of `H_q(S_3)` and `H_q(S_4)`**: explicit `ℤ[q]`-matrix
   representations for all 3 irreps of `H_q(S_3)` and all 5 irreps of `H_q(S_4)`, exact
   polynomial agreement of all 9 + 25 character-table entries with `ramMNChar`, and full
   character orthogonality at `q = 1`.
6. **Kazhdan–Lusztig basis characters `χ_λ^q(q^{ℓ(w)/2} C'_w)`**: general trace expansion,
   universal coefficientwise non-negativity and palindromicity on all of `S_3`, and exact
   polynomial evaluations, non-negativity, and palindromicity on the singular permutations
   `w_{3412}`, `w_{4231}` (where `P_{x, w} = q + 1`) and longest element `w_0` of `S_4`.
7. **Iwahori–Matsumoto involution and all-`n` longest-element KL theorem**: the algebra
   involution `T_s ↦ (q - 1) - T_s` swapping `χ_{(n)}^q ↔ χ_{(1^n)}^q` (all `n`) and
   `χ_{(3, 1)}^q ↔ χ_{(2, 1, 1)}^q` while fixing `χ_{(2, 2)}^q` on `S_4`; and for all `n`,
   `T_s C'_{w_0} = q C'_{w_0}`, `(C'_{w_0})^2 = P_{S_n}(q) C'_{w_0}`,
   `χ_{(n)}^q(C'_{w_0}) = P_{S_n}(q)`, and `χ_{(1^n)}^q(C'_{w_0}) = χ_{(n-1, 1)}^q(C'_{w_0}) = 0`
   for `n ≥ 2`.
-/

namespace OMA.S_mo_501070

/-- The `i`-th simple transposition `s_i = (i, i + 1)` in `S_n`. -/
def simpleRefl {n : ℕ} (i : Fin (n - 1)) : Equiv.Perm (Fin n) :=
  Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩

/-- The longest element `w_0 ∈ S_n` reversing `0, …, n - 1`. -/
def longestPerm (n : ℕ) : Equiv.Perm (Fin n) where
  toFun i := ⟨n - 1 - i.val, by omega⟩
  invFun i := ⟨n - 1 - i.val, by omega⟩
  left_inv i := by ext; simp; omega
  right_inv i := by ext; simp; omega

/-- The Coxeter length (inversion number) of a permutation `w ∈ S_n`. -/
def coxeterLen {n : ℕ} (w : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ w p.2 < w p.1)).card

/-- Strong Bruhat order on `S_n` via the Ehresmann–Deodhar rank-matrix criterion. -/
def BruhatLe {n : ℕ} (x y : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j : Fin n,
    (Finset.univ.filter (fun a : Fin n => a ≤ i ∧ y a ≤ j)).card ≤
    (Finset.univ.filter (fun a : Fin n => a ≤ i ∧ x a ≤ j)).card

/-- The standard basis element `T_w` of the Iwahori–Hecke algebra `H_q(S_n)`. -/
noncomputable def heckeBasis {n : ℕ} (w : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin n) → Polynomial ℤ :=
  fun x => if x = w then 1 else 0

/-- Left multiplication by the generator `T_{s_i}` on `H_q(S_n)`. -/
noncomputable def heckeLeftGen {n : ℕ} (i : Fin (n - 1))
    (a : Equiv.Perm (Fin n) → Polynomial ℤ) : Equiv.Perm (Fin n) → Polynomial ℤ :=
  fun w =>
    let sw := simpleRefl i * w
    if coxeterLen sw < coxeterLen w then
      a sw + (Polynomial.X - 1) * a w
    else
      Polynomial.X * a sw

/-- The smallest left descent `i` of `w` (`ℓ(s_i w) < ℓ(w)`), if one exists. -/
def firstLeftDescent {n : ℕ} (w : Equiv.Perm (Fin n)) : Option (Fin (n - 1)) :=
  (List.finRange (n - 1)).find? (fun i => decide (coxeterLen (simpleRefl i * w) < coxeterLen w))

/-- Left multiplication `T_x · b` in `H_q(S_n)` by well-founded recursion on `coxeterLen x`. -/
noncomputable def heckeLeftAction {n : ℕ} (x : Equiv.Perm (Fin n))
    (b : Equiv.Perm (Fin n) → Polynomial ℤ) : Equiv.Perm (Fin n) → Polynomial ℤ :=
  match _h : firstLeftDescent x with
  | none => b
  | some i => heckeLeftGen i (heckeLeftAction (simpleRefl i * x) b)
termination_by coxeterLen x
decreasing_by
  have hmem := List.find?_some _h
  exact of_decide_eq_true hmem

/-- Multiplication in the Iwahori–Hecke algebra `H_q(S_n)` over `ℤ[q]`. -/
noncomputable def heckeMul {n : ℕ}
    (a b : Equiv.Perm (Fin n) → Polynomial ℤ) : Equiv.Perm (Fin n) → Polynomial ℤ :=
  fun z => ∑ x : Equiv.Perm (Fin n), a x * heckeLeftAction x b z

/-- `IsHeckeTrace τ` states that `τ : H_q(S_n) → ℤ[q]` is a `ℤ[q]`-linear trace functional. -/
def IsHeckeTrace {n : ℕ} (τ : (Equiv.Perm (Fin n) → Polynomial ℤ) → Polynomial ℤ) : Prop :=
  (∀ a b, τ (fun w => a w + b w) = τ a + τ b) ∧
  (∀ c a, τ (fun w => c * a w) = c * τ a) ∧
  (∀ a b, τ (heckeMul a b) = τ (heckeMul b a))

/-- `IsHeckeRep ρ` states that `ρ : H_q(S_n) → M_d(ℤ[q])` is a unital `ℤ[q]`-algebra
homomorphism. -/
def IsHeckeRep {n d : ℕ}
    (ρ : (Equiv.Perm (Fin n) → Polynomial ℤ) → Matrix (Fin d) (Fin d) (Polynomial ℤ)) : Prop :=
  ρ (heckeBasis 1) = 1 ∧
  (∀ a b, ρ (fun w => a w + b w) = ρ a + ρ b) ∧
  (∀ c a, ρ (fun w => c * a w) = c • ρ a) ∧
  (∀ a b, ρ (heckeMul a b) = ρ a * ρ b)

/-- Evaluate a generator assignment `G : Fin (n - 1) → M_d(ℤ[q])` on a basis element `T_w`
via the canonical left-descent reduced word. -/
noncomputable def evalGenWord {n d : ℕ}
    (G : Fin (n - 1) → Matrix (Fin d) (Fin d) (Polynomial ℤ))
    (w : Equiv.Perm (Fin n)) : Matrix (Fin d) (Fin d) (Polynomial ℤ) :=
  match _h : firstLeftDescent w with
  | none => 1
  | some i => G i * evalGenWord G (simpleRefl i * w)
termination_by coxeterLen w
decreasing_by
  have hmem := List.find?_some _h
  exact of_decide_eq_true hmem

/-- Linear extension of `evalGenWord G` to all of `H_q(S_n)`. -/
noncomputable def evalGenRep {n d : ℕ}
    (G : Fin (n - 1) → Matrix (Fin d) (Fin d) (Polynomial ℤ))
    (a : Equiv.Perm (Fin n) → Polynomial ℤ) : Matrix (Fin d) (Fin d) (Polynomial ℤ) :=
  ∑ w : Equiv.Perm (Fin n), a w • evalGenWord G w

/-- The trivial character `χ_{(n)}^q(T_w) = q^{ℓ(w)}` of `H_q(S_n)`. -/
noncomputable def heckeTrivChar (n : ℕ)
    (a : Equiv.Perm (Fin n) → Polynomial ℤ) : Polynomial ℤ :=
  ∑ w : Equiv.Perm (Fin n), a w * Polynomial.X ^ coxeterLen w

/-- The sign character `χ_{(1^n)}^q(T_w) = (-1)^{ℓ(w)}` of `H_q(S_n)`. -/
noncomputable def heckeSignChar (n : ℕ)
    (a : Equiv.Perm (Fin n) → Polynomial ℤ) : Polynomial ℤ :=
  ∑ w : Equiv.Perm (Fin n), a w * (-1 : Polynomial ℤ) ^ coxeterLen w

/-- The `i`-th generator matrix of the `n`-dimensional `q`-permutation representation of `H_q(S_n)`. -/
noncomputable def qPermGen {n : ℕ} (i : Fin (n - 1)) :
    Matrix (Fin n) (Fin n) (Polynomial ℤ) :=
  fun r c =>
    if r.val = i.val ∧ c.val = i.val then 0
    else if r.val = i.val ∧ c.val = i.val + 1 then Polynomial.X
    else if r.val = i.val + 1 ∧ c.val = i.val then 1
    else if r.val = i.val + 1 ∧ c.val = i.val + 1 then Polynomial.X - 1
    else if r = c then Polynomial.X
    else 0

/-- The `n`-dimensional `q`-permutation representation of `H_q(S_n)`. -/
noncomputable def qPermRep (n : ℕ) :
    (Equiv.Perm (Fin n) → Polynomial ℤ) → Matrix (Fin n) (Fin n) (Polynomial ℤ) :=
  evalGenRep (qPermGen (n := n))

/-- The standard character `χ_{(n-1, 1)}^q = tr(qPermRep n) - χ_{(n)}^q` of `H_q(S_n)`. -/
noncomputable def heckeStdChar (n : ℕ)
    (a : Equiv.Perm (Fin n) → Polynomial ℤ) : Polynomial ℤ :=
  Matrix.trace (qPermRep n a) - heckeTrivChar n a

/-- Generator matrices for the 2-dimensional irreducible representation `ρ_{(2, 2)}^q` of `H_q(S_4)`
(factoring through `S_4 → S_3` via `s_0, s_2 ↦ A` and `s_1 ↦ B`). -/
noncomputable def genS4_22 (i : Fin 3) : Matrix (Fin 2) (Fin 2) (Polynomial ℤ) :=
  if i.val = 1 then
    fun r c =>
      match r.val, c.val with
      | 0, 0 => -1
      | 0, 1 => 0
      | 1, 0 => 1
      | _, _ => Polynomial.X
  else
    fun r c =>
      match r.val, c.val with
      | 0, 0 => Polynomial.X
      | 0, 1 => Polynomial.X
      | 1, 0 => 0
      | _, _ => -1

/-- The 2-dimensional representation `ρ_{(2, 2)}^q` of `H_q(S_4)`. -/
noncomputable def repS4_22 :
    (Equiv.Perm (Fin 4) → Polynomial ℤ) → Matrix (Fin 2) (Fin 2) (Polynomial ℤ) :=
  evalGenRep genS4_22

/-- The character `χ_{(2, 2)}^q` of `H_q(S_4)`. -/
noncomputable def charS4_22 (a : Equiv.Perm (Fin 4) → Polynomial ℤ) : Polynomial ℤ :=
  Matrix.trace (repS4_22 a)

/-- The Iwahori–Matsumoto twisted 4-dimensional representation of `H_q(S_4)`. -/
noncomputable def repS4_imPerm :
    (Equiv.Perm (Fin 4) → Polynomial ℤ) → Matrix (Fin 4) (Fin 4) (Polynomial ℤ) :=
  evalGenRep (fun i =>
    ((Polynomial.X : Polynomial ℤ) - 1) • (1 : Matrix (Fin 4) (Fin 4) (Polynomial ℤ)) - qPermGen i)

/-- The character `χ_{(2, 1, 1)}^q = tr(repS4_imPerm) - χ_{(1^4)}^q` of `H_q(S_4)`. -/
noncomputable def charS4_211 (a : Equiv.Perm (Fin 4) → Polynomial ℤ) : Polynomial ℤ :=
  Matrix.trace (repS4_imPerm a) - heckeSignChar 4 a

/-- Helper enumerating all valid subpartitions `ν ⊆ lam` with `lam.sum - ν.sum = k`
and first part bounded by `maxVal`. -/
def subPartitionsAux (lam : List ℕ) (k maxVal : ℕ) : List (List ℕ) :=
  match lam with
  | [] => if k = 0 then [[]] else []
  | a :: rest =>
    let zeroCase : List (List ℕ) := if a + rest.sum = k then [[]] else []
    let bound := min a maxVal
    let posCases : List (List ℕ) :=
      ((List.range bound).map (fun j => j + 1)).flatMap (fun b =>
        if a - b ≤ k then
          (subPartitionsAux rest (k - (a - b)) b).map (fun nuRest => b :: nuRest)
        else
          [])
    zeroCase ++ posCases

/-- All valid subpartitions `ν ⊆ lam` obtained by removing `k` boxes from `lam`. -/
def subPartitions (lam : List ℕ) (k : ℕ) : List (List ℕ) :=
  subPartitionsAux lam k (lam.getD 0 0)

/-- `isBrokenBorderStrip lam nu` checks that the skew diagram `lam / nu` contains no `2 × 2` square,
equivalently `lam[r + 1] ≤ nu[r] + 1` for every row `r`. -/
def isBrokenBorderStrip (lam nu : List ℕ) : Bool :=
  (List.range lam.length).all (fun r => decide (lam.getD (r + 1) 0 ≤ nu.getD r 0 + 1))

/-- Number of nonempty rows of the skew diagram `lam / nu`. -/
def stripNonemptyRows (lam nu : List ℕ) : ℕ :=
  ((List.range lam.length).filter (fun r => decide (nu.getD r 0 < lam.getD r 0))).length

/-- Leg length `ll(lam / nu)` of a broken border strip: the number of vertical adjacencies
between consecutive nonempty rows. -/
def stripLegLen (lam nu : List ℕ) : ℕ :=
  ((List.range lam.length).filter (fun r =>
    decide (nu.getD r 0 < lam.getD r 0 ∧
      nu.getD (r + 1) 0 < lam.getD (r + 1) 0 ∧
      nu.getD r 0 < lam.getD (r + 1) 0))).length

/-- Number of 4-connected components `cc(lam / nu)` of a broken border strip. -/
def stripCompCount (lam nu : List ℕ) : ℕ :=
  stripNonemptyRows lam nu - stripLegLen lam nu

/-- Ram's `q`-Murnaghan–Nakayama character value `χ_lam^q(T_{c_μ}) ∈ ℤ[q]`. -/
noncomputable def ramMNChar (lam : List ℕ) : List ℕ → Polynomial ℤ
  | [] => if lam = [] then 1 else 0
  | m :: rest =>
    ((subPartitions lam m).map (fun nu =>
      if isBrokenBorderStrip lam nu then
        let ll := stripLegLen lam nu
        let cc := stripCompCount lam nu
        if 1 ≤ cc then
          ((-1 : Polynomial ℤ) ^ ll) *
            ((Polynomial.X - 1) ^ (cc - 1)) *
            (Polynomial.X ^ (m - ll - cc)) *
            ramMNChar nu rest
        else 0
      else 0)).sum

/-- Classical Murnaghan–Nakayama character value `χ_lam(c_μ) ∈ ℤ` (only connected border strips
`cc = 1` contribute `(-1)^ll`). -/
def classicalMNChar (lam : List ℕ) : List ℕ → ℤ
  | [] => if lam = [] then 1 else 0
  | m :: rest =>
    ((subPartitions lam m).map (fun nu =>
      if isBrokenBorderStrip lam nu && stripCompCount lam nu == 1 then
        ((-1 : ℤ) ^ stripLegLen lam nu) * classicalMNChar nu rest
      else 0)).sum

/-- The polynomial-normalized Kazhdan–Lusztig element `q^{ℓ(w)/2} C'_w = ∑_x P_{x, w}(q) T_x`. -/
def klElem {n : ℕ} (P : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Polynomial ℤ)
    (w : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) → Polynomial ℤ :=
  fun x => P x w

/-- Exact Kazhdan–Lusztig polynomials on `S_3` (`P_{x, y} = 1` for `x ≤ y`, `0` otherwise). -/
noncomputable def klPolyS3 (x y : Equiv.Perm (Fin 3)) : Polynomial ℤ :=
  letI := Classical.decRel (BruhatLe (n := 3))
  if BruhatLe x y then 1 else 0

/-- Exact Kazhdan–Lusztig polynomials on `S_4` (`P_{x, y} = q + 1` on the 6 singular Bruhat pairs
and `1` on all other Bruhat pairs). -/
noncomputable def klPolyS4 (x y : Equiv.Perm (Fin 4)) : Polynomial ℤ :=
  letI := Classical.decRel (BruhatLe (n := 4))
  let x0 := (x ⟨0, by omega⟩).val
  let x1 := (x ⟨1, by omega⟩).val
  let x2 := (x ⟨2, by omega⟩).val
  let x3 := (x ⟨3, by omega⟩).val
  let y0 := (y ⟨0, by omega⟩).val
  let y1 := (y ⟨1, by omega⟩).val
  let y2 := (y ⟨2, by omega⟩).val
  let y3 := (y ⟨3, by omega⟩).val
  if (y0 = 2 ∧ y1 = 3 ∧ y2 = 0 ∧ y3 = 1 ∧
        ((x0 = 0 ∧ x1 = 1 ∧ x2 = 2 ∧ x3 = 3) ∨
         (x0 = 0 ∧ x1 = 2 ∧ x2 = 1 ∧ x3 = 3))) ∨
     (y0 = 3 ∧ y1 = 1 ∧ y2 = 2 ∧ y3 = 0 ∧
        ((x0 = 0 ∧ x1 = 1 ∧ x2 = 2 ∧ x3 = 3) ∨
         (x0 = 1 ∧ x1 = 0 ∧ x2 = 2 ∧ x3 = 3) ∨
         (x0 = 0 ∧ x1 = 1 ∧ x2 = 3 ∧ x3 = 2) ∨
         (x0 = 1 ∧ x1 = 0 ∧ x2 = 3 ∧ x3 = 2))) then
    Polynomial.X + 1
  else if BruhatLe x y then 1 else 0

/-- A polynomial `p ∈ ℤ[q]` is non-negative and palindromic of degree `d`. -/
def IsNonnegPalindromic (d : ℕ) (p : Polynomial ℤ) : Prop :=
  (∀ k : ℕ, 0 ≤ p.coeff k) ∧
  (∀ k : ℕ, k ≤ d → p.coeff k = p.coeff (d - k)) ∧
  (∀ k : ℕ, d < k → p.coeff k = 0)

/-- The singular permutation `w_{3412} = (2, 3, 0, 1) ∈ S_4`. -/
def perm3412 : Equiv.Perm (Fin 4) :=
  simpleRefl ⟨1, by omega⟩ * simpleRefl ⟨0, by omega⟩ *
    simpleRefl ⟨2, by omega⟩ * simpleRefl ⟨1, by omega⟩

/-- The singular permutation `w_{4231} = (3, 1, 2, 0) ∈ S_4`. -/
def perm4231 : Equiv.Perm (Fin 4) :=
  simpleRefl ⟨0, by omega⟩ * simpleRefl ⟨2, by omega⟩ *
    simpleRefl ⟨1, by omega⟩ * simpleRefl ⟨0, by omega⟩ * simpleRefl ⟨2, by omega⟩

/-- Action of the Iwahori–Matsumoto image `(q - 1) - T_{s_i}` on `H_q(S_n)`. -/
noncomputable def imLeftGen {n : ℕ} (i : Fin (n - 1))
    (a : Equiv.Perm (Fin n) → Polynomial ℤ) : Equiv.Perm (Fin n) → Polynomial ℤ :=
  fun w => (Polynomial.X - 1) * a w - heckeLeftGen i a w

/-- Recursive action of `IM(T_x)` on `b ∈ H_q(S_n)`. -/
noncomputable def imLeftAction {n : ℕ} (x : Equiv.Perm (Fin n))
    (b : Equiv.Perm (Fin n) → Polynomial ℤ) : Equiv.Perm (Fin n) → Polynomial ℤ :=
  match _h : firstLeftDescent x with
  | none => b
  | some i => imLeftGen i (imLeftAction (simpleRefl i * x) b)
termination_by coxeterLen x
decreasing_by
  have hmem := List.find?_some _h
  exact of_decide_eq_true hmem

/-- The Iwahori–Matsumoto algebra involution `IM : H_q(S_n) → H_q(S_n)` sending
`T_{s_i} ↦ (q - 1) - T_{s_i}`. -/
noncomputable def iwahoriMatsumoto {n : ℕ}
    (a : Equiv.Perm (Fin n) → Polynomial ℤ) : Equiv.Perm (Fin n) → Polynomial ℤ :=
  fun z => ∑ x : Equiv.Perm (Fin n), a x * imLeftAction x (heckeBasis 1) z

/-- The longest-element Kazhdan–Lusztig basis element `q^{ℓ(w_0)/2} C'_{w_0} = ∑_{w ∈ S_n} T_w`. -/
noncomputable def klLongest (n : ℕ) : Equiv.Perm (Fin n) → Polynomial ℤ :=
  fun _ => 1

/-- Main theorem for `mo-501070`: representations, characters, Ram's `q`-Murnaghan–Nakayama rule,
Kazhdan–Lusztig basis characters, and Iwahori–Matsumoto duality for `H_q(S_n)`. -/
theorem main :
    -- Part 1: Presentation, associativity, unitality, and `q = 1` specialization of `H_q(S_n)`
    (∀ n : ℕ,
      (∀ a b c : Equiv.Perm (Fin n) → Polynomial ℤ,
        heckeMul (heckeMul a b) c = heckeMul a (heckeMul b c)) ∧
      (∀ a : Equiv.Perm (Fin n) → Polynomial ℤ,
        heckeMul (heckeBasis 1) a = a ∧ heckeMul a (heckeBasis 1) = a) ∧
      (∀ i : Fin (n - 1),
        heckeMul (heckeBasis (simpleRefl i)) (heckeBasis (simpleRefl i)) =
          fun w => (Polynomial.X - 1) * heckeBasis (simpleRefl i) w +
            Polynomial.X * heckeBasis 1 w) ∧
      (∀ i j : Fin (n - 1), i.val + 2 ≤ j.val →
        heckeMul (heckeBasis (simpleRefl i)) (heckeBasis (simpleRefl j)) =
          heckeMul (heckeBasis (simpleRefl j)) (heckeBasis (simpleRefl i))) ∧
      (∀ (i : ℕ) (h : i + 2 < n),
        heckeMul
          (heckeMul (heckeBasis (simpleRefl (n := n) ⟨i, by omega⟩))
            (heckeBasis (simpleRefl (n := n) ⟨i + 1, by omega⟩)))
          (heckeBasis (simpleRefl (n := n) ⟨i, by omega⟩)) =
        heckeMul
          (heckeMul (heckeBasis (simpleRefl (n := n) ⟨i + 1, by omega⟩))
            (heckeBasis (simpleRefl (n := n) ⟨i, by omega⟩)))
          (heckeBasis (simpleRefl (n := n) ⟨i + 1, by omega⟩))) ∧
      (∀ x y z : Equiv.Perm (Fin n),
        (heckeMul (heckeBasis x) (heckeBasis y) z).eval 1 = if z = x * y then 1 else 0)) ∧
    -- Part 2: Universal Starkey / Geck–Pfeiffer trace reduction
    (∀ (n : ℕ) (τ : (Equiv.Perm (Fin n) → Polynomial ℤ) → Polynomial ℤ),
      IsHeckeTrace τ →
      (∀ (i : Fin (n - 1)) (w : Equiv.Perm (Fin n)),
        coxeterLen (simpleRefl i * w * simpleRefl i) = coxeterLen w →
        τ (heckeBasis (simpleRefl i * w * simpleRefl i)) = τ (heckeBasis w)) ∧
      (∀ (i : Fin (n - 1)) (w : Equiv.Perm (Fin n)),
        coxeterLen (simpleRefl i * w * simpleRefl i) < coxeterLen w →
        τ (heckeBasis w) =
          (Polynomial.X - 1) * τ (heckeBasis (simpleRefl i * w)) +
            Polynomial.X * τ (heckeBasis (simpleRefl i * w * simpleRefl i))) ∧
      (∀ x w : Equiv.Perm (Fin n),
        (τ (heckeBasis (x * w * x⁻¹))).eval 1 = (τ (heckeBasis w)).eval 1)) ∧
    -- Part 3: Explicit all-`n` lifts of `χ_{(n)}`, `χ_{(1^n)}`, and `χ_{(n-1, 1)}`
    (∀ n : ℕ,
      IsHeckeTrace (heckeTrivChar n) ∧
      IsHeckeTrace (heckeSignChar n) ∧
      IsHeckeRep (qPermRep n) ∧
      IsHeckeTrace (heckeStdChar n) ∧
      (∀ w : Equiv.Perm (Fin n),
        (heckeTrivChar n (heckeBasis w)).eval 1 = 1 ∧
        (heckeSignChar n (heckeBasis w)).eval 1 = (Equiv.Perm.sign w : ℤ)) ∧
      (2 ≤ n → ∀ w : Equiv.Perm (Fin n),
        (heckeStdChar n (heckeBasis w)).eval 1 =
          ((Finset.univ.filter (fun x : Fin n => w x = x)).card : ℤ) - 1)) ∧
    -- Part 4: Ram's `q`-Murnaghan–Nakayama rule: `q = 1` specialization & all-`n` closed forms
    ((∀ lam μ : List ℕ, (ramMNChar lam μ).eval 1 = classicalMNChar lam μ) ∧
      (∀ (n : ℕ) (μ : List ℕ), (∀ m ∈ μ, 1 ≤ m) → μ.sum = n → 1 ≤ n →
        ramMNChar [n] μ = Polynomial.X ^ (n - μ.length) ∧
        ramMNChar (List.replicate n 1) μ = (-1 : Polynomial ℤ) ^ (n - μ.length)) ∧
      (∀ (n : ℕ) (μ : List ℕ), 2 ≤ n → (∀ m ∈ μ, 1 ≤ m) → μ.sum = n →
        ramMNChar [n - 1, 1] μ =
          if μ.length = n then ((n - 1 : ℕ) : Polynomial ℤ)
          else ((((μ.length - 1 : ℕ) : Polynomial ℤ) * Polynomial.X -
            ((μ.length - μ.count 1 : ℕ) : Polynomial ℤ)) *
              Polynomial.X ^ (n - μ.length - 1)))) ∧
    -- Part 5: Complete character tables of `H_q(S_3)` and `H_q(S_4)` matching `ramMNChar`
    (IsHeckeRep repS4_22 ∧ IsHeckeRep repS4_imPerm ∧
      IsHeckeTrace charS4_22 ∧ IsHeckeTrace charS4_211 ∧
      (let s0 : Equiv.Perm (Fin 3) := simpleRefl ⟨0, by omega⟩
       let s1 : Equiv.Perm (Fin 3) := simpleRefl ⟨1, by omega⟩
       let reps3 : List (List ℕ × Equiv.Perm (Fin 3)) :=
         [([1, 1, 1], 1), ([2, 1], s0), ([3], s0 * s1)]
       let irreps3 : List (List ℕ × ((Equiv.Perm (Fin 3) → Polynomial ℤ) → Polynomial ℤ)) :=
         [([3], heckeTrivChar 3), ([2, 1], heckeStdChar 3), ([1, 1, 1], heckeSignChar 3)]
       (∀ r ∈ reps3, ∀ c ∈ irreps3, c.2 (heckeBasis r.2) = ramMNChar c.1 r.1) ∧
       (∀ c1 ∈ irreps3, ∀ c2 ∈ irreps3,
         (∑ w : Equiv.Perm (Fin 3),
           (c1.2 (heckeBasis w)).eval 1 * (c2.2 (heckeBasis w)).eval 1) =
         if c1.1 = c2.1 then 6 else 0)) ∧
      (let s0 : Equiv.Perm (Fin 4) := simpleRefl ⟨0, by omega⟩
       let s1 : Equiv.Perm (Fin 4) := simpleRefl ⟨1, by omega⟩
       let s2 : Equiv.Perm (Fin 4) := simpleRefl ⟨2, by omega⟩
       let reps4 : List (List ℕ × Equiv.Perm (Fin 4)) :=
         [([1, 1, 1, 1], 1), ([2, 1, 1], s0), ([2, 2], s0 * s2),
          ([3, 1], s0 * s1), ([4], s0 * s1 * s2)]
       let irreps4 : List (List ℕ × ((Equiv.Perm (Fin 4) → Polynomial ℤ) → Polynomial ℤ)) :=
         [([4], heckeTrivChar 4), ([3, 1], heckeStdChar 4), ([2, 2], charS4_22),
          ([2, 1, 1], charS4_211), ([1, 1, 1, 1], heckeSignChar 4)]
       (∀ r ∈ reps4, ∀ c ∈ irreps4, c.2 (heckeBasis r.2) = ramMNChar c.1 r.1) ∧
       (∀ c1 ∈ irreps4, ∀ c2 ∈ irreps4,
         (∑ w : Equiv.Perm (Fin 4),
           (c1.2 (heckeBasis w)).eval 1 * (c2.2 (heckeBasis w)).eval 1) =
         if c1.1 = c2.1 then 24 else 0))) ∧
    -- Part 6: Kazhdan–Lusztig basis characters `χ_λ^q(q^{ℓ(w)/2} C'_w)` on `S_3` and `S_4`
    ((∀ (n : ℕ) (τ : (Equiv.Perm (Fin n) → Polynomial ℤ) → Polynomial ℤ)
        (P : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Polynomial ℤ) (w : Equiv.Perm (Fin n)),
        IsHeckeTrace τ →
        τ (klElem P w) = ∑ x : Equiv.Perm (Fin n), P x w * τ (heckeBasis x)) ∧
      (∀ w : Equiv.Perm (Fin 3),
        IsNonnegPalindromic (coxeterLen w) (heckeTrivChar 3 (klElem klPolyS3 w)) ∧
        IsNonnegPalindromic (coxeterLen w) (heckeStdChar 3 (klElem klPolyS3 w)) ∧
        IsNonnegPalindromic (coxeterLen w) (heckeSignChar 3 (klElem klPolyS3 w))) ∧
      (heckeStdChar 3 (klElem klPolyS3 (simpleRefl ⟨0, by omega⟩ * simpleRefl ⟨1, by omega⟩)) =
          Polynomial.X ∧
        heckeTrivChar 3 (klElem klPolyS3 (longestPerm 3)) =
          Polynomial.X ^ 3 + 2 * Polynomial.X ^ 2 + 2 * Polynomial.X + 1 ∧
        heckeStdChar 3 (klElem klPolyS3 (longestPerm 3)) = 0 ∧
        heckeSignChar 3 (klElem klPolyS3 (longestPerm 3)) = 0) ∧
      (heckeTrivChar 4 (klElem klPolyS4 perm3412) = (Polynomial.X + 1) ^ 4 ∧
        heckeStdChar 4 (klElem klPolyS4 perm3412) = 2 * Polynomial.X * (Polynomial.X + 1) ^ 2 ∧
        charS4_22 (klElem klPolyS4 perm3412) = Polynomial.X * (Polynomial.X + 1) ^ 2 ∧
        charS4_211 (klElem klPolyS4 perm3412) = 0 ∧
        heckeSignChar 4 (klElem klPolyS4 perm3412) = 0) ∧
      (heckeTrivChar 4 (klElem klPolyS4 perm4231) =
          Polynomial.X ^ 5 + 4 * Polynomial.X ^ 4 + 7 * Polynomial.X ^ 3 +
            7 * Polynomial.X ^ 2 + 4 * Polynomial.X + 1 ∧
        heckeStdChar 4 (klElem klPolyS4 perm4231) = Polynomial.X * (Polynomial.X + 1) ^ 3 ∧
        charS4_22 (klElem klPolyS4 perm4231) = 0 ∧
        charS4_211 (klElem klPolyS4 perm4231) = 0 ∧
        heckeSignChar 4 (klElem klPolyS4 perm4231) = 0) ∧
      (∀ w ∈ ([perm3412, perm4231, longestPerm 4] : List (Equiv.Perm (Fin 4))),
        IsNonnegPalindromic (coxeterLen w) (heckeTrivChar 4 (klElem klPolyS4 w)) ∧
        IsNonnegPalindromic (coxeterLen w) (heckeStdChar 4 (klElem klPolyS4 w)) ∧
        IsNonnegPalindromic (coxeterLen w) (charS4_22 (klElem klPolyS4 w)) ∧
        IsNonnegPalindromic (coxeterLen w) (charS4_211 (klElem klPolyS4 w)) ∧
        IsNonnegPalindromic (coxeterLen w) (heckeSignChar 4 (klElem klPolyS4 w)))) ∧
    -- Part 7: Iwahori–Matsumoto involution & all-`n` longest-element KL theorem
    ((∀ n : ℕ,
        (∀ i : Fin (n - 1),
          iwahoriMatsumoto (heckeBasis (simpleRefl i)) =
            fun w => (Polynomial.X - 1) * heckeBasis 1 w - heckeBasis (simpleRefl i) w) ∧
        (∀ a : Equiv.Perm (Fin n) → Polynomial ℤ,
          iwahoriMatsumoto (iwahoriMatsumoto a) = a) ∧
        (∀ a b : Equiv.Perm (Fin n) → Polynomial ℤ,
          iwahoriMatsumoto (heckeMul a b) = heckeMul (iwahoriMatsumoto a) (iwahoriMatsumoto b)) ∧
        (∀ a : Equiv.Perm (Fin n) → Polynomial ℤ,
          heckeTrivChar n (iwahoriMatsumoto a) = heckeSignChar n a ∧
          heckeSignChar n (iwahoriMatsumoto a) = heckeTrivChar n a)) ∧
      (∀ a : Equiv.Perm (Fin 4) → Polynomial ℤ,
        heckeStdChar 4 (iwahoriMatsumoto a) = charS4_211 a ∧
        charS4_22 (iwahoriMatsumoto a) = charS4_22 a) ∧
      (∀ n : ℕ,
        (∀ i : Fin (n - 1),
          heckeMul (heckeBasis (simpleRefl i)) (klLongest n) =
            fun w => Polynomial.X * klLongest n w) ∧
        (heckeMul (klLongest n) (klLongest n) =
          fun w => (∑ x : Equiv.Perm (Fin n), Polynomial.X ^ coxeterLen x) * klLongest n w) ∧
        heckeTrivChar n (klLongest n) = ∑ x : Equiv.Perm (Fin n), Polynomial.X ^ coxeterLen x ∧
        (2 ≤ n → heckeSignChar n (klLongest n) = 0 ∧ heckeStdChar n (klLongest n) = 0))) := by
  sorry

end OMA.S_mo_501070
