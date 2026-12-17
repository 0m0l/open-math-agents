-- Credit: @devallibus
import OMAReductions.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1
import Mathlib

-- Proof of step Mathoverflow339137.mathoverflow_339137.R1.H2.R1.H2.R1.H2:
-- No polynomial `1 + a x^2 + b x^4 + x^7` (`0 < a < 1`, `0 ≤ b < 1`) has a monic nonnegative
-- cofactor `Q` (`Q_0 = 1`, `7 < deg Q`) making a `0, 1` product.

/-!
# Refutation of the degree-7 even-support family `1 + a x^2 + b x^4 + x^7`

Passing to the reversal `P.reverse = 1 + b x^3 + a x^5 + x^7` eliminates the small-parameter
singularity completely (both interior exponents `3` and `5` are odd while the degree `7` is odd):

1. **Case `b = 0` (`1 + a x^5 + x^7`)**:
   Coefficient algebra forces `Q_2 = Q_3 = Q_7 = Q_8 = 0` and `a ≤ 1 / 2` (at degree `17`).
   - At `a = 1 / 2`, an exact dyadic integer branching tree closes all branches by degree `64`.
   - On `(0, 1 / 2)`, a kernel-verified homogeneous Bernstein branching tree over `16` intervals
     closes every branch unconditionally by degree `≤ 108`.
2. **Case `0 < b < 1` (`1 + b x^3 + a x^5 + x^7`)**:
   Coefficient algebra forces `Q_1 = Q_2 = Q_4 = Q_7 = 0`, and degree `13` satisfies the exact
   identities
   - `8 * (S_13 - 1) = (4 b + 3 a^2 - 2 a - 1)^2 + (1 - a) (3 a - 1) (1 + 3 a^2)`, giving `a ≤ 1 / 3`;
   - `S_13 - 1 = a^2 / 2 + (b - 1 / 2) (2 b + 3 a^2 - 2 a)`, giving `b < 1 / 2`.
   Writing `b = a + t a^2`, degrees `10` and `12` force `t ∈ [-1, 3]`. In `(a, t)` coordinates,
   after factoring out the leading powers of `a`, a single 2D Bernstein check certifies `S_n > 0`
   for all `14 ≤ n ≤ 25` on `[0, 1 / 3] × [-1, 3]`, and a `19`-leaf 2D Bernstein midpoint
   decision tree certifies that one of `S_12 - 1`, `S_13 - 1`, `S_26 - 1`, or
   `(S_24 - 1) + (S_26 - 1)` is strictly positive everywhere on `[0, 1 / 3] × [-1, 3]`.
-/

open Polynomial

namespace Degree7H2

-- ============================================================================
-- Section 1: Univariate integer polynomial and homogeneous Bernstein engine
-- ============================================================================

def evalZ : List ℤ → ℝ → ℝ
  | [], _ => 0
  | a :: rest, x => (a : ℝ) + x * evalZ rest x

def addList : List ℤ → List ℤ → List ℤ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: addList xs ys

def scaleList (k : ℤ) : List ℤ → List ℤ
  | [] => []
  | x :: xs => (k * x) :: scaleList k xs

def subList (xs ys : List ℤ) : List ℤ := addList xs (scaleList (-1) ys)

def trimZ : List ℤ → List ℤ
  | [] => []
  | a :: rest =>
    match trimZ rest with
    | [] => if a == 0 then [] else [a]
    | t => a :: t

def mulLin (α β : ℤ) (cs : List ℤ) : List ℤ :=
  addList (scaleList α cs ++ [0]) (0 :: scaleList β cs)

def evalHom : List ℤ → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | [c], _, _ => (c : ℝ)
  | c :: rest, u, v => (c : ℝ) * u ^ rest.length + v * evalHom rest u v

def homEvalAux (pL pU D : ℤ) : List ℤ → List ℤ × List ℤ
  | [] => ([0], [1])
  | [a] => ([a], [1])
  | a :: rest =>
    let res := homEvalAux pL pU D rest
    let pr' := mulLin D D res.2
    (addList (scaleList a pr') (mulLin pL pU res.1), pr')

def allNonneg : List ℤ → Bool
  | [] => true
  | c :: rest => decide (0 ≤ c) && allNonneg rest

def allPos : List ℤ → Bool
  | [] => false
  | [c] => decide (0 < c)
  | c :: rest => decide (0 < c) && allPos rest

def anyPos : List ℤ → Bool
  | [] => false
  | c :: rest => decide (0 < c) || anyPos rest

def lastPos : List ℤ → Bool
  | [] => false
  | [c] => decide (0 < c)
  | _ :: rest => lastPos rest

def checkPos (closedHi : Bool) (pL pU D : ℤ) (p : List ℤ) : Bool :=
  match p with
  | [] => false
  | _ =>
    let cs := (homEvalAux pL pU D p).1
    if closedHi then allNonneg cs && lastPos cs
    else allNonneg cs && anyPos cs

lemma evalZ_addList (xs ys : List ℤ) (x : ℝ) :
    evalZ (addList xs ys) x = evalZ xs x + evalZ ys x := by
  induction xs generalizing ys with
  | nil => simp [addList, evalZ]
  | cons a xs ih =>
    cases ys with
    | nil => simp [addList, evalZ]
    | cons b ys =>
      simp only [addList, evalZ, Int.cast_add, ih ys]
      ring

lemma evalZ_scaleList (k : ℤ) (xs : List ℤ) (x : ℝ) :
    evalZ (scaleList k xs) x = (k : ℝ) * evalZ xs x := by
  induction xs with
  | nil => simp [scaleList, evalZ]
  | cons a xs ih =>
    simp only [scaleList, evalZ, Int.cast_mul, ih]
    ring

lemma evalZ_subList (xs ys : List ℤ) (x : ℝ) :
    evalZ (subList xs ys) x = evalZ xs x - evalZ ys x := by
  unfold subList
  rw [evalZ_addList, evalZ_scaleList]
  norm_num
  ring

lemma evalZ_trimZ (p : List ℤ) (x : ℝ) : evalZ (trimZ p) x = evalZ p x := by
  induction p with
  | nil => rfl
  | cons a rest ih =>
    simp only [trimZ, evalZ]
    cases h : trimZ rest with
    | nil =>
      rw [h] at ih
      simp only [evalZ] at ih
      by_cases ha : a = 0
      · subst ha; simp [evalZ, ← ih]
      · have hne : (a == 0) = false := beq_false_of_ne ha
        simp [hne, evalZ, ← ih]
    | cons t ts =>
      rw [h] at ih
      change (a : ℝ) + x * evalZ (t :: ts) x = (a : ℝ) + x * evalZ rest x
      rw [ih]

lemma length_scaleList (k : ℤ) (xs : List ℤ) : (scaleList k xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [scaleList, ih]

lemma length_addList_eq {xs ys : List ℤ} (h : xs.length = ys.length) :
    (addList xs ys).length = xs.length := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [addList]
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp [addList, ih h]

lemma length_mulLin (α β : ℤ) (cs : List ℤ) : (mulLin α β cs).length = cs.length + 1 := by
  unfold mulLin
  have hlen : (scaleList α cs ++ [0]).length = (0 :: scaleList β cs).length := by
    simp [length_scaleList]
  rw [length_addList_eq hlen]
  simp [length_scaleList]

lemma evalHom_scaleList (k : ℤ) (cs : List ℤ) (u v : ℝ) :
    evalHom (scaleList k cs) u v = (k : ℝ) * evalHom cs u v := by
  induction cs with
  | nil => simp [scaleList, evalHom]
  | cons c rest ih =>
    cases rest with
    | nil => simp [scaleList, evalHom]
    | cons d rest' =>
      simp only [scaleList, evalHom, Int.cast_mul, List.length_cons, length_scaleList]
      rw [show evalHom ((k * d) :: scaleList k rest') u v =
          evalHom (scaleList k (d :: rest')) u v from rfl, ih]
      ring

lemma evalHom_addList {xs ys : List ℤ} (h : xs.length = ys.length) (u v : ℝ) :
    evalHom (addList xs ys) u v = evalHom xs u v + evalHom ys u v := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [addList, evalHom]
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      cases xs with
      | nil =>
        cases ys with
        | nil => simp [addList, evalHom]
        | cons _ _ => simp at h
      | cons x' xs' =>
        cases ys with
        | nil => simp at h
        | cons y' ys' =>
          have h1 : (x' :: xs').length = (y' :: ys').length := h
          have hl : (addList (x' :: xs') (y' :: ys')).length = (x' :: xs').length :=
            length_addList_eq h1
          simp only [addList, evalHom, Int.cast_add]
          rw [show ((x' + y') :: addList xs' ys') = addList (x' :: xs') (y' :: ys') from rfl,
            hl, h1, ih h1]
          ring

lemma evalHom_append_zero (cs : List ℤ) (h : cs ≠ []) (u v : ℝ) :
    evalHom (cs ++ [0]) u v = u * evalHom cs u v := by
  induction cs with
  | nil => contradiction
  | cons c rest ih =>
    cases rest with
    | nil => simp [evalHom]; ring
    | cons d rest' =>
      simp only [List.cons_append, evalHom, List.length_append, List.length_cons, List.length_nil]
      rw [show (d :: (rest' ++ [0])) = (d :: rest') ++ [0] from rfl, ih (List.cons_ne_nil d rest')]
      ring

lemma evalHom_cons_zero (cs : List ℤ) (h : cs ≠ []) (u v : ℝ) :
    evalHom (0 :: cs) u v = v * evalHom cs u v := by
  cases cs with
  | nil => contradiction
  | cons _ _ => simp [evalHom]

lemma evalHom_mulLin (α β : ℤ) (cs : List ℤ) (h : cs ≠ []) (u v : ℝ) :
    evalHom (mulLin α β cs) u v = ((α : ℝ) * u + (β : ℝ) * v) * evalHom cs u v := by
  unfold mulLin
  have hlen : (scaleList α cs ++ [0]).length = (0 :: scaleList β cs).length := by
    simp [length_scaleList]
  rw [evalHom_addList hlen]
  have hne1 : scaleList α cs ≠ [] := by cases cs with | nil => contradiction | cons _ _ => simp [scaleList]
  have hne2 : scaleList β cs ≠ [] := by cases cs with | nil => contradiction | cons _ _ => simp [scaleList]
  rw [evalHom_append_zero _ hne1, evalHom_cons_zero _ hne2, evalHom_scaleList, evalHom_scaleList]
  ring

lemma homEvalAux_spec (pL pU D : ℤ) (p : List ℤ) {u v x : ℝ}
    (huv : u + v = 1) (hx : (D : ℝ) * x = (pL : ℝ) * u + (pU : ℝ) * v) :
    let res := homEvalAux pL pU D p
    res.1.length = res.2.length ∧ res.1 ≠ [] ∧ res.2 ≠ [] ∧
    res.2.length = max 1 p.length ∧
    evalHom res.2 u v = (D : ℝ) ^ (res.2.length - 1) ∧
    evalHom res.1 u v = (D : ℝ) ^ (res.2.length - 1) * evalZ p x := by
  induction p with
  | nil => simp [homEvalAux, evalHom, evalZ]
  | cons a rest ih =>
    cases rest with
    | nil => simp [homEvalAux, evalHom, evalZ]
    | cons r rs =>
      obtain ⟨hlen, hne1, hne2, hlenP, hP, hH⟩ := ih
      simp only [homEvalAux]
      set res := homEvalAux pL pU D (r :: rs)
      have hlen_mul : (scaleList a (mulLin D D res.2)).length = (mulLin pL pU res.1).length := by
        rw [length_scaleList, length_mulLin, length_mulLin, hlen]
      have hne_pr' : mulLin D D res.2 ≠ [] := by
        intro h0; have := congrArg List.length h0; rw [length_mulLin] at this; simp at this
      have hlen_out : (addList (scaleList a (mulLin D D res.2)) (mulLin pL pU res.1)).length =
          (mulLin D D res.2).length := by
        rw [length_addList_eq hlen_mul, length_scaleList]
      have hne_out : addList (scaleList a (mulLin D D res.2)) (mulLin pL pU res.1) ≠ [] := by
        intro h0; have := congrArg List.length h0; rw [hlen_out, length_mulLin] at this; simp at this
      have hlenP' : (mulLin D D res.2).length = max 1 (a :: r :: rs).length := by
        rw [length_mulLin, hlenP]; simp
      have hpos_len : 1 ≤ res.2.length := by
        cases h2 : res.2 with | nil => exact absurd h2 hne2 | cons _ _ => simp
      have hexp : (mulLin D D res.2).length - 1 = (res.2.length - 1) + 1 := by
        rw [length_mulLin]; omega
      have hP' : evalHom (mulLin D D res.2) u v = (D : ℝ) ^ ((mulLin D D res.2).length - 1) := by
        rw [evalHom_mulLin D D res.2 hne2, hP, hexp, pow_succ]
        have : (D : ℝ) * u + (D : ℝ) * v = (D : ℝ) := by linear_combination (D : ℝ) * huv
        rw [this]; ring
      have hH' : evalHom (addList (scaleList a (mulLin D D res.2)) (mulLin pL pU res.1)) u v =
          (D : ℝ) ^ ((mulLin D D res.2).length - 1) * evalZ (a :: r :: rs) x := by
        rw [evalHom_addList hlen_mul, evalHom_scaleList, hP', evalHom_mulLin pL pU res.1 hne1,
          hH, hexp, pow_succ]
        rw [show evalZ (a :: r :: rs) x = (a : ℝ) + x * evalZ (r :: rs) x from rfl]
        have : ((pL : ℝ) * u + (pU : ℝ) * v) * ((D : ℝ) ^ (res.2.length - 1) * evalZ (r :: rs) x) =
            (D : ℝ) ^ (res.2.length - 1) * (D : ℝ) * (x * evalZ (r :: rs) x) := by
          rw [← hx]; ring
        linarith
      exact ⟨hlen_out, hne_out, hne_pr', hlenP', hP', hH'⟩

lemma evalHom_nonneg_of_allNonneg {cs : List ℤ} (hnn : allNonneg cs = true)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) : 0 ≤ evalHom cs u v := by
  induction cs with
  | nil => simp [evalHom]
  | cons c rest ih =>
    simp only [allNonneg, Bool.and_eq_true, decide_eq_true_eq] at hnn
    have hc : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hnn.1
    cases rest with
    | nil => simpa [evalHom] using hc
    | cons d rest' =>
      simp only [evalHom]
      have hrec := ih hnn.2
      nlinarith [mul_nonneg hc (pow_nonneg hu (d :: rest').length), mul_nonneg hv hrec]

lemma evalHom_pos_of_lastPos {cs : List ℤ} (hnn : allNonneg cs = true) (hlast : lastPos cs = true)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 < v) : 0 < evalHom cs u v := by
  induction cs with
  | nil => simp [lastPos] at hlast
  | cons c rest ih =>
    simp only [allNonneg, Bool.and_eq_true, decide_eq_true_eq] at hnn
    cases rest with
    | nil =>
      simp only [lastPos, decide_eq_true_eq] at hlast
      simp only [evalHom]
      exact_mod_cast hlast
    | cons d rest' =>
      simp only [lastPos] at hlast
      simp only [evalHom]
      have hrec : 0 < evalHom (d :: rest') u v := ih hnn.2 hlast
      have hc : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hnn.1
      have h1 : 0 ≤ (c : ℝ) * u ^ (d :: rest').length := mul_nonneg hc (pow_nonneg hu _)
      have h2 : 0 < v * evalHom (d :: rest') u v := mul_pos hv hrec
      linarith

lemma evalHom_pos_of_anyPos {cs : List ℤ} (hnn : allNonneg cs = true) (hany : anyPos cs = true)
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : 0 < evalHom cs u v := by
  induction cs with
  | nil => simp [anyPos] at hany
  | cons c rest ih =>
    simp only [allNonneg, Bool.and_eq_true, decide_eq_true_eq] at hnn
    simp only [anyPos, Bool.or_eq_true, decide_eq_true_eq] at hany
    cases rest with
    | nil =>
      rcases hany with hc | hnil
      · simp only [evalHom]; exact_mod_cast hc
      · simp [anyPos] at hnil
    | cons d rest' =>
      simp only [evalHom]
      have hc0 : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hnn.1
      have hrec0 : 0 ≤ evalHom (d :: rest') u v := evalHom_nonneg_of_allNonneg hnn.2 hu.le hv.le
      rcases hany with hc | hrest
      · have hc' : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
        have h1 : 0 < (c : ℝ) * u ^ (d :: rest').length := mul_pos hc' (pow_pos hu _)
        have h2 : 0 ≤ v * evalHom (d :: rest') u v := mul_nonneg hv.le hrec0
        linarith
      · have hrec : 0 < evalHom (d :: rest') u v := ih hnn.2 hrest
        have h1 : 0 ≤ (c : ℝ) * u ^ (d :: rest').length := mul_nonneg hc0 (pow_nonneg hu.le _)
        have h2 : 0 < v * evalHom (d :: rest') u v := mul_pos hv hrec
        linarith

lemma evalHom_pos_of_allPos {cs : List ℤ} (hpos : allPos cs = true)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : 0 < u ∨ 0 < v) : 0 < evalHom cs u v := by
  induction cs with
  | nil => simp [allPos] at hpos
  | cons c rest ih =>
    cases rest with
    | nil =>
      simp only [allPos, decide_eq_true_eq] at hpos
      simp only [evalHom]
      exact_mod_cast hpos
    | cons d rest' =>
      simp only [allPos, Bool.and_eq_true, decide_eq_true_eq] at hpos
      have hc : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hpos.1
      have hrec : 0 < evalHom (d :: rest') u v := ih hpos.2
      simp only [evalHom]
      rcases huv with hu' | hv'
      · have h1 : 0 < (c : ℝ) * u ^ (d :: rest').length := mul_pos hc (pow_pos hu' _)
        have h2 : 0 ≤ v * evalHom (d :: rest') u v := mul_nonneg hv hrec.le
        linarith
      · have h1 : 0 ≤ (c : ℝ) * u ^ (d :: rest').length := mul_nonneg hc.le (pow_nonneg hu _)
        have h2 : 0 < v * evalHom (d :: rest') u v := mul_pos hv' hrec
        linarith

lemma evalZ_pos_of_checkPos {closedHi : Bool} {pL pU D : ℤ} (hD : 0 < D) (hLU : pL < pU)
    {p : List ℤ} (hok : checkPos closedHi pL pU D p = true) {x : ℝ}
    (hlo : (pL : ℝ) / (D : ℝ) < x)
    (hhi : if closedHi then x ≤ (pU : ℝ) / (D : ℝ) else x < (pU : ℝ) / (D : ℝ)) :
    0 < evalZ p x := by
  cases p with
  | nil => simp [checkPos] at hok
  | cons a rest =>
    simp only [checkPos] at hok
    have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
    have hLU' : (pL : ℝ) < (pU : ℝ) := by exact_mod_cast hLU
    have hdiff : (0 : ℝ) < (pU : ℝ) - (pL : ℝ) := by linarith
    set u : ℝ := ((pU : ℝ) - (D : ℝ) * x) / ((pU : ℝ) - (pL : ℝ))
    set v : ℝ := ((D : ℝ) * x - (pL : ℝ)) / ((pU : ℝ) - (pL : ℝ))
    have hDx_gt : (pL : ℝ) < (D : ℝ) * x := by
      have := (div_lt_iff₀ hDpos).mp hlo; linarith
    have hv : 0 < v := div_pos (by linarith) hdiff
    have huv : u + v = 1 := by dsimp [u, v]; field_simp [hdiff.ne']; ring
    have hx : (D : ℝ) * x = (pL : ℝ) * u + (pU : ℝ) * v := by
      dsimp [u, v]; field_simp [hdiff.ne']; ring
    obtain ⟨-, -, -, -, -, hH⟩ := homEvalAux_spec pL pU D (a :: rest) huv hx
    have hDpow : 0 < (D : ℝ) ^ ((homEvalAux pL pU D (a :: rest)).2.length - 1) := pow_pos hDpos _
    cases closedHi with
    | true =>
      simp only [↓reduceIte, Bool.and_eq_true] at hok hhi
      have hDx_le : (D : ℝ) * x ≤ (pU : ℝ) := by
        have := (le_div_iff₀ hDpos).mp hhi; linarith
      have hu : 0 ≤ u := div_nonneg (by linarith) hdiff.le
      have hpos := evalHom_pos_of_lastPos hok.1 hok.2 hu hv
      rw [hH] at hpos
      nlinarith
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hok hhi
      have hDx_lt : (D : ℝ) * x < (pU : ℝ) := by
        have := (lt_div_iff₀ hDpos).mp hhi; linarith
      have hu : 0 < u := div_pos (by linarith) hdiff
      have hpos := evalHom_pos_of_anyPos hok.1 hok.2 hu hv
      rw [hH] at hpos
      nlinarith

-- ============================================================================
-- Section 2: Case b = 0 (`1 + a x^5 + x^7`)
-- ============================================================================

def isInitZeroB0 (n : ℕ) : Bool :=
  n == 2 || n == 3 || n == 7 || n == 8

/-- Branching Bernstein tree verifier for `1 + a x^5 + x^7` on `(pL / D, pU / D]` (or `)`).
`hist` holds `[u_{n-1}, ..., u_{n-7}]` (truncated to length ≤ 7). -/
def checkTreeB0 (closedHi : Bool) (pL pU D : ℤ) : ℕ → ℕ → List (List ℤ) → Bool
  | 0, _, _ => false
  | fuel + 1, n, hist =>
    let term5 := if 5 ≤ n then 0 :: hist.getD 4 [] else []
    let term7 := if 7 ≤ n then hist.getD 6 [] else []
    let s := trimZ (addList term5 term7)
    if checkPos closedHi pL pU D (trimZ (subList s [1])) then true
    else if isInitZeroB0 n then
      checkTreeB0 closedHi pL pU D fuel (n + 1) (([] :: hist).take 7)
    else if s.isEmpty then
      checkTreeB0 closedHi pL pU D fuel (n + 1) (([] :: hist).take 7) &&
      checkTreeB0 closedHi pL pU D fuel (n + 1) (([1] :: hist).take 7)
    else if checkPos closedHi pL pU D s then
      checkTreeB0 closedHi pL pU D fuel (n + 1) ((trimZ (subList [1] s) :: hist).take 7)
    else false

/-- Exact dyadic scaled-integer branching tree verifier at `a = 1 / 2` (scale `16384 = 2^14`). -/
def checkTreeHalf : ℕ → ℕ → List ℤ → Bool
  | 0, _, _ => false
  | fuel + 1, n, hist =>
    let x5 : ℤ := hist.getD 4 0
    if 5 ≤ n && decide (x5 % 2 ≠ 0) then false
    else
      let term5 : ℤ := if 5 ≤ n then x5 / 2 else 0
      let term7 : ℤ := if 7 ≤ n then hist.getD 6 0 else 0
      let s : ℤ := term5 + term7
      if decide (16384 < s) then true
      else if isInitZeroB0 n then
        checkTreeHalf fuel (n + 1) ((0 :: hist).take 7)
      else if decide (s = 0) then
        checkTreeHalf fuel (n + 1) ((0 :: hist).take 7) &&
        checkTreeHalf fuel (n + 1) ((16384 :: hist).take 7)
      else if decide (0 < s) then
        checkTreeHalf fuel (n + 1) (((16384 - s) :: hist).take 7)
      else false

lemma hist_getD_take {α : Type*} [Inhabited α] (x : α) (xs : List α) {k : ℕ} (hk : k < 7) :
    ((x :: xs).take 7).getD k default = (x :: xs).getD k default := by
  cases k with
  | zero => rfl
  | succ j =>
    have hj : j < 6 := by omega
    simp [List.getD_eq_getElem?_getD, hj]

lemma checkTreeB0_sound {closedHi : Bool} {pL pU D : ℤ} (hD : 0 < D) (hLU : pL < pU)
    {a : ℝ} (hlo : (pL : ℝ) / (D : ℝ) < a)
    (hhi : if closedHi then a ≤ (pU : ℝ) / (D : ℝ) else a < (pU : ℝ) / (D : ℝ))
    {q : ℕ → ℝ} (hqnn : ∀ n, 0 ≤ q n)
    (hrel : ∀ n, 1 ≤ n →
      q n + (if 5 ≤ n then a * q (n - 5) else 0) + (if 7 ≤ n then q (n - 7) else 0) = 0 ∨
      q n + (if 5 ≤ n then a * q (n - 5) else 0) + (if 7 ≤ n then q (n - 7) else 0) = 1)
    (hinitZ : ∀ n, isInitZeroB0 n = true → q n = 0) :
    ∀ (fuel n : ℕ) (hist : List (List ℤ)),
      1 ≤ n →
      (∀ k < 7, k < n → q (n - 1 - k) = evalZ (hist.getD k []) a) →
      checkTreeB0 closedHi pL pU D fuel n hist = true → False := by
  intro fuel
  induction fuel with
  | zero => intro n hist _ _ h; simp [checkTreeB0] at h
  | succ fuel ih =>
    intro n hist hn1 hmatch hchk
    simp only [checkTreeB0] at hchk
    set term5 := if 5 ≤ n then 0 :: hist.getD 4 [] else []
    set term7 := if 7 ≤ n then hist.getD 6 [] else []
    set s := trimZ (addList term5 term7)
    have hs_eq : evalZ s a =
        (if 5 ≤ n then a * q (n - 5) else 0) + (if 7 ≤ n then q (n - 7) else 0) := by
      simp only [s, term5, term7, evalZ_trimZ, evalZ_addList]
      have h5 : evalZ (if 5 ≤ n then 0 :: hist.getD 4 [] else []) a =
          if 5 ≤ n then a * q (n - 5) else 0 := by
        split_ifs with h5n
        · have hm := hmatch 4 (by omega) (by omega)
          have heq : n - 1 - 4 = n - 5 := by omega
          rw [heq] at hm
          simp only [evalZ, Int.cast_zero, zero_add]
          rw [hm]
        · simp [evalZ]
      have h7 : evalZ (if 7 ≤ n then hist.getD 6 [] else []) a =
          if 7 ≤ n then q (n - 7) else 0 := by
        split_ifs with h7n
        · have hm := hmatch 6 (by omega) (by omega)
          have heq : n - 1 - 6 = n - 7 := by omega
          rw [heq] at hm
          exact hm.symm
        · simp [evalZ]
      rw [h5, h7]
    have hstep_match : ∀ (u : List ℤ), q n = evalZ u a →
        ∀ k < 7, k < n + 1 → q (n + 1 - 1 - k) = evalZ (((u :: hist).take 7).getD k []) a := by
      intro u hu k hk7 hkn
      have htake : ((u :: hist).take 7).getD k [] = (u :: hist).getD k [] :=
        hist_getD_take u hist hk7
      rw [htake]
      cases k with
      | zero => simpa using hu
      | succ j =>
        have h1 : n + 1 - 1 - (j + 1) = n - 1 - j := by omega
        rw [h1, List.getD_cons_succ]
        exact hmatch j (by omega) (by omega)
    by_cases hkill : checkPos closedHi pL pU D (trimZ (subList s [1])) = true
    · have hpos := evalZ_pos_of_checkPos hD hLU hkill hlo hhi
      rw [evalZ_trimZ, evalZ_subList, hs_eq] at hpos
      simp only [evalZ, Int.cast_one, mul_zero, add_zero] at hpos
      have hr := hrel n hn1
      have hqn := hqnn n
      rcases hr with h0 | h1 <;> linarith
    rw [if_neg hkill] at hchk
    by_cases hiz : isInitZeroB0 n = true
    · rw [if_pos hiz] at hchk
      have hqn0 : q n = evalZ [] a := by rw [hinitZ n hiz]; rfl
      exact ih (n + 1) (([] :: hist).take 7) (by omega) (hstep_match [] hqn0) hchk
    rw [if_neg hiz] at hchk
    by_cases hemp : s.isEmpty = true
    · rw [if_pos hemp, Bool.and_eq_true] at hchk
      have hs_nil : s = [] := List.isEmpty_iff.mp hemp
      have hs0 : (if 5 ≤ n then a * q (n - 5) else 0) + (if 7 ≤ n then q (n - 7) else 0) = 0 := by
        rw [← hs_eq, hs_nil]; rfl
      have hr := hrel n hn1
      rw [add_assoc, hs0, add_zero] at hr
      rcases hr with hq0 | hq1
      · exact ih (n + 1) (([] :: hist).take 7) (by omega)
          (hstep_match [] (by rw [hq0]; rfl)) hchk.1
      · exact ih (n + 1) (([1] :: hist).take 7) (by omega)
          (hstep_match [1] (by rw [hq1]; simp [evalZ])) hchk.2
    rw [if_neg hemp] at hchk
    by_cases hposS : checkPos closedHi pL pU D s = true
    · rw [if_pos hposS] at hchk
      have hs_pos : 0 < evalZ s a := evalZ_pos_of_checkPos hD hLU hposS hlo hhi
      rw [hs_eq] at hs_pos
      have hr := hrel n hn1
      have hqn := hqnn n
      have hr1 : q n + ((if 5 ≤ n then a * q (n - 5) else 0) + (if 7 ≤ n then q (n - 7) else 0)) = 1 := by
        rcases hr with h0 | h1 <;> linarith
      have hqn_eq : q n = evalZ (trimZ (subList [1] s)) a := by
        rw [evalZ_trimZ, evalZ_subList, hs_eq]
        simp only [evalZ, Int.cast_one, mul_zero, add_zero]
        linarith
      exact ih (n + 1) ((trimZ (subList [1] s) :: hist).take 7) (by omega)
        (hstep_match _ hqn_eq) hchk
    · rw [if_neg hposS] at hchk
      simp at hchk

lemma checkTreeHalf_sound {q : ℕ → ℝ} (hqnn : ∀ n, 0 ≤ q n)
    (hrel : ∀ n, 1 ≤ n →
      q n + (if 5 ≤ n then (1 / 2 : ℝ) * q (n - 5) else 0) + (if 7 ≤ n then q (n - 7) else 0) = 0 ∨
      q n + (if 5 ≤ n then (1 / 2 : ℝ) * q (n - 5) else 0) + (if 7 ≤ n then q (n - 7) else 0) = 1)
    (hinitZ : ∀ n, isInitZeroB0 n = true → q n = 0) :
    ∀ (fuel n : ℕ) (hist : List ℤ),
      1 ≤ n →
      (∀ k < 7, k < n → (16384 : ℝ) * q (n - 1 - k) = (hist.getD k 0 : ℝ)) →
      checkTreeHalf fuel n hist = true → False := by
  intro fuel
  induction fuel with
  | zero => intro n hist _ _ h; simp [checkTreeHalf] at h
  | succ fuel ih =>
    intro n hist hn1 hmatch hchk
    simp only [checkTreeHalf] at hchk
    set x5 : ℤ := hist.getD 4 0
    by_cases hodd : (5 ≤ n && decide (x5 % 2 ≠ 0)) = true
    · rw [if_pos hodd] at hchk; simp at hchk
    rw [if_neg hodd] at hchk
    set term5 : ℤ := if 5 ≤ n then x5 / 2 else 0
    set term7 : ℤ := if 7 ≤ n then hist.getD 6 0 else 0
    set s : ℤ := term5 + term7
    have hs_eq : (s : ℝ) = (16384 : ℝ) *
        ((if 5 ≤ n then (1 / 2 : ℝ) * q (n - 5) else 0) + (if 7 ≤ n then q (n - 7) else 0)) := by
      simp only [s, term5, term7, Int.cast_add]
      have h5 : ((if 5 ≤ n then x5 / 2 else 0 : ℤ) : ℝ) =
          (16384 : ℝ) * (if 5 ≤ n then (1 / 2 : ℝ) * q (n - 5) else 0) := by
        split_ifs with h5n
        · have heven : x5 % 2 = 0 := by
            by_contra hne
            apply hodd
            simp [h5n, hne]
          have hdiv : 2 * (x5 / 2) = x5 := by omega
          have hdivR : (2 : ℝ) * ((x5 / 2 : ℤ) : ℝ) = (x5 : ℝ) := by exact_mod_cast hdiv
          have hm := hmatch 4 (by omega) (by omega)
          have heq : n - 1 - 4 = n - 5 := by omega
          rw [heq] at hm
          linarith
        · simp
      have h7 : ((if 7 ≤ n then hist.getD 6 0 else 0 : ℤ) : ℝ) =
          (16384 : ℝ) * (if 7 ≤ n then q (n - 7) else 0) := by
        split_ifs with h7n
        · have hm := hmatch 6 (by omega) (by omega)
          have heq : n - 1 - 6 = n - 7 := by omega
          rw [heq] at hm
          exact hm.symm
        · simp
      rw [h5, h7]; ring
    have hstep_match : ∀ (u : ℤ), (16384 : ℝ) * q n = (u : ℝ) →
        ∀ k < 7, k < n + 1 → (16384 : ℝ) * q (n + 1 - 1 - k) = (((u :: hist).take 7).getD k 0 : ℝ) := by
      intro u hu k hk7 hkn
      have htake : ((u :: hist).take 7).getD k 0 = (u :: hist).getD k 0 :=
        hist_getD_take u hist hk7
      rw [htake]
      cases k with
      | zero => simpa using hu
      | succ j =>
        have h1 : n + 1 - 1 - (j + 1) = n - 1 - j := by omega
        rw [h1, List.getD_cons_succ]
        exact hmatch j (by omega) (by omega)
    by_cases hkill : (16384 : ℤ) < s
    · have hgt : (16384 : ℝ) < (s : ℝ) := by exact_mod_cast hkill
      rw [hs_eq] at hgt
      have hr := hrel n hn1
      have hqn := hqnn n
      rcases hr with h0 | h1 <;> linarith
    have hkill' : decide ((16384 : ℤ) < s) = false := decide_eq_false hkill
    simp only [hkill', Bool.false_eq_true, ↓reduceIte] at hchk
    by_cases hiz : isInitZeroB0 n = true
    · rw [if_pos hiz] at hchk
      exact ih (n + 1) ((0 :: hist).take 7) (by omega)
        (hstep_match 0 (by simp [hinitZ n hiz])) hchk
    rw [if_neg hiz] at hchk
    by_cases hs0 : s = 0
    · have hs0' : decide (s = 0) = true := decide_eq_true hs0
      simp only [hs0', ↓reduceIte, Bool.and_eq_true] at hchk
      have hs0r : (if 5 ≤ n then (1 / 2 : ℝ) * q (n - 5) else 0) +
          (if 7 ≤ n then q (n - 7) else 0) = 0 := by
        have h0 : (s : ℝ) = 0 := by exact_mod_cast hs0
        rw [hs_eq] at h0; linarith
      have hr := hrel n hn1
      rw [add_assoc, hs0r, add_zero] at hr
      rcases hr with hq0 | hq1
      · exact ih (n + 1) ((0 :: hist).take 7) (by omega)
          (hstep_match 0 (by simp [hq0])) hchk.1
      · exact ih (n + 1) ((16384 :: hist).take 7) (by omega)
          (hstep_match 16384 (by simp [hq1])) hchk.2
    have hs0' : decide (s = 0) = false := decide_eq_false hs0
    simp only [hs0', Bool.false_eq_true, ↓reduceIte] at hchk
    by_cases hpos : (0 : ℤ) < s
    · have hpos' : decide ((0 : ℤ) < s) = true := decide_eq_true hpos
      simp only [hpos', ↓reduceIte] at hchk
      have hposr : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hpos
      rw [hs_eq] at hposr
      have hr := hrel n hn1
      have hqn := hqnn n
      have hr1 : q n + ((if 5 ≤ n then (1 / 2 : ℝ) * q (n - 5) else 0) +
          (if 7 ≤ n then q (n - 7) else 0)) = 1 := by
        rcases hr with h0 | h1 <;> linarith
      have hqn_eq : (16384 : ℝ) * q n = ((16384 - s : ℤ) : ℝ) := by
        push_cast; rw [hs_eq]; linarith
      exact ih (n + 1) (((16384 - s) :: hist).take 7) (by omega)
        (hstep_match (16384 - s) hqn_eq) hchk
    · have hpos' : decide ((0 : ℤ) < s) = false := decide_eq_false hpos
      simp only [hpos', Bool.false_eq_true, ↓reduceIte] at hchk

/-- Unconditional elimination for `1 + a x^5 + x^7`: `q 2 = q 3 = q 7 = q 8 = 0` and `a ≤ 1 / 2`. -/
lemma b0_init {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {q : ℕ → ℝ}
    (hqnn : ∀ n, 0 ≤ q n) (hq0 : q 0 = 1)
    (hrel : ∀ n, 1 ≤ n →
      q n + (if 5 ≤ n then a * q (n - 5) else 0) + (if 7 ≤ n then q (n - 7) else 0) = 0 ∨
      q n + (if 5 ≤ n then a * q (n - 5) else 0) + (if 7 ≤ n then q (n - 7) else 0) = 1) :
    a ≤ 1 / 2 ∧ (∀ n, isInitZeroB0 n = true → q n = 0) := by
  have hq7_2 : q 7 = 0 ∧ q 2 = 0 := by
    have h7 := hrel 7 (by omega)
    simp only [show (5 : ℕ) ≤ 7 by omega, show (7 : ℕ) ≤ 7 by omega, ↓reduceIte,
      show 7 - 5 = 2 by rfl, show 7 - 7 = 0 by rfl, hq0] at h7
    have h2nn := hqnn 2
    have h7nn := hqnn 7
    have haq2 : a * q 2 = 0 := by
      have := mul_nonneg ha0.le h2nn
      rcases h7 with h | h <;> linarith
    exact ⟨by rcases h7 with h | h <;> linarith, (mul_eq_zero.mp haq2).resolve_left ha0.ne'⟩
  obtain ⟨hq7, hq2⟩ := hq7_2
  have hq5 : q 5 = 1 - a := by
    have h5 := hrel 5 (by omega)
    simp only [show (5 : ℕ) ≤ 5 by omega, show ¬((7 : ℕ) ≤ 5) by omega, ↓reduceIte,
      show 5 - 5 = 0 by rfl, hq0, mul_one, add_zero] at h5
    have := hqnn 5
    rcases h5 with h | h <;> linarith
  have hq3 : q 3 = 0 := by
    have h3 := hrel 3 (by omega)
    simp only [show ¬((5 : ℕ) ≤ 3) by omega, show ¬((7 : ℕ) ≤ 3) by omega, ↓reduceIte,
      add_zero] at h3
    rcases h3 with h | h
    · exact h
    · exfalso
      have h10 := hrel 10 (by omega)
      simp only [show (5 : ℕ) ≤ 10 by omega, show (7 : ℕ) ≤ 10 by omega, ↓reduceIte,
        show 10 - 5 = 5 by rfl, show 10 - 7 = 3 by rfl, hq5, h] at h10
      have h10nn := hqnn 10
      have hpos : 0 < a * (1 - a) := mul_pos ha0 (by linarith)
      rcases h10 with h' | h' <;> linarith
  have hq10 : q 10 = 1 - a + a ^ 2 := by
    have h10 := hrel 10 (by omega)
    simp only [show (5 : ℕ) ≤ 10 by omega, show (7 : ℕ) ≤ 10 by omega, ↓reduceIte,
      show 10 - 5 = 5 by rfl, show 10 - 7 = 3 by rfl, hq5, hq3, add_zero] at h10
    have h10nn := hqnn 10
    have hpos : 0 < a * (1 - a) := mul_pos ha0 (by linarith)
    rcases h10 with h | h <;> nlinarith
  have hq12 : q 12 = a := by
    have h12 := hrel 12 (by omega)
    simp only [show (5 : ℕ) ≤ 12 by omega, show (7 : ℕ) ≤ 12 by omega, ↓reduceIte,
      show 12 - 5 = 7 by rfl, show 12 - 7 = 5 by rfl, hq7, hq5, mul_zero, add_zero] at h12
    have h12nn := hqnn 12
    rcases h12 with h | h <;> linarith
  have ha_half : a ≤ 1 / 2 := by
    have h17 := hrel 17 (by omega)
    simp only [show (5 : ℕ) ≤ 17 by omega, show (7 : ℕ) ≤ 17 by omega, ↓reduceIte,
      show 17 - 5 = 12 by rfl, show 17 - 7 = 10 by rfl, hq12, hq10] at h17
    have h17nn := hqnn 17
    rcases h17 with h | h <;> nlinarith
  have hq8 : q 8 = 0 := by
    have h1 := hrel 1 (by omega)
    simp only [show ¬((5 : ℕ) ≤ 1) by omega, show ¬((7 : ℕ) ≤ 1) by omega, ↓reduceIte,
      add_zero] at h1
    have h8 := hrel 8 (by omega)
    simp only [show (5 : ℕ) ≤ 8 by omega, show (7 : ℕ) ≤ 8 by omega, ↓reduceIte,
      show 8 - 5 = 3 by rfl, show 8 - 7 = 1 by rfl, hq3, mul_zero, add_zero] at h8
    have h8nn := hqnn 8
    rcases h1 with hq1z | hq1o
    · rw [hq1z, add_zero] at h8
      rcases h8 with h | h
      · exact h
      · exfalso
        have h15 := hrel 15 (by omega)
        simp only [show (5 : ℕ) ≤ 15 by omega, show (7 : ℕ) ≤ 15 by omega, ↓reduceIte,
          show 15 - 5 = 10 by rfl, show 15 - 7 = 8 by rfl, hq10, h] at h15
        have h15nn := hqnn 15
        have hpos : 0 < a * (1 - a + a ^ 2) := mul_pos ha0 (by nlinarith [sq_nonneg (a - 1 / 2)])
        rcases h15 with h' | h' <;> linarith
    · rw [hq1o] at h8
      rcases h8 with h | h <;> linarith
  refine ⟨ha_half, ?_⟩
  intro n hiz
  have hc : n = 2 ∨ n = 3 ∨ n = 7 ∨ n = 8 := by
    unfold isInitZeroB0 at hiz
    simp only [Bool.or_eq_true, beq_iff_eq] at hiz
    omega
  rcases hc with rfl | rfl | rfl | rfl <;> assumption

-- Kernel-verified certificates for Case b = 0 (`1 + a x^5 + x^7`)

set_option maxHeartbeats 2000000 in
lemma certB0_half : checkTreeHalf 70 1 [16384] = true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
lemma certB0_01 : checkTreeB0 true 0 1 8 115 1 [[1]] = true := by decide
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
lemma certB0_02 : checkTreeB0 true 2 3 16 115 1 [[1]] = true := by decide
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
lemma certB0_03 : checkTreeB0 true 48 67 256 115 1 [[1]] = true := by decide
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
lemma certB0_04 : checkTreeB0 true 67 70 256 115 1 [[1]] = true := by decide
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
lemma certB0_05 : checkTreeB0 true 140 149 512 115 1 [[1]] = true := by decide
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
lemma certB0_06 : checkTreeB0 true 149 166 512 115 1 [[1]] = true := by decide
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
lemma certB0_07 : checkTreeB0 true 83 90 256 115 1 [[1]] = true := by decide
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
lemma certB0_08 : checkTreeB0 true 45 46 128 115 1 [[1]] = true := by decide
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
lemma certB0_09 : checkTreeB0 true 23 24 64 115 1 [[1]] = true := by decide
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
lemma certB0_10 : checkTreeB0 true 24 25 64 115 1 [[1]] = true := by decide
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
lemma certB0_11 : checkTreeB0 true 25 26 64 115 1 [[1]] = true := by decide
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
lemma certB0_12 : checkTreeB0 true 26 27 64 115 1 [[1]] = true := by decide
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
lemma certB0_13 : checkTreeB0 true 27 28 64 115 1 [[1]] = true := by decide
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
lemma certB0_14 : checkTreeB0 true 14 15 32 115 1 [[1]] = true := by decide
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
lemma certB0_15 : checkTreeB0 true 30 31 64 115 1 [[1]] = true := by decide
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
lemma certB0_16 : checkTreeB0 false 31 32 64 115 1 [[1]] = true := by decide

lemma b0_false {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {q : ℕ → ℝ}
    (hqnn : ∀ n, 0 ≤ q n) (hq0 : q 0 = 1)
    (hrel : ∀ n, 1 ≤ n →
      q n + (if 5 ≤ n then a * q (n - 5) else 0) + (if 7 ≤ n then q (n - 7) else 0) = 0 ∨
      q n + (if 5 ≤ n then a * q (n - 5) else 0) + (if 7 ≤ n then q (n - 7) else 0) = 1) : False := by
  obtain ⟨ha_half, hinitZ⟩ := b0_init ha0 ha1 hqnn hq0 hrel
  have hm0 : ∀ k < 7, k < 1 → q (1 - 1 - k) = evalZ (([[1]] : List (List ℤ)).getD k []) a := by
    intro k _ hk1
    have hk0 : k = 0 := by omega
    subst hk0; simp [hq0, evalZ]
  rcases eq_or_lt_of_le ha_half with rfl | ha_lt
  · have hm0q : ∀ k < 7, k < 1 → (16384 : ℝ) * q (1 - 1 - k) = (([16384] : List ℤ).getD k 0 : ℝ) := by
      intro k _ hk1
      have hk0 : k = 0 := by omega
      subst hk0; simp [hq0]
    exact checkTreeHalf_sound hqnn hrel hinitZ 70 1 [16384] (by omega) hm0q certB0_half
  by_cases h1 : a ≤ 1 / 8
  · exact checkTreeB0_sound (by norm_num) (by norm_num) (by norm_num; linarith)
      (by simp; linarith) hqnn hrel hinitZ 115 1 [[1]] (by omega) hm0 certB0_01
  by_cases h2 : a ≤ 3 / 16
  · exact checkTreeB0_sound (by norm_num) (by norm_num) (by norm_num; linarith)
      (by simp; linarith) hqnn hrel hinitZ 115 1 [[1]] (by omega) hm0 certB0_02
  by_cases h3 : a ≤ 67 / 256
  · exact checkTreeB0_sound (by norm_num) (by norm_num) (by norm_num; linarith)
      (by simp; linarith) hqnn hrel hinitZ 115 1 [[1]] (by omega) hm0 certB0_03
  by_cases h4 : a ≤ 70 / 256
  · exact checkTreeB0_sound (by norm_num) (by norm_num) (by norm_num; linarith)
      (by simp; linarith) hqnn hrel hinitZ 115 1 [[1]] (by omega) hm0 certB0_04
  by_cases h5 : a ≤ 149 / 512
  · exact checkTreeB0_sound (by norm_num) (by norm_num) (by norm_num; linarith)
      (by simp; linarith) hqnn hrel hinitZ 115 1 [[1]] (by omega) hm0 certB0_05
  by_cases h6 : a ≤ 166 / 512
  · exact checkTreeB0_sound (by norm_num) (by norm_num) (by norm_num; linarith)
      (by simp; linarith) hqnn hrel hinitZ 115 1 [[1]] (by omega) hm0 certB0_06
  by_cases h7 : a ≤ 90 / 256
  · exact checkTreeB0_sound (by norm_num) (by norm_num) (by norm_num; linarith)
      (by simp; linarith) hqnn hrel hinitZ 115 1 [[1]] (by omega) hm0 certB0_07
  by_cases h8 : a ≤ 46 / 128
  · exact checkTreeB0_sound (by norm_num) (by norm_num) (by norm_num; linarith)
      (by simp; linarith) hqnn hrel hinitZ 115 1 [[1]] (by omega) hm0 certB0_08
  by_cases h9 : a ≤ 24 / 64
  · exact checkTreeB0_sound (by norm_num) (by norm_num) (by norm_num; linarith)
      (by simp; linarith) hqnn hrel hinitZ 115 1 [[1]] (by omega) hm0 certB0_09
  by_cases h10 : a ≤ 25 / 64
  · exact checkTreeB0_sound (by norm_num) (by norm_num) (by norm_num; linarith)
      (by simp; linarith) hqnn hrel hinitZ 115 1 [[1]] (by omega) hm0 certB0_10
  by_cases h11 : a ≤ 26 / 64
  · exact checkTreeB0_sound (by norm_num) (by norm_num) (by norm_num; linarith)
      (by simp; linarith) hqnn hrel hinitZ 115 1 [[1]] (by omega) hm0 certB0_11
  by_cases h12 : a ≤ 27 / 64
  · exact checkTreeB0_sound (by norm_num) (by norm_num) (by norm_num; linarith)
      (by simp; linarith) hqnn hrel hinitZ 115 1 [[1]] (by omega) hm0 certB0_12
  by_cases h13 : a ≤ 28 / 64
  · exact checkTreeB0_sound (by norm_num) (by norm_num) (by norm_num; linarith)
      (by simp; linarith) hqnn hrel hinitZ 115 1 [[1]] (by omega) hm0 certB0_13
  by_cases h14 : a ≤ 15 / 32
  · exact checkTreeB0_sound (by norm_num) (by norm_num) (by norm_num; linarith)
      (by simp; linarith) hqnn hrel hinitZ 115 1 [[1]] (by omega) hm0 certB0_14
  by_cases h15 : a ≤ 31 / 64
  · exact checkTreeB0_sound (by norm_num) (by norm_num) (by norm_num; linarith)
      (by simp; linarith) hqnn hrel hinitZ 115 1 [[1]] (by omega) hm0 certB0_15
  exact checkTreeB0_sound (by norm_num) (by norm_num) (by norm_num; linarith)
    (by simp; linarith) hqnn hrel hinitZ 115 1 [[1]] (by omega) hm0 certB0_16

-- ============================================================================
-- Section 3: Bivariate `(a, t)` polynomial and 2D Bernstein engine (`b = a + t a^2`)
-- ============================================================================

def eval2 : List (List ℤ) → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | row :: rest, a, t => evalZ row t + a * eval2 rest a t

def add2 : List (List ℤ) → List (List ℤ) → List (List ℤ)
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => addList x y :: add2 xs ys

def scale2 (k : ℤ) : List (List ℤ) → List (List ℤ)
  | [] => []
  | r :: rs => scaleList k r :: scale2 k rs

def sub2 (xs ys : List (List ℤ)) : List (List ℤ) := add2 xs (scale2 (-1) ys)

def trim2 : List (List ℤ) → List (List ℤ)
  | [] => []
  | r :: rest =>
    let r' := trimZ r
    match trim2 rest with
    | [] => if r'.isEmpty then [] else [r']
    | ts => r' :: ts

/-- Multiply `p(a, t)` by `a`. -/
def mulA2 (p : List (List ℤ)) : List (List ℤ) :=
  match p with
  | [] => []
  | _ => [] :: p

/-- Multiply `p(a, t)` by `b = a + t a^2`. -/
def mulB2 (p : List (List ℤ)) : List (List ℤ) :=
  match p with
  | [] => []
  | _ => add2 ([] :: p) ([] :: [] :: p.map (0 :: ·))

/-- Factor out leading zero rows `a^k`: returns `(k, q)` with `eval2 p a t = a^k * eval2 q a t`. -/
def stripA : List (List ℤ) → ℕ × List (List ℤ)
  | [] => (0, [])
  | [] :: rest =>
    let r := stripA rest
    (r.1 + 1, r.2)
  | row :: rest => (0, row :: rest)

lemma eval2_add2 (xs ys : List (List ℤ)) (a t : ℝ) :
    eval2 (add2 xs ys) a t = eval2 xs a t + eval2 ys a t := by
  induction xs generalizing ys with
  | nil => simp [add2, eval2]
  | cons x xs ih =>
    cases ys with
    | nil => simp [add2, eval2]
    | cons y ys =>
      simp only [add2, eval2, evalZ_addList, ih ys]
      ring

lemma eval2_scale2 (k : ℤ) (xs : List (List ℤ)) (a t : ℝ) :
    eval2 (scale2 k xs) a t = (k : ℝ) * eval2 xs a t := by
  induction xs with
  | nil => simp [scale2, eval2]
  | cons r rs ih =>
    simp only [scale2, eval2, evalZ_scaleList, ih]
    ring

lemma eval2_sub2 (xs ys : List (List ℤ)) (a t : ℝ) :
    eval2 (sub2 xs ys) a t = eval2 xs a t - eval2 ys a t := by
  unfold sub2; rw [eval2_add2, eval2_scale2]; norm_num; ring

lemma eval2_trim2 (p : List (List ℤ)) (a t : ℝ) : eval2 (trim2 p) a t = eval2 p a t := by
  induction p with
  | nil => rfl
  | cons r rest ih =>
    simp only [trim2, eval2]
    cases h : trim2 rest with
    | nil =>
      rw [h] at ih
      simp only [eval2] at ih
      cases hr : trimZ r with
      | nil =>
        have hr0 : evalZ r t = 0 := by rw [← evalZ_trimZ, hr]; rfl
        simp [eval2, hr0, ← ih]
      | cons c cs =>
        have hrc : evalZ (c :: cs) t = evalZ r t := by rw [← hr, evalZ_trimZ]
        simp [eval2, hrc, ← ih]
    | cons u us =>
      rw [h] at ih
      change evalZ (trimZ r) t + a * eval2 (u :: us) a t = evalZ r t + a * eval2 rest a t
      rw [evalZ_trimZ, ih]

lemma eval2_mulA2 (p : List (List ℤ)) (a t : ℝ) : eval2 (mulA2 p) a t = a * eval2 p a t := by
  cases p with
  | nil => simp [mulA2, eval2]
  | cons r rs => simp [mulA2, eval2, evalZ]

lemma eval2_map_zero_cons (p : List (List ℤ)) (a t : ℝ) :
    eval2 (p.map (0 :: ·)) a t = t * eval2 p a t := by
  induction p with
  | nil => simp [eval2]
  | cons r rs ih =>
    simp only [List.map_cons, eval2, evalZ, Int.cast_zero, zero_add, ih]
    ring

lemma eval2_mulB2 (p : List (List ℤ)) (a t : ℝ) :
    eval2 (mulB2 p) a t = (a + t * a ^ 2) * eval2 p a t := by
  cases p with
  | nil => simp [mulB2, eval2]
  | cons r rs =>
    simp only [mulB2, eval2_add2, eval2, evalZ, zero_add, eval2_map_zero_cons]
    ring

lemma eval2_stripA (p : List (List ℤ)) (a t : ℝ) :
    eval2 p a t = a ^ (stripA p).1 * eval2 (stripA p).2 a t := by
  induction p with
  | nil => simp [stripA, eval2]
  | cons r rest ih =>
    cases r with
    | nil =>
      simp only [stripA, eval2, evalZ, zero_add]
      rw [ih, pow_succ]
      ring
    | cons c cs => simp [stripA]

-- 2D homogeneous Bernstein transform without transposition

def padZero (n : ℕ) (xs : List ℤ) : List ℤ :=
  xs ++ List.replicate (n - xs.length) 0

lemma evalZ_append_replicate_zero (xs : List ℤ) (k : ℕ) (t : ℝ) :
    evalZ (xs ++ List.replicate k 0) t = evalZ xs t := by
  induction xs with
  | nil =>
    simp only [List.nil_append]
    induction k with
    | zero => rfl
    | succ m ihm => simp [List.replicate_succ, evalZ, ihm]
  | cons c cs ih =>
    simp only [List.cons_append, evalZ, ih]

lemma evalZ_padZero (n : ℕ) (xs : List ℤ) (t : ℝ) : evalZ (padZero n xs) t = evalZ xs t :=
  evalZ_append_replicate_zero xs (n - xs.length) t

lemma length_padZero {n : ℕ} {xs : List ℤ} (h : xs.length ≤ n) : (padZero n xs).length = n := by
  simp [padZero]; omega

def maxRowLen : List (List ℤ) → ℕ
  | [] => 1
  | r :: rs => max (max 1 r.length) (maxRowLen rs)

lemma maxRowLen_ge_one (p : List (List ℤ)) : 1 ≤ maxRowLen p := by
  induction p with
  | nil => simp [maxRowLen]
  | cons r rs ih => simp only [maxRowLen]; omega

lemma row_le_maxRowLen {p : List (List ℤ)} {r : List ℤ} (hr : r ∈ p) : r.length ≤ maxRowLen p := by
  induction p with
  | nil => simp at hr
  | cons x xs ih =>
    simp only [maxRowLen]
    rcases List.mem_cons.mp hr with rfl | hmem
    · omega
    · have := ih hmem; omega

def zeroRow (lenT : ℕ) : List ℤ := List.replicate lenT 0

def mulLin2 (α β : ℤ) (lenT : ℕ) (rows : List (List ℤ)) : List (List ℤ) :=
  add2 (scale2 α rows ++ [zeroRow lenT]) (zeroRow lenT :: scale2 β rows)

def evalHom2 : List (List ℤ) → ℝ → ℝ → ℝ → ℝ → ℝ
  | [], _, _, _, _ => 0
  | [r], _, _, ut, vt => evalHom r ut vt
  | r :: rest, ua, va, ut, vt =>
    evalHom r ut vt * ua ^ rest.length + va * evalHom2 rest ua va ut vt

def homEval2Aux (aL aU Da : ℤ) (lenT : ℕ) : List (List ℤ) → List (List ℤ) × List ℤ
  | [] => ([zeroRow lenT], [1])
  | [r] => ([r], [1])
  | r :: rest =>
    let res := homEval2Aux aL aU Da lenT rest
    let pr' := mulLin Da Da res.2
    let rMat := pr'.map (fun k => scaleList k r)
    (add2 rMat (mulLin2 aL aU lenT res.1), pr')

def allPos2 : List (List ℤ) → Bool
  | [] => false
  | [r] => allPos r
  | r :: rs => allPos r && allPos2 rs

def checkPos2 (aL aU Da tL tU Dt : ℤ) (p : List (List ℤ)) : Bool :=
  match p with
  | [] => false
  | _ =>
    let lenT := maxRowLen p
    let tRows := p.map (fun r => (homEvalAux tL tU Dt (padZero lenT r)).1)
    allPos2 (homEval2Aux aL aU Da lenT tRows).1

lemma evalHom_zeroRow (lenT : ℕ) (ut vt : ℝ) : evalHom (zeroRow lenT) ut vt = 0 := by
  induction lenT with
  | zero => simp [zeroRow, evalHom]
  | succ m ih =>
    cases m with
    | zero => simp [zeroRow, evalHom]
    | succ k =>
      have heq : zeroRow (k + 2) = 0 :: zeroRow (k + 1) := rfl
      have hne : zeroRow (k + 1) ≠ [] := by simp [zeroRow]
      rw [heq, evalHom_cons_zero _ hne, ih, mul_zero]

lemma length_scale2 (k : ℤ) (xs : List (List ℤ)) : (scale2 k xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [scale2, ih]

lemma length_add2_eq {xs ys : List (List ℤ)} (h : xs.length = ys.length) :
    (add2 xs ys).length = xs.length := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [add2]
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp [add2, ih h]

lemma length_mulLin2 (α β : ℤ) (lenT : ℕ) (rows : List (List ℤ)) :
    (mulLin2 α β lenT rows).length = rows.length + 1 := by
  unfold mulLin2
  have hlen : (scale2 α rows ++ [zeroRow lenT]).length = (zeroRow lenT :: scale2 β rows).length := by
    simp [length_scale2]
  rw [length_add2_eq hlen]; simp [length_scale2]

lemma rows_len_scale2 {k : ℤ} {lenT : ℕ} {xs : List (List ℤ)}
    (h : ∀ r ∈ xs, r.length = lenT) : ∀ r ∈ scale2 k xs, r.length = lenT := by
  induction xs with
  | nil => simp [scale2]
  | cons x xs ih =>
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hmem
    · rw [length_scaleList]; exact h x (List.mem_cons_self ..)
    · exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) r hmem

lemma rows_len_add2 {lenT : ℕ} {xs ys : List (List ℤ)}
    (hl : xs.length = ys.length)
    (hx : ∀ r ∈ xs, r.length = lenT) (hy : ∀ r ∈ ys, r.length = lenT) :
    ∀ r ∈ add2 xs ys, r.length = lenT := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [add2]
  | cons x xs ih =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hmem
      · have hxl := hx x (List.mem_cons_self ..)
        have hyl := hy y (List.mem_cons_self ..)
        rw [length_addList_eq (hxl.trans hyl.symm), hxl]
      · exact ih hl (fun z hz => hx z (List.mem_cons_of_mem _ hz))
          (fun z hz => hy z (List.mem_cons_of_mem _ hz)) r hmem

lemma rows_len_mulLin2 {α β : ℤ} {lenT : ℕ} {rows : List (List ℤ)}
    (h : ∀ r ∈ rows, r.length = lenT) : ∀ r ∈ mulLin2 α β lenT rows, r.length = lenT := by
  unfold mulLin2
  have hlen : (scale2 α rows ++ [zeroRow lenT]).length = (zeroRow lenT :: scale2 β rows).length := by
    simp [length_scale2]
  apply rows_len_add2 hlen
  · intro r hr
    rcases List.mem_append.mp hr with h1 | h2
    · exact rows_len_scale2 h r h1
    · simp only [List.mem_singleton] at h2; subst h2; simp [zeroRow]
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | h2
    · simp [zeroRow]
    · exact rows_len_scale2 h r h2

lemma evalHom2_scale2 (k : ℤ) (rows : List (List ℤ)) (ua va ut vt : ℝ) :
    evalHom2 (scale2 k rows) ua va ut vt = (k : ℝ) * evalHom2 rows ua va ut vt := by
  induction rows with
  | nil => simp [scale2, evalHom2]
  | cons r rest ih =>
    cases rest with
    | nil => simp [scale2, evalHom2, evalHom_scaleList]
    | cons d rest' =>
      simp only [scale2, evalHom2, evalHom_scaleList, List.length_cons, length_scale2]
      rw [show evalHom2 (scaleList k d :: scale2 k rest') ua va ut vt =
          evalHom2 (scale2 k (d :: rest')) ua va ut vt from rfl, ih]
      ring

lemma evalHom2_add2 {lenT : ℕ} {xs ys : List (List ℤ)}
    (h : xs.length = ys.length)
    (hx : ∀ r ∈ xs, r.length = lenT) (hy : ∀ r ∈ ys, r.length = lenT)
    (ua va ut vt : ℝ) :
    evalHom2 (add2 xs ys) ua va ut vt = evalHom2 xs ua va ut vt + evalHom2 ys ua va ut vt := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [add2, evalHom2]
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      have hxl := hx x (List.mem_cons_self ..)
      have hyl := hy y (List.mem_cons_self ..)
      cases xs with
      | nil =>
        cases ys with
        | nil => simp [add2, evalHom2, evalHom_addList (hxl.trans hyl.symm)]
        | cons _ _ => simp at h
      | cons x' xs' =>
        cases ys with
        | nil => simp at h
        | cons y' ys' =>
          have h1 : (x' :: xs').length = (y' :: ys').length := h
          have hl : (add2 (x' :: xs') (y' :: ys')).length = (x' :: xs').length := length_add2_eq h1
          simp only [add2, evalHom2, evalHom_addList (hxl.trans hyl.symm)]
          rw [show (addList x' y' :: add2 xs' ys') = add2 (x' :: xs') (y' :: ys') from rfl,
            hl, h1, ih h1 (fun z hz => hx z (List.mem_cons_of_mem _ hz))
              (fun z hz => hy z (List.mem_cons_of_mem _ hz))]
          ring

lemma evalHom2_append_zeroRow (lenT : ℕ) (rows : List (List ℤ)) (h : rows ≠ []) (ua va ut vt : ℝ) :
    evalHom2 (rows ++ [zeroRow lenT]) ua va ut vt = ua * evalHom2 rows ua va ut vt := by
  induction rows with
  | nil => contradiction
  | cons r rest ih =>
    cases rest with
    | nil => simp [evalHom2, evalHom_zeroRow]; ring
    | cons d rest' =>
      simp only [List.cons_append, evalHom2, List.length_append, List.length_cons, List.length_nil]
      rw [show (d :: (rest' ++ [zeroRow lenT])) = (d :: rest') ++ [zeroRow lenT] from rfl,
        ih (List.cons_ne_nil d rest')]
      ring

lemma evalHom2_cons_zeroRow (lenT : ℕ) (rows : List (List ℤ)) (h : rows ≠ []) (ua va ut vt : ℝ) :
    evalHom2 (zeroRow lenT :: rows) ua va ut vt = va * evalHom2 rows ua va ut vt := by
  cases rows with
  | nil => contradiction
  | cons _ _ => simp [evalHom2, evalHom_zeroRow]

lemma evalHom2_mulLin2 {α β : ℤ} {lenT : ℕ} {rows : List (List ℤ)}
    (hne : rows ≠ []) (hlen : ∀ r ∈ rows, r.length = lenT) (ua va ut vt : ℝ) :
    evalHom2 (mulLin2 α β lenT rows) ua va ut vt =
      ((α : ℝ) * ua + (β : ℝ) * va) * evalHom2 rows ua va ut vt := by
  unfold mulLin2
  have h1 : (scale2 α rows ++ [zeroRow lenT]).length = (zeroRow lenT :: scale2 β rows).length := by
    simp [length_scale2]
  have hr1 : ∀ r ∈ scale2 α rows ++ [zeroRow lenT], r.length = lenT := by
    intro r hr
    rcases List.mem_append.mp hr with ha | hb
    · exact rows_len_scale2 hlen r ha
    · simp only [List.mem_singleton] at hb; subst hb; simp [zeroRow]
  have hr2 : ∀ r ∈ zeroRow lenT :: scale2 β rows, r.length = lenT := by
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hb
    · simp [zeroRow]
    · exact rows_len_scale2 hlen r hb
  rw [evalHom2_add2 h1 hr1 hr2]
  have hne1 : scale2 α rows ≠ [] := by cases rows with | nil => contradiction | cons _ _ => simp [scale2]
  have hne2 : scale2 β rows ≠ [] := by cases rows with | nil => contradiction | cons _ _ => simp [scale2]
  rw [evalHom2_append_zeroRow lenT _ hne1, evalHom2_cons_zeroRow lenT _ hne2,
    evalHom2_scale2, evalHom2_scale2]
  ring

lemma evalHom2_map_scaleList (pr : List ℤ) (r : List ℤ) (ua va ut vt : ℝ) :
    evalHom2 (pr.map (fun k => scaleList k r)) ua va ut vt =
      evalHom pr ua va * evalHom r ut vt := by
  induction pr with
  | nil => simp [evalHom2, evalHom]
  | cons k ks ih =>
    cases ks with
    | nil => simp [evalHom2, evalHom, evalHom_scaleList]
    | cons k2 ks' =>
      simp only [List.map_cons, evalHom2, evalHom, evalHom_scaleList, List.length_cons, List.length_map]
      rw [show evalHom2 (scaleList k2 r :: List.map (fun k => scaleList k r) ks') ua va ut vt =
          evalHom2 ((k2 :: ks').map (fun k => scaleList k r)) ua va ut vt from rfl, ih]
      ring

def evalRowPoly (ut vt : ℝ) : List (List ℤ) → ℝ → ℝ
  | [], _ => 0
  | r :: rest, a => evalHom r ut vt + a * evalRowPoly ut vt rest a

lemma homEval2Aux_spec (aL aU Da : ℤ) (lenT : ℕ) (rows : List (List ℤ))
    (hrows : ∀ r ∈ rows, r.length = lenT) {ua va ut vt a : ℝ}
    (huva : ua + va = 1) (ha : (Da : ℝ) * a = (aL : ℝ) * ua + (aU : ℝ) * va) :
    let res := homEval2Aux aL aU Da lenT rows
    res.1.length = res.2.length ∧ res.1 ≠ [] ∧ res.2 ≠ [] ∧
    (∀ r ∈ res.1, r.length = lenT) ∧
    evalHom res.2 ua va = (Da : ℝ) ^ (res.2.length - 1) ∧
    evalHom2 res.1 ua va ut vt = (Da : ℝ) ^ (res.2.length - 1) * evalRowPoly ut vt rows a := by
  induction rows with
  | nil =>
    refine ⟨rfl, by simp [homEval2Aux], by simp [homEval2Aux], ?_, ?_, ?_⟩
    · intro r hr; simp only [homEval2Aux, List.mem_singleton] at hr; subst hr; simp [zeroRow]
    · simp [homEval2Aux, evalHom]
    · simp [homEval2Aux, evalHom2, evalHom_zeroRow, evalRowPoly]
  | cons r rest ih =>
    cases rest with
    | nil =>
      refine ⟨rfl, by simp [homEval2Aux], by simp [homEval2Aux], ?_, ?_, ?_⟩
      · intro x hx
        simp only [homEval2Aux, List.mem_singleton] at hx
        rw [hx]
        exact hrows r (List.mem_cons_self ..)
      · simp [homEval2Aux, evalHom]
      · simp [homEval2Aux, evalHom2, evalRowPoly]
    | cons r2 rs =>
      have hrest : ∀ x ∈ r2 :: rs, x.length = lenT := fun x hx => hrows x (List.mem_cons_of_mem _ hx)
      have hrlen : r.length = lenT := hrows r (List.mem_cons_self ..)
      obtain ⟨hlen, hne1, hne2, hres1_len, hP, hH⟩ := ih hrest
      simp only [homEval2Aux]
      set res := homEval2Aux aL aU Da lenT (r2 :: rs)
      set pr' := mulLin Da Da res.2
      set rMat := pr'.map (fun k => scaleList k r)
      have hlen_mul : rMat.length = (mulLin2 aL aU lenT res.1).length := by
        simp only [rMat, List.length_map, pr', length_mulLin, length_mulLin2, hlen]
      have hne_pr' : pr' ≠ [] := by
        intro h0; have := congrArg List.length h0; simp only [pr', length_mulLin] at this; simp at this
      have hlen_out : (add2 rMat (mulLin2 aL aU lenT res.1)).length = pr'.length := by
        rw [length_add2_eq hlen_mul]; simp [rMat]
      have hne_out : add2 rMat (mulLin2 aL aU lenT res.1) ≠ [] := by
        intro h0; have := congrArg List.length h0; rw [hlen_out] at this
        simp only [pr', length_mulLin] at this; simp at this
      have hrMat_len : ∀ x ∈ rMat, x.length = lenT := by
        intro x hx
        simp only [rMat, List.mem_map] at hx
        obtain ⟨k, _, rfl⟩ := hx
        rw [length_scaleList, hrlen]
      have hmul_len : ∀ x ∈ mulLin2 aL aU lenT res.1, x.length = lenT := rows_len_mulLin2 hres1_len
      have hout_len : ∀ x ∈ add2 rMat (mulLin2 aL aU lenT res.1), x.length = lenT :=
        rows_len_add2 hlen_mul hrMat_len hmul_len
      have hpos_len : 1 ≤ res.2.length := by
        cases h2 : res.2 with | nil => exact absurd h2 hne2 | cons _ _ => simp
      have hexp : pr'.length - 1 = (res.2.length - 1) + 1 := by simp only [pr', length_mulLin]; omega
      have hP' : evalHom pr' ua va = (Da : ℝ) ^ (pr'.length - 1) := by
        simp only [pr']
        rw [evalHom_mulLin Da Da res.2 hne2, hP, hexp, pow_succ]
        have : (Da : ℝ) * ua + (Da : ℝ) * va = (Da : ℝ) := by linear_combination (Da : ℝ) * huva
        rw [this]; ring
      have hH' : evalHom2 (add2 rMat (mulLin2 aL aU lenT res.1)) ua va ut vt =
          (Da : ℝ) ^ (pr'.length - 1) * evalRowPoly ut vt (r :: r2 :: rs) a := by
        rw [evalHom2_add2 hlen_mul hrMat_len hmul_len, evalHom2_map_scaleList, hP',
          evalHom2_mulLin2 hne1 hres1_len, hH, hexp, pow_succ]
        rw [show evalRowPoly ut vt (r :: r2 :: rs) a =
            evalHom r ut vt + a * evalRowPoly ut vt (r2 :: rs) a from rfl]
        have : ((aL : ℝ) * ua + (aU : ℝ) * va) *
            ((Da : ℝ) ^ (res.2.length - 1) * evalRowPoly ut vt (r2 :: rs) a) =
            (Da : ℝ) ^ (res.2.length - 1) * (Da : ℝ) * (a * evalRowPoly ut vt (r2 :: rs) a) := by
          rw [← ha]; ring
        linarith
      exact ⟨hlen_out, hne_out, hne_pr', hout_len, hP', hH'⟩

lemma evalHom2_pos_of_allPos2 {grid : List (List ℤ)} (hpos : allPos2 grid = true)
    {ua va ut vt : ℝ} (hua : 0 ≤ ua) (hva : 0 ≤ va) (huva : 0 < ua ∨ 0 < va)
    (hut : 0 ≤ ut) (hvt : 0 ≤ vt) (huvt : 0 < ut ∨ 0 < vt) :
    0 < evalHom2 grid ua va ut vt := by
  induction grid with
  | nil => simp [allPos2] at hpos
  | cons r rest ih =>
    cases rest with
    | nil =>
      simp only [allPos2] at hpos
      exact evalHom_pos_of_allPos hpos hut hvt huvt
    | cons d rest' =>
      simp only [allPos2, Bool.and_eq_true] at hpos
      have hr : 0 < evalHom r ut vt := evalHom_pos_of_allPos hpos.1 hut hvt huvt
      have hrec : 0 < evalHom2 (d :: rest') ua va ut vt := ih hpos.2
      simp only [evalHom2]
      rcases huva with hua' | hva'
      · have h1 : 0 < evalHom r ut vt * ua ^ (d :: rest').length := mul_pos hr (pow_pos hua' _)
        have h2 : 0 ≤ va * evalHom2 (d :: rest') ua va ut vt := mul_nonneg hva hrec.le
        linarith
      · have h1 : 0 ≤ evalHom r ut vt * ua ^ (d :: rest').length := mul_nonneg hr.le (pow_nonneg hua _)
        have h2 : 0 < va * evalHom2 (d :: rest') ua va ut vt := mul_pos hva' hrec
        linarith

lemma evalRowPoly_tRows (tL tU Dt : ℤ) (lenT : ℕ) (p : List (List ℤ))
    (h1 : 1 ≤ lenT) (hle : ∀ r ∈ p, r.length ≤ lenT)
    {ut vt a t : ℝ} (huvt : ut + vt = 1) (ht : (Dt : ℝ) * t = (tL : ℝ) * ut + (tU : ℝ) * vt) :
    evalRowPoly ut vt (p.map (fun r => (homEvalAux tL tU Dt (padZero lenT r)).1)) a =
      (Dt : ℝ) ^ (lenT - 1) * eval2 p a t := by
  induction p with
  | nil => simp [evalRowPoly, eval2]
  | cons r rest ih =>
    have hrl : r.length ≤ lenT := hle r (List.mem_cons_self ..)
    obtain ⟨_, _, _, hlenP, _, hH⟩ := homEvalAux_spec tL tU Dt (padZero lenT r) huvt ht
    rw [length_padZero hrl] at hlenP
    have hmax : max 1 lenT = lenT := by omega
    rw [hmax] at hlenP
    rw [hlenP, evalZ_padZero] at hH
    simp only [List.map_cons, evalRowPoly, eval2, hH, ih (fun x hx => hle x (List.mem_cons_of_mem _ hx))]
    ring

lemma eval2_pos_of_checkPos2 {aL aU Da tL tU Dt : ℤ}
    (hDa : 0 < Da) (hLUa : aL < aU) (hDt : 0 < Dt) (hLUt : tL < tU)
    {p : List (List ℤ)} (hok : checkPos2 aL aU Da tL tU Dt p = true)
    {a t : ℝ} (haLo : (aL : ℝ) / (Da : ℝ) ≤ a) (haHi : a ≤ (aU : ℝ) / (Da : ℝ))
    (htLo : (tL : ℝ) / (Dt : ℝ) ≤ t) (htHi : t ≤ (tU : ℝ) / (Dt : ℝ)) :
    0 < eval2 p a t := by
  cases p with
  | nil => simp [checkPos2] at hok
  | cons r0 rs0 =>
    simp only [checkPos2] at hok
    set p := r0 :: rs0
    set lenT := maxRowLen p
    have h1 : 1 ≤ lenT := maxRowLen_ge_one p
    have hle : ∀ r ∈ p, r.length ≤ lenT := fun r hr => row_le_maxRowLen hr
    have hDapos : (0 : ℝ) < (Da : ℝ) := by exact_mod_cast hDa
    have hDtpos : (0 : ℝ) < (Dt : ℝ) := by exact_mod_cast hDt
    have hdiffA : (0 : ℝ) < (aU : ℝ) - (aL : ℝ) := by
      have h : (aL : ℝ) < (aU : ℝ) := by exact_mod_cast hLUa
      linarith
    have hdiffT : (0 : ℝ) < (tU : ℝ) - (tL : ℝ) := by
      have h : (tL : ℝ) < (tU : ℝ) := by exact_mod_cast hLUt
      linarith
    set ua : ℝ := ((aU : ℝ) - (Da : ℝ) * a) / ((aU : ℝ) - (aL : ℝ))
    set va : ℝ := ((Da : ℝ) * a - (aL : ℝ)) / ((aU : ℝ) - (aL : ℝ))
    set ut : ℝ := ((tU : ℝ) - (Dt : ℝ) * t) / ((tU : ℝ) - (tL : ℝ))
    set vt : ℝ := ((Dt : ℝ) * t - (tL : ℝ)) / ((tU : ℝ) - (tL : ℝ))
    have hua : 0 ≤ ua := div_nonneg (by have := (le_div_iff₀ hDapos).mp haHi; linarith) hdiffA.le
    have hva : 0 ≤ va := div_nonneg (by have := (div_le_iff₀ hDapos).mp haLo; linarith) hdiffA.le
    have huva : ua + va = 1 := by dsimp [ua, va]; field_simp [hdiffA.ne']; ring
    have ha_eq : (Da : ℝ) * a = (aL : ℝ) * ua + (aU : ℝ) * va := by
      dsimp [ua, va]; field_simp [hdiffA.ne']; ring
    have hut : 0 ≤ ut := div_nonneg (by have := (le_div_iff₀ hDtpos).mp htHi; linarith) hdiffT.le
    have hvt : 0 ≤ vt := div_nonneg (by have := (div_le_iff₀ hDtpos).mp htLo; linarith) hdiffT.le
    have huvt : ut + vt = 1 := by dsimp [ut, vt]; field_simp [hdiffT.ne']; ring
    have ht_eq : (Dt : ℝ) * t = (tL : ℝ) * ut + (tU : ℝ) * vt := by
      dsimp [ut, vt]; field_simp [hdiffT.ne']; ring
    set tRows := p.map (fun r => (homEvalAux tL tU Dt (padZero lenT r)).1)
    have htRows_len : ∀ r ∈ tRows, r.length = lenT := by
      intro x hx
      simp only [tRows, List.mem_map] at hx
      obtain ⟨r, hr, rfl⟩ := hx
      obtain ⟨hlen, _, _, hlenP, _, _⟩ := homEvalAux_spec tL tU Dt (padZero lenT r) huvt ht_eq
      rw [hlen, hlenP, length_padZero (hle r hr)]
      omega
    obtain ⟨_, _, _, _, _, hH2⟩ := homEval2Aux_spec aL aU Da lenT tRows htRows_len huva ha_eq
    have huva_pos : 0 < ua ∨ 0 < va := by
      by_contra hc; push Not at hc; linarith
    have huvt_pos : 0 < ut ∨ 0 < vt := by
      by_contra hc; push Not at hc; linarith
    have hpos := evalHom2_pos_of_allPos2 hok hua hva huva_pos hut hvt huvt_pos
    rw [hH2, evalRowPoly_tRows tL tU Dt lenT p h1 hle huvt ht_eq] at hpos
    have hpow : 0 < (Da : ℝ) ^ ((homEval2Aux aL aU Da lenT tRows).2.length - 1) * (Dt : ℝ) ^ (lenT - 1) :=
      mul_pos (pow_pos hDapos _) (pow_pos hDtpos _)
    nlinarith

-- ============================================================================
-- Section 4: Case b > 0 (`1 + b x^3 + a x^5 + x^7`)
-- ============================================================================

def isInitZeroBPos (n : ℕ) : Bool :=
  n == 1 || n == 2 || n == 4 || n == 7

def uTable2 : ℕ → List (List (List ℤ))
  | 0 => [[[1]]]
  | n + 1 =>
    let prev := uTable2 n
    let un :=
      if isInitZeroBPos (n + 1) then []
      else
        let term3 := if 3 ≤ n + 1 then mulB2 (prev.getD 2 []) else []
        let term5 := if 5 ≤ n + 1 then mulA2 (prev.getD 4 []) else []
        let term7 := if 7 ≤ n + 1 then prev.getD 6 [] else []
        trim2 (sub2 [[1]] (add2 (add2 term3 term5) term7))
    un :: prev

def uPoly2 (n : ℕ) : List (List ℤ) := (uTable2 n).getD 0 []

lemma uTable2_getD (n k : ℕ) (hk : k ≤ n) : (uTable2 n).getD k [] = uPoly2 (n - k) := by
  induction n generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  | succ m ih =>
    cases k with
    | zero => rfl
    | succ j =>
      simp only [uTable2, List.getD_cons_succ]
      rw [ih j (by omega)]
      congr 1; omega

def sPoly2 (n : ℕ) : List (List ℤ) :=
  let term3 := if 3 ≤ n then mulB2 (uPoly2 (n - 3)) else []
  let term5 := if 5 ≤ n then mulA2 (uPoly2 (n - 5)) else []
  let term7 := if 7 ≤ n then uPoly2 (n - 7) else []
  trim2 (add2 (add2 term3 term5) term7)

lemma eval2_sPoly2 {n : ℕ} (h7 : 7 ≤ n) (a t : ℝ) :
    eval2 (sPoly2 n) a t =
      (a + t * a ^ 2) * eval2 (uPoly2 (n - 3)) a t +
      a * eval2 (uPoly2 (n - 5)) a t +
      eval2 (uPoly2 (n - 7)) a t := by
  have h3 : 3 ≤ n := by omega
  have h5 : 5 ≤ n := by omega
  unfold sPoly2
  simp only [h3, h5, h7, ↓reduceIte, eval2_trim2, eval2_add2, eval2_mulB2, eval2_mulA2]

lemma eval2_uPoly2_succ {n : ℕ} (h7 : 7 ≤ n + 1) (hnz : isInitZeroBPos (n + 1) = false) (a t : ℝ) :
    eval2 (uPoly2 (n + 1)) a t = 1 - eval2 (sPoly2 (n + 1)) a t := by
  have h3 : 3 ≤ n + 1 := by omega
  have h5 : 5 ≤ n + 1 := by omega
  have h2 : 2 ≤ n := by omega
  have h4 : 4 ≤ n := by omega
  have h6 : 6 ≤ n := by omega
  unfold uPoly2
  simp only [uTable2, List.getD_cons_zero, hnz, Bool.false_eq_true, ↓reduceIte, h3, h5, h7,
    uTable2_getD n 2 h2, uTable2_getD n 4 h4, uTable2_getD n 6 h6,
    eval2_trim2, eval2_sub2, eval2_add2, eval2_mulB2, eval2_mulA2, eval2, evalZ,
    Int.cast_one, mul_zero, add_zero]
  rw [eval2_sPoly2 h7 a t]
  have e3 : n + 1 - 3 = n - 2 := by omega
  have e5 : n + 1 - 5 = n - 4 := by omega
  have e7 : n + 1 - 7 = n - 6 := by omega
  rw [e3, e5, e7]

def exPoly2 (n : ℕ) : List (List ℤ) := trim2 (sub2 (sPoly2 n) [[1]])

def sumEx24_26 : List (List ℤ) := trim2 (add2 (exPoly2 24) (exPoly2 26))

/-- Single-pass check certifying `S_n > 0` for all `14 ≤ n ≤ 25` on `[0, 1/3] × [-1, 3]`
without recomputing `uTable2`. -/
def checkS14_25Aux : ℕ → List (List (List ℤ)) → Bool
  | 0, _ => true
  | m + 1, tbl =>
    let prev := tbl.tail
    let k := m + 1
    let ok :=
      if k < 14 then true
      else
        let s := trim2 (add2 (add2 (mulB2 (prev.getD 2 [])) (mulA2 (prev.getD 4 []))) (prev.getD 6 []))
        checkPos2 0 1 3 (-1) 3 1 (stripA s).2
    ok && checkS14_25Aux m prev

def checkAllS14_25 : Bool := checkS14_25Aux 25 (uTable2 25)

lemma checkS14_25Aux_sound {m : ℕ} (h : checkS14_25Aux m (uTable2 m) = true) :
    ∀ k ≤ m, 14 ≤ k → checkPos2 0 1 3 (-1) 3 1 (stripA (sPoly2 k)).2 = true := by
  induction m with
  | zero => intro k hk h14; omega
  | succ j ih =>
    simp only [checkS14_25Aux, uTable2, List.tail_cons, Bool.and_eq_true] at h
    intro k hk h14
    rcases Nat.lt_or_eq_of_le hk with hlt | rfl
    · exact ih h.2 k (by omega) h14
    · have hlt14 : ¬(j + 1 < 14) := by omega
      have h1 := h.1
      simp only [hlt14, ↓reduceIte] at h1
      have h2 : 2 ≤ j := by omega
      have h4 : 4 ≤ j := by omega
      have h6 : 6 ≤ j := by omega
      rw [uTable2_getD j 2 h2, uTable2_getD j 4 h4, uTable2_getD j 6 h6] at h1
      have h3 : 3 ≤ j + 1 := by omega
      have h5 : 5 ≤ j + 1 := by omega
      have h7 : 7 ≤ j + 1 := by omega
      have e3 : j + 1 - 3 = j - 2 := by omega
      have e5 : j + 1 - 5 = j - 4 := by omega
      have e7 : j + 1 - 7 = j - 6 := by omega
      unfold sPoly2
      simp only [h3, h5, h7, ↓reduceIte, e3, e5, e7]
      exact h1

set_option maxHeartbeats 2000000 in
lemma certS14_25 : checkAllS14_25 = true := by decide

inductive KillTag where
  | k12 | k13 | k26 | kSum

inductive BoxTree where
  | leaf (tag : KillTag)
  | splitA (left right : BoxTree)
  | splitT (left right : BoxTree)

def checkBoxTreeAux (p12 p13 p26 pSum : List (List ℤ))
    (aL aU Da tL tU Dt : ℤ) : BoxTree → Bool
  | .leaf .k12 => checkPos2 aL aU Da tL tU Dt p12
  | .leaf .k13 => checkPos2 aL aU Da tL tU Dt p13
  | .leaf .k26 => checkPos2 aL aU Da tL tU Dt p26
  | .leaf .kSum => checkPos2 aL aU Da tL tU Dt pSum
  | .splitA l r =>
    let am := aL + aU
    checkBoxTreeAux p12 p13 p26 pSum (2 * aL) am (2 * Da) tL tU Dt l &&
    checkBoxTreeAux p12 p13 p26 pSum am (2 * aU) (2 * Da) tL tU Dt r
  | .splitT l r =>
    let tm := tL + tU
    checkBoxTreeAux p12 p13 p26 pSum aL aU Da (2 * tL) tm (2 * Dt) l &&
    checkBoxTreeAux p12 p13 p26 pSum aL aU Da tm (2 * tU) (2 * Dt) r

def checkBoxTree (aL aU Da tL tU Dt : ℤ) (tr : BoxTree) : Bool :=
  let tbl := uTable2 25
  let sAt (k : ℕ) :=
    trim2 (add2 (add2 (mulB2 (tbl.getD (25 - (k - 3)) []))
                      (mulA2 (tbl.getD (25 - (k - 5)) [])))
                (tbl.getD (25 - (k - 7)) []))
  let e12 := trim2 (sub2 (sAt 12) [[1]])
  let e13 := trim2 (sub2 (sAt 13) [[1]])
  let e24 := trim2 (sub2 (sAt 24) [[1]])
  let e26 := trim2 (sub2 (sAt 26) [[1]])
  let eSum := trim2 (add2 e24 e26)
  checkBoxTreeAux (stripA e12).2 (stripA e13).2 (stripA e26).2 (stripA eSum).2 aL aU Da tL tU Dt tr

def bPosBoxTree : BoxTree :=
  .splitA (.leaf .kSum)
    (.splitT
      (.splitA (.leaf .kSum)
        (.splitT (.leaf .kSum)
          (.splitA (.leaf .k26)
            (.splitT (.leaf .k26)
              (.splitA (.leaf .k26)
                (.splitT
                  (.splitA (.leaf .k26) (.leaf .k13))
                  (.splitA (.leaf .k26) (.leaf .k13))))))))
      (.splitA (.leaf .k26)
        (.splitT
          (.splitA (.leaf .k26)
            (.splitT
              (.splitA (.splitT (.leaf .k26) (.splitA (.leaf .k26) (.leaf .k13))) (.leaf .k13))
              (.leaf .k13)))
          (.splitA (.leaf .k12) (.leaf .k13)))))

set_option maxHeartbeats 4000000 in
lemma certBoxTree : checkBoxTree 0 1 3 (-1) 3 1 bPosBoxTree = true := by decide

lemma eval2_kill_pos_of_strip {p : List (List ℤ)} {a t : ℝ} (ha : 0 < a)
    (hpos : 0 < eval2 (stripA p).2 a t) : 0 < eval2 p a t := by
  rw [eval2_stripA p a t]
  exact mul_pos (pow_pos ha _) hpos

lemma boxTreeAux_sound {p12 p13 p26 pSum : List (List ℤ)} {a t : ℝ} :
    ∀ (tr : BoxTree) (aL aU Da tL tU Dt : ℤ),
      0 < Da → aL < aU → 0 < Dt → tL < tU →
      (aL : ℝ) / (Da : ℝ) ≤ a → a ≤ (aU : ℝ) / (Da : ℝ) →
      (tL : ℝ) / (Dt : ℝ) ≤ t → t ≤ (tU : ℝ) / (Dt : ℝ) →
      checkBoxTreeAux p12 p13 p26 pSum aL aU Da tL tU Dt tr = true →
      0 < eval2 p12 a t ∨ 0 < eval2 p13 a t ∨
      0 < eval2 p26 a t ∨ 0 < eval2 pSum a t := by
  intro tr
  induction tr with
  | leaf tag =>
    intro aL aU Da tL tU Dt hDa hLUa hDt hLUt haLo haHi htLo htHi hchk
    cases tag with
    | k12 => exact Or.inl (eval2_pos_of_checkPos2 hDa hLUa hDt hLUt hchk haLo haHi htLo htHi)
    | k13 => exact Or.inr (Or.inl (eval2_pos_of_checkPos2 hDa hLUa hDt hLUt hchk haLo haHi htLo htHi))
    | k26 => exact Or.inr (Or.inr (Or.inl (eval2_pos_of_checkPos2 hDa hLUa hDt hLUt hchk haLo haHi htLo htHi)))
    | kSum => exact Or.inr (Or.inr (Or.inr (eval2_pos_of_checkPos2 hDa hLUa hDt hLUt hchk haLo haHi htLo htHi)))
  | splitA l r ihl ihr =>
    intro aL aU Da tL tU Dt hDa hLUa hDt hLUt haLo haHi htLo htHi hchk
    simp only [checkBoxTreeAux, Bool.and_eq_true] at hchk
    have hDa2 : 0 < 2 * Da := by omega
    have hDa_ne : (Da : ℝ) ≠ 0 := by positivity
    have hL2 : ((2 * aL : ℤ) : ℝ) / ((2 * Da : ℤ) : ℝ) = (aL : ℝ) / (Da : ℝ) := by
      push_cast; field_simp
    have hU2 : ((2 * aU : ℤ) : ℝ) / ((2 * Da : ℤ) : ℝ) = (aU : ℝ) / (Da : ℝ) := by
      push_cast; field_simp
    by_cases hmid : a ≤ ((aL + aU : ℤ) : ℝ) / ((2 * Da : ℤ) : ℝ)
    · exact ihl (2 * aL) (aL + aU) (2 * Da) tL tU Dt hDa2 (by omega) hDt hLUt
        (by rw [hL2]; exact haLo) hmid htLo htHi hchk.1
    · push Not at hmid
      exact ihr (aL + aU) (2 * aU) (2 * Da) tL tU Dt hDa2 (by omega) hDt hLUt
        hmid.le (by rw [hU2]; exact haHi) htLo htHi hchk.2
  | splitT l r ihl ihr =>
    intro aL aU Da tL tU Dt hDa hLUa hDt hLUt haLo haHi htLo htHi hchk
    simp only [checkBoxTreeAux, Bool.and_eq_true] at hchk
    have hDt2 : 0 < 2 * Dt := by omega
    have hDt_ne : (Dt : ℝ) ≠ 0 := by positivity
    have hL2 : ((2 * tL : ℤ) : ℝ) / ((2 * Dt : ℤ) : ℝ) = (tL : ℝ) / (Dt : ℝ) := by
      push_cast; field_simp
    have hU2 : ((2 * tU : ℤ) : ℝ) / ((2 * Dt : ℤ) : ℝ) = (tU : ℝ) / (Dt : ℝ) := by
      push_cast; field_simp
    by_cases hmid : t ≤ ((tL + tU : ℤ) : ℝ) / ((2 * Dt : ℤ) : ℝ)
    · exact ihl aL aU Da (2 * tL) (tL + tU) (2 * Dt) hDa hLUa hDt2 (by omega)
        haLo haHi (by rw [hL2]; exact htLo) hmid hchk.1
    · push Not at hmid
      exact ihr aL aU Da (tL + tU) (2 * tU) (2 * Dt) hDa hLUa hDt2 (by omega)
        haLo haHi hmid.le (by rw [hU2]; exact htHi) hchk.2

lemma checkBoxTree_eq_aux (aL aU Da tL tU Dt : ℤ) (tr : BoxTree) :
    checkBoxTree aL aU Da tL tU Dt tr =
      checkBoxTreeAux (stripA (exPoly2 12)).2 (stripA (exPoly2 13)).2
        (stripA (exPoly2 26)).2 (stripA sumEx24_26).2 aL aU Da tL tU Dt tr := by
  unfold checkBoxTree
  have hs : ∀ k, 7 ≤ k → k ≤ 26 →
      trim2 (add2 (add2 (mulB2 ((uTable2 25).getD (25 - (k - 3)) []))
                        (mulA2 ((uTable2 25).getD (25 - (k - 5)) [])))
                  ((uTable2 25).getD (25 - (k - 7)) [])) = sPoly2 k := by
    intro k h7 h26
    rw [uTable2_getD 25 (25 - (k - 3)) (by omega),
        uTable2_getD 25 (25 - (k - 5)) (by omega),
        uTable2_getD 25 (25 - (k - 7)) (by omega)]
    have e3 : 25 - (25 - (k - 3)) = k - 3 := by omega
    have e5 : 25 - (25 - (k - 5)) = k - 5 := by omega
    have e7 : 25 - (25 - (k - 7)) = k - 7 := by omega
    have h3 : 3 ≤ k := by omega
    have h5 : 5 ≤ k := by omega
    unfold sPoly2
    simp only [h3, h5, h7, ↓reduceIte, e3, e5, e7]
  simp only [hs 12 (by omega) (by omega), hs 13 (by omega) (by omega),
    hs 24 (by omega) (by omega), hs 26 (by omega) (by omega)]
  rfl

lemma boxTree_sound {a t : ℝ} (ha : 0 < a)
    (tr : BoxTree) (aL aU Da tL tU Dt : ℤ)
    (hDa : 0 < Da) (hLUa : aL < aU) (hDt : 0 < Dt) (hLUt : tL < tU)
    (haLo : (aL : ℝ) / (Da : ℝ) ≤ a) (haHi : a ≤ (aU : ℝ) / (Da : ℝ))
    (htLo : (tL : ℝ) / (Dt : ℝ) ≤ t) (htHi : t ≤ (tU : ℝ) / (Dt : ℝ))
    (hchk : checkBoxTree aL aU Da tL tU Dt tr = true) :
    0 < eval2 (exPoly2 12) a t ∨ 0 < eval2 (exPoly2 13) a t ∨
    0 < eval2 (exPoly2 26) a t ∨ 0 < eval2 sumEx24_26 a t := by
  rw [checkBoxTree_eq_aux] at hchk
  rcases boxTreeAux_sound tr aL aU Da tL tU Dt hDa hLUa hDt hLUt haLo haHi htLo htHi hchk with
    h | h | h | h
  · exact Or.inl (eval2_kill_pos_of_strip ha h)
  · exact Or.inr (Or.inl (eval2_kill_pos_of_strip ha h))
  · exact Or.inr (Or.inr (Or.inl (eval2_kill_pos_of_strip ha h)))
  · exact Or.inr (Or.inr (Or.inr (eval2_kill_pos_of_strip ha h)))

lemma uPoly2_0 : uPoly2 0 = [[1]] := rfl
lemma uPoly2_1 : uPoly2 1 = [] := rfl
lemma uPoly2_2 : uPoly2 2 = [] := rfl
lemma uPoly2_3 : uPoly2 3 = [[1], [-1], [0, -1]] := rfl
lemma uPoly2_4 : uPoly2 4 = [] := rfl
lemma uPoly2_5 : uPoly2 5 = [[1], [-1]] := rfl
lemma uPoly2_6 : uPoly2 6 = [[1], [-1], [1, -1], [0, 2], [0, 0, 1]] := rfl
lemma uPoly2_7 : uPoly2 7 = [] := rfl

set_option maxHeartbeats 800000 in
/-- Exact algebraic reduction for `b > 0`: proves `q 0..13` match `uPoly2`, `a ≤ 1 / 3`,
`b < 1 / 2`, and `t = (b - a) / a^2 ∈ [-1, 3]`. -/
lemma bpos_init {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
    {q : ℕ → ℝ} (hqnn : ∀ n, 0 ≤ q n) (hq0 : q 0 = 1)
    (hrel : ∀ n, 1 ≤ n →
      q n + (if 3 ≤ n then b * q (n - 3) else 0) +
        (if 5 ≤ n then a * q (n - 5) else 0) + (if 7 ≤ n then q (n - 7) else 0) = 0 ∨
      q n + (if 3 ≤ n then b * q (n - 3) else 0) +
        (if 5 ≤ n then a * q (n - 5) else 0) + (if 7 ≤ n then q (n - 7) else 0) = 1) :
    b = a + ((b - a) / a ^ 2) * a ^ 2 ∧ a ≤ 1 / 3 ∧ -1 ≤ (b - a) / a ^ 2 ∧ (b - a) / a ^ 2 ≤ 3 ∧
    (∀ n ≤ 13, q n = eval2 (uPoly2 n) a ((b - a) / a ^ 2)) := by
  have h7 := hrel 7 (by omega)
  simp only [show (3 : ℕ) ≤ 7 by omega, show (5 : ℕ) ≤ 7 by omega, show (7 : ℕ) ≤ 7 by omega,
    ↓reduceIte, show 7 - 3 = 4 by rfl, show 7 - 5 = 2 by rfl, show 7 - 7 = 0 by rfl, hq0] at h7
  have hq7 : q 7 = 0 := by
    have := mul_nonneg hb0.le (hqnn 4); have := mul_nonneg ha0.le (hqnn 2); have := hqnn 7
    rcases h7 with h | h <;> linarith
  have hq4 : q 4 = 0 := by
    have := mul_nonneg hb0.le (hqnn 4); have := mul_nonneg ha0.le (hqnn 2); have := hqnn 7
    have hbq4 : b * q 4 = 0 := by rcases h7 with h | h <;> linarith
    exact (mul_eq_zero.mp hbq4).resolve_left hb0.ne'
  have hq2 : q 2 = 0 := by
    have := mul_nonneg hb0.le (hqnn 4); have := mul_nonneg ha0.le (hqnn 2); have := hqnn 7
    have haq2 : a * q 2 = 0 := by rcases h7 with h | h <;> linarith
    exact (mul_eq_zero.mp haq2).resolve_left ha0.ne'
  have hq1 : q 1 = 0 := by
    have h1 := hrel 1 (by omega)
    simp only [show ¬((3 : ℕ) ≤ 1) by omega, show ¬((5 : ℕ) ≤ 1) by omega,
      show ¬((7 : ℕ) ≤ 1) by omega, ↓reduceIte, add_zero] at h1
    rcases h1 with h | h
    · exact h
    · exfalso
      have h4 := hrel 4 (by omega)
      simp only [show (3 : ℕ) ≤ 4 by omega, show ¬((5 : ℕ) ≤ 4) by omega,
        show ¬((7 : ℕ) ≤ 4) by omega, ↓reduceIte, show 4 - 3 = 1 by rfl, hq4, h, mul_one,
        zero_add, add_zero] at h4
      rcases h4 with h' | h' <;> linarith
  have hq3 : q 3 = 1 - b := by
    have h3 := hrel 3 (by omega)
    simp only [show (3 : ℕ) ≤ 3 by omega, show ¬((5 : ℕ) ≤ 3) by omega,
      show ¬((7 : ℕ) ≤ 3) by omega, ↓reduceIte, show 3 - 3 = 0 by rfl, hq0, mul_one, add_zero] at h3
    have := hqnn 3; rcases h3 with h | h <;> linarith
  have hq5 : q 5 = 1 - a := by
    have h5 := hrel 5 (by omega)
    simp only [show (3 : ℕ) ≤ 5 by omega, show (5 : ℕ) ≤ 5 by omega,
      show ¬((7 : ℕ) ≤ 5) by omega, ↓reduceIte, show 5 - 3 = 2 by rfl, show 5 - 5 = 0 by rfl,
      hq2, hq0, mul_zero, mul_one, add_zero] at h5
    have := hqnn 5; rcases h5 with h | h <;> linarith
  have hq6 : q 6 = 1 - b + b ^ 2 := by
    have h6 := hrel 6 (by omega)
    simp only [show (3 : ℕ) ≤ 6 by omega, show (5 : ℕ) ≤ 6 by omega,
      show ¬((7 : ℕ) ≤ 6) by omega, ↓reduceIte, show 6 - 3 = 3 by rfl, show 6 - 5 = 1 by rfl,
      hq3, hq1, mul_zero, add_zero] at h6
    have := hqnn 6; have := mul_pos hb0 (sub_pos.mpr hb1)
    rcases h6 with h | h <;> nlinarith
  have hq8 : q 8 = 1 - a - b + 2 * a * b := by
    have h8 := hrel 8 (by omega)
    simp only [show (3 : ℕ) ≤ 8 by omega, show (5 : ℕ) ≤ 8 by omega, show (7 : ℕ) ≤ 8 by omega,
      ↓reduceIte, show 8 - 3 = 5 by rfl, show 8 - 5 = 3 by rfl, show 8 - 7 = 1 by rfl,
      hq5, hq3, hq1, add_zero] at h8
    have := hqnn 8
    have hpos : 0 < b * (1 - a) + a * (1 - b) := by
      have := mul_pos hb0 (sub_pos.mpr ha1); have := mul_pos ha0 (sub_pos.mpr hb1); linarith
    rcases h8 with h | h <;> nlinarith
  have hq9 : q 9 = 1 - b + b ^ 2 - b ^ 3 := by
    have h9 := hrel 9 (by omega)
    simp only [show (3 : ℕ) ≤ 9 by omega, show (5 : ℕ) ≤ 9 by omega, show (7 : ℕ) ≤ 9 by omega,
      ↓reduceIte, show 9 - 3 = 6 by rfl, show 9 - 5 = 4 by rfl, show 9 - 7 = 2 by rfl,
      hq6, hq4, hq2, mul_zero, add_zero] at h9
    have := hqnn 9
    have hpos : 0 < b * (1 - b + b ^ 2) := mul_pos hb0 (by nlinarith [sq_nonneg (b - 1 / 2)])
    rcases h9 with h | h <;> nlinarith
  have hq10 : q 10 = b - a + a ^ 2 := by
    have h10 := hrel 10 (by omega)
    simp only [show (3 : ℕ) ≤ 10 by omega, show (5 : ℕ) ≤ 10 by omega, show (7 : ℕ) ≤ 10 by omega,
      ↓reduceIte, show 10 - 3 = 7 by rfl, show 10 - 5 = 5 by rfl, show 10 - 7 = 3 by rfl,
      hq7, hq5, hq3, mul_zero, add_zero] at h10
    have := hqnn 10
    have hpos : 0 < a * (1 - a) + (1 - b) := by
      have := mul_pos ha0 (sub_pos.mpr ha1); linarith
    rcases h10 with h | h <;> nlinarith
  have hq11 : q 11 = 1 - b * q 8 - a * q 6 := by
    have h11 := hrel 11 (by omega)
    simp only [show (3 : ℕ) ≤ 11 by omega, show (5 : ℕ) ≤ 11 by omega, show (7 : ℕ) ≤ 11 by omega,
      ↓reduceIte, show 11 - 3 = 8 by rfl, show 11 - 5 = 6 by rfl, show 11 - 7 = 4 by rfl,
      hq4, add_zero] at h11
    have := hqnn 11
    have hq8p : 0 < q 8 := by rw [hq8]; nlinarith [mul_pos (sub_pos.mpr ha1) (sub_pos.mpr hb1), mul_pos ha0 hb0]
    have hq6p : 0 < q 6 := by rw [hq6]; nlinarith [sq_nonneg (b - 1 / 2)]
    have hpos : 0 < b * q 8 + a * q 6 := add_pos (mul_pos hb0 hq8p) (mul_pos ha0 hq6p)
    rcases h11 with h | h <;> linarith
  have hq12 : q 12 = a - b + b ^ 2 - b ^ 3 + b ^ 4 := by
    have h12 := hrel 12 (by omega)
    simp only [show (3 : ℕ) ≤ 12 by omega, show (5 : ℕ) ≤ 12 by omega, show (7 : ℕ) ≤ 12 by omega,
      ↓reduceIte, show 12 - 3 = 9 by rfl, show 12 - 5 = 7 by rfl, show 12 - 7 = 5 by rfl,
      hq9, hq7, hq5, mul_zero, add_zero] at h12
    have := hqnn 12
    have hq9p : 0 < 1 - b + b ^ 2 - b ^ 3 := by
      have : 1 - b + b ^ 2 - b ^ 3 = (1 - b) * (1 + b ^ 2) := by ring
      rw [this]; positivity
    have hpos : 0 < b * (1 - b + b ^ 2 - b ^ 3) + (1 - a) := by nlinarith
    rcases h12 with h | h <;> nlinarith
  have hq13 : q 13 = 1 - b * q 10 - a * q 8 - q 6 := by
    have h13 := hrel 13 (by omega)
    simp only [show (3 : ℕ) ≤ 13 by omega, show (5 : ℕ) ≤ 13 by omega, show (7 : ℕ) ≤ 13 by omega,
      ↓reduceIte, show 13 - 3 = 10 by rfl, show 13 - 5 = 8 by rfl, show 13 - 7 = 6 by rfl] at h13
    have := hqnn 13
    have hq6p : 0 < q 6 := by rw [hq6]; nlinarith [sq_nonneg (b - 1 / 2)]
    have hbq10 : 0 ≤ b * q 10 := mul_nonneg hb0.le (hqnn 10)
    have haq8 : 0 ≤ a * q 8 := mul_nonneg ha0.le (hqnn 8)
    rcases h13 with h | h <;> linarith
  have hS13_le : 2 * b ^ 2 + (3 * a ^ 2 - 2 * a - 1) * b + a * (1 - a) ≤ 0 := by
    have h13nn := hqnn 13
    rw [hq13, hq10, hq8, hq6] at h13nn
    linarith
  have ha_le : a ≤ 1 / 3 := by
    by_contra hgt
    push Not at hgt
    have hid : 8 * (2 * b ^ 2 + (3 * a ^ 2 - 2 * a - 1) * b + a * (1 - a)) =
        (4 * b + 3 * a ^ 2 - 2 * a - 1) ^ 2 + (1 - a) * (3 * a - 1) * (1 + 3 * a ^ 2) := by ring
    have hpos : 0 < (4 * b + 3 * a ^ 2 - 2 * a - 1) ^ 2 +
        (1 - a) * (3 * a - 1) * (1 + 3 * a ^ 2) := by
      have h1 : 0 ≤ (4 * b + 3 * a ^ 2 - 2 * a - 1) ^ 2 := sq_nonneg _
      have h2 : 0 < (1 - a) * (3 * a - 1) * (1 + 3 * a ^ 2) := by
        have : 0 < 1 - a := by linarith
        have : 0 < 3 * a - 1 := by linarith
        have : 0 < 1 + 3 * a ^ 2 := by positivity
        positivity
      linarith
    linarith
  have hb_lt : b < 1 / 2 := by
    by_contra hge
    push Not at hge
    have hid : 2 * b ^ 2 + (3 * a ^ 2 - 2 * a - 1) * b + a * (1 - a) =
        a ^ 2 / 2 + (b - 1 / 2) * (2 * b + 3 * a ^ 2 - 2 * a) := by ring
    have hpos : 0 < a ^ 2 / 2 + (b - 1 / 2) * (2 * b + 3 * a ^ 2 - 2 * a) := by
      have h1 : 0 < a ^ 2 / 2 := by positivity
      have h2 : 0 ≤ (b - 1 / 2) * (2 * b + 3 * a ^ 2 - 2 * a) := by
        have h3a2 : 0 ≤ 3 * a ^ 2 := by positivity
        exact mul_nonneg (by linarith) (by linarith)
      linarith
    linarith
  set t : ℝ := (b - a) / a ^ 2
  have hb_eq : b = a + t * a ^ 2 := by
    dsimp [t]; have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha0.ne'; field_simp; ring
  have ht_lo : -1 ≤ t := by
    have h10nn := hqnn 10; rw [hq10] at h10nn
    dsimp [t]; rw [le_div_iff₀ (pow_pos ha0 2)]; linarith
  have ht_hi : t ≤ 3 := by
    have h12nn := hqnn 12; rw [hq12] at h12nn
    have h58 : (5 / 8 : ℝ) * b ≤ a := by
      have hfac : (1 - b) * (1 + b ^ 2) - 5 / 8 = (1 - 2 * b) * (3 - 2 * b + 4 * b ^ 2) / 8 := by ring
      have hge58 : 5 / 8 ≤ (1 - b) * (1 + b ^ 2) := by
        have h1 : 0 ≤ (1 - 2 * b) * (3 - 2 * b + 4 * b ^ 2) := by
          have hb2 : 0 ≤ 4 * b ^ 2 := by positivity
          exact mul_nonneg (by linarith) (by linarith)
        linarith
      have hmul : (5 / 8 : ℝ) * b ≤ b * ((1 - b) * (1 + b ^ 2)) := by
        have := mul_le_mul_of_nonneg_left hge58 hb0.le; linarith
      have hexp : b * ((1 - b) * (1 + b ^ 2)) = b - b ^ 2 + b ^ 3 - b ^ 4 := by ring
      linarith
    have hba : b - a ≤ b ^ 2 := by
      have hcu : 0 ≤ b ^ 3 * (1 - b) := mul_nonneg (pow_nonneg hb0.le 3) (by linarith)
      have hexp : b ^ 3 * (1 - b) = b ^ 3 - b ^ 4 := by ring
      linarith
    have hb2_le : b ^ 2 ≤ 3 * a ^ 2 := by
      have hsq : ((5 / 8 : ℝ) * b) ^ 2 ≤ a ^ 2 :=
        sq_le_sq' (by linarith) h58
      have h0 : 0 ≤ b ^ 2 := sq_nonneg b
      linarith [show ((5 / 8 : ℝ) * b) ^ 2 = (25 / 64 : ℝ) * b ^ 2 by ring]
    dsimp [t]; rw [div_le_iff₀ (pow_pos ha0 2)]; linarith
  refine ⟨hb_eq, ha_le, ht_lo, ht_hi, ?_⟩
  intro n hn
  have hmatch_low : ∀ m ≤ 13, q m = eval2 (uPoly2 m) a t := by
    intro m hm
    induction m using Nat.strong_induction_on with
    | h m ih =>
      rcases Nat.lt_or_ge m 7 with hlt | hge
      · interval_cases m
        · rw [hq0, uPoly2_0]; simp [eval2, evalZ]
        · rw [hq1, uPoly2_1]; rfl
        · rw [hq2, uPoly2_2]; rfl
        · rw [hq3, hb_eq, uPoly2_3]; simp [eval2, evalZ]; ring
        · rw [hq4, uPoly2_4]; rfl
        · rw [hq5, uPoly2_5]; simp [eval2, evalZ]; ring
        · rw [hq6, hb_eq, uPoly2_6]; simp [eval2, evalZ]; ring
      · by_cases hm7 : m = 7
        · subst hm7; rw [hq7, uPoly2_7]; rfl
        · have hnz : isInitZeroBPos m = false := by
            unfold isInitZeroBPos
            simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
            omega
          cases m with
          | zero => omega
          | succ k =>
            rw [eval2_uPoly2_succ hge hnz a t, eval2_sPoly2 hge a t,
              ← ih (k + 1 - 3) (by omega) (by omega),
              ← ih (k + 1 - 5) (by omega) (by omega),
              ← ih (k + 1 - 7) (by omega) (by omega), ← hb_eq]
            have hge8 : 8 ≤ k + 1 := by omega
            interval_cases (k + 1)
            · rw [hq8, hq5, hq3, hq1]; ring
            · rw [hq9, hq6, hq4, hq2]; ring
            · rw [hq10, hq7, hq5, hq3]; ring
            · rw [hq11, hq4]; ring
            · rw [hq12, hq9, hq7, hq5]; ring
            · rw [hq13]; ring
  exact hmatch_low n hn

lemma bpos_false {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
    {q : ℕ → ℝ} (hqnn : ∀ n, 0 ≤ q n) (hq0 : q 0 = 1)
    (hrel : ∀ n, 1 ≤ n →
      q n + (if 3 ≤ n then b * q (n - 3) else 0) +
        (if 5 ≤ n then a * q (n - 5) else 0) + (if 7 ≤ n then q (n - 7) else 0) = 0 ∨
      q n + (if 3 ≤ n then b * q (n - 3) else 0) +
        (if 5 ≤ n then a * q (n - 5) else 0) + (if 7 ≤ n then q (n - 7) else 0) = 1) : False := by
  obtain ⟨hb_eq, ha_le, ht_lo, ht_hi, hinit⟩ := bpos_init ha0 ha1 hb0 hb1 hqnn hq0 hrel
  set t : ℝ := (b - a) / a ^ 2
  have hSpos : ∀ n, 14 ≤ n → n ≤ 25 → 0 < eval2 (sPoly2 n) a t := by
    intro n h14 h25
    have hchk : checkPos2 0 1 3 (-1) 3 1 (stripA (sPoly2 n)).2 = true :=
      checkS14_25Aux_sound certS14_25 n h25 h14
    have hpos := eval2_pos_of_checkPos2 (a := a) (t := t) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hchk (by norm_num; linarith) (by norm_num; linarith)
      (by norm_num; linarith) (by norm_num; linarith)
    exact eval2_kill_pos_of_strip ha0 hpos
  have hmatch : ∀ n ≤ 25, q n = eval2 (uPoly2 n) a t := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn25
      rcases le_or_gt n 13 with hle13 | hgt13
      · exact hinit n hle13
      · have h7 : 7 ≤ n := by omega
        have hnz : isInitZeroBPos n = false := by
          unfold isInitZeroBPos; simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]; omega
        have hposS := hSpos n (by omega) hn25
        have hs_eq : b * q (n - 3) + a * q (n - 5) + q (n - 7) = eval2 (sPoly2 n) a t := by
          rw [ih (n - 3) (by omega) (by omega), ih (n - 5) (by omega) (by omega),
            ih (n - 7) (by omega) (by omega), eval2_sPoly2 h7 a t, ← hb_eq]
        have hr := hrel n (by omega)
        simp only [show (3 : ℕ) ≤ n by omega, show (5 : ℕ) ≤ n by omega, h7, ↓reduceIte] at hr
        have hqn := hqnn n
        have hr1 : q n + (b * q (n - 3) + a * q (n - 5) + q (n - 7)) = 1 := by
          rcases hr with h0 | h1 <;> linarith
        cases n with
        | zero => omega
        | succ m =>
          rw [eval2_uPoly2_succ h7 hnz a t]
          linarith
  have hEx_le : ∀ n, 7 ≤ n → n ≤ 26 → eval2 (exPoly2 n) a t ≤ 0 := by
    intro n h7 hn26
    have hs_eq : b * q (n - 3) + a * q (n - 5) + q (n - 7) = eval2 (sPoly2 n) a t := by
      rw [hmatch (n - 3) (by omega), hmatch (n - 5) (by omega), hmatch (n - 7) (by omega),
        eval2_sPoly2 h7 a t, ← hb_eq]
    have hr := hrel n (by omega)
    simp only [show (3 : ℕ) ≤ n by omega, show (5 : ℕ) ≤ n by omega, h7, ↓reduceIte] at hr
    have hqn := hqnn n
    have hle1 : eval2 (sPoly2 n) a t ≤ 1 := by rcases hr with h0 | h1 <;> linarith
    unfold exPoly2
    rw [eval2_trim2, eval2_sub2]
    simp only [eval2, evalZ, Int.cast_one, mul_zero, add_zero]
    linarith
  have hkill := boxTree_sound ha0 bPosBoxTree 0 1 3 (-1) 3 1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith) certBoxTree
  have h12 := hEx_le 12 (by omega) (by omega)
  have h13 := hEx_le 13 (by omega) (by omega)
  have h24 := hEx_le 24 (by omega) (by omega)
  have h26 := hEx_le 26 (by omega) (by omega)
  have hsum : eval2 sumEx24_26 a t ≤ 0 := by
    unfold sumEx24_26; rw [eval2_trim2, eval2_add2]; linarith
  rcases hkill with h | h | h | h <;> linarith

-- ============================================================================
-- Section 5: Reversal lemma and polynomial coefficient extraction
-- ============================================================================

lemma rev_even7 (a b : ℝ) :
    (1 + C a * X ^ 2 + C b * X ^ 4 + X ^ 7).reverse =
      1 + C b * X ^ 3 + C a * X ^ 5 + X ^ 7 := by
  set P : ℝ[X] := 1 + C a * X ^ 2 + C b * X ^ 4 + X ^ 7
  have hcoeff : ∀ n, P.coeff n =
      (if n = 0 then 1 else 0) + (if n = 2 then a else 0) +
      (if n = 4 then b else 0) + (if n = 7 then 1 else 0) := by
    intro n; simp [P, coeff_one, coeff_X_pow]
  have hp0 : P.coeff 0 = 1 := by rw [hcoeff 0]; norm_num
  have hp7 : P.coeff 7 = 1 := by rw [hcoeff 7]; norm_num
  have hdeg : P.natDegree = 7 := by
    apply le_antisymm
    · refine natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
      rw [hcoeff n]
      have a1 : n ≠ 0 := by omega
      have a2 : n ≠ 2 := by omega
      have a3 : n ≠ 4 := by omega
      have a4 : n ≠ 7 := by omega
      simp [a1, a2, a3, a4]
    · exact le_natDegree_of_ne_zero (by rw [hp7]; norm_num)
  have hmonic : P.Monic := by show P.leadingCoeff = 1; rw [leadingCoeff, hdeg, hp7]
  obtain ⟨-, -, hdr, hcr⟩ := OMA.R_Mathoverflow339137_mathoverflow_339137_R1.rev_facts hmonic hp0
  ext n
  rcases Nat.lt_or_ge 7 n with hgt | hle
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    have a1 : n ≠ 0 := by omega
    have a2 : n ≠ 3 := by omega
    have a3 : n ≠ 5 := by omega
    have a4 : n ≠ 7 := by omega
    simp [coeff_one, coeff_X_pow, a1, a2, a3, a4]
  · rw [hcr n (by omega), hdeg, hcoeff (7 - n)]
    simp only [coeff_add, coeff_one, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    have e1 : (7 - n = 0) ↔ (n = 7) := by omega
    have e2 : (7 - n = 2) ↔ (n = 5) := by omega
    have e3 : (7 - n = 4) ↔ (n = 3) := by omega
    have e4 : (7 - n = 7) ↔ (n = 0) := by omega
    simp only [e1, e2, e3, e4]
    ring

lemma rev_coeff (a b : ℝ) (Q : ℝ[X]) (n : ℕ) :
    ((1 + C b * X ^ 3 + C a * X ^ 5 + X ^ 7) * Q).coeff n =
      Q.coeff n + (if 3 ≤ n then b * Q.coeff (n - 3) else 0) +
        (if 5 ≤ n then a * Q.coeff (n - 5) else 0) +
        (if 7 ≤ n then Q.coeff (n - 7) else 0) := by
  simp only [add_mul, one_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_X_pow_mul']
  split_ifs <;> ring

end Degree7H2

theorem OMA.solution : OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1.H2 := by
  intro a b ha0 ha1 hb0 hb1 Q hQ hqnn hq0 _ hzo _
  have hrc := (OMA.R_Mathoverflow339137_mathoverflow_339137_R1.isZeroOne_iff _).mp hzo
  obtain ⟨-, hqr0, -, -⟩ := OMA.R_Mathoverflow339137_mathoverflow_339137_R1.rev_facts hQ hq0
  have hqrnn : ∀ n, 0 ≤ Q.reverse.coeff n := fun n => by rw [coeff_reverse]; exact hqnn _
  have hRr : ∀ n, ((1 + C b * X ^ 3 + C a * X ^ 5 + X ^ 7) * Q.reverse).coeff n = 0 ∨
      ((1 + C b * X ^ 3 + C a * X ^ 5 + X ^ 7) * Q.reverse).coeff n = 1 := by
    intro n
    rw [← Degree7H2.rev_even7 a b, ← reverse_mul_of_domain, coeff_reverse]
    exact hrc _
  have hrel : ∀ n, 1 ≤ n →
      Q.reverse.coeff n + (if 3 ≤ n then b * Q.reverse.coeff (n - 3) else 0) +
        (if 5 ≤ n then a * Q.reverse.coeff (n - 5) else 0) +
        (if 7 ≤ n then Q.reverse.coeff (n - 7) else 0) = 0 ∨
      Q.reverse.coeff n + (if 3 ≤ n then b * Q.reverse.coeff (n - 3) else 0) +
        (if 5 ≤ n then a * Q.reverse.coeff (n - 5) else 0) +
        (if 7 ≤ n then Q.reverse.coeff (n - 7) else 0) = 1 := fun n _ => by
    have := hRr n
    rwa [Degree7H2.rev_coeff] at this
  rcases eq_or_lt_of_le hb0 with rfl | hbpos
  · have hrel0 : ∀ n, 1 ≤ n →
        Q.reverse.coeff n + (if 5 ≤ n then a * Q.reverse.coeff (n - 5) else 0) +
          (if 7 ≤ n then Q.reverse.coeff (n - 7) else 0) = 0 ∨
        Q.reverse.coeff n + (if 5 ≤ n then a * Q.reverse.coeff (n - 5) else 0) +
          (if 7 ≤ n then Q.reverse.coeff (n - 7) else 0) = 1 := fun n hn => by
      simpa using hrel n hn
    exact Degree7H2.b0_false ha0 ha1 hqrnn hqr0 hrel0
  · exact Degree7H2.bpos_false ha0 ha1 hbpos hb1 hqrnn hqr0 hrel
