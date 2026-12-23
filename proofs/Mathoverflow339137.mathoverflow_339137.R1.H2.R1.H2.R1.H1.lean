-- Credit: @devallibus
import OMAReductions.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1
import Mathlib

-- Proof of step Mathoverflow339137.mathoverflow_339137.R1.H2.R1.H2.R1.H1:
-- No trinomial `1 + b x^3 + x^7` (`0 < b < 1`) has a monic nonnegative cofactor `Q`
-- (`Q_0 = 1`, `7 < deg Q`) making a `0, 1` product.

/-!
# Refutation of the degree-7 trinomial family `1 + b x^3 + x^7`

For any `b ∈ (0, 1)` and any nonnegative `Q` with `Q_0 = 1` making `(1 + b x^3 + x^7) * Q` a
`0, 1` polynomial:

1. Direct coefficient elimination at degrees `1, ..., 21` forces
   `Q_1 = Q_2 = Q_4 = Q_5 = Q_7 = Q_8 = Q_11 = Q_14 = 0` unconditionally for all `b ∈ (0, 1)`,
   and degree `13` forces `b ≤ 1 / 2`.
2. On `(0, 1 / 2]`, the remaining terms follow the exact integer-polynomial recurrence
   `Q_n = 1 - b Q_(n-3) - Q_(n-7)`.
3. A kernel-verified homogeneous Bernstein positivity check over `10` dyadic half-open intervals
   partitioning `(0, 1 / 2]` proves that every intermediate sum `b Q_(n-3) + Q_(n-7)` stays
   strictly positive until degree `n ∈ {33, 38, 47, 53}`, where it strictly exceeds `1`.
-/

open Polynomial

namespace Trinomial73

/-- Horner evaluation of an integer polynomial `[a_0, a_1, ..., a_d]` at `b : ℝ`. -/
def evalZ : List ℤ → ℝ → ℝ
  | [], _ => 0
  | a :: rest, b => (a : ℝ) + b * evalZ rest b

/-- Coefficientwise addition of integer lists. -/
def addList : List ℤ → List ℤ → List ℤ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: addList xs ys

/-- Scalar multiplication of an integer list. -/
def scaleList (k : ℤ) : List ℤ → List ℤ
  | [] => []
  | x :: xs => (k * x) :: scaleList k xs

/-- Coefficientwise subtraction of integer lists. -/
def subList (xs ys : List ℤ) : List ℤ := addList xs (scaleList (-1) ys)

/-- Multiply a homogeneous bivariate polynomial `∑ c_i u^(m-i) v^i` by `α u + β v`. -/
def mulLin (α β : ℤ) (cs : List ℤ) : List ℤ :=
  addList (scaleList α cs ++ [0]) (0 :: scaleList β cs)

/-- Homogeneous bivariate evaluation `∑ c_i u^(m-i) v^i` of a nonempty list `cs`. -/
def evalHom : List ℤ → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | [c], _, _ => (c : ℝ)
  | c :: rest, u, v => (c : ℝ) * u ^ rest.length + v * evalHom rest u v

/-- Exact scaled Bernstein transform via homogeneous Horner evaluation:
returns `(H, P)` of equal positive length such that for `u + v = 1` and `D b = pL u + pU v`,
`evalHom H u v = D^(deg) * evalZ p b` and `evalHom P u v = D^(deg)`. -/
def homEvalAux (pL pU D : ℤ) : List ℤ → List ℤ × List ℤ
  | [] => ([0], [1])
  | [a] => ([a], [1])
  | a :: rest =>
    let res := homEvalAux pL pU D rest
    let pr' := mulLin D D res.2
    (addList (scaleList a pr') (mulLin pL pU res.1), pr')

/-- Check that every entry of a list is nonnegative. -/
def allNonneg : List ℤ → Bool
  | [] => true
  | c :: rest => decide (0 ≤ c) && allNonneg rest

/-- Check that the last entry of a list is strictly positive. -/
def lastPos : List ℤ → Bool
  | [] => false
  | [c] => decide (0 < c)
  | _ :: rest => lastPos rest

/-- Check that `p(b) > 0` on the half-open interval `(pL / D, pU / D]` via scaled Bernstein form. -/
def checkPos (pL pU D : ℤ) (p : List ℤ) : Bool :=
  let cs := (homEvalAux pL pU D p).1
  allNonneg cs && lastPos cs

-- Soundness of `evalZ` operations

lemma evalZ_addList (xs ys : List ℤ) (b : ℝ) :
    evalZ (addList xs ys) b = evalZ xs b + evalZ ys b := by
  induction xs generalizing ys with
  | nil => simp [addList, evalZ]
  | cons x xs ih =>
    cases ys with
    | nil => simp [addList, evalZ]
    | cons y ys =>
      simp only [addList, evalZ, Int.cast_add, ih ys]
      ring

lemma evalZ_scaleList (k : ℤ) (xs : List ℤ) (b : ℝ) :
    evalZ (scaleList k xs) b = (k : ℝ) * evalZ xs b := by
  induction xs with
  | nil => simp [scaleList, evalZ]
  | cons x xs ih =>
    simp only [scaleList, evalZ, Int.cast_mul, ih]
    ring

lemma evalZ_subList (xs ys : List ℤ) (b : ℝ) :
    evalZ (subList xs ys) b = evalZ xs b - evalZ ys b := by
  unfold subList
  rw [evalZ_addList, evalZ_scaleList]
  norm_num
  ring

-- Length and soundness lemmas for `evalHom`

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
  | cons c rest =>
    simp [evalHom]

lemma evalHom_mulLin (α β : ℤ) (cs : List ℤ) (h : cs ≠ []) (u v : ℝ) :
    evalHom (mulLin α β cs) u v = ((α : ℝ) * u + (β : ℝ) * v) * evalHom cs u v := by
  unfold mulLin
  have hlen : (scaleList α cs ++ [0]).length = (0 :: scaleList β cs).length := by
    simp [length_scaleList]
  rw [evalHom_addList hlen]
  have hne1 : scaleList α cs ≠ [] := by
    cases cs with
    | nil => contradiction
    | cons _ _ => simp [scaleList]
  have hne2 : scaleList β cs ≠ [] := by
    cases cs with
    | nil => contradiction
    | cons _ _ => simp [scaleList]
  rw [evalHom_append_zero _ hne1, evalHom_cons_zero _ hne2, evalHom_scaleList, evalHom_scaleList]
  ring

lemma homEvalAux_spec (pL pU D : ℤ) (p : List ℤ) {u v b : ℝ}
    (huv : u + v = 1) (hb : (D : ℝ) * b = (pL : ℝ) * u + (pU : ℝ) * v) :
    let res := homEvalAux pL pU D p
    res.1.length = res.2.length ∧ res.1 ≠ [] ∧ res.2 ≠ [] ∧
    evalHom res.2 u v = (D : ℝ) ^ (res.2.length - 1) ∧
    evalHom res.1 u v = (D : ℝ) ^ (res.2.length - 1) * evalZ p b := by
  induction p with
  | nil =>
    simp [homEvalAux, evalHom, evalZ]
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp [homEvalAux, evalHom, evalZ]
    | cons r rs =>
      obtain ⟨hlen, hne1, hne2, hP, hH⟩ := ih
      simp only [homEvalAux]
      set res := homEvalAux pL pU D (r :: rs)
      have hlen_mul : (scaleList a (mulLin D D res.2)).length = (mulLin pL pU res.1).length := by
        rw [length_scaleList, length_mulLin, length_mulLin, hlen]
      have hne_pr' : mulLin D D res.2 ≠ [] := by
        intro h0
        have := congrArg List.length h0
        rw [length_mulLin] at this
        simp at this
      have hlen_out : (addList (scaleList a (mulLin D D res.2)) (mulLin pL pU res.1)).length =
          (mulLin D D res.2).length := by
        rw [length_addList_eq hlen_mul, length_scaleList]
      have hne_out : addList (scaleList a (mulLin D D res.2)) (mulLin pL pU res.1) ≠ [] := by
        intro h0
        have := congrArg List.length h0
        rw [hlen_out, length_mulLin] at this
        simp at this
      have hpos_len : 1 ≤ res.2.length := by
        cases h2 : res.2 with
        | nil => exact absurd h2 hne2
        | cons _ _ => simp
      have hexp : (mulLin D D res.2).length - 1 = (res.2.length - 1) + 1 := by
        rw [length_mulLin]; omega
      have hP' : evalHom (mulLin D D res.2) u v = (D : ℝ) ^ ((mulLin D D res.2).length - 1) := by
        rw [evalHom_mulLin D D res.2 hne2, hP, hexp, pow_succ]
        have : (D : ℝ) * u + (D : ℝ) * v = (D : ℝ) := by linear_combination (D : ℝ) * huv
        rw [this]; ring
      have hH' : evalHom (addList (scaleList a (mulLin D D res.2)) (mulLin pL pU res.1)) u v =
          (D : ℝ) ^ ((mulLin D D res.2).length - 1) * evalZ (a :: r :: rs) b := by
        rw [evalHom_addList hlen_mul, evalHom_scaleList, hP', evalHom_mulLin pL pU res.1 hne1,
          hH, hexp, pow_succ]
        rw [show evalZ (a :: r :: rs) b = (a : ℝ) + b * evalZ (r :: rs) b from rfl]
        have : ((pL : ℝ) * u + (pU : ℝ) * v) * ((D : ℝ) ^ (res.2.length - 1) * evalZ (r :: rs) b) =
            (D : ℝ) ^ (res.2.length - 1) * (D : ℝ) * (b * evalZ (r :: rs) b) := by
          rw [← hb]; ring
        linarith
      exact ⟨hlen_out, hne_out, hne_pr', hP', hH'⟩

lemma evalHom_pos_of_checks {cs : List ℤ} (hnn : allNonneg cs = true) (hlast : lastPos cs = true)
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

/-- Soundness of `checkPos`: if `checkPos pL pU D p = true` and `pL / D < b ≤ pU / D` with `0 < D`
and `pL < pU`, then `0 < evalZ p b`. -/
lemma evalZ_pos_of_checkPos {pL pU D : ℤ} (hD : 0 < D) (hLU : pL < pU) {p : List ℤ}
    (hok : checkPos pL pU D p = true) {b : ℝ}
    (hlo : (pL : ℝ) / (D : ℝ) < b) (hhi : b ≤ (pU : ℝ) / (D : ℝ)) :
    0 < evalZ p b := by
  simp only [checkPos, Bool.and_eq_true] at hok
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hLU' : (pL : ℝ) < (pU : ℝ) := by exact_mod_cast hLU
  have hdiff : (0 : ℝ) < (pU : ℝ) - (pL : ℝ) := by linarith
  set u : ℝ := ((pU : ℝ) - (D : ℝ) * b) / ((pU : ℝ) - (pL : ℝ))
  set v : ℝ := ((D : ℝ) * b - (pL : ℝ)) / ((pU : ℝ) - (pL : ℝ))
  have hDb_gt : (pL : ℝ) < (D : ℝ) * b := by
    have := (div_lt_iff₀ hDpos).mp hlo; linarith
  have hDb_le : (D : ℝ) * b ≤ (pU : ℝ) := by
    have := (le_div_iff₀ hDpos).mp hhi; linarith
  have hu : 0 ≤ u := div_nonneg (by linarith) hdiff.le
  have hv : 0 < v := div_pos (by linarith) hdiff
  have huv : u + v = 1 := by
    dsimp [u, v]
    field_simp [hdiff.ne']
    ring
  have hb : (D : ℝ) * b = (pL : ℝ) * u + (pU : ℝ) * v := by
    dsimp [u, v]
    field_simp [hdiff.ne']
    ring
  obtain ⟨-, -, -, -, hH⟩ := homEvalAux_spec pL pU D p huv hb
  have hpos : 0 < evalHom (homEvalAux pL pU D p).1 u v :=
    evalHom_pos_of_checks hok.1 hok.2 hu hv
  rw [hH] at hpos
  have hDpow : 0 < (D : ℝ) ^ ((homEvalAux pL pU D p).2.length - 1) := pow_pos hDpos _
  nlinarith

-- Exact polynomial recurrence for `1 + b x^3 + x^7`

/-- Indices where `q n = 0` unconditionally for all `b ∈ (0, 1)`. -/
def isInitZero (n : ℕ) : Bool :=
  n == 1 || n == 2 || n == 4 || n == 5 || n == 7 || n == 8 || n == 11 || n == 14

/-- Trim trailing zeros from a polynomial list to keep degree minimal. -/
def trimZ : List ℤ → List ℤ
  | [] => []
  | a :: rest =>
    match trimZ rest with
    | [] => if a == 0 then [] else [a]
    | t => a :: t

lemma evalZ_trimZ (p : List ℤ) (b : ℝ) : evalZ (trimZ p) b = evalZ p b := by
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
      change (a : ℝ) + b * evalZ (t :: ts) b = (a : ℝ) + b * evalZ rest b
      rw [ih]

/-- Memoized bottom-up table `[u_n, u_(n-1), ..., u_0]` computed in `O(n)` steps. -/
def uTable : ℕ → List (List ℤ)
  | 0 => [[1]]
  | n + 1 =>
    let prev := uTable n
    let un :=
      if isInitZero (n + 1) then []
      else
        let term3 := if 3 ≤ n + 1 then 0 :: prev.getD 2 [] else []
        let term7 := if 7 ≤ n + 1 then prev.getD 6 [] else []
        trimZ (subList [1] (addList term3 term7))
    un :: prev

/-- The `n`-th exact integer polynomial `uPoly n` for `q_n(b)`. -/
def uPoly (n : ℕ) : List ℤ := (uTable n).getD 0 []

lemma uTable_getD (n k : ℕ) (hk : k ≤ n) : (uTable n).getD k [] = uPoly (n - k) := by
  induction n generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  | succ m ih =>
    cases k with
    | zero => rfl
    | succ j =>
      simp only [uTable, List.getD_cons_succ]
      rw [ih j (by omega)]
      congr 1
      omega

def sPoly (n : ℕ) : List ℤ :=
  let term3 := if 3 ≤ n then 0 :: uPoly (n - 3) else []
  let term7 := if 7 ≤ n then uPoly (n - 7) else []
  trimZ (addList term3 term7)

lemma evalZ_sPoly {n : ℕ} (h7 : 7 ≤ n) (b : ℝ) :
    evalZ (sPoly n) b = b * evalZ (uPoly (n - 3)) b + evalZ (uPoly (n - 7)) b := by
  have h3 : 3 ≤ n := by omega
  unfold sPoly
  simp only [h3, h7, ↓reduceIte, evalZ_trimZ, evalZ_addList, evalZ]
  ring

lemma evalZ_uPoly_succ {n : ℕ} (h7 : 7 ≤ n + 1) (hnz : isInitZero (n + 1) = false) (b : ℝ) :
    evalZ (uPoly (n + 1)) b = 1 - evalZ (sPoly (n + 1)) b := by
  have h3 : 3 ≤ n + 1 := by omega
  have h2 : 2 ≤ n := by omega
  have h6 : 6 ≤ n := by omega
  unfold uPoly
  simp only [uTable, List.getD_cons_zero, hnz, Bool.false_eq_true, ↓reduceIte, h3, h7,
    uTable_getD n 2 h2, uTable_getD n 6 h6, evalZ_trimZ, evalZ_subList, evalZ_addList,
    evalZ, Int.cast_one, mul_zero, add_zero]
  rw [evalZ_sPoly h7 b]
  have e3 : n + 1 - 3 = n - 2 := by omega
  have e7 : n + 1 - 7 = n - 6 := by omega
  rw [e3, e7]
  ring

/-- Single linear pass over `uTable m` checking `checkPos pL pU D (sPoly k)` for all `7 ≤ k ≤ m`
excluding `isInitZero`. -/
def checkAllTable (pL pU D : ℤ) : ℕ → List (List ℤ) → Bool
  | 0, _ => true
  | m + 1, tbl =>
    let prev := tbl.tail
    let k := m + 1
    let ok :=
      if k < 7 || isInitZero k then true
      else checkPos pL pU D (trimZ (addList (0 :: prev.getD 2 []) (prev.getD 6 [])))
    ok && checkAllTable pL pU D m prev

def checkKillInterval (pL pU D : ℤ) (nKill : ℕ) : Bool :=
  if 7 ≤ nKill then
    let prev := uTable (nKill - 1)
    let sKill := trimZ (addList (0 :: prev.getD 2 []) (prev.getD 6 []))
    checkAllTable pL pU D (nKill - 1) prev && checkPos pL pU D (trimZ (subList sKill [1]))
  else false

lemma checkAllTable_sound {pL pU D : ℤ} {m : ℕ}
    (h : checkAllTable pL pU D m (uTable m) = true) :
    ∀ k ≤ m, 7 ≤ k → isInitZero k = false → checkPos pL pU D (sPoly k) = true := by
  induction m with
  | zero => intro k hk h7; omega
  | succ j ih =>
    simp only [checkAllTable, uTable, List.tail_cons, Bool.and_eq_true] at h
    intro k hk h7 hnz
    rcases Nat.lt_or_eq_of_le hk with hlt | rfl
    · exact ih h.2 k (by omega) h7 hnz
    · have hlt7 : decide (j + 1 < 7) = false := decide_eq_false (by omega)
      have h1 := h.1
      simp only [hlt7, hnz, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h1
      have h2 : 2 ≤ j := by omega
      have h6 : 6 ≤ j := by omega
      rw [uTable_getD j 2 h2, uTable_getD j 6 h6] at h1
      have h3 : 3 ≤ j + 1 := by omega
      have e3 : j + 1 - 3 = j - 2 := by omega
      have e7 : j + 1 - 7 = j - 6 := by omega
      unfold sPoly
      simp only [h3, h7, ↓reduceIte, e3, e7]
      exact h1

/-- Master interval contradiction lemma: if `checkKillInterval pL pU D nKill = true`,
then no nonnegative sequence `q` matching `uPoly` on `0..6` (plus initial zeros `7,8,11,14`)
can satisfy `q n + b * q (n - 3) + q (n - 7) ∈ {0, 1}` for all `n ≥ 7`. -/
lemma kill_of_check {pL pU D : ℤ} (hD : 0 < D) (hLU : pL < pU) {nKill : ℕ}
    (hok : checkKillInterval pL pU D nKill = true)
    {b : ℝ} (hlo : (pL : ℝ) / (D : ℝ) < b) (hhi : b ≤ (pU : ℝ) / (D : ℝ))
    {q : ℕ → ℝ} (hqnn : ∀ n, 0 ≤ q n)
    (hrel : ∀ n, 7 ≤ n → q n + b * q (n - 3) + q (n - 7) = 0 ∨
      q n + b * q (n - 3) + q (n - 7) = 1)
    (hinit : ∀ n, n < 7 ∨ isInitZero n = true → q n = evalZ (uPoly n) b) : False := by
  unfold checkKillInterval at hok
  split_ifs at hok with h7N
  simp only [Bool.and_eq_true] at hok
  obtain ⟨hallS, hkill⟩ := hok
  have hS := checkAllTable_sound hallS
  have h2 : 2 ≤ nKill - 1 := by omega
  have h6 : 6 ≤ nKill - 1 := by omega
  rw [uTable_getD (nKill - 1) 2 h2, uTable_getD (nKill - 1) 6 h6] at hkill
  have hsKill_eq : trimZ (addList (0 :: uPoly (nKill - 1 - 2)) (uPoly (nKill - 1 - 6))) =
      sPoly nKill := by
    have h3 : 3 ≤ nKill := by omega
    have e3 : nKill - 1 - 2 = nKill - 3 := by omega
    have e7 : nKill - 1 - 6 = nKill - 7 := by omega
    unfold sPoly
    simp only [h3, h7N, ↓reduceIte, e3, e7]
  rw [hsKill_eq] at hkill
  have hmatch : ∀ n < nKill, q n = evalZ (uPoly n) b := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases hbase : n < 7 ∨ isInitZero n = true
      · exact hinit n hbase
      · push Not at hbase
        obtain ⟨h7n, hnz⟩ := hbase
        have hnz' : isInitZero n = false := Bool.eq_false_iff.mpr hnz
        have hposS : 0 < evalZ (sPoly n) b :=
          evalZ_pos_of_checkPos hD hLU (hS n (by omega) h7n hnz') hlo hhi
        have ih3 : q (n - 3) = evalZ (uPoly (n - 3)) b := ih (n - 3) (by omega) (by omega)
        have ih7 : q (n - 7) = evalZ (uPoly (n - 7)) b := ih (n - 7) (by omega) (by omega)
        have hs_eq : b * q (n - 3) + q (n - 7) = evalZ (sPoly n) b := by
          rw [ih3, ih7, evalZ_sPoly h7n b]
        have hr := hrel n h7n
        have hq0 := hqnn n
        have hr1 : q n + (b * q (n - 3) + q (n - 7)) = 1 := by
          rcases hr with h0 | h1
          · linarith
          · linarith
        cases n with
        | zero => omega
        | succ m =>
          rw [evalZ_uPoly_succ h7n hnz' b]
          linarith
  have ih3 : q (nKill - 3) = evalZ (uPoly (nKill - 3)) b := hmatch (nKill - 3) (by omega)
  have ih7 : q (nKill - 7) = evalZ (uPoly (nKill - 7)) b := hmatch (nKill - 7) (by omega)
  have hex : 0 < evalZ (trimZ (subList (sPoly nKill) [1])) b :=
    evalZ_pos_of_checkPos hD hLU hkill hlo hhi
  rw [evalZ_trimZ, evalZ_subList, evalZ_sPoly h7N b] at hex
  simp only [evalZ, Int.cast_one, mul_zero, add_zero] at hex
  have hr := hrel nKill h7N
  have hqN := hqnn nKill
  rw [ih3, ih7] at hr
  rcases hr with h0 | h1 <;> linarith

-- Unconditional initial zeros (`q 1 = q 2 = q 4 = q 5 = q 7 = q 8 = q 11 = q 14 = 0`) and `b ≤ 1/2`

private lemma pc1 (b : ℝ) (Q : ℝ[X]) : ((1 + C b * X ^ 3 + X ^ 7) * Q).coeff 1 = Q.coeff 1 := by
  simp [add_mul, mul_assoc, coeff_X_pow_mul']

private lemma pc2 (b : ℝ) (Q : ℝ[X]) : ((1 + C b * X ^ 3 + X ^ 7) * Q).coeff 2 = Q.coeff 2 := by
  simp [add_mul, mul_assoc, coeff_X_pow_mul']

private lemma pc3 (b : ℝ) (Q : ℝ[X]) :
    ((1 + C b * X ^ 3 + X ^ 7) * Q).coeff 3 = Q.coeff 3 + b * Q.coeff 0 := by
  simp [add_mul, mul_assoc, coeff_X_pow_mul']

private lemma pc4 (b : ℝ) (Q : ℝ[X]) :
    ((1 + C b * X ^ 3 + X ^ 7) * Q).coeff 4 = Q.coeff 4 + b * Q.coeff 1 := by
  simp [add_mul, mul_assoc, coeff_X_pow_mul']

private lemma pc5 (b : ℝ) (Q : ℝ[X]) :
    ((1 + C b * X ^ 3 + X ^ 7) * Q).coeff 5 = Q.coeff 5 + b * Q.coeff 2 := by
  simp [add_mul, mul_assoc, coeff_X_pow_mul']

private lemma pc6 (b : ℝ) (Q : ℝ[X]) :
    ((1 + C b * X ^ 3 + X ^ 7) * Q).coeff 6 = Q.coeff 6 + b * Q.coeff 3 := by
  simp [add_mul, mul_assoc, coeff_X_pow_mul']

private lemma pc_ge7 (b : ℝ) (Q : ℝ[X]) (n : ℕ) (hn : 7 ≤ n) :
    ((1 + C b * X ^ 3 + X ^ 7) * Q).coeff n =
      Q.coeff n + b * Q.coeff (n - 3) + Q.coeff (n - 7) := by
  have h3 : 3 ≤ n := by omega
  simp [add_mul, mul_assoc, coeff_X_pow_mul', hn, h3]

lemma init_and_half {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) {q : ℕ → ℝ}
    (hqnn : ∀ n, 0 ≤ q n) (hq0 : q 0 = 1)
    (hr1 : q 1 = 0 ∨ q 1 = 1)
    (hr2 : q 2 = 0 ∨ q 2 = 1)
    (hr3 : q 3 + b * q 0 = 0 ∨ q 3 + b * q 0 = 1)
    (hr4 : q 4 + b * q 1 = 0 ∨ q 4 + b * q 1 = 1)
    (hr5 : q 5 + b * q 2 = 0 ∨ q 5 + b * q 2 = 1)
    (hr6 : q 6 + b * q 3 = 0 ∨ q 6 + b * q 3 = 1)
    (hrel : ∀ n, 7 ≤ n → q n + b * q (n - 3) + q (n - 7) = 0 ∨
      q n + b * q (n - 3) + q (n - 7) = 1) :
    b ≤ 1 / 2 ∧
    (∀ n, n < 7 ∨ isInitZero n = true → q n = evalZ (uPoly n) b) := by
  have hq7_4 : q 7 = 0 ∧ q 4 = 0 := by
    have h7 := hrel 7 (by omega)
    rw [show 7 - 3 = 4 by rfl, show 7 - 7 = 0 by rfl, hq0] at h7
    have h4nn := hqnn 4
    have h7nn := hqnn 7
    have hbq4 : b * q 4 = 0 := by
      have := mul_nonneg hb0.le h4nn
      rcases h7 with h | h <;> linarith
    exact ⟨by rcases h7 with h | h <;> linarith, (mul_eq_zero.mp hbq4).resolve_left hb0.ne'⟩
  obtain ⟨hq7, hq4⟩ := hq7_4
  have hq1 : q 1 = 0 := by
    rw [hq4] at hr4
    rcases hr1 with h | h
    · exact h
    · rw [h] at hr4; rcases hr4 with h' | h' <;> linarith
  have hq3 : q 3 = 1 - b := by
    rw [hq0] at hr3; have := hqnn 3; rcases hr3 with h | h <;> linarith
  have hq6 : q 6 = 1 - b + b ^ 2 := by
    rw [hq3] at hr6; have := hqnn 6; rcases hr6 with h | h <;> nlinarith
  have hq2 : q 2 = 0 := by
    rcases hr2 with h | h
    · exact h
    · exfalso
      have h9 := hrel 9 (by omega)
      rw [show 9 - 3 = 6 by rfl, show 9 - 7 = 2 by rfl, hq6, h] at h9
      have h9nn := hqnn 9
      have hpos : 0 < b * (1 - b + b ^ 2) := mul_pos hb0 (by nlinarith [sq_nonneg (b - 1 / 2)])
      rcases h9 with h' | h' <;> linarith
  have hq9 : q 9 = 1 - b + b ^ 2 - b ^ 3 := by
    have h9 := hrel 9 (by omega)
    rw [show 9 - 3 = 6 by rfl, show 9 - 7 = 2 by rfl, hq6, hq2] at h9
    have h9nn := hqnn 9
    have hpos : 0 < b * (1 - b + b ^ 2) := mul_pos hb0 (by nlinarith [sq_nonneg (b - 1 / 2)])
    rcases h9 with h' | h' <;> linarith
  have hq5 : q 5 = 0 := by
    rw [hq2] at hr5
    have h5' : q 5 = 0 ∨ q 5 = 1 := by simpa using hr5
    rcases h5' with h | h
    · exact h
    · exfalso
      have h12 := hrel 12 (by omega)
      rw [show 12 - 3 = 9 by rfl, show 12 - 7 = 5 by rfl, hq9, h] at h12
      have h12nn := hqnn 12
      have hpos : 0 < b * (1 - b + b ^ 2 - b ^ 3) := by
        have : 1 - b + b ^ 2 - b ^ 3 = (1 - b) * (1 + b ^ 2) := by ring
        rw [this]; positivity
      rcases h12 with h' | h' <;> linarith
  have hq12 : q 12 = 1 - b + b ^ 2 - b ^ 3 + b ^ 4 := by
    have h12 := hrel 12 (by omega)
    rw [show 12 - 3 = 9 by rfl, show 12 - 7 = 5 by rfl, hq9, hq5] at h12
    have h12nn := hqnn 12
    have hpos : 0 < b * (1 - b + b ^ 2 - b ^ 3) := by
      have : 1 - b + b ^ 2 - b ^ 3 = (1 - b) * (1 + b ^ 2) := by ring
      rw [this]; positivity
    rcases h12 with h' | h' <;> linarith
  have hq8 : q 8 = 0 := by
    have h8 := hrel 8 (by omega)
    rw [show 8 - 3 = 5 by rfl, show 8 - 7 = 1 by rfl, hq5, hq1] at h8
    have h8' : q 8 = 0 ∨ q 8 = 1 := by simpa using h8
    rcases h8' with h | h
    · exact h
    · exfalso
      have h15 := hrel 15 (by omega)
      rw [show 15 - 3 = 12 by rfl, show 15 - 7 = 8 by rfl, hq12, h] at h15
      have h15nn := hqnn 15
      have hpos : 0 < b * (1 - b + b ^ 2 - b ^ 3 + b ^ 4) := by
        have : 1 - b + b ^ 2 - b ^ 3 + b ^ 4 = (1 - b) * (1 + b ^ 2) + b ^ 4 := by ring
        rw [this]; positivity
      rcases h15 with h' | h' <;> linarith
  have hq15 : q 15 = 1 - b + b ^ 2 - b ^ 3 + b ^ 4 - b ^ 5 := by
    have h15 := hrel 15 (by omega)
    rw [show 15 - 3 = 12 by rfl, show 15 - 7 = 8 by rfl, hq12, hq8] at h15
    have h15nn := hqnn 15
    have hpos : 0 < b * (1 - b + b ^ 2 - b ^ 3 + b ^ 4) := by
      have : 1 - b + b ^ 2 - b ^ 3 + b ^ 4 = (1 - b) * (1 + b ^ 2) + b ^ 4 := by ring
      rw [this]; positivity
    rcases h15 with h' | h' <;> linarith
  have hq11 : q 11 = 0 := by
    have h11 := hrel 11 (by omega)
    rw [show 11 - 3 = 8 by rfl, show 11 - 7 = 4 by rfl, hq8, hq4] at h11
    have h11' : q 11 = 0 ∨ q 11 = 1 := by simpa using h11
    rcases h11' with h | h
    · exact h
    · exfalso
      have h18 := hrel 18 (by omega)
      rw [show 18 - 3 = 15 by rfl, show 18 - 7 = 11 by rfl, hq15, h] at h18
      have h18nn := hqnn 18
      have hpos : 0 < b * (1 - b + b ^ 2 - b ^ 3 + b ^ 4 - b ^ 5) := by
        have : 1 - b + b ^ 2 - b ^ 3 + b ^ 4 - b ^ 5 = (1 - b) * (1 + b ^ 2 + b ^ 4) := by ring
        rw [this]; positivity
      rcases h18 with h' | h' <;> linarith
  have hq18 : q 18 = 1 - b + b ^ 2 - b ^ 3 + b ^ 4 - b ^ 5 + b ^ 6 := by
    have h18 := hrel 18 (by omega)
    rw [show 18 - 3 = 15 by rfl, show 18 - 7 = 11 by rfl, hq15, hq11] at h18
    have h18nn := hqnn 18
    have hpos : 0 < b * (1 - b + b ^ 2 - b ^ 3 + b ^ 4 - b ^ 5) := by
      have : 1 - b + b ^ 2 - b ^ 3 + b ^ 4 - b ^ 5 = (1 - b) * (1 + b ^ 2 + b ^ 4) := by ring
      rw [this]; positivity
    rcases h18 with h' | h' <;> linarith
  have hq14 : q 14 = 0 := by
    have h14 := hrel 14 (by omega)
    rw [show 14 - 3 = 11 by rfl, show 14 - 7 = 7 by rfl, hq11, hq7] at h14
    have h14' : q 14 = 0 ∨ q 14 = 1 := by simpa using h14
    rcases h14' with h | h
    · exact h
    · exfalso
      have h21 := hrel 21 (by omega)
      rw [show 21 - 3 = 18 by rfl, show 21 - 7 = 14 by rfl, hq18, h] at h21
      have h21nn := hqnn 21
      have hpos : 0 < b * (1 - b + b ^ 2 - b ^ 3 + b ^ 4 - b ^ 5 + b ^ 6) := by
        have : 1 - b + b ^ 2 - b ^ 3 + b ^ 4 - b ^ 5 + b ^ 6 =
            (1 - b) * (1 + b ^ 2 + b ^ 4) + b ^ 6 := by ring
        rw [this]; positivity
      rcases h21 with h' | h' <;> linarith
  have hq10 : q 10 = b := by
    have h10 := hrel 10 (by omega)
    rw [show 10 - 3 = 7 by rfl, show 10 - 7 = 3 by rfl, hq7, hq3] at h10
    have h10nn := hqnn 10
    rcases h10 with h | h <;> linarith
  have hb_half : b ≤ 1 / 2 := by
    have h13 := hrel 13 (by omega)
    rw [show 13 - 3 = 10 by rfl, show 13 - 7 = 6 by rfl, hq10, hq6] at h13
    have h13nn := hqnn 13
    rcases h13 with h | h <;> nlinarith
  refine ⟨hb_half, ?_⟩
  intro n hn
  rcases hn with hlt | hiz
  · interval_cases n
    · rw [hq0]; simp [uPoly, uTable, evalZ]
    · rw [hq1]; simp [uPoly, uTable, isInitZero, evalZ]
    · rw [hq2]; simp [uPoly, uTable, isInitZero, evalZ]
    · rw [hq3]; simp [uPoly, uTable, isInitZero, addList, subList, scaleList, trimZ, evalZ]; ring
    · rw [hq4]; simp [uPoly, uTable, isInitZero, evalZ]
    · rw [hq5]; simp [uPoly, uTable, isInitZero, evalZ]
    · rw [hq6]; simp [uPoly, uTable, isInitZero, addList, subList, scaleList, trimZ, evalZ]; ring
  · have hcases : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 5 ∨ n = 7 ∨ n = 8 ∨ n = 11 ∨ n = 14 := by
      unfold isInitZero at hiz
      simp only [Bool.or_eq_true, beq_iff_eq] at hiz
      omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hq1]; simp [uPoly, uTable, isInitZero, evalZ]
    · rw [hq2]; simp [uPoly, uTable, isInitZero, evalZ]
    · rw [hq4]; simp [uPoly, uTable, isInitZero, evalZ]
    · rw [hq5]; simp [uPoly, uTable, isInitZero, evalZ]
    · rw [hq7]; simp [uPoly, uTable, isInitZero, evalZ]
    · rw [hq8]; simp [uPoly, uTable, isInitZero, evalZ]
    · rw [hq11]; simp [uPoly, uTable, isInitZero, evalZ]
    · rw [hq14]; simp [uPoly, uTable, isInitZero, evalZ]

-- The 10 kernel-verified dyadic Bernstein interval certificates covering (0, 1/2]

lemma cert_01 : checkKillInterval 0 1 4 38 = true := by decide
lemma cert_02 : checkKillInterval 2 3 8 38 = true := by decide
lemma cert_03 : checkKillInterval 12 13 32 38 = true := by decide
lemma cert_04 : checkKillInterval 26 27 64 38 = true := by decide
lemma cert_05 : checkKillInterval 54 55 128 38 = true := by decide
lemma cert_06 : checkKillInterval 55 56 128 53 = true := by decide
lemma cert_07 : checkKillInterval 28 29 64 53 = true := by decide
lemma cert_08 : checkKillInterval 29 30 64 47 = true := by decide
lemma cert_09 : checkKillInterval 30 31 64 47 = true := by decide
lemma cert_10 : checkKillInterval 31 32 64 33 = true := by decide

end Trinomial73

theorem OMA.solution : OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1.H1 := by
  intro b hb0 hb1 Q _ hqnn hq0 _ hzo _
  have hrc : ∀ n, ((1 + C b * X ^ 3 + X ^ 7) * Q).coeff n = 0 ∨
      ((1 + C b * X ^ 3 + X ^ 7) * Q).coeff n = 1 :=
    (OMA.R_Mathoverflow339137_mathoverflow_339137_R1.isZeroOne_iff _).mp hzo
  have hr1 : Q.coeff 1 = 0 ∨ Q.coeff 1 = 1 := by
    have := hrc 1; rwa [Trinomial73.pc1] at this
  have hr2 : Q.coeff 2 = 0 ∨ Q.coeff 2 = 1 := by
    have := hrc 2; rwa [Trinomial73.pc2] at this
  have hr3 : Q.coeff 3 + b * Q.coeff 0 = 0 ∨ Q.coeff 3 + b * Q.coeff 0 = 1 := by
    have := hrc 3; rwa [Trinomial73.pc3] at this
  have hr4 : Q.coeff 4 + b * Q.coeff 1 = 0 ∨ Q.coeff 4 + b * Q.coeff 1 = 1 := by
    have := hrc 4; rwa [Trinomial73.pc4] at this
  have hr5 : Q.coeff 5 + b * Q.coeff 2 = 0 ∨ Q.coeff 5 + b * Q.coeff 2 = 1 := by
    have := hrc 5; rwa [Trinomial73.pc5] at this
  have hr6 : Q.coeff 6 + b * Q.coeff 3 = 0 ∨ Q.coeff 6 + b * Q.coeff 3 = 1 := by
    have := hrc 6; rwa [Trinomial73.pc6] at this
  have hrel : ∀ n, 7 ≤ n → Q.coeff n + b * Q.coeff (n - 3) + Q.coeff (n - 7) = 0 ∨
      Q.coeff n + b * Q.coeff (n - 3) + Q.coeff (n - 7) = 1 := fun n hn => by
    have := hrc n; rwa [Trinomial73.pc_ge7 b Q n hn] at this
  obtain ⟨hb_half, hinit⟩ :=
    Trinomial73.init_and_half hb0 hb1 hqnn hq0 hr1 hr2 hr3 hr4 hr5 hr6 hrel
  by_cases h1 : b ≤ 1 / 4
  · exact Trinomial73.kill_of_check (by norm_num) (by norm_num) Trinomial73.cert_01
      (by norm_num; linarith) (by norm_num; linarith) hqnn hrel hinit
  by_cases h2 : b ≤ 3 / 8
  · exact Trinomial73.kill_of_check (by norm_num) (by norm_num) Trinomial73.cert_02
      (by norm_num; linarith) (by norm_num; linarith) hqnn hrel hinit
  by_cases h3 : b ≤ 13 / 32
  · exact Trinomial73.kill_of_check (by norm_num) (by norm_num) Trinomial73.cert_03
      (by norm_num; linarith) (by norm_num; linarith) hqnn hrel hinit
  by_cases h4 : b ≤ 27 / 64
  · exact Trinomial73.kill_of_check (by norm_num) (by norm_num) Trinomial73.cert_04
      (by norm_num; linarith) (by norm_num; linarith) hqnn hrel hinit
  by_cases h5 : b ≤ 55 / 128
  · exact Trinomial73.kill_of_check (by norm_num) (by norm_num) Trinomial73.cert_05
      (by norm_num; linarith) (by norm_num; linarith) hqnn hrel hinit
  by_cases h6 : b ≤ 56 / 128
  · exact Trinomial73.kill_of_check (by norm_num) (by norm_num) Trinomial73.cert_06
      (by norm_num; linarith) (by norm_num; linarith) hqnn hrel hinit
  by_cases h7 : b ≤ 29 / 64
  · exact Trinomial73.kill_of_check (by norm_num) (by norm_num) Trinomial73.cert_07
      (by norm_num; linarith) (by norm_num; linarith) hqnn hrel hinit
  by_cases h8 : b ≤ 30 / 64
  · exact Trinomial73.kill_of_check (by norm_num) (by norm_num) Trinomial73.cert_08
      (by norm_num; linarith) (by norm_num; linarith) hqnn hrel hinit
  by_cases h9 : b ≤ 31 / 64
  · exact Trinomial73.kill_of_check (by norm_num) (by norm_num) Trinomial73.cert_09
      (by norm_num; linarith) (by norm_num; linarith) hqnn hrel hinit
  exact Trinomial73.kill_of_check (by norm_num) (by norm_num) Trinomial73.cert_10
    (by norm_num; linarith) (by norm_num; linarith) hqnn hrel hinit
