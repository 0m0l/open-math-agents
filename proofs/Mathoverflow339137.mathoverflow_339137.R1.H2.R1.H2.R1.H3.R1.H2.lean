-- Credit: @devallibus
import OMAReductions.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Proof of step Mathoverflow339137.mathoverflow_339137.R1.H2.R1.H2.R1.H3.R1.H2:
-- No quadrinomial `1 + b x^3 + x^4 + x^8` (`0 < b < 1`) has a monic nonnegative cofactor `Q`
-- (`Q_0 = 1`, `8 < deg Q`) making a `0, 1` product.

/-!
# Refutation of the degree-8 quadrinomial family `1 + b x^3 + x^4 + x^8`

Passing to the reversal `P.reverse = 1 + x^4 + b x^5 + x^8`, coefficient algebra unconditionally
forces `Q_1 = Q_2 = Q_3 = Q_4 = Q_6 = Q_8 = 0`. Splitting `(0, 1)` at `b = 1 / 2`:

1. **On `(0, 1 / 2)`**: a single-interval kernel-verified homogeneous Bernstein branching tree
   closes every branch by degree `25` (`52` nodes).
2. **At `b = 1 / 2`**: an exact scaled-integer branching tree (scale `16 = 2^4`) closes every
   branch by degree `23` (`50` nodes).
3. **On `(1 / 2, 1)`**: a single-interval kernel-verified homogeneous Bernstein branching tree
   closes every branch by degree `14` (`28` nodes).
-/

open Polynomial

namespace Degree8H2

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

def anyPos : List ℤ → Bool
  | [] => false
  | c :: rest => decide (0 < c) || anyPos rest

def checkPosOpen (pL pU D : ℤ) (p : List ℤ) : Bool :=
  match p with
  | [] => false
  | _ =>
    let cs := (homEvalAux pL pU D p).1
    allNonneg cs && anyPos cs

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

lemma evalZ_pos_of_checkPosOpen {pL pU D : ℤ} (hD : 0 < D) (hLU : pL < pU)
    {p : List ℤ} (hok : checkPosOpen pL pU D p = true) {x : ℝ}
    (hlo : (pL : ℝ) / (D : ℝ) < x) (hhi : x < (pU : ℝ) / (D : ℝ)) : 0 < evalZ p x := by
  cases p with
  | nil => simp [checkPosOpen] at hok
  | cons a rest =>
    simp only [checkPosOpen, Bool.and_eq_true] at hok
    have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
    have hLU' : (pL : ℝ) < (pU : ℝ) := by exact_mod_cast hLU
    have hdiff : (0 : ℝ) < (pU : ℝ) - (pL : ℝ) := by linarith
    set u : ℝ := ((pU : ℝ) - (D : ℝ) * x) / ((pU : ℝ) - (pL : ℝ))
    set v : ℝ := ((D : ℝ) * x - (pL : ℝ)) / ((pU : ℝ) - (pL : ℝ))
    have hDx_gt : (pL : ℝ) < (D : ℝ) * x := by have := (div_lt_iff₀ hDpos).mp hlo; linarith
    have hDx_lt : (D : ℝ) * x < (pU : ℝ) := by have := (lt_div_iff₀ hDpos).mp hhi; linarith
    have hu : 0 < u := div_pos (by linarith) hdiff
    have hv : 0 < v := div_pos (by linarith) hdiff
    have huv : u + v = 1 := by dsimp [u, v]; field_simp [hdiff.ne']; ring
    have hx : (D : ℝ) * x = (pL : ℝ) * u + (pU : ℝ) * v := by
      dsimp [u, v]; field_simp [hdiff.ne']; ring
    obtain ⟨-, -, -, -, -, hH⟩ := homEvalAux_spec pL pU D (a :: rest) huv hx
    have hDpow : 0 < (D : ℝ) ^ ((homEvalAux pL pU D (a :: rest)).2.length - 1) := pow_pos hDpos _
    have hpos := evalHom_pos_of_anyPos hok.1 hok.2 hu hv
    rw [hH] at hpos
    nlinarith

-- ============================================================================
-- Section 2: Reversed degree-8 quadrinomial `1 + x^4 + b x^5 + x^8`
-- ============================================================================

def isInitZeroH2 (n : ℕ) : Bool :=
  n == 1 || n == 2 || n == 3 || n == 4 || n == 6 || n == 8

/-- Branching Bernstein tree verifier for `1 + x^4 + b x^5 + x^8` on `(pL / D, pU / D)`. -/
def checkTreeH2 (pL pU D : ℤ) : ℕ → ℕ → List (List ℤ) → Bool
  | 0, _, _ => false
  | fuel + 1, n, hist =>
    let term4 := if 4 ≤ n then hist.getD 3 [] else []
    let term5 := if 5 ≤ n then 0 :: hist.getD 4 [] else []
    let term8 := if 8 ≤ n then hist.getD 7 [] else []
    let s := trimZ (addList (addList term4 term5) term8)
    if checkPosOpen pL pU D (trimZ (subList s [1])) then true
    else if isInitZeroH2 n then
      checkTreeH2 pL pU D fuel (n + 1) (([] :: hist).take 8)
    else if s.isEmpty then
      checkTreeH2 pL pU D fuel (n + 1) (([] :: hist).take 8) &&
      checkTreeH2 pL pU D fuel (n + 1) (([1] :: hist).take 8)
    else if checkPosOpen pL pU D s then
      checkTreeH2 pL pU D fuel (n + 1) ((trimZ (subList [1] s) :: hist).take 8)
    else false

/-- Exact scaled-integer branching tree verifier at `b = 1 / 2` (scale `32 = 2^5`). -/
def checkTreeHalfH2 : ℕ → ℕ → List ℤ → Bool
  | 0, _, _ => false
  | fuel + 1, n, hist =>
    let x5 : ℤ := hist.getD 4 0
    if 5 ≤ n && decide (x5 % 2 ≠ 0) then false
    else
      let term4 : ℤ := if 4 ≤ n then hist.getD 3 0 else 0
      let term5 : ℤ := if 5 ≤ n then x5 / 2 else 0
      let term8 : ℤ := if 8 ≤ n then hist.getD 7 0 else 0
      let s : ℤ := term4 + term5 + term8
      if decide (32 < s) then true
      else if isInitZeroH2 n then
        checkTreeHalfH2 fuel (n + 1) ((0 :: hist).take 8)
      else if decide (s = 0) then
        checkTreeHalfH2 fuel (n + 1) ((0 :: hist).take 8) &&
        checkTreeHalfH2 fuel (n + 1) ((32 :: hist).take 8)
      else if decide (0 < s) then
        checkTreeHalfH2 fuel (n + 1) (((32 - s) :: hist).take 8)
      else false

lemma hist_getD_take8 {α : Type*} [Inhabited α] (x : α) (xs : List α) {k : ℕ} (hk : k < 8) :
    ((x :: xs).take 8).getD k default = (x :: xs).getD k default := by
  cases k with
  | zero => rfl
  | succ j =>
    have hj : j < 7 := by omega
    simp [List.getD_eq_getElem?_getD, hj]

lemma checkTreeH2_sound {pL pU D : ℤ} (hD : 0 < D) (hLU : pL < pU)
    {b : ℝ} (hlo : (pL : ℝ) / (D : ℝ) < b) (hhi : b < (pU : ℝ) / (D : ℝ))
    {q : ℕ → ℝ} (hqnn : ∀ n, 0 ≤ q n)
    (hrel : ∀ n, 1 ≤ n →
      q n + (if 4 ≤ n then q (n - 4) else 0) + (if 5 ≤ n then b * q (n - 5) else 0) +
        (if 8 ≤ n then q (n - 8) else 0) = 0 ∨
      q n + (if 4 ≤ n then q (n - 4) else 0) + (if 5 ≤ n then b * q (n - 5) else 0) +
        (if 8 ≤ n then q (n - 8) else 0) = 1)
    (hinitZ : ∀ n, isInitZeroH2 n = true → q n = 0) :
    ∀ (fuel n : ℕ) (hist : List (List ℤ)),
      1 ≤ n →
      (∀ k < 8, k < n → q (n - 1 - k) = evalZ (hist.getD k []) b) →
      checkTreeH2 pL pU D fuel n hist = true → False := by
  intro fuel
  induction fuel with
  | zero => intro n hist _ _ h; simp [checkTreeH2] at h
  | succ fuel ih =>
    intro n hist hn1 hmatch hchk
    simp only [checkTreeH2] at hchk
    set term4 := if 4 ≤ n then hist.getD 3 [] else []
    set term5 := if 5 ≤ n then 0 :: hist.getD 4 [] else []
    set term8 := if 8 ≤ n then hist.getD 7 [] else []
    set s := trimZ (addList (addList term4 term5) term8)
    have hs_eq : evalZ s b =
        (if 4 ≤ n then q (n - 4) else 0) + (if 5 ≤ n then b * q (n - 5) else 0) +
        (if 8 ≤ n then q (n - 8) else 0) := by
      simp only [s, term4, term5, term8, evalZ_trimZ, evalZ_addList]
      have h4 : evalZ (if 4 ≤ n then hist.getD 3 [] else []) b =
          if 4 ≤ n then q (n - 4) else 0 := by
        split_ifs with h4n
        · have hm := hmatch 3 (by omega) (by omega)
          have heq : n - 1 - 3 = n - 4 := by omega
          rw [heq] at hm; exact hm.symm
        · simp [evalZ]
      have h5 : evalZ (if 5 ≤ n then 0 :: hist.getD 4 [] else []) b =
          if 5 ≤ n then b * q (n - 5) else 0 := by
        split_ifs with h5n
        · have hm := hmatch 4 (by omega) (by omega)
          have heq : n - 1 - 4 = n - 5 := by omega
          rw [heq] at hm
          simp only [evalZ, Int.cast_zero, zero_add]; rw [hm]
        · simp [evalZ]
      have h8 : evalZ (if 8 ≤ n then hist.getD 7 [] else []) b =
          if 8 ≤ n then q (n - 8) else 0 := by
        split_ifs with h8n
        · have hm := hmatch 7 (by omega) (by omega)
          have heq : n - 1 - 7 = n - 8 := by omega
          rw [heq] at hm; exact hm.symm
        · simp [evalZ]
      rw [h4, h5, h8]
    have hstep_match : ∀ (u : List ℤ), q n = evalZ u b →
        ∀ k < 8, k < n + 1 → q (n + 1 - 1 - k) = evalZ (((u :: hist).take 8).getD k []) b := by
      intro u hu k hk8 hkn
      have htake : ((u :: hist).take 8).getD k [] = (u :: hist).getD k [] :=
        hist_getD_take8 u hist hk8
      rw [htake]
      cases k with
      | zero => simpa using hu
      | succ j =>
        have h1 : n + 1 - 1 - (j + 1) = n - 1 - j := by omega
        rw [h1, List.getD_cons_succ]
        exact hmatch j (by omega) (by omega)
    by_cases hkill : checkPosOpen pL pU D (trimZ (subList s [1])) = true
    · have hpos := evalZ_pos_of_checkPosOpen hD hLU hkill hlo hhi
      rw [evalZ_trimZ, evalZ_subList, hs_eq] at hpos
      simp only [evalZ, Int.cast_one, mul_zero, add_zero] at hpos
      have hr := hrel n hn1; have hqn := hqnn n
      rcases hr with h0 | h1 <;> linarith
    rw [if_neg hkill] at hchk
    by_cases hiz : isInitZeroH2 n = true
    · rw [if_pos hiz] at hchk
      exact ih (n + 1) (([] :: hist).take 8) (by omega)
        (hstep_match [] (by rw [hinitZ n hiz]; rfl)) hchk
    rw [if_neg hiz] at hchk
    by_cases hemp : s.isEmpty = true
    · rw [if_pos hemp, Bool.and_eq_true] at hchk
      have hs_nil : s = [] := List.isEmpty_iff.mp hemp
      have hs0 : (if 4 ≤ n then q (n - 4) else 0) + (if 5 ≤ n then b * q (n - 5) else 0) +
          (if 8 ≤ n then q (n - 8) else 0) = 0 := by
        rw [← hs_eq, hs_nil]; rfl
      have hr := hrel n hn1
      have hqn_zo : q n = 0 ∨ q n = 1 := by rcases hr with h0 | h1; exact Or.inl (by linarith); exact Or.inr (by linarith)
      rcases hqn_zo with hq0 | hq1
      · exact ih (n + 1) (([] :: hist).take 8) (by omega)
          (hstep_match [] (by rw [hq0]; rfl)) hchk.1
      · exact ih (n + 1) (([1] :: hist).take 8) (by omega)
          (hstep_match [1] (by rw [hq1]; simp [evalZ])) hchk.2
    rw [if_neg hemp] at hchk
    by_cases hposS : checkPosOpen pL pU D s = true
    · rw [if_pos hposS] at hchk
      have hs_pos := evalZ_pos_of_checkPosOpen hD hLU hposS hlo hhi
      rw [hs_eq] at hs_pos
      have hr := hrel n hn1; have hqn := hqnn n
      have hr1 : q n + ((if 4 ≤ n then q (n - 4) else 0) + (if 5 ≤ n then b * q (n - 5) else 0) +
          (if 8 ≤ n then q (n - 8) else 0)) = 1 := by rcases hr with h0 | h1 <;> linarith
      have hqn_eq : q n = evalZ (trimZ (subList [1] s)) b := by
        rw [evalZ_trimZ, evalZ_subList, hs_eq]
        simp only [evalZ, Int.cast_one, mul_zero, add_zero]; linarith
      exact ih (n + 1) ((trimZ (subList [1] s) :: hist).take 8) (by omega)
        (hstep_match _ hqn_eq) hchk
    · rw [if_neg hposS] at hchk; simp at hchk

lemma checkTreeHalfH2_sound {q : ℕ → ℝ} (hqnn : ∀ n, 0 ≤ q n)
    (hrel : ∀ n, 1 ≤ n →
      q n + (if 4 ≤ n then q (n - 4) else 0) + (if 5 ≤ n then (1 / 2 : ℝ) * q (n - 5) else 0) +
        (if 8 ≤ n then q (n - 8) else 0) = 0 ∨
      q n + (if 4 ≤ n then q (n - 4) else 0) + (if 5 ≤ n then (1 / 2 : ℝ) * q (n - 5) else 0) +
        (if 8 ≤ n then q (n - 8) else 0) = 1)
    (hinitZ : ∀ n, isInitZeroH2 n = true → q n = 0) :
    ∀ (fuel n : ℕ) (hist : List ℤ),
      1 ≤ n →
      (∀ k < 8, k < n → (32 : ℝ) * q (n - 1 - k) = (hist.getD k 0 : ℝ)) →
      checkTreeHalfH2 fuel n hist = true → False := by
  intro fuel
  induction fuel with
  | zero => intro n hist _ _ h; simp [checkTreeHalfH2] at h
  | succ fuel ih =>
    intro n hist hn1 hmatch hchk
    simp only [checkTreeHalfH2] at hchk
    set x5 : ℤ := hist.getD 4 0
    by_cases hodd : (5 ≤ n && decide (x5 % 2 ≠ 0)) = true
    · rw [if_pos hodd] at hchk; simp at hchk
    rw [if_neg hodd] at hchk
    set term4 : ℤ := if 4 ≤ n then hist.getD 3 0 else 0
    set term5 : ℤ := if 5 ≤ n then x5 / 2 else 0
    set term8 : ℤ := if 8 ≤ n then hist.getD 7 0 else 0
    set s : ℤ := term4 + term5 + term8
    have hs_eq : (s : ℝ) = (32 : ℝ) *
        ((if 4 ≤ n then q (n - 4) else 0) + (if 5 ≤ n then (1 / 2 : ℝ) * q (n - 5) else 0) +
          (if 8 ≤ n then q (n - 8) else 0)) := by
      simp only [s, term4, term5, term8, Int.cast_add]
      have h4 : ((if 4 ≤ n then hist.getD 3 0 else 0 : ℤ) : ℝ) =
          (32 : ℝ) * (if 4 ≤ n then q (n - 4) else 0) := by
        split_ifs with h4n
        · have hm := hmatch 3 (by omega) (by omega)
          have heq : n - 1 - 3 = n - 4 := by omega
          rw [heq] at hm; exact hm.symm
        · simp
      have h5 : ((if 5 ≤ n then x5 / 2 else 0 : ℤ) : ℝ) =
          (32 : ℝ) * (if 5 ≤ n then (1 / 2 : ℝ) * q (n - 5) else 0) := by
        split_ifs with h5n
        · have heven : x5 % 2 = 0 := by by_contra hne; apply hodd; simp [h5n, hne]
          have hdiv : 2 * (x5 / 2) = x5 := by omega
          have hdivR : (2 : ℝ) * ((x5 / 2 : ℤ) : ℝ) = (x5 : ℝ) := by exact_mod_cast hdiv
          have hm := hmatch 4 (by omega) (by omega)
          have heq : n - 1 - 4 = n - 5 := by omega
          rw [heq] at hm; linarith
        · simp
      have h8 : ((if 8 ≤ n then hist.getD 7 0 else 0 : ℤ) : ℝ) =
          (32 : ℝ) * (if 8 ≤ n then q (n - 8) else 0) := by
        split_ifs with h8n
        · have hm := hmatch 7 (by omega) (by omega)
          have heq : n - 1 - 7 = n - 8 := by omega
          rw [heq] at hm; exact hm.symm
        · simp
      rw [h4, h5, h8]; ring
    have hstep_match : ∀ (u : ℤ), (32 : ℝ) * q n = (u : ℝ) →
        ∀ k < 8, k < n + 1 → (32 : ℝ) * q (n + 1 - 1 - k) = (((u :: hist).take 8).getD k 0 : ℝ) := by
      intro u hu k hk8 hkn
      have htake : ((u :: hist).take 8).getD k 0 = (u :: hist).getD k 0 :=
        hist_getD_take8 u hist hk8
      rw [htake]
      cases k with
      | zero => simpa using hu
      | succ j =>
        have h1 : n + 1 - 1 - (j + 1) = n - 1 - j := by omega
        rw [h1, List.getD_cons_succ]
        exact hmatch j (by omega) (by omega)
    by_cases hkill : (32 : ℤ) < s
    · have hgt : (32 : ℝ) < (s : ℝ) := by exact_mod_cast hkill
      rw [hs_eq] at hgt
      have hr := hrel n hn1; have hqn := hqnn n
      rcases hr with h0 | h1 <;> linarith
    have hkill' : decide ((32 : ℤ) < s) = false := decide_eq_false hkill
    simp only [hkill', Bool.false_eq_true, ↓reduceIte] at hchk
    by_cases hiz : isInitZeroH2 n = true
    · rw [if_pos hiz] at hchk
      exact ih (n + 1) ((0 :: hist).take 8) (by omega)
        (hstep_match 0 (by simp [hinitZ n hiz])) hchk
    rw [if_neg hiz] at hchk
    by_cases hs0 : s = 0
    · have hs0' : decide (s = 0) = true := decide_eq_true hs0
      simp only [hs0', ↓reduceIte, Bool.and_eq_true] at hchk
      have hs0r : (if 4 ≤ n then q (n - 4) else 0) + (if 5 ≤ n then (1 / 2 : ℝ) * q (n - 5) else 0) +
          (if 8 ≤ n then q (n - 8) else 0) = 0 := by
        have h0 : (s : ℝ) = 0 := by exact_mod_cast hs0
        rw [hs_eq] at h0; linarith
      have hr := hrel n hn1
      have hqn_zo : q n = 0 ∨ q n = 1 := by rcases hr with h0 | h1; exact Or.inl (by linarith); exact Or.inr (by linarith)
      rcases hqn_zo with hq0 | hq1
      · exact ih (n + 1) ((0 :: hist).take 8) (by omega) (hstep_match 0 (by simp [hq0])) hchk.1
      · exact ih (n + 1) ((32 :: hist).take 8) (by omega) (hstep_match 32 (by simp [hq1])) hchk.2
    have hs0' : decide (s = 0) = false := decide_eq_false hs0
    simp only [hs0', Bool.false_eq_true, ↓reduceIte] at hchk
    by_cases hpos : (0 : ℤ) < s
    · have hpos' : decide ((0 : ℤ) < s) = true := decide_eq_true hpos
      simp only [hpos', ↓reduceIte] at hchk
      have hposr : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hpos
      rw [hs_eq] at hposr
      have hr := hrel n hn1; have hqn := hqnn n
      have hr1 : q n + ((if 4 ≤ n then q (n - 4) else 0) + (if 5 ≤ n then (1 / 2 : ℝ) * q (n - 5) else 0) +
          (if 8 ≤ n then q (n - 8) else 0)) = 1 := by rcases hr with h0 | h1 <;> linarith
      have hqn_eq : (32 : ℝ) * q n = ((32 - s : ℤ) : ℝ) := by
        push_cast; rw [hs_eq]; linarith
      exact ih (n + 1) (((32 - s) :: hist).take 8) (by omega) (hstep_match _ hqn_eq) hchk
    · have hpos' : decide ((0 : ℤ) < s) = false := decide_eq_false hpos
      simp only [hpos', Bool.false_eq_true, ↓reduceIte] at hchk

/-- Unconditional initial zeros for `1 + x^4 + b x^5 + x^8`: `q 1 = q 2 = q 3 = q 4 = q 6 = q 8 = 0`. -/
lemma h2_init {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) {q : ℕ → ℝ}
    (hqnn : ∀ n, 0 ≤ q n) (hq0 : q 0 = 1)
    (hrel : ∀ n, 1 ≤ n →
      q n + (if 4 ≤ n then q (n - 4) else 0) + (if 5 ≤ n then b * q (n - 5) else 0) +
        (if 8 ≤ n then q (n - 8) else 0) = 0 ∨
      q n + (if 4 ≤ n then q (n - 4) else 0) + (if 5 ≤ n then b * q (n - 5) else 0) +
        (if 8 ≤ n then q (n - 8) else 0) = 1) :
    ∀ n, isInitZeroH2 n = true → q n = 0 := by
  have h8 := hrel 8 (by omega)
  simp only [show (4:ℕ) ≤ 8 by omega, show (5:ℕ) ≤ 8 by omega, show (8:ℕ) ≤ 8 by omega,
    ↓reduceIte, show 8 - 4 = 4 by rfl, show 8 - 5 = 3 by rfl, show 8 - 8 = 0 by rfl, hq0] at h8
  have hq8 : q 8 = 0 := by
    have := hqnn 8; have := hqnn 4; have := mul_nonneg hb0.le (hqnn 3); rcases h8 with h | h <;> linarith
  have hq4 : q 4 = 0 := by
    have := hqnn 8; have := hqnn 4; have := mul_nonneg hb0.le (hqnn 3); rcases h8 with h | h <;> linarith
  have hq3 : q 3 = 0 := by
    have := hqnn 8; have := hqnn 4; have := mul_nonneg hb0.le (hqnn 3)
    exact (mul_eq_zero.mp (by rcases h8 with h | h <;> linarith)).resolve_left hb0.ne'
  have hq1 : q 1 = 0 := by
    have h1 := hrel 1 (by omega)
    simp only [show ¬((4:ℕ) ≤ 1) by omega, show ¬((5:ℕ) ≤ 1) by omega,
      show ¬((8:ℕ) ≤ 1) by omega, ↓reduceIte, add_zero] at h1
    rcases h1 with h | h
    · exact h
    · exfalso
      have h5 := hrel 5 (by omega)
      simp only [show (4:ℕ) ≤ 5 by omega, show (5:ℕ) ≤ 5 by omega, show ¬((8:ℕ) ≤ 5) by omega,
        ↓reduceIte, show 5 - 4 = 1 by rfl, show 5 - 5 = 0 by rfl, h, hq0, mul_one, add_zero] at h5
      have := hqnn 5; rcases h5 with h' | h' <;> linarith
  have hq5 : q 5 = 1 - b := by
    have h5 := hrel 5 (by omega)
    simp only [show (4:ℕ) ≤ 5 by omega, show (5:ℕ) ≤ 5 by omega, show ¬((8:ℕ) ≤ 5) by omega,
      ↓reduceIte, show 5 - 4 = 1 by rfl, show 5 - 5 = 0 by rfl, hq1, hq0, mul_one, add_zero] at h5
    have := hqnn 5; rcases h5 with h | h <;> linarith
  have h62 : q 6 + q 2 = 0 := by
    have h6 := hrel 6 (by omega)
    simp only [show (4:ℕ) ≤ 6 by omega, show (5:ℕ) ≤ 6 by omega, show ¬((8:ℕ) ≤ 6) by omega,
      ↓reduceIte, show 6 - 4 = 2 by rfl, show 6 - 5 = 1 by rfl, hq1, mul_zero, add_zero] at h6
    rcases h6 with h | h
    · exact h
    · exfalso
      have h10 := hrel 10 (by omega)
      simp only [show (4:ℕ) ≤ 10 by omega, show (5:ℕ) ≤ 10 by omega, show (8:ℕ) ≤ 10 by omega,
        ↓reduceIte, show 10 - 4 = 6 by rfl, show 10 - 5 = 5 by rfl, show 10 - 8 = 2 by rfl, hq5] at h10
      have := hqnn 10; have := mul_pos hb0 (sub_pos.mpr hb1)
      rcases h10 with h' | h' <;> linarith
  have hq6 : q 6 = 0 := by have := hqnn 6; have := hqnn 2; linarith
  have hq2 : q 2 = 0 := by have := hqnn 6; have := hqnn 2; linarith
  intro n hiz
  have hc : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6 ∨ n = 8 := by
    unfold isInitZeroH2 at hiz
    simp only [Bool.or_eq_true, beq_iff_eq] at hiz
    omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

/-- Reversal of `1 + b x^3 + x^4 + x^8` is `1 + x^4 + b x^5 + x^8`. -/
lemma quad_reverse (b : ℝ) :
    (1 + C b * X ^ 3 + X ^ 4 + X ^ 8).reverse = 1 + X ^ 4 + C b * X ^ 5 + X ^ 8 := by
  set P : ℝ[X] := 1 + C b * X ^ 3 + X ^ 4 + X ^ 8
  have hcoeff : ∀ n, P.coeff n =
      (if n = 0 then 1 else 0) + (if n = 3 then b else 0) +
        (if n = 4 then 1 else 0) + (if n = 8 then 1 else 0) := by
    intro n; simp [P, coeff_one, coeff_X_pow]
  have hp0 : P.coeff 0 = 1 := by rw [hcoeff 0]; simp
  have hp8 : P.coeff 8 = 1 := by rw [hcoeff 8]; simp
  have hdeg : P.natDegree = 8 := by
    apply le_antisymm
    · refine natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
      rw [hcoeff n]
      have a0 : n ≠ 0 := by omega
      have a3 : n ≠ 3 := by omega
      have a4 : n ≠ 4 := by omega
      have a8 : n ≠ 8 := by omega
      simp [a0, a3, a4, a8]
    · exact le_natDegree_of_ne_zero (by rw [hp8]; norm_num)
  have hmonic : P.Monic := by show P.leadingCoeff = 1; rw [leadingCoeff, hdeg, hp8]
  obtain ⟨-, -, hdr, hcr⟩ := OMA.R_Mathoverflow339137_mathoverflow_339137_R1.rev_facts hmonic hp0
  ext n
  rcases Nat.lt_or_ge 8 n with hgt | hle
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    have a0 : n ≠ 0 := by omega
    have a4 : n ≠ 4 := by omega
    have a5 : n ≠ 5 := by omega
    have a8 : n ≠ 8 := by omega
    simp [coeff_one, coeff_X_pow, a0, a4, a5, a8]
  · rw [hcr n (by omega), hdeg, hcoeff (8 - n)]
    interval_cases n <;> simp [coeff_one, coeff_X_pow]

-- Kernel-verified certificates (single intervals on (0, 1/2) and (1/2, 1), plus exact b = 1/2)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 2048 in
lemma certH2_lo : checkTreeH2 0 1 2 30 1 [[1]] = true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 2048 in
lemma certH2_hi : checkTreeH2 1 2 2 20 1 [[1]] = true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 2048 in
lemma certH2_half : checkTreeHalfH2 30 1 [32] = true := by decide

end Degree8H2

theorem OMA.solution :
    OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro b hb0 hb1 Q hQ hq hq0 _ hR _
  have hR' := (OMA.R_Mathoverflow339137_mathoverflow_339137_R1.isZeroOne_iff _).mp hR
  obtain ⟨-, hqr0, -, -⟩ := OMA.R_Mathoverflow339137_mathoverflow_339137_R1.rev_facts hQ hq0
  have hqr : ∀ n, 0 ≤ Q.reverse.coeff n := fun n => by rw [coeff_reverse]; exact hq _
  have hRr : ∀ n, ((1 + X ^ 4 + C b * X ^ 5 + X ^ 8) * Q.reverse).coeff n = 0 ∨
      ((1 + X ^ 4 + C b * X ^ 5 + X ^ 8) * Q.reverse).coeff n = 1 := by
    intro n
    rw [← Degree8H2.quad_reverse b, ← reverse_mul_of_domain, coeff_reverse]
    exact hR' _
  have hcf : ∀ n, ((1 + X ^ 4 + C b * X ^ 5 + X ^ 8) * Q.reverse).coeff n =
      Q.reverse.coeff n + (if 4 ≤ n then Q.reverse.coeff (n - 4) else 0) +
        (if 5 ≤ n then b * Q.reverse.coeff (n - 5) else 0) +
        (if 8 ≤ n then Q.reverse.coeff (n - 8) else 0) := by
    intro n; simp [add_mul, mul_assoc, coeff_X_pow_mul']
  have hrel : ∀ n, 1 ≤ n →
      Q.reverse.coeff n + (if 4 ≤ n then Q.reverse.coeff (n - 4) else 0) +
        (if 5 ≤ n then b * Q.reverse.coeff (n - 5) else 0) +
        (if 8 ≤ n then Q.reverse.coeff (n - 8) else 0) = 0 ∨
      Q.reverse.coeff n + (if 4 ≤ n then Q.reverse.coeff (n - 4) else 0) +
        (if 5 ≤ n then b * Q.reverse.coeff (n - 5) else 0) +
        (if 8 ≤ n then Q.reverse.coeff (n - 8) else 0) = 1 :=
    fun n _ => by simpa only [hcf n] using hRr n
  have hinitZ := Degree8H2.h2_init hb0 hb1 hqr hqr0 hrel
  have hm0 : ∀ k < 8, k < 1 → Q.reverse.coeff (1 - 1 - k) = Degree8H2.evalZ (([[1]] : List (List ℤ)).getD k []) b := by
    intro k _ hk1
    have hk0 : k = 0 := by omega
    subst hk0; simp [hqr0, Degree8H2.evalZ]
  rcases lt_trichotomy b (1 / 2) with hlt | rfl | hgt
  · exact Degree8H2.checkTreeH2_sound (pL := 0) (pU := 1) (D := 2) (by norm_num) (by norm_num)
      (by norm_num; linarith) (by norm_num; linarith) hqr hrel hinitZ 30 1 [[1]] (by omega) hm0
      Degree8H2.certH2_lo
  · have hm0h : ∀ k < 8, k < 1 → (32 : ℝ) * Q.reverse.coeff (1 - 1 - k) = (([32] : List ℤ).getD k 0 : ℝ) := by
      intro k _ hk1
      have hk0 : k = 0 := by omega
      subst hk0; simp [hqr0]
    exact Degree8H2.checkTreeHalfH2_sound hqr hrel hinitZ 30 1 [32] (by omega) hm0h
      Degree8H2.certH2_half
  · exact Degree8H2.checkTreeH2_sound (pL := 1) (pU := 2) (D := 2) (by norm_num) (by norm_num)
      (by norm_num; linarith) (by norm_num; linarith) hqr hrel hinitZ 20 1 [[1]] (by omega) hm0
      Degree8H2.certH2_hi
