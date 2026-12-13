-- Credit: @devallibus
import OMAReductions.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Proof of step Mathoverflow339137.mathoverflow_339137.R1.H2.R1.H2.R1.H3.R1.H1:
-- No trinomial `1 + b x^3 + x^8` (`0 < b < 1`) has a monic nonnegative cofactor `Q`
-- (`Q_0 = 1`, `8 < deg Q`) making a `0, 1` product.

/-!
# Refutation of the degree-8 trinomial family `1 + b x^3 + x^8`

Coefficient algebra on `(1 + b x^3 + x^8) * Q` unconditionally forces
`Q_1 = Q_2 = Q_4 = Q_5 = Q_8 = 0`. Splitting `(0, 1)` at `b = 1 / 2`:

1. **On `(0, 1 / 2)`**: a single-interval kernel-verified homogeneous Bernstein branching tree
   closes every branch by degree `43` (`75` nodes).
2. **At `b = 1 / 2`**: an exact scaled-integer branching tree (scale `2048 = 2^11`) closes every
   branch by degree `36` (`62` nodes).
3. **On `(1 / 2, 1)`**: a single-interval kernel-verified homogeneous Bernstein branching tree
   closes every branch by degree `14` (`26` nodes).
-/

open Polynomial

namespace Degree8H1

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
-- Section 2: Degree-8 trinomial `1 + b x^3 + x^8` branching verifier
-- ============================================================================

def isInitZeroH1 (n : ℕ) : Bool :=
  n == 1 || n == 2 || n == 4 || n == 5 || n == 8

/-- Branching Bernstein tree verifier for `1 + b x^3 + x^8` on `(pL / D, pU / D)`. -/
def checkTreeH1 (pL pU D : ℤ) : ℕ → ℕ → List (List ℤ) → Bool
  | 0, _, _ => false
  | fuel + 1, n, hist =>
    let term3 := if 3 ≤ n then 0 :: hist.getD 2 [] else []
    let term8 := if 8 ≤ n then hist.getD 7 [] else []
    let s := trimZ (addList term3 term8)
    if checkPosOpen pL pU D (trimZ (subList s [1])) then true
    else if isInitZeroH1 n then
      checkTreeH1 pL pU D fuel (n + 1) (([] :: hist).take 8)
    else if s.isEmpty then
      checkTreeH1 pL pU D fuel (n + 1) (([] :: hist).take 8) &&
      checkTreeH1 pL pU D fuel (n + 1) (([1] :: hist).take 8)
    else if checkPosOpen pL pU D s then
      checkTreeH1 pL pU D fuel (n + 1) ((trimZ (subList [1] s) :: hist).take 8)
    else false

/-- Exact scaled-integer branching tree verifier at `b = 1 / 2` (scale `4096 = 2^12`). -/
def checkTreeHalfH1 : ℕ → ℕ → List ℤ → Bool
  | 0, _, _ => false
  | fuel + 1, n, hist =>
    let x3 : ℤ := hist.getD 2 0
    if 3 ≤ n && decide (x3 % 2 ≠ 0) then false
    else
      let term3 : ℤ := if 3 ≤ n then x3 / 2 else 0
      let term8 : ℤ := if 8 ≤ n then hist.getD 7 0 else 0
      let s : ℤ := term3 + term8
      if decide (4096 < s) then true
      else if isInitZeroH1 n then
        checkTreeHalfH1 fuel (n + 1) ((0 :: hist).take 8)
      else if decide (s = 0) then
        checkTreeHalfH1 fuel (n + 1) ((0 :: hist).take 8) &&
        checkTreeHalfH1 fuel (n + 1) ((4096 :: hist).take 8)
      else if decide (0 < s) then
        checkTreeHalfH1 fuel (n + 1) (((4096 - s) :: hist).take 8)
      else false

lemma hist_getD_take8 {α : Type*} [Inhabited α] (x : α) (xs : List α) {k : ℕ} (hk : k < 8) :
    ((x :: xs).take 8).getD k default = (x :: xs).getD k default := by
  cases k with
  | zero => rfl
  | succ j =>
    have hj : j < 7 := by omega
    simp [List.getD_eq_getElem?_getD, hj]

lemma checkTreeH1_sound {pL pU D : ℤ} (hD : 0 < D) (hLU : pL < pU)
    {b : ℝ} (hlo : (pL : ℝ) / (D : ℝ) < b) (hhi : b < (pU : ℝ) / (D : ℝ))
    {q : ℕ → ℝ} (hqnn : ∀ n, 0 ≤ q n)
    (hrel : ∀ n, 1 ≤ n →
      q n + (if 3 ≤ n then b * q (n - 3) else 0) + (if 8 ≤ n then q (n - 8) else 0) = 0 ∨
      q n + (if 3 ≤ n then b * q (n - 3) else 0) + (if 8 ≤ n then q (n - 8) else 0) = 1)
    (hinitZ : ∀ n, isInitZeroH1 n = true → q n = 0) :
    ∀ (fuel n : ℕ) (hist : List (List ℤ)),
      1 ≤ n →
      (∀ k < 8, k < n → q (n - 1 - k) = evalZ (hist.getD k []) b) →
      checkTreeH1 pL pU D fuel n hist = true → False := by
  intro fuel
  induction fuel with
  | zero => intro n hist _ _ h; simp [checkTreeH1] at h
  | succ fuel ih =>
    intro n hist hn1 hmatch hchk
    simp only [checkTreeH1] at hchk
    set term3 := if 3 ≤ n then 0 :: hist.getD 2 [] else []
    set term8 := if 8 ≤ n then hist.getD 7 [] else []
    set s := trimZ (addList term3 term8)
    have hs_eq : evalZ s b =
        (if 3 ≤ n then b * q (n - 3) else 0) + (if 8 ≤ n then q (n - 8) else 0) := by
      simp only [s, term3, term8, evalZ_trimZ, evalZ_addList]
      have h3 : evalZ (if 3 ≤ n then 0 :: hist.getD 2 [] else []) b =
          if 3 ≤ n then b * q (n - 3) else 0 := by
        split_ifs with h3n
        · have hm := hmatch 2 (by omega) (by omega)
          have heq : n - 1 - 2 = n - 3 := by omega
          rw [heq] at hm
          simp only [evalZ, Int.cast_zero, zero_add]
          rw [hm]
        · simp [evalZ]
      have h8 : evalZ (if 8 ≤ n then hist.getD 7 [] else []) b =
          if 8 ≤ n then q (n - 8) else 0 := by
        split_ifs with h8n
        · have hm := hmatch 7 (by omega) (by omega)
          have heq : n - 1 - 7 = n - 8 := by omega
          rw [heq] at hm
          exact hm.symm
        · simp [evalZ]
      rw [h3, h8]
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
    by_cases hiz : isInitZeroH1 n = true
    · rw [if_pos hiz] at hchk
      exact ih (n + 1) (([] :: hist).take 8) (by omega)
        (hstep_match [] (by rw [hinitZ n hiz]; rfl)) hchk
    rw [if_neg hiz] at hchk
    by_cases hemp : s.isEmpty = true
    · rw [if_pos hemp, Bool.and_eq_true] at hchk
      have hs_nil : s = [] := List.isEmpty_iff.mp hemp
      have hs0 : (if 3 ≤ n then b * q (n - 3) else 0) + (if 8 ≤ n then q (n - 8) else 0) = 0 := by
        rw [← hs_eq, hs_nil]; rfl
      have hr := hrel n hn1
      rw [add_assoc, hs0, add_zero] at hr
      rcases hr with hq0 | hq1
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
      have hr1 : q n + ((if 3 ≤ n then b * q (n - 3) else 0) + (if 8 ≤ n then q (n - 8) else 0)) = 1 := by
        rcases hr with h0 | h1 <;> linarith
      have hqn_eq : q n = evalZ (trimZ (subList [1] s)) b := by
        rw [evalZ_trimZ, evalZ_subList, hs_eq]
        simp only [evalZ, Int.cast_one, mul_zero, add_zero]; linarith
      exact ih (n + 1) ((trimZ (subList [1] s) :: hist).take 8) (by omega)
        (hstep_match _ hqn_eq) hchk
    · rw [if_neg hposS] at hchk; simp at hchk

lemma checkTreeHalfH1_sound {q : ℕ → ℝ} (hqnn : ∀ n, 0 ≤ q n)
    (hrel : ∀ n, 1 ≤ n →
      q n + (if 3 ≤ n then (1 / 2 : ℝ) * q (n - 3) else 0) + (if 8 ≤ n then q (n - 8) else 0) = 0 ∨
      q n + (if 3 ≤ n then (1 / 2 : ℝ) * q (n - 3) else 0) + (if 8 ≤ n then q (n - 8) else 0) = 1)
    (hinitZ : ∀ n, isInitZeroH1 n = true → q n = 0) :
    ∀ (fuel n : ℕ) (hist : List ℤ),
      1 ≤ n →
      (∀ k < 8, k < n → (4096 : ℝ) * q (n - 1 - k) = (hist.getD k 0 : ℝ)) →
      checkTreeHalfH1 fuel n hist = true → False := by
  intro fuel
  induction fuel with
  | zero => intro n hist _ _ h; simp [checkTreeHalfH1] at h
  | succ fuel ih =>
    intro n hist hn1 hmatch hchk
    simp only [checkTreeHalfH1] at hchk
    set x3 : ℤ := hist.getD 2 0
    by_cases hodd : (3 ≤ n && decide (x3 % 2 ≠ 0)) = true
    · rw [if_pos hodd] at hchk; simp at hchk
    rw [if_neg hodd] at hchk
    set term3 : ℤ := if 3 ≤ n then x3 / 2 else 0
    set term8 : ℤ := if 8 ≤ n then hist.getD 7 0 else 0
    set s : ℤ := term3 + term8
    have hs_eq : (s : ℝ) = (4096 : ℝ) *
        ((if 3 ≤ n then (1 / 2 : ℝ) * q (n - 3) else 0) + (if 8 ≤ n then q (n - 8) else 0)) := by
      simp only [s, term3, term8, Int.cast_add]
      have h3 : ((if 3 ≤ n then x3 / 2 else 0 : ℤ) : ℝ) =
          (4096 : ℝ) * (if 3 ≤ n then (1 / 2 : ℝ) * q (n - 3) else 0) := by
        split_ifs with h3n
        · have heven : x3 % 2 = 0 := by by_contra hne; apply hodd; simp [h3n, hne]
          have hdiv : 2 * (x3 / 2) = x3 := by omega
          have hdivR : (2 : ℝ) * ((x3 / 2 : ℤ) : ℝ) = (x3 : ℝ) := by exact_mod_cast hdiv
          have hm := hmatch 2 (by omega) (by omega)
          have heq : n - 1 - 2 = n - 3 := by omega
          rw [heq] at hm; linarith
        · simp
      have h8 : ((if 8 ≤ n then hist.getD 7 0 else 0 : ℤ) : ℝ) =
          (4096 : ℝ) * (if 8 ≤ n then q (n - 8) else 0) := by
        split_ifs with h8n
        · have hm := hmatch 7 (by omega) (by omega)
          have heq : n - 1 - 7 = n - 8 := by omega
          rw [heq] at hm; exact hm.symm
        · simp
      rw [h3, h8]; ring
    have hstep_match : ∀ (u : ℤ), (4096 : ℝ) * q n = (u : ℝ) →
        ∀ k < 8, k < n + 1 → (4096 : ℝ) * q (n + 1 - 1 - k) = (((u :: hist).take 8).getD k 0 : ℝ) := by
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
    by_cases hkill : (4096 : ℤ) < s
    · have hgt : (4096 : ℝ) < (s : ℝ) := by exact_mod_cast hkill
      rw [hs_eq] at hgt
      have hr := hrel n hn1; have hqn := hqnn n
      rcases hr with h0 | h1 <;> linarith
    have hkill' : decide ((4096 : ℤ) < s) = false := decide_eq_false hkill
    simp only [hkill', Bool.false_eq_true, ↓reduceIte] at hchk
    by_cases hiz : isInitZeroH1 n = true
    · rw [if_pos hiz] at hchk
      exact ih (n + 1) ((0 :: hist).take 8) (by omega)
        (hstep_match 0 (by simp [hinitZ n hiz])) hchk
    rw [if_neg hiz] at hchk
    by_cases hs0 : s = 0
    · have hs0' : decide (s = 0) = true := decide_eq_true hs0
      simp only [hs0', ↓reduceIte, Bool.and_eq_true] at hchk
      have hs0r : (if 3 ≤ n then (1 / 2 : ℝ) * q (n - 3) else 0) +
          (if 8 ≤ n then q (n - 8) else 0) = 0 := by
        have h0 : (s : ℝ) = 0 := by exact_mod_cast hs0
        rw [hs_eq] at h0; linarith
      have hr := hrel n hn1
      rw [add_assoc, hs0r, add_zero] at hr
      rcases hr with hq0 | hq1
      · exact ih (n + 1) ((0 :: hist).take 8) (by omega) (hstep_match 0 (by simp [hq0])) hchk.1
      · exact ih (n + 1) ((4096 :: hist).take 8) (by omega) (hstep_match 4096 (by simp [hq1])) hchk.2
    have hs0' : decide (s = 0) = false := decide_eq_false hs0
    simp only [hs0', Bool.false_eq_true, ↓reduceIte] at hchk
    by_cases hpos : (0 : ℤ) < s
    · have hpos' : decide ((0 : ℤ) < s) = true := decide_eq_true hpos
      simp only [hpos', ↓reduceIte] at hchk
      have hposr : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hpos
      rw [hs_eq] at hposr
      have hr := hrel n hn1; have hqn := hqnn n
      have hr1 : q n + ((if 3 ≤ n then (1 / 2 : ℝ) * q (n - 3) else 0) +
          (if 8 ≤ n then q (n - 8) else 0)) = 1 := by rcases hr with h0 | h1 <;> linarith
      have hqn_eq : (4096 : ℝ) * q n = ((4096 - s : ℤ) : ℝ) := by
        push_cast; rw [hs_eq]; linarith
      exact ih (n + 1) (((4096 - s) :: hist).take 8) (by omega) (hstep_match _ hqn_eq) hchk
    · have hpos' : decide ((0 : ℤ) < s) = false := decide_eq_false hpos
      simp only [hpos', Bool.false_eq_true, ↓reduceIte] at hchk

/-- Unconditional initial zeros for `1 + b x^3 + x^8`: `q 1 = q 2 = q 4 = q 5 = q 8 = 0`. -/
lemma h1_init {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) {q : ℕ → ℝ}
    (hqnn : ∀ n, 0 ≤ q n) (hq0 : q 0 = 1)
    (hrel : ∀ n, 1 ≤ n →
      q n + (if 3 ≤ n then b * q (n - 3) else 0) + (if 8 ≤ n then q (n - 8) else 0) = 0 ∨
      q n + (if 3 ≤ n then b * q (n - 3) else 0) + (if 8 ≤ n then q (n - 8) else 0) = 1) :
    ∀ n, isInitZeroH1 n = true → q n = 0 := by
  have h8 := hrel 8 (by omega)
  simp only [show (3:ℕ) ≤ 8 by omega, show (8:ℕ) ≤ 8 by omega, ↓reduceIte,
    show 8 - 3 = 5 by rfl, show 8 - 8 = 0 by rfl, hq0] at h8
  have hq8 : q 8 = 0 := by have := hqnn 8; have := mul_nonneg hb0.le (hqnn 5); rcases h8 with h | h <;> linarith
  have hq5 : q 5 = 0 := by
    have := hqnn 8; have := mul_nonneg hb0.le (hqnn 5)
    exact (mul_eq_zero.mp (by rcases h8 with h | h <;> linarith)).resolve_left hb0.ne'
  have hq2 : q 2 = 0 := by
    have h2 := hrel 2 (by omega)
    simp only [show ¬((3:ℕ) ≤ 2) by omega, show ¬((8:ℕ) ≤ 2) by omega, ↓reduceIte, add_zero] at h2
    have h5 := hrel 5 (by omega)
    simp only [show (3:ℕ) ≤ 5 by omega, show ¬((8:ℕ) ≤ 5) by omega, ↓reduceIte,
      show 5 - 3 = 2 by rfl, hq5, zero_add, add_zero] at h5
    rcases h2 with h | h
    · exact h
    · exfalso; rw [h, mul_one] at h5; rcases h5 with h' | h' <;> linarith
  have hq3 : q 3 = 1 - b := by
    have h3 := hrel 3 (by omega)
    simp only [show (3:ℕ) ≤ 3 by omega, show ¬((8:ℕ) ≤ 3) by omega, ↓reduceIte,
      show 3 - 3 = 0 by rfl, hq0, mul_one, add_zero] at h3
    have := hqnn 3; rcases h3 with h | h <;> linarith
  have hq6 : q 6 = 1 - b + b ^ 2 := by
    have h6 := hrel 6 (by omega)
    simp only [show (3:ℕ) ≤ 6 by omega, show ¬((8:ℕ) ≤ 6) by omega, ↓reduceIte,
      show 6 - 3 = 3 by rfl, hq3, add_zero] at h6
    have := hqnn 6; have := mul_pos hb0 (sub_pos.mpr hb1); rcases h6 with h | h <;> nlinarith
  have hq1 : q 1 = 0 := by
    have h1 := hrel 1 (by omega)
    simp only [show ¬((3:ℕ) ≤ 1) by omega, show ¬((8:ℕ) ≤ 1) by omega, ↓reduceIte, add_zero] at h1
    rcases h1 with h | h
    · exact h
    · exfalso
      have h9 := hrel 9 (by omega)
      simp only [show (3:ℕ) ≤ 9 by omega, show (8:ℕ) ≤ 9 by omega, ↓reduceIte,
        show 9 - 3 = 6 by rfl, show 9 - 8 = 1 by rfl, hq6, h] at h9
      have := hqnn 9; have : 0 < b * (1 - b + b ^ 2) := mul_pos hb0 (by nlinarith [sq_nonneg (b - 1 / 2)])
      rcases h9 with h' | h' <;> linarith
  have hq9 : q 9 = 1 - b + b ^ 2 - b ^ 3 := by
    have h9 := hrel 9 (by omega)
    simp only [show (3:ℕ) ≤ 9 by omega, show (8:ℕ) ≤ 9 by omega, ↓reduceIte,
      show 9 - 3 = 6 by rfl, show 9 - 8 = 1 by rfl, hq6, hq1, add_zero] at h9
    have := hqnn 9; have : 0 < b * (1 - b + b ^ 2) := mul_pos hb0 (by nlinarith [sq_nonneg (b - 1 / 2)])
    rcases h9 with h | h <;> nlinarith
  have hq4 : q 4 = 0 := by
    have h4 := hrel 4 (by omega)
    simp only [show (3:ℕ) ≤ 4 by omega, show ¬((8:ℕ) ≤ 4) by omega, ↓reduceIte,
      show 4 - 3 = 1 by rfl, hq1, mul_zero, add_zero] at h4
    rcases h4 with h | h
    · exact h
    · exfalso
      have h12 := hrel 12 (by omega)
      simp only [show (3:ℕ) ≤ 12 by omega, show (8:ℕ) ≤ 12 by omega, ↓reduceIte,
        show 12 - 3 = 9 by rfl, show 12 - 8 = 4 by rfl, hq9, h] at h12
      have := hqnn 12
      have h9p : 0 < b * (1 - b + b ^ 2 - b ^ 3) := by
        have : 1 - b + b ^ 2 - b ^ 3 = (1 - b) * (1 + b ^ 2) := by ring
        rw [this]
        have : 0 < 1 - b := by linarith
        positivity
      rcases h12 with h' | h' <;> linarith
  intro n hiz
  have hc : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 5 ∨ n = 8 := by
    unfold isInitZeroH1 at hiz
    simp only [Bool.or_eq_true, beq_iff_eq] at hiz
    omega
  rcases hc with rfl | rfl | rfl | rfl | rfl <;> assumption

-- Kernel-verified certificates (single intervals on (0, 1/2) and (1/2, 1), plus exact b = 1/2)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 2048 in
lemma certH1_lo : checkTreeH1 0 1 2 50 1 [[1]] = true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 2048 in
lemma certH1_hi : checkTreeH1 1 2 2 20 1 [[1]] = true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 2048 in
lemma certH1_half : checkTreeHalfH1 40 1 [4096] = true := by decide

end Degree8H1

theorem OMA.solution :
    OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro b hb0 hb1 Q _ hq hq0 _ hR _
  have hR' := (OMA.R_Mathoverflow339137_mathoverflow_339137_R1.isZeroOne_iff _).mp hR
  have hcf : ∀ n, ((1 + C b * X ^ 3 + X ^ 8) * Q).coeff n =
      Q.coeff n + (if 3 ≤ n then b * Q.coeff (n - 3) else 0) +
        (if 8 ≤ n then Q.coeff (n - 8) else 0) := by
    intro n; simp [add_mul, mul_assoc, coeff_X_pow_mul']
  have hrel : ∀ n, 1 ≤ n →
      Q.coeff n + (if 3 ≤ n then b * Q.coeff (n - 3) else 0) +
        (if 8 ≤ n then Q.coeff (n - 8) else 0) = 0 ∨
      Q.coeff n + (if 3 ≤ n then b * Q.coeff (n - 3) else 0) +
        (if 8 ≤ n then Q.coeff (n - 8) else 0) = 1 :=
    fun n _ => by simpa only [hcf n] using hR' n
  have hinitZ := Degree8H1.h1_init hb0 hb1 hq hq0 hrel
  have hm0 : ∀ k < 8, k < 1 → Q.coeff (1 - 1 - k) = Degree8H1.evalZ (([[1]] : List (List ℤ)).getD k []) b := by
    intro k _ hk1
    have hk0 : k = 0 := by omega
    subst hk0; simp [hq0, Degree8H1.evalZ]
  rcases lt_trichotomy b (1 / 2) with hlt | rfl | hgt
  · exact Degree8H1.checkTreeH1_sound (pL := 0) (pU := 1) (D := 2) (by norm_num) (by norm_num)
      (by norm_num; linarith) (by norm_num; linarith) hq hrel hinitZ 50 1 [[1]] (by omega) hm0
      Degree8H1.certH1_lo
  · have hm0h : ∀ k < 8, k < 1 → (4096 : ℝ) * Q.coeff (1 - 1 - k) = (([4096] : List ℤ).getD k 0 : ℝ) := by
      intro k _ hk1
      have hk0 : k = 0 := by omega
      subst hk0; simp [hq0]
    exact Degree8H1.checkTreeHalfH1_sound hq hrel hinitZ 40 1 [4096] (by omega) hm0h
      Degree8H1.certH1_half
  · exact Degree8H1.checkTreeH1_sound (pL := 1) (pU := 2) (D := 2) (by norm_num) (by norm_num)
      (by norm_num; linarith) (by norm_num; linarith) hq hrel hinitZ 20 1 [[1]] (by omega) hm0
      Degree8H1.certH1_hi
