import OMAReductions.R_OeisA215926_conjecture_1_R1_H1_R1_H2_R3
import Mathlib

-- Step OeisA215926.conjecture_1.R1.H1.R1.H2.R3.H1
-- Credit: @chinwas

/-!
# Odd almost perfect numbers have at least six distinct prime factors

Step `H1` of the reduction `OeisA215926.conjecture_1.R1.H1.R1.H2.R3`: no odd `b > 1` with exactly
five distinct prime factors satisfies `1 + σ(b²) = 2b²` (Kishore, 1978).

## Method

Write `b² = ∏ pᵢ^(2eᵢ)` and `xᵢ = pᵢ^(2eᵢ+1)`, with `R = ∏ pᵢ` and `Q = ∏ (pᵢ - 1)`. The equation
becomes `R ∏ (xᵢ - 1) + Q R = 2 Q ∏ xᵢ`. A branch-and-bound search shows that it has no solution.

* `rrun` (unknown primes): the primes are chosen in increasing order. A branch dies when the known
  part is already too abundant, or when the primes still to choose, all at least the current one,
  cannot bring the abundancy close enough to `2` for `b² ≥ 10395²`. The last prime gets an explicit
  upper bound.
* `irun` (last prime in an interval): the interval is cut where the gap `N(q)` changes sign; on each
  piece the free powers are bounded by windows that are monotone or concave in `q`.
* `grun` (all primes known): the least power `y` satisfies `N y < k R A`, and every power satisfies
  a lower window, so the exponents are enumerated up to explicit bounds.

`grun_sound`, `irun_sound` and `rrun_sound` prove that a `true` answer rules out every solution.
`root_ok` runs the whole search in the kernel (`decide +kernel`, about a minute).
-/

namespace AAP5

/-! ## Checker for odd almost perfect numbers with five distinct prime factors

All arithmetic is on natural numbers.  A free entry `(p, L)` stands for an unknown power
`x = p^(2a+1)` with `a ≥ 1` and `L ≤ x`. -/

def prodL : List (Nat × Nat) → Nat
  | [] => 1
  | x :: t => x.2 * prodL t

def prodLm1 : List (Nat × Nat) → Nat
  | [] => 1
  | x :: t => (x.2 - 1) * prodLm1 t

def maxL : List (Nat × Nat) → Nat
  | [] => 0
  | x :: t => max x.2 (maxL t)

def bump (E : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | x :: t => (x.1, max x.2 E) :: bump E t

/-- Ceiling division. -/
def cdiv (a b : Nat) : Nat := (a + b - 1) / b

/-- An exponent `h ≥ 1` with `h = 1 ∨ p^(2h-1) < lb`: every `p^(2a+1) ≥ lb` with `a ≥ 1` has `a ≥ h`. -/
def hstart (p lb : Nat) : Nat :=
  if 2 ≤ (1 + 16 * Nat.log2 lb / (Nat.log2 (p ^ 16) + 1)) / 2 ∧
      p ^ (2 * ((1 + 16 * Nat.log2 lb / (Nat.log2 (p ^ 16) + 1)) / 2) - 1) < lb then
    (1 + 16 * Nat.log2 lb / (Nat.log2 (p ^ 16) + 1)) / 2
  else 1

/-! ### Gap tree: all five primes known -/

/-- Lower bound for the least free power, from `N y W + R Q ≥ R A W`. -/
def glb (R Q A N W L : Nat) : Nat :=
  if Q < A * W then max L (cdiv (R * (A * W - Q)) (N * W)) else L

inductive GJ where
  | node (R Q A B : Nat) (T : List (Nat × Nat))
  | scan (R Q A B N k : Nat) (pre post : List (Nat × Nat))
  | expo (R Q A B N k W : Nat) (rest : List (Nat × Nat)) (p L E : Nat)

def grun : Nat → GJ → Bool
  | 0, _ => false
  | f + 1, .node R Q A B T =>
    match T with
    | [] => R * A + Q * R != 2 * Q * B
    | _ :: _ =>
      if 2 * Q * B < A * R then grun f (.scan R Q A B (A * R - 2 * Q * B) T.length [] T)
      else decide (Q * maxL T < A * prodL T)
  | f + 1, .scan R Q A B N k pre post =>
    match post with
    | [] => true
    | x :: post' =>
      grun f (.expo R Q A B N k (prodL (pre ++ post')) (pre ++ post') x.1 x.2
        (x.1 ^ (2 * hstart x.1 (glb R Q A N (prodL (pre ++ post')) x.2) + 1))) &&
      grun f (.scan R Q A B N k (pre ++ [x]) post')
  | f + 1, .expo R Q A B N k W rest p L E =>
    if N * E < k * R * A then
      (if L ≤ E ∧ R * A * W ≤ N * E * W + R * Q then
          grun f (.node R Q (A * (E - 1)) (B * E) (bump E rest)) else true) &&
      grun f (.expo R Q A B N k W rest p L (E * p * p))
    else true

/-! ### Interval tree: four primes known, the fifth `q` ranges over `[qa, qb]` -/

/-- `N(q) = A R₄ q - 2 Q₄ (q-1) B` (truncated). -/
def nq (R4 Q4 A B q : Nat) : Nat := A * R4 * q - 2 * Q4 * (q - 1) * B

/-- Lower bound for the least power at `q`: `⌈R(q)(A W - Q(q)) / (N(q) W)⌉`, or `0`. -/
def lbq (R4 Q4 A W q Nq : Nat) : Nat :=
  if R4 * q * Q4 * (q - 1) < R4 * q * A * W then
    cdiv (R4 * q * A * W - R4 * q * Q4 * (q - 1)) (Nq * W) else 0

/-- Lower bound for the least power, valid for every `q ∈ [qa, qb]`. -/
def ilb (R4 Q4 A B W L qa qb : Nat) : Nat :=
  max L (min (lbq R4 Q4 A W qa (nq R4 Q4 A B qa)) (lbq R4 Q4 A W qb (nq R4 Q4 A B qb)))

/-- `N(q) > 0` exactly for `q ≤ qz` (when `A R₄ < 2 Q₄ B`). -/
def qzOf (R4 Q4 A B : Nat) : Nat := (2 * Q4 * B - 1) / (2 * Q4 * B - A * R4)

/-- First `q` of the part of `[qa, qb]` where `N(q) ≤ 0`. -/
def loOf (R4 Q4 A B qa : Nat) : Nat := max qa (qzOf R4 Q4 A B + 1)

/-- For `qa ≤ q < tsOf …`, `q² N(q) ≥ k R₄ A`, so the power of `q` is not the least one. -/
def tsOf (R4 Q4 A B k qa : Nat) : Nat :=
  if cdiv (k * R4 * A) (qa * qa) ≤ 2 * Q4 * B then
    (2 * Q4 * B - cdiv (k * R4 * A) (qa * qa)) / (2 * Q4 * B - A * R4) + 1
  else qa

/-- Least `q` with `N(q) E < k R₄ q A`, or `qb + 1` if there is none. -/
def loE (R4 Q4 A B k E qb : Nat) : Nat :=
  if A * R4 * E < 2 * Q4 * B * E + k * R4 * A then
    (2 * Q4 * B * E) / (2 * Q4 * B * E + k * R4 * A - A * R4 * E) + 1
  else qb + 1

inductive IJ where
  | node (R4 Q4 A B Lq : Nat) (T : List (Nat × Nat)) (qa qb : Nat)
  | win (R4 Q4 A B Lq : Nat) (T : List (Nat × Nat)) (qa qb k : Nat)
  | scan (R4 Q4 A B Lq k qa qb : Nat) (pre post : List (Nat × Nat))
  | expo (R4 Q4 A B Lq k qa qb W Na Nb : Nat) (rest : List (Nat × Nat)) (p L E : Nat)
  | expl (R4 Q4 A B Lq : Nat) (T : List (Nat × Nat)) (q n : Nat)

def GFUEL : Nat := 4000

def irun : Nat → IJ → Bool
  | 0, _ => false
  | f + 1, .node R4 Q4 A B Lq T qa qb =>
    if qb < qa then true else
    if A * R4 < 2 * Q4 * B then
      if qzOf R4 Q4 A B < qb then
        (decide (Q4 * (qb - 1) * max (maxL T) (max (loOf R4 Q4 A B qa ^ 3) Lq) <
            A * (prodL T * max (loOf R4 Q4 A B qa ^ 3) Lq)) ||
          irun f (.expl R4 Q4 A B Lq T (loOf R4 Q4 A B qa) (qb + 1 - loOf R4 Q4 A B qa))) &&
        (decide (qzOf R4 Q4 A B < qa) || irun f (.node R4 Q4 A B Lq T qa (qzOf R4 Q4 A B)))
      else if tsOf R4 Q4 A B (T.length + 1) qa ≤ qb then
        if qa < tsOf R4 Q4 A B (T.length + 1) qa then
          irun f (.node R4 Q4 A B Lq T (tsOf R4 Q4 A B (T.length + 1) qa) qb) &&
          irun f (.win R4 Q4 A B Lq T qa (tsOf R4 Q4 A B (T.length + 1) qa - 1) (T.length + 1))
        else if qb ≤ qa + 3 then irun f (.expl R4 Q4 A B Lq T qa (qb + 1 - qa))
        else irun f (.node R4 Q4 A B Lq T qa ((qa + qb) / 2)) &&
          irun f (.node R4 Q4 A B Lq T ((qa + qb) / 2 + 1) qb)
      else irun f (.win R4 Q4 A B Lq T qa qb (T.length + 1))
    else
      if (T.length + 1) * R4 * A ≤ qa * qa * (2 * Q4 * B) then
        irun f (.win R4 Q4 A B Lq T qa qb (T.length + 1)) else false
  | f + 1, .win R4 Q4 A B Lq T qa qb k =>
    match T with
    | [] => true
    | _ :: _ => irun f (.scan R4 Q4 A B Lq k qa qb [] T)
  | f + 1, .scan R4 Q4 A B Lq k qa qb pre post =>
    match post with
    | [] => true
    | x :: post' =>
      irun f (.expo R4 Q4 A B Lq k qa qb (prodL (pre ++ post') * max (qa ^ 3) Lq)
        (nq R4 Q4 A B qa) (nq R4 Q4 A B qb) (pre ++ post') x.1 x.2
        (x.1 ^ (2 * hstart x.1 (ilb R4 Q4 A B (prodL (pre ++ post') * max (qa ^ 3) Lq) x.2 qa qb)
          + 1))) &&
      irun f (.scan R4 Q4 A B Lq k qa qb (pre ++ [x]) post')
  | f + 1, .expo R4 Q4 A B Lq k qa qb W Na Nb rest p L E =>
    if Nb * E < k * R4 * qb * A then
      (if L ≤ E ∧ ¬ (R4 * qa * Q4 * (qa - 1) + Na * E * W < R4 * qa * A * W ∧
                     R4 * qb * Q4 * (qb - 1) + Nb * E * W < R4 * qb * A * W) then
          irun f (.node R4 Q4 (A * (E - 1)) (B * E) (max Lq E) (bump E rest)
            (max qa (loE R4 Q4 A B k E qb)) qb)
        else true) &&
      irun f (.expo R4 Q4 A B Lq k qa qb W Na Nb rest p L (E * p * p))
    else true
  | f + 1, .expl R4 Q4 A B Lq T q n =>
    match n with
    | 0 => true
    | n' + 1 =>
      grun GFUEL (.node (R4 * q) (Q4 * (q - 1)) A B (T ++ [(q, max (q ^ 3) Lq)])) &&
      irun f (.expl R4 Q4 A B Lq T (q + 1) n')

/-! ### Ratio layer: unknown primes -/

def N0 : Nat := 108056025

/-- some `d ≥ d₀` with `d * d ≤ q` divides `q` -/
def hasDiv (q : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | f + 1, d => if q < d * d then false else (q % d == 0 || hasDiv q f (d + 1))

/-- Largest possible value of a single unknown prime. -/
def qmaxOf (Rk Qk A B : Nat) : Nat :=
  ((2 * N0 - 1) * Qk * B - 1) / ((2 * N0 - 1) * Qk * B - Rk * A * N0)

inductive RJ where
  | node (Rk Qk A B : Nat) (T : List (Nat × Nat)) (u qm : Nat)
  | qloop (Rk Qk A B : Nat) (T : List (Nat × Nat)) (u q : Nat)
  | scan (Rk Qk A B : Nat) (u qm N k : Nat) (pre post : List (Nat × Nat))
  | expo (Rk Qk A B : Nat) (rest : List (Nat × Nat)) (u qm N k p L E : Nat)

def IFUEL : Nat := 20000

def rrun : Nat → RJ → Bool
  | 0, _ => false
  | f + 1, .node Rk Qk A B T u qm =>
    if 2 * Qk * B * prodL T ≤ Rk * A * prodLm1 T then true else
    if u = 0 then false else
    if Rk * A * qm ^ u * N0 ≤ (2 * N0 - 1) * Qk * B * (qm - 1) ^ u then true else
    if 2 * Qk * B ≤ Rk * A then
      rrun f (.scan Rk Qk A B u qm (Rk * A - 2 * Qk * B) T.length [] T)
    else if u = 1 then
      (if Rk * A * N0 < (2 * N0 - 1) * Qk * B then
        irun IFUEL (.node Rk Qk A B 0 T qm (qmaxOf Rk Qk A B))
      else false)
    else rrun f (.qloop Rk Qk A B T u qm)
  | f + 1, .qloop Rk Qk A B T u q =>
    if (2 * N0 - 1) * Qk * B * (q - 1) ^ u < Rk * A * q ^ u * N0 then
      (hasDiv q q 2 ||
        rrun f (.node (Rk * q) (Qk * (q - 1)) A B (T ++ [(q, q ^ 3)]) (u - 1) (q + 1))) &&
      rrun f (.qloop Rk Qk A B T u (q + 1))
    else true
  | f + 1, .scan Rk Qk A B u qm N k pre post =>
    match post with
    | [] => true
    | x :: post' =>
      rrun f (.expo Rk Qk A B (pre ++ post') u qm N k x.1 x.2 (x.1 ^ 3)) &&
      rrun f (.scan Rk Qk A B u qm N k (pre ++ [x]) post')
  | f + 1, .expo Rk Qk A B rest u qm N k p L E =>
    if N * E < k * (Rk * A) then
      (if L ≤ E then rrun f (.node Rk Qk (A * (E - 1)) (B * E) (bump E rest) u qm) else true) &&
      rrun f (.expo Rk Qk A B rest u qm N k p L (E * p * p))
    else true

/-! ## Soundness -/

/-! ### Products over lists -/

/-- `∏ (x - 1)`. -/
def pm1 (xs : List ℕ) : ℕ := (xs.map (· - 1)).prod

@[simp] theorem pm1_nil : pm1 [] = 1 := rfl

@[simp] theorem pm1_cons (x : ℕ) (t : List ℕ) : pm1 (x :: t) = (x - 1) * pm1 t := by
  simp [pm1]

theorem pm1_append (s t : List ℕ) : pm1 (s ++ t) = pm1 s * pm1 t := by
  simp [pm1, List.map_append, List.prod_append]

theorem pm1_perm {s t : List ℕ} (h : s.Perm t) : pm1 s = pm1 t := (h.map _).prod_eq

theorem pm1_le_prod : ∀ xs : List ℕ, pm1 xs ≤ xs.prod
  | [] => le_refl _
  | x :: t => by
    rw [pm1_cons, List.prod_cons]
    exact Nat.mul_le_mul (Nat.sub_le x 1) (pm1_le_prod t)

theorem one_le_prod : ∀ xs : List ℕ, (∀ x ∈ xs, 1 ≤ x) → 1 ≤ xs.prod
  | [], _ => le_refl _
  | x :: t, h => by
    rw [List.prod_cons]
    have h1 := h x List.mem_cons_self
    have h2 := one_le_prod t (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simpa using Nat.mul_le_mul h1 h2

theorem one_le_pm1 : ∀ xs : List ℕ, (∀ x ∈ xs, 2 ≤ x) → 1 ≤ pm1 xs
  | [], _ => le_refl _
  | x :: t, h => by
    rw [pm1_cons]
    have h1 : 1 ≤ x - 1 := by have := h x List.mem_cons_self; omega
    have h2 := one_le_pm1 t (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simpa using Nat.mul_le_mul h1 h2

@[simp] theorem prodL_nil : prodL [] = 1 := rfl
@[simp] theorem prodL_cons (x : ℕ × ℕ) (t : List (ℕ × ℕ)) : prodL (x :: t) = x.2 * prodL t := rfl
@[simp] theorem prodLm1_nil : prodLm1 [] = 1 := rfl
@[simp] theorem prodLm1_cons (x : ℕ × ℕ) (t : List (ℕ × ℕ)) :
    prodLm1 (x :: t) = (x.2 - 1) * prodLm1 t := rfl
@[simp] theorem maxL_nil : maxL [] = 0 := rfl
@[simp] theorem maxL_cons (x : ℕ × ℕ) (t : List (ℕ × ℕ)) : maxL (x :: t) = max x.2 (maxL t) := rfl
@[simp] theorem bump_nil (E : ℕ) : bump E [] = [] := rfl
@[simp] theorem bump_cons (E : ℕ) (x : ℕ × ℕ) (t : List (ℕ × ℕ)) :
    bump E (x :: t) = (x.1, max x.2 E) :: bump E t := rfl

theorem prodL_append (s t : List (ℕ × ℕ)) : prodL (s ++ t) = prodL s * prodL t := by
  induction s with
  | nil => simp
  | cons x s ih => simp [ih, Nat.mul_assoc]

theorem maxL_append (s t : List (ℕ × ℕ)) : maxL (s ++ t) = max (maxL s) (maxL t) := by
  induction s with
  | nil => simp
  | cons x s ih => simp [ih, max_assoc]

theorem forall2_append {α β : Type} {R : α → β → Prop} {a1 a2 : List α} {b1 b2 : List β}
    (h1 : List.Forall₂ R a1 b1) (h2 : List.Forall₂ R a2 b2) :
    List.Forall₂ R (a1 ++ a2) (b1 ++ b2) := by
  induction h1 with
  | nil => simpa using h2
  | cons h _ ih => exact List.Forall₂.cons h ih

theorem exists_min : ∀ {xs : List ℕ}, xs ≠ [] → ∃ z ∈ xs, ∀ w ∈ xs, z ≤ w
  | [], h => absurd rfl h
  | x :: t, _ => by
    by_cases ht : t = []
    · subst ht
      exact ⟨x, by simp, by simp⟩
    · obtain ⟨z, hz, hmin⟩ := exists_min ht
      by_cases hxz : x ≤ z
      · refine ⟨x, List.mem_cons_self, ?_⟩
        intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · exact le_rfl
        · exact le_trans hxz (hmin w hw)
      · refine ⟨z, List.mem_cons_of_mem _ hz, ?_⟩
        intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · omega
        · exact hmin w hw

/-! ### Admissible powers -/

/-- `x = p^(2a+1)` with `a ≥ 1` and `p ≥ 2`, at least the bound `L` of the entry `(p, L)`. -/
def Adm (e : ℕ × ℕ) (x : ℕ) : Prop := 2 ≤ e.1 ∧ e.2 ≤ x ∧ ∃ a, 1 ≤ a ∧ x = e.1 ^ (2 * a + 1)

/-- `x` is at least the bound of `e`, and positive. -/
def LB (e : ℕ × ℕ) (x : ℕ) : Prop := e.2 ≤ x ∧ 1 ≤ x

theorem Adm.lb {e : ℕ × ℕ} {x : ℕ} (h : Adm e x) : LB e x := by
  obtain ⟨hp, hL, a, -, rfl⟩ := h
  exact ⟨hL, Nat.one_le_pow _ _ (by omega)⟩

theorem Adm.one_le {e : ℕ × ℕ} {x : ℕ} (h : Adm e x) : 1 ≤ x := h.lb.2

theorem forall2_lb {T : List (ℕ × ℕ)} {xs : List ℕ} (h : List.Forall₂ Adm T xs) :
    List.Forall₂ LB T xs := h.imp (fun _ _ h => h.lb)

theorem forall2_one_le {T : List (ℕ × ℕ)} {xs : List ℕ} (h : List.Forall₂ LB T xs) :
    ∀ x ∈ xs, 1 ≤ x := by
  induction h with
  | nil => simp
  | cons h _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.2
    · exact ih x hx

theorem prodL_le {T : List (ℕ × ℕ)} {xs : List ℕ} (h : List.Forall₂ LB T xs) :
    prodL T ≤ xs.prod := by
  induction h with
  | nil => simp
  | cons h _ ih =>
    rw [prodL_cons, List.prod_cons]
    exact Nat.mul_le_mul h.1 ih

theorem forall2_bump {E : ℕ} {rest : List (ℕ × ℕ)} {ws : List ℕ} (h : List.Forall₂ Adm rest ws)
    (hE : ∀ w ∈ ws, E ≤ w) : List.Forall₂ Adm (bump E rest) ws := by
  induction h with
  | nil => exact .nil
  | @cons e w rest ws h _ ih =>
    rw [bump_cons]
    exact .cons ⟨h.1, max_le h.2.1 (hE w List.mem_cons_self), h.2.2⟩
      (ih (fun v hv => hE v (List.mem_cons_of_mem _ hv)))

/-! ### Elementary bounds -/

theorem prodLm1_le {T : List (ℕ × ℕ)} {xs : List ℕ} (h : List.Forall₂ LB T xs) :
    xs.prod * prodLm1 T ≤ pm1 xs * prodL T := by
  induction h with
  | nil => simp
  | @cons e x T xs h _ ih =>
    rw [prodLm1_cons, prodL_cons, List.prod_cons, pm1_cons]
    have key : x * (e.2 - 1) ≤ (x - 1) * e.2 := by
      obtain ⟨hL, hx⟩ := h
      rcases Nat.eq_zero_or_pos e.2 with h0 | h0
      · rw [h0]; simp
      · obtain ⟨L', hL'⟩ : ∃ L', e.2 = L' + 1 := ⟨e.2 - 1, by omega⟩
        obtain ⟨x', rfl⟩ : ∃ x', x = x' + 1 := ⟨x - 1, by omega⟩
        rw [hL'] at hL ⊢
        simp only [Nat.add_sub_cancel]
        nlinarith
    calc x * xs.prod * ((e.2 - 1) * prodLm1 T) = (x * (e.2 - 1)) * (xs.prod * prodLm1 T) := by
          ring
      _ ≤ ((x - 1) * e.2) * (pm1 xs * prodL T) := Nat.mul_le_mul key ih
      _ = (x - 1) * pm1 xs * (e.2 * prodL T) := by ring

theorem maxL_bound {T : List (ℕ × ℕ)} {xs : List ℕ} (h : List.Forall₂ LB T xs) (hT : T ≠ []) :
    prodL T + pm1 xs * maxL T ≤ xs.prod * maxL T := by
  induction h with
  | nil => exact absurd rfl hT
  | @cons e x T xs h hs ih =>
    rw [prodL_cons, pm1_cons, List.prod_cons, maxL_cons]
    obtain ⟨hL, hx⟩ := h
    have hPle : prodL T ≤ xs.prod := prodL_le hs
    have hpp : pm1 xs ≤ xs.prod := pm1_le_prod xs
    obtain ⟨x', rfl⟩ : ∃ x', x = x' + 1 := ⟨x - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    by_cases hT' : T = []
    · subst hT'
      cases hs
      simp only [prodL_nil, pm1_nil, List.prod_nil, maxL_nil, mul_one]
      rw [max_eq_left (Nat.zero_le _)]
      nlinarith
    · have ih' := ih hT'
      rcases le_total (maxL T) e.2 with hm | hm
      · rw [max_eq_left hm]
        nlinarith [Nat.mul_le_mul_left e.2 hPle, Nat.mul_le_mul_left (x' * e.2) hpp]
      · rw [max_eq_right hm]
        nlinarith [Nat.mul_le_mul_left e.2 ih',
          mul_add_mul_le_mul_add_mul hL (Nat.mul_le_mul_right (maxL T) hpp)]

/-- `y (X - Y) ≤ k X` when `y` is at most every element. -/
theorem union_bound (y : ℕ) : ∀ xs : List ℕ, (∀ x ∈ xs, y ≤ x) → (∀ x ∈ xs, 1 ≤ x) →
    y * xs.prod ≤ xs.length * xs.prod + y * pm1 xs
  | [], _, _ => by simp
  | x :: t, hy, h1 => by
    have ih := union_bound y t (fun w hw => hy w (List.mem_cons_of_mem _ hw))
      (fun w hw => h1 w (List.mem_cons_of_mem _ hw))
    have hyx : y ≤ x := hy x List.mem_cons_self
    have hx : 1 ≤ x := h1 x List.mem_cons_self
    have hP : pm1 t ≤ t.prod := pm1_le_prod t
    rw [List.prod_cons, pm1_cons, List.length_cons]
    obtain ⟨x', rfl⟩ : ∃ x', x = x' + 1 := ⟨x - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    nlinarith [Nat.mul_le_mul_left x' ih, Nat.mul_le_mul_right t.prod hyx]

/-- `X - Y ≥ ∏ (others)`. -/
theorem gap_ge (x : ℕ) (ws : List ℕ) (hx : 1 ≤ x) : ws.prod + (x - 1) * pm1 ws ≤ x * ws.prod := by
  have hP := pm1_le_prod ws
  obtain ⟨x', rfl⟩ : ∃ x', x = x' + 1 := ⟨x - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  nlinarith [Nat.mul_le_mul_left x' hP]

theorem hstart_le {p lb a : ℕ} (hp : 2 ≤ p) (ha : 1 ≤ a) (hlb : lb ≤ p ^ (2 * a + 1)) :
    hstart p lb ≤ a := by
  unfold hstart
  generalize (1 + 16 * Nat.log2 lb / (Nat.log2 (p ^ 16) + 1)) / 2 = h
  split_ifs with hc
  · by_contra hlt
    push_neg at hlt
    have : p ^ (2 * a + 1) ≤ p ^ (2 * h - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  · exact ha

theorem cdiv_le {a b x : ℕ} (h : a ≤ x * b) : cdiv a b ≤ x := by
  unfold cdiv
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  · have : (a + b - 1) / b < x + 1 := by
      rw [Nat.div_lt_iff_lt_mul hb, Nat.add_mul, Nat.one_mul]
      omega
    omega

theorem le_cdiv_mul {a b : ℕ} (hb : 0 < b) : a ≤ cdiv a b * b := by
  unfold cdiv
  have h1 := Nat.div_add_mod (a + b - 1) b
  have h2 := Nat.mod_lt (a + b - 1) hb
  have h3 : a + b - 1 + 1 = a + b := by omega
  nlinarith [Nat.mul_comm b ((a + b - 1) / b)]

/-! ### The equation and the gap identity -/

/-- `R A ∏(x-1) + Q R = 2 Q B ∏ x`: the equation with fixed part `A, B` and free powers `xs`. -/
def GEq (R Q A B : ℕ) (xs : List ℕ) : Prop := R * A * pm1 xs + Q * R = 2 * Q * B * xs.prod

theorem geq_perm {R Q A B : ℕ} {l1 l2 : List ℕ} (hp : l1.Perm l2) (h : GEq R Q A B l1) :
    GEq R Q A B l2 := by
  unfold GEq at *
  rw [← pm1_perm hp, ← hp.prod_eq]
  exact h

theorem geq_fix {R Q A B y : ℕ} {ws : List ℕ} (h : GEq R Q A B (y :: ws)) :
    GEq R Q (A * (y - 1)) (B * y) ws := by
  unfold GEq at *
  rw [pm1_cons, List.prod_cons] at h
  have e1 : R * (A * (y - 1)) * pm1 ws = R * A * ((y - 1) * pm1 ws) := by ring
  have e2 : 2 * Q * (B * y) * ws.prod = 2 * Q * B * (y * ws.prod) := by ring
  rw [e1, e2]
  exact h

theorem gap_id {R Q A B N : ℕ} {xs : List ℕ} (hN : N + 2 * Q * B = A * R)
    (heq : GEq R Q A B xs) : N * xs.prod + Q * R + R * A * pm1 xs = A * R * xs.prod := by
  unfold GEq at heq
  have : (N + 2 * Q * B) * xs.prod = A * R * xs.prod := by rw [hN]
  nlinarith [this, heq]

/-- The least power `y` satisfies `N y < k R A`. -/
theorem upper_window {R Q A B N y : ℕ} {xs : List ℕ} (hQ : 0 < Q) (hR : 0 < R)
    (hN : N + 2 * Q * B = A * R) (hmin : ∀ x ∈ xs, y ≤ x) (h1 : ∀ x ∈ xs, 1 ≤ x) (hy : 1 ≤ y)
    (heq : GEq R Q A B xs) : N * y < xs.length * R * A := by
  have hid := gap_id hN heq
  have hX : 1 ≤ xs.prod := one_le_prod xs h1
  have hub := union_bound y xs hmin h1
  have h3 : A * R * (y * xs.prod) ≤ A * R * (xs.length * xs.prod + y * pm1 xs) :=
    Nat.mul_le_mul_left _ hub
  have hQRy : 0 < Q * R * y := Nat.mul_pos (Nat.mul_pos hQ hR) hy
  have h2 : (N * xs.prod + Q * R + R * A * pm1 xs) * y = A * R * xs.prod * y := by rw [hid]
  have h4 : xs.prod * (N * y) < xs.prod * (xs.length * R * A) := by nlinarith [h2, h3, hQRy]
  exact Nat.lt_of_mul_lt_mul_left h4

/-- Every free power `x` satisfies `R A W ≤ N x W + R Q`, `W` below the product of the others. -/
theorem lower_window {R Q A B N x W : ℕ} {ws : List ℕ} (hN : N + 2 * Q * B = A * R) (hx : 1 ≤ x)
    (hW : W ≤ ws.prod) (heq : GEq R Q A B (x :: ws)) : R * A * W ≤ N * x * W + R * Q := by
  have hid := gap_id hN heq
  rw [pm1_cons, List.prod_cons] at hid
  have hg := gap_ge x ws hx
  obtain ⟨x', rfl⟩ : ∃ x', x = x' + 1 := ⟨x - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hid hg
  have h1 : A * R * ws.prod ≤ N * (x' + 1) * ws.prod + Q * R := by
    have := Nat.mul_le_mul_left (A * R) hg
    nlinarith [this, hid]
  rcases le_total (A * R) (N * (x' + 1)) with h | h
  · nlinarith [Nat.mul_le_mul_right W h]
  · obtain ⟨d, hd⟩ : ∃ d, A * R = N * (x' + 1) + d := ⟨A * R - N * (x' + 1), by omega⟩
    have e1 : A * R * ws.prod = N * (x' + 1) * ws.prod + d * ws.prod := by rw [hd]; ring
    have e2 : A * R * W = N * (x' + 1) * W + d * W := by rw [hd]; ring
    have h2 : d * ws.prod ≤ Q * R := by linarith
    have h3 : d * W ≤ d * ws.prod := Nat.mul_le_mul_left d hW
    nlinarith [e2, h2, h3]

/-- `N ≤ 0`: `A ∏ L ≤ Q max L`. -/
theorem death_le {R Q A B : ℕ} {T : List (ℕ × ℕ)} {xs : List ℕ} (hR : 0 < R)
    (hs : List.Forall₂ LB T xs) (hT : T ≠ []) (hle : A * R ≤ 2 * Q * B) (heq : GEq R Q A B xs) :
    A * prodL T ≤ Q * maxL T := by
  unfold GEq at heq
  have hmb := maxL_bound hs hT
  have h1 : A * R * xs.prod ≤ 2 * Q * B * xs.prod := Nat.mul_le_mul_right _ hle
  have h2 : A * R * (prodL T + pm1 xs * maxL T) ≤ A * R * (xs.prod * maxL T) :=
    Nat.mul_le_mul_left _ hmb
  have h3 : A * R * xs.prod * maxL T ≤ 2 * Q * B * xs.prod * maxL T := Nat.mul_le_mul_right _ h1
  have h6 : (R * A * pm1 xs + Q * R) * maxL T = 2 * Q * B * xs.prod * maxL T := by rw [heq]
  have h4 : R * (A * prodL T) ≤ R * (Q * maxL T) := by nlinarith [h2, h3, h6]
  exact Nat.le_of_mul_le_mul_left h4 hR

/-! ### Soundness of the gap tree -/

def GOK : GJ → Prop
  | .node R Q A B T => 0 < Q → 0 < R → ∀ xs, List.Forall₂ Adm T xs → ¬ GEq R Q A B xs
  | .scan R Q A B N k pre post => 0 < Q → 0 < R → N + 2 * Q * B = A * R →
      k = pre.length + post.length →
      ∀ ys zs, List.Forall₂ Adm pre ys → List.Forall₂ Adm post zs →
        (∃ z ∈ zs, ∀ w ∈ ys ++ zs, z ≤ w) → ¬ GEq R Q A B (ys ++ zs)
  | .expo R Q A B N k W rest p L E => 0 < Q → 0 < R → N + 2 * Q * B = A * R →
      k = rest.length + 1 → W = prodL rest → 2 ≤ p →
      ∀ c a ws y, E = p ^ (2 * c + 1) → y = p ^ (2 * a + 1) → c ≤ a → L ≤ y →
        List.Forall₂ Adm rest ws → (∀ w ∈ ws, y ≤ w) → ¬ GEq R Q A B (y :: ws)

theorem grun_sound : ∀ f j, grun f j = true → GOK j := by
  intro f
  induction f with
  | zero => intro j h; simp [grun] at h
  | succ f ih =>
    intro j h
    cases j with
    | node R Q A B T =>
      intro hQ hR xs hxs heq
      cases T with
      | nil =>
        cases hxs
        simp only [grun, bne_iff_ne, ne_eq] at h
        unfold GEq at heq
        simp only [pm1_nil, List.prod_nil, mul_one] at heq
        exact h heq
      | cons e T =>
        simp only [grun] at h
        split_ifs at h with hlt
        · obtain ⟨z, hz, hmin⟩ := exists_min (xs := xs) (by rintro rfl; cases hxs)
          exact ih _ h hQ hR (by omega) (by simp) [] xs .nil hxs ⟨z, hz, by simpa using hmin⟩ heq
        · simp only [decide_eq_true_eq] at h
          push_neg at hlt
          have := death_le hR (forall2_lb hxs) (by simp) hlt heq
          omega
    | scan R Q A B N k pre post =>
      intro hQ hR hN hk ys zs hys hzs hmin heq
      cases post with
      | nil =>
        cases hzs
        obtain ⟨z, hz, -⟩ := hmin
        simp at hz
      | cons e post' =>
        simp only [grun, Bool.and_eq_true] at h
        obtain ⟨h1, h2⟩ := h
        cases hzs with
        | @cons _ z0 _ zs' hz0 hzs' =>
          obtain ⟨z, hz, hzmin⟩ := hmin
          by_cases hm : ∀ w ∈ ys ++ z0 :: zs', z0 ≤ w
          · obtain ⟨hp, hL, a, ha, hz0e⟩ := hz0
            have hws : List.Forall₂ Adm (pre ++ post') (ys ++ zs') := forall2_append hys hzs'
            have hge : GEq R Q A B (z0 :: (ys ++ zs')) := geq_perm List.perm_middle heq
            have hz1 : 1 ≤ z0 := by rw [hz0e]; exact Nat.one_le_pow _ _ (by omega)
            have hlb : glb R Q A N (prodL (pre ++ post')) e.2 ≤ z0 := by
              unfold glb
              split_ifs with hq
              · refine max_le hL (cdiv_le ?_)
                have hLW := lower_window hN hz1 (prodL_le (forall2_lb hws)) hge
                have e1 : R * (A * prodL (pre ++ post') - Q) + R * Q =
                    R * A * prodL (pre ++ post') := by
                  rw [← Nat.mul_add, Nat.sub_add_cancel hq.le, Nat.mul_assoc]
                nlinarith [hLW, e1]
              · exact hL
            have hc := hstart_le hp ha (hz0e ▸ hlb)
            refine ih _ h1 hQ hR hN ?_ rfl hp _ a (ys ++ zs') z0 rfl hz0e hc hL hws ?_ hge
            · simp only [hk, List.length_append, List.length_cons]; omega
            · intro w hw
              exact hm w (by simp only [List.mem_append, List.mem_cons] at hw ⊢; tauto)
          · have hz' : z ∈ zs' := by
              rcases List.mem_cons.mp hz with rfl | hz
              · exact absurd hzmin hm
              · exact hz
            refine ih _ h2 hQ hR hN ?_ (ys ++ [z0]) zs' (forall2_append hys (.cons hz0 .nil)) hzs'
              ⟨z, hz', ?_⟩ ?_
            · simp only [hk, List.length_append, List.length_cons, List.length_nil]; omega
            · intro w hw
              exact hzmin w (by simpa using hw)
            · simpa using heq
    | expo R Q A B N k W rest p L E =>
      intro hQ hR hN hk hW hp c a ws y hE hy hca hL hws hmin heq
      simp only [grun] at h
      have hy1 : 1 ≤ y := by rw [hy]; exact Nat.one_le_pow _ _ (by omega)
      have hUW : N * y < k * R * A := by
        have hall : ∀ x ∈ y :: ws, 1 ≤ x := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hy1
          · exact forall2_one_le (forall2_lb hws) x hx
        have hmin' : ∀ x ∈ y :: ws, y ≤ x := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact le_rfl
          · exact hmin x hx
        have := upper_window hQ hR hN hmin' hall hy1 heq
        rw [hk, hws.length_eq]
        simpa using this
      have hEle : E ≤ y := by rw [hE, hy]; exact Nat.pow_le_pow_right (by omega) (by omega)
      have hEup : N * E < k * R * A := lt_of_le_of_lt (Nat.mul_le_mul_left N hEle) hUW
      rw [if_pos hEup, Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      rcases Nat.lt_or_ge c a with hlt | hge
      · exact ih _ h2 hQ hR hN hk hW hp (c + 1) a ws y (by rw [hE]; ring) hy hlt hL hws hmin heq
      · have hEy : E = y := by rw [hE, hy, le_antisymm hca hge]
        rw [hEy] at h1
        have hLW : R * A * W ≤ N * y * W + R * Q := by
          rw [hW]; exact lower_window hN hy1 (prodL_le (forall2_lb hws)) heq
        rw [if_pos ⟨hL, hLW⟩] at h1
        exact ih _ h1 hQ hR ws (forall2_bump hws hmin) (geq_fix heq)

/-! ### The interval tree -/

/-- The equation at the fifth prime `q` (power `x`), with known free powers `xs`. -/
def IEq (R4 Q4 A B q : ℕ) (xs : List ℕ) (x : ℕ) : Prop :=
  GEq (R4 * q) (Q4 * (q - 1)) A B (xs ++ [x])

/-- `N(q) ≥ 0` on `[qa, qb]`. -/
def NNon (R4 Q4 A B qa qb : ℕ) : Prop :=
  ∀ q, qa ≤ q → q ≤ qb → 2 * Q4 * (q - 1) * B ≤ A * R4 * q

def IOK : IJ → Prop
  | .node R4 Q4 A B Lq T qa qb => 0 < Q4 → 0 < R4 → 1 ≤ qa →
      ∀ q xs x, qa ≤ q → q ≤ qb → 2 ≤ q → List.Forall₂ Adm T xs →
        Adm (q, max (q ^ 3) Lq) x → ¬ IEq R4 Q4 A B q xs x
  | .win R4 Q4 A B Lq T qa qb k => 0 < Q4 → 0 < R4 → 1 ≤ qa → k = T.length + 1 →
      NNon R4 Q4 A B qa qb →
      ∀ q xs x, qa ≤ q → q ≤ qb → 2 ≤ q → List.Forall₂ Adm T xs →
        Adm (q, max (q ^ 3) Lq) x → (∃ z ∈ xs, z ≤ x ∧ ∀ w ∈ xs, z ≤ w) →
        ¬ IEq R4 Q4 A B q xs x
  | .scan R4 Q4 A B Lq k qa qb pre post => 0 < Q4 → 0 < R4 → 1 ≤ qa →
      k = pre.length + post.length + 1 → NNon R4 Q4 A B qa qb →
      ∀ q ys zs x, qa ≤ q → q ≤ qb → 2 ≤ q → List.Forall₂ Adm pre ys →
        List.Forall₂ Adm post zs → Adm (q, max (q ^ 3) Lq) x →
        (∃ z ∈ zs, z ≤ x ∧ ∀ w ∈ ys ++ zs, z ≤ w) → ¬ IEq R4 Q4 A B q (ys ++ zs) x
  | .expo R4 Q4 A B Lq k qa qb W Na Nb rest p L E => 0 < Q4 → 0 < R4 → 1 ≤ qa →
      k = rest.length + 2 → W = prodL rest * max (qa ^ 3) Lq →
      Na = nq R4 Q4 A B qa → Nb = nq R4 Q4 A B qb → NNon R4 Q4 A B qa qb → 2 ≤ p →
      ∀ c a q ws x y, E = p ^ (2 * c + 1) → y = p ^ (2 * a + 1) → c ≤ a → L ≤ y →
        qa ≤ q → q ≤ qb → 2 ≤ q → List.Forall₂ Adm rest ws → Adm (q, max (q ^ 3) Lq) x →
        y ≤ x → (∀ w ∈ ws, y ≤ w) → ¬ IEq R4 Q4 A B q (y :: ws) x
  | .expl R4 Q4 A B Lq T q0 n => 0 < Q4 → 0 < R4 →
      ∀ q xs x, q0 ≤ q → q < q0 + n → 2 ≤ q → List.Forall₂ Adm T xs →
        Adm (q, max (q ^ 3) Lq) x → ¬ IEq R4 Q4 A B q xs x

theorem nq_spec1 {R4 Q4 A B q : ℕ} (h : 2 * Q4 * (q - 1) * B ≤ A * R4 * q) :
    nq R4 Q4 A B q + 2 * Q4 * (q - 1) * B = A * R4 * q :=
  Nat.sub_add_cancel h

theorem nq_spec {R4 Q4 A B q : ℕ} (h : 2 * Q4 * (q - 1) * B ≤ A * R4 * q) :
    nq R4 Q4 A B q + 2 * (Q4 * (q - 1)) * B = A * (R4 * q) := by
  have := nq_spec1 h
  calc nq R4 Q4 A B q + 2 * (Q4 * (q - 1)) * B = nq R4 Q4 A B q + 2 * Q4 * (q - 1) * B := by ring
    _ = A * R4 * q := this
    _ = A * (R4 * q) := by ring

theorem nq_mono {R4 Q4 A B q qb : ℕ} (hq : 1 ≤ q) (hqb : q ≤ qb)
    (h1 : 2 * Q4 * (q - 1) * B ≤ A * R4 * q) (h2 : 2 * Q4 * (qb - 1) * B ≤ A * R4 * qb) :
    nq R4 Q4 A B qb * q ≤ nq R4 Q4 A B q * qb := by
  have e1 := nq_spec1 h1
  have e2 := nq_spec1 h2
  generalize nq R4 Q4 A B q = Nq at *
  generalize nq R4 Q4 A B qb = Nb at *
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, qb = q' + 1 + d := ⟨qb - (q' + 1), by omega⟩
  have h3 : q' + 1 + d - 1 = q' + d := by omega
  rw [Nat.add_sub_cancel] at e1
  rw [h3] at e2
  have f1 : (Nq + 2 * Q4 * q' * B) * (q' + 1 + d) = A * R4 * (q' + 1) * (q' + 1 + d) := by
    rw [e1]
  have f2 : (Nb + 2 * Q4 * (q' + d) * B) * (q' + 1) = A * R4 * (q' + 1 + d) * (q' + 1) := by
    rw [e2]
  nlinarith [f1, f2, Nat.zero_le (Q4 * B * d)]

/-- The violation of the lower window, a concave function of `q`. -/
def Fq (R4 Q4 A B E W t : ℤ) : ℤ :=
  R4 * t * A * W - (R4 * t * Q4 * (t - 1) + (A * R4 * t - 2 * Q4 * (t - 1) * B) * E * W)

theorem concave_pos {R4 Q4 A B E W qa qb q : ℤ} (hqa : qa ≤ q) (hqb : q ≤ qb)
    (hRQ : 0 ≤ R4 * Q4) (ha : 0 < Fq R4 Q4 A B E W qa) (hb : 0 < Fq R4 Q4 A B E W qb) :
    0 < Fq R4 Q4 A B E W q := by
  have hid : (qb - qa) * Fq R4 Q4 A B E W q = (qb - q) * Fq R4 Q4 A B E W qa +
      (q - qa) * Fq R4 Q4 A B E W qb + R4 * Q4 * ((q - qa) * (qb - q)) * (qb - qa) := by
    unfold Fq; ring
  rcases eq_or_lt_of_le hqa with h | h
  · rw [← h]; exact ha
  · have h1 : 0 < (q - qa) * Fq R4 Q4 A B E W qb := mul_pos (by linarith) hb
    have h2 : 0 ≤ (qb - q) * Fq R4 Q4 A B E W qa := mul_nonneg (by linarith) ha.le
    have h3 : 0 ≤ R4 * Q4 * ((q - qa) * (qb - q)) * (qb - qa) :=
      mul_nonneg (mul_nonneg hRQ (mul_nonneg (by linarith) (by linarith))) (by linarith)
    have h4 : 0 < (qb - qa) * Fq R4 Q4 A B E W q := by rw [hid]; linarith
    have h5 : 0 < qb - qa := by linarith
    by_contra hc
    push_neg at hc
    nlinarith [h4, h5, hc]

theorem fq_iff {R4 Q4 A B E W t Nt : ℕ} (ht : 1 ≤ t)
    (hN : Nt + 2 * Q4 * (t - 1) * B = A * R4 * t) :
    R4 * t * Q4 * (t - 1) + Nt * E * W < R4 * t * A * W ↔
      0 < Fq (R4 : ℤ) Q4 A B E W t := by
  have hNz : (Nt : ℤ) = A * R4 * t - 2 * Q4 * (t - 1) * B := by
    have h := congrArg (fun n : ℕ => (n : ℤ)) hN
    push_cast [Nat.cast_sub ht] at h
    linarith
  unfold Fq
  rw [← Nat.cast_lt (α := ℤ)]
  push_cast [Nat.cast_sub ht]
  rw [hNz]
  constructor <;> intro h <;> linarith

theorem concave_nat {R4 Q4 A B E W qa qb q : ℕ} (hqa : 1 ≤ qa) (h1 : qa ≤ q) (h2 : q ≤ qb)
    (hNN : NNon R4 Q4 A B qa qb)
    (ha : R4 * qa * Q4 * (qa - 1) + nq R4 Q4 A B qa * E * W < R4 * qa * A * W)
    (hb : R4 * qb * Q4 * (qb - 1) + nq R4 Q4 A B qb * E * W < R4 * qb * A * W) :
    R4 * q * Q4 * (q - 1) + nq R4 Q4 A B q * E * W < R4 * q * A * W := by
  rw [fq_iff hqa (nq_spec1 (hNN qa le_rfl (by omega)))] at ha
  rw [fq_iff (by omega) (nq_spec1 (hNN qb (by omega) le_rfl))] at hb
  rw [fq_iff (by omega) (nq_spec1 (hNN q h1 h2))]
  exact concave_pos (by exact_mod_cast h1) (by exact_mod_cast h2) (by positivity) ha hb

theorem lbq_le {R4 Q4 A W t Nt y : ℕ}
    (h : R4 * t * A * W ≤ Nt * y * W + R4 * t * Q4 * (t - 1)) : lbq R4 Q4 A W t Nt ≤ y := by
  unfold lbq
  split_ifs with hc
  · apply cdiv_le
    have : R4 * t * A * W - R4 * t * Q4 * (t - 1) ≤ Nt * y * W := by omega
    calc _ ≤ Nt * y * W := this
      _ = y * (Nt * W) := by ring
  · exact Nat.zero_le _

theorem ilb_le {R4 Q4 A B W L qa qb q y : ℕ} (hqa : 1 ≤ qa) (hq1 : qa ≤ q) (hq2 : q ≤ qb)
    (hNN : NNon R4 Q4 A B qa qb) (hL : L ≤ y)
    (hLW : R4 * q * A * W ≤ nq R4 Q4 A B q * y * W + R4 * q * (Q4 * (q - 1))) :
    ilb R4 Q4 A B W L qa qb ≤ y := by
  unfold ilb
  refine max_le hL ?_
  by_contra hc
  push_neg at hc
  have ha : R4 * qa * Q4 * (qa - 1) + nq R4 Q4 A B qa * y * W < R4 * qa * A * W := by
    by_contra h
    have h' : R4 * qa * A * W ≤ nq R4 Q4 A B qa * y * W + R4 * qa * Q4 * (qa - 1) := by omega
    have h3 := lbq_le h'
    have h4 : y < lbq R4 Q4 A W qa (nq R4 Q4 A B qa) := lt_of_lt_of_le hc (min_le_left _ _)
    omega
  have hb : R4 * qb * Q4 * (qb - 1) + nq R4 Q4 A B qb * y * W < R4 * qb * A * W := by
    by_contra h
    have h' : R4 * qb * A * W ≤ nq R4 Q4 A B qb * y * W + R4 * qb * Q4 * (qb - 1) := by omega
    have h3 := lbq_le h'
    have h4 : y < lbq R4 Q4 A W qb (nq R4 Q4 A B qb) := lt_of_lt_of_le hc (min_le_right _ _)
    omega
  have := concave_nat hqa hq1 hq2 hNN ha hb
  have e : R4 * q * (Q4 * (q - 1)) = R4 * q * Q4 * (q - 1) := by ring
  omega

theorem qz_le {R4 Q4 A B q : ℕ} (h1 : A * R4 < 2 * Q4 * B) (hq : 1 ≤ q)
    (hqz : q ≤ qzOf R4 Q4 A B) : 2 * Q4 * (q - 1) * B < A * R4 * q := by
  unfold qzOf at hqz
  obtain ⟨c, hc⟩ : ∃ c, 2 * Q4 * B = A * R4 + c + 1 := ⟨2 * Q4 * B - A * R4 - 1, by omega⟩
  have hc' : 2 * Q4 * B - A * R4 = c + 1 := by omega
  have hc'' : 2 * Q4 * B - 1 = A * R4 + c := by omega
  rw [hc', hc'', Nat.le_div_iff_mul_le (by omega)] at hqz
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have e : 2 * Q4 * q' * B = (A * R4 + c + 1) * q' := by rw [← hc]; ring
  rw [e]
  nlinarith [hqz]

theorem qz_gt {R4 Q4 A B q : ℕ} (h1 : A * R4 < 2 * Q4 * B) (hq : 1 ≤ q)
    (hqz : qzOf R4 Q4 A B < q) : A * R4 * q ≤ 2 * Q4 * (q - 1) * B := by
  unfold qzOf at hqz
  obtain ⟨c, hc⟩ : ∃ c, 2 * Q4 * B = A * R4 + c + 1 := ⟨2 * Q4 * B - A * R4 - 1, by omega⟩
  have hc' : 2 * Q4 * B - A * R4 = c + 1 := by omega
  have hc'' : 2 * Q4 * B - 1 = A * R4 + c := by omega
  rw [hc', hc'', Nat.div_lt_iff_lt_mul (by omega)] at hqz
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have e : 2 * Q4 * q' * B = (A * R4 + c + 1) * q' := by rw [← hc]; ring
  rw [e]
  nlinarith [hqz]

theorem ts_tail {R4 Q4 A B k qa q Nq : ℕ} (hqa : 1 ≤ qa) (h1 : A * R4 < 2 * Q4 * B)
    (hq1 : qa ≤ q) (hq2 : q < tsOf R4 Q4 A B k qa)
    (hNq : Nq + 2 * Q4 * (q - 1) * B = A * R4 * q) : k * R4 * A ≤ q * q * Nq := by
  unfold tsOf at hq2
  split_ifs at hq2 with hc
  · generalize hneed : cdiv (k * R4 * A) (qa * qa) = need at hc hq2
    obtain ⟨c, hc'⟩ : ∃ c, 2 * Q4 * B = A * R4 + c + 1 := ⟨2 * Q4 * B - A * R4 - 1, by omega⟩
    have hcc : 2 * Q4 * B - A * R4 = c + 1 := by omega
    rw [hcc] at hq2
    have hq3 : q * (c + 1) ≤ 2 * Q4 * B - need := by
      rw [← Nat.le_div_iff_mul_le (by omega)]; omega
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    rw [Nat.add_sub_cancel] at hNq
    have e : 2 * Q4 * q' * B = (A * R4 + c + 1) * q' := by rw [← hc']; ring
    have hN : need ≤ Nq := by
      have : (q' + 1) * (c + 1) + need ≤ 2 * Q4 * B := by omega
      nlinarith [hNq, e, this]
    have h4 := le_cdiv_mul (a := k * R4 * A) (Nat.mul_pos hqa hqa)
    rw [hneed] at h4
    calc k * R4 * A ≤ need * (qa * qa) := h4
      _ ≤ Nq * ((q' + 1) * (q' + 1)) := Nat.mul_le_mul hN (Nat.mul_le_mul hq1 hq1)
      _ = (q' + 1) * (q' + 1) * Nq := by ring
  · omega

theorem big_tail {R4 Q4 A B q Nq qa : ℕ} (h1 : 2 * Q4 * B ≤ A * R4) (hq : 1 ≤ q) (hqa : qa ≤ q)
    (hNq : Nq + 2 * Q4 * (q - 1) * B = A * R4 * q) : qa * qa * (2 * Q4 * B) ≤ q * q * Nq := by
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hNq
  have : 2 * Q4 * B ≤ Nq := by nlinarith [Nat.mul_le_mul_right (q' + 1) h1]
  exact Nat.mul_le_mul (Nat.mul_le_mul hqa hqa) this

theorem nn_big {R4 Q4 A B t : ℕ} (h1 : 2 * Q4 * B ≤ A * R4) :
    2 * Q4 * (t - 1) * B ≤ A * R4 * t := by
  have h2 := Nat.mul_le_mul_right t h1
  have h3 : 2 * Q4 * (t - 1) * B ≤ 2 * Q4 * B * t := by
    calc 2 * Q4 * (t - 1) * B = 2 * Q4 * B * (t - 1) := by ring
      _ ≤ 2 * Q4 * B * t := Nat.mul_le_mul_left _ (Nat.sub_le t 1)
  linarith

/-- If `q² N(q) ≥ k R₄ A`, the least power is not the one at `q`. -/
theorem tail_min {R4 Q4 A B q Lq x : ℕ} {T : List (ℕ × ℕ)} {xs : List ℕ} (hQ4 : 0 < Q4)
    (hR4 : 0 < R4) (hq : 2 ≤ q) (hNN : 2 * Q4 * (q - 1) * B ≤ A * R4 * q)
    (hxs : List.Forall₂ Adm T xs) (hx : Adm (q, max (q ^ 3) Lq) x)
    (htail : (xs.length + 1) * R4 * A ≤ q * q * nq R4 Q4 A B q) (heq : IEq R4 Q4 A B q xs x) :
    ∃ z ∈ xs, z ≤ x ∧ ∀ w ∈ xs, z ≤ w := by
  by_contra hne
  have hxmin : ∀ w ∈ xs ++ [x], x ≤ w := by
    intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · by_contra hlt
      push_neg at hlt
      obtain ⟨z, hz, hzmin⟩ := exists_min (xs := xs) (List.ne_nil_of_mem hw)
      exact hne ⟨z, hz, le_trans (hzmin w hw) hlt.le, hzmin⟩
    · rw [List.mem_singleton] at hw
      rw [hw]
  have hall : ∀ w ∈ xs ++ [x], 1 ≤ w := by
    intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · exact forall2_one_le (forall2_lb hxs) w hw
    · rw [List.mem_singleton] at hw
      rw [hw]; exact hx.one_le
  have hUW := upper_window (Nat.mul_pos hQ4 (by omega)) (Nat.mul_pos hR4 (by omega))
    (nq_spec hNN) hxmin hall hx.one_le heq
  rw [List.length_append, List.length_singleton] at hUW
  have hq3 : q ^ 3 ≤ x := le_trans (le_max_left _ _) hx.2.1
  have h1 : nq R4 Q4 A B q * q ^ 3 ≤ nq R4 Q4 A B q * x := Nat.mul_le_mul_left _ hq3
  have e3 : q ^ 3 = q * q * q := by ring
  rw [e3] at h1
  have h2 : q * (q * q * nq R4 Q4 A B q) < q * ((xs.length + 1) * R4 * A) := by
    nlinarith [h1, hUW]
  have h3 := Nat.lt_of_mul_lt_mul_left h2
  omega

theorem death_iv {R4 Q4 A B Lq q qb lo x : ℕ} {T : List (ℕ × ℕ)} {xs : List ℕ}
    (hR4 : 0 < R4) (hq : 2 ≤ q) (hlo : lo ≤ q) (hqb : q ≤ qb)
    (hxs : List.Forall₂ Adm T xs) (hx : Adm (q, max (q ^ 3) Lq) x)
    (hNle : A * R4 * q ≤ 2 * Q4 * (q - 1) * B) (heq : IEq R4 Q4 A B q xs x) :
    A * (prodL T * max (lo ^ 3) Lq) ≤ Q4 * (qb - 1) * max (maxL T) (max (lo ^ 3) Lq) := by
  have hlb : List.Forall₂ LB (T ++ [(q, max (lo ^ 3) Lq)]) (xs ++ [x]) := by
    refine forall2_append (forall2_lb hxs) (.cons ⟨?_, hx.one_le⟩ .nil)
    have h3 : lo ^ 3 ≤ q ^ 3 := Nat.pow_le_pow_left hlo 3
    have hx2 : max (q ^ 3) Lq ≤ x := hx.2.1
    exact max_le (le_trans h3 (le_trans (le_max_left _ _) hx2))
      (le_trans (le_max_right _ _) hx2)
  have hd := death_le (Nat.mul_pos hR4 (by omega)) hlb (by simp) (by nlinarith [hNle]) heq
  rw [prodL_append, maxL_append] at hd
  simp only [prodL_cons, prodL_nil, mul_one, maxL_cons, maxL_nil] at hd
  rw [max_eq_left (Nat.zero_le (max (lo ^ 3) Lq))] at hd
  calc A * (prodL T * max (lo ^ 3) Lq) ≤ Q4 * (q - 1) * max (maxL T) (max (lo ^ 3) Lq) := hd
    _ ≤ Q4 * (qb - 1) * max (maxL T) (max (lo ^ 3) Lq) := by
      apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_left; omega

theorem loE_le {R4 Q4 A B k E qb q Nq : ℕ} (hq : 1 ≤ q)
    (hNq : Nq + 2 * Q4 * (q - 1) * B = A * R4 * q) (hUW : Nq * E < k * (R4 * q) * A) :
    loE R4 Q4 A B k E qb ≤ q := by
  unfold loE
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hNq
  have hE : (Nq + 2 * Q4 * q' * B) * E = A * R4 * (q' + 1) * E := by rw [hNq]
  have key : A * R4 * (q' + 1) * E < k * R4 * (q' + 1) * A + 2 * Q4 * q' * B * E := by
    nlinarith [hE, hUW]
  split_ifs with hc
  · obtain ⟨a1, ha1e⟩ : ∃ a1, 2 * Q4 * B * E + k * R4 * A = A * R4 * E + a1 :=
      ⟨2 * Q4 * B * E + k * R4 * A - A * R4 * E, by omega⟩
    have hsub : 2 * Q4 * B * E + k * R4 * A - A * R4 * E = a1 := by omega
    rw [hsub]
    have ha1 : 0 < a1 := by omega
    have hm : (2 * Q4 * B * E + k * R4 * A) * (q' + 1) = (A * R4 * E + a1) * (q' + 1) := by
      rw [ha1e]
    have : 2 * Q4 * B * E / a1 < q' + 1 := by
      rw [Nat.div_lt_iff_lt_mul ha1]
      nlinarith [key, hm]
    omega
  · push_neg at hc
    exfalso
    nlinarith [key, Nat.mul_le_mul_right (q' + 1) hc, Nat.zero_le (Q4 * B * E)]

theorem irun_sound : ∀ f j, irun f j = true → IOK j := by
  intro f
  induction f with
  | zero => intro j h; simp [irun] at h
  | succ f ih =>
    intro j h
    cases j with
    | node R4 Q4 A B Lq T qa qb =>
      intro hQ4 hR4 hqa q xs x hq1 hq2 hq hxs hx heq
      have hq0 : 1 ≤ q := by omega
      have hlen : xs.length = T.length := hxs.length_eq.symm
      simp only [irun] at h
      rw [if_neg (by omega : ¬ qb < qa)] at h
      by_cases h1 : A * R4 < 2 * Q4 * B
      · rw [if_pos h1] at h
        by_cases h2 : qzOf R4 Q4 A B < qb
        · rw [if_pos h2] at h
          simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
          obtain ⟨hA, hB⟩ := h
          by_cases hqz : q ≤ qzOf R4 Q4 A B
          · rcases hB with hB | hB
            · omega
            · exact ih _ hB hQ4 hR4 hqa q xs x hq1 hqz hq hxs hx heq
          · push_neg at hqz
            have hNle := qz_gt h1 hq0 hqz
            have hlo : loOf R4 Q4 A B qa ≤ q := max_le hq1 hqz
            rcases hA with hA | hA
            · exact absurd hA (not_lt.mpr (death_iv hR4 hq hlo hq2 hxs hx hNle heq))
            · exact ih _ hA hQ4 hR4 q xs x hlo (by omega) hq hxs hx heq
        · rw [if_neg h2] at h
          push_neg at h2
          have hNpos : ∀ t, 1 ≤ t → t ≤ qb → 2 * Q4 * (t - 1) * B ≤ A * R4 * t :=
            fun t ht1 ht2 => (qz_le h1 ht1 (by omega)).le
          by_cases h3 : tsOf R4 Q4 A B (T.length + 1) qa ≤ qb
          · rw [if_pos h3] at h
            by_cases h4 : qa < tsOf R4 Q4 A B (T.length + 1) qa
            · rw [if_pos h4, Bool.and_eq_true] at h
              obtain ⟨hA, hB⟩ := h
              by_cases hq3 : tsOf R4 Q4 A B (T.length + 1) qa ≤ q
              · exact ih _ hA hQ4 hR4 (by omega) q xs x hq3 hq2 hq hxs hx heq
              · push_neg at hq3
                refine ih _ hB hQ4 hR4 hqa rfl ?_ q xs x hq1 (by omega) hq hxs hx ?_ heq
                · intro t ht1 ht2; exact hNpos t (by omega) (by omega)
                · refine tail_min hQ4 hR4 hq (hNpos q hq0 hq2) hxs hx ?_ heq
                  rw [hlen]
                  exact ts_tail hqa h1 hq1 hq3 (nq_spec1 (hNpos q hq0 hq2))
            · rw [if_neg h4] at h
              by_cases h5 : qb ≤ qa + 3
              · rw [if_pos h5] at h
                exact ih _ h hQ4 hR4 q xs x hq1 (by omega) hq hxs hx heq
              · rw [if_neg h5, Bool.and_eq_true] at h
                obtain ⟨hA, hB⟩ := h
                by_cases hm : q ≤ (qa + qb) / 2
                · exact ih _ hA hQ4 hR4 hqa q xs x hq1 hm hq hxs hx heq
                · exact ih _ hB hQ4 hR4 (by omega) q xs x (by omega) hq2 hq hxs hx heq
          · rw [if_neg h3] at h
            push_neg at h3
            refine ih _ h hQ4 hR4 hqa rfl ?_ q xs x hq1 hq2 hq hxs hx ?_ heq
            · intro t ht1 ht2; exact hNpos t (by omega) ht2
            · refine tail_min hQ4 hR4 hq (hNpos q hq0 hq2) hxs hx ?_ heq
              rw [hlen]
              exact ts_tail hqa h1 hq1 (by omega) (nq_spec1 (hNpos q hq0 hq2))
      · rw [if_neg h1] at h
        push_neg at h1
        by_cases h6 : (T.length + 1) * R4 * A ≤ qa * qa * (2 * Q4 * B)
        · rw [if_pos h6] at h
          refine ih _ h hQ4 hR4 hqa rfl (fun t _ _ => nn_big h1) q xs x hq1 hq2 hq hxs hx ?_ heq
          refine tail_min hQ4 hR4 hq (nn_big h1) hxs hx ?_ heq
          rw [hlen]
          exact le_trans h6 (big_tail h1 hq0 hq1 (nq_spec1 (nn_big h1)))
        · rw [if_neg h6] at h
          exact absurd h (by simp)
    | win R4 Q4 A B Lq T qa qb k =>
      intro hQ4 hR4 hqa hk hNN q xs x hq1 hq2 hq hxs hx hmin heq
      cases T with
      | nil =>
        cases hxs
        obtain ⟨z, hz, -⟩ := hmin
        simp at hz
      | cons e T =>
        simp only [irun] at h
        exact ih _ h hQ4 hR4 hqa (by simp [hk]) hNN q [] xs x hq1 hq2 hq .nil hxs hx
          (by simpa using hmin) heq
    | scan R4 Q4 A B Lq k qa qb pre post =>
      intro hQ4 hR4 hqa hk hNN q ys zs x hq1 hq2 hq hys hzs hx hmin heq
      cases post with
      | nil =>
        cases hzs
        obtain ⟨z, hz, -⟩ := hmin
        simp at hz
      | cons e post' =>
        simp only [irun, Bool.and_eq_true] at h
        obtain ⟨h1, h2⟩ := h
        cases hzs with
        | @cons _ z0 _ zs' hz0 hzs' =>
          obtain ⟨z, hz, hzx, hzmin⟩ := hmin
          by_cases hm : z0 ≤ x ∧ ∀ w ∈ ys ++ z0 :: zs', z0 ≤ w
          · obtain ⟨hz0x, hm⟩ := hm
            obtain ⟨hp, hL, a, ha, hz0e⟩ := hz0
            have hws : List.Forall₂ Adm (pre ++ post') (ys ++ zs') := forall2_append hys hzs'
            have hge : IEq R4 Q4 A B q (z0 :: (ys ++ zs')) x :=
              geq_perm (List.perm_middle.append_right [x]) heq
            have hz1 : 1 ≤ z0 := by rw [hz0e]; exact Nat.one_le_pow _ _ (by omega)
            have hNq := hNN q hq1 hq2
            have hWle : prodL (pre ++ post') * max (qa ^ 3) Lq ≤ ((ys ++ zs') ++ [x]).prod := by
              rw [List.prod_append, List.prod_singleton]
              refine Nat.mul_le_mul (prodL_le (forall2_lb hws)) ?_
              have h3 : qa ^ 3 ≤ q ^ 3 := Nat.pow_le_pow_left hq1 3
              have hx2 : max (q ^ 3) Lq ≤ x := hx.2.1
              exact max_le (le_trans h3 (le_trans (le_max_left _ _) hx2))
                (le_trans (le_max_right _ _) hx2)
            have hLW := lower_window (nq_spec hNq) hz1 hWle hge
            have hlb := ilb_le hqa hq1 hq2 hNN hL hLW
            have hc := hstart_le hp ha (hz0e ▸ hlb)
            refine ih _ h1 hQ4 hR4 hqa ?_ rfl rfl rfl hNN hp _ a q (ys ++ zs') x z0 rfl hz0e hc hL
              hq1 hq2 hq hws hx hz0x ?_ hge
            · simp only [hk, List.length_append, List.length_cons]; omega
            · intro w hw
              exact hm w (by simp only [List.mem_append, List.mem_cons] at hw ⊢; tauto)
          · have hz' : z ∈ zs' := by
              rcases List.mem_cons.mp hz with rfl | hz
              · exact absurd ⟨hzx, hzmin⟩ hm
              · exact hz
            refine ih _ h2 hQ4 hR4 hqa ?_ hNN q (ys ++ [z0]) zs' x hq1 hq2 hq
              (forall2_append hys (.cons hz0 .nil)) hzs' hx ⟨z, hz', hzx, ?_⟩ ?_
            · simp only [hk, List.length_append, List.length_cons, List.length_nil]; omega
            · intro w hw
              exact hzmin w (by simpa using hw)
            · simpa using heq
    | expo R4 Q4 A B Lq k qa qb W Na Nb rest p L E =>
      intro hQ4 hR4 hqa hk hW hNa hNb hNN hp c a q ws x y hE hy hca hL hq1 hq2 hq hws hx hyx
        hmin heq
      subst hNa hNb hW
      simp only [irun] at h
      have hy1 : 1 ≤ y := by rw [hy]; exact Nat.one_le_pow _ _ (by omega)
      have hq0 : 1 ≤ q := by omega
      have hNq := hNN q hq1 hq2
      have hUW : nq R4 Q4 A B q * y < k * (R4 * q) * A := by
        have hall : ∀ w ∈ (y :: ws) ++ [x], 1 ≤ w := by
          intro w hw
          rcases List.mem_append.mp hw with hw | hw
          · rcases List.mem_cons.mp hw with rfl | hw
            · exact hy1
            · exact forall2_one_le (forall2_lb hws) w hw
          · rw [List.mem_singleton] at hw
            rw [hw]; exact hx.one_le
        have hmin' : ∀ w ∈ (y :: ws) ++ [x], y ≤ w := by
          intro w hw
          rcases List.mem_append.mp hw with hw | hw
          · rcases List.mem_cons.mp hw with rfl | hw
            · exact le_rfl
            · exact hmin w hw
          · rw [List.mem_singleton] at hw
            rw [hw]; exact hyx
        have := upper_window (Nat.mul_pos hQ4 (by omega)) (Nat.mul_pos hR4 (by omega))
          (nq_spec hNq) hmin' hall hy1 heq
        rw [hk, hws.length_eq]
        simpa using this
      have hEle : E ≤ y := by rw [hE, hy]; exact Nat.pow_le_pow_right (by omega) (by omega)
      have hcond : nq R4 Q4 A B qb * E < k * R4 * qb * A := by
        by_contra hc
        push_neg at hc
        have hmono := nq_mono hq0 hq2 hNq (hNN qb (by omega) le_rfl)
        have a1 := Nat.mul_le_mul_right q hc
        have a2 := Nat.mul_le_mul_right E hmono
        have a3 := Nat.mul_le_mul_right qb (Nat.mul_le_mul_left (nq R4 Q4 A B q) hEle)
        have a4 := Nat.mul_lt_mul_of_pos_right hUW (show 0 < qb by omega)
        nlinarith [a1, a2, a3, a4]
      rw [if_pos hcond, Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      rcases Nat.lt_or_ge c a with hlt | hge
      · exact ih _ h2 hQ4 hR4 hqa hk rfl rfl rfl hNN hp (c + 1) a q ws x y (by rw [hE]; ring) hy
          hlt hL hq1 hq2 hq hws hx hyx hmin heq
      · have hEy : E = y := by rw [hE, hy, le_antisymm hca hge]
        rw [hEy] at h1
        have hWle : prodL rest * max (qa ^ 3) Lq ≤ (ws ++ [x]).prod := by
          rw [List.prod_append, List.prod_singleton]
          refine Nat.mul_le_mul (prodL_le (forall2_lb hws)) ?_
          have h3 : qa ^ 3 ≤ q ^ 3 := Nat.pow_le_pow_left hq1 3
          have hx2 : max (q ^ 3) Lq ≤ x := hx.2.1
          exact max_le (le_trans h3 (le_trans (le_max_left _ _) hx2))
            (le_trans (le_max_right _ _) hx2)
        have hLW := lower_window (nq_spec hNq) hy1 hWle heq
        have hnot : ¬ (R4 * qa * Q4 * (qa - 1) + nq R4 Q4 A B qa * y *
              (prodL rest * max (qa ^ 3) Lq) < R4 * qa * A * (prodL rest * max (qa ^ 3) Lq) ∧
            R4 * qb * Q4 * (qb - 1) + nq R4 Q4 A B qb * y * (prodL rest * max (qa ^ 3) Lq) <
              R4 * qb * A * (prodL rest * max (qa ^ 3) Lq)) := by
          rintro ⟨ha', hb'⟩
          have := concave_nat hqa hq1 hq2 hNN ha' hb'
          have e : R4 * q * (Q4 * (q - 1)) = R4 * q * Q4 * (q - 1) := by ring
          omega
        rw [if_pos ⟨hL, hnot⟩] at h1
        have hloE : loE R4 Q4 A B k y qb ≤ q := loE_le hq0 (nq_spec1 hNq) hUW
        have hx' : Adm (q, max (q ^ 3) (max Lq y)) x := by
          refine ⟨hx.1, ?_, hx.2.2⟩
          have hx2 : max (q ^ 3) Lq ≤ x := hx.2.1
          exact max_le (le_trans (le_max_left _ _) hx2)
            (max_le (le_trans (le_max_right _ _) hx2) hyx)
        exact ih _ h1 hQ4 hR4 (le_trans hqa (le_max_left _ _)) q ws x (max_le hq1 hloE) hq2 hq
          (forall2_bump hws hmin) hx' (geq_fix heq)
    | expl R4 Q4 A B Lq T q0 n =>
      intro hQ4 hR4 q xs x hq1 hq2 hq hxs hx heq
      cases n with
      | zero => omega
      | succ n =>
        simp only [irun, Bool.and_eq_true] at h
        obtain ⟨h1, h2⟩ := h
        rcases Nat.eq_or_lt_of_le hq1 with rfl | hlt
        · exact grun_sound _ _ h1 (Nat.mul_pos hQ4 (by omega)) (Nat.mul_pos hR4 (by omega))
            (xs ++ [x]) (forall2_append hxs (.cons hx .nil)) heq
        · exact ih _ h2 hQ4 hR4 q xs x hlt (by omega) hq hxs hx heq

/-! ### The ratio layer: unknown primes -/

/-- All bounds in `T` are positive. -/
def LPos (T : List (ℕ × ℕ)) : Prop := ∀ e ∈ T, 1 ≤ e.2

theorem prodL_pos : ∀ {T : List (ℕ × ℕ)}, LPos T → 0 < prodL T
  | [], _ => by simp
  | e :: T, h => by
    rw [prodL_cons]
    exact Nat.mul_pos (h e List.mem_cons_self)
      (prodL_pos (fun e' he' => h e' (List.mem_cons_of_mem _ he')))

theorem lpos_bump {E : ℕ} (hE : 1 ≤ E) : ∀ T : List (ℕ × ℕ), LPos (bump E T)
  | [] => by simp [LPos]
  | e :: T => by
    intro e' he'
    rw [bump_cons] at he'
    rcases List.mem_cons.mp he' with rfl | he'
    · exact le_trans hE (le_max_right _ _)
    · exact lpos_bump hE T e' he'

/-- The power `X = q^(2b+1)`, `b ≥ 1`, of an unknown prime `q`. -/
def PX (q X : ℕ) : Prop := ∃ b, 1 ≤ b ∧ X = q ^ (2 * b + 1)

/-- Unknown primes: increasing, prime, at least `qm`, with their powers. -/
def Unk (qm : ℕ) (qs Xs : List ℕ) : Prop :=
  qs.Pairwise (· < ·) ∧ (∀ q ∈ qs, q.Prime ∧ qm ≤ q) ∧ List.Forall₂ PX qs Xs

/-- The equation with known primes (`Rk`, `Qk`), fixed part `A, B`, free powers `xs`, and
unknown primes `qs` with powers `Xs`. -/
def REq (Rk Qk A B : ℕ) (qs xs Xs : List ℕ) : Prop :=
  GEq (Rk * qs.prod) (Qk * pm1 qs) A B (xs ++ Xs)

theorem req_perm {Rk Qk A B : ℕ} {qs l1 l2 Xs : List ℕ} (hp : l1.Perm l2)
    (h : REq Rk Qk A B qs l1 Xs) : REq Rk Qk A B qs l2 Xs := by
  unfold REq at *
  exact geq_perm (hp.append_right Xs) h

theorem req_fix {Rk Qk A B y : ℕ} {qs ws Xs : List ℕ} (h : REq Rk Qk A B qs (y :: ws) Xs) :
    REq Rk Qk (A * (y - 1)) (B * y) qs ws Xs := by
  unfold REq at *
  rw [List.cons_append] at h
  exact geq_fix h

theorem req_step {Rk Qk A B q X : ℕ} {qs xs Xs : List ℕ}
    (h : REq Rk Qk A B (q :: qs) xs (X :: Xs)) :
    REq (Rk * q) (Qk * (q - 1)) A B qs (xs ++ [X]) Xs := by
  unfold REq at *
  have e1 : Rk * q * qs.prod = Rk * (q :: qs).prod := by rw [List.prod_cons]; ring
  have e2 : Qk * (q - 1) * pm1 qs = Qk * pm1 (q :: qs) := by rw [pm1_cons]; ring
  have e3 : xs ++ [X] ++ Xs = xs ++ X :: Xs := by simp
  rw [e1, e2, e3]
  exact h

theorem forall2_two_le {T : List (ℕ × ℕ)} {xs : List ℕ} (h : List.Forall₂ Adm T xs) :
    ∀ x ∈ xs, 2 ≤ x := by
  induction h with
  | nil => simp
  | @cons e x T xs h _ ih =>
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · obtain ⟨hp, -, a, -, hx⟩ := h
      rw [hx]
      calc 2 ≤ e.1 := hp
        _ = e.1 ^ 1 := (pow_one _).symm
        _ ≤ e.1 ^ (2 * a + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    · exact ih w hw

theorem px_one_le {qs Xs : List ℕ} (h : List.Forall₂ PX qs Xs) :
    (∀ q ∈ qs, 1 ≤ q) → ∀ X ∈ Xs, 1 ≤ X := by
  induction h with
  | nil => simp
  | @cons q X qs Xs h _ ih =>
    intro hq w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · obtain ⟨b, -, hb⟩ := h
      rw [hb]
      exact Nat.one_le_pow _ _ (hq q List.mem_cons_self)
    · exact ih (fun q' hq' => hq q' (List.mem_cons_of_mem _ hq')) w hw

/-- `∏ (q-1) ∏ X ≤ ∏ q ∏ (X-1)`: each factor `q (X-1) / ((q-1) X) ≥ 1` as `X ≥ q`. -/
theorem unk_ratio_lo {qs Xs : List ℕ} (hs : List.Forall₂ PX qs Xs) :
    (∀ q ∈ qs, 1 ≤ q) → pm1 qs * Xs.prod ≤ qs.prod * pm1 Xs := by
  induction hs with
  | nil => simp
  | @cons q X qs Xs hX _ ih =>
    intro h1
    have hq : 1 ≤ q := h1 q List.mem_cons_self
    have ih' := ih (fun q' hq' => h1 q' (List.mem_cons_of_mem _ hq'))
    obtain ⟨b, -, hb⟩ := hX
    have hqX : q ≤ X := by
      rw [hb]
      calc q = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ (2 * b + 1) := Nat.pow_le_pow_right hq (by omega)
    have key : (q - 1) * X ≤ q * (X - 1) := by
      obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
      obtain ⟨X', rfl⟩ : ∃ X', X = X' + 1 := ⟨X - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      nlinarith
    rw [pm1_cons, List.prod_cons, List.prod_cons, pm1_cons]
    calc (q - 1) * pm1 qs * (X * Xs.prod) = ((q - 1) * X) * (pm1 qs * Xs.prod) := by ring
      _ ≤ (q * (X - 1)) * (qs.prod * pm1 Xs) := Nat.mul_le_mul key ih'
      _ = q * qs.prod * ((X - 1) * pm1 Xs) := by ring

theorem factor_hi {q X qm : ℕ} (hq : 2 ≤ q) (hqm : 1 ≤ qm) (hle : qm ≤ q) (hX : 1 ≤ X) :
    q * (X - 1) * (qm - 1) < (q - 1) * X * qm := by
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  obtain ⟨X', rfl⟩ : ∃ X', X = X' + 1 := ⟨X - 1, by omega⟩
  obtain ⟨m', rfl⟩ : ∃ m', qm = m' + 1 := ⟨qm - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have h1 : m' ≤ q' := by omega
  have h2 : 1 ≤ q' := by omega
  nlinarith [Nat.mul_le_mul_left X' h1, Nat.zero_le (q' * m')]

/-- `∏ q ∏ (X-1) (qm-1)^u ≤ ∏ (q-1) ∏ X qm^u`, strictly when there is an unknown prime. -/
theorem unk_ratio_hi {qm : ℕ} (hqm : 1 ≤ qm) {qs Xs : List ℕ} (hs : List.Forall₂ PX qs Xs) :
    (∀ q ∈ qs, 2 ≤ q ∧ qm ≤ q) →
      qs.prod * pm1 Xs * (qm - 1) ^ qs.length ≤ pm1 qs * Xs.prod * qm ^ qs.length ∧
      (qs ≠ [] → qs.prod * pm1 Xs * (qm - 1) ^ qs.length < pm1 qs * Xs.prod * qm ^ qs.length) := by
  induction hs with
  | nil => intro _; simp
  | @cons q X qs Xs hX hs ih =>
    intro h2
    obtain ⟨hq2, hqm'⟩ := h2 q List.mem_cons_self
    have h2' : ∀ q' ∈ qs, 2 ≤ q' ∧ qm ≤ q' := fun q' hq' => h2 q' (List.mem_cons_of_mem _ hq')
    obtain ⟨ih1, -⟩ := ih h2'
    have hX1 : 1 ≤ X := by
      obtain ⟨b, -, hb⟩ := hX
      rw [hb]
      exact Nat.one_le_pow _ _ (by omega)
    have hf := factor_hi hq2 hqm hqm' hX1
    have hP' : 0 < pm1 qs := one_le_pm1 qs (fun q' hq' => (h2' q' hq').1)
    have hXs : 0 < Xs.prod := one_le_prod Xs (px_one_le hs (fun q' hq' => by
      have := (h2' q' hq').1; omega))
    have hpos : 0 < pm1 qs * Xs.prod * qm ^ qs.length :=
      Nat.mul_pos (Nat.mul_pos hP' hXs) (pow_pos (by omega) _)
    have hL : (q :: qs).prod * pm1 (X :: Xs) * (qm - 1) ^ (q :: qs).length =
        (q * (X - 1) * (qm - 1)) * (qs.prod * pm1 Xs * (qm - 1) ^ qs.length) := by
      simp only [List.prod_cons, pm1_cons, List.length_cons, pow_succ]; ring
    have hR : pm1 (q :: qs) * (X :: Xs).prod * qm ^ (q :: qs).length =
        ((q - 1) * X * qm) * (pm1 qs * Xs.prod * qm ^ qs.length) := by
      simp only [List.prod_cons, pm1_cons, List.length_cons, pow_succ]; ring
    rw [hL, hR]
    refine ⟨Nat.mul_le_mul hf.le ih1, fun _ => ?_⟩
    calc (q * (X - 1) * (qm - 1)) * (qs.prod * pm1 Xs * (qm - 1) ^ qs.length)
        ≤ (q * (X - 1) * (qm - 1)) * (pm1 qs * Xs.prod * qm ^ qs.length) :=
          Nat.mul_le_mul_left _ ih1
      _ < ((q - 1) * X * qm) * (pm1 qs * Xs.prod * qm ^ qs.length) :=
          Nat.mul_lt_mul_of_pos_right hf hpos

/-- The known part is deficient: `Rk A ∏(x-1) < 2 Qk B ∏ x`. -/
theorem known_F2 {Rk Qk A B qm : ℕ} {qs xs Xs : List ℕ} (hRk : 0 < Rk) (hQk : 0 < Qk)
    (hunk : Unk qm qs Xs) (heq : REq Rk Qk A B qs xs Xs) :
    Rk * A * pm1 xs < 2 * Qk * B * xs.prod := by
  obtain ⟨-, hpr, hs⟩ := hunk
  have hq1 : ∀ q ∈ qs, 1 ≤ q := fun q hq => (hpr q hq).1.pos
  have hP : 0 < qs.prod := one_le_prod qs hq1
  have hP' : 0 < pm1 qs := one_le_pm1 qs (fun q hq => (hpr q hq).1.two_le)
  have hlo := unk_ratio_lo hs hq1
  unfold REq GEq at heq
  rw [pm1_append, List.prod_append] at heq
  by_contra hc
  push_neg at hc
  have h1 : 2 * Qk * B * xs.prod * (pm1 qs * Xs.prod) ≤ Rk * A * pm1 xs * (pm1 qs * Xs.prod) :=
    Nat.mul_le_mul_right _ hc
  have h2 : Rk * A * pm1 xs * (pm1 qs * Xs.prod) ≤ Rk * A * pm1 xs * (qs.prod * pm1 Xs) :=
    Nat.mul_le_mul_left _ hlo
  have h3 : 0 < Qk * pm1 qs * (Rk * qs.prod) :=
    Nat.mul_pos (Nat.mul_pos hQk hP') (Nat.mul_pos hRk hP)
  nlinarith [h1, h2, h3, heq]

/-- With `n ≥ N0`: `(2 N0 - 1) Q B X ≤ N0 R A Y`. -/
theorem f3 {R Q A B Xa Ya : ℕ} (heq : R * A * Ya + Q * R = 2 * Q * B * Xa)
    (hN0 : N0 * R ≤ B * Xa) : (2 * N0 - 1) * (Q * B * Xa) ≤ N0 * (R * A * Ya) := by
  have hc : 2 * N0 - 1 + 1 = 2 * N0 := by norm_num [N0]
  have e1 : N0 * (R * A * Ya + Q * R) = N0 * (2 * Q * B * Xa) := by rw [heq]
  have e2 : Q * (N0 * R) ≤ Q * (B * Xa) := Nat.mul_le_mul_left Q hN0
  have e3 : (2 * N0 - 1 + 1) * (Q * B * Xa) = 2 * N0 * (Q * B * Xa) := by rw [hc]
  nlinarith [e1, e2, e3]

/-- The unknown primes, all at least `qm`, cannot carry the abundancy far enough. -/
theorem deadU_lt {Rk Qk A B qm : ℕ} {qs xs Xs : List ℕ} (hRk : 0 < Rk)
    (hA : 0 < A) (hqm : 1 ≤ qm) (hne : qs ≠ []) (hunk : Unk qm qs Xs)
    (hx2 : ∀ x ∈ xs, 2 ≤ x) (hN0 : N0 * (Rk * qs.prod) ≤ B * (xs.prod * Xs.prod))
    (heq : REq Rk Qk A B qs xs Xs) :
    (2 * N0 - 1) * Qk * B * (qm - 1) ^ qs.length < Rk * A * qm ^ qs.length * N0 := by
  obtain ⟨-, hpr, hs⟩ := hunk
  have hY : 0 < pm1 xs := one_le_pm1 xs hx2
  have hYX : pm1 xs ≤ xs.prod := pm1_le_prod xs
  have hU := (unk_ratio_hi hqm hs (fun q hq => ⟨(hpr q hq).1.two_le, (hpr q hq).2⟩)).2 hne
  unfold REq GEq at heq
  rw [pm1_append, List.prod_append] at heq
  have hF3 := f3 heq hN0
  have hN0pos : 0 < N0 := by norm_num [N0]
  have hpos : 0 < N0 * Rk * A * pm1 xs :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hN0pos hRk) hA) hY
  by_contra hd
  push_neg at hd
  generalize 2 * N0 - 1 = c1 at hF3 hd
  generalize qs.length = n at hU hd
  have key : c1 * Qk * B * (qm - 1) ^ n * (xs.prod * (pm1 qs * Xs.prod)) <
      c1 * Qk * B * (qm - 1) ^ n * (xs.prod * (pm1 qs * Xs.prod)) :=
    calc c1 * Qk * B * (qm - 1) ^ n * (xs.prod * (pm1 qs * Xs.prod))
        = c1 * (Qk * pm1 qs * B * (xs.prod * Xs.prod)) * (qm - 1) ^ n := by ring
      _ ≤ N0 * (Rk * qs.prod * A * (pm1 xs * pm1 Xs)) * (qm - 1) ^ n :=
          Nat.mul_le_mul_right _ hF3
      _ = (N0 * Rk * A * pm1 xs) * (qs.prod * pm1 Xs * (qm - 1) ^ n) := by ring
      _ < (N0 * Rk * A * pm1 xs) * (pm1 qs * Xs.prod * qm ^ n) :=
          Nat.mul_lt_mul_of_pos_left hU hpos
      _ = (N0 * Rk * A * qm ^ n * (pm1 qs * Xs.prod)) * pm1 xs := by ring
      _ ≤ (N0 * Rk * A * qm ^ n * (pm1 qs * Xs.prod)) * xs.prod := Nat.mul_le_mul_left _ hYX
      _ = (Rk * A * qm ^ n * N0) * (xs.prod * (pm1 qs * Xs.prod)) := by ring
      _ ≤ (c1 * Qk * B * (qm - 1) ^ n) * (xs.prod * (pm1 qs * Xs.prod)) :=
          Nat.mul_le_mul_right _ hd
  exact lt_irrefl _ key

/-- The least free known power `y` satisfies `N y < k Rk A`. -/
theorem known_UW {Rk Qk A B N y : ℕ} {xs : List ℕ} (hN : N + 2 * Qk * B = Rk * A)
    (hF2 : Rk * A * pm1 xs < 2 * Qk * B * xs.prod) (hmin : ∀ x ∈ xs, y ≤ x)
    (h1 : ∀ x ∈ xs, 1 ≤ x) (hy : 1 ≤ y) : N * y < xs.length * (Rk * A) := by
  have hub := union_bound y xs hmin h1
  have h2 : Rk * A * pm1 xs * y < 2 * Qk * B * xs.prod * y := Nat.mul_lt_mul_of_pos_right hF2 hy
  have h3 : Rk * A * (y * xs.prod) ≤ Rk * A * (xs.length * xs.prod + y * pm1 xs) :=
    Nat.mul_le_mul_left _ hub
  have h4 : (N + 2 * Qk * B) * (y * xs.prod) = Rk * A * (y * xs.prod) := by rw [hN]
  have h5 : xs.prod * (N * y) < xs.prod * (xs.length * (Rk * A)) := by nlinarith [h2, h3, h4]
  exact Nat.lt_of_mul_lt_mul_left h5

/-- The largest possible last prime, from the deficiency bound at `q`. -/
theorem qmax_le {Rk Qk A B q : ℕ} (hq : 1 ≤ q)
    (h : (2 * N0 - 1) * Qk * B * (q - 1) < Rk * A * q * N0)
    (hlt : Rk * A * N0 < (2 * N0 - 1) * Qk * B) : q ≤ qmaxOf Rk Qk A B := by
  unfold qmaxOf
  have e : Rk * A * q * N0 = Rk * A * N0 * q := by ring
  rw [e] at h
  generalize (2 * N0 - 1) * Qk * B = M at h hlt ⊢
  generalize Rk * A * N0 = K at h hlt ⊢
  obtain ⟨d, rfl⟩ : ∃ d, M = K + d + 1 := ⟨M - K - 1, by omega⟩
  have e1 : K + d + 1 - 1 = K + d := by omega
  have e2 : K + d + 1 - K = d + 1 := by omega
  rw [e1, e2, Nat.le_div_iff_mul_le (by omega)]
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  rw [Nat.add_sub_cancel] at h
  nlinarith [h]

theorem hasDiv_not_prime {q : ℕ} : ∀ f d, hasDiv q f d = true → 2 ≤ d → ¬ q.Prime := by
  intro f
  induction f with
  | zero => intro d h; simp [hasDiv] at h
  | succ f ih =>
    intro d h hd hq
    simp only [hasDiv] at h
    by_cases h1 : q < d * d
    · rw [if_pos h1] at h; exact absurd h (by simp)
    · rw [if_neg h1] at h
      simp only [Bool.or_eq_true, beq_iff_eq] at h
      rcases h with h | h
      · rcases hq.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h) with h2 | h2
        · omega
        · subst h2; nlinarith
      · exact ih (d + 1) h (by omega) hq

def ROK : RJ → Prop
  | .node Rk Qk A B T u qm => 0 < Rk → 0 < Qk → 0 < A → 0 < B → 1 ≤ qm → LPos T →
      ∀ qs Xs xs, qs.length = u → Unk qm qs Xs → List.Forall₂ Adm T xs →
        N0 * (Rk * qs.prod) ≤ B * (xs.prod * Xs.prod) → ¬ REq Rk Qk A B qs xs Xs
  | .qloop Rk Qk A B T u q => 0 < Rk → 0 < Qk → 0 < A → 0 < B → 1 ≤ q → 1 ≤ u → LPos T →
      ∀ qs Xs xs, qs.length = u → Unk q qs Xs → List.Forall₂ Adm T xs →
        N0 * (Rk * qs.prod) ≤ B * (xs.prod * Xs.prod) → ¬ REq Rk Qk A B qs xs Xs
  | .scan Rk Qk A B u qm N k pre post => 0 < Rk → 0 < Qk → 0 < A → 0 < B → 1 ≤ qm →
      N + 2 * Qk * B = Rk * A → k = pre.length + post.length → LPos (pre ++ post) →
      ∀ qs Xs ys zs, qs.length = u → Unk qm qs Xs → List.Forall₂ Adm pre ys →
        List.Forall₂ Adm post zs → (∃ z ∈ zs, ∀ w ∈ ys ++ zs, z ≤ w) →
        N0 * (Rk * qs.prod) ≤ B * ((ys ++ zs).prod * Xs.prod) →
        ¬ REq Rk Qk A B qs (ys ++ zs) Xs
  | .expo Rk Qk A B rest u qm N k p L E => 0 < Rk → 0 < Qk → 0 < A → 0 < B → 1 ≤ qm →
      N + 2 * Qk * B = Rk * A → k = rest.length + 1 → LPos rest → 2 ≤ p →
      ∀ c a qs Xs ws y, E = p ^ (2 * c + 1) → y = p ^ (2 * a + 1) → c ≤ a → L ≤ y →
        qs.length = u → Unk qm qs Xs → List.Forall₂ Adm rest ws → (∀ w ∈ ws, y ≤ w) →
        N0 * (Rk * qs.prod) ≤ B * ((y :: ws).prod * Xs.prod) →
        ¬ REq Rk Qk A B qs (y :: ws) Xs

theorem rrun_sound : ∀ f j, rrun f j = true → ROK j := by
  intro f
  induction f with
  | zero => intro j h; simp [rrun] at h
  | succ f ih =>
    intro j h
    cases j with
    | node Rk Qk A B T u qm =>
      intro hRk hQk hA hB hqm hLT qs Xs xs hlen hunk hxs hN0 heq
      simp only [rrun] at h
      have hF2 := known_F2 hRk hQk hunk heq
      have hx2 := forall2_two_le hxs
      by_cases hdL : 2 * Qk * B * prodL T ≤ Rk * A * prodLm1 T
      · have hlb := forall2_lb hxs
        have h1 := prodLm1_le hlb
        have hPL := prodL_pos hLT
        have h2 : Rk * A * (xs.prod * prodLm1 T) ≤ Rk * A * (pm1 xs * prodL T) :=
          Nat.mul_le_mul_left _ h1
        have h3 : Rk * A * pm1 xs * prodL T < 2 * Qk * B * xs.prod * prodL T :=
          Nat.mul_lt_mul_of_pos_right hF2 hPL
        have h4 : 2 * Qk * B * prodL T * xs.prod ≤ Rk * A * prodLm1 T * xs.prod :=
          Nat.mul_le_mul_right _ hdL
        nlinarith [h2, h3, h4]
      rw [if_neg hdL] at h
      by_cases hu0 : u = 0
      · rw [if_pos hu0] at h; exact absurd h (by simp)
      rw [if_neg hu0] at h
      have hne : qs ≠ [] := by rintro rfl; simp at hlen; omega
      have hdU := deadU_lt hRk hA hqm hne hunk hx2 hN0 heq
      rw [hlen] at hdU
      rw [if_neg (not_le.mpr hdU)] at h
      by_cases hS : 2 * Qk * B ≤ Rk * A
      · rw [if_pos hS] at h
        have hxne : xs ≠ [] := by rintro rfl; simp at hF2; omega
        obtain ⟨z, hz, hmin⟩ := exists_min hxne
        exact ih _ h hRk hQk hA hB hqm (Nat.sub_add_cancel hS) (by simp) (by simpa using hLT)
          qs Xs [] xs hlen hunk .nil hxs ⟨z, hz, by simpa using hmin⟩ (by simpa using hN0)
          (by simpa using heq)
      rw [if_neg hS] at h
      by_cases hu1 : u = 1
      · rw [if_pos hu1] at h
        by_cases hc : Rk * A * N0 < (2 * N0 - 1) * Qk * B
        · rw [if_pos hc] at h
          subst hu1
          obtain ⟨hsort, hpr, hs⟩ := hunk
          cases hs with
          | nil => simp at hlen
          | @cons q1 X1 qs' Xs' hX1 hs' =>
            have hqs' : qs' = [] := by simpa using hlen
            subst hqs'
            cases hs'
            have hq1 := hpr q1 List.mem_cons_self
            have hunk1 : Unk q1 [q1] [X1] :=
              ⟨List.pairwise_singleton _ _, fun q hq => by
                rw [List.mem_singleton] at hq; subst hq; exact ⟨hq1.1, le_rfl⟩, .cons hX1 .nil⟩
            have hdU1 := deadU_lt hRk hA hq1.1.pos (by simp) hunk1 hx2 hN0 heq
            simp only [List.length_singleton, pow_one] at hdU1
            have hqb := qmax_le hq1.1.pos hdU1 hc
            obtain ⟨b, hb, hX1e⟩ := hX1
            subst hX1e
            have hadm : Adm (q1, max (q1 ^ 3) 0) (q1 ^ (2 * b + 1)) :=
              ⟨hq1.1.two_le, max_le (Nat.pow_le_pow_right hq1.1.pos (by omega)) (Nat.zero_le _),
                b, hb, rfl⟩
            have heq1 : IEq Rk Qk A B q1 xs (q1 ^ (2 * b + 1)) := by
              have e1 : [q1].prod = q1 := by simp
              have e2 : pm1 [q1] = q1 - 1 := by simp
              unfold REq at heq
              rw [e1, e2] at heq
              exact heq
            exact irun_sound _ _ h hQk hRk hqm q1 xs _ hq1.2 hqb hq1.1.two_le hxs hadm heq1
        · rw [if_neg hc] at h; exact absurd h (by simp)
      · rw [if_neg hu1] at h
        exact ih _ h hRk hQk hA hB hqm (by omega) hLT qs Xs xs hlen hunk hxs hN0 heq
    | qloop Rk Qk A B T u q =>
      intro hRk hQk hA hB hq hu hLT qs Xs xs hlen hunk hxs hN0 heq
      simp only [rrun] at h
      have hx2 := forall2_two_le hxs
      have hne : qs ≠ [] := by rintro rfl; simp at hlen; omega
      have hdU := deadU_lt hRk hA hq hne hunk hx2 hN0 heq
      rw [hlen] at hdU
      rw [if_pos hdU, Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      obtain ⟨hsort, hpr, hs⟩ := hunk
      cases hs with
      | nil => exact hne rfl
      | @cons q1 X1 qs' Xs' hX1 hs' =>
        rw [List.pairwise_cons] at hsort
        obtain ⟨hlt1, hsort'⟩ := hsort
        have hq1 := hpr q1 List.mem_cons_self
        rcases Nat.eq_or_lt_of_le hq1.2 with he | hlt
        · subst he
          rw [Bool.or_eq_true] at h1
          rcases h1 with h1 | h1
          · exact hasDiv_not_prime _ _ h1 le_rfl hq1.1
          · obtain ⟨b, hb, hX1e⟩ := hX1
            subst hX1e
            have hq2 := hq1.1.two_le
            have hadm : Adm (q, q ^ 3) (q ^ (2 * b + 1)) :=
              ⟨hq2, Nat.pow_le_pow_right (by omega) (by omega), b, hb, rfl⟩
            refine ih _ h1 (Nat.mul_pos hRk (by omega)) (Nat.mul_pos hQk (by omega)) hA hB
              (by omega) ?_ qs' Xs' (xs ++ [q ^ (2 * b + 1)]) ?_
              ⟨hsort', fun q' hq' => ⟨(hpr q' (List.mem_cons_of_mem _ hq')).1, hlt1 q' hq'⟩, hs'⟩
              (forall2_append hxs (.cons hadm .nil)) ?_ (req_step heq)
            · intro e he
              rcases List.mem_append.mp he with he | he
              · exact hLT e he
              · rw [List.mem_singleton] at he
                subst he
                exact Nat.one_le_pow _ _ (by omega)
            · simp at hlen; omega
            · have e1 : (xs ++ [q ^ (2 * b + 1)]).prod * Xs'.prod =
                  xs.prod * (q ^ (2 * b + 1) :: Xs').prod := by
                simp only [List.prod_append, List.prod_cons, List.prod_nil]; ring
              have e2 : Rk * q * qs'.prod = Rk * (q :: qs').prod := by
                rw [List.prod_cons]; ring
              rw [e1, e2]
              exact hN0
        · refine ih _ h2 hRk hQk hA hB (by omega) hu hLT (q1 :: qs') (X1 :: Xs') xs hlen
            ⟨List.pairwise_cons.mpr ⟨hlt1, hsort'⟩, fun q' hq' => ?_, .cons hX1 hs'⟩ hxs hN0 heq
          rcases List.mem_cons.mp hq' with rfl | hq'
          · exact ⟨hq1.1, hlt⟩
          · exact ⟨(hpr q' (List.mem_cons_of_mem _ hq')).1, by have := hlt1 q' hq'; omega⟩
    | scan Rk Qk A B u qm N k pre post =>
      intro hRk hQk hA hB hqm hN hk hLP qs Xs ys zs hlen hunk hys hzs hmin hN0 heq
      cases post with
      | nil =>
        cases hzs
        obtain ⟨z, hz, -⟩ := hmin
        simp at hz
      | cons e post' =>
        simp only [rrun, Bool.and_eq_true] at h
        obtain ⟨h1, h2⟩ := h
        cases hzs with
        | @cons _ z0 _ zs' hz0 hzs' =>
          obtain ⟨z, hz, hzmin⟩ := hmin
          by_cases hm : ∀ w ∈ ys ++ z0 :: zs', z0 ≤ w
          · obtain ⟨hp, hL, a, ha, hz0e⟩ := hz0
            have hws : List.Forall₂ Adm (pre ++ post') (ys ++ zs') := forall2_append hys hzs'
            have hperm : (ys ++ z0 :: zs').Perm (z0 :: (ys ++ zs')) := List.perm_middle
            refine ih _ h1 hRk hQk hA hB hqm hN ?_ ?_ hp 1 a qs Xs (ys ++ zs') z0 rfl hz0e ha hL
              hlen hunk hws ?_ ?_ (req_perm hperm heq)
            · simp only [hk, List.length_append, List.length_cons]; omega
            · intro e' he'
              apply hLP e'
              simp only [List.mem_append, List.mem_cons] at he' ⊢
              tauto
            · intro w hw
              apply hm w
              simp only [List.mem_append, List.mem_cons] at hw ⊢
              tauto
            · rw [← hperm.prod_eq]
              exact hN0
          · have hz' : z ∈ zs' := by
              rcases List.mem_cons.mp hz with rfl | hz
              · exact absurd hzmin hm
              · exact hz
            refine ih _ h2 hRk hQk hA hB hqm hN ?_ ?_ qs Xs (ys ++ [z0]) zs' hlen hunk
              (forall2_append hys (.cons hz0 .nil)) hzs'
              ⟨z, hz', fun w hw => hzmin w (by simpa using hw)⟩ (by simpa using hN0)
              (by simpa using heq)
            · simp only [hk, List.length_append, List.length_cons, List.length_nil]; omega
            · simpa using hLP
    | expo Rk Qk A B rest u qm N k p L E =>
      intro hRk hQk hA hB hqm hN hk hLP hp c a qs Xs ws y hE hy hca hL hlen hunk hws hmin
        hN0 heq
      simp only [rrun] at h
      have hy1 : 1 ≤ y := by rw [hy]; exact Nat.one_le_pow _ _ (by omega)
      have hF2 := known_F2 hRk hQk hunk heq
      have hall : ∀ x ∈ y :: ws, 1 ≤ x := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hy1
        · exact forall2_one_le (forall2_lb hws) x hx
      have hmin' : ∀ x ∈ y :: ws, y ≤ x := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact le_rfl
        · exact hmin x hx
      have hUW := known_UW hN hF2 hmin' hall hy1
      have hlen' : (y :: ws).length = k := by simp [hk, hws.length_eq]
      rw [hlen'] at hUW
      have hEle : E ≤ y := by rw [hE, hy]; exact Nat.pow_le_pow_right (by omega) (by omega)
      have hEup : N * E < k * (Rk * A) := lt_of_le_of_lt (Nat.mul_le_mul_left N hEle) hUW
      rw [if_pos hEup, Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      rcases Nat.lt_or_ge c a with hlt | hge
      · exact ih _ h2 hRk hQk hA hB hqm hN hk hLP hp (c + 1) a qs Xs ws y (by rw [hE]; ring) hy
          hlt hL hlen hunk hws hmin hN0 heq
      · have hEy : E = y := by rw [hE, hy, le_antisymm hca hge]
        rw [hEy, if_pos hL] at h1
        have hy2 : 2 ≤ y := by
          rw [hy]
          calc 2 ≤ p := hp
            _ = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ (2 * a + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        refine ih _ h1 hRk hQk (Nat.mul_pos hA (by omega)) (Nat.mul_pos hB (by omega)) hqm
          (lpos_bump hy1 rest) qs Xs ws hlen hunk (forall2_bump hws hmin) ?_ (req_fix heq)
        have e : B * ((y :: ws).prod * Xs.prod) = B * y * (ws.prod * Xs.prod) := by
          rw [List.prod_cons]; ring
        rw [← e]
        exact hN0

/-! ### The whole search -/

set_option maxRecDepth 100000 in
/-- The kernel runs the whole search. -/
theorem root_ok : rrun 100000 (.node 1 1 1 1 [] 5 3) = true := by decide +kernel

/-- No five increasing odd primes `qᵢ` with powers `Xᵢ = qᵢ^(2bᵢ+1)`, `bᵢ ≥ 1`, and
`∏ X ≥ N0 ∏ q`, satisfy `∏ q ∏ (X-1) + ∏ (q-1) ∏ q = 2 ∏ (q-1) ∏ X`. -/
theorem no_five (qs Xs : List ℕ) (hlen : qs.length = 5) (hunk : Unk 3 qs Xs)
    (hN0 : N0 * qs.prod ≤ Xs.prod) (heq : GEq qs.prod (pm1 qs) 1 1 Xs) : False := by
  refine rrun_sound _ _ root_ok one_pos one_pos one_pos one_pos (by norm_num) (by simp [LPos])
    qs Xs [] hlen hunk .nil (by simpa using hN0) ?_
  unfold REq
  simpa using heq

/-! ### Five odd primes -/

/-- `1 + q + ⋯ + q^(n-1)` in closed form. -/
def gs (q n : ℕ) : ℕ := (q ^ n - 1) / (q - 1)

theorem gs_eq {q : ℕ} (hq : 2 ≤ q) (n : ℕ) : gs q n = ∑ i ∈ Finset.range n, q ^ i :=
  (Nat.geomSum_eq hq n).symm

theorem gs_mul {q : ℕ} (hq : 2 ≤ q) (n : ℕ) : (q - 1) * gs q n + 1 = q ^ n := by
  rw [gs_eq hq]
  have := geom_sum_mul_add (q - 1) n
  rw [Nat.sub_add_cancel (by omega : 1 ≤ q)] at this
  rw [← this]
  ring

theorem pw5 {a b c d e : ℕ} (h1 : a < b) (h2 : b < c) (h3 : c < d) (h4 : d < e) :
    List.Pairwise (· < ·) [a, b, c, d, e] := by
  refine .cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ .nil)))) <;> intro x hx <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx <;> show _ < _ <;> omega

theorem core5 (p0 p1 p2 p3 p4 e0 e1 e2 e3 e4 : ℕ)
    (hp0 : p0.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (h01 : p0 < p1) (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (ho0 : p0 % 2 = 1) (ho1 : p1 % 2 = 1) (ho2 : p2 % 2 = 1) (ho3 : p3 % 2 = 1)
    (ho4 : p4 % 2 = 1)
    (he0 : 1 ≤ e0) (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (h : 1 + gs p0 (2 * e0 + 1) * gs p1 (2 * e1 + 1) * gs p2 (2 * e2 + 1) *
        gs p3 (2 * e3 + 1) * gs p4 (2 * e4 + 1) =
      2 * (p0 ^ (2 * e0) * p1 ^ (2 * e1) * p2 ^ (2 * e2) * p3 ^ (2 * e3) * p4 ^ (2 * e4))) :
    False := by
  have q0 : 3 ≤ p0 := by have := hp0.two_le; omega
  have q1 : 5 ≤ p1 := by omega
  have q2 : 7 ≤ p2 := by omega
  have q3 : 9 ≤ p3 := by omega
  have q4 : 11 ≤ p4 := by omega
  have g0 := gs_mul hp0.two_le (2 * e0 + 1)
  have g1 := gs_mul hp1.two_le (2 * e1 + 1)
  have g2 := gs_mul hp2.two_le (2 * e2 + 1)
  have g3 := gs_mul hp3.two_le (2 * e3 + 1)
  have g4 := gs_mul hp4.two_le (2 * e4 + 1)
  have hP : 3 * 5 * 7 * 9 * 11 ≤ p0 * p1 * p2 * p3 * p4 :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul q0 q1) q2) q3) q4
  have hsq : ∀ p e : ℕ, 1 ≤ e → 1 ≤ p → p ^ 2 ≤ p ^ (2 * e) :=
    fun p e he hp => Nat.pow_le_pow_right hp (by omega)
  have hn : (p0 * p1 * p2 * p3 * p4) ^ 2 ≤
      p0 ^ (2 * e0) * p1 ^ (2 * e1) * p2 ^ (2 * e2) * p3 ^ (2 * e3) * p4 ^ (2 * e4) := by
    rw [mul_pow, mul_pow, mul_pow, mul_pow]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (hsq p0 e0 he0 (by omega)) (hsq p1 e1 he1 (by omega))) (hsq p2 e2 he2 (by omega)))
      (hsq p3 e3 he3 (by omega))) (hsq p4 e4 he4 (by omega))
  have hN0 : N0 ≤
      p0 ^ (2 * e0) * p1 ^ (2 * e1) * p2 ^ (2 * e2) * p3 ^ (2 * e3) * p4 ^ (2 * e4) := by
    have h5 := Nat.pow_le_pow_left hP 2
    have e : N0 = (3 * 5 * 7 * 9 * 11) ^ 2 := by norm_num [N0]
    rw [e]
    exact le_trans h5 hn
  apply no_five [p0, p1, p2, p3, p4] [p0 ^ (2 * e0 + 1), p1 ^ (2 * e1 + 1), p2 ^ (2 * e2 + 1),
    p3 ^ (2 * e3 + 1), p4 ^ (2 * e4 + 1)] rfl
  · refine ⟨pw5 h01 h12 h23 h34, ?_, ?_⟩
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with hq | hq | hq | hq | hq <;> subst hq
      · exact ⟨hp0, q0⟩
      · exact ⟨hp1, by omega⟩
      · exact ⟨hp2, by omega⟩
      · exact ⟨hp3, by omega⟩
      · exact ⟨hp4, by omega⟩
    · exact .cons ⟨e0, he0, rfl⟩ (.cons ⟨e1, he1, rfl⟩ (.cons ⟨e2, he2, rfl⟩
        (.cons ⟨e3, he3, rfl⟩ (.cons ⟨e4, he4, rfl⟩ .nil))))
  · simp only [List.prod_cons, List.prod_nil, mul_one]
    have h6 := Nat.mul_le_mul_left (p0 * (p1 * (p2 * (p3 * p4)))) hN0
    calc N0 * (p0 * (p1 * (p2 * (p3 * p4)))) = (p0 * (p1 * (p2 * (p3 * p4)))) * N0 := by ring
      _ ≤ (p0 * (p1 * (p2 * (p3 * p4)))) * (p0 ^ (2 * e0) * p1 ^ (2 * e1) * p2 ^ (2 * e2) *
          p3 ^ (2 * e3) * p4 ^ (2 * e4)) := h6
      _ = _ := by ring
  · unfold GEq
    simp only [List.prod_cons, List.prod_nil, mul_one, pm1_cons, pm1_nil]
    rw [(Nat.eq_sub_of_add_eq g0).symm, (Nat.eq_sub_of_add_eq g1).symm,
      (Nat.eq_sub_of_add_eq g2).symm, (Nat.eq_sub_of_add_eq g3).symm,
      (Nat.eq_sub_of_add_eq g4).symm]
    have key : gs p0 (2 * e0 + 1) * gs p1 (2 * e1 + 1) * gs p2 (2 * e2 + 1) *
        gs p3 (2 * e3 + 1) * gs p4 (2 * e4 + 1) + 1 =
        2 * (p0 ^ (2 * e0) * p1 ^ (2 * e1) * p2 ^ (2 * e2) * p3 ^ (2 * e3) * p4 ^ (2 * e4)) := by
      linarith
    calc _ = ((p0 - 1) * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1)) *
          (p0 * p1 * p2 * p3 * p4) *
          (gs p0 (2 * e0 + 1) * gs p1 (2 * e1 + 1) * gs p2 (2 * e2 + 1) *
            gs p3 (2 * e3 + 1) * gs p4 (2 * e4 + 1) + 1) := by ring
      _ = ((p0 - 1) * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1)) *
          (p0 * p1 * p2 * p3 * p4) *
          (2 * (p0 ^ (2 * e0) * p1 ^ (2 * e1) * p2 ^ (2 * e2) * p3 ^ (2 * e3) *
            p4 ^ (2 * e4))) := by rw [key]
      _ = _ := by ring

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- No odd almost perfect square has exactly five distinct prime factors. -/
theorem not_card_five : ∀ k : ℕ, Odd k → IsSquare k → k.primeFactors.card = 5 →
    1 + σ 1 k = 2 * k → False := by
  intro k hk hsq hc h
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk
  obtain ⟨m, rfl⟩ := hsq
  have hm0 : m ≠ 0 := by rintro rfl; simp at hk0
  have hmm0 : m * m ≠ 0 := mul_ne_zero hm0 hm0
  set s := (m * m).primeFactors with hs
  set f := s.orderEmbOfFin hc with hf
  have hprod : ∀ g : ℕ → ℕ, ∏ p ∈ s, g p = g (f 0) * g (f 1) * g (f 2) * g (f 3) * g (f 4) := by
    intro g
    conv_lhs => rw [← s.map_orderEmbOfFin_univ hc, Finset.prod_map]
    rw [Fin.prod_univ_five]
    rfl
  have hfac : ∀ p, (m * m).factorization p = 2 * m.factorization p := by
    intro p; rw [Nat.factorization_mul hm0 hm0]; simp [two_mul]
  have info : ∀ i, (f i).Prime ∧ f i % 2 = 1 ∧ 1 ≤ m.factorization (f i) := by
    intro i
    have hp : f i ∈ s := s.orderEmbOfFin_mem hc i
    have hpp := Nat.prime_of_mem_primeFactors hp
    refine ⟨hpp, Nat.odd_iff.1 (hk.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)), ?_⟩
    have hp' : f i ∈ m.primeFactors := by
      rw [hs, Nat.primeFactors_mul hm0 hm0, Finset.union_self] at hp; exact hp
    exact hpp.factorization_pos_of_dvd hm0 (Nat.dvd_of_mem_primeFactors hp')
  have hdec : m * m = ∏ p ∈ s, p ^ ((m * m).factorization p) := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hmm0]
    rw [Finsupp.prod, Nat.support_factorization]
  have hsig : σ 1 (m * m) = ∏ p ∈ s, σ 1 (p ^ ((m * m).factorization p)) := by
    rw [IsMultiplicative.multiplicative_factorization (σ 1) isMultiplicative_sigma hmm0,
      Finsupp.prod, Nat.support_factorization]
  rw [hprod] at hdec hsig
  simp only [hfac] at hdec hsig
  have g : ∀ i, σ 1 (f i ^ (2 * m.factorization (f i))) =
      gs (f i) (2 * m.factorization (f i) + 1) := by
    intro i
    rw [sigma_one_apply_prime_pow (info i).1, gs_eq (info i).1.two_le]
  rw [g, g, g, g, g] at hsig
  have h3 := h
  rw [hsig] at h3
  conv_rhs at h3 => rw [hdec]
  exact core5 (f 0) (f 1) (f 2) (f 3) (f 4) _ _ _ _ _ (info 0).1 (info 1).1 (info 2).1
    (info 3).1 (info 4).1 (f.strictMono (by decide)) (f.strictMono (by decide))
    (f.strictMono (by decide)) (f.strictMono (by decide)) (info 0).2.1 (info 1).2.1
    (info 2).2.1 (info 3).2.1 (info 4).2.1 (info 0).2.2 (info 1).2.2 (info 2).2.2 (info 3).2.2
    (info 4).2.2 h3

/-- The step, for `k = b²`. -/
theorem step_H1 : ∀ b : ℕ, Odd b → 1 < b → b.primeFactors.card = 5 →
    1 + σ 1 (b ^ 2) ≠ 2 * b ^ 2 := by
  intro b hb _ hc h
  refine not_card_five (b ^ 2) hb.pow ⟨b, sq b⟩ ?_ h
  rw [Nat.primeFactors_pow b (by norm_num)]
  exact hc

end AAP5

theorem OMA.solution : OMA.R_OeisA215926_conjecture_1_R1_H1_R1_H2_R3.H1 := AAP5.step_H1
