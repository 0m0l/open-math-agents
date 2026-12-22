import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
For exponents at least 256, interval bounds for the product of `(p + 1) / p`
eliminate all possible sets extending the required primes and the forced prime 13.
An odd prime other than 3 that divides a new successor must already be known and
divide no previously included successor. The factorization at 3 bounds the
remaining powers of 3.

The window search and its soundness lemmas are adapted from
`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H3.R1.H2`
(@PastaPastaPasta), following @Saevarl's PR #58439.
-/

namespace OMA.Erdos1052Odd383

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B two_pow_of_no_odd_prime prime_dvd_prime_pow)

-- Section 1. The checks, as functions that the kernel evaluates. They are written with the kernel's own
-- arithmetic on numerals (`Nat.mul`, `Nat.beq`, ...) and avoid `Nat.log2`.

/-- The product of the odd primes up to 47. -/
def PRIM : ℕ := 307444891294245705

/-- `powMod v f b e` is `b ^ e % v` when `e < 256 ^ f` (eight bits of the exponent at a time). -/
def powMod (v : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => Nat.mod 1 v
  | Nat.succ f, b, e => Nat.mod (Nat.mul (Nat.pow (powMod v f b (Nat.div e 256)) 256) (Nat.pow b (Nat.mod e 256))) v

/-- A certificate that `v` is not prime: a prime factor up to 47 (for `v > 47`), or the failure of Fermat's test
to the base 3. -/
def comp (fu v : ℕ) : Bool :=
  or (and (Nat.blt 47 v) (not (Nat.beq (Nat.gcd v PRIM) 1)))
    (and (Nat.blt 3 v) (not (Nat.beq (powMod v fu 3 (Nat.sub v 1)) 1)))

/-- Membership in a list of numbers. -/
def memB (v : ℕ) : List ℕ → Bool
  | [] => false
  | x :: t => or (Nat.beq v x) (memB v t)

/-- From the power of two `pw` that brings `w` into `(N, 2 * N]`, the one for `cw = c * w`, where `pc` is the power
of two with `pc ≤ c < 2 * pc`. -/
def stepP (N cw pc pw : ℕ) : ℕ :=
  cond (Nat.ble (Nat.mul (Nat.div pw pc) cw) (Nat.mul 2 N)) (Nat.div pw pc) (Nat.div (Nat.div pw pc) 2)

/-- The candidates `2 ^ i * (w * d) - 1` of the window `(N, 2 * N)`, for the products `d` of the first components
of a sublist; `pw` is the power of two for `w`. -/
def gen (N : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → List ℕ → List ℕ
  | [], w, pw, acc =>
    cond (and (Nat.blt N (Nat.mul pw w)) (Nat.blt (Nat.mul pw w) (Nat.mul 2 N))) (Nat.sub (Nat.mul pw w) 1 :: acc) acc
  | e :: t, w, pw, acc =>
    cond (Nat.ble (Nat.mul e.1 w) N)
      (gen N t (Nat.mul e.1 w) (stepP N (Nat.mul e.1 w) e.2 pw) (gen N t w pw acc))
      (gen N t w pw acc)

/-- The same for `w`, `3 * w`, `3 ^ 2 * w`, ... as long as the ledger allows the power of `3`. -/
def genZ (N : ℕ) (OQ : List (ℕ × ℕ)) (S : ℕ) : ℕ → ℕ → ℕ → List ℕ → List ℕ
  | 0, _, _, acc => acc
  | Nat.succ k, w, pw, acc =>
    cond (and (Nat.ble w N) (not (Nat.beq (Nat.mod (Nat.mul w S) (Nat.pow 3 7)) 0)))
      (genZ N OQ S k (Nat.mul 3 w) (stepP N (Nat.mul 3 w) 2 pw) (gen N OQ w pw acc))
      acc

/-- The numbers known not to be simple primes: 3, 17 and the excluded primes of this part. -/
def BADL : List ℕ := [3, 17, 37, 751, 151]

def isBad (v : ℕ) : Bool := memB v BADL

/-- A candidate that needs no attention: certainly not prime, known not to be a simple prime, or one of the listed
members. -/
def dead (fu : ℕ) (F : List ℕ) (v : ℕ) : Bool := or (comp fu v) (or (isBad v) (memB v F))

/-- The first member of the list that is not dead, with the members after it. -/
def firstLive (fu : ℕ) (F : List ℕ) : List ℕ → Option (ℕ × List ℕ)
  | [] => none
  | v :: r => cond (dead fu F v) (firstLive fu F r) (some (v, r))

/-- The open members that do not divide `y1`. -/
def keepO (y1 : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | e :: t => cond (Nat.beq (Nat.mod y1 e.1) 0) (keepO y1 t) (e :: keepO y1 t)

/-- The primes known to divide no `p + 1`. -/
def isClosed (y : ℕ) : Bool := Nat.beq y 547

/-- The new member `y` of the window of `N` joins the open members, with its power of two, unless it is closed. -/
def consO (y PN : ℕ) (OQ : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  cond (isClosed y) OQ ((y, cond (Nat.ble (Nat.mul 2 PN) y) (Nat.mul 2 PN) PN) :: OQ)

/-- The candidates that remain possible once `y` is a member: not `y`, sharing no member with `y + 1` (`D` is
`gcd (y + 1) Pi`), and within the ledger. -/
def keepR (y D S2 : ℕ) : List ℕ → List ℕ
  | [] => []
  | v :: t =>
    cond (and (not (Nat.beq v y)) (and (Nat.beq (Nat.gcd (Nat.succ v) D) 1)
        (not (Nat.beq (Nat.mod (Nat.mul (Nat.succ v) S2) (Nat.pow 3 7)) 0))))
      (v :: keepR y D S2 t) (keepR y D S2 t)

/-- The members that are at least `N`. -/
def keepGe (N : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: t => cond (Nat.ble N x) (x :: keepGe N t) (keepGe N t)

/-- The weight of the known members alone is already too large. -/
def upOkA (Pi S : ℕ) : Bool := Nat.ble (Nat.mul (Nat.mul 2 2187) Pi) (Nat.mul 2188 S)

/-- `ledgerGo S k r`: the first `t ≥ r` with `3 ^ 7` dividing `3 ^ (t + 1) * S`, at most `r + k`. -/
def ledgerGo (S : ℕ) : ℕ → ℕ → ℕ
  | 0, r => r
  | Nat.succ k, r =>
    cond (Nat.beq (Nat.mod (Nat.mul (Nat.pow 3 (Nat.succ r)) S) (Nat.pow 3 7)) 0) r (ledgerGo S k (Nat.succ r))

/-- How many more simple primes `q` can have `3 ∣ q + 1`. -/
def ledgerLeftA (S : ℕ) : ℕ := ledgerGo S 6 0

/-- The weight of the known members together with everything that can still come above `N` is too small. -/
def lowOkA (OQ : List (ℕ × ℕ)) (S Pi N : ℕ) : Bool :=
  and (Nat.ble 5 N)
    (Nat.blt (Nat.mul (Nat.mul (Nat.mul (Nat.add (Nat.pow 2 256) 1) 2188) S)
        (Nat.pow (Nat.succ N) (Nat.succ (Nat.add (List.length OQ) (ledgerLeftA S)))))
      (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul 2 (Nat.pow 2 256)) 2187) Pi)
        (Nat.pow (Nat.sub N 1) (Nat.add (List.length OQ) (ledgerLeftA S)))) (Nat.sub N 3)))

/-- The next window starts at `2 * N - 1`. -/
def advN (N : ℕ) : ℕ := Nat.sub (Nat.mul 2 N) 1
/-- The power of two of the next window. -/
def advP (PN N' : ℕ) : ℕ := cond (Nat.ble (Nat.mul 2 PN) N') (Nat.mul 2 PN) PN
/-- The number of steps of the Fermat test in the next window. -/
def advFu (fu N' : ℕ) : ℕ := cond (Nat.ble (Nat.mul 2 N') (Nat.pow 256 fu)) fu (Nat.succ fu)

/-- Equality of lists of numbers. -/
def eqL : List ℕ → List ℕ → Bool
  | [], [] => true
  | a :: s, b :: t => and (Nat.beq a b) (eqL s t)
  | _, _ => false

/-- Equality of lists of pairs of numbers. -/
def eqP : List (ℕ × ℕ) → List (ℕ × ℕ) → Bool
  | [], [] => true
  | a :: s, b :: t => and (Nat.beq a.1 b.1) (and (Nat.beq a.2 b.2) (eqP s t))
  | _, _ => false

/-- Is the state at the start of a window one of the listed states (proved by another evaluation)? -/
def isHole : List (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ)) → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List (ℕ × ℕ) → Bool
  | [], _, _, _, _, _, _, _ => false
  | h :: t, Pi, N, S, PN, fu, F, OQ =>
    or (and (Nat.beq h.1 Pi) (and (Nat.beq h.2.1 N) (and (Nat.beq h.2.2.1 S) (and (Nat.beq h.2.2.2.1 PN)
        (and (Nat.beq h.2.2.2.2.1 fu) (and (eqL h.2.2.2.2.2.1 F) (eqP h.2.2.2.2.2.2 OQ)))))))
      (isHole t Pi N S PN fu F OQ)

/-- The search with fuel. A step is a contradiction of one of the two kinds; or a split on the first live candidate
`y` of the window (with `y` as a member, or without it); or, when no candidate is left, the next window, which is
either a listed state or searched in turn. -/
def search (holes : List (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ))) :
    ℕ → ℕ → ℕ → ℕ → List ℕ → List (ℕ × ℕ) → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, _, _, _, _, _ => false
  | Nat.succ f, N, PN, fu, F, OQ, S, Pi, l =>
    or (upOkA Pi S) (or (lowOkA OQ S Pi N)
      (match firstLive fu F l with
      | none =>
        or (isHole holes Pi (advN N) S (advP PN (advN N)) (advFu fu (advN N)) (keepGe (advN N) F) OQ)
          (search holes f (advN N) (advP PN (advN N)) (advFu fu (advN N)) (keepGe (advN N) F) OQ S Pi
            (genZ (advN N) OQ S 7 1 (Nat.mul 2 (advP PN (advN N))) []))
      | some (y, r) =>
        and (search holes f N PN fu F (consO y PN (keepO (Nat.succ y) OQ)) (Nat.mul (Nat.succ y) S) (Nat.mul y Pi)
            (keepR y (Nat.gcd (Nat.succ y) Pi) (Nat.mul (Nat.succ y) S) r))
          (search holes f N PN fu F OQ S Pi r)))

-- Section 2. The same functions in the usual notation (all by unfolding).

theorem powMod_zero (v b e : ℕ) : powMod v 0 b e = 1 % v := rfl
theorem powMod_succ (v f b e : ℕ) :
    powMod v (f + 1) b e = (powMod v f b (e / 256)) ^ 256 * b ^ (e % 256) % v := rfl
theorem comp_eq (fu v : ℕ) : comp fu v =
    ((Nat.blt 47 v && !(Nat.beq (Nat.gcd v PRIM) 1)) || (Nat.blt 3 v && !(Nat.beq (powMod v fu 3 (v - 1)) 1))) := rfl
theorem memB_cons (v x : ℕ) (t : List ℕ) : memB v (x :: t) = (Nat.beq v x || memB v t) := rfl
theorem stepP_eq (N cw pc pw : ℕ) :
    stepP N cw pc pw = cond (Nat.ble (pw / pc * cw) (2 * N)) (pw / pc) (pw / pc / 2) := rfl
theorem gen_nil (N w pw : ℕ) (acc : List ℕ) : gen N [] w pw acc =
    cond (Nat.blt N (pw * w) && Nat.blt (pw * w) (2 * N)) ((pw * w - 1) :: acc) acc := rfl
theorem gen_cons (N : ℕ) (e : ℕ × ℕ) (t : List (ℕ × ℕ)) (w pw : ℕ) (acc : List ℕ) : gen N (e :: t) w pw acc =
    cond (Nat.ble (e.1 * w) N) (gen N t (e.1 * w) (stepP N (e.1 * w) e.2 pw) (gen N t w pw acc))
      (gen N t w pw acc) := rfl
theorem genZ_zero (N : ℕ) (OQ : List (ℕ × ℕ)) (S w pw : ℕ) (acc : List ℕ) : genZ N OQ S 0 w pw acc = acc := rfl
theorem genZ_succ (N : ℕ) (OQ : List (ℕ × ℕ)) (S k w pw : ℕ) (acc : List ℕ) : genZ N OQ S (k + 1) w pw acc =
    cond (Nat.ble w N && !(Nat.beq (w * S % 3 ^ 7) 0))
      (genZ N OQ S k (3 * w) (stepP N (3 * w) 2 pw) (gen N OQ w pw acc)) acc := rfl
theorem dead_eq (fu : ℕ) (F : List ℕ) (v : ℕ) : dead fu F v = (comp fu v || (isBad v || memB v F)) := rfl
theorem firstLive_cons (fu : ℕ) (F : List ℕ) (v : ℕ) (r : List ℕ) :
    firstLive fu F (v :: r) = cond (dead fu F v) (firstLive fu F r) (some (v, r)) := rfl
theorem keepO_cons (y1 : ℕ) (e : ℕ × ℕ) (t : List (ℕ × ℕ)) :
    keepO y1 (e :: t) = cond (Nat.beq (y1 % e.1) 0) (keepO y1 t) (e :: keepO y1 t) := rfl
theorem consO_eq (y PN : ℕ) (OQ : List (ℕ × ℕ)) :
    consO y PN OQ = cond (isClosed y) OQ ((y, cond (Nat.ble (2 * PN) y) (2 * PN) PN) :: OQ) := rfl
theorem keepR_cons (y D S2 v : ℕ) (t : List ℕ) : keepR y D S2 (v :: t) =
    cond (!(Nat.beq v y) && (Nat.beq (Nat.gcd (v + 1) D) 1 && !(Nat.beq ((v + 1) * S2 % 3 ^ 7) 0)))
      (v :: keepR y D S2 t) (keepR y D S2 t) := rfl
theorem keepGe_cons (N x : ℕ) (t : List ℕ) :
    keepGe N (x :: t) = cond (Nat.ble N x) (x :: keepGe N t) (keepGe N t) := rfl
theorem upOkA_eq (Pi S : ℕ) : upOkA Pi S = Nat.ble (2 * 2187 * Pi) (2188 * S) := rfl
theorem ledgerGo_succ (S k r : ℕ) : ledgerGo S (k + 1) r =
    cond (Nat.beq (3 ^ (r + 1) * S % 3 ^ 7) 0) r (ledgerGo S k (r + 1)) := rfl
theorem lowOkA_eq (OQ : List (ℕ × ℕ)) (S Pi N : ℕ) : lowOkA OQ S Pi N =
    (Nat.ble 5 N && Nat.blt ((2 ^ 256 + 1) * 2188 * S * (N + 1) ^ (OQ.length + ledgerLeftA S + 1))
      (2 * 2 ^ 256 * 2187 * Pi * (N - 1) ^ (OQ.length + ledgerLeftA S) * (N - 3))) := rfl
theorem advN_eq (N : ℕ) : advN N = 2 * N - 1 := rfl
theorem advP_eq (PN N' : ℕ) : advP PN N' = cond (Nat.ble (2 * PN) N') (2 * PN) PN := rfl
theorem advFu_eq (fu N' : ℕ) : advFu fu N' = cond (Nat.ble (2 * N') (256 ^ fu)) fu (fu + 1) := rfl

theorem beq_false_iff {a b : ℕ} : Nat.beq a b = false ↔ a ≠ b := by
  constructor
  · intro h he
    rw [he, Nat.beq_refl] at h
    exact absurd h (by simp)
  · intro h
    cases hb : Nat.beq a b
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true hb) h

theorem ble_false {a b : ℕ} : Nat.ble a b = false ↔ b < a := by
  constructor
  · intro h
    by_contra hlt
    rw [Nat.ble_eq_true_of_le (not_lt.mp hlt)] at h
    exact absurd h (by simp)
  · intro h
    cases hb : Nat.ble a b
    · rfl
    · exact absurd (Nat.le_of_ble_eq_true hb) (not_le.mpr h)

theorem blt_false {a b : ℕ} : Nat.blt a b = false ↔ b ≤ a := by
  constructor
  · intro h
    by_contra hlt
    have h2 : Nat.blt a b = true := by
      rw [Nat.blt_eq]
      exact not_le.mp hlt
    rw [h2] at h
    exact absurd h (by simp)
  · intro h
    cases hb : Nat.blt a b
    · rfl
    · rw [Nat.blt_eq] at hb
      exact absurd hb (not_lt.mpr h)

-- Section 3. The setting.

/-- The product of the `x + 1`. -/
def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

/-- The open members of `X`: not closed, and dividing no `x + 1` with `x` in `X`. -/
def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => !(isClosed c) && X.all (fun x => (x + 1) % c != 0))

/-- What is known about the set `P` of simple odd primes. -/
structure Ctx (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  hz : 3 ∉ P
  hb : ∀ v ∈ BADL, v ∉ P
  E : (2 ^ m + 1) * 2188 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 2187 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  hc547 : ∀ p ∈ P, ¬ 547 ∣ p + 1
  led : ¬ 3 ^ 7 ∣ ∏ p ∈ P, (p + 1)
  hm : 256 ≤ m

/-- What the numbers of a state say about the list `X` of known simple primes. -/
structure Base (P : Finset ℕ) (X : List ℕ) (N PN fu : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi : ℕ) : Prop where
  xP : ∀ x ∈ X, x ∈ P
  nd : X.Nodup
  hS : S = succProd X
  hPi : Pi = X.prod
  oq : ∀ e ∈ OQ, e.1 ∈ X ∧ ∃ k, e.2 = 2 ^ k ∧ e.2 ≤ e.1 ∧ e.1 < 2 * e.2
  op : ∀ c ∈ opens X, ∃ e ∈ OQ, e.1 = c
  fX : ∀ x ∈ F, x ∈ X
  pn : ∃ k, PN = 2 ^ k
  pn1 : PN ≤ N
  pn2 : N < 2 * PN
  hfu : 2 * N ≤ 256 ^ fu

/-- The state at the start of a window: every simple prime below `N` is in `X`, and the members of `X` that are
at least `N` are listed in `F`. -/
structure Inv (P : Finset ℕ) (X : List ℕ) (N PN fu : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi : ℕ) : Prop where
  base : Base P X N PN fu F OQ S Pi
  cl : ∀ p ∈ P, p < N → p ∈ X
  fge : ∀ x ∈ X, N ≤ x → x ∈ F

/-- The state inside a window: every simple prime below `2 * N - 1` is in `X` or among the candidates `l` still
to be decided. -/
structure Win (P : Finset ℕ) (X : List ℕ) (N PN fu : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi : ℕ)
    (l : List ℕ) : Prop where
  base : Base P X N PN fu F OQ S Pi
  cov : ∀ p ∈ P, p + 1 < 2 * N → p ∈ X ∨ p ∈ l
  xb : ∀ x ∈ X, x ∈ F ∨ x + 1 < 2 * N
  lX : ∀ v ∈ l, v ∈ X → v ∈ F
  lb : ∀ v ∈ l, N ≤ v ∧ v + 1 < 2 * N

-- Section 4. Elementary lemmas.

theorem powMod_eq (v : ℕ) : ∀ (f b e : ℕ), e < 256 ^ f → powMod v f b e = b ^ e % v
  | 0, b, e, h => by
    have he : e = 0 := by
      rw [pow_zero] at h
      omega
    rw [he, pow_zero, powMod_zero]
  | f + 1, b, e, h => by
    have hlt : e / 256 < 256 ^ f := by
      rw [pow_succ] at h
      omega
    rw [powMod_succ, powMod_eq v f b (e / 256) hlt]
    conv_rhs => rw [← Nat.div_add_mod e 256, pow_add, pow_mul']
    rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

theorem prim_coprime {p : ℕ} (hp : p.Prime) (h47 : 47 < p) : Nat.gcd p PRIM = 1 := by
  have hP : PRIM = ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] : List ℕ).prod := by decide
  have hsm : ∀ a ∈ ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] : List ℕ), 0 < a ∧ a ≤ 47 := by decide
  refine (Nat.Prime.coprime_iff_not_dvd hp).mpr fun hd => ?_
  rw [hP] at hd
  obtain ⟨a, ha, hpa⟩ := (Prime.dvd_prod_iff (Nat.Prime.prime hp)).mp hd
  have h1 := Nat.le_of_dvd (hsm a ha).1 hpa
  have h2 := (hsm a ha).2
  omega

theorem not_comp {p fu : ℕ} (hp : p.Prime) (hfu : p - 1 < 256 ^ fu) : comp fu p = false := by
  rw [comp_eq, Bool.or_eq_false_iff, Bool.and_eq_false_iff, Bool.and_eq_false_iff]
  refine ⟨?_, ?_⟩
  · by_cases h47 : 47 < p
    · right
      rw [prim_coprime hp h47]
      rfl
    · left
      rw [blt_false]
      omega
  · by_cases h3 : 3 < p
    · right
      have hcop : Nat.Coprime 3 p := (Nat.coprime_primes Nat.prime_three hp).mpr (by omega)
      have h := Nat.ModEq.pow_totient hcop
      rw [Nat.totient_prime hp] at h
      have h1 : 3 ^ (p - 1) % p = 1 := by
        have h2 : 3 ^ (p - 1) % p = 1 % p := h
        rw [Nat.mod_eq_of_lt (by omega : 1 < p)] at h2
        exact h2
      rw [powMod_eq p fu 3 (p - 1) hfu, h1]
      rfl
    · left
      rw [blt_false]
      omega

theorem memB_iff (v : ℕ) : ∀ l : List ℕ, memB v l = true ↔ v ∈ l
  | [] => by simp [memB]
  | x :: t => by
    rw [memB_cons, Bool.or_eq_true, memB_iff v t, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact Or.inl (Nat.eq_of_beq_eq_true h)
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (h ▸ Nat.beq_refl v)
      · exact Or.inr h

theorem firstLive_none (fu : ℕ) (F : List ℕ) :
    ∀ l : List ℕ, firstLive fu F l = none → ∀ v ∈ l, dead fu F v = true
  | [], _, v, hv => absurd hv List.not_mem_nil
  | u :: r, h, v, hv => by
    rw [firstLive_cons] at h
    cases hd : dead fu F u
    · rw [hd, cond_false] at h
      exact absurd h (by simp)
    · rw [hd, cond_true] at h
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hd
      · exact firstLive_none fu F r h v hv

theorem firstLive_some (fu : ℕ) (F : List ℕ) : ∀ (l : List ℕ) (y : ℕ) (r : List ℕ),
    firstLive fu F l = some (y, r) →
    ∃ pre : List ℕ, l = pre ++ y :: r ∧ (∀ v ∈ pre, dead fu F v = true) ∧ dead fu F y = false
  | [], y, r, h => by
    have h0 : firstLive fu F [] = none := rfl
    rw [h0] at h
    exact absurd h (by simp)
  | u :: t, y, r, h => by
    rw [firstLive_cons] at h
    cases hd : dead fu F u
    · rw [hd, cond_false, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], rfl, fun v hv => absurd hv List.not_mem_nil, hd⟩
    · rw [hd, cond_true] at h
      obtain ⟨pre, hl, hpre, hy⟩ := firstLive_some fu F t y r h
      refine ⟨u :: pre, by rw [hl]; rfl, fun v hv => ?_, hy⟩
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hd
      · exact hpre v hv

theorem mem_keepO (y1 : ℕ) : ∀ (t : List (ℕ × ℕ)) (e : ℕ × ℕ), e ∈ keepO y1 t ↔ e ∈ t ∧ ¬ e.1 ∣ y1
  | [], e => by
    have h0 : keepO y1 [] = [] := rfl
    rw [h0]
    simp
  | a :: t, e => by
    rw [keepO_cons]
    cases hd : Nat.beq (y1 % a.1) 0
    · have hna : ¬ a.1 ∣ y1 := fun hdv => beq_false_iff.mp hd (Nat.mod_eq_zero_of_dvd hdv)
      rw [cond_false, List.mem_cons, List.mem_cons, mem_keepO y1 t e]
      constructor
      · rintro (rfl | h)
        · exact ⟨Or.inl rfl, hna⟩
        · exact ⟨Or.inr h.1, h.2⟩
      · rintro ⟨rfl | h, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h, h2⟩
    · have ha : a.1 ∣ y1 := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hd)
      rw [cond_true, List.mem_cons, mem_keepO y1 t e]
      constructor
      · rintro ⟨h, h2⟩
        exact ⟨Or.inr h, h2⟩
      · rintro ⟨rfl | h, h2⟩
        · exact absurd ha h2
        · exact ⟨h, h2⟩

theorem mem_keepR (y D S2 : ℕ) : ∀ (t : List ℕ) (v : ℕ), v ∈ keepR y D S2 t ↔
    v ∈ t ∧ v ≠ y ∧ Nat.gcd (v + 1) D = 1 ∧ ¬ 3 ^ 7 ∣ (v + 1) * S2
  | [], v => by
    have h0 : keepR y D S2 [] = [] := rfl
    rw [h0]
    simp
  | a :: t, v => by
    rw [keepR_cons]
    cases hd : (!(Nat.beq a y) && (Nat.beq (Nat.gcd (a + 1) D) 1 && !(Nat.beq ((a + 1) * S2 % 3 ^ 7) 0)))
    · have hna : ¬ (a ≠ y ∧ Nat.gcd (a + 1) D = 1 ∧ ¬ 3 ^ 7 ∣ (a + 1) * S2) := by
        rintro ⟨h1, h2, h3⟩
        have hb : (!(Nat.beq a y) && (Nat.beq (Nat.gcd (a + 1) D) 1 &&
            !(Nat.beq ((a + 1) * S2 % 3 ^ 7) 0))) = true := by
          rw [Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true', beq_false_iff, beq_false_iff]
          exact ⟨h1, by rw [h2]; rfl, fun h0 => h3 (Nat.dvd_of_mod_eq_zero h0)⟩
        rw [hb] at hd
        exact absurd hd (by simp)
      rw [cond_false, List.mem_cons, mem_keepR y D S2 t v]
      constructor
      · rintro ⟨h, h2⟩
        exact ⟨Or.inr h, h2⟩
      · rintro ⟨rfl | h, h2⟩
        · exact absurd h2 hna
        · exact ⟨h, h2⟩
    · rw [Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true', beq_false_iff, beq_false_iff] at hd
      have ha : a ≠ y ∧ Nat.gcd (a + 1) D = 1 ∧ ¬ 3 ^ 7 ∣ (a + 1) * S2 :=
        ⟨hd.1, Nat.eq_of_beq_eq_true hd.2.1, fun h0 => hd.2.2 (Nat.mod_eq_zero_of_dvd h0)⟩
      rw [cond_true, List.mem_cons, List.mem_cons, mem_keepR y D S2 t v]
      constructor
      · rintro (rfl | h)
        · exact ⟨Or.inl rfl, ha⟩
        · exact ⟨Or.inr h.1, h.2⟩
      · rintro ⟨rfl | h, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h, h2⟩

theorem mem_keepGe (N : ℕ) : ∀ (t : List ℕ) (x : ℕ), x ∈ keepGe N t ↔ x ∈ t ∧ N ≤ x
  | [], x => by
    have h0 : keepGe N [] = [] := rfl
    rw [h0]
    simp
  | a :: t, x => by
    rw [keepGe_cons]
    cases hd : Nat.ble N a
    · have hna : ¬ N ≤ a := not_le.mpr (ble_false.mp hd)
      rw [cond_false, List.mem_cons, mem_keepGe N t x]
      constructor
      · rintro ⟨h, h2⟩
        exact ⟨Or.inr h, h2⟩
      · rintro ⟨rfl | h, h2⟩
        · exact absurd h2 hna
        · exact ⟨h, h2⟩
    · have ha : N ≤ a := Nat.le_of_ble_eq_true hd
      rw [cond_true, List.mem_cons, List.mem_cons, mem_keepGe N t x]
      constructor
      · rintro (rfl | h)
        · exact ⟨Or.inl rfl, ha⟩
        · exact ⟨Or.inr h.1, h.2⟩
      · rintro ⟨rfl | h, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h, h2⟩

theorem eqL_eq : ∀ (s t : List ℕ), eqL s t = true → s = t
  | [], [], _ => rfl
  | [], b :: t, h => by
    have h0 : eqL [] (b :: t) = false := rfl
    rw [h0] at h
    exact absurd h (by simp)
  | a :: s, [], h => by
    have h0 : eqL (a :: s) [] = false := rfl
    rw [h0] at h
    exact absurd h (by simp)
  | a :: s, b :: t, h => by
    have h0 : eqL (a :: s) (b :: t) = (Nat.beq a b && eqL s t) := rfl
    rw [h0, Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, eqL_eq s t h.2]

theorem eqP_eq : ∀ (s t : List (ℕ × ℕ)), eqP s t = true → s = t
  | [], [], _ => rfl
  | [], b :: t, h => by
    have h0 : eqP [] (b :: t) = false := rfl
    rw [h0] at h
    exact absurd h (by simp)
  | a :: s, [], h => by
    have h0 : eqP (a :: s) [] = false := rfl
    rw [h0] at h
    exact absurd h (by simp)
  | (a1, a2) :: s, (b1, b2) :: t, h => by
    have h0 : eqP ((a1, a2) :: s) ((b1, b2) :: t) = (Nat.beq a1 b1 && (Nat.beq a2 b2 && eqP s t)) := rfl
    rw [h0, Bool.and_eq_true, Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, Nat.eq_of_beq_eq_true h.2.1, eqP_eq s t h.2.2]

theorem isHole_mem : ∀ (hs : List (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ))) (Pi N S PN fu : ℕ) (F : List ℕ)
    (OQ : List (ℕ × ℕ)), isHole hs Pi N S PN fu F OQ = true → (Pi, N, S, PN, fu, F, OQ) ∈ hs
  | [], Pi, N, S, PN, fu, F, OQ, h => by
    have h0 : isHole [] Pi N S PN fu F OQ = false := rfl
    rw [h0] at h
    exact absurd h (by simp)
  | (a1, a2, a3, a4, a5, a6, a7) :: t, Pi, N, S, PN, fu, F, OQ, h => by
    have h0 : isHole ((a1, a2, a3, a4, a5, a6, a7) :: t) Pi N S PN fu F OQ =
        ((Nat.beq a1 Pi && (Nat.beq a2 N && (Nat.beq a3 S && (Nat.beq a4 PN && (Nat.beq a5 fu &&
          (eqL a6 F && eqP a7 OQ)))))) || isHole t Pi N S PN fu F OQ) := rfl
    rw [h0, Bool.or_eq_true] at h
    rcases h with h | h
    · simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
      rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h3,
        Nat.eq_of_beq_eq_true h4, Nat.eq_of_beq_eq_true h5, eqL_eq _ _ h6, eqP_eq _ _ h7]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (isHole_mem t _ _ _ _ _ _ _ h)

theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]
    exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢
    exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

theorem isClosed_false {c : ℕ} : isClosed c = false ↔ c ≠ 547 := by
  exact beq_false_iff

theorem mem_opens_iff {X : List ℕ} {c : ℕ} :
    c ∈ opens X ↔ c ∈ X ∧ isClosed c = false ∧ ∀ x ∈ X, ¬ c ∣ x + 1 := by
  unfold opens
  rw [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun x hx hd => ?_⟩
    have h4 := h3 x hx
    rw [bne_iff_ne] at h4
    exact h4 (Nat.mod_eq_zero_of_dvd hd)
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun x hx => ?_⟩
    rw [bne_iff_ne]
    exact fun h0 => h3 x hx (Nat.dvd_of_mod_eq_zero h0)

theorem succProd_cons (y : ℕ) (X : List ℕ) : succProd (y :: X) = (y + 1) * succProd X := by
  unfold succProd
  rw [List.map_cons, List.prod_cons]

theorem succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd X :=
  List.prod_toFinset _ hn

theorem prod_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
  rw [List.prod_toFinset _ hn, List.map_id']

/-- The ledger: a set `T` of simple primes outside `X` contributes its `q + 1` next to those of `X`. -/
theorem prod_mul_dvd {P : Finset ℕ} {X : List ℕ} (hXP : ∀ x ∈ X, x ∈ P) (hn : X.Nodup)
    {T : Finset ℕ} (hT : T ⊆ P) (hTX : ∀ q ∈ T, q ∉ X) :
    (∏ q ∈ T, (q + 1)) * succProd X ∣ ∏ p ∈ P, (p + 1) := by
  have hdisj : Disjoint T X.toFinset :=
    Finset.disjoint_left.mpr fun q hq hqX => hTX q hq (List.mem_toFinset.mp hqX)
  rw [← succProd_eq hn, ← Finset.prod_union hdisj]
  exact Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.union_subset hT fun x hx => hXP x (List.mem_toFinset.mp hx))

theorem pow_mul_dvd {a b s : ℕ} (hab : a ≤ b) (h : 3 ^ 7 ∣ 3 ^ a * s) :
    3 ^ 7 ∣ 3 ^ b * s :=
  h.trans (Nat.mul_dvd_mul_right (pow_dvd_pow 3 hab) s)

theorem ledgerGo_spec (S : ℕ) : ∀ (k r c : ℕ), ¬ 3 ^ 7 ∣ 3 ^ c * S → c ≤ r + k → c ≤ ledgerGo S k r
  | 0, r, c, _, hc => by
    have h0 : ledgerGo S 0 r = r := rfl
    rw [h0]
    omega
  | k + 1, r, c, h, hc => by
    rw [ledgerGo_succ]
    cases hb : Nat.beq (3 ^ (r + 1) * S % 3 ^ 7) 0
    · rw [cond_false]
      exact ledgerGo_spec S k (r + 1) c h (by omega)
    · rw [cond_true]
      by_contra hlt
      exact h (pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hb)))

theorem ledger_spec {S c : ℕ} (h : ¬ 3 ^ 7 ∣ 3 ^ c * S) : c ≤ ledgerLeftA S := by
  refine ledgerGo_spec S 6 0 c h ?_
  by_contra hlt
  exact h (Dvd.dvd.mul_right (pow_dvd_pow 3 (by omega)) S)

-- Section 5. The candidates.

theorem pow_unique {N w a i : ℕ} (h1 : N < 2 ^ a * w) (h2 : 2 ^ a * w ≤ 2 * N)
    (h3 : N < 2 ^ i * w) (h4 : 2 ^ i * w < 2 * N) : 2 ^ a * w = 2 ^ i * w := by
  rcases Nat.lt_trichotomy a i with h | h | h
  · have h5 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt h))
    have e : 2 ^ (a + 1) * w = 2 * (2 ^ a * w) := by rw [pow_succ]; ring
    rw [Nat.succ_eq_add_one, e] at h5
    omega
  · rw [h]
  · have h5 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt h))
    have e : 2 ^ (i + 1) * w = 2 * (2 ^ i * w) := by rw [pow_succ]; ring
    rw [Nat.succ_eq_add_one, e] at h5
    omega

theorem stepP_inv {N c pc w pw k : ℕ} (hpw : ∃ a, pw = 2 ^ a) (h1 : N < pw * w) (h2 : pw * w ≤ 2 * N)
    (hk : pc = 2 ^ k) (hk1 : pc ≤ c) (hk2 : c < 2 * pc) (hcw : c * w ≤ N) :
    (∃ a', stepP N (c * w) pc pw = 2 ^ a') ∧ N < stepP N (c * w) pc pw * (c * w) ∧
      stepP N (c * w) pc pw * (c * w) ≤ 2 * N := by
  obtain ⟨a, rfl⟩ := hpw
  subst hk
  have hka : k < a := by
    by_contra hge
    have h3 : 2 ^ a ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (not_lt.mp hge)
    have h4 : 2 ^ a * w ≤ c * w := Nat.mul_le_mul_right w (h3.trans hk1)
    omega
  obtain ⟨b, rfl⟩ : ∃ b, a = k + (b + 1) := ⟨a - k - 1, by omega⟩
  have hdiv : 2 ^ (k + (b + 1)) / 2 ^ k = 2 ^ (b + 1) := by
    rw [pow_add]
    exact Nat.mul_div_cancel_left _ (by positivity)
  have hlow : 2 ^ (k + (b + 1)) * w ≤ 2 ^ (b + 1) * (c * w) := by
    have e : 2 ^ (k + (b + 1)) * w = 2 ^ (b + 1) * (2 ^ k * w) := by rw [pow_add]; ring
    rw [e]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right w hk1)
  rw [stepP_eq, hdiv]
  cases hg : Nat.ble (2 ^ (b + 1) * (c * w)) (2 * N)
  · have hgt : 2 * N < 2 ^ (b + 1) * (c * w) := ble_false.mp hg
    have hhalf : 2 ^ (b + 1) / 2 = 2 ^ b := by
      rw [pow_succ]
      exact Nat.mul_div_cancel _ (by norm_num)
    rw [cond_false, hhalf]
    refine ⟨⟨b, rfl⟩, ?_, ?_⟩
    · have e : 2 ^ (b + 1) * (c * w) = 2 * (2 ^ b * (c * w)) := by rw [pow_succ]; ring
      rw [e] at hgt
      omega
    · have h5 : 2 ^ b * (c * w) ≤ 2 ^ b * (2 * 2 ^ k * w) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right w (Nat.le_of_lt hk2))
      have e : 2 ^ b * (2 * 2 ^ k * w) = 2 ^ (k + (b + 1)) * w := by rw [pow_add, pow_succ]; ring
      rw [e] at h5
      exact h5.trans h2
  · rw [cond_true]
    exact ⟨⟨b + 1, rfl⟩, lt_of_lt_of_le h1 hlow, Nat.le_of_ble_eq_true hg⟩

theorem acc_sub_gen (N : ℕ) : ∀ (t : List (ℕ × ℕ)) (w pw : ℕ) (acc : List ℕ) (v : ℕ),
    v ∈ acc → v ∈ gen N t w pw acc
  | [], w, pw, acc, v, h => by
    rw [gen_nil]
    cases (Nat.blt N (pw * w) && Nat.blt (pw * w) (2 * N))
    · rw [cond_false]
      exact h
    · rw [cond_true]
      exact List.mem_cons_of_mem _ h
  | e :: t, w, pw, acc, v, h => by
    rw [gen_cons]
    cases Nat.ble (e.1 * w) N
    · rw [cond_false]
      exact acc_sub_gen N t w pw acc v h
    · rw [cond_true]
      exact acc_sub_gen N t _ _ _ v (acc_sub_gen N t w pw acc v h)

theorem gen_bounds (N : ℕ) : ∀ (t : List (ℕ × ℕ)) (w pw : ℕ) (acc : List ℕ) (v : ℕ),
    v ∈ gen N t w pw acc → v ∈ acc ∨ (N ≤ v ∧ v + 1 < 2 * N)
  | [], w, pw, acc, v, h => by
    rw [gen_nil] at h
    cases hb : (Nat.blt N (pw * w) && Nat.blt (pw * w) (2 * N))
    · rw [hb, cond_false] at h
      exact Or.inl h
    · rw [hb, cond_true] at h
      rw [Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq] at hb
      rcases List.mem_cons.mp h with rfl | h
      · right
        omega
      · exact Or.inl h
  | e :: t, w, pw, acc, v, h => by
    rw [gen_cons] at h
    cases hb : Nat.ble (e.1 * w) N
    · rw [hb, cond_false] at h
      exact gen_bounds N t w pw acc v h
    · rw [hb, cond_true] at h
      rcases gen_bounds N t _ _ _ v h with h | h
      · exact gen_bounds N t w pw acc v h
      · exact Or.inr h

theorem mem_gen (N : ℕ) : ∀ (t : List (ℕ × ℕ)),
    (∀ e ∈ t, e.1.Prime ∧ ∃ k, e.2 = 2 ^ k ∧ e.2 ≤ e.1 ∧ e.1 < 2 * e.2) →
    ∀ (w pw : ℕ) (acc : List ℕ), (∃ a, pw = 2 ^ a) → N < pw * w → pw * w ≤ 2 * N →
    ∀ d : ℕ, d ∣ (t.map Prod.fst).prod → d * w ≤ N →
    ∀ (T i : ℕ), T = 2 ^ i * (d * w) → N < T → T < 2 * N → T - 1 ∈ gen N t w pw acc
  | [], _, w, pw, acc, ⟨a, ha⟩, h1, h2, d, hd, _, T, i, hT, hNT, hT2 => by
    rw [List.map_nil, List.prod_nil, Nat.dvd_one] at hd
    subst hd
    rw [one_mul] at hT
    have hEq : pw * w = T := by
      rw [ha, hT]
      rw [ha] at h1 h2
      rw [hT] at hNT hT2
      exact pow_unique h1 h2 hNT hT2
    have hg : (Nat.blt N T && Nat.blt T (2 * N)) = true := by
      rw [Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq]
      exact ⟨hNT, hT2⟩
    rw [gen_nil, hEq, hg, cond_true]
    exact List.mem_cons_self
  | e :: t, hl, w, pw, acc, hpw, h1, h2, d, hd, hle, T, i, hT, hNT, hT2 => by
    have he := hl e List.mem_cons_self
    have ht : ∀ x ∈ t, x.1.Prime ∧ ∃ k, x.2 = 2 ^ k ∧ x.2 ≤ x.1 ∧ x.1 < 2 * x.2 :=
      fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.map_cons, List.prod_cons] at hd
    rw [gen_cons]
    by_cases hcd : e.1 ∣ d
    · obtain ⟨d', rfl⟩ := hcd
      have hd' : d' ∣ (t.map Prod.fst).prod := Nat.dvd_of_mul_dvd_mul_left he.1.pos hd
      have hd'0 : 0 < d' := by
        rcases Nat.eq_zero_or_pos d' with h0 | h0
        · rw [h0, mul_zero, zero_mul, mul_zero] at hT
          omega
        · exact h0
      have hcw : e.1 * w ≤ N := (Nat.mul_le_mul_right w (Nat.le_mul_of_pos_right e.1 hd'0)).trans hle
      have hg : Nat.ble (e.1 * w) N = true := Nat.ble_eq_true_of_le hcw
      obtain ⟨k, hk, hk1, hk2⟩ := he.2
      obtain ⟨hpw', h1', h2'⟩ := stepP_inv hpw h1 h2 hk hk1 hk2 hcw
      rw [hg, cond_true]
      refine mem_gen N t ht (e.1 * w) (stepP N (e.1 * w) e.2 pw) _ hpw' h1' h2' d' hd' ?_ T i ?_ hNT hT2
      · have e2 : d' * (e.1 * w) = e.1 * d' * w := by ring
        rw [e2]
        exact hle
      · rw [hT]
        ring
    · have hcop : Nat.Coprime d e.1 := ((Nat.Prime.coprime_iff_not_dvd he.1).mpr hcd).symm
      rw [mul_comm] at hd
      have hd' : d ∣ (t.map Prod.fst).prod := Nat.Coprime.dvd_of_dvd_mul_right hcop hd
      have ih := mem_gen N t ht w pw acc hpw h1 h2 d hd' hle T i hT hNT hT2
      cases hg : Nat.ble (e.1 * w) N
      · rw [cond_false]
        exact ih
      · rw [cond_true]
        exact acc_sub_gen N t _ _ _ _ ih

theorem acc_sub_genZ (N : ℕ) (OQ : List (ℕ × ℕ)) (S : ℕ) : ∀ (k w pw : ℕ) (acc : List ℕ) (v : ℕ),
    v ∈ acc → v ∈ genZ N OQ S k w pw acc
  | 0, _, _, _, _, h => h
  | k + 1, w, pw, acc, v, h => by
    rw [genZ_succ]
    cases (Nat.ble w N && !(Nat.beq (w * S % 3 ^ 7) 0))
    · rw [cond_false]
      exact h
    · rw [cond_true]
      exact acc_sub_genZ N OQ S k _ _ _ v (acc_sub_gen N OQ w pw acc v h)

theorem genZ_bounds (N : ℕ) (OQ : List (ℕ × ℕ)) (S : ℕ) : ∀ (k w pw : ℕ) (acc : List ℕ) (v : ℕ),
    v ∈ genZ N OQ S k w pw acc → v ∈ acc ∨ (N ≤ v ∧ v + 1 < 2 * N)
  | 0, _, _, _, _, h => Or.inl h
  | k + 1, w, pw, acc, v, h => by
    rw [genZ_succ] at h
    cases hb : (Nat.ble w N && !(Nat.beq (w * S % 3 ^ 7) 0))
    · rw [hb, cond_false] at h
      exact Or.inl h
    · rw [hb, cond_true] at h
      rcases genZ_bounds N OQ S k _ _ _ v h with h | h
      · exact gen_bounds N OQ w pw acc v h
      · exact Or.inr h

theorem mem_genZ (N : ℕ) (OQ : List (ℕ × ℕ)) (S : ℕ)
    (hOQ : ∀ e ∈ OQ, e.1.Prime ∧ ∃ k, e.2 = 2 ^ k ∧ e.2 ≤ e.1 ∧ e.1 < 2 * e.2) :
    ∀ (k w pw : ℕ) (acc : List ℕ), (∃ a, pw = 2 ^ a) → N < pw * w → pw * w ≤ 2 * N →
    ∀ (j d : ℕ), j < k → d ∣ (OQ.map Prod.fst).prod → 3 ^ j * w * d ≤ N →
    ¬ 3 ^ 7 ∣ 3 ^ j * w * S →
    ∀ (T i : ℕ), T = 2 ^ i * (3 ^ j * w * d) → N < T → T < 2 * N → T - 1 ∈ genZ N OQ S k w pw acc
  | 0, _, _, _, _, _, _, _, _, hj, _, _, _, _, _, _, _, _ => absurd hj (Nat.not_lt_zero _)
  | k + 1, w, pw, acc, hpw, h1, h2, j, d, hj, hd, hle, hled, T, i, hT, hNT, hT2 => by
    have hd0 : 0 < d := by
      rcases Nat.eq_zero_or_pos d with h0 | h0
      · rw [h0, mul_zero, mul_zero] at hT
        omega
      · exact h0
    have hw0 : 0 < w := by
      rcases Nat.eq_zero_or_pos w with h0 | h0
      · rw [h0, mul_zero, zero_mul, mul_zero] at hT
        omega
      · exact h0
    have hzj : 0 < 3 ^ j := by positivity
    have hwN : w ≤ N := by
      have h3 : w ≤ 3 ^ j * w := Nat.le_mul_of_pos_left w hzj
      exact (h3.trans (Nat.le_mul_of_pos_right _ hd0)).trans hle
    have hguard : (Nat.ble w N && !(Nat.beq (w * S % 3 ^ 7) 0)) = true := by
      rw [Bool.and_eq_true, Bool.not_eq_true', beq_false_iff]
      refine ⟨Nat.ble_eq_true_of_le hwN, fun h0 => hled ?_⟩
      have e : 3 ^ j * w * S = 3 ^ j * (w * S) := by ring
      rw [e]
      exact Dvd.dvd.mul_left (Nat.dvd_of_mod_eq_zero h0) _
    rw [genZ_succ, hguard, cond_true]
    rcases j with _ | j
    · apply acc_sub_genZ
      rw [pow_zero, one_mul] at hT hle
      refine mem_gen N OQ hOQ w pw acc hpw h1 h2 d hd ?_ T i ?_ hNT hT2
      · rw [mul_comm]
        exact hle
      · rw [hT, mul_comm d w]
    · have hZw : 3 * w ≤ N := by
        have h3 : 3 * w ≤ 3 ^ (j + 1) * w :=
          Nat.mul_le_mul_right w (Nat.le_self_pow (by omega) 3)
        exact (h3.trans (Nat.le_mul_of_pos_right _ hd0)).trans hle
      obtain ⟨hpw', h1', h2'⟩ := stepP_inv (c := 3) (pc := 2) (k := 1) hpw h1 h2 (by norm_num)
        (by norm_num) (by norm_num) hZw
      have e : 3 ^ j * (3 * w) = 3 ^ (j + 1) * w := by rw [pow_succ]; ring
      refine mem_genZ N OQ S hOQ k (3 * w) (stepP N (3 * w) 2 pw) _ hpw' h1' h2' j d (by omega) hd ?_ ?_
        T i ?_ hNT hT2
      · rw [e]
        exact hle
      · rw [e]
        exact hled
      · rw [e]
        exact hT

/-- A simple prime of the window `[N, 2 * N - 1)` outside `X` is one of the candidates. -/
theorem cand_mem {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} (b : Base P X N PN fu F OQ S Pi) (hcl : ∀ p ∈ P, p < N → p ∈ X)
    {p : ℕ} (hp : p ∈ P) (hpN : ¬ p < N) (hpN' : p + 1 < 2 * N) (hpX : p ∉ X) :
    p ∈ genZ N OQ S 7 1 (2 * PN) [] := by
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  have hpodd : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h2 | h2
    · exact absurd h2 hp2
    · exact h2
  obtain ⟨i, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := p + 1) (by omega) 2 (by norm_num)
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hiu
    omega
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 3 (by norm_num)
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * 3 ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ 3 := fun c _ hcd =>
    ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun hz => hd (hz ▸ hcd)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ opens X := fun c hc hcd => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C.s1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ X := hcl c hcP (by omega)
    refine mem_opens_iff.mpr ⟨hcX, isClosed_false.mpr (fun e => C.hc547 p hp (e ▸ hcp)), fun x hx hcx => ?_⟩
    exact hpX ((C.s3 c hc hc2 hcz p hp x (b.xP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (OQ.map Prod.fst).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => by
      obtain ⟨e, he, hec⟩ := b.op c (hopen c hc hcd)
      exact hec ▸ List.dvd_prod (List.mem_map.mpr ⟨e, he, rfl⟩))
  have hjdvd : 3 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hjL : j < 7 := by
    by_contra hj
    exact C.led (((pow_dvd_pow 3 (by omega : 7 ≤ j)).trans hjdvd).trans
      (Finset.dvd_prod_of_mem (fun q => q + 1) hp))
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hpw : p + 1 = 2 ^ i * (3 ^ j * 1 * d) := by rw [hiu, hjd]; ring
  have hwN : 3 ^ j * 1 * d ≤ N := by
    by_contra hNw
    have h2 : 2 ^ 1 * (3 ^ j * 1 * d) ≤ 2 ^ i * (3 ^ j * 1 * d) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi1)
    omega
  have hled : ¬ 3 ^ 7 ∣ 3 ^ j * 1 * S := fun h2 => by
    rw [mul_one, b.hS] at h2
    have h3 : 3 ^ j * succProd X ∣ (p + 1) * succProd X := Nat.mul_dvd_mul_right hjdvd _
    have h4 := prod_mul_dvd b.xP b.nd (T := {p}) (Finset.singleton_subset_iff.mpr hp)
      (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX)
    rw [Finset.prod_singleton] at h4
    exact C.led (h2.trans (h3.trans h4))
  obtain ⟨kp, hkp⟩ := b.pn
  have hmem := mem_genZ N OQ S
    (fun e he => ⟨(C.hP _ (b.xP _ (b.oq e he).1)).1, (b.oq e he).2⟩) 7 1 (2 * PN) []
    ⟨kp + 1, by rw [hkp, pow_succ]; ring⟩ (by have := b.pn2; omega) (by have := b.pn1; omega)
    j d hjL hdD hwN hled (p + 1) i hpw (by omega) hpN'
  rwa [Nat.add_sub_cancel] at hmem

theorem bad_false {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {p : ℕ} (hp : p ∈ P) : isBad p = false := by
  unfold isBad
  by_contra h
  rw [Bool.not_eq_false, memB_iff] at h
  exact C.hb p h hp

/-- A simple prime of the window that the scan skips is one of the listed members. -/
theorem live_of_mem {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {N fu : ℕ} {F : List ℕ} (hfu : 2 * N ≤ 256 ^ fu)
    {p : ℕ} (hp : p ∈ P) (hpb : p + 1 < 2 * N) (hd : dead fu F p = true) : p ∈ F := by
  rw [dead_eq, Bool.or_eq_true, Bool.or_eq_true] at hd
  rcases hd with hd | hd | hd
  · rw [not_comp (C.hP p hp).1 (by omega)] at hd
    exact absurd hd (by simp)
  · rw [bad_false C hp] at hd
    exact absurd hd (by simp)
  · exact (memB_iff p F).mp hd

-- Section 6. The two contradictions.

theorem up_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} (b : Base P X N PN fu F OQ S Pi) (hchk : upOkA Pi S = true) : False := by
  have hXP := b.xP
  have hXn := b.nd
  rw [upOkA_eq, b.hS, b.hPi, Nat.ble_eq] at hchk
  have hF : X.toFinset ⊆ P := fun x hx => hXP x (List.mem_toFinset.mp hx)
  have h1 := Finset.prod_sdiff hF (f := fun p => p + 1)
  have h2 := Finset.prod_sdiff hF (f := fun p => p)
  rw [succProd_eq hXn] at h1
  rw [prod_eq hXn] at h2
  have hQ : ∏ p ∈ P \ X.toFinset, p ≤ ∏ p ∈ P \ X.toFinset, (p + 1) :=
    Finset.prod_le_prod (fun i _ => Nat.zero_le _) (fun i _ => Nat.le_succ i)
  have hpos : 0 < ∏ p ∈ P \ X.toFinset, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
  have hSpos : 0 < succProd X := by
    unfold succProd
    exact List.prod_pos (fun a ha => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
      exact Nat.succ_pos x)
  have E := C.E
  rw [← h1, ← h2] at E
  have key : 2 ^ (m + 1) * 2187 * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ m + 1) * 2188 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) :=
    calc 2 ^ (m + 1) * 2187 * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ m * ((∏ p ∈ P \ X.toFinset, p) * (2 * 2187 * X.prod)) := by ring
      _ ≤ 2 ^ m * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (2188 * succProd X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hQ hchk)
      _ < (2 ^ m + 1) * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (2188 * succProd X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hpos (Nat.mul_pos (by norm_num) hSpos))
      _ = (2 ^ m + 1) * 2188 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

theorem balance_q {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    (1 + 1 / (2 : ℚ) ^ m) * (2188 / 2187) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * 2188 * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * 2187 * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) C.E
    push_cast at h
    exact h
  have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp
  have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [e]
  field_simp
  rw [pow_succ] at hcast
  linarith

theorem weight_list : ∀ X : List ℕ, (∀ x ∈ X, 0 < x) →
    (X.map (fun x : ℕ => 1 + 1 / (x : ℚ))).prod = (succProd X : ℚ) / (X.prod : ℚ)
  | [], _ => by simp [succProd]
  | x :: t, h => by
    have hx : (0 : ℚ) < x := by exact_mod_cast h x List.mem_cons_self
    have ht : (0 : ℚ) < (t.prod : ℚ) := by
      exact_mod_cast List.prod_pos (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have ih := weight_list t (fun a ha => h a (List.mem_cons_of_mem _ ha))
    unfold succProd at ih ⊢
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.prod_cons]
    push_cast
    field_simp

theorem final_ineq {S Pi N E : ℕ} (hN : 5 ≤ N) (hPi : 0 < Pi)
    (h : (2 ^ 256 + 1) * 2188 * S * (N + 1) ^ (E + 1) < 2 * 2 ^ 256 * 2187 * Pi * (N - 1) ^ E * (N - 3)) :
    (1 + 1 / (2 : ℚ) ^ 256) * (2188 / 2187) * ((S : ℚ) / Pi) * (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E *
      (((N : ℚ) + 1) / ((N : ℚ) - 3)) < 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
  have e1 : k + 3 - 1 = k + 2 := by omega
  have e3 : k + 3 - 3 = k := by omega
  rw [e1, e3] at h
  have hq := (Nat.cast_lt (α := ℚ)).mpr h
  push_cast at hq
  have hk : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  have hPiq : (0 : ℚ) < Pi := by exact_mod_cast hPi
  have hk2 : (0 : ℚ) < (k : ℚ) + 2 := by linarith
  have e : (1 + 1 / (2 : ℚ) ^ 256) * (2188 / 2187) * ((S : ℚ) / Pi) *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 1)) ^ E *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 3)) =
      (((2 : ℚ) ^ 256 + 1) * 2188 * S * ((k : ℚ) + 3 + 1) ^ (E + 1)) /
        (2 ^ 256 * 2187 * Pi * ((k : ℚ) + 2) ^ E * k) := by
    push_cast
    have e4 : (k : ℚ) + 3 - 1 = k + 2 := by ring
    have e5 : (k : ℚ) + 3 - 3 = k := by ring
    rw [e4, e5, div_pow]
    field_simp
    ring
  rw [e, div_lt_iff₀ (by positivity)]
  linarith

theorem low_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} (b : Base P X N PN fu F OQ S Pi) (hcl : ∀ p ∈ P, p < N → p ∈ X)
    (hchk : lowOkA OQ S Pi N = true) : False := by
  have hXP := b.xP
  have hXn := b.nd
  rw [lowOkA_eq, b.hS, b.hPi, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hchk
  obtain ⟨hN5, hnum⟩ := hchk
  classical
  obtain ⟨g, hg⟩ := exists_child ({3} : Finset ℕ)
  have hnz : ∀ {c : ℕ}, c ∉ ({3} : Finset ℕ) → c ≠ 3 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 3 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      exact ⟨hc, hc2, hnz hcN, C.s1 _ hc hc2 (hnz hcN) p hp (hg p).1,
        two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (C.hP _ (hQP _ hgq)).1
      rw [h1] at this
      exact Nat.not_prime_one this
  have hpath := path_bound g (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)) (P.filter (fun p => p ∉ X)).card
    (P.filter (fun p => p ∉ X)) rfl
    (fun q hq => (C.hP q (hQP q hq)).1.pos)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      have := hc.two_le
      omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact C.s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => one_add_le_B (C.hP q (hQP q hq)).1.two_le)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact B_step hc.two_le h2)
  generalize hRdef : (P.filter (fun p => p ∉ X)).filter (fun q => g q ∉ P.filter (fun p => p ∉ X)) = R at hpath
  have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).1
  have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).2
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ OQ.map Prod.fst := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by
      by_contra hcX
      exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    have hop : g q ∈ opens X := mem_opens_iff.mpr ⟨hcX, isClosed_false.mpr (fun e => C.hc547 q hqP (e ▸ (hg q).1)),
      fun x hx hcx => hQX q (hRQ q hq) ((C.s3 _ hc hc2 hcz q hqP x (hXP x hx) (hg q).1 hcx) ▸ hx)⟩
    obtain ⟨e, he, hec⟩ := b.op _ hop
    exact List.mem_map.mpr ⟨e, he, hec⟩
  have hN2 : (2 : ℚ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have hβN : ∀ q ∈ R, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := fun q hq =>
    B_anti (by omega) (hQN q (hRQ q hq))
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (C.hP q (hRP q hq)).1.pos
  have hBN1 : (1 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hcardA : (R.filter (fun q => g q ≠ 1)).card ≤ OQ.length := by
    have hlen : (OQ.map Prod.fst).toFinset.card ≤ OQ.length :=
      (List.toFinset_card_le _).trans (le_of_eq (List.length_map _))
    refine (Finset.card_le_card_of_injOn g (t := (OQ.map Prod.fst).toFinset) ?_ ?_).trans hlen
    · intro q hq
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (hA q hqR h1))
    · intro q hq q' hq' he
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hRP q hqR) h1
      exact C.s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
  have hledB : ¬ 3 ^ 7 ∣
      3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card * succProd X :=
    fun hd => by
      have hsub : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), q ∈ R := fun q hq =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have h1 := prod_mul_dvd hXP hXn (T := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1))
        (fun q hq => hRP q (hsub q hq)) (fun q hq => hQX q (hRQ q (hsub q hq)))
      have h2 : 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ∣
          ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), (q + 1) := by
        rw [← Finset.prod_const]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
      exact C.led (hd.trans ((Nat.mul_dvd_mul_right h2 _).trans h1))
  have hcardB : ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤
      ledgerLeftA (succProd X) := ledger_spec hledB
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1), ∃ k, q + 1 = 2 ^ k :=
    fun q hq => by
      obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hq1
      refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
      have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
      rw [Finset.mem_singleton] at this
      exact hzq (this ▸ hcd)
  have hprodC : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    refine tail_bound _ _ N rfl (by omega)
      (fun q hq => hQN q (hRQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1))
      (fun q hq q' hq' hlt => ?_)
    obtain ⟨k, hk⟩ := hpow q hq
    obtain ⟨k', hk'⟩ := hpow q' hq'
    have hkk : k < k' := by
      by_contra hge
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge)
      omega
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt hkk)
    rw [pow_succ] at this
    omega
  have hprodA : ∏ q ∈ R.filter (fun q => g q ≠ 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
      (fun q hq => hβN q (Finset.mem_filter.mp hq).1)
  have hprodB : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
      (fun q hq => hβN q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 3 ∣ q + 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hpowle : (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card *
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (OQ.length + ledgerLeftA (succProd X)) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hBN1 (Nat.add_le_add hcardA hcardB)
  have hT0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    have : (5 : ℚ) ≤ N := by exact_mod_cast hN5
    exact div_nonneg (by linarith) (by linarith)
  have hB0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := le_trans zero_le_one hBN1
  have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (OQ.length + ledgerLeftA (succProd X)) *
        (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    rw [← hsplit1, ← hsplit2, ← mul_assoc]
    refine mul_le_mul (le_trans (mul_le_mul hprodA hprodB ?_ (pow_nonneg hB0 _)) hpowle) hprodC ?_
      (pow_nonneg hB0 _)
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have hXpos : ∀ x ∈ X, 0 < x := fun x hx => (C.hP x (hXP x hx)).1.pos
  have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext x
    rw [Finset.mem_filter, List.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hXP x h, h⟩⟩
  have hsplitP := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X) (fun p => 1 + 1 / (p : ℚ))
  rw [hfil, List.prod_toFinset _ hXn, weight_list X hXpos] at hsplitP
  have hbal := balance_q C
  rw [← hsplitP] at hbal
  have hPipos : 0 < X.prod := List.prod_pos hXpos
  have hfin := final_ineq hN5 hPipos hnum
  have hm64 : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 256 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)
  have hSq : (0 : ℚ) ≤ (succProd X : ℚ) / (X.prod : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hQle := hpath.trans hRbound
  have hQ0 : (0 : ℚ) ≤ ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg fun p _ => by positivity
  have hchain : (1 + 1 / (2 : ℚ) ^ m) * (2188 / 2187) *
      ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) ≤
      (1 + 1 / (2 : ℚ) ^ 256) * (2188 / 2187) * ((succProd X : ℚ) / (X.prod : ℚ)) *
        (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (OQ.length + ledgerLeftA (succProd X)) *
          (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    have h1 : (1 + 1 / (2 : ℚ) ^ m) * (2188 / 2187) ≤ (1 + 1 / (2 : ℚ) ^ 256) * (2188 / 2187) :=
      mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
    have h2 : (succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
        (succProd X : ℚ) / (X.prod : ℚ) *
          ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (OQ.length + ledgerLeftA (succProd X)) *
            (((N : ℚ) + 1) / ((N : ℚ) - 3))) := mul_le_mul_of_nonneg_left hQle hSq
    calc (1 + 1 / (2 : ℚ) ^ m) * (2188 / 2187) *
        ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)))
        ≤ (1 + 1 / (2 : ℚ) ^ 256) * (2188 / 2187) * ((succProd X : ℚ) / (X.prod : ℚ) *
          ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (OQ.length + ledgerLeftA (succProd X)) *
            (((N : ℚ) + 1) / ((N : ℚ) - 3)))) :=
          mul_le_mul h1 h2 (mul_nonneg hSq hQ0) (by positivity)
      _ = _ := by ring
  linarith

-- Section 7. The search is sound.

theorem win_cl {P : Finset ℕ} {X : List ℕ} {N PN fu : ℕ} {F : List ℕ} {OQ : List (ℕ × ℕ)} {S Pi : ℕ}
    {l : List ℕ} (hN : 1 ≤ N) (w : Win P X N PN fu F OQ S Pi l) : ∀ p ∈ P, p < N → p ∈ X := fun p hp hpN => by
  rcases w.cov p hp (by omega) with h | h
  · exact h
  · have := (w.lb p h).1
    omega

/-- The start of a window: the candidates are those of `genZ`. -/
theorem win_of_inv {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} (hN : 1 ≤ N) (i : Inv P X N PN fu F OQ S Pi) :
    Win P X N PN fu F OQ S Pi (genZ N OQ S 7 1 (2 * PN) []) := by
  have hbnd : ∀ v ∈ genZ N OQ S 7 1 (2 * PN) [], N ≤ v ∧ v + 1 < 2 * N := fun v hv => by
    rcases genZ_bounds N OQ S _ _ _ _ v hv with h | h
    · exact absurd h List.not_mem_nil
    · exact h
  refine ⟨i.base, fun p hp hp2 => ?_, fun x hx => ?_, fun v hv hvX => i.fge v hvX (hbnd v hv).1, hbnd⟩
  · by_cases hpN : p < N
    · exact Or.inl (i.cl p hp hpN)
    · by_cases hpX : p ∈ X
      · exact Or.inl hpX
      · exact Or.inr (cand_mem C i.base i.cl hp hpN hp2 hpX)
  · by_cases hxN : N ≤ x
    · exact Or.inl (i.fge x hx hxN)
    · right
      omega

/-- When no candidate of the window is left, the next window starts. -/
theorem adv_inv {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} {l : List ℕ} (hN : 1 ≤ N) (w : Win P X N PN fu F OQ S Pi l)
    (hall : ∀ v ∈ l, dead fu F v = true) :
    Inv P X (advN N) (advP PN (advN N)) (advFu fu (advN N)) (keepGe (advN N) F) OQ S Pi := by
  have b := w.base
  obtain ⟨kp, hkp⟩ := b.pn
  have hp1 := b.pn1
  have hp2 := b.pn2
  have hf := b.hfu
  rw [advN_eq]
  refine ⟨⟨b.xP, b.nd, b.hS, b.hPi, b.oq, b.op, fun x hx => b.fX x ((mem_keepGe _ F x).mp hx).1, ?_, ?_, ?_, ?_⟩,
    fun p hp hpN => ?_, fun x hx hxN => ?_⟩
  · rw [advP_eq]
    cases Nat.ble (2 * PN) (2 * N - 1)
    · rw [cond_false]
      exact ⟨kp, hkp⟩
    · rw [cond_true]
      exact ⟨kp + 1, by rw [hkp, pow_succ]; ring⟩
  · rw [advP_eq]
    cases hb : Nat.ble (2 * PN) (2 * N - 1)
    · rw [cond_false]
      omega
    · rw [cond_true]
      exact Nat.le_of_ble_eq_true hb
  · rw [advP_eq]
    cases hb : Nat.ble (2 * PN) (2 * N - 1)
    · rw [cond_false]
      exact ble_false.mp hb
    · rw [cond_true]
      omega
  · rw [advFu_eq]
    cases hb : Nat.ble (2 * (2 * N - 1)) (256 ^ fu)
    · rw [cond_false, pow_succ]
      omega
    · rw [cond_true]
      exact Nat.le_of_ble_eq_true hb
  · rcases w.cov p hp (by omega) with h | h
    · exact h
    · exact b.fX p (live_of_mem C hf hp (by omega) (hall p h))
  · rcases w.xb x hx with h | h
    · exact (mem_keepGe _ F x).mpr ⟨h, hxN⟩
    · omega

/-- The candidate `y` is a simple prime: it joins the members. -/
theorem incl_win {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} {pre r : List ℕ} {y : ℕ} (w : Win P X N PN fu F OQ S Pi (pre ++ y :: r))
    (hpre : ∀ v ∈ pre, dead fu F v = true) (hy : dead fu F y = false) (hyP : y ∈ P) :
    Win P (y :: X) N PN fu F (consO y PN (keepO (y + 1) OQ)) ((y + 1) * S) (y * Pi)
      (keepR y (Nat.gcd (y + 1) Pi) ((y + 1) * S) r) := by
  have b := w.base
  have hyl : y ∈ pre ++ y :: r := List.mem_append.mpr (Or.inr List.mem_cons_self)
  have hrl : ∀ v ∈ r, v ∈ pre ++ y :: r := fun v hv => List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ hv))
  obtain ⟨hyN, hy2⟩ := w.lb y hyl
  have hyX : y ∉ X := fun hm => by
    have hF := w.lX y hyl hm
    rw [dead_eq, (memB_iff y F).mpr hF, Bool.or_true, Bool.or_true] at hy
    exact absurd hy (by simp)
  have hyp := (C.hP y hyP).1
  obtain ⟨kp, hkp⟩ := b.pn
  have hp1 := b.pn1
  have hp2 := b.pn2
  have hXP' : ∀ x ∈ y :: X, x ∈ P := fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hyP
    · exact b.xP x hx
  have hnd' : (y :: X).Nodup := List.nodup_cons.mpr ⟨hyX, b.nd⟩
  have hS' : (y + 1) * S = succProd (y :: X) := by rw [succProd_cons, b.hS]
  refine ⟨⟨hXP', hnd', hS', by rw [List.prod_cons, b.hPi], fun e he => ?_, fun c hc => ?_,
    fun x hx => List.mem_cons_of_mem _ (b.fX x hx), b.pn, b.pn1, b.pn2, b.hfu⟩, fun p hp hpb => ?_,
    fun x hx => ?_, fun v hv hvX => ?_, fun v hv => w.lb v (hrl v ((mem_keepR _ _ _ r v).mp hv).1)⟩
  · rw [consO_eq] at he
    cases hcl : isClosed y
    · rw [hcl, cond_false] at he
      rcases List.mem_cons.mp he with rfl | he
      · refine ⟨List.mem_cons_self, ?_⟩
        cases hb : Nat.ble (2 * PN) y
        · rw [cond_false]
          exact ⟨kp, hkp, by omega, by have := ble_false.mp hb; omega⟩
        · rw [cond_true]
          have := Nat.le_of_ble_eq_true hb
          exact ⟨kp + 1, by rw [hkp, pow_succ]; ring, this, by omega⟩
      · have h1 := ((mem_keepO _ OQ e).mp he).1
        exact ⟨List.mem_cons_of_mem _ (b.oq e h1).1, (b.oq e h1).2⟩
    · rw [hcl, cond_true] at he
      have h1 := ((mem_keepO _ OQ e).mp he).1
      exact ⟨List.mem_cons_of_mem _ (b.oq e h1).1, (b.oq e h1).2⟩
  · obtain ⟨hcm, hcc, hcd⟩ := mem_opens_iff.mp hc
    rw [consO_eq]
    rcases List.mem_cons.mp hcm with rfl | hcX
    · rw [hcc, cond_false]
      exact ⟨_, List.mem_cons_self, rfl⟩
    · have hop : c ∈ opens X :=
        mem_opens_iff.mpr ⟨hcX, hcc, fun x hx => hcd x (List.mem_cons_of_mem _ hx)⟩
      obtain ⟨e, he, hec⟩ := b.op c hop
      have hk : e ∈ keepO (y + 1) OQ :=
        (mem_keepO _ OQ e).mpr ⟨he, by rw [hec]; exact hcd y List.mem_cons_self⟩
      cases isClosed y
      · rw [cond_false]
        exact ⟨e, List.mem_cons_of_mem _ hk, hec⟩
      · rw [cond_true]
        exact ⟨e, hk, hec⟩
  · rcases w.cov p hp hpb with h | h
    · exact Or.inl (List.mem_cons_of_mem _ h)
    · rcases List.mem_append.mp h with h | h
      · exact Or.inl (List.mem_cons_of_mem _ (b.fX p (live_of_mem C b.hfu hp hpb (hpre p h))))
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inl List.mem_cons_self
        · by_cases hpy : p = y
          · exact Or.inl (hpy ▸ List.mem_cons_self)
          · by_cases hpX : p ∈ X
            · exact Or.inl (List.mem_cons_of_mem _ hpX)
            · right
              refine (mem_keepR _ _ _ r p).mpr ⟨h, hpy, ?_, fun hd => ?_⟩
              · by_contra hg
                obtain ⟨c, hc, hcg⟩ := Nat.exists_prime_and_dvd hg
                have hcp : c ∣ p + 1 := hcg.trans (Nat.gcd_dvd_left _ _)
                have hcy : c ∣ y + 1 := (hcg.trans (Nat.gcd_dvd_right _ _)).trans (Nat.gcd_dvd_left _ _)
                have hcPi : c ∣ X.prod := by
                  rw [← b.hPi]
                  exact (hcg.trans (Nat.gcd_dvd_right _ _)).trans (Nat.gcd_dvd_right _ _)
                obtain ⟨x, hx, hcx⟩ := (Prime.dvd_prod_iff (Nat.Prime.prime hc)).mp hcPi
                have hxP := b.xP x hx
                have hcx' : c = x := (Nat.prime_dvd_prime_iff_eq hc (C.hP x hxP).1).mp hcx
                have hcP : c ∈ P := hcx' ▸ hxP
                exact hpy (C.s3 c hc (C.hP c hcP).2 (fun hz => C.hz (hz ▸ hcP)) p hp y hyP hcp hcy)
              · have h4 := prod_mul_dvd hXP' hnd' (T := {p}) (Finset.singleton_subset_iff.mpr hp)
                  (fun q hq => by
                    rw [Finset.mem_singleton.mp hq]
                    exact fun hm => (List.mem_cons.mp hm).elim hpy hpX)
                rw [Finset.prod_singleton, ← hS'] at h4
                exact C.led (hd.trans h4)
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact Or.inr hy2
    · exact w.xb x hx
  · obtain ⟨hvr, hvy, -, -⟩ := (mem_keepR _ _ _ r v).mp hv
    rcases List.mem_cons.mp hvX with h | h
    · exact absurd h hvy
    · exact w.lX v (hrl v hvr) h

/-- The candidate `y` is not a simple prime: it is dropped. -/
theorem excl_win {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} {pre r : List ℕ} {y : ℕ} (w : Win P X N PN fu F OQ S Pi (pre ++ y :: r))
    (hpre : ∀ v ∈ pre, dead fu F v = true) (hyP : y ∉ P) : Win P X N PN fu F OQ S Pi r := by
  have b := w.base
  have hrl : ∀ v ∈ r, v ∈ pre ++ y :: r := fun v hv => List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ hv))
  refine ⟨b, fun p hp hpb => ?_, w.xb, fun v hv hvX => w.lX v (hrl v hv) hvX, fun v hv => w.lb v (hrl v hv)⟩
  rcases w.cov p hp hpb with h | h
  · exact Or.inl h
  · rcases List.mem_append.mp h with h | h
    · exact Or.inl (b.fX p (live_of_mem C b.hfu hp hpb (hpre p h)))
    · rcases List.mem_cons.mp h with rfl | h
      · exact absurd hp hyP
      · exact Or.inr h

theorem sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (holes : List (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ)))
    (hh : ∀ Pi N S PN fu F OQ, (Pi, N, S, PN, fu, F, OQ) ∈ holes → ∀ X, Inv P X N PN fu F OQ S Pi → False) :
    ∀ (f N PN fu : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi : ℕ) (l X : List ℕ), 1 ≤ N →
      Win P X N PN fu F OQ S Pi l → search holes f N PN fu F OQ S Pi l = true → False
  | 0, _, _, _, _, _, _, _, _, _, _, _, h => by simp [search] at h
  | f + 1, N, PN, fu, F, OQ, S, Pi, l, X, hN, w, h => by
    unfold search at h
    rw [Bool.or_eq_true, Bool.or_eq_true] at h
    rcases h with h | h | h
    · exact up_kill C w.base h
    · exact low_kill C w.base (win_cl hN w) h
    · split at h
      · rename_i hnone
        have hi := adv_inv C hN w (firstLive_none fu F l hnone)
        have hN' : 1 ≤ advN N := by
          rw [advN_eq]
          omega
        rw [Bool.or_eq_true] at h
        rcases h with h | h
        · exact hh _ _ _ _ _ _ _ (isHole_mem _ _ _ _ _ _ _ _ h) X hi
        · exact sound C holes hh f _ _ _ _ _ _ _ _ X hN' (win_of_inv C hN' hi) h
      · rename_i y r hsome
        obtain ⟨pre, hl, hpre, hy⟩ := firstLive_some fu F l y r hsome
        subst hl
        rw [Bool.and_eq_true] at h
        by_cases hyP : y ∈ P
        · exact sound C holes hh f _ _ _ _ _ _ _ _ (y :: X) hN (incl_win C w hpre hy hyP) h.1
        · exact sound C holes hh f _ _ _ _ _ _ _ _ X hN (excl_win C w hpre hyP) h.2

/-- One evaluation of the search, started at the beginning of a window. -/
theorem chunk_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (holes : List (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ)))
    (hh : ∀ Pi N S PN fu F OQ, (Pi, N, S, PN, fu, F, OQ) ∈ holes → ∀ X, Inv P X N PN fu F OQ S Pi → False)
    (f N PN fu : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi : ℕ) (hN : 1 ≤ N)
    (h : search holes f N PN fu F OQ S Pi (genZ N OQ S 7 1 (2 * PN) []) = true) :
    ∀ X, Inv P X N PN fu F OQ S Pi → False :=
  fun X i => sound C holes hh f N PN fu F OQ S Pi _ X hN (win_of_inv C hN i) h

/-- The open members of a list with their powers of two, for the root of the search. -/
def mkOQ (X : List ℕ) : List (ℕ × ℕ) := (opens X).map (fun c => (c, 2 ^ Nat.log2 c))

/-- The root: the state made from a list of simple primes that contains all those below `N`. -/
theorem inv_root {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N fu : ℕ} (hXP : ∀ x ∈ X, x ∈ P)
    (hn : X.Nodup) (hcl : ∀ p ∈ P, p < N → p ∈ X) (hN : 1 ≤ N) (hfu : 2 * N ≤ 256 ^ fu) :
    Inv P X N (2 ^ Nat.log2 N) fu (keepGe N X) (mkOQ X) (succProd X) X.prod := by
  have hN0 : N ≠ 0 := by omega
  refine ⟨⟨hXP, hn, rfl, rfl, fun e he => ?_, fun c hc => ⟨(c, 2 ^ Nat.log2 c), ?_, rfl⟩,
    fun x hx => ((mem_keepGe N X x).mp hx).1, ⟨_, rfl⟩, Nat.log2_self_le hN0, ?_, hfu⟩, hcl,
    fun x hx hxN => (mem_keepGe N X x).mpr ⟨hx, hxN⟩⟩
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he
    have hcX := (mem_opens_iff.mp hc).1
    have hc0 : c ≠ 0 := (C.hP c (hXP c hcX)).1.ne_zero
    refine ⟨hcX, Nat.log2 c, rfl, Nat.log2_self_le hc0, ?_⟩
    have h1 : c < 2 ^ (Nat.log2 c + 1) := Nat.lt_log2_self
    rw [pow_succ] at h1
    omega
  · exact List.mem_map.mpr ⟨c, hc, rfl⟩
  · have h1 : N < 2 ^ (Nat.log2 N + 1) := Nat.lt_log2_self
    rw [pow_succ] at h1
    omega

def x0 : List ℕ := [5, 7, 11, 23, 137, 547, 13, 47, 103, 383]

-- Each certificate exhausts an interval search up to the listed states.
-- Those states start other searches whose exclusions are combined in `root_false`.

set_option maxHeartbeats 0 in
private theorem certificate0 : search [] 53 50331649 33554432 4 [] [(33554167, 16777216), (1048573, 524288), (770047, 524288), (499423, 262144), (98047, 65536), (127, 64), (43, 32), (19, 16), (103, 64)] 73046014631456320217940032824022842825690295805498309648145485414156320668385280 36539708505962730064604211091447457988738560168660402911433153284572778124852185
    (genZ 50331649 [(33554167, 16777216), (1048573, 524288), (770047, 524288), (499423, 262144), (98047, 65536), (127, 64), (43, 32), (19, 16), (103, 64)] 73046014631456320217940032824022842825690295805498309648145485414156320668385280 7 (1) (2 * 33554432) []) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem certificate1 : search [(36539708505962730064604211091447457988738560168660402911433153284572778124852185, 50331649, 73046014631456320217940032824022842825690295805498309648145485414156320668385280, 33554432, 4, [], [(33554167, 16777216), (1048573, 524288), (770047, 524288), (499423, 262144), (98047, 65536), (127, 64), (43, 32), (19, 16), (103, 64)])] 54 786433 524288 3 [] [(524287, 262144), (770047, 524288), (499423, 262144), (131071, 65536), (98047, 65536), (127, 64), (43, 32), (19, 16), (103, 64)] 494987663464005910776949602969364590291440146856859213496320 247607307919905307966131960554836769709323333629249777590085
    (genZ 786433 [(524287, 262144), (770047, 524288), (499423, 262144), (131071, 65536), (98047, 65536), (127, 64), (43, 32), (19, 16), (103, 64)] 494987663464005910776949602969364590291440146856859213496320 7 (1) (2 * 524288) []) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem certificate2 : search [(247607307919905307966131960554836769709323333629249777590085, 786433, 494987663464005910776949602969364590291440146856859213496320, 524288, 3, [], [(524287, 262144), (770047, 524288), (499423, 262144), (131071, 65536), (98047, 65536), (127, 64), (43, 32), (19, 16), (103, 64)])] 54 98305 65536 3 [] [(98047, 65536), (15607, 8192), (127, 64), (43, 32), (19, 16), (47, 32), (103, 64)] 18729549236742778153971893987243458560 9369188655698996171251708517479671205
    (genZ 98305 [(98047, 65536), (15607, 8192), (127, 64), (43, 32), (19, 16), (47, 32), (103, 64)] 18729549236742778153971893987243458560 7 (1) (2 * 65536) []) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem certificate3 : search [] 63 1572865 1048576 3 [] [(1048573, 524288), (500953, 262144), (131071, 65536), (1951, 1024), (127, 64), (43, 32), (47, 32), (383, 256)] 5824589212889530014063104729636257637429962954097295360 2913626311629165966895719624536610800918566563740039455
    (genZ 1572865 [(1048573, 524288), (500953, 262144), (131071, 65536), (1951, 1024), (127, 64), (43, 32), (47, 32), (383, 256)] 5824589212889530014063104729636257637429962954097295360 7 (1) (2 * 1048576) []) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem certificate4 : search [] 39 1572865 1048576 3 [] [(1048573, 524288), (770047, 524288), (131071, 65536), (13183, 8192), (1951, 1024), (127, 64), (43, 32), (19, 16), (383, 256)] 8953343568884881263088558372319496243542656836509368320 4478721956732676249688390347428887615035620959867145545
    (genZ 1572865 [(1048573, 524288), (770047, 524288), (131071, 65536), (13183, 8192), (1951, 1024), (127, 64), (43, 32), (19, 16), (383, 256)] 8953343568884881263088558372319496243542656836509368320 7 (1) (2 * 1048576) []) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem certificate5 : search [] 91 786433 524288 3 [] [(524287, 262144), (576031, 524288), (131071, 65536), (13183, 8192), (1951, 1024), (127, 64), (43, 32), (19, 16)] 6387265636479335424680994320542647125101636485120 3195097049348314571143975864324283589749395750045
    (genZ 786433 [(524287, 262144), (576031, 524288), (131071, 65536), (13183, 8192), (1951, 1024), (127, 64), (43, 32), (19, 16)] 6387265636479335424680994320542647125101636485120 7 (1) (2 * 524288) []) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem certificate6 : search [(2913626311629165966895719624536610800918566563740039455, 1572865, 5824589212889530014063104729636257637429962954097295360, 1048576, 3, [], [(1048573, 524288), (500953, 262144), (131071, 65536), (1951, 1024), (127, 64), (43, 32), (47, 32), (383, 256)])] 44 786433 524288 3 [] [(524287, 262144), (500953, 262144), (131071, 65536), (1951, 1024), (127, 64), (43, 32), (47, 32), (383, 256)] 5554771730835906682850332670499418865459150192640 2778658530812033083910914761811157450095097397835
    (genZ 786433 [(524287, 262144), (500953, 262144), (131071, 65536), (1951, 1024), (127, 64), (43, 32), (47, 32), (383, 256)] 5554771730835906682850332670499418865459150192640 7 (1) (2 * 524288) []) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem certificate7 : search [(4478721956732676249688390347428887615035620959867145545, 1572865, 8953343568884881263088558372319496243542656836509368320, 1048576, 3, [], [(1048573, 524288), (770047, 524288), (131071, 65536), (13183, 8192), (1951, 1024), (127, 64), (43, 32), (19, 16), (383, 256)])] 48 786433 524288 3 [] [(524287, 262144), (770047, 524288), (131071, 65536), (13183, 8192), (1951, 1024), (127, 64), (43, 32), (19, 16), (383, 256)] 8538590093674725163020023739211058297785999687680 4271254320617330648117384624083289971261534447165
    (genZ 786433 [(524287, 262144), (770047, 524288), (131071, 65536), (13183, 8192), (1951, 1024), (127, 64), (43, 32), (19, 16), (383, 256)] 8538590093674725163020023739211058297785999687680 7 (1) (2 * 524288) []) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem certificate8 : search [] 41 786433 524288 3 [] [(524287, 262144), (131071, 65536), (13183, 8192), (1951, 1024), (127, 64), (43, 32), (19, 16), (47, 32), (383, 256)] 11088386819619978446824124910669280743260160 5546744965719404981926278037682492070304195
    (genZ 786433 [(524287, 262144), (131071, 65536), (13183, 8192), (1951, 1024), (127, 64), (43, 32), (19, 16), (47, 32), (383, 256)] 11088386819619978446824124910669280743260160 7 (1) (2 * 524288) []) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem certificate9 : search [] 30 786433 524288 3 [] [(524287, 262144), (699007, 524288), (131071, 65536), (13183, 8192), (1951, 1024), (19, 16), (47, 32), (383, 256)] 7750871094008921894157637905557112593784797921280 3877213558252624118201341832286325734587124434365
    (genZ 786433 [(524287, 262144), (699007, 524288), (131071, 65536), (13183, 8192), (1951, 1024), (19, 16), (47, 32), (383, 256)] 7750871094008921894157637905557112593784797921280 7 (1) (2 * 524288) []) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem certificate10 : search [] 42 786433 524288 3 [] [(524287, 262144), (453643, 262144), (131071, 65536), (13183, 8192), (1951, 1024), (43, 32), (383, 256)] 5030180150399685502531083320975655193495512023040 2516242026483848034215982547848398750249005932385
    (genZ 786433 [(524287, 262144), (453643, 262144), (131071, 65536), (13183, 8192), (1951, 1024), (43, 32), (383, 256)] 5030180150399685502531083320975655193495512023040 7 (1) (2 * 524288) []) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem certificate11 : search [(3195097049348314571143975864324283589749395750045, 786433, 6387265636479335424680994320542647125101636485120, 524288, 3, [], [(524287, 262144), (576031, 524288), (131071, 65536), (13183, 8192), (1951, 1024), (127, 64), (43, 32), (19, 16)]), (2778658530812033083910914761811157450095097397835, 786433, 5554771730835906682850332670499418865459150192640, 524288, 3, [], [(524287, 262144), (500953, 262144), (131071, 65536), (1951, 1024), (127, 64), (43, 32), (47, 32), (383, 256)]), (4271254320617330648117384624083289971261534447165, 786433, 8538590093674725163020023739211058297785999687680, 524288, 3, [], [(524287, 262144), (770047, 524288), (131071, 65536), (13183, 8192), (1951, 1024), (127, 64), (43, 32), (19, 16), (383, 256)]), (5546744965719404981926278037682492070304195, 786433, 11088386819619978446824124910669280743260160, 524288, 3, [], [(524287, 262144), (131071, 65536), (13183, 8192), (1951, 1024), (127, 64), (43, 32), (19, 16), (47, 32), (383, 256)]), (3877213558252624118201341832286325734587124434365, 786433, 7750871094008921894157637905557112593784797921280, 524288, 3, [], [(524287, 262144), (699007, 524288), (131071, 65536), (13183, 8192), (1951, 1024), (19, 16), (47, 32), (383, 256)]), (2516242026483848034215982547848398750249005932385, 786433, 5030180150399685502531083320975655193495512023040, 524288, 3, [], [(524287, 262144), (453643, 262144), (131071, 65536), (13183, 8192), (1951, 1024), (43, 32), (383, 256)])] 58 393217 262144 3 [] [(131071, 65536), (13183, 8192), (1951, 1024), (127, 64), (43, 32), (19, 16), (47, 32), (383, 256)] 21149419440498310941360711881006776320 10579596605903646250863130380273575485
    (genZ 393217 [(131071, 65536), (13183, 8192), (1951, 1024), (127, 64), (43, 32), (19, 16), (47, 32), (383, 256)] 21149419440498310941360711881006776320 7 (1) (2 * 262144) []) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem certificate12 : search [] 53 393217 262144 3 [] [(366787, 262144), (131071, 65536), (13183, 8192), (127, 64), (43, 32), (19, 16), (383, 256)] 7757353257741494473559812789410713472860160 3880458500289580697415335002789403931416695
    (genZ 393217 [(366787, 262144), (131071, 65536), (13183, 8192), (127, 64), (43, 32), (19, 16), (383, 256)] 7757353257741494473559812789410713472860160 7 (1) (2 * 262144) []) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem certificate13 : search [] 67 393217 262144 3 [] [(249727, 131072), (131071, 65536), (13183, 8192), (127, 64), (43, 32), (19, 16), (47, 32), (383, 256)] 5281602218036762194764127856620060236840960 2642010921602499867289296960474579185142595
    (genZ 393217 [(249727, 131072), (131071, 65536), (13183, 8192), (127, 64), (43, 32), (19, 16), (47, 32), (383, 256)] 5281602218036762194764127856620060236840960 7 (1) (2 * 262144) []) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem certificate14 : search [(10579596605903646250863130380273575485, 393217, 21149419440498310941360711881006776320, 262144, 3, [], [(131071, 65536), (13183, 8192), (1951, 1024), (127, 64), (43, 32), (19, 16), (47, 32), (383, 256)]), (3880458500289580697415335002789403931416695, 393217, 7757353257741494473559812789410713472860160, 262144, 3, [], [(366787, 262144), (131071, 65536), (13183, 8192), (127, 64), (43, 32), (19, 16), (383, 256)]), (2642010921602499867289296960474579185142595, 393217, 5281602218036762194764127856620060236840960, 262144, 3, [], [(249727, 131072), (131071, 65536), (13183, 8192), (127, 64), (43, 32), (19, 16), (47, 32), (383, 256)])] 51 98305 65536 3 [] [(13183, 8192), (1951, 1024), (127, 64), (43, 32), (19, 16), (47, 32), (383, 256)] 161357265018450248270879454658560 80716532306182498423473769028035
    (genZ 98305 [(13183, 8192), (1951, 1024), (127, 64), (43, 32), (19, 16), (47, 32), (383, 256)] 161357265018450248270879454658560 7 (1) (2 * 65536) []) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem certificate15 : search [(9369188655698996171251708517479671205, 98305, 18729549236742778153971893987243458560, 65536, 3, [], [(98047, 65536), (15607, 8192), (127, 64), (43, 32), (19, 16), (47, 32), (103, 64)])] 34 24577 16384 2 [] [(15607, 8192), (127, 64), (43, 32), (19, 16), (47, 32), (103, 64), (383, 256)] 191024286438711428626508383518720 95558136972054179844887742791515
    (genZ 24577 [(15607, 8192), (127, 64), (43, 32), (19, 16), (47, 32), (103, 64), (383, 256)] 191024286438711428626508383518720 7 (1) (2 * 16384) []) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem certificate16 : search [] 71 1572865 1048576 3 [] [(1048573, 524288), (262111, 131072), (98047, 65536), (3571, 2048), (5503, 4096), (127, 64), (61, 32), (103, 64)] 14267109074435738071587681512548451984345454139011854499840 7136817321357298431985837510579165119718695400437314163595
    (genZ 1572865 [(1048573, 524288), (262111, 131072), (98047, 65536), (3571, 2048), (5503, 4096), (127, 64), (61, 32), (103, 64)] 14267109074435738071587681512548451984345454139011854499840 7 (1) (2 * 1048576) []) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem certificate17 : search [] 39 393217 262144 3 [] [(98047, 65536), (8191, 4096), (3571, 2048), (5503, 4096), (127, 64), (61, 32), (103, 64)] 99010231216823507185640528608528548495360 49528089186789323199915114495543231789895
    (genZ 393217 [(98047, 65536), (8191, 4096), (3571, 2048), (5503, 4096), (127, 64), (61, 32), (103, 64)] 99010231216823507185640528608528548495360 7 (1) (2 * 262144) []) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem certificate18 : search [] 31 50331649 33554432 4 [] [(7313407, 4194304), (1568767, 1048576), (1048573, 524288), (524221, 262144), (131071, 65536), (5503, 4096), (127, 64), (61, 32), (103, 64)] 114709909191116192091723439334130809591906327252186565921295026446459920711680 57381181488168716321808694111126010838010175960768782387970491356601209408415
    (genZ 50331649 [(7313407, 4194304), (1568767, 1048576), (1048573, 524288), (524221, 262144), (131071, 65536), (5503, 4096), (127, 64), (61, 32), (103, 64)] 114709909191116192091723439334130809591906327252186565921295026446459920711680 7 (1) (2 * 33554432) []) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem certificate19 : search [] 80 50331649 33554432 4 [] [(50200543, 33554432), (7995391, 4194304), (1048573, 524288), (524221, 262144), (131071, 65536), (3571, 2048), (5503, 4096), (127, 64), (103, 64)] 6295486807436126152638367071266737230877554578660708842980779160813346061572720558080 3149182756907520646678423215049408411139969972007791107387594858797101324812350969985
    (genZ 50331649 [(50200543, 33554432), (7995391, 4194304), (1048573, 524288), (524221, 262144), (131071, 65536), (3571, 2048), (5503, 4096), (127, 64), (103, 64)] 6295486807436126152638367071266737230877554578660708842980779160813346061572720558080 7 (1) (2 * 33554432) []) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem certificate20 : search [(57381181488168716321808694111126010838010175960768782387970491356601209408415, 50331649, 114709909191116192091723439334130809591906327252186565921295026446459920711680, 33554432, 4, [], [(7313407, 4194304), (1568767, 1048576), (1048573, 524288), (524221, 262144), (131071, 65536), (5503, 4096), (127, 64), (61, 32), (103, 64)])] 50 12582913 8388608 4 [] [(7313407, 4194304), (1568767, 1048576), (1048573, 524288), (524221, 262144), (131071, 65536), (5503, 4096), (127, 64), (61, 32), (103, 64)] 114709909191116192091723439334130809591906327252186565921295026446459920711680 57381181488168716321808694111126010838010175960768782387970491356601209408415
    (genZ 12582913 [(7313407, 4194304), (1568767, 1048576), (1048573, 524288), (524221, 262144), (131071, 65536), (5503, 4096), (127, 64), (61, 32), (103, 64)] 114709909191116192091723439334130809591906327252186565921295026446459920711680 7 (1) (2 * 8388608) []) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem certificate21 : search [] 54 3145729 2097152 3 [] [(1048573, 524288), (524221, 262144), (131071, 65536), (3571, 2048), (5503, 4096), (127, 64), (61, 32), (103, 64), (383, 256)] 9998213618924417648778811592349977527995879482366759956874526720 5001396639784443940766913311437218412028364058746156967844037535
    (genZ 3145729 [(1048573, 524288), (524221, 262144), (131071, 65536), (3571, 2048), (5503, 4096), (127, 64), (61, 32), (103, 64), (383, 256)] 9998213618924417648778811592349977527995879482366759956874526720 7 (1) (2 * 2097152) []) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem certificate22 : search [] 52 3145729 2097152 3 [] [(1568767, 1048576), (1397761, 1048576), (524287, 262144), (524221, 262144), (131071, 65536), (3571, 2048), (61, 32), (103, 64)] 20908134151253264627433579243745288702646906787785871346414217834004480 10458851363850898030369283817234135059378004793413436540476503605114165
    (genZ 3145729 [(1568767, 1048576), (1397761, 1048576), (524287, 262144), (524221, 262144), (131071, 65536), (3571, 2048), (61, 32), (103, 64)] 20908134151253264627433579243745288702646906787785871346414217834004480 7 (1) (2 * 2097152) []) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem certificate23 : search [] 37 6291457 4194304 3 [] [(4194271, 2097152), (2795521, 2097152), (524287, 262144), (524221, 262144), (3571, 2048), (61, 32), (103, 64), (383, 256)] 156270161725258464131872260806815100519484390288654164771266059402278590218240 78170842495046047317816666108743140584967798408190236737885262644042777433045
    (genZ 6291457 [(4194271, 2097152), (2795521, 2097152), (524287, 262144), (524221, 262144), (3571, 2048), (61, 32), (103, 64), (383, 256)] 156270161725258464131872260806815100519484390288654164771266059402278590218240 7 (1) (2 * 4194304) []) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem certificate24 : search [] 52 6291457 4194304 3 [] [(4194271, 2097152), (5591041, 4194304), (524287, 262144), (524221, 262144), (3571, 2048), (61, 32), (103, 64), (383, 256)] 873713037552712533816791348805857113238659044448257558711068931292634493610969006080 437056385394344747441853010697293357479318944579926349401222756738611574382029349845
    (genZ 6291457 [(4194271, 2097152), (5591041, 4194304), (524287, 262144), (524221, 262144), (3571, 2048), (61, 32), (103, 64), (383, 256)] 873713037552712533816791348805857113238659044448257558711068931292634493610969006080 7 (1) (2 * 4194304) []) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem certificate25 : search [(78170842495046047317816666108743140584967798408190236737885262644042777433045, 6291457, 156270161725258464131872260806815100519484390288654164771266059402278590218240, 4194304, 3, [], [(4194271, 2097152), (2795521, 2097152), (524287, 262144), (524221, 262144), (3571, 2048), (61, 32), (103, 64), (383, 256)]), (437056385394344747441853010697293357479318944579926349401222756738611574382029349845, 6291457, 873713037552712533816791348805857113238659044448257558711068931292634493610969006080, 4194304, 3, [], [(4194271, 2097152), (5591041, 4194304), (524287, 262144), (524221, 262144), (3571, 2048), (61, 32), (103, 64), (383, 256)])] 34 3145729 2097152 3 [] [(2795521, 2097152), (524287, 262144), (524221, 262144), (131071, 65536), (3571, 2048), (61, 32), (103, 64), (383, 256)] 37257994170444469059677641508899542165954995357633974327670227253329920 18637527831426735973382899223427179737543854082912200174448733199176395
    (genZ 3145729 [(2795521, 2097152), (524287, 262144), (524221, 262144), (131071, 65536), (3571, 2048), (61, 32), (103, 64), (383, 256)] 37257994170444469059677641508899542165954995357633974327670227253329920 7 (1) (2 * 2097152) []) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem certificate26 : search [(18637527831426735973382899223427179737543854082912200174448733199176395, 3145729, 37257994170444469059677641508899542165954995357633974327670227253329920, 2097152, 3, [], [(2795521, 2097152), (524287, 262144), (524221, 262144), (131071, 65536), (3571, 2048), (61, 32), (103, 64), (383, 256)])] 51 1572865 1048576 3 [] [(1397761, 1048576), (524287, 262144), (524221, 262144), (131071, 65536), (3571, 2048), (61, 32), (103, 64), (383, 256)] 13327741355798476656480486116331598236735391586127375970452111360 6666924638171824133455945858903288416557720039632040029192673995
    (genZ 1572865 [(1397761, 1048576), (524287, 262144), (524221, 262144), (131071, 65536), (3571, 2048), (61, 32), (103, 64), (383, 256)] 13327741355798476656480486116331598236735391586127375970452111360 7 (1) (2 * 1048576) []) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem certificate27 : search [(10458851363850898030369283817234135059378004793413436540476503605114165, 3145729, 20908134151253264627433579243745288702646906787785871346414217834004480, 2097152, 3, [], [(1568767, 1048576), (1397761, 1048576), (524287, 262144), (524221, 262144), (131071, 65536), (3571, 2048), (61, 32), (103, 64)])] 53 1572865 1048576 3 [] [(1568767, 1048576), (1397761, 1048576), (524287, 262144), (524221, 262144), (131071, 65536), (3571, 2048), (61, 32), (103, 64)] 20908134151253264627433579243745288702646906787785871346414217834004480 10458851363850898030369283817234135059378004793413436540476503605114165
    (genZ 1572865 [(1568767, 1048576), (1397761, 1048576), (524287, 262144), (524221, 262144), (131071, 65536), (3571, 2048), (61, 32), (103, 64)] 20908134151253264627433579243745288702646906787785871346414217834004480 7 (1) (2 * 1048576) []) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem certificate28 : search [] 66 1572865 1048576 3 [] [(1397761, 1048576), (1048573, 524288), (524221, 262144), (131071, 65536), (3571, 2048), (61, 32), (103, 64), (383, 256)] 13975123064415031861592369248946289289486576497031927130840852217200640 6990757168621744147090301517107797844815178175117087109530649748959135
    (genZ 1572865 [(1397761, 1048576), (1048573, 524288), (524221, 262144), (131071, 65536), (3571, 2048), (61, 32), (103, 64), (383, 256)] 13975123064415031861592369248946289289486576497031927130840852217200640 7 (1) (2 * 1048576) []) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem certificate29 : search [(57381181488168716321808694111126010838010175960768782387970491356601209408415, 12582913, 114709909191116192091723439334130809591906327252186565921295026446459920711680, 8388608, 4, [], [(7313407, 4194304), (1568767, 1048576), (1048573, 524288), (524221, 262144), (131071, 65536), (5503, 4096), (127, 64), (61, 32), (103, 64)]), (3149182756907520646678423215049408411139969972007791107387594858797101324812350969985, 50331649, 6295486807436126152638367071266737230877554578660708842980779160813346061572720558080, 33554432, 4, [], [(50200543, 33554432), (7995391, 4194304), (1048573, 524288), (524221, 262144), (131071, 65536), (3571, 2048), (5503, 4096), (127, 64), (103, 64)])] 54 1572865 1048576 3 [] [(1568767, 1048576), (1048573, 524288), (524221, 262144), (131071, 65536), (3571, 2048), (5503, 4096), (127, 64), (61, 32), (103, 64)] 15684877582532820826039438704107689546639039863793537284026137533480960 7846026002404722767625088294843430816582500599347032427973787231669345
    (genZ 1572865 [(1568767, 1048576), (1048573, 524288), (524221, 262144), (131071, 65536), (3571, 2048), (5503, 4096), (127, 64), (61, 32), (103, 64)] 15684877582532820826039438704107689546639039863793537284026137533480960 7 (1) (2 * 1048576) []) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem certificate30 : search [] 61 1572865 1048576 3 [] [(1495231, 1048576), (1048573, 524288), (524221, 262144), (131071, 65536), (3571, 2048), (5503, 4096), (127, 64), (103, 64)] 14949648945851594849818840014852641599140334870178215223837412336599040 7478243299101533897996852557573583523435582819923075029186408087495585
    (genZ 1572865 [(1495231, 1048576), (1048573, 524288), (524221, 262144), (131071, 65536), (3571, 2048), (5503, 4096), (127, 64), (103, 64)] 14949648945851594849818840014852641599140334870178215223837412336599040 7 (1) (2 * 1048576) []) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem certificate31 : search [(5001396639784443940766913311437218412028364058746156967844037535, 3145729, 9998213618924417648778811592349977527995879482366759956874526720, 2097152, 3, [], [(1048573, 524288), (524221, 262144), (131071, 65536), (3571, 2048), (5503, 4096), (127, 64), (61, 32), (103, 64), (383, 256)])] 67 1572865 1048576 3 [] [(1048573, 524288), (524221, 262144), (131071, 65536), (3571, 2048), (5503, 4096), (127, 64), (61, 32), (103, 64), (383, 256)] 9998213618924417648778811592349977527995879482366759956874526720 5001396639784443940766913311437218412028364058746156967844037535
    (genZ 1572865 [(1048573, 524288), (524221, 262144), (131071, 65536), (3571, 2048), (5503, 4096), (127, 64), (61, 32), (103, 64), (383, 256)] 9998213618924417648778811592349977527995879482366759956874526720 7 (1) (2 * 1048576) []) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem certificate32 : search [] 74 3145729 2097152 3 [] [(2795521, 2097152), (524287, 262144), (457087, 262144), (262111, 131072), (131071, 65536), (61, 32), (103, 64), (383, 256)] 32486584003304175470602023192502172609222880607891691034497081073991680 16250725712787836553411002720872798504246696777115164865845221980447065
    (genZ 3145729 [(2795521, 2097152), (524287, 262144), (457087, 262144), (262111, 131072), (131071, 65536), (61, 32), (103, 64), (383, 256)] 32486584003304175470602023192502172609222880607891691034497081073991680 7 (1) (2 * 2097152) []) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem certificate33 : search [] 49 1572865 1048576 3 [] [(1048573, 524288), (457087, 262144), (262111, 131072), (131071, 65536), (5503, 4096), (127, 64), (61, 32), (103, 64), (383, 256)] 8717801745533236327824870824047953974302071566695135982785658880 4360896236299484621091726780851785510879588651580353801089478645
    (genZ 1572865 [(1048573, 524288), (457087, 262144), (262111, 131072), (131071, 65536), (5503, 4096), (127, 64), (61, 32), (103, 64), (383, 256)] 8717801745533236327824870824047953974302071566695135982785658880 7 (1) (2 * 1048576) []) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem certificate34 : search [] 46 3145729 2097152 3 [] [(2795521, 2097152), (524287, 262144), (499711, 262144), (262111, 131072), (131071, 65536), (3571, 2048), (103, 64), (383, 256)] 35515996625286894717790618466403943395801211395466021226176590454456320 17766128541531311526999379944408979063844784675978525204778043832073945
    (genZ 3145729 [(2795521, 2097152), (524287, 262144), (499711, 262144), (262111, 131072), (131071, 65536), (3571, 2048), (103, 64), (383, 256)] 35515996625286894717790618466403943395801211395466021226176590454456320 7 (1) (2 * 2097152) []) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem certificate35 : search [] 51 1572865 1048576 3 [] [(1568767, 1048576), (1048573, 524288), (499711, 262144), (262111, 131072), (131071, 65536), (3571, 2048), (5503, 4096), (127, 64), (103, 64)] 14951531119492583219746252529857697232718367196370995691282069884764160 7479184351042149053419646479069906884282121389643499443202788883552395
    (genZ 1572865 [(1568767, 1048576), (1048573, 524288), (499711, 262144), (262111, 131072), (131071, 65536), (3571, 2048), (5503, 4096), (127, 64), (103, 64)] 14951531119492583219746252529857697232718367196370995691282069884764160 7 (1) (2 * 1048576) []) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem certificate36 : search [] 48 1572865 1048576 3 [] [(1568767, 1048576), (1397761, 1048576), (524287, 262144), (499711, 262144), (262111, 131072), (131071, 65536), (3571, 2048), (103, 64)] 19930574323456610698337896446639869574678458906223037839425551812526080 9969846827733524802810007965331199750976863104151534919581730020383015
    (genZ 1572865 [(1568767, 1048576), (1397761, 1048576), (524287, 262144), (499711, 262144), (262111, 131072), (131071, 65536), (3571, 2048), (103, 64)] 19930574323456610698337896446639869574678458906223037839425551812526080 7 (1) (2 * 1048576) []) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem certificate37 : search [(6666924638171824133455945858903288416557720039632040029192673995, 1572865, 13327741355798476656480486116331598236735391586127375970452111360, 1048576, 3, [], [(1397761, 1048576), (524287, 262144), (524221, 262144), (131071, 65536), (3571, 2048), (61, 32), (103, 64), (383, 256)]), (10458851363850898030369283817234135059378004793413436540476503605114165, 1572865, 20908134151253264627433579243745288702646906787785871346414217834004480, 1048576, 3, [], [(1568767, 1048576), (1397761, 1048576), (524287, 262144), (524221, 262144), (131071, 65536), (3571, 2048), (61, 32), (103, 64)]), (6990757168621744147090301517107797844815178175117087109530649748959135, 1572865, 13975123064415031861592369248946289289486576497031927130840852217200640, 1048576, 3, [], [(1397761, 1048576), (1048573, 524288), (524221, 262144), (131071, 65536), (3571, 2048), (61, 32), (103, 64), (383, 256)]), (7846026002404722767625088294843430816582500599347032427973787231669345, 1572865, 15684877582532820826039438704107689546639039863793537284026137533480960, 1048576, 3, [], [(1568767, 1048576), (1048573, 524288), (524221, 262144), (131071, 65536), (3571, 2048), (5503, 4096), (127, 64), (61, 32), (103, 64)]), (7478243299101533897996852557573583523435582819923075029186408087495585, 1572865, 14949648945851594849818840014852641599140334870178215223837412336599040, 1048576, 3, [], [(1495231, 1048576), (1048573, 524288), (524221, 262144), (131071, 65536), (3571, 2048), (5503, 4096), (127, 64), (103, 64)]), (5001396639784443940766913311437218412028364058746156967844037535, 1572865, 9998213618924417648778811592349977527995879482366759956874526720, 1048576, 3, [], [(1048573, 524288), (524221, 262144), (131071, 65536), (3571, 2048), (5503, 4096), (127, 64), (61, 32), (103, 64), (383, 256)])] 63 786433 524288 3 [] [(524287, 262144), (524221, 262144), (131071, 65536), (3571, 2048), (5503, 4096), (127, 64), (61, 32), (103, 64), (383, 256)] 9535057724990718488899030104074655225092248598922689249280 4769717167793223686635945529245191714862354894457664814795
    (genZ 786433 [(524287, 262144), (524221, 262144), (131071, 65536), (3571, 2048), (5503, 4096), (127, 64), (61, 32), (103, 64), (383, 256)] 9535057724990718488899030104074655225092248598922689249280 7 (1) (2 * 524288) []) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem certificate38 : search [] 52 786433 524288 3 [] [(499711, 262144), (524221, 262144), (131071, 65536), (3571, 2048), (5503, 4096), (127, 64), (103, 64), (383, 256)] 9088101894131778559731888067946155761416049445848188190720 4546136249106156745585023043418288069369605248011745746635
    (genZ 786433 [(499711, 262144), (524221, 262144), (131071, 65536), (3571, 2048), (5503, 4096), (127, 64), (103, 64), (383, 256)] 9088101894131778559731888067946155761416049445848188190720 7 (1) (2 * 524288) []) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem certificate39 : search [(7479184351042149053419646479069906884282121389643499443202788883552395, 1572865, 14951531119492583219746252529857697232718367196370995691282069884764160, 1048576, 3, [], [(1568767, 1048576), (1048573, 524288), (499711, 262144), (262111, 131072), (131071, 65536), (3571, 2048), (5503, 4096), (127, 64), (103, 64)]), (9969846827733524802810007965331199750976863104151534919581730020383015, 1572865, 19930574323456610698337896446639869574678458906223037839425551812526080, 1048576, 3, [], [(1568767, 1048576), (1397761, 1048576), (524287, 262144), (499711, 262144), (262111, 131072), (131071, 65536), (3571, 2048), (103, 64)]), (17766128541531311526999379944408979063844784675978525204778043832073945, 3145729, 35515996625286894717790618466403943395801211395466021226176590454456320, 2097152, 3, [], [(2795521, 2097152), (524287, 262144), (499711, 262144), (262111, 131072), (131071, 65536), (3571, 2048), (103, 64), (383, 256)])] 37 786433 524288 3 [] [(524287, 262144), (499711, 262144), (262111, 131072), (131071, 65536), (3571, 2048), (5503, 4096), (127, 64), (103, 64), (383, 256)] 9089246093965079522653975093314195344417627897846436986880 4546708612655959226495189960655227465182780214192743408345
    (genZ 786433 [(524287, 262144), (499711, 262144), (262111, 131072), (131071, 65536), (3571, 2048), (5503, 4096), (127, 64), (103, 64), (383, 256)] 9089246093965079522653975093314195344417627897846436986880 7 (1) (2 * 524288) []) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem certificate40 : search [] 36 786433 524288 3 [] [(524287, 262144), (262111, 131072), (131071, 65536), (3571, 2048), (5503, 4096), (127, 64), (61, 32), (103, 64), (383, 256)] 18188969034093797072421665065706237481624671606538240 9098676260190308451275216996734567510386563862297895
    (genZ 786433 [(524287, 262144), (262111, 131072), (131071, 65536), (3571, 2048), (5503, 4096), (127, 64), (61, 32), (103, 64), (383, 256)] 18188969034093797072421665065706237481624671606538240 7 (1) (2 * 524288) []) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem certificate41 : search [(4360896236299484621091726780851785510879588651580353801089478645, 1572865, 8717801745533236327824870824047953974302071566695135982785658880, 1048576, 3, [], [(1048573, 524288), (457087, 262144), (262111, 131072), (131071, 65536), (5503, 4096), (127, 64), (61, 32), (103, 64), (383, 256)]), (16250725712787836553411002720872798504246696777115164865845221980447065, 3145729, 32486584003304175470602023192502172609222880607891691034497081073991680, 2097152, 3, [], [(2795521, 2097152), (524287, 262144), (457087, 262144), (262111, 131072), (131071, 65536), (61, 32), (103, 64), (383, 256)])] 37 786433 524288 3 [] [(524287, 262144), (457087, 262144), (262111, 131072), (131071, 65536), (5503, 4096), (127, 64), (61, 32), (103, 64), (383, 256)] 8313959477855865516239074041553532678000857895289351045120 4158886635741607519068035111386413259620063316126157931865
    (genZ 786433 [(524287, 262144), (457087, 262144), (262111, 131072), (131071, 65536), (5503, 4096), (127, 64), (61, 32), (103, 64), (383, 256)] 8313959477855865516239074041553532678000857895289351045120 7 (1) (2 * 524288) []) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem certificate42 : search [] 52 786433 524288 3 [] [(457087, 262144), (524221, 262144), (131071, 65536), (5503, 4096), (127, 64), (61, 32), (103, 64), (383, 256)] 8312912874985804620082626099035789504102641539734600417280 4158363093258275019699829357062252059218117579957104862795
    (genZ 786433 [(457087, 262144), (524221, 262144), (131071, 65536), (5503, 4096), (127, 64), (61, 32), (103, 64), (383, 256)] 8312912874985804620082626099035789504102641539734600417280 7 (1) (2 * 524288) []) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem certificate43 : search [] 50 3145729 2097152 3 [] [(2795521, 2097152), (1048447, 524288), (524287, 262144), (210943, 131072), (131071, 65536), (3571, 2048), (61, 32), (383, 256)] 59969633645976232064466126262944363438811881536606560431085062570639360 29998548572046646730823907888227099600575200846488342224488908012325945
    (genZ 3145729 [(2795521, 2097152), (1048447, 524288), (524287, 262144), (210943, 131072), (131071, 65536), (3571, 2048), (61, 32), (383, 256)] 59969633645976232064466126262944363438811881536606560431085062570639360 7 (1) (2 * 2097152) []) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem certificate44 : search [(29998548572046646730823907888227099600575200846488342224488908012325945, 3145729, 59969633645976232064466126262944363438811881536606560431085062570639360, 2097152, 3, [], [(2795521, 2097152), (1048447, 524288), (524287, 262144), (210943, 131072), (131071, 65536), (3571, 2048), (61, 32), (383, 256)])] 47 1572865 1048576 3 [] [(1397761, 1048576), (1048447, 524288), (524287, 262144), (210943, 131072), (131071, 65536), (3571, 2048), (61, 32), (383, 256)] 21452034234027216406977346721987651479334407504790361310368890880 10730933007495435280516192827107040011709874777005195891745727545
    (genZ 1572865 [(1397761, 1048576), (1048447, 524288), (524287, 262144), (210943, 131072), (131071, 65536), (3571, 2048), (61, 32), (383, 256)] 21452034234027216406977346721987651479334407504790361310368890880 7 (1) (2 * 1048576) []) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem certificate45 : search [] 62 1572865 1048576 3 [] [(1568767, 1048576), (1048447, 524288), (1048573, 524288), (210943, 131072), (131071, 65536), (3571, 2048), (5503, 4096), (127, 64), (61, 32)] 25246027955864525764489573943858078933934292151249386167246773739847680 12628788230904608647363766097287771334279373181524339459683593836724395
    (genZ 1572865 [(1568767, 1048576), (1048447, 524288), (1048573, 524288), (210943, 131072), (131071, 65536), (3571, 2048), (5503, 4096), (127, 64), (61, 32)] 25246027955864525764489573943858078933934292151249386167246773739847680 7 (1) (2 * 1048576) []) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem certificate46 : search [] 50 1572865 1048576 3 [] [(1048447, 524288), (1048573, 524288), (210943, 131072), (131071, 65536), (3571, 2048), (5503, 4096), (127, 64), (61, 32), (383, 256)] 16092900897943179465981951406363515149425722701667414281300213760 8050136336947812292943289919591482568335114890563314666667257685
    (genZ 1572865 [(1048447, 524288), (1048573, 524288), (210943, 131072), (131071, 65536), (3571, 2048), (5503, 4096), (127, 64), (61, 32), (383, 256)] 16092900897943179465981951406363515149425722701667414281300213760 7 (1) (2 * 1048576) []) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem certificate47 : search [] 50 1572865 1048576 3 [] [(1568767, 1048576), (1397761, 1048576), (1048447, 524288), (524287, 262144), (210943, 131072), (131071, 65536), (3571, 2048), (61, 32)] 33653264841246408228341038262359124035932479792474965532144784208035840 16834333581369591518709546272802229838050065124298110143506269763587015
    (genZ 1572865 [(1568767, 1048576), (1397761, 1048576), (1048447, 524288), (524287, 262144), (210943, 131072), (131071, 65536), (3571, 2048), (61, 32)] 33653264841246408228341038262359124035932479792474965532144784208035840 7 (1) (2 * 1048576) []) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem certificate48 : search [] 48 1572865 1048576 3 [] [(1568767, 1048576), (1397761, 1048576), (1048573, 524288), (210943, 131072), (131071, 65536), (8191, 4096), (3571, 2048), (61, 32)] 33657309210991018402080480724761701225863241730552821415943551760465920 16836356693678799870234570811792157875384898747939230354521306088732885
    (genZ 1572865 [(1568767, 1048576), (1397761, 1048576), (1048573, 524288), (210943, 131072), (131071, 65536), (8191, 4096), (3571, 2048), (61, 32)] 33657309210991018402080480724761701225863241730552821415943551760465920 7 (1) (2 * 1048576) []) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem certificate49 : search [] 44 1572865 1048576 3 [] [(1397761, 1048576), (1048573, 524288), (210943, 131072), (131071, 65536), (8191, 4096), (3571, 2048), (61, 32), (383, 256)] 21454612288745702616371879541628654604035295040791768710187581440 10732222626864792458175478456515312902033825767586410444968122155
    (genZ 1572865 [(1397761, 1048576), (1048573, 524288), (210943, 131072), (131071, 65536), (8191, 4096), (3571, 2048), (61, 32), (383, 256)] 21454612288745702616371879541628654604035295040791768710187581440 7 (1) (2 * 1048576) []) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem certificate50 : search [] 43 1572865 1048576 3 [] [(1568767, 1048576), (1048447, 524288), (524287, 262144), (210943, 131072), (131071, 65536), (3571, 2048), (5503, 4096), (127, 64), (61, 32)] 24076534375127101916020780549449136573989334230344626289843896320 12043785440693789223414837209510230889293709814695151848925724615
    (genZ 1572865 [(1568767, 1048576), (1048447, 524288), (524287, 262144), (210943, 131072), (131071, 65536), (3571, 2048), (5503, 4096), (127, 64), (61, 32)] 24076534375127101916020780549449136573989334230344626289843896320 7 (1) (2 * 1048576) []) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem certificate51 : search [] 44 1572865 1048576 3 [] [(1495231, 1048576), (1397761, 1048576), (1048573, 524288), (210943, 131072), (131071, 65536), (8191, 4096), (3571, 2048)] 32079622841725814414482958190788496480900902274433157912071197771694080 16047151970589670492030178828013847825820939336293996076040130257942805
    (genZ 1572865 [(1495231, 1048576), (1397761, 1048576), (1048573, 524288), (210943, 131072), (131071, 65536), (8191, 4096), (3571, 2048)] 32079622841725814414482958190788496480900902274433157912071197771694080 7 (1) (2 * 1048576) []) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem certificate52 : search [] 24 1572865 1048576 3 [] [(1568767, 1048576), (1397761, 1048576), (524287, 262144), (210943, 131072), (131071, 65536), (8191, 4096), (3571, 2048), (61, 32)] 32098172576271220154305257163311031196523318078221299990218670080 16056446898478980357337611031174899482806536834287389008224802745
    (genZ 1572865 [(1568767, 1048576), (1397761, 1048576), (524287, 262144), (210943, 131072), (131071, 65536), (8191, 4096), (3571, 2048), (61, 32)] 32098172576271220154305257163311031196523318078221299990218670080 7 (1) (2 * 1048576) []) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem certificate53 : search [(10730933007495435280516192827107040011709874777005195891745727545, 1572865, 21452034234027216406977346721987651479334407504790361310368890880, 1048576, 3, [], [(1397761, 1048576), (1048447, 524288), (524287, 262144), (210943, 131072), (131071, 65536), (3571, 2048), (61, 32), (383, 256)]), (12628788230904608647363766097287771334279373181524339459683593836724395, 1572865, 25246027955864525764489573943858078933934292151249386167246773739847680, 1048576, 3, [], [(1568767, 1048576), (1048447, 524288), (1048573, 524288), (210943, 131072), (131071, 65536), (3571, 2048), (5503, 4096), (127, 64), (61, 32)]), (8050136336947812292943289919591482568335114890563314666667257685, 1572865, 16092900897943179465981951406363515149425722701667414281300213760, 1048576, 3, [], [(1048447, 524288), (1048573, 524288), (210943, 131072), (131071, 65536), (3571, 2048), (5503, 4096), (127, 64), (61, 32), (383, 256)]), (16834333581369591518709546272802229838050065124298110143506269763587015, 1572865, 33653264841246408228341038262359124035932479792474965532144784208035840, 1048576, 3, [], [(1568767, 1048576), (1397761, 1048576), (1048447, 524288), (524287, 262144), (210943, 131072), (131071, 65536), (3571, 2048), (61, 32)]), (16836356693678799870234570811792157875384898747939230354521306088732885, 1572865, 33657309210991018402080480724761701225863241730552821415943551760465920, 1048576, 3, [], [(1568767, 1048576), (1397761, 1048576), (1048573, 524288), (210943, 131072), (131071, 65536), (8191, 4096), (3571, 2048), (61, 32)]), (10732222626864792458175478456515312902033825767586410444968122155, 1572865, 21454612288745702616371879541628654604035295040791768710187581440, 1048576, 3, [], [(1397761, 1048576), (1048573, 524288), (210943, 131072), (131071, 65536), (8191, 4096), (3571, 2048), (61, 32), (383, 256)]), (12043785440693789223414837209510230889293709814695151848925724615, 1572865, 24076534375127101916020780549449136573989334230344626289843896320, 1048576, 3, [], [(1568767, 1048576), (1048447, 524288), (524287, 262144), (210943, 131072), (131071, 65536), (3571, 2048), (5503, 4096), (127, 64), (61, 32)]), (16047151970589670492030178828013847825820939336293996076040130257942805, 1572865, 32079622841725814414482958190788496480900902274433157912071197771694080, 1048576, 3, [], [(1495231, 1048576), (1397761, 1048576), (1048573, 524288), (210943, 131072), (131071, 65536), (8191, 4096), (3571, 2048)]), (16056446898478980357337611031174899482806536834287389008224802745, 1572865, 32098172576271220154305257163311031196523318078221299990218670080, 1048576, 3, [], [(1568767, 1048576), (1397761, 1048576), (524287, 262144), (210943, 131072), (131071, 65536), (8191, 4096), (3571, 2048), (61, 32)])] 48 786433 524288 3 [] [(524287, 262144), (210943, 131072), (131071, 65536), (8191, 4096), (3571, 2048), (5503, 4096), (127, 64), (61, 32), (383, 256)] 14638222912067673092589868894290748074578175464570880 7322478134657928265648324942265604550528108094680135
    (genZ 786433 [(524287, 262144), (210943, 131072), (131071, 65536), (8191, 4096), (3571, 2048), (5503, 4096), (127, 64), (61, 32), (383, 256)] 14638222912067673092589868894290748074578175464570880 7 (1) (2 * 524288) []) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem certificate54 : search [] 73 786433 524288 3 [] [(524287, 262144), (499711, 262144), (210943, 131072), (131071, 65536), (8191, 4096), (3571, 2048), (5503, 4096), (127, 64), (383, 256)] 7314895647835161056444268564903818301843609217751643586560 3659122871148047991555390105224487515548951424100704940985
    (genZ 786433 [(524287, 262144), (499711, 262144), (210943, 131072), (131071, 65536), (8191, 4096), (3571, 2048), (5503, 4096), (127, 64), (383, 256)] 7314895647835161056444268564903818301843609217751643586560 7 (1) (2 * 524288) []) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem certificate55 : search [] 47 786433 524288 3 [] [(457087, 262144), (210943, 131072), (131071, 65536), (8191, 4096), (5503, 4096), (127, 64), (61, 32), (383, 256)] 12761985844480874173251567827517641937089517720698880 6383926290631635835258924792881300484633876759624135
    (genZ 786433 [(457087, 262144), (210943, 131072), (131071, 65536), (8191, 4096), (5503, 4096), (127, 64), (61, 32), (383, 256)] 12761985844480874173251567827517641937089517720698880 7 (1) (2 * 524288) []) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem certificate56 : search [] 43 1572865 1048576 3 [] [(1568767, 1048576), (1048447, 524288), (1048573, 524288), (499711, 262144), (457087, 262144), (131071, 65536), (5503, 4096), (127, 64), (103, 64)] 27336661825386503514989500305470380450835092100219302714146955037948321464320 13674590877991233045829074118167228568883589345326578782667695073598195867605
    (genZ 1572865 [(1568767, 1048576), (1048447, 524288), (1048573, 524288), (499711, 262144), (457087, 262144), (131071, 65536), (5503, 4096), (127, 64), (103, 64)] 27336661825386503514989500305470380450835092100219302714146955037948321464320 7 (1) (2 * 1048576) []) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem certificate57 : search [(13674590877991233045829074118167228568883589345326578782667695073598195867605, 1572865, 27336661825386503514989500305470380450835092100219302714146955037948321464320, 1048576, 3, [], [(1568767, 1048576), (1048447, 524288), (1048573, 524288), (499711, 262144), (457087, 262144), (131071, 65536), (5503, 4096), (127, 64), (103, 64)])] 64 786433 524288 3 [] [(524287, 262144), (499711, 262144), (457087, 262144), (131071, 65536), (8191, 4096), (5503, 4096), (127, 64), (103, 64), (383, 256)] 15850420120400097167817040682810397546045830410552863621120 7928859909096048754005008921968234665382229131035013815865
    (genZ 786433 [(524287, 262144), (499711, 262144), (457087, 262144), (131071, 65536), (8191, 4096), (5503, 4096), (127, 64), (103, 64), (383, 256)] 15850420120400097167817040682810397546045830410552863621120 7 (1) (2 * 524288) []) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem certificate58 : search [(7322478134657928265648324942265604550528108094680135, 786433, 14638222912067673092589868894290748074578175464570880, 524288, 3, [], [(524287, 262144), (210943, 131072), (131071, 65536), (8191, 4096), (3571, 2048), (5503, 4096), (127, 64), (61, 32), (383, 256)]), (3659122871148047991555390105224487515548951424100704940985, 786433, 7314895647835161056444268564903818301843609217751643586560, 524288, 3, [], [(524287, 262144), (499711, 262144), (210943, 131072), (131071, 65536), (8191, 4096), (3571, 2048), (5503, 4096), (127, 64), (383, 256)]), (6383926290631635835258924792881300484633876759624135, 786433, 12761985844480874173251567827517641937089517720698880, 524288, 3, [], [(457087, 262144), (210943, 131072), (131071, 65536), (8191, 4096), (5503, 4096), (127, 64), (61, 32), (383, 256)])] 46 393217 262144 3 [] [(210943, 131072), (131071, 65536), (8191, 4096), (3571, 2048), (5503, 4096), (127, 64), (61, 32), (383, 256)] 27920194458136888680629480160314079426914549760 13966545298010304023651787937266429551997490105
    (genZ 393217 [(210943, 131072), (131071, 65536), (8191, 4096), (3571, 2048), (5503, 4096), (127, 64), (61, 32), (383, 256)] 27920194458136888680629480160314079426914549760 7 (1) (2 * 262144) []) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem certificate59 : search [(7928859909096048754005008921968234665382229131035013815865, 786433, 15850420120400097167817040682810397546045830410552863621120, 524288, 3, [], [(524287, 262144), (499711, 262144), (457087, 262144), (131071, 65536), (8191, 4096), (5503, 4096), (127, 64), (103, 64), (383, 256)])] 26 393217 262144 3 [] [(131071, 65536), (8191, 4096), (3571, 2048), (5503, 4096), (127, 64), (61, 32), (103, 64), (383, 256)] 132358324759826725010569061742993777623040 66210043936088441065367364346133455729735
    (genZ 393217 [(131071, 65536), (8191, 4096), (3571, 2048), (5503, 4096), (127, 64), (61, 32), (103, 64), (383, 256)] 132358324759826725010569061742993777623040 7 (1) (2 * 262144) []) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem certificate60 : search [(4769717167793223686635945529245191714862354894457664814795, 786433, 9535057724990718488899030104074655225092248598922689249280, 524288, 3, [], [(524287, 262144), (524221, 262144), (131071, 65536), (3571, 2048), (5503, 4096), (127, 64), (61, 32), (103, 64), (383, 256)]), (4546136249106156745585023043418288069369605248011745746635, 786433, 9088101894131778559731888067946155761416049445848188190720, 524288, 3, [], [(499711, 262144), (524221, 262144), (131071, 65536), (3571, 2048), (5503, 4096), (127, 64), (103, 64), (383, 256)]), (4546708612655959226495189960655227465182780214192743408345, 786433, 9089246093965079522653975093314195344417627897846436986880, 524288, 3, [], [(524287, 262144), (499711, 262144), (262111, 131072), (131071, 65536), (3571, 2048), (5503, 4096), (127, 64), (103, 64), (383, 256)]), (9098676260190308451275216996734567510386563862297895, 786433, 18188969034093797072421665065706237481624671606538240, 524288, 3, [], [(524287, 262144), (262111, 131072), (131071, 65536), (3571, 2048), (5503, 4096), (127, 64), (61, 32), (103, 64), (383, 256)]), (4158886635741607519068035111386413259620063316126157931865, 786433, 8313959477855865516239074041553532678000857895289351045120, 524288, 3, [], [(524287, 262144), (457087, 262144), (262111, 131072), (131071, 65536), (5503, 4096), (127, 64), (61, 32), (103, 64), (383, 256)]), (4158363093258275019699829357062252059218117579957104862795, 786433, 8312912874985804620082626099035789504102641539734600417280, 524288, 3, [], [(457087, 262144), (524221, 262144), (131071, 65536), (5503, 4096), (127, 64), (61, 32), (103, 64), (383, 256)])] 42 393217 262144 3 [] [(262111, 131072), (131071, 65536), (3571, 2048), (5503, 4096), (127, 64), (61, 32), (103, 64), (383, 256)] 34692705219447702545970277911579585040330260480 17354380826132077376084505236129386214776570585
    (genZ 393217 [(262111, 131072), (131071, 65536), (3571, 2048), (5503, 4096), (127, 64), (61, 32), (103, 64), (383, 256)] 34692705219447702545970277911579585040330260480 7 (1) (2 * 262144) []) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem certificate61 : search [] 40 196609 131072 3 [] [(8191, 4096), (3571, 2048), (5503, 4096), (127, 64), (61, 32), (103, 64), (383, 256)] 1009813879088033485493233198112440320 505146401081005264821107371929209785
    (genZ 196609 [(8191, 4096), (3571, 2048), (5503, 4096), (127, 64), (61, 32), (103, 64), (383, 256)] 1009813879088033485493233198112440320 7 (1) (2 * 131072) []) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem certificate62 : search [(505146401081005264821107371929209785, 196609, 1009813879088033485493233198112440320, 131072, 3, [], [(8191, 4096), (3571, 2048), (5503, 4096), (127, 64), (61, 32), (103, 64), (383, 256)]), (13966545298010304023651787937266429551997490105, 393217, 27920194458136888680629480160314079426914549760, 262144, 3, [], [(210943, 131072), (131071, 65536), (8191, 4096), (3571, 2048), (5503, 4096), (127, 64), (61, 32), (383, 256)]), (66210043936088441065367364346133455729735, 393217, 132358324759826725010569061742993777623040, 262144, 3, [], [(131071, 65536), (8191, 4096), (3571, 2048), (5503, 4096), (127, 64), (61, 32), (103, 64), (383, 256)]), (17354380826132077376084505236129386214776570585, 393217, 34692705219447702545970277911579585040330260480, 262144, 3, [], [(262111, 131072), (131071, 65536), (3571, 2048), (5503, 4096), (127, 64), (61, 32), (103, 64), (383, 256)]), (49528089186789323199915114495543231789895, 393217, 99010231216823507185640528608528548495360, 262144, 3, [], [(98047, 65536), (8191, 4096), (3571, 2048), (5503, 4096), (127, 64), (61, 32), (103, 64)]), (7136817321357298431985837510579165119718695400437314163595, 1572865, 14267109074435738071587681512548451984345454139011854499840, 1048576, 3, [], [(1048573, 524288), (262111, 131072), (98047, 65536), (3571, 2048), (5503, 4096), (127, 64), (61, 32), (103, 64)])] 77 12289 8192 2 [] [(8191, 4096), (3571, 2048), (5503, 4096), (127, 64), (61, 32), (103, 64), (383, 256)] 1009813879088033485493233198112440320 505146401081005264821107371929209785
    (genZ 12289 [(8191, 4096), (3571, 2048), (5503, 4096), (127, 64), (61, 32), (103, 64), (383, 256)] 1009813879088033485493233198112440320 7 (1) (2 * 8192) []) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem certificate63 : search [(505146401081005264821107371929209785, 12289, 1009813879088033485493233198112440320, 8192, 2, [], [(8191, 4096), (3571, 2048), (5503, 4096), (127, 64), (61, 32), (103, 64), (383, 256)])] 55 3073 2048 2 [] [(127, 64), (61, 32), (43, 32), (19, 16), (47, 32), (103, 64), (383, 256)] 6269913024016406198353920 3138274834491172636655395
    (genZ 3073 [(127, 64), (61, 32), (43, 32), (19, 16), (47, 32), (103, 64), (383, 256)] 6269913024016406198353920 7 (1) (2 * 2048) []) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem certificate64 : search [(3138274834491172636655395, 3073, 6269913024016406198353920, 2048, 2, [], [(127, 64), (61, 32), (43, 32), (19, 16), (47, 32), (103, 64), (383, 256)]), (95558136972054179844887742791515, 24577, 191024286438711428626508383518720, 16384, 2, [], [(15607, 8192), (127, 64), (43, 32), (19, 16), (47, 32), (103, 64), (383, 256)]), (80716532306182498423473769028035, 98305, 161357265018450248270879454658560, 65536, 3, [], [(13183, 8192), (1951, 1024), (127, 64), (43, 32), (19, 16), (47, 32), (383, 256)])] 78 13 8 1 [23, 137, 547, 13, 47, 103, 383] [(5, 4), (11, 8), (47, 32), (103, 64), (383, 256)] 28056093921902592 15994610474297455
    (genZ 13 [(5, 4), (11, 8), (47, 32), (103, 64), (383, 256)] 28056093921902592 7 (1) (2 * 8) []) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem root_false {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 13 (2 ^ Nat.log2 13) 1 (keepGe 13 x0) (mkOQ x0) (succProd x0) x0.prod → False := by
  have d0 : ∀ X, Inv P X 50331649 33554432 4 [] [(33554167, 16777216), (1048573, 524288), (770047, 524288), (499423, 262144), (98047, 65536), (127, 64), (43, 32), (19, 16), (103, 64)] 73046014631456320217940032824022842825690295805498309648145485414156320668385280 36539708505962730064604211091447457988738560168660402911433153284572778124852185 → False := by
    refine chunk_sound C [] ?_ 53 _ _ _ _ _ _ _ (by decide) certificate0
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d1 : ∀ X, Inv P X 786433 524288 3 [] [(524287, 262144), (770047, 524288), (499423, 262144), (131071, 65536), (98047, 65536), (127, 64), (43, 32), (19, 16), (103, 64)] 494987663464005910776949602969364590291440146856859213496320 247607307919905307966131960554836769709323333629249777590085 → False := by
    refine chunk_sound C [(36539708505962730064604211091447457988738560168660402911433153284572778124852185, 50331649, 73046014631456320217940032824022842825690295805498309648145485414156320668385280, 33554432, 4, [], [(33554167, 16777216), (1048573, 524288), (770047, 524288), (499423, 262144), (98047, 65536), (127, 64), (43, 32), (19, 16), (103, 64)])] ?_ 54 _ _ _ _ _ _ _ (by decide) certificate1
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact d0
  have d2 : ∀ X, Inv P X 98305 65536 3 [] [(98047, 65536), (15607, 8192), (127, 64), (43, 32), (19, 16), (47, 32), (103, 64)] 18729549236742778153971893987243458560 9369188655698996171251708517479671205 → False := by
    refine chunk_sound C [(247607307919905307966131960554836769709323333629249777590085, 786433, 494987663464005910776949602969364590291440146856859213496320, 524288, 3, [], [(524287, 262144), (770047, 524288), (499423, 262144), (131071, 65536), (98047, 65536), (127, 64), (43, 32), (19, 16), (103, 64)])] ?_ 54 _ _ _ _ _ _ _ (by decide) certificate2
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact d1
  have d3 : ∀ X, Inv P X 1572865 1048576 3 [] [(1048573, 524288), (500953, 262144), (131071, 65536), (1951, 1024), (127, 64), (43, 32), (47, 32), (383, 256)] 5824589212889530014063104729636257637429962954097295360 2913626311629165966895719624536610800918566563740039455 → False := by
    refine chunk_sound C [] ?_ 63 _ _ _ _ _ _ _ (by decide) certificate3
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d4 : ∀ X, Inv P X 1572865 1048576 3 [] [(1048573, 524288), (770047, 524288), (131071, 65536), (13183, 8192), (1951, 1024), (127, 64), (43, 32), (19, 16), (383, 256)] 8953343568884881263088558372319496243542656836509368320 4478721956732676249688390347428887615035620959867145545 → False := by
    refine chunk_sound C [] ?_ 39 _ _ _ _ _ _ _ (by decide) certificate4
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d5 : ∀ X, Inv P X 786433 524288 3 [] [(524287, 262144), (576031, 524288), (131071, 65536), (13183, 8192), (1951, 1024), (127, 64), (43, 32), (19, 16)] 6387265636479335424680994320542647125101636485120 3195097049348314571143975864324283589749395750045 → False := by
    refine chunk_sound C [] ?_ 91 _ _ _ _ _ _ _ (by decide) certificate5
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d6 : ∀ X, Inv P X 786433 524288 3 [] [(524287, 262144), (500953, 262144), (131071, 65536), (1951, 1024), (127, 64), (43, 32), (47, 32), (383, 256)] 5554771730835906682850332670499418865459150192640 2778658530812033083910914761811157450095097397835 → False := by
    refine chunk_sound C [(2913626311629165966895719624536610800918566563740039455, 1572865, 5824589212889530014063104729636257637429962954097295360, 1048576, 3, [], [(1048573, 524288), (500953, 262144), (131071, 65536), (1951, 1024), (127, 64), (43, 32), (47, 32), (383, 256)])] ?_ 44 _ _ _ _ _ _ _ (by decide) certificate6
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact d3
  have d7 : ∀ X, Inv P X 786433 524288 3 [] [(524287, 262144), (770047, 524288), (131071, 65536), (13183, 8192), (1951, 1024), (127, 64), (43, 32), (19, 16), (383, 256)] 8538590093674725163020023739211058297785999687680 4271254320617330648117384624083289971261534447165 → False := by
    refine chunk_sound C [(4478721956732676249688390347428887615035620959867145545, 1572865, 8953343568884881263088558372319496243542656836509368320, 1048576, 3, [], [(1048573, 524288), (770047, 524288), (131071, 65536), (13183, 8192), (1951, 1024), (127, 64), (43, 32), (19, 16), (383, 256)])] ?_ 48 _ _ _ _ _ _ _ (by decide) certificate7
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact d4
  have d8 : ∀ X, Inv P X 786433 524288 3 [] [(524287, 262144), (131071, 65536), (13183, 8192), (1951, 1024), (127, 64), (43, 32), (19, 16), (47, 32), (383, 256)] 11088386819619978446824124910669280743260160 5546744965719404981926278037682492070304195 → False := by
    refine chunk_sound C [] ?_ 41 _ _ _ _ _ _ _ (by decide) certificate8
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d9 : ∀ X, Inv P X 786433 524288 3 [] [(524287, 262144), (699007, 524288), (131071, 65536), (13183, 8192), (1951, 1024), (19, 16), (47, 32), (383, 256)] 7750871094008921894157637905557112593784797921280 3877213558252624118201341832286325734587124434365 → False := by
    refine chunk_sound C [] ?_ 30 _ _ _ _ _ _ _ (by decide) certificate9
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d10 : ∀ X, Inv P X 786433 524288 3 [] [(524287, 262144), (453643, 262144), (131071, 65536), (13183, 8192), (1951, 1024), (43, 32), (383, 256)] 5030180150399685502531083320975655193495512023040 2516242026483848034215982547848398750249005932385 → False := by
    refine chunk_sound C [] ?_ 42 _ _ _ _ _ _ _ (by decide) certificate10
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d11 : ∀ X, Inv P X 393217 262144 3 [] [(131071, 65536), (13183, 8192), (1951, 1024), (127, 64), (43, 32), (19, 16), (47, 32), (383, 256)] 21149419440498310941360711881006776320 10579596605903646250863130380273575485 → False := by
    refine chunk_sound C [(3195097049348314571143975864324283589749395750045, 786433, 6387265636479335424680994320542647125101636485120, 524288, 3, [], [(524287, 262144), (576031, 524288), (131071, 65536), (13183, 8192), (1951, 1024), (127, 64), (43, 32), (19, 16)]), (2778658530812033083910914761811157450095097397835, 786433, 5554771730835906682850332670499418865459150192640, 524288, 3, [], [(524287, 262144), (500953, 262144), (131071, 65536), (1951, 1024), (127, 64), (43, 32), (47, 32), (383, 256)]), (4271254320617330648117384624083289971261534447165, 786433, 8538590093674725163020023739211058297785999687680, 524288, 3, [], [(524287, 262144), (770047, 524288), (131071, 65536), (13183, 8192), (1951, 1024), (127, 64), (43, 32), (19, 16), (383, 256)]), (5546744965719404981926278037682492070304195, 786433, 11088386819619978446824124910669280743260160, 524288, 3, [], [(524287, 262144), (131071, 65536), (13183, 8192), (1951, 1024), (127, 64), (43, 32), (19, 16), (47, 32), (383, 256)]), (3877213558252624118201341832286325734587124434365, 786433, 7750871094008921894157637905557112593784797921280, 524288, 3, [], [(524287, 262144), (699007, 524288), (131071, 65536), (13183, 8192), (1951, 1024), (19, 16), (47, 32), (383, 256)]), (2516242026483848034215982547848398750249005932385, 786433, 5030180150399685502531083320975655193495512023040, 524288, 3, [], [(524287, 262144), (453643, 262144), (131071, 65536), (13183, 8192), (1951, 1024), (43, 32), (383, 256)])] ?_ 58 _ _ _ _ _ _ _ (by decide) certificate11
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact d5
    · exact d6
    · exact d7
    · exact d8
    · exact d9
    · exact d10
  have d12 : ∀ X, Inv P X 393217 262144 3 [] [(366787, 262144), (131071, 65536), (13183, 8192), (127, 64), (43, 32), (19, 16), (383, 256)] 7757353257741494473559812789410713472860160 3880458500289580697415335002789403931416695 → False := by
    refine chunk_sound C [] ?_ 53 _ _ _ _ _ _ _ (by decide) certificate12
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d13 : ∀ X, Inv P X 393217 262144 3 [] [(249727, 131072), (131071, 65536), (13183, 8192), (127, 64), (43, 32), (19, 16), (47, 32), (383, 256)] 5281602218036762194764127856620060236840960 2642010921602499867289296960474579185142595 → False := by
    refine chunk_sound C [] ?_ 67 _ _ _ _ _ _ _ (by decide) certificate13
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d14 : ∀ X, Inv P X 98305 65536 3 [] [(13183, 8192), (1951, 1024), (127, 64), (43, 32), (19, 16), (47, 32), (383, 256)] 161357265018450248270879454658560 80716532306182498423473769028035 → False := by
    refine chunk_sound C [(10579596605903646250863130380273575485, 393217, 21149419440498310941360711881006776320, 262144, 3, [], [(131071, 65536), (13183, 8192), (1951, 1024), (127, 64), (43, 32), (19, 16), (47, 32), (383, 256)]), (3880458500289580697415335002789403931416695, 393217, 7757353257741494473559812789410713472860160, 262144, 3, [], [(366787, 262144), (131071, 65536), (13183, 8192), (127, 64), (43, 32), (19, 16), (383, 256)]), (2642010921602499867289296960474579185142595, 393217, 5281602218036762194764127856620060236840960, 262144, 3, [], [(249727, 131072), (131071, 65536), (13183, 8192), (127, 64), (43, 32), (19, 16), (47, 32), (383, 256)])] ?_ 51 _ _ _ _ _ _ _ (by decide) certificate14
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact d11
    · exact d12
    · exact d13
  have d15 : ∀ X, Inv P X 24577 16384 2 [] [(15607, 8192), (127, 64), (43, 32), (19, 16), (47, 32), (103, 64), (383, 256)] 191024286438711428626508383518720 95558136972054179844887742791515 → False := by
    refine chunk_sound C [(9369188655698996171251708517479671205, 98305, 18729549236742778153971893987243458560, 65536, 3, [], [(98047, 65536), (15607, 8192), (127, 64), (43, 32), (19, 16), (47, 32), (103, 64)])] ?_ 34 _ _ _ _ _ _ _ (by decide) certificate15
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact d2
  have d16 : ∀ X, Inv P X 1572865 1048576 3 [] [(1048573, 524288), (262111, 131072), (98047, 65536), (3571, 2048), (5503, 4096), (127, 64), (61, 32), (103, 64)] 14267109074435738071587681512548451984345454139011854499840 7136817321357298431985837510579165119718695400437314163595 → False := by
    refine chunk_sound C [] ?_ 71 _ _ _ _ _ _ _ (by decide) certificate16
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d17 : ∀ X, Inv P X 393217 262144 3 [] [(98047, 65536), (8191, 4096), (3571, 2048), (5503, 4096), (127, 64), (61, 32), (103, 64)] 99010231216823507185640528608528548495360 49528089186789323199915114495543231789895 → False := by
    refine chunk_sound C [] ?_ 39 _ _ _ _ _ _ _ (by decide) certificate17
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d18 : ∀ X, Inv P X 50331649 33554432 4 [] [(7313407, 4194304), (1568767, 1048576), (1048573, 524288), (524221, 262144), (131071, 65536), (5503, 4096), (127, 64), (61, 32), (103, 64)] 114709909191116192091723439334130809591906327252186565921295026446459920711680 57381181488168716321808694111126010838010175960768782387970491356601209408415 → False := by
    refine chunk_sound C [] ?_ 31 _ _ _ _ _ _ _ (by decide) certificate18
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d19 : ∀ X, Inv P X 50331649 33554432 4 [] [(50200543, 33554432), (7995391, 4194304), (1048573, 524288), (524221, 262144), (131071, 65536), (3571, 2048), (5503, 4096), (127, 64), (103, 64)] 6295486807436126152638367071266737230877554578660708842980779160813346061572720558080 3149182756907520646678423215049408411139969972007791107387594858797101324812350969985 → False := by
    refine chunk_sound C [] ?_ 80 _ _ _ _ _ _ _ (by decide) certificate19
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d20 : ∀ X, Inv P X 12582913 8388608 4 [] [(7313407, 4194304), (1568767, 1048576), (1048573, 524288), (524221, 262144), (131071, 65536), (5503, 4096), (127, 64), (61, 32), (103, 64)] 114709909191116192091723439334130809591906327252186565921295026446459920711680 57381181488168716321808694111126010838010175960768782387970491356601209408415 → False := by
    refine chunk_sound C [(57381181488168716321808694111126010838010175960768782387970491356601209408415, 50331649, 114709909191116192091723439334130809591906327252186565921295026446459920711680, 33554432, 4, [], [(7313407, 4194304), (1568767, 1048576), (1048573, 524288), (524221, 262144), (131071, 65536), (5503, 4096), (127, 64), (61, 32), (103, 64)])] ?_ 50 _ _ _ _ _ _ _ (by decide) certificate20
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact d18
  have d21 : ∀ X, Inv P X 3145729 2097152 3 [] [(1048573, 524288), (524221, 262144), (131071, 65536), (3571, 2048), (5503, 4096), (127, 64), (61, 32), (103, 64), (383, 256)] 9998213618924417648778811592349977527995879482366759956874526720 5001396639784443940766913311437218412028364058746156967844037535 → False := by
    refine chunk_sound C [] ?_ 54 _ _ _ _ _ _ _ (by decide) certificate21
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d22 : ∀ X, Inv P X 3145729 2097152 3 [] [(1568767, 1048576), (1397761, 1048576), (524287, 262144), (524221, 262144), (131071, 65536), (3571, 2048), (61, 32), (103, 64)] 20908134151253264627433579243745288702646906787785871346414217834004480 10458851363850898030369283817234135059378004793413436540476503605114165 → False := by
    refine chunk_sound C [] ?_ 52 _ _ _ _ _ _ _ (by decide) certificate22
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d23 : ∀ X, Inv P X 6291457 4194304 3 [] [(4194271, 2097152), (2795521, 2097152), (524287, 262144), (524221, 262144), (3571, 2048), (61, 32), (103, 64), (383, 256)] 156270161725258464131872260806815100519484390288654164771266059402278590218240 78170842495046047317816666108743140584967798408190236737885262644042777433045 → False := by
    refine chunk_sound C [] ?_ 37 _ _ _ _ _ _ _ (by decide) certificate23
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d24 : ∀ X, Inv P X 6291457 4194304 3 [] [(4194271, 2097152), (5591041, 4194304), (524287, 262144), (524221, 262144), (3571, 2048), (61, 32), (103, 64), (383, 256)] 873713037552712533816791348805857113238659044448257558711068931292634493610969006080 437056385394344747441853010697293357479318944579926349401222756738611574382029349845 → False := by
    refine chunk_sound C [] ?_ 52 _ _ _ _ _ _ _ (by decide) certificate24
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d25 : ∀ X, Inv P X 3145729 2097152 3 [] [(2795521, 2097152), (524287, 262144), (524221, 262144), (131071, 65536), (3571, 2048), (61, 32), (103, 64), (383, 256)] 37257994170444469059677641508899542165954995357633974327670227253329920 18637527831426735973382899223427179737543854082912200174448733199176395 → False := by
    refine chunk_sound C [(78170842495046047317816666108743140584967798408190236737885262644042777433045, 6291457, 156270161725258464131872260806815100519484390288654164771266059402278590218240, 4194304, 3, [], [(4194271, 2097152), (2795521, 2097152), (524287, 262144), (524221, 262144), (3571, 2048), (61, 32), (103, 64), (383, 256)]), (437056385394344747441853010697293357479318944579926349401222756738611574382029349845, 6291457, 873713037552712533816791348805857113238659044448257558711068931292634493610969006080, 4194304, 3, [], [(4194271, 2097152), (5591041, 4194304), (524287, 262144), (524221, 262144), (3571, 2048), (61, 32), (103, 64), (383, 256)])] ?_ 34 _ _ _ _ _ _ _ (by decide) certificate25
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact d23
    · exact d24
  have d26 : ∀ X, Inv P X 1572865 1048576 3 [] [(1397761, 1048576), (524287, 262144), (524221, 262144), (131071, 65536), (3571, 2048), (61, 32), (103, 64), (383, 256)] 13327741355798476656480486116331598236735391586127375970452111360 6666924638171824133455945858903288416557720039632040029192673995 → False := by
    refine chunk_sound C [(18637527831426735973382899223427179737543854082912200174448733199176395, 3145729, 37257994170444469059677641508899542165954995357633974327670227253329920, 2097152, 3, [], [(2795521, 2097152), (524287, 262144), (524221, 262144), (131071, 65536), (3571, 2048), (61, 32), (103, 64), (383, 256)])] ?_ 51 _ _ _ _ _ _ _ (by decide) certificate26
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact d25
  have d27 : ∀ X, Inv P X 1572865 1048576 3 [] [(1568767, 1048576), (1397761, 1048576), (524287, 262144), (524221, 262144), (131071, 65536), (3571, 2048), (61, 32), (103, 64)] 20908134151253264627433579243745288702646906787785871346414217834004480 10458851363850898030369283817234135059378004793413436540476503605114165 → False := by
    refine chunk_sound C [(10458851363850898030369283817234135059378004793413436540476503605114165, 3145729, 20908134151253264627433579243745288702646906787785871346414217834004480, 2097152, 3, [], [(1568767, 1048576), (1397761, 1048576), (524287, 262144), (524221, 262144), (131071, 65536), (3571, 2048), (61, 32), (103, 64)])] ?_ 53 _ _ _ _ _ _ _ (by decide) certificate27
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact d22
  have d28 : ∀ X, Inv P X 1572865 1048576 3 [] [(1397761, 1048576), (1048573, 524288), (524221, 262144), (131071, 65536), (3571, 2048), (61, 32), (103, 64), (383, 256)] 13975123064415031861592369248946289289486576497031927130840852217200640 6990757168621744147090301517107797844815178175117087109530649748959135 → False := by
    refine chunk_sound C [] ?_ 66 _ _ _ _ _ _ _ (by decide) certificate28
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d29 : ∀ X, Inv P X 1572865 1048576 3 [] [(1568767, 1048576), (1048573, 524288), (524221, 262144), (131071, 65536), (3571, 2048), (5503, 4096), (127, 64), (61, 32), (103, 64)] 15684877582532820826039438704107689546639039863793537284026137533480960 7846026002404722767625088294843430816582500599347032427973787231669345 → False := by
    refine chunk_sound C [(57381181488168716321808694111126010838010175960768782387970491356601209408415, 12582913, 114709909191116192091723439334130809591906327252186565921295026446459920711680, 8388608, 4, [], [(7313407, 4194304), (1568767, 1048576), (1048573, 524288), (524221, 262144), (131071, 65536), (5503, 4096), (127, 64), (61, 32), (103, 64)]), (3149182756907520646678423215049408411139969972007791107387594858797101324812350969985, 50331649, 6295486807436126152638367071266737230877554578660708842980779160813346061572720558080, 33554432, 4, [], [(50200543, 33554432), (7995391, 4194304), (1048573, 524288), (524221, 262144), (131071, 65536), (3571, 2048), (5503, 4096), (127, 64), (103, 64)])] ?_ 54 _ _ _ _ _ _ _ (by decide) certificate29
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact d20
    · exact d19
  have d30 : ∀ X, Inv P X 1572865 1048576 3 [] [(1495231, 1048576), (1048573, 524288), (524221, 262144), (131071, 65536), (3571, 2048), (5503, 4096), (127, 64), (103, 64)] 14949648945851594849818840014852641599140334870178215223837412336599040 7478243299101533897996852557573583523435582819923075029186408087495585 → False := by
    refine chunk_sound C [] ?_ 61 _ _ _ _ _ _ _ (by decide) certificate30
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d31 : ∀ X, Inv P X 1572865 1048576 3 [] [(1048573, 524288), (524221, 262144), (131071, 65536), (3571, 2048), (5503, 4096), (127, 64), (61, 32), (103, 64), (383, 256)] 9998213618924417648778811592349977527995879482366759956874526720 5001396639784443940766913311437218412028364058746156967844037535 → False := by
    refine chunk_sound C [(5001396639784443940766913311437218412028364058746156967844037535, 3145729, 9998213618924417648778811592349977527995879482366759956874526720, 2097152, 3, [], [(1048573, 524288), (524221, 262144), (131071, 65536), (3571, 2048), (5503, 4096), (127, 64), (61, 32), (103, 64), (383, 256)])] ?_ 67 _ _ _ _ _ _ _ (by decide) certificate31
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact d21
  have d32 : ∀ X, Inv P X 3145729 2097152 3 [] [(2795521, 2097152), (524287, 262144), (457087, 262144), (262111, 131072), (131071, 65536), (61, 32), (103, 64), (383, 256)] 32486584003304175470602023192502172609222880607891691034497081073991680 16250725712787836553411002720872798504246696777115164865845221980447065 → False := by
    refine chunk_sound C [] ?_ 74 _ _ _ _ _ _ _ (by decide) certificate32
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d33 : ∀ X, Inv P X 1572865 1048576 3 [] [(1048573, 524288), (457087, 262144), (262111, 131072), (131071, 65536), (5503, 4096), (127, 64), (61, 32), (103, 64), (383, 256)] 8717801745533236327824870824047953974302071566695135982785658880 4360896236299484621091726780851785510879588651580353801089478645 → False := by
    refine chunk_sound C [] ?_ 49 _ _ _ _ _ _ _ (by decide) certificate33
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d34 : ∀ X, Inv P X 3145729 2097152 3 [] [(2795521, 2097152), (524287, 262144), (499711, 262144), (262111, 131072), (131071, 65536), (3571, 2048), (103, 64), (383, 256)] 35515996625286894717790618466403943395801211395466021226176590454456320 17766128541531311526999379944408979063844784675978525204778043832073945 → False := by
    refine chunk_sound C [] ?_ 46 _ _ _ _ _ _ _ (by decide) certificate34
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d35 : ∀ X, Inv P X 1572865 1048576 3 [] [(1568767, 1048576), (1048573, 524288), (499711, 262144), (262111, 131072), (131071, 65536), (3571, 2048), (5503, 4096), (127, 64), (103, 64)] 14951531119492583219746252529857697232718367196370995691282069884764160 7479184351042149053419646479069906884282121389643499443202788883552395 → False := by
    refine chunk_sound C [] ?_ 51 _ _ _ _ _ _ _ (by decide) certificate35
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d36 : ∀ X, Inv P X 1572865 1048576 3 [] [(1568767, 1048576), (1397761, 1048576), (524287, 262144), (499711, 262144), (262111, 131072), (131071, 65536), (3571, 2048), (103, 64)] 19930574323456610698337896446639869574678458906223037839425551812526080 9969846827733524802810007965331199750976863104151534919581730020383015 → False := by
    refine chunk_sound C [] ?_ 48 _ _ _ _ _ _ _ (by decide) certificate36
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d37 : ∀ X, Inv P X 786433 524288 3 [] [(524287, 262144), (524221, 262144), (131071, 65536), (3571, 2048), (5503, 4096), (127, 64), (61, 32), (103, 64), (383, 256)] 9535057724990718488899030104074655225092248598922689249280 4769717167793223686635945529245191714862354894457664814795 → False := by
    refine chunk_sound C [(6666924638171824133455945858903288416557720039632040029192673995, 1572865, 13327741355798476656480486116331598236735391586127375970452111360, 1048576, 3, [], [(1397761, 1048576), (524287, 262144), (524221, 262144), (131071, 65536), (3571, 2048), (61, 32), (103, 64), (383, 256)]), (10458851363850898030369283817234135059378004793413436540476503605114165, 1572865, 20908134151253264627433579243745288702646906787785871346414217834004480, 1048576, 3, [], [(1568767, 1048576), (1397761, 1048576), (524287, 262144), (524221, 262144), (131071, 65536), (3571, 2048), (61, 32), (103, 64)]), (6990757168621744147090301517107797844815178175117087109530649748959135, 1572865, 13975123064415031861592369248946289289486576497031927130840852217200640, 1048576, 3, [], [(1397761, 1048576), (1048573, 524288), (524221, 262144), (131071, 65536), (3571, 2048), (61, 32), (103, 64), (383, 256)]), (7846026002404722767625088294843430816582500599347032427973787231669345, 1572865, 15684877582532820826039438704107689546639039863793537284026137533480960, 1048576, 3, [], [(1568767, 1048576), (1048573, 524288), (524221, 262144), (131071, 65536), (3571, 2048), (5503, 4096), (127, 64), (61, 32), (103, 64)]), (7478243299101533897996852557573583523435582819923075029186408087495585, 1572865, 14949648945851594849818840014852641599140334870178215223837412336599040, 1048576, 3, [], [(1495231, 1048576), (1048573, 524288), (524221, 262144), (131071, 65536), (3571, 2048), (5503, 4096), (127, 64), (103, 64)]), (5001396639784443940766913311437218412028364058746156967844037535, 1572865, 9998213618924417648778811592349977527995879482366759956874526720, 1048576, 3, [], [(1048573, 524288), (524221, 262144), (131071, 65536), (3571, 2048), (5503, 4096), (127, 64), (61, 32), (103, 64), (383, 256)])] ?_ 63 _ _ _ _ _ _ _ (by decide) certificate37
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact d26
    · exact d27
    · exact d28
    · exact d29
    · exact d30
    · exact d31
  have d38 : ∀ X, Inv P X 786433 524288 3 [] [(499711, 262144), (524221, 262144), (131071, 65536), (3571, 2048), (5503, 4096), (127, 64), (103, 64), (383, 256)] 9088101894131778559731888067946155761416049445848188190720 4546136249106156745585023043418288069369605248011745746635 → False := by
    refine chunk_sound C [] ?_ 52 _ _ _ _ _ _ _ (by decide) certificate38
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d39 : ∀ X, Inv P X 786433 524288 3 [] [(524287, 262144), (499711, 262144), (262111, 131072), (131071, 65536), (3571, 2048), (5503, 4096), (127, 64), (103, 64), (383, 256)] 9089246093965079522653975093314195344417627897846436986880 4546708612655959226495189960655227465182780214192743408345 → False := by
    refine chunk_sound C [(7479184351042149053419646479069906884282121389643499443202788883552395, 1572865, 14951531119492583219746252529857697232718367196370995691282069884764160, 1048576, 3, [], [(1568767, 1048576), (1048573, 524288), (499711, 262144), (262111, 131072), (131071, 65536), (3571, 2048), (5503, 4096), (127, 64), (103, 64)]), (9969846827733524802810007965331199750976863104151534919581730020383015, 1572865, 19930574323456610698337896446639869574678458906223037839425551812526080, 1048576, 3, [], [(1568767, 1048576), (1397761, 1048576), (524287, 262144), (499711, 262144), (262111, 131072), (131071, 65536), (3571, 2048), (103, 64)]), (17766128541531311526999379944408979063844784675978525204778043832073945, 3145729, 35515996625286894717790618466403943395801211395466021226176590454456320, 2097152, 3, [], [(2795521, 2097152), (524287, 262144), (499711, 262144), (262111, 131072), (131071, 65536), (3571, 2048), (103, 64), (383, 256)])] ?_ 37 _ _ _ _ _ _ _ (by decide) certificate39
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact d35
    · exact d36
    · exact d34
  have d40 : ∀ X, Inv P X 786433 524288 3 [] [(524287, 262144), (262111, 131072), (131071, 65536), (3571, 2048), (5503, 4096), (127, 64), (61, 32), (103, 64), (383, 256)] 18188969034093797072421665065706237481624671606538240 9098676260190308451275216996734567510386563862297895 → False := by
    refine chunk_sound C [] ?_ 36 _ _ _ _ _ _ _ (by decide) certificate40
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d41 : ∀ X, Inv P X 786433 524288 3 [] [(524287, 262144), (457087, 262144), (262111, 131072), (131071, 65536), (5503, 4096), (127, 64), (61, 32), (103, 64), (383, 256)] 8313959477855865516239074041553532678000857895289351045120 4158886635741607519068035111386413259620063316126157931865 → False := by
    refine chunk_sound C [(4360896236299484621091726780851785510879588651580353801089478645, 1572865, 8717801745533236327824870824047953974302071566695135982785658880, 1048576, 3, [], [(1048573, 524288), (457087, 262144), (262111, 131072), (131071, 65536), (5503, 4096), (127, 64), (61, 32), (103, 64), (383, 256)]), (16250725712787836553411002720872798504246696777115164865845221980447065, 3145729, 32486584003304175470602023192502172609222880607891691034497081073991680, 2097152, 3, [], [(2795521, 2097152), (524287, 262144), (457087, 262144), (262111, 131072), (131071, 65536), (61, 32), (103, 64), (383, 256)])] ?_ 37 _ _ _ _ _ _ _ (by decide) certificate41
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact d33
    · exact d32
  have d42 : ∀ X, Inv P X 786433 524288 3 [] [(457087, 262144), (524221, 262144), (131071, 65536), (5503, 4096), (127, 64), (61, 32), (103, 64), (383, 256)] 8312912874985804620082626099035789504102641539734600417280 4158363093258275019699829357062252059218117579957104862795 → False := by
    refine chunk_sound C [] ?_ 52 _ _ _ _ _ _ _ (by decide) certificate42
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d43 : ∀ X, Inv P X 3145729 2097152 3 [] [(2795521, 2097152), (1048447, 524288), (524287, 262144), (210943, 131072), (131071, 65536), (3571, 2048), (61, 32), (383, 256)] 59969633645976232064466126262944363438811881536606560431085062570639360 29998548572046646730823907888227099600575200846488342224488908012325945 → False := by
    refine chunk_sound C [] ?_ 50 _ _ _ _ _ _ _ (by decide) certificate43
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d44 : ∀ X, Inv P X 1572865 1048576 3 [] [(1397761, 1048576), (1048447, 524288), (524287, 262144), (210943, 131072), (131071, 65536), (3571, 2048), (61, 32), (383, 256)] 21452034234027216406977346721987651479334407504790361310368890880 10730933007495435280516192827107040011709874777005195891745727545 → False := by
    refine chunk_sound C [(29998548572046646730823907888227099600575200846488342224488908012325945, 3145729, 59969633645976232064466126262944363438811881536606560431085062570639360, 2097152, 3, [], [(2795521, 2097152), (1048447, 524288), (524287, 262144), (210943, 131072), (131071, 65536), (3571, 2048), (61, 32), (383, 256)])] ?_ 47 _ _ _ _ _ _ _ (by decide) certificate44
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact d43
  have d45 : ∀ X, Inv P X 1572865 1048576 3 [] [(1568767, 1048576), (1048447, 524288), (1048573, 524288), (210943, 131072), (131071, 65536), (3571, 2048), (5503, 4096), (127, 64), (61, 32)] 25246027955864525764489573943858078933934292151249386167246773739847680 12628788230904608647363766097287771334279373181524339459683593836724395 → False := by
    refine chunk_sound C [] ?_ 62 _ _ _ _ _ _ _ (by decide) certificate45
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d46 : ∀ X, Inv P X 1572865 1048576 3 [] [(1048447, 524288), (1048573, 524288), (210943, 131072), (131071, 65536), (3571, 2048), (5503, 4096), (127, 64), (61, 32), (383, 256)] 16092900897943179465981951406363515149425722701667414281300213760 8050136336947812292943289919591482568335114890563314666667257685 → False := by
    refine chunk_sound C [] ?_ 50 _ _ _ _ _ _ _ (by decide) certificate46
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d47 : ∀ X, Inv P X 1572865 1048576 3 [] [(1568767, 1048576), (1397761, 1048576), (1048447, 524288), (524287, 262144), (210943, 131072), (131071, 65536), (3571, 2048), (61, 32)] 33653264841246408228341038262359124035932479792474965532144784208035840 16834333581369591518709546272802229838050065124298110143506269763587015 → False := by
    refine chunk_sound C [] ?_ 50 _ _ _ _ _ _ _ (by decide) certificate47
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d48 : ∀ X, Inv P X 1572865 1048576 3 [] [(1568767, 1048576), (1397761, 1048576), (1048573, 524288), (210943, 131072), (131071, 65536), (8191, 4096), (3571, 2048), (61, 32)] 33657309210991018402080480724761701225863241730552821415943551760465920 16836356693678799870234570811792157875384898747939230354521306088732885 → False := by
    refine chunk_sound C [] ?_ 48 _ _ _ _ _ _ _ (by decide) certificate48
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d49 : ∀ X, Inv P X 1572865 1048576 3 [] [(1397761, 1048576), (1048573, 524288), (210943, 131072), (131071, 65536), (8191, 4096), (3571, 2048), (61, 32), (383, 256)] 21454612288745702616371879541628654604035295040791768710187581440 10732222626864792458175478456515312902033825767586410444968122155 → False := by
    refine chunk_sound C [] ?_ 44 _ _ _ _ _ _ _ (by decide) certificate49
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d50 : ∀ X, Inv P X 1572865 1048576 3 [] [(1568767, 1048576), (1048447, 524288), (524287, 262144), (210943, 131072), (131071, 65536), (3571, 2048), (5503, 4096), (127, 64), (61, 32)] 24076534375127101916020780549449136573989334230344626289843896320 12043785440693789223414837209510230889293709814695151848925724615 → False := by
    refine chunk_sound C [] ?_ 43 _ _ _ _ _ _ _ (by decide) certificate50
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d51 : ∀ X, Inv P X 1572865 1048576 3 [] [(1495231, 1048576), (1397761, 1048576), (1048573, 524288), (210943, 131072), (131071, 65536), (8191, 4096), (3571, 2048)] 32079622841725814414482958190788496480900902274433157912071197771694080 16047151970589670492030178828013847825820939336293996076040130257942805 → False := by
    refine chunk_sound C [] ?_ 44 _ _ _ _ _ _ _ (by decide) certificate51
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d52 : ∀ X, Inv P X 1572865 1048576 3 [] [(1568767, 1048576), (1397761, 1048576), (524287, 262144), (210943, 131072), (131071, 65536), (8191, 4096), (3571, 2048), (61, 32)] 32098172576271220154305257163311031196523318078221299990218670080 16056446898478980357337611031174899482806536834287389008224802745 → False := by
    refine chunk_sound C [] ?_ 24 _ _ _ _ _ _ _ (by decide) certificate52
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d53 : ∀ X, Inv P X 786433 524288 3 [] [(524287, 262144), (210943, 131072), (131071, 65536), (8191, 4096), (3571, 2048), (5503, 4096), (127, 64), (61, 32), (383, 256)] 14638222912067673092589868894290748074578175464570880 7322478134657928265648324942265604550528108094680135 → False := by
    refine chunk_sound C [(10730933007495435280516192827107040011709874777005195891745727545, 1572865, 21452034234027216406977346721987651479334407504790361310368890880, 1048576, 3, [], [(1397761, 1048576), (1048447, 524288), (524287, 262144), (210943, 131072), (131071, 65536), (3571, 2048), (61, 32), (383, 256)]), (12628788230904608647363766097287771334279373181524339459683593836724395, 1572865, 25246027955864525764489573943858078933934292151249386167246773739847680, 1048576, 3, [], [(1568767, 1048576), (1048447, 524288), (1048573, 524288), (210943, 131072), (131071, 65536), (3571, 2048), (5503, 4096), (127, 64), (61, 32)]), (8050136336947812292943289919591482568335114890563314666667257685, 1572865, 16092900897943179465981951406363515149425722701667414281300213760, 1048576, 3, [], [(1048447, 524288), (1048573, 524288), (210943, 131072), (131071, 65536), (3571, 2048), (5503, 4096), (127, 64), (61, 32), (383, 256)]), (16834333581369591518709546272802229838050065124298110143506269763587015, 1572865, 33653264841246408228341038262359124035932479792474965532144784208035840, 1048576, 3, [], [(1568767, 1048576), (1397761, 1048576), (1048447, 524288), (524287, 262144), (210943, 131072), (131071, 65536), (3571, 2048), (61, 32)]), (16836356693678799870234570811792157875384898747939230354521306088732885, 1572865, 33657309210991018402080480724761701225863241730552821415943551760465920, 1048576, 3, [], [(1568767, 1048576), (1397761, 1048576), (1048573, 524288), (210943, 131072), (131071, 65536), (8191, 4096), (3571, 2048), (61, 32)]), (10732222626864792458175478456515312902033825767586410444968122155, 1572865, 21454612288745702616371879541628654604035295040791768710187581440, 1048576, 3, [], [(1397761, 1048576), (1048573, 524288), (210943, 131072), (131071, 65536), (8191, 4096), (3571, 2048), (61, 32), (383, 256)]), (12043785440693789223414837209510230889293709814695151848925724615, 1572865, 24076534375127101916020780549449136573989334230344626289843896320, 1048576, 3, [], [(1568767, 1048576), (1048447, 524288), (524287, 262144), (210943, 131072), (131071, 65536), (3571, 2048), (5503, 4096), (127, 64), (61, 32)]), (16047151970589670492030178828013847825820939336293996076040130257942805, 1572865, 32079622841725814414482958190788496480900902274433157912071197771694080, 1048576, 3, [], [(1495231, 1048576), (1397761, 1048576), (1048573, 524288), (210943, 131072), (131071, 65536), (8191, 4096), (3571, 2048)]), (16056446898478980357337611031174899482806536834287389008224802745, 1572865, 32098172576271220154305257163311031196523318078221299990218670080, 1048576, 3, [], [(1568767, 1048576), (1397761, 1048576), (524287, 262144), (210943, 131072), (131071, 65536), (8191, 4096), (3571, 2048), (61, 32)])] ?_ 48 _ _ _ _ _ _ _ (by decide) certificate53
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact d44
    · exact d45
    · exact d46
    · exact d47
    · exact d48
    · exact d49
    · exact d50
    · exact d51
    · exact d52
  have d54 : ∀ X, Inv P X 786433 524288 3 [] [(524287, 262144), (499711, 262144), (210943, 131072), (131071, 65536), (8191, 4096), (3571, 2048), (5503, 4096), (127, 64), (383, 256)] 7314895647835161056444268564903818301843609217751643586560 3659122871148047991555390105224487515548951424100704940985 → False := by
    refine chunk_sound C [] ?_ 73 _ _ _ _ _ _ _ (by decide) certificate54
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d55 : ∀ X, Inv P X 786433 524288 3 [] [(457087, 262144), (210943, 131072), (131071, 65536), (8191, 4096), (5503, 4096), (127, 64), (61, 32), (383, 256)] 12761985844480874173251567827517641937089517720698880 6383926290631635835258924792881300484633876759624135 → False := by
    refine chunk_sound C [] ?_ 47 _ _ _ _ _ _ _ (by decide) certificate55
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d56 : ∀ X, Inv P X 1572865 1048576 3 [] [(1568767, 1048576), (1048447, 524288), (1048573, 524288), (499711, 262144), (457087, 262144), (131071, 65536), (5503, 4096), (127, 64), (103, 64)] 27336661825386503514989500305470380450835092100219302714146955037948321464320 13674590877991233045829074118167228568883589345326578782667695073598195867605 → False := by
    refine chunk_sound C [] ?_ 43 _ _ _ _ _ _ _ (by decide) certificate56
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d57 : ∀ X, Inv P X 786433 524288 3 [] [(524287, 262144), (499711, 262144), (457087, 262144), (131071, 65536), (8191, 4096), (5503, 4096), (127, 64), (103, 64), (383, 256)] 15850420120400097167817040682810397546045830410552863621120 7928859909096048754005008921968234665382229131035013815865 → False := by
    refine chunk_sound C [(13674590877991233045829074118167228568883589345326578782667695073598195867605, 1572865, 27336661825386503514989500305470380450835092100219302714146955037948321464320, 1048576, 3, [], [(1568767, 1048576), (1048447, 524288), (1048573, 524288), (499711, 262144), (457087, 262144), (131071, 65536), (5503, 4096), (127, 64), (103, 64)])] ?_ 64 _ _ _ _ _ _ _ (by decide) certificate57
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact d56
  have d58 : ∀ X, Inv P X 393217 262144 3 [] [(210943, 131072), (131071, 65536), (8191, 4096), (3571, 2048), (5503, 4096), (127, 64), (61, 32), (383, 256)] 27920194458136888680629480160314079426914549760 13966545298010304023651787937266429551997490105 → False := by
    refine chunk_sound C [(7322478134657928265648324942265604550528108094680135, 786433, 14638222912067673092589868894290748074578175464570880, 524288, 3, [], [(524287, 262144), (210943, 131072), (131071, 65536), (8191, 4096), (3571, 2048), (5503, 4096), (127, 64), (61, 32), (383, 256)]), (3659122871148047991555390105224487515548951424100704940985, 786433, 7314895647835161056444268564903818301843609217751643586560, 524288, 3, [], [(524287, 262144), (499711, 262144), (210943, 131072), (131071, 65536), (8191, 4096), (3571, 2048), (5503, 4096), (127, 64), (383, 256)]), (6383926290631635835258924792881300484633876759624135, 786433, 12761985844480874173251567827517641937089517720698880, 524288, 3, [], [(457087, 262144), (210943, 131072), (131071, 65536), (8191, 4096), (5503, 4096), (127, 64), (61, 32), (383, 256)])] ?_ 46 _ _ _ _ _ _ _ (by decide) certificate58
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact d53
    · exact d54
    · exact d55
  have d59 : ∀ X, Inv P X 393217 262144 3 [] [(131071, 65536), (8191, 4096), (3571, 2048), (5503, 4096), (127, 64), (61, 32), (103, 64), (383, 256)] 132358324759826725010569061742993777623040 66210043936088441065367364346133455729735 → False := by
    refine chunk_sound C [(7928859909096048754005008921968234665382229131035013815865, 786433, 15850420120400097167817040682810397546045830410552863621120, 524288, 3, [], [(524287, 262144), (499711, 262144), (457087, 262144), (131071, 65536), (8191, 4096), (5503, 4096), (127, 64), (103, 64), (383, 256)])] ?_ 26 _ _ _ _ _ _ _ (by decide) certificate59
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact d57
  have d60 : ∀ X, Inv P X 393217 262144 3 [] [(262111, 131072), (131071, 65536), (3571, 2048), (5503, 4096), (127, 64), (61, 32), (103, 64), (383, 256)] 34692705219447702545970277911579585040330260480 17354380826132077376084505236129386214776570585 → False := by
    refine chunk_sound C [(4769717167793223686635945529245191714862354894457664814795, 786433, 9535057724990718488899030104074655225092248598922689249280, 524288, 3, [], [(524287, 262144), (524221, 262144), (131071, 65536), (3571, 2048), (5503, 4096), (127, 64), (61, 32), (103, 64), (383, 256)]), (4546136249106156745585023043418288069369605248011745746635, 786433, 9088101894131778559731888067946155761416049445848188190720, 524288, 3, [], [(499711, 262144), (524221, 262144), (131071, 65536), (3571, 2048), (5503, 4096), (127, 64), (103, 64), (383, 256)]), (4546708612655959226495189960655227465182780214192743408345, 786433, 9089246093965079522653975093314195344417627897846436986880, 524288, 3, [], [(524287, 262144), (499711, 262144), (262111, 131072), (131071, 65536), (3571, 2048), (5503, 4096), (127, 64), (103, 64), (383, 256)]), (9098676260190308451275216996734567510386563862297895, 786433, 18188969034093797072421665065706237481624671606538240, 524288, 3, [], [(524287, 262144), (262111, 131072), (131071, 65536), (3571, 2048), (5503, 4096), (127, 64), (61, 32), (103, 64), (383, 256)]), (4158886635741607519068035111386413259620063316126157931865, 786433, 8313959477855865516239074041553532678000857895289351045120, 524288, 3, [], [(524287, 262144), (457087, 262144), (262111, 131072), (131071, 65536), (5503, 4096), (127, 64), (61, 32), (103, 64), (383, 256)]), (4158363093258275019699829357062252059218117579957104862795, 786433, 8312912874985804620082626099035789504102641539734600417280, 524288, 3, [], [(457087, 262144), (524221, 262144), (131071, 65536), (5503, 4096), (127, 64), (61, 32), (103, 64), (383, 256)])] ?_ 42 _ _ _ _ _ _ _ (by decide) certificate60
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact d37
    · exact d38
    · exact d39
    · exact d40
    · exact d41
    · exact d42
  have d61 : ∀ X, Inv P X 196609 131072 3 [] [(8191, 4096), (3571, 2048), (5503, 4096), (127, 64), (61, 32), (103, 64), (383, 256)] 1009813879088033485493233198112440320 505146401081005264821107371929209785 → False := by
    refine chunk_sound C [] ?_ 40 _ _ _ _ _ _ _ (by decide) certificate61
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d62 : ∀ X, Inv P X 12289 8192 2 [] [(8191, 4096), (3571, 2048), (5503, 4096), (127, 64), (61, 32), (103, 64), (383, 256)] 1009813879088033485493233198112440320 505146401081005264821107371929209785 → False := by
    refine chunk_sound C [(505146401081005264821107371929209785, 196609, 1009813879088033485493233198112440320, 131072, 3, [], [(8191, 4096), (3571, 2048), (5503, 4096), (127, 64), (61, 32), (103, 64), (383, 256)]), (13966545298010304023651787937266429551997490105, 393217, 27920194458136888680629480160314079426914549760, 262144, 3, [], [(210943, 131072), (131071, 65536), (8191, 4096), (3571, 2048), (5503, 4096), (127, 64), (61, 32), (383, 256)]), (66210043936088441065367364346133455729735, 393217, 132358324759826725010569061742993777623040, 262144, 3, [], [(131071, 65536), (8191, 4096), (3571, 2048), (5503, 4096), (127, 64), (61, 32), (103, 64), (383, 256)]), (17354380826132077376084505236129386214776570585, 393217, 34692705219447702545970277911579585040330260480, 262144, 3, [], [(262111, 131072), (131071, 65536), (3571, 2048), (5503, 4096), (127, 64), (61, 32), (103, 64), (383, 256)]), (49528089186789323199915114495543231789895, 393217, 99010231216823507185640528608528548495360, 262144, 3, [], [(98047, 65536), (8191, 4096), (3571, 2048), (5503, 4096), (127, 64), (61, 32), (103, 64)]), (7136817321357298431985837510579165119718695400437314163595, 1572865, 14267109074435738071587681512548451984345454139011854499840, 1048576, 3, [], [(1048573, 524288), (262111, 131072), (98047, 65536), (3571, 2048), (5503, 4096), (127, 64), (61, 32), (103, 64)])] ?_ 77 _ _ _ _ _ _ _ (by decide) certificate62
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact d61
    · exact d58
    · exact d59
    · exact d60
    · exact d17
    · exact d16
  have d63 : ∀ X, Inv P X 3073 2048 2 [] [(127, 64), (61, 32), (43, 32), (19, 16), (47, 32), (103, 64), (383, 256)] 6269913024016406198353920 3138274834491172636655395 → False := by
    refine chunk_sound C [(505146401081005264821107371929209785, 12289, 1009813879088033485493233198112440320, 8192, 2, [], [(8191, 4096), (3571, 2048), (5503, 4096), (127, 64), (61, 32), (103, 64), (383, 256)])] ?_ 55 _ _ _ _ _ _ _ (by decide) certificate63
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact d62
  refine chunk_sound C [(3138274834491172636655395, 3073, 6269913024016406198353920, 2048, 2, [], [(127, 64), (61, 32), (43, 32), (19, 16), (47, 32), (103, 64), (383, 256)]), (95558136972054179844887742791515, 24577, 191024286438711428626508383518720, 16384, 2, [], [(15607, 8192), (127, 64), (43, 32), (19, 16), (47, 32), (103, 64), (383, 256)]), (80716532306182498423473769028035, 98305, 161357265018450248270879454658560, 65536, 3, [], [(13183, 8192), (1951, 1024), (127, 64), (43, 32), (19, 16), (47, 32), (383, 256)])] ?_ 78 _ _ _ _ _ _ _ (by decide) certificate64
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d63
  · exact d15
  · exact d14

theorem result : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  refine ⟨255, ?_⟩
  intro R hR _ho _hv hw he h47 h37 h103 h751 h151 h383
  let b := ∑ x ∈ R, (x+1).factorization 2
  change (2^(b+13)+1)*(∏ x ∈ R, (x+1)) = 2^b*10395*(∏ x ∈ R, x) at he
  change b+13 ≤ 255
  by_contra! hbig
  let D : Finset ℕ := {5,7,11,23,137,547}
  let P := D ∪ R
  have dis : Disjoint D R := by
    refine Finset.disjoint_left.mpr (fun x hx h => (hR x h).2 ?_)
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    tauto
  have hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := by
    intro p h
    rcases Finset.mem_union.mp h with hd | hr
    · simp only [D, Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
    · exact ⟨(hR p hr).1, fun e => (hR p hr).2 (e.symm ▸ (Finset.mem_insert_self 2 _))⟩
  have h3P : 3 ∉ P := fun h => (Finset.mem_union.mp h).elim (by decide) (fun hr => (hR 3 hr).2 (by decide))
  have E : (2^(b+13)+1)*(1+3^7)*(∏ p ∈ P, (p+1)) = 2^(b+13+1)*3^7*(∏ p ∈ P,p) := by
    simp only [P, Finset.prod_union dis]
    calc
      _ = ((2^(b+13)+1)*(∏ p ∈ R,(p+1)))*((1+3^7)*∏ p ∈ D,(p+1)) := by ring
      _ = _ := by
        rw [he]
        simp only [show (∏ p ∈ D,(p+1)) = 1045426176 from by dsimp [D]; decide +kernel,
          show (∏ p ∈ D,p) = 663584845 from by dsimp [D]; decide +kernel, pow_add]
        ring
  have hled : ¬ 3^7 ∣ ∏ p ∈ P,(p+1) := by
    have hpos : (∏ p ∈ P,(p+1)) ≠ 0 := (Finset.prod_pos (fun x _ => Nat.succ_pos x)).ne'
    intro h
    have hh := (Nat.prime_three.pow_dvd_iff_le_factorization hpos).mp h
    rw [Nat.factorization_prod_apply (fun x _ => Nat.succ_ne_zero x)] at hh
    change 7 ≤ ∑ x ∈ D ∪ R, (x+1).factorization 3 at hh
    rw [Finset.sum_union dis, hw] at hh
    exact (by dsimp [D]; decide +kernel : ¬ 7 ≤ (∑ x ∈ D, (x+1).factorization 3) + 2) hh
  have hb : ∀ v ∈ BADL, v ∉ P := by
    intro v hv h
    have hr : v ∈ R := by
      rcases Finset.mem_union.mp h with hd | hr
      · simp only [BADL, List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl <;> exact absurd hd (by decide)
      · exact hr
    simp only [BADL, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact (hR 3 hr).2 (by decide)
    · exact (hR 17 hr).2 (by decide)
    · exact h37 hr
    · exact h751 hr
    · exact h151 hr
  have hn3 : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, _, S3, _, _, S6, _, S8⟩ := facts hp (prime_dvd_prime_pow (z := 3) (e := 7) (by norm_num)) E
  have h547 := S8 547 (by norm_num) (by norm_num) (hn3 (by norm_num)) (by norm_num)
  have C : Ctx P (b+13) := {
    hP := hp, hz := h3P, hb := hb, E := E
    s1 := fun c hc hc2 hcz => S1 c hc hc2 (hn3 hcz)
    s3 := fun c hc hc2 hcz => S3 c hc hc2 (hn3 hcz)
    s6 := fun c hc hc2 hcz => S6 c hc hc2 (hn3 hcz)
    hc547 := h547, led := hled, hm := by omega }
  have h13 : 13 ∈ P :=
    C.s1 13 (by norm_num) (by decide) (by decide) 103 (Finset.mem_union_right _ h103) (by decide)
  apply root_false C x0
  apply inv_root C _ (by decide +kernel) _ (by decide) (by decide)
  · intro x hx
    simp only [x0, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
      | exact h13
      | exact Finset.mem_union_right _ (by assumption)
      | exact Finset.mem_union_left _ (by simp [D])
  · intro p hpP hlt
    have hpr := (hp p hpP).1
    have hn2 := (hp p hpP).2
    interval_cases p <;> first | decide | exact absurd hpr (by decide) | exact h3P.elim hpP | exact False.elim (h3P hpP) | exact False.elim (hn2 rfl)

end OMA.Erdos1052Odd383

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 :=
  OMA.Erdos1052Odd383.result
