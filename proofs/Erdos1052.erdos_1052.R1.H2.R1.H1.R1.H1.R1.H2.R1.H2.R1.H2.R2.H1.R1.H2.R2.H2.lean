import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R2

/-!
Finite prime-chain certificate for the exponent-13 branch with a ≡ 8 (mod 16).
This proof adapts @aroth01's window search, soundness theorem, and kernel-evaluated
window transitions from PR #48667, commit b493e89f2eaf3b76171c4a7d228e89b69506d8eb.
The base Graham path estimates and unitary-perfect balance are due to the authors
of the merged ancestor reductions, including @adammcarter.
-/

namespace OMA.Erdos1052_LowEvenResidue_v13_53


theorem dvd257 {m : ℕ} (hm : m % 16 = 8) : 257 ∣ 2 ^ m + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 8 * k := ⟨m / 8, by omega⟩
  have h := Odd.nat_add_dvd_pow_add_pow 256 1 (n := k) (Nat.odd_iff.mpr (by omega))
  rw [one_pow] at h
  rw [pow_mul]
  exact h


end OMA.Erdos1052_LowEvenResidue_v13_53

namespace OMA.P_Erdos1052_low_even_v13_53

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B kernel_balance_one two_pow_of_no_odd_prime prime_dvd_prime_pow)
open OMA.Erdos1052_LowEvenResidue_v13_53 (dvd257)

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
    cond (and (Nat.ble w N) (not (Nat.beq (Nat.mod (Nat.mul w S) (Nat.pow 3 14)) 0)))
      (genZ N OQ S k (Nat.mul 3 w) (stepP N (Nat.mul 3 w) 2 pw) (gen N OQ w pw acc))
      acc

/-- The numbers known not to be simple primes of `n`. -/
def isBad (v : ℕ) : Bool := or (Nat.beq v 3) (or (Nat.beq v 31) ((Nat.beq v 47)))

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
def isClosed (y : ℕ) : Bool := or (Nat.beq y 398581) (Nat.beq y 257)

/-- The new member `y` of the window of `N` joins the open members, with its power of two, unless it is closed. -/
def consO (y PN : ℕ) (OQ : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  cond (isClosed y) OQ ((y, cond (Nat.ble (Nat.mul 2 PN) y) (Nat.mul 2 PN) PN) :: OQ)

/-- The candidates that remain possible once `y` is a member: not `y`, sharing no member with `y + 1` (`D` is
`gcd (y + 1) Pi`), and within the ledger. -/
def keepR (y D S2 : ℕ) : List ℕ → List ℕ
  | [] => []
  | v :: t =>
    cond (and (not (Nat.beq v y)) (and (Nat.beq (Nat.gcd (Nat.succ v) D) 1)
        (not (Nat.beq (Nat.mod (Nat.mul (Nat.succ v) S2) (Nat.pow 3 14)) 0))))
      (v :: keepR y D S2 t) (keepR y D S2 t)

/-- The members that are at least `N`. -/
def keepGe (N : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: t => cond (Nat.ble N x) (x :: keepGe N t) (keepGe N t)

/-- The weight of the known members alone is already too large. -/
def upOkA (Pi S : ℕ) : Bool := Nat.ble (Nat.mul (Nat.mul 2 1594323) Pi) (Nat.mul 1594324 S)

/-- `ledgerGo S k r`: the first `t ≥ r` with `3 ^ (14)` dividing `3 ^ (t + 1) * S`, at most `r + k`. -/
def ledgerGo (S : ℕ) : ℕ → ℕ → ℕ
  | 0, r => r
  | Nat.succ k, r =>
    cond (Nat.beq (Nat.mod (Nat.mul (Nat.pow 3 (Nat.succ r)) S) (Nat.pow 3 14)) 0) r (ledgerGo S k (Nat.succ r))

/-- How many more simple primes `q` can have `3 ∣ q + 1`. -/
def ledgerLeftA (S : ℕ) : ℕ := ledgerGo S 13 0

/-- The weight of the known members together with everything that can still come above `N` is too small. -/
def lowOkA (OQ : List (ℕ × ℕ)) (S Pi N : ℕ) : Bool :=
  and (Nat.ble 5 N)
    (Nat.blt (Nat.mul (Nat.mul (Nat.mul (Nat.add (Nat.pow 2 64) 1) 1594324) S)
        (Nat.pow (Nat.succ N) (Nat.succ (Nat.add (List.length OQ) (ledgerLeftA S)))))
      (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul 2 (Nat.pow 2 64)) 1594323) Pi)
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
            (genZ (advN N) OQ S 14 1 (Nat.mul 2 (advP PN (advN N))) []))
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
    cond (Nat.ble w N && !(Nat.beq (w * S % 3 ^ 14) 0))
      (genZ N OQ S k (3 * w) (stepP N (3 * w) 2 pw) (gen N OQ w pw acc)) acc := rfl
theorem dead_eq (fu : ℕ) (F : List ℕ) (v : ℕ) : dead fu F v = (comp fu v || (isBad v || memB v F)) := rfl
theorem firstLive_cons (fu : ℕ) (F : List ℕ) (v : ℕ) (r : List ℕ) :
    firstLive fu F (v :: r) = cond (dead fu F v) (firstLive fu F r) (some (v, r)) := rfl
theorem keepO_cons (y1 : ℕ) (e : ℕ × ℕ) (t : List (ℕ × ℕ)) :
    keepO y1 (e :: t) = cond (Nat.beq (y1 % e.1) 0) (keepO y1 t) (e :: keepO y1 t) := rfl
theorem consO_eq (y PN : ℕ) (OQ : List (ℕ × ℕ)) :
    consO y PN OQ = cond (isClosed y) OQ ((y, cond (Nat.ble (2 * PN) y) (2 * PN) PN) :: OQ) := rfl
theorem keepR_cons (y D S2 v : ℕ) (t : List ℕ) : keepR y D S2 (v :: t) =
    cond (!(Nat.beq v y) && (Nat.beq (Nat.gcd (v + 1) D) 1 && !(Nat.beq ((v + 1) * S2 % 3 ^ 14) 0)))
      (v :: keepR y D S2 t) (keepR y D S2 t) := rfl
theorem keepGe_cons (N x : ℕ) (t : List ℕ) :
    keepGe N (x :: t) = cond (Nat.ble N x) (x :: keepGe N t) (keepGe N t) := rfl
theorem upOkA_eq (Pi S : ℕ) : upOkA Pi S = Nat.ble (2 * 1594323 * Pi) (1594324 * S) := rfl
theorem ledgerGo_succ (S k r : ℕ) : ledgerGo S (k + 1) r =
    cond (Nat.beq (3 ^ (r + 1) * S % 3 ^ 14) 0) r (ledgerGo S k (r + 1)) := rfl
theorem lowOkA_eq (OQ : List (ℕ × ℕ)) (S Pi N : ℕ) : lowOkA OQ S Pi N =
    (Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * 1594324 * S * (N + 1) ^ (OQ.length + ledgerLeftA S + 1))
      (2 * 2 ^ 64 * 1594323 * Pi * (N - 1) ^ (OQ.length + ledgerLeftA S) * (N - 3))) := rfl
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
  forbidden31 : 31 ∉ P
  forbidden47 : 47 ∉ P
  E : (2 ^ m + 1) * 1594324 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 1594323 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  hc398581 : ∀ p ∈ P, ¬ 398581 ∣ p + 1
  hc257 : ∀ p ∈ P, ¬ 257 ∣ p + 1
  led : ¬ 3 ^ 14 ∣ ∏ p ∈ P, (p + 1)
  hm : 64 ≤ m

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
    v ∈ t ∧ v ≠ y ∧ Nat.gcd (v + 1) D = 1 ∧ ¬ 3 ^ 14 ∣ (v + 1) * S2
  | [], v => by
    have h0 : keepR y D S2 [] = [] := rfl
    rw [h0]
    simp
  | a :: t, v => by
    rw [keepR_cons]
    cases hd : (!(Nat.beq a y) && (Nat.beq (Nat.gcd (a + 1) D) 1 && !(Nat.beq ((a + 1) * S2 % 3 ^ 14) 0)))
    · have hna : ¬ (a ≠ y ∧ Nat.gcd (a + 1) D = 1 ∧ ¬ 3 ^ 14 ∣ (a + 1) * S2) := by
        rintro ⟨h1, h2, h3⟩
        have hb : (!(Nat.beq a y) && (Nat.beq (Nat.gcd (a + 1) D) 1 &&
            !(Nat.beq ((a + 1) * S2 % 3 ^ 14) 0))) = true := by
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
      have ha : a ≠ y ∧ Nat.gcd (a + 1) D = 1 ∧ ¬ 3 ^ 14 ∣ (a + 1) * S2 :=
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

theorem isClosed_false {c : ℕ} : isClosed c = false ↔ c ≠ 398581 ∧ c ≠ 257 := by
  unfold isClosed
  simp only [Bool.or_eq_false_iff, beq_false_iff]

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

theorem pow_mul_dvd {a b s : ℕ} (hab : a ≤ b) (h : 3 ^ 14 ∣ 3 ^ a * s) :
    3 ^ 14 ∣ 3 ^ b * s :=
  h.trans (Nat.mul_dvd_mul_right (pow_dvd_pow 3 hab) s)

theorem ledgerGo_spec (S : ℕ) : ∀ (k r c : ℕ), ¬ 3 ^ 14 ∣ 3 ^ c * S → c ≤ r + k → c ≤ ledgerGo S k r
  | 0, r, c, _, hc => by
    have h0 : ledgerGo S 0 r = r := rfl
    rw [h0]
    omega
  | k + 1, r, c, h, hc => by
    rw [ledgerGo_succ]
    cases hb : Nat.beq (3 ^ (r + 1) * S % 3 ^ 14) 0
    · rw [cond_false]
      exact ledgerGo_spec S k (r + 1) c h (by omega)
    · rw [cond_true]
      by_contra hlt
      exact h (pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hb)))

theorem ledger_spec {S c : ℕ} (h : ¬ 3 ^ 14 ∣ 3 ^ c * S) : c ≤ ledgerLeftA S := by
  refine ledgerGo_spec S 13 0 c h ?_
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
    cases (Nat.ble w N && !(Nat.beq (w * S % 3 ^ 14) 0))
    · rw [cond_false]
      exact h
    · rw [cond_true]
      exact acc_sub_genZ N OQ S k _ _ _ v (acc_sub_gen N OQ w pw acc v h)

theorem genZ_bounds (N : ℕ) (OQ : List (ℕ × ℕ)) (S : ℕ) : ∀ (k w pw : ℕ) (acc : List ℕ) (v : ℕ),
    v ∈ genZ N OQ S k w pw acc → v ∈ acc ∨ (N ≤ v ∧ v + 1 < 2 * N)
  | 0, _, _, _, _, h => Or.inl h
  | k + 1, w, pw, acc, v, h => by
    rw [genZ_succ] at h
    cases hb : (Nat.ble w N && !(Nat.beq (w * S % 3 ^ 14) 0))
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
    ¬ 3 ^ 14 ∣ 3 ^ j * w * S →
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
    have hguard : (Nat.ble w N && !(Nat.beq (w * S % 3 ^ 14) 0)) = true := by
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
    p ∈ genZ N OQ S 14 1 (2 * PN) [] := by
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
    refine mem_opens_iff.mpr ⟨hcX, isClosed_false.mpr ⟨fun e => C.hc398581 p hp (e ▸ hcp), fun e => C.hc257 p hp (e ▸ hcp)⟩, fun x hx hcx => ?_⟩
    exact hpX ((C.s3 c hc hc2 hcz p hp x (b.xP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (OQ.map Prod.fst).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => by
      obtain ⟨e, he, hec⟩ := b.op c (hopen c hc hcd)
      exact hec ▸ List.dvd_prod (List.mem_map.mpr ⟨e, he, rfl⟩))
  have hjdvd : 3 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hjL : j < 14 := by
    by_contra hj
    exact C.led (((pow_dvd_pow 3 (by omega : 14 ≤ j)).trans hjdvd).trans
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
  have hled : ¬ 3 ^ 14 ∣ 3 ^ j * 1 * S := fun h2 => by
    rw [mul_one, b.hS] at h2
    have h3 : 3 ^ j * succProd X ∣ (p + 1) * succProd X := Nat.mul_dvd_mul_right hjdvd _
    have h4 := prod_mul_dvd b.xP b.nd (T := {p}) (Finset.singleton_subset_iff.mpr hp)
      (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX)
    rw [Finset.prod_singleton] at h4
    exact C.led (h2.trans (h3.trans h4))
  obtain ⟨kp, hkp⟩ := b.pn
  have hmem := mem_genZ N OQ S
    (fun e he => ⟨(C.hP _ (b.xP _ (b.oq e he).1)).1, (b.oq e he).2⟩) 14 1 (2 * PN) []
    ⟨kp + 1, by rw [hkp, pow_succ]; ring⟩ (by have := b.pn2; omega) (by have := b.pn1; omega)
    j d hjL hdD hwN hled (p + 1) i hpw (by omega) hpN'
  rwa [Nat.add_sub_cancel] at hmem

theorem bad_false {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {p : ℕ} (hp : p ∈ P) : isBad p = false := by
  unfold isBad
  simp only [Bool.or_eq_false_iff, beq_false_iff]
  exact ⟨fun e => C.hz (e ▸ hp), fun e => C.forbidden31 (e ▸ hp), fun e => C.forbidden47 (e ▸ hp)⟩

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
  have key : 2 ^ (m + 1) * 1594323 * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ m + 1) * 1594324 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) :=
    calc 2 ^ (m + 1) * 1594323 * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ m * ((∏ p ∈ P \ X.toFinset, p) * (2 * 1594323 * X.prod)) := by ring
      _ ≤ 2 ^ m * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (1594324 * succProd X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hQ hchk)
      _ < (2 ^ m + 1) * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (1594324 * succProd X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hpos (Nat.mul_pos (by norm_num) hSpos))
      _ = (2 ^ m + 1) * 1594324 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

theorem balance_q {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    (1 + 1 / (2 : ℚ) ^ m) * (1594324 / 1594323) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * 1594324 * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * 1594323 * ∏ p ∈ P, (p : ℚ) := by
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
    (h : (2 ^ 64 + 1) * 1594324 * S * (N + 1) ^ (E + 1) < 2 * 2 ^ 64 * 1594323 * Pi * (N - 1) ^ E * (N - 3)) :
    (1 + 1 / (2 : ℚ) ^ 64) * (1594324 / 1594323) * ((S : ℚ) / Pi) * (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E *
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
  have e : (1 + 1 / (2 : ℚ) ^ 64) * (1594324 / 1594323) * ((S : ℚ) / Pi) *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 1)) ^ E *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 3)) =
      (((2 : ℚ) ^ 64 + 1) * 1594324 * S * ((k : ℚ) + 3 + 1) ^ (E + 1)) /
        (2 ^ 64 * 1594323 * Pi * ((k : ℚ) + 2) ^ E * k) := by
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
    have hop : g q ∈ opens X := mem_opens_iff.mpr ⟨hcX, isClosed_false.mpr ⟨fun e => C.hc398581 q hqP (e ▸ (hg q).1), fun e => C.hc257 q hqP (e ▸ (hg q).1)⟩,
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
  have hledB : ¬ 3 ^ 14 ∣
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
  have hm64 : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 64 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)
  have hSq : (0 : ℚ) ≤ (succProd X : ℚ) / (X.prod : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hQle := hpath.trans hRbound
  have hQ0 : (0 : ℚ) ≤ ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg fun p _ => by positivity
  have hchain : (1 + 1 / (2 : ℚ) ^ m) * (1594324 / 1594323) *
      ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) ≤
      (1 + 1 / (2 : ℚ) ^ 64) * (1594324 / 1594323) * ((succProd X : ℚ) / (X.prod : ℚ)) *
        (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (OQ.length + ledgerLeftA (succProd X)) *
          (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    have h1 : (1 + 1 / (2 : ℚ) ^ m) * (1594324 / 1594323) ≤ (1 + 1 / (2 : ℚ) ^ 64) * (1594324 / 1594323) :=
      mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
    have h2 : (succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
        (succProd X : ℚ) / (X.prod : ℚ) *
          ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (OQ.length + ledgerLeftA (succProd X)) *
            (((N : ℚ) + 1) / ((N : ℚ) - 3))) := mul_le_mul_of_nonneg_left hQle hSq
    calc (1 + 1 / (2 : ℚ) ^ m) * (1594324 / 1594323) *
        ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)))
        ≤ (1 + 1 / (2 : ℚ) ^ 64) * (1594324 / 1594323) * ((succProd X : ℚ) / (X.prod : ℚ) *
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
    Win P X N PN fu F OQ S Pi (genZ N OQ S 14 1 (2 * PN) []) := by
  have hbnd : ∀ v ∈ genZ N OQ S 14 1 (2 * PN) [], N ≤ v ∧ v + 1 < 2 * N := fun v hv => by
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
    (h : search holes f N PN fu F OQ S Pi (genZ N OQ S 14 1 (2 * PN) []) = true) :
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

-- Section 8. The pieces of the search (written by a script; each `c` step is one kernel evaluation).

def x0 : List ℕ := [53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def x1 : List ℕ := [1048573, 565247, 524287, 131071, 6143, 3391, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q1 : List (ℕ × ℕ) := [(1048573, 524288), (565247, 524288), (131071, 65536), (6143, 4096), (3391, 2048), (127, 64)]
def x2 : List ℕ := [1048573, 786431, 524287, 131071, 6143, 3391, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q2 : List (ℕ × ℕ) := [(1048573, 524288), (786431, 524288), (131071, 65536), (6143, 4096), (3391, 2048), (127, 64), (23, 16)]
def x3 : List ℕ := [1048573, 780287, 524287, 131071, 6143, 3391, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q3 : List (ℕ × ℕ) := [(1048573, 524288), (780287, 524288), (131071, 65536), (6143, 4096), (3391, 2048), (23, 16)]
def x4 : List ℕ := [786431, 524287, 131071, 6143, 3391, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q4 : List (ℕ × ℕ) := [(786431, 524288), (524287, 262144), (131071, 65536), (6143, 4096), (3391, 2048), (127, 64), (23, 16)]
def x5 : List ℕ := [1048573, 651071, 524287, 131071, 6143, 3391, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q5 : List (ℕ × ℕ) := [(1048573, 524288), (651071, 524288), (131071, 65536), (6143, 4096), (127, 64), (23, 16)]
def x6 : List ℕ := [1048573, 524287, 131071, 6143, 3391, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q6 : List (ℕ × ℕ) := [(1048573, 524288), (131071, 65536), (6143, 4096), (3391, 2048), (127, 64), (23, 16)]
def x7 : List ℕ := [524287, 131071, 6143, 3391, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q7 : List (ℕ × ℕ) := [(524287, 262144), (131071, 65536), (6143, 4096), (3391, 2048), (127, 64), (23, 16)]
def x8 : List ℕ := [131071, 6143, 3391, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q8 : List (ℕ × ℕ) := [(131071, 65536), (6143, 4096), (3391, 2048), (127, 64), (23, 16)]
def x9 : List ℕ := [94207, 6143, 3391, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q9 : List (ℕ × ℕ) := [(94207, 65536), (6143, 4096), (3391, 2048), (127, 64)]
def x10 : List ℕ := [524287, 216991, 131071, 73727, 6781, 3391, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q10 : List (ℕ × ℕ) := [(524287, 262144), (216991, 131072), (131071, 65536), (73727, 65536), (127, 64), (23, 16)]
def x11 : List ℕ := [3471847, 1048573, 524287, 433981, 216991, 131071, 94207, 6781, 3391, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q11 : List (ℕ × ℕ) := [(3471847, 2097152), (1048573, 524288), (131071, 65536), (94207, 65536), (127, 64)]
def x12 : List ℕ := [4194271, 1048573, 524287, 433981, 216991, 131071, 94207, 6781, 3391, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q12 : List (ℕ × ℕ) := [(4194271, 2097152), (1048573, 524288), (433981, 262144), (94207, 65536), (127, 64)]
def x13 : List ℕ := [786431, 524287, 433981, 216991, 131071, 94207, 6781, 3391, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q13 : List (ℕ × ℕ) := [(786431, 524288), (524287, 262144), (433981, 262144), (131071, 65536), (94207, 65536), (127, 64)]
def x14 : List ℕ := [524287, 433981, 216991, 131071, 94207, 6781, 3391, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q14 : List (ℕ × ℕ) := [(524287, 262144), (433981, 262144), (131071, 65536), (94207, 65536), (127, 64)]
def x15 : List ℕ := [524287, 216991, 131071, 94207, 6781, 3391, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q15 : List (ℕ × ℕ) := [(524287, 262144), (216991, 131072), (131071, 65536), (94207, 65536), (127, 64)]
def x16 : List ℕ := [216991, 131071, 94207, 6781, 3391, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q16 : List (ℕ × ℕ) := [(216991, 131072), (131071, 65536), (94207, 65536), (127, 64)]
def x17 : List ℕ := [131071, 73727, 6781, 3391, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q17 : List (ℕ × ℕ) := [(131071, 65536), (73727, 65536), (6781, 4096), (127, 64), (23, 16)]
def x18 : List ℕ := [131071, 6781, 3391, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q18 : List (ℕ × ℕ) := [(131071, 65536), (6781, 4096), (127, 64), (23, 16)]
def x19 : List ℕ := [131071, 94207, 6781, 3391, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q19 : List (ℕ × ℕ) := [(131071, 65536), (94207, 65536), (6781, 4096), (127, 64)]
def x20 : List ℕ := [131071, 105983, 6781, 3391, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q20 : List (ℕ × ℕ) := [(131071, 65536), (105983, 65536), (6781, 4096), (127, 64)]
def x21 : List ℕ := [6781, 3391, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q21 : List (ℕ × ℕ) := [(6781, 4096), (127, 64), (23, 16)]
def x22 : List ℕ := [6781, 3391, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q22 : List (ℕ × ℕ) := [(6781, 4096), (127, 64), (23, 16)]
def x23 : List ℕ := [94207, 27127, 8191, 3391, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q23 : List (ℕ × ℕ) := [(94207, 65536), (27127, 16384), (8191, 4096), (127, 64)]
def x24 : List ℕ := [786431, 524287, 196583, 131071, 27127, 8191, 3391, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q24 : List (ℕ × ℕ) := [(786431, 524288), (524287, 262144), (196583, 131072), (131071, 65536), (27127, 16384), (127, 64), (23, 16)]
def x25 : List ℕ := [524287, 196583, 131071, 27127, 8191, 3391, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q25 : List (ℕ × ℕ) := [(524287, 262144), (196583, 131072), (131071, 65536), (27127, 16384), (127, 64), (23, 16)]
def x26 : List ℕ := [1048447, 524287, 195071, 131071, 27127, 8191, 3391, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q26 : List (ℕ × ℕ) := [(1048447, 524288), (524287, 262144), (195071, 131072), (131071, 65536), (27127, 16384), (23, 16)]
def x27 : List ℕ := [524287, 195071, 131071, 27127, 8191, 3391, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q27 : List (ℕ × ℕ) := [(524287, 262144), (195071, 131072), (131071, 65536), (27127, 16384), (8191, 4096), (23, 16)]
def x28 : List ℕ := [524287, 141311, 131071, 27127, 8191, 3391, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q28 : List (ℕ × ℕ) := [(524287, 262144), (141311, 131072), (131071, 65536), (27127, 16384), (8191, 4096), (127, 64)]
def x29 : List ℕ := [786431, 524287, 524221, 262111, 131071, 27127, 8191, 3391, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q29 : List (ℕ × ℕ) := [(786431, 524288), (524287, 262144), (524221, 262144), (131071, 65536), (27127, 16384), (127, 64), (23, 16)]
def x30 : List ℕ := [4194271, 1048573, 524287, 524221, 262111, 131071, 27127, 8191, 3391, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q30 : List (ℕ × ℕ) := [(4194271, 2097152), (1048573, 524288), (524221, 262144), (27127, 16384), (127, 64), (23, 16)]
def x31 : List ℕ := [2991103, 4194271, 1048573, 524287, 524221, 262111, 131071, 27127, 8191, 3391, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q31 : List (ℕ × ℕ) := [(2991103, 2097152), (4194271, 2097152), (1048573, 524288), (524221, 262144), (27127, 16384)]
def x32 : List ℕ := [786431, 524287, 524221, 262111, 131071, 27127, 8191, 3391, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q32 : List (ℕ × ℕ) := [(786431, 524288), (524287, 262144), (524221, 262144), (131071, 65536), (27127, 16384), (127, 64), (23, 16)]
def x33 : List ℕ := [1048573, 524287, 524221, 262111, 131071, 27127, 8191, 3391, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q33 : List (ℕ × ℕ) := [(1048573, 524288), (524221, 262144), (131071, 65536), (27127, 16384), (127, 64), (23, 16)]
def x34 : List ℕ := [780287, 524287, 524221, 262111, 131071, 27127, 8191, 3391, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q34 : List (ℕ × ℕ) := [(780287, 524288), (524287, 262144), (524221, 262144), (131071, 65536), (27127, 16384), (23, 16)]
def x35 : List ℕ := [524287, 262111, 131071, 27127, 8191, 3391, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q35 : List (ℕ × ℕ) := [(524287, 262144), (262111, 131072), (131071, 65536), (27127, 16384), (127, 64), (23, 16)]
def x36 : List ℕ := [262111, 131071, 27127, 8191, 3391, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q36 : List (ℕ × ℕ) := [(262111, 131072), (131071, 65536), (27127, 16384), (127, 64), (23, 16)]
def x37 : List ℕ := [131071, 27127, 8191, 3391, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q37 : List (ℕ × ℕ) := [(131071, 65536), (27127, 16384), (8191, 4096), (127, 64), (23, 16)]
def x38 : List ℕ := [140207, 131071, 27127, 8191, 3391, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q38 : List (ℕ × ℕ) := [(140207, 131072), (131071, 65536), (27127, 16384), (8191, 4096)]
def x39 : List ℕ := [262111, 140207, 27127, 8191, 3391, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q39 : List (ℕ × ℕ) := [(262111, 131072), (140207, 131072), (27127, 16384)]
def x40 : List ℕ := [27127, 8191, 3391, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q40 : List (ℕ × ℕ) := [(27127, 16384), (8191, 4096), (127, 64), (23, 16)]
def x41 : List ℕ := [131071, 27127, 8191, 3391, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q41 : List (ℕ × ℕ) := [(131071, 65536), (27127, 16384), (8191, 4096), (127, 64), (23, 16)]
def x42 : List ℕ := [94207, 27127, 8191, 3391, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q42 : List (ℕ × ℕ) := [(94207, 65536), (27127, 16384), (8191, 4096), (127, 64)]
def x43 : List ℕ := [131071, 94207, 48767, 8191, 3391, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q43 : List (ℕ × ℕ) := [(131071, 65536), (94207, 65536), (48767, 32768), (8191, 4096), (3391, 2048)]
def x44 : List ℕ := [262111, 141307, 131071, 35327, 8191, 3391, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q44 : List (ℕ × ℕ) := [(262111, 131072), (141307, 131072), (131071, 65536), (3391, 2048), (127, 64)]
def x45 : List ℕ := [131071, 35327, 8191, 3391, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q45 : List (ℕ × ℕ) := [(131071, 65536), (35327, 32768), (8191, 4096), (3391, 2048), (127, 64)]
def x46 : List ℕ := [8191, 3391, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q46 : List (ℕ × ℕ) := [(8191, 4096), (3391, 2048), (127, 64), (23, 16)]
def x47 : List ℕ := [48767, 8191, 3391, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q47 : List (ℕ × ℕ) := [(48767, 32768), (8191, 4096), (3391, 2048), (23, 16)]
def x48 : List ℕ := [35327, 8191, 3391, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q48 : List (ℕ × ℕ) := [(35327, 32768), (8191, 4096), (3391, 2048), (127, 64)]
def x49 : List ℕ := [27127, 8191, 3391, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q49 : List (ℕ × ℕ) := [(27127, 16384), (8191, 4096), (127, 64), (23, 16)]
def x50 : List ℕ := [8191, 3391, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q50 : List (ℕ × ℕ) := [(8191, 4096), (3391, 2048), (127, 64), (23, 16)]
def x51 : List ℕ := [6781, 3391, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q51 : List (ℕ × ℕ) := [(6781, 4096), (127, 64), (23, 16)]
def x52 : List ℕ := [8191, 3391, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q52 : List (ℕ × ℕ) := [(8191, 4096), (3391, 2048), (127, 64), (23, 16)]
def x53 : List ℕ := [3391, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q53 : List (ℕ × ℕ) := [(3391, 2048), (127, 64), (23, 16)]
def x54 : List ℕ := [20347, 24571, 6143, 5087, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q54 : List (ℕ × ℕ) := [(20347, 16384), (24571, 16384), (127, 64), (23, 16)]
def x55 : List ℕ := [131071, 40693, 20347, 16381, 8191, 5087, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q55 : List (ℕ × ℕ) := [(131071, 65536), (40693, 32768), (16381, 8192), (127, 64), (23, 16)]
def x56 : List ℕ := [40693, 20347, 16381, 8191, 5087, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q56 : List (ℕ × ℕ) := [(40693, 32768), (16381, 8192), (127, 64), (23, 16)]
def x57 : List ℕ := [8831, 8191, 5087, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q57 : List (ℕ × ℕ) := [(8831, 8192), (8191, 4096), (5087, 4096), (127, 64)]
def x58 : List ℕ := [16381, 8191, 5087, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q58 : List (ℕ × ℕ) := [(16381, 8192), (5087, 4096), (127, 64), (23, 16)]
def x59 : List ℕ := [4194271, 565183, 524287, 131071, 16381, 8831, 8191, 6143, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q59 : List (ℕ × ℕ) := [(4194271, 2097152), (565183, 524288), (524287, 262144), (16381, 8192), (6143, 4096), (127, 64), (53, 32)]
def x60 : List ℕ := [565183, 524287, 131071, 16381, 8831, 8191, 6143, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q60 : List (ℕ × ℕ) := [(565183, 524288), (524287, 262144), (131071, 65536), (16381, 8192), (6143, 4096), (127, 64), (53, 32)]
def x61 : List ℕ := [524287, 131071, 16381, 8831, 8191, 6143, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q61 : List (ℕ × ℕ) := [(524287, 262144), (131071, 65536), (16381, 8192), (8831, 8192), (6143, 4096), (127, 64), (53, 32)]
def x62 : List ℕ := [536866807, 67108351, 6290047, 1048447, 1048573, 524287, 131071, 49141, 24571, 8831, 8191, 6143, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q62 : List (ℕ × ℕ) := [(536866807, 268435456), (6290047, 4194304), (1048447, 524288), (1048573, 524288), (8831, 8192), (127, 64), (53, 32)]
def x63 : List ℕ := [6290047, 1048447, 1048573, 524287, 131071, 49141, 24571, 8831, 8191, 6143, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q63 : List (ℕ × ℕ) := [(6290047, 4194304), (1048447, 524288), (1048573, 524288), (131071, 65536), (8831, 8192), (127, 64), (53, 32)]
def x64 : List ℕ := [1572511, 2096893, 1048447, 524287, 131071, 49141, 24571, 8831, 8191, 6143, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q64 : List (ℕ × ℕ) := [(1572511, 1048576), (2096893, 1048576), (524287, 262144), (131071, 65536), (8831, 8192), (127, 64), (53, 32)]
def x65 : List ℕ := [1048447, 524287, 131071, 49141, 24571, 8831, 8191, 6143, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q65 : List (ℕ × ℕ) := [(1048447, 524288), (524287, 262144), (131071, 65536), (49141, 32768), (8831, 8192), (127, 64), (53, 32)]
def x66 : List ℕ := [565183, 524287, 131071, 49141, 24571, 8831, 8191, 6143, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q66 : List (ℕ × ℕ) := [(565183, 524288), (524287, 262144), (131071, 65536), (49141, 32768), (8191, 4096), (127, 64), (53, 32)]
def x67 : List ℕ := [1048447, 1048573, 524287, 131071, 49141, 24571, 8831, 8191, 6143, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q67 : List (ℕ × ℕ) := [(1048447, 524288), (1048573, 524288), (131071, 65536), (49141, 32768), (8831, 8192), (127, 64), (53, 32)]
def x68 : List ℕ := [524287, 131071, 49141, 24571, 8831, 8191, 6143, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q68 : List (ℕ × ℕ) := [(524287, 262144), (131071, 65536), (49141, 32768), (8831, 8192), (8191, 4096), (127, 64), (53, 32)]
def x69 : List ℕ := [131071, 49141, 24571, 8831, 8191, 6143, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q69 : List (ℕ × ℕ) := [(131071, 65536), (49141, 32768), (8831, 8192), (8191, 4096), (127, 64), (53, 32)]
def x70 : List ℕ := [49141, 24571, 8831, 8191, 6143, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q70 : List (ℕ × ℕ) := [(49141, 32768), (8831, 8192), (8191, 4096), (127, 64), (53, 32)]
def x71 : List ℕ := [24571, 8831, 8191, 6143, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q71 : List (ℕ × ℕ) := [(24571, 16384), (8831, 8192), (8191, 4096), (127, 64), (53, 32)]
def x72 : List ℕ := [24571, 8831, 8191, 6143, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q72 : List (ℕ × ℕ) := [(24571, 16384), (8831, 8192), (8191, 4096), (127, 64), (53, 32)]
def x73 : List ℕ := [2991103, 4194271, 524287, 131071, 24571, 13567, 16381, 8191, 6143, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q73 : List (ℕ × ℕ) := [(2991103, 2097152), (4194271, 2097152), (524287, 262144), (24571, 16384), (13567, 8192), (16381, 8192)]
def x74 : List ℕ := [4194271, 524287, 131071, 24571, 13567, 16381, 8191, 6143, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q74 : List (ℕ × ℕ) := [(4194271, 2097152), (524287, 262144), (24571, 16384), (13567, 8192), (16381, 8192), (127, 64), (23, 16)]
def x75 : List ℕ := [786271, 786431, 131071, 24571, 13567, 16381, 8191, 6143, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q75 : List (ℕ × ℕ) := [(786271, 524288), (786431, 524288), (131071, 65536), (13567, 8192), (16381, 8192), (127, 64), (23, 16)]
def x76 : List ℕ := [524287, 131071, 24571, 13567, 16381, 8191, 6143, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q76 : List (ℕ × ℕ) := [(524287, 262144), (131071, 65536), (24571, 16384), (13567, 8192), (16381, 8192), (127, 64), (23, 16)]
def x77 : List ℕ := [131071, 24571, 13567, 16381, 8191, 6143, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q77 : List (ℕ × ℕ) := [(131071, 65536), (24571, 16384), (13567, 8192), (16381, 8192), (127, 64), (23, 16)]
def x78 : List ℕ := [524287, 131071, 94207, 36857, 13567, 16381, 8191, 6143, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q78 : List (ℕ × ℕ) := [(524287, 262144), (131071, 65536), (94207, 65536), (36857, 32768), (13567, 8192), (16381, 8192), (127, 64)]
def x79 : List ℕ := [36857, 13567, 16381, 8191, 6143, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q79 : List (ℕ × ℕ) := [(36857, 32768), (13567, 8192), (16381, 8192), (127, 64), (23, 16)]
def x80 : List ℕ := [13567, 16381, 8191, 6143, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q80 : List (ℕ × ℕ) := [(13567, 8192), (16381, 8192), (6143, 4096), (127, 64), (23, 16)]
def x81 : List ℕ := [262111, 141307, 131071, 49141, 35327, 24571, 13567, 8191, 6143, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q81 : List (ℕ × ℕ) := [(262111, 131072), (141307, 131072), (131071, 65536), (49141, 32768), (13567, 8192), (127, 64)]
def x82 : List ℕ := [131071, 49141, 35327, 24571, 13567, 8191, 6143, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q82 : List (ℕ × ℕ) := [(131071, 65536), (49141, 32768), (35327, 32768), (13567, 8192), (8191, 4096), (127, 64)]
def x83 : List ℕ := [49141, 48767, 24571, 13567, 8191, 6143, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q83 : List (ℕ × ℕ) := [(49141, 32768), (48767, 32768), (13567, 8192), (8191, 4096), (23, 16)]
def x84 : List ℕ := [49141, 24571, 13567, 8191, 6143, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q84 : List (ℕ × ℕ) := [(49141, 32768), (13567, 8192), (8191, 4096), (127, 64), (23, 16)]
def x85 : List ℕ := [49141, 35327, 24571, 13567, 8191, 6143, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q85 : List (ℕ × ℕ) := [(49141, 32768), (35327, 32768), (13567, 8192), (8191, 4096), (127, 64)]
def x86 : List ℕ := [35327, 24571, 13567, 8191, 6143, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q86 : List (ℕ × ℕ) := [(35327, 32768), (24571, 16384), (13567, 8192), (8191, 4096), (127, 64)]
def x87 : List ℕ := [24571, 13567, 8191, 6143, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q87 : List (ℕ × ℕ) := [(24571, 16384), (13567, 8192), (8191, 4096), (127, 64), (23, 16)]
def x88 : List ℕ := [16381, 8191, 6143, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q88 : List (ℕ × ℕ) := [(16381, 8192), (6143, 4096), (127, 64), (53, 32), (23, 16)]
def x89 : List ℕ := [8831, 8191, 6143, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q89 : List (ℕ × ℕ) := [(8831, 8192), (8191, 4096), (6143, 4096), (127, 64), (53, 32)]
def x90 : List ℕ := [16381, 8831, 8191, 6143, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q90 : List (ℕ × ℕ) := [(16381, 8192), (8831, 8192), (6143, 4096), (127, 64), (53, 32)]
def x91 : List ℕ := [13567, 16381, 8191, 6143, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q91 : List (ℕ × ℕ) := [(13567, 8192), (16381, 8192), (6143, 4096), (127, 64), (23, 16)]
def x92 : List ℕ := [13567, 8191, 6143, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q92 : List (ℕ × ℕ) := [(13567, 8192), (8191, 4096), (6143, 4096), (127, 64), (23, 16)]
def x93 : List ℕ := [8191, 6143, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q93 : List (ℕ × ℕ) := [(8191, 4096), (6143, 4096), (127, 64), (53, 32), (23, 16)]
def x94 : List ℕ := [8191, 5087, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q94 : List (ℕ × ℕ) := [(8191, 4096), (5087, 4096), (127, 64), (23, 16)]
def x95 : List ℕ := [6143, 5087, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q95 : List (ℕ × ℕ) := [(6143, 4096), (5087, 4096), (127, 64), (23, 16)]
def x96 : List ℕ := [127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q96 : List (ℕ × ℕ) := [(127, 64), (53, 32), (23, 16)]
def x97 : List ℕ := [2207, 127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q97 : List (ℕ × ℕ) := [(2207, 2048), (127, 64), (53, 32)]
def x98 : List ℕ := [27127, 8191, 3391, 383, 191, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q98 : List (ℕ × ℕ) := [(27127, 16384), (8191, 4096), (383, 256), (191, 128), (23, 16)]
def x99 : List ℕ := [8191, 3391, 383, 191, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q99 : List (ℕ × ℕ) := [(8191, 4096), (3391, 2048), (383, 256), (191, 128), (23, 16)]
def x100 : List ℕ := [6781, 3391, 383, 191, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q100 : List (ℕ × ℕ) := [(6781, 4096), (383, 256), (191, 128), (23, 16)]
def x101 : List ℕ := [383, 191, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q101 : List (ℕ × ℕ) := [(383, 256), (191, 128), (53, 32), (23, 16)]
def x102 : List ℕ := [1048447, 1048573, 524287, 131071, 13567, 8191, 6143, 367, 191, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q102 : List (ℕ × ℕ) := [(1048447, 524288), (1048573, 524288), (131071, 65536), (13567, 8192), (6143, 4096), (367, 256), (191, 128)]
def x103 : List ℕ := [13567, 8191, 6143, 367, 191, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q103 : List (ℕ × ℕ) := [(13567, 8192), (8191, 4096), (6143, 4096), (367, 256), (191, 128)]
def x104 : List ℕ := [8191, 6143, 367, 191, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q104 : List (ℕ × ℕ) := [(8191, 4096), (6143, 4096), (367, 256), (191, 128), (53, 32)]
def x105 : List ℕ := [8191, 367, 191, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q105 : List (ℕ × ℕ) := [(8191, 4096), (367, 256), (191, 128), (53, 32)]
def x106 : List ℕ := [8191, 4583, 367, 191, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q106 : List (ℕ × ℕ) := [(8191, 4096), (4583, 4096), (367, 256), (53, 32)]
def x107 : List ℕ := [367, 191, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q107 : List (ℕ × ℕ) := [(367, 256), (191, 128), (53, 32)]
def x108 : List ℕ := [524287, 131071, 36857, 8191, 6143, 1531, 383, 211, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q108 : List (ℕ × ℕ) := [(524287, 262144), (131071, 65536), (36857, 32768), (8191, 4096), (1531, 1024), (211, 128), (23, 16)]
def x109 : List ℕ := [262111, 131071, 48991, 8191, 6143, 1531, 383, 211, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q109 : List (ℕ × ℕ) := [(262111, 131072), (131071, 65536), (48991, 32768), (6143, 4096), (211, 128), (23, 16)]
def x110 : List ℕ := [131071, 48991, 8191, 6143, 1531, 383, 211, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q110 : List (ℕ × ℕ) := [(131071, 65536), (48991, 32768), (8191, 4096), (6143, 4096), (211, 128), (23, 16)]
def x111 : List ℕ := [131071, 94207, 48991, 8191, 6143, 1531, 383, 211, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q111 : List (ℕ × ℕ) := [(131071, 65536), (94207, 65536), (48991, 32768), (8191, 4096), (6143, 4096), (211, 128)]
def x112 : List ℕ := [94207, 48991, 8191, 6143, 1531, 383, 211, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q112 : List (ℕ × ℕ) := [(94207, 65536), (48991, 32768), (8191, 4096), (6143, 4096), (211, 128)]
def x113 : List ℕ := [131071, 94207, 8191, 6143, 1531, 383, 211, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q113 : List (ℕ × ℕ) := [(131071, 65536), (94207, 65536), (8191, 4096), (6143, 4096), (1531, 1024), (211, 128)]
def x114 : List ℕ := [8191, 6143, 1531, 383, 211, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q114 : List (ℕ × ℕ) := [(8191, 4096), (6143, 4096), (1531, 1024), (211, 128), (23, 16)]
def x115 : List ℕ := [35327, 8191, 6143, 1531, 383, 211, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q115 : List (ℕ × ℕ) := [(35327, 32768), (8191, 4096), (6143, 4096), (1531, 1024), (211, 128)]
def x116 : List ℕ := [48991, 8191, 6143, 1531, 383, 211, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q116 : List (ℕ × ℕ) := [(48991, 32768), (8191, 4096), (6143, 4096), (211, 128), (23, 16)]
def x117 : List ℕ := [8191, 1531, 383, 211, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q117 : List (ℕ × ℕ) := [(8191, 4096), (1531, 1024), (211, 128), (23, 16)]
def x118 : List ℕ := [1531, 383, 211, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q118 : List (ℕ × ℕ) := [(1531, 1024), (211, 128), (23, 16)]
def x119 : List ℕ := [12050431, 16777183, 4194271, 524287, 262111, 131071, 8191, 6143, 1471, 383, 211, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q119 : List (ℕ × ℕ) := [(12050431, 8388608), (16777183, 8388608), (4194271, 2097152), (262111, 131072), (6143, 4096), (383, 256), (211, 128)]
def x120 : List ℕ := [4194271, 524287, 262111, 131071, 8191, 6143, 1471, 383, 211, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q120 : List (ℕ × ℕ) := [(4194271, 2097152), (524287, 262144), (262111, 131072), (6143, 4096), (1471, 1024), (383, 256), (211, 128)]
def x121 : List ℕ := [262111, 131071, 8191, 6143, 1471, 383, 211, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q121 : List (ℕ × ℕ) := [(262111, 131072), (131071, 65536), (6143, 4096), (1471, 1024), (383, 256), (211, 128)]
def x122 : List ℕ := [1728511, 1568767, 2096893, 1048447, 1048573, 524287, 131071, 8191, 6143, 1471, 383, 211, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q122 : List (ℕ × ℕ) := [(1728511, 1048576), (1568767, 1048576), (2096893, 1048576), (1048573, 524288), (131071, 65536), (6143, 4096), (1471, 1024)]
def x123 : List ℕ := [1728511, 1568767, 1572607, 2096893, 1048447, 1048573, 524287, 131071, 8191, 6143, 1471, 383, 211, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q123 : List (ℕ × ℕ) := [(1728511, 1048576), (1568767, 1048576), (1572607, 1048576), (2096893, 1048576), (1048573, 524288), (131071, 65536), (1471, 1024)]
def x124 : List ℕ := [1048447, 648191, 524287, 131071, 8191, 6143, 1471, 383, 211, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q124 : List (ℕ × ℕ) := [(1048447, 524288), (648191, 524288), (524287, 262144), (131071, 65536), (6143, 4096), (1471, 1024), (383, 256)]
def x125 : List ℕ := [1048447, 786431, 524287, 131071, 8191, 6143, 1471, 383, 211, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q125 : List (ℕ × ℕ) := [(1048447, 524288), (786431, 524288), (524287, 262144), (131071, 65536), (6143, 4096), (1471, 1024), (383, 256), (211, 128)]
def x126 : List ℕ := [1048447, 1048573, 524287, 131071, 8191, 6143, 1471, 383, 211, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q126 : List (ℕ × ℕ) := [(1048447, 524288), (1048573, 524288), (131071, 65536), (6143, 4096), (1471, 1024), (383, 256), (211, 128)]
def x127 : List ℕ := [1048447, 1048573, 786431, 524287, 131071, 8191, 6143, 1471, 383, 211, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q127 : List (ℕ × ℕ) := [(1048447, 524288), (1048573, 524288), (786431, 524288), (131071, 65536), (6143, 4096), (1471, 1024), (383, 256), (211, 128)]
def x128 : List ℕ := [1048447, 1048573, 648191, 524287, 131071, 8191, 6143, 1471, 383, 211, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q128 : List (ℕ × ℕ) := [(1048447, 524288), (1048573, 524288), (648191, 524288), (131071, 65536), (6143, 4096), (1471, 1024), (383, 256)]
def x129 : List ℕ := [524287, 131071, 8191, 6143, 1471, 383, 211, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q129 : List (ℕ × ℕ) := [(524287, 262144), (131071, 65536), (8191, 4096), (6143, 4096), (1471, 1024), (383, 256), (211, 128)]
def x130 : List ℕ := [262111, 131071, 8191, 6143, 1471, 383, 211, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q130 : List (ℕ × ℕ) := [(262111, 131072), (131071, 65536), (6143, 4096), (1471, 1024), (383, 256), (211, 128)]
def x131 : List ℕ := [131071, 8191, 6143, 1471, 383, 211, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q131 : List (ℕ × ℕ) := [(131071, 65536), (8191, 4096), (6143, 4096), (1471, 1024), (383, 256), (211, 128)]
def x132 : List ℕ := [98047, 8191, 6143, 1471, 383, 211, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q132 : List (ℕ × ℕ) := [(98047, 65536), (8191, 4096), (6143, 4096), (1471, 1024), (211, 128)]
def x133 : List ℕ := [131071, 8191, 6143, 1471, 383, 211, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q133 : List (ℕ × ℕ) := [(131071, 65536), (8191, 4096), (6143, 4096), (1471, 1024), (383, 256), (211, 128)]
def x134 : List ℕ := [383, 211, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q134 : List (ℕ × ℕ) := [(383, 256), (211, 128), (23, 16)]
def x135 : List ℕ := [131071, 24571, 8191, 6143, 1151, 421, 211, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q135 : List (ℕ × ℕ) := [(131071, 65536), (24571, 16384), (8191, 4096), (1151, 1024), (421, 256), (23, 16)]
def x136 : List ℕ := [8191, 6143, 1151, 421, 211, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q136 : List (ℕ × ℕ) := [(8191, 4096), (6143, 4096), (1151, 1024), (421, 256), (23, 16)]
def x137 : List ℕ := [8191, 6143, 5051, 1471, 421, 211, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q137 : List (ℕ × ℕ) := [(8191, 4096), (6143, 4096), (5051, 4096), (1471, 1024)]
def x138 : List ℕ := [1103, 421, 211, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q138 : List (ℕ × ℕ) := [(1103, 1024), (421, 256)]
def x139 : List ℕ := [1151, 421, 211, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q139 : List (ℕ × ℕ) := [(1151, 1024), (421, 256), (23, 16)]
def x140 : List ℕ := [367, 211, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q140 : List (ℕ × ℕ) := [(367, 256), (211, 128)]
def x141 : List ℕ := [421, 211, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q141 : List (ℕ × ℕ) := [(421, 256), (23, 16)]
def x142 : List ℕ := [562943, 524287, 216991, 131071, 16381, 8191, 6781, 3391, 3061, 1531, 733, 367, 383, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q142 : List (ℕ × ℕ) := [(562943, 524288), (524287, 262144), (216991, 131072), (131071, 65536), (16381, 8192), (3061, 2048)]
def x143 : List ℕ := [524287, 433981, 216991, 131071, 16381, 8191, 6781, 3391, 3061, 1531, 733, 367, 383, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q143 : List (ℕ × ℕ) := [(524287, 262144), (433981, 262144), (131071, 65536), (16381, 8192), (3061, 2048), (733, 512)]
def x144 : List ℕ := [524287, 216991, 131071, 16381, 8191, 6781, 3391, 3061, 1531, 733, 367, 383, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q144 : List (ℕ × ℕ) := [(524287, 262144), (216991, 131072), (131071, 65536), (16381, 8192), (3061, 2048), (733, 512)]
def x145 : List ℕ := [8191, 6143, 3391, 3061, 1531, 733, 367, 383, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q145 : List (ℕ × ℕ) := [(8191, 4096), (6143, 4096), (3391, 2048), (3061, 2048), (733, 512)]
def x146 : List ℕ := [8191, 6781, 3391, 3061, 1531, 733, 367, 383, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q146 : List (ℕ × ℕ) := [(8191, 4096), (6781, 4096), (3061, 2048), (733, 512)]
def x147 : List ℕ := [8191, 6121, 3391, 3061, 1531, 733, 367, 383, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q147 : List (ℕ × ℕ) := [(8191, 4096), (6121, 4096), (3391, 2048), (733, 512)]
def x148 : List ℕ := [20347, 12241, 8191, 6121, 5087, 3061, 1531, 733, 367, 383, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q148 : List (ℕ × ℕ) := [(20347, 16384), (12241, 8192), (8191, 4096), (733, 512)]
def x149 : List ℕ := [33548287, 1048573, 524287, 131071, 24481, 12241, 16381, 8191, 6121, 6143, 3061, 1531, 733, 367, 383, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q149 : List (ℕ × ℕ) := [(33548287, 16777216), (1048573, 524288), (131071, 65536), (24481, 16384), (6143, 4096), (733, 512), (53, 32)]
def x150 : List ℕ := [1572607, 524287, 131071, 24481, 12241, 16381, 8191, 6121, 6143, 3061, 1531, 733, 367, 383, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q150 : List (ℕ × ℕ) := [(1572607, 1048576), (524287, 262144), (131071, 65536), (24481, 16384), (16381, 8192), (733, 512), (53, 32)]
def x151 : List ℕ := [1048573, 524287, 131071, 24481, 12241, 16381, 8191, 6121, 6143, 3061, 1531, 733, 367, 383, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q151 : List (ℕ × ℕ) := [(1048573, 524288), (131071, 65536), (24481, 16384), (16381, 8192), (6143, 4096), (733, 512), (53, 32)]
def x152 : List ℕ := [524287, 131071, 24481, 12241, 16381, 8191, 6121, 6143, 3061, 1531, 733, 367, 383, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q152 : List (ℕ × ℕ) := [(524287, 262144), (131071, 65536), (24481, 16384), (16381, 8192), (6143, 4096), (733, 512), (53, 32)]
def x153 : List ℕ := [524287, 131071, 24571, 12241, 16381, 8191, 6121, 6143, 3061, 1531, 733, 367, 383, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q153 : List (ℕ × ℕ) := [(524287, 262144), (131071, 65536), (24571, 16384), (12241, 8192), (16381, 8192), (733, 512), (53, 32)]
def x154 : List ℕ := [131071, 24571, 12241, 16381, 8191, 6121, 6143, 3061, 1531, 733, 367, 383, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q154 : List (ℕ × ℕ) := [(131071, 65536), (24571, 16384), (12241, 8192), (16381, 8192), (733, 512), (53, 32)]
def x155 : List ℕ := [24481, 12241, 16381, 8191, 6121, 6143, 3061, 1531, 733, 367, 383, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q155 : List (ℕ × ℕ) := [(24481, 16384), (16381, 8192), (6143, 4096), (733, 512), (53, 32)]
def x156 : List ℕ := [24571, 12241, 16381, 8191, 6121, 6143, 3061, 1531, 733, 367, 383, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q156 : List (ℕ × ℕ) := [(24571, 16384), (12241, 8192), (16381, 8192), (733, 512), (53, 32)]
def x157 : List ℕ := [36857, 13567, 12241, 8191, 6121, 6143, 3061, 1531, 733, 367, 383, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q157 : List (ℕ × ℕ) := [(36857, 32768), (13567, 8192), (12241, 8192), (8191, 4096), (733, 512)]
def x158 : List ℕ := [4194271, 1572511, 524287, 131071, 49141, 24571, 24481, 12241, 8191, 6121, 6143, 3061, 1531, 733, 367, 383, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q158 : List (ℕ × ℕ) := [(4194271, 2097152), (1572511, 1048576), (524287, 262144), (24481, 16384), (8191, 4096), (733, 512), (53, 32)]
def x159 : List ℕ := [1572511, 524287, 131071, 49141, 24571, 24481, 12241, 8191, 6121, 6143, 3061, 1531, 733, 367, 383, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q159 : List (ℕ × ℕ) := [(1572511, 1048576), (524287, 262144), (131071, 65536), (24481, 16384), (8191, 4096), (733, 512), (53, 32)]
def x160 : List ℕ := [1048447, 524287, 131071, 49141, 24571, 24481, 12241, 8191, 6121, 6143, 3061, 1531, 733, 367, 383, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q160 : List (ℕ × ℕ) := [(1048447, 524288), (524287, 262144), (131071, 65536), (49141, 32768), (24481, 16384), (733, 512), (53, 32)]
def x161 : List ℕ := [131071, 49141, 24571, 24481, 12241, 8191, 6121, 6143, 3061, 1531, 733, 367, 383, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q161 : List (ℕ × ℕ) := [(131071, 65536), (49141, 32768), (24481, 16384), (8191, 4096), (733, 512), (53, 32)]
def x162 : List ℕ := [49141, 24571, 24481, 12241, 8191, 6121, 6143, 3061, 1531, 733, 367, 383, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q162 : List (ℕ × ℕ) := [(49141, 32768), (24481, 16384), (8191, 4096), (733, 512), (53, 32)]
def x163 : List ℕ := [24571, 24481, 12241, 8191, 6121, 6143, 3061, 1531, 733, 367, 383, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q163 : List (ℕ × ℕ) := [(24571, 16384), (24481, 16384), (8191, 4096), (733, 512), (53, 32)]
def x164 : List ℕ := [13567, 12241, 8191, 6121, 6143, 3061, 1531, 733, 367, 383, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q164 : List (ℕ × ℕ) := [(13567, 8192), (12241, 8192), (8191, 4096), (6143, 4096), (733, 512)]
def x165 : List ℕ := [8191, 6121, 6143, 3061, 1531, 733, 367, 383, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q165 : List (ℕ × ℕ) := [(8191, 4096), (6121, 4096), (6143, 4096), (733, 512), (53, 32)]
def x166 : List ℕ := [8191, 6121, 5087, 3061, 1531, 733, 367, 383, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q166 : List (ℕ × ℕ) := [(8191, 4096), (6121, 4096), (5087, 4096), (733, 512)]
def x167 : List ℕ := [8191, 6121, 4397, 3061, 1531, 733, 367, 383, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q167 : List (ℕ × ℕ) := [(8191, 4096), (6121, 4096), (4397, 4096), (53, 32)]
def x168 : List ℕ := [8191, 6143, 4397, 3061, 1531, 733, 367, 383, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q168 : List (ℕ × ℕ) := [(8191, 4096), (6143, 4096), (4397, 4096), (3061, 2048), (53, 32)]
def x169 : List ℕ := [8191, 6781, 6143, 4397, 3391, 1531, 733, 367, 383, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q169 : List (ℕ × ℕ) := [(8191, 4096), (6781, 4096), (6143, 4096), (4397, 4096), (1531, 1024)]
def x170 : List ℕ := [3061, 1531, 733, 367, 383, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q170 : List (ℕ × ℕ) := [(3061, 2048), (733, 512), (53, 32)]
def x171 : List ℕ := [3391, 1531, 733, 367, 383, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q171 : List (ℕ × ℕ) := [(3391, 2048), (1531, 1024), (733, 512)]
def x172 : List ℕ := [1531, 1151, 367, 383, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q172 : List (ℕ × ℕ) := [(1531, 1024), (1151, 1024), (367, 256), (53, 32)]
def x173 : List ℕ := [733, 367, 383, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q173 : List (ℕ × ℕ) := [(733, 512), (383, 256), (53, 32)]
def x174 : List ℕ := [191, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q174 : List (ℕ × ℕ) := [(191, 128), (53, 32), (23, 16)]
def x175 : List ℕ := [53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q175 : List (ℕ × ℕ) := [(53, 32), (23, 16)]
def x176 : List ℕ := [127, 53, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q176 : List (ℕ × ℕ) := [(127, 64), (53, 32), (23, 16)]

set_option maxHeartbeats 0 in
theorem c172 : search []
      100000 2049 2048 2 [398581] q172 (succProd x172) x172.prod
      (genZ 2049 q172 (succProd x172) 14 1 (2 * 2048) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c169 : search []
      100000 8193 8192 2 [398581] q169 (succProd x169) x169.prod
      (genZ 8193 q169 (succProd x169) 14 1 (2 * 8192) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c171 : search [(x169.prod, 8193, succProd x169, 8192, 2, [398581], q169)]
      100000 4097 4096 2 [398581] q171 (succProd x171) x171.prod
      (genZ 4097 q171 (succProd x171) 14 1 (2 * 4096) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c162 : search []
      100000 131073 131072 3 [398581] q162 (succProd x162) x162.prod
      (genZ 131073 q162 (succProd x162) 14 1 (2 * 131072) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c161 : search []
      100000 524289 524288 3 [] q161 (succProd x161) x161.prod
      (genZ 524289 q161 (succProd x161) 14 1 (2 * 524288) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c158 : search []
      100000 4194305 4194304 3 [] q158 (succProd x158) x158.prod
      (genZ 4194305 q158 (succProd x158) 14 1 (2 * 4194304) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c159 : search [(x158.prod, 4194305, succProd x158, 4194304, 3, [], q158)]
      100000 2097153 2097152 3 [] q159 (succProd x159) x159.prod
      (genZ 2097153 q159 (succProd x159) 14 1 (2 * 2097152) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c160 : search []
      100000 1048577 1048576 3 [] q160 (succProd x160) x160.prod
      (genZ 1048577 q160 (succProd x160) 14 1 (2 * 1048576) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c163 : search [(x162.prod, 131073, succProd x162, 131072, 3, [398581], q162),
      (x161.prod, 524289, succProd x161, 524288, 3, [], q161),
      (x159.prod, 2097153, succProd x159, 2097152, 3, [], q159),
      (x160.prod, 1048577, succProd x160, 1048576, 3, [], q160)]
      100000 32769 32768 3 [398581] q163 (succProd x163) x163.prod
      (genZ 32769 q163 (succProd x163) 14 1 (2 * 32768) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c157 : search []
      100000 65537 65536 3 [398581] q157 (succProd x157) x157.prod
      (genZ 65537 q157 (succProd x157) 14 1 (2 * 65536) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c164 : search [(x157.prod, 65537, succProd x157, 65536, 3, [398581], q157)]
      100000 16385 16384 2 [398581] q164 (succProd x164) x164.prod
      (genZ 16385 q164 (succProd x164) 14 1 (2 * 16384) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c153 : search []
      100000 524289 524288 3 [] q153 (succProd x153) x153.prod
      (genZ 524289 q153 (succProd x153) 14 1 (2 * 524288) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c154 : search [(x153.prod, 524289, succProd x153, 524288, 3, [], q153)]
      100000 131073 131072 3 [398581] q154 (succProd x154) x154.prod
      (genZ 131073 q154 (succProd x154) 14 1 (2 * 131072) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c156 : search [(x154.prod, 131073, succProd x154, 131072, 3, [398581], q154)]
      100000 32769 32768 3 [398581] q156 (succProd x156) x156.prod
      (genZ 32769 q156 (succProd x156) 14 1 (2 * 32768) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c150 : search []
      100000 2097153 2097152 3 [] q150 (succProd x150) x150.prod
      (genZ 2097153 q150 (succProd x150) 14 1 (2 * 2097152) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c149 : search []
      100000 33554433 33554432 4 [] q149 (succProd x149) x149.prod
      (genZ 33554433 q149 (succProd x149) 14 1 (2 * 33554432) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c151 : search [(x149.prod, 33554433, succProd x149, 33554432, 4, [], q149)]
      100000 1048577 1048576 3 [] q151 (succProd x151) x151.prod
      (genZ 1048577 q151 (succProd x151) 14 1 (2 * 1048576) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c152 : search [(x150.prod, 2097153, succProd x150, 2097152, 3, [], q150),
      (x151.prod, 1048577, succProd x151, 1048576, 3, [], q151)]
      100000 524289 524288 3 [] q152 (succProd x152) x152.prod
      (genZ 524289 q152 (succProd x152) 14 1 (2 * 524288) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c155 : search [(x152.prod, 524289, succProd x152, 524288, 3, [], q152)]
      100000 32769 32768 3 [398581] q155 (succProd x155) x155.prod
      (genZ 32769 q155 (succProd x155) 14 1 (2 * 32768) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c165 : search [(x163.prod, 32769, succProd x163, 32768, 3, [398581], q163),
      (x164.prod, 16385, succProd x164, 16384, 2, [398581], q164),
      (x156.prod, 32769, succProd x156, 32768, 3, [398581], q156),
      (x155.prod, 32769, succProd x155, 32768, 3, [398581], q155)]
      100000 8193 8192 2 [398581] q165 (succProd x165) x165.prod
      (genZ 8193 q165 (succProd x165) 14 1 (2 * 8192) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c148 : search []
      100000 65537 65536 3 [398581] q148 (succProd x148) x148.prod
      (genZ 65537 q148 (succProd x148) 14 1 (2 * 65536) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c166 : search [(x148.prod, 65537, succProd x148, 65536, 3, [398581], q148)]
      100000 8193 8192 2 [398581] q166 (succProd x166) x166.prod
      (genZ 8193 q166 (succProd x166) 14 1 (2 * 8192) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c167 : search []
      100000 8193 8192 2 [398581] q167 (succProd x167) x167.prod
      (genZ 8193 q167 (succProd x167) 14 1 (2 * 8192) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c168 : search []
      100000 8193 8192 2 [398581] q168 (succProd x168) x168.prod
      (genZ 8193 q168 (succProd x168) 14 1 (2 * 8192) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c170 : search [(x165.prod, 8193, succProd x165, 8192, 2, [398581], q165),
      (x166.prod, 8193, succProd x166, 8192, 2, [398581], q166),
      (x167.prod, 8193, succProd x167, 8192, 2, [398581], q167),
      (x168.prod, 8193, succProd x168, 8192, 2, [398581], q168)]
      100000 4097 4096 2 [398581] q170 (succProd x170) x170.prod
      (genZ 4097 q170 (succProd x170) 14 1 (2 * 4096) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c147 : search []
      100000 8193 8192 2 [398581] q147 (succProd x147) x147.prod
      (genZ 8193 q147 (succProd x147) 14 1 (2 * 8192) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c142 : search []
      100000 1048577 1048576 3 [] q142 (succProd x142) x142.prod
      (genZ 1048577 q142 (succProd x142) 14 1 (2 * 1048576) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c144 : search [(x142.prod, 1048577, succProd x142, 1048576, 3, [], q142)]
      100000 524289 524288 3 [] q144 (succProd x144) x144.prod
      (genZ 524289 q144 (succProd x144) 14 1 (2 * 524288) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c143 : search []
      100000 524289 524288 3 [] q143 (succProd x143) x143.prod
      (genZ 524289 q143 (succProd x143) 14 1 (2 * 524288) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c146 : search [(x144.prod, 524289, succProd x144, 524288, 3, [], q144),
      (x143.prod, 524289, succProd x143, 524288, 3, [], q143)]
      100000 8193 8192 2 [398581] q146 (succProd x146) x146.prod
      (genZ 8193 q146 (succProd x146) 14 1 (2 * 8192) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c145 : search []
      100000 8193 8192 2 [398581] q145 (succProd x145) x145.prod
      (genZ 8193 q145 (succProd x145) 14 1 (2 * 8192) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c173 : search [(x171.prod, 4097, succProd x171, 4096, 2, [398581], q171),
      (x170.prod, 4097, succProd x170, 4096, 2, [398581], q170),
      (x147.prod, 8193, succProd x147, 8192, 2, [398581], q147),
      (x146.prod, 8193, succProd x146, 8192, 2, [398581], q146),
      (x145.prod, 8193, succProd x145, 8192, 2, [398581], q145)]
      100000 1025 1024 2 [398581] q173 (succProd x173) x173.prod
      (genZ 1025 q173 (succProd x173) 14 1 (2 * 1024) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c175 : search [(x172.prod, 2049, succProd x172, 2048, 2, [398581], q172),
      (x173.prod, 1025, succProd x173, 1024, 2, [398581], q173)]
      100000 257 256 2 [617, 257, 398581] q175 (succProd x175) x175.prod
      (genZ 257 q175 (succProd x175) 14 1 (2 * 256) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c140 : search []
      100000 513 512 2 [617, 398581] q140 (succProd x140) x140.prod
      (genZ 513 q140 (succProd x140) 14 1 (2 * 512) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c137 : search []
      100000 8193 8192 2 [398581] q137 (succProd x137) x137.prod
      (genZ 8193 q137 (succProd x137) 14 1 (2 * 8192) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c138 : search []
      100000 2049 2048 2 [398581] q138 (succProd x138) x138.prod
      (genZ 2049 q138 (succProd x138) 14 1 (2 * 2048) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c135 : search []
      100000 131073 131072 3 [398581] q135 (succProd x135) x135.prod
      (genZ 131073 q135 (succProd x135) 14 1 (2 * 131072) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c136 : search [(x135.prod, 131073, succProd x135, 131072, 3, [398581], q135)]
      100000 8193 8192 2 [398581] q136 (succProd x136) x136.prod
      (genZ 8193 q136 (succProd x136) 14 1 (2 * 8192) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c139 : search [(x136.prod, 8193, succProd x136, 8192, 2, [398581], q136)]
      100000 2049 2048 2 [398581] q139 (succProd x139) x139.prod
      (genZ 2049 q139 (succProd x139) 14 1 (2 * 2048) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c141 : search [(x137.prod, 8193, succProd x137, 8192, 2, [398581], q137),
      (x138.prod, 2049, succProd x138, 2048, 2, [398581], q138),
      (x139.prod, 2049, succProd x139, 2048, 2, [398581], q139)]
      100000 513 512 2 [617, 398581] q141 (succProd x141) x141.prod
      (genZ 513 q141 (succProd x141) 14 1 (2 * 512) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c134 : search []
      100000 2049 2048 2 [398581] q134 (succProd x134) x134.prod
      (genZ 2049 q134 (succProd x134) 14 1 (2 * 2048) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c122 : search []
      100000 2097153 2097152 3 [] q122 (succProd x122) x122.prod
      (genZ 2097153 q122 (succProd x122) 14 1 (2 * 2097152) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c123 : search []
      100000 2097153 2097152 3 [] q123 (succProd x123) x123.prod
      (genZ 2097153 q123 (succProd x123) 14 1 (2 * 2097152) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c126 : search [(x122.prod, 2097153, succProd x122, 2097152, 3, [], q122),
      (x123.prod, 2097153, succProd x123, 2097152, 3, [], q123)]
      100000 1048577 1048576 3 [] q126 (succProd x126) x126.prod
      (genZ 1048577 q126 (succProd x126) 14 1 (2 * 1048576) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c125 : search []
      100000 1048577 1048576 3 [] q125 (succProd x125) x125.prod
      (genZ 1048577 q125 (succProd x125) 14 1 (2 * 1048576) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c127 : search []
      100000 1048577 1048576 3 [] q127 (succProd x127) x127.prod
      (genZ 1048577 q127 (succProd x127) 14 1 (2 * 1048576) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c124 : search []
      100000 1048577 1048576 3 [] q124 (succProd x124) x124.prod
      (genZ 1048577 q124 (succProd x124) 14 1 (2 * 1048576) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c128 : search []
      100000 1048577 1048576 3 [] q128 (succProd x128) x128.prod
      (genZ 1048577 q128 (succProd x128) 14 1 (2 * 1048576) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c129 : search [(x126.prod, 1048577, succProd x126, 1048576, 3, [], q126),
      (x125.prod, 1048577, succProd x125, 1048576, 3, [], q125),
      (x127.prod, 1048577, succProd x127, 1048576, 3, [], q127),
      (x124.prod, 1048577, succProd x124, 1048576, 3, [], q124),
      (x128.prod, 1048577, succProd x128, 1048576, 3, [], q128)]
      100000 524289 524288 3 [] q129 (succProd x129) x129.prod
      (genZ 524289 q129 (succProd x129) 14 1 (2 * 524288) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c131 : search [(x129.prod, 524289, succProd x129, 524288, 3, [], q129)]
      100000 262145 262144 3 [398581] q131 (succProd x131) x131.prod
      (genZ 262145 q131 (succProd x131) 14 1 (2 * 262144) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c121 : search []
      100000 524289 524288 3 [] q121 (succProd x121) x121.prod
      (genZ 524289 q121 (succProd x121) 14 1 (2 * 524288) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c119 : search []
      100000 16777217 16777216 4 [] q119 (succProd x119) x119.prod
      (genZ 16777217 q119 (succProd x119) 14 1 (2 * 16777216) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c120 : search [(x119.prod, 16777217, succProd x119, 16777216, 4, [], q119)]
      100000 4194305 4194304 3 [] q120 (succProd x120) x120.prod
      (genZ 4194305 q120 (succProd x120) 14 1 (2 * 4194304) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c130 : search [(x121.prod, 524289, succProd x121, 524288, 3, [], q121),
      (x120.prod, 4194305, succProd x120, 4194304, 3, [], q120)]
      100000 262145 262144 3 [398581] q130 (succProd x130) x130.prod
      (genZ 262145 q130 (succProd x130) 14 1 (2 * 262144) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c133 : search [(x131.prod, 262145, succProd x131, 262144, 3, [398581], q131),
      (x130.prod, 262145, succProd x130, 262144, 3, [398581], q130)]
      100000 131073 131072 3 [398581] q133 (succProd x133) x133.prod
      (genZ 131073 q133 (succProd x133) 14 1 (2 * 131072) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c132 : search []
      100000 131073 131072 3 [398581] q132 (succProd x132) x132.prod
      (genZ 131073 q132 (succProd x132) 14 1 (2 * 131072) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c117 : search []
      100000 8193 8192 2 [398581] q117 (succProd x117) x117.prod
      (genZ 8193 q117 (succProd x117) 14 1 (2 * 8192) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c113 : search []
      100000 131073 131072 3 [398581] q113 (succProd x113) x113.prod
      (genZ 131073 q113 (succProd x113) 14 1 (2 * 131072) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c114 : search [(x113.prod, 131073, succProd x113, 131072, 3, [398581], q113)]
      100000 65537 65536 3 [398581] q114 (succProd x114) x114.prod
      (genZ 65537 q114 (succProd x114) 14 1 (2 * 65536) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c109 : search []
      100000 262145 262144 3 [398581] q109 (succProd x109) x109.prod
      (genZ 262145 q109 (succProd x109) 14 1 (2 * 262144) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c110 : search [(x109.prod, 262145, succProd x109, 262144, 3, [398581], q109)]
      100000 131073 131072 3 [398581] q110 (succProd x110) x110.prod
      (genZ 131073 q110 (succProd x110) 14 1 (2 * 131072) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c112 : search []
      100000 131073 131072 3 [398581] q112 (succProd x112) x112.prod
      (genZ 131073 q112 (succProd x112) 14 1 (2 * 131072) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c111 : search []
      100000 131073 131072 3 [398581] q111 (succProd x111) x111.prod
      (genZ 131073 q111 (succProd x111) 14 1 (2 * 131072) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c116 : search [(x110.prod, 131073, succProd x110, 131072, 3, [398581], q110),
      (x112.prod, 131073, succProd x112, 131072, 3, [398581], q112),
      (x111.prod, 131073, succProd x111, 131072, 3, [398581], q111)]
      100000 65537 65536 3 [398581] q116 (succProd x116) x116.prod
      (genZ 65537 q116 (succProd x116) 14 1 (2 * 65536) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c115 : search []
      100000 65537 65536 3 [398581] q115 (succProd x115) x115.prod
      (genZ 65537 q115 (succProd x115) 14 1 (2 * 65536) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c108 : search []
      100000 524289 524288 3 [] q108 (succProd x108) x108.prod
      (genZ 524289 q108 (succProd x108) 14 1 (2 * 524288) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c118 : search [(x117.prod, 8193, succProd x117, 8192, 2, [398581], q117),
      (x114.prod, 65537, succProd x114, 65536, 3, [398581], q114),
      (x116.prod, 65537, succProd x116, 65536, 3, [398581], q116),
      (x115.prod, 65537, succProd x115, 65536, 3, [398581], q115),
      (x108.prod, 524289, succProd x108, 524288, 3, [], q108)]
      100000 4097 4096 2 [398581] q118 (succProd x118) x118.prod
      (genZ 4097 q118 (succProd x118) 14 1 (2 * 4096) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c105 : search []
      100000 8193 8192 2 [398581] q105 (succProd x105) x105.prod
      (genZ 8193 q105 (succProd x105) 14 1 (2 * 8192) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c102 : search []
      100000 1048577 1048576 3 [] q102 (succProd x102) x102.prod
      (genZ 1048577 q102 (succProd x102) 14 1 (2 * 1048576) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c103 : search [(x102.prod, 1048577, succProd x102, 1048576, 3, [], q102)]
      100000 16385 16384 2 [398581] q103 (succProd x103) x103.prod
      (genZ 16385 q103 (succProd x103) 14 1 (2 * 16384) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c104 : search [(x103.prod, 16385, succProd x103, 16384, 2, [398581], q103)]
      100000 8193 8192 2 [398581] q104 (succProd x104) x104.prod
      (genZ 8193 q104 (succProd x104) 14 1 (2 * 8192) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c106 : search []
      100000 8193 8192 2 [398581] q106 (succProd x106) x106.prod
      (genZ 8193 q106 (succProd x106) 14 1 (2 * 8192) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c107 : search [(x105.prod, 8193, succProd x105, 8192, 2, [398581], q105),
      (x104.prod, 8193, succProd x104, 8192, 2, [398581], q104),
      (x106.prod, 8193, succProd x106, 8192, 2, [398581], q106)]
      100000 513 512 2 [617, 398581] q107 (succProd x107) x107.prod
      (genZ 513 q107 (succProd x107) 14 1 (2 * 512) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c101 : search []
      100000 4097 4096 2 [398581] q101 (succProd x101) x101.prod
      (genZ 4097 q101 (succProd x101) 14 1 (2 * 4096) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c98 : search []
      100000 32769 32768 3 [398581] q98 (succProd x98) x98.prod
      (genZ 32769 q98 (succProd x98) 14 1 (2 * 32768) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c99 : search [(x98.prod, 32769, succProd x98, 32768, 3, [398581], q98)]
      100000 16385 16384 2 [398581] q99 (succProd x99) x99.prod
      (genZ 16385 q99 (succProd x99) 14 1 (2 * 16384) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c100 : search []
      100000 8193 8192 2 [398581] q100 (succProd x100) x100.prod
      (genZ 8193 q100 (succProd x100) 14 1 (2 * 8192) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c174 : search [(x107.prod, 513, succProd x107, 512, 2, [617, 398581], q107),
      (x101.prod, 4097, succProd x101, 4096, 2, [398581], q101),
      (x99.prod, 16385, succProd x99, 16384, 2, [398581], q99),
      (x100.prod, 8193, succProd x100, 8192, 2, [398581], q100)]
      100000 257 256 2 [617, 257, 398581] q174 (succProd x174) x174.prod
      (genZ 257 q174 (succProd x174) 14 1 (2 * 256) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c84 : search []
      100000 65537 65536 3 [398581] q84 (succProd x84) x84.prod
      (genZ 65537 q84 (succProd x84) 14 1 (2 * 65536) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c86 : search []
      100000 65537 65536 3 [398581] q86 (succProd x86) x86.prod
      (genZ 65537 q86 (succProd x86) 14 1 (2 * 65536) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c81 : search []
      100000 262145 262144 3 [398581] q81 (succProd x81) x81.prod
      (genZ 262145 q81 (succProd x81) 14 1 (2 * 262144) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c82 : search [(x81.prod, 262145, succProd x81, 262144, 3, [398581], q81)]
      100000 131073 131072 3 [398581] q82 (succProd x82) x82.prod
      (genZ 131073 q82 (succProd x82) 14 1 (2 * 131072) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c85 : search [(x82.prod, 131073, succProd x82, 131072, 3, [398581], q82)]
      100000 65537 65536 3 [398581] q85 (succProd x85) x85.prod
      (genZ 65537 q85 (succProd x85) 14 1 (2 * 65536) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c83 : search []
      100000 65537 65536 3 [398581] q83 (succProd x83) x83.prod
      (genZ 65537 q83 (succProd x83) 14 1 (2 * 65536) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c87 : search [(x84.prod, 65537, succProd x84, 65536, 3, [398581], q84),
      (x86.prod, 65537, succProd x86, 65536, 3, [398581], q86),
      (x85.prod, 65537, succProd x85, 65536, 3, [398581], q85),
      (x83.prod, 65537, succProd x83, 65536, 3, [398581], q83)]
      100000 32769 32768 3 [398581] q87 (succProd x87) x87.prod
      (genZ 32769 q87 (succProd x87) 14 1 (2 * 32768) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c92 : search [(x87.prod, 32769, succProd x87, 32768, 3, [398581], q87)]
      100000 16385 16384 2 [398581] q92 (succProd x92) x92.prod
      (genZ 16385 q92 (succProd x92) 14 1 (2 * 16384) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c88 : search []
      100000 16385 16384 2 [398581] q88 (succProd x88) x88.prod
      (genZ 16385 q88 (succProd x88) 14 1 (2 * 16384) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c78 : search []
      100000 524289 524288 3 [] q78 (succProd x78) x78.prod
      (genZ 524289 q78 (succProd x78) 14 1 (2 * 524288) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c79 : search [(x78.prod, 524289, succProd x78, 524288, 3, [], q78)]
      100000 65537 65536 3 [398581] q79 (succProd x79) x79.prod
      (genZ 65537 q79 (succProd x79) 14 1 (2 * 65536) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c80 : search [(x79.prod, 65537, succProd x79, 65536, 3, [398581], q79)]
      100000 32769 32768 3 [398581] q80 (succProd x80) x80.prod
      (genZ 32769 q80 (succProd x80) 14 1 (2 * 32768) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c75 : search []
      100000 1048577 1048576 3 [] q75 (succProd x75) x75.prod
      (genZ 1048577 q75 (succProd x75) 14 1 (2 * 1048576) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c74 : search []
      100000 4194305 4194304 3 [] q74 (succProd x74) x74.prod
      (genZ 4194305 q74 (succProd x74) 14 1 (2 * 4194304) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c73 : search []
      100000 4194305 4194304 3 [] q73 (succProd x73) x73.prod
      (genZ 4194305 q73 (succProd x73) 14 1 (2 * 4194304) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c76 : search [(x74.prod, 4194305, succProd x74, 4194304, 3, [], q74),
      (x73.prod, 4194305, succProd x73, 4194304, 3, [], q73)]
      100000 524289 524288 3 [] q76 (succProd x76) x76.prod
      (genZ 524289 q76 (succProd x76) 14 1 (2 * 524288) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c77 : search [(x75.prod, 1048577, succProd x75, 1048576, 3, [], q75),
      (x76.prod, 524289, succProd x76, 524288, 3, [], q76)]
      100000 131073 131072 3 [398581] q77 (succProd x77) x77.prod
      (genZ 131073 q77 (succProd x77) 14 1 (2 * 131072) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c91 : search [(x80.prod, 32769, succProd x80, 32768, 3, [398581], q80),
      (x77.prod, 131073, succProd x77, 131072, 3, [398581], q77)]
      100000 16385 16384 2 [398581] q91 (succProd x91) x91.prod
      (genZ 16385 q91 (succProd x91) 14 1 (2 * 16384) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c71 : search []
      100000 65537 65536 3 [398581] q71 (succProd x71) x71.prod
      (genZ 65537 q71 (succProd x71) 14 1 (2 * 65536) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c70 : search []
      100000 131073 131072 3 [398581] q70 (succProd x70) x70.prod
      (genZ 131073 q70 (succProd x70) 14 1 (2 * 131072) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c64 : search []
      100000 2097153 2097152 3 [] q64 (succProd x64) x64.prod
      (genZ 2097153 q64 (succProd x64) 14 1 (2 * 2097152) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c65 : search [(x64.prod, 2097153, succProd x64, 2097152, 3, [], q64)]
      100000 1048577 1048576 3 [] q65 (succProd x65) x65.prod
      (genZ 1048577 q65 (succProd x65) 14 1 (2 * 1048576) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c66 : search []
      100000 1048577 1048576 3 [] q66 (succProd x66) x66.prod
      (genZ 1048577 q66 (succProd x66) 14 1 (2 * 1048576) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c62 : search []
      100000 536870913 536870912 4 [] q62 (succProd x62) x62.prod
      (genZ 536870913 q62 (succProd x62) 14 1 (2 * 536870912) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c63 : search [(x62.prod, 536870913, succProd x62, 536870912, 4, [], q62)]
      100000 8388609 8388608 4 [] q63 (succProd x63) x63.prod
      (genZ 8388609 q63 (succProd x63) 14 1 (2 * 8388608) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c67 : search [(x63.prod, 8388609, succProd x63, 8388608, 4, [], q63)]
      100000 1048577 1048576 3 [] q67 (succProd x67) x67.prod
      (genZ 1048577 q67 (succProd x67) 14 1 (2 * 1048576) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c68 : search [(x65.prod, 1048577, succProd x65, 1048576, 3, [], q65),
      (x66.prod, 1048577, succProd x66, 1048576, 3, [], q66),
      (x67.prod, 1048577, succProd x67, 1048576, 3, [], q67)]
      100000 524289 524288 3 [] q68 (succProd x68) x68.prod
      (genZ 524289 q68 (succProd x68) 14 1 (2 * 524288) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c69 : search [(x68.prod, 524289, succProd x68, 524288, 3, [], q68)]
      100000 262145 262144 3 [398581] q69 (succProd x69) x69.prod
      (genZ 262145 q69 (succProd x69) 14 1 (2 * 262144) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c72 : search [(x71.prod, 65537, succProd x71, 65536, 3, [398581], q71),
      (x70.prod, 131073, succProd x70, 131072, 3, [398581], q70),
      (x69.prod, 262145, succProd x69, 262144, 3, [398581], q69)]
      100000 32769 32768 3 [398581] q72 (succProd x72) x72.prod
      (genZ 32769 q72 (succProd x72) 14 1 (2 * 32768) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c89 : search [(x72.prod, 32769, succProd x72, 32768, 3, [398581], q72)]
      100000 16385 16384 2 [398581] q89 (succProd x89) x89.prod
      (genZ 16385 q89 (succProd x89) 14 1 (2 * 16384) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c59 : search []
      100000 4194305 4194304 3 [] q59 (succProd x59) x59.prod
      (genZ 4194305 q59 (succProd x59) 14 1 (2 * 4194304) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c60 : search [(x59.prod, 4194305, succProd x59, 4194304, 3, [], q59)]
      100000 1048577 1048576 3 [] q60 (succProd x60) x60.prod
      (genZ 1048577 q60 (succProd x60) 14 1 (2 * 1048576) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c61 : search [(x60.prod, 1048577, succProd x60, 1048576, 3, [], q60)]
      100000 524289 524288 3 [] q61 (succProd x61) x61.prod
      (genZ 524289 q61 (succProd x61) 14 1 (2 * 524288) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c90 : search [(x61.prod, 524289, succProd x61, 524288, 3, [], q61)]
      100000 16385 16384 2 [398581] q90 (succProd x90) x90.prod
      (genZ 16385 q90 (succProd x90) 14 1 (2 * 16384) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c93 : search [(x92.prod, 16385, succProd x92, 16384, 2, [398581], q92),
      (x88.prod, 16385, succProd x88, 16384, 2, [398581], q88),
      (x91.prod, 16385, succProd x91, 16384, 2, [398581], q91),
      (x89.prod, 16385, succProd x89, 16384, 2, [398581], q89),
      (x90.prod, 16385, succProd x90, 16384, 2, [398581], q90)]
      100000 8193 8192 2 [398581] q93 (succProd x93) x93.prod
      (genZ 8193 q93 (succProd x93) 14 1 (2 * 8192) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c55 : search []
      100000 131073 131072 3 [398581] q55 (succProd x55) x55.prod
      (genZ 131073 q55 (succProd x55) 14 1 (2 * 131072) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c56 : search [(x55.prod, 131073, succProd x55, 131072, 3, [398581], q55)]
      100000 65537 65536 3 [398581] q56 (succProd x56) x56.prod
      (genZ 65537 q56 (succProd x56) 14 1 (2 * 65536) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c58 : search [(x56.prod, 65537, succProd x56, 65536, 3, [398581], q56)]
      100000 16385 16384 2 [398581] q58 (succProd x58) x58.prod
      (genZ 16385 q58 (succProd x58) 14 1 (2 * 16384) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c57 : search []
      100000 16385 16384 2 [398581] q57 (succProd x57) x57.prod
      (genZ 16385 q57 (succProd x57) 14 1 (2 * 16384) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c94 : search [(x58.prod, 16385, succProd x58, 16384, 2, [398581], q58),
      (x57.prod, 16385, succProd x57, 16384, 2, [398581], q57)]
      100000 8193 8192 2 [398581] q94 (succProd x94) x94.prod
      (genZ 8193 q94 (succProd x94) 14 1 (2 * 8192) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c54 : search []
      100000 32769 32768 3 [398581] q54 (succProd x54) x54.prod
      (genZ 32769 q54 (succProd x54) 14 1 (2 * 32768) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c95 : search [(x54.prod, 32769, succProd x54, 32768, 3, [398581], q54)]
      100000 8193 8192 2 [398581] q95 (succProd x95) x95.prod
      (genZ 8193 q95 (succProd x95) 14 1 (2 * 8192) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c96 : search [(x93.prod, 8193, succProd x93, 8192, 2, [398581], q93),
      (x94.prod, 8193, succProd x94, 8192, 2, [398581], q94),
      (x95.prod, 8193, succProd x95, 8192, 2, [398581], q95)]
      100000 4097 4096 2 [398581] q96 (succProd x96) x96.prod
      (genZ 4097 q96 (succProd x96) 14 1 (2 * 4096) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c53 : search []
      100000 8193 8192 2 [398581] q53 (succProd x53) x53.prod
      (genZ 8193 q53 (succProd x53) 14 1 (2 * 8192) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c46 : search []
      100000 65537 65536 3 [398581] q46 (succProd x46) x46.prod
      (genZ 65537 q46 (succProd x46) 14 1 (2 * 65536) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c44 : search []
      100000 262145 262144 3 [398581] q44 (succProd x44) x44.prod
      (genZ 262145 q44 (succProd x44) 14 1 (2 * 262144) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c45 : search [(x44.prod, 262145, succProd x44, 262144, 3, [398581], q44)]
      100000 131073 131072 3 [398581] q45 (succProd x45) x45.prod
      (genZ 131073 q45 (succProd x45) 14 1 (2 * 131072) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c48 : search [(x45.prod, 131073, succProd x45, 131072, 3, [398581], q45)]
      100000 65537 65536 3 [398581] q48 (succProd x48) x48.prod
      (genZ 65537 q48 (succProd x48) 14 1 (2 * 65536) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c43 : search []
      100000 131073 131072 3 [398581] q43 (succProd x43) x43.prod
      (genZ 131073 q43 (succProd x43) 14 1 (2 * 131072) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c47 : search [(x43.prod, 131073, succProd x43, 131072, 3, [398581], q43)]
      100000 65537 65536 3 [398581] q47 (succProd x47) x47.prod
      (genZ 65537 q47 (succProd x47) 14 1 (2 * 65536) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c50 : search [(x46.prod, 65537, succProd x46, 65536, 3, [398581], q46),
      (x48.prod, 65537, succProd x48, 65536, 3, [398581], q48),
      (x47.prod, 65537, succProd x47, 65536, 3, [398581], q47)]
      100000 32769 32768 3 [398581] q50 (succProd x50) x50.prod
      (genZ 32769 q50 (succProd x50) 14 1 (2 * 32768) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c39 : search []
      100000 262145 262144 3 [398581] q39 (succProd x39) x39.prod
      (genZ 262145 q39 (succProd x39) 14 1 (2 * 262144) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c40 : search [(x39.prod, 262145, succProd x39, 262144, 3, [398581], q39)]
      100000 131073 131072 3 [398581] q40 (succProd x40) x40.prod
      (genZ 131073 q40 (succProd x40) 14 1 (2 * 131072) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c37 : search []
      100000 262145 262144 3 [398581] q37 (succProd x37) x37.prod
      (genZ 262145 q37 (succProd x37) 14 1 (2 * 262144) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c35 : search []
      100000 524289 524288 3 [] q35 (succProd x35) x35.prod
      (genZ 524289 q35 (succProd x35) 14 1 (2 * 524288) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c30 : search []
      100000 4194305 4194304 3 [] q30 (succProd x30) x30.prod
      (genZ 4194305 q30 (succProd x30) 14 1 (2 * 4194304) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c31 : search []
      100000 4194305 4194304 3 [] q31 (succProd x31) x31.prod
      (genZ 4194305 q31 (succProd x31) 14 1 (2 * 4194304) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c33 : search [(x30.prod, 4194305, succProd x30, 4194304, 3, [], q30),
      (x31.prod, 4194305, succProd x31, 4194304, 3, [], q31)]
      100000 1048577 1048576 3 [] q33 (succProd x33) x33.prod
      (genZ 1048577 q33 (succProd x33) 14 1 (2 * 1048576) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c29 : search []
      100000 4194305 4194304 3 [] q29 (succProd x29) x29.prod
      (genZ 4194305 q29 (succProd x29) 14 1 (2 * 4194304) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c32 : search [(x29.prod, 4194305, succProd x29, 4194304, 3, [], q29)]
      100000 1048577 1048576 3 [] q32 (succProd x32) x32.prod
      (genZ 1048577 q32 (succProd x32) 14 1 (2 * 1048576) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c34 : search []
      100000 1048577 1048576 3 [] q34 (succProd x34) x34.prod
      (genZ 1048577 q34 (succProd x34) 14 1 (2 * 1048576) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c36 : search [(x35.prod, 524289, succProd x35, 524288, 3, [], q35),
      (x33.prod, 1048577, succProd x33, 1048576, 3, [], q33),
      (x32.prod, 1048577, succProd x32, 1048576, 3, [], q32),
      (x34.prod, 1048577, succProd x34, 1048576, 3, [], q34)]
      100000 262145 262144 3 [398581] q36 (succProd x36) x36.prod
      (genZ 262145 q36 (succProd x36) 14 1 (2 * 262144) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c28 : search []
      100000 524289 524288 3 [] q28 (succProd x28) x28.prod
      (genZ 524289 q28 (succProd x28) 14 1 (2 * 524288) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c26 : search []
      100000 1048577 1048576 3 [] q26 (succProd x26) x26.prod
      (genZ 1048577 q26 (succProd x26) 14 1 (2 * 1048576) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c27 : search [(x26.prod, 1048577, succProd x26, 1048576, 3, [], q26)]
      100000 524289 524288 3 [] q27 (succProd x27) x27.prod
      (genZ 524289 q27 (succProd x27) 14 1 (2 * 524288) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c38 : search []
      100000 262145 262144 3 [398581] q38 (succProd x38) x38.prod
      (genZ 262145 q38 (succProd x38) 14 1 (2 * 262144) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c24 : search []
      100000 1048577 1048576 3 [] q24 (succProd x24) x24.prod
      (genZ 1048577 q24 (succProd x24) 14 1 (2 * 1048576) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c25 : search [(x24.prod, 1048577, succProd x24, 1048576, 3, [], q24)]
      100000 524289 524288 3 [] q25 (succProd x25) x25.prod
      (genZ 524289 q25 (succProd x25) 14 1 (2 * 524288) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c41 : search [(x37.prod, 262145, succProd x37, 262144, 3, [398581], q37),
      (x36.prod, 262145, succProd x36, 262144, 3, [398581], q36),
      (x28.prod, 524289, succProd x28, 524288, 3, [], q28),
      (x27.prod, 524289, succProd x27, 524288, 3, [], q27),
      (x38.prod, 262145, succProd x38, 262144, 3, [398581], q38),
      (x25.prod, 524289, succProd x25, 524288, 3, [], q25)]
      100000 131073 131072 3 [398581] q41 (succProd x41) x41.prod
      (genZ 131073 q41 (succProd x41) 14 1 (2 * 131072) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c23 : search []
      100000 262145 262144 3 [398581] q23 (succProd x23) x23.prod
      (genZ 262145 q23 (succProd x23) 14 1 (2 * 262144) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c42 : search [(x23.prod, 262145, succProd x23, 262144, 3, [398581], q23)]
      100000 131073 131072 3 [398581] q42 (succProd x42) x42.prod
      (genZ 131073 q42 (succProd x42) 14 1 (2 * 131072) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c49 : search [(x40.prod, 131073, succProd x40, 131072, 3, [398581], q40),
      (x41.prod, 131073, succProd x41, 131072, 3, [398581], q41),
      (x42.prod, 131073, succProd x42, 131072, 3, [398581], q42)]
      100000 32769 32768 3 [398581] q49 (succProd x49) x49.prod
      (genZ 32769 q49 (succProd x49) 14 1 (2 * 32768) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c52 : search [(x50.prod, 32769, succProd x50, 32768, 3, [398581], q50),
      (x49.prod, 32769, succProd x49, 32768, 3, [398581], q49)]
      100000 8193 8192 2 [398581] q52 (succProd x52) x52.prod
      (genZ 8193 q52 (succProd x52) 14 1 (2 * 8192) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c21 : search []
      100000 131073 131072 3 [398581] q21 (succProd x21) x21.prod
      (genZ 131073 q21 (succProd x21) 14 1 (2 * 131072) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c18 : search []
      100000 131073 131072 3 [398581] q18 (succProd x18) x18.prod
      (genZ 131073 q18 (succProd x18) 14 1 (2 * 131072) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c15 : search []
      100000 524289 524288 3 [] q15 (succProd x15) x15.prod
      (genZ 524289 q15 (succProd x15) 14 1 (2 * 524288) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c12 : search []
      100000 4194305 4194304 3 [] q12 (succProd x12) x12.prod
      (genZ 4194305 q12 (succProd x12) 14 1 (2 * 4194304) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c11 : search []
      100000 4194305 4194304 3 [] q11 (succProd x11) x11.prod
      (genZ 4194305 q11 (succProd x11) 14 1 (2 * 4194304) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c13 : search []
      100000 1048577 1048576 3 [] q13 (succProd x13) x13.prod
      (genZ 1048577 q13 (succProd x13) 14 1 (2 * 1048576) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c14 : search [(x12.prod, 4194305, succProd x12, 4194304, 3, [], q12),
      (x11.prod, 4194305, succProd x11, 4194304, 3, [], q11),
      (x13.prod, 1048577, succProd x13, 1048576, 3, [], q13)]
      100000 524289 524288 3 [] q14 (succProd x14) x14.prod
      (genZ 524289 q14 (succProd x14) 14 1 (2 * 524288) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c16 : search [(x15.prod, 524289, succProd x15, 524288, 3, [], q15),
      (x14.prod, 524289, succProd x14, 524288, 3, [], q14)]
      100000 262145 262144 3 [398581] q16 (succProd x16) x16.prod
      (genZ 262145 q16 (succProd x16) 14 1 (2 * 262144) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c19 : search [(x16.prod, 262145, succProd x16, 262144, 3, [398581], q16)]
      100000 131073 131072 3 [398581] q19 (succProd x19) x19.prod
      (genZ 131073 q19 (succProd x19) 14 1 (2 * 131072) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c10 : search []
      100000 524289 524288 3 [] q10 (succProd x10) x10.prod
      (genZ 524289 q10 (succProd x10) 14 1 (2 * 524288) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c17 : search [(x10.prod, 524289, succProd x10, 524288, 3, [], q10)]
      100000 131073 131072 3 [398581] q17 (succProd x17) x17.prod
      (genZ 131073 q17 (succProd x17) 14 1 (2 * 131072) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c20 : search []
      100000 131073 131072 3 [398581] q20 (succProd x20) x20.prod
      (genZ 131073 q20 (succProd x20) 14 1 (2 * 131072) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c22 : search [(x21.prod, 131073, succProd x21, 131072, 3, [398581], q21),
      (x18.prod, 131073, succProd x18, 131072, 3, [398581], q18),
      (x19.prod, 131073, succProd x19, 131072, 3, [398581], q19),
      (x17.prod, 131073, succProd x17, 131072, 3, [398581], q17),
      (x20.prod, 131073, succProd x20, 131072, 3, [398581], q20)]
      100000 65537 65536 3 [398581] q22 (succProd x22) x22.prod
      (genZ 65537 q22 (succProd x22) 14 1 (2 * 65536) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c51 : search [(x22.prod, 65537, succProd x22, 65536, 3, [398581], q22)]
      100000 8193 8192 2 [398581] q51 (succProd x51) x51.prod
      (genZ 8193 q51 (succProd x51) 14 1 (2 * 8192) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c6 : search []
      100000 1048577 1048576 3 [] q6 (succProd x6) x6.prod
      (genZ 1048577 q6 (succProd x6) 14 1 (2 * 1048576) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c4 : search []
      100000 1048577 1048576 3 [] q4 (succProd x4) x4.prod
      (genZ 1048577 q4 (succProd x4) 14 1 (2 * 1048576) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c2 : search []
      100000 1048577 1048576 3 [] q2 (succProd x2) x2.prod
      (genZ 1048577 q2 (succProd x2) 14 1 (2 * 1048576) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c1 : search []
      100000 1048577 1048576 3 [] q1 (succProd x1) x1.prod
      (genZ 1048577 q1 (succProd x1) 14 1 (2 * 1048576) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c3 : search []
      100000 1048577 1048576 3 [] q3 (succProd x3) x3.prod
      (genZ 1048577 q3 (succProd x3) 14 1 (2 * 1048576) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c5 : search []
      100000 1048577 1048576 3 [] q5 (succProd x5) x5.prod
      (genZ 1048577 q5 (succProd x5) 14 1 (2 * 1048576) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c7 : search [(x6.prod, 1048577, succProd x6, 1048576, 3, [], q6),
      (x4.prod, 1048577, succProd x4, 1048576, 3, [], q4),
      (x2.prod, 1048577, succProd x2, 1048576, 3, [], q2),
      (x1.prod, 1048577, succProd x1, 1048576, 3, [], q1),
      (x3.prod, 1048577, succProd x3, 1048576, 3, [], q3),
      (x5.prod, 1048577, succProd x5, 1048576, 3, [], q5)]
      100000 524289 524288 3 [] q7 (succProd x7) x7.prod
      (genZ 524289 q7 (succProd x7) 14 1 (2 * 524288) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c8 : search [(x7.prod, 524289, succProd x7, 524288, 3, [], q7)]
      100000 131073 131072 3 [398581] q8 (succProd x8) x8.prod
      (genZ 131073 q8 (succProd x8) 14 1 (2 * 131072) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c9 : search []
      100000 131073 131072 3 [398581] q9 (succProd x9) x9.prod
      (genZ 131073 q9 (succProd x9) 14 1 (2 * 131072) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c97 : search []
      100000 4097 4096 2 [398581] q97 (succProd x97) x97.prod
      (genZ 4097 q97 (succProd x97) 14 1 (2 * 4096) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c176 : search [(x96.prod, 4097, succProd x96, 4096, 2, [398581], q96),
      (x53.prod, 8193, succProd x53, 8192, 2, [398581], q53),
      (x52.prod, 8193, succProd x52, 8192, 2, [398581], q52),
      (x51.prod, 8193, succProd x51, 8192, 2, [398581], q51),
      (x8.prod, 131073, succProd x8, 131072, 3, [398581], q8),
      (x9.prod, 131073, succProd x9, 131072, 3, [398581], q9),
      (x97.prod, 4097, succProd x97, 4096, 2, [398581], q97)]
      100000 129 128 2 [617, 257, 398581] q176 (succProd x176) x176.prod
      (genZ 129 q176 (succProd x176) 14 1 (2 * 128) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c0 : search [(x175.prod, 257, succProd x175, 256, 2, [617, 257, 398581], q175),
      (x140.prod, 513, succProd x140, 512, 2, [617, 398581], q140),
      (x141.prod, 513, succProd x141, 512, 2, [617, 398581], q141),
      (x134.prod, 2049, succProd x134, 2048, 2, [398581], q134),
      (x133.prod, 131073, succProd x133, 131072, 3, [398581], q133),
      (x132.prod, 131073, succProd x132, 131072, 3, [398581], q132),
      (x118.prod, 4097, succProd x118, 4096, 2, [398581], q118),
      (x174.prod, 257, succProd x174, 256, 2, [617, 257, 398581], q174),
      (x176.prod, 129, succProd x176, 128, 2, [617, 257, 398581], q176)]
      100000 3 (2 ^ Nat.log2 3) 1 (keepGe 3 x0) (mkOQ x0) (succProd x0) x0.prod
      (genZ 3 (mkOQ x0) (succProd x0) 14 1 (2 * 2 ^ Nat.log2 3) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem root_false {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 3 (2 ^ Nat.log2 3) 1 (keepGe 3 x0) (mkOQ x0) (succProd x0) x0.prod → False := by
  have d172 : ∀ X, Inv P X 2049 2048 2 [398581] q172 (succProd x172) x172.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c172
  have d169 : ∀ X, Inv P X 8193 8192 2 [398581] q169 (succProd x169) x169.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c169
  have d171 : ∀ X, Inv P X 4097 4096 2 [398581] q171 (succProd x171) x171.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d169) _ _ _ _ _ _ _ _ (by norm_num) c171
  have d162 : ∀ X, Inv P X 131073 131072 3 [398581] q162 (succProd x162) x162.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c162
  have d161 : ∀ X, Inv P X 524289 524288 3 [] q161 (succProd x161) x161.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c161
  have d158 : ∀ X, Inv P X 4194305 4194304 3 [] q158 (succProd x158) x158.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c158
  have d159 : ∀ X, Inv P X 2097153 2097152 3 [] q159 (succProd x159) x159.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d158) _ _ _ _ _ _ _ _ (by norm_num) c159
  have d160 : ∀ X, Inv P X 1048577 1048576 3 [] q160 (succProd x160) x160.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c160
  have d163 : ∀ X, Inv P X 32769 32768 3 [398581] q163 (succProd x163) x163.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d162
      · exact d161
      · exact d159
      · exact d160) _ _ _ _ _ _ _ _ (by norm_num) c163
  have d157 : ∀ X, Inv P X 65537 65536 3 [398581] q157 (succProd x157) x157.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c157
  have d164 : ∀ X, Inv P X 16385 16384 2 [398581] q164 (succProd x164) x164.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d157) _ _ _ _ _ _ _ _ (by norm_num) c164
  have d153 : ∀ X, Inv P X 524289 524288 3 [] q153 (succProd x153) x153.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c153
  have d154 : ∀ X, Inv P X 131073 131072 3 [398581] q154 (succProd x154) x154.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d153) _ _ _ _ _ _ _ _ (by norm_num) c154
  have d156 : ∀ X, Inv P X 32769 32768 3 [398581] q156 (succProd x156) x156.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d154) _ _ _ _ _ _ _ _ (by norm_num) c156
  have d150 : ∀ X, Inv P X 2097153 2097152 3 [] q150 (succProd x150) x150.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c150
  have d149 : ∀ X, Inv P X 33554433 33554432 4 [] q149 (succProd x149) x149.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c149
  have d151 : ∀ X, Inv P X 1048577 1048576 3 [] q151 (succProd x151) x151.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d149) _ _ _ _ _ _ _ _ (by norm_num) c151
  have d152 : ∀ X, Inv P X 524289 524288 3 [] q152 (succProd x152) x152.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d150
      · exact d151) _ _ _ _ _ _ _ _ (by norm_num) c152
  have d155 : ∀ X, Inv P X 32769 32768 3 [398581] q155 (succProd x155) x155.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d152) _ _ _ _ _ _ _ _ (by norm_num) c155
  have d165 : ∀ X, Inv P X 8193 8192 2 [398581] q165 (succProd x165) x165.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d163
      · exact d164
      · exact d156
      · exact d155) _ _ _ _ _ _ _ _ (by norm_num) c165
  have d148 : ∀ X, Inv P X 65537 65536 3 [398581] q148 (succProd x148) x148.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c148
  have d166 : ∀ X, Inv P X 8193 8192 2 [398581] q166 (succProd x166) x166.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d148) _ _ _ _ _ _ _ _ (by norm_num) c166
  have d167 : ∀ X, Inv P X 8193 8192 2 [398581] q167 (succProd x167) x167.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c167
  have d168 : ∀ X, Inv P X 8193 8192 2 [398581] q168 (succProd x168) x168.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c168
  have d170 : ∀ X, Inv P X 4097 4096 2 [398581] q170 (succProd x170) x170.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d165
      · exact d166
      · exact d167
      · exact d168) _ _ _ _ _ _ _ _ (by norm_num) c170
  have d147 : ∀ X, Inv P X 8193 8192 2 [398581] q147 (succProd x147) x147.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c147
  have d142 : ∀ X, Inv P X 1048577 1048576 3 [] q142 (succProd x142) x142.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c142
  have d144 : ∀ X, Inv P X 524289 524288 3 [] q144 (succProd x144) x144.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d142) _ _ _ _ _ _ _ _ (by norm_num) c144
  have d143 : ∀ X, Inv P X 524289 524288 3 [] q143 (succProd x143) x143.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c143
  have d146 : ∀ X, Inv P X 8193 8192 2 [398581] q146 (succProd x146) x146.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d144
      · exact d143) _ _ _ _ _ _ _ _ (by norm_num) c146
  have d145 : ∀ X, Inv P X 8193 8192 2 [398581] q145 (succProd x145) x145.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c145
  have d173 : ∀ X, Inv P X 1025 1024 2 [398581] q173 (succProd x173) x173.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d171
      · exact d170
      · exact d147
      · exact d146
      · exact d145) _ _ _ _ _ _ _ _ (by norm_num) c173
  have d175 : ∀ X, Inv P X 257 256 2 [617, 257, 398581] q175 (succProd x175) x175.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d172
      · exact d173) _ _ _ _ _ _ _ _ (by norm_num) c175
  have d140 : ∀ X, Inv P X 513 512 2 [617, 398581] q140 (succProd x140) x140.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c140
  have d137 : ∀ X, Inv P X 8193 8192 2 [398581] q137 (succProd x137) x137.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c137
  have d138 : ∀ X, Inv P X 2049 2048 2 [398581] q138 (succProd x138) x138.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c138
  have d135 : ∀ X, Inv P X 131073 131072 3 [398581] q135 (succProd x135) x135.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c135
  have d136 : ∀ X, Inv P X 8193 8192 2 [398581] q136 (succProd x136) x136.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d135) _ _ _ _ _ _ _ _ (by norm_num) c136
  have d139 : ∀ X, Inv P X 2049 2048 2 [398581] q139 (succProd x139) x139.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d136) _ _ _ _ _ _ _ _ (by norm_num) c139
  have d141 : ∀ X, Inv P X 513 512 2 [617, 398581] q141 (succProd x141) x141.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d137
      · exact d138
      · exact d139) _ _ _ _ _ _ _ _ (by norm_num) c141
  have d134 : ∀ X, Inv P X 2049 2048 2 [398581] q134 (succProd x134) x134.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c134
  have d122 : ∀ X, Inv P X 2097153 2097152 3 [] q122 (succProd x122) x122.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c122
  have d123 : ∀ X, Inv P X 2097153 2097152 3 [] q123 (succProd x123) x123.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c123
  have d126 : ∀ X, Inv P X 1048577 1048576 3 [] q126 (succProd x126) x126.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d122
      · exact d123) _ _ _ _ _ _ _ _ (by norm_num) c126
  have d125 : ∀ X, Inv P X 1048577 1048576 3 [] q125 (succProd x125) x125.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c125
  have d127 : ∀ X, Inv P X 1048577 1048576 3 [] q127 (succProd x127) x127.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c127
  have d124 : ∀ X, Inv P X 1048577 1048576 3 [] q124 (succProd x124) x124.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c124
  have d128 : ∀ X, Inv P X 1048577 1048576 3 [] q128 (succProd x128) x128.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c128
  have d129 : ∀ X, Inv P X 524289 524288 3 [] q129 (succProd x129) x129.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d126
      · exact d125
      · exact d127
      · exact d124
      · exact d128) _ _ _ _ _ _ _ _ (by norm_num) c129
  have d131 : ∀ X, Inv P X 262145 262144 3 [398581] q131 (succProd x131) x131.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d129) _ _ _ _ _ _ _ _ (by norm_num) c131
  have d121 : ∀ X, Inv P X 524289 524288 3 [] q121 (succProd x121) x121.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c121
  have d119 : ∀ X, Inv P X 16777217 16777216 4 [] q119 (succProd x119) x119.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c119
  have d120 : ∀ X, Inv P X 4194305 4194304 3 [] q120 (succProd x120) x120.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d119) _ _ _ _ _ _ _ _ (by norm_num) c120
  have d130 : ∀ X, Inv P X 262145 262144 3 [398581] q130 (succProd x130) x130.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d121
      · exact d120) _ _ _ _ _ _ _ _ (by norm_num) c130
  have d133 : ∀ X, Inv P X 131073 131072 3 [398581] q133 (succProd x133) x133.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d131
      · exact d130) _ _ _ _ _ _ _ _ (by norm_num) c133
  have d132 : ∀ X, Inv P X 131073 131072 3 [398581] q132 (succProd x132) x132.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c132
  have d117 : ∀ X, Inv P X 8193 8192 2 [398581] q117 (succProd x117) x117.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c117
  have d113 : ∀ X, Inv P X 131073 131072 3 [398581] q113 (succProd x113) x113.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c113
  have d114 : ∀ X, Inv P X 65537 65536 3 [398581] q114 (succProd x114) x114.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d113) _ _ _ _ _ _ _ _ (by norm_num) c114
  have d109 : ∀ X, Inv P X 262145 262144 3 [398581] q109 (succProd x109) x109.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c109
  have d110 : ∀ X, Inv P X 131073 131072 3 [398581] q110 (succProd x110) x110.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d109) _ _ _ _ _ _ _ _ (by norm_num) c110
  have d112 : ∀ X, Inv P X 131073 131072 3 [398581] q112 (succProd x112) x112.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c112
  have d111 : ∀ X, Inv P X 131073 131072 3 [398581] q111 (succProd x111) x111.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c111
  have d116 : ∀ X, Inv P X 65537 65536 3 [398581] q116 (succProd x116) x116.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d110
      · exact d112
      · exact d111) _ _ _ _ _ _ _ _ (by norm_num) c116
  have d115 : ∀ X, Inv P X 65537 65536 3 [398581] q115 (succProd x115) x115.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c115
  have d108 : ∀ X, Inv P X 524289 524288 3 [] q108 (succProd x108) x108.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c108
  have d118 : ∀ X, Inv P X 4097 4096 2 [398581] q118 (succProd x118) x118.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d117
      · exact d114
      · exact d116
      · exact d115
      · exact d108) _ _ _ _ _ _ _ _ (by norm_num) c118
  have d105 : ∀ X, Inv P X 8193 8192 2 [398581] q105 (succProd x105) x105.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c105
  have d102 : ∀ X, Inv P X 1048577 1048576 3 [] q102 (succProd x102) x102.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c102
  have d103 : ∀ X, Inv P X 16385 16384 2 [398581] q103 (succProd x103) x103.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d102) _ _ _ _ _ _ _ _ (by norm_num) c103
  have d104 : ∀ X, Inv P X 8193 8192 2 [398581] q104 (succProd x104) x104.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d103) _ _ _ _ _ _ _ _ (by norm_num) c104
  have d106 : ∀ X, Inv P X 8193 8192 2 [398581] q106 (succProd x106) x106.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c106
  have d107 : ∀ X, Inv P X 513 512 2 [617, 398581] q107 (succProd x107) x107.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d105
      · exact d104
      · exact d106) _ _ _ _ _ _ _ _ (by norm_num) c107
  have d101 : ∀ X, Inv P X 4097 4096 2 [398581] q101 (succProd x101) x101.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c101
  have d98 : ∀ X, Inv P X 32769 32768 3 [398581] q98 (succProd x98) x98.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c98
  have d99 : ∀ X, Inv P X 16385 16384 2 [398581] q99 (succProd x99) x99.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d98) _ _ _ _ _ _ _ _ (by norm_num) c99
  have d100 : ∀ X, Inv P X 8193 8192 2 [398581] q100 (succProd x100) x100.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c100
  have d174 : ∀ X, Inv P X 257 256 2 [617, 257, 398581] q174 (succProd x174) x174.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d107
      · exact d101
      · exact d99
      · exact d100) _ _ _ _ _ _ _ _ (by norm_num) c174
  have d84 : ∀ X, Inv P X 65537 65536 3 [398581] q84 (succProd x84) x84.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c84
  have d86 : ∀ X, Inv P X 65537 65536 3 [398581] q86 (succProd x86) x86.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c86
  have d81 : ∀ X, Inv P X 262145 262144 3 [398581] q81 (succProd x81) x81.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c81
  have d82 : ∀ X, Inv P X 131073 131072 3 [398581] q82 (succProd x82) x82.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d81) _ _ _ _ _ _ _ _ (by norm_num) c82
  have d85 : ∀ X, Inv P X 65537 65536 3 [398581] q85 (succProd x85) x85.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d82) _ _ _ _ _ _ _ _ (by norm_num) c85
  have d83 : ∀ X, Inv P X 65537 65536 3 [398581] q83 (succProd x83) x83.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c83
  have d87 : ∀ X, Inv P X 32769 32768 3 [398581] q87 (succProd x87) x87.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d84
      · exact d86
      · exact d85
      · exact d83) _ _ _ _ _ _ _ _ (by norm_num) c87
  have d92 : ∀ X, Inv P X 16385 16384 2 [398581] q92 (succProd x92) x92.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d87) _ _ _ _ _ _ _ _ (by norm_num) c92
  have d88 : ∀ X, Inv P X 16385 16384 2 [398581] q88 (succProd x88) x88.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c88
  have d78 : ∀ X, Inv P X 524289 524288 3 [] q78 (succProd x78) x78.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c78
  have d79 : ∀ X, Inv P X 65537 65536 3 [398581] q79 (succProd x79) x79.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d78) _ _ _ _ _ _ _ _ (by norm_num) c79
  have d80 : ∀ X, Inv P X 32769 32768 3 [398581] q80 (succProd x80) x80.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d79) _ _ _ _ _ _ _ _ (by norm_num) c80
  have d75 : ∀ X, Inv P X 1048577 1048576 3 [] q75 (succProd x75) x75.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c75
  have d74 : ∀ X, Inv P X 4194305 4194304 3 [] q74 (succProd x74) x74.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c74
  have d73 : ∀ X, Inv P X 4194305 4194304 3 [] q73 (succProd x73) x73.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c73
  have d76 : ∀ X, Inv P X 524289 524288 3 [] q76 (succProd x76) x76.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d74
      · exact d73) _ _ _ _ _ _ _ _ (by norm_num) c76
  have d77 : ∀ X, Inv P X 131073 131072 3 [398581] q77 (succProd x77) x77.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d75
      · exact d76) _ _ _ _ _ _ _ _ (by norm_num) c77
  have d91 : ∀ X, Inv P X 16385 16384 2 [398581] q91 (succProd x91) x91.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d80
      · exact d77) _ _ _ _ _ _ _ _ (by norm_num) c91
  have d71 : ∀ X, Inv P X 65537 65536 3 [398581] q71 (succProd x71) x71.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c71
  have d70 : ∀ X, Inv P X 131073 131072 3 [398581] q70 (succProd x70) x70.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c70
  have d64 : ∀ X, Inv P X 2097153 2097152 3 [] q64 (succProd x64) x64.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c64
  have d65 : ∀ X, Inv P X 1048577 1048576 3 [] q65 (succProd x65) x65.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d64) _ _ _ _ _ _ _ _ (by norm_num) c65
  have d66 : ∀ X, Inv P X 1048577 1048576 3 [] q66 (succProd x66) x66.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c66
  have d62 : ∀ X, Inv P X 536870913 536870912 4 [] q62 (succProd x62) x62.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c62
  have d63 : ∀ X, Inv P X 8388609 8388608 4 [] q63 (succProd x63) x63.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d62) _ _ _ _ _ _ _ _ (by norm_num) c63
  have d67 : ∀ X, Inv P X 1048577 1048576 3 [] q67 (succProd x67) x67.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d63) _ _ _ _ _ _ _ _ (by norm_num) c67
  have d68 : ∀ X, Inv P X 524289 524288 3 [] q68 (succProd x68) x68.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d65
      · exact d66
      · exact d67) _ _ _ _ _ _ _ _ (by norm_num) c68
  have d69 : ∀ X, Inv P X 262145 262144 3 [398581] q69 (succProd x69) x69.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d68) _ _ _ _ _ _ _ _ (by norm_num) c69
  have d72 : ∀ X, Inv P X 32769 32768 3 [398581] q72 (succProd x72) x72.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d71
      · exact d70
      · exact d69) _ _ _ _ _ _ _ _ (by norm_num) c72
  have d89 : ∀ X, Inv P X 16385 16384 2 [398581] q89 (succProd x89) x89.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d72) _ _ _ _ _ _ _ _ (by norm_num) c89
  have d59 : ∀ X, Inv P X 4194305 4194304 3 [] q59 (succProd x59) x59.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c59
  have d60 : ∀ X, Inv P X 1048577 1048576 3 [] q60 (succProd x60) x60.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d59) _ _ _ _ _ _ _ _ (by norm_num) c60
  have d61 : ∀ X, Inv P X 524289 524288 3 [] q61 (succProd x61) x61.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d60) _ _ _ _ _ _ _ _ (by norm_num) c61
  have d90 : ∀ X, Inv P X 16385 16384 2 [398581] q90 (succProd x90) x90.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d61) _ _ _ _ _ _ _ _ (by norm_num) c90
  have d93 : ∀ X, Inv P X 8193 8192 2 [398581] q93 (succProd x93) x93.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d92
      · exact d88
      · exact d91
      · exact d89
      · exact d90) _ _ _ _ _ _ _ _ (by norm_num) c93
  have d55 : ∀ X, Inv P X 131073 131072 3 [398581] q55 (succProd x55) x55.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c55
  have d56 : ∀ X, Inv P X 65537 65536 3 [398581] q56 (succProd x56) x56.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d55) _ _ _ _ _ _ _ _ (by norm_num) c56
  have d58 : ∀ X, Inv P X 16385 16384 2 [398581] q58 (succProd x58) x58.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d56) _ _ _ _ _ _ _ _ (by norm_num) c58
  have d57 : ∀ X, Inv P X 16385 16384 2 [398581] q57 (succProd x57) x57.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c57
  have d94 : ∀ X, Inv P X 8193 8192 2 [398581] q94 (succProd x94) x94.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d58
      · exact d57) _ _ _ _ _ _ _ _ (by norm_num) c94
  have d54 : ∀ X, Inv P X 32769 32768 3 [398581] q54 (succProd x54) x54.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c54
  have d95 : ∀ X, Inv P X 8193 8192 2 [398581] q95 (succProd x95) x95.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d54) _ _ _ _ _ _ _ _ (by norm_num) c95
  have d96 : ∀ X, Inv P X 4097 4096 2 [398581] q96 (succProd x96) x96.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d93
      · exact d94
      · exact d95) _ _ _ _ _ _ _ _ (by norm_num) c96
  have d53 : ∀ X, Inv P X 8193 8192 2 [398581] q53 (succProd x53) x53.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c53
  have d46 : ∀ X, Inv P X 65537 65536 3 [398581] q46 (succProd x46) x46.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c46
  have d44 : ∀ X, Inv P X 262145 262144 3 [398581] q44 (succProd x44) x44.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c44
  have d45 : ∀ X, Inv P X 131073 131072 3 [398581] q45 (succProd x45) x45.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d44) _ _ _ _ _ _ _ _ (by norm_num) c45
  have d48 : ∀ X, Inv P X 65537 65536 3 [398581] q48 (succProd x48) x48.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d45) _ _ _ _ _ _ _ _ (by norm_num) c48
  have d43 : ∀ X, Inv P X 131073 131072 3 [398581] q43 (succProd x43) x43.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c43
  have d47 : ∀ X, Inv P X 65537 65536 3 [398581] q47 (succProd x47) x47.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d43) _ _ _ _ _ _ _ _ (by norm_num) c47
  have d50 : ∀ X, Inv P X 32769 32768 3 [398581] q50 (succProd x50) x50.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d46
      · exact d48
      · exact d47) _ _ _ _ _ _ _ _ (by norm_num) c50
  have d39 : ∀ X, Inv P X 262145 262144 3 [398581] q39 (succProd x39) x39.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c39
  have d40 : ∀ X, Inv P X 131073 131072 3 [398581] q40 (succProd x40) x40.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d39) _ _ _ _ _ _ _ _ (by norm_num) c40
  have d37 : ∀ X, Inv P X 262145 262144 3 [398581] q37 (succProd x37) x37.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c37
  have d35 : ∀ X, Inv P X 524289 524288 3 [] q35 (succProd x35) x35.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c35
  have d30 : ∀ X, Inv P X 4194305 4194304 3 [] q30 (succProd x30) x30.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c30
  have d31 : ∀ X, Inv P X 4194305 4194304 3 [] q31 (succProd x31) x31.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c31
  have d33 : ∀ X, Inv P X 1048577 1048576 3 [] q33 (succProd x33) x33.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d30
      · exact d31) _ _ _ _ _ _ _ _ (by norm_num) c33
  have d29 : ∀ X, Inv P X 4194305 4194304 3 [] q29 (succProd x29) x29.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c29
  have d32 : ∀ X, Inv P X 1048577 1048576 3 [] q32 (succProd x32) x32.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d29) _ _ _ _ _ _ _ _ (by norm_num) c32
  have d34 : ∀ X, Inv P X 1048577 1048576 3 [] q34 (succProd x34) x34.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c34
  have d36 : ∀ X, Inv P X 262145 262144 3 [398581] q36 (succProd x36) x36.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d35
      · exact d33
      · exact d32
      · exact d34) _ _ _ _ _ _ _ _ (by norm_num) c36
  have d28 : ∀ X, Inv P X 524289 524288 3 [] q28 (succProd x28) x28.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c28
  have d26 : ∀ X, Inv P X 1048577 1048576 3 [] q26 (succProd x26) x26.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c26
  have d27 : ∀ X, Inv P X 524289 524288 3 [] q27 (succProd x27) x27.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d26) _ _ _ _ _ _ _ _ (by norm_num) c27
  have d38 : ∀ X, Inv P X 262145 262144 3 [398581] q38 (succProd x38) x38.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c38
  have d24 : ∀ X, Inv P X 1048577 1048576 3 [] q24 (succProd x24) x24.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c24
  have d25 : ∀ X, Inv P X 524289 524288 3 [] q25 (succProd x25) x25.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d24) _ _ _ _ _ _ _ _ (by norm_num) c25
  have d41 : ∀ X, Inv P X 131073 131072 3 [398581] q41 (succProd x41) x41.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d37
      · exact d36
      · exact d28
      · exact d27
      · exact d38
      · exact d25) _ _ _ _ _ _ _ _ (by norm_num) c41
  have d23 : ∀ X, Inv P X 262145 262144 3 [398581] q23 (succProd x23) x23.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c23
  have d42 : ∀ X, Inv P X 131073 131072 3 [398581] q42 (succProd x42) x42.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d23) _ _ _ _ _ _ _ _ (by norm_num) c42
  have d49 : ∀ X, Inv P X 32769 32768 3 [398581] q49 (succProd x49) x49.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d40
      · exact d41
      · exact d42) _ _ _ _ _ _ _ _ (by norm_num) c49
  have d52 : ∀ X, Inv P X 8193 8192 2 [398581] q52 (succProd x52) x52.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d50
      · exact d49) _ _ _ _ _ _ _ _ (by norm_num) c52
  have d21 : ∀ X, Inv P X 131073 131072 3 [398581] q21 (succProd x21) x21.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c21
  have d18 : ∀ X, Inv P X 131073 131072 3 [398581] q18 (succProd x18) x18.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c18
  have d15 : ∀ X, Inv P X 524289 524288 3 [] q15 (succProd x15) x15.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c15
  have d12 : ∀ X, Inv P X 4194305 4194304 3 [] q12 (succProd x12) x12.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c12
  have d11 : ∀ X, Inv P X 4194305 4194304 3 [] q11 (succProd x11) x11.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c11
  have d13 : ∀ X, Inv P X 1048577 1048576 3 [] q13 (succProd x13) x13.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c13
  have d14 : ∀ X, Inv P X 524289 524288 3 [] q14 (succProd x14) x14.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d12
      · exact d11
      · exact d13) _ _ _ _ _ _ _ _ (by norm_num) c14
  have d16 : ∀ X, Inv P X 262145 262144 3 [398581] q16 (succProd x16) x16.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d15
      · exact d14) _ _ _ _ _ _ _ _ (by norm_num) c16
  have d19 : ∀ X, Inv P X 131073 131072 3 [398581] q19 (succProd x19) x19.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d16) _ _ _ _ _ _ _ _ (by norm_num) c19
  have d10 : ∀ X, Inv P X 524289 524288 3 [] q10 (succProd x10) x10.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c10
  have d17 : ∀ X, Inv P X 131073 131072 3 [398581] q17 (succProd x17) x17.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d10) _ _ _ _ _ _ _ _ (by norm_num) c17
  have d20 : ∀ X, Inv P X 131073 131072 3 [398581] q20 (succProd x20) x20.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c20
  have d22 : ∀ X, Inv P X 65537 65536 3 [398581] q22 (succProd x22) x22.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d21
      · exact d18
      · exact d19
      · exact d17
      · exact d20) _ _ _ _ _ _ _ _ (by norm_num) c22
  have d51 : ∀ X, Inv P X 8193 8192 2 [398581] q51 (succProd x51) x51.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d22) _ _ _ _ _ _ _ _ (by norm_num) c51
  have d6 : ∀ X, Inv P X 1048577 1048576 3 [] q6 (succProd x6) x6.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c6
  have d4 : ∀ X, Inv P X 1048577 1048576 3 [] q4 (succProd x4) x4.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c4
  have d2 : ∀ X, Inv P X 1048577 1048576 3 [] q2 (succProd x2) x2.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c2
  have d1 : ∀ X, Inv P X 1048577 1048576 3 [] q1 (succProd x1) x1.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1
  have d3 : ∀ X, Inv P X 1048577 1048576 3 [] q3 (succProd x3) x3.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c3
  have d5 : ∀ X, Inv P X 1048577 1048576 3 [] q5 (succProd x5) x5.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c5
  have d7 : ∀ X, Inv P X 524289 524288 3 [] q7 (succProd x7) x7.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d6
      · exact d4
      · exact d2
      · exact d1
      · exact d3
      · exact d5) _ _ _ _ _ _ _ _ (by norm_num) c7
  have d8 : ∀ X, Inv P X 131073 131072 3 [398581] q8 (succProd x8) x8.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d7) _ _ _ _ _ _ _ _ (by norm_num) c8
  have d9 : ∀ X, Inv P X 131073 131072 3 [398581] q9 (succProd x9) x9.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c9
  have d97 : ∀ X, Inv P X 4097 4096 2 [398581] q97 (succProd x97) x97.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c97
  have d176 : ∀ X, Inv P X 129 128 2 [617, 257, 398581] q176 (succProd x176) x176.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d96
      · exact d53
      · exact d52
      · exact d51
      · exact d8
      · exact d9
      · exact d97) _ _ _ _ _ _ _ _ (by norm_num) c176
  have d0 : ∀ X, Inv P X 3 (2 ^ Nat.log2 3) 1 (keepGe 3 x0) (mkOQ x0) (succProd x0) x0.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d175
      · exact d140
      · exact d141
      · exact d134
      · exact d133
      · exact d132
      · exact d118
      · exact d174
      · exact d176) _ _ _ _ _ _ _ _ (by norm_num) c0
  exact d0


theorem step_from_certificate
    (root_false : ∀ {m : ℕ} {P : Finset ℕ} (_C : Ctx P m), ∀ X, Inv P X 3 (2 ^ Nat.log2 3) 1 (keepGe 3 x0) (mkOQ x0) (succProd x0) x0.prod → False) :
    ∀ n : ℕ, (¬ 47 ∣ n) → (53 ∣ n) → Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 13 →
    padicValNat 2 n % 16 = 8 →
    262 ≤ padicValNat 2 n →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 3, 5, 7, 8, 269, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ p ∈ ({5, 7, 11, 13, 17, 19, 43, 103, 257, 617, 398581} : Finset ℕ), p ∣ n) →
    23 ∣ n → ¬ 31 ∣ n →
    padicValNat 2 n ≤ 63 := by
  intro n absent47 hasC h hS he hcls _ _ _ cTarget cForbidden
  by_contra hlt
  have hm : 64 ≤ padicValNat 2 n := by omega
  have hn0 : n ≠ 0 := h.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hS r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have hzn : 3 ∣ n := Nat.dvd_of_factorization_pos (by rw [he]; norm_num)
  have hzpf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by norm_num) hs
  rw [Nat.factorization_def n Nat.prime_two, he] at E
  have h3P : 3 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    fun h => (Finset.mem_filter.mp h).2 (Finset.mem_singleton_self 3)
  have hTargetP : 23 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by norm_num,
      Nat.mem_primeFactors.mpr ⟨by norm_num, cTarget, h.2.ne'⟩⟩, by decide⟩
  have hForbiddenP : 31 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    fun hq => cForbidden (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hq).1))
  have hCP : 53 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by norm_num,
      Nat.mem_primeFactors.mpr ⟨by norm_num, hasC, h.2.ne'⟩⟩, by decide⟩
  generalize hOrigSet : (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) = P at hP E h3P hTargetP hForbiddenP hCP
  generalize padicValNat 2 n = m at E hm hcls
  have hn3 : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, -, S6, S7, S8⟩ :=
    facts hP (prime_dvd_prime_pow (z := 3) (e := 13) (by norm_num)) E
  have hqm : 257 ∣ 2 ^ m + 1 := dvd257 hcls
  have hK398581 : 398581 ∣ 1 + 3 ^ 13 := by norm_num
  have h398581P := S7 398581 (by norm_num) (by norm_num) (hn3 (by norm_num)) hK398581
  have h257P := S2 257 (by norm_num) (by norm_num) (hn3 (by norm_num)) hqm
  have h17P := S1 17 (by norm_num) (by norm_num) (hn3 (by norm_num)) 398581 h398581P (by norm_num)
  have h19P := S1 19 (by norm_num) (by norm_num) (hn3 (by norm_num)) 398581 h398581P (by norm_num)
  have h617P := S1 617 (by norm_num) (by norm_num) (hn3 (by norm_num)) 398581 h398581P (by norm_num)
  have h43P := S1 43 (by norm_num) (by norm_num) (hn3 (by norm_num)) 257 h257P (by norm_num)
  have h5P := S1 5 (by norm_num) (by norm_num) (hn3 (by norm_num)) 19 h19P (by norm_num)
  have h103P := S1 103 (by norm_num) (by norm_num) (hn3 (by norm_num)) 617 h617P (by norm_num)
  have h11P := S1 11 (by norm_num) (by norm_num) (hn3 (by norm_num)) 43 h43P (by norm_num)
  have h13P := S1 13 (by norm_num) (by norm_num) (hn3 (by norm_num)) 103 h103P (by norm_num)
  have h7P := S1 7 (by norm_num) (by norm_num) (hn3 (by norm_num)) 13 h13P (by norm_num)
  have hled : ¬ 3 ^ 14 ∣ ∏ p ∈ P, (p + 1) := fun hd => by
    have h1 : 3 ^ 13 * 3 ∣ (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) := by
      have e8 : (3 : ℕ) ^ 13 * 3 = 3 ^ 14 := by norm_num
      rw [e8]
      exact Dvd.dvd.mul_left hd _
    rw [E] at h1
    have h2 : 3 ^ 13 * 3 ∣ 3 ^ 13 * (2 ^ (m + 1) * ∏ p ∈ P, p) := by
      have e : 3 ^ 13 * (2 ^ (m + 1) * ∏ p ∈ P, p) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p := by ring
      rw [e]
      exact h1
    have h3 : 3 ∣ 2 ^ (m + 1) * ∏ p ∈ P, p := Nat.dvd_of_mul_dvd_mul_left (by norm_num) h2
    rcases (Nat.Prime.dvd_mul (by norm_num)).mp h3 with h4 | h4
    · have h5 := (Nat.prime_dvd_prime_iff_eq (by norm_num) Nat.prime_two).mp
        (Nat.Prime.dvd_of_dvd_pow (by norm_num) h4)
      exact absurd h5 (by norm_num)
    · obtain ⟨p, hp, hpd⟩ := (Prime.dvd_finsetProd_iff (Nat.Prime.prime (by norm_num)) _).mp h4
      have h5 := (Nat.prime_dvd_prime_iff_eq (by norm_num) (hP p hp).1).mp hpd
      exact h3P (h5 ▸ hp)
  have e1 : (1 + 3 ^ 13 : ℕ) = 1594324 := by norm_num
  have e2 : (3 ^ 13 : ℕ) = 1594323 := by norm_num
  have hEqSet : P = (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) := hOrigSet.symm
  have hAbsent47 : 47 ∉ P := fun hp => absent47 (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp (hEqSet ▸ hp)).1))
  have C : Ctx P m :=
    { hP := hP
      hz := h3P
      forbidden31 := hForbiddenP
      forbidden47 := hAbsent47
      E := by
        rw [e1, e2] at E
        exact E
      s1 := fun c hc hc2 hcz p hp hd => S1 c hc hc2 (hn3 hcz) p hp hd
      s3 := fun c hc hc2 hcz p hp p' hp' hd hd' => S3 c hc hc2 (hn3 hcz) p hp p' hp' hd hd'
      s6 := fun c hc hc2 hcz p hp => S6 c hc hc2 (hn3 hcz) p hp
      hc398581 := S8 398581 (by norm_num) (by norm_num) (hn3 (by norm_num)) hK398581
      hc257 := S4 257 (by norm_num) (by norm_num) (hn3 (by norm_num)) hqm
      led := hled
      hm := hm }
  refine root_false C x0 (inv_root C (fun x hx => ?_) (by decide +kernel) (fun p hp hp3 => ?_) (by norm_num : 1 ≤ 3) (by decide +kernel))
  · simp only [x0, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · have hpp := (hP p hp).1
    have hp2 := (hP p hp).2
    interval_cases p <;> first | exact absurd rfl hp2 | exact absurd hpp (by norm_num)

end OMA.P_Erdos1052_low_even_v13_53

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R2.H2 := by
  refine ⟨63, ?_⟩
  intro n hUnitary hOdd h13 h8 h262 hSieve hCore hMember hOther h47 hC
  exact OMA.P_Erdos1052_low_even_v13_53.step_from_certificate OMA.P_Erdos1052_low_even_v13_53.root_false n
    h47 hC hUnitary hOdd h13 h8 h262 hSieve hCore hMember hOther
