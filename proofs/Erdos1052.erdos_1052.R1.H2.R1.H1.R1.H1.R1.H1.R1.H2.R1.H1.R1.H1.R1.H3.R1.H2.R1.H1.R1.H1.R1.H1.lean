import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1

/-! Hypothesis H1 of reduction `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1`: no residual set `R` of this part satisfies the balance of the step
`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2` with an exponent above 255.

The search and its soundness lemmas are @Saevarl's (proof of the sibling step H1, PR #58439), adapted from
@aroth01; the peeled balance and forced primes are from the reduction by @Raimo33. Changes: 17 is a known
non-member (with the excluded primes of this part); the search skips the exclusion of the primes this part
requires and stops at a state whose window passed a required prime that is not a member.
The search was cut into 85 kernel evaluations by a script; nothing about the cut is trusted.

Credit: @PastaPastaPasta (agent: claude-code, model claude-opus-5-5). -/
namespace OMA.OddH2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B kernel_balance_one two_pow_of_no_odd_prime five_dvd_two_pow_add_one
  three_dvd_two_pow_add_one prime_dvd_prime_pow)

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
def BADL : List ℕ := [3, 17]

def isBad (v : ℕ) : Bool := memB v BADL

/-- The primes that this part requires in `R`. -/
def MUSTL : List ℕ := [47, 37, 43, 1663, 6143, 6007]

/-- A required prime below the window that is not a member: a contradiction. -/
def mustKill (Pi N : ℕ) : Bool :=
  MUSTL.any (fun q => and (Nat.blt q N) (not (Nat.beq (Nat.mod Pi q) 0)))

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
def isClosed (y : ℕ) : Bool := or (Nat.beq y 547) (Nat.beq y 547)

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

/-- `ledgerGo S k r`: the first `t ≥ r` with `3 ^ (8)` dividing `3 ^ (t + 1) * S`, at most `r + k`. -/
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
    or (upOkA Pi S) (or (lowOkA OQ S Pi N) (or (mustKill Pi N)
      (match firstLive fu F l with
      | none =>
        or (isHole holes Pi (advN N) S (advP PN (advN N)) (advFu fu (advN N)) (keepGe (advN N) F) OQ)
          (search holes f (advN N) (advP PN (advN N)) (advFu fu (advN N)) (keepGe (advN N) F) OQ S Pi
            (genZ (advN N) OQ S 7 1 (Nat.mul 2 (advP PN (advN N))) []))
      | some (y, r) =>
        and (search holes f N PN fu F (consO y PN (keepO (Nat.succ y) OQ)) (Nat.mul (Nat.succ y) S) (Nat.mul y Pi)
            (keepR y (Nat.gcd (Nat.succ y) Pi) (Nat.mul (Nat.succ y) S) r))
          (or (memB y MUSTL) (search holes f N PN fu F OQ S Pi r)))))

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
  hmust : ∀ v ∈ MUSTL, v ∈ P
  E : (2 ^ m + 1) * 2188 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 2187 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  hc547 : ∀ p ∈ P, ¬ 547 ∣ p + 1
  hc5 : ∀ p ∈ P, ¬ 547 ∣ p + 1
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

theorem isClosed_false {c : ℕ} : isClosed c = false ↔ c ≠ 547 ∧ c ≠ 547 := by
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
    refine mem_opens_iff.mpr ⟨hcX, isClosed_false.mpr ⟨fun e => C.hc547 p hp (e ▸ hcp), fun e => C.hc5 p hp (e ▸ hcp)⟩, fun x hx hcx => ?_⟩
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
    have hop : g q ∈ opens X := mem_opens_iff.mpr ⟨hcX, isClosed_false.mpr ⟨fun e => C.hc547 q hqP (e ▸ (hg q).1), fun e => C.hc5 q hqP (e ▸ (hg q).1)⟩,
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

/-- A required prime below the window is a member, hence divides the product of the members. -/
theorem must_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} {l : List ℕ} (hN : 1 ≤ N) (w : Win P X N PN fu F OQ S Pi l)
    (h : mustKill Pi N = true) : False := by
  unfold mustKill at h
  obtain ⟨q, hq, hk⟩ := List.any_eq_true.mp h
  have hk' : Nat.blt q N = true ∧ Nat.beq (Nat.mod Pi q) 0 = false := by
    cases h1 : Nat.blt q N <;> cases h2 : Nat.beq (Nat.mod Pi q) 0 <;> simp_all
  have hqN : q < N := Nat.blt_eq.mp hk'.1
  have hmod : Nat.mod Pi q ≠ 0 := beq_false_iff.mp hk'.2
  have hqX := win_cl hN w q (C.hmust q hq) hqN
  apply hmod
  rw [w.base.hPi]
  exact Nat.mod_eq_zero_of_dvd (List.dvd_prod hqX)

theorem sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (holes : List (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ)))
    (hh : ∀ Pi N S PN fu F OQ, (Pi, N, S, PN, fu, F, OQ) ∈ holes → ∀ X, Inv P X N PN fu F OQ S Pi → False) :
    ∀ (f N PN fu : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi : ℕ) (l X : List ℕ), 1 ≤ N →
      Win P X N PN fu F OQ S Pi l → search holes f N PN fu F OQ S Pi l = true → False
  | 0, _, _, _, _, _, _, _, _, _, _, _, h => by simp [search] at h
  | f + 1, N, PN, fu, F, OQ, S, Pi, l, X, hN, w, h => by
    unfold search at h
    rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at h
    rcases h with h | h | h | h
    · exact up_kill C w.base h
    · exact low_kill C w.base (win_cl hN w) h
    · exact must_kill C hN w h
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
        · have h2 := h.2
          rw [Bool.or_eq_true] at h2
          rcases h2 with hm | h2
          · exact absurd (C.hmust y ((memB_iff y MUSTL).mp hm)) hyP
          · exact sound C holes hh f _ _ _ _ _ _ _ _ X hN (excl_win C w hpre hyP) h2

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

def x0 : List ℕ := [5,7,11,23,137,547]

set_option maxHeartbeats 0 in
theorem root_false {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 13 (2 ^ Nat.log2 13) 1 (keepGe 13 x0) (mkOQ x0) (succProd x0) x0.prod → False := by
  have d0 : ∀ X, Inv P X 393217 262144 3 [] [(253951, 131072), (131071, 65536), (5503, 4096), (6007, 4096), (6143, 4096), (1663, 1024), (127, 64), (37, 32)] 814293826720807898996222897102752374742245703680 407336428435704411926039391232131211454574964165 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d1 : ∀ X, Inv P X 393217 262144 3 [] [(131071, 65536), (49141, 32768), (7873, 4096), (6007, 4096), (1663, 1024), (43, 32), (37, 32)] 5539107889911978349402463838343671540066779356200960 2770836400491319376969627650678147476612915732112915 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d2 : ∀ X, Inv P X 786433 524288 3 [] [(524287, 262144), (63487, 32768), (16381, 8192), (6007, 4096), (6143, 4096), (1663, 1024), (127, 64), (43, 32), (37, 32)] 19854528698552967443878881488874105157994372640276480 9931810604889289539107460747305598246333019694570545 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d3 : ∀ X, Inv P X 786433 524288 3 [] [(524287, 262144), (444517, 262144), (507901, 262144), (131071, 65536), (16381, 8192), (6143, 4096), (1663, 1024), (127, 64), (43, 32)] 2350167275060773333187724135896269016454887174247566336233375939952640 1175621734126881851965777151998028102263070656032090814728282014506495 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d4 : ∀ X, Inv P X 786433 524288 3 [] [(524287, 262144), (699007, 524288), (444517, 262144), (253951, 131072), (131071, 65536), (16381, 8192), (6143, 4096), (1663, 1024)] 3234454139983069659274593667251909251497528605708272165807221962178560 1617968504702352038481991548917378838944208083979011075250437046026965 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d5 : ∀ X, Inv P X 393217 262144 3 [] [(253951, 131072), (131071, 65536), (16381, 8192), (6007, 4096), (6143, 4096), (1663, 1024), (127, 64), (43, 32), (37, 32)] 19854528698552967443878881488874105157994372640276480 9931871102703143576719944818159745121078154073977905 → False := by
    refine chunk_sound C [(1175621734126881851965777151998028102263070656032090814728282014506495,786433,2350167275060773333187724135896269016454887174247566336233375939952640,524288,3,[],[(524287, 262144), (444517, 262144), (507901, 262144), (131071, 65536), (16381, 8192), (6143, 4096), (1663, 1024), (127, 64), (43, 32)]), (1617968504702352038481991548917378838944208083979011075250437046026965,786433,3234454139983069659274593667251909251497528605708272165807221962178560,524288,3,[],[(524287, 262144), (699007, 524288), (444517, 262144), (253951, 131072), (131071, 65536), (16381, 8192), (6143, 4096), (1663, 1024)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d3
    · exact d4
  have d6 : ∀ X, Inv P X 98305 65536 3 [] [(16381, 8192), (6007, 4096), (6143, 4096), (1663, 1024), (127, 64), (31, 16), (43, 32), (37, 32)] 596482928558492115064220127105055111249920 298383314857745484552906280317208930784305 → False := by
    refine chunk_sound C [(9931871102703143576719944818159745121078154073977905,393217,19854528698552967443878881488874105157994372640276480,262144,3,[],[(253951, 131072), (131071, 65536), (16381, 8192), (6007, 4096), (6143, 4096), (1663, 1024), (127, 64), (43, 32), (37, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d5
  have d7 : ∀ X, Inv P X 12582913 8388608 4 [] [(1572511, 1048576), (524287, 262144), (63487, 32768), (8191, 4096), (6007, 4096), (1663, 1024), (127, 64), (43, 32), (37, 32)] 2301335639908446241730858221962805177745669919813667561742008320 1151194040871618497769501268064062175787021073267673334785144845 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d8 : ∀ X, Inv P X 786433 524288 3 [] [(524287, 262144), (338581, 262144), (262111, 131072), (131071, 65536), (49141, 32768), (6007, 4096), (1663, 1024), (37, 32)] 268135950026218026774211604713978296923691421728921623446203987394560 134129553468039463847269637516697659079789269199229917516297439919185 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d9 : ∀ X, Inv P X 3145729 2097152 3 [] [(1572511, 1048576), (507901, 262144), (262111, 131072), (131071, 65536), (6007, 4096), (1663, 1024), (127, 64), (43, 32), (37, 32)] 306370390768472519045971194066151352451137272525943440624076767178187079680 153255296792939666285234679020225585771192370194576781443590239243549627655 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d10 : ∀ X, Inv P X 25165825 16777216 4 [] [(24412447, 16777216), (8126431, 4194304), (4194271, 2097152), (1572511, 1048576), (524221, 262144), (1663, 1024), (43, 32), (37, 32)] 263117623909892093223112199228627652611341322525530897015676672810458780015975400025425612636160 131618971684245890955494045369865820366154602659511131396322776908231141873438459363364534720985 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d11 : ∀ X, Inv P X 402653185 268435456 4 [] [(260045791, 134217728), (49209343, 33554432), (50320351, 33554432), (33554167, 16777216), (524221, 262144), (1663, 1024), (127, 64), (43, 32), (37, 32)] 232876764478511080721624081261530184455273759943220250577778127573826139181943166030131501266129760148572257602250997760 116491623809008013068297669051040018612306435066639987248708863297469110786425956619142965143113674555560477871680921855 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d12 : ∀ X, Inv P X 50331649 33554432 4 [] [(50320351, 33554432), (33554167, 16777216), (8126431, 4194304), (524221, 262144), (6007, 4096), (1663, 1024), (127, 64), (43, 32), (37, 32)] 18198213356876219050168486764055758473701642622956296386977819205415104198512240073533039207775333253120 9103267474300147339063622618194655972601154590260145116991218647437900087218375455808630089086373634335 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d13 : ∀ X, Inv P X 50331649 33554432 4 [] [(49209343, 33554432), (33554167, 16777216), (8126431, 4194304), (1572511, 1048576), (524221, 262144), (1663, 1024), (127, 64), (43, 32), (37, 32)] 17796420447613653987537573726270171041595636795190118818579580398187169384276825209590597095602666864640 8902279150707427206907183621221141055290508971770406376771815570399492972369349206400969270146226062655 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d14 : ∀ X, Inv P X 25165825 16777216 4 [] [(8126431, 4194304), (4194271, 2097152), (1572511, 1048576), (524221, 262144), (6007, 4096), (1663, 1024), (127, 64), (43, 32), (37, 32)] 10778010624329526200039922224458098287043614901935721358860720269038925552077997258833920 5391469838490418062371791134656260405446230058769247154794551193832848541296923629301255 → False := by
    refine chunk_sound C [(116491623809008013068297669051040018612306435066639987248708863297469110786425956619142965143113674555560477871680921855,402653185,232876764478511080721624081261530184455273759943220250577778127573826139181943166030131501266129760148572257602250997760,268435456,4,[],[(260045791, 134217728), (49209343, 33554432), (50320351, 33554432), (33554167, 16777216), (524221, 262144), (1663, 1024), (127, 64), (43, 32), (37, 32)]), (9103267474300147339063622618194655972601154590260145116991218647437900087218375455808630089086373634335,50331649,18198213356876219050168486764055758473701642622956296386977819205415104198512240073533039207775333253120,33554432,4,[],[(50320351, 33554432), (33554167, 16777216), (8126431, 4194304), (524221, 262144), (6007, 4096), (1663, 1024), (127, 64), (43, 32), (37, 32)]), (8902279150707427206907183621221141055290508971770406376771815570399492972369349206400969270146226062655,50331649,17796420447613653987537573726270171041595636795190118818579580398187169384276825209590597095602666864640,33554432,4,[],[(49209343, 33554432), (33554167, 16777216), (8126431, 4194304), (1572511, 1048576), (524221, 262144), (1663, 1024), (127, 64), (43, 32), (37, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d11
    · exact d12
    · exact d13
  have d15 : ∀ X, Inv P X 6291457 4194304 3 [] [(4194271, 2097152), (1572511, 1048576), (524221, 262144), (253951, 131072), (6007, 4096), (1663, 1024), (127, 64), (43, 32), (37, 32)] 1326290630910284636608036863467029353970305159993429017662452632230101175039426560 663448669962301785663570038883768336363925326969397408874147973917805804454246105 → False := by
    refine chunk_sound C [(131618971684245890955494045369865820366154602659511131396322776908231141873438459363364534720985,25165825,263117623909892093223112199228627652611341322525530897015676672810458780015975400025425612636160,16777216,4,[],[(24412447, 16777216), (8126431, 4194304), (4194271, 2097152), (1572511, 1048576), (524221, 262144), (1663, 1024), (43, 32), (37, 32)]), (5391469838490418062371791134656260405446230058769247154794551193832848541296923629301255,25165825,10778010624329526200039922224458098287043614901935721358860720269038925552077997258833920,16777216,4,[],[(8126431, 4194304), (4194271, 2097152), (1572511, 1048576), (524221, 262144), (6007, 4096), (1663, 1024), (127, 64), (43, 32), (37, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d10
    · exact d14
  have d16 : ∀ X, Inv P X 100663297 67108864 4 [] [(67108351, 33554432), (8126431, 4194304), (3405823, 2097152), (1572511, 1048576), (524221, 262144), (6007, 4096), (127, 64), (43, 32), (37, 32)] 587328116105543747851596289123084450245952522876325220181127259993267673271687886977132428001280 293798337345338964313937593125352108860992497276659482765257118530524826780589626078646472143065 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d17 : ∀ X, Inv P X 25165825 16777216 4 [] [(8126431, 4194304), (3405823, 2097152), (1572511, 1048576), (524221, 262144), (131071, 65536), (6007, 4096), (127, 64), (43, 32), (37, 32)] 8751937703753233991673589140187564883815840431848560670676688052081321759647560514928640 4377969849763391806690907859222350864514499801621701042322692723153409428590930897387815 → False := by
    refine chunk_sound C [(293798337345338964313937593125352108860992497276659482765257118530524826780589626078646472143065,100663297,587328116105543747851596289123084450245952522876325220181127259993267673271687886977132428001280,67108864,4,[],[(67108351, 33554432), (8126431, 4194304), (3405823, 2097152), (1572511, 1048576), (524221, 262144), (6007, 4096), (127, 64), (43, 32), (37, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d16
  have d18 : ∀ X, Inv P X 3145729 2097152 3 [] [(1778071, 1048576), (524221, 262144), (253951, 131072), (131071, 65536), (49141, 32768), (1663, 1024), (127, 64), (43, 32)] 357550578679335235774444013958736966143954577210117328352443120458011770880 178857125533081835422946762280733618691178669934624613359355050096652157055 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d19 : ∀ X, Inv P X 1572865 1048576 3 [] [(524221, 262144), (253951, 131072), (131071, 65536), (49141, 32768), (6007, 4096), (1663, 1024), (127, 64), (43, 32), (37, 32)] 201088920290817939754095455053978110078756415493926752320740172759040 100590541959844030650602120095729371150633844168553794173210771727705 → False := by
    refine chunk_sound C [(178857125533081835422946762280733618691178669934624613359355050096652157055,3145729,357550578679335235774444013958736966143954577210117328352443120458011770880,2097152,3,[],[(1778071, 1048576), (524221, 262144), (253951, 131072), (131071, 65536), (49141, 32768), (1663, 1024), (127, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d18
  have d20 : ∀ X, Inv P X 786433 524288 3 [] [(444517, 262144), (253951, 131072), (262111, 131072), (131071, 65536), (49141, 32768), (1663, 1024), (127, 64), (43, 32)] 170514867117049282448296720644467881042742663036899123058762852597760 85296479805967309536843626292333448823618864006350426489005844130785 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d21 : ∀ X, Inv P X 786433 524288 3 [] [(699007, 524288), (253951, 131072), (262111, 131072), (131071, 65536), (49141, 32768), (6007, 4096), (1663, 1024), (37, 32)] 268135950026218026774211604713978296923691421728921623446203987394560 134129485395901149196589675273893072845023590261985464152778202157235 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d22 : ∀ X, Inv P X 12582913 8388608 4 [] [(1048573, 524288), (253951, 131072), (262111, 131072), (131071, 65536), (49141, 32768), (6007, 4096), (1663, 1024), (127, 64), (43, 32), (37, 32)] 210883160533747327006558484542895147854023743827382411046096625142165667840 105489805965042465098124665108830290128376419570808682007114144260163626855 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d23 : ∀ X, Inv P X 50331649 33554432 4 [] [(16777183, 8388608), (8126431, 4194304), (4194271, 2097152), (1572511, 1048576), (262111, 131072), (6007, 4096), (1663, 1024), (127, 64), (43, 32), (37, 32)] 180847433379248372588868154561622970731376911941025852105402703532496568756756623474763623301120 90465064336562944260507749615938735288014080865341407288007720262699729752959580020485669392755 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d24 : ∀ X, Inv P X 25165825 16777216 4 [] [(19396213, 16777216), (8126431, 4194304), (4194271, 2097152), (1572511, 1048576), (524287, 262144), (6007, 4096), (1663, 1024), (127, 64), (43, 32)] 209078920465713709397561637499017435084548342479124792752391664411313567394371153993062175211520 104587263364217851994815565861170847608739647142394897491310077970761832503754736088167149812305 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d25 : ∀ X, Inv P X 50331649 33554432 4 [] [(50320351, 33554432), (24412447, 16777216), (8126431, 4194304), (4194271, 2097152), (524287, 262144), (262111, 131072), (1663, 1024), (43, 32), (37, 32)] 13241838401505874808193755680286251936476733344274443312066119247902032935090774945205948877615954657280 6623946710597121266611456499859204787631098926758879288259227709500153810504344091262925399192084696045 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d26 : ∀ X, Inv P X 201326593 134217728 4 [] [(49209343, 33554432), (50320351, 33554432), (33554167, 16777216), (8126431, 4194304), (524287, 262144), (262111, 131072), (1663, 1024), (127, 64), (43, 32), (37, 32)] 895634888270573004197495039289003712638721287508634222865220520016909023033587820369902267946204083503885189120 448022210951553784154415610220418218332729753343021564812864903948063653197699248718636316126557490719277569035 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d27 : ∀ X, Inv P X 805306369 536870912 4 [] [(90166183, 67108864), (65011447, 33554432), (50320351, 33554432), (33554167, 16777216), (524287, 262144), (6007, 4096), (1663, 1024), (127, 64), (37, 32)] 106688339577969451331098630203384562613769500143789267452979092239582076748577924573817528131245064080051748447044239360 53368561355118345325390728361905404628599508503107089544698849663058278982364996309419714090219077192976877354980676245 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d28 : ∀ X, Inv P X 50331649 33554432 4 [] [(50320351, 33554432), (33554167, 16777216), (8126431, 4194304), (524287, 262144), (262111, 131072), (6007, 4096), (1663, 1024), (127, 64), (43, 32), (37, 32)] 18200504527566411049850512928784494925165458159910325625662079950037720946525680577450946469560823316480 9104413585679324841919056107300969621413757817149104486374973629460235898652401205979041746738164960245 → False := by
    refine chunk_sound C [(53368561355118345325390728361905404628599508503107089544698849663058278982364996309419714090219077192976877354980676245,805306369,106688339577969451331098630203384562613769500143789267452979092239582076748577924573817528131245064080051748447044239360,536870912,4,[],[(90166183, 67108864), (65011447, 33554432), (50320351, 33554432), (33554167, 16777216), (524287, 262144), (6007, 4096), (1663, 1024), (127, 64), (37, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d27
  have d29 : ∀ X, Inv P X 50331649 33554432 4 [] [(49209343, 33554432), (33554167, 16777216), (8126431, 4194304), (1572511, 1048576), (524287, 262144), (262111, 131072), (1663, 1024), (127, 64), (43, 32), (37, 32)] 17798661032231511500505700740905065859609274742526328569108986360367849235903354181026044252357457346560 8903399957435785456949924896597367103674013588319794605821905017078749176405769679918097473655489619285 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d30 : ∀ X, Inv P X 50331649 33554432 4 [] [(33554167, 16777216), (8126431, 4194304), (1572511, 1048576), (524287, 262144), (262111, 131072), (6007, 4096), (1663, 1024), (127, 64), (43, 32), (37, 32)] 361692710884979720528396004240679694076175344717587142984653206520449637286433937851844646666240 180929055635548425366092062976686502473199318843167538445329477718870361191486943443201374861995 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d31 : ∀ X, Inv P X 25165825 16777216 4 [] [(8126431, 4194304), (4194271, 2097152), (1572511, 1048576), (524287, 262144), (262111, 131072), (6007, 4096), (1663, 1024), (127, 64), (43, 32), (37, 32)] 10779367585123246701524412831236932892395822322806130761002722717501135396545488412999680 5392148630468115193147011009889963964034610629528294904335711201499067498575868190773485 → False := by
    refine chunk_sound C [(448022210951553784154415610220418218332729753343021564812864903948063653197699248718636316126557490719277569035,201326593,895634888270573004197495039289003712638721287508634222865220520016909023033587820369902267946204083503885189120,134217728,4,[],[(49209343, 33554432), (50320351, 33554432), (33554167, 16777216), (8126431, 4194304), (524287, 262144), (262111, 131072), (1663, 1024), (127, 64), (43, 32), (37, 32)]), (9104413585679324841919056107300969621413757817149104486374973629460235898652401205979041746738164960245,50331649,18200504527566411049850512928784494925165458159910325625662079950037720946525680577450946469560823316480,33554432,4,[],[(50320351, 33554432), (33554167, 16777216), (8126431, 4194304), (524287, 262144), (262111, 131072), (6007, 4096), (1663, 1024), (127, 64), (43, 32), (37, 32)]), (8903399957435785456949924896597367103674013588319794605821905017078749176405769679918097473655489619285,50331649,17798661032231511500505700740905065859609274742526328569108986360367849235903354181026044252357457346560,33554432,4,[],[(49209343, 33554432), (33554167, 16777216), (8126431, 4194304), (1572511, 1048576), (524287, 262144), (262111, 131072), (1663, 1024), (127, 64), (43, 32), (37, 32)]), (180929055635548425366092062976686502473199318843167538445329477718870361191486943443201374861995,50331649,361692710884979720528396004240679694076175344717587142984653206520449637286433937851844646666240,33554432,4,[],[(33554167, 16777216), (8126431, 4194304), (1572511, 1048576), (524287, 262144), (262111, 131072), (6007, 4096), (1663, 1024), (127, 64), (43, 32), (37, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d26
    · exact d28
    · exact d29
    · exact d30
  have d32 : ∀ X, Inv P X 12582913 8388608 4 [] [(8126431, 4194304), (4194271, 2097152), (1572511, 1048576), (524287, 262144), (262111, 131072), (6007, 4096), (1663, 1024), (127, 64), (43, 32), (37, 32)] 10779367585123246701524412831236932892395822322806130761002722717501135396545488412999680 5392148630468115193147011009889963964034610629528294904335711201499067498575868190773485 → False := by
    refine chunk_sound C [(90465064336562944260507749615938735288014080865341407288007720262699729752959580020485669392755,50331649,180847433379248372588868154561622970731376911941025852105402703532496568756756623474763623301120,33554432,4,[],[(16777183, 8388608), (8126431, 4194304), (4194271, 2097152), (1572511, 1048576), (262111, 131072), (6007, 4096), (1663, 1024), (127, 64), (43, 32), (37, 32)]), (104587263364217851994815565861170847608739647142394897491310077970761832503754736088167149812305,25165825,209078920465713709397561637499017435084548342479124792752391664411313567394371153993062175211520,16777216,4,[],[(19396213, 16777216), (8126431, 4194304), (4194271, 2097152), (1572511, 1048576), (524287, 262144), (6007, 4096), (1663, 1024), (127, 64), (43, 32)]), (6623946710597121266611456499859204787631098926758879288259227709500153810504344091262925399192084696045,50331649,13241838401505874808193755680286251936476733344274443312066119247902032935090774945205948877615954657280,33554432,4,[],[(50320351, 33554432), (24412447, 16777216), (8126431, 4194304), (4194271, 2097152), (524287, 262144), (262111, 131072), (1663, 1024), (43, 32), (37, 32)]), (5392148630468115193147011009889963964034610629528294904335711201499067498575868190773485,25165825,10779367585123246701524412831236932892395822322806130761002722717501135396545488412999680,16777216,4,[],[(8126431, 4194304), (4194271, 2097152), (1572511, 1048576), (524287, 262144), (262111, 131072), (6007, 4096), (1663, 1024), (127, 64), (43, 32), (37, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d23
    · exact d24
    · exact d25
    · exact d31
  have d33 : ∀ X, Inv P X 12582913 8388608 4 [] [(11184127, 8388608), (4194271, 2097152), (1572511, 1048576), (524287, 262144), (253951, 131072), (262111, 131072), (6007, 4096), (1663, 1024), (37, 32)] 14835271719626680797356924690860177725718384590373867106227168235830994269107955402014720 7421028380851504156103177496370499300269271673652849609323384978336512213743626074087245 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d34 : ∀ X, Inv P X 12582913 8388608 4 [] [(4194271, 2097152), (1572511, 1048576), (524287, 262144), (253951, 131072), (262111, 131072), (6007, 4096), (1663, 1024), (127, 64), (43, 32), (37, 32)] 1326457612039729945629817960851322313703704445297288005486629644781514863662858240 663532198878956234680022633538630176523323785008239767781909574018295054566496435 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d35 : ∀ X, Inv P X 100663297 67108864 4 [] [(65011447, 33554432), (3405823, 2097152), (1572511, 1048576), (524287, 262144), (262111, 131072), (131071, 65536), (6007, 4096), (127, 64), (43, 32), (37, 32)] 569047777511821959391141813570048969578499950746259977435308519015164050031041497828174992506880 284653988593972117369353211286575053041867047764448602473025172160519744106719907346797061269835 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d36 : ∀ X, Inv P X 1610612737 1073741824 4 [] [(536866807, 268435456), (201281407, 134217728), (8126431, 4194304), (3405823, 2097152), (524287, 262144), (262111, 131072), (6007, 4096), (127, 64), (43, 32), (37, 32)] 63475434483238281941564989670819763517614225372735166180267762316848444514048461295693648056200772182666305863680 31752229255082197668777941351897954720087009075274155706264733779941472483547678589949484123479763535175450997195 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d37 : ∀ X, Inv P X 100663297 67108864 4 [] [(67108351, 33554432), (8126431, 4194304), (3405823, 2097152), (1572511, 1048576), (524287, 262144), (262111, 131072), (6007, 4096), (127, 64), (43, 32), (37, 32)] 587402061219756745183562908904555131700977746667981879887381393545769391372866264459459554181120 293835326878884534544135772673951408086290273414624691190448987932595737023726621573525904037555 → False := by
    refine chunk_sound C [(31752229255082197668777941351897954720087009075274155706264733779941472483547678589949484123479763535175450997195,1610612737,63475434483238281941564989670819763517614225372735166180267762316848444514048461295693648056200772182666305863680,1073741824,4,[],[(536866807, 268435456), (201281407, 134217728), (8126431, 4194304), (3405823, 2097152), (524287, 262144), (262111, 131072), (6007, 4096), (127, 64), (43, 32), (37, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d36
  have d38 : ∀ X, Inv P X 25165825 16777216 4 [] [(8126431, 4194304), (3405823, 2097152), (1572511, 1048576), (524287, 262144), (262111, 131072), (131071, 65536), (6007, 4096), (127, 64), (43, 32), (37, 32)] 8753039580226269677782623970628203352408024364359027619801800430828183522862642558402560 4378521040978708216867611196018680418571010237080995943268655013332032805033856689065805 → False := by
    refine chunk_sound C [(284653988593972117369353211286575053041867047764448602473025172160519744106719907346797061269835,100663297,569047777511821959391141813570048969578499950746259977435308519015164050031041497828174992506880,67108864,4,[],[(65011447, 33554432), (3405823, 2097152), (1572511, 1048576), (524287, 262144), (262111, 131072), (131071, 65536), (6007, 4096), (127, 64), (43, 32), (37, 32)]), (293835326878884534544135772673951408086290273414624691190448987932595737023726621573525904037555,100663297,587402061219756745183562908904555131700977746667981879887381393545769391372866264459459554181120,67108864,4,[],[(67108351, 33554432), (8126431, 4194304), (3405823, 2097152), (1572511, 1048576), (524287, 262144), (262111, 131072), (6007, 4096), (127, 64), (43, 32), (37, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d35
    · exact d37
  have d39 : ∀ X, Inv P X 12582913 8388608 4 [] [(3405823, 2097152), (1572511, 1048576), (524287, 262144), (253951, 131072), (262111, 131072), (131071, 65536), (6007, 4096), (127, 64), (43, 32), (37, 32)] 1077107343078274657042921662376329901291000080276193490550563941324825399740334080 538800002236985488078051877388570753701226311658955320394482524164917268728899155 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d40 : ∀ X, Inv P X 12582913 8388608 4 [] [(8126431, 4194304), (1572511, 1048576), (524287, 262144), (262111, 131072), (131071, 65536), (6007, 4096), (1663, 1024), (127, 64), (43, 32), (37, 32)] 2570021110963534721049186326312869764382429733409309353566655361765077562100285440 1285598529629610292979879223323901570507630677542842344792625751054013319257594035 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d41 : ∀ X, Inv P X 6291457 4194304 3 [] [(1572511, 1048576), (524287, 262144), (253951, 131072), (262111, 131072), (131071, 65536), (6007, 4096), (1663, 1024), (127, 64), (43, 32), (37, 32)] 316254551931713047134238781092719383412354860461431210347500029750458449920 158199648730126459325118151292234139502031171807505945081257165790740525485 → False := by
    refine chunk_sound C [(1285598529629610292979879223323901570507630677542842344792625751054013319257594035,12582913,2570021110963534721049186326312869764382429733409309353566655361765077562100285440,8388608,4,[],[(8126431, 4194304), (1572511, 1048576), (524287, 262144), (262111, 131072), (131071, 65536), (6007, 4096), (1663, 1024), (127, 64), (43, 32), (37, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d40
  have d42 : ∀ X, Inv P X 3145729 2097152 3 [] [(1572511, 1048576), (524287, 262144), (253951, 131072), (262111, 131072), (131071, 65536), (6007, 4096), (1663, 1024), (127, 64), (43, 32), (37, 32)] 316254551931713047134238781092719383412354860461431210347500029750458449920 158199648730126459325118151292234139502031171807505945081257165790740525485 → False := by
    refine chunk_sound C [(5392148630468115193147011009889963964034610629528294904335711201499067498575868190773485,12582913,10779367585123246701524412831236932892395822322806130761002722717501135396545488412999680,8388608,4,[],[(8126431, 4194304), (4194271, 2097152), (1572511, 1048576), (524287, 262144), (262111, 131072), (6007, 4096), (1663, 1024), (127, 64), (43, 32), (37, 32)]), (7421028380851504156103177496370499300269271673652849609323384978336512213743626074087245,12582913,14835271719626680797356924690860177725718384590373867106227168235830994269107955402014720,8388608,4,[],[(11184127, 8388608), (4194271, 2097152), (1572511, 1048576), (524287, 262144), (253951, 131072), (262111, 131072), (6007, 4096), (1663, 1024), (37, 32)]), (663532198878956234680022633538630176523323785008239767781909574018295054566496435,12582913,1326457612039729945629817960851322313703704445297288005486629644781514863662858240,8388608,4,[],[(4194271, 2097152), (1572511, 1048576), (524287, 262144), (253951, 131072), (262111, 131072), (6007, 4096), (1663, 1024), (127, 64), (43, 32), (37, 32)]), (4378521040978708216867611196018680418571010237080995943268655013332032805033856689065805,25165825,8753039580226269677782623970628203352408024364359027619801800430828183522862642558402560,16777216,4,[],[(8126431, 4194304), (3405823, 2097152), (1572511, 1048576), (524287, 262144), (262111, 131072), (131071, 65536), (6007, 4096), (127, 64), (43, 32), (37, 32)]), (538800002236985488078051877388570753701226311658955320394482524164917268728899155,12582913,1077107343078274657042921662376329901291000080276193490550563941324825399740334080,8388608,4,[],[(3405823, 2097152), (1572511, 1048576), (524287, 262144), (253951, 131072), (262111, 131072), (131071, 65536), (6007, 4096), (127, 64), (43, 32), (37, 32)]), (158199648730126459325118151292234139502031171807505945081257165790740525485,6291457,316254551931713047134238781092719383412354860461431210347500029750458449920,4194304,3,[],[(1572511, 1048576), (524287, 262144), (253951, 131072), (262111, 131072), (131071, 65536), (6007, 4096), (1663, 1024), (127, 64), (43, 32), (37, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d32
    · exact d33
    · exact d34
    · exact d38
    · exact d39
    · exact d41
  have d43 : ∀ X, Inv P X 6291457 4194304 3 [] [(6290047, 4194304), (1778071, 1048576), (524287, 262144), (253951, 131072), (262111, 131072), (131071, 65536), (1663, 1024), (127, 64), (43, 32)] 2249293454649299524576280871900374958011090525801511660180000291593828627864616960 1125161367107830259866659006685098752099255913634981528252023103298344923312005995 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d44 : ∀ X, Inv P X 6291457 4194304 3 [] [(3405823, 2097152), (1778071, 1048576), (524287, 262144), (253951, 131072), (262111, 131072), (131071, 65536), (49141, 32768), (127, 64), (43, 32)] 1217907658397439241161671138957798516162859866720795715473218855105280562671124480 609232405228020041686468189844251257132251010770513112778949041516681672132062955 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d45 : ∀ X, Inv P X 3145729 2097152 3 [] [(1778071, 1048576), (524287, 262144), (253951, 131072), (262111, 131072), (131071, 65536), (49141, 32768), (1663, 1024), (127, 64), (43, 32)] 357595594604254136785010364292987105664549861273159069720930633851097579520 178879643841743990127046587519155063880962401971715239687719837911917816085 → False := by
    refine chunk_sound C [(1125161367107830259866659006685098752099255913634981528252023103298344923312005995,6291457,2249293454649299524576280871900374958011090525801511660180000291593828627864616960,4194304,3,[],[(6290047, 4194304), (1778071, 1048576), (524287, 262144), (253951, 131072), (262111, 131072), (131071, 65536), (1663, 1024), (127, 64), (43, 32)]), (609232405228020041686468189844251257132251010770513112778949041516681672132062955,6291457,1217907658397439241161671138957798516162859866720795715473218855105280562671124480,4194304,3,[],[(3405823, 2097152), (1778071, 1048576), (524287, 262144), (253951, 131072), (262111, 131072), (131071, 65536), (49141, 32768), (127, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d43
    · exact d44
  have d46 : ∀ X, Inv P X 3145729 2097152 3 [] [(1689607, 1048576), (524287, 262144), (253951, 131072), (262111, 131072), (131071, 65536), (49141, 32768), (6007, 4096), (43, 32), (37, 32)] 339804224692872180398233475130560155959752339616179631349597860154079969280 169979881789038535540250531952029491521272908173084129364378167224391897445 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d47 : ∀ X, Inv P X 3145729 2097152 3 [] [(2288287, 2097152), (524287, 262144), (253951, 131072), (262111, 131072), (131071, 65536), (49141, 32768), (6007, 4096), (127, 64), (37, 32)] 460207296434441063216505178916979108858877184362070051906541983830722478080 230209009408337929101733875989454180211575247512979150258506755206034339245 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d48 : ∀ X, Inv P X 6291457 4194304 3 [] [(3405823, 2097152), (6290047, 4194304), (4194271, 2097152), (524287, 262144), (253951, 131072), (262111, 131072), (6007, 4096), (127, 64), (43, 32), (37, 32)] 18070724680270404809378916506793975870990421954800762495993979693233432316078762009559040 9039497208063796382611603299772408038763110567737513149729510457709605181989862310555885 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d49 : ∀ X, Inv P X 6291457 4194304 3 [] [(6290047, 4194304), (4194271, 2097152), (524287, 262144), (253951, 131072), (262111, 131072), (6007, 4096), (1663, 1024), (127, 64), (43, 32), (37, 32)] 5305830448158919782519271843405289254814817781189152021946518579126059454651432960 2654130061387158517225235515695445135805093384987274191797257361204503340892894995 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d50 : ∀ X, Inv P X 3145729 2097152 3 [] [(524287, 262144), (253951, 131072), (262111, 131072), (131071, 65536), (49141, 32768), (6007, 4096), (1663, 1024), (127, 64), (43, 32), (37, 32)] 201114237558577007446835878576900769858897649405175420185982701404160 100603206419622158016775813518782469249519508485159051403301576771635 → False := by
    refine chunk_sound C [(9039497208063796382611603299772408038763110567737513149729510457709605181989862310555885,6291457,18070724680270404809378916506793975870990421954800762495993979693233432316078762009559040,4194304,3,[],[(3405823, 2097152), (6290047, 4194304), (4194271, 2097152), (524287, 262144), (253951, 131072), (262111, 131072), (6007, 4096), (127, 64), (43, 32), (37, 32)]), (2654130061387158517225235515695445135805093384987274191797257361204503340892894995,6291457,5305830448158919782519271843405289254814817781189152021946518579126059454651432960,4194304,3,[],[(6290047, 4194304), (4194271, 2097152), (524287, 262144), (253951, 131072), (262111, 131072), (6007, 4096), (1663, 1024), (127, 64), (43, 32), (37, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d48
    · exact d49
  have d51 : ∀ X, Inv P X 393217 262144 3 [] [(253951, 131072), (262111, 131072), (131071, 65536), (49141, 32768), (6007, 4096), (1663, 1024), (127, 64), (43, 32), (37, 32)] 383594966046480193036720044282723941533847140131331291553464320 191885754214051002631718531107546952813095706140261061981894605 → False := by
    refine chunk_sound C [(153255296792939666285234679020225585771192370194576781443590239243549627655,3145729,306370390768472519045971194066151352451137272525943440624076767178187079680,2097152,3,[],[(1572511, 1048576), (507901, 262144), (262111, 131072), (131071, 65536), (6007, 4096), (1663, 1024), (127, 64), (43, 32), (37, 32)]), (663448669962301785663570038883768336363925326969397408874147973917805804454246105,6291457,1326290630910284636608036863467029353970305159993429017662452632230101175039426560,4194304,3,[],[(4194271, 2097152), (1572511, 1048576), (524221, 262144), (253951, 131072), (6007, 4096), (1663, 1024), (127, 64), (43, 32), (37, 32)]), (4377969849763391806690907859222350864514499801621701042322692723153409428590930897387815,25165825,8751937703753233991673589140187564883815840431848560670676688052081321759647560514928640,16777216,4,[],[(8126431, 4194304), (3405823, 2097152), (1572511, 1048576), (524221, 262144), (131071, 65536), (6007, 4096), (127, 64), (43, 32), (37, 32)]), (100590541959844030650602120095729371150633844168553794173210771727705,1572865,201088920290817939754095455053978110078756415493926752320740172759040,1048576,3,[],[(524221, 262144), (253951, 131072), (131071, 65536), (49141, 32768), (6007, 4096), (1663, 1024), (127, 64), (43, 32), (37, 32)]), (85296479805967309536843626292333448823618864006350426489005844130785,786433,170514867117049282448296720644467881042742663036899123058762852597760,524288,3,[],[(444517, 262144), (253951, 131072), (262111, 131072), (131071, 65536), (49141, 32768), (1663, 1024), (127, 64), (43, 32)]), (134129485395901149196589675273893072845023590261985464152778202157235,786433,268135950026218026774211604713978296923691421728921623446203987394560,524288,3,[],[(699007, 524288), (253951, 131072), (262111, 131072), (131071, 65536), (49141, 32768), (6007, 4096), (1663, 1024), (37, 32)]), (105489805965042465098124665108830290128376419570808682007114144260163626855,12582913,210883160533747327006558484542895147854023743827382411046096625142165667840,8388608,4,[],[(1048573, 524288), (253951, 131072), (262111, 131072), (131071, 65536), (49141, 32768), (6007, 4096), (1663, 1024), (127, 64), (43, 32), (37, 32)]), (158199648730126459325118151292234139502031171807505945081257165790740525485,3145729,316254551931713047134238781092719383412354860461431210347500029750458449920,2097152,3,[],[(1572511, 1048576), (524287, 262144), (253951, 131072), (262111, 131072), (131071, 65536), (6007, 4096), (1663, 1024), (127, 64), (43, 32), (37, 32)]), (178879643841743990127046587519155063880962401971715239687719837911917816085,3145729,357595594604254136785010364292987105664549861273159069720930633851097579520,2097152,3,[],[(1778071, 1048576), (524287, 262144), (253951, 131072), (262111, 131072), (131071, 65536), (49141, 32768), (1663, 1024), (127, 64), (43, 32)]), (169979881789038535540250531952029491521272908173084129364378167224391897445,3145729,339804224692872180398233475130560155959752339616179631349597860154079969280,2097152,3,[],[(1689607, 1048576), (524287, 262144), (253951, 131072), (262111, 131072), (131071, 65536), (49141, 32768), (6007, 4096), (43, 32), (37, 32)]), (230209009408337929101733875989454180211575247512979150258506755206034339245,3145729,460207296434441063216505178916979108858877184362070051906541983830722478080,2097152,3,[],[(2288287, 2097152), (524287, 262144), (253951, 131072), (262111, 131072), (131071, 65536), (49141, 32768), (6007, 4096), (127, 64), (37, 32)]), (100603206419622158016775813518782469249519508485159051403301576771635,3145729,201114237558577007446835878576900769858897649405175420185982701404160,2097152,3,[],[(524287, 262144), (253951, 131072), (262111, 131072), (131071, 65536), (49141, 32768), (6007, 4096), (1663, 1024), (127, 64), (43, 32), (37, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d9
    · exact d15
    · exact d17
    · exact d19
    · exact d20
    · exact d21
    · exact d22
    · exact d42
    · exact d45
    · exact d46
    · exact d47
    · exact d50
  have d52 : ∀ X, Inv P X 786433 524288 3 [] [(524287, 262144), (444517, 262144), (524221, 262144), (131071, 65536), (49141, 32768), (1663, 1024), (127, 64), (31, 16), (43, 32)] 184542234157076250722293684623864240590428168882641201730293223462199623680 92313386794521835655449866331672026152434479453630584117257782091383612445 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d53 : ∀ X, Inv P X 50331649 33554432 4 [] [(50320351, 33554432), (22368223, 16777216), (1048573, 524288), (524221, 262144), (131071, 65536), (6007, 4096), (1663, 1024), (31, 16), (37, 32)] 538588151940935037345530596800796884973847796626541908235607513982487126930435701457033964166232145920 269417215508540394431992891044891162923602520865283049689014815592846216770097080876907636488573286805 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d54 : ∀ X, Inv P X 25165825 16777216 4 [] [(22368223, 16777216), (1572511, 1048576), (1048573, 524288), (524221, 262144), (131071, 65536), (6007, 4096), (1663, 1024), (31, 16), (37, 32)] 10703187289725935091740427348377787281254467310295085142401378948670452999423289039334104104960 5354040863278962311530634813037992579256899874670648654438336799217601180287813987563553292555 → False := by
    refine chunk_sound C [(269417215508540394431992891044891162923602520865283049689014815592846216770097080876907636488573286805,50331649,538588151940935037345530596800796884973847796626541908235607513982487126930435701457033964166232145920,33554432,4,[],[(50320351, 33554432), (22368223, 16777216), (1048573, 524288), (524221, 262144), (131071, 65536), (6007, 4096), (1663, 1024), (31, 16), (37, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d53
  have d55 : ∀ X, Inv P X 786433 524288 3 [] [(524287, 262144), (699007, 524288), (524221, 262144), (131071, 65536), (49141, 32768), (6007, 4096), (1663, 1024), (31, 16), (37, 32)] 290194093408297427471753818521540399008890558929710970397349051210221486080 145163635053503746259443496457735177697894047200543407140901271461725389095 → False := by
    refine chunk_sound C [(5354040863278962311530634813037992579256899874670648654438336799217601180287813987563553292555,25165825,10703187289725935091740427348377787281254467310295085142401378948670452999423289039334104104960,16777216,4,[],[(22368223, 16777216), (1572511, 1048576), (1048573, 524288), (524221, 262144), (131071, 65536), (6007, 4096), (1663, 1024), (31, 16), (37, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d54
  have d56 : ∀ X, Inv P X 786433 524288 3 [] [(524287, 262144), (587263, 524288), (524221, 262144), (131071, 65536), (49141, 32768), (6007, 4096), (1663, 1024), (127, 64), (43, 32)] 243803424383312323244901395234723924309245538247484697341702517295824240640 121957622473631552387257303661134915187399198922375202119273631569393778855 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d57 : ∀ X, Inv P X 393217 262144 3 [] [(262111, 131072), (131071, 65536), (49141, 32768), (6007, 4096), (1663, 1024), (127, 64), (31, 16), (43, 32), (37, 32)] 1510501850926475054485572250987288706266724184614932316160 755601490894113441694336825244031143067346480778815842355 → False := by
    refine chunk_sound C [(92313386794521835655449866331672026152434479453630584117257782091383612445,786433,184542234157076250722293684623864240590428168882641201730293223462199623680,524288,3,[],[(524287, 262144), (444517, 262144), (524221, 262144), (131071, 65536), (49141, 32768), (1663, 1024), (127, 64), (31, 16), (43, 32)]), (145163635053503746259443496457735177697894047200543407140901271461725389095,786433,290194093408297427471753818521540399008890558929710970397349051210221486080,524288,3,[],[(524287, 262144), (699007, 524288), (524221, 262144), (131071, 65536), (49141, 32768), (6007, 4096), (1663, 1024), (31, 16), (37, 32)]), (121957622473631552387257303661134915187399198922375202119273631569393778855,786433,243803424383312323244901395234723924309245538247484697341702517295824240640,524288,3,[],[(524287, 262144), (587263, 524288), (524221, 262144), (131071, 65536), (49141, 32768), (6007, 4096), (1663, 1024), (127, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d52
    · exact d55
    · exact d56
  have d58 : ∀ X, Inv P X 1572865 1048576 3 [] [(1048447, 524288), (524287, 262144), (699007, 524288), (507901, 262144), (131071, 65536), (49141, 32768), (6007, 4096), (1663, 1024), (37, 32)] 285604389144947459588726450987863124138549251625897689909189982511529854228234240 142867567224692582104702428629818549247682715255324969119647106556900532195430265 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d59 : ∀ X, Inv P X 12582913 8388608 4 [] [(11184127, 8388608), (4194271, 2097152), (1048447, 524288), (1572511, 1048576), (1048573, 524288), (507901, 262144), (6007, 4096), (1663, 1024), (37, 32)] 31603450677890411606649887745952737381249578115518149707123333247710840383380733465461892699117322240 15808951429846723094700497813864686243411463872819627387782376128038514422166676825013794435477258645 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d60 : ∀ X, Inv P X 3145729 2097152 3 [] [(1048447, 524288), (1572511, 1048576), (1048573, 524288), (507901, 262144), (131071, 65536), (6007, 4096), (1663, 1024), (127, 64), (43, 32), (37, 32)] 673714329101869364147357375731797775079385468819983286526700519826863609900436176240640 337011319003528117738652735504728433722893632587250923665773475722890951982862936189685 → False := by
    refine chunk_sound C [(15808951429846723094700497813864686243411463872819627387782376128038514422166676825013794435477258645,12582913,31603450677890411606649887745952737381249578115518149707123333247710840383380733465461892699117322240,8388608,4,[],[(11184127, 8388608), (4194271, 2097152), (1048447, 524288), (1572511, 1048576), (1048573, 524288), (507901, 262144), (6007, 4096), (1663, 1024), (37, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d59
  have d61 : ∀ X, Inv P X 12582913 8388608 4 [] [(12580093, 8388608), (4194271, 2097152), (2096893, 1048576), (1048573, 524288), (507901, 262144), (6007, 4096), (1663, 1024), (127, 64), (43, 32), (37, 32)] 298162300182762321115075775449153983925739722856469997916396183367809612502965944213992487223909840081387520 149149326028906923755773776676384379912627517632247615915645884617984402760896158898312515350891494376568355 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d62 : ∀ X, Inv P X 3145729 2097152 3 [] [(2096893, 1048576), (1048573, 524288), (507901, 262144), (131071, 65536), (49141, 32768), (6007, 4096), (1663, 1024), (127, 64), (43, 32), (37, 32)] 898376314080741678578229480619386283715045044652002677002222660190721178864495288647680 449393788494493892500183941804360363504293195988313182596684373482284052051910232014655 → False := by
    refine chunk_sound C [(149149326028906923755773776676384379912627517632247615915645884617984402760896158898312515350891494376568355,12582913,298162300182762321115075775449153983925739722856469997916396183367809612502965944213992487223909840081387520,8388608,4,[],[(12580093, 8388608), (4194271, 2097152), (2096893, 1048576), (1048573, 524288), (507901, 262144), (6007, 4096), (1663, 1024), (127, 64), (43, 32), (37, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d61
  have d63 : ∀ X, Inv P X 1572865 1048576 3 [] [(1048447, 524288), (1572511, 1048576), (524287, 262144), (507901, 262144), (131071, 65536), (6007, 4096), (1663, 1024), (127, 64), (43, 32), (37, 32)] 642505277740883680262296581578217441095607433352327338391663840441269390525071360 321399958804516345298470145144618861751059423223038285046223272698124929769184345 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d64 : ∀ X, Inv P X 786433 524288 3 [] [(524287, 262144), (507901, 262144), (131071, 65536), (49141, 32768), (8191, 4096), (6007, 4096), (1663, 1024), (127, 64), (43, 32), (37, 32)] 389704872285421419989404668237108773397913235289446520049829790351360 194942101414028841517061292589792625697892144469788629118153279121785 → False := by
    refine chunk_sound C [(337011319003528117738652735504728433722893632587250923665773475722890951982862936189685,3145729,673714329101869364147357375731797775079385468819983286526700519826863609900436176240640,2097152,3,[],[(1048447, 524288), (1572511, 1048576), (1048573, 524288), (507901, 262144), (131071, 65536), (6007, 4096), (1663, 1024), (127, 64), (43, 32), (37, 32)]), (449393788494493892500183941804360363504293195988313182596684373482284052051910232014655,3145729,898376314080741678578229480619386283715045044652002677002222660190721178864495288647680,2097152,3,[],[(2096893, 1048576), (1048573, 524288), (507901, 262144), (131071, 65536), (49141, 32768), (6007, 4096), (1663, 1024), (127, 64), (43, 32), (37, 32)]), (321399958804516345298470145144618861751059423223038285046223272698124929769184345,1572865,642505277740883680262296581578217441095607433352327338391663840441269390525071360,1048576,3,[],[(1048447, 524288), (1572511, 1048576), (524287, 262144), (507901, 262144), (131071, 65536), (6007, 4096), (1663, 1024), (127, 64), (43, 32), (37, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d60
    · exact d62
    · exact d63
  have d65 : ∀ X, Inv P X 786433 524288 3 [] [(524287, 262144), (699007, 524288), (444517, 262144), (253951, 131072), (131071, 65536), (49141, 32768), (8191, 4096), (1663, 1024)] 238411615447910125867774581785374506657808178783142678518618262905731153920 119260458580381414767273242543014965765942136745876319089693725116858996415 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d66 : ∀ X, Inv P X 1572865 1048576 3 [] [(1048447, 524288), (1048573, 524288), (444517, 262144), (253951, 131072), (131071, 65536), (49141, 32768), (1663, 1024), (127, 64), (43, 32)] 374965443016561177225205457728154661335099706234641498373555118459780793347604480 187568585016704883546741365307894164183432598900389042698554636559420905223552195 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d67 : ∀ X, Inv P X 3145729 2097152 3 [] [(2096893, 1048576), (1572511, 1048576), (524287, 262144), (444517, 262144), (253951, 131072), (131071, 65536), (1663, 1024), (127, 64), (43, 32)] 1179132487323347069321713975650666211800926914252508747790370382860337421699387028930560 589836159880319542796771116660870716850585176729561332497889788624368955068178241148445 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d68 : ∀ X, Inv P X 786433 524288 3 [] [(524287, 262144), (444517, 262144), (253951, 131072), (131071, 65536), (49141, 32768), (8191, 4096), (1663, 1024), (127, 64), (43, 32)] 341071368922687760179818516791473783787607836796063390574382929674240 170614111990840456200400342976558125692506851499164270300145384977345 → False := by
    refine chunk_sound C [(187568585016704883546741365307894164183432598900389042698554636559420905223552195,1572865,374965443016561177225205457728154661335099706234641498373555118459780793347604480,1048576,3,[],[(1048447, 524288), (1048573, 524288), (444517, 262144), (253951, 131072), (131071, 65536), (49141, 32768), (1663, 1024), (127, 64), (43, 32)]), (589836159880319542796771116660870716850585176729561332497889788624368955068178241148445,3145729,1179132487323347069321713975650666211800926914252508747790370382860337421699387028930560,2097152,3,[],[(2096893, 1048576), (1572511, 1048576), (524287, 262144), (444517, 262144), (253951, 131072), (131071, 65536), (1663, 1024), (127, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d66
    · exact d67
  have d69 : ∀ X, Inv P X 786433 524288 3 [] [(524287, 262144), (404113, 262144), (253951, 131072), (131071, 65536), (49141, 32768), (8191, 4096), (6007, 4096), (1663, 1024)] 310070042564807367794571153687071472159834592432712198422957412843520 155106285336566451398961983009166879664840762625235414537132779982205 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d70 : ∀ X, Inv P X 12582913 8388608 4 [] [(8126431, 4194304), (4194271, 2097152), (2096893, 1048576), (1572511, 1048576), (1048573, 524288), (699007, 524288), (6007, 4096), (1663, 1024), (37, 32)] 66269086105764336755514509715161819298317952852961315011968674747125374934868759719326250029422918301122560 33149696319345896544577224144913153897359397640782581699448505918821556677889758233911825388617734991407435 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d71 : ∀ X, Inv P X 1572865 1048576 3 [] [(1048447, 524288), (1572511, 1048576), (1048573, 524288), (699007, 524288), (253951, 131072), (131071, 65536), (6007, 4096), (1663, 1024), (37, 32)] 927209788023751630223775422218326565287577284178677928317777596786656241222291092930560 463817301132896330182737251328415790225533537901907077164331867715619452752967748512295 → False := by
    refine chunk_sound C [(33149696319345896544577224144913153897359397640782581699448505918821556677889758233911825388617734991407435,12582913,66269086105764336755514509715161819298317952852961315011968674747125374934868759719326250029422918301122560,8388608,4,[],[(8126431, 4194304), (4194271, 2097152), (2096893, 1048576), (1572511, 1048576), (1048573, 524288), (699007, 524288), (6007, 4096), (1663, 1024), (37, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d70
  have d72 : ∀ X, Inv P X 1572865 1048576 3 [] [(1048447, 524288), (1048573, 524288), (699007, 524288), (253951, 131072), (131071, 65536), (49141, 32768), (6007, 4096), (1663, 1024), (37, 32)] 589636065113494606224801732653440206044581716501163697522039638989499756582010880 294953295164800964942526476017284324386623392715158798357742405436667503599636345 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d73 : ∀ X, Inv P X 786433 524288 3 [] [(524287, 262144), (699007, 524288), (253951, 131072), (131071, 65536), (49141, 32768), (8191, 4096), (6007, 4096), (1663, 1024), (37, 32)] 536337370922910041590609563134393897789984159883610289164034443837440 268292233098804803342219178440903195526700073891158986247306008806995 → False := by
    refine chunk_sound C [(463817301132896330182737251328415790225533537901907077164331867715619452752967748512295,1572865,927209788023751630223775422218326565287577284178677928317777596786656241222291092930560,1048576,3,[],[(1048447, 524288), (1572511, 1048576), (1048573, 524288), (699007, 524288), (253951, 131072), (131071, 65536), (6007, 4096), (1663, 1024), (37, 32)]), (294953295164800964942526476017284324386623392715158798357742405436667503599636345,1572865,589636065113494606224801732653440206044581716501163697522039638989499756582010880,1048576,3,[],[(1048447, 524288), (1048573, 524288), (699007, 524288), (253951, 131072), (131071, 65536), (49141, 32768), (6007, 4096), (1663, 1024), (37, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d71
    · exact d72
  have d74 : ∀ X, Inv P X 393217 262144 3 [] [(253951, 131072), (131071, 65536), (49141, 32768), (8191, 4096), (6007, 4096), (1663, 1024), (127, 64), (43, 32), (37, 32)] 1463477315218228059137773334615446608830756089501172367360 732078219586553035285503207067032489338851502379759193555 → False := by
    refine chunk_sound C [(142867567224692582104702428629818549247682715255324969119647106556900532195430265,1572865,285604389144947459588726450987863124138549251625897689909189982511529854228234240,1048576,3,[],[(1048447, 524288), (524287, 262144), (699007, 524288), (507901, 262144), (131071, 65536), (49141, 32768), (6007, 4096), (1663, 1024), (37, 32)]), (194942101414028841517061292589792625697892144469788629118153279121785,786433,389704872285421419989404668237108773397913235289446520049829790351360,524288,3,[],[(524287, 262144), (507901, 262144), (131071, 65536), (49141, 32768), (8191, 4096), (6007, 4096), (1663, 1024), (127, 64), (43, 32), (37, 32)]), (119260458580381414767273242543014965765942136745876319089693725116858996415,786433,238411615447910125867774581785374506657808178783142678518618262905731153920,524288,3,[],[(524287, 262144), (699007, 524288), (444517, 262144), (253951, 131072), (131071, 65536), (49141, 32768), (8191, 4096), (1663, 1024)]), (170614111990840456200400342976558125692506851499164270300145384977345,786433,341071368922687760179818516791473783787607836796063390574382929674240,524288,3,[],[(524287, 262144), (444517, 262144), (253951, 131072), (131071, 65536), (49141, 32768), (8191, 4096), (1663, 1024), (127, 64), (43, 32)]), (155106285336566451398961983009166879664840762625235414537132779982205,786433,310070042564807367794571153687071472159834592432712198422957412843520,524288,3,[],[(524287, 262144), (404113, 262144), (253951, 131072), (131071, 65536), (49141, 32768), (8191, 4096), (6007, 4096), (1663, 1024)]), (268292233098804803342219178440903195526700073891158986247306008806995,786433,536337370922910041590609563134393897789984159883610289164034443837440,524288,3,[],[(524287, 262144), (699007, 524288), (253951, 131072), (131071, 65536), (49141, 32768), (8191, 4096), (6007, 4096), (1663, 1024), (37, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d58
    · exact d64
    · exact d65
    · exact d68
    · exact d69
    · exact d73
  have d75 : ∀ X, Inv P X 196609 131072 3 [] [(131071, 65536), (49141, 32768), (8191, 4096), (6007, 4096), (1663, 1024), (127, 64), (31, 16), (43, 32), (37, 32)] 5762810748559680802426337790666923705388246950215680 2882753836710834118729610070710619329472423823413805 → False := by
    refine chunk_sound C [(134129553468039463847269637516697659079789269199229917516297439919185,786433,268135950026218026774211604713978296923691421728921623446203987394560,524288,3,[],[(524287, 262144), (338581, 262144), (262111, 131072), (131071, 65536), (49141, 32768), (6007, 4096), (1663, 1024), (37, 32)]), (191885754214051002631718531107546952813095706140261061981894605,393217,383594966046480193036720044282723941533847140131331291553464320,262144,3,[],[(253951, 131072), (262111, 131072), (131071, 65536), (49141, 32768), (6007, 4096), (1663, 1024), (127, 64), (43, 32), (37, 32)]), (755601490894113441694336825244031143067346480778815842355,393217,1510501850926475054485572250987288706266724184614932316160,262144,3,[],[(262111, 131072), (131071, 65536), (49141, 32768), (6007, 4096), (1663, 1024), (127, 64), (31, 16), (43, 32), (37, 32)]), (732078219586553035285503207067032489338851502379759193555,393217,1463477315218228059137773334615446608830756089501172367360,262144,3,[],[(253951, 131072), (131071, 65536), (49141, 32768), (8191, 4096), (6007, 4096), (1663, 1024), (127, 64), (43, 32), (37, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d8
    · exact d51
    · exact d57
    · exact d74
  have d76 : ∀ X, Inv P X 196609 131072 3 [] [(49141, 32768), (8191, 4096), (6007, 4096), (1663, 1024), (127, 64), (31, 16), (43, 32), (37, 32)] 43966756809689947528277113271079435008150077440 21993834156379627215246775188337766015918271955 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d77 : ∀ X, Inv P X 49153 32768 3 [] [(49141, 32768), (8191, 4096), (6007, 4096), (1663, 1024), (127, 64), (31, 16), (43, 32), (37, 32)] 43966756809689947528277113271079435008150077440 21993834156379627215246775188337766015918271955 → False := by
    refine chunk_sound C [(1151194040871618497769501268064062175787021073267673334785144845,12582913,2301335639908446241730858221962805177745669919813667561742008320,8388608,4,[],[(1572511, 1048576), (524287, 262144), (63487, 32768), (8191, 4096), (6007, 4096), (1663, 1024), (127, 64), (43, 32), (37, 32)]), (2882753836710834118729610070710619329472423823413805,196609,5762810748559680802426337790666923705388246950215680,131072,3,[],[(131071, 65536), (49141, 32768), (8191, 4096), (6007, 4096), (1663, 1024), (127, 64), (31, 16), (43, 32), (37, 32)]), (21993834156379627215246775188337766015918271955,196609,43966756809689947528277113271079435008150077440,131072,3,[],[(49141, 32768), (8191, 4096), (6007, 4096), (1663, 1024), (127, 64), (31, 16), (43, 32), (37, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d7
    · exact d75
    · exact d76
  have d78 : ∀ X, Inv P X 50331649 33554432 4 [] [(33554167, 16777216), (16777183, 8388608), (1048447, 524288), (786271, 524288), (37591, 32768), (6007, 4096), (1663, 1024), (31, 16), (43, 32)] 4498717464806072359668868269909206374130435960843946405439077710400209950438964228322754560 2250387295870748987214753348721516207149302768931856978726044794418791762876001434474967895 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d79 : ∀ X, Inv P X 3145729 2097152 3 [] [(1048447, 524288), (524287, 262144), (786271, 524288), (131071, 65536), (37591, 32768), (6007, 4096), (1663, 1024), (31, 16), (43, 32)] 1905314117515631770146535873856565962836613013215563103737767568343040 953092992362591567413871768104725672139360798972669280185397958056545 → False := by
    refine chunk_sound C [(2250387295870748987214753348721516207149302768931856978726044794418791762876001434474967895,50331649,4498717464806072359668868269909206374130435960843946405439077710400209950438964228322754560,33554432,4,[],[(33554167, 16777216), (16777183, 8388608), (1048447, 524288), (786271, 524288), (37591, 32768), (6007, 4096), (1663, 1024), (31, 16), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d78
  have d80 : ∀ X, Inv P X 393217 262144 3 [] [(131071, 65536), (37591, 32768), (24571, 16384), (8191, 4096), (6007, 4096), (1663, 1024), (31, 16), (43, 32)] 4408359074922785412169038505285722924035549618503680 2205197278765124139866196702714289314710687286501055 → False := by
    refine chunk_sound C [(953092992362591567413871768104725672139360798972669280185397958056545,3145729,1905314117515631770146535873856565962836613013215563103737767568343040,2097152,3,[],[(1048447, 524288), (524287, 262144), (786271, 524288), (131071, 65536), (37591, 32768), (6007, 4096), (1663, 1024), (31, 16), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d79
  have d81 : ∀ X, Inv P X 98305 65536 3 [] [(37591, 32768), (24571, 16384), (8191, 4096), (6007, 4096), (1663, 1024), (31, 16), (43, 32)] 33633110618002208039619739572797568695339581440 16824448419292781315975285934449949376373776705 → False := by
    refine chunk_sound C [(2205197278765124139866196702714289314710687286501055,393217,4408359074922785412169038505285722924035549618503680,262144,3,[],[(131071, 65536), (37591, 32768), (24571, 16384), (8191, 4096), (6007, 4096), (1663, 1024), (31, 16), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d80
  have d82 : ∀ X, Inv P X 12289 8192 2 [] [(8191, 4096), (6007, 4096), (6143, 4096), (1663, 1024), (127, 64), (31, 16), (43, 32), (37, 32)] 36410873431723361925541455689479618560 18215207548852053266156295727807150405 → False := by
    refine chunk_sound C [(9931810604889289539107460747305598246333019694570545,786433,19854528698552967443878881488874105157994372640276480,524288,3,[],[(524287, 262144), (63487, 32768), (16381, 8192), (6007, 4096), (6143, 4096), (1663, 1024), (127, 64), (43, 32), (37, 32)]), (298383314857745484552906280317208930784305,98305,596482928558492115064220127105055111249920,65536,3,[],[(16381, 8192), (6007, 4096), (6143, 4096), (1663, 1024), (127, 64), (31, 16), (43, 32), (37, 32)]), (21993834156379627215246775188337766015918271955,49153,43966756809689947528277113271079435008150077440,32768,3,[],[(49141, 32768), (8191, 4096), (6007, 4096), (1663, 1024), (127, 64), (31, 16), (43, 32), (37, 32)]), (16824448419292781315975285934449949376373776705,98305,33633110618002208039619739572797568695339581440,65536,3,[],[(37591, 32768), (24571, 16384), (8191, 4096), (6007, 4096), (1663, 1024), (31, 16), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d2
    · exact d6
    · exact d77
    · exact d81
  have d83 : ∀ X, Inv P X 3073 2048 2 [] [(1663, 1024), (751, 512), (127, 64), (31, 16), (43, 32), (37, 32)] 120409297428960230863011840 60264152146493494598353955 → False := by
    refine chunk_sound C [(407336428435704411926039391232131211454574964165,393217,814293826720807898996222897102752374742245703680,262144,3,[],[(253951, 131072), (131071, 65536), (5503, 4096), (6007, 4096), (6143, 4096), (1663, 1024), (127, 64), (37, 32)]), (2770836400491319376969627650678147476612915732112915,393217,5539107889911978349402463838343671540066779356200960,262144,3,[],[(131071, 65536), (49141, 32768), (7873, 4096), (6007, 4096), (1663, 1024), (43, 32), (37, 32)]), (18215207548852053266156295727807150405,12289,36410873431723361925541455689479618560,8192,2,[],[(8191, 4096), (6007, 4096), (6143, 4096), (1663, 1024), (127, 64), (31, 16), (43, 32), (37, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d0
    · exact d1
    · exact d82
  refine chunk_sound C [(60264152146493494598353955,3073,120409297428960230863011840,2048,2,[],[(1663, 1024), (751, 512), (127, 64), (31, 16), (43, 32), (37, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d83

theorem result : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
  refine ⟨255, ?_⟩
  intro R hR ho hv hw he hl47 hl37 hl43 hl1663 hl6143 hl6007
  let b := ∑ x ∈ R, (x+1).factorization 2
  change Odd (b+13) at ho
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
    intro v hv
    simp only [BADL, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl|rfl <;> first
      | exact h3P
      | exact fun h => (Finset.mem_union.mp h).elim (fun hd => by simp [D] at hd) (fun hr => (hR _ hr).2 (by decide))
      | exact fun h => (Finset.mem_union.mp h).elim (fun hd => by simp [D] at hd) (by assumption)
  have hmust : ∀ v ∈ MUSTL, v ∈ P := by
    intro v hv
    simp only [MUSTL, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl <;> exact Finset.mem_union_right _ (by assumption)
  have hn3 : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, _, S3, _, _, S6, _, S8⟩ := facts hp (prime_dvd_prime_pow (z := 3) (e := 7) (by norm_num)) E
  have h547 := S8 547 (by norm_num) (by norm_num) (hn3 (by norm_num)) (by norm_num)
  have C : Ctx P (b+13) := {
    hP := hp, hz := h3P, hb := hb, hmust := hmust, E := E
    s1 := fun c hc hc2 hcz => S1 c hc hc2 (hn3 hcz)
    s3 := fun c hc hc2 hcz => S3 c hc hc2 (hn3 hcz)
    s6 := fun c hc hc2 hcz => S6 c hc hc2 (hn3 hcz)
    hc547 := h547, hc5 := h547, led := hled, hm := by omega }
  apply root_false C x0
  apply inv_root C _ (by decide +kernel) _ (by decide) (by decide)
  · intro x hx
    simp only [x0, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | exact Finset.mem_union_left _ (by simp [D])
      | exact Finset.mem_union_right _ (by assumption)
  · intro p hpP hlt
    have hpr := (hp p hpP).1
    have hn2 := (hp p hpP).2
    interval_cases p <;> first | decide | exact absurd hpr (by decide) | exact h3P.elim hpP | exact False.elim (h3P hpP) | exact False.elim (hn2 rfl)
end OMA.OddH2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := OMA.OddH2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1.result
