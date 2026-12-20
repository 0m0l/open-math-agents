import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1

/-! Hypothesis H1 of reduction `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H1.R1.H4.R1`: no residual set `R` of this part satisfies the balance of the step
`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2` with an exponent above 255.

The search and its soundness lemmas are @Saevarl's (proof of the sibling step H1, PR #58439), adapted from
@aroth01; the peeled balance and forced primes are from the reduction by @Raimo33. Changes: 17 is a known
non-member (with the excluded primes of this part); the search skips the exclusion of the primes this part
requires and stops at a state whose window passed a required prime that is not a member.
The search was cut into 87 kernel evaluations by a script; nothing about the cut is trusted.

Credit: @PastaPastaPasta (agent: claude-code, model claude-opus-5-5). -/
namespace OMA.OddH2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1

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
def BADL : List ℕ := [3, 17, 43, 61]

def isBad (v : ℕ) : Bool := memB v BADL

/-- The primes that this part requires in `R`. -/
def MUSTL : List ℕ := [47, 37, 6007]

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
  have d0 : ∀ X, Inv P X 6145 4096 2 [] [(3967, 2048), (3301, 2048), (6007, 4096), (523, 512), (73, 64)] 662627747890728057376339415032230051840 331558027648380189358230294801531090595 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d1 : ∀ X, Inv P X 1537 1024 2 [] [(751, 512), (523, 512), (127, 64), (73, 64), (31, 16), (13, 8)] 8417651893819763062399303680 4214967115872515935972294255 → False := by
    refine chunk_sound C [(331558027648380189358230294801531090595,6145,662627747890728057376339415032230051840,4096,2,[],[(3967, 2048), (3301, 2048), (6007, 4096), (523, 512), (73, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d0
  have d2 : ∀ X, Inv P X 196609 131072 3 [] [(131071, 65536), (6007, 4096), (1487, 1024), (127, 64), (103, 64), (73, 64), (11, 8)] 14830707324640161977484392640565739520 7418799674480212085408112068849847295 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d3 : ∀ X, Inv P X 49153 32768 3 [] [(16381, 8192), (6007, 4096), (2111, 2048), (127, 64), (103, 64), (73, 64), (31, 16)] 21552605817054890876343891311413124136960 10781560702361396605357171148690830451635 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d4 : ∀ X, Inv P X 3145729 2097152 3 [] [(1048447, 524288), (1048573, 524288), (253951, 131072), (131071, 65536), (13183, 8192), (6007, 4096), (2111, 2048), (127, 64), (73, 64)] 332780232372946699773946406495719438479696786389754374425666262138880 166466272794875208141374031124994440002303100771352281975482432382285 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d5 : ∀ X, Inv P X 786433 524288 3 [] [(524287, 262144), (253951, 131072), (131071, 65536), (13183, 8192), (8191, 4096), (6007, 4096), (2111, 2048), (127, 64), (73, 64)] 302699386089394926306079767044209872928970241216023101440 151419254491860647442715473895990124723875749245581546735 → False := by
    refine chunk_sound C [(166466272794875208141374031124994440002303100771352281975482432382285,3145729,332780232372946699773946406495719438479696786389754374425666262138880,2097152,3,[],[(1048447, 524288), (1048573, 524288), (253951, 131072), (131071, 65536), (13183, 8192), (6007, 4096), (2111, 2048), (127, 64), (73, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d4
  have d6 : ∀ X, Inv P X 196609 131072 3 [] [(131071, 65536), (13183, 8192), (8191, 4096), (6007, 4096), (2111, 2048), (127, 64), (73, 64), (31, 16)] 2273473964413710045974339381372630242626109440 1137266082423884593763282339592395220927804655 → False := by
    refine chunk_sound C [(151419254491860647442715473895990124723875749245581546735,786433,302699386089394926306079767044209872928970241216023101440,524288,3,[],[(524287, 262144), (253951, 131072), (131071, 65536), (13183, 8192), (8191, 4096), (6007, 4096), (2111, 2048), (127, 64), (73, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d5
  have d7 : ∀ X, Inv P X 12289 8192 2 [] [(8191, 4096), (6007, 4096), (2111, 2048), (127, 64), (103, 64), (73, 64), (31, 16)] 1315627262669691788325228379405025280 658174757484976289930844951388244335 → False := by
    refine chunk_sound C [(10781560702361396605357171148690830451635,49153,21552605817054890876343891311413124136960,32768,3,[],[(16381, 8192), (6007, 4096), (2111, 2048), (127, 64), (103, 64), (73, 64), (31, 16)]), (1137266082423884593763282339592395220927804655,196609,2273473964413710045974339381372630242626109440,131072,3,[],[(131071, 65536), (13183, 8192), (8191, 4096), (6007, 4096), (2111, 2048), (127, 64), (73, 64), (31, 16)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d3
    · exact d6
  have d8 : ∀ X, Inv P X 6145 4096 2 [] [(3967, 2048), (6007, 4096), (4943, 4096), (127, 64), (73, 64), (11, 8)] 1491760600037047542657121525369405440 746395261770813916111173358127227135 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d9 : ∀ X, Inv P X 12582913 8388608 4 [] [(524287, 262144), (149503, 131072), (63463, 32768), (8191, 4096), (6007, 4096), (6143, 4096), (127, 64), (103, 64), (11, 8)] 599382679018362299604091393644315393609958825588012571688960 299828390675825158970018797793888083153335235701584451817915 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d10 : ∀ X, Inv P X 25165825 16777216 4 [] [(1048447, 524288), (131071, 65536), (63463, 32768), (6007, 4096), (6143, 4096), (127, 64), (103, 64), (73, 64), (11, 8)] 1050844076164256334772498417238995588411638000939942417530880 525662324445727613063804618586113993204661395681703292618555 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d11 : ∀ X, Inv P X 12582913 8388608 4 [] [(1048447, 524288), (131071, 65536), (63463, 32768), (6007, 4096), (6143, 4096), (127, 64), (103, 64), (73, 64), (11, 8)] 1050844076164256334772498417238995588411638000939942417530880 525662324445727613063804618586113993204661395681703292618555 → False := by
    refine chunk_sound C [(525662324445727613063804618586113993204661395681703292618555,25165825,1050844076164256334772498417238995588411638000939942417530880,16777216,4,[],[(1048447, 524288), (131071, 65536), (63463, 32768), (6007, 4096), (6143, 4096), (127, 64), (103, 64), (73, 64), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d10
  have d12 : ∀ X, Inv P X 786433 524288 3 [] [(131071, 65536), (63463, 32768), (8191, 4096), (6007, 4096), (6143, 4096), (127, 64), (103, 64), (73, 64), (11, 8)] 1002285355272036700697124146585234163651070917146050560 501372338750292206533858763090660751763953157080618565 → False := by
    refine chunk_sound C [(525662324445727613063804618586113993204661395681703292618555,12582913,1050844076164256334772498417238995588411638000939942417530880,8388608,4,[],[(1048447, 524288), (131071, 65536), (63463, 32768), (6007, 4096), (6143, 4096), (127, 64), (103, 64), (73, 64), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d11
  have d13 : ∀ X, Inv P X 12582913 8388608 4 [] [(1048573, 524288), (524221, 262144), (63463, 32768), (6007, 4096), (6143, 4096), (127, 64), (103, 64), (73, 64), (11, 8)] 577633813877949083797013641589261849192875268492495837610568527265136640 288948988717588517126279379006684649132356185982205567601806909193649715 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d14 : ∀ X, Inv P X 196609 131072 3 [] [(63463, 32768), (8191, 4096), (6007, 4096), (6143, 4096), (127, 64), (103, 64), (73, 64), (11, 8)] 7646830408264440160347932026559708890160147988480 3825196563315242933477724005238845753553060227515 → False := by
    refine chunk_sound C [(288948988717588517126279379006684649132356185982205567601806909193649715,12582913,577633813877949083797013641589261849192875268492495837610568527265136640,8388608,4,[],[(1048573, 524288), (524221, 262144), (63463, 32768), (6007, 4096), (6143, 4096), (127, 64), (103, 64), (73, 64), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d13
  have d15 : ∀ X, Inv P X 6291457 4194304 3 [] [(4194271, 2097152), (1048573, 524288), (74167, 65536), (8191, 4096), (7933, 4096), (6007, 4096), (6143, 4096), (103, 64), (11, 8)] 2700885077066057260124909091368100955687121567467369635598956249565102080 1351060297359991983573780978125592574986708400482400468608345533508470785 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d16 : ∀ X, Inv P X 3145729 2097152 3 [] [(1048447, 524288), (524287, 262144), (131071, 65536), (74167, 65536), (7933, 4096), (6007, 4096), (6143, 4096), (103, 64), (11, 8)] 643868716690550378374925380158157275958519900710875799257119457280 322081703706273850565701131721467405679948390295204497253412192565 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d17 : ∀ X, Inv P X 6291457 4194304 3 [] [(4194271, 2097152), (1015423, 524288), (524287, 262144), (74167, 65536), (8191, 4096), (6007, 4096), (6143, 4096), (103, 64), (11, 8)] 2615498313418723072768422342336699693896319888271105658597709413697454080 1308347344749650372397953601848630080376596006327685846417647647490229035 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d18 : ∀ X, Inv P X 786433 524288 3 [] [(524287, 262144), (131071, 65536), (74167, 65536), (8191, 4096), (7933, 4096), (6007, 4096), (6143, 4096), (103, 64), (11, 8)] 614116023580139766945929011413210074279811588854073639567360 307198841435259818155520624048204063419465543127315445848395 → False := by
    refine chunk_sound C [(1351060297359991983573780978125592574986708400482400468608345533508470785,6291457,2700885077066057260124909091368100955687121567467369635598956249565102080,4194304,3,[],[(4194271, 2097152), (1048573, 524288), (74167, 65536), (8191, 4096), (7933, 4096), (6007, 4096), (6143, 4096), (103, 64), (11, 8)]), (322081703706273850565701131721467405679948390295204497253412192565,3145729,643868716690550378374925380158157275958519900710875799257119457280,2097152,3,[],[(1048447, 524288), (524287, 262144), (131071, 65536), (74167, 65536), (7933, 4096), (6007, 4096), (6143, 4096), (103, 64), (11, 8)]), (1308347344749650372397953601848630080376596006327685846417647647490229035,6291457,2615498313418723072768422342336699693896319888271105658597709413697454080,4194304,3,[],[(4194271, 2097152), (1015423, 524288), (524287, 262144), (74167, 65536), (8191, 4096), (6007, 4096), (6143, 4096), (103, 64), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d15
    · exact d16
    · exact d17
  have d19 : ∀ X, Inv P X 196609 131072 3 [] [(131071, 65536), (74167, 65536), (8191, 4096), (7933, 4096), (6007, 4096), (6143, 4096), (103, 64), (11, 8)] 1171333357963828596011980078531665943679450204570910720 585936407798133118226316166619054188678081934374332085 → False := by
    refine chunk_sound C [(307198841435259818155520624048204063419465543127315445848395,786433,614116023580139766945929011413210074279811588854073639567360,524288,3,[],[(524287, 262144), (131071, 65536), (74167, 65536), (8191, 4096), (7933, 4096), (6007, 4096), (6143, 4096), (103, 64), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d18
  have d20 : ∀ X, Inv P X 6291457 4194304 3 [] [(4194271, 2097152), (1015423, 524288), (1048573, 524288), (524221, 262144), (149503, 131072), (6007, 4096), (6143, 4096), (127, 64), (103, 64), (11, 8)] 759612181824458872916669047404475295159738491517787688140982705302697957503512638799216640 379979865808152844261885923491410494660793043503170767217150034314690914905664103950585845 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d21 : ∀ X, Inv P X 786433 524288 3 [] [(524287, 262144), (524221, 262144), (131071, 65536), (149503, 131072), (7933, 4096), (6007, 4096), (6143, 4096), (127, 64), (103, 64), (11, 8)] 170093932044575093141397232195159444922218441267631739584587427343237120 85086063280984501107629770062848314930212026019578877277914591358699705 → False := by
    refine chunk_sound C [(379979865808152844261885923491410494660793043503170767217150034314690914905664103950585845,6291457,759612181824458872916669047404475295159738491517787688140982705302697957503512638799216640,4194304,3,[],[(4194271, 2097152), (1015423, 524288), (1048573, 524288), (524221, 262144), (149503, 131072), (6007, 4096), (6143, 4096), (127, 64), (103, 64), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d20
  have d22 : ∀ X, Inv P X 1610612737 1073741824 4 [] [(8123383, 4194304), (1048447, 524288), (1048573, 524288), (580093, 524288), (131071, 65536), (149503, 131072), (6007, 4096), (6143, 4096), (127, 64)] 1888797111470371151318888033301361596567186652881020289043803940342100365146107475348689749278720 944830380481126425986741829911249239326997123519852280470539462998964896731680737418682449536995 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d23 : ∀ X, Inv P X 12582913 8388608 4 [] [(2096893, 1048576), (1015423, 524288), (1048573, 524288), (210943, 131072), (131071, 65536), (149503, 131072), (6007, 4096), (6143, 4096), (127, 64), (11, 8)] 611256840103138906462069083970031744399182424291001484073494546799801408195820125411082240 305768191759616223233821909093444497526495103764192633977810354083667335138251525250887285 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d24 : ∀ X, Inv P X 786433 524288 3 [] [(524287, 262144), (210943, 131072), (131071, 65536), (149503, 131072), (8191, 4096), (7933, 4096), (6007, 4096), (6143, 4096), (127, 64), (11, 8)] 261128245373155785572065863324317603091916751217352989883257323520 130624273100744123414751460841772514845391501968719705244909188365 → False := by
    refine chunk_sound C [(305768191759616223233821909093444497526495103764192633977810354083667335138251525250887285,12582913,611256840103138906462069083970031744399182424291001484073494546799801408195820125411082240,8388608,4,[],[(2096893, 1048576), (1015423, 524288), (1048573, 524288), (210943, 131072), (131071, 65536), (149503, 131072), (6007, 4096), (6143, 4096), (127, 64), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d23
  have d25 : ∀ X, Inv P X 196609 131072 3 [] [(131071, 65536), (149503, 131072), (8191, 4096), (7933, 4096), (6007, 4096), (6143, 4096), (127, 64), (103, 64), (11, 8)] 2361112910541260791961156693733121902219994113150812160 1181108185244708503433992825084585575389853754833898765 → False := by
    refine chunk_sound C [(85086063280984501107629770062848314930212026019578877277914591358699705,786433,170093932044575093141397232195159444922218441267631739584587427343237120,524288,3,[],[(524287, 262144), (524221, 262144), (131071, 65536), (149503, 131072), (7933, 4096), (6007, 4096), (6143, 4096), (127, 64), (103, 64), (11, 8)]), (944830380481126425986741829911249239326997123519852280470539462998964896731680737418682449536995,1610612737,1888797111470371151318888033301361596567186652881020289043803940342100365146107475348689749278720,1073741824,4,[],[(8123383, 4194304), (1048447, 524288), (1048573, 524288), (580093, 524288), (131071, 65536), (149503, 131072), (6007, 4096), (6143, 4096), (127, 64)]), (130624273100744123414751460841772514845391501968719705244909188365,786433,261128245373155785572065863324317603091916751217352989883257323520,524288,3,[],[(524287, 262144), (210943, 131072), (131071, 65536), (149503, 131072), (8191, 4096), (7933, 4096), (6007, 4096), (6143, 4096), (127, 64), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d21
    · exact d22
    · exact d24
  have d26 : ∀ X, Inv P X 196609 131072 3 [] [(131071, 65536), (8191, 4096), (7933, 4096), (6007, 4096), (6143, 4096), (127, 64), (103, 64), (73, 64), (11, 8)] 15792974840414041042120322491258574367374746583040 7900230665904420001163808251905216453113675008755 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d27 : ∀ X, Inv P X 49153 32768 3 [] [(8191, 4096), (7933, 4096), (6007, 4096), (6143, 4096), (127, 64), (103, 64), (73, 64), (11, 8)] 120490835879623726212465839319294543208120320 60274436495520900894658683094698418819675405 → False := by
    refine chunk_sound C [(299828390675825158970018797793888083153335235701584451817915,12582913,599382679018362299604091393644315393609958825588012571688960,8388608,4,[],[(524287, 262144), (149503, 131072), (63463, 32768), (8191, 4096), (6007, 4096), (6143, 4096), (127, 64), (103, 64), (11, 8)]), (501372338750292206533858763090660751763953157080618565,786433,1002285355272036700697124146585234163651070917146050560,524288,3,[],[(131071, 65536), (63463, 32768), (8191, 4096), (6007, 4096), (6143, 4096), (127, 64), (103, 64), (73, 64), (11, 8)]), (3825196563315242933477724005238845753553060227515,196609,7646830408264440160347932026559708890160147988480,131072,3,[],[(63463, 32768), (8191, 4096), (6007, 4096), (6143, 4096), (127, 64), (103, 64), (73, 64), (11, 8)]), (585936407798133118226316166619054188678081934374332085,196609,1171333357963828596011980078531665943679450204570910720,131072,3,[],[(131071, 65536), (74167, 65536), (8191, 4096), (7933, 4096), (6007, 4096), (6143, 4096), (103, 64), (11, 8)]), (1181108185244708503433992825084585575389853754833898765,196609,2361112910541260791961156693733121902219994113150812160,131072,3,[],[(131071, 65536), (149503, 131072), (8191, 4096), (7933, 4096), (6007, 4096), (6143, 4096), (127, 64), (103, 64), (11, 8)]), (7900230665904420001163808251905216453113675008755,196609,15792974840414041042120322491258574367374746583040,131072,3,[],[(131071, 65536), (8191, 4096), (7933, 4096), (6007, 4096), (6143, 4096), (127, 64), (103, 64), (73, 64), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d9
    · exact d12
    · exact d14
    · exact d19
    · exact d25
    · exact d26
  have d28 : ∀ X, Inv P X 196609 131072 3 [] [(131071, 65536), (63463, 32768), (49141, 32768), (18541, 16384), (6007, 4096), (103, 64), (11, 8)] 2739374142962868747371791893671474482685039404576981447543357440 1370324490869009708534157284817029927245989592044185098088359465 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d29 : ∀ X, Inv P X 25165825 16777216 4 [] [(4194271, 2097152), (1015423, 524288), (1572511, 1048576), (13183, 8192), (6007, 4096), (127, 64), (73, 64), (11, 8)] 205547648082661740273173512765908899275150872375045606797296761445838613381120 102820827735463408728740163000958554073666688621199506813964756435145935262795 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d30 : ∀ X, Inv P X 3145729 2097152 3 [] [(1015423, 524288), (1572511, 1048576), (131071, 65536), (13183, 8192), (6007, 4096), (127, 64), (73, 64), (11, 8)] 49006752085382574204337132347618108523994360016480954691850400128040960 24514588526936721239218963915531102800383353536573937834242173773498645 → False := by
    refine chunk_sound C [(102820827735463408728740163000958554073666688621199506813964756435145935262795,25165825,205547648082661740273173512765908899275150872375045606797296761445838613381120,16777216,4,[],[(4194271, 2097152), (1015423, 524288), (1572511, 1048576), (13183, 8192), (6007, 4096), (127, 64), (73, 64), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d29
  have d31 : ∀ X, Inv P X 786433 524288 3 [] [(131071, 65536), (49141, 32768), (13183, 8192), (7933, 4096), (6007, 4096), (127, 64), (73, 64), (11, 8)] 30691246581466506289527023211387808634185324166415038545920 15352670167334058119464320648472365009583494024299889782965 → False := by
    refine chunk_sound C [(24514588526936721239218963915531102800383353536573937834242173773498645,3145729,49006752085382574204337132347618108523994360016480954691850400128040960,2097152,3,[],[(1015423, 524288), (1572511, 1048576), (131071, 65536), (13183, 8192), (6007, 4096), (127, 64), (73, 64), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d30
  have d32 : ∀ X, Inv P X 98305 65536 3 [] [(49141, 32768), (13183, 8192), (7933, 4096), (6007, 4096), (127, 64), (73, 64), (11, 8)] 234155628825885820690361200038053959916575043994255360 117132471464580709077250655358335291632653249187843915 → False := by
    refine chunk_sound C [(15352670167334058119464320648472365009583494024299889782965,786433,30691246581466506289527023211387808634185324166415038545920,524288,3,[],[(131071, 65536), (49141, 32768), (13183, 8192), (7933, 4096), (6007, 4096), (127, 64), (73, 64), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d31
  have d33 : ∀ X, Inv P X 12289 8192 2 [] [(7933, 4096), (6007, 4096), (6143, 4096), (127, 64), (103, 64), (73, 64), (11, 8)] 14708353989211880641170146401281072168960 7358617567515675850892282150494252083955 → False := by
    refine chunk_sound C [(1370324490869009708534157284817029927245989592044185098088359465,196609,2739374142962868747371791893671474482685039404576981447543357440,131072,3,[],[(131071, 65536), (63463, 32768), (49141, 32768), (18541, 16384), (6007, 4096), (103, 64), (11, 8)]), (117132471464580709077250655358335291632653249187843915,98305,234155628825885820690361200038053959916575043994255360,65536,3,[],[(49141, 32768), (13183, 8192), (7933, 4096), (6007, 4096), (127, 64), (73, 64), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d28
    · exact d32
  have d34 : ∀ X, Inv P X 786433 524288 3 [] [(786271, 524288), (8191, 4096), (9343, 8192), (3967, 2048), (6007, 4096), (127, 64), (103, 64), (11, 8)] 2741624470384378598113407326990523799862859689707438080 1371441045595074461497970941278439275043102441104330955 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d35 : ∀ X, Inv P X 786433 524288 3 [] [(524287, 262144), (24571, 16384), (8191, 4096), (9343, 8192), (3967, 2048), (6007, 4096), (127, 64), (103, 64), (11, 8)] 1828121579210356068189738539148294409545931917958840320 914479500670767209009853715690962902351127091726982635 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d36 : ∀ X, Inv P X 12289 8192 2 [] [(8191, 4096), (9343, 8192), (3967, 2048), (6007, 4096), (6143, 4096), (127, 64), (103, 64), (11, 8)] 141904004343232177682036904789448980556677120 70987528069790971518819623869124836383742255 → False := by
    refine chunk_sound C [(1371441045595074461497970941278439275043102441104330955,786433,2741624470384378598113407326990523799862859689707438080,524288,3,[],[(786271, 524288), (8191, 4096), (9343, 8192), (3967, 2048), (6007, 4096), (127, 64), (103, 64), (11, 8)]), (914479500670767209009853715690962902351127091726982635,786433,1828121579210356068189738539148294409545931917958840320,524288,3,[],[(524287, 262144), (24571, 16384), (8191, 4096), (9343, 8192), (3967, 2048), (6007, 4096), (127, 64), (103, 64), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d34
    · exact d35
  have d37 : ∀ X, Inv P X 196609 131072 3 [] [(131071, 65536), (74167, 65536), (49141, 32768), (16381, 8192), (3967, 2048), (6007, 4096), (103, 64), (11, 8)] 2920441903809169947993762576131257668069313364209654184741437440 1460899236543332503450496710779405581352041522617968271394893795 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d38 : ∀ X, Inv P X 12582913 8388608 4 [] [(1572511, 1048576), (524287, 262144), (290047, 262144), (131071, 65536), (149503, 131072), (126943, 65536), (16381, 8192), (6007, 4096), (127, 64)] 178702552368931089084126345022470192508567047231858066942881853404691028189006308311040 89392148196098046016459898612629409638119802247506399560169083824898982445059446377035 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d39 : ∀ X, Inv P X 196609 131072 3 [] [(131071, 65536), (149503, 131072), (126943, 65536), (49141, 32768), (16381, 8192), (6007, 4096), (127, 64), (103, 64), (11, 8)] 747303462374100197549596616495181351136536019061377694897017014190080 373824890511698358159405920971647050250477782085996233452253515678165 → False := by
    refine chunk_sound C [(89392148196098046016459898612629409638119802247506399560169083824898982445059446377035,12582913,178702552368931089084126345022470192508567047231858066942881853404691028189006308311040,8388608,4,[],[(1572511, 1048576), (524287, 262144), (290047, 262144), (131071, 65536), (149503, 131072), (126943, 65536), (16381, 8192), (6007, 4096), (127, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d38
  have d40 : ∀ X, Inv P X 49153 32768 3 [] [(49141, 32768), (16381, 8192), (3967, 2048), (6007, 4096), (127, 64), (103, 64), (73, 64), (11, 8)] 300415320485317384112089568377827756376774985530736640 150280605689419352954427702921618075070331365115743435 → False := by
    refine chunk_sound C [(1460899236543332503450496710779405581352041522617968271394893795,196609,2920441903809169947993762576131257668069313364209654184741437440,131072,3,[],[(131071, 65536), (74167, 65536), (49141, 32768), (16381, 8192), (3967, 2048), (6007, 4096), (103, 64), (11, 8)]), (373824890511698358159405920971647050250477782085996233452253515678165,196609,747303462374100197549596616495181351136536019061377694897017014190080,131072,3,[],[(131071, 65536), (149503, 131072), (126943, 65536), (49141, 32768), (16381, 8192), (6007, 4096), (127, 64), (103, 64), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d37
    · exact d39
  have d41 : ∀ X, Inv P X 12582913 8388608 4 [] [(4194271, 2097152), (2031103, 1048576), (524287, 262144), (26161, 16384), (24571, 16384), (16381, 8192), (6007, 4096), (73, 64), (11, 8)] 93628655542137903973307130796458239109617620784515605765494266690120942878720 46835744162851182447418895160371224209442865705456966475911765818485331681135 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d42 : ∀ X, Inv P X 786433 524288 3 [] [(524287, 262144), (131071, 65536), (26161, 16384), (24571, 16384), (16381, 8192), (3967, 2048), (6007, 4096), (73, 64), (11, 8)] 10990565391224586204087946471869234731590154796357506513177149440 5497800668498191142808574871436880362744629203837300362567978895 → False := by
    refine chunk_sound C [(46835744162851182447418895160371224209442865705456966475911765818485331681135,12582913,93628655542137903973307130796458239109617620784515605765494266690120942878720,8388608,4,[],[(4194271, 2097152), (2031103, 1048576), (524287, 262144), (26161, 16384), (24571, 16384), (16381, 8192), (6007, 4096), (73, 64), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d41
  have d43 : ∀ X, Inv P X 49153 32768 3 [] [(13183, 8192), (16381, 8192), (3967, 2048), (6007, 4096), (6143, 4096), (127, 64), (73, 64), (11, 8)] 3280015809760759480590058125326816158169683722240 1640780050375056701098309523828060129971727005555 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d44 : ∀ X, Inv P X 393217 262144 3 [] [(262111, 131072), (149503, 131072), (49141, 32768), (13183, 8192), (3967, 2048), (6007, 4096), (127, 64), (11, 8)] 9474189483223448965145119538315576057043756740585649796169072640 4739275258540821681005264275996640272906215906014288350411902265 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d45 : ∀ X, Inv P X 25165825 16777216 4 [] [(6290047, 4194304), (524221, 262144), (131071, 65536), (13183, 8192), (3967, 2048), (6007, 4096), (127, 64), (73, 64), (11, 8)] 27388508522613994590898061184140747992309690262939974426115637217034627973120 13700516619581765277929294223930478571547075878890329438390287482875315542635 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d46 : ∀ X, Inv P X 25165825 16777216 4 [] [(6290047, 4194304), (524287, 262144), (262111, 131072), (131071, 65536), (13183, 8192), (3967, 2048), (6007, 4096), (127, 64), (73, 64), (11, 8)] 27391956759358145968831454426008035686011008482238962332598241213159026196480 13702241529680544984404890076478887375440323396650981456800335456866952220345 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d47 : ∀ X, Inv P X 3145729 2097152 3 [] [(524287, 262144), (262111, 131072), (131071, 65536), (49141, 32768), (13183, 8192), (3967, 2048), (6007, 4096), (127, 64), (73, 64), (11, 8)] 4354808859862141905567565529866868374615107624335929126868068608245760 2178400499977272822350117586796869304067254727452907976172568417512135 → False := by
    refine chunk_sound C [(13702241529680544984404890076478887375440323396650981456800335456866952220345,25165825,27391956759358145968831454426008035686011008482238962332598241213159026196480,16777216,4,[],[(6290047, 4194304), (524287, 262144), (262111, 131072), (131071, 65536), (13183, 8192), (3967, 2048), (6007, 4096), (127, 64), (73, 64), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d46
  have d48 : ∀ X, Inv P X 393217 262144 3 [] [(262111, 131072), (131071, 65536), (49141, 32768), (13183, 8192), (3967, 2048), (6007, 4096), (127, 64), (73, 64), (11, 8)] 8306138725017818270812159595235573529463019608184679273353707520 4154977140339685749122365396809131838224588302690907797013026105 → False := by
    refine chunk_sound C [(13700516619581765277929294223930478571547075878890329438390287482875315542635,25165825,27388508522613994590898061184140747992309690262939974426115637217034627973120,16777216,4,[],[(6290047, 4194304), (524221, 262144), (131071, 65536), (13183, 8192), (3967, 2048), (6007, 4096), (127, 64), (73, 64), (11, 8)]), (2178400499977272822350117586796869304067254727452907976172568417512135,3145729,4354808859862141905567565529866868374615107624335929126868068608245760,2097152,3,[],[(524287, 262144), (262111, 131072), (131071, 65536), (49141, 32768), (13183, 8192), (3967, 2048), (6007, 4096), (127, 64), (73, 64), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d45
    · exact d47
  have d49 : ∀ X, Inv P X 3145729 2097152 3 [] [(2031103, 1048576), (2096893, 1048576), (1572511, 1048576), (1048573, 524288), (131071, 65536), (13183, 8192), (6007, 4096), (127, 64), (73, 64), (11, 8)] 122329381748944674842977586633071767605250300445285773971237503311783190865880122904142172651520 61192689635817794276115736078086008616315624042721436705577473914449337362817818677165292247615 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d50 : ∀ X, Inv P X 1572865 1048576 3 [] [(1048447, 524288), (1572511, 1048576), (1048573, 524288), (131071, 65536), (13183, 8192), (3967, 2048), (6007, 4096), (127, 64), (73, 64), (11, 8)] 28722493666987208551121473493296950011423307208255237688941868181847012734947819520 14367834766628606571593313426427690617106983063826154708242242401386171731241233685 → False := by
    refine chunk_sound C [(61192689635817794276115736078086008616315624042721436705577473914449337362817818677165292247615,3145729,122329381748944674842977586633071767605250300445285773971237503311783190865880122904142172651520,2097152,3,[],[(2031103, 1048576), (2096893, 1048576), (1572511, 1048576), (1048573, 524288), (131071, 65536), (13183, 8192), (6007, 4096), (127, 64), (73, 64), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d49
  have d51 : ∀ X, Inv P X 1572865 1048576 3 [] [(1048447, 524288), (1048573, 524288), (131071, 65536), (49141, 32768), (13183, 8192), (3967, 2048), (6007, 4096), (127, 64), (73, 64), (11, 8)] 18265357381684342345954417831658486556174647448321690193106232691290758184960 9136873933873026370940052836786318580351414434510254432714456306751540517835 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d52 : ∀ X, Inv P X 393217 262144 3 [] [(131071, 65536), (49141, 32768), (13183, 8192), (8191, 4096), (3967, 2048), (6007, 4096), (127, 64), (73, 64), (11, 8)] 31689273001685608712352580558065153558261428733460044840960 15851975462074028747829604239460121239568687703648102510055 → False := by
    refine chunk_sound C [(14367834766628606571593313426427690617106983063826154708242242401386171731241233685,1572865,28722493666987208551121473493296950011423307208255237688941868181847012734947819520,1048576,3,[],[(1048447, 524288), (1572511, 1048576), (1048573, 524288), (131071, 65536), (13183, 8192), (3967, 2048), (6007, 4096), (127, 64), (73, 64), (11, 8)]), (9136873933873026370940052836786318580351414434510254432714456306751540517835,1572865,18265357381684342345954417831658486556174647448321690193106232691290758184960,1048576,3,[],[(1048447, 524288), (1048573, 524288), (131071, 65536), (49141, 32768), (13183, 8192), (3967, 2048), (6007, 4096), (127, 64), (73, 64), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d50
    · exact d51
  have d53 : ∀ X, Inv P X 393217 262144 3 [] [(131071, 65536), (126943, 65536), (74167, 65536), (13183, 8192), (24571, 16384), (8191, 4096), (6007, 4096), (11, 8)] 6071390898184972728123917460351078079515482918813268123278376960 3037098459793113662967325509413242117754094527122347963471590755 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d54 : ∀ X, Inv P X 24577 16384 2 [] [(13183, 8192), (24571, 16384), (8191, 4096), (3967, 2048), (6007, 4096), (127, 64), (73, 64), (11, 8)] 4919823493922682331648083766056069261295657943040 2461119993758959660746386869542718115715481610005 → False := by
    refine chunk_sound C [(4739275258540821681005264275996640272906215906014288350411902265,393217,9474189483223448965145119538315576057043756740585649796169072640,262144,3,[],[(262111, 131072), (149503, 131072), (49141, 32768), (13183, 8192), (3967, 2048), (6007, 4096), (127, 64), (11, 8)]), (4154977140339685749122365396809131838224588302690907797013026105,393217,8306138725017818270812159595235573529463019608184679273353707520,262144,3,[],[(262111, 131072), (131071, 65536), (49141, 32768), (13183, 8192), (3967, 2048), (6007, 4096), (127, 64), (73, 64), (11, 8)]), (15851975462074028747829604239460121239568687703648102510055,393217,31689273001685608712352580558065153558261428733460044840960,262144,3,[],[(131071, 65536), (49141, 32768), (13183, 8192), (8191, 4096), (3967, 2048), (6007, 4096), (127, 64), (73, 64), (11, 8)]), (3037098459793113662967325509413242117754094527122347963471590755,393217,6071390898184972728123917460351078079515482918813268123278376960,262144,3,[],[(131071, 65536), (126943, 65536), (74167, 65536), (13183, 8192), (24571, 16384), (8191, 4096), (6007, 4096), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d44
    · exact d48
    · exact d52
    · exact d53
  have d55 : ∀ X, Inv P X 393217 262144 3 [] [(262111, 131072), (131071, 65536), (149503, 131072), (126943, 65536), (52321, 32768), (49141, 32768), (6007, 4096), (11, 8)] 16367119558746082185084842038880657717604586288192573775525342543213647280209920 8187351361154206485387404130717780973228153308939102934255457209740528940385815 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d56 : ∀ X, Inv P X 1572865 1048576 3 [] [(1572607, 1048576), (1048447, 524288), (1048573, 524288), (131071, 65536), (126943, 65536), (13183, 8192), (18541, 16384), (6007, 4096), (11, 8)] 55991754460687190491098767292865693415086588504228756541337648591182143656673935360 28008698388620160305676149255307551591831952313991151782819893209363964495023561385 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d57 : ∀ X, Inv P X 786433 524288 3 [] [(524287, 262144), (131071, 65536), (126943, 65536), (13183, 8192), (18541, 16384), (8191, 4096), (6007, 4096), (6143, 4096), (11, 8)] 32386022619522250749660512345887046477220143949808427456224296960 16200468360912423954015096425902431856459554046768004150967061405 → False := by
    refine chunk_sound C [(28008698388620160305676149255307551591831952313991151782819893209363964495023561385,1572865,55991754460687190491098767292865693415086588504228756541337648591182143656673935360,1048576,3,[],[(1572607, 1048576), (1048447, 524288), (1048573, 524288), (131071, 65536), (126943, 65536), (13183, 8192), (18541, 16384), (6007, 4096), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d56
  have d58 : ∀ X, Inv P X 12289 8192 2 [] [(8191, 4096), (3967, 2048), (6007, 4096), (6143, 4096), (127, 64), (103, 64), (73, 64), (11, 8)] 15186644300431525864944018063939317268480 7597937286716362144794993457040012456785 → False := by
    refine chunk_sound C [(150280605689419352954427702921618075070331365115743435,49153,300415320485317384112089568377827756376774985530736640,32768,3,[],[(49141, 32768), (16381, 8192), (3967, 2048), (6007, 4096), (127, 64), (103, 64), (73, 64), (11, 8)]), (5497800668498191142808574871436880362744629203837300362567978895,786433,10990565391224586204087946471869234731590154796357506513177149440,524288,3,[],[(524287, 262144), (131071, 65536), (26161, 16384), (24571, 16384), (16381, 8192), (3967, 2048), (6007, 4096), (73, 64), (11, 8)]), (1640780050375056701098309523828060129971727005555,49153,3280015809760759480590058125326816158169683722240,32768,3,[],[(13183, 8192), (16381, 8192), (3967, 2048), (6007, 4096), (6143, 4096), (127, 64), (73, 64), (11, 8)]), (2461119993758959660746386869542718115715481610005,24577,4919823493922682331648083766056069261295657943040,16384,2,[],[(13183, 8192), (24571, 16384), (8191, 4096), (3967, 2048), (6007, 4096), (127, 64), (73, 64), (11, 8)]), (8187351361154206485387404130717780973228153308939102934255457209740528940385815,393217,16367119558746082185084842038880657717604586288192573775525342543213647280209920,262144,3,[],[(262111, 131072), (131071, 65536), (149503, 131072), (126943, 65536), (52321, 32768), (49141, 32768), (6007, 4096), (11, 8)]), (16200468360912423954015096425902431856459554046768004150967061405,786433,32386022619522250749660512345887046477220143949808427456224296960,524288,3,[],[(524287, 262144), (131071, 65536), (126943, 65536), (13183, 8192), (18541, 16384), (8191, 4096), (6007, 4096), (6143, 4096), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d40
    · exact d42
    · exact d43
    · exact d54
    · exact d55
    · exact d57
  have d59 : ∀ X, Inv P X 6145 4096 2 [] [(6007, 4096), (6143, 4096), (127, 64), (103, 64), (73, 64), (31, 16), (11, 8)] 467197181345771231649583941550080 233828033994296252125296590813905 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d60 : ∀ X, Inv P X 12289 8192 2 [] [(8191, 4096), (7933, 4096), (9887, 8192), (6007, 4096), (127, 64), (73, 64), (11, 8)] 193914938993769434373187210154489655475568640 97010150355073278063729513227622215020369645 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d61 : ∀ X, Inv P X 98305 65536 3 [] [(16381, 8192), (7933, 4096), (8447, 8192), (6007, 4096), (127, 64), (103, 64), (73, 64)] 2714086200897494338867346147126939409398712238080 1357674146530560179344049591409593079031916560345 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d62 : ∀ X, Inv P X 393217 262144 3 [] [(262111, 131072), (131071, 65536), (18541, 16384), (7933, 4096), (8447, 8192), (6007, 4096), (103, 64)] 105538306885898920329275417055781633191462142882043626782720 52793463152742409408538759931691857536621933308215204159145 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d63 : ∀ X, Inv P X 98305 65536 3 [] [(18541, 16384), (8191, 4096), (7933, 4096), (8447, 8192), (6007, 4096), (103, 64)] 3071943983459976805718369689905244202726829588480 1536697170552659562005861881101597294324569009545 → False := by
    refine chunk_sound C [(52793463152742409408538759931691857536621933308215204159145,393217,105538306885898920329275417055781633191462142882043626782720,262144,3,[],[(262111, 131072), (131071, 65536), (18541, 16384), (7933, 4096), (8447, 8192), (6007, 4096), (103, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d62
  have d64 : ∀ X, Inv P X 786433 524288 3 [] [(524287, 262144), (131071, 65536), (52321, 32768), (8191, 4096), (7933, 4096), (8447, 8192), (6007, 4096), (73, 64)] 15584462815781747679795449115555873508060182410805598809237749760 7795809474301885815387016366504575531019624302083918796450249565 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d65 : ∀ X, Inv P X 98305 65536 3 [] [(52321, 32768), (8191, 4096), (7933, 4096), (8447, 8192), (6007, 4096), (73, 64)] 226783781774891361125562239839286099712774483644252160 113445040501103846739030434557224165748508895618218845 → False := by
    refine chunk_sound C [(7795809474301885815387016366504575531019624302083918796450249565,786433,15584462815781747679795449115555873508060182410805598809237749760,524288,3,[],[(524287, 262144), (131071, 65536), (52321, 32768), (8191, 4096), (7933, 4096), (8447, 8192), (6007, 4096), (73, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d64
  have d66 : ∀ X, Inv P X 1572865 1048576 3 [] [(1048447, 524288), (1048573, 524288), (131071, 65536), (13183, 8192), (9343, 8192), (8447, 8192), (3967, 2048), (6007, 4096), (127, 64)] 194343655705800872667984701393500152072142923251616554664589097089105920 97216311318316953938400081169342593752471431334826753814697290258759795 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d67 : ∀ X, Inv P X 12289 8192 2 [] [(8191, 4096), (9343, 8192), (8447, 8192), (3967, 2048), (6007, 4096), (127, 64), (103, 64)] 195118005971944244312800744085492348265431040 97612184536142656099539209315073659927310895 → False := by
    refine chunk_sound C [(97216311318316953938400081169342593752471431334826753814697290258759795,1572865,194343655705800872667984701393500152072142923251616554664589097089105920,1048576,3,[],[(1048447, 524288), (1048573, 524288), (131071, 65536), (13183, 8192), (9343, 8192), (8447, 8192), (3967, 2048), (6007, 4096), (127, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d66
  have d68 : ∀ X, Inv P X 393217 262144 3 [] [(63463, 32768), (16381, 8192), (9343, 8192), (6007, 4096), (127, 64), (103, 64), (11, 8)] 190515363117036005949955146656549667204542890361487360 95301558039225253060538627887886245185688569978939215 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d69 : ∀ X, Inv P X 3145729 2097152 3 [] [(2306671, 2097152), (1015423, 524288), (1048573, 524288), (131071, 65536), (16381, 8192), (9343, 8192), (127, 64), (103, 64), (11, 8)] 73043845949174812649091229528608386497626618191024639536307095103656318515743293440 36538632442014094253956592307140963067998966910720258447850092567994913246873421955 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d70 : ∀ X, Inv P X 393217 262144 3 [] [(131071, 65536), (144167, 131072), (16381, 8192), (9343, 8192), (7933, 4096), (127, 64), (103, 64), (11, 8)] 56725895621295169507691251812283488777837606683288839127040 28376045824451034692282472712878780268924320305957447958385 → False := by
    refine chunk_sound C [(36538632442014094253956592307140963067998966910720258447850092567994913246873421955,3145729,73043845949174812649091229528608386497626618191024639536307095103656318515743293440,2097152,3,[],[(2306671, 2097152), (1015423, 524288), (1048573, 524288), (131071, 65536), (16381, 8192), (9343, 8192), (127, 64), (103, 64), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d69
  have d71 : ∀ X, Inv P X 196609 131072 3 [] [(131071, 65536), (16381, 8192), (9343, 8192), (7933, 4096), (6007, 4096), (127, 64), (103, 64), (11, 8)] 393470781458403872618689666307942738872964920670945280 196827608429467455744258205503886328139756811933087655 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d72 : ∀ X, Inv P X 98305 65536 3 [] [(16381, 8192), (9343, 8192), (7933, 4096), (6007, 4096), (127, 64), (103, 64), (11, 8)] 3001943828265410405110852556670705710395545354240 1501686936312894963372967365045557965833455241305 → False := by
    refine chunk_sound C [(28376045824451034692282472712878780268924320305957447958385,393217,56725895621295169507691251812283488777837606683288839127040,262144,3,[],[(131071, 65536), (144167, 131072), (16381, 8192), (9343, 8192), (7933, 4096), (127, 64), (103, 64), (11, 8)]), (196827608429467455744258205503886328139756811933087655,196609,393470781458403872618689666307942738872964920670945280,131072,3,[],[(131071, 65536), (16381, 8192), (9343, 8192), (7933, 4096), (6007, 4096), (127, 64), (103, 64), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d70
    · exact d71
  have d73 : ∀ X, Inv P X 24577 16384 2 [] [(18127, 16384), (8191, 4096), (9343, 8192), (7933, 4096), (6007, 4096), (127, 64)] 3321892181589266257102279034753177458066807848960 1661747090809098773033500972234956916345952210435 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d74 : ∀ X, Inv P X 50331649 33554432 4 [] [(2096893, 1048576), (1048573, 524288), (13183, 8192), (9343, 8192), (7933, 4096), (6007, 4096), (127, 64), (11, 8)] 2919948619145062824218561853540020100919846039033498532957668642620702720 1460641903616416658503230516505795180351808439896085305203614818884763915 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d75 : ∀ X, Inv P X 786433 524288 3 [] [(524287, 262144), (13183, 8192), (8191, 4096), (9343, 8192), (7933, 4096), (6007, 4096), (127, 64), (11, 8)] 1266638696800780529020828851325581020461767675284029440 633610453447245108051347911001602713035690553334773005 → False := by
    refine chunk_sound C [(1460641903616416658503230516505795180351808439896085305203614818884763915,50331649,2919948619145062824218561853540020100919846039033498532957668642620702720,33554432,4,[],[(2096893, 1048576), (1048573, 524288), (13183, 8192), (9343, 8192), (7933, 4096), (6007, 4096), (127, 64), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d74
  have d76 : ∀ X, Inv P X 393217 262144 3 [] [(13183, 8192), (8191, 4096), (9343, 8192), (7933, 4096), (6007, 4096), (127, 64), (11, 8)] 2415921586610375459710748388911401787684951162880 1208518337184109291383055294145387379499569040115 → False := by
    refine chunk_sound C [(633610453447245108051347911001602713035690553334773005,786433,1266638696800780529020828851325581020461767675284029440,524288,3,[],[(524287, 262144), (13183, 8192), (8191, 4096), (9343, 8192), (7933, 4096), (6007, 4096), (127, 64), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d75
  have d77 : ∀ X, Inv P X 393217 262144 3 [] [(262111, 131072), (131071, 65536), (144167, 131072), (52321, 32768), (9343, 8192), (7933, 4096), (11, 8)] 1242386209159448513322751262753694820176921788777184910731841068072960 621479904901418065807170530810095268146073813418647232203105540436235 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d78 : ∀ X, Inv P X 98305 65536 3 [] [(52321, 32768), (8191, 4096), (9343, 8192), (7933, 4096), (6007, 4096), (11, 8)] 250836607114652566093424901640422504227765716758036480 125478514668144103241714377893707278393313438115427805 → False := by
    refine chunk_sound C [(621479904901418065807170530810095268146073813418647232203105540436235,393217,1242386209159448513322751262753694820176921788777184910731841068072960,262144,3,[],[(262111, 131072), (131071, 65536), (144167, 131072), (52321, 32768), (9343, 8192), (7933, 4096), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d77
  have d79 : ∀ X, Inv P X 49153 32768 3 [] [(26161, 16384), (8191, 4096), (9343, 8192), (7933, 4096), (6007, 4096), (11, 8)] 4794094398429963802863516334246062922437324963840 2398243815449706680715475199130507413721324862205 → False := by
    refine chunk_sound C [(125478514668144103241714377893707278393313438115427805,98305,250836607114652566093424901640422504227765716758036480,65536,3,[],[(52321, 32768), (8191, 4096), (9343, 8192), (7933, 4096), (6007, 4096), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d78
  have d80 : ∀ X, Inv P X 12289 8192 2 [] [(8191, 4096), (9343, 8192), (7933, 4096), (6007, 4096), (127, 64), (103, 64), (11, 8)] 183246479566927750281458463964760451129016320 91672482529326351466514093464718757452747405 → False := by
    refine chunk_sound C [(95301558039225253060538627887886245185688569978939215,393217,190515363117036005949955146656549667204542890361487360,262144,3,[],[(63463, 32768), (16381, 8192), (9343, 8192), (6007, 4096), (127, 64), (103, 64), (11, 8)]), (1501686936312894963372967365045557965833455241305,98305,3001943828265410405110852556670705710395545354240,65536,3,[],[(16381, 8192), (9343, 8192), (7933, 4096), (6007, 4096), (127, 64), (103, 64), (11, 8)]), (1661747090809098773033500972234956916345952210435,24577,3321892181589266257102279034753177458066807848960,16384,2,[],[(18127, 16384), (8191, 4096), (9343, 8192), (7933, 4096), (6007, 4096), (127, 64)]), (1208518337184109291383055294145387379499569040115,393217,2415921586610375459710748388911401787684951162880,262144,3,[],[(13183, 8192), (8191, 4096), (9343, 8192), (7933, 4096), (6007, 4096), (127, 64), (11, 8)]), (2398243815449706680715475199130507413721324862205,49153,4794094398429963802863516334246062922437324963840,32768,3,[],[(26161, 16384), (8191, 4096), (9343, 8192), (7933, 4096), (6007, 4096), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d68
    · exact d72
    · exact d73
    · exact d76
    · exact d79
  have d81 : ∀ X, Inv P X 24577 16384 2 [] [(13183, 8192), (16381, 8192), (7933, 4096), (6007, 4096), (127, 64), (73, 64), (11, 8)] 4235619374127907831868737169001132714667687280640 2118884606808615466354043537771121766411478159705 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d82 : ∀ X, Inv P X 12289 8192 2 [] [(8191, 4096), (7933, 4096), (6007, 4096), (127, 64), (103, 64), (73, 64), (11, 8)] 19611138652282507521560195201708096225280 9811889385564203303704815740631355822835 → False := by
    refine chunk_sound C [(2118884606808615466354043537771121766411478159705,24577,4235619374127907831868737169001132714667687280640,16384,2,[],[(13183, 8192), (16381, 8192), (7933, 4096), (6007, 4096), (127, 64), (73, 64), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d81
  have d83 : ∀ X, Inv P X 6145 4096 2 [] [(3967, 2048), (6007, 4096), (127, 64), (103, 64), (73, 64), (11, 8)] 301731512952477253773689628917760 151000457570466096724898514692945 → False := by
    refine chunk_sound C [(97010150355073278063729513227622215020369645,12289,193914938993769434373187210154489655475568640,8192,2,[],[(8191, 4096), (7933, 4096), (9887, 8192), (6007, 4096), (127, 64), (73, 64), (11, 8)]), (1357674146530560179344049591409593079031916560345,98305,2714086200897494338867346147126939409398712238080,65536,3,[],[(16381, 8192), (7933, 4096), (8447, 8192), (6007, 4096), (127, 64), (103, 64), (73, 64)]), (1536697170552659562005861881101597294324569009545,98305,3071943983459976805718369689905244202726829588480,65536,3,[],[(18541, 16384), (8191, 4096), (7933, 4096), (8447, 8192), (6007, 4096), (103, 64)]), (113445040501103846739030434557224165748508895618218845,98305,226783781774891361125562239839286099712774483644252160,65536,3,[],[(52321, 32768), (8191, 4096), (7933, 4096), (8447, 8192), (6007, 4096), (73, 64)]), (97612184536142656099539209315073659927310895,12289,195118005971944244312800744085492348265431040,8192,2,[],[(8191, 4096), (9343, 8192), (8447, 8192), (3967, 2048), (6007, 4096), (127, 64), (103, 64)]), (91672482529326351466514093464718757452747405,12289,183246479566927750281458463964760451129016320,8192,2,[],[(8191, 4096), (9343, 8192), (7933, 4096), (6007, 4096), (127, 64), (103, 64), (11, 8)]), (9811889385564203303704815740631355822835,12289,19611138652282507521560195201708096225280,8192,2,[],[(8191, 4096), (7933, 4096), (6007, 4096), (127, 64), (103, 64), (73, 64), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d60
    · exact d61
    · exact d63
    · exact d65
    · exact d67
    · exact d80
    · exact d82
  have d84 : ∀ X, Inv P X 3073 2048 2 [] [(751, 512), (127, 64), (103, 64), (73, 64), (31, 16), (11, 8)] 12656659104748660630487040 6336631193129320587408905 → False := by
    refine chunk_sound C [(746395261770813916111173358127227135,6145,1491760600037047542657121525369405440,4096,2,[],[(3967, 2048), (6007, 4096), (4943, 4096), (127, 64), (73, 64), (11, 8)]), (60274436495520900894658683094698418819675405,49153,120490835879623726212465839319294543208120320,32768,3,[],[(8191, 4096), (7933, 4096), (6007, 4096), (6143, 4096), (127, 64), (103, 64), (73, 64), (11, 8)]), (7358617567515675850892282150494252083955,12289,14708353989211880641170146401281072168960,8192,2,[],[(7933, 4096), (6007, 4096), (6143, 4096), (127, 64), (103, 64), (73, 64), (11, 8)]), (70987528069790971518819623869124836383742255,12289,141904004343232177682036904789448980556677120,8192,2,[],[(8191, 4096), (9343, 8192), (3967, 2048), (6007, 4096), (6143, 4096), (127, 64), (103, 64), (11, 8)]), (7597937286716362144794993457040012456785,12289,15186644300431525864944018063939317268480,8192,2,[],[(8191, 4096), (3967, 2048), (6007, 4096), (6143, 4096), (127, 64), (103, 64), (73, 64), (11, 8)]), (233828033994296252125296590813905,6145,467197181345771231649583941550080,4096,2,[],[(6007, 4096), (6143, 4096), (127, 64), (103, 64), (73, 64), (31, 16), (11, 8)]), (151000457570466096724898514692945,6145,301731512952477253773689628917760,4096,2,[],[(3967, 2048), (6007, 4096), (127, 64), (103, 64), (73, 64), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d8
    · exact d27
    · exact d33
    · exact d36
    · exact d58
    · exact d59
    · exact d83
  have d85 : ∀ X, Inv P X 769 512 2 [] [(751, 512), (127, 64), (103, 64), (73, 64), (31, 16), (11, 8)] 12656659104748660630487040 6336631193129320587408905 → False := by
    refine chunk_sound C [(7418799674480212085408112068849847295,196609,14830707324640161977484392640565739520,131072,3,[],[(131071, 65536), (6007, 4096), (1487, 1024), (127, 64), (103, 64), (73, 64), (11, 8)]), (658174757484976289930844951388244335,12289,1315627262669691788325228379405025280,8192,2,[],[(8191, 4096), (6007, 4096), (2111, 2048), (127, 64), (103, 64), (73, 64), (31, 16)]), (6336631193129320587408905,3073,12656659104748660630487040,2048,2,[],[(751, 512), (127, 64), (103, 64), (73, 64), (31, 16), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d2
    · exact d7
    · exact d84
  refine chunk_sound C [(4214967115872515935972294255,1537,8417651893819763062399303680,1024,2,[],[(751, 512), (523, 512), (127, 64), (73, 64), (31, 16), (13, 8)]), (6336631193129320587408905,769,12656659104748660630487040,512,2,[],[(751, 512), (127, 64), (103, 64), (73, 64), (31, 16), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d1
  · exact d85

theorem result : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1.H1 := by
  refine ⟨255, ?_⟩
  intro R hR ho hv hw he hl47 hl37 hl43 hl61 hl6007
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
    rcases hv with rfl|rfl|rfl|rfl <;> first
      | exact h3P
      | exact fun h => (Finset.mem_union.mp h).elim (fun hd => by simp [D] at hd) (fun hr => (hR _ hr).2 (by decide))
      | exact fun h => (Finset.mem_union.mp h).elim (fun hd => by simp [D] at hd) (by assumption)
  have hmust : ∀ v ∈ MUSTL, v ∈ P := by
    intro v hv
    simp only [MUSTL, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl|rfl|rfl <;> exact Finset.mem_union_right _ (by assumption)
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
end OMA.OddH2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1.H1 := OMA.OddH2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1.result
