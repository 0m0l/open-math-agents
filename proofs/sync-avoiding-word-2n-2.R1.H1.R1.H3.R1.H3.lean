import OMAReductions.R_sync_avoiding_word_2n_2_R1_H1_R1_H3_R1
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.FinCases

/-!
# A singleton preimage in the seven-state problem

Credit: @yizhizhangxiu. This proves H3 of #356291. The span method
develops the argument of @Qwert-ly (#353551). The six-point finite
certificate is from my six-state work (#355823, H2), included below
with its full kernel proof. No result from that submission is assumed.

Every set of cost at least two contains the target and its unique
preimage under the distinguished letter. We show that whenever a map
loses one of these two points on the pair, that point has exactly two
preimages. We can then represent the pair by a single point.

The quotient uses a family of maps. If a map loses both coordinates,
we can choose which one to test. The second coordinate can carry the
other external output. If a map collapses the pair, we can choose an
external output separately for the set from which we need to escape.
This is sufficient for the cut condition of the six-point certificate.
-/

namespace SevenQuotient


abbrev State := Fin 6
abbrev Sub := Finset State
abbrev Family := Finset Sub
abbrev Letter := State → State

structure Instance (b : ℕ) where
  q : State
  m : Letter
  d : Sub → ℕ
  cap : ∀ S, d S ≤ 11
  top : d Finset.univ = 11
  zero : ∀ S, q ∉ S → d S = 0
  lower : ∀ S, q ∈ S → b < S.card → 2 ≤ d S
  mono : Monotone d
  pair : ∀ S, S.card ≤ 2 → d S ≤ 7-b
  triple : ∀ S, S.card ≤ 3 → d S ≤ 12-b
  rank : 4 ≤ (Finset.univ.image m).card
  moves : m q ≠ q
  preimage : (Finset.univ.filter fun x => m x ≠ q).card = b
  step : ∀ S, d S ≤ d (S.image m) + 1
  escape : ∀ C : Family, C.Nonempty → (∀ S ∈ C, q ∈ S) →
    ∃ S ∈ C, ∃ f : Letter, (∀ T, d T ≤ d (T.image f) + 1) ∧ S.image f ∉ C




-- Finite certificate for Instance 4, adapted from #355823 by @yizhizhangxiu.
def pack (w : ℕ) (h : ℕ → ℕ) : ℕ :=
  let v := fun j => ((h j &&& (2^w - 1)) <<< (w * j))
  v 0 ||| v 1 ||| v 2 ||| v 3 ||| v 4 ||| v 5

def coord (x t : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => pack (6^n) fun j =>
    if x == n then (if t.testBit j then 2^(6^n) - 1 else 0) else coord x t n

def full : ℕ := 2^46656 - 1

def fits (s t : ℕ) : ℕ :=
  let pick := fun i => if s.testBit i then coord i t 6 else full
  pick 0 &&& pick 1 &&& pick 2 &&& pick 3 &&& pick 4 &&& pick 5

def cache (g : ℕ → ℕ) (t : ℕ) : ℕ :=
  if t < 64 then
    (if t < 32 then (if t < 16 then (if t < 8 then (if t < 4 then (if t < 2 then (if t < 1 then g 0 else g 1) else (if t < 3 then g 2 else g 3)) else (if t < 6 then (if t < 5 then g 4 else g 5) else (if t < 7 then g 6 else g 7))) else (if t < 12 then (if t < 10 then (if t < 9 then g 8 else g 9) else (if t < 11 then g 10 else g 11)) else (if t < 14 then (if t < 13 then g 12 else g 13) else (if t < 15 then g 14 else g 15)))) else (if t < 24 then (if t < 20 then (if t < 18 then (if t < 17 then g 16 else g 17) else (if t < 19 then g 18 else g 19)) else (if t < 22 then (if t < 21 then g 20 else g 21) else (if t < 23 then g 22 else g 23))) else (if t < 28 then (if t < 26 then (if t < 25 then g 24 else g 25) else (if t < 27 then g 26 else g 27)) else (if t < 30 then (if t < 29 then g 28 else g 29) else (if t < 31 then g 30 else g 31))))) else (if t < 48 then (if t < 40 then (if t < 36 then (if t < 34 then (if t < 33 then g 32 else g 33) else (if t < 35 then g 34 else g 35)) else (if t < 38 then (if t < 37 then g 36 else g 37) else (if t < 39 then g 38 else g 39))) else (if t < 44 then (if t < 42 then (if t < 41 then g 40 else g 41) else (if t < 43 then g 42 else g 43)) else (if t < 46 then (if t < 45 then g 44 else g 45) else (if t < 47 then g 46 else g 47)))) else (if t < 56 then (if t < 52 then (if t < 50 then (if t < 49 then g 48 else g 49) else (if t < 51 then g 50 else g 51)) else (if t < 54 then (if t < 53 then g 52 else g 53) else (if t < 55 then g 54 else g 55))) else (if t < 60 then (if t < 58 then (if t < 57 then g 56 else g 57) else (if t < 59 then g 58 else g 59)) else (if t < 62 then (if t < 61 then g 60 else g 61) else (if t < 63 then g 62 else g 63)))))) else g t

def table (s t : ℕ) : ℕ := cache (fun x => cache (fits x) t) s

abbrev Lit := ℕ × ℕ
abbrev Values := List Lit
abbrev Fence := List ℕ × List ℕ

def incl (s t : ℕ) : Bool := s &&& t == s

def push (m : Letter) (s : ℕ) : ℕ :=
  let bit := fun i : State => if s.testBit i.val then 2^(m i).val else 0
  bit 0 ||| bit 1 ||| bit 2 ||| bit 3 ||| bit 4 ||| bit 5

def pull (m : Letter) (s : ℕ) : ℕ :=
  let bit := fun i : State => if s.testBit (m i).val then 2^i.val else 0
  bit 0 ||| bit 1 ||| bit 2 ||| bit 3 ||| bit 4 ||| bit 5

def lows (m : Letter) : ℕ → List ℕ → ℕ → ℕ → Values
  | 0, _, _, _ => []
  | n+1, seen, s, l =>
    if l ≤ 1 || seen.any (fun t => incl t s) then [] else
      (s,l) :: lows m n (s::seen) (push m s) (l-1)

def highs (m : Letter) : ℕ → List ℕ → ℕ → ℕ → Values
  | 0, _, _, _ => []
  | n+1, seen, t, u =>
    if 10 ≤ u || seen.any (fun s => incl t s) then [] else
      (t,u) :: highs m n (t::seen) (pull m t) (u+1)

def unionBits {α : Type} (l : List α) (g : α → ℕ) : ℕ :=
  l.foldr (fun a r => g a ||| r) 0

def ban (x y : Lit) : ℕ :=
  if x.2 ≤ y.2 then 0 else
    if incl x.1 y.1 then full else
    if y.2 + 1 < x.2 then table x.1 y.1 else 0

def trim (K : ℕ) (lo hi : Values) : ℕ :=
  K &&& (full ^^^ unionBits lo (fun x => unionBits hi (ban x)))

structure Pool where
  lo : Values
  hi : Values
  K : ℕ

def descend (m : Letter) (P : Pool) (j : ℕ) (left : Bool) : Pool :=
  let s := j%32 + 32
  let k := j/32
  if left then
    let a := lows m 6 [] s k
    ⟨a ++ P.lo,P.hi,trim P.K a P.hi⟩
  else
    let a := highs m 6 [] s (k-1)
    ⟨P.lo,a ++ P.hi,trim P.K P.lo a⟩

def large : List ℕ := [47,55,59,61,62]
def pairs : List ℕ := [33,34,36,40,48]
def triples : List ℕ := [35,37,38,41,42,44,49,50,52,56]

def initial (m : Letter) : Pool :=
  let lo := lows m 6 [] 63 11 ++ large.map (fun i => (i,2))
  let hi := highs m 6 [] 31 0 ++ pairs.flatMap (fun i => highs m 6 [] i 3) ++
    triples.flatMap (fun i => highs m 6 [] i 8)
  ⟨lo,hi,trim full lo hi⟩

def exits (c : Fence) : ℕ := unionBits c.1 fun s => unionBits c.2 (table s)

def book : List Fence := [
  ([53,54,57,58],[31,47,51,60]),
  ([53,58],[31,47,51,54,57,60]),
  ([53,57],[31,47,51,62]),
  ([53],[31,47,59,62]),
  ([53,54],[31,47,59,60]),
  ([37,38,41,42],[31,51,60]),
  ([37,42],[31,51,54,57,60]),
  ([37,41,54,58],[31,46,51,60]),
  ([37],[31,59,62]),
  ([37,38,57,58],[31,43,51,60]),
  ([37,41],[31,51,62]),
  ([37,38],[31,59,60]),
  ([41,42],[31,55,60]),
  ([42],[31,55,61]),
  ([45,46,53,54],[31,39,59,60]),
  ([45,54],[31,39,46,53,59,60]),
  ([45,53],[31,39,59,62]),
  ([45],[31,55,59,62]),
  ([45,46],[31,55,59,60]),
  ([61,62],[31,47,55,59,60]),
  ([61],[31,47,55,59,62]),
  ([33,34],[31,60]),
  ([49,50],[31,47,60]),
  ([50],[31,47,61]),
  ([41,42,49,50],[31,39,60]),
  ([33],[31,62]),
  ([41],[31,55,62]),
  ([49],[31,47,62]),
  ([57,58],[31,47,55,60]),
  ([57],[31,47,55,62]),
  ([34],[31,61]),
  ([42,45,50,53],[31,39,57,60]),
  ([42,45,57],[31,41,55,60]),
  ([58],[31,47,55,61]),
  ([34,37,57],[31,41,49,60]),
  ([34,37],[31,57,60]),
  ([42,50],[31,39,61]),
  ([42,45],[31,55,57,60]),
  ([34,61],[31,45,53,57,60]),
  ([42,61],[31,45,55,57,60]),
  ([50,53,57],[31,47,49,60]),
  ([50,53],[31,47,57,60]),
  ([50,61],[31,47,53,57,60]),
  ([58,61],[31,47,55,57,60]),
  ([34,57],[31,45,53,60]),
  ([45,62],[31,46,55,59,60]),
  ([37,54],[31,46,59,60]),
  ([37,46],[31,54,59,60]),
  ([53,62],[31,47,54,59,60]),
  ([37,38,41,42,49,50],[31,35,60]),
  ([37,38,49,50],[31,43,60]),
  ([33,50],[31,46,60]),
  ([33,42],[31,54,60]),
  ([49,58],[31,47,54,60]),
  ([33,62],[31,46,54,58,60]),
  ([33,58],[31,46,54,60]),
  ([37,57],[31,43,51,62]),
  ([37,59],[31,43,51,57,62]),
  ([37,43],[31,51,57,62]),
  ([41,42,53,54],[31,39,51,60]),
  ([33,38],[31,58,60]),
  ([41,46,49,54],[31,39,58,60]),
  ([41,49],[31,39,62]),
  ([45,46,49,54],[31,39,43,58,60]),
  ([45,46,49,50],[31,39,43,60]),
  ([41,46,53,54],[31,39,51,58,60]),
  ([37,46,49,58],[31,43,54,60]),
  ([37,49],[31,43,62]),
  ([33,46],[31,54,58,60]),
  ([45,46,49,58],[31,39,43,54,60]),
  ([45,46,49],[31,39,43,54,58,60]),
  ([41,58],[31,46,55,60]),
  ([41,53,54],[31,39,46,51,58,60]),
  ([37,57,58],[31,43,46,51,54,60]),
  ([37,46,54],[31,38,59,60]),
  ([37,62],[31,46,54,59,60]),
  ([33,46,54,58],[31,38,42,50,60]),
  ([45,46,57,58],[31,43,55,60]),
  ([41,62],[31,46,55,58,60]),
  ([33,54],[31,46,58,60]),
  ([41,46],[31,55,58,60]),
  ([49,54],[31,47,58,60]),
  ([41,53,54,58],[31,39,46,51,60]),
  ([37,54,57,58],[31,43,46,51,60]),
  ([49,62],[31,47,54,58,60]),
  ([57,62],[31,47,55,58,60]),
  ([41,53],[31,39,51,62]),
  ([45,49],[31,39,43,62]),
  ([37,46,57,58],[31,43,51,54,60]),
  ([45,57],[31,43,55,62])]

def fence (i : ℕ) := book[i]?.getD ([32],[31])

-- A node takes 24 bits. A token below 128 ends a path, otherwise
-- the next 15 bits specify how many nodes belong to the left child.
def inspect (m : Letter) : ℕ → Pool → ℕ → Bool
  | 0, _, _ => false
  | n+1, P, w =>
    let tag := w % 512
    if tag < 128 then
      if tag == 0 then P.K == 0 else P.K &&& exits (fence (tag-1)) == 0
    else
      inspect m n (descend m P (tag-128) true) (w >>> 24) &&
      inspect m n (descend m P (tag-128) false) (w >>> (24*(1+((w >>> 9) % 32768))))

def walk (m : Letter) : List ℕ → Pool
  | [] => initial m
  | a::p => descend m (walk m p) (a/2) (a%2 == 0)

def test (m : Letter) (p : List ℕ) (w : ℕ) := inspect m 52 (walk m p) w

def rep0 : Letter := ![5,5,0,0,1,2]
def rep1 : Letter := ![5,5,0,0,1,4]
def rep2 : Letter := ![5,5,0,0,2,1]
def rep3 : Letter := ![5,5,0,0,2,3]
def rep4 : Letter := ![5,5,0,0,2,4]
def rep5 : Letter := ![5,5,0,0,4,1]
def rep6 : Letter := ![5,5,0,0,4,2]
def rep7 : Letter := ![5,5,0,1,2,0]
def rep8 : Letter := ![5,5,0,1,2,1]
def rep9 : Letter := ![5,5,0,1,2,2]
def rep10 : Letter := ![5,5,0,1,2,3]
def rep11 : Letter := ![5,5,0,1,2,4]
def rep12 : Letter := ![5,5,0,1,4,0]
def rep13 : Letter := ![5,5,0,1,4,2]
def rep14 : Letter := ![5,5,0,1,4,4]
def rep15 : Letter := ![5,5,0,2,2,1]
def rep16 : Letter := ![5,5,0,2,2,3]
def rep17 : Letter := ![5,5,0,2,3,0]
def rep18 : Letter := ![5,5,0,2,3,1]
def rep19 : Letter := ![5,5,0,2,3,2]
def rep20 : Letter := ![5,5,0,2,3,3]
def rep21 : Letter := ![5,5,0,2,3,4]
def rep22 : Letter := ![5,5,0,2,4,0]
def rep23 : Letter := ![5,5,0,2,4,1]
def rep24 : Letter := ![5,5,0,2,4,2]
def rep25 : Letter := ![5,5,0,2,4,3]
def rep26 : Letter := ![5,5,0,2,4,4]
def rep27 : Letter := ![5,5,0,3,3,1]
def rep28 : Letter := ![5,5,0,3,3,2]
def rep29 : Letter := ![5,5,0,3,3,4]
def rep30 : Letter := ![5,5,0,3,4,0]
def rep31 : Letter := ![5,5,0,3,4,1]
def rep32 : Letter := ![5,5,0,3,4,2]
def rep33 : Letter := ![5,5,0,3,4,3]
def rep34 : Letter := ![5,5,0,4,3,0]
def rep35 : Letter := ![5,5,0,4,3,1]
def rep36 : Letter := ![5,5,0,4,3,2]
def rep37 : Letter := ![5,5,0,4,3,3]
def rep38 : Letter := ![5,5,2,2,3,0]
def rep39 : Letter := ![5,5,2,2,3,4]
def rep40 : Letter := ![5,5,2,2,4,0]
def rep41 : Letter := ![5,5,2,2,4,3]
def rep42 : Letter := ![5,5,2,3,4,0]
def rep43 : Letter := ![5,5,2,3,4,2]
def rep44 : Letter := ![5,5,2,4,3,0]
def rep45 : Letter := ![5,5,2,4,3,2]
def rep46 : Letter := ![5,5,2,4,3,3]
def rep47 : Letter := ![5,5,3,2,2,0]
def rep48 : Letter := ![5,5,3,2,2,4]
def rep49 : Letter := ![5,5,3,4,2,0]
def rep50 : Letter := ![5,5,3,4,2,2]

private lemma read_pack (w : ℕ) (h : ℕ → ℕ) (j r : ℕ) (hj : j < 6) (hr : r < w) :
    (pack w h).testBit (r + w*j) = (h j).testBit r := by
  let v := fun i => ((h i &&& (2^w - 1)) <<< (w*i))
  have diag : (v j).testBit (r+w*j) = (h j).testBit r := by
    simp [v, hr]
  have other (i : ℕ) (hi : i ≠ j) : (v i).testBit (r+w*j) = false := by
    simp only [v, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
    rcases lt_or_gt_of_ne hi with lt | gt
    · have hw := Nat.mul_le_mul_left w (show i+1 ≤ j from lt)
      rw [Nat.mul_succ] at hw
      rw [decide_eq_false (by omega : ¬ r+w*j-w*i < w)]
      simp
    · have hw := Nat.mul_le_mul_left w (show j+1 ≤ i from gt)
      rw [Nat.mul_succ] at hw
      rw [decide_eq_false (by omega : ¬ r+w*j ≥ w*i)]
      simp
  change (v 0 ||| v 1 ||| v 2 ||| v 3 ||| v 4 ||| v 5).testBit _ = _
  have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (disch := decide) only [Nat.testBit_or, diag, other, Bool.false_or, Bool.or_false]

def code (g : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => code g n + 6^n * g n

private lemma code_lt (g : ℕ → ℕ) (hg : ∀ i, g i < 6) (n : ℕ) : code g n < 6^n := by
  induction n with
  | zero => simp [code]
  | succ n ih =>
    have h := Nat.mul_le_mul_left (6^n) (show g n ≤ 5 by have := hg n; omega)
    rw [code, pow_succ]
    omega

private lemma read_coord (g : ℕ → ℕ) (hg : ∀ i, g i < 6) (x t n : ℕ) (hx : x < n) :
    (coord x t n).testBit (code g n) = t.testBit (g x) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [coord, code, read_pack _ _ _ _ (hg n) (code_lt g hg n)]
    by_cases eq : x = n
    · subst x
      simp only [beq_self_eq_true, if_true]
      cases h : t.testBit (g n) <;> simp [code_lt g hg n]
    · simp only [beq_iff_eq, eq, if_false]
      exact ih (by omega)

def wordSet (t : ℕ) : Finset (Fin 6) := Finset.univ.filter fun p => t.testBit p.val

def cell (e : Equiv.Perm State) (s : ℕ) : Sub := (wordSet s).map e.toEmbedding

private lemma read_fits (g : ℕ → ℕ) (hg : ∀ i, g i < 6) (s t : ℕ) :
    (fits s t).testBit (code g 6) = true ↔
      ∀ i ∈ wordSet s, t.testBit (g i.val) = true := by
  have hf : full.testBit (code g 6) = true := by
    unfold full
    rw [show 46656 = 6^6 by decide, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (code_lt g hg 6)
  have pick (i : ℕ) (hi : i < 6) :
      (if s.testBit i then coord i t 6 else full).testBit (code g 6) = true ↔
      (s.testBit i = true → t.testBit (g i) = true) := by
    cases e : s.testBit i <;> simp [hf, read_coord g hg i t 6 hi]
  simp only [fits, Nat.testBit_and, Bool.and_eq_true, pick 0 (by decide), pick 1 (by decide),
    pick 2 (by decide), pick 3 (by decide), pick 4 (by decide), pick 5 (by decide)]
  constructor
  · rintro ⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩ i hi
    fin_cases i <;> simp [wordSet] at hi ⊢
    · exact h0 (by simpa using hi)
    · exact h1 hi
    · exact h2 hi
    · exact h3 hi
    · exact h4 hi
    · exact h5 hi
  · intro h
    exact ⟨⟨⟨⟨⟨fun h0 => h 0 (by simp [wordSet,h0]),fun h1 => h 1 (by simp [wordSet,h1])⟩,
      fun h2 => h 2 (by simp [wordSet,h2])⟩,fun h3 => h 3 (by simp [wordSet,h3])⟩,
      fun h4 => h 4 (by simp [wordSet,h4])⟩,fun h5 => h 5 (by simp [wordSet,h5])⟩

def translated (e : Equiv.Perm State) (f : State → State) (i : ℕ) : ℕ :=
  (e.symm (f (e (Fin.ofNat 6 i)))).val

private lemma trans_lt (e : Equiv.Perm State) (f : State → State) (i : ℕ) :
    translated e f i < 6 := Fin.isLt _

def key (e : Equiv.Perm State) (f : State → State) := code (translated e f) 6

private lemma fits_iff (e : Equiv.Perm State) (f : State → State) (s t : ℕ) :
    (fits s t).testBit (key e f) = true ↔
      (cell e s).image f ⊆ (wordSet t).map e.toEmbedding := by
  rw [key, read_fits _ (trans_lt e f)]
  have mem (i : State) : f (e i) ∈ (wordSet t).map e.toEmbedding ↔
      t.testBit (translated e f i.val) = true := by
    rw [← Finset.mem_map' e.symm.toEmbedding]
    simp [wordSet, translated]
  constructor
  · intro h y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
    exact (mem i).2 (h i hi)
  · intro h i hi
    exact (mem i).1 (h (Finset.mem_image.mpr
      ⟨e i, Finset.mem_map.mpr ⟨i,hi,rfl⟩,rfl⟩))

private lemma full_ok (e : Equiv.Perm State) (f : Letter) :
    full.testBit (key e f) = true := by
  unfold full key
  rw [Nat.testBit_two_pow_sub_one]
  exact decide_eq_true (code_lt _ (trans_lt e f) 6)

private lemma incl_ok {s t : ℕ} (h : incl s t) : wordSet s ⊆ wordSet t := by
  intro i hi
  have a := (Finset.mem_filter.mp hi).2
  have c : s &&& t = s := beq_iff_eq.mp h
  have h' := congrArg (fun x : ℕ => x.testBit i.val) c
  simp only [Nat.testBit_and,a,Bool.true_and] at h'
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h'⟩

private lemma union_ok {α : Type} (l : List α) (f : α → ℕ) (j : ℕ) :
    (unionBits l f).testBit j = true ↔ ∃ x ∈ l, (f x).testBit j = true := by
  unfold unionBits
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true, ih]
    simp only [List.mem_cons]
    grind

set_option maxHeartbeats 2500000 in
private lemma cached (g : ℕ → ℕ) (t : ℕ) : cache g t = g t := by
  by_cases h : t < 64
  · suffices hh : ∀ i : Fin 64, cache g i.val = g i.val from hh ⟨t,h⟩
    intro i
    fin_cases i <;> rfl
  · simp [cache,h]

private lemma table_eq (s t : ℕ) : table s t = fits s t := by
  rw [table,cached,cached]

private lemma push_image (m : Letter) (s : ℕ) :
    (wordSet s).image m ⊆ wordSet (push m s) := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hr
  have b := (Finset.mem_filter.mp hi).2
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  simp only [push,Nat.testBit_or,Bool.or_eq_true]
  have goal : (if s.testBit i.val then 2^(m i).val else 0 : ℕ).testBit (m i).val = true := by
    simp [b]
  fin_cases i
  · exact .inl (.inl (.inl (.inl (.inl goal))))
  · exact .inl (.inl (.inl (.inl (.inr goal))))
  · exact .inl (.inl (.inl (.inr goal)))
  · exact .inl (.inl (.inr goal))
  · exact .inl (.inr goal)
  · exact .inr goal

private lemma pull_image (m : Letter) (s : ℕ) :
    (wordSet (pull m s)).image m ⊆ wordSet s := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hr
  have b := (Finset.mem_filter.mp hi).2
  have aux (a : State) (h : (if s.testBit (m a).val then 2^a.val else 0 : ℕ).testBit i.val = true) :
      m i ∈ wordSet s := by
    split at h
    next g =>
      rw [Nat.testBit_two_pow,decide_eq_true_eq] at h
      have e : a = i := Fin.ext h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e ▸ g⟩
    next => simp at h
  simp only [pull,Nat.testBit_or,Bool.or_eq_true] at b
  rcases b with ((((h|h)|h)|h)|h)|h
  · exact aux 0 h
  · exact aux 1 h
  · exact aux 2 h
  · exact aux 3 h
  · exact aux 4 h
  · exact aux 5 h

variable {b : ℕ}

structure Frame (b : ℕ) (m : Letter) where
  x : Instance b
  e : Equiv.Perm State
  q : e 5 = x.q
  move : ∀ i, e (m i) = x.m (e i)

variable {m : Letter}

def time (c : Frame b m) (s : ℕ) := c.x.d (cell c.e s)

private lemma jump (c : Frame b m) (s t : ℕ)
    (h : (wordSet s).image m ⊆ wordSet t) : time c s ≤ time c t + 1 := by
  have hh : (cell c.e s).image c.x.m ⊆ cell c.e t := by
    intro y hy
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hu
    exact Finset.mem_map.mpr ⟨m i,h (Finset.mem_image_of_mem m hi),c.move i⟩
  exact (c.x.step _).trans (Nat.add_le_add_right (c.x.mono hh) 1)

def Low (c : Frame b m) (L : Values) := ∀ x ∈ L, x.2 ≤ time c x.1
def High (c : Frame b m) (L : Values) := ∀ x ∈ L, time c x.1 ≤ x.2
def Adequate (c : Frame b m) (K : ℕ) :=
  ∀ f : Letter, (∀ S, c.x.d S ≤ c.x.d (S.image f) + 1) → K.testBit (key c.e f) = true

structure Valid (c : Frame b m) (P : Pool) : Prop where
  lo : Low c P.lo
  hi : High c P.hi
  kept : Adequate c P.K

private lemma lows_ok (c : Frame b m) (n : ℕ) (seen : List ℕ) (s k : ℕ)
    (hk : k ≤ time c s) : Low c (lows m n seen s k) := by
  induction n generalizing seen s k with
  | zero => simp [Low,lows]
  | succ n ih =>
    rw [lows]
    split
    · simp [Low]
    intro x hx
    rcases List.mem_cons.mp hx with rfl|h
    · exact hk
    have hh := jump c _ _ (push_image m s)
    exact ih _ _ _ (by omega) x h

private lemma highs_ok (c : Frame b m) (n : ℕ) (seen : List ℕ) (s k : ℕ)
    (hk : time c s ≤ k) : High c (highs m n seen s k) := by
  induction n generalizing seen s k with
  | zero => simp [High,highs]
  | succ n ih =>
    rw [highs]
    split
    · simp [High]
    intro x hx
    rcases List.mem_cons.mp hx with rfl|h
    · exact hk
    have hh := jump c _ _ (pull_image m s)
    exact ih _ _ _ (by omega) x h

private lemma ban_sound (c : Frame b m) (x y : Lit)
    (hl : x.2 ≤ time c x.1) (hh : time c y.1 ≤ y.2) (f : Letter)
    (hf : ∀ S, c.x.d S ≤ c.x.d (S.image f) + 1) :
    (ban x y).testBit (key c.e f) = false := by
  unfold ban
  split
  · simp
  next bad =>
    split
    next sub =>
      have le : time c x.1 ≤ time c y.1 := c.x.mono (Finset.map_subset_map.mpr (incl_ok sub))
      exact (bad (hl.trans (le.trans hh))).elim
    split
    next lt =>
      apply Bool.eq_false_iff.mpr
      intro h
      rw [table_eq] at h
      have sub : (cell c.e x.1).image f ⊆ cell c.e y.1 := (fits_iff c.e f _ _).1 h
      have le : time c x.1 ≤ time c y.1 + 1 :=
        (hf _).trans (Nat.add_le_add_right (c.x.mono sub) _)
      omega
    · simp

private lemma trim_ok {c : Frame b m} {K : ℕ} {lo hi : Values}
    (hk : Adequate c K) (hl : Low c lo) (hh : High c hi) : Adequate c (trim K lo hi) := by
  intro f hf
  have ok : (unionBits lo (fun x => unionBits hi (ban x))).testBit (key c.e f) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨x,hx,h⟩ := (union_ok _ _ _).1 h
    obtain ⟨y,hy,h⟩ := (union_ok _ _ _).1 h
    rw [ban_sound c x y (hl _ hx) (hh _ hy) f hf] at h
    contradiction
  rw [trim,Nat.testBit_and,Nat.testBit_xor,full_ok,hk f hf,ok]
  rfl

private lemma low_cat {c : Frame b m} {l r : Values} (h : Low c l) (k : Low c r) :
    Low c (l++r) := fun x hx => (List.mem_append.mp hx).elim (h x) (k x)

private lemma high_cat {c : Frame b m} {l r : Values} (h : High c l) (k : High c r) :
    High c (l++r) := fun x hx => (List.mem_append.mp hx).elim (h x) (k x)

private lemma fork {c : Frame b m} {P : Pool} (h : Valid c P) (j : ℕ) :
    Valid c (descend m P j true) ∨ Valid c (descend m P j false) := by
  by_cases l : j/32 ≤ time c (j%32+32)
  · have hl := lows_ok c 6 [] _ _ l
    exact .inl ⟨low_cat hl h.lo,h.hi,trim_ok h.kept hl h.hi⟩
  · have hh := highs_ok c 6 [] (j%32+32) (j/32-1) (by omega)
    exact .inr ⟨h.lo,high_cat hh h.hi,trim_ok h.kept h.lo hh⟩

private lemma initial_ok (c : Frame 4 m) : Valid c (initial m) := by
  have huniv : cell c.e 63 = Finset.univ := by
    rw [cell,show wordSet 63 = Finset.univ by decide +kernel]
    ext x
    simp
  have hu : 11 ≤ time c 63 := by rw [time,huniv,c.x.top]
  have hz : time c 31 ≤ 0 := by
    rw [time,c.x.zero]
    rw [← c.q,cell]
    change c.e.toEmbedding 5 ∉ _
    rw [Finset.mem_map']
    decide +kernel
  have lh : Low c (large.map fun i => (i,2)) := by
    have value : large.all (fun s =>
        decide ((5 : State) ∈ wordSet s ∧ 4 < (wordSet s).card)) = true := by decide +kernel
    intro x hx
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hx
    obtain ⟨hq,hc⟩ := of_decide_eq_true (List.all_eq_true.mp value _ hs)
    apply c.x.lower
    · exact Finset.mem_map.mpr ⟨5,hq,c.q⟩
    · simpa [cell] using hc
  have ph : High c (pairs.flatMap fun i => highs m 6 [] i (7-4)) := by
    have value : pairs.all (fun i => decide ((wordSet i).card ≤ 2)) = true := by decide +kernel
    intro x hx
    obtain ⟨s,hs,h⟩ := List.mem_flatMap.mp hx
    have l : (wordSet s).card ≤ 2 := of_decide_eq_true (List.all_eq_true.mp value s hs)
    exact highs_ok c 6 [] s _ (c.x.pair _ (by simpa [cell] using l)) x h
  have th : High c (triples.flatMap fun i => highs m 6 [] i (12-4)) := by
    have value : triples.all (fun i => decide ((wordSet i).card ≤ 3)) = true := by decide +kernel
    intro x hx
    obtain ⟨s,hs,h⟩ := List.mem_flatMap.mp hx
    have l : (wordSet s).card ≤ 3 := of_decide_eq_true (List.all_eq_true.mp value s hs)
    exact highs_ok c 6 [] s _ (c.x.triple _ (by simpa [cell] using l)) x h
  have hl := low_cat (lows_ok c 6 [] _ _ hu) lh
  have hh := high_cat (high_cat (highs_ok c 6 [] _ _ hz) ph) th
  exact ⟨hl,hh,trim_ok (fun f _ => full_ok c.e f) hl hh⟩

def sound (r : Fence) : Bool :=
  (!r.1.isEmpty) && (r.1.all (fun s => s.testBit 5)) &&
  (List.range 64).all fun i => r.1.any (fun s => incl s i) || r.2.any (incl i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private lemma sound_book : book.all sound = true := by decide +kernel

private lemma sound_fence (i : ℕ) : sound (fence i) = true := by
  unfold fence
  cases he : book[i]? with
  | none => decide +kernel
  | some r => exact List.all_eq_true.mp sound_book r (List.mem_of_getElem? he)

set_option maxHeartbeats 3000000 in
private lemma represented (e : Equiv.Perm State) (S : Sub) :
    ∃ i < 64, cell e i = S := by
  have all : ∀ T : Sub, ∃ j : Fin 64, wordSet j.val = T := by decide +kernel
  obtain ⟨i,hi⟩ := all (S.map e.symm.toEmbedding)
  refine ⟨i.val,i.isLt,?_⟩
  rw [cell,hi]
  ext x
  simp

private lemma escape_bit (c : Frame b m) (r : Fence) (hr : sound r = true)
    (K : ℕ) (hk : Adequate c K) : K &&& exits r ≠ 0 := by
  rw [sound,Bool.and_eq_true,Bool.and_eq_true] at hr
  obtain ⟨⟨ne,focus⟩,cover⟩ := hr
  let C : Family := Finset.univ.filter (fun S : Sub => ∃ i ∈ r.1, cell c.e i ⊆ S)
  have hc : C.Nonempty := by
    have ex : ∃ i, i ∈ r.1 := by
      cases h : r.1 with
      | nil => simp [h] at ne
      | cons a as => exact ⟨a,by simp⟩
    obtain ⟨i,hi⟩ := ex
    exact ⟨cell c.e i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,hi,Finset.Subset.refl _⟩⟩
  have through (S : Sub) (h : S ∈ C) : c.x.q ∈ S := by
    obtain ⟨i,hi,sub⟩ := (Finset.mem_filter.mp h).2
    exact sub (Finset.mem_map.mpr
      ⟨5,Finset.mem_filter.mpr ⟨Finset.mem_univ _,List.all_eq_true.mp focus i hi⟩,c.q⟩)
  obtain ⟨S,hS,f,hf,out⟩ := c.x.escape C hc through
  obtain ⟨s,hs,ss⟩ := (Finset.mem_filter.mp hS).2
  obtain ⟨i,li,eq⟩ := represented c.e (S.image f)
  have dich := List.all_eq_true.mp cover i (List.mem_range.mpr li)
  rw [Bool.or_eq_true] at dich
  rcases dich with hit|hit
  · obtain ⟨j,hj,sub⟩ := List.any_eq_true.mp hit
    apply False.elim
    apply out
    rw [← eq]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,j,hj,
      Finset.map_subset_map.mpr (incl_ok sub)⟩
  obtain ⟨t,ht,sub⟩ := List.any_eq_true.mp hit
  have imp : (cell c.e s).image f ⊆ cell c.e t := by
    apply Finset.Subset.trans (Finset.image_mono f ss)
    rw [← eq]
    exact Finset.map_subset_map.mpr (incl_ok sub)
  have bit : (exits r).testBit (key c.e f) = true := by
    apply (union_ok _ _ _).2
    refine ⟨s,hs,(union_ok _ _ _).2 ⟨t,ht,?_⟩⟩
    rw [table_eq]
    exact (fits_iff c.e f s t).2 imp
  intro hzero
  have h := congrArg (fun a : ℕ => a.testBit (key c.e f)) hzero
  simp only [Nat.testBit_and,hk f hf,bit,Nat.zero_testBit] at h
  contradiction

private lemma inspect_ok (c : Frame b m) (n : ℕ) (P : Pool) (w : ℕ)
    (h : Valid c P) : inspect m n P w = false := by
  induction n generalizing P w with
  | zero => rfl
  | succ n ih =>
    rw [inspect]
    split
    · split
      · apply beq_eq_false_iff_ne.mpr
        intro e
        have hit := h.kept _ c.x.step
        rw [e,Nat.zero_testBit] at hit
        contradiction
      · exact beq_eq_false_iff_ne.mpr (escape_bit c _ (sound_fence _) _ h.kept)
    · rcases fork h (w%512-128) with ht|hf
      · rw [ih _ _ ht,Bool.false_and]
      · rw [ih _ _ hf,Bool.and_false]

def Ruled (m : Letter) (p : List ℕ) : Prop :=
  ∀ c : Frame 4 m, Valid c (walk m p) → False

private lemma done {p : List ℕ} (w : ℕ) (h : test m p w = true) : Ruled m p := by
  intro c hv
  rw [test,inspect_ok c _ _ _ hv] at h
  contradiction

private lemma branch {p : List ℕ} (j : ℕ)
    (l : Ruled m ((j*2)::p)) (r : Ruled m ((j*2+1)::p)) : Ruled m p := by
  intro c h
  rcases fork h j with ht|hf
  · apply l c
    rw [walk,show (j*2)/2 = j by omega,show ((j*2)%2 == 0) = true by simp]
    exact ht
  · apply r c
    rw [walk,show (j*2+1)/2 = j by omega,show ((j*2+1)%2 == 0) = false by simp]
    exact hf

-- Sort the states into the preimage of the target, the other
-- non-target states, and finally the target itself.
private lemma arrange (x : Instance 4) :
    ∃ e : Equiv.Perm State, e 5 = x.q ∧
      ∀ i : State, x.m (e i) ≠ x.q ↔ 6-4 ≤ i.val := by
  let v : State → ℕ := fun i => if i = x.q then 2 else if x.m i = x.q then 0 else 1
  let e := Tuple.sort v
  have last : e 5 = x.q := by
    have le : v (e (e.symm x.q)) ≤ v (e 5) :=
      Tuple.monotone_sort v (show e.symm x.q ≤ 5 by omega)
    rw [e.apply_symm_apply] at le
    by_contra ne
    simp [v,ne] at le
    split at le <;> omega
  let B := Finset.univ.filter (fun i : State => x.m (e i) ≠ x.q)
  have large : B.card = 4 := by
    have move : B.map e.toEmbedding = Finset.univ.filter (fun i => x.m i ≠ x.q) := by
      ext i
      simp [B]
    rw [← Finset.card_map (f := e.toEmbedding), move, x.preimage]
  have upwards : ∀ i j : State, i ≤ j → i ∈ B → j ∈ B := by
    intro i j le hi
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    intro bad
    have good := (Finset.mem_filter.mp hi).2
    have ne : e j ≠ x.q := by intro h; rw [h] at bad; exact x.moves bad
    have ord : v (e i) ≤ v (e j) := Tuple.monotone_sort v le
    simp only [v,good,ne,bad,if_true,if_false] at ord
    split at ord <;> omega
  have count : ∀ A : Sub, A.card = 4 → (∀ i j : State, i ≤ j → i ∈ A → j ∈ A) →
      ∀ i : State, i ∈ A ↔ 6-4 ≤ i.val := by decide +kernel
  exact ⟨e,last,fun i => by simpa [B] using count B large upwards i⟩

private lemma rank_change (e : Equiv.Perm State) (m : Letter) :
    (Finset.univ.image (fun i => e.symm (m (e i)))).card = (Finset.univ.image m).card := by
  have hh : Finset.univ.image (fun i => e.symm (m (e i))) =
      (Finset.univ.image m).map e.symm.toEmbedding := by
    ext y
    constructor
    · intro hy
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_map.mpr ⟨m (e i),Finset.mem_image_of_mem m (Finset.mem_univ _),rfl⟩
    · intro hy
      obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hy
      obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_image.mpr ⟨e.symm u,Finset.mem_univ _,by simp⟩
  rw [hh,Finset.card_map]

-- Simultaneous relabeling of inputs and outputs. For each tuple,
-- ten bits select a permutation and a representative. The table is
-- certified by the equations in orbit_check.
def reps : List Letter := [rep0,rep1,rep2,rep3,rep4,rep5,rep6,rep7,rep8,rep9,rep10,rep11,rep12,rep13,rep14,rep15,rep16,rep17,rep18,rep19,rep20,rep21,rep22,rep23,rep24,rep25,rep26,rep27,rep28,rep29,rep30,rep31,rep32,rep33,rep34,rep35,rep36,rep37,rep38,rep39,rep40,rep41,rep42,rep43,rep44,rep45,rep46,rep47,rep48,rep49,rep50]
def rotations : List Letter := [![0,1,2,3,4,5],
  ![0,1,2,4,3,5],
  ![0,1,3,2,4,5],
  ![0,1,3,4,2,5],
  ![0,1,4,2,3,5],
  ![0,1,4,3,2,5],
  ![1,0,2,3,4,5],
  ![1,0,2,4,3,5],
  ![1,0,3,2,4,5],
  ![1,0,3,4,2,5],
  ![1,0,4,2,3,5],
  ![1,0,4,3,2,5]]

def representative (i : ℕ) : Letter := reps[i%64]?.getD rep0
def rotation (i : ℕ) : Letter := rotations[i/64]?.getD id

private lemma rep_mem (i : ℕ) : representative i ∈ reps := by
  unfold representative
  cases h : reps[i%64]? with
  | none => exact List.mem_cons_self
  | some m => exact List.mem_of_getElem? h

private lemma rot_ok (i : ℕ) : rotation i 5 = 5 ∧ Function.Injective (rotation i) := by
  have check : rotations.all (fun p => decide (p 5 = 5 ∧
      ∀ x y : State, p x = p y → x = y)) = true := by decide +kernel
  unfold rotation
  cases h : rotations[i/64]? with
  | none => exact ⟨rfl,Function.injective_id⟩
  | some p =>
    have k : p 5 = 5 ∧ ∀ x y : State, p x = p y → x = y :=
      of_decide_eq_true (List.all_eq_true.mp check p (List.mem_of_getElem? h))
    exact ⟨k.1,fun {x y} => k.2 x y⟩

def tuple (u0 u1 u2 u3 : Fin 5) : Letter := ![5,5,u0.castSucc,u1.castSucc,u2.castSucc,u3.castSucc]

def indexOfTuple (u0 u1 u2 u3 : Fin 5) : ℕ :=
  (0x4ade1184004b4006681a0021a9840003800268e123800000001b9e519400000e96741d5c8b009d9505654942598120b350d03648b210004c800750543b8a71a5d9164000c00074050996158758402ce52549d62c04002d3b6000a2698b72a0a1a8da4ea4a71c31280090ec6002c0b24cab36800040054d58424004615c4810d419134911c728435264a535814000030d4650000000005a5dd17400000ab6842149d6e0a5990665c8622081a0d370982808d218000002e694250000000000000b2000006501494c0096000824d3000d8224004c0f219dd5154ad000007685a1c000001900422484e1c60c0a290932718a00ed0b52d9a128ba6800b840013a95b969d7104bb0c0091800902ca324cd70480541545650b4111a001614380045565475cb1114a9264d8004150c00318c00000059c007705c4a4a90ada0080004b800660189761988586034dd264a1634065c0f00b5a4090e7000006701c1c8000019304e558425a80e0a354903688a20c000c80074c532b800001d81600000000000008961400000024a52500062400a42d5b6a83a2a99b76a17184da52a500000126c49100000241b2ccb339c0001105555a429034655d485cd11914494007240052e4b53980101443100030400002e6ba00016ea88a1aa6781fa9aac6a19605c0085a1e0020c36c9727d8c016ef9bdac68823998009a00006df18bda664412944009580081cd223cd722082abdb1799d114a2c899e8758577bdaf0000003e22844000000828c9226d8700800b46d600287a5800a7800a3291a8800000480000000000002c7322cc0000043d5255d084091756d1f730454492346dc71094891e4c00000508c231400000005996876c004a0a80a99f079264b02865c1696e1787d85030002589e230005bcef0b1a3088e6000e866c001c4af099920465283e5780a0834400358870012f0c466748512b0a61a1d71586f0bc0063c0088e1286d8201ca22440062000a3ed2b5e82a2297b6e9f7144ca4aa3a6dc211ec290a4500000b20c733000000005455641c00458004790c00111488007200051e4853000000000000000000 >>> (10*(u0.val*1+u1.val*5+u2.val*25+u3.val*125))) % 1024

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma orbit_check : ∀ u0 u1 u2 u3 : Fin 5,
    4 ≤ (Finset.univ.image (tuple u0 u1 u2 u3)).card →
    let j := indexOfTuple u0 u1 u2 u3
    ∀ i : State, tuple u0 u1 u2 u3 (rotation j i) = rotation j (representative j i) := by
  decide +kernel

private lemma normalize (x : Instance 4) : ∃ m ∈ reps, Nonempty (Frame 4 m) := by
  obtain ⟨e,eq,arr⟩ := arrange x
  let g := fun i => e.symm (x.m (e i))
  have nz (i : State) : g i ≠ 5 ↔ 2 ≤ i.val := by
    change e.symm (x.m (e i)) ≠ 5 ↔ _
    rw [Ne,Equiv.symm_apply_eq,eq]
    exact arr i
  let t : State → Fin 5 := fun i => ⟨(g i).val%5,by omega⟩
  have left (i : State) (hi : i.val < 2) : g i = 5 := by
    by_contra ne
    exact Nat.not_le_of_gt hi ((nz i).1 ne)
  have right (i : State) (hi : 2 ≤ i.val) : g i = (t i).castSucc := by
    have u := (nz i).2 hi
    apply Fin.ext
    change (g i).val = (g i).val % 5
    have less : ∀ a : State, a ≠ 5 → a.val < 5 := by decide
    exact (Nat.mod_eq_of_lt (less _ u)).symm
  have gt : g = tuple (t 2) (t 3) (t 4) (t 5) := by
    funext i
    fin_cases i
    · exact left 0 (by decide)
    · exact left 1 (by decide)
    · exact right 2 (by decide)
    · exact right 3 (by decide)
    · exact right 4 (by decide)
    · exact right 5 (by decide)
  have rk : 4 ≤ (Finset.univ.image g).card := by
    rw [show g = (fun i => e.symm (x.m (e i))) from rfl,rank_change]
    exact x.rank
  rw [gt] at rk
  let j := indexOfTuple (t 2) (t 3) (t 4) (t 5)
  have ho : ∀ i : State, g (rotation j i) = rotation j (representative j i) := by
    rw [gt]
    exact orbit_check (t 2) (t 3) (t 4) (t 5) rk
  let p := Equiv.ofBijective (rotation j)
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨(rot_ok j).2,rfl⟩)
  refine ⟨representative j,rep_mem j,⟨x,p.trans e,?_,?_⟩⟩
  · change e (rotation j 5) = x.q
    rw [(rot_ok j).1,eq]
  intro i
  change e (rotation j (representative j i)) = x.m (e (rotation j i))
  rw [← ho]
  exact e.apply_symm_apply _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf0_0 : Ruled rep0 [] :=
  done 0x0 (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled0 : Ruled rep0 [] :=
  leaf0_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf1_0 : Ruled rep1 [] :=
  done 0x0 (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled1 : Ruled rep1 [] :=
  leaf1_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf2_0 : Ruled rep2 [] :=
  done 0x0 (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled2 : Ruled rep2 [] :=
  leaf2_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf3_0 : Ruled rep3 [] :=
  done 0x0 (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled3 : Ruled rep3 [] :=
  leaf3_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf4_0 : Ruled rep4 [] :=
  done 0x400000500000100039b0007b600000400000300000100039e0007b9000002000001000399000001000396000bbe0017bb (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled4 : Ruled rep4 [] :=
  leaf4_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf5_0 : Ruled rep5 [] :=
  done 0x0 (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled5 : Ruled rep5 [] :=
  leaf5_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf6_0 : Ruled rep6 [] :=
  done 0x400000900000b00000600034e00076900000900000900036b00000c00000600034b000766000f6e001baf00000500000100000600036f00079b00000900000800000600032e00074900000900000600034b00000c00000600032b000746000f4e001b8f0027b600000400000900000a00000600034b00076600000900000900036e00000b00000600034e000769000f6b001baf00000300000100000600036f00079e00000900000a00000600032b00074600000900000600034e00000b00000600032e000749000f4b001b8f0027b900000200000100000600036f00079900000100000600036f000796000007000006000399000006000396000b8f00000900000a00000600034b00076600000900000800000600034e000769000007000006000399000006000396000b6e00176b0023af0043be008bbb (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled6 : Ruled rep6 [] :=
  leaf6_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf7_0 : Ruled rep7 [] :=
  done 0x0 (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled7 : Ruled rep7 [] :=
  leaf7_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf8_0 : Ruled rep8 [] :=
  done 0x0 (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled8 : Ruled rep8 [] :=
  leaf8_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf9_0 : Ruled rep9 [] :=
  done 0x0 (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled9 : Ruled rep9 [] :=
  leaf9_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf10_0 : Ruled rep10 [] :=
  done 0xe00000d000006000347000769000006000367 (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled10 : Ruled rep10 [] :=
  leaf10_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf11_0 : Ruled rep11 [] :=
  done 0x400000100039b00000500000100037a000001000379000b96 (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled11 : Ruled rep11 [] :=
  leaf11_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf12_0 : Ruled rep12 [] :=
  done 0x0 (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled12 : Ruled rep12 [] :=
  leaf12_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf13_0 : Ruled rep13 [] :=
  done 0x400000100000600034f00079b00000500000100000600034f00077a00000100000600034f00077900000c00000600037b00076f001b9600000900000c00000600030b00072600000600032b000f8f (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled13 : Ruled rep13 [] :=
  leaf13_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf14_0 : Ruled rep14 [] :=
  done 0x0 (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled14 : Ruled rep14 [] :=
  leaf14_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf15_0 : Ruled rep15 [] :=
  done 0x0 (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled15 : Ruled rep15 [] :=
  leaf15_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf16_0 : Ruled rep16 [] :=
  done 0x1200001300000f0003970007ae00001200001100000f00039e0007b500001000000f00039500000f00038e000bbe0017b7 (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled16 : Ruled rep16 [] :=
  leaf16_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf17_0 : Ruled rep17 [] :=
  done 0x0 (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled17 : Ruled rep17 [] :=
  leaf17_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf18_0 : Ruled rep18 [] :=
  done 0x0 (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled18 : Ruled rep18 [] :=
  leaf18_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf19_0 : Ruled rep19 [] :=
  done 0x0 (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled19 : Ruled rep19 [] :=
  leaf19_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf20_0 : Ruled rep20 [] :=
  done 0x120000130003ae (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled20 : Ruled rep20 [] :=
  leaf20_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf21_0 : Ruled rep21 [] :=
  done 0x150000140003be (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled21 : Ruled rep21 [] :=
  leaf21_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf22_0 : Ruled rep22 [] :=
  done 0x0 (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled22 : Ruled rep22 [] :=
  leaf22_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf23_0 : Ruled rep23 [] :=
  done 0x1800001700001600034b000771 (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled23 : Ruled rep23 [] :=
  leaf23_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf24_0 : Ruled rep24 [] :=
  done 0x400000900000c0003660007af00000500000900000c00034600078f000bb6 (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled24 : Ruled rep24 [] :=
  leaf24_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf25_0 : Ruled rep25 [] :=
  done 0x1500001400001300038f0007be00001200001300036e0007af (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled25 : Ruled rep25 [] :=
  leaf25_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf26_0 : Ruled rep26 [] :=
  done 0x0 (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled26 : Ruled rep26 [] :=
  leaf26_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf27_0 : Ruled rep27 [] :=
  done 0x0 (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled27 : Ruled rep27 [] :=
  leaf27_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf28_0 : Ruled rep28 [] :=
  done 0x1200001300000f00000c000367000797000bae00001200000900000c0003660007a700001100000f00000c00036700079e00000900000c0003460007870013b500001000000f00000900000c000326000767000b9500000f00000c00036700078e00000900000c000346000787001fbe003fb7 (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled28 : Ruled rep28 [] :=
  leaf28_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf29_0 : Ruled rep29 [] :=
  done 0x0 (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled29 : Ruled rep29 [] :=
  leaf29_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf30_0 : Ruled rep30 [] :=
  done 0x1e00001c00001700001900034b00077200001e0000190003520007690013b700001b00000d00001900035300076a00001b00001e00037100001900035a000b730017af00001d00001c00001700035200001a00001900031200074b000f9700001b00000d00034a00001a00001900030a0000190003b3000b5300138f0027ba (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled30 : Ruled rep30 [] :=
  leaf30_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf31_0 : Ruled rep31 [558,542,634] :=
  done 0x200000190000160000160002e6000707000b3900001f000326000019000016000327000759 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf31_1 : Ruled rep31 [562,559,542,634] :=
  done 0xe00001f00033200000e00002200000e00036a0007de000b8e00000d00001600031200000e00000d0003690007ab00000d00000e00000d00036900078a000bae001b2900001900001f000016000309000707000b5300002100001600000e00038b00073300000e00002100038a0007ae00000d00000d0003af00000d00000d00036e0007de00000d00000d0003de00000d000369000bd900001900001600030700073300000d00000d0003de00000d000389000bcf002f2900001900001f000016000309000707000b77004f8d (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf31_2 : Ruled rep31 [563,559,542,634] :=
  done 0x2600002800036e00002800000d000019000333000729000b5900002800002800032900002800000d00032900002800000d00036900078a000f7900002800000d0003690007cf001f8e0000280000250003320000280000190003320000280003ab000b190000190000160002e700072900002700001600032900070700233600002600000e00038e00000d0000160003060000190000160002e700071300000e00000d0003690007cf0017290000260000200003320000190000260003ab0007190000190000160002e700072900002400000e00000d00034900076a00001f0000260003ab000025000019000329000776000f32001bde0000190000160002e700077900002400002400002300033900077700001f00038e000016000329001307004f36006f8d (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf31_3 : Ruled rep31 [562,558,543,634] :=
  done 0x1800001f00032a0000180000220000180003720007de000b9600001700001600030a0000180000170003710007b3000017000018000017000371000792000bb6001b3100001900001f000016000311000707000b4b00002900001600001800039300072b0000180000290003920007b60000170000170003b70000170000170003760007de0000170000170003de000017000371000bd900001900001600030700072b0000170000170003de000017000391000bd7002f3100001900001f000016000311000707000b6f004f95 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf31_4 : Ruled rep31 [563,558,543,634] :=
  done 0x2a00002b00037600002b00001700001900032b000731000b5900002b00002b00033100002b00001700033100002b000017000371000792000f7900002b0000170003710007d7001f9600002b00001f00032a00001900001f0002e700071900001f0000180003b300002400001800001f00034e000776000b6f0013de0000190000160002e7000731002b2e00002a0000180003960000170000160003060000190000160002e700070b0000180000170003710007d700173100002a00002000032a00001900002a0003b30007190000190000160002e700073100002400001800001700035100077200001f00002a0003b300002500001900033100076e000f2a001bde0000190000160002e700077900002400002400001f00033900076f00001f000396000016000331001307004f2e006f95 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf31_5 : Ruled rep31 [559,543,634] :=
  done 0x2c00001d00001700001700035600001600032b000b7700000d00000d00034e000016000333000b6f001b99 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf31_6 : Ruled rep31 [558,542,635] :=
  done 0x2500001f000326000019000016000016000303000707000b39 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf31_7 : Ruled rep31 [540,559,542,635] :=
  done 0xe00001f00035300000e00038b00000e00001f00033200000e00001f000019000016000306000729000b52000f6a00000e00038a001bde00000e00000e00038b00002200000e00000e00032d00076a000bde00000e00038a00001f00000e00038b00000e0003cf000b5700002200000e00036a00000e00035600000d00000e00000d0003690007ab00000d000316000f2900002d00001900030900000e00038a00001f000016000309000727000019000016000327000729001b53003779005b7d00001f00000e00002500001f000326000025000329000b73000f8b00000e00002500035600001f00000e0003af00070700002500001f00030300001900001600000e0003ab000707000b0900133900235d00001f00000e00002500037200078a00000e000025000356000019000339000b5d00001f00000e0003ab00001f00002500038a000016000349000b72001307002bde00002700000e00002000037200078a00001600000e0000250000190002e6000773000b8b000f0900001900001f000016000309000707000b5900277d008b77 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf31_8 : Ruled rep31 [541,559,542,635] :=
  done 0xe00000d00001600030700001600000e00001900037d00078b0000190000160002e700079d001313001b2900001f00001600000e00038b0006e900001f0000160000160002e6000709000b7700001f0000190000160003070006e9000b39002333 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf31_9 : Ruled rep31 [543,635] :=
  done 0x2200001d00001d00001600032e00077600001d00001600033600076e00001700001600032a00077300000d00001600033200076b00239900001800001700001600030700001600001800001900037d0007930000190000160002e700079d00130b001b3100001f0000160000180003930006f100001f0000160000160002e6000711000b6f00001f0000190000160003070006f1000b3900232b00001800001f00034b00001800039300001800001f00032a00001800001f000019000016000306000731000b4a000f72000018000392001bde000018000018000393000022000018000018000335000772000bde00001800039200001f0000180003930000180003d7000b4f00002200001800037200001800034e0000170000180000170003710007b300001700030e000f3100002d00001900031100001800039200001f000016000311000727000019000016000327000731001b4b003779005b7d00001f00001800002500036a0007920000190000190002e60000160003270000180003b3000f1100001900001f000016000311000707000b7900276f00ab9600ef97 (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled31 : Ruled rep31 [] :=
  (branch 317 (branch 271 (branch 279 leaf31_0
    (branch 281 leaf31_1
    leaf31_2))
    (branch 279 (branch 281 leaf31_3
    leaf31_4)
    leaf31_5))
    (branch 271 (branch 279 leaf31_6
    (branch 270 leaf31_7
    leaf31_8))
    leaf31_9))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf32_0 : Ruled rep32 [606] :=
  done 0x1200000900000f00034e0007750000120003ad00001300000f00000c00032700003000000c000306000747000f5700136e00001100000f00000c00032700074e00000900000c00036e00074700000900000c000326000767001b9700002e00002f00037500002e0003cf00001300000c0003550000130000130003570007cf000f6e00000f00000900000c00034e00074700000900000c00032600076700139700001300000c0003770000130003cf00000f00000900000c000326000767000b970017ae0047be00001100000f00000c00034700077600001100000f00000c00034700076e0000110003b5000fad00000f00039e00000900000c0003260007670027b7 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf32_1 : Ruled rep32 [607] :=
  done 0x1500001400000500000c00034d00079700001300000c00035500078f0013be0000140003de00000400000900000f00035600076d0000040003b500000500000f00000c00032700002f00000c000306000747000f4f00137600001100000f00000c00032700075600000900000c00037600074700000900000c000326000767001b8f00003100003000036d0000310003d700000500000c00034d00000500000500034f0007d7000f7600000f00000900000c00035600074700000900000c00032600076700138f00000500000c00036f0000050003d700000f00000900000c000326000767000b8f0017b60047be0087b7 (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled32 : Ruled rep32 [] :=
  (branch 303 leaf32_0
    leaf32_1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf33_0 : Ruled rep33 [] :=
  done 0x0 (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled33 : Ruled rep33 [] :=
  leaf33_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf34_0 : Ruled rep34 [] :=
  done 0x1e00001e0000190003520007b700001e00001900035a0007af00001d00001600039700001900038f000bba (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled34 : Ruled rep34 [] :=
  leaf34_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf35_0 : Ruled rep35 [] :=
  done 0x2200001d00001600037600001600036e00001600037300001600036b00139900002500001f000307000016000019000393000739000f9700001f00002500036b00001f00001f00036b00070700002500001f00032600079600001900001600002500036b0000160000160003030007b700001600001f0000160002e900070300001f0000160003950000160002e9000b2500001600001f0000160002e9000703000016000395000f9900272d003707003b3900538f00002c000025000019000359000027000307000027000016000331000019000023000016000331000703000b590000240003de00173500239700001d00001600037700001600036f00001f00001900031100001f0000160003110007de000f97001b9900001f00002500036b00002700002700037600070700001f00002500038b00001f00001f000376000727000f8d00002000001f00032600079600001600001900036b0000190000160000160002e6000707000b8b001339003b8f007fbd (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled35 : Ruled rep35 [] :=
  leaf35_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf36_0 : Ruled rep36 [] :=
  done 0x1500001400000c00039700000c00038f000bbe00001100000f00037e00000900000c00032e00074700000900000c0003260007670017b70000110000110003b700000f00036e00000f00039e00001100000f0003760000110003cf00000f00039e000fd700000900000c00033600000900038d000b4700000900000c00032600076700000f00000900000c000306000747000bbe003faf (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled36 : Ruled rep36 [] :=
  leaf36_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf37_0 : Ruled rep37 [] :=
  done 0x0 (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled37 : Ruled rep37 [] :=
  leaf37_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf38_0 : Ruled rep38 [] :=
  done 0x0 (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled38 : Ruled rep38 [] :=
  leaf38_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf39_0 : Ruled rep39 [] :=
  done 0x0 (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled39 : Ruled rep39 [] :=
  leaf39_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf40_0 : Ruled rep40 [620,636,630] :=
  done 0x100001c00001600001c0003b300074f00001700003300001600030b00074f000b5200179300000900000a00000a00033300000600001600031300072b000f4600000900000800003400033100000600001600031300072e000f4900000600001600033300074e001b4b0000330000320000160002e300001a000016000306000034000016000351000799000f0300170b00001600003300039300003300003200001600030300072b000b2600132e00003200001a00001a000016000306000016000399000b0e0000160003b300001600001600037900072e001b03001f4b004f53007f8f (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf40_1 : Ruled rep40 [626,621,636,630] :=
  done 0x100001c00001c00039100001700001600001c0003b300001600030b000b2d000f520000040000360003b300001a00001600033200072b000f6f00001700001c00039100001600001c0003b300076f00001700001700034f00003300001600032b00076f000f52001f9600479300000900000a00000600001600031300072b00003300001600030b00073300134600000900000800001a00033100000600001600031100072e000f4900000600001600001600031600073300000600001600033300074900134e00274b00003300003500003300032600075100003500039100001a00003500039300072b00003300003200001a0002e300070b00003300003200001600030300072b000b460000340000160003510000330000330003290007b300003300001600003300039300072b000b2e001b5200335600001a00001a0003730000350003b3000035000032000032000032000309000732000b36000016000035000351000032000336000b29001b4a00003200001a00001600034a000703000b4900001a00003200035100003200034e000b56003f4b008b5300cb8f (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf40_2 : Ruled rep40 [606,628,627,621,636,630] :=
  done 0x900000a00000600001600033300074b00003300001600032b000753001366000009000008000006000016000331000746000b6900003800035300000900000800000900000600001600033200074a000b4e000f69000009000008000006000016000331000746000016000351000f6900139900279600000700000600039900000600039600003500001600031600075300136e004f6b000037000033000032000016000016000016000346000771000016000399000ee300130b00173600001a0000040000040003b3000032000346000b71000032000349000035000035000399000032000349000032000032000326000032000349000016000016000032000352000771000032000326000032000349001332001f36002b6a003f6b00003300003200034b000776006373 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf40_3 : Ruled rep40 [607,628,627,621,636,630] :=
  done 0x2000001000006000035000016000312000753000b6f00003600001700001600030500001600030b000b320000350000160002f200072f00177300279900000100000600001600035300076f00001700001600032f00077300139600001c00001a00001600001c0003b3000712000b4f0000170000330000160002eb00072f000b52001b9300000700000600039900000600039600001a0000160000160003b300071200001600003300003300032b00003200034a000bb30000160000320003b300078b001752002353002f8f (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf40_4 : Ruled rep40 [629,627,621,636,630] :=
  done 0x400001c00001700003300001600034b000016000303000b4f000f7200001a00003300003300032900003200038b000b5200003300003200034b000772001765002bb300000900000a00000600001600033300074b00003300001600032b00075300136600000900000800000600001600033300074e000016000351000f6900000900001a000016000306000753000b6e001f6b0000370000330000320000160000160002e90006e3000b0b000f360000350000160000320003260000320000160003b3000799000f36000037000032000336000035000035000399000032000336000b6a001329000032000369002bab00003300003200001600030300072b000b76004b730083af (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf40_5 : Ruled rep40 [542,626,637,630] :=
  done 0x900000a00000900032b00003300003200030b000733000f460000090000060000320000320003090000320000320002e9000736000f3300134e00000b00000900000b0003690007ad00000600003200031300072e001349002b4b00001a0000090003af00001a00037100000900003300035100003200001a00030300072b00003300003200001600030300072b000b46000016000016000385000033000366000033000032000016000303000729000033000366000f52000033000372001fb3003b5600001a0000090003af00001a00037100003500003500039100001a00000400034a00070300003200001a00001a00034a0006e3000b0900003200001a00001600034a000703000b3600003200001a0000160003b300001600034e000b03000f5600375e00000b00003200034e00000900000b0003690007ad00001a00003200032e00075100001a00003200035e00079100003200001a0000160003b300001600034e000b03000f7e002f4900734b00bb53 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf40_6 : Ruled rep40 [543,626,637,630] :=
  done 0x300000100000300037300000600001600033100076f000f9e00001c00001c0003b300001a00001600001c0003b3000712000b4d00001c00001c00034f0000170000160003450000030003db00001c0000170003960000170000330000160002eb00072d000bdb001391001f5200000400001c0003b300003300003200001600030300072a000b5200003200001a000303000729001b6f00439e005793 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf40_7 : Ruled rep40 [606,627,637,630] :=
  done 0x900000a00000900034b00003300003200032b000753000f6600000900000900003b0000320000350002e3000709000032000356000f5300136e00000b00000600003200033300074e00001a00003200030e000753001369002b6b00003a00003200036600001a00003300034600001a000032000346000749000f7100000900003200036600001a00003200034600001a00001a00039100079300003300003300039100003300003200034a000772000f7600001a000032000356000749002771002f9900000900001a00003200035600077100003200037600000900003200001a00030300076e00001a00003200035600077100132900003a00003200036600001a00003200034600077100003900003200036600001a000032000356000771000f99001f4900001a00003200035e000769004b6b0000370000330000320000160000160002e90006e3000b0b000f360000350000160000320003260000320000160003b3000799000f36000032000037000303000729001bab00003300003200034b00077600379e00cb73 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf40_8 : Ruled rep40 [607,627,637,630] :=
  done 0x400001c00001700003300001600030300003200001600030300074b000f4f00137200001a000033000032000016000303000729000b5200003300003200034b000772001765002fb3 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf40_9 : Ruled rep40 [636,631] :=
  done 0x400000900000900001a000016000306000753000b6a00000c00000600034b00003300001600030b000733000f6600000900000800000600001600033300074e000b6900000900001a00036900075300000900000600036b00000a00000600001600033300074b000b6600000900001a000035000035000016000326000751000b6a000f6b00003300001600032b000756001b53002f6e00001a00003300003300032900003200034900003200036b000f4600003300003200034b000766001b710063790083af00000500000100000500001600034d0000050003de000b7300000600001600033300076f000017000016000347000793001f9b00000900000800000600001600031300072e000034000331000f4900000900000600001a00001a00001600030600001a000016000306000731000f4a00133300174b00000c00000c00033300000600001600031300072b000f46002b4e00001a00003300003200001600030300072b000b06000f53004f8f0073b6 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf40_10 : Ruled rep40 [637,631] :=
  done 0x400000900000c00000600034b00003300001600030b00073300003300003200001600030300072b000b53001b6600000900000b00000600003200033300074e000b6900000a00000a000006000016000331000749000b4b000f6600000900001a00000900033600001a000032000326000751000f6900003300003200001600030300072b000b66001f5300001a000033000033000329000032000349000b4600003300003200034b0007660017710057790077af (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled40 : Ruled rep40 [] :=
  (branch 315 (branch 318 (branch 310 leaf40_0
    (branch 313 leaf40_1
    (branch 314 (branch 303 leaf40_2
    leaf40_3)
    leaf40_4)))
    (branch 313 (branch 271 leaf40_5
    leaf40_6)
    (branch 303 leaf40_7
    leaf40_8)))
    (branch 318 leaf40_9
    leaf40_10))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf41_0 : Ruled rep41 [] :=
  done 0x0 (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled41 : Ruled rep41 [] :=
  leaf41_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_0 : Ruled rep42 [500,492,476,502,494,606,636] :=
  done 0x160000170000190000160002e700070b0000330000160002eb00070700135300003c0000190000160002e7000713000016000307000f4b00000a0000330000160002eb00071300001600030b000f4700001700001900001600030700072b00003300001600030b00072700137300003c00003c0003270000060003470000190000320000160002e3000707000b3300176b00000a00003300001600030b000033000393000b3300000600001600031300000600038b00003200001600030300073300132b002367 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_1 : Ruled rep42 [462,501,492,476,502,494,606,636] :=
  done 0xa0000330000320000160002e300070b000b3300000600001600031300000600038b00003200001600030300073300132b (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_2 : Ruled rep42 [470,463,501,492,476,502,494,606,636] :=
  done 0x190000190003cf00001b00039900003c00003c00032700075a00001a00000600030a00000600003d0003cf00000600033a00001b000389000fb900001a00000600030a0007cd001f4700003e00001900031a00003d0002e500001900001600030700073a00003d00001b00036900003f00035100001900033a00003d00001600035a0006e700003e00001900001900032700075a000b930023db00001a00001600030a00003200003d0003030007db00001600003d00003d0003510007bb000bd700001600003200035100073a002347005b33 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_3 : Ruled rep42 [486,471,463,501,492,476,502,494,606,636] :=
  done 0x400000170000190000160002e7000709000017000307000f320000330000160000160000160000160002f2000709000b260000160003b500130b00172700004100003300001600030b000727000b5a00001c00001c0003270000410000170003050000190000160002e700070b000f320017d700003e00001900031a00003d00030500003d00001600031a00072700003d00001900004000039100001a000305000b95000fb900001900001600030700073a002b2b0000330000160000160002fa00001a00001600031a000729000f0b00003300001c00039100001a00001600031a00072b000fd7002347 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_4 : Ruled rep42 [487,471,463,501,492,476,502,494,606,636] :=
  done 0x1600001600032500001c00001600033a0000190000160003990007b70000160002e500003e00001600033a0000190000160003b90007b70000160002e500130b0027330000190000160003990000160002e7000b2b0000160000160003270000160000190003330000160002e7000b2b00135a0000400000330000160002e90007070000190000160002e50007090000410000330000160002e9000707000016000309000fb90000410000330000160002eb0007070000190000160002e700070b00133a00375300004200003c0000190000160002e7000713000b3a0000160003070000190000160003bb000016000307000b33001f4b00000a0000330000160002eb00071300001600032b000f47 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_5 : Ruled rep42 [470,493,476,502,494,606,636] :=
  done 0x1b00000d0000190000160002e700071300000d000307000f2a00003e00001900031a00003d00030500003d00001900031a00003d00030500003e00039300001b00003e0003710007890017b900001900001600030700073a002b3300001b00003c00003c0003070000190000160002e7000713000f2a00003d00001b00036900003f000351000019000016000307000019000019000307000793000f3a001b33002fdb00001b00000600034700001a00001a00034700001600031a000b1300000600036700003200001a00001a00034700001600031a000016000367000ee300133100000600001600031300000600038700003200001600030300073300133a003f27 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_6 : Ruled rep42 [462,471,493,476,502,494,606,636] :=
  done 0x330000160003290000330000160003290007cf00000900039500000a00000a00032b00075600001a000006000306000045000006000399000006000336000009000385000fb500001a0000060003060007cd001f4b0000430000330003160000350002eb00003300001600030b0007360000350000090003650000440003510000330003360000350000160003560006eb00004300003300003300032b000756000b930023d700001a00001600031600003200001a0003030007d700001600003200035100073600174b004f33 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_7 : Ruled rep42 [486,463,471,493,476,502,494,606,636] :=
  done 0x1c0000170000190000160002e700070b0000330000160002eb00070700133200003300001600030b000043000033000316000035000309000b5a00001a000047000391000035000033000016000309000046000391000b99000f5a0017b500003300001a0000160003320000160000160000160002f20007090000160000160003b500079900001600031a001726001f0b00003300003300033200001600001600031a00070b000fd7003336005f2700003e00003f00001900030a00003e0003b9000b2900001a0003070000190000160000160002f60000160003b9000016000332000f0700133a00003e00001a00030700001900001a0000190002f200079a00001a0000160002f6000707000019000016000307000732001b3a0023db00001a0000350000160002e6000016000316000b2a00001a0000160002ea00001600031a00001600001600033a0007d700133600001a00001600032a00001600003d00039700001600031a000b3600001a00001600032a00074900001a0000160002f600079a0023db00472700932b (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_8 : Ruled rep42 [487,463,471,493,476,502,494,606,636] :=
  done 0x1600001900001600039900000d00033a0000190000160003b900001900033a0000160002e7000f13000016000307001f2b00003300001600039500000c0003360000330000160003b5000033000336000b130000160002eb001b270000160000160003bb0000160000160003b700001600033a000b3600001600001900032b00001600001900032b00079500001600001900030b00073a0016eb0000160000160003360000160003990000330000330003360007270000160002eb0016e70000330000160003950000160002eb000bb90000190000160002e7000016000399000bb5005b330000160000160003290000460000330000160003950007bb0000330000160003b50007070000160002e90017330000330000160003950000160002e9000b2700001600001600032b0000160000160002eb0000330000160002eb000707000f3300000c0000330003130000160002eb000b270023360000460000190000160002e500070b0000330000160002e90007050000410000190000160002e500070b000016000305000fb50000410000190000160002e700070b0000330000160002eb00070700133600375300003c0000190000160002e7000713000016000327000f4b00977a (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_9 : Ruled rep42 [334,486,477,502,494,606,636] :=
  done 0x4300003300031600003500003300031600001c0000430003650007910000430003850013b500001a00030b0000330000160000160000160003450007b70000160000160003b7000016000345000b9900170b00003300001600030b00077a00233600003500003300031600001c00039100004300036500001a00004300036500070b00003300001a0000330002f2000033000345000b9600001a0000160002f200070b0000330000160002eb00073200003300003300030b000787002736003fd700003700003700001600031a0007160000370000370003bb00076900001a0000320003490007670000370000370003160000160000370003bb0007690000320000370002e30007670017d700003200003700003700038b0006e300003200001600001a0003b700001600038b000ae3000f9a001bdb00003200001a00001600031a00001600036700001a00001600034500076b0012e300003200001600001a0003bb000016000387000ae3000fd700003200001600030300073a002f36007f2b (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_10 : Ruled rep42 [335,486,477,502,494,606,636] :=
  done 0x1c0000170000190000160002e700070b0000330000160002eb00070700133200003e00001900031a00003d00001900031a00001c00003e00036900079100003e0003890013b900001a0003070000190000160000160000160003490007bb0000160000160003bb000016000349000b9500170700001900001600030700077600233a00432b00001c0000410000190000160002e700070b0000330000160002eb00070700133200003d00001900031a00001c00039100003e00036900001a00003e00036900070700001900001a0000190002f2000019000349000b9a00001a0000160002f20007070000190000160002e700073200001900001900030700078b00273a003f2b0057db (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_11 : Ruled rep42 [342,462,487,477,502,494,606,636] :=
  done 0x900000800000600030e000034000006000306000009000385000bad00132900000800036900001a00000800038b0007130000060000060003260000060000060003260007cd00000600036b00003200001a00001600034b00001600036b000016000326000ee300131300272e00003200003700003700001600036b00072a000ae300001a00001600032a0000370003b700003200001a0002e300078b0013db00003200003700003700003700036b0007bb00001a0003b700001600032e00001600001a00039500001a00001600030e00078b000fdb0022e3002736004b33 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_12 : Ruled rep42 [343,462,487,477,502,494,606,636] :=
  done 0x900000c0000060000160002f30007090000330000160002eb00071300132600000900000a0000330000160002eb00071100000a00030b000f2600134e000043000033000316000035000033000316000009000385000bb500001a00030b00003300001600001a00039500001600030e000b0b000f3600273300000900000a0000090000090003a70007110000090000060000160002f1000796000b0b001726000043000033000336000043000351000035000009000365000044000351000033000336000f2e00003700001600001600034e000776000038000385000f0b00001600002f00038700003300032600001a00001600032e00070b001396003f33005bd7 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_13 : Ruled rep42 [470,463,487,477,502,494,606,636] :=
  done 0x1b00000d0000060000160002f30007050000190000160002e700071300132a00001b00003c0000190000160002e700071100003c000307000f2a00134e00001b00000b00000600030a00003400000600030a00001b000389000bad00132500001a00031300000600000600032a00000600000600032a0007cd00001a00001600031a0000160003d700001600035a00001600032a00131300232e003f2700003e00001900031a00003d00001900031a00001b000389000bb900001900033a00003e00001900033a00003e00035100003d00001b00036900003f00035100001900033a000f2e00001600004800038b00001900032a000b9a0027db0000370000370003b700001600001a0003450000160003bb000bd700001a0000160002ee0000160000160003990007d700001a00001600032e0007db00173a002b07006b33 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_14 : Ruled rep42 [500,492,471,463,487,477,502,494,606,636] :=
  done 0x160000160003990000160000160003950000340003090000160002ee000f2700000d0000340003270000190000160000160003990006e700001a0000160002ee0007070000160003db001713001f4b00000c00003400032b0000330000160000160003950006eb00001a0000160002ee00070b0000160003d7001713001f4700004100001900032b0000330000160002eb0000340000160002ee0000160003db0000160003d7000f0b001707001f53 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_15 : Ruled rep42 [501,492,471,463,487,477,502,494,606,636] :=
  done 0x1600001b00001900003e00039500001900033a0000160002e7000f1300001600030700172b00001600001600033a00001900001600039900001600035a000bb70000160003070000160000160003970000400000190000160002e5000709000b950000160000160003970000160000190000160002e5000709000b9500135a00001600001600039900070700001600001600033a0000160000190000160003990007b70000190000160002e500070900001600001900032b00075a001b9700001600030700274e0056eb00004100001600030b0000330000160002eb000707000fb9007f3300000a0000330000160002eb00071300001a00001600032e0006e900003300001a00001600039500001600032e000aeb000f3300232700001b00001900001900033a0000160000160003990006e7000f130000160003b900001a0000160002e6000727001f4b000016000019000016000399000016000307000b330000160003270000490000190000160002e70000160003b9000b130000160003070013290027d7 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_16 : Ruled rep42 [500,493,471,463,487,477,502,494,606,636] :=
  done 0x160000090000330000430003990000330003360000160002eb000f1300001600030b001727000016000016000336000033000016000395000016000356000bbb00001600030b0000160000330000330003360007270000460000330000160002e9000705000b9900001600001600039b0000160000330000160002e9000705000b9900135600001600001600039500070b0000160000160003360000160000330000160003950007bb0000330000160002e9000705000016000033000327000756001b9b00001600030b00274e005ae70000410000190000160002e700070b000016000307000fb500833300003c0000190000160002e700071300001a00001600032e0006e500001900001a00001600039900001600032e000ae7000f3300232b0000090000330000330003360000160000160003950006eb000f130000160003b500001a0000160002ea00072b001f4700001600003300001600039500001600030b000b3300001600032b00004a0000330000160002eb0000160003b5000b1300001600030b0013250027db (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_17 : Ruled rep42 [501,493,471,463,487,477,502,494,606,636] :=
  done 0x160000160000160003bb0000160003b70000470000190000160002e700070b000016000307000fb5001b3300001b00001900001900033a00001a0002e7000b1300001a00030700132b000016000033000016000309000016000395000b310000160003290013b90000090000330000160002eb000016000395000b1300001a00030b001327 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_18 : Ruled rep42 [476,462,503,494,606,636] :=
  done 0x900000900032900000900039500001200000c0000090003850007b7000bcd0000090000090003850007d700000c00004c00039500000c00000c0003cd00001600032b00000c0000090003850007b70013cf00004c00000c0003cf000009000385000bd700272600000900000900035300000900039500000a0000090003a7000033000016000309000731000f2600000600001a0002f300001600001600000c0003b70007cf000b2600132b00003000000a00035600004300003300031600003500001600001a000385000756000aeb00133300000600001a0000160003260006f3000b2b0027d700000600001a000016000306000713000b4b00635b00004b00000a00004b00030b00073900000c00004b0003850007d700000c00001600033b00000c00001600032b00000c00000c0003870007b7000fcf00000c00000c0003870007d7001f2600000900000900039700001600003300000a0003b70007cf00001600001600000c0003b70007cf000b2b00172600001a00000600001600033300070600001a000006000016000333000706000bcd00174b00001600000900038700000a00003300001600030b00073300000600001600031300072b001326001bd700535b008776 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_19 : Ruled rep42 [477,462,503,494,606,636] :=
  done 0x2f00004c00039700000c00000c0003110000060000160002f300070b000f2600001200004c00004c0003850007b700001200004c00004c0003850007b7000b4e0017cd00004c0000330000300003b700073100004c00003700031300070b00000900000900039700000c00004c0003b700003300001600030b00073300004c00001a0000160002e600075300000600001600031300072600132b00234e002b3600000b00000600032e00003700031300001a00000900039700003400001a0000090003850007b7000bcd00000600004d00031300001600035300000600001600031300072600134e00273600332900735b00004c00004c00038700003800000900038700075900004c00038500002f00002f00038500000c00002f00038500072600002f00000a00034e00000800003400031300000600001600031300070600002f00038500132b000016000009000387000033000326000016000034000387000016000326000b0b00173300335b0043960057d7 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_20 : Ruled rep42 [463,503,494,606,636] :=
  done 0x900000f00001900031900072e0000120003cf00000f00039500000f00000f00039500000f00000c00001600030900074700000f0003b5000fcf00000f000396001b6e00001200001900039700000a00003300001a0002eb00071300003700030b0000330000160003b700003700030b000b330000160003d5001f27000012000019000397000016000016000395000009000033000332000033000331000b4500000a0000330000160002eb000713000b2e00001a00001a00035900001600039500001600032e000f0b002f2700000f0003d7003b7600001300000f00039700076e006b5b (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_21 : Ruled rep42 [630,495,606,636] :=
  done 0x4e00004f00005000035500004f00001a00001b00038b000755000b6900004800003400001600001b00038b0007db000b5700004e00001b00038b00001600003400038b000753000fd900004800003400004800038900072700001900003400001600003400038b0007db000ae7000f33001bcd003b9a00001b00001b00036900001a0000160003ad00001b00038b000b5700001b00001b00038900001b00001b00001600001b0003890007db000b3300000600001600001a0003ab000713000b27001b5700000d0000190000160002e70007130000060000160002f300070700132a00373a004b2e009b6b (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_22 : Ruled rep42 [631,495,606,636] :=
  done 0x2e00002e00003400035500077900002e0003cf00001300001300001600033500075900001300001600033900075500000d00001600035700077b00001300001300001300033700075b00001300001300033b0007570013cf0000120003cd00336e00004e00003300035500001b00001a00033500000d00001600033500074e000f4b0000120003cd00004e00004e00035700076e00004f00003c00004f00030700073500000d0000160003110000480003cf00003c00000d00030700073500132a00005100003d00033500005100000d00032a00004500001600032a000725000fcf00000d00005100000d00037a00079900001600035700000d0000160003250007cf00175a002f8e0000120003cd00536b00779b00001300000d00001600035700077b0000130003cf00004e00001b00001a0000160003cf00072700000d00001600031100004e00039a0000130000130003550000130003de000bcf00172a00236b00005100003d0003550000510000160003450007cf00000d00005100000d00037a00079900000d00039a00001600035700000d00000d0003cd00000d00036a000016000347000fcf00235a00338b005b9b006bae (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_23 : Ruled rep42 [414,486,630,622,607,636] :=
  done 0x1c0000430000330000160000430003870006eb000b1600001a00004300038700070b00172500003e00001900001600001600003e00038b0007db000ae7000f1a00004500003700001a00001a0002e600070300003700003e0003690007db00138f00170700003200003700003500001600031600072a000b03000f2500001900003200003500001a0000160003120007db00001a00001600034900078f0012e3001707001b9a00574b00001c00003e00001900001600003e00038b0006e7000b1a00003d00003e00036b00003200030500001a0002e3000f07001f2900003300003200001a00001a0000160003120007d700001a00001600034500078f0012e300170b001b4700001c00001900003200001a00001600038f00001a0000160003120007db000ee300130700174b00003300003200001a00001600038f00001a0000160003120007d7000ee300130b00001a00003200031200074b001f470000410000190000160002e700070b00001900034b00003300001600003300001600030300003200001600030300072b000f470012eb0000320000160002e300074b001f07002f32006b3a00ab36 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_24 : Ruled rep42 [415,486,630,622,607,636] :=
  done 0x1c00001c00039100001700001700030900001700030700001c0000170003720007b30000170000170003090000330000160002eb000707000017000036000017000372000791000bdb0000170000170003930007960023ba0000170000170003050000190000160002e700070b000017000052000017000372000791000bd7000017000017000391000017000392000b9a0027b6005f32 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_25 : Ruled rep42 [422,542,487,630,622,607,636] :=
  done 0x1600001a00001a00035a00003e00003f00034a00076900001600001900036b00077a00170b00001a00001a00035600001a00003700001600035600071a000b2b00004300004400034600003700001600035600072b000f6500001600003300001600032b000767000b7600003700001a00001600031a00074700001600033a000f6b003f07 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_26 : Ruled rep42 [492,423,542,487,630,622,607,636] :=
  done 0x1600004900001600036e0000060000160003130007250000160003330013490000540000160000060000160002f100070b000b2e00001600034e00001600033300000600001600031300072b001f4700004900004900000d00036e00075a00000600001600031300072700136b00005400000a00034e00000600001600031300072b000f670000160000530000160000060000160002f1000707000b2e000016000331000006000016000311000727001b4b00005400001600032e0000160003310000060000160002f100070b001347000016000016000006000016000313000727000b4b0000160000060000160002f300070b000b47001b4e00005300000600001600031100072500003c000006000016000313000727000b4e00176b00000900000c0000060000160002f300070b000b2600000600001600033300074b001767007f7a (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_27 : Ruled rep42 [493,423,542,487,630,622,607,636] :=
  done 0x1600004a00001600036e0000060000160003130007290000160003330013450000490000530000160000060000160002f1000707000b2e00001600034e00137a00001600033300000600001600031300072700234b00004a00004a00000c00036e00075600000600001600031300072b00136700004900001b00035a00005300003c00034e00077a00000600001600031300072700176b (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_28 : Ruled rep42 [543,487,630,622,607,636] :=
  done 0x10000010000010003db00079a00000600004500003800001600036b00079a000b53000f6d00000100000600003800001600034b00001600036b000016000332000f5300136f0017ba00000100000600001a0000160003b5000753000b6f00000100000100036f00077a001776 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_29 : Ruled rep42 [566,542,620,631,622,607,636] :=
  done 0x160000190000160003990000400000170000190000160002e500070a000b320000190000160002e700070900177300004100039a00001900001600030700072b00001600001600032b00072700335300005400000600032b00000c0000060000160002f100070b00000c00036e00000600032b00132e00001a00001600001600033100072b00001600003700032b0000160003d7000b7300001600001a00001600034600072b00001600003700032b0000160003d7000b7300001600001600038b00071a001f0e00371300534700004000001900036b00004100001900001600030700072b000b5a00001a00001a00001a000016000312000729000b4600003700038b0000160000160003670007d700003300001600032b00075a00234700379300005400000600036b00000a00000600001600031300072b000b4e00001600001a00001600030e00072b0000160000330003730007d7001353002787 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_30 : Ruled rep42 [567,542,620,631,622,607,636] :=
  done 0xf00000900001a0000160003d700073300000c00001600030900000f00038e0000050000050003590000050003de000bd70017260023670000160000190000160002e700071300001600034700002f00000600001600033100074900000a00000600001600033300074b000b2e00176700001900001600001a0000160002fa00070b00001a00001a0000160002e60006fa000b2b0000160003d7001b27001f5300477b00002f00000600003400033100074900000c00002f00000c00001600035900076e000b8d00000c00001600037b00078e00001600034b00000c00000c00034b00000c0003d500000c000366000fd7002b4e00001a00001a0003d70000160000160003d7000706000f53004787 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_31 : Ruled rep42 [543,620,631,622,607,636] :=
  done 0x500001700001600034f00077b00000c00001600035b00076f0000050003d700000100001c00001a0000160003d700072700001700001600030900000100039a00000500000500034d0000050003de000bd70017320023730000160000060000160002f300070700001600035300005200001900001600032500074900004100001900001600032700074b000b3a00177300000600001600001a0000160002ee00070b00001a00001a0000160002f20006ee000b2b0000160003d7001b33001f4700476f00005200001900003d00032500074900001700005200001700001600034d00077a000b9900001700001600036f00079a00001600034b00001700001700034b0000170003d5000017000372000fd7002b5a00001a00001a0003d70000160000160003d7000712000f4700479300b79b (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_32 : Ruled rep42 [566,542,621,631,622,607,636] :=
  done 0x1600001c00001600037a00001600032700001900001600030700072b00135300000900001600036e00000600032b00003700001600035600071300134700001600001c00001900001600030700072b000016000327000f530000540000160000060000160002f100070b000b2e00000600032b0000160003110017470000160000160003470000400000160000190000160002e500070b000b3a000016000305001353000016000006000347000016000019000353000016000305000af300132b0000160000160000190003130000160000060000160002f3000707000016000313000ee700172b001b5a004b4e00777600001c00001900034b00004700001900034b0000410000190000160002e700070b000b5600133a00004300003700030b0000350003d50000330000330003960000160003d500001a00030b00003300001600030b00073a001736002327003f7300000900000a0000060000160002f300070b000b2600000600034b00004300003700030b0000350003d50000160000160000330003730007d700001a00001600037300001600032e000b0b001736002333003767 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_33 : Ruled rep42 [567,542,621,631,622,607,636] :=
  done 0xf00001900035900000900001a00033900000c000016000339000756000f470000040003d500000f00000f00035b00077600004c00000a00004c00031300073900000c0000160003090000300003d700000a00000c00031300073900132600002f00003400033900002f00000c000326000050000016000326000731000fd700000c00002f00000c00036e00078d00001600035b00000c0000160003310007d700174e002f960000040003d500536700001600001900001a000016000336000707000b3300001a000016000336000745000016000019000016000307000733000016000347000f7600000a00000600034b00000900001a00030900073300000900000600001a000016000336000733000b4b00000a00000600001600033300074b000b26001b4e002b6700001900003700001600003300036700001a0000160002ee00003700001a0003d700076700001600001600036700070e00170b001f1600001a0003d5002727002b53007f7b (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_34 : Ruled rep42 [543,621,631,622,607,636] :=
  done 0x3100003100003500034d00077900003100003500035900076d0000310003d700000500000500001600032d00075900000500001600033900074d00001700001600034f00077b00000c00001600035b00076f00000500000500000500032f00075b00000500000500033b00074f0013d70037760000040003d500000100000600034d00001c00001a00032d00001700001600032d000756000f530000040003d500000100000100034f00077600005500004100005500030700072d0000170000160003090000360003d700004100001700030700072d00133200005200003d00032d000052000017000332000050000016000332000725000fd700001700005200001700037a00079900001600034f0000170000160003250007d700175a002f960000040003d500537300001600000600001600031300072700001a00001600033600075300004100001900034b00001c00001a00030900072700001a0000160003360000360003d500004100001900001600032700074b000b5600175a00277300000600003700001600003300037300001a0000160002fa00003700001a0003d700077300001600001600037300071a00170b001f1600001a0003d5002733002b4700676f00df9b (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_35 : Ruled rep42 [694,623,607,636] :=
  done 0x5600001e00001c00005200035200077100001e00001a000016000352000771000b0900001e00001e00001a000016000332000751000b4b000f6f00279700001e00001b00005100034a00076900001e00001a00001600034a000769000b1100001e00001e00001a00001600032a000749000b53000f7700001e00001e00003f00001600001600001900035100076b000b7a000f5300134b001797003f8f00001d00001d00001d00032b00077700001d00001d00033300001d000357000b6f00000100001d00000600001600031300072b000b6f00003600003600032d00001700003300036f00001c0000170003ba0007d900001600032b00001700003300036d0000170003d9000017000376000fda00233600001a00001600031200074b00337300439700004e00001d00003300001600030b000733000b7700004800004800033500000d00000600037700001b00000d0003ba0007d900001600033300000d00000600037500000d0003d900000d00036e000fda00232e00001a00001600030a00075300336b00001600000600001600033300074b00003300001600030b000753000006000016000019000373000753000b6b001f9700638f00bf9a (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_36 : Ruled rep42 [500,542,630,695,623,607,636] :=
  done 0x4e00004800036b00004e00004f00000d00001600032500074a000b6900000d00004f00000d00036e00078d00000d00038e000fde001f4e0000160000160003750000330000160002eb000713000016000395000046000033000325000016000309000b53000053000006000325000016000311000b4b00001600001600035100005300001600031300074b0000160000160000160003530000060000160002f100074b000f0700132e00003300001600037700003300031100001600000600034b000016000311000aeb001727003b5600001b00000600003400031100074700001600001a00001600030e000707000b3300176b00001c000033000347000038000016000356000038000016000356000747000f2b00177300001600001600001600034b0007750000330000160003950000160002eb000b1300001600001600000600034b0006eb0000160000330003130000160002eb000af30017270000460000160000330000160002e9000705000b32000033000347000016000016000347000729001b730000160000060000160002f3000707000b6b00001600001600003300031300001600000600034b0000160002f3000aeb001327001756006f4e010757 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_37 : Ruled rep42 [501,542,630,695,623,607,636] :=
  done 0x4e00003300035500001b00001a00033500000d00001600033500075a000f4b00004f00004f00000d00004f00038d00072a000b5a00005000001600032a00073500176b00001600003300003700003700003700034e00076b00001a00001600033a00076e00130b00173300003300003700003700003700034e00076b00003d00001600035a00003d00001600035a00076b00003d00001600033a00075600176e00230b00275300437700001600001c00001600037600001600032b00003300001600030b00072700135300001b00001600036e00000600032700003700001600035a00071300134b00004700001c00001600037600003300001600030b000727000f5a00003300034700003e00001600035a00003700001a00001600033600075a000b0700132b002b7300004900001b00001600036e000006000016000313000727000f5a00000600034700003e00001600035a00003700001600001600035100001600032e000b5a000f07001733002f6b008797 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_38 : Ruled rep42 [543,630,695,623,607,636] :=
  done 0x5600005600003d00034d00077500005600003d00035500076d00001d00001700001600032f00075700000d00001600033700074f00137a00000100000600034d00001c00001a00032d00001700001600032d00075a000f53000055000055000017000055000395000732000b5a00004500001600033200072d00177300000100005500001a00030b00001a00034d0000170000160002e500000100039600001600034f000f12001b53001f7a00001600000600003700003700003700035600077300001a00001600033a00077600131300172b00000600003700003700003700035600077300003d00001600035a00003d00001600035a00077300003d00001600033a00074e00177600231300274b00001600000600001600031300072b00001600001a00001600033600072b000b7300177a005b6f00ab97 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_39 : Ruled rep42 [631,695,623,607,636] :=
  done 0x1400001d00001700001600032f00075700000d00001600033700074f0000170000170003750000170003de00001600034f000f7700000d00000d00036d00000d0003de000016000357000f6f00339b00000500001700001600032f00075b00000c00001600033b00074f00001700001600032f00077b00000c00000c00036d00000c0003de00001600035b000f6f002b9700001300000d00001600033700075b00000c00001600033b00075700000d00001600033700077b00000c00001600033b00077700238f (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_40 : Ruled rep42 [462,630,622,606,637] :=
  done 0x900000a0000330000320002eb0007130000060000320002f3000032000313000b0b00172600001a00003500003300031600079e00001a00030b0000090000440003510007650000440003710000330000330000090000330003710007850000330003260000330003930013d700003200001a00001600037300001600030e000ae3000f0b00273600433300001a00003400000600030e00079e00001a00031300000900000b00034900076500000b00036900000600000600000900000600036900078500000600032600000600038b0013cf00003200001a00001600036b000016000316000ae3000f1300272e00001a00003900038500004400001a000032000316000729000b7300000b00003200032e00001a00003200030e00073100001a00003200033e00075100174900001a0002e300003200001a00001a000016000336000773000ae300003200001a00001600036b000016000336000ae3000f2e001f5e004f3300932b (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_41 : Ruled rep42 [463,630,622,606,637] :=
  done 0x1a00001a00001c00003f00034900077100001a00001c00004400034500077100001a00005800039100072900132500004700003e00001600032700074b00004300001600032b00074700001c00004300003300001600030900073600001a00032b000f4700001900005800039100001a000327000b4b001f7a00001c00003e00001900001600030500073a00003d00032500001900001600032700075a00174b00003300001c00039100001a00032b000b47002776005b9e0000410000190000320002e700070b0000330000320002eb00003200030b000b0700173200937300001a00001b00000b00034500076900001b00000800000600001600031100072e000b4700001b00000600001b000389000747000b6e001b9e00003c0000190000320002e70007130000060000320002f3000032000313000b0700172a00001a00003d00001900031a00079e00001a00030700001b00003f00035100076900001a00001b00038900072500003f00001a00003200031a00001a000303000b25000f7100001900001900001b00001900037100078900001900032a0000190003930013db00001600005700038900003200032a0000320000160002e3000773001307002b3a005b33009b6b (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_42 : Ruled rep42 [342,370,462,631,622,606,637] :=
  done 0x900000b00032900000600030e00001a00000b00000900031600000900001a0000090003a70007ad000af10013d700001a00000900000b000369000785000bcf00000900000b00003200030600000b00036b000b29000f9b00001a0000320002e600071100000b00000900031600001a00000900000b000369000785000bcf00000b00003400035600001a00000900038500000b00036b000bcf00139b00001a0002f1002ae30066f300000600000600001a0002e300000600000900038500000600036b000b9b0000060003260017cf00003200001a00001a00034b00001a00001600038b0007cf0000160003260012e300171300332e00001a0000320002e600001a0002e300003200001a00001a0003730006e300003200001a00001600036b00001a00001600032600001600039b000b360012e300172e00235e002f33 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_43 : Ruled rep42 [343,370,462,631,622,606,637] :=
  done 0x900000a0000330000160002eb0000330000160002eb0000090000160002e300000c000396000ba70013d7001b130000060000160000090000160003660007a70000160000160003130006e30012f300170b00372600000900004400033100003300031600001a00000900004400035100076500000900004400003200030600004400037300001a000009000044000371000785000b09001731001b9b00004400000900030e00001a000009000044000371000785000bd700004400003500034e00001a000009000385000044000373000bd700139b00001a0002e9002ae30052eb00003300003300001a0002e3000033000009000385000033000373000b9b0000330003260017d700003200001a00001a00035300001a0000160003930007d70000160003260012e300170b003336009333 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_44 : Ruled rep42 [371,462,631,622,606,637] :=
  done 0x900000c0000330000160000090000160003660007a7000aeb000f130000060000160000090000160003660007a70000160000160002f10006e30012f300170b002b26 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_45 : Ruled rep42 [566,463,631,622,606,637] :=
  done 0x1a0000580000400000160000190000160002e500070b000b3a00001600035a00137600003f00001900037600001a0002e5000b0900001a00030500275300005700004200001600033a00076e00001a0003050000570000190000160002e700076e00003f00001900039e00001a0002e5000b1100001a000305001b13002b4b00005800005800035600004400001c00035600001a000309000b2500004000004100035a00077600001a00001c0003b500003f00001900037600072900001a00030700001900001600030700079e001b2b00377300005700005700034e00000b00001b00034e00001a000311000b2500004200003c00035a00076e00003f00001900036e00001a0002e500003f00001900037e00075100001a00030700001900001600030700079e001f33003b6b00001a00004400003300035600077300001a00000b00000b00034e00001a00031100000600001600033300076e00136b00001a000016000336000773001f0b002b47 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_46 : Ruled rep42 [567,463,631,622,606,637] :=
  done 0x1100000f00001100034700001900001600030700075b000f7600001100000f00001100034700001900001600030700075b000f6e0000110003b50017ad00001a00001a00003f00001a000305000019000376000bb5000f3300001a00003f00001900036e00001a000305000bad00003f00001a00030500001900037e000b33001b2b00001a00004400003300035600077300001a00000b00000600034e00076b00001a0002f1000ee9001b27004b7b00000f00001900001600001a00001600037600077300001a00001600034600076b00132700177b001b9e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_47 : Ruled rep42 [334,362,470,630,623,606,637] :=
  done 0x1b00000b00032500000600030e00001a00000b00001b00031a00001b00001a00001b0003ab0007ad000af10013db00001a00001b00000b000365000789000bcf00001b00000b00003200030a00000b000367000b25000f9700001a0000320002ea00071100000b00001b00031a00001a00001b00000b000365000789000bcf00000b00003400035a00001a00001b00038900000b000367000bcf00139700001a0002f1002ae30066f300000600000600001a0002e300000600001b000389000006000367000b9700000600032a0017cf00003200001a00001a00034700001a0000160003870007cf00001600032a0012e300171300332e00001a0000320002ea00001a0002e300003200001a00001a0003730006e300003200001a00001600036700001a00001600032a000016000397000b3a0012e300172e00235e002f33 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_48 : Ruled rep42 [335,362,470,630,623,606,637] :=
  done 0x1b00003c0000190000160002e70000190000160002e700001b0000160002e300000d00039a000bab0013db001b1300000600001600001b00001600036a0007ab0000160000160003130006e30012f300170700372a00001b00003f00033100001900031a00001a00001b00003f00035100076900001b00003f00003200030a00003f00037300001a00001b00003f000371000789000b05001731001b9700003f00001b00030e00001a00001b00003f000371000789000bdb00003f00003d00034e00001a00001b00038900003f000373000bdb00139700001a0002e5002ae30052e700001900001900001a0002e300001900001b000389000019000373000b9700001900032a0017db00003200001a00001a00035300001a0000160003930007db00001600032a0012e300170700333a009333 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_49 : Ruled rep42 [363,470,630,623,606,637] :=
  done 0x1b00000d00001900001600001b00001600036a0007ab000ae7000f1300000600001600001b00001600036a0007ab0000160000160002f10006e30012f3001707002b2a (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_50 : Ruled rep42 [558,471,630,623,606,637] :=
  done 0x1a0000580000460000160000330000160002e9000707000b3600001600035600137a00001a00030900004400003300037a00001a0002e9000b0500275300003900005900001600033600076e00001a0003090000390000330000160002eb00076e00004400003300039e00001a0002e9000b1100001a000309001b13002b4700005800005800035a00003f00001c00035a00001a000305000b2900004600004100035600077a00001a00001c0003b900004400003300037a00072500001a00030b00003300001600030b00079e001b2700377300003900003900034e00000b00000900034e00001a000311000b2900005900000a00035600076e00004400003300036e00001a0002e900004400003300037e00075100001a00030b00003300001600030b00079e001f33003b6700001a00003f00001900035a00077300001a00000b00000b00034e00001a00031100000600001600033300076e00136700001a00001600033a000773001f07002b4b (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_51 : Ruled rep42 [559,471,630,623,606,637] :=
  done 0x5a00004e00005a00034b00003300001600030b000757000f7a00005a00004e00005a00034b00003300001600030b000757000f6e00005a0003b90017ad00001a00001a00004400001a00030900003300037a000bb9000f3300001a00004400003300036e00001a000309000bad00004400001a00030900003300037e000b33001b2700001a00003f00001900035a00077300001a00000b00000600034e00076700001a0002f1000ee5001b2b004b7700004e00003300001600001a00001600037a00077300001a00001600034a00076700132b001777001b9e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_52 : Ruled rep42 [566,558,631,623,606,637] :=
  done 0x1a00001b0000420000160000190000160002e5000713000b3a00001600035a00136e00003f00001900034e00001a0002e5000b1100001a00030500274b0000090000590000160000330000160002e9000713000b3600001600035600136e00004400003300034e00001a0002e9000b1100001a00001600036e00070b002b4700005700003f00001a00030500073100001b00003c0000190000160002e7000713000b5a00001900035300134e00005700000b00032500001a00031300000600000600030a00001a00031300000600001600031300072a00132e00001a0003cd00232700436b00003900004400001a00030900073100000900000a0000330000160002eb000713000b5600003300035300134e00000900001600034e00000b00001600034e00072900001a000016000016000037000016000316000733000b4b000f2e00131300001a00000600000600036b00072e00001a0003cd000fcf00332b005367 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_53 : Ruled rep42 [462,567,558,631,623,606,637] :=
  done 0x900003900004400001a00030900073100000900000900035300072e00135900000900000c00000600030b0007cf00003300001600000900001600038e0007cf000aeb000f13001b2600001a00000900031600001a000009000316000009000385000bad00000900001a000006000306000729000bcf00000900000b00032900001a000313000b7b00001600003700031300000900000600004500030300074b00001600036b000fcf000006000016000313000726001f2e00001a0003cd004f2b (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_54 : Ruled rep42 [463,567,558,631,623,606,637] :=
  done 0x1100000f0000110003270000190000160000120003cf0006e7000b3b00134e00001a00001200003f0003950007ad00001900034e00001a00001a00034b00070700175b00000900000900039500001a000309000b4700000f0000110003470000190000160003070000590000160000330000160002e9000713000b3600001600032b00001600003300001600030b000733000b5600001600034b002347002b5b00336e00001a00001a00001900034e00001b00003f00001900034e000711000b2900001a0002e500001900036e00001a000307001f2b00001a0000090000330000160002eb000713000b2e000033000016000395000016000033000333000756000f6e00000900005900001600003300031300072600001600003300033300075600136e00004400003300032e000731001f4500001a00001600036e0006e900472700005700001900034e00001a00001600034e00070500001a00003f0003ad00001900034e00001a000305000f110000120003cd00001a00001a0003ad0000160000160003cf00076e000f2700334b009f7b (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_55 : Ruled rep42 [470,566,559,631,623,606,637] :=
  done 0x1b00005700003f00001a00030500073100001b00001b00035300072e00135500001b00000d0000060003070007cf00001900001600001b00001600038e0007cf000ae7000f13001b2a00001a00001b00031a00001a00001b00031a00001b000389000bad00001b00001a00000600030a000725000bcf00001b00000b00032500001a000313000b7700001600003700031300001b000006000045000303000747000016000367000fcf00000600001600031300072a001f2e00001a0003cd004f27 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_56 : Ruled rep42 [471,566,559,631,623,606,637] :=
  done 0x5a00004e00005a00032b0000330000160000120003cf0006eb000b3700134e00001a0000120000440003990007ad00003300034e00001a00001a00034700070b00175700001b00001b00039900001a000305000b4b00004e00005a00034b0000160000160000420000160000190000160002e5000713000b3a00001600001900033300075a00174b001b0b00003300001600030b000707002757002f6e00001a00001a00003300034e00000900004400003300034e000711000b2500001a0002e900003300036e00001a00030b001f2700001a00001b0000190000160002e7000713000b2e00001900001600039900001600001900033300075a000f6e00001b00004200001600001900031300072a00001600001900033300075a00136e00003f00001900032e000731001f4900001a00001600036e0006e500472b00003900003300034e00001a00001600034e00070900001a0000440003ad00003300034e00001a000309000f110000120003cd00001a00001a0003ad0000160000160003cf00076e000f2b003347009f77 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_57 : Ruled rep42 [567,559,631,623,606,637] :=
  done 0x1200001b00001200001200033500074e00001a00001200034e00074700001a00001200032e000755001b7900000900001200001200033900074e00001a00001200034e00074b00001a00001200032e000759001b750000120003ad00001300004e00000d0000160002e500072b00001200001300039e00004e0000130003350007590000330000160002eb00070700001900001600030700072b001f3700001500000d0003cf00003d00001600030a0007070000160000160003cf00072700174b00435b00000f00000c0000160002e900072700001200001300039e00000f0000130003390007550000190000160002e700070b00003300001600030b000727001f3b00001500000c0003cf00003500001600030600070b0000160000160003cf00072b0017470000160000330000160002eb0007070000190000160002e700070b0000190000160003070000160000160003cf000727000f4b0000330000160000160003cf00070b000b47002f5b00735700bb6e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_58 : Ruled rep42 [334,346,486,630,622,607,637] :=
  done 0x1c00004400032500003300031600001a00004400001c00031a00001c00001a00001c0003b30007b5000ae90013db00001a00001c000044000365000791000bd700001c000044000032000312000044000367000b25000f8f00001a0000320002f200070900004400001c00031a00001a00001c000044000365000791000bd700004400003500035a00001a00001c000391000044000367000bd700138f00001a0002e9002ae30066eb00003300003300001a0002e300003300001c000391000033000367000b8f0000330003320017d700003200001a00001a00034700001a0000160003870007d70000160003320012e300170b00333600001a0000320002f200001a0002e300003200001a00001a00036b0006e300003200001a00001600036700001a00001600033200001600038f000b3a0012e300173600235e002f2b (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_59 : Ruled rep42 [335,346,486,630,622,607,637] :=
  done 0x1c0000410000190000160002e70000190000160002e700001c0000160002e300001700039a000bb30013db001b0b00003300001600001c0000160003720007b300001600001600030b0006e30012eb00170700373200001c00003f00032900001900031a00001a00003f00001c00031600001c00001a00001c0003b30007b9000ae50013d700001a00001c00003f000369000791000bdb00001c00003f00003200031200003f00036b000b29000f8f00001a0000320002f200070500003f00001c00031600001a00001c00003f000369000791000bdb00003f00003d00035600001a00001c00039100003f00036b000bdb00138f00001a0002e5002ae30066e700001900001900001a0002e300001900001c00039100001900036b000b8f0000190003320017db00003200001a00001a00034b00001a00001600038b0007db0000160003320012e300170700333a00a72b (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_60 : Ruled rep42 [347,486,630,622,607,637] :=
  done 0x1c00001700001900001600001c0000160003720007b3000ae7000f0b00003300001600001c0000160003720007b30000160000160002e90006e30012eb001707002b32 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_61 : Ruled rep42 [542,487,630,622,607,637] :=
  done 0x1a0000570000530000160000060000160002f1000707000b2e00001600034e00137a00001a00031100000b00000600037a00001a0002f1000b0500274b00003900005400001600032e00077600001a0003110000390000060000160002f300077600000b00000600039e00001a0002f1000b0900001a000311001b0b002b4700005700005700035a00003f00001b00035a00001a000305000b3100005300003c00034e00077a00001a00001b0003b900000b00000600037a00072500001a00031300000600001600031300079e001b2700376b00003900003900035600004400000900035600001a000309000b3100005400000a00034e00077600000b00000600037600001a0002f100000b00000600037e00074900001a00031300000600001600031300079e001f2b003b6700001a00003f00001900035a00076b00001a00004400004400035600001a00030900003300001600032b00077600136700001a00001600033a00076b001f07002b53 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_62 : Ruled rep42 [543,487,630,622,607,637] :=
  done 0x300000100000300035300000600001600031300074f000f7a00000300000100000300035300000600001600031300074f000f760000030003b90017b500001a00001a00000b00000600037a00001a000311000bb9000f2b00001a00000b00000600037600001a000311000bb500000b00001a00031100000600037e000b2b001b2700001a00001600001600001900001600034700076b000b3a00001600001600001900001600030700073a000b6b00003300001600030b00076700173600275e002b33005b6f00001e0000030003b50007d90000040000030003b90007d500000100000600001a00001a0003db00001a0000160003d700001600035a000b7600133300176f001b9e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_63 : Ruled rep42 [566,542,631,622,607,637] :=
  done 0x1a00001c0000400000160000190000160002e500070b000b3a00001600035a00137600003f00001900035600001a0002e5000b0900001a0003050027530000090000540000160000060000160002f100070b000b2e00001600034e00137600000b00000600035600001a0002f1000b0900001a000016000376000713002b4700005800003f00001a00030500072900001c0000410000190000160002e700070b000b5a00001900034b00135600005800004400032500001a00030b00003300003300031200001a00030b00003300001600030b00073200133600001a0003d500232700437300003900000b00001a00031100072900000900000a0000060000160002f300070b000b4e00000600034b00135600000900001600035600004400001600035600073100001a00001600001600003700001600030e00072b000b53000f3600130b00001a00003300003300037300073600001a0003d5000fd7003333005367 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_64 : Ruled rep42 [462,567,542,631,622,607,637] :=
  done 0x900003900000b00001a00031100072900000900000900034b00073600135900000900000c0000330003130007d70000060000160000090000160003960007d7000af3000f0b001b2600001a00000900030e00001a00000900030e000009000385000bb500000900001a000033000306000731000bd700000900004400033100001a00030b000b7b00001600003700030b000009000033000050000303000753000016000373000fd700003300001600030b000726001f3600001a0003d5004f33 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_65 : Ruled rep42 [463,567,542,631,622,607,637] :=
  done 0x1100000f0000110003270000190000160000040003d70006e7000b3b00135600001a00003f00001a0002e5000019000356000b1300001a00001a00035300070700175b00000900000900038d00001a000311000b4700000f0000110003470000190000160003070000090000160003330000090000160000060000160002f300070b000b2e000f5a000016000353001b4700235b002b760000040003d500001a00001a00001900035600001c00003f000019000356000709000b3100001a0002e500001900037600001a000307001f3300001a0000090000060000160002f300070b000b3600000600001600038d00001600000600032b00074e000f7600000900005400001600000600030b00072600001600000600032b00074e00137600000b000006000336000729001f4500001a0000160003760006f100472700005800001900035600001a00001600035600070500001a00003f0003b500001900035600001a000305000f090000040003d500001a00001a0003b50000160000160003d7000776000f27003353009f7b (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_66 : Ruled rep42 [486,566,543,631,622,607,637] :=
  done 0x1c00005800003f00001a00030500072900001c00001c00034b00073600134d00001c0000170000330003070007d700001900001600001c0000160003960007d7000ae7000f0b001b3200001a00001c00031a00001a00001c00031a00001c000391000bb500001c00001a000033000312000725000bd700001c00004400032500001a00030b000b6f00001600003700030b00001c000033000050000303000747000016000367000fd700003300001600030b000732001f3600001a0003d5004f27 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_67 : Ruled rep42 [487,566,543,631,622,607,637] :=
  done 0x30000010000030003330000060000160000040003d70006f3000b2f00135600001a00000400000b0003990007b500000600035600001a00001a00034700071300174f00001c00001c00039900001a000305000b530000010000030003530000160000160000400000160000190000160002e500070b000b3a00001600001900032b00075a001753001b1300000600001600031300070700274f002f7600001a00001a00000600035600000900000b000006000356000709000b2500001a0002f100000600037600001a000313001f2700001a00001c0000190000160002e700070b000b3600001900001600039900001600001900032b00075a000f7600001c00004000001600001900030b00073200001600001900032b00075a00137600003f000019000336000729001f5100001a0000160003760006e500473300003900000600035600001a00001600035600071100001a00000b0003b500000600035600001a000311000f090000040003d500001a00001a0003b50000160000160003d7000776000f33003347009f6f (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_68 : Ruled rep42 [567,543,631,622,607,637] :=
  done 0x400001c00000400000400032d00075600001a00000400035600074700001a00000400033600074d001b7900000900000400000400033900075600001a00000400035600075300001a000004000336000759001b6d0000040003b50000050000010000170000160002e500073300000400000500039e00000100000500032d0007590000060000160002f3000707000019000016000307000733001f2f0000150000170003d700003d0000160003120007070000160000160003d700072700175300435b00000f00000c0000160002f100072700000400000500039e00000f00034d0000050003390000190000160002e7000713000006000016000313000727001f3b00001500000c0003d70000340000160003060007130000160000160003d70007330017470000160000060000160002f30007070000190000160002e70007130000190000160003070000160000160003d7000727000f530000060000160000160003d7000713000b47002f5b00734f00bb76 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_69 : Ruled rep42 [558,542,630,623,607,637] :=
  done 0x1a00001c0000460000160000330000160002e9000707000b3600001600035600137a00004400003300035a00001a0002e9000b0500001a00030900275300001b0000530000160000060000160002f1000707000b2e00001600034e00137a00000b00000600035a00001a0002f1000b0500001a00001600037a000713002b4b00005800004400001a00030900072500001c0000410000330000160002eb000707000b5600003300034700135a00005800003f00032900001a00030700001900001900031200001a00030700001900001600030700073200133a00001a0003d900232b00437300005700000b00001a00031100072500001b00003c0000060000160002f3000707000b4e00000600034700135a00001b00001600035a00003f00001600035a00073100001a00001600001600003700001600030e000727000b53000f3a00130700001a00001900001900037300073a00001a0003d9000fdb00333300536b (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_70 : Ruled rep42 [470,559,542,630,623,607,637] :=
  done 0x1b00005700000b00001a00031100072500001b00001b00034700073a00135500001b00000d0000190003130007db00000600001600001b00001600039a0007db000af3000f07001b2a00001a00001b00030e00001a00001b00030e00001b000389000bb900001b00001a00001900030a000731000bdb00001b00003f00033100001a000307000b7700001600003700030700001b000019000038000303000753000016000373000fdb00001900001600030700072a001f3a00001a0003d9004f33 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_71 : Ruled rep42 [471,559,542,630,623,607,637] :=
  done 0x5a00004e00005a00032b00003300001600001e0003db0006eb000b3700135a00001a00004400001a0002e900003300035a000b1300001a00001a00035300070b00175700001b00001b00038d00001a000311000b4b00004e00005a00034b00003300001600001b00001600033300001b0000160000060000160002f3000707000b2e000f56000016000353001b4b001f0b002357002b7a00001e0003d900001a00001a00003300035a00001c00004400003300035a000705000b3100001a0002e900003300037a00001a00030b001f3300001a00001b0000060000160002f3000707000b3a00000600001600038d00001600000600032700074e000f7a00001b00005300001600000600030700072a00001600000600032700074e00137a00000b00000600033a000725001f4900001a00001600037a0006f100472b00005800003300035a00001a00001600035a00070900001a0000440003b900003300035a00001a000309000f0500001e0003d900001a00001a0003b90000160000160003db00077a000f2b003353009f77 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_72 : Ruled rep42 [486,558,543,630,623,607,637] :=
  done 0x1c00005800004400001a00030900072500001c00001c00034700073a00134d00001c00001700001900030b0007db00003300001600001c00001600039a0007db000aeb000f07001b3200001a00001c00031600001a00001c00031600001c000391000bb900001c00001a000019000312000729000bdb00001c00003f00032900001a000307000b6f00001600003700030700001c00001900003800030300074b00001600036b000fdb000019000016000307000732001f3a00001a0003d9004f2b (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_73 : Ruled rep42 [487,558,543,630,623,607,637] :=
  done 0x300000100000300033300000600001600001e0003db0006f3000b2f00135a00001a00001e00000b0003950007b900000600035a00001a00001a00034b00071300174f00001c00001c00039500001a000309000b530000010000030003530000160000160000460000160000330000160002e9000707000b36000016000033000327000756001753001b1300000600001600031300070b00274f002f7a00001a00001a00000600035a00001b00000b00000600035a000705000b2900001a0002f100000600037a00001a000313001f2b00001a00001c0000330000160002eb000707000b3a000033000016000395000016000033000327000756000f7a00001c00004600001600003300030700073200001600003300032700075600137a00004400003300033a000725001f5100001a00001600037a0006e900473300005700000600035a00001a00001600035a00071100001a00000b0003b900000600035a00001a000311000f0500001e0003d900001a00001a0003b90000160000160003db00077a000f3300334b009f6f (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_74 : Ruled rep42 [559,543,630,623,607,637] :=
  done 0x1e00001c00001e00001e00032d00075a00001a00001e00035a00074b00001a00001e00033a00074d001b7500001b00001e00001e00033500075a00001a00001e00035a00075300001a00001e00033a000755001b6d00001e0003b900001d0000010000170000160002e900073300001e00001d00039e00000100035500001d00032d0000060000160002f300070b00003300001600030b000733001f2f0000150000170003db00003500001600031200070b0000160000160003db00072b00175300435700004e00000d0000160002f100072b00001e00001d00039e00004e00034d00001d0003350000330000160002eb00071300000600001600031300072b001f3700001500000d0003db00003400001600030a0007130000160000160003db00073300174b0000160000060000160002f300070b0000330000160002eb00071300003300001600030b0000160000160003db00072b000f530000060000160000160003db000713000b4b002f5700734f00bb7a (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_75 : Ruled rep42 [631,623,607,637] :=
  done 0x15 (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled42 : Ruled rep42 [] :=
  (branch 318 (branch 303 (branch 247 (branch 251 (branch 238 (branch 246 (branch 250 leaf42_0
    (branch 231 leaf42_1
    (branch 235 leaf42_2
    (branch 243 leaf42_3
    leaf42_4))))
    (branch 235 leaf42_5
    (branch 231 leaf42_6
    (branch 243 leaf42_7
    leaf42_8))))
    (branch 243 (branch 167 leaf42_9
    leaf42_10)
    (branch 231 (branch 171 leaf42_11
    leaf42_12)
    (branch 235 leaf42_13
    (branch 246 (branch 250 leaf42_14
    leaf42_15)
    (branch 250 leaf42_16
    leaf42_17))))))
    (branch 231 (branch 238 leaf42_18
    leaf42_19)
    leaf42_20))
    (branch 315 leaf42_21
    leaf42_22))
    (branch 311 (branch 315 (branch 243 (branch 207 leaf42_23
    leaf42_24)
    (branch 271 (branch 211 leaf42_25
    (branch 246 leaf42_26
    leaf42_27))
    leaf42_28))
    (branch 310 (branch 271 (branch 283 leaf42_29
    leaf42_30)
    leaf42_31)
    (branch 271 (branch 283 leaf42_32
    leaf42_33)
    leaf42_34)))
    (branch 347 leaf42_35
    (branch 315 (branch 271 (branch 250 leaf42_36
    leaf42_37)
    leaf42_38)
    leaf42_39))))
    (branch 303 (branch 311 (branch 315 (branch 231 leaf42_40
    leaf42_41)
    (branch 231 (branch 185 (branch 171 leaf42_42
    leaf42_43)
    leaf42_44)
    (branch 283 leaf42_45
    leaf42_46)))
    (branch 315 (branch 235 (branch 181 (branch 167 leaf42_47
    leaf42_48)
    leaf42_49)
    (branch 279 leaf42_50
    leaf42_51))
    (branch 279 (branch 283 leaf42_52
    (branch 231 leaf42_53
    leaf42_54))
    (branch 283 (branch 235 leaf42_55
    leaf42_56)
    leaf42_57))))
    (branch 311 (branch 315 (branch 243 (branch 173 (branch 167 leaf42_58
    leaf42_59)
    leaf42_60)
    (branch 271 leaf42_61
    leaf42_62))
    (branch 271 (branch 283 leaf42_63
    (branch 231 leaf42_64
    leaf42_65))
    (branch 283 (branch 243 leaf42_66
    leaf42_67)
    leaf42_68)))
    (branch 315 (branch 271 (branch 279 leaf42_69
    (branch 235 leaf42_70
    leaf42_71))
    (branch 279 (branch 243 leaf42_72
    leaf42_73)
    leaf42_74))
    leaf42_75))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf43_0 : Ruled rep43 [] :=
  done 0x0 (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled43 : Ruled rep43 [] :=
  leaf43_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf44_0 : Ruled rep44 [492,476,502,606,636] :=
  done 0x160000160003270000190000160003b90000160002e50000190000160002e500073a0013330000190000160003990000160003050000190000160002e700073a00132b00003e00001900001600030700073a00003d00001600038d00001600033a000b2700177300003e00003d00032500001900001600030700073a00003d00003d00001900001600030600072a000b7300003e00001900034a00078900003e00001900035a00079300003200003d00001600035a0006e3000b27002bdb00001600003d0003bb00003200033a000b4700476b00000a0000320000160002e300072b000b6700001600001900001600030700075300001900001600030700074b00001600001600032b00074700001600001600030b0000190000320000160002e3000707000b6b0013db00000a0000320000160002e300072b000b67003b7a (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf44_1 : Ruled rep44 [470,493,476,502,606,636] :=
  done 0x3e00001900001600030700073a00003e00001600003f00037300001900001900030700079300001900001600030500001900001900030700079300001900001900030700071600172a00273a002bdb00003200004500001600003d00039900001600034500001600030a000f2600001600003d000399000016000345000b56001ee300003200001a0000160002e60007030000320000350000160003690007030000320000160003030007160013db001f3a004327 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf44_2 : Ruled rep44 [471,493,476,502,606,636] :=
  done 0x16000016000327000019000016000399000016000307000b2b00001600001600030700075a00001900001900035a0000160002e50000160003b900001900001900035a0000160003b90000160002e5000f5600001a000016000336000727000019000035000016000336000016000399000ae7000f7a00373300003e00001900030a00001900033a00001600001600039b000037000399000b070000370003b900001900001600030700001a000016000349000016000316000b270000160003db00177a00334b00001600000900000a00035600076700003500001600035600073300000900000c000016000331000746000b8700001a000016000016000387000736000b2b00001a0000160000160003a700001600031a000b36000f5300001a00001600001600033a00070600001a000016000336000038000385000bd700001a000016000306000035000016000356000787000fcf00003500001600031600077a002f4b00001a0000160003a700001600031a000b73007747 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf44_3 : Ruled rep44 [486,477,502,606,636] :=
  done 0x3e00001900001600030700073a00003e00001600003f00036b00001900001900030700078b00001600001900001600030500076b00001900001900030700078b00001900001900030700070e001b32002b3a002fdb00001a00001a00034700003200001a00001600001600035100003400001600038900074500001600030e0013320016e3001bd700003200001a00001a00036b00001a00001600036900077a000ee30013db000032000037000016000367000037000050000016000016000312000726000b9600001a0003990000160003870017d700001600033a0022e300272e005f27 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf44_4 : Ruled rep44 [487,477,502,606,636] :=
  done 0x1600001900001600035a00003e00001900030a0007290000160002e700132b00001600037a00001600000900034700001600032e00001600030b00001a00001600033600071300172700001900001900035a0000370002e70000160003b900001900001a000016000336000016000399000ae7000f7a00001900001900035a0000160002e50000160003b90000190000160002e700077a00177600373300000900000900000a00001600031300001600030b000b36000f2e00003700003700039900001a00001600032e000736000f3300236700003e00001600003700039b00072700001900001a0003070000190000160003070007760000160003db00133a00001a00001a00032a00003700001600039a0007db00001a0000160003450000160000160003870007d700001600033a00133600234700436b (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf44_5 : Ruled rep44 [503,606,636] :=
  done 0xf00001900035900000f0003cf00000f0003d500000900001a00031100000c00000f00038d00070600001a00001600038d000016000306000b0b001b4700000f00000f00031b00077600000900000900038500000900001a000016000306000733000b5b00000900000900035900001a0000160002e600072b00000900001600000900038700075b000009000385000fd700000900001a00033300001600001a0003a700072b00000c00001600031100001600030b00000c00000c0003ad00003000000c00036600078500001600030b00000c00001600033300001600032b000b96001fae00000c00000c0003b500000c00036600000c00001600033300075b00000900000c000016000333000766000b8500000c00000c00001600032b00075b00000900000c00001600032b000766000b8500000c00000c00038500000c00038600000c00001600032b00075b001396002b8e004bd700772600873600a72e00bb67 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf44_6 : Ruled rep44 [564,694,607,636] :=
  done 0x1d00001d00037700001d00036f00001600001600033300001a00001600030a000773000f8f00001600001600032b00001600004a00001600032900074500001600004a00001600032900074500001600036e00004a00001600032b00001600001600032b00076e000f67001f5600001600005400001600001600030b00072e00001600032b000f47001376003f950000160003330000160000160003b700005400001600001600030900072600001600033300001600032900001600001600033300001600032b000b4e001f6700279600001600034b00001600001600001600037300076b000b53000019000032000016000303000727000b93008f97 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf44_7 : Ruled rep44 [565,694,607,636] :=
  done 0x5600001e00003d00003d000373000751000b8f00001e00001600000900001600001600030b00072e00001600032b000f4700004a00004a00001600035600001600032b000b4e000f6700239500003700034b00001600005400001600001600030b00072e0000160003330000160000160002f200001600037a000b2b001b4700001a00001600031200001600035a000b4b002b9600001a0000160002f200001a000016000332000771000f5300003d00003d00037500003e000032000345000795000019000032000016000303000727000b5a001b93008397 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf44_8 : Ruled rep44 [492,502,622,695,607,636] :=
  done 0x1600001600035a0000160003b900001600032700000900001600001600030b000726000b6700001900001900035a0000160003b900001a00001a00034700001600032e000ae700173300003e00001900001900035a00071a00003d00003f00001900035a00076b000bb900001a00001600030600001a00001a000016000306000712000b2500001a00001600030600074500001a00001a00001a00033100005000001600031200001600033a000b0600132500179900330700003f00001900031200003d00003e00036b0007b900001900033a00003d00001600031200001600033a000b07001f4e006b530000160000160003470000540003670000190000160002e700001600001600039900070700003400001600032e00074700173300001900001600030700003400001600030e000727000f5300001600001900001600030700074b00001600001600030b00074700134e00477a (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf44_9 : Ruled rep44 [493,502,622,695,607,636] :=
  done 0x1600001600039900004a0003450000160000160003bb000016000307000b2b00001600001600035a0000160003b900001600032700001600001600030b00074700000900001600032600001600030b000b6700233600001900003e00001600035a0007bb00003700001600036e0000370003bb00003800001600001600032e00075600003700003700001600031200072e000b310017670022e700001900001600001600036b0006e700001600001600001600036b00079900001600001600036b00074e00130700003800001600001a00001600030a000729000b9900003500001600033600003500001600033600076b000f4e001f470000190000160002e700003400001600039900001600035100001600032e000f0700175600577a00873300003e00001900001600030700073a00003700003700001600037a0007bb00003700001600031a00076e00132700003700001a00001600030e00073a000b47002b73 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf44_10 : Ruled rep44 [503,622,695,607,636] :=
  done 0xf00001900035900004c00000c00036e00000f0003b500003800001600036e00075900134700004c00003800035900000c00000c00032e00001600001600032e000759000f5600004c0000380003590007b5001f6700000f00001900035900001500001500032e00000f00000f00032e00001600001600032e00075900004c0003850013b5001b4700000f00001900033900000f00038e00001900035b000f4e003376 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf44_11 : Ruled rep44 [623,695,607,636] :=
  done 0x1400001d00001600035700001600034f000b9b00000c0000160003390000140003de000b9700000c00001600033b00078f00005600003d00037500003d00036d00001d00001600035700001600034f000b7a00001600001a00001600033a00072b00003700001600001a0000160002e6000703000b5a00003700001a00001a00030e00077300003d00001600001600030e00075a00003d00001600033a00074e001376001f27002f4b00001600001600032b00001600001a00001600032e000747000b7300137a004f9700001600001600033100001600032900003700001600033a00075300003700001600033a00074b00001600001600030b00075a00003f00001600001600030500073200001600035a00003700001600035a00072700003700001a00001600030e00073a000b4700237300003e00001600001600030700073a00003700001600033a00072700003700003700001600031600073a000b47001f6b00678f00cfbb (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf44_12 : Ruled rep44 [630,606,637] :=
  done 0x1a00001600036e00001a00038d00001a00035300001a00034b00001a00001a00037600001900001600030700073a00003f000019000016000305000732000019000352000f7100001a00001600033a00072700277300003f00003f00038e00003f00037300001a00001a00003f00038b00001a000345000b93000f070000190000320000160002e300001600001a000016000349000016000316000b4700001600001600039300001a000016000336000016000393000b470013db002303002b07002f3a004b6b00000900001a00033100000900038500000a00003200031300003200001600030300070b000f2600001a0000390003850000390000320002e600072e00001a0000390003a700001a00003200032600076b00003200003200034b00003700001a00035300070300003200003200036b00001a0000160002f6000703000f2e001f5e00001a00003900003200036600001a000032000326000769000f8500001a00001a0000160003860007cf00001a0000160003860007d700001a00001600035600076b001ae3002fad005f2900001a00001a00038900003200032e00003200035e00001a00030300001a00003200037100003200030e000b9e001f73008f2b00ab67 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf44_13 : Ruled rep44 [462,631,606,637] :=
  done 0x900001a00030900000900038500000c000016000313000016000016000303000009000016000366000785000f0b00000c000016000009000016000366000785000b1300001600000900001600039e0000160000160003130006e3000fa700130b0023d7003b2600001a00000900001a00003200032600077100001a000032000326000769001385000009000032000309000032000326000b4e00001a00000900001600036600001a0000320002e6000709000f850013d700001a0000090003a70000090000320002e600076e00001a0000090003a700003200034e00001a00003200030600003200032e000b5300172900001a00000900003200036600001a00003200032600077100001a000032000326000769001785001bd700439b00001a00001a00001a00001a00035300074b000bb700001a0000160002e600001a00036b00001a00001600037b000016000326000b3600172e00001a00001600032600001a00001600032600077300001a00001600032600076e00001a00001a00034e00001a00001600032600077300001a00001a00036b000016000356000b6e001b9b0033d7005ae300d72b (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf44_14 : Ruled rep44 [502,463,631,606,637] :=
  done 0x1a00001a00001900037600001900039e00003f00001900037600001900039e000b3100001a0002e5001b3300001a00001a00003f00030900078d00001a0002e50000190000160002e500077e00172b00001a00000900035e00001600000900034700001600032e000b7e00000900001600032600074500001a00031300001a00001600031600070b00001a00001a00039b00001a000016000306000747000f4b00001a00001a00001600032e00078d000b7300001a00001600001a000016000316000725000b1a00001a00001600031a00073600176b005b27 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf44_15 : Ruled rep44 [503,463,631,606,637] :=
  done 0x1100000f00000f0003b700001900001600001600038d0006e7000b3b00135e00001a00003f00038d00001900035e00001a00001a00034b00070700135b00001100000f00001900001600030700075b000b76000fad00000f00001900001600001a00001600030600074b000b07000f5b00136e00001100000f00001900001600030700075b000b760000110003cf00000f00039e0017d700000900000900000c00033600000c00038d000b7e00000900001a00000900032e00075900001a00038d00000900001600038d00001a00001600030600001a00001600030600075300001a00001600030600074b00176e001f7e002f19003f47 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf44_16 : Ruled rep44 [694,607,637] :=
  done 0x1e00001d00001e00001600032b00077700001e00001600032b00076f00139a00001a00001a00033300001a00032b00001a00001600039a00001a00001600001900034900073a000b6b001353001f8f00001e0003d900001a00001a00032b00001a00000900001600001600030b00072e00001a000309000f4700000900001600001600030b00072600001a000329000f6700239500001a00033300001a00001600039a00003f00001900035a00001a00001a00037300001600001600037300079a000f07001751001f5300001a00001a00037500001a00001a0003750007d900001900001900032700075a00001a00003f00039100001a0003d900001a000032000332000745000019000032000016000303000727000b5a001f95003793008797 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf44_17 : Ruled rep44 [502,622,695,607,637] :=
  done 0x1a00001a00039900001a00032700000900001600037600001a00031100001a000309000f4700000900001600001600030b00072600001a000329000f6700001a00003f00033100001900001900037a00077e00001900001900035a00079e00001a0003b900001a00001a00001600032e00074700001a00037900001a00003700001600035600074e000b67001ae700373300003f00003f00003f00033200076b00001a00001a00001600033200076b000ae500003e00001900001900037a00071a000b7e00003e0000190000160002e700071a000b9e00001a00001600039a0007b900001a00001600030600001a00001a00001600033a000706000b2500001a0000160000160002fa00070600001a0000160003320007510013bb002707005f5300003f00001a00030500001900001600030700073a00001a00003700030e00001a00001600030e00073a000f27001f73 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf44_18 : Ruled rep44 [503,622,695,607,637] :=
  done 0x900000f00039e00000f00001900001600030700075b000b7600001a00001900039e000019000016000327000776000f5900001100000f00001900035b000019000016000327000759000f7600000f0003960017b500000900000900000900032e00001600001600032e00074b000f7600001a00000900033600001600001600032e00001600001600032e00074b000f760017590000110003b5002f4700000900001a00000900033600075900004c00000c00035600000900001600001600030b000726000b3b00134e00000900001a00033300000900000900037600000900001600037600003800001600039600072b000f3900174e001fb5003f67 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf44_19 : Ruled rep44 [623,695,607,637] :=
  done 0x1500001e00001d00001600001600001600030b0006eb000b5700001e00001e0000160003130006f300001600001600030b000016000313000b5600174f00277a00001a00001e00035a00001a00035300001a00034b00001600001600033300001600032b000b7a001b7500001a00001a00034d000016000016000307000037000016000336000747000f3a00176b00001e00001e00001600001600032b00001e000016000309000747000f7600001e00001600001600032b00077600001e00001600033300001e00001600031100074700001600001e000016000309000747000b76001b6e00276f003b9a00001a00001600001600030600072a000b8b004bb900001a00001a00033300001a00032b00001a00001600037a00075300001a00001600037a00074b00001a00001600001600030700073a00001a00001600039a0007b900001a00001a0000160002ee00073a000b47001f7300003f00001600032a00001a00030500003f00001a00030500079700003e00001600001600030700073a000b5e00001a00001600037a00072500001a00003700001600031600073a000b4700336b006f6d011bbb (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled44 : Ruled rep44 [] :=
  (branch 318 (branch 303 (branch 251 (branch 238 (branch 246 leaf44_0
    (branch 235 leaf44_1
    leaf44_2))
    (branch 243 leaf44_3
    leaf44_4))
    leaf44_5)
    (branch 347 (branch 282 leaf44_6
    leaf44_7)
    (branch 311 (branch 251 (branch 246 leaf44_8
    leaf44_9)
    leaf44_10)
    leaf44_11)))
    (branch 303 (branch 315 leaf44_12
    (branch 231 leaf44_13
    (branch 251 leaf44_14
    leaf44_15)))
    (branch 347 leaf44_16
    (branch 311 (branch 251 leaf44_17
    leaf44_18)
    leaf44_19))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf45_0 : Ruled rep45 [] :=
  done 0x0 (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled45 : Ruled rep45 [] :=
  leaf45_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf46_0 : Ruled rep46 [] :=
  done 0x0 (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled46 : Ruled rep46 [] :=
  leaf46_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf47_0 : Ruled rep47 [636,622] :=
  done 0x1000000f00003400001600030600077b00003400001600030600076700139500000f00001600037b000016000367000b8e00001200001600032600078700001a0000160000160003a7000726000006000006000331000032000016000303000732000032000393001346001f9b00001a000006000032000016000303000733000b4e00003400003200035100003200034e000b73001bbb00000f00001a00001600032600078700001a0000160000060000060000060002f1000713000bab0000160000160000060003660007a700000600000600031100001600000600038b000731000f2a001b26002b2e00001600000600038b00078e00003400003200001600030300072e00003200001a00030300003200032e000b31001753004f9b005bb5 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf47_1 : Ruled rep47 [637,622] :=
  done 0x12000012000006000032000016000303000732000b460000060000320003530007660017a700001a00001600001600001600037600078b000b4e000006000006000389000006000032000352000766000f6e00001a00003200034e00075100001a00003200034e00001a00003200034e00003200037e000b5100001a00003200035e000771001b73000037000006000032000016000303000733000b4e00003400003200034e000032000351000bb3001b9e005fbb00001100000f00001600036700001600037b000b9e00001a00038700001a00001a00001a00001600034a00078700001a00001a00038700079900138b00001a00001200000600000600033300074e000b69000f7e00001a00001a00036900003200034e00001a00003200032600001a0003bb00003200035e000f51001b5300439b0057b5 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf47_2 : Ruled rep47 [623] :=
  done 0x1200001a0000160000060000060003320007ab000032000373000f4a00000600003200035300076a001bbb00001300000f00001600036700001600037b000b970000160000060000320003730007ab000b9b001bae (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled47 : Ruled rep47 [] :=
  (branch 311 (branch 318 leaf47_0
    leaf47_1)
    leaf47_2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf48_0 : Ruled rep48 [] :=
  done 0x0 (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled48 : Ruled rep48 [] :=
  leaf48_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf49_0 : Ruled rep49 [476,606,636] :=
  done 0x1600001a00001600033a00075300001a00001600030a00001600035a000b4700001a00001600035600077300001a00001a00030a00001a00033a00004500038d00001600001a00039700003d00001600031a000747000f5600001600001600001600038d000016000336000b73000f5a00001a00001600033a00003d00001600001a00032500078d00001600031a000f2600174900474b00003200001a00001a00039500001a000349000ae300003200003500001600038d00001600034900001600031600003500003500038a000016000349000016000316000fdb001ee300233a00336b00001600001600039700003d00001600033a00075300003d00003d00033300001600031a000b4700003200003d00001600030a00001600003d00032500001600034500001600031a000f8d00001600033a001ae3001f67003b76 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf49_1 : Ruled rep49 [477,606,636] :=
  done 0x1600001600032b00001600032700001600033300001a00001600033a00074b00001a00001600038d00001600033a000b4700003700001a00038d00001a00001600032e00073a000f6700001a00001600038d00001600033a00001a00001a00001600030e00071a000b6700003700003700034900001a0003d70000370000160000370003470007970000370003db00001600033600133a001f6b00375300001a00003700034b00003200001600003700034b0006e3000bdb00001a00001a00034b00003200003800003800036b00001600001600035100001600030e000b760012e30017db001f9a00003200001a00001a00039500001a00036b000ae300001a00001a00036700003200036b000b7600001a00003200035100001a00001a000351000703000fdb0000320000500000500003670006e300003200003400001a00001600030600076700001600036b00001600001600034b000016000351000bdb001ae3001f7a002b960057d700001a00003200034900003200001a00001a00038b000703000bdb000032000016000303000736001b2e00a773 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf49_2 : Ruled rep49 [694,607,636] :=
  done 0x1600001600036700003700001600039600003700001600039600075100003700001600033600078e00175300003700001a00001600035600072e000b7300001600003200036b00003200032e000b9300001600001600036700001a00001600033600076b00003800003800033200001600037600001600001a0003510007b900003500001a00036b000016000316000b2e001f7300001a00003200036b00003200032e000b93003b9a (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf49_3 : Ruled rep49 [622,695,607,636] :=
  done 0x1600001600037500001600032b00001600001600039b00073300003700003700003700033a00076700001600004500036700003500001600033600075a00001600001600033a00075600176e00003700001600033200075100001a00001a00036700003800039500003500001600033600074e00003700001600033600075100001600001600001600035100079500001600032e000f56002b7a00575300003700003700030e00003700001600033600072e000f7300001600001600034700001600001600039b00073300001600001a00001a00001600033a00070e000b2b000f5300001a00001a00034b00001600032e000b73002b76 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf49_4 : Ruled rep49 [623,695,607,636] :=
  done 0x1400001600039b00001600039700001600038f00001600001a000379000016000016000351000016000349000bb900001600001a00032700001600001600034b000016000327000b36000016000016000351000016000349000bb9001f5a00003700001a00001600030e000736000b7300003700003700001600033a000736000b6b00001600001600001600038f00075300001600001600031200001a000016000312000725000f4b00001600036b00001a00001a00001600030a0007360000160000160000160002e6000703000b2e00174700001600001600035300001600034b00001a00001600030e00074700001600036b00175600001600001a00001600031600074b000016000016000016000316000733000b4700001a000016000312000016000336000b5300234e00737a00bfbb (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf49_5 : Ruled rep49 [686,462,606,637] :=
  done 0x1a00003200035600001a00001a00001a00003200034a00003200036e000b65000f8b0013cf00001a00003200033600001a00003200032e00003200037e000bcf00138500001a00003200036600001a00003200034600001a00001a00003200034a000789000bcf00136500001a00001a00003200035e000773000b8500001a00001a00003200034600076500001a00001a00003200034e000769000b9100001a00001a00003200035e000773000b850023db004bb500001a00001a00031a00001a00038b000ae300003200001a00001600031a00001600038b000ae300001a00001a0000160003b300074500001a00001600031a00001600038b000016000385000f2e001b03002b9e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf49_6 : Ruled rep49 [687,462,606,637] :=
  done 0x1a00001a00035300003200032e00001a0000160002ea00001a00001a00031a00001600001a00032500001600034500001600031a000f4e00178d001ee300001a00001a00003200034600078900001a00001a00003200035a00076b00003200032e000f93001bdb00001a00001a00003200034e00078b00001a00001a00031a00001a00038b000ae300001a00001a00001a00003200035a00076b000b9300001a00003200035e00078b0017db002fad00001a00003200034500003200031a00003700003700003700034500078d00001a00001600035100077a00001600001a00001a00035100079700001600001a000325000016000345000b8d00001600031a001b2e002f03003b9e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf49_7 : Ruled rep49 [463,606,637] :=
  done 0x1a00001a00033300001a00032b00001a00032700001a00001a00036d00075300001a00001a00001a000395000797000b4b00001a0000160002fa00074700001a00001a0002fa00001a00001600031600073a000f6b00001a00001a00034b00001a00001600033600072e00001a00001600033200001600035600001a00001600035200078b0013db002373 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf49_8 : Ruled rep49 [607,637] :=
  done 0x1500001a00001a00001a00035300001a00034b000b7900001600001600034700001600001600038f00075300001a00001600031200001a000016000312000725000f4b001f7a00001a00003700001600031600070e000b7300001a00003700001600031600073a000b6b0047bb00001a00001a00032b00001a00032700001a00001a00037500073300001a00001a00001a00003700033a00076700001a00001600001600033a00070e000b7600172b00001a00001600030600001a000016000336000751000fbb002b5300001a00003700001600030e00073600001a00001a00034b00001a00001600030e000736000fbb001b73005bb700001a00001a00034b00001a00001600039600075300001a00001600033200076b00001a00001a00036b00001a00031200001a00001600032600077600137300001a00001600033200078b00001a00003200033200001a00001600034e00070300003200001a0000160002ea000703000b7a001b93004fdb (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled49 : Ruled rep49 [] :=
  (branch 318 (branch 303 (branch 238 leaf49_0
    leaf49_1)
    (branch 347 leaf49_2
    (branch 311 leaf49_3
    leaf49_4)))
    (branch 303 (branch 231 (branch 343 leaf49_5
    leaf49_6)
    leaf49_7)
    leaf49_8))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf50_0 : Ruled rep50 [] :=
  done 0x0 (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled50 : Ruled rep50 [] :=
  leaf50_0

set_option maxHeartbeats 3000000 in
theorem impossible (x : Instance 4) : False := by
  obtain ⟨m,hm,⟨c⟩⟩ := normalize x
  have hv : Valid c (walk m []) := initial_ok c
  simp only [reps,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ruled0 c hv
  · exact ruled1 c hv
  · exact ruled2 c hv
  · exact ruled3 c hv
  · exact ruled4 c hv
  · exact ruled5 c hv
  · exact ruled6 c hv
  · exact ruled7 c hv
  · exact ruled8 c hv
  · exact ruled9 c hv
  · exact ruled10 c hv
  · exact ruled11 c hv
  · exact ruled12 c hv
  · exact ruled13 c hv
  · exact ruled14 c hv
  · exact ruled15 c hv
  · exact ruled16 c hv
  · exact ruled17 c hv
  · exact ruled18 c hv
  · exact ruled19 c hv
  · exact ruled20 c hv
  · exact ruled21 c hv
  · exact ruled22 c hv
  · exact ruled23 c hv
  · exact ruled24 c hv
  · exact ruled25 c hv
  · exact ruled26 c hv
  · exact ruled27 c hv
  · exact ruled28 c hv
  · exact ruled29 c hv
  · exact ruled30 c hv
  · exact ruled31 c hv
  · exact ruled32 c hv
  · exact ruled33 c hv
  · exact ruled34 c hv
  · exact ruled35 c hv
  · exact ruled36 c hv
  · exact ruled37 c hv
  · exact ruled38 c hv
  · exact ruled39 c hv
  · exact ruled40 c hv
  · exact ruled41 c hv
  · exact ruled42 c hv
  · exact ruled43 c hv
  · exact ruled44 c hv
  · exact ruled45 c hv
  · exact ruled46 c hv
  · exact ruled47 c hv
  · exact ruled48 c hv
  · exact ruled49 c hv
  · exact ruled50 c hv


-- Simulation on six points.
abbrev Pt := Fin 7
abbrev Sub7 := Finset Pt
abbrev Map7 := Pt → Pt

-- Relabel an arbitrary six-element set. The inverse of the embedding
-- is only used at points of its range.
private lemma transfer (no : Instance 4 → False) (A : Sub7) (ca : A.card = 6)
    (q : Pt) (qa : q ∈ A) (D : Sub7 → ℕ)
    (top : D A = 11) (mono : Monotone D)
    (zero : ∀ X, q ∉ X → D X = 0)
    (lower : ∀ X, q ∈ X → 4 < X.card → 2 ≤ D X)
    (pair : ∀ X, X.card ≤ 2 → D X ≤ 3)
    (triple : ∀ X, X.card ≤ 3 → D X ≤ 8)
    (good : Map7 → Prop)
    (into : ∀ f, good f → ∀ x ∈ A, f x ∈ A)
    (step : ∀ f, good f → ∀ X ⊆ A, D X ≤ D (X.image f) + 1)
    (anc : ∃ f, good f ∧ 4 ≤ (A.image f).card ∧ f q ≠ q ∧
      (A.filter fun x => f x ≠ q).card = 4)
    (esc : ∀ C : Finset Sub7, C.Nonempty → (∀ X ∈ C, q ∈ X ∧ X ⊆ A) →
      ∃ X ∈ C, ∃ f, good f ∧ X.image f ∉ C) : False := by
  classical
  let e := Fintype.equivFinOfCardEq (show Fintype.card (↥A) = 6 by simp [ca])
  let j := fun x : State => (e.symm x).val
  have inj : Function.Injective j := fun _ _ h => e.symm.injective (Subtype.ext h)
  have inside (x) : j x ∈ A := (e.symm x).property
  have sub (X : Sub) : X.image j ⊆ A := by
    intro y hy
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hy
    exact inside x
  have eq : Finset.univ.image j = A := Finset.eq_of_subset_of_card_le (sub _)
    (by rw [Finset.card_image_of_injective _ inj]; simp [ca])
  obtain ⟨r,_,jr⟩ := Finset.mem_image.mp (eq.symm ▸ qa : q ∈ Finset.univ.image j)
  let g := fun (f : Map7) (x : State) => Function.invFun j (f (j x))
  have left (f) (hf : good f) (x) : j (g f x) = f (j x) := by
    have h := into f hf (j x) (inside x)
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (eq.symm ▸ h : f (j x) ∈ Finset.univ.image j)
    exact Function.invFun_eq ⟨i,hi⟩
  have commute (f) (hf : good f) (X : Sub) :
      (X.image (g f)).image j = (X.image j).image f := by
    rw [Finset.image_image,Finset.image_image]
    exact Finset.image_congr fun x _ => left f hf x
  have anchor (f) (hf : good f) (x) : g f x = r ↔ f (j x) = q := by
    rw [← left f hf,← jr,inj.eq_iff]
  obtain ⟨m,hm,rk,mv,size⟩ := anc
  apply no
  refine ⟨r,g m,fun X => D (X.image j),fun X => (mono (sub X)).trans top.le,
    by rw [eq]; exact top,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro X n
    apply zero
    intro h
    obtain ⟨x,hx,he⟩ := Finset.mem_image.mp h
    exact n (inj (he.trans jr.symm) ▸ hx)
  · intro X hx c
    apply lower _ (jr ▸ Finset.mem_image_of_mem j hx)
    rwa [Finset.card_image_of_injective _ inj]
  · exact fun _ _ h => mono (Finset.image_mono j h)
  · exact fun X h => pair _ (Finset.card_image_le.trans h)
  · exact fun X h => triple _ (Finset.card_image_le.trans h)
  · have h := commute m hm Finset.univ
    rw [eq] at h
    rwa [← h,Finset.card_image_of_injective _ inj] at rk
  · exact fun h => mv (jr ▸ (anchor m hm r).1 h)
  · have h : (Finset.univ.filter (fun x => g m x ≠ r)).image j =
        A.filter (fun x => m x ≠ q) := by
      ext y
      constructor
      · intro h
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
        exact Finset.mem_filter.mpr ⟨inside x,mt (anchor m hm x).2 (Finset.mem_filter.mp hx).2⟩
      · intro h
        obtain ⟨hy,hn⟩ := Finset.mem_filter.mp h
        obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp (eq.symm ▸ hy : y ∈ Finset.univ.image j)
        exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,mt (anchor m hm x).1 hn⟩,rfl⟩
    rwa [← h,Finset.card_image_of_injective _ inj] at size
  · intro X
    rw [commute m hm]
    exact step m hm _ (sub X)
  · intro C ne through
    let h := fun X : Sub => X.image j
    obtain ⟨Y,hy,f,hf,out⟩ := esc (C.image h) (ne.image _) (by
      intro X hx
      obtain ⟨Z,hz,rfl⟩ := Finset.mem_image.mp hx
      exact ⟨jr ▸ Finset.mem_image_of_mem j (through Z hz),sub Z⟩)
    obtain ⟨X,hx,rfl⟩ := Finset.mem_image.mp hy
    refine ⟨X,hx,g f,fun T => ?_,fun k => out ?_⟩
    · rw [commute f hf]
      exact step f hf _ (sub T)
    · exact Finset.mem_image.mpr ⟨_,k,commute f hf X⟩

def Sim (q t : Pt) (P A : Sub7) (f g : Map7) : Prop :=
  (∀ x ∈ A, g x ∈ A) ∧
  ∀ X ⊆ A, q ∈ X → P ⊆ (insert t X).image f →
    q ∈ X.image g ∧ (insert t X).image f ⊆ insert t (X.image g)

def Double (P : Sub7) (f : Map7) : Prop :=
  ∀ p ∈ P, p ∉ P.image f → (Finset.univ.filter fun x => f x = p).card = 2

variable {q t : Pt} {P A : Sub7} {f g : Map7}

private lemma large_set (ep : P = {q,t}) (ea : A = Finset.univ.erase t)
    (h : Double P f) (X : Sub7) (sub : X ⊆ A) (qx : q ∈ X) (cx : 5 ≤ X.card) :
    P ⊆ (insert t X).image f := by
  have nt : t ∉ X := fun k => by have := sub k; simp [ea] at this
  have px : P ⊆ insert t X := by rw [ep]; exact Finset.insert_subset (Finset.mem_insert_of_mem qx) (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))
  intro p hp
  by_contra out
  have c := h p hp (fun e => out (Finset.image_mono f px e))
  let F := Finset.univ.filter fun x => f x = p
  have inc : insert t X ⊆ Finset.univ \ F := by
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun e =>
      out (Finset.mem_image.mpr ⟨x,hx,(Finset.mem_filter.mp e).2⟩)⟩
  have l := Finset.card_le_card inc
  rw [Finset.card_insert_of_notMem nt,Finset.card_sdiff_of_subset
    (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin] at l
  change F.card = 2 at c
  omega

-- If P is preserved, simply identify its two elements.
private lemma preserve (qt : q ≠ t) (ep : P = {q,t}) (ea : A = Finset.univ.erase t)
    (h : P ⊆ P.image f) :
    ∃ g, Sim q t P A f g ∧ ∀ X : Sub7, q ∈ X →
      (insert t X).image f = insert t (X.image g) := by
  have eq := Finset.eq_of_subset_of_card_le h Finset.card_image_le
  let g := fun x => if f x = t then q else f x
  have qa : f q ∈ P := eq.symm ▸ Finset.mem_image_of_mem f
    (show q ∈ P by simp [ep])
  have gq : g q = q := by
    simp only [ep,Finset.mem_insert,Finset.mem_singleton] at qa
    rcases qa with e | e <;> simp [g,e]
  have same (X : Sub7) (qx : q ∈ X) :
      (insert t X).image f = insert t (X.image g) := by
    have pi : P ⊆ (insert t X).image f :=
      h.trans (Finset.image_mono f (by rw [ep]; exact Finset.insert_subset (Finset.mem_insert_of_mem qx) (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))))
    have pj : P ⊆ insert t (X.image g) := by
      rw [ep]
      exact Finset.insert_subset (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨q,qx,gq⟩)) (Finset.singleton_subset_iff.mpr
          (Finset.mem_insert_self _ _))
    ext y
    constructor
    · intro hh
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hh
      rcases Finset.mem_insert.mp hx with e | e
      · subst x
        exact pj (eq.symm ▸ Finset.mem_image_of_mem f (show t ∈ P by simp [ep]))
      · by_cases a : f x = t
        · exact Finset.mem_insert.mpr (.inl a)
        · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨x,e,by simp [g,a]⟩)
    · intro hh
      rcases Finset.mem_insert.mp hh with e | e
      · subst y; exact pi (by simp [ep])
      · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp e
        unfold g
        split
        · exact pi (by simp [ep])
        · exact Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem hx)
  refine ⟨g,⟨?_,?_⟩,same⟩
  · intro x hx
    simp only [ea,Finset.mem_erase,Finset.mem_univ,and_true,g]
    split
    · exact qt
    · assumption
  · intro X _ hX _
    exact ⟨Finset.mem_image.mpr ⟨q,hX,gq⟩,(same X hX).le⟩

-- Replace the two states by q. A missing coordinate p is represented by q.
-- The other coordinate is available to carry a second external output.
private lemma redirect (qt : q ≠ t) (ep : P = {q,t}) (ea : A = Finset.univ.erase t)
    (h : Double P f) (p : Pt) (hp : p ∈ P) (miss : p ∉ P.image f)
    (Z : Sub7) (inc : P.image f ⊆ Z) (b₀ : Pt) (bZ : b₀ ∈ Z) (bo : b₀ ∉ P) :
    ∃ g, Sim q t P A f g ∧ g q ≠ q ∧ (A.filter fun x => g x ≠ q).card = 4 ∧
      (∀ X : Sub7, q ∈ X → (q ∈ X.image g ↔ p ∈ (insert t X).image f)) ∧
      (∀ X : Sub7, P ⊆ Z → (insert t X).image f ⊆ Z → X.image g ⊆ Z) := by
  have qp : q ∈ P := by simp [ep]
  have tp : t ∈ P := by simp [ep]
  have fq : f q ∈ Z := inc (Finset.mem_image_of_mem _ qp)
  have ft : f t ∈ Z := inc (Finset.mem_image_of_mem _ tp)
  obtain ⟨b,c,bn,cn,bz,cz,cover⟩ : ∃ b c, b ∉ P ∧ c ∉ P ∧ b ∈ Z ∧ c ∈ Z ∧
      ∀ x ∈ P, f x ∉ P → f x = b ∨ (f x = c ∧ ∀ z ∈ P, f z ∉ P) := by
    by_cases hq : f q ∈ P
    · by_cases ht : f t ∈ P
      · refine ⟨b₀,b₀,bo,bo,bZ,bZ,?_⟩
        intro x hx no
        simp only [ep,Finset.mem_insert,Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> contradiction
      · refine ⟨f t,f t,ht,ht,ft,ft,?_⟩
        intro x hx no
        simp only [ep,Finset.mem_insert,Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · contradiction
        · exact .inl rfl
    · by_cases ht : f t ∈ P
      · refine ⟨f q,f q,hq,hq,fq,fq,?_⟩
        intro x hx no
        simp only [ep,Finset.mem_insert,Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact .inl rfl
        · contradiction
      · refine ⟨f q,f t,hq,ht,fq,ft,?_⟩
        intro x hx _
        simp only [ep,Finset.mem_insert,Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact .inl rfl
        · refine .inr ⟨rfl,?_⟩
          intro z hz
          simp only [ep,Finset.mem_insert,Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
  let g := fun x => if x ∈ P then b else if f x = p then q else if f x ∈ P then c else f x
  have bq : b ≠ q := fun e => bn (e.symm ▸ qp)
  have cq : c ≠ q := fun e => cn (e.symm ▸ qp)
  have pred (x) : g x = q ↔ f x = p := by
    by_cases hx : x ∈ P
    · have hn : f x ≠ p := fun e => miss (Finset.mem_image.mpr ⟨x,hx,e⟩)
      simp [g,hx,bq,hn]
    · by_cases hf : f x = p
      · simp [g,hx,hf]
      · by_cases h' : f x ∈ P
        · simp [g,hx,hf,h',cq]
        · have nq : f x ≠ q := fun e => h' (e.symm ▸ qp)
          simp [g,hx,hf,h',nq]
  have char (X : Sub7) : q ∈ X.image g ↔ p ∈ (insert t X).image f := by
    have nt : f t ≠ p := fun e => miss (Finset.mem_image.mpr ⟨t,tp,e⟩)
    simp only [Finset.image_insert,Finset.mem_insert,Finset.mem_image,pred,nt.symm,false_or]
  have inA (x) : g x ∈ A := by
    rw [ea,Finset.mem_erase]
    refine ⟨?_,Finset.mem_univ _⟩
    unfold g
    split
    · exact fun e => bn (e.symm ▸ tp)
    · split
      · exact qt
      · split
        · exact fun e => cn (e.symm ▸ tp)
        next n => exact fun e => n (e.symm ▸ tp)
  refine ⟨g,⟨fun x _ => inA x,?_⟩,by simp [g,qp,bq],?_,fun X _ => char X,?_⟩
  · intro X _ qx full
    have qg := (char X).2 (full hp)
    have pi : P ⊆ insert t (X.image g) := by rw [ep]; exact Finset.insert_subset (Finset.mem_insert_of_mem qg) (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))
    refine ⟨qg,?_⟩
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    by_cases h' : f x ∈ P
    · exact pi h'
    apply Finset.mem_insert_of_mem
    by_cases xp : x ∈ P
    · rcases cover x xp h' with e | ⟨e,none⟩
      · exact Finset.mem_image.mpr ⟨q,qx,by simp [g,qp,e]⟩
      · obtain ⟨s,sp,ne⟩ : ∃ s ∈ P, s ≠ p := by
          by_cases a : q = p
          · exact ⟨t,tp,by rw [← a]; exact qt.symm⟩
          · exact ⟨q,qp,a⟩
        obtain ⟨z,hz,hzs⟩ := Finset.mem_image.mp (full sp)
        have np : z ∉ P := fun a => none z a (hzs.symm ▸ sp)
        have zx := (Finset.mem_insert.mp hz).resolve_left
          (show z ≠ t from fun a => np (a.symm ▸ tp))
        exact Finset.mem_image.mpr ⟨z,zx,by simp [g,np,hzs,ne,sp,e]⟩
    · have nx := (Finset.mem_insert.mp hx).resolve_left
        (show x ≠ t from fun e => xp (e.symm ▸ tp))
      have np : f x ≠ p := fun e => h' (e.symm ▸ hp)
      exact Finset.mem_image.mpr ⟨x,nx,by simp [g,xp,h',np]⟩
  · have he : A.filter (fun x => g x = q) = Finset.univ.filter (fun x => f x = p) := by
      ext x
      simp only [Finset.mem_filter,pred,ea,Finset.mem_erase,Finset.mem_univ,and_true,true_and]
      exact and_iff_right_of_imp fun a e => miss (Finset.mem_image.mpr ⟨x,e.symm ▸ tp,a⟩)
    have hc := Finset.card_filter_add_card_filter_not (s := A) (fun x => g x = q)
    rw [he,h p hp miss,ea,Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ,Fintype.card_fin] at hc
    rw [ea]
    exact Nat.add_left_cancel hc
  · intro X pz sub y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    unfold g
    split
    · exact bz
    · split
      · exact pz qp
      · split
        · exact cz
        · exact sub (Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem hx))

private lemma move_out (qt : q ≠ t) (ep : P = {q,t}) (ea : A = Finset.univ.erase t)
    (h : Double P f) (p : Pt) (hp : p ∈ P) (miss : p ∉ P.image f)
    (X : Sub7) (xA : X ⊆ A) (qx : q ∈ X) (C : Finset Sub7)
    (xc : X ∈ C) (through : ∀ X ∈ C, q ∈ X)
    (out : (insert t X).image f ∉ C.image (insert t))
    (which : p ∈ (insert t X).image f → P ⊆ (insert t X).image f) :
    ∃ Y ∈ C, ∃ g, Sim q t P A f g ∧ Y.image g ∉ C := by
  let T := (insert t X).image f
  have px : P ⊆ insert t X := by
    rw [ep]
    exact Finset.insert_subset (Finset.mem_insert_of_mem qx)
      (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))
  have pt : P.image f ⊆ T := Finset.image_mono f px
  by_cases ex : ∃ y ∈ T, y ∉ P
  · obtain ⟨b,hb,bn⟩ := ex
    obtain ⟨g,s,_,_,char,sub⟩ := redirect qt ep ea h p hp miss T pt b hb bn
    refine ⟨X,xc,g,s,fun c => out (Finset.mem_image.mpr ⟨_,c,?_⟩)⟩
    have full := which ((char X qx).1 (through _ c))
    exact Finset.Subset.antisymm
      (Finset.insert_subset (full (by simp [ep])) (sub X full (Finset.Subset.refl _)))
      (s.2 X xA qx full).2
  · have tp : T ⊆ P := fun y hy => by_contra fun n => ex ⟨y,hy,n⟩
    let E := Finset.univ.filter fun x => f x = p
    have cp : P.card = 2 := by rw [ep,Finset.card_pair qt]
    have ce : E.card = 2 := h p hp miss
    have c : (P ∪ E).card ≤ 4 :=
      (Finset.card_union_le P E).trans (by omega)
    obtain ⟨b,_,bn⟩ := Finset.exists_of_ssubset (show P ∪ E ⊂ Finset.univ from
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _,fun e => by
        rw [e,Finset.card_univ,Fintype.card_fin] at c; omega⟩)
    have bp : b ∉ P := fun k => bn (Finset.mem_union.mpr (.inl k))
    have be : f b ≠ p := fun e => bn (Finset.mem_union.mpr
      (.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩)))
    let Z := insert b P
    have pz : P ⊆ Z := Finset.subset_insert _ _
    obtain ⟨g,s,_,_,char,sub⟩ := redirect qt ep ea h p hp miss Z
      (pt.trans (tp.trans pz)) b (Finset.mem_insert_self _ _) bp
    by_cases hx : X.image g ∈ C
    · refine ⟨_,hx,g,s,fun hc => ?_⟩
      have h' := (char _ (through _ hx)).1 (through _ hc)
      obtain ⟨y,hy,ey⟩ := Finset.mem_image.mp h'
      have inside : insert t (X.image g) ⊆ Z :=
        Finset.insert_subset (pz (by simp [ep])) (sub X pz (tp.trans pz))
      rcases Finset.mem_insert.mp (inside hy) with yb | yp
      · subst y; exact be ey
      · exact miss (Finset.mem_image.mpr ⟨y,yp,ey⟩)
    · exact ⟨X,xc,g,s,hx⟩

-- The simulating maps need not come from a fixed choice of representatives.
-- Each nonempty family through q must have an outgoing edge.
private lemma sim_escape (qt : q ≠ t) (ep : P = {q,t}) (ea : A = Finset.univ.erase t)
    (L : Map7 → Prop) (twice : ∀ f, L f → Double P f)
    (esc : ∀ C : Finset Sub7, C.Nonempty → (∀ X ∈ C, q ∈ X) →
      ∃ X ∈ C, ∃ f, L f ∧ X.image f ∉ C)
    (C : Finset Sub7) (ne : C.Nonempty) (good : ∀ X ∈ C, q ∈ X ∧ X ⊆ A) :
    ∃ X ∈ C, ∃ g, (∃ f, L f ∧ Sim q t P A f g) ∧ X.image g ∉ C := by
  have th (X) (h : X ∈ C) := (good X h).1
  obtain ⟨T,hT,f,hf,out⟩ := esc (C.image (insert t)) (ne.image _) (by
    intro T hT
    obtain ⟨X,hX,rfl⟩ := Finset.mem_image.mp hT
    exact Finset.mem_insert_of_mem (th X hX))
  obtain ⟨X,hx,rfl⟩ := Finset.mem_image.mp hT
  obtain ⟨qx,xA⟩ := good X hx
  by_cases h : P ⊆ P.image f
  · obtain ⟨g,s,e⟩ := preserve qt ep ea h
    exact ⟨X,hx,g,⟨f,hf,s⟩,fun k => out (Finset.mem_image.mpr ⟨_,k,(e X qx).symm⟩)⟩
  have px : P ⊆ insert t X := by
    rw [ep]
    exact Finset.insert_subset (Finset.mem_insert_of_mem qx)
      (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))
  obtain ⟨p,hp,miss,w⟩ : ∃ p ∈ P, p ∉ P.image f ∧
      (p ∈ (insert t X).image f → P ⊆ (insert t X).image f) := by
    by_cases a : P ⊆ (insert t X).image f
    · obtain ⟨p,hp,hp'⟩ := Finset.not_subset.mp h
      exact ⟨p,hp,hp',fun _ => a⟩
    · obtain ⟨p,hp,hp'⟩ := Finset.not_subset.mp a
      exact ⟨p,hp,fun e => hp' (Finset.image_mono f px e),fun e => (hp' e).elim⟩
  obtain ⟨Y,hy,g,s,o⟩ := move_out qt ep ea (twice f hf) p hp miss X xA qx C hx th out w
  exact ⟨Y,hy,g,⟨f,hf,s⟩,o⟩

-- Shifted costs on the seven points vanish unless both mandatory points
-- occur. On the six-point set put a floor of one on sets through q and
-- two above size four. The double fibres justify the second floor.
lemma collapse (no : Instance 4 → False)
    (qt : q ≠ t) (ep : P = {q,t})
    (a : Sub7 → ℕ) (L : Map7 → Prop)
    (top : a Finset.univ = 11) (mono : Monotone a)
    (tri : ∀ X : Sub7, X.card ≤ 3 → a X ≤ 2)
    (four : ∀ X : Sub7, X.card ≤ 4 → a X ≤ 7)
    (rk : ∀ f, L f → 5 ≤ (Finset.univ.image f).card)
    (twice : ∀ f, L f → Double P f)
    (retain : ∀ f, L f → ∀ X, 0 < a X → P ⊆ X.image f)
    (valid : ∀ f, L f → ∀ X, a X ≤ 1 + a (X.image f))
    (loss : ∃ m, L m ∧ ∃ p ∈ P, p ∉ P.image m)
    (esc : ∀ C : Finset Sub7, C.Nonempty → (∀ X ∈ C, q ∈ X) →
      ∃ X ∈ C, ∃ f, L f ∧ X.image f ∉ C) : False := by
  let A : Sub7 := Finset.univ.erase t
  have ca : A.card = 6 := by simp [A]
  have qa : q ∈ A := by simp [A,qt]
  have whole : insert t A = Finset.univ := Finset.insert_erase (Finset.mem_univ _)
  let D := fun X : Sub7 =>
    if q ∈ X then max (a (insert t X)) (if 4 < X.card then 2 else 1) else 0
  let good := fun g => ∃ f, L f ∧ Sim q t P A f g
  have dm : Monotone D := by
    intro X Y sub
    unfold D
    by_cases h : q ∈ X
    · rw [if_pos h,if_pos (sub h)]
      have c := Finset.card_le_card sub
      have e := mono (Finset.insert_subset_insert t sub)
      split_ifs <;> omega
    · rw [if_neg h]
      exact Nat.zero_le _
  have steps (g) (hg : good g) (X) (sx : X ⊆ A) : D X ≤ D (X.image g) + 1 := by
    obtain ⟨f,hf,sim⟩ := hg
    by_cases hq : q ∈ X
    · by_cases cover : P ⊆ (insert t X).image f
      · obtain ⟨qg,inc⟩ := sim.2 X sx hq cover
        have h1 := valid f hf (insert t X)
        have h2 := mono inc
        unfold D
        rw [if_pos hq,if_pos qg]
        split_ifs <;> omega
      · have h0 : a (insert t X) = 0 :=
          Nat.eq_zero_of_not_pos (fun h => cover (retain f hf _ h))
        have small : ¬ 4 < X.card := fun h =>
          cover (large_set ep (show A = Finset.univ.erase t from rfl) (twice f hf) X sx hq h)
        unfold D
        rw [if_pos hq,if_neg small,h0]
        omega
    · simp [D,hq]
  have anc : ∃ g, good g ∧ 4 ≤ (A.image g).card ∧ g q ≠ q ∧
      (A.filter fun x => g x ≠ q).card = 4 := by
    obtain ⟨m,hm,p,hp,miss⟩ := loss
    obtain ⟨b,_,bn⟩ := Finset.exists_of_ssubset (show P ⊂ Finset.univ from
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _,fun e => by
        have c : P.card = 2 := ep ▸ Finset.card_pair qt
        rw [e] at c; simp at c⟩)
    obtain ⟨g,s,mv,n,_⟩ := redirect qt ep (show A = Finset.univ.erase t from rfl)
      (twice m hm) p hp miss Finset.univ (Finset.subset_univ _) b (Finset.mem_univ _) bn
    have full : P ⊆ (insert t A).image m := by
      rw [whole]
      exact retain m hm _ (by omega)
    have h := Finset.card_le_card (s.2 A (Finset.Subset.refl _) qa full).2
    rw [whole] at h
    have := rk m hm
    have := Finset.card_insert_le t (A.image g)
    exact ⟨g,⟨m,hm,s⟩,by omega,mv,n⟩
  apply transfer no A ca q qa D _ dm _ _ _ _ good _ steps anc
    (sim_escape qt ep rfl L twice esc)
  · simp [D,qa,whole,top,ca]
  · intro X h
    simp [D,h]
  · intro X h c
    simp [D,h,c]
  · intro X h
    have c := Finset.card_insert_le t X
    have := tri (insert t X) (by omega)
    unfold D
    split_ifs <;> omega
  · intro X h
    have c := Finset.card_insert_le t X
    have := four (insert t X) (by omega)
    unfold D
    split_ifs <;> omega
  · intro g hg
    obtain ⟨_,_,s⟩ := hg
    exact s.1

end SevenQuotient

/-!
# A mandatory pair in the seven-state problem

Credit: @yizhizhangxiu. Parent #356291. This develops the row space
method of @Qwert-ly (#353551) for a set of mandatory coordinates.

If some letter has a unique preimage t at q, every set of cost at
least two contains P = {q,t}. A small inverse image outside P at a
point of P further restricts these sets. In particular, if the preimage
is a singleton then one more coordinate is mandatory from cost three on.

For a fixed size r above the number of mandatory points, the maximum
cost increases by at most the number of free coordinates. The proof
works with spans of indicators of high-cost sets. Equality of consecutive
spans gives an invariant linear space, whose supports would contradict
the escape condition on pairs.

A third mandatory coordinate is impossible. It would force rank at
least six, and all singular maps would have the same two-point fibre.
Two successive drops of a five-set would require three different sets
on which a certain composite has the same image. This is impossible
because that composite is injective off either of two points.

Consequently a point missing from the image of P has exactly two
external preimages. This allows the simulation above.
-/

namespace SevenGeometry

private lemma escape (q : Fin 7) (L : (Fin 7 → Fin 7) → Prop)
    (cuts : ∀ r, ∀ C : Finset (Fin 7 × Fin 7), C.Nonempty → (r,r) ∉ C →
      ∃ p ∈ C, ∃ f, L f ∧ (f p.1,f p.2) ∉ C)
    (m : Fin 7 → Fin 7) (hm : L m) (moves : m q ≠ q)
    (C : Finset (Finset (Fin 7))) (ne : C.Nonempty) (through : ∀ S ∈ C, q ∈ S) :
    ∃ S ∈ C, ∃ f, L f ∧ S.image f ∉ C := by
  classical
  by_contra! closed
  obtain ⟨S,hS,minS⟩ := Finset.exists_min_image C Finset.card ne
  have qS := through S hS
  obtain ⟨a,ha,ea⟩ := Finset.mem_image.mp (through _ (closed S hS m hm))
  have aq : a ≠ q := by intro h; subst a; exact moves ea
  let P := (Finset.univ : Finset (Fin 7 × Fin 7)).filter fun p =>
    p.1 ≠ p.2 ∧ ∃ T ∈ C, T.card = S.card ∧ p.1 ∈ T ∧ p.2 ∈ T
  have hP : P.Nonempty :=
    ⟨(a,q),Finset.mem_filter.mpr ⟨Finset.mem_univ _,aq,S,hS,rfl,ha,qS⟩⟩
  have diag : (q,q) ∉ P := fun h => (Finset.mem_filter.mp h).2.1 rfl
  obtain ⟨p,hp,f,hf,out⟩ := cuts q P hP diag
  obtain ⟨diff,T,ht,size,hx,hy⟩ := (Finset.mem_filter.mp hp).2
  have hit := closed T ht f hf
  have eq : (T.image f).card = T.card :=
    Nat.le_antisymm Finset.card_image_le (size ▸ minS _ hit : T.card ≤ (T.image f).card)
  have inj : Set.InjOn f (T : Set (Fin 7)) := Finset.card_image_iff.mp eq
  apply out
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun h => diff (inj hx hy h),
    T.image f,hit,eq.trans size,Finset.mem_image_of_mem _ hx,Finset.mem_image_of_mem _ hy⟩

private lemma exit_point (L : (Fin 7 → Fin 7) → Prop)
    (cuts : ∀ r, ∀ C : Finset (Fin 7 × Fin 7), C.Nonempty → (r,r) ∉ C →
      ∃ p ∈ C, ∃ f, L f ∧ (f p.1,f p.2) ∉ C)
    (V : Finset (Fin 7)) (ne : V.Nonempty) (r : Fin 7) (out : r ∉ V) :
    ∃ x ∈ V, ∃ f, L f ∧ f x ∉ V := by
  let C := V.image (fun x => (x,x))
  have h : (r,r) ∉ C := by simp [C,out]
  obtain ⟨p,hp,f,hf,a⟩ := cuts r C (ne.image _) h
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
  exact ⟨x,hx,f,hf,fun g => a (Finset.mem_image_of_mem _ g)⟩

private lemma span_bound (q : Fin 7) (P : Finset (Fin 7)) (qp : q ∈ P)
    (L : (Fin 7 → Fin 7) → Prop) (d : Finset (Fin 7) → ℕ)
    (esc : ∀ C : Finset (Finset (Fin 7)), C.Nonempty → (∀ S ∈ C, q ∈ S) →
      ∃ S ∈ C, ∃ f, L f ∧ S.image f ∉ C)
    (valid : ∀ f, L f → ∀ X, d X ≤ 1 + d (X.image f))
    (r b : ℕ) (lt : P.card < r)
    (core : ∀ X, b < d X → P ⊆ X)
    (prev : ∀ X, X.card < r → d X ≤ b)
    (Z : Finset (Fin 7)) (cz : Z.card ≤ r) : d Z ≤ b + (7 - P.card) := by
  classical
  by_contra! bad
  let n := 7 - P.card
  let u := fun (X : Finset (Fin 7)) (x : Fin 7) => if x ∈ X then (1 : ℚ) else 0
  let F := fun i => {X : Finset (Fin 7) | X.card = r ∧ b + n < d X + i}
  let V := fun i => Submodule.span ℚ (u '' F i)
  let H : Submodule ℚ (Fin 7 → ℚ) :=
    { carrier := {v | (∀ x ∈ P, v x = v q) ∧ ∑ x, v x = (r : ℚ) * v q}
      add_mem' := by
        rintro a b ⟨h,h'⟩ ⟨g,g'⟩
        exact ⟨fun x hx => by simp only [Pi.add_apply,h x hx,g x hx],
          by simp only [Pi.add_apply,Finset.sum_add_distrib,h',g',mul_add]⟩
      zero_mem' := by simp
      smul_mem' := by
        rintro c a ⟨h,h'⟩
        refine ⟨fun x hx => by simp only [Pi.smul_apply,h x hx],?_⟩
        simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,h']
        ring }
  have small (i) (hi : i ≤ n) : V i ≤ H := by
    apply Submodule.span_le.mpr
    rintro _ ⟨X,⟨c,a⟩,rfl⟩
    have px := core X (by omega)
    refine ⟨fun x hx => by simp [u,px hx,px qp],?_⟩
    simp [u,px qp,c]
  -- Projection away from the mandatory coordinates is injective.
  have dim : Module.finrank ℚ H ≤ n := by
    let B := Finset.univ \ P
    let g : H →ₗ[ℚ] (↥B → ℚ) :=
      { toFun := fun v x => v.val x.val
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    have inj : Function.Injective g := by
      apply (injective_iff_map_eq_zero g).2
      intro v hv
      obtain ⟨h,e⟩ := v.property
      have vanish (x) (hx : x ∈ B) : v.val x = 0 := congrFun hv ⟨x,hx⟩
      have zs : ∑ x ∈ B, v.val x = 0 := Finset.sum_eq_zero vanish
      have ps : ∑ x ∈ P, v.val x = (P.card : ℚ) * v.val q := by
        rw [Finset.sum_congr rfl h]
        simp
      have eq : ∑ x ∈ B, v.val x + ∑ x ∈ P, v.val x = ∑ x, v.val x :=
        Finset.sum_sdiff (Finset.subset_univ P)
      rw [zs,zero_add,ps,e] at eq
      have vq : v.val q = 0 := by
        by_contra nz
        have hlt : (P.card : ℚ) < r := by exact_mod_cast lt
        exact hlt.ne (mul_right_cancel₀ nz eq)
      apply Subtype.ext
      ext x
      by_cases hx : x ∈ P
      · exact (h x hx).trans vq
      · exact vanish x (by simp [B,hx])
    have h := LinearMap.finrank_le_finrank_of_injective inj
    simpa [B,Module.finrank_pi,Finset.card_sdiff_of_subset (Finset.subset_univ P),n] using h
  have z : u Z ∈ V 0 := by
    have he : Z.card = r := by
      by_contra h
      have := prev Z (by omega)
      omega
    exact Submodule.subset_span ⟨Z,⟨he,by unfold n; omega⟩,rfl⟩
  have rise (i : ℕ) (hi : i < n) : V i < V (i+1) := by
    have inc : V i ≤ V (i+1) := by
      apply Submodule.span_mono
      rintro _ ⟨X,⟨c,a⟩,rfl⟩
      exact ⟨X,⟨c,by omega⟩,rfl⟩
    apply lt_of_le_of_ne inc
    intro eq
    let T := fun (f : Fin 7 → Fin 7) =>
      ( { toFun := fun v j => ∑ x : Fin 7, if f x = j then v x else 0
          map_add' := by
            intro v w
            ext j
            simp only [Pi.add_apply,← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro x hx
            split <;> simp
          map_smul' := by
            intro c v
            ext j
            simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro x hx
            split <;> simp } : (Fin 7 → ℚ) →ₗ[ℚ] (Fin 7 → ℚ))
    have stable (f) (hf : L f) : Submodule.map (T f) (V i) ≤ V i := by
      rw [Submodule.map_le_iff_le_comap]
      apply Submodule.span_le.mpr
      rintro _ ⟨X,⟨cx,ax⟩,rfl⟩
      have cst := valid f hf X
      have sz : (X.image f).card = X.card := by
        refine le_antisymm Finset.card_image_le (le_of_not_gt fun h => ?_)
        have := prev (X.image f) (by omega)
        omega
      have te : T f (u X) = u (X.image f) := by
        have inj := Finset.card_image_iff.mp sz
        ext j
        change (∑ x, if f x = j then u X x else 0) = u (X.image f) j
        by_cases hj : j ∈ X.image f
        · obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hj
          rw [Finset.sum_eq_single p]
          · simp [u,hp,Finset.mem_image_of_mem f hp]
          · intro y hy ne
            by_cases h : y ∈ X
            · simp [show f y ≠ f p from fun e => ne (inj h hp e)]
            · simp [u,h]
          · simp
        · rw [Finset.sum_eq_zero]
          · simp [u,hj]
          · intro x hx
            by_cases h : x ∈ X
            · simp [show f x ≠ j from fun e => hj (Finset.mem_image.mpr ⟨x,h,e⟩)]
            · simp [u,h]
      rw [SetLike.mem_coe,Submodule.mem_comap,te,eq]
      exact Submodule.subset_span ⟨X.image f,⟨sz.trans cx,by omega⟩,rfl⟩
    let C := Finset.univ.filter fun X : Finset (Fin 7) =>
      ∃ v ∈ V i, v q ≠ 0 ∧ ∀ x, x ∉ X → v x = 0
    have nz : u Z q = 1 := by simp [u,core Z (by omega) qp]
    have zv : u Z ∈ V i := by
      have h : V 0 ≤ V i := by
        apply Submodule.span_mono
        rintro _ ⟨X,⟨c,a⟩,rfl⟩
        exact ⟨X,⟨c,by omega⟩,rfl⟩
      exact h z
    have ne : C.Nonempty := ⟨Z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,u Z,zv,
      by rw [nz]; norm_num,fun x hx => by simp [u,hx]⟩⟩
    obtain ⟨X,hX,f,hf,hout⟩ := esc C ne (by
      intro X hX
      obtain ⟨v,_,h,sub⟩ := (Finset.mem_filter.mp hX).2
      exact by_contra fun hn => h (sub q hn))
    obtain ⟨v,hv,hq,s⟩ := (Finset.mem_filter.mp hX).2
    have tv : T f v ∈ V i := stable f hf (Submodule.mem_map_of_mem hv)
    have sumT : ∑ j, T f v j = ∑ j, v j := by
      change (∑ j, ∑ x, if f x = j then v x else 0) = _
      rw [Finset.sum_comm]
      simp
    apply hout
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,T f v,tv,?_,?_⟩
    · have a : ∑ j, v j = (r : ℚ) * v q := (small i hi.le hv).2
      have b' : ∑ j, T f v j = (r : ℚ) * T f v q := (small i hi.le tv).2
      have rn : (r : ℚ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
      rw [a,b'] at sumT
      exact (mul_left_cancel₀ rn sumT) ▸ hq
    · intro y hy
      change (∑ x, if f x = y then v x else 0) = 0
      apply Finset.sum_eq_zero
      intro x hx
      split
      next h => exact s x (fun a => hy (Finset.mem_image.mpr ⟨x,a,h⟩))
      next => rfl
  have grow (i) (h : i ≤ n) : i + 1 ≤ Module.finrank ℚ (V i) := by
    induction i with
    | zero =>
      have nz : u Z ≠ 0 := fun g => by
        have a := congrFun g q
        simp [u,core Z (by omega) qp] at a
      have h0 : Submodule.span ℚ {u Z} ≤ V 0 := Submodule.span_le.mpr (by simp [z])
      have a := Submodule.finrank_mono h0
      rw [finrank_span_singleton nz] at a
      exact a
    | succ i ih =>
      have a := Submodule.finrank_lt_finrank_of_lt (rise i h)
      exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt a)
  have := (grow n le_rfl).trans ((Submodule.finrank_mono (small n le_rfl)).trans dim)
  omega

private lemma fibre_card (f : Fin 7 → Fin 7) (p : Fin 7) :
    (Finset.univ.image f).card + (Finset.univ.filter fun x => f x = p).card ≤ 8 := by
  let E := Finset.univ.filter fun x => f x = p
  let A := Finset.univ \ E
  have sub : Finset.univ.image f ⊆ insert p (A.image f) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    by_cases h : f x = p
    · exact Finset.mem_insert.mpr (.inl h)
    · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (by simp [A,E,h]))
  have a := (Finset.card_le_card sub).trans (Finset.card_insert_le p (A.image f))
  have c : (A.image f).card ≤ A.card := Finset.card_image_le
  have z : A.card = 7 - E.card := by
    unfold A
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
  have u : E.card ≤ 7 := by simpa using Finset.card_le_univ E
  change (Finset.univ.image f).card + E.card ≤ 8
  omega

private lemma lost_point (L : (Fin 7 → Fin 7) → Prop)
    (cuts : ∀ r, ∀ C : Finset (Fin 7 × Fin 7), C.Nonempty → (r,r) ∉ C →
      ∃ p ∈ C, ∃ f, L f ∧ (f p.1,f p.2) ∉ C)
    (P : Finset (Fin 7)) (hp : P.Nonempty) (small : P.card < 7) :
    ∃ m, L m ∧ ∃ p ∈ P, p ∉ P.image m := by
  obtain ⟨r,_,hr⟩ := Finset.exists_of_ssubset (show P ⊂ Finset.univ from
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _,fun h => by
      rw [h,Finset.card_univ,Fintype.card_fin] at small; omega⟩)
  obtain ⟨x,hx,m,hm,out⟩ := exit_point L cuts P hp r hr
  refine ⟨m,hm,?_⟩
  by_contra! h
  have eq : P = P.image m := Finset.eq_of_subset_of_card_le
    (fun _ hp => h _ hp) Finset.card_image_le
  exact out (eq.symm ▸ Finset.mem_image_of_mem m hx)

-- From the first forced level on, the next size has only one free
-- coordinate. Each successive cost needs a distinct point in the fibre.
private lemma next_bound (q : Fin 7) (P : Finset (Fin 7)) (qp : q ∈ P)
    (L : (Fin 7 → Fin 7) → Prop) (d : Finset (Fin 7) → ℕ)
    (esc : ∀ C : Finset (Finset (Fin 7)), C.Nonempty → (∀ S ∈ C, q ∈ S) →
      ∃ S ∈ C, ∃ f, L f ∧ S.image f ∉ C)
    (valid : ∀ f, L f → ∀ X, d X ≤ 1 + d (X.image f))
    (b : ℕ) (core : ∀ X, b ≤ d X → P ⊆ X)
    (m : Fin 7 → Fin 7) (hm : L m) (p : Fin 7) (hp : p ∈ P) (miss : p ∉ P.image m)
    (Z : Finset (Fin 7)) (cz : Z.card ≤ P.card + 1) :
    d Z ≤ b + (Finset.univ.filter fun x => m x = p).card := by
  classical
  let E := Finset.univ.filter fun x => m x = p
  let vals := E.image fun x => d (insert x P) - (b+1)
  have sub : Finset.range (d Z - b) ⊆ vals := by
    intro i hi
    rw [Finset.mem_range] at hi
    let C := Finset.univ.filter fun X : Finset (Fin 7) => X.card ≤ P.card + 1 ∧ b+i < d X
    have hZ : Z ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _,cz,by omega⟩
    obtain ⟨X,hX,f,hf,out⟩ := esc C ⟨Z,hZ⟩ (by
      intro X h
      obtain ⟨_,hx⟩ := (Finset.mem_filter.mp h).2
      exact core X (by omega) qp)
    obtain ⟨cx,hx⟩ := (Finset.mem_filter.mp hX).2
    have le : d (X.image f) ≤ b+i := le_of_not_gt fun h => out (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,Finset.card_image_le.trans cx,h⟩)
    have a := valid f hf X
    have hit := core (X.image m) (by have := valid m hm X; omega) hp
    obtain ⟨x,xx,e⟩ := Finset.mem_image.mp hit
    have nx : x ∉ P := fun h => miss (Finset.mem_image.mpr ⟨x,h,e⟩)
    have eq : insert x P = X := Finset.eq_of_subset_of_card_le
      (Finset.insert_subset xx (core X (by omega))) (by rw [Finset.card_insert_of_notMem nx]; omega)
    exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩,by rw [eq]; omega⟩
  have h := (Finset.card_le_card sub).trans (show vals.card ≤ E.card from Finset.card_image_le)
  rw [Finset.card_range] at h
  change d Z ≤ b + E.card
  omega

-- If a nonempty set of outputs has unique preimages and omits a point,
-- at least one short return must send one of its elements outside.
private lemma exit_return (L : (Fin 7 → Fin 7) → Prop)
    (cuts : ∀ r, ∀ C : Finset (Fin 7 × Fin 7), C.Nonempty → (r,r) ∉ C →
      ∃ p ∈ C, ∃ f, L f ∧ (f p.1,f p.2) ∉ C)
    (m : Fin 7 → Fin 7) (V : Finset (Fin 7))
    (v : V.Nonempty) (p : Fin 7) (out : p ∉ V)
    (unique : ∀ x y, m x ∈ V → m x = m y → x = y) :
    ∃ x ∈ V, ∃ f, (f = id ∨ L f) ∧ m (f x) ∉ V := by
  by_contra! stay
  have inv (x) (hx : x ∈ V) : m x ∈ V := stay x hx id (.inl rfl)
  have eq : V.image m = V := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      exact inv x hx
    · exact (Finset.card_image_iff.mpr (fun x hx y _ h => unique x y (inv x hx) h)).ge
  obtain ⟨x,hx,a,ha,h⟩ := exit_point L cuts V v p out
  have e := stay x hx a (.inr ha)
  obtain ⟨y,hy,he⟩ := Finset.mem_image.mp (eq.symm ▸ e : m (a x) ∈ V.image m)
  exact h (unique (a x) y e he.symm ▸ hy)

-- Large cost on the three distinguished outputs. The other two outputs
-- can be absorbed with three returns, each of length at most two.
private lemma high (L : (Fin 7 → Fin 7) → Prop) (d : Finset (Fin 7) → ℕ)
    (cuts : ∀ r, ∀ C : Finset (Fin 7 × Fin 7), C.Nonempty → (r,r) ∉ C →
      ∃ p ∈ C, ∃ f, L f ∧ (f p.1,f p.2) ∉ C)
    (mono : ∀ X Y, X ⊆ Y → d X ≤ d Y)
    (m : Fin 7 → Fin 7) (S Y : Finset (Fin 7))
    (slow : 12 ≤ d S) (bound : d Y ≤ 5)
    (p : Fin 7) (py : p ∈ Y) (cv : (S \ Y).card = 2)
    (unique : ∀ x y, m x ∈ S \ Y → m x = m y → x = y)
    (toS : ∀ x, m x ∈ S)
    (lower : ∀ f, f = id ∨ L f → ∀ X, d X ≤ 2 + d (X.image (m ∘ f)))
    (carry : ∀ f, f = id ∨ L f → ∀ X, 4 ≤ d X → Y ⊆ X.image (m ∘ f))
    (bigY : 4 ≤ d Y) : False := by
  let V := S \ Y
  let g := fun (f : Fin 7 → Fin 7) => m ∘ f
  have out : p ∉ V := fun h => (Finset.mem_sdiff.mp h).2 py
  have uniq : ∀ x y, m x ∈ V → m x = m y → x = y := unique
  have fixY (f) (hf : f = id ∨ L f) : Y.image (g f) = Y :=
    (Finset.eq_of_subset_of_card_le (carry f hf Y bigY) Finset.card_image_le).symm
  change V.card = 2 at cv
  have toS (f : Fin 7 → Fin 7) (z : Fin 7) : g f z ∈ S := toS _
  have lower (f) (hf : f = id ∨ L f) (X) : d X ≤ 2 + d (X.image (g f)) :=
    lower f hf X
  -- At least one extra point can be absorbed in a single short return.
  obtain ⟨x,hx,w,l,h⟩ := exit_return L cuts m V
    (Finset.card_pos.mp (by omega)) p out uniq
  have hit : g w x ∈ Y := by
    by_contra n
    exact h (Finset.mem_sdiff.mpr ⟨toS _ _,n⟩)
  obtain ⟨y,hy⟩ := Finset.card_eq_one.mp (show (V.erase x).card = 1 by
    rw [Finset.card_erase_of_mem hx,cv])
  have le : S.image (g w) ⊆ insert (g w y) Y := by
    intro z hz
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hz
    by_cases tp : t ∈ Y
    · exact Finset.mem_insert_of_mem ((fixY w l) ▸ Finset.mem_image_of_mem (g w) tp)
    by_cases tx : t = x
    · subst t; exact Finset.mem_insert_of_mem hit
    have ty : t ∈ V.erase x :=
      Finset.mem_erase.mpr ⟨tx,Finset.mem_sdiff.mpr ⟨ht,tp⟩⟩
    rw [hy,Finset.mem_singleton] at ty
    subst t
    exact Finset.mem_insert_self _ _
  have big : 10 ≤ d (insert (g w y) Y) := by
    have := mono _ _ le
    have := lower w l S
    omega
  let W := V.filter fun z => 8 ≤ d (insert z Y)
  have inside (u : Fin 7 → Fin 7) (z : Fin 7) (a : 6 ≤ d (insert (g u z) Y)) :
      g u z ∈ V := by
    refine Finset.mem_sdiff.mpr ⟨toS _ _,fun hp => ?_⟩
    rw [Finset.insert_eq_of_mem hp] at a
    omega
  have mem : g w y ∈ W := Finset.mem_filter.mpr ⟨inside w y (by omega),by omega⟩
  have ws : W ⊆ V := Finset.filter_subset _ _
  obtain ⟨z,hz,u,lu,miss⟩ := exit_return L cuts m W ⟨_,mem⟩
    p (fun hq => out (ws hq)) (fun a b ha => uniq a b (ws ha))
  have go := lower u lu (insert z Y)
  rw [Finset.image_insert,fixY u lu] at go
  have hz8 := (Finset.mem_filter.mp hz).2
  have gv := inside u z (by omega)
  have short : d (insert (g u z) Y) < 8 :=
    lt_of_not_ge fun h8 => miss (Finset.mem_filter.mpr ⟨gv,h8⟩)
  have diff : z ≠ g w y := by intro e; subst z; omega
  have all : W = V := by
    apply Finset.eq_of_subset_of_card_le ws
    have h2 := Finset.card_le_card (Finset.insert_subset hz
      (Finset.singleton_subset_iff.mpr mem))
    rw [Finset.card_pair diff] at h2
    omega
  exact miss (all.symm ▸ gv)

-- Small cost on Y. Every short return permutes the five-point range.
-- Two conflicting returns force a unique expensive proper subset.
private lemma low (L : (Fin 7 → Fin 7) → Prop) (d : Finset (Fin 7) → ℕ)
    (cuts : ∀ r, ∀ C : Finset (Fin 7 × Fin 7), C.Nonempty → (r,r) ∉ C →
      ∃ p ∈ C, ∃ f, L f ∧ (f p.1,f p.2) ∉ C)
    (m : Fin 7 → Fin 7) (S Y : Finset (Fin 7))
    (slow : 12 ≤ d S) (cs : S.card = 5)
    (cv : (S \ Y).card = 2)
    (unique : ∀ x y, m x ∈ S \ Y → m x = m y → x = y)
    (toS : ∀ x, m x ∈ S)
    (lower : ∀ f, f = id ∨ L f → ∀ X, d X ≤ 2 + d (X.image (m ∘ f)))
    (carry : ∀ f, f = id ∨ L f → ∀ X, 4 ≤ d X → Y ⊆ X.image (m ∘ f))
    (four : ∀ X, X.card ≤ 4 → d X ≤ 9)
    (ex : ∃ T ⊆ S, T.card ≤ 4 ∧ 6 ≤ d T) : False := by
  let V := S \ Y
  let W := S.filter fun t => m t ∈ V
  change V.card = 2 at cv
  have perm (f) (hf : f = id ∨ L f) : S.image (m ∘ f) = S := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hy
      exact toS _
    · by_contra! h
      have := lower f hf S
      have := four (S.image (m ∘ f)) (by omega)
      omega
  have inj (f) (hf : f = id ∨ L f) : Set.InjOn (m ∘ f) (S : Set (Fin 7)) :=
    Finset.card_image_iff.mp (by rw [perm f hf])
  have ms : S.image m = S := perm id (.inl rfl)
  have inv (t) (ht : m t ∈ V) : t ∈ W := by
    obtain ⟨x,hx,e⟩ := Finset.mem_image.mp (ms.symm ▸ toS t : m t ∈ S.image m)
    exact Finset.mem_filter.mpr ⟨(unique t x ht e.symm).symm ▸ hx,ht⟩
  have eq : W.image m = V := by
    ext t
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
      exact (Finset.mem_filter.mp hx).2
    · intro h
      have ts := (Finset.mem_sdiff.mp h).1
      obtain ⟨x,hx,e⟩ := Finset.mem_image.mp (ms.symm ▸ ts : t ∈ S.image m)
      exact Finset.mem_image.mpr ⟨x,inv x (e.symm ▸ h),e⟩
  have cw : W.card = 2 := by
    have eq' : (W.image m).card = W.card := Finset.card_image_iff.mpr
      (fun x hx y hy h => inj id (.inl rfl) (Finset.mem_filter.mp hx).1
        (Finset.mem_filter.mp hy).1 h)
    rwa [← eq',eq]
  obtain ⟨z,_,hz⟩ := Finset.exists_of_ssubset (show W ⊂ Finset.univ from
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _,fun h => by
      rw [h,Finset.card_univ,Fintype.card_fin] at cw; omega⟩)
  obtain ⟨x,hx,f,hf,out⟩ := exit_point L cuts W (Finset.card_pos.mp (by omega)) z hz
  have xs : x ∈ S := (Finset.mem_filter.mp hx).1
  have xy : m (f x) ∈ Y := by
    by_contra h
    exact out (inv _ (Finset.mem_sdiff.mpr ⟨toS _,h⟩))
  obtain ⟨r,hr⟩ := Finset.card_eq_one.mp (show (W.erase x).card = 1 by
    rw [Finset.card_erase_of_mem hx,cw])
  have rw' := Finset.mem_erase.mp (show r ∈ W.erase x by simp [hr])
  have rs : r ∈ S := (Finset.mem_filter.mp rw'.2).1
  have rv : m r ∈ V := (Finset.mem_filter.mp rw'.2).2
  have cut (T : Finset (Fin 7)) (ts : T ⊆ S) (c : T.card ≤ 4) (a : 4 ≤ d T) :
      S \ T = {r} := by
    have sub : S \ T ⊆ W.erase x := by
      intro t ht
      obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp ht
      have sep (g) (hg : g = id ∨ L g) : m (g t) ∉ Y := by
        intro mem
        obtain ⟨u,hu,e⟩ := Finset.mem_image.mp (carry g hg T a mem)
        exact h2 (inj g hg (ts hu) h1 e ▸ hu)
      refine Finset.mem_erase.mpr ⟨fun e => sep f (.inr hf) (e.symm ▸ xy),?_⟩
      exact inv t (Finset.mem_sdiff.mpr ⟨toS _,sep id (.inl rfl)⟩)
    rw [hr] at sub
    apply Finset.eq_of_subset_of_card_le sub
    rw [Finset.card_sdiff_of_subset ts,Finset.card_singleton]
    omega
  obtain ⟨T,ts,c,a⟩ := ex
  have fixed (g) (hg : g = id ∨ L g) : m (g r) = r := by
    have b := lower g hg T
    have h' := cut (T.image (m ∘ g)) (by
      intro y hy
      obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hy
      exact toS _) (Finset.card_image_le.trans c) (by omega)
    apply Finset.mem_singleton.mp
    rw [← h']
    refine Finset.mem_sdiff.mpr ⟨toS _,fun h => ?_⟩
    obtain ⟨t,ht,e⟩ := Finset.mem_image.mp h
    have no := (Finset.mem_sdiff.mp (show r ∈ S \ T by
      rw [cut T ts c (by omega)]; simp)).2
    exact no (inj g hg (ts ht) rs e ▸ ht)
  have mr : m r = r := fixed id (.inl rfl)
  have zr : z ≠ r := fun h => hz (h.symm ▸ rw'.2)
  obtain ⟨t,ht,g,hg,h⟩ := exit_point L cuts {r} (Finset.singleton_nonempty _) z
    (by simp [zr])
  rw [Finset.mem_singleton] at ht
  subst t
  exact h (Finset.mem_singleton.mpr
    (unique r _ rv (mr.trans (fixed g (.inr hg)).symm)).symm)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c23fa8b93b1abb4924f176dec56b9a919ee90412/reductions/sync-avoiding-word-2n-2.R1.H1.R1.H3.R1.lean (via LTS Wiki, @yizhizhangxiu)
private lemma small_fibre (q : Fin 7) (m : Fin 7 → Fin 7)
    (rk : 5 ≤ (Finset.univ.image m).card)
    (four : (Finset.univ.filter fun p => m p ≠ q).card = 4)
    (hq : q ∈ Finset.univ.image m) :
    (Finset.univ.image m).card = 5 ∧
      ∀ x y, m x ≠ q → m x = m y → x = y := by
  let A := Finset.univ.filter fun p => m p ≠ q
  have eq : A.image m = (Finset.univ.image m).erase q := by
    ext z
    constructor
    · intro h
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hp).2,
        Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    · intro h
      obtain ⟨hne,hm⟩ := Finset.mem_erase.mp h
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hm
      exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,hne⟩,rfl⟩
  have ca : A.card = 4 := four
  have c : (A.image m).card ≤ A.card := Finset.card_image_le
  have e := congrArg Finset.card eq
  rw [Finset.card_erase_of_mem hq] at e
  refine ⟨by omega,fun x y hx he => ?_⟩
  have inj := Finset.card_image_iff.mp (show (A.image m).card = A.card by omega)
  exact inj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he ▸ hx⟩) he

-- Three preimages outside the mandatory pair force a rank-five map.
-- The three outputs Y consist of p and the two images of the pair.
private lemma no_three (q : Fin 7) (P : Finset (Fin 7)) (qp : q ∈ P) (cp : P.card = 2)
    (L : (Fin 7 → Fin 7) → Prop) (d : Finset (Fin 7) → ℕ)
    (cuts : ∀ r, ∀ C : Finset (Fin 7 × Fin 7), C.Nonempty → (r,r) ∉ C →
      ∃ p ∈ C, ∃ f, L f ∧ (f p.1,f p.2) ∉ C)
    (esc : ∀ C : Finset (Finset (Fin 7)), C.Nonempty → (∀ S ∈ C, q ∈ S) →
      ∃ S ∈ C, ∃ f, L f ∧ S.image f ∉ C)
    (valid : ∀ f, L f → ∀ X, d X ≤ 1 + d (X.image f))
    (mono : ∀ X Y, X ⊆ Y → d X ≤ d Y)
    (top : d Finset.univ = 13)
    (core : ∀ X, 2 ≤ d X → P ⊆ X)
    (m : Fin 7 → Fin 7) (hm : L m) (rk : 5 ≤ (Finset.univ.image m).card)
    (p : Fin 7) (hp : p ∈ P) (miss : p ∉ P.image m)
    (c : (Finset.univ.filter fun x => m x = p).card = 3) : False := by
  let S := Finset.univ.image m
  let Y := insert p (P.image m)
  have slow : 12 ≤ d S := by
    have h := valid m hm Finset.univ
    unfold S
    omega
  have toS (x) : m x ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have ps := core S (by omega) hp
  have ce : (Finset.univ.filter fun x => m x ≠ p).card = 4 := by
    have a := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun x => m x = p)
    rw [Finset.card_univ,Fintype.card_fin,c] at a
    exact Nat.add_left_cancel (show 3 + (Finset.univ.filter fun x => m x ≠ p).card = 3 + 4 from a)
  obtain ⟨cs,inj⟩ := small_fibre p m rk ce ps
  change S.card = 5 at cs
  have cy : Y.card = 3 := by
    have eq : (P.image m).card = P.card := Finset.card_image_iff.mpr
      (fun x hx y _ e => inj x y (fun a => miss (Finset.mem_image.mpr ⟨x,hx,a⟩)) e)
    unfold Y
    rw [Finset.card_insert_of_notMem miss,eq,cp]
  have py : p ∈ Y := Finset.mem_insert_self _ _
  have ys : Y ⊆ S := Finset.insert_subset ps (Finset.image_mono m (Finset.subset_univ P))
  have cv : (S \ Y).card = 2 := by rw [Finset.card_sdiff_of_subset ys,cs,cy]
  have unique (x y : Fin 7) (h : m x ∈ S \ Y) (e : m x = m y) : x = y :=
    inj x y (fun a => (Finset.mem_sdiff.mp h).2 (a.symm ▸ py)) e
  have lift (X) (hx : 3 ≤ d X) : Y ⊆ X.image m :=
    Finset.insert_subset (core _ (by have := valid m hm X; omega) hp)
      (Finset.image_mono m (core X (by omega)))
  have step (f) (hf : f = id ∨ L f) (X) : d X ≤ 1 + d (X.image f) := by
    rcases hf with rfl | h
    · simp
    · exact valid f h X
  have lower (f) (hf : f = id ∨ L f) (X) : d X ≤ 2 + d (X.image (m ∘ f)) := by
    have := step f hf X
    have a := valid m hm (X.image f)
    rw [Finset.image_image] at a
    omega
  have carry (f) (hf : f = id ∨ L f) (X) (hx : 4 ≤ d X) : Y ⊆ X.image (m ∘ f) := by
    rw [← Finset.image_image]
    exact lift _ (by have := step f hf X; omega)
  by_cases h : 4 ≤ d Y
  · have bound := next_bound q P qp L d esc valid 2 core m hm p hp miss Y (by omega)
    exact high L d cuts mono m S Y slow (by omega) p py cv unique toS lower carry h
  have three (X : Finset (Fin 7)) (hx : X.card < 4) : d X ≤ 4 := by
    by_contra! hX
    have eq : Y = X.image m := Finset.eq_of_subset_of_card_le
      (lift X (by omega)) (Finset.card_image_le.trans (by omega))
    have a := valid m hm X
    rw [← eq] at a
    omega
  have four (X : Finset (Fin 7)) (hx : X.card ≤ 4) : d X ≤ 9 := by
    have h4 := span_bound q P qp L d esc valid 4 4 (by omega)
      (fun T ht => core T (by omega)) three X hx
    omega
  apply low L d cuts m S Y slow cs cv unique toS lower carry four
  by_contra! small
  have prev (X : Finset (Fin 7)) (cx : X.card < 5) : d X ≤ 6 := by
    have sub : X.image m ⊆ S := Finset.image_mono m (Finset.subset_univ X)
    have a := small _ sub (Finset.card_image_le.trans (show X.card ≤ 4 by omega))
    have := valid m hm X
    omega
  have := span_bound q P qp L d esc valid 5 6 (by omega)
    (fun X hX => core X (by omega)) prev S cs.le
  omega

private lemma omitted (X : Finset (Fin 7)) (c : X.card = 6) :
    ∃ t, X = Finset.univ.erase t := by
  obtain ⟨t,e⟩ := Finset.card_eq_one.mp (show (Finset.univ \ X).card = 1 by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ X),Finset.card_univ,Fintype.card_fin,c])
  have out := (Finset.mem_sdiff.mp (show t ∈ Finset.univ \ X by rw [e]; simp)).2
  exact ⟨t,Finset.eq_of_subset_of_card_le
    (Finset.subset_erase.mpr ⟨Finset.subset_univ _,out⟩) (by simp [c])⟩

-- A third mandatory coordinate would force all singular maps to have
-- the same double fibre. The two highest proper levels give its endpoints.
private lemma no_triad :
  ∀ (P : Finset (Fin 7)) (a : Finset (Fin 7) → ℕ),
    let ok := fun (f : Fin 7 → Fin 7) =>
      6 ≤ (Finset.univ.image f).card ∧
      (∀ X, 0 < a X → P ⊆ X.image f) ∧
      ∀ X, a X ≤ 1 + a (X.image f)
    P.card = 3 →
    a Finset.univ = 10 →
    (∀ X Y, X ⊆ Y → a X ≤ a Y) →
    (∀ X, 0 < a X → P ⊆ X) →
    (∀ X, X.card ≤ 3 → a X = 0) →
    (∀ X, X.card ≤ 4 → a X ≤ 2) →
    (∀ X, X.card ≤ 5 → a X ≤ 6) →
    (∀ X, 0 < a X → a X < 10 → ∃ f, ok f ∧ a X = 1 + a (X.image f)) →
    (∀ r, ∀ C : Finset (Fin 7 × Fin 7), C.Nonempty → (r,r) ∉ C →
      ∃ p ∈ C, ∃ f, ok f ∧ (f p.1, f p.2) ∉ C) → False := by
  classical
  intro P a L cp top _mono hit _three four five drop cuts
  obtain ⟨q,qp⟩ := Finset.card_pos.mp (show 0 < P.card by omega)
  obtain ⟨m,hm,p,hp,pm⟩ := lost_point L cuts P ⟨q,qp⟩ (by omega)
  obtain ⟨u,hu,u'⟩ : ∃ u, L u ∧ u q ≠ q := by
    obtain ⟨s,hs⟩ := exists_ne q
    obtain ⟨x,hx,v,hv,ne⟩ := exit_point L cuts {q} (Finset.singleton_nonempty _)
      s (by simp [hs])
    rw [Finset.mem_singleton] at hx
    subst x
    exact ⟨v,hv,by simpa using ne⟩
  have esc := escape q L cuts u hu u'
  have valid (f) (hf : L f) (X) : a X ≤ 1 + a (X.image f) := hf.2.2 X
  let H := fun t : Fin 7 => (Finset.univ : Finset (Fin 7)).erase t
  have ch (t) : (H t).card = 6 := by simp [H]
  have level (k : ℕ) (lo : 7 ≤ k) (hi : k < 10) : ∃ t, a (H t) = k := by
    let C := Finset.univ.filter fun X => k ≤ a X
    have ne : C.Nonempty := ⟨Finset.univ,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩⟩
    obtain ⟨X,hx,f,hf,out⟩ := esc C ne (by
      intro X hx
      have := (Finset.mem_filter.mp hx).2
      exact hit X (by omega) qp)
    have ak : a X = k := by
      have := valid f hf X
      have := (Finset.mem_filter.mp hx).2
      have miss : a (X.image f) < k := lt_of_not_ge fun h =>
        out (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
      omega
    have big : 6 ≤ X.card := by
      by_contra! h
      have := five X (by omega)
      omega
    have sub : X ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ _,fun e => by rw [e] at ak; omega⟩
    have l := Finset.card_lt_card sub
    rw [Finset.card_univ,Fintype.card_fin] at l
    obtain ⟨t,rfl⟩ := omitted X (by omega)
    exact ⟨t,ak⟩
  obtain ⟨x,hx⟩ := level 9 (by decide) (by decide)
  obtain ⟨y,hy⟩ := level 8 (by decide) (by decide)
  obtain ⟨z,hz⟩ := level 7 (by decide) (by decide)
  have xy : x ≠ y := by intro e; subst y; omega
  have xz : x ≠ z := by intro e; subst z; omega
  have yz : y ≠ z := by intro e; subst z; omega
  have xp : x ∉ P := fun h => (Finset.mem_erase.mp (hit (H x) (by omega) h)).1 rfl
  have yp : y ∉ P := fun h => (Finset.mem_erase.mp (hit (H y) (by omega) h)).1 rfl
  have big (f) (hf : L f) (t) (ht : 8 ≤ a (H t)) : ((H t).image f).card = 6 := by
    have c := Finset.card_image_le (s := H t) (f := f)
    have := ch t
    by_contra h
    have := valid f hf (H t)
    have := five ((H t).image f) (by omega)
    omega
  have inj (f) (hf : L f) (t) (ht : 8 ≤ a (H t)) :
      Set.InjOn f (H t : Set (Fin 7)) :=
    Finset.card_image_iff.mp ((big f hf t ht).trans (ch t).symm)
  have image (f) (hf : L f) (c : (Finset.univ.image f).card ≤ 6)
      (t) (ht : 8 ≤ a (H t)) : (H t).image f = Finset.univ.image f :=
    Finset.eq_of_subset_of_card_le (Finset.image_mono f (Finset.subset_univ _))
      (c.trans (big f hf t ht).ge)
  have collision (f) (hf : L f) (c : (Finset.univ.image f).card ≤ 6) : f x = f y := by
    have e := image f hf c x (by omega)
    obtain ⟨r,hr,er⟩ := Finset.mem_image.mp
      (show f x ∈ (H x).image f by rw [e]; exact Finset.mem_image_of_mem f (Finset.mem_univ _))
    by_cases ry : r = y
    · rw [← ry]; exact er.symm
    exact ((Finset.mem_erase.mp hr).1 (inj f hf y hy.ge
      (Finset.mem_erase.mpr ⟨ry,Finset.mem_univ _⟩)
      (Finset.mem_erase.mpr ⟨xy,Finset.mem_univ _⟩) er)).elim
  obtain ⟨v,hv,cv⟩ : ∃ v, L v ∧ (Finset.univ.image v).card ≤ 6 := by
    obtain ⟨X,hX,v,hv,o⟩ := esc {Finset.univ} (Finset.singleton_nonempty _)
      (by intro X h; simp at h; simp [h])
    rw [Finset.mem_singleton] at hX
    subst X
    rw [Finset.mem_singleton] at o
    have c := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ _,o⟩)
    rw [Finset.card_univ,Fintype.card_fin] at c
    exact ⟨v,hv,by omega⟩
  have vv := collision v hv cv
  have cap := Finset.card_image_le (s := H z) (f := v)
  have less : ((H z).image v).card < (H z).card := by
    apply lt_of_le_of_ne cap
    intro eq
    exact xy (Finset.card_image_iff.mp eq (Finset.mem_erase.mpr ⟨xz,Finset.mem_univ _⟩)
      (Finset.mem_erase.mpr ⟨yz,Finset.mem_univ _⟩) vv)
  have cz := ch z
  have ex6 : ∃ X : Finset (Fin 7), X.card ≤ 5 ∧ a X = 6 := by
    have := valid v hv (H z)
    have := five _ (show ((H z).image v).card ≤ 5 by omega)
    exact ⟨_,by exact (show ((H z).image v).card ≤ 5 by omega),by omega⟩
  -- A point lost from P cannot have a unique preimage. Otherwise
  -- we could project away four coordinates and the top five-set
  -- would have cost at most 2 + 3.
  have loss (f) (hf : L f) (s) (sp : s ∈ P) (lost : s ∉ P.image f) :
      f x = s ∧ f y = s := by
    by_cases fx : f x = s
    · by_cases fy : f y = s
      · exact ⟨fx,fy⟩
      · exfalso
        have unique (t) (e : f t = s) : t = x := by
          have ty : t ≠ y := by intro h; subst t; contradiction
          exact inj f hf y hy.ge (Finset.mem_erase.mpr ⟨ty,Finset.mem_univ _⟩)
            (Finset.mem_erase.mpr ⟨xy,Finset.mem_univ _⟩) (e.trans fx.symm)
        have cor (X) (hX : 0 < a X) : insert x P ⊆ X := by
          obtain ⟨r,hr,er⟩ := Finset.mem_image.mp (hf.2.1 X hX sp)
          exact Finset.insert_subset (unique r er ▸ hr) (hit X hX)
        have ct : (insert x P).card = 4 := by rw [Finset.card_insert_of_notMem xp,cp]
        obtain ⟨X,cX,ax⟩ := ex6
        have := span_bound q _ (Finset.mem_insert_of_mem qp : q ∈ insert x P) L a esc valid
          5 2 (by omega) (fun Y hY => cor Y (by omega)) (fun Y cy => four Y (by omega)) X cX
        omega
    · exfalso
      obtain ⟨t,_,e⟩ := Finset.mem_image.mp (hf.2.1 Finset.univ (by omega) sp)
      have nt : t ∉ P := fun h => lost (Finset.mem_image.mpr ⟨t,h,e⟩)
      have tx : t ≠ x := by intro h; subst t; contradiction
      have cor (X) (hX : 0 < a X) : insert t P ⊆ X := by
        obtain ⟨r,hr,er⟩ := Finset.mem_image.mp (hf.2.1 X hX sp)
        have rx : r ≠ x := by intro h; subst r; contradiction
        have rt := inj f hf x (by omega) (Finset.mem_erase.mpr ⟨rx,Finset.mem_univ _⟩)
          (Finset.mem_erase.mpr ⟨tx,Finset.mem_univ _⟩) (er.trans e.symm)
        exact Finset.insert_subset (rt ▸ hr) (hit X hX)
      have ct : (insert t P).card = 4 := by rw [Finset.card_insert_of_notMem nt,cp]
      obtain ⟨X,cX,ax⟩ := ex6
      have := span_bound q _ (Finset.mem_insert_of_mem qp : q ∈ insert t P) L a esc valid
        5 2 (by omega) (fun Y hY => cor Y (by omega)) (fun Y cy => four Y (by omega)) X cX
      omega
  obtain ⟨mx,my⟩ := loss m hm p hp pm
  have both (X) (ax : 0 < a X) : x ∈ X ∨ y ∈ X := by
    obtain ⟨r,hr,er⟩ := Finset.mem_image.mp (hm.2.1 X ax hp)
    by_cases rx : r = x
    · exact .inl (rx ▸ hr)
    have ry := inj m hm x (by omega) (Finset.mem_erase.mpr ⟨rx,Finset.mem_univ _⟩)
      (Finset.mem_erase.mpr ⟨xy.symm,Finset.mem_univ _⟩) (er.trans my.symm)
    exact .inr (ry ▸ hr)
  have hi (t) (ht : 8 ≤ a (H t)) : t = x ∨ t = y := by
    by_contra! h
    exact xy (inj m hm t ht (Finset.mem_erase.mpr ⟨h.1.symm,Finset.mem_univ _⟩)
      (Finset.mem_erase.mpr ⟨h.2.symm,Finset.mem_univ _⟩) (mx.trans my.symm))
  have outside : x ∉ Finset.univ.image m := by
    have cm : (Finset.univ.image m).card ≤ 6 := by
      have e : (Finset.univ.image m).card < (Finset.univ : Finset (Fin 7)).card := by
        apply lt_of_le_of_ne Finset.card_image_le
        intro h
        exact xy (Finset.card_image_iff.mp h (Finset.mem_univ _) (Finset.mem_univ _)
          (mx.trans my.symm))
      rw [Finset.card_univ,Fintype.card_fin] at e
      omega
    have cm' : 6 ≤ (Finset.univ.image m).card := hm.1
    obtain ⟨t,et⟩ := omitted _ (le_antisymm cm cm')
    have a9 : 9 ≤ a (H t) := by
      have a1 := valid m hm Finset.univ
      rw [et] at a1
      unfold H
      omega
    rcases hi t (by omega) with e | e
    · rw [et,e]; simp
    · subst t; omega
  -- A tight step from the second hole has to be a permutation.
  obtain ⟨g,hg,eg⟩ := drop (H y) (by omega) (by omega)
  have gi : Function.Injective g := by
    have c : 7 ≤ (Finset.univ.image g).card := by
      by_contra! h
      have e := image g hg (by omega) y hy.ge
      rw [e] at eg
      have := valid g hg Finset.univ
      omega
    have h := Finset.card_image_iff.mp (show (Finset.univ.image g).card =
      (Finset.univ : Finset (Fin 7)).card from
      le_antisymm Finset.card_image_le (by simpa using c))
    exact fun _ _ e => h (Finset.mem_univ _) (Finset.mem_univ _) e
  have im (t) : (H t).image g = H (g t) := by
    apply Finset.eq_of_subset_of_card_le
    · intro j hj
      obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_erase.mpr ⟨fun e => (Finset.mem_erase.mp hr).1 (gi e),Finset.mem_univ _⟩
    · rw [Finset.card_image_of_injective _ gi,ch,ch]
  have gx := hi (g x) (by rw [← im]; have := valid g hg (H x); omega)
  rw [im] at eg
  have gyx : g y ≠ x := by intro e; rw [e] at eg; omega
  have gyy : g y ≠ y := by intro e; rw [e] at eg; omega
  have gp : P.image g = P := by
    symm
    apply Finset.eq_of_subset_of_card_le _ Finset.card_image_le
    intro t ht
    by_contra h
    obtain ⟨a1,a2⟩ := loss g hg t ht h
    exact xy (gi (a1.trans a2.symm))
  obtain ⟨b,hb,bx⟩ : ∃ b : Fin 7, (b = x ∨ b = y) ∧ b ≠ g x := by
    rcases gx with e | e
    · exact ⟨y,.inr rfl,by rw [e]; exact xy.symm⟩
    · exact ⟨x,.inl rfl,by rw [e]; exact xy⟩
  let K := insert b (insert (g y) P)
  have kc : K.card = 5 := by
    have ny : g y ∉ P := by
      intro h
      obtain ⟨r,hr,e⟩ := Finset.mem_image.mp (gp.symm ▸ h : g y ∈ P.image g)
      exact yp (gi e ▸ hr)
    have nb : b ∉ insert (g y) P := by
      rcases hb with rfl | rfl
      · simp [gyx.symm,xp]
      · simp [gyy.symm,yp]
    unfold K
    rw [Finset.card_insert_of_notMem nb,Finset.card_insert_of_notMem ny,cp]
  -- Every five-set of cost at least four has the very same two-step image.
  have atK (X : Finset (Fin 7)) (cx : X.card ≤ 5) (ax : 4 ≤ a X) :
      (X.image m).image g = K := by
    have a1 := valid m hm X
    have a2 := valid g hg (X.image m)
    have non : x ∉ X.image m :=
      fun h => outside (Finset.image_mono m (Finset.subset_univ X) h)
    have ym := (both (X.image m) (by omega)).resolve_left non
    have ng : g x ∉ (X.image m).image g := by
      intro h
      obtain ⟨t,ht,e⟩ := Finset.mem_image.mp h
      exact non (gi e ▸ ht)
    have gb : b ∈ (X.image m).image g := by
      rcases both ((X.image m).image g) (by omega) with hx' | hy'
      · rcases hb with rfl | rfl
        · exact hx'
        · rcases gx with e | e
          · exact (ng (e.symm ▸ hx')).elim
          · exact (bx e.symm).elim
      · rcases hb with rfl | rfl
        · rcases gx with e | e
          · exact (bx e.symm).elim
          · exact (ng (e.symm ▸ hy')).elim
        · exact hy'
    symm
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset gb (Finset.insert_subset (Finset.mem_image_of_mem g ym)
        (hit _ (by omega)))
    · rw [kc]
      exact Finset.card_image_le.trans (Finset.card_image_le.trans cx)
  -- Each of these sets omits x or y. On either side the two-step map
  -- is injective, allowing at most two distinct sets.
  have unique (t) (ht : 8 ≤ a (H t)) (X Y : Finset (Fin 7)) (cx : X.card ≤ 5)
      (cy : Y.card ≤ 5) (ax : 4 ≤ a X) (ay : 4 ≤ a Y) (nx : t ∉ X) (ny : t ∉ Y) :
      a X = a Y := by
    have e := (atK X cx ax).trans (atK Y cy ay).symm
    rw [Finset.image_image,Finset.image_image] at e
    have i : Set.InjOn (g ∘ m) (H t : Set (Fin 7)) :=
      fun _ h₁ _ h₂ h => inj m hm t ht h₁ h₂ (gi h)
    have inc (A B : Finset (Fin 7)) (na : t ∉ A) (nb : t ∉ B)
        (same : A.image (g ∘ m) = B.image (g ∘ m)) : A ⊆ B := by
      intro r hr
      have mem := Finset.mem_image_of_mem (g ∘ m) hr
      rw [same] at mem
      obtain ⟨s,hs,es⟩ := Finset.mem_image.mp mem
      have sr := i (Finset.mem_erase.mpr ⟨fun h => nb (h ▸ hs),Finset.mem_univ _⟩)
        (Finset.mem_erase.mpr ⟨fun h => na (h ▸ hr),Finset.mem_univ _⟩) es
      exact sr ▸ hs
    exact congrArg a (Finset.Subset.antisymm (inc X Y nx ny e) (inc Y X ny nx e.symm))
  have side (X : Finset (Fin 7)) (cx : X.card ≤ 5) (ax : 4 ≤ a X) : x ∉ X ∨ y ∉ X := by
    by_contra! h
    have sz : (X.image m).card < X.card := by
      apply lt_of_le_of_ne Finset.card_image_le
      intro e
      exact xy (Finset.card_image_iff.mp e h.1 h.2 (mx.trans my.symm))
    have := four (X.image m) (by omega)
    have := valid m hm X
    omega
  obtain ⟨X,cX,aX⟩ := ex6
  obtain ⟨i,_,ei⟩ := drop X (by omega) (by omega)
  let Y := X.image i
  have cY : Y.card ≤ 5 := Finset.card_image_le.trans cX
  have aY : a Y = 5 := by unfold Y; omega
  obtain ⟨j,_,ej⟩ := drop Y (by omega) (by omega)
  let Z := Y.image j
  have cZ : Z.card ≤ 5 := Finset.card_image_le.trans cY
  have aZ : a Z = 4 := by unfold Z; omega
  have no (A B : Finset (Fin 7)) (ca : A.card ≤ 5) (cb : B.card ≤ 5) (aa : 4 ≤ a A)
      (ab : 4 ≤ a B) (ne : a A ≠ a B) (t) (ht : 8 ≤ a (H t)) (n : t ∉ A) : t ∈ B :=
    by_contra fun h => ne (unique t ht A B ca cb aa ab n h)
  rcases side X cX (by omega) with nx | ny
  · have h1 := no X Y cX cY (by omega) (by omega) (by omega) x (by omega) nx
    have h2 := no X Z cX cZ (by omega) (by omega) (by omega) x (by omega) nx
    have := unique y (by omega) Y Z cY cZ (by omega) (by omega)
      ((side Y cY (by omega)).resolve_left (not_not.mpr h1))
      ((side Z cZ (by omega)).resolve_left (not_not.mpr h2))
    omega
  · have h1 := no X Y cX cY (by omega) (by omega) (by omega) y (by omega) ny
    have h2 := no X Z cX cZ (by omega) (by omega) (by omega) y (by omega) ny
    have := unique x (by omega) Y Z cY cZ (by omega) (by omega)
      ((side Y cY (by omega)).resolve_right (not_not.mpr h1))
      ((side Z cZ (by omega)).resolve_right (not_not.mpr h2))
    omega

lemma finish : OMA.R_sync_avoiding_word_2n_2_R1_H1_R1_H3_R1.H3 := by
  classical
  intro q d L top mono zero pairs _triples _packing witness drop cuts
  obtain ⟨u,hu,uq,six⟩ := witness
  have valid (f) (hf : L f) (X) : d X ≤ 1 + d (X.image f) := hf.2.2 X
  have esc := escape q L cuts u hu uq
  -- Only sets containing q and the unique preimage of q can exceed cost 1.
  have one : (Finset.univ.filter fun x => u x = q).card = 1 := by
    have c := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun x => u x = q)
    rw [Finset.card_univ,Fintype.card_fin] at c
    change (Finset.univ.filter fun x => u x = q).card +
      (Finset.univ.filter fun x => u x ≠ q).card = 7 at c
    omega
  obtain ⟨t,ht⟩ := Finset.card_eq_one.mp one
  have qt : q ≠ t := by
    intro h
    exact uq (Finset.mem_filter.mp (show q ∈ Finset.univ.filter (fun x => u x = q) by
      rw [ht]; simp [h])).2
  let P : Finset (Fin 7) := {q,t}
  have qp : q ∈ P := Finset.mem_insert_self _ _
  have cp : P.card = 2 := Finset.card_pair qt
  have contains (X) (hx : 0 < d X) : q ∈ X := by
    by_contra n
    exact hx.ne' ((zero _).2 n)
  have core (X) (h : 2 ≤ d X) : P ⊆ X := by
    have out := contains (X.image u) (by have := valid u hu X; omega)
    obtain ⟨x,hx,e⟩ := Finset.mem_image.mp out
    have xt : x = t := Finset.mem_singleton.mp (ht ▸
      (show x ∈ Finset.univ.filter (fun x => u x = q) from
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩))
    exact Finset.insert_subset (contains X (by omega)) (Finset.singleton_subset_iff.mpr (xt ▸ hx))
  have hard (f) (hf : L f) : 12 ≤ d (Finset.univ.image f) := by
    have := valid f hf Finset.univ
    omega
  have present (f) (hf : L f) (p) (hp : p ∈ P) :
      1 ≤ (Finset.univ.filter fun x => f x = p).card := by
    obtain ⟨x,hx,e⟩ := Finset.mem_image.mp (core _ (by have := hard f hf; omega) hp :
      p ∈ Finset.univ.image f)
    exact Finset.card_pos.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,e⟩⟩
  obtain ⟨m,hm,p,hp,miss⟩ := lost_point L cuts P ⟨q,qp⟩ (by omega)
  have trip (X : Finset (Fin 7)) (cx : X.card < 4) : d X ≤ 6 := by
    have a := next_bound q P qp L d esc valid 2 core m hm p hp miss X (by omega)
    have b := fibre_card m p
    have c : 4 ≤ (Finset.univ.image m).card := hm.1
    omega
  have rank (f) (hf : L f) : 5 ≤ (Finset.univ.image f).card := by
    by_contra! c
    have a := span_bound q P qp L d esc valid 4 6 (by omega)
      (fun X hx => core X (by omega)) trip (Finset.univ.image f) (by omega)
    have := hard f hf
    omega
  have small (f) (hf : L f) (r) (hr : r ∈ P) (h : r ∉ P.image f) :
      (Finset.univ.filter fun x => f x = r).card ≤ 2 := by
    have a := rank f hf
    have b := fibre_card f r
    by_contra! big
    exact no_three q P qp cp L d cuts esc valid mono top core f hf a r hr h (by omega)
  -- If losing a coordinate has a unique source, add it to the mandatory set.
  by_cases singles : ∃ f, L f ∧ ∃ r ∈ P, r ∉ P.image f ∧
      (Finset.univ.filter fun x => f x = r).card = 1
  · obtain ⟨g,hg,r,hr,gr,sing⟩ := singles
    obtain ⟨y,hy⟩ := Finset.card_eq_one.mp sing
    have gy : g y = r := (Finset.mem_filter.mp
      (show y ∈ Finset.univ.filter (fun x => g x = r) by rw [hy]; simp)).2
    have yp : y ∉ P := fun h => gr (Finset.mem_image.mpr ⟨y,h,gy⟩)
    let R := insert y P
    have qr : q ∈ R := Finset.mem_insert_of_mem qp
    have cr : R.card = 3 := by unfold R; rw [Finset.card_insert_of_notMem yp,cp]
    have core3 (X) (hx : 3 ≤ d X) : R ⊆ X := by
      obtain ⟨z,hz,ez⟩ := Finset.mem_image.mp (core (X.image g)
        (by have := valid g hg X; omega) hr)
      have zy : z = y := Finset.mem_singleton.mp (hy ▸
        (show z ∈ Finset.univ.filter (fun x => g x = r) from
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,ez⟩))
      exact Finset.insert_subset (zy ▸ hz) (core X (by omega))
    have three (X : Finset (Fin 7)) (cx : X.card ≤ 3) : d X ≤ 3 := by
      have := next_bound q P qp L d esc valid 2 core g hg r hr gr X (by omega)
      omega
    obtain ⟨v,hv,s,sr,vs⟩ := lost_point L cuts R ⟨q,qr⟩ (by omega)
    have four0 (X : Finset (Fin 7)) (cx : X.card < 5) : d X ≤ 6 := by
      have := next_bound q R qr L d esc valid 3 core3 v hv s sr vs X (by omega)
      have := fibre_card v s
      have := rank v hv
      omega
    have rank6 (f) (hf : L f) : 6 ≤ (Finset.univ.image f).card := by
      by_contra! c
      have a := span_bound q R qr L d esc valid 5 6 (by omega)
        (fun X hx => core3 X (by omega)) four0 (Finset.univ.image f) (by omega)
      have := hard f hf
      omega
    have four (X : Finset (Fin 7)) (cx : X.card < 5) : d X ≤ 5 := by
      have := next_bound q R qr L d esc valid 3 core3 v hv s sr vs X (by omega)
      have := fibre_card v s
      have := rank6 v hv
      omega
    let a := fun X => d X - 3
    let ok := fun f : Fin 7 → Fin 7 => 6 ≤ (Finset.univ.image f).card ∧
      (∀ X, 0 < a X → R ⊆ X.image f) ∧ ∀ X, a X ≤ 1 + a (X.image f)
    have fits (f) (hf : L f) : ok f := by
      refine ⟨rank6 f hf,fun X hx => core3 _ ?_,fun X => ?_⟩
      · have := valid f hf X
        unfold a at hx
        omega
      · have := valid f hf X
        unfold a
        omega
    refine no_triad R a cr (by simp [a,top]) (fun X Y h => Nat.sub_le_sub_right (mono X Y h) _)
      (fun X hx => core3 X (by unfold a at hx; omega))
      (fun X hx => Nat.sub_eq_zero_of_le (three X hx)) (fun X hx => ?_) (fun X hx => ?_) ?_ ?_
    · have := four X (by omega)
      unfold a
      omega
    · have := span_bound q R qr L d esc valid 5 5 (by omega)
        (fun X hx => core3 X (by omega)) four X hx
      unfold a
      omega
    · intro X hx h
      unfold a at hx h
      obtain ⟨f,hf,e⟩ := drop X (by omega) (by omega)
      exact ⟨f,fits f hf,by unfold a; omega⟩
    · intro r C ne n
      obtain ⟨z,hz,f,hf,h⟩ := cuts r C ne n
      exact ⟨z,hz,f,fits f hf,h⟩
  have double (f) (hf : L f) (r) (hr : r ∈ P) (n : r ∉ P.image f) :
      (Finset.univ.filter fun x => f x = r).card = 2 := by
    have a := present f hf r hr
    have b := small f hf r hr n
    by_contra h
    exact singles ⟨f,hf,r,hr,n,by omega⟩
  have three (X : Finset (Fin 7)) (cx : X.card < 4) : d X ≤ 4 := by
    have := next_bound q P qp L d esc valid 2 core m hm p hp miss X (by omega)
    have := double m hm p hp miss
    omega
  let a := fun X => d X - 2
  have tri (X : Finset (Fin 7)) (c : X.card ≤ 3) : a X ≤ 2 := by
    have := three X (by omega)
    unfold a
    omega
  have four (X : Finset (Fin 7)) (c : X.card ≤ 4) : a X ≤ 7 := by
    have := span_bound q P qp L d esc valid 4 4 (by omega)
      (fun X hx => core X (by omega)) three X c
    unfold a
    omega
  apply SevenQuotient.collapse SevenQuotient.impossible qt (show P = {q,t} from rfl)
    a L (by simp [a,top]) (fun _ _ h => Nat.sub_le_sub_right (mono _ _ h) _) tri four rank
    double _ _ ⟨m,hm,p,hp,miss⟩ esc
  · intro f hf X h
    unfold a at h
    exact core _ (by have := valid f hf X; omega)
  · intro f hf X
    have := valid f hf X
    unfold a
    omega

end SevenGeometry

theorem OMA.solution : OMA.R_sync_avoiding_word_2n_2_R1_H1_R1_H3_R1.H3 := SevenGeometry.finish
