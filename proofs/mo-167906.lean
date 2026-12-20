import OMAStatements.S_mo_167906
import Mathlib

-- Problem: mo-167906
-- Upstream: https://mathoverflow.net/questions/167906
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_167906
open OMA.S_mo_167906

lemma bound (R : Nat) (C : Config) (h : BoundedBy R C) : BoundedBy (R+1) (golStep C) := by
  intro x y he
  unfold golStep neighborCount
  have g : ∀ a b : Int, x-1 ≤ a → a ≤ x+1 → y-1 ≤ b → b ≤ y+1 → C a b = false :=
    fun a b ha hb hc hd => h a b (by omega)
  simp (disch := omega) [g]

def idx (x y : Int) := (x + 22 + 45*(y+22)).toNat
def grid (n : Nat) : Config := fun x y =>
  if x.natAbs ≤ 20 ∧ y.natAbs ≤ 20 then n.testBit (idx x y) else false

def parity (a b c : Nat) := a ^^^ b ^^^ c
def carry (a b c : Nat) := (a &&& b) ||| ((a ^^^ b) &&& c)
def rule (a b c d e f g h i : Nat) :=
  let u := parity a b c
  let v := parity d e f
  let w := parity g h 0
  let j := carry a b c
  let k := carry d e f
  let l := carry g h 0
  let m := carry u v w
  let z := parity j k l
  let t := (z &&& m) ||| carry j k l
  ((z ^^^ m) &&& (parity u v w ||| i)) &&& ((z ^^^ m) ^^^ t)

def step (n : Nat) := rule (n <<< 46) (n <<< 45) (n <<< 44) (n <<< 1)
  (n >>> 1) (n >>> 44) (n >>> 45) (n >>> 46) n
def mask : Nat := 157116580089876660404434153463868250703970039798336728787930189970553944011304875567319921786918513629919251802524014867231302084876206026414855245447082934410650580045382094651532207751953716358295403722409032317429931993319291447864126237924146822604125451877278947961245760707007671533444946264939900611493376999860981401776617601728163327680823411796699353813808904486257581017689611947786507176944372520197584489929268538282953519427271953221754870644760613898373170434206557971878426994132736803879133958876580297138104676861454060736891399476084736
def seed : Nat := 153611473926223283131166215033241859562082993806105297963136055676773526689270842520624919587018158221171972309460419128858829148156850141290274904110878768389205963619880175406996525538174152689962351155346074265364630710009428731728197238010960773943292672704114268515579922066572023209698180457442574336
def run : Nat → Nat → Nat
  | 0,n => n
  | t+1,n => step (run t n)
def good : Nat → Nat → Bool
  | 0,n => (n &&& mask) == n
  | t+1,n => good t n && ((run (t+1) n &&& mask) == run (t+1) n)
def joinAt (n t : Nat) := run t n ||| run (t+1) n
def b1 := joinAt seed 0
def b2 := joinAt b1 6
def b3 := joinAt b2 25
def b4 := joinAt b3 6
def b5 := joinAt b4 41

lemma maskCheck : ∀ a b : Fin 41,
    18 < (Int.ofNat a.val - 20).natAbs ∨ 18 < (Int.ofNat b.val - 20).natAbs →
    mask.testBit (idx (Int.ofNat a.val - 20) (Int.ofNat b.val - 20)) = false := by
  decide +kernel

lemma initial : grid seed = blinker := by
  have check : ∀ a b : Fin 41, seed.testBit (idx (Int.ofNat a.val - 20) (Int.ofNat b.val - 20)) =
      blinker (Int.ofNat a.val - 20) (Int.ofNat b.val - 20) := by decide +kernel
  funext x y
  unfold grid
  split
  · have h := check ⟨(x+20).toNat, by omega⟩ ⟨(y+20).toNat, by omega⟩
    dsimp at h
    rwa [show ((x+20).toNat : Int) - 20 = x by omega,
      show ((y+20).toNat : Int) - 20 = y by omega] at h
  · simp [blinker]
    omega

lemma small {n : Nat} (hn : n &&& mask = n) : BoundedBy 18 (grid n) := by
  intro x y he
  unfold grid
  split
  · have h := maskCheck ⟨(x+20).toNat, by omega⟩ ⟨(y+20).toNat, by omega⟩
    dsimp at h
    rw [show ((x+20).toNat : Int) - 20 = x by omega,
      show ((y+20).toNat : Int) - 20 = y by omega] at h
    rw [← hn, Nat.testBit_and, h he, Bool.and_false]
  · rfl

def cell (a b c d e f g h i : Bool) :=
  let n := (if a then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0) +
    (if d then 1 else 0) + (if e then 1 else 0) + (if f then 1 else 0) +
    (if g then 1 else 0) + (if h then 1 else 0)
  n == 3 || (i && n == 2)

def bp (a b c : Bool) := a ^^ b ^^ c
def bc (a b c : Bool) := (a && b) || ((a ^^ b) && c)
lemma truth : ∀ a b c d e f g h i : Bool,
    cell a b c d e f g h i =
    (let u := bp a b c
     let v := bp d e f
     let w := bp g h false
     let j := bc a b c
     let k := bc d e f
     let l := bc g h false
     let m := bc u v w
     let z := bp j k l
     let t := (z && m) || bc j k l
     ((z ^^ m) && (bp u v w || i)) && ((z ^^ m) ^^ t)) := by decide +kernel

lemma bitRule (a b c d e f g h i q : Nat) :
    (rule a b c d e f g h i).testBit q =
    cell (a.testBit q) (b.testBit q) (c.testBit q) (d.testBit q) (e.testBit q)
      (f.testBit q) (g.testBit q) (h.testBit q) (i.testBit q) := by
  rw [truth]
  simp [rule, parity, carry, bp, bc, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor]

lemma advance {n : Nat} (hn : n &&& mask = n) (hs : step n &&& mask = step n) :
    golStep (grid n) = grid (step n) := by
  funext x y
  by_cases he : x.natAbs > 19 ∨ y.natAbs > 19
  · rw [bound 18 _ (small hn) x y he, small hs x y (by omega)]
  change cell (grid n (x-1) (y-1)) (grid n (x) (y-1)) (grid n (x+1) (y-1)) (grid n (x-1) (y)) (grid n (x+1) (y)) (grid n (x-1) (y+1)) (grid n (x) (y+1)) (grid n (x+1) (y+1)) (grid n x y) = _
  unfold grid step
  simp only [if_pos (show x.natAbs ≤ 20 ∧ y.natAbs ≤ 20 by omega), bitRule,
    Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  unfold idx
  congr 1 <;> simp (disch := omega) only [if_pos, decide_eq_true_eq.mpr, Bool.true_and] <;>
    congr 1 <;> omega

lemma valid {n t : Nat} (h : good t n = true) :
    run t n &&& mask = run t n := by
  cases t <;> simp [good, run] at h ⊢
  · exact h
  · exact h.2

lemma simulate {n t : Nat} (h : good t n = true) :
    golIter t (grid n) = grid (run t n) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have g := (Bool.and_eq_true _ _ |>.mp h).1
    rw [golIter, ih g]
    exact advance (valid g) (valid h)

lemma shift {C : Config} {a b : Nat} (h : golIter a C = golIter b C) (r : Nat) :
    golIter (a+r) C = golIter (b+r) C := by
  induction r with
  | zero => exact h
  | succ r ih => exact congrArg golStep ih

lemma repeatAt {C : Config} {t p : Nat} (h : golIter (t+p) C = golIter t C)
    (r n : Nat) : golIter (t+r+n*p) C = golIter (t+r) C := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, show t+r+(n*p+p) = t+p+(r+n*p) by omega, shift h,
      ← Nat.add_assoc, ih]

lemma periodic (C : Config) (t p : Nat) (hp : 1 ≤ p) (h : golIter (t+p) C = golIter t C)
    (x y : Int) : LimSupAlive C x y ↔ ∃ r, r < p ∧ golIter (t+r) C x y = true := by
  constructor
  · intro l
    obtain ⟨k,hk,hx⟩ := l t
    refine ⟨(k-t)%p, Nat.mod_lt _ hp, ?_⟩
    rw [← repeatAt h _ ((k-t)/p), Nat.mul_comm ((k-t)/p), Nat.add_assoc,
      Nat.mod_add_div, Nat.add_sub_of_le hk]
    exact hx
  · rintro ⟨r,_,hr⟩ N
    have := Nat.mul_le_mul_left N hp
    refine ⟨t+r+N*p, by omega, ?_⟩
    rwa [repeatAt h]

lemma frozen {C : Config} {k : Nat} (h : IsStillLife (golIter k C)) (t : Nat) (ht : k ≤ t) :
    golIter t C = golIter k C := by
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ t _ ih => rw [golIter, ih]; exact h

lemma finite {C D : Config} {m : Nat} (h : HasStage C m 0 D) (k : Nat) :
    HasStage C m k (golIter k D) := by
  induction k with
  | zero => exact h
  | succ k ih => exact .succ ih

lemma constantStage {C D : Config} {m : Nat} (h : HasStage C m 0 D) (hd : IsStillLife D)
    (j : Nat) (hj : m ≤ j) (k : Nat) : HasStage C j k D := by
  have f (r : Nat) : golIter r D = D := frozen (k := 0) hd r (by omega)
  suffices g : HasStage C j 0 D by simpa only [f] using finite g k
  induction j, hj using Nat.le_induction with
  | base => exact h
  | succ j _ ih =>
    refine .limit ih (fun x y => ⟨fun hx N => ⟨N, le_rfl, by rwa [f]⟩, ?_⟩)
    intro l
    obtain ⟨r,_,hr⟩ := l 0
    rwa [f] at hr

lemma unique {C D : Config} {m k : Nat} (h : HasStage C m k D) :
    ∀ E, HasStage C m k E → D = E := by
  induction h with
  | zero => intro E he; cases he; rfl
  | succ _ ih =>
    intro E he
    cases he with
    | succ g => rw [ih _ g]
  | limit _ l ih =>
    intro E he
    cases he with
    | limit g L =>
      funext x y
      rw [Bool.eq_iff_iff, l, L, ih _ g]

lemma cycleBlock {C : Config} {m : Nat} (n t : Nat) (x y : Int)
    (a : HasStage C m 0 (grid n))
    (ok : good (t+2) n = true)
    (loop : run (t+2) n = run t n)
    (diff : grid (run t n) x y ≠ grid (run (t+1) n) x y) :
    HasStage C (m+1) 0 (grid (joinAt n t)) ∧
    ∀ k, ∃ D, HasStage C m k D ∧ ¬ IsStillLife D := by
  have g : good (t+1) n = true := (Bool.and_eq_true _ _ |>.mp ok).1
  have f : good t n = true := (Bool.and_eq_true _ _ |>.mp g).1
  have h : golIter (t+2) (grid n) = golIter t (grid n) := by
    rw [simulate ok, simulate f, loop]
  constructor
  · apply HasStage.limit a
    intro i j
    rw [periodic _ t 2 (by omega) h]
    have u : grid (joinAt n t) i j = (grid (run t n) i j || grid (run (t+1) n) i j) := by
      unfold grid joinAt
      split <;> simp [Nat.testBit_or]
    rw [u, Bool.or_eq_true, ← simulate f, ← simulate g]
    constructor
    · rintro (l|l)
      · exact ⟨0, by omega, l⟩
      · exact ⟨1, by omega, l⟩
    · rintro ⟨r,hr,l⟩
      interval_cases r
      · exact .inl l
      · exact .inr l
  · intro k
    refine ⟨_, finite a k, fun hs => diff ?_⟩
    rw [← simulate f, ← simulate g, ← (show golIter (t+k*2) (grid n) = golIter t (grid n) from repeatAt h 0 k), ← repeatAt h 1 k,
      frozen hs _ (by omega), frozen hs (t+1+k*2) (by omega)]

end OMA.Aux_mo_167906

open OMA.Aux_mo_167906 OMA.S_mo_167906

theorem OMA.solution : type_of% @OMA.S_mo_167906.main := by
  refine ⟨fun _ _ _ _ _ h g => unique h _ g,
    fun C h m k => constantStage .zero h m (Nat.zero_le _) k, bound, periodic, ?_, ?_⟩
  · intro C E p hp h ns he
    have loop : golIter (0+p) C = golIter 0 C := by simpa [golIter] using h
    have incl (r : Nat) (x y : Int) (a : golIter r C x y = true) : E x y = true := by
      apply (he x y).mpr
      intro N
      have := Nat.mul_le_mul_left N hp
      refine ⟨0+r+N*p, by omega, ?_⟩
      rw [repeatAt loop, Nat.zero_add]
      exact a
    refine ⟨incl, ?_⟩
    by_contra! no
    have eq (r : Nat) (hr : r < p) : golIter r C = E := by
      funext x y
      apply Bool.eq_iff_iff.mpr
      refine ⟨incl r x y, fun a => ?_⟩
      by_contra! b
      exact no r hr x y (by simpa using b) a
    have h1 : 1 < p := by
      by_contra! le
      obtain rfl : p = 1 := by omega
      exact ns h
    exact ns ((eq 1 h1).trans (eq 0 hp).symm)
  · have a : HasStage blinker 0 0 (grid seed) := by rw [initial]; exact .zero
    obtain ⟨a1,d0⟩ := cycleBlock seed 0 0 1 a (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨a2,d1⟩ := cycleBlock b1 6 1 3 a1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨a3,d2⟩ := cycleBlock b2 25 (-1) 8 a2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨a4,d3⟩ := cycleBlock b3 6 (-1) 11 a3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨a5,d4⟩ := cycleBlock b4 41 (-3) 0 a4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    change HasStage blinker 5 0 (grid b5) at a5
    have ok : good 26 b5 = true := by decide +kernel
    have g : good 25 b5 = true := (Bool.and_eq_true _ _ |>.mp ok).1
    have f : good 24 b5 = true := (Bool.and_eq_true _ _ |>.mp g).1
    have hs : IsStillLife (golIter 25 (grid b5)) := by
      change golIter 26 (grid b5) = _
      rw [simulate ok, simulate g, show run 26 b5 = run 25 b5 by decide +kernel]
    refine ⟨_, hs, finite a5 25, ?_, ?_, ?_, ?_⟩
    · intro k hk
      exact frozen hs k hk ▸ finite a5 k
    · have a6 : HasStage blinker 6 0 (golIter 25 (grid b5)) := by
        apply HasStage.limit a5
        intro x y
        constructor
        · intro hx N
          exact ⟨N+25, by omega, by rwa [frozen hs _ (by omega)]⟩
        · intro l
          obtain ⟨r,hr,hx⟩ := l 25
          rwa [frozen hs r hr] at hx
      exact fun m k hm => constantStage a6 hs m hm k
    · intro m k hm
      interval_cases m
      · exact d0 k
      · exact d1 k
      · exact d2 k
      · exact d3 k
      · exact d4 k
    · intro k hk
      refine ⟨_, finite a5 k, fun h => ?_⟩
      have diff : grid (run 24 b5) 3 (-5) ≠ grid (run 25 b5) 3 (-5) := by decide +kernel
      apply diff
      rw [← simulate f, ← simulate g, frozen h 24 (by omega), frozen h 25 (by omega)]
