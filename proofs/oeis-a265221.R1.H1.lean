import OMAReductions.R_oeis_a265221_R1
import Mathlib

-- Step oeis-a265221.R1.H1
-- Credit: @StarrySky123123
-- Source: https://oeis.org/A265221
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/87f52d92faa2ffd86093056a2010762a0dadd454/reductions/oeis-a265221.R1.lean

/-!
# Descent to three fixed points for the alternating 5x+1 and 3x+1 map

Let O be the odd part and R(x) = 3 O(5x+1)+1. A full step of the
original map is T(n) = R(O(n)). We can work with the faster map
U(x) = O(R(x)) since T(R(x)) = R(U(x)). The denominator in core
is n with all bits except its lowest set bit cleared. Its correctness
is proved by the even and odd cases, including the convention at zero.

For odd x > 11 we certify only the first drop below x. Strong induction
then handles the rest. For the small inputs we verify a fixed point
of T directly. Each test is an exact kernel computation with unbounded
natural numbers. The 5500-step fuel is a bound on an individual descent,
not on the total number of operations in the OEIS step count.

This covers every input with odd part at most 1000012 and identifies the
eventual value, which is one of 22, 28 and 40.
-/

namespace ReturnPaths
open OMA.S_oeis_a265221 Function

private def core (a : ℕ) : ℕ :=
  Nat.div a (Nat.sub a (Nat.land a (Nat.sub a 1)))

private def skip (a : ℕ) :=
  core (Nat.add (Nat.mul 3 (core (Nat.add (Nat.mul 5 a) 1))) 1)

private def march (t : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive:=fun _ => ℕ → Bool) (fun _ => false)
    (fun _ go x =>
      let y := skip x
      (Nat.ble y t) || go y)

private def test (b s : ℕ) :=
  (List.range s).all (fun j =>
    let a := 2*(b+j)
    march a 5500 (a+1))

private theorem peel (k : ℕ) (hk : k≠0) : core (2*k) = core k := by
  have e : (2*k) &&& (2*k-1) = 2*(k &&& (k-1)) := by
    have a := Nat.bitwise_bit (f:=and) rfl false k true (k-1)
    rw [Nat.bit_val,Nat.bit_val,Nat.bit_val] at a
    simp only [Bool.toNat_false,Bool.toNat_true,Bool.false_and,add_zero] at a
    rw [show 2*(k-1)+1=2*k-1 by omega] at a
    exact a
  change (2*k)/(2*k-(2*k &&& (2*k-1))) = _
  rw [e,←Nat.mul_sub,Nat.mul_div_mul_left _ _ (by decide : 0<2)]
  rfl

private theorem stay (k : ℕ) : core (2*k+1)=2*k+1 := by
  have e : (2*k+1) &&& (2*k) = 2*k := by
    have a := Nat.bitwise_bit (f:=and) rfl true k false k
    rw [Nat.bit_val,Nat.bit_val,Nat.bit_val] at a
    simp only [Bool.toNat_false,Bool.toNat_true,Bool.true_and,add_zero] at a
    change (2*k+1) &&& (2*k) = 2*(k &&& k) at a
    rwa [Nat.and_self] at a
  change (2*k+1)/(2*k+1-((2*k+1) &&& (2*k+1-1))) = _
  rw [Nat.add_sub_cancel,e,Nat.add_sub_cancel_left,Nat.div_one]

theorem core_eq (n : ℕ) : core n=oddPart n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [oddPart]
    split
    · next h =>
      obtain ⟨h0,k,rfl⟩ := h
      rw [peel _ (by omega),Nat.mul_div_cancel_left k (by decide)]
      exact ih _ (by omega)
    · next h =>
      by_cases z : n=0
      · subst n;decide
      have e : n=2*(n/2)+1 := by omega
      exact e.symm ▸ stay (n/2)

/-- The next (unstripped) round if the current odd part is x. -/
private def after (x : ℕ) := 3*core (5*x+1)+1

private theorem next_round (x : ℕ) : T (after x) = after (skip x) := by
  change 3*oddPart (5*oddPart (after x)+1)+1 = 3*core (5*core (after x)+1)+1
  rw [core_eq (after x),core_eq]

private theorem normalized (n : ℕ) : core (core n) = core n ∧ core n ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.even_or_odd n with ⟨k,eq⟩|⟨k,eq⟩
    · by_cases e : k=0
      · rw [e] at eq
        rw [eq]
        decide
      obtain ⟨a,b⟩ := ih k (by omega)
      rw [show n=2*k by omega,peel _ e]
      exact ⟨a,by omega⟩
    · rw [eq,stay,stay]
      exact ⟨rfl,le_rfl⟩

private def Goal (y : ℕ) : Prop := y=22 ∨ y=28 ∨ y=40

private def Reaches (x : ℕ) := ∃ j : ℕ, Goal (T^[j] (after x))

private theorem back {x : ℕ} (h : Reaches (skip x)) : Reaches x := by
  obtain ⟨j,hj⟩ := h
  exact ⟨j+1,by rw [iterate_succ_apply,next_round];exact hj⟩

private theorem post (x j : ℕ) : T^[j] (after x) = after (skip^[j] x) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [iterate_succ_apply',iterate_succ_apply',ih,next_round]

private theorem little (x : ℕ) (h : x ≤ 11) : Reaches x := by
  refine ⟨10,?_⟩
  rw [post]
  unfold Goal
  interval_cases x <;> decide +kernel

private theorem smaller (t k x : ℕ) (ok : march t k x = true) :
    ∃ y ≤ t, core y=y ∧ (Reaches y → Reaches x) := by
  induction k generalizing x with
  | zero => contradiction
  | succ k ih =>
    change (Nat.ble (skip x) t || march t k (skip x)) = true at ok
    rw [Bool.or_eq_true,Nat.ble_eq] at ok
    rcases ok with e|e
    · exact ⟨skip x,e,(normalized (after x)).1,back⟩
    obtain ⟨y,lo,eq,r⟩ := ih _ e
    exact ⟨y,lo,eq,fun h => back (r h)⟩

private theorem extract {a c : ℕ} (ok : test a c = true) (i : ℕ) (hi : i < c) :
    march (2*(a+i)) 5500 (2*(a+i)+1)=true := by
  unfold test at ok
  exact List.all_eq_true.mp ok i (List.mem_range.mpr hi)

set_option maxHeartbeats 1800000 in
private theorem from_tests
    (batches : ∀ b : ℕ, b < 100 → test (5000*b+6) 5000 = true)
    (x : ℕ) (hx : core x=x) (lim : x ≤ 1000012) : Reaches x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases s : x ≤ 11
    · exact little x s
    have odd : x%2=1 := by
      by_contra! even
      have h : core x=core (x/2) := by
        have e := peel (x/2) (by omega)
        rwa [show 2*(x/2)=x by omega] at e
      have := (normalized (x/2)).2
      omega
    let t := x/2-6
    have ht : t < 500000 := by unfold t;omega
    have ok := extract (batches (t/5000) (by omega)) (t%5000) (by omega)
    have u : 2*(5000*(t/5000)+6+t%5000)=x-1 := by unfold t;omega
    rw [u,show x-1+1=x by omega] at ok
    obtain ⟨y,hy,yn,w⟩ := smaller (x-1) 5500 x ok
    exact w (ih y (by omega) yn (by omega))

private theorem fixed {x : ℕ} (h : Goal x) : T x=x := by
  have e : T x=after (core x) := by unfold T after;rw [core_eq x,core_eq]
  rw [e]
  rcases h with rfl|rfl|rfl <;> decide +kernel

private theorem coverage (batches : ∀ b : ℕ, b < 100 → test (5000*b+6) 5000 = true)
    (n : ℕ) (hn : oddPart n ≤ 1000012) :
    ∃ j : ℕ, (T^[j] n=22 ∨ T^[j] n=28 ∨ T^[j] n=40) ∧ T^[j+1] n=T^[j] n := by
  rw [←core_eq] at hn
  obtain ⟨k,h⟩ := from_tests batches (core n) (normalized n).1 hn
  have e : T n = after (core n) := by unfold T after;rw [core_eq n,core_eq]
  have g : Goal (T^[k+1] n) := by rw [iterate_succ_apply,e];exact h
  exact ⟨k+1,g,by rw [iterate_succ_apply'];exact fixed g⟩

-- Disjoint segments keep reductions local to a single kernel decision.
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment000 : test 6 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment001 : test 5006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment002 : test 10006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment003 : test 15006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment004 : test 20006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment005 : test 25006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment006 : test 30006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment007 : test 35006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment008 : test 40006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment009 : test 45006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment010 : test 50006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment011 : test 55006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment012 : test 60006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment013 : test 65006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment014 : test 70006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment015 : test 75006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment016 : test 80006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment017 : test 85006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment018 : test 90006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment019 : test 95006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment020 : test 100006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment021 : test 105006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment022 : test 110006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment023 : test 115006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment024 : test 120006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment025 : test 125006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment026 : test 130006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment027 : test 135006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment028 : test 140006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment029 : test 145006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment030 : test 150006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment031 : test 155006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment032 : test 160006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment033 : test 165006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment034 : test 170006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment035 : test 175006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment036 : test 180006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment037 : test 185006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment038 : test 190006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment039 : test 195006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment040 : test 200006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment041 : test 205006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment042 : test 210006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment043 : test 215006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment044 : test 220006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment045 : test 225006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment046 : test 230006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment047 : test 235006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment048 : test 240006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment049 : test 245006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment050 : test 250006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment051 : test 255006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment052 : test 260006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment053 : test 265006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment054 : test 270006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment055 : test 275006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment056 : test 280006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment057 : test 285006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment058 : test 290006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment059 : test 295006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment060 : test 300006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment061 : test 305006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment062 : test 310006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment063 : test 315006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment064 : test 320006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment065 : test 325006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment066 : test 330006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment067 : test 335006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment068 : test 340006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment069 : test 345006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment070 : test 350006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment071 : test 355006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment072 : test 360006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment073 : test 365006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment074 : test 370006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment075 : test 375006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment076 : test 380006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment077 : test 385006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment078 : test 390006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment079 : test 395006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment080 : test 400006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment081 : test 405006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment082 : test 410006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment083 : test 415006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment084 : test 420006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment085 : test 425006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment086 : test 430006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment087 : test 435006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment088 : test 440006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment089 : test 445006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment090 : test 450006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment091 : test 455006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment092 : test 460006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment093 : test 465006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment094 : test 470006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment095 : test 475006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment096 : test 480006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment097 : test 485006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment098 : test 490006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem segment099 : test 495006 5000 = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
private theorem blocks : ∀ b : ℕ, b < 100 → test (5000*b+6) 5000 = true := by
  intro b h
  interval_cases b
  · exact segment000
  · exact segment001
  · exact segment002
  · exact segment003
  · exact segment004
  · exact segment005
  · exact segment006
  · exact segment007
  · exact segment008
  · exact segment009
  · exact segment010
  · exact segment011
  · exact segment012
  · exact segment013
  · exact segment014
  · exact segment015
  · exact segment016
  · exact segment017
  · exact segment018
  · exact segment019
  · exact segment020
  · exact segment021
  · exact segment022
  · exact segment023
  · exact segment024
  · exact segment025
  · exact segment026
  · exact segment027
  · exact segment028
  · exact segment029
  · exact segment030
  · exact segment031
  · exact segment032
  · exact segment033
  · exact segment034
  · exact segment035
  · exact segment036
  · exact segment037
  · exact segment038
  · exact segment039
  · exact segment040
  · exact segment041
  · exact segment042
  · exact segment043
  · exact segment044
  · exact segment045
  · exact segment046
  · exact segment047
  · exact segment048
  · exact segment049
  · exact segment050
  · exact segment051
  · exact segment052
  · exact segment053
  · exact segment054
  · exact segment055
  · exact segment056
  · exact segment057
  · exact segment058
  · exact segment059
  · exact segment060
  · exact segment061
  · exact segment062
  · exact segment063
  · exact segment064
  · exact segment065
  · exact segment066
  · exact segment067
  · exact segment068
  · exact segment069
  · exact segment070
  · exact segment071
  · exact segment072
  · exact segment073
  · exact segment074
  · exact segment075
  · exact segment076
  · exact segment077
  · exact segment078
  · exact segment079
  · exact segment080
  · exact segment081
  · exact segment082
  · exact segment083
  · exact segment084
  · exact segment085
  · exact segment086
  · exact segment087
  · exact segment088
  · exact segment089
  · exact segment090
  · exact segment091
  · exact segment092
  · exact segment093
  · exact segment094
  · exact segment095
  · exact segment096
  · exact segment097
  · exact segment098
  · exact segment099

/-- The initial value may itself be large. Only its odd part is bounded. -/
theorem fixed_point {n : ℕ} (hn : oddPart n ≤ 1000012) :
    ∃ j : ℕ, (T^[j] n=22 ∨ T^[j] n=28 ∨ T^[j] n=40) ∧ T^[j+1] n=T^[j] n :=
  coverage blocks n hn

theorem million (n : ℕ) (lim : n ≤ 1000012) :
    ∃ i j : ℕ, i < j ∧ T^[i] n = T^[j] n := by
  obtain ⟨j,_,e⟩ := fixed_point (n:=n) (by rw [← core_eq];exact (normalized n).2.trans lim)
  exact ⟨j,j+1,by omega,e.symm⟩

end ReturnPaths

theorem OMA.solution : OMA.R_oeis_a265221_R1.H1 := by
  intro n _ hi
  exact ReturnPaths.million n (by omega)
