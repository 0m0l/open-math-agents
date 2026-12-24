import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H3_R1_H1_R1
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Basic

/-
Released under Apache-2.0.
Ramsey extraction helpers adapted from the merged main-branch reduction by Goodideax:
OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H3_R1_H1_R1
Source commit: f0cdf56f51673b30b660016558836c1248d8da68.
The local finite certificate and its soundness proof were constructed for this submission.
-/

namespace RUPCert

abbrev Lit := Nat × Bool
abbrev Clause := List Lit
abbrev Formula := Array Clause

def clauseEval (v : Nat → Bool) (c : Clause) : Bool :=
  c.any fun l => v l.1 == l.2

def Satisfies (v : Nat → Bool) (F : Formula) : Prop :=
  ∀ c ∈ F, clauseEval v c = true

def flip (l : Lit) : Lit := (l.1, !l.2)

def residual (known : List Lit) (c : Clause) : Clause :=
  c.filter fun l => decide (flip l ∉ known)

private theorem residual_satisfied (v : Nat → Bool) (known : List Lit) (c : Clause)
    (hk : ∀ l ∈ known, v l.1 = l.2) (hc : clauseEval v c = true) :
    clauseEval v (residual known c) = true := by
  simp only [clauseEval, List.any_eq_true, beq_iff_eq] at hc ⊢
  obtain ⟨l, hl, hv⟩ := hc
  refine ⟨l, ?_, hv⟩
  apply List.mem_filter.mpr
  refine ⟨hl, ?_⟩
  simp only [decide_eq_true_eq]
  intro hneg
  have hnegval := hk (flip l) hneg
  have hbad : l.2 = !l.2 := hv.symm.trans hnegval
  cases hbit : l.2 <;> simp [hbit] at hbad

end RUPCert

namespace TreeRUP

open RUPCert

inductive Tree where
  | leaf : Nat → Tree
  | branch : Tree → Tree → Tree

def value : Tree → Nat → Nat
  | .leaf a, _ => a
  | .branch a b, n => if n % 2 = 0 then value a (n / 2) else value b (n / 2)

def unpack : Nat → Nat → Clause
  | 0, _ => []
  | fuel + 1, n =>
      if n = 0 then [] else
        (((n % 512) - 1) / 2, ((n % 512) - 1) % 2 == 1) :: unpack fuel (n / 512)

def clause (t : Tree) (i : Nat) : Clause := unpack 64 (value t i)

def Prefix (v : Nat → Bool) (t : Tree) (n : Nat) : Prop :=
  ∀ i, i < n → clauseEval v (clause t i) = true

def propagate (t : Tree) (known : List Lit) : List Nat → Bool
  | [] => false
  | i :: hs =>
      match residual known (clause t i) with
      | [] => true
      | [l] => propagate t (l :: known) hs
      | _ => false

private theorem propagate_sound (v : Nat → Bool) (t : Tree) (n : Nat)
    (hf : Prefix v t n) :
    ∀ (hs : List Nat), (∀ i ∈ hs, i < n) →
    ∀ (known : List Lit), (∀ l ∈ known, v l.1 = l.2) →
    propagate t known hs = true → False := by
  intro hs
  induction hs with
  | nil => intro _ known _ hrun; simp [propagate] at hrun
  | cons i hs ih =>
      intro hvalid known hk hrun
      have hc := hf i (hvalid i (by simp))
      have hres := RUPCert.residual_satisfied v known (clause t i) hk hc
      cases hr : residual known (clause t i) with
      | nil => simp [hr, clauseEval] at hres
      | cons l ls =>
          cases ls with
          | nil =>
              have hl : v l.1 = l.2 := by simpa [hr, clauseEval] using hres
              apply ih (fun j hj => hvalid j (List.mem_cons_of_mem i hj)) (l :: known)
              · intro q hq
                rcases List.mem_cons.mp hq with rfl | hq
                · exact hl
                · exact hk q hq
              · simpa [propagate, hr] using hrun
          | cons q qs => simp [propagate, hr] at hrun

private theorem rup_sound (v : Nat → Bool) (t : Tree) (n : Nat)
    (hf : Prefix v t n) (hs : List Nat) (hvalid : ∀ i ∈ hs, i < n)
    (hr : propagate t ((clause t n).map flip) hs = true) :
    clauseEval v (clause t n) = true := by
  apply Decidable.byContradiction
  intro hc
  apply propagate_sound v t n hf hs hvalid ((clause t n).map flip) ?_ hr
  intro l hl
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hl
  have hne : v q.1 ≠ q.2 := by
    intro hqv
    apply hc
    simp only [clauseEval, List.any_eq_true, beq_iff_eq]
    exact ⟨q, hq, hqv⟩
  cases hv : v q.1 <;> cases hb : q.2
  · exact (hne (hv.trans hb.symm)).elim
  · simp [RUPCert.flip, hv, hb]
  · simp [RUPCert.flip, hv, hb]
  · exact (hne (hv.trans hb.symm)).elim

def hints : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, n =>
      if n = 0 then [] else (n % 1024 - 1) :: hints fuel (n / 1024)

def verify (t : Tree) (n : Nat) : List (List Nat) → Bool
  | [] => true
  | hs :: ps =>
      ((hs.all fun i => decide (i < n)) && propagate t ((clause t n).map flip) hs) &&
        verify t (n + 1) ps

theorem verify_sound {t : Tree} {n : Nat} {ps : List (List Nat)}
    (h : verify t n ps = true) (v : Nat → Bool) (hf : Prefix v t n) :
    Prefix v t (n + ps.length) := by
  induction ps generalizing n with
  | nil => simpa using hf
  | cons hs ps ih =>
      have hh : ((hs.all fun i => decide (i < n)) = true ∧
          propagate t ((clause t n).map flip) hs = true) ∧
          verify t (n + 1) ps = true := by
        simpa only [verify, Bool.and_eq_true] using h
      have hvalid : ∀ i ∈ hs, i < n := by
        simpa only [List.all_eq_true, decide_eq_true_eq] using hh.1.1
      have hc := rup_sound v t n hf hs hvalid hh.1.2
      have hnext : Prefix v t (n + 1) := by
        intro i hi
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
        · exact hf i hi
        · exact hc
      have ht := ih hh.2 hnext
      simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1 ps.length] using ht

end TreeRUP

namespace Local12Cert

def decode (z : Int) : RUPCert.Lit := (z.natAbs - 1, decide (0 < z))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
def inputPart0 : List (List Int) := [
[-2,-3,-15],
[-2,-4,-16],
[-3,-4,-28],
[-17,-23,-59],
[-21,-22,-106],
[-21,-23,-107],
[-21,-24,-108],
[-22,-23,-119],
[-22,-24,-120],
[-23,-24,-132],
[-29,-32,-56],
[-29,-33,-57],
[-30,-31,-67],
[-30,-32,-68],
[-30,-33,-69],
[-31,-32,-80],
[-31,-33,-81],
[-31,-34,-82],
[-31,-35,-83],
[-31,-36,-84],
[-32,-33,-93],
[-32,-34,-94],
[-32,-35,-95],
[-32,-36,-96],
[-33,-34,-106],
[-33,-35,-107],
[-33,-36,-108],
[-34,-35,-119],
[-34,-36,-120],
[-41,-42,-54]
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
def inputPart1 : List (List Int) := [
[-41,-43,-55],
[-41,-45,-57],
[-41,-46,-58],
[-41,-47,-59],
[-41,-48,-60],
[-42,-43,-67],
[-42,-44,-68],
[-42,-45,-69],
[-42,-46,-70],
[-42,-47,-71],
[-42,-48,-72],
[-43,-44,-80],
[-43,-45,-81],
[-43,-46,-82],
[-43,-47,-83],
[-43,-48,-84],
[-44,-45,-93],
[-44,-46,-94],
[-44,-47,-95],
[-44,-48,-96],
[-45,-46,-106],
[-45,-47,-107],
[-45,-48,-108],
[-46,-47,-119],
[-46,-48,-120],
[-54,-55,-67],
[-54,-56,-68],
[-54,-57,-69],
[-54,-58,-70],
[-54,-59,-71]
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
def inputPart2 : List (List Int) := [
[-54,-60,-72],
[-55,-56,-80],
[-55,-57,-81],
[-55,-58,-82],
[-55,-59,-83],
[-55,-60,-84],
[-56,-57,-93],
[-56,-58,-94],
[-56,-59,-95],
[-56,-60,-96],
[-57,-58,-106],
[-57,-59,-107],
[-57,-60,-108],
[-58,-59,-119],
[-58,-60,-120],
[-67,-68,-80],
[-67,-69,-81],
[-67,-70,-82],
[-67,-71,-83],
[-67,-72,-84],
[-68,-69,-93],
[-68,-70,-94],
[-68,-71,-95],
[-68,-72,-96],
[-69,-70,-106],
[-69,-71,-107],
[-69,-72,-108],
[-70,-71,-119],
[-70,-72,-120],
[-80,-81,-93]
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
def inputPart3 : List (List Int) := [
[-80,-82,-94],
[-80,-83,-95],
[-80,-84,-96],
[-81,-82,-106],
[-81,-83,-107],
[-81,-84,-108],
[-82,-83,-119],
[-82,-84,-120],
[-93,-94,-106],
[-93,-95,-107],
[-93,-96,-108],
[-94,-96,-120],
[-106,-108,-120],
[5,6,7,9,54,55,57,67,69,81],
[5,6,7,12,54,55,60,67,72,84],
[5,6,8,12,54,56,60,68,72,96],
[5,6,9,12,54,57,60,69,72,108],
[5,6,11,12,54,59,60,71,72,132],
[5,7,8,9,55,56,57,80,81,93],
[5,7,8,10,55,56,58,80,82,94],
[5,7,8,11,55,56,59,80,83,95],
[5,7,8,12,55,56,60,80,84,96],
[5,7,9,10,55,57,58,81,82,106],
[5,7,9,11,55,57,59,81,83,107],
[5,7,9,12,55,57,60,81,84,108],
[5,7,10,11,55,58,59,82,83,119],
[5,7,10,12,55,58,60,82,84,120],
[5,7,11,12,55,59,60,83,84,132],
[5,8,9,10,56,57,58,93,94,106],
[5,8,9,11,56,57,59,93,95,107]
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
def inputPart4 : List (List Int) := [
[5,8,9,12,56,57,60,93,96,108],
[5,8,10,11,56,58,59,94,95,119],
[5,8,10,12,56,58,60,94,96,120],
[5,8,11,12,56,59,60,95,96,132],
[5,9,10,11,57,58,59,106,107,119],
[5,9,10,12,57,58,60,106,108,120],
[5,9,11,12,57,59,60,107,108,132],
[5,10,11,12,58,59,60,119,120,132],
[6,7,8,9,67,68,69,80,81,93],
[6,7,8,10,67,68,70,80,82,94],
[6,7,8,11,67,68,71,80,83,95],
[6,7,8,12,67,68,72,80,84,96],
[6,7,9,10,67,69,70,81,82,106],
[6,7,9,11,67,69,71,81,83,107],
[6,7,9,12,67,69,72,81,84,108],
[6,7,10,11,67,70,71,82,83,119],
[6,7,10,12,67,70,72,82,84,120],
[6,7,11,12,67,71,72,83,84,132],
[6,8,9,10,68,69,70,93,94,106],
[6,8,9,11,68,69,71,93,95,107],
[6,8,9,12,68,69,72,93,96,108],
[6,8,10,11,68,70,71,94,95,119],
[6,8,10,12,68,70,72,94,96,120],
[6,8,11,12,68,71,72,95,96,132],
[6,9,10,11,69,70,71,106,107,119],
[6,9,10,12,69,70,72,106,108,120],
[6,9,11,12,69,71,72,107,108,132],
[6,10,11,12,70,71,72,119,120,132],
[7,8,9,10,80,81,82,93,94,106],
[7,8,9,11,80,81,83,93,95,107]
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
def inputPart5 : List (List Int) := [
[7,8,9,12,80,81,84,93,96,108],
[7,8,10,11,80,82,83,94,95,119],
[7,8,10,12,80,82,84,94,96,120],
[7,8,11,12,80,83,84,95,96,132],
[7,9,10,11,81,82,83,106,107,119],
[7,9,10,12,81,82,84,106,108,120],
[7,9,11,12,81,83,84,107,108,132],
[7,10,11,12,82,83,84,119,120,132],
[8,9,10,11,93,94,95,106,107,119],
[8,9,10,12,93,94,96,106,108,120],
[8,9,11,12,93,95,96,107,108,132],
[8,10,11,12,94,95,96,119,120,132],
[9,10,11,12,106,107,108,119,120,132],
[15,16,17,18,28,29,30,41,42,54],
[15,16,17,19,28,29,31,41,43,55],
[15,16,18,19,28,30,31,42,43,67],
[15,17,18,19,29,30,31,54,55,67],
[15,17,19,20,29,31,32,55,56,80],
[15,17,19,21,29,31,33,55,57,81],
[15,18,19,20,30,31,32,67,68,80],
[15,19,20,21,31,32,33,80,81,93],
[15,20,21,22,32,33,34,93,94,106],
[16,17,19,20,41,43,44,55,56,80],
[16,17,20,21,41,44,45,56,57,93],
[16,17,20,22,41,44,46,56,58,94],
[16,17,21,22,41,45,46,57,58,106],
[16,18,19,20,42,43,44,67,68,80],
[16,18,20,21,42,44,45,68,69,93],
[16,18,21,22,42,45,46,69,70,106],
[16,19,20,21,43,44,45,80,81,93]
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
def inputPart6 : List (List Int) := [
[16,20,21,22,44,45,46,93,94,106],
[16,21,22,23,45,46,47,106,107,119],
[17,19,20,21,55,56,57,80,81,93],
[17,19,20,22,55,56,58,80,82,94],
[17,19,21,22,55,57,58,81,82,106],
[17,20,21,22,56,57,58,93,94,106],
[17,20,21,23,56,57,59,93,95,107],
[18,19,20,21,67,68,69,80,81,93],
[18,19,20,22,67,68,70,80,82,94],
[18,19,21,22,67,69,70,81,82,106],
[18,20,21,22,68,69,70,93,94,106],
[19,20,21,22,80,81,82,93,94,106],
[28,29,34,35,41,46,47,58,59,119],
[28,29,35,36,41,47,48,59,60,132],
[28,30,34,35,42,46,47,70,71,119],
[28,30,35,36,42,47,48,71,72,132],
[28,34,35,36,46,47,48,119,120,132],
[29,31,34,35,55,58,59,82,83,119],
[29,31,34,36,55,58,60,82,84,120],
[29,31,35,36,55,59,60,83,84,132],
[30,31,34,35,67,70,71,82,83,119],
[30,31,35,36,67,71,72,83,84,132],
[30,32,34,35,68,70,71,94,95,119],
[31,32,34,35,80,82,83,94,95,119],
[31,32,35,36,80,83,84,95,96,132],
[31,34,35,36,82,83,84,119,120,132],
[32,34,35,36,94,95,96,119,120,132],
[42,44,45,46,68,69,70,93,94,106],
[2],
[3]
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
def inputPart7 : List (List Int) := [
[4],
[-5],
[-6],
[-7],
[-8],
[-9],
[-10],
[-11],
[-12],
[54,58,60,70,72,120],
[55,57,60,81,84,108],
[56,57,59,93,95,107],
[57,58,59,106,107,119],
[67,68,69,80,81,93],
[67,68,70,80,82,94],
[67,68,71,80,83,95],
[67,69,70,81,82,106],
[67,69,72,81,84,108],
[67,71,72,83,84,132],
[68,69,71,93,95,107],
[68,71,72,95,96,132],
[69,70,71,106,107,119],
[69,70,72,106,108,120],
[69,71,72,107,108,132],
[80,81,82,93,94,106],
[81,82,84,106,108,120],
[81,83,84,107,108,132],
[93,94,96,106,108,120],
[-17,18],
[17,18,-29,30]
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
def inputPart8 : List (List Int) := [
[17,18,29,30,-41,42],
[-18,19],
[18,19,-30,31],
[18,19,30,31,-42,43],
[-19,20],
[19,20,-31,32],
[19,20,31,32,-43,44],
[19,20,-31,-32,-43,44],
[-20,21],
[20,21,-32,33],
[20,21,32,33,-44,45],
[20,21,-32,-33,-44,45],
[-21,22],
[21,22,-33,34],
[21,22,-33,-34,-45,46],
[-22,23],
[22,23,-34,35],
[-22,-23,-34,35],
[-22,-23,34,35,-46,47],
[22,23,-34,-35,-46,47],
[-23,24],
[-23,-24,-35,36],
[-23,-24,35,36,-47,48],
[30,31,32,35,36,59,60,71,72,80,84,96,132],
[29,30,35,41,42,47,59,60,69,71,72,107,132],
[17,18,19,29,30,31,35,36,41,42,59,60,67,71,72,132],
[41,42,45,46,48,58,60,69,71,72,108,120,132],
[18,19,20,21,22,68,70,72,81,82,94,106,120],
[41,42,45,47,48,57,60,70,71,72,108,120,132],
[41,42,45,46,48,57,59,60,70,72,108,120,132]
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
def inputPart9 : List (List Int) := [
[17,18,19,20,22,55,57,58,68,70,82,94,106],
[18,19,20,21,22,57,58,69,70,80,82,94,106],
[17,18,21,29,30,41,42,45,47,48,59,60,69,71,72,132],
[18,19,20,21,22,56,58,67,70,82,93,94,106],
[18,19,20,21,22,54,58,67,70,82,93,94,106],
[17,18,19,20,21,55,57,60,68,69,81,93,108],
[17,18,19,20,21,55,57,68,69,72,81,93,108],
[41,44,45,46,48,57,59,60,94,96,108,120,132],
[29,34,35,41,46,47,59,60,94,95,119,120,132],
[29,30,31,35,36,59,60,67,70,72,84,120,132],
[29,30,31,34,35,58,59,67,71,83,119,120,132],
[29,34,35,41,46,47,58,60,94,95,119,120,132],
[17,18,19,20,21,56,57,60,67,69,81,93,108],
[17,18,19,20,21,56,57,67,69,81,93,96,108],
[41,44,46,47,48,56,60,93,96,108,119,120,132],
[41,44,45,46,48,58,60,93,96,108,119,120,132],
[17,18,19,20,21,54,57,69,80,81,93,96,108],
[17,18,19,20,21,54,57,69,72,80,81,93,108],
[17,18,19,20,21,41,44,54,56,68,80,81,93],
[29,30,31,34,35,36,54,60,67,72,84,119,120,132],
[30,31,34,35,36,58,60,67,72,84,119,120,132],
[41,44,45,46,48,56,60,96,106,108,119,120,132]
]

def inputData : List (List Int) := [inputPart0,inputPart1,inputPart2,inputPart3,inputPart4,inputPart5,inputPart6,inputPart7,inputPart8,inputPart9].flatten

def formula : RUPCert.Formula := (inputData.map (fun c => c.map decode)).toArray

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
def treePart0 : TreeRUP.Tree :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf 7604739) (.leaf 2254783089536111)) (.branch (.leaf 9412828204) (.leaf 5002448692374598))) (.branch (.branch (.leaf 450486906497174112022043660) (.leaf 1498082107963583567034)) (.branch (.leaf 11643065) (.leaf 22314065)))) (.branch (.branch (.branch (.leaf 43313773) (.leaf 7473962550917312)) (.branch (.leaf 2760203862099) (.leaf 19114289828))) (.branch (.branch (.leaf 576007000989294446983017528) (.leaf 90144521174336672098133225303160)) (.branch (.leaf 141648187007437694091288502411) (.leaf 16131335303))))) (.branch (.branch (.branch (.branch (.leaf 30193233) (.leaf 8382004812425332)) (.branch (.leaf 60463329078849869117627831688906786) (.leaf 9770147359910))) (.branch (.branch (.leaf 639334841183902264100135952) (.leaf 8601314933)) (.branch (.leaf 3218165332202591) (.leaf 1929061833147789456)))) (.branch (.branch (.branch (.leaf 62212771) (.leaf 14865193849046)) (.branch (.leaf 800105359666388112) (.leaf 72819))) (.branch (.branch (.leaf 6625953458491526) (.leaf 2561252225383959595)) (.branch (.leaf 145105454401537365193038343919) (.leaf 0)))))) (.branch (.branch (.branch (.branch (.branch (.leaf 42238525) (.leaf 6552011293648034)) (.branch (.leaf 11511095546858197274655489432795535557281826) (.leaf 1661132369110060244))) (.branch (.branch (.leaf 576461234481749291133051916) (.leaf 44122)) (.branch (.leaf 3823037820708120183) (.leaf 7985832202324)))) (.branch (.branch (.branch (.leaf 48566919) (.leaf 3392339458035083428)) (.branch (.leaf 7244978341877622288247132004419796279389) (.leaf 4935585991810696))) (.branch (.branch (.leaf 4) (.leaf 90116121569870668968545654255828)) (.branch (.leaf 2910714059963014473283458041863045480688) (.leaf 31251643))))) (.branch (.branch (.branch (.branch (.leaf 49592919) (.leaf 6694408526829756)) (.branch (.leaf 151113382335833815691661935421573) (.leaf 204557880181682676518520))) (.branch (.branch (.leaf 387499741638503248843786272) (.leaf 16799397)) (.branch (.leaf 39) (.leaf 28107887)))) (.branch (.branch (.branch (.leaf 513360511899752169713703946) (.leaf 152232243653642279810230340624474)) (.branch (.leaf 3052159727731) (.leaf 7983856424542))) (.branch (.branch (.leaf 2961061601364002) (.leaf 46653)) (.branch (.leaf 4498772830277) (.leaf 0))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
def treePart1 : TreeRUP.Tree :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf 62676523) (.leaf 4403873221744)) (.branch (.leaf 85808715387402461790320179933640762) (.leaf 37271158))) (.branch (.branch (.leaf 581079266216166557532298252) (.leaf 150959578759516336955570375983200)) (.branch (.leaf 11643067) (.leaf 15593435248)))) (.branch (.branch (.branch (.leaf 56422001) (.leaf 3876339808026736)) (.branch (.leaf 263) (.leaf 5002381055540846))) (.branch (.branch (.leaf 576234118168713510710705212) (.leaf 671417424060729666866388)) (.branch (.leaf 1203842719984212) (.leaf 59989))))) (.branch (.branch (.branch (.branch (.leaf 37535315) (.leaf 4726132394497238)) (.branch (.leaf 4294900663658290316) (.leaf 7607687145646784))) (.branch (.branch (.leaf 392231331096246770256593950) (.leaf 4403847030414)) (.branch (.leaf 2983716777080) (.leaf 28122759)))) (.branch (.branch (.branch (.leaf 406880334261507097148004362) (.leaf 16811095)) (.branch (.leaf 800105359672951942) (.leaf 4798281516392586))) (.branch (.branch (.leaf 8459121200273546) (.leaf 9770409437912)) (.branch (.leaf 18315917283292453227286782094372538511) (.leaf 0)))))) (.branch (.branch (.branch (.branch (.branch (.leaf 55346753) (.leaf 8452235556112552)) (.branch (.leaf 85825311269616579533700764758734906) (.leaf 11973747798))) (.branch (.branch (.leaf 581192824805876089396142094) (.leaf 28882028)) (.branch (.leaf 14413353353939071133455815693360245) (.leaf 7358786899545)))) (.branch (.branch (.branch (.leaf 62725771) (.leaf 1124680768498601768303708)) (.branch (.leaf 7370864923279) (.leaf 19082580079))) (.branch (.branch (.leaf 19) (.leaf 4022310211180660)) (.branch (.leaf 15734724207) (.leaf 71))))) (.branch (.branch (.branch (.branch (.leaf 35446379) (.leaf 5711442183553210)) (.branch (.leaf 6185122367) (.leaf 9786513743479))) (.branch (.branch (.leaf 513360511899752172941233186) (.leaf 16849572)) (.branch (.leaf 3241782284509227) (.leaf 11617397)))) (.branch (.branch (.branch (.leaf 523164366151176169705709578) (.leaf 1054386629902602433674)) (.branch (.leaf 3772717166827151) (.leaf 7983856402013))) (.branch (.branch (.leaf 21543) (.leaf 23900755)) (.branch (.leaf 2254764202844302) (.leaf 0))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
def treePart2 : TreeRUP.Tree :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf 55334441) (.leaf 4403873221750)) (.branch (.leaf 24621) (.leaf 5002450202322540))) (.branch (.branch (.leaf 513360512332943808138845196) (.leaf 1275747481412224753880)) (.branch (.leaf 12796219429517) (.leaf 30455995)))) (.branch (.branch (.branch (.leaf 49605231) (.leaf 4130975307858)) (.branch (.leaf 12153990) (.leaf 72915))) (.branch (.branch (.leaf 639448397607653610293332024) (.leaf 176008049212975917791022438516)) (.branch (.leaf 19477091660689271271802417684339036784) (.leaf 30781553))))) (.branch (.branch (.branch (.branch (.leaf 35434067) (.leaf 5639138549790884)) (.branch (.leaf 29) (.leaf 58422385133294559132372587583144))) (.branch (.branch (.leaf 266370561268189484584288286) (.leaf 104526190297202963104483468)) (.branch (.leaf 5653243948) (.leaf 14372653145)))) (.branch (.branch (.branch (.leaf 56458937) (.leaf 31296)) (.branch (.leaf 13021387601785667455015518144670855) (.leaf 1071575069787250796114))) (.branch (.branch (.leaf 9300241421507718) (.leaf 7612772116129399)) (.branch (.leaf 69869485998999945220996889348311) (.leaf 0)))))) (.branch (.branch (.branch (.branch (.branch (.leaf 48529983) (.leaf 7466661637579938)) (.branch (.leaf 70214099991151341610866255712503842) (.leaf 57))) (.branch (.branch (.leaf 513474070922653340002689038) (.leaf 14786290284)) (.branch (.leaf 166628803655605761176932202622729407692472779791528419716216) (.leaf 59500)))) (.branch (.branch (.branch (.leaf 55383689) (.leaf 3391432639024011428)) (.branch (.leaf 145256243272796529785382907363606790517589998219657851497592) (.leaf 9770274189456))) (.branch (.branch (.leaf 11) (.leaf 5781398068156556)) (.branch (.leaf 45729) (.leaf 56731757))))) (.branch (.branch (.branch (.branch (.leaf 56409689) (.leaf 14862771661962)) (.branch (.leaf 134701) (.leaf 5010695037497440))) (.branch (.branch (.leaf 513474069623078427954794528) (.leaf 7367656793719)) (.branch (.leaf 1203842988419666) (.leaf 93)))) (.branch (.branch (.branch (.leaf 581079265782974919107157002) (.leaf 1002213663045718822189196)) (.branch (.leaf 3052159727757) (.leaf 1714331545073921215))) (.branch (.branch (.leaf 20517) (.leaf 9773361452661)) (.branch (.leaf 33) (.leaf 0))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
def treePart3 : TreeRUP.Tree :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf 34896443) (.leaf 4722279529402512)) (.branch (.leaf 85825283981743034568483472897779794) (.leaf 37271147))) (.branch (.branch (.leaf 523164366584367808130850828) (.leaf 16537787)) (.branch (.leaf 1562698901928000) (.leaf 204559840337749046570069)))) (.branch (.branch (.branch (.leaf 42275461) (.leaf 6553651159019658)) (.branch (.leaf 3823141652373548272) (.leaf 9770275480694))) (.branch (.branch (.leaf 639221282594192738691350590) (.leaf 3913740685770795)) (.branch (.leaf 2111563096144783983) (.leaf 4722207332819058))))) (.branch (.branch (.branch (.branch (.leaf 43301461) (.leaf 9230727323816)) (.branch (.leaf 2485465664574) (.leaf 2922112145093631656))) (.branch (.branch (.leaf 387386183481985355405083680) (.leaf 2983448340600)) (.branch (.leaf 688423070710922348) (.leaf 2129577160868958328)))) (.branch (.branch (.branch (.leaf 450486906063982473596902410) (.leaf 36933)) (.branch (.leaf 13115342283928081675065961797957253) (.leaf 28370006))) (.branch (.branch (.leaf 9303546405145762) (.leaf 1311216069962082873462)) (.branch (.leaf 4124145061767280) (.leaf 0)))))) (.branch (.branch (.branch (.branch (.branch (.leaf 62688835) (.leaf 7607537109099706)) (.branch (.leaf 85825311390745759470542930672922706) (.leaf 6334166919381))) (.branch (.branch (.leaf 639334840750710625674994702) (.leaf 990709390347089561739)) (.branch (.leaf 3218165332229717) (.leaf 987679658561997184728)))) (.branch (.branch (.branch (.leaf 50155167) (.leaf 1135566111220994867808424)) (.branch (.leaf 283703600142180722479660095086127779941140468701371109538) (.leaf 37297780))) (.branch (.branch (.leaf 7611391018067054) (.leaf 6275505917017)) (.branch (.leaf 3878542334823055) (.leaf 61))))) (.branch (.branch (.branch (.branch (.leaf 37547627) (.leaf 8388615022398626)) (.branch (.leaf 12180669) (.leaf 5002376625851510))) (.branch (.branch (.leaf 455332054544627168526224420) (.leaf 32860)) (.branch (.leaf 42366018706923214482946228332) (.leaf 237)))) (.branch (.branch (.branch (.leaf 576461234048557652707910666) (.leaf 88812875264063135639271700516984)) (.branch (.leaf 52506940456658629752592867399) (.leaf 15593469535))) (.branch (.branch (.leaf 22569) (.leaf 12232212011)) (.branch (.leaf 1154439258836900980) (.leaf 0))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
def treePart4 : TreeRUP.Tree :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf 14421509) (.leaf 2254783089536116)) (.branch (.leaf 3313593861823019) (.leaf 9770410464875))) (.branch (.branch (.leaf 460177202592080218575346700) (.leaf 150959592831910201630832089150650)) (.branch (.leaf 557101749491367528771965692796329788311304539044651150) (.leaf 15593469548)))) (.branch (.branch (.branch (.leaf 48554607) (.leaf 13088707412156)) (.branch (.leaf 12180543) (.leaf 37332596))) (.branch (.branch (.leaf 576120559145812340421720120) (.leaf 175993400202500398842559663296)) (.branch (.leaf 2111700135774576877) (.leaf 15734967996))))) (.branch (.branch (.branch (.branch (.leaf 31243857) (.leaf 8137920799958)) (.branch (.leaf 85825311274461727581153955475913788) (.leaf 297321346777702216490739635798))) (.branch (.branch (.leaf 639448399773611795963979794) (.leaf 8601314950)) (.branch (.leaf 2150597548081733) (.leaf 507509782391383262291080)))) (.branch (.branch (.branch (.leaf 55408313) (.leaf 8068311121)) (.branch (.leaf 2773626208905) (.leaf 15593421931))) (.branch (.branch (.leaf 7470378657059974) (.leaf 3209623971670128)) (.branch (.leaf 145105454401537365193045380240) (.leaf 0)))))) (.branch (.branch (.branch (.branch (.branch (.leaf 43289149) (.leaf 6696041680264358)) (.branch (.leaf 68917323186045264889027124464208932) (.leaf 5010908591469139))) (.branch (.branch (.leaf 639334840317518987249853452) (.leaf 6660853014510245)) (.branch (.leaf 54982579627722268678627304589) (.leaf 15600506412)))) (.branch (.branch (.branch (.leaf 49617543) (.leaf 796588777901974644)) (.branch (.leaf 1562705780586630) (.leaf 46161))) (.branch (.branch (.leaf 8) (.leaf 12237254699)) (.branch (.leaf 283409201420148971302583915) (.leaf 119))))) (.branch (.branch (.branch (.branch (.leaf 55359065) (.leaf 9783702790336)) (.branch (.leaf 10567229) (.leaf 37332569))) (.branch (.branch (.leaf 513246953310042641077389344) (.leaf 3773958265326709)) (.branch (.leaf 35) (.leaf 107)))) (.branch (.branch (.branch (.leaf 523050807994658276267006986) (.leaf 91412312113410218434531999399002)) (.branch (.leaf 1562705780611724) (.leaf 3348928059780181))) (.branch (.branch (.leaf 8336985124) (.leaf 23900715)) (.branch (.leaf 4124823698598104) (.leaf 0))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
def treePart5 : TreeRUP.Tree :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf 29130297) (.leaf 122411)) (.branch (.leaf 85825283981743016121809767663970386) (.leaf 7506156115594))) (.branch (.branch (.leaf 513474070489461701577547788) (.leaf 44094)) (.branch (.leaf 26695144950328989877257429892263) (.leaf 780333863593383029)))) (.branch (.branch (.branch (.leaf 62713459) (.leaf 795524853037840500)) (.branch (.leaf 3773954774065781) (.leaf 5002381046115400))) (.branch (.branch (.leaf 576347676325231404149407804) (.leaf 2561254211657446544)) (.branch (.leaf 25006996039) (.leaf 4722218861441113))))) (.branch (.branch (.branch (.branch (.leaf 42250837) (.leaf 4726132414433420)) (.branch (.leaf 48518207) (.leaf 1498081400909975325834))) (.branch (.branch (.leaf 450486905197599199974149150) (.leaf 991231737544649808013)) (.branch (.leaf 1676757442974009973) (.leaf 14372627034)))) (.branch (.branch (.branch (.leaf 522937249838140382828304394) (.leaf 17074220)) (.branch (.leaf 1562705780598414) (.leaf 7983832284278))) (.branch (.branch (.leaf 7472031152030880) (.leaf 1301193269973676128)) (.branch (.leaf 1081119883071921880619) (.leaf 0)))))) (.branch (.branch (.branch (.branch (.branch (.leaf 56397377) (.leaf 4018740019652796)) (.branch (.leaf 70214099976625194735677006102939682) (.leaf 19082303602))) (.branch (.branch (.leaf 576461234914940929558193166) (.leaf 20921567234442773916039723493156027)) (.branch (.leaf 8200057232046891949726360539351079352838188) (.leaf 2530471328663803024)))) (.branch (.branch (.branch (.leaf 49104543) (.leaf 671355093714668058908766)) (.branch (.leaf 7370864923277) (.leaf 37270671))) (.branch (.branch (.leaf 23) (.leaf 672090189936994335932095)) (.branch (.leaf 30727287) (.leaf 96))))) (.branch (.branch (.branch (.branch (.leaf 36497003) (.leaf 5921991701919936)) (.branch (.leaf 12155605) (.leaf 19114284658))) (.branch (.branch (.leaf 518319218103723119656587298) (.leaf 16860839)) (.branch (.leaf 553535348065257107561093) (.leaf 22646)))) (.branch (.branch (.branch (.leaf 581192823939492812545859594) (.leaf 152264362611880783972433150918848)) (.branch (.leaf 3052159727749) (.leaf 30731889))) (.branch (.branch (.leaf 3172580957639720) (.leaf 1311361910013846655072)) (.branch (.leaf 4403836333734) (.leaf 0))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
def treePart6 : TreeRUP.Tree :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf 56385065) (.leaf 2254783089533092)) (.branch (.leaf 3384100313914925) (.leaf 9770410551403))) (.branch (.branch (.leaf 523050808427849914692148236) (.leaf 23456772735953414229994107371118830)) (.branch (.leaf 1660418631164256283906532296610947750489232) (.leaf 15593419895)))) (.branch (.branch (.branch (.leaf 55371377) (.leaf 2255793906834544)) (.branch (.leaf 23739) (.leaf 1311793378299091933807))) (.branch (.branch (.leaf 581079265782974925562215482) (.leaf 15173242813260368175379058412377141366)) (.branch (.leaf 1203839230322750) (.leaf 59990))))) (.branch (.branch (.branch (.branch (.leaf 36484691) (.leaf 6766965823185032)) (.branch (.leaf 55) (.leaf 5002311261334666))) (.branch (.branch (.leaf 324512577213024020863140894) (.leaf 2254772645193869)) (.branch (.leaf 6399653884631) (.leaf 28071588)))) (.branch (.branch (.branch (.leaf 62762707) (.leaf 8209608767)) (.branch (.leaf 7372208163973) (.leaf 4087734489415776))) (.branch (.branch (.leaf 9301893910174856) (.leaf 2561254211692111987)) (.branch (.leaf 1081119883071921880737) (.leaf 0)))))) (.branch (.branch (.branch (.branch (.branch (.leaf 49580607) (.leaf 7610971721884840)) (.branch (.leaf 85825311327862118605433910381283386) (.leaf 6130558884947))) (.branch (.branch (.leaf 523164367017559446555992078) (.leaf 521455053173429946119336)) (.branch (.leaf 2424768225400559621294555874522912135620084702368) (.leaf 116)))) (.branch (.branch (.branch (.leaf 56434313) (.leaf 3357307359186719884)) (.branch (.leaf 3390621746405121141) (.leaf 37270638))) (.branch (.branch (.leaf 15) (.leaf 1311362161798120265359)) (.branch (.leaf 15732371033) (.leaf 58478))))) (.branch (.branch (.branch (.branch (.leaf 62701147) (.leaf 6629255488292004)) (.branch (.leaf 112347057838905546997021763) (.leaf 5010695037497464))) (.branch (.branch (.leaf 450486906063982476824431650) (.leaf 16833190)) (.branch (.leaf 7574318012501) (.leaf 11594896)))) (.branch (.branch (.branch (.leaf 513474070056270063152406538) (.leaf 1002879040545515145599140)) (.branch (.leaf 390719294614321806549) (.leaf 1714648194744403158))) (.branch (.branch (.leaf 3102074505547814) (.leaf 55597127)) (.branch (.leaf 4403836333685) (.leaf 0))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
def treePart7 : TreeRUP.Tree :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf 35947067) (.leaf 7609735308171402)) (.branch (.leaf 68917295893316905746572305787013154) (.leaf 12925191369940))) (.branch (.branch (.leaf 581192824372684450971000844) (.leaf 8606231123)) (.branch (.leaf 12937409141387) (.leaf 59481)))) (.branch (.branch (.branch (.leaf 43326085) (.leaf 795735972416944220)) (.branch (.leaf 38101522017172046078560387574928) (.leaf 2561219095630508142))) (.branch (.branch (.leaf 639448399340420163993897024) (.leaf 6192732719759275244502195667279618829736175)) (.branch (.leaf 21686510123144538567268205652184) (.leaf 61013))))) (.branch (.branch (.branch (.branch (.leaf 48542295) (.leaf 5009256094987478)) (.branch (.leaf 110121) (.leaf 766014166163428185533062))) (.branch (.branch (.leaf 455104937365208104798536736) (.leaf 16799395)) (.branch (.leaf 616367257078244414) (.leaf 28071513)))) (.branch (.branch (.branch (.leaf 460177202158888580150205450) (.leaf 121902780051022545150720030576760)) (.branch (.leaf 2424740258362115999343965117265934059344684694672) (.leaf 7983856424640))) (.branch (.branch (.leaf 18465) (.leaf 19082830933)) (.branch (.leaf 1081300027057016438828) (.leaf 0)))))) (.branch (.branch (.branch (.branch (.branch (.leaf 28617297) (.leaf 4097894900660416)) (.branch (.leaf 70217932697138209163620830850598946) (.leaf 24163031))) (.branch (.branch (.leaf 576461235348132567983334416) (.leaf 4403873245829)) (.branch (.leaf 5921965125674) (.leaf 2530471328925950086)))) (.branch (.branch (.branch (.leaf 55921313) (.leaf 9783702790336)) (.branch (.leaf 409653944149190713454) (.leaf 9773233789119))) (.branch (.branch (.leaf 8388615010314354) (.leaf 37049193628511912226429050881118352)) (.branch (.leaf 283409090627268471647457520) (.leaf 167))))) (.branch (.branch (.branch (.branch (.leaf 42263149) (.leaf 14865193849046)) (.branch (.leaf 409650599784845715589) (.leaf 37332587))) (.branch (.branch (.leaf 513474070489461704805077028) (.leaf 185)) (.branch (.leaf 1016718663360266191034) (.leaf 67)))) (.branch (.branch (.branch (.leaf 639334839884327348824712202) (.leaf 152412982663093347802501253527646)) (.branch (.leaf 102552618079411386235532944) (.leaf 4087734476252279))) (.branch (.branch (.leaf 3243087275251754) (.leaf 36396)) (.branch (.leaf 154946214435090857651662941) (.leaf 0))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
def treePart8 : TreeRUP.Tree :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf 8130051) (.leaf 591077868256398207069)) (.branch (.leaf 9412827691) (.leaf 69))) (.branch (.branch (.leaf 455332054544627165298695180) (.leaf 152413166400670678723288529204344)) (.branch (.leaf 15833784044075198361092387566199710489672) (.leaf 15593469529)))) (.branch (.branch (.branch (.leaf 43839085) (.leaf 13082527116474)) (.branch (.leaf 795628475290829475) (.leaf 19114289855))) (.branch (.branch (.leaf 638880606825064143099819064) (.leaf 28465791047)) (.branch (.leaf 11970314991) (.leaf 8056310113467))))) (.branch (.branch (.branch (.branch (.leaf 30718545) (.leaf 8458833456328818)) (.branch (.leaf 43942559372524404521406710015592003642) (.leaf 422284350053547700210269))) (.branch (.branch (.leaf 639448399340420157538838544) (.leaf 991195673426225335947)) (.branch (.leaf 22565978) (.leaf 14372653176)))) (.branch (.branch (.branch (.leaf 62738083) (.leaf 30777)) (.branch (.leaf 3338306164702174421) (.leaf 142))) (.branch (.branch (.leaf 6696459642146950) (.leaf 2561254211692112034)) (.branch (.leaf 283409090628002666392652844) (.leaf 0)))))) (.branch (.branch (.branch (.branch (.branch (.leaf 42763837) (.leaf 4092397071988900)) (.branch (.leaf 68917323186045264889167861952564260) (.leaf 343845487165210277354203226))) (.branch (.branch (.leaf 581306382529202344409703436) (.leaf 23362139)) (.branch (.leaf 11409125770482529181970456577596987576479) (.leaf 15597328520)))) (.branch (.branch (.branch (.leaf 49092231) (.leaf 2057519710935794852)) (.branch (.leaf 200048205937562093665447) (.leaf 19082569298))) (.branch (.branch (.leaf 6) (.leaf 5002449632143450)) (.branch (.leaf 4194799292808943) (.leaf 61038))))) (.branch (.branch (.branch (.branch (.leaf 50118231) (.leaf 5075914283122876)) (.branch (.leaf 1001532446240343620892807) (.leaf 54865))) (.branch (.branch (.leaf 450373347474272944960587808) (.leaf 32811)) (.branch (.leaf 37) (.leaf 54898)))) (.branch (.branch (.branch (.leaf 518205659947205222990355466) (.leaf 1133777175900982250390692)) (.branch (.leaf 1562705780611185) (.leaf 9357682073690))) (.branch (.branch (.leaf 19491) (.leaf 9770402911372)) (.branch (.leaf 259381256846708039551585395) (.leaf 0))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
def treePart9 : TreeRUP.Tree :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf 68967981) (.leaf 121387)) (.branch (.leaf 11511095545560123030950728183515445577926690) (.leaf 19082794579))) (.branch (.branch (.leaf 639107724004483200372448268) (.leaf 32441)) (.branch (.leaf 54982579922851452271092095602) (.leaf 30455928)))) (.branch (.branch (.branch (.leaf 62188147) (.leaf 3946296799454296)) (.branch (.leaf 48) (.leaf 19083869324))) (.branch (.branch (.leaf 639107724004483206827506748) (.leaf 19094905043)) (.branch (.leaf 315580250245329377365) (.leaf 117))))) (.branch (.branch (.branch (.branch (.leaf 41725525) (.leaf 5709096072335498)) (.branch (.leaf 4294900663658278004) (.leaf 19114275542))) (.branch (.branch (.leaf 387499741205311610418645022) (.leaf 8601274995)) (.branch (.leaf 1526147555860620) (.leaf 3767698880798320)))) (.branch (.branch (.branch (.leaf 464908792049823739988154378) (.leaf 12096667223)) (.branch (.leaf 14141971045145063806631646135628955885) (.leaf 2091192725410987604))) (.branch (.branch (.leaf 9303546398841994) (.leaf 2059420894315470452)) (.branch (.leaf 553533380132824002876996) (.leaf 0)))))) (.branch (.branch (.branch (.branch (.branch (.leaf 55872065) (.leaf 8125033303208)) (.branch (.leaf 85825311327862118569405113362319418) (.leaf 9770132875871))) (.branch (.branch (.leaf 639221282594192732236292110) (.leaf 4403873221795)) (.branch (.leaf 46153403279610346398496469078801623) (.leaf 7358798426247)))) (.branch (.branch (.branch (.leaf 48579231) (.leaf 647117453503792451680)) (.branch (.leaf 145256243272796529909585968684243268116862809530652130577550) (.leaf 37270641))) (.branch (.branch (.leaf 21) (.leaf 90116242086083352106587929776751)) (.branch (.leaf 4592284780) (.leaf 89))))) (.branch (.branch (.branch (.branch (.leaf 35971691) (.leaf 5781257702689980)) (.branch (.leaf 5654017090) (.leaf 9786513745040))) (.branch (.branch (.leaf 513474070056270066379935778) (.leaf 32909)) (.branch (.leaf 44076) (.leaf 22690)))) (.branch (.branch (.branch (.leaf 576347675892039759269208074) (.leaf 1054386624954825274506)) (.branch (.leaf 2561427109720432712) (.leaf 15734751343))) (.branch (.branch (.leaf 8874906664) (.leaf 37271129)) (.branch (.leaf 4403836333680) (.leaf 0))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
def treePart10 : TreeRUP.Tree :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf 55859753) (.leaf 3781102136544371)) (.branch (.leaf 9681788461) (.leaf 9770410551411))) (.branch (.branch (.leaf 518205660380396861415496716) (.leaf 1718433449335258142856)) (.branch (.leaf 47191945469059998349214163183) (.leaf 7983830986347)))) (.branch (.branch (.branch (.leaf 50130543) (.leaf 2115330746407046)) (.branch (.leaf 23738) (.leaf 5001831690334316))) (.branch (.branch (.leaf 576234117735521872285563962) (.leaf 12095197268506575821125177622240142879816)) (.branch (.leaf 8054973968991) (.leaf 30732373))))) (.branch (.branch (.branch (.branch (.leaf 35959379) (.leaf 6696043835640968)) (.branch (.leaf 31) (.leaf 19114275441))) (.branch (.branch (.leaf 324399019056506127424438302) (.leaf 16799443)) (.branch (.leaf 5660506715) (.leaf 28110447)))) (.branch (.branch (.branch (.leaf 62750395) (.leaf 8338319960)) (.branch (.leaf 13098079212513353334682828989316310) (.leaf 2092920058178224211))) (.branch (.branch (.leaf 7542537329382536) (.leaf 12107300219752911936330910098212636913772)) (.branch (.leaf 18315917283287387519824928514019236056) (.leaf 0)))))) (.branch (.branch (.branch (.branch (.branch (.leaf 49055295) (.leaf 5711290506470614)) (.branch (.leaf 85825284098016957606230342966489170) (.leaf 9770139445873))) (.branch (.branch (.leaf 518319218970106393279340558) (.leaf 276055932842630819248451666)) (.branch (.leaf 14582920046199) (.leaf 59436)))) (.branch (.branch (.branch (.leaf 55909001) (.leaf 3824761566640294028)) (.branch (.leaf 3390621746405122167) (.leaf 19082566776))) (.branch (.branch (.leaf 13) (.leaf 841386273151320397016)) (.branch (.leaf 7575145067170) (.leaf 110804))))) (.branch (.branch (.branch (.branch (.leaf 62175835) (.leaf 16524655532176)) (.branch (.leaf 837050809256082107) (.leaf 2565475859198701711))) (.branch (.branch (.leaf 576461233615366017510298656) (.leaf 8618593422)) (.branch (.leaf 22328381) (.leaf 11608159)))) (.branch (.branch (.branch (.leaf 639107723571291561947307018) (.leaf 91417123808565251751276595166298)) (.branch (.leaf 513459664446255714223320302) (.leaf 3246595734040153))) (.branch (.branch (.leaf 8605945894) (.leaf 23900767)) (.branch (.leaf 2254764165360239) (.leaf 0))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
def treePart11 : TreeRUP.Tree :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf 35421755) (.leaf 6762836208459912)) (.branch (.leaf 85825283981733405332048199224436818) (.leaf 72795))) (.branch (.branch (.leaf 576347676325231397694349324) (.leaf 302806227383911840829625)) (.branch (.leaf 3052146292828) (.leaf 59484)))) (.branch (.branch (.branch (.leaf 42800773) (.leaf 1660286363346474124)) (.branch (.leaf 4735820982437873148496154247492853273477836014) (.leaf 9770275480647))) (.branch (.branch (.leaf 639448398907228525568755774) (.leaf 23623400572812176683434279126318557376)) (.branch (.leaf 82727470867708353299198090) (.leaf 31238765))))) (.branch (.branch (.branch (.branch (.leaf 43826773) (.leaf 6557240960029836)) (.branch (.leaf 12718225797162) (.leaf 5707250283385999))) (.branch (.branch (.leaf 450259789317755051521885216) (.leaf 8390401742413964)) (.branch (.leaf 14859141702251) (.leaf 14372614792)))) (.branch (.branch (.branch (.leaf 455332054111435526873553930) (.leaf 9419657312)) (.branch (.leaf 18065722721532851452938173111384028029048) (.leaf 2456720136249339989))) (.branch (.branch (.leaf 8459121212881082) (.leaf 2563824052599577205)) (.branch (.leaf 553505403562690784372899) (.leaf 0)))))) (.branch (.branch (.branch (.branch (.branch (.leaf 28091985) (.leaf 4168126740658366)) (.branch (.leaf 85825311390745759470683667892318290) (.leaf 2561183365669103320))) (.branch (.branch (.leaf 639448398907228519113697294) (.leaf 132564550221048164320003587236)) (.branch (.leaf 3218165332229721) (.leaf 1929061833128900751)))) (.branch (.branch (.branch (.leaf 55396001) (.leaf 9230727323816)) (.branch (.leaf 1958694159839240721646) (.leaf 37283516))) (.branch (.branch (.leaf 7542537323078768) (.leaf 23630846118810768656269004370855665852)) (.branch (.leaf 69869595198541199404264925028395) (.leaf 143))))) (.branch (.branch (.branch (.branch (.leaf 41737837) (.leaf 5786758743675042)) (.branch (.leaf 97734669737100201370394758) (.leaf 5002379980499078))) (.branch (.branch (.leaf 513360512332943811366374436) (.leaf 64)) (.branch (.leaf 4124146672123453) (.leaf 239)))) (.branch (.branch (.branch (.leaf 581306382096010705984562186) (.leaf 85227389752049809096256622487718)) (.branch (.leaf 5852881794655) (.leaf 399980460360843456117))) (.branch (.branch (.leaf 9143867434) (.leaf 2561253730495794248)) (.branch (.leaf 2254764177415822) (.leaf 0))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
def treePart12 : TreeRUP.Tree :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf 30693921) (.leaf 302629325068612242315358)) (.branch (.leaf 3313593727343660) (.leaf 19082832939))) (.branch (.branch (.leaf 465022350639533271851998220) (.leaf 1276289812911285134552)) (.branch (.leaf 5961250437) (.leaf 832033990873918266482)))) (.branch (.branch (.branch (.leaf 49079919) (.leaf 16521191075032)) (.branch (.leaf 23615) (.leaf 1660498762133466279))) (.branch (.branch (.leaf 638994164981582036538521656) (.leaf 90116121197043669909003488520302)) (.branch (.leaf 82727471408144156872752778) (.leaf 30732384))))) (.branch (.branch (.branch (.branch (.leaf 34908755) (.leaf 8140905048184)) (.branch (.leaf 85825311390840262140432544436891730) (.leaf 2925941885432302752))) (.branch (.branch (.leaf 261525413220736431307636766) (.leaf 258915137150483046674301091)) (.branch (.leaf 9419144235) (.leaf 2216568724331195904114)))) (.branch (.branch (.branch (.leaf 55933625) (.leaf 31803)) (.branch (.leaf 513459664447102062896944366) (.leaf 223326691182133335825115737))) (.branch (.branch (.leaf 7611391024370822) (.leaf 176063896371960796715715714798)) (.branch (.leaf 3774501202025587) (.leaf 0)))))) (.branch (.branch (.branch (.branch (.branch (.leaf 43814461) (.leaf 5637771685321840)) (.branch (.leaf 70214099976634639468572376649189410) (.leaf 59))) (.branch (.branch (.leaf 639448398474036880688556044) (.leaf 5646421908588)) (.branch (.leaf 635638440029062806540726825988871727103645951985250469) (.leaf 30469739)))) (.branch (.branch (.branch (.leaf 50142855) (.leaf 6555447273787530)) (.branch (.leaf 15748713452437756178625157729656990396584) (.leaf 6213634691215))) (.branch (.branch (.leaf 9) (.leaf 671417426840637575863945)) (.branch (.leaf 4124146672170146) (.leaf 29046687830))))) (.branch (.branch (.branch (.branch (.leaf 55884377) (.leaf 7475598941296778)) (.branch (.leaf 5686188095) (.leaf 5010698956538000))) (.branch (.branch (.leaf 450486905630790838399290400) (.leaf 2259306111614072)) (.branch (.leaf 31291) (.leaf 84)))) (.branch (.branch (.branch (.leaf 576234117735521865830505482) (.leaf 61025777881778233783472316015706)) (.branch (.leaf 3777662681472135) (.leaf 15593469579))) (.branch (.branch (.leaf 3031568053455908) (.leaf 15195756151)) (.branch (.leaf 2111455137967669460) (.leaf 0))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
def treePart13 : TreeRUP.Tree :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf 29655609) (.leaf 5707717091071110)) (.branch (.leaf 78019056971668015292208230665571364) (.leaf 37271083))) (.branch (.branch (.leaf 518319218536914754854199308) (.leaf 81469)) (.branch (.leaf 3595248951101308083361148598808923414670) (.leaf 30455916)))) (.branch (.branch (.branch (.leaf 41750149) (.leaf 2961552865012870)) (.branch (.leaf 7463562703907911) (.leaf 5002381046091373))) (.branch (.branch (.leaf 576347676758423042574549054) (.leaf 110661)) (.branch (.leaf 6128967173206) (.leaf 31251055))))) (.branch (.branch (.branch (.branch (.leaf 42776149) (.leaf 5786747718934696)) (.branch (.leaf 1269260313208894) (.leaf 19114275465))) (.branch (.branch (.leaf 513474069189886789529653278) (.leaf 16799365)) (.branch (.leaf 3899567134971361400) (.leaf 28071537)))) (.branch (.branch (.branch (.leaf 638994165414773668508604426) (.leaf 3035619440707)) (.branch (.leaf 1562705780598434) (.leaf 781208191303215735))) (.branch (.branch (.leaf 8459121206577314) (.leaf 343765454525978457843492488)) (.branch (.leaf 2111562271624847423) (.leaf 0)))))) (.branch (.branch (.branch (.branch (.branch (.leaf 62163523) (.leaf 6692879780654266)) (.branch (.leaf 70217932697034280207650288725149730) (.leaf 19114275436))) (.branch (.branch (.leaf 581306382962393982834844686) (.leaf 8601314886)) (.branch (.leaf 4289825714208804960) (.leaf 3767704794215536)))) (.branch (.branch (.branch (.leaf 49629855) (.leaf 331581345777661317304392)) (.branch (.leaf 28471232069) (.leaf 72794))) (.branch (.branch (.leaf 8454163727968364) (.leaf 9770409437780)) (.branch (.leaf 1310802653126727352464) (.leaf 86))))) (.branch (.branch (.branch (.branch (.leaf 37022315) (.leaf 13079022751936)) (.branch (.leaf 2754439053378) (.leaf 5002379980499087))) (.branch (.branch (.leaf 450486906497174115249572900) (.leaf 32931)) (.branch (.leaf 15732371057) (.leaf 44)))) (.branch (.branch (.branch (.leaf 639221281727809455386009610) (.leaf 76353831045610082528956158360766)) (.branch (.leaf 5005407806402728) (.leaf 11035272282))) (.branch (.branch (.leaf 3172580823159848) (.leaf 397062285583077714482276396)) (.branch (.leaf 8601242839) (.leaf 0))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
def treePart14 : TreeRUP.Tree :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf 62151211) (.leaf 155877822893295387347040395)) (.branch (.leaf 85794800984910760772111388446325820) (.leaf 19082833108))) (.branch (.branch (.leaf 576234118168713504255646732) (.leaf 152412866851317420246893050499192)) (.branch (.leaf 12796219429519) (.leaf 30455898)))) (.branch (.branch (.branch (.leaf 55896689) (.leaf 2262803267260550)) (.branch (.leaf 46) (.leaf 1311344176952875515501))) (.branch (.branch (.leaf 639107723571291568402365498) (.leaf 343765721119093589435590700)) (.branch (.leaf 8055127351403) (.leaf 60023))))) (.branch (.branch (.branch (.branch (.leaf 37010003) (.leaf 7468729656480930)) (.branch (.leaf 4294900663658302628) (.leaf 3242752957042367))) (.branch (.branch (.leaf 387386183048793716979942430) (.leaf 4403852822644)) (.branch (.leaf 1101105941428416583) (.leaf 7358785041552)))) (.branch (.branch (.branch (.leaf 392344890119147937318049802) (.leaf 33855)) (.branch (.leaf 800105359666388129) (.leaf 4097761085023369))) (.branch (.branch (.leaf 8388615016618122) (.leaf 5002449632211156)) (.branch (.leaf 1310802651595303599174) (.leaf 0)))))) (.branch (.branch (.branch (.branch (.branch (.leaf 50105919) (.leaf 3878421802339492)) (.branch (.leaf 85825224560611648797171402313070650) (.leaf 55380))) (.branch (.branch (.leaf 576347676758423036119490574) (.leaf 520514377308841670440128)) (.branch (.leaf 107387852710620178305887372) (.leaf 14372630619)))) (.branch (.branch (.branch (.leaf 62200459) (.leaf 799262786422654116)) (.branch (.leaf 74371196555671823250116048570166773294520549166115277946535056) (.leaf 37270635))) (.branch (.branch (.leaf 17) (.leaf 5001965233840343)) (.branch (.leaf 15732371008) (.leaf 216))))) (.branch (.branch (.branch (.branch (.leaf 34921067) (.leaf 6696184770571450)) (.branch (.leaf 219427847341626361150528) (.leaf 9786513745112))) (.branch (.branch (.leaf 455332054111435530101083170) (.leaf 32877)) (.branch (.leaf 1995137219166469427392) (.leaf 5948158071)))) (.branch (.branch (.branch (.leaf 518319218103723116429058058) (.leaf 1002879042792370105043084)) (.branch (.leaf 52506940484328745863022985846) (.leaf 3348922255360162))) (.branch (.branch (.leaf 3102074371067942) (.leaf 9770402950251)) (.branch (.leaf 2254764202844280) (.leaf 0))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
def treePart15 : TreeRUP.Tree :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf 41713213) (.leaf 9914694561900)) (.branch (.leaf 68917295941693030947443296937462820) (.leaf 47148))) (.branch (.branch (.leaf 639221282161001093811150860) (.leaf 16387472146011)) (.branch (.leaf 2021777460476591736) (.leaf 7987459283106)))) (.branch (.branch (.branch (.leaf 43851397) (.leaf 6552011293648034)) (.branch (.leaf 7378252404367) (.leaf 2970403295341))) (.branch (.branch (.leaf 513474070489461711260135508) (.leaf 46139454243773782511895374978983980)) (.branch (.leaf 12947853355) (.leaf 61096))))) (.branch (.branch (.branch (.branch (.leaf 49067607) (.leaf 7609196027647162)) (.branch (.leaf 9993302) (.leaf 5707250283385989))) (.branch (.branch (.leaf 513133395153524747638686752) (.leaf 8390401742424232)) (.branch (.leaf 41) (.leaf 54827)))) (.branch (.branch (.branch (.leaf 465022350206341633426856970) (.leaf 45801591267782390129692965925008)) (.branch (.leaf 7368857189519) (.leaf 9357688367702))) (.branch (.branch (.leaf 8068024354) (.leaf 46678)) (.branch (.leaf 17061443) (.leaf 0)))))) (.branch (.branch (.branch (.branch (.branch (.leaf 29667921) (.leaf 7712450641088)) (.branch (.leaf 70214100029865320484105312139757602) (.leaf 343755982192987849091020382))) (.branch (.branch (.leaf 581306383395585621259985936) (.leaf 4403873245859)) (.branch (.leaf 22057) (.leaf 7358798426202)))) (.branch (.branch (.branch (.leaf 56446625) (.leaf 9924632974550)) (.branch (.leaf 102424054359664234559521517) (.leaf 37283467))) (.branch (.branch (.leaf 6555447274836102) (.leaf 1311362156386361361515)) (.branch (.leaf 553533380132824002937477) (.leaf 133))))) (.branch (.branch (.branch (.branch (.leaf 42788461) (.leaf 16524661835944)) (.branch (.leaf 54619572241208943466534189140) (.leaf 37332593))) (.branch (.branch (.leaf 513474070922653343230218278) (.leaf 66)) (.branch (.leaf 23374521) (.leaf 91)))) (.branch (.branch (.branch (.leaf 639448398040845242263414794) (.leaf 1053882297116570752186)) (.branch (.leaf 5961249468) (.leaf 7983856410744))) (.branch (.branch (.leaf 23595) (.leaf 396802140066849411352841332)) (.branch (.leaf 1154448941842488947) (.leaf 0))))))

def tree : TreeRUP.Tree :=
  .branch (.branch (.branch (.branch (treePart0) (treePart1)) (.branch (treePart2) (treePart3))) (.branch (.branch (treePart4) (treePart5)) (.branch (treePart6) (treePart7)))) (.branch (.branch (.branch (treePart8) (treePart9)) (.branch (treePart10) (treePart11))) (.branch (.branch (treePart12) (treePart13)) (.branch (treePart14) (treePart15))))

def block0 : List (List Nat) := ([
1262802,
2311379,
3360979,
108986490889850137548646615,
98094341067895155283159255,
81145744702444806962637015,
262165753,
267359876323621,
249076,
265472486649,
275151844359,
74649861396210837321948081451567454503,
201520742101586942921274939224058970369226596645054325383045210157275636951,
206465362437531231526,
257966325,
272992590073,
267274,
381998773080650081632665456220260379904488340651808038,
233092153177069745862147482784200960283942,
61327881621562646248107953343486245
] : List Nat).map (TreeRUP.hints 64)

def block1 : List (List Nat) := ([
286261419286200569,
53438444381623388466184447269,
303704918205296775787776,
49604859,
337656763748942542357849206218661557504,
102890311917313791149213214793947,
211415914946413926282534,
282920050810838279737498330578410875298994150425215815211324711,
205561113003487474297853221,
415439577333201282808766327258604797,
37330403509599351191096388327481401806023779546,
303444614660490987304192,
424740908877680791551551482912696656535405128773956448399414227752406741001729389095544373349450909190097882155808585508611510150296350560828480807,
187658965567090329085086627685158395542674484247247168030694762949232018703722704290547409362545244824879388230129870906633488746252860050215574821,
367261423854399452395495319740333640387593514563992155933038655820434099378552378836541692482855,
866562276137185498447273839782341106223983145700351090537665480670230324373734172067493319571100451065240512140768731207331606443359245607,
316744,
267592,
162081137432573255044260058,
192469899537596868160841
] : List Nat).map (TreeRUP.hints 64)

def block2 : List (List Nat) := ([
88444169083430665679348948,
120547902086556295851621324857093329944598055164818692838967696601,
86488878380346404727003,
152340474476662157822565508315,
372183194485675729229274674786528169214306523,
399084209517999253336570837065648185985060599752009,
755433340316420428902980139552220848207785762118259227351258110083852175440877705036211509307077185908038095325916301915289989729785127,
319275687390675641519268059,
317612611309269728699687,
164952294846538933467,
163798246342513616090,
366504643927,
142436951796583082061423927515,
433918936113369006197431183689364344310771126621409155812124891,
141197801649733544935331946714,
374086871210598730,
202112813537537745063985371342259315930,
118226495802124027521239,
390039145843570026717307238166950556499995750331963956816058789746650324504062868897853000366563779447149107446801025325395645735,
607945322174769910453570310668419529529760151368269673916541532166871176348402366426967726783517328160365862
] : List Nat).map (TreeRUP.hints 64)

def block3 : List (List Nat) := ([
228785957589476283603858901902766751498528461661241185208447022081037201987385615690145692175816916004787310599462,
175351139372559983834,
215600968556432042781300765218085,
163644942542136538,
120626000744589881263185317851389442984426031676240608639777210254043758500358819431697872452208334118,
126485529367439014522987522455698976186628166004642706063312460380713413104634136177138350044441998533104934,
142747758676701114295086409,
344038638792475788818239985283202476962964206523451903409058808888821045911452772964116753026118641571310467388774037186704842201383,
208781184223889067466672697977245406840421906717903859967269,
76867322357272559939093631900224529771044169,
862789699364179220677387250426847427338855573643529850994389538248976167316049658347887429639719333197284043873621287,
666066473854781677648372869222224728263674909442381674133284685849318802733109528087670411089978571192959697266544831090192034116383181790902021870374322659621,
513118947276893908334828211327038331709925994147571281191080203559786641354399416204700645302708541052565109838100624958592294,
40684353921386684593293557178954792311151834,
161827595863174901097691,
150006041720975683469143369,
411711062937942635229899349536282537589487557422486001039258353999183411130988450389233782762242827402907574196705359398524197159,
608387553716969038156252055545644996949087719872885525057544551439654,
315582436543339053986834098083567900980795480905066238929887739462532614348642599,
144127934454899793945818
] : List Nat).map (TreeRUP.hints 64)

def block4 : List (List Nat) := ([
242126327482325051387955519606494627739503818323740641952875417099520333768178094128425443040550,
398706233835742426,
597269071548566228888144526033796589191630682869135295115374217264253998085632174027549490629087369509,
149441351854982692215960768192976286159539928034886065592653280319156400076789018602028385784555279808339528961973170394435458342,
141538838653047679580595419,
296327533349382472,
1208432369905819414858925655535000147668903242015353592244990047349847115009413158528852181433258397860712199769568808263424702998629552649516561503527,
117771295044806255179210237144,
127597250800984788578669306268919888310588437575013482069086038941698058888783244357591252723556909422134730022,
189471376013404748151260407003,
515013690390056410782512184869104706114809,
554810477416299849314400364950389093461532731143010985213371739047929981332378229781747244326,
334022319161158022684954548676292670764020913156667711447924897533626679789692949799,
368056310929770640745058804238249994708282584,
346674612916710493818032619401732315,
306957406873179434899434534293249074978467218346170029002692577076865595540550651801877947819172138833034935496642425929372967,
148656870393076541212692013274,
321662846095374817137248585,
41782008117949807650373444592686601942708526412982346971,
149896020539926078338783994075
] : List Nat).map (TreeRUP.hints 64)

def block5 : List (List Nat) := ([
368441035150386800642262104070806593310485223185954692430238785396889758959216484543143064028569213174518904710401558274296288551,
258147928375241485484818865394007030888310809662633426038725233026973045280800464088,
338037474414342495205185545545,
417539178541229604754575153732401982059120031108317375142181,
794771546083242019212835446529737679102447303384113081426124573240938748307628084872360745274479911,
319672326980867414032053154751782,
390160443,
112569554236598049075176663,
168411062658895406299,
80659667117090342671581884756097537946555223596244,
353907042107143615202335841272460004715127327988527516544688931211823084276948183271100461487787929455892877097691873762522,
44682106781768759922485055398560704486152400210939302102,
269647225174768397797499218944792421631799608975489745705979584145621,
430634494011,
222322705980343436194762338902626802874966808408300411095,
98551440085348095223576176824833762522,
135456939898917904129100978451481307998110731105923731033296193655097891452315977,
306759340618570516809,
48327305897748821573858895171165252948053528352591514294932432091,
296328632861010248
] : List Nat).map (TreeRUP.hints 64)

def block6 : List (List Nat) := ([
191064638644907242451856713,
197117539962659440823594313,
20764533992468863680501030,
217057487412078284323142154971342250314,
215399901202690783281220516726591155529,
291003742764631577849,
181369594862938654791393498,
271845704,
23055702722785607101441185666297,
46861875149422288004272070560269516218985910647602963919080067981189450,
289228495069514,
174118191013637087451,
96809170521147643542324037325397201070408,
110511735885044123677484844227210062152,
209184386533465594407208230,
85976726768467857455148249,
43718677655270732713990439,
182047375557834002162230979913,
258148125938,
426237
] : List Nat).map (TreeRUP.hints 64)

def block7 : List (List Nat) := ([
255408,
251313,
248242,
290786389771532953715528614673827250,
233460633959511186586834860058628219236084705107309284184729008505580500206002,
290815717480324317618,
45842449229522086163031999827237,
94610061834855460859094,
442652172616,
315982275867820963366326158770,
102727423952114409823888385549629801058895704398110861140694949734621366611260410248699390280,
208867774582696793803075152023602951191880109639786039879121533348749277624946187959299982996824789581607187617174423401146269904290599846216,
48374092220505875332955912979888,
286569032136252612690878993027690655726232715928264571731936898052877450942018827470686536,
82767252138433342300379,
50782978482,
115549467229488480310015617618135,
287383811264004426,
32603020596476336147221852624175432,
96684518727271343759785992610011
] : List Nat).map (TreeRUP.hints 64)

def block8 : List (List Nat) := ([
179451626976054236837801289,
330391619408754118389674764074155994921131300598361611105071743756384931568750086392944520969963579109723464,
271606223377714610,
174152681000099290644966729,
213189689139305975994865724662663601,
122825380606887152802008,
500602321991220679067058,
600270654648017627626644640897753207456178,
525801389646531719496,
90044642388551060080048,
126989508733892698510252395562468007091815858,
473363128170916168,
324775168253521016209523659180492394108808682449857171913809854341251118147227058,
34186744924972009845733428027669097032113,
46532585922222913423783250945495548231124611962492786486536855906891285340276040,
58112536575500020364402176352169592970790277618853293650788680,
295167782150606386807217,
359183976120641527399858,
481749,
715696964059362225283365199647367395289080789052227314852272
] : List Nat).map (TreeRUP.hints 64)

def block9 : List (List Nat) := ([
478222397,
45842707939647484117932257495472,
396615080234911809644644580572357913484352886498515997628584872264,
479496299991486111273132998487369,
132323197082520330132699,
270968520627048591088521163209331499671882,
316249301855336260757540403582293927621088173741632399539749364722670795001051779791221455655870898,
490363648505186870237813223027009520813033022911435899948066919745182379717457400345463085960047879725028692582671702526677928264,
518596614268840746684902784027056,
31443251582077918416548056498,
115169806343331173418111949578099716697488133219451976554687266792454960666777407113648,
171253887375690436928730,
115602690201646526237883367648473,
816463599539334875952578479736274240032767190694199052956285989438259425458159228469681,
1166432971069874064495490477183552358353766503775919608438407041974612098445666287832776411831100329964721874966962,
214855747673416,
60825815083064624432133395546661725678855621615172470319350966059513382318595061752314744246419968006578,
700953665882152307041519329821263072034847866592344210123731849689461541987456911147075020477112184094127773107494,
411143366444374848618929,
92149693013783205014958505567219473021151097463385967024079428993681688260496629204582097406280
] : List Nat).map (TreeRUP.hints 64)

def block10 : List (List Nat) := ([
58768454854985766361470376385976845198500272,
91287962767109832053439796100897658043899957152983213853000,
375197140222593173410334083601286688353306345531950856280713198225037528687178066384127462713430519604325076421758268716497216299892718474568,
373932713288,
34428667202075107601919904129354,
218031525945,
95868179684520278302124035192470710600,
515740053704571548463590543769416905418302542521782475276587989089019423526647476410280639614103848956466803896173880973535560,
245171,
192564503058729371254614896474559199563019504589210870008534019298056768689275355921438191634672258395741092003103048,
263650770722891045010573441466678569323397233152437662161217711322304101149840308831835434726004283571673350295012143564884186349071601769152448339238,
1290533727590769851209960159629782660804020551532493554293542699291794527268153056074550382468839349224437684408692511030559048,
549027538874454259892198221256144785570340041652539618248254669024969661924547900368301570972853440573531058875973860435333406538514760,
195684269193402494909395621883775463950059951056727936964928995493000228297480944239008792653310751859254475700143452764175704617139844575207718,
198249282555566195208945836757525907334537686662577126708463221154345867351374516939962345752772257792996173282791422416388063434830692680,
402704515648750434885720146132191215983640765485214046471938323002670207117963827049415678874918,
454232097956671760693392561583753034256552852464506572978146638012735326949296516084308513965919260601030617416,
87418358454692254072774538043853152244609916937989489185932882324055431461,
117043572534934499398604770928319040184753747824585950200170215012193256741010718969620652551225762313456558361806592164675912,
883745468017499883430691089722573937387028869741269167706979352558396696611598587100279236317609320094579334673306012288404668691622237083168480241992
] : List Nat).map (TreeRUP.hints 64)

def block11 : List (List Nat) := ([
288729933542635106258537972942673367932337237808154266264777801308128771718564415297541237252531733358899044967691562429872869650291810968031106424812066086,
375363947080931912193277421535453734453042504668432736960310054459771567114036582250775537157255793353592791066345461671362022416714,
318258100518966717130217235845900588607323525291734802162780655093,
766503486515601999663712709248262934935441318637052768161114592204950047623735537666655841093276259824500380662864980025342728522,
163627376173338003792841795525321025443296104127302372803099763313640173804309482934428732953051625152200993435901505949722174328214336273184496934,
160628554905735361946842,
1610690950192407622321882005038117435262340796270164276542659833809446948140397788510544600972336692856866012679898334336962827129478809716555437983034349265226,
98582919172915189854840002157925964520756108768951016390560057108106163441114575450285869931814,
247538829287325090319778148802618052028967272161293488210965290794495669537090228988276791113079376285819535323408258389401433639073565016196113811948800649544,
8520,
9546,
114581362136276,
115684094989524,
116783607665876,
117883120342228,
121959164642809044,
120078921324756,
121179506694356,
122280092063956,
123380677433556
] : List Nat).map (TreeRUP.hints 64)

def block12 : List (List Nat) := ([
124478042626260,
125578627995860,
126679213365460,
127777652299988,
128878237669588,
133218163711236308,
131075112393940,
132175697763540,
133276283133140,
134374722067668,
135475307437268,
139973563152293076,
137673256952020,
138773842321620,
143351262872821972,
144477162779665620,
143169739249877,
144270324619477,
145370909989077,
146468275181781
] : List Nat).map (TreeRUP.hints 64)

def block13 : List (List Nat) := ([
147568860551381,
148669445920981,
149767884855509,
150868470225109,
155736161848088789,
153065344949461,
154165930319061,
155266515688661,
156364954623189,
157465539992789,
162491561289145557,
160764074877141,
165869261009674453,
166995160916518101,
164060461227222,
165161046596822,
166261631966422,
167360070900950,
168460656270550,
173750560357571798
] : List Nat).map (TreeRUP.hints 64)

def block14 : List (List Nat) := ([
170658605785302,
171759191154902,
177128260078100694,
178254159984944342,
176157237666007,
181631859705471191,
182757759612314839,
183883659519157464,
185126410534557989,
184084902434085,
185183339271461,
187382362459429,
190680897410342,
191779334247718,
189504340262,
195078943853862,
196177380691238,
192656359718,
194800698662,
201674938829301
] : List Nat).map (TreeRUP.hints 64)

def block15 : List (List Nat) := ([
198022973941,
199095667189,
200169407989,
207172496968115,
203391682995,
204464376243,
205538117043,
206611858866,
197927,
203760935,
199975,
205129,
211273,
234825,
236873,
239945,
243017,
252104181,
253152757,
255249842
] : List Nat).map (TreeRUP.hints 64)

def block16 : List (List Nat) := ([
258393522,
259442098,
260490674,
262586801,
331793840,
264683953,
260528,
261552,
275065160,
276113736,
270665,
292823809576437,
273737,
295133427190195,
275785,
276809,
298433036865013,
300520388873717,
301730496956851,
302830008584627
] : List Nat).map (TreeRUP.hints 64)

def block17 : List (List Nat) := ([
311223828697501173,
312349728604343797,
285001,
286025,
287049,
288073,
289097,
319105128045399541,
320231027952242165,
292169,
293193,
323608727672770037,
324734627579612661,
325860527486455285,
297289,
298313,
299337,
306608,
311730,
314801
] : List Nat).map (TreeRUP.hints 64)

def block18 : List (List Nat) := ([
315824,
326065,
329137,
427440,
428464,
432560,
437681,
452449714,
450037,
456181,
463349,
473589,
485877,
144347141751174939057911402777504844141681161019211511759588216040543632564071199897391717,
670251152397297355355358642976256970671318995557,
1466486408054557059057035297409574168763183837990774110877536048141105249638518363280630976996619861342432869,
607059530811,
664856103146739619363648757817,
122123408281431724012813373822352737114158195593486085871882614277254188680379069300083570348645,
780902539916080789132932108594070665693086663209574065627725244801816067957804788253037157
] : List Nat).map (TreeRUP.hints 64)

def block19 : List (List Nat) := ([
1047368545498256901961375280722867119489805319747571583154781515755815041225076325,
621623590864955,
775106512498526784753278325931728474268766449528089884670784972459786476906036552041861733,
79690570100523777582131220523186078000184,
618042575128390806027,
154488947780573352137435649199592044520675998576778540012017479794775565367391925409290,
296437924928326416555789039445868176250156743154831973,
802608272505958552988663838947085962385530015351966389433373285,
514072219205856372274899153554041550563887565379310181,
997121321309438895998478217538592188658356933019486962511786888659483595365,
620510121638972,
882477128175401197309632274470390085486309705005081555204728178005097749003,
536372324875,
92935530052,
1253773326639091521826594181106956292073549932189179908981587354812066691030444536680112825406053,
102610041412,
169806993985575169512595077373180148940495390435192496671987501782919921055773419687358508554,
732221160302448698586535372647972376952027086565156828038274233528996921132717615392330341,
596004368443,
180731270760220808303969876023004878813745234669916995749946955537458473091324507916319415230632549
] : List Nat).map (TreeRUP.hints 64)

def block20 : List (List Nat) := ([
626082882507563067,
106217967734237666137715074836816262821506995619117386156570149314736066659955384095333,
1356431367594508968922805725445198601185960169465335527484496082856316087073714227773284422781684856748657814901349,
170149548733629481986226505639025144018194255030454792331366880681680204520890303768340043442,
993192276699569017441522125224525247051569187258839836799735495485571843817614949,
598825197234862708538155482202787141388540841296572569176846750976716389,
60397958107010795762182543994137608835591661154752781901865288238806403260548733583384768265828576869,
116071118613443359910992047668835460360890663400353791825540710147726758874646539158225126210796983158412986,
1168467433449366992979340394613076241669630947604025331120367472749339206690949388458103397,
1626953770202330063193977045895809378679463625065895575542299781299320925632292596617880354557324234082473939687695728611941,
666302,
631486,
644634187130180207219392,
281011967981112050516670,
106689815626335849011,
883724401639911181675033938602267615477277408882236680735176720064,
363270107703114731860022271590697495392281995619497555465534143,
775043617533146799487614334654,
758087621310,
1090118155617486657673403867816087699840252947376949100224
] : List Nat).map (TreeRUP.hints 64)

def block21 : List (List Nat) := ([
125579150425874269595722461779780660325805219674076520489582607911306955204997085887,
653142991868559124160,
908457759445006647130998139126380300506010211937091264,
682409656190128174594752,
75387058532031,
478929175905196536966410921601743066080411326,
425374558603760754641608521406,
142957550644489144044756397057261334227659627137394366,
852125395245919431996771298294051518,
980678645970665764600911263032609162377606640651371219380439409904788897470,
60605402542522814156,
1250308598304342893938358864129024782166397072419862317933080383420593354768062,
88297106511769566910,
644705702151633822075965,
95904478507982860475325822317808200949822608972472580800,
416282244574912,
72150511076553457342,
901723366985309479526946575061694,
557358770542732045338026902206,
132925096553247580285417027902066764334305668420876125358476080572709666494
] : List Nat).map (TreeRUP.hints 64)

def block22 : List (List Nat) := ([
606971274679335,
820227636708414233749015815934336539767487,
772942941854071486,
1075232829268721208030907949245899742874538629331648,
50074390898732,
964365353427822145852616694165825058832683104991310845495106796224,
39635806076018833947328,
102812618260418654331801594396278873849534,
255629269695,
917203625229887714511567693070087870,
1405610482814385029074170701052112315538438690238441670826301794868967262596217950747800254,
91511672488208667025842856982208556103541656846014,
31102220145166355380531904,
79373723295598141031920762028734,
637530,
999712808549879623887966576573306576159222289314697250013886,
44807242349,
582026314,
1191216001911892666134459578181328800128519589961225935903346697811074660048259841329247356125886,
690630289
] : List Nat).map (TreeRUP.hints 64)

def block23 : List (List Nat) := ([
690412272,
545257703514657135968157766335385280,
496336726865524165758656,
645714935903220198079,
259032922245360319,
694454739782231074802814656,
740319934,
170863060824835426124573296800482106582893585620628093314195237094171511426319038,
787090551536,
1172359181164924805713623844096350981077699020650542013335232,
76417856951742332598819210944,
698443904228378033897569157147640510,
704815573047,
1231174193905691213160560728401367806014971216952061826248187773385020848041753017291590269632,
27640049344,
71075140160,
905984577954956101633377874484379605174010979718413231799742273536132359052113673918,
29742446272,
1077178170911540251549443745180985680892724631046848,
1156615816798118965269651008196262326781757340232781735398080
] : List Nat).map (TreeRUP.hints 64)

def block24 : List (List Nat) := ([
353288897937410012835915791695683996089644205404620480,
999691366057571907633542081598247137815334891451872646531776,
82233363685137329607621775907092873182051044030,
968595601799964167227641203755453783140631992363797641920,
28321664209600,
810381984121602,
57675,
1377224602386698452921141348934929252049481292592748405032278858121326820098,
596348381539773898648933455949653278185347283169984,
1143577695254921599301686771318406781644228759569451888528827946171682399126206,
680133505252032,
903435624202525934270,
1118152053216161441464139177040352306341268671690725389758347296426953408,
1083561499509812545969512687844935534631600695100298429611938944842432,
667081595665535913204415,
447076,
625428,
787550942178323577389858051707205602527434516,
817685457532163917732846464620223,
624485488404
] : List Nat).map (TreeRUP.hints 64)

def block25 : List (List Nat) := ([
798520954621253826375404249791,
427887094024673316,
1063841728811970129033570187536744327872723070756792864181256894,
812827364825241608346330429585241433442431628785286031976549145531394034368,
744089068262674409631212374720,
1028422620691345153714924793390572770175944963151015078688738924646039230,
508498086475885972160,
707988092120999403799286635691290409045461766077496609506785984,
92920001945923256078,
715590567683002256533147309759,
773753746124580451994822558350792383,
90429777599,
890759997480602806245840275487162749889022656,
1080234212105267175370240046804300080128746509823981327313229798028285061951109486430933696,
892107499481481814338595482843902985704848063,
727969244206542005273965103806,
74656058047,
100524409019068792255224940828426732559571889487916866239,
68857759293119,
618718764340374565456886297809600
] : List Nat).map (TreeRUP.hints 64)

def block26 : List (List Nat) := ([
60980485181,
75657763286247070986467007,
107893237712092445375,
682615162473148103359,
896690935050032,
656088519445,
117432866286171204126274713818463307972145583890900006201049146553647499968,
587934399,
552176343380260995641437629929669955776280226419996944416570048,
145046203894490271801635969949519276844435725798999743874959398044775784349501193661998132034240,
805520594100430794583612070232102401834089125426692256486915876520639,
1064509668051011956113942190515487423,
84525668577754190374364486959173801695653865957411017920477838071001986279078592,
1229411962392477859680563985023093721123869894969024536948866849310124348859089615552,
902701361584913982300249737980614055572768253850801603262,
1009085517939072515910027063391679161494372160907206628934334,
62099654312044351121545684396811934763712,
76735197582010773723933669315524396437587093864126020238204209856,
914619685827285032315665717876235590750703642658250984100140833518058176,
1069934255931460425976310620022529154928405
] : List Nat).map (TreeRUP.hints 64)

def block27 : List (List Nat) := ([
152950850411903664152202981276743560587022786258863101894550544520974031783658175,
84005789350038805764100454466028752088972820504079932021761441428187747386047,
52414823555145811846985359356223432622048579716991567012703171158388229370238664382,
844094856325315117101502598097269359294,
1355171820429091926799044404037142657519923657177580857482349678451447512628928,
786195221,
663767633321766127822501952,
391771927231412635385876874885873034527641850887174746685541485986380480,
68228048852006657626157686601295877982267312236661440,
52578474217414936186237953528512,
1057999666922683649697646746551221846419327992158730034191191806581588210475530944,
994688448359730884985107077415864700674695677324567445184,
1019083209351010550720960003495256828507874688024713111470782,
809753848888697447486329629344227524800528258816475838,
350622557272724051696682849137492862129874543997755667424785669487296,
633388558461451,
69975,
1333070489410724184698407801609585041622109498278096036054786,
714071657105,
679168765249615231680
] : List Nat).map (TreeRUP.hints 64)

def block28 : List (List Nat) := ([
769134076342545940495279779112041355127184962970816014684261056,
90348018411729510521064202850733786412851323634509289292478,
1263872913078872039166097363783113401886139156397925446898668033728,
322654228182768145059661821670494401358135491264,
293452317230474875660607769554014039,
1043538430373617337415183706177156239191,
969517039359477352956622693245681947157573504708083374133554626900064324174154939693759,
47505398036493467852889231668306313647754908078589993706404213915273433113572552670912,
80191158272964017721120757796061966,
131534496622860258475284614875103835263044700269620727759741155505021901768297928196917824190,
976721005835357700554517769817551865953266279529581246,
135722837145173694456227983556133326591580277545373126721714531093867965985844321543699397311,
1507849334705377954514265087561186881535497977017134290019928321777089970619742916371683898785165211082668378816,
115890785084826249003418547666109251698083164237762484639139617193217231552,
744075465486020504430977059520,
112267119590159214809907700396786108311430960274883460517536078858944,
1111850577238588776666951329439006254900462992263552766585317343587156903915205430114,
40276935322347481119108448845666,
896936708521229532764464312707223375742226478363072615190680588992,
239533644642
] : List Nat).map (TreeRUP.hints 64)

def block29 : List (List Nat) := ([
679766631232011174590,
1159163207364046300668591105511600707348,
44055113359199272153323932352,
682215066646133046708623912018,
812689,
72102081416602859561,
799312760602072336879240163770751490489026543458,
810772969809336851590181663799478105267508019042,
1281864471520965240992697317412190335167028150997646793941283819145964621771596783337861822427982133952,
69150589797827648181013,
638628910,
120083714138910182894287725442408920086302432944091587781569120118090909496095753396943790537444030,
569315651785776124052844925602154042011751470093077,
1314529618170978085327968022081738840162809303428094781029811113200615779566840870359829,
950810035128078839788588316836580411628852775202418293805318888691094293,
978930022215541371326556008157369247841724430985661444790245103553557058325,
1288474491135423979918949881424538017167519706397018165464708366692004890504005120553606486873317505812,
644091786684336603,
663012125188746709467,
644978124194494
] : List Nat).map (TreeRUP.hints 64)

def block30 : List (List Nat) := ([
1112971943806509296367066930353506177621966990070925654562460486893163199,
124629276293670283188806222046620167197538,
119263128219731371429508460059059118653437097348899595615467245065080341759368795406572651198,
128499998348961115661504850487225712741079860285309387454,
671040882819606533908,
1194563770473649152824110330305375864293035571756277320629004694914624774143148734,
130494299221258671251888131062129500645410058338441767205638802514289723881664124224933626314430,
746752735917623895030966004677312,
205676298107522217427489186457279856879153553261371701671853951007881041871807162083023981091664188774622233953501886,
883269234779927814713819447991389750472736775584156165536448,
96347982597858921333183127547856183991592820920531389120,
1229421201976919877549540264745211600049163645658979220132114529806049576735857281728,
1449193789223742725737218274728433262296652638518301239842040434187535293856507942740443326710155844451008,
51057720287615238987223801288768615256553543749181681590700736,
914899307150150570458116962199099252204787924670,
52282451187016060514853223197692467875689348774858069563103087296,
81603143685564181423581664836879011634936674,
1340728364625028254923177549393213688572483255314869321570,
132748940913519350782070819787404076852213233384181243205133483489018226797297346646913566186722428147085365950,
1320039079832093830447552454624893827662960258733245118
] : List Nat).map (TreeRUP.hints 64)

def block31 : List (List Nat) := ([
138439101638330727142760639861494352444717018223213031391934,
1064808478574440856115427798633906476454235538110,
812336469538371033192656294824832052301483580364075762366,
65297154275650733305008782912487587243005510498,
37440425124518472690551664952827054156294245845858,
123408247360906503733184669991331564531097497548974088903928873754008615317096897381054,
647567774830137432758114,
895287945391878512812338570304800969231571238515170514916485125890,
959002400669061351695231204410488701881584965503573858,
144057385699942596485126242010417603646677733260606981513837171630711883105175,
103324103208,
1218012399745700086643284004518508743975059907129798885592468287869589620032009035618,
40513687391431846744223829935738095768136082321350793242492111552,
521623225275211691330240,
100441228850,
73070047494735149314366329194088648814658585404337965169559,
88802439347198127691330891307231592428043394914,
807723814049527751603620497193990406150519034579863,
125519768189253126240885501768131460095842,
113213599675535732942670527
] : List Nat).map (TreeRUP.hints 64)

def block32 : List (List Nat) := ([
1238933525939119727451032688000711429015,
385120513379334039,
479403060768759616424855,
137328276596812827290742412037580699040435797684447947958924607375475607,
395224085346,
1007516242918830177834141993692593787778221877872998387288930,
87362104260270180595539275308735,
351658177254551833470625009984514235278171398458395733101463,
95238253021887,
141322610569316562512435672382147375365474214428045839255,
136866843779998398340070137492469706322035068472215,
154617893827209659264836127600492715492728199962057436214406471777622349507785378167703,
166769388361440438681966117751789186621924190580239821980778484075652631397365644183,
1800969928065250676488844135247674075826948912612707832744072697627623579939994595951294,
1230526973331771779426764818684944845364790990643313857168172212730993125970476048192836099776,
811955,
42830772,
672217126371550825226716084,
872618399260870199332374404947648028532906349602796081172404,
345008689327405886835083346907821164962288423064256
] : List Nat).map (TreeRUP.hints 64)

def block33 : List (List Nat) := ([
920891726225778134456584480936532932818171399693138012201209621,
1173707746326560984819645163408291260072979007207271857807040,
1136014631776180223544622509371776698120972823542124381262545380842854762567657366838072243,
1056157854940496337195741029505832012170770440419715982404073625141357759052042942,
535484,
536508,
520815548,
451779942332,
105171345909646773636245431903692178738584733452130513598,
948044315804021283505150739584530853341169115079872765884,
85935966551735985030330778302,
45760531935240627339557267827294130035159998,
653101188047107991,
1050407893718067103411106402228,
1087372862255203251,
73478799553431,
992198,
993223,
872515971326971598108405016997867547458484,
674198589815594138139543
] : List Nat).map (TreeRUP.hints 64)

def block34 : List (List Nat) := ([
1043442037696,
914603711726573809442527504529539096500,
891314318559073203,
119876711940679954773306985331906062816301170577887657920,
85172256074487508242850108821879228920018873123519746728697660363712,
918103863386085716913231897550567842136645348164978688839616,
70208464,
91604860639242617486678006373943317428744138009534386306420646156808114613180,
1157910457426239670005576563526500528003994624574191344066741179536332268581478073207754,
1358658970202299920352774045583945952779712734843994059944583210116912009595092966814530913998655420,
850028056500,
1003522210445017173734509435521444209304676758643980383666082921770607306376888651716279690188477363,
29033432,
838796248,
497578217866982361,
673754,
460288986,
43963355,
49247195,
38720476
] : List Nat).map (TreeRUP.hints 64)

def block35 : List (List Nat) := ([
881970639581694711943504418807913390242781
] : List Nat).map (TreeRUP.hints 64)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem verified0 : TreeRUP.verify tree 292 block0 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem verified1 : TreeRUP.verify tree 312 block1 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem verified2 : TreeRUP.verify tree 332 block2 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem verified3 : TreeRUP.verify tree 352 block3 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem verified4 : TreeRUP.verify tree 372 block4 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem verified5 : TreeRUP.verify tree 392 block5 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem verified6 : TreeRUP.verify tree 412 block6 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem verified7 : TreeRUP.verify tree 432 block7 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem verified8 : TreeRUP.verify tree 452 block8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem verified9 : TreeRUP.verify tree 472 block9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem verified10 : TreeRUP.verify tree 492 block10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem verified11 : TreeRUP.verify tree 512 block11 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem verified12 : TreeRUP.verify tree 532 block12 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem verified13 : TreeRUP.verify tree 552 block13 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem verified14 : TreeRUP.verify tree 572 block14 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem verified15 : TreeRUP.verify tree 592 block15 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem verified16 : TreeRUP.verify tree 612 block16 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem verified17 : TreeRUP.verify tree 632 block17 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem verified18 : TreeRUP.verify tree 652 block18 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem verified19 : TreeRUP.verify tree 672 block19 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem verified20 : TreeRUP.verify tree 692 block20 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem verified21 : TreeRUP.verify tree 712 block21 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem verified22 : TreeRUP.verify tree 732 block22 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem verified23 : TreeRUP.verify tree 752 block23 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem verified24 : TreeRUP.verify tree 772 block24 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem verified25 : TreeRUP.verify tree 792 block25 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem verified26 : TreeRUP.verify tree 812 block26 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem verified27 : TreeRUP.verify tree 832 block27 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem verified28 : TreeRUP.verify tree 852 block28 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem verified29 : TreeRUP.verify tree 872 block29 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem verified30 : TreeRUP.verify tree 892 block30 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem verified31 : TreeRUP.verify tree 912 block31 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem verified32 : TreeRUP.verify tree 932 block32 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem verified33 : TreeRUP.verify tree 952 block33 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem verified34 : TreeRUP.verify tree 972 block34 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem verified35 : TreeRUP.verify tree 992 block35 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem initial_eq : (List.range 292).map (TreeRUP.clause tree) = formula.toList := by
  decide +kernel

theorem initial_mem (i : Fin 292) : TreeRUP.clause tree i.val ∈ formula := by
  apply Array.mem_toList_iff.mp
  rw [← initial_eq]
  exact List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem final_empty : TreeRUP.clause tree 992 = [] := by
  decide +kernel

theorem unsat : ∀ v, ¬ RUPCert.Satisfies v formula := by
  intro v hf
  have h0 : TreeRUP.Prefix v tree 292 := by
    intro i hi
    exact hf _ (initial_mem ⟨i, hi⟩)
  have h1 : TreeRUP.Prefix v tree 312 := TreeRUP.verify_sound verified0 v h0
  have h2 : TreeRUP.Prefix v tree 332 := TreeRUP.verify_sound verified1 v h1
  have h3 : TreeRUP.Prefix v tree 352 := TreeRUP.verify_sound verified2 v h2
  have h4 : TreeRUP.Prefix v tree 372 := TreeRUP.verify_sound verified3 v h3
  have h5 : TreeRUP.Prefix v tree 392 := TreeRUP.verify_sound verified4 v h4
  have h6 : TreeRUP.Prefix v tree 412 := TreeRUP.verify_sound verified5 v h5
  have h7 : TreeRUP.Prefix v tree 432 := TreeRUP.verify_sound verified6 v h6
  have h8 : TreeRUP.Prefix v tree 452 := TreeRUP.verify_sound verified7 v h7
  have h9 : TreeRUP.Prefix v tree 472 := TreeRUP.verify_sound verified8 v h8
  have h10 : TreeRUP.Prefix v tree 492 := TreeRUP.verify_sound verified9 v h9
  have h11 : TreeRUP.Prefix v tree 512 := TreeRUP.verify_sound verified10 v h10
  have h12 : TreeRUP.Prefix v tree 532 := TreeRUP.verify_sound verified11 v h11
  have h13 : TreeRUP.Prefix v tree 552 := TreeRUP.verify_sound verified12 v h12
  have h14 : TreeRUP.Prefix v tree 572 := TreeRUP.verify_sound verified13 v h13
  have h15 : TreeRUP.Prefix v tree 592 := TreeRUP.verify_sound verified14 v h14
  have h16 : TreeRUP.Prefix v tree 612 := TreeRUP.verify_sound verified15 v h15
  have h17 : TreeRUP.Prefix v tree 632 := TreeRUP.verify_sound verified16 v h16
  have h18 : TreeRUP.Prefix v tree 652 := TreeRUP.verify_sound verified17 v h17
  have h19 : TreeRUP.Prefix v tree 672 := TreeRUP.verify_sound verified18 v h18
  have h20 : TreeRUP.Prefix v tree 692 := TreeRUP.verify_sound verified19 v h19
  have h21 : TreeRUP.Prefix v tree 712 := TreeRUP.verify_sound verified20 v h20
  have h22 : TreeRUP.Prefix v tree 732 := TreeRUP.verify_sound verified21 v h21
  have h23 : TreeRUP.Prefix v tree 752 := TreeRUP.verify_sound verified22 v h22
  have h24 : TreeRUP.Prefix v tree 772 := TreeRUP.verify_sound verified23 v h23
  have h25 : TreeRUP.Prefix v tree 792 := TreeRUP.verify_sound verified24 v h24
  have h26 : TreeRUP.Prefix v tree 812 := TreeRUP.verify_sound verified25 v h25
  have h27 : TreeRUP.Prefix v tree 832 := TreeRUP.verify_sound verified26 v h26
  have h28 : TreeRUP.Prefix v tree 852 := TreeRUP.verify_sound verified27 v h27
  have h29 : TreeRUP.Prefix v tree 872 := TreeRUP.verify_sound verified28 v h28
  have h30 : TreeRUP.Prefix v tree 892 := TreeRUP.verify_sound verified29 v h29
  have h31 : TreeRUP.Prefix v tree 912 := TreeRUP.verify_sound verified30 v h30
  have h32 : TreeRUP.Prefix v tree 932 := TreeRUP.verify_sound verified31 v h31
  have h33 : TreeRUP.Prefix v tree 952 := TreeRUP.verify_sound verified32 v h32
  have h34 : TreeRUP.Prefix v tree 972 := TreeRUP.verify_sound verified33 v h33
  have h35 : TreeRUP.Prefix v tree 992 := TreeRUP.verify_sound verified34 v h34
  have h36 : TreeRUP.Prefix v tree 993 := TreeRUP.verify_sound verified35 v h35
  have hbad := h36 992 (by decide)
  simpa only [final_empty, RUPCert.clauseEval, List.any_nil, Bool.false_eq_true] using hbad

end Local12Cert

namespace LocalGraphCertificate

def pairCode (a b : Fin 12) : Nat := a.val * 12 + b.val

def assignment (C : SimpleGraph (Fin 12)) [DecidableRel C.Adj] (n : Nat) : Bool :=
  decide (C.Adj ⟨(n / 12) % 12, Nat.mod_lt _ (by decide)⟩
    ⟨n % 12, Nat.mod_lt _ (by decide)⟩)

theorem assignment_pair (C : SimpleGraph (Fin 12)) [DecidableRel C.Adj]
    (a b : Fin 12) : assignment C (pairCode a b) = decide (C.Adj a b) := by
  have ha := a.isLt
  have hb := b.isLt
  have h₁ : ((a.val * 12 + b.val) / 12) % 12 = a.val := by omega
  have h₂ : (a.val * 12 + b.val) % 12 = b.val := by omega
  simp only [assignment, pairCode, h₁, h₂]

def clauseEval (a : Nat → Bool) (c : List (Nat × Bool)) : Bool :=
  c.any fun p => a p.1 == p.2

def edgeClause (a b : Fin 12) (s : Bool) : Nat × Bool := (pairCode a b, s)

def triangleClause (a b c : Fin 12) : List (Nat × Bool) :=
  [edgeClause a b false, edgeClause a c false, edgeClause b c false]

theorem triangle_satisfied (C : SimpleGraph (Fin 12)) [DecidableRel C.Adj]
    (ht : C.CliqueFree 3) (a b c : Fin 12) :
    clauseEval (assignment C) (triangleClause a b c) = true := by
  by_cases hab : C.Adj a b
  · by_cases hac : C.Adj a c
    · have hbc : ¬ C.Adj b c := by
        intro hbc
        exact C.isIndepSet_neighborSet_of_triangleFree ht a hab hac hbc.ne hbc
      simp [clauseEval, triangleClause, edgeClause, assignment_pair, hbc]
    · simp [clauseEval, triangleClause, edgeClause, assignment_pair, hac]
  · simp [clauseEval, triangleClause, edgeClause, assignment_pair, hab]

def pairsClause (xs : List (Fin 12)) : List (Nat × Bool) :=
  xs.flatMap fun a => (xs.filter fun b => a < b).map fun b => edgeClause a b true

theorem pairs_satisfied (C : SimpleGraph (Fin 12)) [DecidableRel C.Adj]
    (k : Nat) (hn : ∀ I : Finset (Fin 12), I.card = k → ¬ C.IsIndepSet (I : Set (Fin 12)))
    (xs : List (Fin 12)) (hx : xs.Nodup) (hk : xs.length = k) :
    clauseEval (assignment C) (pairsClause xs) = true := by
  by_contra hh
  apply hn xs.toFinset (by simpa [List.toFinset_card_of_nodup hx] using hk)
  intro a ha b hb hne hab
  have ha' : a ∈ xs := List.mem_toFinset.mp ha
  have hb' : b ∈ xs := List.mem_toFinset.mp hb
  have ordered (a b : Fin 12) (ha : a ∈ xs) (hb : b ∈ xs)
      (hab : C.Adj a b) (hlt : a < b) : False := by
    apply hh
    apply List.any_eq_true.mpr
    refine ⟨edgeClause a b true, ?_, ?_⟩
    · exact List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr
        ⟨b, List.mem_filter.mpr ⟨hb, by simpa using hlt⟩, rfl⟩⟩
    · simp [edgeClause, assignment_pair, hab]
  rcases lt_or_gt_of_ne hne with h | h
  · exact ordered a b ha' hb' hab h
  · exact ordered b a hb' ha' hab.symm h

def vertexAfter (x : Fin 12) : Fin 12 :=
  ⟨(x.val + 1) % 12, Nat.mod_lt _ (by decide)⟩

def bitProfile (a : Fin 3 → Bool) : Nat :=
  4 * (a 0).toNat + 2 * (a 1).toNat + (a 2).toNat

def comparisonValue (a b : Fin 3 → Bool) (k : Fin 3) (p : Fin 4) : Bool :=
  match k.val with
  | 0 => [a 0 == false, b 0 == true].any id
  | 1 => [a 0 == !p.val.testBit 0, b 0 == !p.val.testBit 0,
      a 1 == false, b 1 == true].any id
  | _ => [a 0 == !p.val.testBit 0, b 0 == !p.val.testBit 0,
      a 1 == !p.val.testBit 1, b 1 == !p.val.testBit 1,
      a 2 == false, b 2 == true].any id

set_option maxHeartbeats 1000000 in
theorem comparisonValue_true : ∀ (a b : Fin 3 → Bool) (k : Fin 3) (p : Fin 4),
    bitProfile a ≤ bitProfile b → comparisonValue a b k p = true := by
  decide +kernel

def profile (C : SimpleGraph (Fin 12)) [DecidableRel C.Adj] (x : Fin 12) : Nat :=
  bitProfile ![decide (C.Adj 1 x), decide (C.Adj 2 x), decide (C.Adj 3 x)]

def comparisonClause (x : Fin 12) (k : Fin 3) (p : Fin 4) : List (Nat × Bool) :=
  let y := vertexAfter x
  match k.val with
  | 0 => [edgeClause 1 x false, edgeClause 1 y true]
  | 1 => [edgeClause 1 x (!p.val.testBit 0), edgeClause 1 y (!p.val.testBit 0),
      edgeClause 2 x false, edgeClause 2 y true]
  | _ => [edgeClause 1 x (!p.val.testBit 0), edgeClause 1 y (!p.val.testBit 0),
      edgeClause 2 x (!p.val.testBit 1), edgeClause 2 y (!p.val.testBit 1),
      edgeClause 3 x false, edgeClause 3 y true]

theorem comparison_satisfied (C : SimpleGraph (Fin 12)) [DecidableRel C.Adj]
    (x : Fin 12) (k : Fin 3) (p : Fin 4)
    (h : profile C x ≤ profile C (vertexAfter x)) :
    clauseEval (assignment C) (comparisonClause x k p) = true := by
  have hh := comparisonValue_true
    ![decide (C.Adj 1 x), decide (C.Adj 2 x), decide (C.Adj 3 x)]
    ![decide (C.Adj 1 (vertexAfter x)), decide (C.Adj 2 (vertexAfter x)),
      decide (C.Adj 3 (vertexAfter x))] k p h
  fin_cases k <;>
    simpa [clauseEval, comparisonClause, comparisonValue, edgeClause, assignment_pair] using hh

def canonicalEdge (a b : Fin 12) : Nat × Bool :=
  edgeClause (min a b) (max a b) true

theorem canonicalEdge_satisfied (C : SimpleGraph (Fin 12)) [DecidableRel C.Adj]
    (a b : Fin 12) (h : C.Adj a b) :
    (assignment C (canonicalEdge a b).1 == (canonicalEdge a b).2) = true := by
  rcases le_total a b with hh | hh
  · simp [canonicalEdge, edgeClause, min_eq_left hh, max_eq_right hh, assignment_pair, h]
  · simp [canonicalEdge, edgeClause, min_eq_right hh, max_eq_left hh, assignment_pair, h.symm]

def absent (a b : Fin 12) : Bool :=
  decide ((a = 0 ∧ 4 ≤ b.val) ∨ (b = 0 ∧ 4 ≤ a.val) ∨
    (1 ≤ a.val ∧ a.val < 4 ∧ 1 ≤ b.val ∧ b.val < 4))

theorem absent_not_adj (C : SimpleGraph (Fin 12)) (ht : C.CliqueFree 3)
    (hs : ∀ x : Fin 12, C.Adj 0 x ↔ 0 < x.val ∧ x.val < 4)
    (a b : Fin 12) (h : absent a b = true) : ¬ C.Adj a b := by
  have h' := of_decide_eq_true h
  rcases h' with ⟨rfl, hb⟩ | ⟨rfl, ha⟩ | ⟨ha, ha', hb, hb'⟩
  · intro hab
    have := (hs b).mp hab
    omega
  · intro hab
    have := (hs a).mp hab.symm
    omega
  · intro hab
    exact C.isIndepSet_neighborSet_of_triangleFree ht 0
      ((hs a).mpr ⟨ha, ha'⟩) ((hs b).mpr ⟨hb, hb'⟩) hab.ne hab

def embeddingClause (f : Fin 8 → Fin 12) : List (Nat × Bool) :=
  ((List.finRange 8).flatMap fun i =>
    ((List.finRange 8).filter fun j =>
      decide (i < j) && !(2251801971660822 : Nat).testBit (i.val * 9 + j.val) &&
        !absent (f i) (f j)).map fun j => canonicalEdge (f i) (f j))

theorem embedding_satisfied (C : SimpleGraph (Fin 12)) [DecidableRel C.Adj]
    (ht : C.CliqueFree 3)
    (hs : ∀ x : Fin 12, C.Adj 0 x ↔ 0 < x.val ∧ x.val < 4)
    (hn : ¬ ∃ f : Fin 8 ↪ Fin 12, ∀ i j, i < j →
      (2251801971660822 : Nat).testBit (i.val * 9 + j.val) = false → ¬ C.Adj (f i) (f j))
    (f : Fin 8 → Fin 12) (hf : Function.Injective f) :
    clauseEval (assignment C) (embeddingClause f) = true := by
  by_contra hh
  apply hn
  refine ⟨⟨f, hf⟩, ?_⟩
  intro i j hij hbit hadj
  apply hh
  apply List.any_eq_true.mpr
  refine ⟨canonicalEdge (f i) (f j), ?_, canonicalEdge_satisfied C _ _ hadj⟩
  apply List.mem_flatMap.mpr
  refine ⟨i, List.mem_finRange i, List.mem_map.mpr ⟨j, ?_, rfl⟩⟩
  apply List.mem_filter.mpr
  have habsent : absent (f i) (f j) = false := by
    apply Bool.eq_false_iff.mpr
    exact fun h => absent_not_adj C ht hs _ _ h hadj
  simp [hij, hbit, habsent]

theorem pairs_independent (C : SimpleGraph (Fin 12)) [DecidableRel C.Adj]
    (xs : List (Fin 12))
    (hh : clauseEval (assignment C) (pairsClause xs) ≠ true) :
    C.IsIndepSet (xs.toFinset : Set (Fin 12)) := by
  intro a ha b hb hne hab
  have ha' : a ∈ xs := List.mem_toFinset.mp ha
  have hb' : b ∈ xs := List.mem_toFinset.mp hb
  have ordered (a b : Fin 12) (ha : a ∈ xs) (hb : b ∈ xs)
      (hab : C.Adj a b) (hlt : a < b) : False := by
    apply hh
    apply List.any_eq_true.mpr
    refine ⟨edgeClause a b true, ?_, ?_⟩
    · exact List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr
        ⟨b, List.mem_filter.mpr ⟨hb, by simpa using hlt⟩, rfl⟩⟩
    · simp [edgeClause, assignment_pair, hab]
  rcases lt_or_gt_of_ne hne with h | h
  · exact ordered a b ha' hb' hab h
  · exact ordered b a hb' ha' hab.symm h

theorem no_four (C : SimpleGraph (Fin 12))
    (hs : ∀ x : Fin 12, C.Adj 0 x ↔ 0 < x.val ∧ x.val < 4)
    (hn : ∀ I : Finset (Fin 12), I.card = 5 → ¬ C.IsIndepSet (I : Set (Fin 12)))
    (I : Finset (Fin 12)) (hI : I.card = 4) (hb : ∀ x ∈ I, 4 ≤ x.val) :
    ¬ C.IsIndepSet (I : Set (Fin 12)) := by
  intro hi
  have hz : (0 : Fin 12) ∉ I := by
    intro h
    have := hb 0 h
    norm_num at this
  apply hn (insert 0 I) (by rw [Finset.card_insert_of_notMem hz, hI])
  intro a ha b hbb hne hab
  rcases Finset.mem_insert.mp ha with rfl | ha
  · rcases Finset.mem_insert.mp hbb with rfl | hbb
    · exact hne rfl
    · have := (hs b).mp hab
      have := hb b hbb
      omega
  · rcases Finset.mem_insert.mp hbb with rfl | hbb
    · have := (hs a).mp hab.symm
      have := hb a ha
      omega
    · exact hi ha hbb hne hab

inductive Tag where
  | tri (a b c : Fin 12)
  | no5 (xs : List (Fin 12))
  | no4 (xs : List (Fin 12))
  | fixed (a b : Fin 12)
  | sorted (x : Fin 12) (k : Fin 3) (p : Fin 4)
  | embed (f : Fin 8 → Fin 12)

def fixedClause (a b : Fin 12) : List (Nat × Bool) :=
  [edgeClause a b (decide (a = 0 ∧ b.val < 4))]

def tagClause : Tag → List (Nat × Bool)
  | .tri a b c => triangleClause a b c
  | .no5 xs => pairsClause xs
  | .no4 xs => pairsClause xs
  | .fixed a b => fixedClause a b
  | .sorted x k p => comparisonClause x k p
  | .embed f => embeddingClause f

def tagValid : Tag → Bool
  | .tri _ _ _ => true
  | .no5 xs => decide (xs.Nodup ∧ xs.length = 5)
  | .no4 xs => decide (xs.Nodup ∧ xs.length = 4 ∧ ∀ x ∈ xs, 4 ≤ x.val)
  | .fixed a b => decide ((a = 0 ∧ 0 < b.val) ∨
      (1 ≤ a.val ∧ a.val < 4 ∧ 1 ≤ b.val ∧ b.val < 4))
  | .sorted x _ _ => decide (4 ≤ x.val ∧ x.val < 11)
  | .embed f => decide (Function.Injective f)

theorem tag_satisfied (C : SimpleGraph (Fin 12)) [DecidableRel C.Adj]
    (ht : C.CliqueFree 3)
    (hn : ∀ I : Finset (Fin 12), I.card = 5 → ¬ C.IsIndepSet (I : Set (Fin 12)))
    (hs : ∀ x : Fin 12, C.Adj 0 x ↔ 0 < x.val ∧ x.val < 4)
    (ho : ∀ x : Fin 12, 4 ≤ x.val → x.val < 11 →
      profile C x ≤ profile C (vertexAfter x))
    (he : ¬ ∃ f : Fin 8 ↪ Fin 12, ∀ i j, i < j →
      (2251801971660822 : Nat).testBit (i.val * 9 + j.val) = false → ¬ C.Adj (f i) (f j))
    (t : Tag) (hv : tagValid t = true) :
    clauseEval (assignment C) (tagClause t) = true := by
  cases t with
  | tri a b c => exact triangle_satisfied C ht a b c
  | no5 xs =>
      obtain ⟨hx, hk⟩ := of_decide_eq_true hv
      exact pairs_satisfied C 5 hn xs hx hk
  | no4 xs =>
      obtain ⟨hx, hk, hb⟩ := of_decide_eq_true hv
      by_contra hh
      apply no_four C hs hn xs.toFinset
        (by simpa [List.toFinset_card_of_nodup hx] using hk)
        (fun x h => hb x (List.mem_toFinset.mp h))
      exact pairs_independent C xs hh
  | fixed a b =>
      have hv' := of_decide_eq_true hv
      rcases hv' with ⟨rfl, hb⟩ | ⟨ha, ha', hb, hb'⟩
      · have hbb : C.Adj 0 b ↔ b.val < 4 := by rw [hs]; omega
        simp [tagClause, fixedClause, clauseEval, edgeClause, assignment_pair, hbb]
      · have ha0 : a ≠ 0 := by intro h; subst a; norm_num at ha
        have hnot : ¬ C.Adj a b := absent_not_adj C ht hs a b (by
          simp [absent, ha, ha', hb, hb'])
        simp [tagClause, fixedClause, clauseEval, edgeClause, assignment_pair, ha0, hnot]
  | sorted x k p =>
      obtain ⟨hx, hx'⟩ := of_decide_eq_true hv
      exact comparison_satisfied C x k p (ho x hx hx')
  | embed f =>
      exact embedding_satisfied C ht hs he f (of_decide_eq_true hv)

end LocalGraphCertificate

namespace LocalGraphCertificate

set_option maxHeartbeats 3000000 in
def tags : List Tag := [
.tri 0 1 2,
.tri 0 1 3,
.tri 0 2 3,
.tri 1 4 10,
.tri 1 8 9,
.tri 1 8 10,
.tri 1 8 11,
.tri 1 9 10,
.tri 1 9 11,
.tri 1 10 11,
.tri 2 4 7,
.tri 2 4 8,
.tri 2 5 6,
.tri 2 5 7,
.tri 2 5 8,
.tri 2 6 7,
.tri 2 6 8,
.tri 2 6 9,
.tri 2 6 10,
.tri 2 6 11,
.tri 2 7 8,
.tri 2 7 9,
.tri 2 7 10,
.tri 2 7 11,
.tri 2 8 9,
.tri 2 8 10,
.tri 2 8 11,
.tri 2 9 10,
.tri 2 9 11,
.tri 3 4 5,
.tri 3 4 6,
.tri 3 4 8,
.tri 3 4 9,
.tri 3 4 10,
.tri 3 4 11,
.tri 3 5 6,
.tri 3 5 7,
.tri 3 5 8,
.tri 3 5 9,
.tri 3 5 10,
.tri 3 5 11,
.tri 3 6 7,
.tri 3 6 8,
.tri 3 6 9,
.tri 3 6 10,
.tri 3 6 11,
.tri 3 7 8,
.tri 3 7 9,
.tri 3 7 10,
.tri 3 7 11,
.tri 3 8 9,
.tri 3 8 10,
.tri 3 8 11,
.tri 3 9 10,
.tri 3 9 11,
.tri 4 5 6,
.tri 4 5 7,
.tri 4 5 8,
.tri 4 5 9,
.tri 4 5 10,
.tri 4 5 11,
.tri 4 6 7,
.tri 4 6 8,
.tri 4 6 9,
.tri 4 6 10,
.tri 4 6 11,
.tri 4 7 8,
.tri 4 7 9,
.tri 4 7 10,
.tri 4 7 11,
.tri 4 8 9,
.tri 4 8 10,
.tri 4 8 11,
.tri 4 9 10,
.tri 4 9 11,
.tri 5 6 7,
.tri 5 6 8,
.tri 5 6 9,
.tri 5 6 10,
.tri 5 6 11,
.tri 5 7 8,
.tri 5 7 9,
.tri 5 7 10,
.tri 5 7 11,
.tri 5 8 9,
.tri 5 8 10,
.tri 5 8 11,
.tri 5 9 10,
.tri 5 9 11,
.tri 6 7 8,
.tri 6 7 9,
.tri 6 7 10,
.tri 6 7 11,
.tri 6 8 9,
.tri 6 8 10,
.tri 6 8 11,
.tri 6 9 10,
.tri 6 9 11,
.tri 7 8 9,
.tri 7 8 10,
.tri 7 8 11,
.tri 7 9 11,
.tri 8 9 11,
.no5 [0, 4, 5, 6, 8],
.no5 [0, 4, 5, 6, 11],
.no5 [0, 4, 5, 7, 11],
.no5 [0, 4, 5, 8, 11],
.no5 [0, 4, 5, 10, 11],
.no5 [0, 4, 6, 7, 8],
.no5 [0, 4, 6, 7, 9],
.no5 [0, 4, 6, 7, 10],
.no5 [0, 4, 6, 7, 11],
.no5 [0, 4, 6, 8, 9],
.no5 [0, 4, 6, 8, 10],
.no5 [0, 4, 6, 8, 11],
.no5 [0, 4, 6, 9, 10],
.no5 [0, 4, 6, 9, 11],
.no5 [0, 4, 6, 10, 11],
.no5 [0, 4, 7, 8, 9],
.no5 [0, 4, 7, 8, 10],
.no5 [0, 4, 7, 8, 11],
.no5 [0, 4, 7, 9, 10],
.no5 [0, 4, 7, 9, 11],
.no5 [0, 4, 7, 10, 11],
.no5 [0, 4, 8, 9, 10],
.no5 [0, 4, 8, 9, 11],
.no5 [0, 4, 8, 10, 11],
.no5 [0, 4, 9, 10, 11],
.no5 [0, 5, 6, 7, 8],
.no5 [0, 5, 6, 7, 9],
.no5 [0, 5, 6, 7, 10],
.no5 [0, 5, 6, 7, 11],
.no5 [0, 5, 6, 8, 9],
.no5 [0, 5, 6, 8, 10],
.no5 [0, 5, 6, 8, 11],
.no5 [0, 5, 6, 9, 10],
.no5 [0, 5, 6, 9, 11],
.no5 [0, 5, 6, 10, 11],
.no5 [0, 5, 7, 8, 9],
.no5 [0, 5, 7, 8, 10],
.no5 [0, 5, 7, 8, 11],
.no5 [0, 5, 7, 9, 10],
.no5 [0, 5, 7, 9, 11],
.no5 [0, 5, 7, 10, 11],
.no5 [0, 5, 8, 9, 10],
.no5 [0, 5, 8, 9, 11],
.no5 [0, 5, 8, 10, 11],
.no5 [0, 5, 9, 10, 11],
.no5 [0, 6, 7, 8, 9],
.no5 [0, 6, 7, 8, 10],
.no5 [0, 6, 7, 8, 11],
.no5 [0, 6, 7, 9, 10],
.no5 [0, 6, 7, 9, 11],
.no5 [0, 6, 7, 10, 11],
.no5 [0, 6, 8, 9, 10],
.no5 [0, 6, 8, 9, 11],
.no5 [0, 6, 8, 10, 11],
.no5 [0, 6, 9, 10, 11],
.no5 [0, 7, 8, 9, 10],
.no5 [0, 7, 8, 9, 11],
.no5 [0, 7, 8, 10, 11],
.no5 [0, 7, 9, 10, 11],
.no5 [0, 8, 9, 10, 11],
.no5 [1, 2, 3, 4, 5],
.no5 [1, 2, 3, 4, 6],
.no5 [1, 2, 3, 5, 6],
.no5 [1, 2, 4, 5, 6],
.no5 [1, 2, 4, 6, 7],
.no5 [1, 2, 4, 6, 8],
.no5 [1, 2, 5, 6, 7],
.no5 [1, 2, 6, 7, 8],
.no5 [1, 2, 7, 8, 9],
.no5 [1, 3, 4, 6, 7],
.no5 [1, 3, 4, 7, 8],
.no5 [1, 3, 4, 7, 9],
.no5 [1, 3, 4, 8, 9],
.no5 [1, 3, 5, 6, 7],
.no5 [1, 3, 5, 7, 8],
.no5 [1, 3, 5, 8, 9],
.no5 [1, 3, 6, 7, 8],
.no5 [1, 3, 7, 8, 9],
.no5 [1, 3, 8, 9, 10],
.no5 [1, 4, 6, 7, 8],
.no5 [1, 4, 6, 7, 9],
.no5 [1, 4, 6, 8, 9],
.no5 [1, 4, 7, 8, 9],
.no5 [1, 4, 7, 8, 10],
.no5 [1, 5, 6, 7, 8],
.no5 [1, 5, 6, 7, 9],
.no5 [1, 5, 6, 8, 9],
.no5 [1, 5, 7, 8, 9],
.no5 [1, 6, 7, 8, 9],
.no5 [2, 3, 4, 9, 10],
.no5 [2, 3, 4, 10, 11],
.no5 [2, 3, 5, 9, 10],
.no5 [2, 3, 5, 10, 11],
.no5 [2, 3, 9, 10, 11],
.no5 [2, 4, 6, 9, 10],
.no5 [2, 4, 6, 9, 11],
.no5 [2, 4, 6, 10, 11],
.no5 [2, 5, 6, 9, 10],
.no5 [2, 5, 6, 10, 11],
.no5 [2, 5, 7, 9, 10],
.no5 [2, 6, 7, 9, 10],
.no5 [2, 6, 7, 10, 11],
.no5 [2, 6, 9, 10, 11],
.no5 [2, 7, 9, 10, 11],
.no5 [3, 5, 7, 8, 9],
.fixed 0 1,
.fixed 0 2,
.fixed 0 3,
.fixed 0 4,
.fixed 0 5,
.fixed 0 6,
.fixed 0 7,
.fixed 0 8,
.fixed 0 9,
.fixed 0 10,
.fixed 0 11,
.no4 [4, 5, 9, 11],
.no4 [4, 6, 8, 11],
.no4 [4, 7, 8, 10],
.no4 [4, 8, 9, 10],
.no4 [5, 6, 7, 8],
.no4 [5, 6, 7, 9],
.no4 [5, 6, 7, 10],
.no4 [5, 6, 8, 9],
.no4 [5, 6, 8, 11],
.no4 [5, 6, 10, 11],
.no4 [5, 7, 8, 10],
.no4 [5, 7, 10, 11],
.no4 [5, 8, 9, 10],
.no4 [5, 8, 9, 11],
.no4 [5, 8, 10, 11],
.no4 [6, 7, 8, 9],
.no4 [6, 8, 9, 11],
.no4 [6, 8, 10, 11],
.no4 [7, 8, 9, 11],
.sorted 4 0 0,
.sorted 4 1 0,
.sorted 4 2 0,
.sorted 5 0 0,
.sorted 5 1 0,
.sorted 5 2 0,
.sorted 6 0 0,
.sorted 6 1 0,
.sorted 6 2 0,
.sorted 6 2 2,
.sorted 7 0 0,
.sorted 7 1 0,
.sorted 7 2 0,
.sorted 7 2 2,
.sorted 8 0 0,
.sorted 8 1 0,
.sorted 8 2 2,
.sorted 9 0 0,
.sorted 9 1 0,
.sorted 9 1 1,
.sorted 9 2 1,
.sorted 9 2 2,
.sorted 10 0 0,
.sorted 10 1 1,
.sorted 10 2 1,
.embed ![6, 5, 4, 7, 10, 2, 0, 11],
.embed ![2, 11, 8, 3, 0, 4, 5, 10],
.embed ![10, 3, 6, 11, 1, 4, 5, 2],
.embed ![9, 8, 10, 4, 5, 3, 0, 11],
.embed ![6, 7, 11, 8, 5, 1, 0, 9],
.embed ![8, 10, 9, 4, 5, 3, 0, 11],
.embed ![5, 8, 10, 9, 4, 3, 0, 11],
.embed ![7, 6, 8, 5, 4, 1, 0, 9],
.embed ![6, 5, 4, 7, 8, 1, 0, 9],
.embed ![10, 2, 8, 11, 1, 4, 5, 3],
.embed ![5, 8, 4, 6, 7, 1, 0, 9],
.embed ![8, 6, 4, 7, 5, 1, 0, 9],
.embed ![7, 6, 11, 5, 4, 1, 0, 8],
.embed ![4, 7, 11, 6, 5, 1, 0, 8],
.embed ![7, 8, 10, 9, 4, 3, 0, 11],
.embed ![2, 11, 7, 3, 0, 4, 9, 10],
.embed ![4, 6, 9, 10, 5, 2, 0, 11],
.embed ![5, 4, 11, 6, 9, 2, 0, 10],
.embed ![2, 11, 7, 3, 0, 4, 10, 9],
.embed ![6, 7, 11, 5, 4, 1, 0, 8],
.embed ![6, 4, 11, 5, 7, 1, 0, 8],
.embed ![10, 4, 8, 9, 7, 3, 0, 11],
.embed ![7, 4, 10, 8, 9, 3, 0, 11],
.embed ![4, 6, 11, 5, 7, 1, 0, 8],
.embed ![7, 4, 11, 6, 5, 1, 0, 8],
.embed ![6, 5, 3, 8, 4, 0, 1, 7],
.embed ![10, 4, 6, 9, 5, 0, 2, 11],
.embed ![5, 10, 4, 6, 9, 2, 0, 11],
.embed ![7, 8, 10, 4, 9, 3, 0, 11]
]

end LocalGraphCertificate

namespace LocalGraphCertificate

open scoped Classical

def pairedClauses : List (Tag × RUPCert.Clause) :=
  tags.zip (Local12Cert.inputData.map (fun c => c.map Local12Cert.decode))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem pairs_valid : pairedClauses.all (fun p =>
    tagValid p.1 && (tagClause p.1).all (fun l => decide (l ∈ p.2))) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem pairs_cover : pairedClauses.map Prod.snd =
    Local12Cert.inputData.map (fun c => c.map Local12Cert.decode) := by
  decide +kernel

theorem normalized_core
    (hunsat : ∀ v, ¬ RUPCert.Satisfies v Local12Cert.formula)
    (C : SimpleGraph (Fin 12)) [DecidableRel C.Adj]
    (ht : C.CliqueFree 3)
    (hn : ∀ I : Finset (Fin 12), I.card = 5 → ¬ C.IsIndepSet (I : Set (Fin 12)))
    (hs : ∀ x : Fin 12, C.Adj 0 x ↔ 0 < x.val ∧ x.val < 4)
    (ho : ∀ x : Fin 12, 4 ≤ x.val → x.val < 11 →
      profile C x ≤ profile C (vertexAfter x)) :
    ∃ f : Fin 8 ↪ Fin 12, ∀ i j, i < j →
      (2251801971660822 : Nat).testBit (i.val * 9 + j.val) = false → ¬ C.Adj (f i) (f j) := by
  classical
  by_contra he
  apply hunsat (assignment C)
  intro c hc
  have hm : c ∈ Local12Cert.inputData.map (fun c => c.map Local12Cert.decode) := by
    simpa [Local12Cert.formula] using hc
  rw [← pairs_cover] at hm
  obtain ⟨⟨t,d⟩, hp, rfl⟩ := List.mem_map.mp hm
  have hh : tagValid t = true ∧
      (tagClause t).all (fun l => decide (l ∈ d)) = true := by
    simpa only [Bool.and_eq_true] using List.all_eq_true.mp pairs_valid _ hp
  have ht := tag_satisfied C ht hn hs ho he t hh.1
  apply List.any_eq_true.mpr
  obtain ⟨l, hl, hv⟩ := List.any_eq_true.mp ht
  exact ⟨l, of_decide_eq_true (List.all_eq_true.mp hh.2 l hl), hv⟩

end LocalGraphCertificate

namespace LocalGraphCertificate

open scoped Classical

private theorem normalize_neighbors {V : Type*} [Fintype V] [DecidableEq V]
    (C : SimpleGraph V) (v center : V) (A : Finset V)
    (hcenter : center ∉ A) (hcard : A.card = C.degree v) :
    ∃ σ : Equiv.Perm V, σ center = v ∧
      ∀ i : V, (C.comap σ).Adj center i ↔ i ∈ A := by
  classical
  have hN := C.card_neighborFinset_eq_degree v
  obtain ⟨e, he⟩ := Equiv.Perm.exists_map_finset_eq A (C.neighborFinset v)
    (hcard.trans hN.symm)
  have hz : e center ∉ C.neighborFinset v := by
    intro hh
    rw [← he] at hh
    obtain ⟨i, hi, hh⟩ := Finset.mem_map.mp hh
    exact hcenter ((e.injective hh) ▸ hi)
  let σ : Equiv.Perm V := e.trans (Equiv.swap (e center) v)
  have hzero : σ center = v := by
    change Equiv.swap (e center) v (e center) = v
    exact Equiv.swap_apply_left _ _
  have hmem (i : V) : σ i ∈ C.neighborFinset v ↔ i ∈ A := by
    constructor
    · intro hh
      have hei : e i ∈ C.neighborFinset v := by
        by_cases hi0 : e i = e center
        · have hi : i = center := e.injective hi0
          subst i
          exact False.elim (C.notMem_neighborFinset_self v (hzero ▸ hh))
        by_cases hiv : e i = v
        · have hh0 : σ i = e center := by
            change Equiv.swap (e center) v (e i) = e center
            rw [hiv, Equiv.swap_apply_right]
          exact False.elim (hz (hh0 ▸ hh))
        have hfix : σ i = e i := Equiv.swap_apply_of_ne_of_ne hi0 hiv
        exact hfix ▸ hh
      rw [← he] at hei
      obtain ⟨j, hj, hji⟩ := Finset.mem_map.mp hei
      exact (e.injective hji) ▸ hj
    · intro hi
      have hei : e i ∈ C.neighborFinset v := he ▸ Finset.mem_map.mpr ⟨i, hi, rfl⟩
      have hne0 : e i ≠ e center := fun hh => hz (hh ▸ hei)
      have hnev : e i ≠ v := fun hh => C.notMem_neighborFinset_self v (hh ▸ hei)
      have hfix : σ i = e i := Equiv.swap_apply_of_ne_of_ne hne0 hnev
      exact hfix.symm ▸ hei
  refine ⟨σ, hzero, ?_⟩
  intro i
  change C.Adj (σ center) (σ i) ↔ i ∈ A
  rw [hzero, ← C.mem_neighborFinset v (σ i), hmem i]

private theorem exists_sorted_tail (k l : ℕ) (key : Fin (k + l) → ℕ) :
    ∃ σ : Equiv.Perm (Fin (k + l)),
      (∀ i : Fin k, σ (Fin.castAdd l i) = Fin.castAdd l i) ∧
      Monotone (fun i : Fin l => key (σ (Fin.natAdd k i))) := by
  let τ := Tuple.sort (fun i : Fin l => key (Fin.natAdd k i))
  let σ : Equiv.Perm (Fin (k + l)) :=
    (finSumFinEquiv (m := k) (n := l)).symm.trans
      (((Equiv.refl (Fin k)).sumCongr τ).trans finSumFinEquiv)
  refine ⟨σ, ?_, ?_⟩
  · intro i
    simp [σ]
  · have hs := Tuple.monotone_sort (fun i : Fin l => key (Fin.natAdd k i))
    simpa [σ, τ, Function.comp_def] using hs

private theorem triangleFree_comap {n : ℕ} {C : SimpleGraph (Fin n)}
    (ht : C.CliqueFree 3) (σ : Equiv.Perm (Fin n)) : (C.comap σ).CliqueFree 3 := by
  intro S hS
  obtain ⟨a, b, c, hab, hac, hbc, _⟩ := SimpleGraph.is3Clique_iff.mp hS
  exact C.isIndepSet_neighborSet_of_triangleFree ht (σ a) hab hac
    (σ.injective.ne (SimpleGraph.Adj.ne hbc)) hbc

private theorem noIndep_comap {n k : ℕ} {C : SimpleGraph (Fin n)}
    (hn : ∀ I : Finset (Fin n), I.card = k → ¬ C.IsIndepSet (I : Set (Fin n)))
    (σ : Equiv.Perm (Fin n)) :
    ∀ I : Finset (Fin n), I.card = k → ¬ (C.comap σ).IsIndepSet (I : Set (Fin n)) := by
  intro I hc hi
  apply hn (I.map σ.toEmbedding) (by rw [Finset.card_map, hc])
  intro x hx y hy hne hxy
  rw [Finset.mem_coe, Finset.mem_map] at hx hy
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  exact hi ha hb (fun h => hne (congrArg σ h)) hxy

theorem embedding_of_degree_three
    (Lnorm : ∀ (C : SimpleGraph (Fin 12)) [DecidableRel C.Adj],
      C.CliqueFree 3 →
      (∀ I : Finset (Fin 12), I.card = 5 → ¬ C.IsIndepSet (I : Set (Fin 12))) →
      (∀ x : Fin 12, C.Adj 0 x ↔ 0 < x.val ∧ x.val < 4) →
      (∀ x : Fin 12, 4 ≤ x.val → x.val < 11 →
        profile C x ≤ profile C (vertexAfter x)) →
      ∃ f : Fin 8 ↪ Fin 12, ∀ i j, i < j →
        (2251801971660822 : ℕ).testBit (i.val * 9 + j.val) = false →
          ¬ C.Adj (f i) (f j))
    (C : SimpleGraph (Fin 12)) (ht : C.CliqueFree 3)
    (hn : ∀ I : Finset (Fin 12), I.card = 5 → ¬ C.IsIndepSet (I : Set (Fin 12)))
    (hd : ∃ v, C.degree v = 3) :
    ∃ f : Fin 8 ↪ Fin 12, ∀ i j, i < j →
      (2251801971660822 : ℕ).testBit (i.val * 9 + j.val) = false →
        ¬ C.Adj (f i) (f j) := by
  classical
  obtain ⟨v, hv⟩ := hd
  let A : Finset (Fin 12) := Finset.univ.filter fun i => 0 < i.val ∧ i.val < 4
  have hA : A.card = 3 := by decide
  obtain ⟨e, he0, he⟩ := normalize_neighbors C v 0 A (by simp [A]) (hA.trans hv.symm)
  let D := C.comap e
  have hstarD (x : Fin 12) : D.Adj 0 x ↔ 0 < x.val ∧ x.val < 4 := by
    simpa [A, D] using he x
  obtain ⟨σ, hfix, hmono⟩ := exists_sorted_tail 4 8 (profile D)
  let E := D.comap σ
  have hfixSmall (x : Fin 12) (hx : x.val < 4) : σ x = x := by
    exact hfix ⟨x.val, hx⟩
  have hσ0 : σ 0 = 0 := hfixSmall 0 (by decide)
  have hσ1 : σ 1 = 1 := hfixSmall 1 (by decide)
  have hσ2 : σ 2 = 2 := hfixSmall 2 (by decide)
  have hσ3 : σ 3 = 3 := hfixSmall 3 (by decide)
  have hsmall (x : Fin 12) : (σ x).val < 4 ↔ x.val < 4 := by
    constructor
    · intro hx
      have hh : σ x = x := σ.injective (hfixSmall (σ x) hx)
      simpa [hh] using hx
    · intro hx
      simpa [hfixSmall x hx] using hx
  have hstarE (x : Fin 12) : E.Adj 0 x ↔ 0 < x.val ∧ x.val < 4 := by
    change D.Adj (σ 0) (σ x) ↔ _
    rw [hσ0, hstarD]
    constructor
    · intro hx
      have hx' := (hsmall x).mp hx.2
      simpa [hfixSmall x hx'] using hx
    · intro hx
      simpa [hfixSmall x hx.2] using hx
  have hprofile (x : Fin 12) : profile E x = profile D (σ x) := by
    change 4 * (decide (D.Adj (σ 1) (σ x))).toNat +
      2 * (decide (D.Adj (σ 2) (σ x))).toNat +
      (decide (D.Adj (σ 3) (σ x))).toNat = _
    rw [hσ1, hσ2, hσ3]
    rfl
  have hsorted (x : Fin 12) (hx : 4 ≤ x.val) (hx' : x.val < 11) :
      profile E x ≤ profile E (vertexAfter x) := by
    let a : Fin 8 := ⟨x.val - 4, by omega⟩
    let b : Fin 8 := ⟨x.val + 1 - 4, by omega⟩
    have hab : a ≤ b := by
      change x.val - 4 ≤ x.val + 1 - 4
      omega
    have ha : Fin.natAdd 4 a = x := by
      apply Fin.ext
      change 4 + (x.val - 4) = x.val
      omega
    have hb : Fin.natAdd 4 b = vertexAfter x := by
      apply Fin.ext
      change 4 + (x.val + 1 - 4) = (x.val + 1) % 12
      omega
    rw [hprofile, hprofile]
    have hh := hmono hab
    simpa only [ha, hb] using hh
  obtain ⟨f, hf⟩ := Lnorm E (triangleFree_comap (triangleFree_comap ht e) σ)
    (noIndep_comap (noIndep_comap hn e) σ) hstarE hsorted
  refine ⟨(f.trans σ.toEmbedding).trans e.toEmbedding, ?_⟩
  intro i j hij hbit hadj
  exact hf i j hij hbit hadj

end LocalGraphCertificate

namespace H3Structure

open Finset SimpleGraph
open scoped Classical

private theorem independent_union {V : Type*} [DecidableEq V]
    (C : SimpleGraph V) (S T : Finset V)
    (hS : C.IsIndepSet (S : Set V)) (hT : C.IsIndepSet (T : Set V))
    (hcross : ∀ x ∈ S, ∀ y ∈ T, ¬ C.Adj x y) :
    C.IsIndepSet ((S ∪ T : Finset V) : Set V) := by
  intro x hx y hy hne hadj
  rcases Finset.mem_union.mp hx with hx | hx
  · rcases Finset.mem_union.mp hy with hy | hy
    · exact hS hx hy hne hadj
    · exact hcross x hx y hy hadj
  · rcases Finset.mem_union.mp hy with hy | hy
    · exact hcross y hy x hx hadj.symm
    · exact hT hx hy hne hadj

theorem independent_pair (C : SimpleGraph (Fin 17)) (ht : C.CliqueFree 3)
    (B : Finset (Fin 17)) (hB : 3 ≤ B.card) :
    ∃ S ⊆ B, S.card = 2 ∧ C.IsIndepSet (S : Set (Fin 17)) := by
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ :=
    Finset.two_lt_card.mp (by omega : 2 < B.card)
  have make : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → ¬ C.Adj a b →
      ∃ S ⊆ B, S.card = 2 ∧ C.IsIndepSet (S : Set (Fin 17)) := by
    intro a ha b hb hab hn
    refine ⟨{a, b}, ?_, ?_, ?_⟩
    · intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact ha
      · exact (Finset.mem_singleton.mp hq).symm ▸ hb
    · simp [hab]
    · intro u hu v hv hne hadj
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact hne rfl
      · exact hn hadj
      · exact hn hadj.symm
      · exact hne rfl
  by_cases he : C.Adj x y
  · by_cases hf : C.Adj x z
    · apply make y hy z hz hyz
      exact C.isIndepSet_neighborSet_of_triangleFree ht x he hf hyz
    · exact make x hx z hz hxz hf
  · exact make x hx y hy hxy he

theorem not_regular_remainder (C : SimpleGraph (Fin 17))
    (ht : C.CliqueFree 3) (hdeg : ∀ v, C.degree v ≤ 5)
    (hno : ∀ I : Finset (Fin 17), I.card = 6 →
      ¬ C.IsIndepSet (I : Set (Fin 17)))
    (hpair : ∀ B : Finset (Fin 17), 3 ≤ B.card →
      ∃ S ⊆ B, S.card = 2 ∧ C.IsIndepSet (S : Set (Fin 17)))
    (A W : Finset (Fin 17)) (hA : A.card = 4) (hW : W.card = 12)
    (hindA : C.IsIndepSet (A : Set (Fin 17))) (hAW : Disjoint A W)
    (hfour : ∀ w ∈ W, (W.filter (C.Adj w)).card = 4) : False := by
  classical
  have hone : ∀ w ∈ W, (A.filter (C.Adj w)).card ≤ 1 := by
    intro w hw
    have hd : Disjoint (W.filter (C.Adj w)) (A.filter (C.Adj w)) := by
      refine Finset.disjoint_left.mpr fun x hxW hxA => ?_
      exact Finset.disjoint_left.mp hAW
        (Finset.mem_filter.mp hxA).1 (Finset.mem_filter.mp hxW).1
    have hs : W.filter (C.Adj w) ∪ A.filter (C.Adj w) ⊆ C.neighborFinset w := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact (C.mem_neighborFinset w x).mpr (Finset.mem_filter.mp hx).2
      · exact (C.mem_neighborFinset w x).mpr (Finset.mem_filter.mp hx).2
    have hc := Finset.card_le_card hs
    rw [Finset.card_union_of_disjoint hd, hfour w hw,
      C.card_neighborFinset_eq_degree w] at hc
    have hv := hdeg w
    omega
  have htwo : ∀ a ∈ A, (W.filter (C.Adj a)).card ≤ 2 := by
    intro a ha
    by_contra hbad
    have hthree : 3 ≤ (W.filter (C.Adj a)).card := by omega
    obtain ⟨S, hSsub, hS3⟩ := Finset.exists_subset_card_eq hthree
    have hSind : C.IsIndepSet (S : Set (Fin 17)) := by
      intro x hx y hy hne hadj
      exact C.isIndepSet_neighborSet_of_triangleFree ht a
        (Finset.mem_filter.mp (hSsub hx)).2
        (Finset.mem_filter.mp (hSsub hy)).2 hne hadj
    have hTind : C.IsIndepSet ((A.erase a : Finset (Fin 17)) : Set (Fin 17)) := by
      intro x hx y hy hne hadj
      exact hindA (Finset.mem_of_mem_erase hx) (Finset.mem_of_mem_erase hy) hne hadj
    have hT3 : (A.erase a).card = 3 := by
      have hc := Finset.card_erase_add_one ha
      omega
    have hST : Disjoint S (A.erase a) := by
      refine Finset.disjoint_left.mpr fun x hxS hxT => ?_
      exact Finset.disjoint_left.mp hAW (Finset.mem_of_mem_erase hxT)
        (Finset.mem_filter.mp (hSsub hxS)).1
    have hcross : ∀ x ∈ S, ∀ y ∈ A.erase a, ¬ C.Adj x y := by
      intro x hx y hy hxy
      have hxW := (Finset.mem_filter.mp (hSsub hx)).1
      have hax := (Finset.mem_filter.mp (hSsub hx)).2
      have heq : a = y := Finset.card_le_one.mp (hone x hxW)
        a (Finset.mem_filter.mpr ⟨ha, hax.symm⟩)
        y (Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hy, hxy⟩)
      exact (Finset.mem_erase.mp hy).1 heq.symm
    apply hno (S ∪ A.erase a)
    · rw [Finset.card_union_of_disjoint hST, hS3, hT3]
    · exact independent_union C S (A.erase a) hSind hTind hcross
  let U : Finset (Fin 17) := A.biUnion fun a => W.filter (C.Adj a)
  have hUsub : U ⊆ W := by
    intro x hx
    obtain ⟨a, _, hxa⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_filter.mp hxa).1
  have hU8 : U.card ≤ 8 := by
    have hu := Finset.card_biUnion_le_card_mul A (fun a => W.filter (C.Adj a)) 2 htwo
    rw [hA] at hu
    exact hu
  have hB : 3 ≤ (W \ U).card := by
    have hp := Finset.card_sdiff_add_card_eq_card hUsub
    rw [hW] at hp
    omega
  obtain ⟨S, hSB, hS2, hSind⟩ := hpair (W \ U) hB
  have hAS : Disjoint A S := by
    refine Finset.disjoint_left.mpr fun x hxA hxS => ?_
    exact Finset.disjoint_left.mp hAW hxA (Finset.mem_sdiff.mp (hSB hxS)).1
  have hcross : ∀ a ∈ A, ∀ s ∈ S, ¬ C.Adj a s := by
    intro a ha s hs hadj
    have hsw := Finset.mem_sdiff.mp (hSB hs)
    apply hsw.2
    exact Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_filter.mpr ⟨hsw.1, hadj⟩⟩
  apply hno (A ∪ S)
  · rw [Finset.card_union_of_disjoint hAS, hA, hS2]
  · exact independent_union C A S hindA hSind hcross

end H3Structure

namespace H3HighLevel

open Finset SimpleGraph
open scoped Classical

-- The Ramsey auxiliary lemmas below are copied from the merged main reduction
-- Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H1.R1.H3.R1.H1.R1.
-- Credit: @Goodideax. License: Apache-2.0.

private lemma ramsey_step {V : Type*} [Fintype V] [DecidableEq V]
    (C : SimpleGraph V) (ht : C.CliqueFree 3) {U : Finset V} {k m : ℕ}
    (hk : 1 ≤ k) (hcard : k + m ≤ U.card)
    (prev : ∀ W : Finset V, m ≤ W.card → ∃ I ⊆ W, I.card = k - 1 ∧ C.IsIndepSet (I : Set V)) :
    ∃ I ⊆ U, I.card = k ∧ C.IsIndepSet (I : Set V) := by
  by_cases hhigh : ∃ u ∈ U, k ≤ (U.filter (C.Adj u)).card
  · obtain ⟨u, _, hdeg⟩ := hhigh
    obtain ⟨I, hIsub, hIcard⟩ := Finset.exists_subset_card_eq hdeg
    refine ⟨I, hIsub.trans (Finset.filter_subset _ _), hIcard, ?_⟩
    intro x hx y hy hne hadj
    exact C.isIndepSet_neighborSet_of_triangleFree ht u
      (Finset.mem_filter.mp (hIsub hx)).2 (Finset.mem_filter.mp (hIsub hy)).2 hne hadj
  · push Not at hhigh
    obtain ⟨u, hu⟩ : U.Nonempty := Finset.card_pos.mp (by omega)
    let W := (U.erase u).filter fun x => ¬ C.Adj u x
    have hpart : (U.erase u).filter (C.Adj u) ∪ W = U.erase u := by
      ext x
      simp only [W, Finset.mem_union, Finset.mem_filter]
      tauto
    have hdis : Disjoint ((U.erase u).filter (C.Adj u)) W :=
      Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hsum : ((U.erase u).filter (C.Adj u)).card + W.card = (U.erase u).card := by
      rw [← Finset.card_union_of_disjoint hdis, hpart]
    have hsub_deg : (U.erase u).filter (C.Adj u) ⊆ U.filter (C.Adj u) :=
      Finset.filter_subset_filter _ (Finset.erase_subset u U)
    have hdeg_lt : ((U.erase u).filter (C.Adj u)).card < k :=
      (Finset.card_le_card hsub_deg).trans_lt (hhigh u hu)
    have herase : (U.erase u).card + 1 = U.card := Finset.card_erase_add_one hu
    have hWcard : m ≤ W.card := by omega
    obtain ⟨J, hJW, hJcard, hJind⟩ := prev W hWcard
    have huJ : u ∉ J := by
      intro huJ
      exact (Finset.mem_erase.mp (Finset.mem_filter.mp (hJW huJ)).1).1 rfl
    refine ⟨insert u J, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxJ
      · exact hu
      · exact Finset.mem_of_mem_erase (Finset.mem_filter.mp (hJW hxJ)).1
    · rw [Finset.card_insert_of_notMem huJ, hJcard, Nat.sub_add_cancel hk]
    · intro x hx y hy hne hadj
      rcases Finset.mem_insert.mp hx with rfl | hxJ
      · rcases Finset.mem_insert.mp hy with rfl | hyJ
        · exact hne rfl
        · exact (Finset.mem_filter.mp (hJW hyJ)).2 hadj
      · rcases Finset.mem_insert.mp hy with rfl | hyJ
        · exact (Finset.mem_filter.mp (hJW hxJ)).2 hadj.symm
        · exact hJind hxJ hyJ hne hadj

private lemma exists_indep_one {V : Type*} [DecidableEq V] (C : SimpleGraph V) :
    ∀ W : Finset V, 1 ≤ W.card → ∃ I ⊆ W, I.card = 1 ∧ C.IsIndepSet (I : Set V) := by
  intro W hW
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < W.card)
  refine ⟨{w}, Finset.singleton_subset_iff.mpr hw, Finset.card_singleton w, ?_⟩
  intro x hx y hy hne _
  rw [Finset.mem_coe, Finset.mem_singleton] at hx hy
  exact (hne (hx.trans hy.symm)).elim

private lemma exists_indep_two {V : Type*} [Fintype V] [DecidableEq V]
    (C : SimpleGraph V) (ht : C.CliqueFree 3) :
    ∀ W : Finset V, 3 ≤ W.card → ∃ I ⊆ W, I.card = 2 ∧ C.IsIndepSet (I : Set V) :=
  fun W hW => ramsey_step C ht (by decide) (show 2 + 1 ≤ W.card by omega) (exists_indep_one C)

private lemma exists_indep_three {V : Type*} [Fintype V] [DecidableEq V]
    (C : SimpleGraph V) (ht : C.CliqueFree 3) :
    ∀ W : Finset V, 6 ≤ W.card → ∃ I ⊆ W, I.card = 3 ∧ C.IsIndepSet (I : Set V) :=
  fun W hW => ramsey_step C ht (by decide) (show 3 + 3 ≤ W.card by omega) (exists_indep_two C ht)

private lemma exists_indep_four {V : Type*} [Fintype V] [DecidableEq V]
    (C : SimpleGraph V) (ht : C.CliqueFree 3) :
    ∀ W : Finset V, 9 ≤ W.card → ∃ I ⊆ W, I.card = 4 ∧ C.IsIndepSet (I : Set V) := by
  intro W hW
  obtain ⟨U, hUW, hU9⟩ := Finset.exists_subset_card_eq hW
  let e : Fin 9 ≃ U := Fintype.equivOfCardEq (by simp [hU9])
  let emb : Fin 9 ↪ V := e.toEmbedding.trans (Function.Embedding.subtype _)
  let G : SimpleGraph (Fin 9) := C.comap emb
  have hGt : G.CliqueFree 3 := by
    intro S hS
    obtain ⟨a, b, c, hab, hac, hbc, _⟩ := SimpleGraph.is3Clique_iff.mp hS
    exact C.isIndepSet_neighborSet_of_triangleFree ht (emb a) hab hac
      (emb.injective.ne (SimpleGraph.Adj.ne hbc)) hbc
  by_cases hdeg4 : ∃ v : Fin 9, 4 ≤ G.degree v
  · obtain ⟨v, hv⟩ := hdeg4
    have hncard : 4 ≤ (G.neighborFinset v).card := by rwa [G.card_neighborFinset_eq_degree v]
    obtain ⟨J, hJn, hJ4⟩ := Finset.exists_subset_card_eq hncard
    refine ⟨J.map emb, ?_, by rw [Finset.card_map, hJ4], ?_⟩
    · intro x hx
      obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hx
      exact hUW (e k).2
    · intro x hx y hy hne hadj
      rw [Finset.mem_coe, Finset.mem_map] at hx hy
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      have hva : C.Adj (emb v) (emb a) := (G.mem_neighborFinset v a).mp (hJn ha)
      have hvb : C.Adj (emb v) (emb b) := (G.mem_neighborFinset v b).mp (hJn hb)
      exact C.isIndepSet_neighborSet_of_triangleFree ht (emb v) hva hvb hne hadj
  · push Not at hdeg4
    have hnot_all3 : ¬ ∀ v : Fin 9, G.degree v = 3 := by
      intro hall3
      have hs := G.sum_degrees_eq_twice_card_edges
      simp only [hall3, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
      omega
    push Not at hnot_all3
    obtain ⟨v, hv_ne3⟩ := hnot_all3
    have hv_le2 : G.degree v ≤ 2 := by
      have hv_lt4 := hdeg4 v
      omega
    let Z : Finset (Fin 9) := (insert v (G.neighborFinset v))ᶜ
    have hvn : v ∉ G.neighborFinset v := G.notMem_neighborFinset_self v
    have hZ6 : 6 ≤ Z.card := by
      rw [Finset.card_compl, Finset.card_insert_of_notMem hvn, Fintype.card_fin,
        G.card_neighborFinset_eq_degree v]
      omega
    obtain ⟨K, hKZ, hK3, hKind⟩ := exists_indep_three G hGt Z hZ6
    have hvK : v ∉ K := fun h => (Finset.mem_compl.mp (hKZ h)) (Finset.mem_insert_self _ _)
    let J : Finset (Fin 9) := insert v K
    have hJ4 : J.card = 4 := by rw [Finset.card_insert_of_notMem hvK, hK3]
    have hJind : G.IsIndepSet (J : Set (Fin 9)) := by
      intro a ha b hb hne hadj
      rcases Finset.mem_insert.mp ha with hav | haK
      · subst a
        rcases Finset.mem_insert.mp hb with hbv | hbK
        · exact hne hbv.symm
        · exact (Finset.mem_compl.mp (hKZ hbK))
            (Finset.mem_insert_of_mem ((G.mem_neighborFinset v b).mpr hadj))
      · rcases Finset.mem_insert.mp hb with hbv | hbK
        · subst b
          exact (Finset.mem_compl.mp (hKZ haK))
            (Finset.mem_insert_of_mem ((G.mem_neighborFinset v a).mpr hadj.symm))
        · exact hKind haK hbK hne hadj
    refine ⟨J.map emb, ?_, by rw [Finset.card_map, hJ4], ?_⟩
    · intro x hx
      obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hx
      exact hUW (e k).2
    · intro x hx y hy hne hadj
      rw [Finset.mem_coe, Finset.mem_map] at hx hy
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      exact hJind ha hb (fun h => hne (congrArg emb h)) hadj

private theorem exists_degree_four (C : SimpleGraph (Fin 17))
    (hd : ∀ v, 3 ≤ C.degree v ∧ C.degree v ≤ 5) :
    ∃ v, C.degree v = 4 := by
  classical
  by_contra! hnone
  have hodd (v : Fin 17) : C.degree v % 2 = 1 := by
    have hv := hd v
    have hn := hnone v
    omega
  have hs := congrArg (fun z : ℕ => z % 2) C.sum_degrees_eq_twice_card_edges
  rw [Finset.sum_nat_mod] at hs
  simp only [hodd, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hs
  omega

private theorem indep_insert {V : Type*} [DecidableEq V]
    (C : SimpleGraph V) (v : V) (S : Finset V)
    (hS : C.IsIndepSet (S : Set V))
    (hvs : ∀ x ∈ S, ¬ C.Adj v x) :
    C.IsIndepSet ((insert v S : Finset V) : Set V) := by
  intro x hx y hy hne hadj
  rcases Finset.mem_insert.mp hx with hxv | hxS
  · subst x
    rcases Finset.mem_insert.mp hy with hyv | hyS
    · exact hne hyv.symm
    · exact hvs y hyS hadj
  · rcases Finset.mem_insert.mp hy with hyv | hyS
    · subst y
      exact hvs x hxS hadj.symm
    · exact hS hxS hyS hne hadj

private theorem local_degree_bounds (D : SimpleGraph (Fin 12))
    (ht : D.CliqueFree 3)
    (hno : ∀ I : Finset (Fin 12), I.card = 5 →
      ¬ D.IsIndepSet (I : Set (Fin 12))) :
    ∀ v, 3 ≤ D.degree v ∧ D.degree v ≤ 4 := by
  classical
  intro v
  constructor
  · by_contra hbad
    have hv : D.degree v ≤ 2 := by omega
    let Z : Finset (Fin 12) := (insert v (D.neighborFinset v))ᶜ
    have hZ9 : 9 ≤ Z.card := by
      dsimp [Z]
      rw [Finset.card_compl,
        Finset.card_insert_of_notMem (D.notMem_neighborFinset_self v),
        Fintype.card_fin, D.card_neighborFinset_eq_degree v]
      omega
    obtain ⟨I, hIZ, hI4, hIind⟩ := exists_indep_four D ht Z hZ9
    have hvI : v ∉ I := fun hi =>
      (Finset.mem_compl.mp (hIZ hi)) (Finset.mem_insert_self _ _)
    apply hno (insert v I)
    · rw [Finset.card_insert_of_notMem hvI, hI4]
    · apply indep_insert D v I hIind
      intro x hx hadj
      exact (Finset.mem_compl.mp (hIZ hx))
        (Finset.mem_insert_of_mem ((D.mem_neighborFinset v x).mpr hadj))
  · by_contra hbad
    have hn : 5 ≤ (D.neighborFinset v).card := by
      rw [D.card_neighborFinset_eq_degree v]
      omega
    obtain ⟨I, hIN, hI5⟩ := Finset.exists_subset_card_eq hn
    apply hno I hI5
    intro x hx y hy hne hadj
    exact D.isIndepSet_neighborSet_of_triangleFree ht v
      ((D.mem_neighborFinset v x).mp (hIN hx))
      ((D.mem_neighborFinset v y).mp (hIN hy)) hne hadj

theorem h3_from_local12
    (L : ∀ D : SimpleGraph (Fin 12), D.CliqueFree 3 →
      (∀ I : Finset (Fin 12), I.card = 5 →
        ¬ D.IsIndepSet (I : Set (Fin 12))) →
      (∃ v, D.degree v = 3) →
      ∃ f : Fin 8 ↪ Fin 12, ∀ i j, i < j →
        (2251801971660822 : ℕ).testBit (i.val * 9 + j.val) = false →
          ¬ D.Adj (f i) (f j))
    (C : SimpleGraph (Fin 17)) (ht : C.CliqueFree 3)
    (hd : ∀ v, 3 ≤ C.degree v ∧ C.degree v ≤ 5)
    (hno : ∀ I : Finset (Fin 17), I.card = 6 →
      ¬ C.IsIndepSet (I : Set (Fin 17))) :
    ∃ f : Fin 9 ↪ Fin 17, ∀ i j, i < j →
      (2251801971660822 : ℕ).testBit (i.val * 9 + j.val) = false →
        ¬ C.Adj (f i) (f j) := by
  classical
  obtain ⟨v, hv4⟩ := exists_degree_four C hd
  let A := C.neighborFinset v
  let W : Finset (Fin 17) := (insert v A)ᶜ
  have hA4 : A.card = 4 := (C.card_neighborFinset_eq_degree v).trans hv4
  have hvA : v ∉ A := C.notMem_neighborFinset_self v
  have hW12 : W.card = 12 := by
    dsimp [W]
    rw [Finset.card_compl, Finset.card_insert_of_notMem hvA,
      Fintype.card_fin, hA4]
  have hvW : v ∉ W := fun h =>
    (Finset.mem_compl.mp h) (Finset.mem_insert_self _ _)
  have hAW : Disjoint A W := by
    refine Finset.disjoint_left.mpr fun x hxA hxW => ?_
    exact (Finset.mem_compl.mp hxW) (Finset.mem_insert_of_mem hxA)
  have hindA : C.IsIndepSet (A : Set (Fin 17)) := by
    intro x hx y hy hne hadj
    exact C.isIndepSet_neighborSet_of_triangleFree ht v
      ((C.mem_neighborFinset v x).mp hx)
      ((C.mem_neighborFinset v y).mp hy) hne hadj
  have hanti : ∀ x ∈ W, ¬ C.Adj v x := by
    intro x hx hadj
    exact (Finset.mem_compl.mp hx)
      (Finset.mem_insert_of_mem ((C.mem_neighborFinset v x).mpr hadj))
  let e : Fin 12 ≃ W := Fintype.equivOfCardEq (by simp [hW12])
  let emb : Fin 12 ↪ Fin 17 :=
    e.toEmbedding.trans (Function.Embedding.subtype _)
  let D : SimpleGraph (Fin 12) := C.comap emb
  have hemW (i : Fin 12) : emb i ∈ W := (e i).2
  have hDt : D.CliqueFree 3 := by
    intro S hS
    obtain ⟨a, b, c, hab, hac, hbc, _⟩ := SimpleGraph.is3Clique_iff.mp hS
    exact C.isIndepSet_neighborSet_of_triangleFree ht (emb a) hab hac
      (emb.injective.ne (SimpleGraph.Adj.ne hbc)) hbc
  have hDno : ∀ I : Finset (Fin 12), I.card = 5 →
      ¬ D.IsIndepSet (I : Set (Fin 12)) := by
    intro I hI5 hind
    let J := I.map emb
    have hJ5 : J.card = 5 := by rw [Finset.card_map, hI5]
    have hJW : J ⊆ W := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
      exact hemW i
    have hvJ : v ∉ J := fun hh => hvW (hJW hh)
    have hJind : C.IsIndepSet (J : Set (Fin 17)) := by
      intro x hx y hy hne hadj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hy
      exact hind hi hj (fun hh => hne (congrArg emb hh)) hadj
    apply hno (insert v J)
    · rw [Finset.card_insert_of_notMem hvJ, hJ5]
    · exact indep_insert C v J hJind (fun x hx => hanti x (hJW hx))
  have hDbound : ∀ i : Fin 12, 3 ≤ D.degree i ∧ D.degree i ≤ 4 :=
    local_degree_bounds D hDt hDno
  have hD3 : ∃ i, D.degree i = 3 := by
    by_contra hnone
    push Not at hnone
    have hall4 : ∀ i, D.degree i = 4 := by
      intro i
      have hb := hDbound i
      have hn := hnone i
      omega
    have hmap (i : Fin 12) :
        (D.neighborFinset i).map emb = W.filter (C.Adj (emb i)) := by
      ext x
      constructor
      · intro hx
        obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hx
        exact Finset.mem_filter.mpr
          ⟨hemW j, (D.mem_neighborFinset i j).mp hj⟩
      · intro hx
        obtain ⟨hxW, hxadj⟩ := Finset.mem_filter.mp hx
        let j := e.symm ⟨x, hxW⟩
        have hej : emb j = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hxW⟩)
        apply Finset.mem_map.mpr
        refine ⟨j, (D.mem_neighborFinset i j).mpr ?_, hej⟩
        change C.Adj (emb i) (emb j)
        rw [hej]
        exact hxadj
    have hfour : ∀ w ∈ W, (W.filter (C.Adj w)).card = 4 := by
      intro w hw
      let i := e.symm ⟨w, hw⟩
      have hei : emb i = w := congrArg Subtype.val (e.apply_symm_apply ⟨w, hw⟩)
      rw [← hei, ← hmap i, Finset.card_map,
        D.card_neighborFinset_eq_degree i, hall4 i]
    exact H3Structure.not_regular_remainder C ht (fun x => (hd x).2) hno
      (H3Structure.independent_pair C ht) A W hA4 hW12 hindA hAW hfour
  obtain ⟨f, hf⟩ := L D hDt hDno hD3
  let put : Fin 9 → Fin 17 := fun i =>
    if h : i.val < 8 then emb (f ⟨i.val, h⟩) else v
  have hput : Function.Injective put := by
    intro i j hij
    by_cases hi : i.val < 8 <;> by_cases hj : j.val < 8
    · simp only [put, dif_pos hi, dif_pos hj] at hij
      exact Fin.ext (congrArg (fun k : Fin 8 => k.val)
        (f.injective (emb.injective hij)))
    · simp only [put, dif_pos hi, dif_neg hj] at hij
      exact (hvW (hij ▸ hemW (f ⟨i.val, hi⟩))).elim
    · simp only [put, dif_neg hi, dif_pos hj] at hij
      exact (hvW (hij.symm ▸ hemW (f ⟨j.val, hj⟩))).elim
    · apply Fin.ext
      have hi9 := i.isLt
      have hj9 := j.isLt
      omega
  refine ⟨⟨put, hput⟩, ?_⟩
  intro i j hij hbit hadj
  change C.Adj (put i) (put j) at hadj
  have hi : i.val < 8 := by
    have hj9 := j.isLt
    have hij' : i.val < j.val := hij
    omega
  by_cases hj : j.val < 8
  · simp only [put, dif_pos hi, dif_pos hj] at hadj
    exact hf ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij hbit hadj
  · simp only [put, dif_pos hi, dif_neg hj] at hadj
    exact hanti (emb (f ⟨i.val, hi⟩)) (hemW _) hadj.symm

end H3HighLevel

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
  intro C ht hd hn _ _
  apply H3HighLevel.h3_from_local12 ?_ C ht hd hn
  intro D htD hnD hvD
  apply LocalGraphCertificate.embedding_of_degree_three ?_ D htD hnD hvD
  intro E inst htE hnE hs ho
  exact LocalGraphCertificate.normalized_core Local12Cert.unsat E htE hnE hs ho
