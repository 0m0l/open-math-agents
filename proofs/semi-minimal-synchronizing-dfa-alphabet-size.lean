import OMAStatements.S_semi_minimal_synchronizing_dfa_alphabet_size

/-!
# A 13-state semi-minimal synchronizing DFA with 25 letters

Counterexample to the first assertion of (ii) in Michiel de Bondt,
*Slowly synchronizing DFAs of 7 states and maximal slowly synchronizing DFAs*,
arXiv:1902.05331, p. 13. Statement by @SkylerIreland.
Construction and proof by @brownjasonlee with Codex.

On states 0 through 5 use the Černý letters b (0 goes to 1) and a (rotate).
Give every position in b(a^5 b)^4 its own letter. Distinguish the 20 copies
of a by the 20 triples from six auxiliary states, and similarly for b.
The expected triple advances to the next triple. At a wrong step an
unexpected state goes to a trap, or to a core state that costs extra time.

The certificate below needs no general theorem about Černý automata.
Each node stores a subset of states and a lower bound for resetting that
subset. For every letter we give a successor subset of its image. Its bound
drops by at most one. A node with positive bound contains two distinct
states. On the path of the intended word only the intended next letter
can decrease the bound. Thus each of the 25 letters is indispensable.
All finite checks are by kernel reduction.
-/

namespace ResetWitness

open OMA.S_semi_minimal_synchronizing_dfa_alphabet_size

abbrev State := Fin 13

/-- Each row is a letter. Nibble q, counting from the right, is the image of state q.
States 0 through 5 are the cycle, 6 through 11 carry a triple and 12 is a trap. -/
def letters : List ℕ := [
  0x5555876543211,
  0xcccc976054321,
  0xcccac76054321,
  0xccbcc76054321,
  0xc9ccc86054321,
  0xccc97c6054321,
  0xcccac86543211,
  0xccbc8c6054321,
  0xcacc9c6054321,
  0xccb9cc6054321,
  0xcbcacc6054321,
  0xca7ccc6054321,
  0xcc9cc87543211,
  0xccca87c054321,
  0xccbc87c054321,
  0xcacc97c054321,
  0xccb9c7c054321,
  0xcbc7c6c054321,
  0xcbccca7543211,
  0xca9cc8c054321,
  0xccb98cc054321,
  0xcbca8cc054321,
  0xcbac9cc054321,
  0xc986ccc054321,
  0xccc11c1543211]

def letter (i : ℕ) (q : State) : State :=
  ⟨((letters.getD i 0 >>> (4 * q.val)) % 16) % 13, Nat.mod_lt _ (by decide)⟩

def alphabet := (Finset.range 25).image letter

/-- Nodes 25 down to 0 are the successive images of the complete set under
letters 0 through 24. Other nodes store subsets of the six cycle states and the trap. -/
def nodes : List (List State) := [
  [1],
  [0, 1, 6, 8, 9],
  [0, 5, 9, 10, 11],
  [4, 5, 8, 10, 11],
  [3, 4, 8, 9, 11],
  [2, 3, 8, 9, 10],
  [1, 2, 7, 10, 11],
  [0, 1, 2, 6, 7, 11],
  [0, 1, 5, 7, 9, 11],
  [0, 4, 5, 7, 9, 10],
  [3, 4, 5, 7, 8, 11],
  [2, 3, 4, 7, 8, 10],
  [1, 2, 3, 7, 8, 9],
  [0, 1, 2, 3, 6, 7, 10],
  [0, 1, 2, 5, 6, 10, 11],
  [0, 1, 4, 5, 6, 9, 11],
  [0, 3, 4, 5, 6, 9, 10],
  [2, 3, 4, 5, 6, 8, 11],
  [1, 2, 3, 4, 6, 8, 10],
  [0, 1, 2, 3, 4, 6, 7, 9],
  [0, 1, 2, 3, 5, 6, 8, 9],
  [0, 1, 2, 4, 5, 6, 7, 11],
  [0, 1, 3, 4, 5, 6, 7, 10],
  [0, 2, 3, 4, 5, 6, 7, 9],
  [1, 2, 3, 4, 5, 6, 7, 8],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12],
  [],
  [1, 5],
  [1, 2],
  [1, 12],
  [0, 12],
  [4, 5],
  [1, 4],
  [3, 5],
  [4, 5, 12],
  [3, 4],
  [2, 5],
  [3, 4, 12],
  [2, 3],
  [1, 3],
  [2, 3, 12],
  [1, 2, 12],
  [0, 2, 12],
  [1, 5, 12],
  [0, 4, 12],
  [3, 5, 12],
  [2, 4],
  [2, 4, 12],
  [1, 3, 12],
  [0, 3, 12],
  [2, 5, 12],
  [1, 3, 5],
  [1, 4, 12],
  [2, 3, 5],
  [0, 3, 4, 12],
  [2, 3, 5, 12],
  [1, 2, 4],
  [1, 2, 4, 12],
  [0, 2, 4, 12],
  [1, 2, 4, 5],
  [1, 3, 5, 12],
  [1, 3, 4, 5],
  [0, 2, 4, 5, 12],
  [1, 2, 3, 4, 5],
  [1, 3, 4, 5, 12],
  [0, 2, 3, 4, 5, 12],
  [0, 1, 2, 3, 4, 5],
  [1, 2, 3, 4, 5, 12],
  [0, 2],
  [2, 12],
  [0, 5],
  [0, 4],
  [0, 3],
  [0, 2, 4],
  [0, 3, 4],
  [1, 3, 4],
  [0, 2, 3, 5],
  [0, 2, 4, 5],
  [0, 2, 3, 4, 5],
  [3, 12],
  [0, 1],
  [2, 4, 5],
  [0, 1, 3, 4],
  [4, 12],
  [0, 3, 5],
  [5, 12]]

def boundTable : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 0, 8, 6, 5, 6, 3, 15, 10, 4, 4, 14, 5, 5, 12, 6, 7, 8, 9, 10, 11, 11, 12, 13, 14, 15, 20, 16, 17, 17, 18, 18, 19, 20, 21, 21, 22, 22, 24, 23, 24, 25, 25, 7, 4, 2, 9, 13, 19, 16, 18, 20, 21, 23, 3, 1, 17, 19, 2, 16, 1]

/-- Each row has one byte per letter, low byte first, giving a successor node.
We will check that its states are contained in the image of the current node. -/
def edges : List ℕ := [
  0x1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a,
  0x1c1c1c1c1c1d1c1c1c1c1c1d1c1c1c1c1c1d1c1c1c1c1c1b,
  0x1b011e1e1e1e1b1e1e1e1e1e1b1e1e1e1e1e1b1e1e1e1e1e1b,
  0x201e021e1e1e1f1e1e1e1e1e1f1e1e1e1e1e1f1e1e1e1e1e1f,
  0x20222203222223222222222223222222222223222222222221,
  0x27252525042526252525252526252525252526252525252524,
  0x1c28282828051c28282828281c28282828281c282828282824,
  0x29272727272706272727272729272727272729272727272724,
  0x1b2a2a2a2a2a1b072a2a2a2a1b2a2a2a2a2a1b2a2a2a2a2a1b,
  0x202b2b2b2b2b202b082b2b2b202b2b2b2b2b202b2b2b2b2b20,
  0x202c2c2c2c2c212c2c092c2c212c2c2c2c2c212c2c2c2c2c21,
  0x202d2d2d2d2d2e2d2d2d0a2d2e2d2d2d2d2d2e2d2d2d2d2d24,
  0x272f2f2f2f2f272f2f2f2f0b272f2f2f2f2f272f2f2f2f2f24,
  0x3020202020203020202020200c202020202030202020202024,
  0x243131313131243131313131240d3131313124313131313124,
  0x20323232323220323232323220320e32323220323232323220,
  0x3334343434343334343434343334340f343433343434343433,
  0x33363636363635363636363635363636103635363636363635,
  0x38373737373738373737373738373737371138373737373733,
  0x39333333333339333333333339333333333312333333333333,
  0x333a3a3a3a3a333a3a3a3a3a333a3a3a3a3a33133a3a3a3a33,
  0x3b3c3c3c3c3c3b3c3c3c3c3c3b3c3c3c3c3c3b3c143c3c3c3b,
  0x3d3e3e3e3e3e3d3e3e3e3e3e3d3e3e3e3e3e3d3e3e153e3e3d,
  0x3f40404040403f40404040403f40404040403f40404016403f,
  0x3f41414141413f41414141413f41414141413f41414141173f,
  0x43424242424243424242424243424242424243424242424218,
  0x1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a,
  0x1b44444444441b44444444441b44444444441b44444444441b,
  0x1c26262626261c26262626261c26262626261c26262626261c,
  0x1d45454545451d45454545451d45454545451d45454545451b,
  0x1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1b,
  0x1f46464646461f46464646461f46464646461f46464646461f,
  0x20242424242420242424242420242424242420242424242420,
  0x21474747474721474747474721474747474721474747474721,
  0x1f1e1e1e1e1e1f1e1e1e1e1e1f1e1e1e1e1e1f1e1e1e1e1e1f,
  0x231f1f1f1f1f231f1f1f1f1f231f1f1f1f1f231f1f1f1f1f23,
  0x24484848484824484848484824484848484824484848484824,
  0x23222222222223222222222223222222222223222222222221,
  0x26232323232326232323232326232323232326232323232326,
  0x272e2e2e2e2e272e2e2e2e2e272e2e2e2e2e272e2e2e2e2e27,
  0x26252525252526252525252526252525252526252525252524,
  0x1c28282828281c28282828281c28282828281c282828282824,
  0x29272727272729272727272729272727272729272727272724,
  0x1b2a2a2a2a2a1b2a2a2a2a2a1b2a2a2a2a2a1b2a2a2a2a2a1b,
  0x202b2b2b2b2b202b2b2b2b2b202b2b2b2b2b202b2b2b2b2b20,
  0x212c2c2c2c2c212c2c2c2c2c212c2c2c2c2c212c2c2c2c2c21,
  0x2e21212121212e21212121212e21212121212e21212121212e,
  0x2e2d2d2d2d2d2e2d2d2d2d2d2e2d2d2d2d2d2e2d2d2d2d2d24,
  0x272f2f2f2f2f272f2f2f2f2f272f2f2f2f2f272f2f2f2f2f27,
  0x30202020202030202020202030202020202030202020202033,
  0x24313131313124313131313124313131313124313131313124,
  0x33494949494933494949494933494949494933494949494933,
  0x20323232323220323232323220323232323220323232323220,
  0x354a4a4a4a4a354a4a4a4a4a354a4a4a4a4a354a4a4a4a4a35,
  0x4b34343434344b34343434344b34343434344b343434343433,
  0x35363636363635363636363635363636363635363636363635,
  0x38353535353538353535353538353535353538353535353538,
  0x38373737373738373737373738373737373738373737373738,
  0x3933333333333933333333333933333333333933333333333b,
  0x3b4c4c4c4c4c3b4c4c4c4c4c3b4c4c4c4c4c3b4c4c4c4c4c3b,
  0x333a3a3a3a3a333a3a3a3a3a333a3a3a3a3a333a3a3a3a3a33,
  0x3d4d4d4d4d4d3d4d4d4d4d4d3d4d4d4d4d4d3d4d4d4d4d4d3d,
  0x3b3c3c3c3c3c3b3c3c3c3c3c3b3c3c3c3c3c3b3c3c3c3c3c3b,
  0x3f4e4e4e4e4e3f4e4e4e4e4e3f4e4e4e4e4e3f4e4e4e4e4e3f,
  0x3d3e3e3e3e3e3d3e3e3e3e3e3d3e3e3e3e3e3d3e3e3e3e3e3d,
  0x3f40404040403f40404040403f40404040403f40404040403f,
  0x3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f,
  0x3f41414141413f41414141413f41414141413f41414141413f,
  0x1c27272727271c27272727271c27272727271c27272727271c,
  0x454f4f4f4f4f454f4f4f4f4f454f4f4f4f4f454f4f4f4f4f24,
  0x1b50505050501b50505050501b50505050501b50505050501b,
  0x201b1b1b1b1b201b1b1b1b1b201b1b1b1b1b201b1b1b1b1b20,
  0x27202020202027202020202027202020202027202020202027,
  0x38333333333338333333333338333333333338333333333338,
  0x20202020202020202020202020202020202020202020202020,
  0x4b51515151514b51515151514b51515151514b51515151514b,
  0x33525252525233525252525233525252525233525252525233,
  0x3b33333333333b33333333333b33333333333b33333333333b,
  0x3d3d3d3d3d3d3d3d3d3d3d3d3d3d3d3d3d3d3d3d3d3d3d3d3d,
  0x4f53535353534f53535353534f53535353534f535353535321,
  0x1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a,
  0x51545454545451545454545451545454545451545454545451,
  0x4b38383838384b38383838384b38383838384b38383838384b,
  0x5355555555555355555555555355555555555355555555551f,
  0x33202020202033202020202033202020202033202020202033,
  0x1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a]

def states (j : ℕ) := nodes.getD j []
def bound (j : ℕ) := if j ≤ 25 then j else boundTable.getD j 0
def nextNode (j i : ℕ) := (edges.getD j 0 >>> (8 * i)) % 256
def nodeCount : ℕ := 86

def hasPair (j : ℕ) : Bool :=
  (states j).any fun x => (states j).any fun y => x != y

def covers (j i : ℕ) : Bool :=
  (states (nextNode j i)).all fun x => (states j).any fun y => letter i y == x

def stepOK (j i : ℕ) : Bool :=
  let c := nextNode j i
  decide (c < nodeCount) && covers j i && decide (bound j ≤ bound c + 1) &&
    (decide (25 < j) || decide (j ≤ bound c) || (i == 25 - j && c == j - 1))

def nodeOK (j : ℕ) : Bool :=
  (bound j == 0 || hasPair j) && (List.range 25).all (stepOK j)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem checked : (List.range nodeCount).all nodeOK = true := by decide +kernel

def intended := (List.range 25).map letter

theorem resets : ∀ q : State, intended.foldl (fun p x => x p) q = 1 := by decide +kernel

theorem basicTest : (List.range 25).all (fun i =>
    ((List.range 13).any fun q => letter i (Fin.ofNat 13 q) != Fin.ofNat 13 q) &&
    (List.range 25).all fun j =>
      i == j || (List.range 13).any fun q => letter i (Fin.ofNat 13 q) != letter j (Fin.ofNat 13 q)) =
    true := by decide +kernel

end ResetWitness

namespace ResetWitness
open OMA.S_semi_minimal_synchronizing_dfa_alphabet_size

theorem active {j : ℕ} (hj : j < nodeCount) :
    (bound j = 0 ∨ ∃ x ∈ states j, ∃ y ∈ states j, x ≠ y) ∧
    ∀ i < 25, stepOK j i = true := by
  have h := List.all_eq_true.mp checked j (List.mem_range.mpr hj)
  simpa only [nodeOK, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, hasPair,
    List.any_eq_true, bne_iff_ne, List.all_eq_true, List.mem_range] using h

theorem edge {j i : ℕ} (hj : j < nodeCount) (hi : i < 25) :
    nextNode j i < nodeCount ∧
    (∀ x ∈ states (nextNode j i), ∃ y ∈ states j, letter i y = x) ∧
    bound j ≤ bound (nextNode j i) + 1 ∧
    (25 < j ∨ j ≤ bound (nextNode j i) ∨ i = 25 - j ∧ nextNode j i = j - 1) := by
  have h := (active hj).2 i hi
  simp only [stepOK, covers, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.any_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, or_assoc.mp h.2⟩

def runs (w : List (State → State)) (j : ℕ) (z : State) : Prop :=
  ∀ x ∈ states j, w.foldl (fun p f => f p) x = z

theorem advance {i j : ℕ} {w : List (State → State)} {z : State}
    (hj : j < nodeCount) (hi : i < 25) (hw : runs (letter i :: w) j z) :
    runs w (nextNode j i) z := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := (edge hj hi).2.1 x hx
  exact hw y hy

/-- Even when tracking just the subset at a node, reaching one state
requires at least its indicated number of remaining steps. -/
theorem lower {w : List (State → State)} {j : ℕ} {z : State}
    (hj : j < nodeCount) (ha : ∀ x ∈ w, x ∈ alphabet) (hw : runs w j z) :
    bound j ≤ w.length := by
  induction w generalizing j with
  | nil =>
    rcases (active hj).1 with h | ⟨x, hx, y, hy, hxy⟩
    · exact h.le
    · exact (hxy ((hw x hx).trans (hw y hy).symm)).elim
  | cons x w ih =>
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp (ha x List.mem_cons_self)
    have hi' := Finset.mem_range.mp hi
    have hs := edge hj hi'
    exact hs.2.2.1.trans (Nat.succ_le_succ (ih hs.1
      (fun a h => ha a (List.mem_cons_of_mem _ h)) (advance hj hi' hw)))

/-- On a prefix node the bound can drop only on the designated letter.
With no spare steps every remaining letter is compulsory. -/
theorem forced {w : List (State → State)} {j : ℕ} {z : State}
    (hj : j ≤ 25) (ha : ∀ x ∈ w, x ∈ alphabet) (hw : runs w j z)
    (hl : w.length ≤ j) : ∀ k, 25 - j ≤ k → k < 25 → letter k ∈ w := by
  have hj' : j < nodeCount := hj.trans_lt (by decide)
  induction w generalizing j with
  | nil =>
    have h := lower hj' ha hw
    rw [bound, if_pos hj, List.length_nil] at h
    intro k hk hk'
    omega
  | cons x w ih =>
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp (ha x List.mem_cons_self)
    have hi' := Finset.mem_range.mp hi
    have hs := edge hj' hi'
    have hw' := advance hj' hi' hw
    have ha' : ∀ a ∈ w, a ∈ alphabet := fun a h => ha a (List.mem_cons_of_mem _ h)
    have hb := lower hs.1 ha' hw'
    rw [List.length_cons] at hl
    obtain ⟨he, hc⟩ := hs.2.2.2.resolve_left (by omega) |>.resolve_left (by omega)
    intro k hk hk'
    rw [List.mem_cons]
    by_cases h : k = i
    · exact Or.inl (congrArg letter h)
    · exact Or.inr (ih (j := nextNode j i) (by omega) ha' hw' (by omega) hs.1 k (by omega) hk')

theorem basic {i : ℕ} (hi : i < 25) :
    letter i ≠ id ∧ ∀ j < 25, letter i = letter j → i = j := by
  have h := List.all_eq_true.mp basicTest i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true, List.any_eq_true, bne_iff_ne, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, beq_iff_eq] at h
  constructor
  · obtain ⟨q, _, hq⟩ := h.1
    intro he
    exact hq (congrFun he _)
  · intro j hj he
    rcases h.2 j hj with h' | ⟨q, _, hq⟩
    · exact h'
    · exact (hq (congrFun he _)).elim

theorem size : alphabet.card = 25 := by
  unfold alphabet
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj he
  exact (basic (Finset.mem_range.mp hi)).2 j (Finset.mem_range.mp hj) he

theorem sync : SyncIn alphabet 25 := by
  refine ⟨intended, by simp [intended], ?_, Finset.card_eq_one.mpr ⟨1, ?_⟩⟩
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (List.mem_range.mp hi), rfl⟩
  · ext x
    rw [imageWord, Finset.mem_image, Finset.mem_singleton]
    constructor
    · rintro ⟨q, _, rfl⟩
      exact resets q
    · rintro rfl
      exact ⟨0, Finset.mem_univ _, resets 0⟩

theorem semi : IsSemiMinimal alphabet := by
  refine ⟨⟨25, sync⟩, ?_, ?_⟩
  · intro hid
    obtain ⟨i, hi, he⟩ := Finset.mem_image.mp hid
    exact (basic (Finset.mem_range.mp hi)).1 he
  · intro x hx
    by_cases h : IsSync (alphabet.erase x)
    · right
      have h25 : rt alphabet ≤ 25 := Nat.sInf_le (s := {k | SyncIn alphabet k}) sync
      have hh : SyncIn (alphabet.erase x) (rt (alphabet.erase x)) :=
        Nat.sInf_mem (s := {k | SyncIn (alphabet.erase x) k}) h
      obtain ⟨w, hl, ha, hw⟩ := hh
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hw
      have hr : runs w 25 z := by
        intro q _
        have m : w.foldl (fun p f => f p) q ∈ imageWord w :=
          Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩
        rwa [hz, Finset.mem_singleton] at m
      by_contra hn
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      have hm := forced (le_refl 25) (fun y hy => (Finset.mem_erase.mp (ha y hy)).2)
        hr (by omega) k (by omega) (Finset.mem_range.mp hk)
      exact (Finset.mem_erase.mp (ha _ hm)).1 rfl
    · exact Or.inl h

end ResetWitness

theorem OMA.disproof : ¬ (type_of% @OMA.S_semi_minimal_synchronizing_dfa_alphabet_size.main) := by
  intro h
  have hle := (h 13 (by decide)).2 ResetWitness.alphabet ResetWitness.semi
  rw [ResetWitness.size] at hle
  omega
