import OMAStatements.S_aist_cap_set_dimension_8

namespace CapTrieEight

open OMA.S_aist_cap_set_dimension_8

private inductive Trit where
  | a | b | c
  deriving DecidableEq, BEq, Inhabited

def tritNum : Trit → ℕ
  | .a => 0
  | .b => 1
  | .c => 2

def value (d : Trit) : ZMod 3 := tritNum d

def third : Trit → Trit → Trit
  | .a, .a => .a
  | .b, .b => .b
  | .c, .c => .c
  | .a, .b | .b, .a => .c
  | .a, .c | .c, .a => .b
  | .b, .c | .c, .b => .a

theorem value_inj : Function.Injective value := by
  intro d e h
  cases d <;> cases e <;> revert h <;> decide

theorem third_eq (d e f : Trit) (h : value d + value e + value f = 0) :
    f = third d e := by
  cases d <;> cases e <;> cases f <;> revert h <;> decide

def peek (w : List Trit) (i : ℕ) : Trit := w[i]?.getD .a

def decode (w : List Trit) (i : Fin 8) : ZMod 3 := value (peek w i.val)

theorem decode_inj {p q : List Trit} (hp : p.length = 8) (hq : q.length = 8)
    (h : decode p = decode q) : p = q := by
  apply List.ext_getElem (hp.trans hq.symm)
  intro i hi hj
  have h8 : i < 8 := by omega
  have he : value (peek p i) = value (peek q i) := congrFun h ⟨i, h8⟩
  simpa [peek, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] using value_inj he

private inductive Trie where
  | empty | leaf | branch (a b c : Trie)

def Trie.child (u : Trie) (d : Trit) : Trie :=
  match u, d with
  | .branch a _ _, .a => a
  | .branch _ b _, .b => b
  | .branch _ _ c, .c => c
  | .empty, _ | .leaf, _ => .empty

def Trie.done : Trie → Bool
  | .leaf => true
  | .empty | .branch .. => false

def Trie.isEmpty : Trie → Bool
  | .empty => true
  | .leaf | .branch .. => false

def stored (u : Trie) : List Trit → Bool
  | [] => u.done
  | d :: ds => stored (u.child d) ds

theorem empty_not_stored (w : List Trit) : stored .empty w = false := by
  induction w with
  | nil => rfl
  | cons d ds ih => cases d <;> exact ih

theorem not_empty_of_stored {u : Trie} {w : List Trit} (h : stored u w = true) :
    u.isEmpty = false := by
  cases u <;> try rfl
  rw [empty_not_stored] at h
  contradiction

def reject : List Trit → Trie → Trie → Bool → Bool
  | [], u, v, off => !(u.done && v.done && off)
  | d :: ds, u, v, off =>
    if u.isEmpty || v.isEmpty then true else
      reject ds (u.child .a) (v.child (third d .a)) (off || !(d == .a)) &&
      reject ds (u.child .b) (v.child (third d .b)) (off || !(d == .b)) &&
      reject ds (u.child .c) (v.child (third d .c)) (off || !(d == .c))

private inductive ZeroSum : List Trit → List Trit → List Trit → Prop where
  | nil : ZeroSum [] [] []
  | cons (d e : Trit) {ps qs rs : List Trit} : ZeroSum ps qs rs →
    ZeroSum (d :: ps) (e :: qs) (third d e :: rs)

theorem zero_of_coords (p q r : List Trit)
    (hq : q.length = p.length) (hr : r.length = p.length)
    (h : ∀ i, i < p.length → value (peek p i) + value (peek q i) + value (peek r i) = 0) :
    ZeroSum p q r := by
  induction p generalizing q r with
  | nil =>
    have hq' : q = [] := List.length_eq_zero_iff.mp hq
    have hr' : r = [] := List.length_eq_zero_iff.mp hr
    subst q r
    exact .nil
  | cons d ps ih =>
    cases q with
    | nil => simp at hq
    | cons e qs =>
      cases r with
      | nil => simp at hr
      | cons f rs =>
        have he := third_eq d e f (h 0 (by simp))
        subst f
        apply ZeroSum.cons
        apply ih qs rs (by simpa using hq) (by simpa using hr)
        intro i hi
        exact h (i + 1) (by simpa using hi)

theorem reject_sound {p q r : List Trit} (h : ZeroSum p q r) (u v : Trie) (off : Bool)
    (hq : stored u q = true) (hr : stored v r = true) (hk : reject p u v off = true) :
    off = false ∧ p = q := by
  induction h generalizing u v off with
  | nil =>
    change u.done = true at hq
    change v.done = true at hr
    have : !off = true := by simpa [reject, hq, hr] using hk
    exact ⟨by simpa using this, rfl⟩
  | @cons d e ps qs rs hz ih =>
    have hu := not_empty_of_stored hq
    have hv := not_empty_of_stored hr
    change stored (u.child e) qs = true at hq
    change stored (v.child (third d e)) rs = true at hr
    simp only [reject, hu, hv, Bool.or_self, Bool.false_eq_true, if_false, Bool.and_eq_true] at hk
    have he : reject ps (u.child e) (v.child (third d e)) (off || !(d == e)) = true := by
      cases e
      · exact hk.1.1
      · exact hk.1.2
      · exact hk.2
    obtain ⟨hoff, hsame⟩ := ih _ _ _ hq hr he
    have htail : off = false ∧ d = e := by
      cases d <;> cases e <;> cases off <;> revert hoff <;> decide
    exact ⟨htail.1, congrArg₂ List.cons htail.2 hsame⟩

def key : List Trit → ℕ
  | [] => 0
  | d :: ds => tritNum d + 3 * key ds

-- Witness digit vectors from Romera-Paredes et al., FunSearch (Nature, 2023),
-- cap_set/n8_size512.txt. The trie shares equal suffix subtrees.
def node0 : Trie := .branch .empty .leaf .leaf
def node1 : Trie := .branch .empty .empty node0
def node2 : Trie := .branch .leaf .empty .empty
def node3 : Trie := .branch node0 .empty node2
def node4 : Trie := .branch node1 node3 node3
def node5 : Trie := .branch .empty node4 node4
def node6 : Trie := .branch .empty node1 node1
def node7 : Trie := .branch node3 .empty .empty
def node8 : Trie := .branch node6 node7 node7
def node9 : Trie := .branch node5 node8 node8
def node10 : Trie := .branch .empty node0 .empty
def node11 : Trie := .branch node0 node2 .empty
def node12 : Trie := .branch node10 node11 node11
def node13 : Trie := .branch .empty node12 node12
def node14 : Trie := .branch .empty node10 node10
def node15 : Trie := .branch node11 .empty .empty
def node16 : Trie := .branch node14 node15 node15
def node17 : Trie := .branch node13 node16 node16
def node18 : Trie := .branch .empty node9 node17
def node19 : Trie := .branch .empty .empty .leaf
def node20 : Trie := .branch .empty node19 node19
def node21 : Trie := .branch node19 node2 node2
def node22 : Trie := .branch node20 node21 node21
def node23 : Trie := .branch .empty node22 node22
def node24 : Trie := .branch .empty node20 node20
def node25 : Trie := .branch node21 .empty .empty
def node26 : Trie := .branch node24 node25 node25
def node27 : Trie := .branch node23 node26 node26
def node28 : Trie := .branch node19 .empty node2
def node29 : Trie := .branch node28 .empty .empty
def node30 : Trie := .branch .empty node29 node29
def node31 : Trie := .branch .empty node28 node28
def node32 : Trie := .branch node31 .empty .empty
def node33 : Trie := .branch node30 node32 node32
def node34 : Trie := .branch node19 node2 .empty
def node35 : Trie := .branch node34 .empty .empty
def node36 : Trie := .branch .empty node35 node35
def node37 : Trie := .branch .empty node34 node34
def node38 : Trie := .branch node37 .empty .empty
def node39 : Trie := .branch node36 node38 node38
def node40 : Trie := .branch node27 node33 node39
def node41 : Trie := .branch .empty .leaf .empty
def node42 : Trie := .branch .empty node41 node41
def node43 : Trie := .branch node41 node2 node2
def node44 : Trie := .branch node42 node43 node43
def node45 : Trie := .branch .empty node44 node44
def node46 : Trie := .branch .empty node42 node42
def node47 : Trie := .branch node43 .empty .empty
def node48 : Trie := .branch node46 node47 node47
def node49 : Trie := .branch node45 node48 node48
def node50 : Trie := .branch node41 .empty node2
def node51 : Trie := .branch node50 .empty .empty
def node52 : Trie := .branch .empty node51 node51
def node53 : Trie := .branch .empty node50 node50
def node54 : Trie := .branch node53 .empty .empty
def node55 : Trie := .branch node52 node54 node54
def node56 : Trie := .branch node41 node2 .empty
def node57 : Trie := .branch node56 .empty .empty
def node58 : Trie := .branch .empty node57 node57
def node59 : Trie := .branch .empty node56 node56
def node60 : Trie := .branch node59 .empty .empty
def node61 : Trie := .branch node58 node60 node60
def node62 : Trie := .branch node49 node55 node61
def node63 : Trie := .branch node18 node40 node62
def node64 : Trie := .branch .empty node0 node0
def node65 : Trie := .branch .empty node64 node64
def node66 : Trie := .branch node65 .empty .empty
def node67 : Trie := .branch node64 .empty .empty
def node68 : Trie := .branch node0 node2 node2
def node69 : Trie := .branch .empty .empty node68
def node70 : Trie := .branch node67 node69 node69
def node71 : Trie := .branch .empty node68 .empty
def node72 : Trie := .branch node67 node71 node71
def node73 : Trie := .branch node66 node70 node72
def node74 : Trie := .branch .empty .empty node2
def node75 : Trie := .branch node1 node74 node74
def node76 : Trie := .branch node75 .empty .empty
def node77 : Trie := .branch node74 .empty .empty
def node78 : Trie := .branch node2 .empty .empty
def node79 : Trie := .branch .empty .empty node78
def node80 : Trie := .branch node77 node79 node79
def node81 : Trie := .branch .empty node78 .empty
def node82 : Trie := .branch node77 node81 node81
def node83 : Trie := .branch node76 node80 node82
def node84 : Trie := .branch .empty node2 .empty
def node85 : Trie := .branch node10 node84 node84
def node86 : Trie := .branch node85 .empty .empty
def node87 : Trie := .branch node84 .empty .empty
def node88 : Trie := .branch node87 node79 node79
def node89 : Trie := .branch node87 node81 node81
def node90 : Trie := .branch node86 node88 node89
def node91 : Trie := .branch node73 node83 node90
def node92 : Trie := .branch node19 .empty .empty
def node93 : Trie := .branch node20 node92 node92
def node94 : Trie := .branch node93 .empty .empty
def node95 : Trie := .branch node92 .empty .empty
def node96 : Trie := .branch node95 node79 node79
def node97 : Trie := .branch node95 node81 node81
def node98 : Trie := .branch node94 node96 node97
def node99 : Trie := .branch node28 node78 node78
def node100 : Trie := .branch node99 .empty .empty
def node101 : Trie := .branch node78 .empty .empty
def node102 : Trie := .branch .empty node0 node41
def node103 : Trie := .branch .empty node41 .empty
def node104 : Trie := .branch .empty node102 node103
def node105 : Trie := .branch node101 node104 node104
def node106 : Trie := .branch .empty node103 node102
def node107 : Trie := .branch node101 node106 node106
def node108 : Trie := .branch node100 node105 node107
def node109 : Trie := .branch node34 node78 node78
def node110 : Trie := .branch node109 .empty .empty
def node111 : Trie := .branch .empty node41 node0
def node112 : Trie := .branch .empty .empty node41
def node113 : Trie := .branch .empty node111 node112
def node114 : Trie := .branch node101 node113 node113
def node115 : Trie := .branch .empty node112 node111
def node116 : Trie := .branch node101 node115 node115
def node117 : Trie := .branch node110 node114 node116
def node118 : Trie := .branch node98 node108 node117
def node119 : Trie := .branch node41 .empty .empty
def node120 : Trie := .branch node42 node119 node119
def node121 : Trie := .branch node120 .empty .empty
def node122 : Trie := .branch node119 .empty .empty
def node123 : Trie := .branch node122 node79 node79
def node124 : Trie := .branch node122 node81 node81
def node125 : Trie := .branch node121 node123 node124
def node126 : Trie := .branch node50 node78 node78
def node127 : Trie := .branch node126 .empty .empty
def node128 : Trie := .branch .empty node0 node19
def node129 : Trie := .branch .empty node19 .empty
def node130 : Trie := .branch .empty node128 node129
def node131 : Trie := .branch node101 node130 node130
def node132 : Trie := .branch .empty node129 node128
def node133 : Trie := .branch node101 node132 node132
def node134 : Trie := .branch node127 node131 node133
def node135 : Trie := .branch node56 node78 node78
def node136 : Trie := .branch node135 .empty .empty
def node137 : Trie := .branch .empty node19 node0
def node138 : Trie := .branch .empty .empty node19
def node139 : Trie := .branch .empty node137 node138
def node140 : Trie := .branch node101 node139 node139
def node141 : Trie := .branch .empty node138 node137
def node142 : Trie := .branch node101 node141 node141
def node143 : Trie := .branch node136 node140 node142
def node144 : Trie := .branch node125 node134 node143
def node145 : Trie := .branch node91 node118 node144
def node146 : Trie := .branch node63 node145 node145
def root : Trie := node146

def chunk0 : List (List Trit) := [[.b, .b, .b, .b, .a, .a, .a, .a], [.c, .b, .b, .b, .a, .a, .a, .a], [.b, .c, .b, .b, .a, .a, .a, .a], [.c, .c, .b, .b, .a, .a, .a, .a], [.b, .b, .c, .b, .a, .a, .a, .a], [.c, .b, .c, .b, .a, .a, .a, .a], [.b, .c, .c, .b, .a, .a, .a, .a], [.c, .c, .c, .b, .a, .a, .a, .a], [.b, .b, .b, .c, .a, .a, .a, .a], [.c, .b, .b, .c, .a, .a, .a, .a], [.b, .c, .b, .c, .a, .a, .a, .a], [.c, .c, .b, .c, .a, .a, .a, .a], [.b, .b, .c, .c, .a, .a, .a, .a], [.c, .b, .c, .c, .a, .a, .a, .a], [.b, .c, .c, .c, .a, .a, .a, .a], [.c, .c, .c, .c, .a, .a, .a, .a]]
def chunk1 : List (List Trit) := [[.b, .b, .b, .a, .a, .b, .a, .a], [.c, .b, .b, .a, .a, .b, .a, .a], [.b, .c, .b, .a, .a, .b, .a, .a], [.c, .c, .b, .a, .a, .b, .a, .a], [.b, .b, .c, .a, .a, .b, .a, .a], [.c, .b, .c, .a, .a, .b, .a, .a], [.b, .c, .c, .a, .a, .b, .a, .a], [.c, .c, .c, .a, .a, .b, .a, .a], [.b, .b, .a, .c, .b, .b, .a, .a], [.c, .b, .a, .c, .b, .b, .a, .a], [.b, .c, .a, .c, .b, .b, .a, .a], [.c, .c, .a, .c, .b, .b, .a, .a], [.b, .a, .b, .c, .b, .b, .a, .a], [.c, .a, .b, .c, .b, .b, .a, .a], [.b, .a, .c, .c, .b, .b, .a, .a], [.c, .a, .c, .c, .b, .b, .a, .a]]
def chunk2 : List (List Trit) := [[.b, .b, .a, .c, .c, .b, .a, .a], [.c, .b, .a, .c, .c, .b, .a, .a], [.b, .c, .a, .c, .c, .b, .a, .a], [.c, .c, .a, .c, .c, .b, .a, .a], [.b, .a, .b, .c, .c, .b, .a, .a], [.c, .a, .b, .c, .c, .b, .a, .a], [.b, .a, .c, .c, .c, .b, .a, .a], [.c, .a, .c, .c, .c, .b, .a, .a], [.b, .b, .b, .a, .a, .c, .a, .a], [.c, .b, .b, .a, .a, .c, .a, .a], [.b, .c, .b, .a, .a, .c, .a, .a], [.c, .c, .b, .a, .a, .c, .a, .a], [.b, .b, .c, .a, .a, .c, .a, .a], [.c, .b, .c, .a, .a, .c, .a, .a], [.b, .c, .c, .a, .a, .c, .a, .a], [.c, .c, .c, .a, .a, .c, .a, .a]]
def chunk3 : List (List Trit) := [[.b, .b, .a, .b, .b, .c, .a, .a], [.c, .b, .a, .b, .b, .c, .a, .a], [.b, .c, .a, .b, .b, .c, .a, .a], [.c, .c, .a, .b, .b, .c, .a, .a], [.b, .a, .b, .b, .b, .c, .a, .a], [.c, .a, .b, .b, .b, .c, .a, .a], [.b, .a, .c, .b, .b, .c, .a, .a], [.c, .a, .c, .b, .b, .c, .a, .a], [.b, .b, .a, .b, .c, .c, .a, .a], [.c, .b, .a, .b, .c, .c, .a, .a], [.b, .c, .a, .b, .c, .c, .a, .a], [.c, .c, .a, .b, .c, .c, .a, .a], [.b, .a, .b, .b, .c, .c, .a, .a], [.c, .a, .b, .b, .c, .c, .a, .a], [.b, .a, .c, .b, .c, .c, .a, .a], [.c, .a, .c, .b, .c, .c, .a, .a]]
def chunk4 : List (List Trit) := [[.b, .b, .c, .a, .a, .a, .b, .a], [.c, .b, .c, .a, .a, .a, .b, .a], [.b, .c, .c, .a, .a, .a, .b, .a], [.c, .c, .c, .a, .a, .a, .b, .a], [.b, .a, .c, .b, .a, .a, .b, .a], [.c, .a, .c, .b, .a, .a, .b, .a], [.b, .a, .c, .c, .a, .a, .b, .a], [.c, .a, .c, .c, .a, .a, .b, .a], [.a, .b, .c, .a, .b, .a, .b, .a], [.a, .c, .c, .a, .b, .a, .b, .a], [.a, .b, .a, .b, .b, .a, .b, .a], [.a, .c, .a, .b, .b, .a, .b, .a], [.a, .a, .c, .b, .b, .a, .b, .a], [.a, .b, .a, .c, .b, .a, .b, .a], [.a, .c, .a, .c, .b, .a, .b, .a], [.a, .a, .c, .c, .b, .a, .b, .a]]
def chunk5 : List (List Trit) := [[.a, .b, .c, .a, .c, .a, .b, .a], [.a, .c, .c, .a, .c, .a, .b, .a], [.a, .b, .a, .b, .c, .a, .b, .a], [.a, .c, .a, .b, .c, .a, .b, .a], [.a, .a, .c, .b, .c, .a, .b, .a], [.a, .b, .a, .c, .c, .a, .b, .a], [.a, .c, .a, .c, .c, .a, .b, .a], [.a, .a, .c, .c, .c, .a, .b, .a], [.b, .a, .c, .a, .a, .b, .b, .a], [.c, .a, .c, .a, .a, .b, .b, .a], [.a, .b, .c, .b, .a, .b, .b, .a], [.a, .c, .c, .b, .a, .b, .b, .a], [.a, .b, .c, .c, .a, .b, .b, .a], [.a, .c, .c, .c, .a, .b, .b, .a], [.a, .b, .a, .a, .b, .b, .b, .a], [.a, .c, .a, .a, .b, .b, .b, .a]]
def chunk6 : List (List Trit) := [[.a, .a, .c, .a, .b, .b, .b, .a], [.b, .a, .a, .c, .b, .b, .b, .a], [.c, .a, .a, .c, .b, .b, .b, .a], [.a, .b, .a, .a, .c, .b, .b, .a], [.a, .c, .a, .a, .c, .b, .b, .a], [.a, .a, .c, .a, .c, .b, .b, .a], [.b, .a, .a, .c, .c, .b, .b, .a], [.c, .a, .a, .c, .c, .b, .b, .a], [.b, .a, .c, .a, .a, .c, .b, .a], [.c, .a, .c, .a, .a, .c, .b, .a], [.a, .b, .c, .b, .a, .c, .b, .a], [.a, .c, .c, .b, .a, .c, .b, .a], [.a, .b, .c, .c, .a, .c, .b, .a], [.a, .c, .c, .c, .a, .c, .b, .a], [.a, .b, .a, .a, .b, .c, .b, .a], [.a, .c, .a, .a, .b, .c, .b, .a]]
def chunk7 : List (List Trit) := [[.a, .a, .c, .a, .b, .c, .b, .a], [.b, .a, .a, .b, .b, .c, .b, .a], [.c, .a, .a, .b, .b, .c, .b, .a], [.a, .b, .a, .a, .c, .c, .b, .a], [.a, .c, .a, .a, .c, .c, .b, .a], [.a, .a, .c, .a, .c, .c, .b, .a], [.b, .a, .a, .b, .c, .c, .b, .a], [.c, .a, .a, .b, .c, .c, .b, .a], [.b, .b, .b, .a, .a, .a, .c, .a], [.c, .b, .b, .a, .a, .a, .c, .a], [.b, .c, .b, .a, .a, .a, .c, .a], [.c, .c, .b, .a, .a, .a, .c, .a], [.b, .a, .b, .b, .a, .a, .c, .a], [.c, .a, .b, .b, .a, .a, .c, .a], [.b, .a, .b, .c, .a, .a, .c, .a], [.c, .a, .b, .c, .a, .a, .c, .a]]
def chunk8 : List (List Trit) := [[.a, .b, .b, .a, .b, .a, .c, .a], [.a, .c, .b, .a, .b, .a, .c, .a], [.a, .b, .a, .b, .b, .a, .c, .a], [.a, .c, .a, .b, .b, .a, .c, .a], [.a, .a, .b, .b, .b, .a, .c, .a], [.a, .b, .a, .c, .b, .a, .c, .a], [.a, .c, .a, .c, .b, .a, .c, .a], [.a, .a, .b, .c, .b, .a, .c, .a], [.a, .b, .b, .a, .c, .a, .c, .a], [.a, .c, .b, .a, .c, .a, .c, .a], [.a, .b, .a, .b, .c, .a, .c, .a], [.a, .c, .a, .b, .c, .a, .c, .a], [.a, .a, .b, .b, .c, .a, .c, .a], [.a, .b, .a, .c, .c, .a, .c, .a], [.a, .c, .a, .c, .c, .a, .c, .a], [.a, .a, .b, .c, .c, .a, .c, .a]]
def chunk9 : List (List Trit) := [[.b, .a, .b, .a, .a, .b, .c, .a], [.c, .a, .b, .a, .a, .b, .c, .a], [.a, .b, .b, .b, .a, .b, .c, .a], [.a, .c, .b, .b, .a, .b, .c, .a], [.a, .b, .b, .c, .a, .b, .c, .a], [.a, .c, .b, .c, .a, .b, .c, .a], [.a, .b, .a, .a, .b, .b, .c, .a], [.a, .c, .a, .a, .b, .b, .c, .a], [.a, .a, .b, .a, .b, .b, .c, .a], [.b, .a, .a, .c, .b, .b, .c, .a], [.c, .a, .a, .c, .b, .b, .c, .a], [.a, .b, .a, .a, .c, .b, .c, .a], [.a, .c, .a, .a, .c, .b, .c, .a], [.a, .a, .b, .a, .c, .b, .c, .a], [.b, .a, .a, .c, .c, .b, .c, .a], [.c, .a, .a, .c, .c, .b, .c, .a]]
def chunk10 : List (List Trit) := [[.b, .a, .b, .a, .a, .c, .c, .a], [.c, .a, .b, .a, .a, .c, .c, .a], [.a, .b, .b, .b, .a, .c, .c, .a], [.a, .c, .b, .b, .a, .c, .c, .a], [.a, .b, .b, .c, .a, .c, .c, .a], [.a, .c, .b, .c, .a, .c, .c, .a], [.a, .b, .a, .a, .b, .c, .c, .a], [.a, .c, .a, .a, .b, .c, .c, .a], [.a, .a, .b, .a, .b, .c, .c, .a], [.b, .a, .a, .b, .b, .c, .c, .a], [.c, .a, .a, .b, .b, .c, .c, .a], [.a, .b, .a, .a, .c, .c, .c, .a], [.a, .c, .a, .a, .c, .c, .c, .a], [.a, .a, .b, .a, .c, .c, .c, .a], [.b, .a, .a, .b, .c, .c, .c, .a], [.c, .a, .a, .b, .c, .c, .c, .a]]
def chunk11 : List (List Trit) := [[.b, .c, .b, .a, .a, .a, .a, .b], [.c, .c, .b, .a, .a, .a, .a, .b], [.b, .c, .c, .a, .a, .a, .a, .b], [.c, .c, .c, .a, .a, .a, .a, .b], [.b, .c, .a, .b, .a, .a, .a, .b], [.c, .c, .a, .b, .a, .a, .a, .b], [.b, .c, .a, .c, .a, .a, .a, .b], [.c, .c, .a, .c, .a, .a, .a, .b], [.a, .c, .b, .a, .b, .a, .a, .b], [.a, .c, .c, .a, .b, .a, .a, .b], [.a, .c, .a, .b, .b, .a, .a, .b], [.a, .a, .b, .b, .b, .a, .a, .b], [.a, .a, .c, .b, .b, .a, .a, .b], [.a, .c, .a, .c, .b, .a, .a, .b], [.a, .a, .b, .c, .b, .a, .a, .b], [.a, .a, .c, .c, .b, .a, .a, .b]]
def chunk12 : List (List Trit) := [[.a, .c, .b, .a, .c, .a, .a, .b], [.a, .c, .c, .a, .c, .a, .a, .b], [.a, .c, .a, .b, .c, .a, .a, .b], [.a, .a, .b, .b, .c, .a, .a, .b], [.a, .a, .c, .b, .c, .a, .a, .b], [.a, .c, .a, .c, .c, .a, .a, .b], [.a, .a, .b, .c, .c, .a, .a, .b], [.a, .a, .c, .c, .c, .a, .a, .b], [.b, .c, .a, .a, .a, .b, .a, .b], [.c, .c, .a, .a, .a, .b, .a, .b], [.a, .c, .b, .b, .a, .b, .a, .b], [.a, .c, .c, .b, .a, .b, .a, .b], [.a, .c, .b, .c, .a, .b, .a, .b], [.a, .c, .c, .c, .a, .b, .a, .b], [.a, .c, .a, .a, .b, .b, .a, .b], [.a, .a, .b, .a, .b, .b, .a, .b]]
def chunk13 : List (List Trit) := [[.a, .a, .c, .a, .b, .b, .a, .b], [.b, .a, .a, .c, .b, .b, .a, .b], [.c, .a, .a, .c, .b, .b, .a, .b], [.a, .c, .a, .a, .c, .b, .a, .b], [.a, .a, .b, .a, .c, .b, .a, .b], [.a, .a, .c, .a, .c, .b, .a, .b], [.b, .a, .a, .c, .c, .b, .a, .b], [.c, .a, .a, .c, .c, .b, .a, .b], [.b, .c, .a, .a, .a, .c, .a, .b], [.c, .c, .a, .a, .a, .c, .a, .b], [.a, .c, .b, .b, .a, .c, .a, .b], [.a, .c, .c, .b, .a, .c, .a, .b], [.a, .c, .b, .c, .a, .c, .a, .b], [.a, .c, .c, .c, .a, .c, .a, .b], [.a, .c, .a, .a, .b, .c, .a, .b], [.a, .a, .b, .a, .b, .c, .a, .b]]
def chunk14 : List (List Trit) := [[.a, .a, .c, .a, .b, .c, .a, .b], [.b, .a, .a, .b, .b, .c, .a, .b], [.c, .a, .a, .b, .b, .c, .a, .b], [.a, .c, .a, .a, .c, .c, .a, .b], [.a, .a, .b, .a, .c, .c, .a, .b], [.a, .a, .c, .a, .c, .c, .a, .b], [.b, .a, .a, .b, .c, .c, .a, .b], [.c, .a, .a, .b, .c, .c, .a, .b], [.b, .c, .a, .a, .a, .a, .b, .b], [.c, .c, .a, .a, .a, .a, .b, .b], [.b, .a, .c, .a, .a, .a, .b, .b], [.c, .a, .c, .a, .a, .a, .b, .b], [.b, .a, .a, .b, .a, .a, .b, .b], [.c, .a, .a, .b, .a, .a, .b, .b], [.b, .a, .a, .c, .a, .a, .b, .b], [.c, .a, .a, .c, .a, .a, .b, .b]]
def chunk15 : List (List Trit) := [[.a, .c, .a, .a, .b, .a, .b, .b], [.a, .a, .c, .a, .b, .a, .b, .b], [.a, .c, .a, .a, .c, .a, .b, .b], [.a, .a, .c, .a, .c, .a, .b, .b], [.b, .a, .a, .a, .a, .b, .b, .b], [.c, .a, .a, .a, .a, .b, .b, .b], [.a, .c, .a, .b, .a, .b, .b, .b], [.a, .a, .c, .b, .a, .b, .b, .b], [.a, .c, .a, .c, .a, .b, .b, .b], [.a, .a, .c, .c, .a, .b, .b, .b], [.b, .b, .b, .b, .b, .b, .b, .b], [.c, .b, .b, .b, .b, .b, .b, .b], [.b, .c, .b, .b, .b, .b, .b, .b], [.c, .c, .b, .b, .b, .b, .b, .b], [.b, .b, .c, .b, .b, .b, .b, .b], [.c, .b, .c, .b, .b, .b, .b, .b]]
def chunk16 : List (List Trit) := [[.b, .b, .b, .c, .b, .b, .b, .b], [.c, .b, .b, .c, .b, .b, .b, .b], [.b, .b, .b, .b, .c, .b, .b, .b], [.c, .b, .b, .b, .c, .b, .b, .b], [.b, .c, .b, .b, .c, .b, .b, .b], [.c, .c, .b, .b, .c, .b, .b, .b], [.b, .b, .c, .b, .c, .b, .b, .b], [.c, .b, .c, .b, .c, .b, .b, .b], [.b, .b, .b, .c, .c, .b, .b, .b], [.c, .b, .b, .c, .c, .b, .b, .b], [.b, .a, .a, .a, .a, .c, .b, .b], [.c, .a, .a, .a, .a, .c, .b, .b], [.a, .c, .a, .b, .a, .c, .b, .b], [.a, .a, .c, .b, .a, .c, .b, .b], [.a, .c, .a, .c, .a, .c, .b, .b], [.a, .a, .c, .c, .a, .c, .b, .b]]
def chunk17 : List (List Trit) := [[.b, .b, .b, .b, .b, .c, .b, .b], [.c, .b, .b, .b, .b, .c, .b, .b], [.b, .b, .b, .c, .b, .c, .b, .b], [.c, .b, .b, .c, .b, .c, .b, .b], [.b, .c, .b, .c, .b, .c, .b, .b], [.c, .c, .b, .c, .b, .c, .b, .b], [.b, .b, .c, .c, .b, .c, .b, .b], [.c, .b, .c, .c, .b, .c, .b, .b], [.b, .b, .b, .b, .c, .c, .b, .b], [.c, .b, .b, .b, .c, .c, .b, .b], [.b, .b, .b, .c, .c, .c, .b, .b], [.c, .b, .b, .c, .c, .c, .b, .b], [.b, .c, .b, .c, .c, .c, .b, .b], [.c, .c, .b, .c, .c, .c, .b, .b], [.b, .b, .c, .c, .c, .c, .b, .b], [.c, .b, .c, .c, .c, .c, .b, .b]]
def chunk18 : List (List Trit) := [[.b, .c, .a, .a, .a, .a, .c, .b], [.c, .c, .a, .a, .a, .a, .c, .b], [.b, .a, .b, .a, .a, .a, .c, .b], [.c, .a, .b, .a, .a, .a, .c, .b], [.b, .a, .a, .b, .a, .a, .c, .b], [.c, .a, .a, .b, .a, .a, .c, .b], [.b, .a, .a, .c, .a, .a, .c, .b], [.c, .a, .a, .c, .a, .a, .c, .b], [.a, .c, .a, .a, .b, .a, .c, .b], [.a, .a, .b, .a, .b, .a, .c, .b], [.a, .c, .a, .a, .c, .a, .c, .b], [.a, .a, .b, .a, .c, .a, .c, .b], [.b, .a, .a, .a, .a, .b, .c, .b], [.c, .a, .a, .a, .a, .b, .c, .b], [.a, .c, .a, .b, .a, .b, .c, .b], [.a, .a, .b, .b, .a, .b, .c, .b]]
def chunk19 : List (List Trit) := [[.a, .c, .a, .c, .a, .b, .c, .b], [.a, .a, .b, .c, .a, .b, .c, .b], [.b, .b, .b, .b, .b, .b, .c, .b], [.c, .b, .b, .b, .b, .b, .c, .b], [.b, .b, .c, .b, .b, .b, .c, .b], [.c, .b, .c, .b, .b, .b, .c, .b], [.b, .c, .c, .b, .b, .b, .c, .b], [.c, .c, .c, .b, .b, .b, .c, .b], [.b, .b, .c, .c, .b, .b, .c, .b], [.c, .b, .c, .c, .b, .b, .c, .b], [.b, .b, .b, .b, .c, .b, .c, .b], [.c, .b, .b, .b, .c, .b, .c, .b], [.b, .b, .c, .b, .c, .b, .c, .b], [.c, .b, .c, .b, .c, .b, .c, .b], [.b, .c, .c, .b, .c, .b, .c, .b], [.c, .c, .c, .b, .c, .b, .c, .b]]
def chunk20 : List (List Trit) := [[.b, .b, .c, .c, .c, .b, .c, .b], [.c, .b, .c, .c, .c, .b, .c, .b], [.b, .a, .a, .a, .a, .c, .c, .b], [.c, .a, .a, .a, .a, .c, .c, .b], [.a, .c, .a, .b, .a, .c, .c, .b], [.a, .a, .b, .b, .a, .c, .c, .b], [.a, .c, .a, .c, .a, .c, .c, .b], [.a, .a, .b, .c, .a, .c, .c, .b], [.b, .b, .c, .b, .b, .c, .c, .b], [.c, .b, .c, .b, .b, .c, .c, .b], [.b, .b, .b, .c, .b, .c, .c, .b], [.c, .b, .b, .c, .b, .c, .c, .b], [.b, .b, .c, .c, .b, .c, .c, .b], [.c, .b, .c, .c, .b, .c, .c, .b], [.b, .c, .c, .c, .b, .c, .c, .b], [.c, .c, .c, .c, .b, .c, .c, .b]]
def chunk21 : List (List Trit) := [[.b, .b, .c, .b, .c, .c, .c, .b], [.c, .b, .c, .b, .c, .c, .c, .b], [.b, .b, .b, .c, .c, .c, .c, .b], [.c, .b, .b, .c, .c, .c, .c, .b], [.b, .b, .c, .c, .c, .c, .c, .b], [.c, .b, .c, .c, .c, .c, .c, .b], [.b, .c, .c, .c, .c, .c, .c, .b], [.c, .c, .c, .c, .c, .c, .c, .b], [.b, .b, .b, .a, .a, .a, .a, .c], [.c, .b, .b, .a, .a, .a, .a, .c], [.b, .b, .c, .a, .a, .a, .a, .c], [.c, .b, .c, .a, .a, .a, .a, .c], [.b, .b, .a, .b, .a, .a, .a, .c], [.c, .b, .a, .b, .a, .a, .a, .c], [.b, .b, .a, .c, .a, .a, .a, .c], [.c, .b, .a, .c, .a, .a, .a, .c]]
def chunk22 : List (List Trit) := [[.a, .b, .b, .a, .b, .a, .a, .c], [.a, .b, .c, .a, .b, .a, .a, .c], [.a, .b, .a, .b, .b, .a, .a, .c], [.a, .a, .b, .b, .b, .a, .a, .c], [.a, .a, .c, .b, .b, .a, .a, .c], [.a, .b, .a, .c, .b, .a, .a, .c], [.a, .a, .b, .c, .b, .a, .a, .c], [.a, .a, .c, .c, .b, .a, .a, .c], [.a, .b, .b, .a, .c, .a, .a, .c], [.a, .b, .c, .a, .c, .a, .a, .c], [.a, .b, .a, .b, .c, .a, .a, .c], [.a, .a, .b, .b, .c, .a, .a, .c], [.a, .a, .c, .b, .c, .a, .a, .c], [.a, .b, .a, .c, .c, .a, .a, .c], [.a, .a, .b, .c, .c, .a, .a, .c], [.a, .a, .c, .c, .c, .a, .a, .c]]
def chunk23 : List (List Trit) := [[.b, .b, .a, .a, .a, .b, .a, .c], [.c, .b, .a, .a, .a, .b, .a, .c], [.a, .b, .b, .b, .a, .b, .a, .c], [.a, .b, .c, .b, .a, .b, .a, .c], [.a, .b, .b, .c, .a, .b, .a, .c], [.a, .b, .c, .c, .a, .b, .a, .c], [.a, .b, .a, .a, .b, .b, .a, .c], [.a, .a, .b, .a, .b, .b, .a, .c], [.a, .a, .c, .a, .b, .b, .a, .c], [.b, .a, .a, .c, .b, .b, .a, .c], [.c, .a, .a, .c, .b, .b, .a, .c], [.a, .b, .a, .a, .c, .b, .a, .c], [.a, .a, .b, .a, .c, .b, .a, .c], [.a, .a, .c, .a, .c, .b, .a, .c], [.b, .a, .a, .c, .c, .b, .a, .c], [.c, .a, .a, .c, .c, .b, .a, .c]]
def chunk24 : List (List Trit) := [[.b, .b, .a, .a, .a, .c, .a, .c], [.c, .b, .a, .a, .a, .c, .a, .c], [.a, .b, .b, .b, .a, .c, .a, .c], [.a, .b, .c, .b, .a, .c, .a, .c], [.a, .b, .b, .c, .a, .c, .a, .c], [.a, .b, .c, .c, .a, .c, .a, .c], [.a, .b, .a, .a, .b, .c, .a, .c], [.a, .a, .b, .a, .b, .c, .a, .c], [.a, .a, .c, .a, .b, .c, .a, .c], [.b, .a, .a, .b, .b, .c, .a, .c], [.c, .a, .a, .b, .b, .c, .a, .c], [.a, .b, .a, .a, .c, .c, .a, .c], [.a, .a, .b, .a, .c, .c, .a, .c], [.a, .a, .c, .a, .c, .c, .a, .c], [.b, .a, .a, .b, .c, .c, .a, .c], [.c, .a, .a, .b, .c, .c, .a, .c]]
def chunk25 : List (List Trit) := [[.b, .b, .a, .a, .a, .a, .b, .c], [.c, .b, .a, .a, .a, .a, .b, .c], [.b, .a, .c, .a, .a, .a, .b, .c], [.c, .a, .c, .a, .a, .a, .b, .c], [.b, .a, .a, .b, .a, .a, .b, .c], [.c, .a, .a, .b, .a, .a, .b, .c], [.b, .a, .a, .c, .a, .a, .b, .c], [.c, .a, .a, .c, .a, .a, .b, .c], [.a, .b, .a, .a, .b, .a, .b, .c], [.a, .a, .c, .a, .b, .a, .b, .c], [.a, .b, .a, .a, .c, .a, .b, .c], [.a, .a, .c, .a, .c, .a, .b, .c], [.b, .a, .a, .a, .a, .b, .b, .c], [.c, .a, .a, .a, .a, .b, .b, .c], [.a, .b, .a, .b, .a, .b, .b, .c], [.a, .a, .c, .b, .a, .b, .b, .c]]
def chunk26 : List (List Trit) := [[.a, .b, .a, .c, .a, .b, .b, .c], [.a, .a, .c, .c, .a, .b, .b, .c], [.b, .b, .b, .b, .b, .b, .b, .c], [.c, .b, .b, .b, .b, .b, .b, .c], [.b, .c, .b, .b, .b, .b, .b, .c], [.c, .c, .b, .b, .b, .b, .b, .c], [.b, .c, .c, .b, .b, .b, .b, .c], [.c, .c, .c, .b, .b, .b, .b, .c], [.b, .c, .b, .c, .b, .b, .b, .c], [.c, .c, .b, .c, .b, .b, .b, .c], [.b, .b, .b, .b, .c, .b, .b, .c], [.c, .b, .b, .b, .c, .b, .b, .c], [.b, .c, .b, .b, .c, .b, .b, .c], [.c, .c, .b, .b, .c, .b, .b, .c], [.b, .c, .c, .b, .c, .b, .b, .c], [.c, .c, .c, .b, .c, .b, .b, .c]]
def chunk27 : List (List Trit) := [[.b, .c, .b, .c, .c, .b, .b, .c], [.c, .c, .b, .c, .c, .b, .b, .c], [.b, .a, .a, .a, .a, .c, .b, .c], [.c, .a, .a, .a, .a, .c, .b, .c], [.a, .b, .a, .b, .a, .c, .b, .c], [.a, .a, .c, .b, .a, .c, .b, .c], [.a, .b, .a, .c, .a, .c, .b, .c], [.a, .a, .c, .c, .a, .c, .b, .c], [.b, .c, .b, .b, .b, .c, .b, .c], [.c, .c, .b, .b, .b, .c, .b, .c], [.b, .b, .b, .c, .b, .c, .b, .c], [.c, .b, .b, .c, .b, .c, .b, .c], [.b, .c, .b, .c, .b, .c, .b, .c], [.c, .c, .b, .c, .b, .c, .b, .c], [.b, .c, .c, .c, .b, .c, .b, .c], [.c, .c, .c, .c, .b, .c, .b, .c]]
def chunk28 : List (List Trit) := [[.b, .c, .b, .b, .c, .c, .b, .c], [.c, .c, .b, .b, .c, .c, .b, .c], [.b, .b, .b, .c, .c, .c, .b, .c], [.c, .b, .b, .c, .c, .c, .b, .c], [.b, .c, .b, .c, .c, .c, .b, .c], [.c, .c, .b, .c, .c, .c, .b, .c], [.b, .c, .c, .c, .c, .c, .b, .c], [.c, .c, .c, .c, .c, .c, .b, .c], [.b, .b, .a, .a, .a, .a, .c, .c], [.c, .b, .a, .a, .a, .a, .c, .c], [.b, .a, .b, .a, .a, .a, .c, .c], [.c, .a, .b, .a, .a, .a, .c, .c], [.b, .a, .a, .b, .a, .a, .c, .c], [.c, .a, .a, .b, .a, .a, .c, .c], [.b, .a, .a, .c, .a, .a, .c, .c], [.c, .a, .a, .c, .a, .a, .c, .c]]
def chunk29 : List (List Trit) := [[.a, .b, .a, .a, .b, .a, .c, .c], [.a, .a, .b, .a, .b, .a, .c, .c], [.a, .b, .a, .a, .c, .a, .c, .c], [.a, .a, .b, .a, .c, .a, .c, .c], [.b, .a, .a, .a, .a, .b, .c, .c], [.c, .a, .a, .a, .a, .b, .c, .c], [.a, .b, .a, .b, .a, .b, .c, .c], [.a, .a, .b, .b, .a, .b, .c, .c], [.a, .b, .a, .c, .a, .b, .c, .c], [.a, .a, .b, .c, .a, .b, .c, .c], [.b, .c, .b, .b, .b, .b, .c, .c], [.c, .c, .b, .b, .b, .b, .c, .c], [.b, .b, .c, .b, .b, .b, .c, .c], [.c, .b, .c, .b, .b, .b, .c, .c], [.b, .c, .c, .b, .b, .b, .c, .c], [.c, .c, .c, .b, .b, .b, .c, .c]]
def chunk30 : List (List Trit) := [[.b, .c, .c, .c, .b, .b, .c, .c], [.c, .c, .c, .c, .b, .b, .c, .c], [.b, .c, .b, .b, .c, .b, .c, .c], [.c, .c, .b, .b, .c, .b, .c, .c], [.b, .b, .c, .b, .c, .b, .c, .c], [.c, .b, .c, .b, .c, .b, .c, .c], [.b, .c, .c, .b, .c, .b, .c, .c], [.c, .c, .c, .b, .c, .b, .c, .c], [.b, .c, .c, .c, .c, .b, .c, .c], [.c, .c, .c, .c, .c, .b, .c, .c], [.b, .a, .a, .a, .a, .c, .c, .c], [.c, .a, .a, .a, .a, .c, .c, .c], [.a, .b, .a, .b, .a, .c, .c, .c], [.a, .a, .b, .b, .a, .c, .c, .c], [.a, .b, .a, .c, .a, .c, .c, .c], [.a, .a, .b, .c, .a, .c, .c, .c]]
def chunk31 : List (List Trit) := [[.b, .c, .c, .b, .b, .c, .c, .c], [.c, .c, .c, .b, .b, .c, .c, .c], [.b, .c, .b, .c, .b, .c, .c, .c], [.c, .c, .b, .c, .b, .c, .c, .c], [.b, .b, .c, .c, .b, .c, .c, .c], [.c, .b, .c, .c, .b, .c, .c, .c], [.b, .c, .c, .c, .b, .c, .c, .c], [.c, .c, .c, .c, .b, .c, .c, .c], [.b, .c, .c, .b, .c, .c, .c, .c], [.c, .c, .c, .b, .c, .c, .c, .c], [.b, .c, .b, .c, .c, .c, .c, .c], [.c, .c, .b, .c, .c, .c, .c, .c], [.b, .b, .c, .c, .c, .c, .c, .c], [.c, .b, .c, .c, .c, .c, .c, .c], [.b, .c, .c, .c, .c, .c, .c, .c], [.c, .c, .c, .c, .c, .c, .c, .c]]

def codes : List (List Trit) := chunk0 ++ chunk1 ++ chunk2 ++ chunk3 ++ chunk4 ++ chunk5 ++ chunk6 ++ chunk7 ++ chunk8 ++ chunk9 ++ chunk10 ++ chunk11 ++ chunk12 ++ chunk13 ++ chunk14 ++ chunk15 ++ chunk16 ++ chunk17 ++ chunk18 ++ chunk19 ++ chunk20 ++ chunk21 ++ chunk22 ++ chunk23 ++ chunk24 ++ chunk25 ++ chunk26 ++ chunk27 ++ chunk28 ++ chunk29 ++ chunk30 ++ chunk31

def entryCheck (w : List Trit) : Bool := (w.length == 8) && stored root w && reject w root root false

set_option maxRecDepth 3000 in
theorem check0 : chunk0.all entryCheck = true := by rfl

set_option maxRecDepth 3000 in
theorem check1 : chunk1.all entryCheck = true := by rfl

set_option maxRecDepth 3000 in
theorem check2 : chunk2.all entryCheck = true := by rfl

set_option maxRecDepth 3000 in
theorem check3 : chunk3.all entryCheck = true := by rfl

set_option maxRecDepth 3000 in
theorem check4 : chunk4.all entryCheck = true := by rfl

set_option maxRecDepth 3000 in
theorem check5 : chunk5.all entryCheck = true := by rfl

set_option maxRecDepth 3000 in
theorem check6 : chunk6.all entryCheck = true := by rfl

set_option maxRecDepth 3000 in
theorem check7 : chunk7.all entryCheck = true := by rfl

set_option maxRecDepth 3000 in
theorem check8 : chunk8.all entryCheck = true := by rfl

set_option maxRecDepth 3000 in
theorem check9 : chunk9.all entryCheck = true := by rfl

set_option maxRecDepth 3000 in
theorem check10 : chunk10.all entryCheck = true := by rfl

set_option maxRecDepth 3000 in
theorem check11 : chunk11.all entryCheck = true := by rfl

set_option maxRecDepth 3000 in
theorem check12 : chunk12.all entryCheck = true := by rfl

set_option maxRecDepth 3000 in
theorem check13 : chunk13.all entryCheck = true := by rfl

set_option maxRecDepth 3000 in
theorem check14 : chunk14.all entryCheck = true := by rfl

set_option maxRecDepth 3000 in
theorem check15 : chunk15.all entryCheck = true := by rfl

set_option maxRecDepth 3000 in
theorem check16 : chunk16.all entryCheck = true := by rfl

set_option maxRecDepth 3000 in
theorem check17 : chunk17.all entryCheck = true := by rfl

set_option maxRecDepth 3000 in
theorem check18 : chunk18.all entryCheck = true := by rfl

set_option maxRecDepth 3000 in
theorem check19 : chunk19.all entryCheck = true := by rfl

set_option maxRecDepth 3000 in
theorem check20 : chunk20.all entryCheck = true := by rfl

set_option maxRecDepth 3000 in
theorem check21 : chunk21.all entryCheck = true := by rfl

set_option maxRecDepth 3000 in
theorem check22 : chunk22.all entryCheck = true := by rfl

set_option maxRecDepth 3000 in
theorem check23 : chunk23.all entryCheck = true := by rfl

set_option maxRecDepth 3000 in
theorem check24 : chunk24.all entryCheck = true := by rfl

set_option maxRecDepth 3000 in
theorem check25 : chunk25.all entryCheck = true := by rfl

set_option maxRecDepth 3000 in
theorem check26 : chunk26.all entryCheck = true := by rfl

set_option maxRecDepth 3000 in
theorem check27 : chunk27.all entryCheck = true := by rfl

set_option maxRecDepth 3000 in
theorem check28 : chunk28.all entryCheck = true := by rfl

set_option maxRecDepth 3000 in
theorem check29 : chunk29.all entryCheck = true := by rfl

set_option maxRecDepth 3000 in
theorem check30 : chunk30.all entryCheck = true := by rfl

set_option maxRecDepth 3000 in
theorem check31 : chunk31.all entryCheck = true := by rfl

theorem mergeChecks {u v : List (List Trit)}
    (hu : u.all entryCheck = true) (hv : v.all entryCheck = true) :
    (u ++ v).all entryCheck = true := by
  rw [List.all_append, hu, hv]
  rfl

theorem entry_ok (w : List Trit) (hw : w ∈ codes) :
    w.length = 8 ∧ stored root w = true ∧ reject w root root false = true := by
  have hh : codes.all entryCheck = true := (mergeChecks (mergeChecks (mergeChecks (mergeChecks (mergeChecks (mergeChecks (mergeChecks (mergeChecks (mergeChecks (mergeChecks (mergeChecks (mergeChecks (mergeChecks (mergeChecks (mergeChecks (mergeChecks (mergeChecks (mergeChecks (mergeChecks (mergeChecks (mergeChecks (mergeChecks (mergeChecks (mergeChecks (mergeChecks (mergeChecks (mergeChecks (mergeChecks (mergeChecks (mergeChecks (mergeChecks check0 check1) check2) check3) check4) check5) check6) check7) check8) check9) check10) check11) check12) check13) check14) check15) check16) check17) check18) check19) check20) check21) check22) check23) check24) check25) check26) check27) check28) check29) check30) check31)

  have ht := List.all_eq_true.mp hh w hw
  simp only [entryCheck, Bool.and_eq_true, beq_iff_eq] at ht
  exact ⟨ht.1.1, ht.1.2, ht.2⟩

set_option maxRecDepth 3000 in
theorem codes_len : codes.length = 512 := by rfl

def strictKeys : List (List Trit) → Bool
  | [] => true
  | [_] => true
  | x :: y :: xs => decide (key x < key y) && strictKeys (y :: xs)

theorem strict_pairwise (l : List (List Trit)) (h : strictKeys l = true) :
    l.Pairwise (fun x y => key x < key y) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      simp only [strictKeys, Bool.and_eq_true, decide_eq_true_eq] at h
      have htail := ih h.2
      apply List.pairwise_cons.mpr
      refine ⟨?_, htail⟩
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact h.1
      · exact lt_trans h.1 ((List.pairwise_cons.mp htail).1 z hz)

set_option maxRecDepth 10000 in
theorem codes_strict : strictKeys codes = true := by rfl

theorem codes_nodup : codes.Nodup := by
  apply List.nodup_iff_pairwise_ne.mpr
  exact (strict_pairwise _ codes_strict).imp (fun h => fun he => (ne_of_lt h) (congrArg key he))

theorem isCap_image : IsCap (codes.toFinset.image decode) := by
  intro x hx y hy z hz hxy _ _ hsum
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hz
  simp only [List.mem_toFinset] at hp hq hr
  have hpl := (entry_ok _ hp).1
  have hql := (entry_ok _ hq).1
  have hrl := (entry_ok _ hr).1
  have hs : ZeroSum p q r := by
    apply zero_of_coords p q r (hql.trans hpl.symm) (hrl.trans hpl.symm)
    intro i hi
    exact congrFun hsum ⟨i, by omega⟩
  exact hxy (congrArg decode (reject_sound hs root root false
    (entry_ok _ hq).2.1 (entry_ok _ hr).2.1 (entry_ok _ hp).2.2).2)

theorem card_image : (codes.toFinset.image decode).card = 512 := by
  rw [Finset.card_image_of_injOn, List.toFinset_card_of_nodup codes_nodup, codes_len]
  intro p hp q hq he
  exact decode_inj (entry_ok _ (List.mem_toFinset.mp hp)).1
    (entry_ok _ (List.mem_toFinset.mp hq)).1 he

end CapTrieEight

open OMA.S_aist_cap_set_dimension_8

theorem OMA.solution : type_of% @OMA.S_aist_cap_set_dimension_8.main := by
  change 512 ≤ r₃ 8
  unfold r₃
  apply le_csSup
  · use Fintype.card (Fin 8 → ZMod 3)
    rintro k ⟨S, _, rfl⟩
    exact Finset.card_le_univ S
  · exact ⟨_, CapTrieEight.isCap_image, CapTrieEight.card_image⟩
