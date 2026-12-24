import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1
import Mathlib

-- Agent: OpenResearch | Codex
-- The ordered-triple and resolution checkers are adapted from fastnormal1 and the
-- Grok math desk (@ajghergich), with new pins and a newly generated resolution trace.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/33e31999f6db69784b58a182f49f90afc2374dc2/proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H4.R1.H3.R1.H2.R1.H1.lean (via LTS Wiki)

namespace CC8

abbrev Lit := Nat × Bool
abbrev Clause := List Lit

def flip (l : Lit) : Lit := (l.1, !l.2)
def Holds (v : Nat → Bool) (l : Lit) : Prop := v l.1 = l.2
def Sat (v : Nat → Bool) (c : Clause) : Prop := ∃ l ∈ c, Holds v l

abbrev P := Fin 16
abbrev Table := P → P → P → Bool

-- Dense indexing of the increasing triples is due to @sashaMSU.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/33e31999f6db69784b58a182f49f90afc2374dc2/proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.lean (via LTS Wiki)
-- Lexicographic rank within the sixteen triples sharing two initial coordinates.
private def pairBase : Nat → Nat
  | 0 => 0x681986317c5a1504d1143c0c82706c0e00000
  | 1 => 0xc3304be2e8b52bca828097234821d86900000
  | 2 => 0x11143d0c421033f4f63b8e536cd03100000000
  | 3 => 0x1535454e529454fd384c127475120000000000
  | 4 => 0x18a621856057c5d96f59d5e550000000000000
  | 5 => 0x1b76d5b26b9a968d9c6518b000000000000000
  | 6 => 0x1db765d6749cd71dc06e000000000000000000
  | 7 => 0x1f77d5f27b9e978ddc00000000000000000000
  | 8 => 0x20c82a0780dfe7e00000000000000000000000
  | 9 => 0x21b8661684a0d0000000000000000000000000
  | 10 => 0x22588e20870000000000000000000000000000
  | 11 => 0x22b8a626000000000000000000000000000000
  | 12 => 0x22e8b000000000000000000000000000000000
  | 13 => 0x22f00000000000000000000000000000000000
  | 14 => 0x0
  | 15 => 0x0
  | _ => 0

private def decodeBlock : Nat → Nat
  | 0 => 0x13d13c13b13a13913813713613513412f12e12d12c12b12a1291281271261251241230ef0df0de0cf0ce0cd0bf0be0bd0bc0af0ae0ad0ac0ab09f09e09d09c09b09a08f08e08d08c08b08a08907f07e07d07c07b07a07907806f06e06d06c06b06a06906806705f05e05d05c05b05a05905805705604f04e04d04c04b04a04904804704604503f03e03d03c03b03a03903803703603503402f02e02d02c02b02a02902802702602502402301f01e01d01c01b01a019018017016015014013012
  | 1 => 0x29c29b29a28f28e28d28c28b28a28927f27e27d27c27b27a27927826f26e26d26c26b26a26926826725f25e25d25c25b25a25925825725624f24e24d24c24b24a24924824724624523f23e23d23c23b23a2392382372362352341ef1df1de1cf1ce1cd1bf1be1bd1bc1af1ae1ad1ac1ab19f19e19d19c19b19a18f18e18d18c18b18a18917f17e17d17c17b17a17917816f16e16d16c16b16a16916816715f15e15d15c15b15a15915815715614f14e14d14c14b14a14914814714614513f13e
  | 2 => 0x4ae4ad4ac4ab49f49e49d49c49b49a48f48e48d48c48b48a48947f47e47d47c47b47a47947846f46e46d46c46b46a46946846745f45e45d45c45b45a4594584574563ef3df3de3cf3ce3cd3bf3be3bd3bc3af3ae3ad3ac3ab39f39e39d39c39b39a38f38e38d38c38b38a38937f37e37d37c37b37a37937836f36e36d36c36b36a36936836735f35e35d35c35b35a35935835735634f34e34d34c34b34a3493483473463452ef2df2de2cf2ce2cd2bf2be2bd2bc2af2ae2ad2ac2ab29f29e29d
  | 3 => 0x8ac8ab89f89e89d89c89b89a7ef7df7de7cf7ce7cd7bf7be7bd7bc7af7ae7ad7ac7ab79f79e79d79c79b79a78f78e78d78c78b78a7896ef6df6de6cf6ce6cd6bf6be6bd6bc6af6ae6ad6ac6ab69f69e69d69c69b69a68f68e68d68c68b68a68967f67e67d67c67b67a6796785ef5df5de5cf5ce5cd5bf5be5bd5bc5af5ae5ad5ac5ab59f59e59d59c59b59a58f58e58d58c58b58a58957f57e57d57c57b57a57957856f56e56d56c56b56a5695685674ef4df4de4cf4ce4cd4bf4be4bd4bc4af
  | 4 => 0xdefcefcdfcdebefbdfbdebcfbcebcdaefadfadeacfaceacdabfabeabdabc9ef9df9de9cf9ce9cd9bf9be9bd9bc9af9ae9ad9ac9ab8ef8df8de8cf8ce8cd8bf8be8bd8bc8af8ae8ad
  | _ => 0

private def encode (i : Nat) : Nat :=
  let a := i / 256
  let b := (i / 16) % 16
  let c := i % 16
  cond (Nat.blt a b && Nat.blt b c)
    ((((pairBase a >>> (10*b)) &&& 1023) + c) - (b+1)) (560+i)

private def decode (i : Nat) : Nat :=
  if i < 560 then (decodeBlock (i / 128) >>> (12 * (i % 128))) % 4096 else i - 560

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem decode_encode : ∀ i : Fin 4096, decode (encode i.val) = i.val := by
  decide +kernel

def turn (a b c : P) : Nat := encode (256*a.val + 16*b.val + c.val)
def digit (n : Nat) : P := ⟨n%16, Nat.mod_lt _ (by decide)⟩
def value (g : Table) (n : Nat) : Bool :=
  let x := decode n
  g (digit (x/256)) (digit (x/16)) (digit x)
def lt (x y : P) : Bool := Nat.blt x.val y.val

theorem lt_sound {x y : P} (h : lt x y = true) : x < y :=
  @Nat.le_of_ble_eq_true (x.val + 1) y.val h

theorem value_turn (g : Table) (a b c : P) : value g (turn a b c) = g a b c := by
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  have he := decode_encode ⟨256*a.val + 16*b.val + c.val, by omega⟩
  change decode (encode (256*a.val + 16*b.val + c.val)) = _ at he
  unfold value turn
  dsimp only
  rw [he]
  congr 1 <;> apply Fin.ext <;> simp only [digit] <;> omega

def stripe (x y z : Nat) : List Clause :=
  [[(x,false),(y,true),(z,false)],[(x,true),(y,false),(z,true)]]

def quads (a b c d : P) : List Clause :=
  let x := turn a b c; let y := turn a b d; let z := turn a c d; let w := turn b c d
  stripe x y z ++ stripe x y w ++ stripe x z w ++ stripe y z w

def trueRow : Clause := [(0,true),(0,false)]


def premise (pins : List Clause) (code : Nat) : Clause :=
  let tag := code % 16
  let a := digit (code >>> 4)
  let b := digit (code >>> 8)
  let c := digit (code >>> 12)
  let d := digit (code >>> 16)
  let e := digit (code >>> 20)
  let f := digit (code >>> 24)
  if Nat.beq tag 15 then pins[code/16]?.getD trueRow
  else if Nat.blt tag 8 then
    (if lt a b && (lt b c && lt c d) then (quads a b c d)[tag]?.getD trueRow else trueRow)
  else if Nat.beq tag 8 then
    (if lt a b && (lt b c && (lt c d && lt d e)) then
      [(turn a b c,false),(turn b c d,false),(turn c d e,false)] else trueRow)
  else if Nat.beq tag 9 then
    (if lt a b && (lt b c && (lt c d && (lt d e && lt e f))) then
      [(turn a b c,true),(turn b c d,true),(turn c d e,true),(turn d e f,true)] else trueRow)
  else if Nat.beq tag 10 then
    (if lt a b && (lt b c && (lt c d && (lt a e && (lt e f && lt f d)))) then
      [(turn a b c,false),(turn b c d,false),(turn a e f,true),(turn e f d,true)] else trueRow)
  else if Nat.beq tag 11 then
    (if lt a b && (lt b c && (lt a d && (lt d e && (lt e f && lt f c)))) then
      [(turn a b c,false),(turn a d e,true),(turn d e f,true),(turn e f c,true)] else trueRow)
  else trueRow

theorem trueRow_sat (v) : Sat v trueRow := by
  cases h : v 0 <;> simp_all [Sat, Holds, trueRow]

theorem read_sat {v} {db : List Clause} (hm : ∀ c ∈ db, Sat v c) (i : Nat) :
    Sat v (db[i]?.getD trueRow) := by
  cases h : db[i]? with
  | none => exact trueRow_sat v
  | some c => exact hm c (List.mem_of_getElem? h)

def Packet (g : Table) : Prop := ∀ a b c d : P, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)

theorem quads_sat {g : Table} (hp : Packet g) {a b c d : P} (ab : a < b) (bc : b < c)
    (cd : c < d) : ∀ r ∈ quads a b c d, Sat (value g) r := by
  have pa := hp a b c d ab bc cd
  intro r h
  simp only [quads, stripe, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at h
  revert pa
  rcases h with h|h|h|h|h|h|h|h <;> subst r <;>
    simp only [Sat, Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      exists_eq_left, value_turn] <;>
    cases g a b c <;> cases g a b d <;> cases g a c d <;> cases g b c d <;> first | decide | simp

theorem clause_of {v : Nat → Bool} {c : Clause} (h : (∀ l ∈ c, v l.1 = !l.2) → False) :
    Sat v c := by
  refine Classical.byContradiction fun hn => h ?_
  intro l hl
  obtain ⟨i, t⟩ := l
  have hne : v i ≠ t := fun e => hn ⟨(i, t), hl, e⟩
  cases hv : v i <;> cases t <;> first | rfl | exact absurd hv hne

theorem premise_sat {g : Table} {pins : List Clause} (hp : Packet g) (hg : ∀ r ∈ pins, Sat (value g) r)
    (n5 : ∀ a b c d e : P, a < b → b < c → c < d → d < e →
      ¬ (g a b c = true ∧ g b c d = true ∧ g c d e = true))
    (n6 : ∀ a b c d e f : P, a < b → b < c → c < d → d < e → e < f →
      ¬ (g a b c = false ∧ g b c d = false ∧ g c d e = false ∧ g d e f = false))
    (n44 : ∀ a b x y u v : P, a < x → x < y → y < b → a < u → u < v → v < b →
      ¬ (g a x y = true ∧ g x y b = true ∧ g a u v = false ∧ g u v b = false))
    (n35 : ∀ a b x u v w : P, a < x → x < b → a < u → u < v → v < w → w < b →
      ¬ (g a x b = true ∧ g a u v = false ∧ g u v w = false ∧ g v w b = false))
    (code : Nat) : Sat (value g) (premise pins code) := by
  unfold premise
  dsimp only
  split
  · exact read_sat hg _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      exact read_sat (quads_sat hp (lt_sound h.1) (lt_sound h.2.1) (lt_sound h.2.2)) _
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      apply clause_of; intro hc; apply n5 _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      apply clause_of; intro hc; apply n6 _ _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4) (lt_sound h5)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_true] at hc
      exact hc
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      apply clause_of; intro hc; apply n44 _ _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4) (lt_sound h5) (lt_sound h6)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_true, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      apply clause_of; intro hc; apply n35 _ _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4) (lt_sound h5) (lt_sound h6)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_true, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat _
  exact trueRow_sat _

/-! ## Clauses as bit masks -/

/-- A clause: bit `i` of `p` is the literal `value i`, bit `i` of `q` is its negation. -/
structure Cl where
  p : Nat
  q : Nat

def CSat (g : Table) (c : Cl) : Prop :=
  ∃ i, (c.p.testBit i = true ∧ value g i = true) ∨ (c.q.testBit i = true ∧ value g i = false)

def taut : Cl := ⟨1, 1⟩

theorem taut_sat (g : Table) : CSat g taut := by
  cases h : value g 0
  · exact ⟨0, Or.inr ⟨by decide, h⟩⟩
  · exact ⟨0, Or.inl ⟨by decide, h⟩⟩

theorem tb_or (x y i : Nat) : (Nat.lor x y).testBit i = (x.testBit i || y.testBit i) :=
  Nat.testBit_or x y i

theorem tb_and (x y i : Nat) : (Nat.land x y).testBit i = (x.testBit i && y.testBit i) :=
  Nat.testBit_and x y i

theorem tb_one (u i : Nat) : (Nat.shiftLeft 1 u).testBit i = decide (u = i) := by
  show (1 <<< u).testBit i = _
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]

def addLit (c : Cl) (l : Lit) : Cl :=
  cond l.2 ⟨Nat.lor c.p (Nat.shiftLeft 1 l.1), c.q⟩ ⟨c.p, Nat.lor c.q (Nat.shiftLeft 1 l.1)⟩

def ofClause : Clause → Cl
  | [] => ⟨0, 0⟩
  | l :: ls => addLit (ofClause ls) l

theorem addLit_mono {g : Table} {c : Cl} (l : Lit) (h : CSat g c) : CSat g (addLit c l) := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨x, t⟩ := l
  refine ⟨i, ?_⟩
  cases t
  · show ((c.p).testBit i = true ∧ _) ∨ ((Nat.lor c.q (Nat.shiftLeft 1 x)).testBit i = true ∧ _)
    rw [tb_or]
    rcases hi with h | h
    · exact Or.inl h
    · exact Or.inr ⟨by rw [h.1]; rfl, h.2⟩
  · show ((Nat.lor c.p (Nat.shiftLeft 1 x)).testBit i = true ∧ _) ∨ ((c.q).testBit i = true ∧ _)
    rw [tb_or]
    rcases hi with h | h
    · exact Or.inl ⟨by rw [h.1]; rfl, h.2⟩
    · exact Or.inr h

theorem addLit_hit {g : Table} (c : Cl) (l : Lit) (h : Holds (value g) l) : CSat g (addLit c l) := by
  obtain ⟨x, t⟩ := l
  refine ⟨x, ?_⟩
  unfold Holds at h
  cases t
  · show ((c.p).testBit x = true ∧ _) ∨ ((Nat.lor c.q (Nat.shiftLeft 1 x)).testBit x = true ∧ _)
    rw [tb_or, tb_one]
    exact Or.inr ⟨by simp, h⟩
  · show ((Nat.lor c.p (Nat.shiftLeft 1 x)).testBit x = true ∧ _) ∨ ((c.q).testBit x = true ∧ _)
    rw [tb_or, tb_one]
    exact Or.inl ⟨by simp, h⟩

theorem ofClause_sat {g : Table} : ∀ (cl : Clause), Sat (value g) cl → CSat g (ofClause cl) := by
  intro cl
  induction cl with
  | nil => intro h; obtain ⟨_, hl, _⟩ := h; exact absurd hl List.not_mem_nil
  | cons l ls ih =>
    intro h
    obtain ⟨x, hx, hv⟩ := h
    show CSat g (addLit (ofClause ls) l)
    rcases List.mem_cons.mp hx with e | hx'
    · subst e; exact addLit_hit _ _ hv
    · exact addLit_mono l (ih ⟨x, hx', hv⟩)

/-! ## Resolution on masks -/

theorem pow2_of_and_pred : ∀ R : Nat, R ≠ 0 → R &&& (R - 1) = 0 → ∃ u, R = 2 ^ u := by
  intro R
  induction R using Nat.strongRecOn with
  | ind R ih =>
    intro h0 h
    rcases Nat.mod_two_eq_zero_or_one R with hk | hk
    · have hR : R = 2 * (R / 2) := by omega
      have hk0 : R / 2 ≠ 0 := by omega
      have : (R / 2) &&& (R / 2 - 1) = 0 := by
        apply Nat.eq_of_testBit_eq; intro i
        have := congrArg (fun x => x.testBit (i + 1)) h
        simp only [Nat.testBit_and, Nat.zero_testBit] at this ⊢
        rw [Nat.testBit_succ, Nat.testBit_succ] at this
        rwa [show (R - 1) / 2 = R / 2 - 1 by omega] at this
      obtain ⟨u, hu⟩ := ih (R / 2) (by omega) hk0 this
      exact ⟨u + 1, by rw [hR, hu, Nat.pow_succ]; omega⟩
    · have : R / 2 = 0 := by
        apply Nat.eq_of_testBit_eq; intro i
        have := congrArg (fun x => x.testBit (i + 1)) h
        simp only [Nat.testBit_and, Nat.zero_testBit] at this ⊢
        rw [Nat.testBit_succ, Nat.testBit_succ] at this
        rw [show (R - 1) / 2 = R / 2 by omega] at this
        simpa using this
      exact ⟨0, by omega⟩

/-- the lowest set bit -/
def low (c : Nat) : Nat := Nat.xor c (Nat.land c (Nat.sub c 1))
/-- `x` is a power of two inside `c` -/
def single (c x : Nat) : Bool :=
  Nat.beq (Nat.land x (Nat.sub x 1)) 0 && (!Nat.beq x 0 && Nat.beq (Nat.land c x) x)
/-- `a` without the bits of `x` -/
def drop (a x : Nat) : Nat := Nat.xor a (Nat.land a x)

theorem tb_drop (a x i : Nat) : (drop a x).testBit i = (a.testBit i && !x.testBit i) := by
  show (a ^^^ (a &&& x)).testBit i = _
  simp only [Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases x.testBit i <;> rfl

theorem single_bit {c x : Nat} (h : single c x = true) : ∃ u, x = 2 ^ u ∧ c.testBit u = true := by
  unfold single at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hx0 : x ≠ 0 := fun e => by rw [e] at h2; exact absurd h2 (by decide)
  obtain ⟨u, hu⟩ := pow2_of_and_pred x hx0 (Nat.eq_of_beq_eq_true h1)
  refine ⟨u, hu, ?_⟩
  have h3' : Nat.land c x = x := Nat.eq_of_beq_eq_true h3
  have := congrArg (fun y => y.testBit u) h3'
  simp only [tb_and, hu, Nat.testBit_two_pow_self, Bool.and_true] at this
  exact this

/-- resolve on a variable that is positive in the first clause and negative in the second -/
theorem resolve_core {g : Table} {ap aq bp bq u : Nat} (_hau : ap.testBit u = true)
    (_hbu : bq.testBit u = true) (ha : CSat g ⟨ap, aq⟩) (hb : CSat g ⟨bp, bq⟩) :
    CSat g ⟨Nat.lor (drop ap (2 ^ u)) bp, Nat.lor aq (drop bq (2 ^ u))⟩ := by
  cases hv : value g u
  · obtain ⟨i, h | h⟩ := ha
    · have hi : u ≠ i := fun e => by subst e; rw [hv] at h; exact Bool.false_ne_true h.2
      refine ⟨i, Or.inl ⟨?_, h.2⟩⟩
      show (Nat.lor (drop ap (2 ^ u)) bp).testBit i = true
      rw [tb_or, tb_drop, Nat.testBit_two_pow, h.1]; simp [hi]
    · refine ⟨i, Or.inr ⟨?_, h.2⟩⟩
      show (Nat.lor aq (drop bq (2 ^ u))).testBit i = true
      rw [tb_or, h.1]; rfl
  · obtain ⟨i, h | h⟩ := hb
    · refine ⟨i, Or.inl ⟨?_, h.2⟩⟩
      show (Nat.lor (drop ap (2 ^ u)) bp).testBit i = true
      rw [tb_or, h.1, Bool.or_true]
    · have hi : u ≠ i := fun e => by subst e; rw [hv] at h; exact Bool.false_ne_true h.2.symm
      refine ⟨i, Or.inr ⟨?_, h.2⟩⟩
      show (Nat.lor aq (drop bq (2 ^ u))).testBit i = true
      rw [tb_or, tb_drop, Nat.testBit_two_pow, h.1]; simp [hi]

/-- Linear resolution step: the first clash, positive in `a` first. No clash keeps `a`. -/
-- The first test reads all four masks, so the kernel evaluates them here and no chain of
-- unevaluated clauses builds up.
def resolve (a b : Cl) : Cl :=
  let c1 := Nat.land a.p b.q
  let c2 := Nat.land a.q b.p
  cond (Nat.beq (Nat.lor c1 c2) 0) a
    (cond (Nat.beq c1 0)
      (let x := low c2
       cond (single c2 x) ⟨Nat.lor (drop b.p x) a.p, Nat.lor b.q (drop a.q x)⟩ taut)
      (let x := low c1
       cond (single c1 x) ⟨Nat.lor (drop a.p x) b.p, Nat.lor a.q (drop b.q x)⟩ taut))

theorem resolve_sound {g : Table} {a b : Cl} (ha : CSat g a) (hb : CSat g b) :
    CSat g (resolve a b) := by
  obtain ⟨ap, aq⟩ := a
  obtain ⟨bp, bq⟩ := b
  unfold resolve
  dsimp only
  cases Nat.beq (Nat.lor (Nat.land ap bq) (Nat.land aq bp)) 0
  case true => exact ha
  cases Nat.beq (Nat.land ap bq) 0
  · cases hs : single (Nat.land ap bq) (low (Nat.land ap bq))
    · exact taut_sat g
    · obtain ⟨u, hu, hcu⟩ := single_bit hs
      show CSat g ⟨Nat.lor (drop ap (low (Nat.land ap bq))) bp, Nat.lor aq (drop bq (low (Nat.land ap bq)))⟩
      rw [hu]
      rw [tb_and] at hcu
      simp only [Bool.and_eq_true] at hcu
      exact resolve_core hcu.1 hcu.2 ha hb
  · cases hs : single (Nat.land aq bp) (low (Nat.land aq bp))
    · exact taut_sat g
    · obtain ⟨u, hu, hcu⟩ := single_bit hs
      show CSat g ⟨Nat.lor (drop bp (low (Nat.land aq bp))) ap, Nat.lor bq (drop aq (low (Nat.land aq bp)))⟩
      rw [hu]
      rw [tb_and] at hcu
      simp only [Bool.and_eq_true] at hcu
      exact resolve_core hcu.2 hcu.1 hb ha

/-! ## The clause database: a binary trie keyed by `index + 2 ^ D` -/

inductive DB where
  | e : DB
  | n : Cl → DB → DB → DB

def DB.get : DB → Nat → Cl
  | .e, _ => taut
  | .n v l r, k => cond (Nat.beq k 1) v
      (cond (Nat.beq (Nat.land k 1) 0) (DB.get l (Nat.shiftRight k 1)) (DB.get r (Nat.shiftRight k 1)))

/-- A node whose new left (right) child is evaluated before the node is built: the trie never
holds a chain of pending updates. -/
def DB.nl (v : Cl) (l r : DB) : DB :=
  match l with
  | .e => .n v .e r
  | .n a b c => .n v (.n a b c) r

def DB.nr (v : Cl) (l r : DB) : DB :=
  match r with
  | .e => .n v l .e
  | .n a b c => .n v l (.n a b c)

def DB.set : Nat → DB → Nat → Cl → DB
  | 0, t, _, _ => t
  | f + 1, .e, k, x => cond (Nat.beq k 1) (.n x .e .e)
      (cond (Nat.beq (Nat.land k 1) 0) (DB.nl taut (DB.set f .e (Nat.shiftRight k 1) x) .e)
        (DB.nr taut .e (DB.set f .e (Nat.shiftRight k 1) x)))
  | f + 1, .n v l r, k, x => cond (Nat.beq k 1) (.n x l r)
      (cond (Nat.beq (Nat.land k 1) 0) (DB.nl v (DB.set f l (Nat.shiftRight k 1) x) r)
        (DB.nr v l (DB.set f r (Nat.shiftRight k 1) x)))

def Good (g : Table) : DB → Prop
  | .e => True
  | .n v l r => CSat g v ∧ Good g l ∧ Good g r

theorem get_sat {g : Table} : ∀ (t : DB) (k : Nat), Good g t → CSat g (t.get k)
  | .e, _, _ => taut_sat g
  | .n v l r, k, h => by
    have h' : CSat g v ∧ Good g l ∧ Good g r := h
    unfold DB.get
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact get_sat r _ h'.2.2
      · exact get_sat l _ h'.2.1
    · exact h'.1

theorem nl_good {g : Table} {v : Cl} {l r : DB} (hv : CSat g v) (hl : Good g l) (hr : Good g r) :
    Good g (DB.nl v l r) := by
  cases l with
  | e => exact ⟨hv, trivial, hr⟩
  | n a b c => exact ⟨hv, hl, hr⟩

theorem nr_good {g : Table} {v : Cl} {l r : DB} (hv : CSat g v) (hl : Good g l) (hr : Good g r) :
    Good g (DB.nr v l r) := by
  cases r with
  | e => exact ⟨hv, hl, trivial⟩
  | n a b c => exact ⟨hv, hl, hr⟩

theorem set_good {g : Table} {x : Cl} (hx : CSat g x) :
    ∀ (f : Nat) (t : DB) (k : Nat), Good g t → Good g (DB.set f t k x)
  | 0, t, _, ht => ht
  | f + 1, .e, k, _ => by
    unfold DB.set
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact nr_good (taut_sat g) trivial (set_good hx f .e _ trivial)
      · exact nl_good (taut_sat g) (set_good hx f .e _ trivial) trivial
    · exact (⟨hx, trivial, trivial⟩ : CSat g x ∧ True ∧ True)
  | f + 1, .n v l r, k, h => by
    have h' : CSat g v ∧ Good g l ∧ Good g r := h
    unfold DB.set
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact nr_good h'.1 h'.2.1 (set_good hx f r _ h'.2.2)
      · exact nl_good h'.1 (set_good hx f l _ h'.2.1) h'.2.2
    · exact (⟨hx, h'.2.1, h'.2.2⟩ : CSat g x ∧ Good g l ∧ Good g r)

/-! ## The certificate stream

A block is a number whose top set bit marks its end. Tokens are read low bits first, as groups of six
bits: five value bits and a continuation bit. Token 0 ends a derived clause, token 1 is a new premise
whose 28-bit code follows, token `v + 1` refers to the entry `v` places back. -/

def rdv (_ : Nat) (s : Nat) (_ _ : Nat) : Nat × Nat :=
  (cond (Nat.beq (Nat.land s 1) 0) (cond (Nat.beq (Nat.land s 2) 0) (cond (Nat.beq (Nat.land s 4) 0) ((Nat.add 128 (Nat.land (Nat.shiftRight s 3) 127)), Nat.shiftRight s 10) (cond (Nat.beq (Nat.land s 8) 0) ((Nat.add 32 (Nat.land (Nat.shiftRight s 4) 31)), Nat.shiftRight s 9) (cond (Nat.beq (Nat.land s 16) 0) ((Nat.add 8 (Nat.land (Nat.shiftRight s 5) 7)), Nat.shiftRight s 8) (cond (Nat.beq (Nat.land s 32) 0) ((Nat.add 2 (Nat.land (Nat.shiftRight s 6) 1)), Nat.shiftRight s 7) ((Nat.add 4 (Nat.land (Nat.shiftRight s 6) 3)), Nat.shiftRight s 8))))) ((Nat.add 512 (Nat.land (Nat.shiftRight s 2) 511)), Nat.shiftRight s 11)) (cond (Nat.beq (Nat.land s 2) 0) (cond (Nat.beq (Nat.land s 4) 0) (1, Nat.shiftRight s 3) ((Nat.add 1024 (Nat.land (Nat.shiftRight s 3) 1023)), Nat.shiftRight s 13)) (cond (Nat.beq (Nat.land s 4) 0) ((Nat.add 256 (Nat.land (Nat.shiftRight s 3) 255)), Nat.shiftRight s 11) (cond (Nat.beq (Nat.land s 8) 0) ((Nat.add 64 (Nat.land (Nat.shiftRight s 4) 63)), Nat.shiftRight s 10) (cond (Nat.beq (Nat.land s 16) 0) ((Nat.add 16 (Nat.land (Nat.shiftRight s 5) 15)), Nat.shiftRight s 9) (0, Nat.shiftRight s 5))))))

-- The test on the resolvent makes the kernel evaluate it at once (a tautology is replaced by `taut`).
def join (acc : Option Cl) (c : Cl) : Option Cl :=
  match acc with
  | none => some c
  | some a =>
    let r := resolve a c
    cond (Nat.beq (Nat.land r.p r.q) 0) (some r) (some taut)

def KEY : Nat := 1

structure St where
  db : DB
  n : Nat
  acc : Option Cl
  last : Cl

def St.ok (g : Table) (t : St) : Prop :=
  Good g t.db ∧ (∀ c, t.acc = some c → CSat g c) ∧ CSat g t.last

/-- The tokens of one block. -/
def inner (pins : List Clause) : Nat → St → Nat → St
  | 0, t, _ => t
  | f + 1, t, s =>
    cond (Nat.beq s 1) t
      (match rdv 8 s 0 0 with
       | (v, s') =>
         cond (Nat.beq v 0)
           (match t.acc with
            | none => inner pins f t s'
            | some c => inner pins f ⟨DB.set 20 t.db (Nat.add t.n KEY) c, t.n + 1, none, c⟩ s')
           (cond (Nat.beq v 1)
             (let c := ofClause (premise pins (Nat.land s' 268435455))
              inner pins f ⟨DB.set 20 t.db (Nat.add t.n KEY) c, t.n + 1, join t.acc c, t.last⟩
                (Nat.shiftRight s' 28))
             (inner pins f ⟨t.db, t.n, join t.acc (DB.get t.db (Nat.add (Nat.sub t.n (Nat.sub v 1)) KEY)),
               t.last⟩ s')))

/-- All blocks. The test on the counter makes the kernel finish a block before the next one. -/
def outer (pins : List Clause) (blk : Nat → Nat) (NB F : Nat) : Nat → Nat → St → St
  | 0, _, t => t
  | f + 1, j, t =>
    cond (Nat.blt j NB)
      (let t' := inner pins F t (blk j)
       cond (Nat.beq t'.n 0) (outer pins blk NB F f (j + 1) t') (outer pins blk NB F f (j + 1) t'))
      t

theorem join_sat {g : Table} {acc : Option Cl} {x : Cl} (ha : ∀ c, acc = some c → CSat g c)
    (hx : CSat g x) : ∀ c, join acc x = some c → CSat g c := by
  intro c h
  cases acc with
  | none => simp only [join, Option.some.injEq] at h; subst h; exact hx
  | some a =>
    simp only [join] at h
    cases hb : Nat.beq (Nat.land (resolve a x).p (resolve a x).q) 0
    · rw [hb] at h; simp only [cond_false, Option.some.injEq] at h; subst h; exact taut_sat g
    · rw [hb] at h; simp only [cond_true, Option.some.injEq] at h; subst h
      exact resolve_sound (ha a rfl) hx

theorem inner_ok {g : Table} {pins : List Clause} (hprem : ∀ code, Sat (value g) (premise pins code)) :
    ∀ f t s, St.ok g t → St.ok g (inner pins f t s) := by
  intro f
  induction f with
  | zero => intro t s h; exact h
  | succ f ih =>
    intro t s ht
    obtain ⟨hdb, hacc, hlast⟩ := ht
    rw [inner]
    cases Nat.beq s 1
    · simp only [cond_false]
      generalize rdv 8 s 0 0 = r
      obtain ⟨v, s'⟩ := r
      dsimp only
      cases Nat.beq v 0
      · cases Nat.beq v 1
        · exact ih _ _ ⟨hdb, join_sat hacc (get_sat t.db _ hdb), hlast⟩
        · have hc := ofClause_sat _ (hprem (Nat.land s' 268435455))
          exact ih _ _ ⟨set_good hc _ _ _ hdb, join_sat hacc hc, hlast⟩
      · cases ha : t.acc with
        | none => exact ih _ _ ⟨hdb, hacc, hlast⟩
        | some c =>
          exact ih _ _ ⟨set_good (hacc c ha) _ _ _ hdb, (fun _ h => by cases h), hacc c ha⟩
    · exact ⟨hdb, hacc, hlast⟩

theorem outer_ok {g : Table} {pins : List Clause} (hprem : ∀ code, Sat (value g) (premise pins code)) (blk : Nat → Nat)
    (NB F : Nat) : ∀ f j t, St.ok g t → St.ok g (outer pins blk NB F f j t) := by
  intro f
  induction f with
  | zero => intro j t h; exact h
  | succ f ih =>
    intro j t ht
    rw [outer]
    cases Nat.blt j NB
    · exact ht
    · simp only [cond_true]
      have h' := inner_ok hprem F t (blk j) ht
      cases Nat.beq (inner pins F t (blk j)).n 0
      · exact ih _ _ h'
      · exact ih _ _ h'

def empty (c : Cl) : Bool := match c with
  | ⟨p, q⟩ => Nat.beq p 0 && Nat.beq q 0

def start : St := ⟨.e, 0, none, taut⟩

theorem refute {g : Table} {pins : List Clause} (hprem : ∀ code, Sat (value g) (premise pins code)) (blk : Nat → Nat)
    (NB F G : Nat) (h : empty (outer pins blk NB F G 0 start).last = true) : False := by
  have hs := (outer_ok hprem blk NB F G 0 start ⟨trivial, (fun _ h => by cases h), taut_sat g⟩).2.2
  generalize (outer pins blk NB F G 0 start).last = r at h hs
  obtain ⟨p, q⟩ := r
  simp only [empty, Bool.and_eq_true] at h
  have hp : p = 0 := Nat.eq_of_beq_eq_true h.1
  have hq : q = 0 := Nat.eq_of_beq_eq_true h.2
  subst hp hq
  obtain ⟨i, hi | hi⟩ := hs <;> simp at hi

end CC8

namespace CC8

def pins : List Clause := [[(448,true)],[(341,false)],[(404,false)],[(476,false)]]

def blk (j : Nat) : Nat :=
  (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x7281fdb4d04e8980477c52db650e88653d8a9d068b2d3a0d16a465b6ca15197c2e0ca841061789c9791edb5d4a8db6ba9d195e679de87a5fedc691a063164171346512c6207c0418bdd3eca598245032ea1a0dd43aa490232e14e821045f0e92436432d9460865b294165a742a2cb50e54661d0864dcf30e42126f765a721a374fb2567e143b0fc5415c003b188963a741a330e6212661d042488e53cc3a18c9b65d94b2cb4e874432d94e0fe900026084288702d7a7e3da7f7c60043a9a9378053a9910cb630821974a7058e95028dd2eca59fc50ec311104a0042d1ebbe1e29128c4ac6a065b19416a31d4a15155e28c3c93f08381f3c70b874f045be37cbd986a30eb283658aa5068b1d4a0d100a75142196c430432d8c60db6c3951b6d873a26f47805398810cba318201b7462403b68d484e6f47abd9eef87ed049f69ee7721d0a1da054307402c766157bad986a21974cb0432e98e0865d31410cba6183d4dba754921fdb0d07b61d52487f6bb41a6d873a34db0e5479e01db2866321ca506cc39ca0d9a6d731a201dae6a62814ea4104029d490853a90c10054200214e42107fa50824911b3e8bcee242201c1c0cb850abf9169db28212772e5064802a08010a7510830eb243661d64c6cfe4d28814325410a214e641061ce50ac993653a4aca13fa48424fcd7ddc97ed943193b29d2764150c420ff498849fecfa3e4e239202c1114db28346997652cd36ca1d10654108200ca848401950d0832a1941fe941093aebd29669b5d4a8d36ba9d19875219330ea65241948420832990c194321093f85e69d38013b90aa1851fe943092af00a7534214ea650429cc860990aa059fa13c90469d899bf2ee3abc32e9da0c3ac9959875942b3db284127b650864ee5ca14900d942520a8421040364c84f6c90849ed3210930e724364150c860ff4a1949875943b34f72874429d4c6085398841315420a3f99e5779f88b3e5d6cc59dcba94921750ed061d6a52cfd5ecb806c3b01fbbd7700c87603fd7aae0170ec07e144dc021d8c8fc288b8043b111f850f700876123f0a1ae010ec047e142dc02a1d80ff688bfe76cbaa49ff50970fe98683fea0ee01b30c47fb415c3b661a0ff681b8064c311fe50170ec98683fba7d037261a0fee9d400b98643faa6d002e6188fe69940db98683f8a5d032e61a0fe29540a986383f7a4d02a618a0fda9140a986183f5a3d02a61820fd28d400a98623f3a2d03aa61a0fca8940da98683f1a1d032a61a0fc28540ba98683f0a210021d950fc08743243acc259ff3ca844875974b3fc78d0490eb2a967f4f0a01261d50e4fe1fefe7cc3aa149fb3f5f8f98754193f47dbe9f30ea8127e4f87804c3aa9f83d9e0130ea67f98af47fcc3aa49fc61bc9fd30ea927e982f07ecc3aa49f86766664c3aa49fde56465cc3aa49f9e362654c3aa49f800001f9000000f20130eca7e78f8010ea8a7e000005e4000007c8043aa19 0x5587c007542030e926566e7fe932093f98bb9169c4b27de1b732c6fcdf5bb32671bc8e32c19ccf140ca7428394fb6765a970b70ca652822bf13e7fb9b7974381bb1c024c85499054827c999d3786e0dc5bbb3c6b0d41b8eebbcefb89b00703eaf5bc2f13c6f33cefd87370b1d8953fdd994b4f6a2dc1f606be6217e40021d494eaf1b85bd1f279dfb0f1673229ee10a8865390c1fa6b35cde018a6486a737d0ff3f63eccdb8b696bed5daab356d4dc191b49696d5759d7761c31f90cb8b1b75d3164036e8d8edf4c1d1024f184052a08419e02994bb296678a01d7c26e5c98c9aca1e9d2e4acbaea38653a9c1657421a2cae8634557e2261d4c64e2000842067fa508648021881955c314c420829908417dd57c5da73a2c3acff5768ac85afb0d6bcc8da1b586b6c45a0bf43380dc778020884169481bd07860315042086e238af8bb4e944b248181b74cb04480a006329910a4000194a6c4318c8208651904169f68fa4acf2f00661f306643a210e7927cd585b0766ed39a8be00021d0d4fef2482340f5fb64c424c1094526d3f49d965a731a2c54e6344c8e7a11297c293275a7d259fb1169efe8f23b84e696cbd82b487a857134ba51048cad986a3c390f8cbb296608fbeae194e8305de00eca225680ca65183438bdb25f53d305b8632dc39d1d9ce80a864107b64c824cc399049ca7d93b2cb4e6547e4ac3194c60865c018c62107e7ec819cb3c64ce4818ca4305a90031d3a95198743093538632994100c653430406ff00521023c400652132018ca487fe01b32e7e85e06ac41ec1a00c32f664c87a7dbf1fafa2068641d372e4864803290b11dc0194844803b2909eddd8a6b843a34d70854698ee4acb61d3b64c864ff4990c90a743283971b27675d3a4ecd35c195198321092dc0629084125f175d0a8fc158f3217fc570e435018c8420cc3a1949c6d743a330842124500a742183ae9d2567f306003cc598bb1d788501e076001b728661d6e52c865c3b41cb8d94b2d42214eb729659e194ea105de194ea5061d6482cc3ac9859987510927bcc3a9049dcb92093b9726124319442087018ca41069d2e4ecc632ba195100da73434f7087469cee4accc2190c9657321a3f037b439000c19c503195020e36d3ad17cca7d94b3b4fd2964329d460f2fd4fe31f47a000d98016cf98742093a393d8e9d0a8be78e18c4210797c6d942a38daea54597d1ff6c610b47b00ca86105f3e7000318c860e36ca1d1c6d753a3cbdeffac378ea2c7adf2718347d5fe542908c651bc7115c5509c751b8740407aef40dc4715c3fb6ce087f6db410fedba83a4fa75389b4) (cond (Nat.blt j 3) 0xc29ca0590a853282d6c2a4c860ec0012e64e71b65ce8ff81e3bda6d6d959db676c2f484864bff09e33966f6c3298c20a3d5e52db2e3bfa0e7b534a535ca151fddba1772f59ee385706f72e5524ee5ca049686012e806591b10ba059637521a224521940b34d72a547f32ec5e737b6c6e42144f230d1804ba099276c64e8366e467ed5c3bca688d30c1b612bc3d872a3f6f792efddeb9d722f1dbcb77762ecde43ce702f3dc91a9e9103cd010aa07f6e1c11e6c8330d0350af00ca6342194c63043298ca08abe4001d8c84a6532dca593d7781932a0d17c4561864210509e1eca151c3d752a244cf5fe99d539e60ca843048595028a21184c7dadb3bc0742ee9deb73736e65f0e194ca707670076531244f7869cede8130e64324adbaef3865190c1d03175d0e8e2edd1d1246543a0d851feb4ed1d537c774ec9b2394734d89c93b96d8e71d9bb67af3c0f840108557cfb5c0814cb00298c94865310410ca6218204c018c808803b10890a2610c824953a65b84b39404138f21733c758551098d028550387d49d13ac740d81ba3b2754eadd8b766af2c0b8300c84d674cd0dbe986a2af91d9eef0160f0feda58300006dd301fdc00bc00a75462ac06e5c2d033990681b054ce83c0329442088e805c1c6014ca2e7f06e15c4f1411cf8161182dfed8ea9d4ba2734e39b738a6b8e8dd338c618380f040111f9504710e92636471eaff41a6a3d35c995100a6526276fc7edfe7cb8e93b34bae8547d78e3e7347f66748d49ca34e74db30744f995b0e05846051aeed3dcecbfd09c8370744d41b23866f87aca9860283c134bcfc0ce42496f5a53ce2ce2ace0fa0b4f6c6e85d03996f6e15cd39d7fb8053a1a1b8100501807076ca188078f9c046010881c3030715e688025799ea785c8746015b21287cfda9b6173ee79cbb7971ee6187f6e5c104018080280fedca821fdb8d043fb7160e91a86b1c3903462e9dbe36cc1d1c6d873a38db74744a74de8ee10a886d19041fbbb8e722d2de6e194e870429d0c608043a119008742524833040c010c84cb307207aa3d073b81f8b43e10bfb4b45708724366610c4248f3a5f29f64ace31ec95963a721a253fe0dbcb57712e05a5b636d2dadc2b82710ced806dc9a917d8f6bdce46d1046032a1da0e546ca59ca7d069fc018a865042a10ca0b2f84420043a1b900984352b475378 0xd32e4a59f976ff64b8670c610c198ad17227c57b73a61a887ee30c10fdc7683db8ea92402ea50c80654a19edca9493db972927b725024f6e4a0c90fdca6821fb97507b231d363a8d1bac986a2c38ea1442e98420fc010f22342a82106a2644489507a0e420bf992ef87e8c8b0d2f2734e6dfeec4300bc7f1b952a92615e0e1fd96d0795b236571020ed400da943201d5286772a5024ee54a0c9dca94293b952872497875940b39af65803b28090ca6508313a3c1e1b0e430428f9bbb1d4a95137d33a5df02a1cc60a613b98ba9051fa3e1aba982a1dc348757731e42480102faed59abb6c027c470bc5bf216f241cf33a0f0a528164f107075321826bea19084929c97f8e21bc318c7876150a61042a14c608029900900532113701c05bcdb29ee582e04539421a3f15c1a95598ec750e544c725c02a14c88054a9b1ff131441eb71fe31342c85b09ed662e82d62369690d25a8144b67843e37d66f47b1d429510a76f6c816747f660cf5b153a8d162a851a2c4ea6347b69d524e12146502cc29ca0d90de1e6fc6da73a2194e650668327510a3f0e410e42105f9b600399099879432a2d8014e6487f1b2301fb4fe930c40eb21e230bc1d810a2008061176c654d0739543ef5040f04ed1c43f85e06df6f2df5b0ec1583767bff7a6f858160b41c9c1892e19bb3865c0d29584f40363f243eb1d4ba76aac1d48420f919813be31a4294a0d932a941a244b07fc864327f09eeac31c842080539931c7d852a34f72a74761790ecbe413f76fedb8ebcd89d4c28d35ca9d1622994a0d9627ef5f8bc560f81103aef73ce6dccbaa72efb8bc676d6cf24d802990113e748f650c824b5b837782bac3ff73ba60c817012055e8f09f83e2390dcb854934ce4dcd39774f72854599f2084fdf4d70a745519c686cedb9e2ec47c032235c616f1b61ca8fed1d63ca7ccc0d5c302dd8fa1de3ff742e39aab3c3e6ec64212641c936d732f686e778d0e6dce363a751a2cce71b2b9e6c6e209d763acbfd8b01d6afa5f1bb9602bf1f2b00ed9452aae75c5351779a81e46b6a6badadad365716d91804990996272ac25b03ed94329343cb3976aae61ccb9a7ff87fce25fbd65803a99397e7fdb756f2dfabfb75efd9fe3fd782f95807f4a299762cc5decfb950a9260d8112985221ee5ca1c90a942182015286842a50ca0c6b65a943a3da842127f908424c623c0350c94ee53aa49cb9d43b3f3d3dc9951a7b952a2643281661fd83630a8521830a72856761790ace36c29d1fe8bcf732dc86502c90ba9851)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0xa96714e89230929f66c07159d80f7c1829971d2cf6e4a149edc74092708f1f05e4f0e7f6fcd798f37a724cb8b8236012842a4dd5363a951bac752a3599842fe9996f3866cc8f99f36e7049391730e6d4dd98f0a08096dc2f8fd79fe79db771d881b974d072eba62c87f65ac12a2332ba61a8807f65210feca282183cb2194a85e45d163a8d1c5c3fa9860eef4cbd2967b5ecb6a5d63a1510ba621821744210451fd2134e5c4cd9a12da0406d0de81da723dbbcaf93b8f3bfb3b1cc77d1734e40c8f99f2ce6948599901199d86b9ce040dca64821fd94d0408cfb65c94b2014ca824b3fdcc3a984932416ca6106f247cc65c743a21b94a307d98053a8911bd6ec5d0e2f371813b2e398d1f9ea574c198f0fe9a0a61642abe759071e656cab987302635ab86e53b4100ca75336d8ea745a8174ea707d1dd3e4a590dca538394bd29646f086dc62582d94420ee30b632082c481616ca4106adfd4127a4e46e96b2e25142fb45e1be6633af5c034df29fa52cdb63a151b6c743a376f2d85b190c10b6210823db098eef9ba2d48c96d2ba524a896126257cb59f72ac60ec934a7dbe0914a1c3fb2ea0fe06e531c10dca65821b94c5069add4e8e914d6ea546ed89215c2dbe5395327649c9191f186544ab92b313b09e1b96c5049e5821b0ddabd8625abdb9315f2dfa52cd363a151a6c743a2c56e83458edd0a8853108410a63218364c5b03fe4a9412524645886979f898d818f818ea210402dd4488160dcb51821a8b3e468bd27248454937286435efcbe986a21b96c90402d95049ae1386e5b1c10dcb76820196ea6625ffb004146ccb5e94b2128b05f12d8edd4a8be0c2a6c943a218ea6504298c820fe3f9da245fd28632403a50d4806015f22c758a864306b4115f48c8b8893fb77fabec0dcb52821b96a70402dd488805c299100b7532230ded85a008753720888814ca4104adce0bed971cca8ee3f49d9f9024448785507f64341ec875492d4da1cf9e1cfa1241c7c8911cadcbe98b2f4696d0fe249051ea384748f92061f4668f71fa3246410df06e574c59821903f718a087ee32c10fdc6382543207ee5ac16a3d21ed4f81dc35a165cf06040a6510835879d93cd1e0bbe748ef0b6a57e4e9b1d0688bfe5185705d328412c657420a258cb8e85474dd67c4315e3747184f2500194408803b080900a65153db8e21242e994a0b2e4a15165c872a2ca58e365f3f185a908418e612ed71d0a8ee3f4a59f86e315a4e31ee3f495965c721a3f0845f8cb08a1c6c78ea3458b1d468abc2e9946085d318c167d363a9d100621023ecdadf6e4a1c9 0x79d85a990c116cf8010864a7f2da8951e7ed25a4736ac03ad9b600b532421eb00b5c843a26f20c3dbfcbdb2e4959294c4bef4a8b40a954f8a7f0032a0a17c2de7806f90679d677aa64a000b38dd5cd03d5eaf94fd2767ee5a233eea1d3b9ff41e78d3da6b50a9e4f5a6347691caf53cb19e097c0074f9ff73f48f6cde386e3a841875910b3db922126e53246ca6710e43a10fdc8e94b2af67b720fec76822c713a6c843a39aec187f6dac10b54318216e86306d771d28e3a749d9fb6a9ad24a614ca8b4e8a5f7e68b334189a8471a0bb820580a094b9794d6e8747e59821e4a29b5a8e2f4e829169f0065310200ca624489f984e3a5506e3a9c13041b8ea305270726206d318c14e457a9b71d6889068c87e313427652a9c936a7d524a593aa784e8a4b4ae9351a803fb700f606e54341ca875492c7a47461200dc87683fb90a925200dcb868201970a6448dcf986a3fb8ea924400c7dc02e59188065ca199c278da4317c172322ae5bc016ea0440009c372d420e4e0800ec56ea345df7bdcfbbcbf9ff8ed1ca2b3c685c744812ed797d813ca8e514a1532a634c2a3743a8b4fca2b462320008a1774b33817761cdfc40dc651821b8ca70741ae303c4aad5ac24dd8800cb7432d9c495c032d944ca00174cac42e944209e20e0b53108240ad71d0e8fd832f6894c5a1940686d92cef1ce818790b00194e666971cc68e0b0feca582f3d13eb39732d6874fda1342e77cc1a1128b1fd8ace766f7b86e5b2c165b743a2388f51ee1b596fd276596dcc68fd5d3828550297140e84d049f1330a9a118a02b8cea8838b9ef722d3bd0fd953b11d7b5eb75a315ca0d163b751a34d7283443718c6086e530c1fc0a631082704878ebfdc72d672cfca0523246c042785aa10c102743a5a2fc979392624d5f73cef63c752a2d3a1a424ef05c80a2799feb19f13fa6fd4d6a87469ae50e8c6e92aa73fd6cdfda1ab79bd673f5f7acaa9f93ee7a4ea9373b3f1ee9841bd349233043a3c976216e398711cfb867d4f49b7376bc63a542a214a843042950c60abc0250c54a0646c794481c1701cfb7deb3be18c174ea306c972db1d4a896793ef295f29669cec9df3563e47dab01e012842e49f452e97252cf11a4d0b76e3a149ce784a5c743a216c621042e94c60a1efb4a0c7521835ccd7003a9901da0e11d269f6dc939af38e) (cond (Nat.blt j 7) 0x19f57eb2d346a22273e367bbc698063db5951c1d36429d18a3207c6a7f9b592a996329c542a8d61ac7594aa1636c9d3caf906ba9f879e045f801cc3ddaf73b0f4bfd3280196eae661dd1681fd9670525de088e33b29d524d3ae4259ca36100661eb3e6a832e8d530cf21b3b327dbde00ba620828f627510a2ceff55aff5d69bd34c1fb91c8565b877d364c1515170432816585d4828d36410d13c7fc2d3fb0f5feb2d5ba73606bcd43b0161ab7d6da9f1cb18718dd7adff72552480654a99fe001bcefbc3e3747b324268c00c9846262cc99e1fb90812679afa86d6d90a745c93725b6d0ecf214a8db642951bac852a3720b54b621840b31c203522582cfc8e8e1484c5274590a3458c9d46cb1b941084c6cfdd2b655eab94b2b9d79ac5582884fea119630b6fec88d8ac3b647cf19af412b3c942a36d928546eb250a8b465d772d9bf644200a6c852a2aea18fdd2b75599613f0840599084149745928346b1adb840c80ba6328394dc8767f69adf55aaa52282d95020b307824cbb3c0f80ca701907acd49c8734abbf2aa4159eb6d4e9271069c5a0f08f1533e05b290c100b652421eddb360ec20bfc9e8ed4b835d7070032a18c1fc369bd68ac358eabd698d701c1783d984d1240b1d96ea925d8960372e9608800174ea24e7e8b4a68bd64abd5c7dc78510e7bb2e50e4b4671e275f4d43967a3f15a4f51eae5629cf331720771d3d36aecb94192d598f4d3982c0920a17e8b44ead560a8f310e59f3053a9841315410a200a62025ab12e71c178a178701b8725f80d0ba575567fd05a33486aed3da1f55aae53faaf52e0a63af4a5901e69447d45c5910034215ce59cd63af4959d5d717c3da1e5bae4a5974cc397b2d3774ef9e13ca7a471d0f1de8edd3779d77fd6683d03a9754e07c5053ae4a590f6905b64a1d109753f50a8fd0483ef8a1d3ea82524aad53aaad12a35522a8544a11402a7d52a6d4f0c4d2351c8f4888a61d0a02887a53d5e840dc75282642215e4088309b214b892170321cd09bd34675ccfedc92093db926124018c0af67f3c15eafb38538c2a0b82c5e476a7d9e1fa18d6e9927657f39aac00632113c07e514aa0dc7438243b1d3a4acb36 0x2aef012c3bfc98bfbb6dd0e4dce627431a3438e9a13b55ff458cbb579ec85e2bad792e15e187146265734c10bf564a1ea383f7d1072631e158b7fe31a1ac00e8642402dd0d0c3edb210e88bc2dcc8608529884136762a1903cf1ffa178ac85dcba977ae158ab75786ca5dbb1944a5f728fc7bc55e89e9da1d660ecc5038c5018d75aaf05ba19415250ba9b4260ca6036d94a0aba652731b269acf182dc8e93b3194b6e65442948420ad27f56d9065444d653fd9afb676dcdd2bb162e720231eb00029963bc3cad53382994860d8665b732a259af3fb8b9f74ab2c5edf1535ba151ff36e9d869b862b731a337b6dfa4ecd02fec6e55cdb0722a0a532082aeacb52dba1d1db7e94b3fb8dbbb8f6f6e5d8db8b6fec4dccaeb736e3573b836d6ec07a60f43a25350108948acdc9481d8c5de14ef4dede70dec5f57ac7272b793d9f98010ea406c9c93859432a31fbd19bee535cc1d1c27bee45a8e0c2c4cfdb6cbdc9b915bee1553968345a1004211996b00fedc62014ec626208b714c0261cd4cb6831940b34a8020c854fa190849b7c832a3b91e8767f64b1d6cab45b9af96fac05c0b7f6e2d85bab5d6a21253cf5c2267c108d8b7e3f5edadb9b13ab56852a47c0190eaa43b21da0ed3fb21024b676dbaa497c40098282b5005d42991f79eedf214a886db90c1d37a8f55d8b27feb96cad55b7b63582af5a09e7353fc1c735a79d35c2951a3b852a21edb235f1241d65be429d1ad7440db732823cc1dc8b4c8d7fb6d91b4b686d6da3b635ced9dabb656b2cdd599dd2beb0c18e199d8fb98503c0732b0dcba3820f0b75108216ea41042dd486085ba9941fe3f0a3b752a30cdcdde0330a321082c570a3462938ff00db632836d92a747f62b0d68acb5a6ad16a2d3da0ae163a4c00fedc4248c10cb8754921b70ed07b6e1524fa3fec9549264cd729836d8860fc16d92a5458ee14a881bfd5ecbd9da87656b9d6fab7662cf547b23666cfc32c69f0e30f57e5c7181b8c00a9846290c032a514ab300ca841292d29b607cf727f92ccbd65c9698c6a8e26bce28934f1fd7fd4ab459ab25666a1588ac560ac9d44a491a6f9f17c9e710bb1462af37761e02c516f9af8a0f0a998c0e1e508688be9b21c68a63fd16cbd7fafb5211c641f85ab091bac9c7667e01fa2595b1f4f2))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x19deb319eead26529d7140f9e8ba17fc7ee005b299c04043f63e0b9573bf0a7005319217c0b8532823dbf1fcb7b63587971b87c932a202b72790ec822ff6e06681f41dbdf817bed81fa0f5016811cb81bec3b89c7e874fdbd9e975e3d67e44e1998f359cbbc39734b7c1da0bd01af1261f5168e78785bf7e17c8c0971323c36ffd1baf7ee03e82f40dbdd81ba0ad076f6607282d405a79fbeeed8f903de1bbd3d96eb16539a7e070fcbd96965d3e7bb1fb7b5d6c80500e9de87f9dd9e4f0ec1d6af0f92a745bd86c39941c5fe1fa3f819408a0a502af6afa40c504a8357ad033413bc2b810057c7d1c33fb21524b8f0eb92964c9e8a73d8cea762b0098403328f90c9f37afd26b4733d92e6700ba63136b86db18c13600194c808f6fa6fbdaf4bff6f706e9c01d036803412a05d04eee6fadf9bdb56e91463b57b5e41ee173f709cdddaafb00eef03a18f2acd06aecbc1b6ea7058986db29c107e5e6b7f95008f71d1a1327c509e360f6d908547e05df8c04503af06676c770e5461f4c6d4416c1db1db90d1b85b6fd2566eb7c05bf9b9f01775f00f7db6f60128155bdb21ac16e3cb8dcd8dfe43200e94253a4ae703bb6c06ffebbdf6ee3a71e89159aa1c90f8057ed732d85a0162edb74293db6e81245d4af718ee50a88e0d0ffb6b5579a50d6198dd0868e76007ffa5fcbe171af25eab5179ada58814ab468be463caa76dba0c94f424a8ee50a8856596ab8be5dda9fef6594dddef03ff9be37fed1de1bf779efc5feb4b63a90cc6d30b1673a928edd0a8a6f30a64324e3aa0630051d41f8fff05f5bf11f1e45cb7c35a4d26ec76e8347fbebe77daef5680ca2b6fed75b2dba0d15172398dd7afee2f85f2bd56f2fc59cbef6d2ed5f1be974ae84ead719f160553242984dd47ba58eb3036dd42086dba8c10db75282e09c338aac5599015c2bf488230c0dc0db8e94b2f98392953ee345a00a532434b6e854696e10e8a00e99cb7f297bed15cab91742f4dec81edad51bee89d5985161003a4c94ba3b7c842a24f674d443cc7add324ace060db74382cabf99bd763ecede4bd564ee5d819a1a7b24278266501e5b6 0x20d51128957e505d448a25d11681144cbfa834a1d50c2ae09818387699f4fa8edd6eb259d1b5f8a8a716d1d05d329c1b5dc8b8d0053a911e75759287449e44c308190bf3ddce4d1af724dcbe40b7d5e6d5d98f596654a8347ffb815a1fd11a88f7eb08742ba1ad102a908415b125615ee59e2368704f80eed0ae19de2e5d4f928744758f3f2594b2b56262a541a36f955eaa0dba5383aaa1db5643d52b0d7fef7f608687b7cf7c6046887425a1dd10683f7db7a60c6ffe0f28857d70575283a23071f6e42a49e8c4cc658d3f057ef5ec6e5efae99f3b403216463857d97dbe2e65c0c4f0a212002a148885b90841ca4186fa787c68d4e89f81a299e76be27d682f06aa7c853a2ac3e11ce098520acef0c4174e6504377c11a0ede7779a31d2be068eea0ffaa0f2849435a1ddfc40e5bbc7816172ddebad5e1b74a507b01f997590a7442974ae85b8d11a53437ff6c03d0e6871431a13d479b04c0eb10622faf61ec4516a3004cf9728d32affb201a861438bf4837a135ef418d379a0480e30f620fad61ac3c14e67739f036e98e085d318418a18f18e7828762a862cf61ca8ffd17ba04a865402a1650b6869433bf0bb90394b01c35fc4d39efa0cc1ab59f2ab7d6b9a1c2c6185b0c7d2ac5f62ab6c2430560e04511ae43b7e60b81d14212d4d92a7445887c137672f04c108197fd902142ca185002855431a15d06a8417c10656db140300b309614fa157bac53659aec8000b63243f80b89b08a122eb254e8806e5b019ecc083036e8ca0e5d3aa4932a751a3fefde5809a14dfcc15d08e8557b3033424bc18680a03d813037c9aa1de263cba85492205e2bcdc2bd5dd3e4ad90dba7682b9a6d5b6c2951b441481103eff9a05a841424a0f509af8a07e84b79d01d4400028d80b02010b753581847e652fd9a8d01e43d85bcae07a005face02e7f60cb07ff6607e82b7cb01b423a0ed09684941ebe1838fdcdf5943e663bddc7ee8980300008b6d34810381d875763d26409e7162e75d21c43fb99be01abc06dfec5f281ea0a5f2400508a839424a11de54065e640edf04d8187ce4f8c) (cond (Nat.blt j 11) 0x8650f60d6185b298c1bc84d6c807ba1b09ff649949a8cc9aea324eca014ed96a0ca8d3641951c87f1e684f421a2cd1ca8eb6d8a6175da322799ecd479a7488dfd38155c3fd5a6a7b7c46a3c50d28c1477a38dacb42905c69ed418960d49380ea59925054390c1f85541aa1251728e9444a3751be8eb476a19517ad81402d34d69cc14be6d179766bb67f249400642066614c424d7bd86b470ae1c1fb0ed07e531004dd85f43b3b93e87642dd4c608116e9f616c8b30e48a905226a7c932a2174e4307e0d50ea8c946ca2d51968d7428a22511ace11874b1de35a8343688c0ab4eea88ad481a855fbe9597bc7d264c8c5fc0194e8a6a980652a090dba7582174ea1042e9d4a0d2bdc5e94b2f7aa5786f1458c51fdbf1c01b96a069d324ec8dbac438eb97c03a18d1168bf41fa31d0468b740ba28d0f68b9462a1dd0569be8179390621e38a1e84773cc2811831b3e71933f95858e99db006eceb17e8e11143994f4ab777af6452eaf7c39bd6bae8546737c2fa00d18681f459a21d13e87745da20d16a8c141dbf0b0705d3a14107cf6da6f094397083a088e6df3c1d04b37ccb237b0bb16eb8166ece1ffac05ddbb73bc37294a0b678e00a532038ea45fe3beb6574aa1de3730ba530834b908746a974a98dfef0f55be4c31b0b70286ddb926326e9f24ecfc3da1cd0ceabcf2a1d461e7f0e286579eb4687759087442950ca0d3af847454a26d14e8137eb023455a01d0f6887439adc2f072e419bc077e118f932a09906960c8e7cdb476c2f4a59d796b37e8b75656cb1fca61edf0051b39629cb53ce8c8eb3e1dd0de89944fb30977b4d6db0a74671cabb25b7af97c33a26d0368a37ff7e60d6895450bf7998560d5c63ecff7e8782b9d9cd88e4d111c45494b0324e8f7f920fd1d4e9e7f07a891432a265032ffa142fc20a289344fa1f5d04c82a068e2de67f3f22e44be45dfae566b5a38b27650fdd3c2ba399329ba1598d6f91cedf546e652fe54e0ae572ffba07288d430a25502aff2fa423d136879432a00513ab00a019389719f8fb8eed70b2da51bd92b267ecb3d79248518cf235dbae5dc9ae4469b70ff16dfb8321eaddc5ad8b3d752a3c5be235 0x113410653001a52f6bc66f8db7c5ca31521a943464a48529a8ed4a8a53d282945496a14c09936e9e31bfb80623512c0c64bfdee6130212a0fa9be5ec73b080e655ba80cfed0035dced004a99295a4d197b2eef8a9474a52d29a93d4a4a27522a91d480a4a5232f3f6810c0188e0231dc537d6fcc44bc2c784f775192965f9c8ed974bff0da005421025800a642470700429929a5c2e8c860d1e429513c98daeadb728e8f4363a842a3d6c8314b6ed92fe25d21693b49ca4ad26e9077f8ee030766e386ae1ef9c9205ec346773ef4c2908491e69bc4f6fac64ff92b469a3dd25e89349ba49d22692949aa2bd1368e7475a103a3fa3a87f7acd119bc2fb79a08e4dcd87348149a096efaec965a9ad77c0ba7438334a67b0dc985b0f06174b23b0bee5ba74c92b2b8f6dccaa7c842a378be1bd1de927441a42d19692f48fa48525a8e3449be4710149edb736f61ad086b64a25d601b96a47175a486dcce2b05feedef302ab74addf9ad5704ae02542ca0a54a615de1d6bae874561f1b4d61908aeb7fabb577be2150fa91b482a31525292748ca37511af61b83c36b6d8c32a0f50c92da2af74a47edbce0afde0af5db5e7b3d611ad5f16d477948c2e94820dcb9d30a97210a8aabf87f45fa44d22e8ff491a1ad0de91b473a45524289b6c769c3bf31ac03af5670c4964f418da756d0da585f41baf922b3f46e648e5b4b319d367d72869613c95bcc02d94d085568da3683df3a31b3e17d1068d348fa38dfc22711a439befc792efd95be01ea93a6c842a3a5b6debb957f1b691348da42d0ee90d48ca37d1ce87f467bb3b33de33871790cd9be0436d70901550f5ce6799598f75017409bbe8a79d614a841065190d2a051f456b93139dd642151f887467a2ed1be8e3437a44d206911445a1dd20af3f58c600d48f54f3805607d57a63658a2c89c36e9920b8e06507ae4e15574f17986c2c36e94609af7cfc9eabd744aedc92193f4b535d3e4959520029c848dd6419510dba2183f1ee8ff44fa33d17e8ab469a37d186903479a4051ea877433a15d67e317c7d003d0a9532820130a6e6b1590c6d59abb076fe369e81ace9b9b23049442c6c8ba67d6)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x4773c682e8152bee13b056b1848d6a56149493a1db9670532e3b6f2d2addd59e439516dc2dda42697d04baf38a9ce5a511d06aef2f2aee82d2ba9594ffbcf3baaae587427286336aa0a748ea50da2364b64c52416fda75492d92d8613e3ae4e8898d95911e3ae97cd9a9b654a887ed31c1f9715374069f74a8a755bc232fe4ae8b41599131af9d34c749fa9169992cb806cf9b78c95d90ba8566297cfdacf1dcdba7fd3fa94b4e5a73dba1f141e8396b69d7652cfbc94bfdb2852487a1495dfdb28125f72d049bb750a926554537c206c3a8bd16a2b064390c11c1b753ec9951377db3e8767e7b53c294b6a869d2769b348709c30674c37ec969343fd24a95032a4356e5fda84325b93e44a73c9ce9f654e8d36ca9d11bd103701db4c5047b34264cccbe78d36a93554875d721115993261e5d8e6da7642ea1d97fdfb84f50eda7683fb86d5fa76d7cc59f9e1c9436a1da0fce1c5488bf3a29d34b7ba42eeed43aa4921e876d4341feda9493f1a6bca1a6f5b21374e00faea2106f0a3c2029bdb9db64395100dc94321bdfcf9b74e1b34262985432e94a09e5e0cb477bfdb287240250c94829450fbd094a615fed9419258095b8df3569b75680bd66cc45d6ca9d10cba3283f2e697b75e4434a9b15de43d0a210d9a97ac82d5215410a28432816603004a1829009410536fb2a544d18d543b72da08dd45baf81db74d06eb654a883d432e88608d3e3ed07f3c9da67533e96f4b5a355f4deab2e3656c8a315abe005d3a99dcb75492196e4305cb39a73cc3851ab87cb2a58518a89d5490a15852d1f7c3269917721d524fdf069a1db8ed07f707da1db90d07e57d478ff4bba61530ef6e7cc59fedc949334d50f9c2e2e9afbe17f4bebb70ea927ef830d0edb7683fb83dd0edb8683f296a60f74b1a5c52e6f6dfcc59fedb949226f397df072a01b92a67f7086a01b52a67f7068a485fed95493f12673e57d17693b4aea5451ae94f47da34d23684b0d62ca4dc3387626d1434188e985cb259b60e69e066f6a0420030434ea14408ad46c57592a547e33522a95547aa5652ae949468a44515292943805c39833fc2ccd39a96bb2248383708c4aa29b3583014fd5dc17b5a4054d92a547e1fca8a51519a947478a5552a68a1492a18c11c7381704df31189002dd8c4c6008536419d2b423d 0x14f6a3d4a8402820cfe203ff09ebcf867a6756c924d227cdc25af8325092abc025084cc01aede9b9242127ed9e60f9b9bb7e2476ea0d502a737f746e920f482590df94c1cff1fa16adee11500a742426dd0828bde86262f75b08547e1827d7874f6a3d537a9d5f1df2680fb25ae5cd2fed8000d00a8af413b9fae1b36c73861d43d418f77d23a9b54f2f6550c3a5e53069a77e9ad4928409e54eea6953aa34245548b46256f98845d6c29519a16d7906dec71c2b11f160f0a99d4e6a4144804232494bfd3c8dbbe23129a1468252ff62fad92302d4e5020e00ba21236db2a7460700b621621db6c307feba674c721cdfa6dd0c0eba88d376841f923ed002e98c8b4e2c16e99339949a56eaf55ca285fbe86d4caa6752ba8cd081f013a14292892e517aa6d942a34db08547e508424e3ffbba2352bb4ba5f507a9454badae7479cbea28d2a112e01979f5e32aee106db2812286344fa3cd2b29954aaa84b3c752a3fd5d0fa94d356a23526a96534e80e342f289f4a8e3dcb2566ae10bb6df1aec6046a4f50be876d31c1fa1b527a13e6e95d48e9c3524a95540ea0b7c7f20525f4f69eea3652c97344ca24b96d852d2cebde00532132be8a6bfdb26524c0a00ca6484bda780dd07e8bd96a10e893c3b69960d67ea8f3c4f4e9b27671d364ec8855710d743b72d609797f43b4e90546299151faf3cd100a8cd4729b96bdb3f33b15f0f3dfdf3a15c2c60e6876d29418c28ec2027d2d6861754d716469af054a174a6506e1297e711f449ac422e861447b76b9f6e498849883e7b5b5c14b794bb08747f3e7f53eab50f4b5bd611421012a794db08745f3e8c545ea214f8a795a5ef3f309f4136c30085f943219375b08747b63e52cfce7452a19512b2ba274fca7449cf8b0ebb29643b61da0ff6c2a49bc8753219228eeb614e8d36c29d1c79c2c41bb8854d7255043b1c7d0da3ba0d509a78d2df1d7652c83d6400da883471ac427c53d24da4fa6ee39834e7a82542a9635a7e7dcd203de9d8c49cc23525694348fa72753f29a70f3a4bcab382fa134c0adba0742721dc8733094a31d19a8bd7cf4bbe6c782a5b852dfa2e83d0253d09a5bd69cbfa845) (cond (Nat.blt j 15) 0xfd83b58160c2d92008cf4aeafd584ab6d9a15eb5d07881ab803b21890cb643824f832dd0e0da36e414a64304fdbc3919af58afa70fcb983a2aa2db2b69817817d42a44301620cc4aa83edeaf9017cab155e6aff532ad80c0c97291b54021d49ca134a2bcb8beb79b79c31576a1e5aeca599232dba1510ecb53823ed45a9e63ace0cdfb96fd2564e4bf572ae7576aaa59621023eee21ee8b54b769533b92db610a8fe484baae3577ab0547a9bc3080fcf5ce0f1d02b8db435c22e2adbfbb0bbd8cb75d94b396fb296432dd4e0fce0a172fff8cc410947ef16bab0d2aefff1c00edba583f7c6c03b6e8e0fcf1500edcba83f7c592ab54b2bf3c58eab76377ee22d402e9d90ff9744aa1d50ca90239565a88557aa8d55fab154013eaa056e30978ef9ef0e38241395f64b06b751039501a26851bf18f0a71519f33de44d3cd94aba46b87d50d422529d8e9b2567fd08b6c95445ffbba15510a8d5572a19563aaed43ab51643c7ac19df7c43dd848fa050355db48e125190ebb236527197a5a0d9d97e9981e5eca6d832a3f4f6abb543a8ed56aac14f864117b93cd19737f46278c5484b2b8ed42d50820fcf039de790ff23a03ee89740797d3a6c959ea56b94e947e8cd566a7f5284e6abb555a6c2ad55ca89d4f6ae158facd9bf888dbd9990b96e638c02f5a4092bdbf7ab20e55e9cd880bdd84ba3fd55c76b74fb2765b11b0a07bd0cba5082014ea044357f6c8849ba7d91b2014e4204407c3aefc9908490bef6c7c9d9bad832a3f532a9f431bc4880a68dfa9d54ba995aa12d0ff40fa1850368177ea8d160c8536a5b507a8848e99d1e14aaa85436dc00974232a38a3465a60d2a7ef1410b457127021ce90e745206a3a3aa9074ebbf3a3631d4db8f167660ecf9703bfcf6f6793df0e1cf51b4721a2a62146fe572c147aa6d4a2a4d4f03b6d8e08af2f0794f43bbe3a3c89ef162a60f3466a918b332d421510e685951d796fa0f62726144aa55120e0406b8e91d49686eefcc2969a9489afeb43753568737a727892976cf342b57741db94d07f063a23d42065d3ac1c40ab1c9434a1b5ddffb64824db653ad1b6ca73a32422a4454e7b2564081cd0fa87b7e3028953caa1d (cond (Nat.blt j 16) 0x428016ca4e7de014ca4e51f148204ed9f47c0a5cc782a384ffbce28dfbe95eaa56dfa53ca3e72c6837efc60063efb53a6047df5afa5c63e2465bec9d9f9b3b74d93b3f3f6e47fe71029ee14e8ffc7103cb7c389e5ff1fedfde9af1d602ff97a5cb62a3f297d3d1dc3951fe8e000befe6fbb8beffcf34bfab8dafe4f4b708547f8384fdcfeeed75ead17eee575aacd7ff46d2c73fb674cfbfa5c617dd8ae95452fdd1a96dfb7f7637dbebbcbeea573aa737ebd500efd7bbaabee5d872940b3f6e2ea6fb67534bf6128fbde3ec1d1e7447d82a3ad28fb955c4aa3dfb0146dee1f1a7fdb08327ebed187fdb26327ee0d6fa9e17ee1d6f6a7f7eced2eefd78a26e38fb7b5baa75dfb734e9bf6deae1ff803b72960fc11e0ff2dce9bf0261db6c507f2c461f1dcd6bf9c02a1cca0fc473aefc17e7df64aa517e0b865b1041fb27522bf63aa377e4f7bdf17c16f83e817fb341ff331d7eb125bf8cfc7f6c11afda4b1abff400ba6233f52a8e37ebede7df532803b1009f9c66ab2f4c0bf38bfd4b2fd48cdd6232b546a73611e73cdba5fdf45f546ec0cddbe19aabdd652b2f609f898d780c8988b5472865ba94117a992edfd7bb98303648aed5e6d1199ac8d64ab3154fae4b4350c21f12fae8070200621f741746206a5b7f0698db1ca9e7709a4572711c6fa2bb2dc1951b6d832a21db6cb07ebbd5d6a7753dae465695148acd5f68d0f129b918cca2750032101200a864075f10345edaa1ee9a57356e676325e9efd60d43a2ad592ab4646b17548b8c09138abc5bc462e3a321410b39ed10a0153229a093d4568f372e50864e5ca0849dad0468ab7d932a3faa2e0d7a6b58cac355a6a876f0636b0b6e78fdb920b86d248eed6aa466567ede6a2db654a880ff626af7541b7030958aaa9db7ae7698edcf003661188f0ac7f6c204947e832a8464527ee0c431bea7d84aa55622c91af1a303587b2f4facc0b155828cd46ca6f1be9e13d1e82524e865ba8c1fcdfc3a53aacbb8648c51e56e9b256466a0fd 0x7f70e16493f71f197fdc8c145f39a3fee1cffb819d4f9e3e201fb8f844fdcd7fdf2a9f7c19fef833fdf297f9e4cff3c8a7ee453e7097f9654f1baaff8ef67a3cd7c9d28af81ec51e16e1bbaf6cbb0964f7b8c7007e27bee97ff2177c479d1e7c1dd955037678de37d8225db749d5e5b93d8ae106880f4cbb09666745d570a65328313bea1dc2765ff7047e2612576a4131e141234efbb126924b23d0014c40cc3d9ecedb74d4f0c7bfd774dca791ee04fa4b249237a7ebe28ebb52088ba0e275532940b26ff9e792072dc8745eb2312da1b8113741db705dc9f439c4cb6db0874511bf2864127f3edbacea3aae24)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok : empty (outer pins blk 17 514 18 0 start).last = true := by decide +kernel

theorem branch {g : Table} (hp : ∀ code, Sat (value g) (premise pins code)) : False :=
  refute hp blk 17 514 18 ok

end CC8

-- The chain-to-finite-set bridge and the packet spread lemmas are due to @tharunekam.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/33e31999f6db69784b58a182f49f90afc2374dc2/proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H3.lean

namespace W40Coloring

abbrev Point := Fin 16
abbrev Coloring := Point → Point → Point → Bool

def Packet (h : Coloring) : Prop :=
  ∀ a b c d, a < b → b < c → c < d →
    (h a b c = h a b d ∧ h a b d = h a c d) ∨
    (h a b c = h a b d ∧ h a c d = h b c d) ∨
    (h a b d = h a c d ∧ h a c d = h b c d)

def Outcome (h : Coloring) : Prop :=
  (∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧
    h a b c = true ∧ h b c d = true ∧ h c d e = true) ∨
  (∃ a b c d e f, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧
    h a b c = false ∧ h b c d = false ∧ h c d e = false ∧ h d e f = false) ∨
  (∃ a b x y u v, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧
    h a x y = true ∧ h x y b = true ∧ h a u v = false ∧ h u v b = false) ∨
  (∃ a b x u v w, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧
    h a x b = true ∧ h a u v = false ∧ h u v w = false ∧ h v w b = false)

end W40Coloring

namespace W93Bridge
open W40Coloring

private abbrev On (g : Coloring) (t : Bool) (s : Finset Point) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x < y → y < z → g x y z = t

private theorem spread {g : Coloring} (hp : Packet g) {t : Bool} {a b c d : Point}
    (ab : a < b) (bc : b < c) (cd : c < d)
    (left : g a b c = t) (right : g b c d = t) :
    g a b d = t ∧ g a c d = t := by
  rcases hp a b c d ab bc cd with ⟨h, k⟩ | ⟨h, k⟩ | ⟨h, k⟩
  · exact ⟨h.symm.trans left, k.symm.trans (h.symm.trans left)⟩
  · exact ⟨h.symm.trans left, k.trans right⟩
  · exact ⟨h.trans (k.trans right), k.trans right⟩

private theorem card3 {a b c : Point} (ab : a < b) (bc : b < c) :
    ({a, b, c} : Finset Point).card = 3 := by
  simp [Finset.card_insert_of_notMem, ab.ne, (ab.trans bc).ne, bc.ne]

set_option maxHeartbeats 1200000 in
private theorem on3 {g : Coloring} {t : Bool} {a b c : Point}
    (ab : a < b) (bc : b < c)
    (sabc : g a b c = t) : On g t ({a, b, c} : Finset Point) := by
  have naa : ¬ a < a := lt_irrefl _
  have nba : ¬ b < a := not_lt_of_ge ab.le
  have nca : ¬ c < a := not_lt_of_ge (ab.trans bc).le
  have nbb : ¬ b < b := lt_irrefl _
  have ncb : ¬ c < b := not_lt_of_ge bc.le
  have ncc : ¬ c < c := lt_irrefl _
  intro x hx y hy z hz hxy hyz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl <;> first | assumption | contradiction

private theorem card4 {a b c d : Point} (ab : a < b) (bc : b < c) (cd : c < d) :
    ({a, b, c, d} : Finset Point).card = 4 := by
  simp [Finset.card_insert_of_notMem, ab.ne, (ab.trans bc).ne, bc.ne, ((ab.trans bc).trans cd).ne, (bc.trans cd).ne, cd.ne]

set_option maxHeartbeats 1200000 in
private theorem on4 {g : Coloring} (hp : Packet g) {t : Bool} {a b c d : Point}
    (ab : a < b) (bc : b < c) (cd : c < d)
    (sabc : g a b c = t)
    (sbcd : g b c d = t) : On g t ({a, b, c, d} : Finset Point) := by
  obtain ⟨sabd, sacd⟩ := spread hp ab bc cd sabc sbcd
  have naa : ¬ a < a := lt_irrefl _
  have nba : ¬ b < a := not_lt_of_ge ab.le
  have nca : ¬ c < a := not_lt_of_ge (ab.trans bc).le
  have nda : ¬ d < a := not_lt_of_ge ((ab.trans bc).trans cd).le
  have nbb : ¬ b < b := lt_irrefl _
  have ncb : ¬ c < b := not_lt_of_ge bc.le
  have ndb : ¬ d < b := not_lt_of_ge (bc.trans cd).le
  have ncc : ¬ c < c := lt_irrefl _
  have ndc : ¬ d < c := not_lt_of_ge cd.le
  have ndd : ¬ d < d := lt_irrefl _
  intro x hx y hy z hz hxy hyz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl | rfl <;> first | assumption | contradiction

private theorem card5 {a b c d e : Point} (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e) :
    ({a, b, c, d, e} : Finset Point).card = 5 := by
  simp [Finset.card_insert_of_notMem, ab.ne, (ab.trans bc).ne, bc.ne, ((ab.trans bc).trans cd).ne, (bc.trans cd).ne, cd.ne, (((ab.trans bc).trans cd).trans de).ne, ((bc.trans cd).trans de).ne, (cd.trans de).ne, de.ne]

set_option maxHeartbeats 1200000 in
private theorem on5 {g : Coloring} (hp : Packet g) {t : Bool} {a b c d e : Point}
    (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e)
    (sabc : g a b c = t)
    (sbcd : g b c d = t)
    (scde : g c d e = t) : On g t ({a, b, c, d, e} : Finset Point) := by
  obtain ⟨sabd, sacd⟩ := spread hp ab bc cd sabc sbcd
  obtain ⟨sbce, sbde⟩ := spread hp bc cd de sbcd scde
  obtain ⟨sabe, sace⟩ := spread hp ab bc (cd.trans de) sabc sbce
  have sade := (spread hp (ab.trans bc) cd de sacd scde).2
  have naa : ¬ a < a := lt_irrefl _
  have nba : ¬ b < a := not_lt_of_ge ab.le
  have nca : ¬ c < a := not_lt_of_ge (ab.trans bc).le
  have nda : ¬ d < a := not_lt_of_ge ((ab.trans bc).trans cd).le
  have nea : ¬ e < a := not_lt_of_ge (((ab.trans bc).trans cd).trans de).le
  have nbb : ¬ b < b := lt_irrefl _
  have ncb : ¬ c < b := not_lt_of_ge bc.le
  have ndb : ¬ d < b := not_lt_of_ge (bc.trans cd).le
  have neb : ¬ e < b := not_lt_of_ge ((bc.trans cd).trans de).le
  have ncc : ¬ c < c := lt_irrefl _
  have ndc : ¬ d < c := not_lt_of_ge cd.le
  have nec : ¬ e < c := not_lt_of_ge (cd.trans de).le
  have ndd : ¬ d < d := lt_irrefl _
  have ned : ¬ e < d := not_lt_of_ge de.le
  have nee : ¬ e < e := lt_irrefl _
  intro x hx y hy z hz hxy hyz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> first | assumption | contradiction

private theorem card6 {a b c d e f : Point} (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e) (ef : e < f) :
    ({a, b, c, d, e, f} : Finset Point).card = 6 := by
  simp [Finset.card_insert_of_notMem, ab.ne, (ab.trans bc).ne, bc.ne, ((ab.trans bc).trans cd).ne, (bc.trans cd).ne, cd.ne, (((ab.trans bc).trans cd).trans de).ne, ((bc.trans cd).trans de).ne, (cd.trans de).ne, de.ne, ((((ab.trans bc).trans cd).trans de).trans ef).ne, (((bc.trans cd).trans de).trans ef).ne, ((cd.trans de).trans ef).ne, (de.trans ef).ne, ef.ne]

set_option maxHeartbeats 1200000 in
private theorem on6 {g : Coloring} (hp : Packet g) {t : Bool} {a b c d e f : Point}
    (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e) (ef : e < f)
    (sabc : g a b c = t)
    (sbcd : g b c d = t)
    (scde : g c d e = t)
    (sdef : g d e f = t) : On g t ({a, b, c, d, e, f} : Finset Point) := by
  obtain ⟨sabd, sacd⟩ := spread hp ab bc cd sabc sbcd
  obtain ⟨sbce, sbde⟩ := spread hp bc cd de sbcd scde
  obtain ⟨scdf, scef⟩ := spread hp cd de ef scde sdef
  obtain ⟨sabe, sace⟩ := spread hp ab bc (cd.trans de) sabc sbce
  have sade := (spread hp (ab.trans bc) cd de sacd scde).2
  obtain ⟨sbcf, sbdf⟩ := spread hp bc cd (de.trans ef) sbcd scdf
  have sbef := (spread hp (bc.trans cd) de ef sbde sdef).2
  obtain ⟨sabf, sacf⟩ := spread hp ab bc ((cd.trans de).trans ef) sabc sbcf
  have sadf := (spread hp (ab.trans bc) cd (de.trans ef) sacd scdf).2
  have saef := (spread hp ((ab.trans bc).trans cd) de ef sade sdef).2
  have naa : ¬ a < a := lt_irrefl _
  have nba : ¬ b < a := not_lt_of_ge ab.le
  have nca : ¬ c < a := not_lt_of_ge (ab.trans bc).le
  have nda : ¬ d < a := not_lt_of_ge ((ab.trans bc).trans cd).le
  have nea : ¬ e < a := not_lt_of_ge (((ab.trans bc).trans cd).trans de).le
  have nfa : ¬ f < a := not_lt_of_ge ((((ab.trans bc).trans cd).trans de).trans ef).le
  have nbb : ¬ b < b := lt_irrefl _
  have ncb : ¬ c < b := not_lt_of_ge bc.le
  have ndb : ¬ d < b := not_lt_of_ge (bc.trans cd).le
  have neb : ¬ e < b := not_lt_of_ge ((bc.trans cd).trans de).le
  have nfb : ¬ f < b := not_lt_of_ge (((bc.trans cd).trans de).trans ef).le
  have ncc : ¬ c < c := lt_irrefl _
  have ndc : ¬ d < c := not_lt_of_ge cd.le
  have nec : ¬ e < c := not_lt_of_ge (cd.trans de).le
  have nfc : ¬ f < c := not_lt_of_ge ((cd.trans de).trans ef).le
  have ndd : ¬ d < d := lt_irrefl _
  have ned : ¬ e < d := not_lt_of_ge de.le
  have nfd : ¬ f < d := not_lt_of_ge (de.trans ef).le
  have nee : ¬ e < e := lt_irrefl _
  have nfe : ¬ f < e := not_lt_of_ge ef.le
  have nff : ¬ f < f := lt_irrefl _
  intro x hx y hy z hz hxy hyz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> first | assumption | contradiction

private theorem pinnedOutcome {g : Coloring} (hp : Packet g) (p0 : g 6 8 9 = true) (p1 : g 4 5 7 = false) (p2 : g 5 7 8 = false) (p3 : g 7 8 9 = false) : Outcome g := by
  by_contra hn
  apply CC8.branch (g := g)
  apply CC8.premise_sat (g := g) hp
  · intro r hr
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ⟨_, List.mem_cons_self, (CC8.value_turn g 6 8 9).trans p0⟩
    · exact ⟨_, List.mem_cons_self, (CC8.value_turn g 4 5 7).trans p1⟩
    · exact ⟨_, List.mem_cons_self, (CC8.value_turn g 5 7 8).trans p2⟩
    · exact ⟨_, List.mem_cons_self, (CC8.value_turn g 7 8 9).trans p3⟩
  · intro a b c d e ab bc cd de hx
    exact hn (Or.inl ⟨a, b, c, d, e, ab, bc, cd, de, hx.1, hx.2.1, hx.2.2⟩)
  · intro a b c d e f ab bc cd de ef hx
    exact hn (Or.inr (Or.inl ⟨a, b, c, d, e, f, ab, bc, cd, de, ef, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2⟩))
  · intro a b x y u v ax xy yb au uv vb hx
    exact hn (Or.inr (Or.inr (Or.inl
      ⟨a, b, x, y, u, v, ax, xy, yb, au, uv, vb, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2⟩)))
  · intro a b x u v w ax xb au uv vw wb hx
    exact hn (Or.inr (Or.inr (Or.inr
      ⟨a, b, x, u, v, w, ax, xb, au, uv, vw, wb, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2⟩)))

theorem bridge : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1.H1 := by
  intro g
  dsimp only
  intro hp no5 no6 hpins
  rcases hpins with ⟨p0,p1,p2,p3⟩
  rcases pinnedOutcome hp p0 p1 p2 p3 with h | h | h | h
  · obtain ⟨a,b,c,d,e,ab,bc,cd,de,s1,s2,s3⟩ := h
    exact False.elim (no5 ⟨{a,b,c,d,e}, card5 ab bc cd de,
      on5 hp ab bc cd de s1 s2 s3⟩)
  · obtain ⟨a,b,c,d,e,f,ab,bc,cd,de,ef,s1,s2,s3,s4⟩ := h
    exact False.elim (no6 ⟨{a,b,c,d,e,f}, card6 ab bc cd de ef,
      on6 hp ab bc cd de ef s1 s2 s3 s4⟩)
  · obtain ⟨a,b,x,y,u,v,ax,xy,yb,au,uv,vb,haxy,hxyb,hauv,huvb⟩ := h
    apply Or.inl
    refine ⟨a,b,{a,u,v,b},{a,x,y,b},ax.trans (xy.trans yb),
      by simp, by simp, by simp, by simp, ?_, ?_, ?_, card4 au uv vb, card4 ax xy yb⟩
    · intro q hq
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl) <;> constructor <;>
        first | exact le_rfl | exact (ax.trans (xy.trans yb)).le | exact au.le | exact (uv.trans vb).le | exact (au.trans uv).le | exact vb.le | exact ax.le | exact (xy.trans yb).le | exact (ax.trans xy).le | exact yb.le
    · intro i hi j hj k hk ij jk _
      exact on4 hp au uv vb hauv huvb i hi j hj k hk ij jk
    · intro i hi j hj k hk ij jk _
      exact on4 hp ax xy yb haxy hxyb i hi j hj k hk ij jk
  · obtain ⟨a,b,x,u,v,w,ax,xb,au,uv,vw,wb,haxb,hauv,huvw,hvwb⟩ := h
    apply Or.inr
    refine ⟨a,b,{a,u,v,w,b},{a,x,b},ax.trans xb,
      by simp, by simp, by simp, by simp, ?_, ?_, ?_, card5 au uv vw wb, card3 ax xb⟩
    · intro q hq
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with (rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl) <;> constructor <;>
        first | exact le_rfl | exact (ax.trans xb).le | exact au.le | exact (uv.trans (vw.trans wb)).le | exact (au.trans uv).le | exact (vw.trans wb).le | exact (au.trans (uv.trans vw)).le | exact wb.le | exact ax.le | exact xb.le
    · intro i hi j hj k hk ij jk _
      exact on5 hp au uv vw wb hauv huvw hvwb i hi j hj k hk ij jk
    · intro i hi j hj k hk ij jk _
      exact on3 ax xb haxb i hi j hj k hk ij jk

end W93Bridge

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1.H1 := W93Bridge.bridge
