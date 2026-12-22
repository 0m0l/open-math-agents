import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1

/-! The clause encoding is copied from the merged reduction at Git blob 1706fa57a1ca2967db93c09ea30a3b876cdf038e. The binary tree operations are copied from the merged resolution proof at ae28955a02447647eed10085b20bdb0a0fc39757. The finite certificate records learned clauses for this Ramsey gluing instance. -/


namespace RamseyCubeCopy

private def g16Mask : Nat := 0xcb94e332f53ae143a3b6933356490b

private def edgeBit (mask i j : Nat) : Bool :=
  mask.testBit (j * (j - 1) / 2 + i)

private def bit (v : Nat) : Nat := Nat.shiftLeft 1 v

private def cliquesAux (mask : Nat) (c : Bool) : Nat → Nat → Nat → List Nat → List (List Nat)
  | 0, _, _, acc => [acc.reverse]
  | _ + 1, 0, _, _ => []
  | k + 1, rem + 1, start, acc =>
    let withStart :=
      if acc.all (fun prev => edgeBit mask prev start == c) then
        cliquesAux mask c k rem (start + 1) (start :: acc)
      else []
    withStart ++ cliquesAux mask c (k + 1) rem (start + 1) acc

private def rowBits (i : Nat) : List Nat → Nat
  | [] => 0
  | j :: js => Nat.lor (bit (i * 16 + j)) (rowBits i js)

private def crossBits : List Nat → List Nat → Nat
  | [], _ => 0
  | i :: is, T => Nat.lor (rowBits i T) (crossBits is T)

private def ramseyColorClauses (n mask : Nat) (c : Bool) (sizes : List (Nat × Nat)) : List (Nat × Nat) :=
  sizes.flatMap fun (sl, tl) =>
    let ss := cliquesAux mask c sl n 0 []
    let ts := cliquesAux g16Mask c tl 16 0 []
    ss.flatMap fun S =>
      ts.map fun T =>
        let bits := crossBits S T
        if c then (0, bits) else (bits, 0)

private def ramseyClauses (n mask : Nat) : List (Nat × Nat) :=
  ramseyColorClauses n mask true [(1, 3), (2, 2), (3, 1)] ++
  ramseyColorClauses n mask false [(1, 4), (2, 3), (3, 2), (4, 1)]

private def colOrderNat (n : Nat) : List (Nat × Nat) :=
  (List.range 16).flatMap (fun j => (List.range n).map (fun i => (i, j)))

private def getAt (p : List Nat) (i : Nat) : Nat := p.getD i 0

private def diffPairsAux (al ag : List Nat) : List (Nat × Nat) → Nat → List (Nat × Nat)
  | [], _ => []
  | (i, j) :: rest, d =>
    match d with
    | 0 => []
    | d' + 1 =>
      let u := i * 16 + j
      let v := getAt al i * 16 + getAt ag j
      if u == v then diffPairsAux al ag rest (d' + 1)
      else (u, v) :: diffPairsAux al ag rest d'

private def symChainClauses : Option Nat → List (Nat × Nat) → Nat → List (Nat × Nat) × Nat
  | _, [], nv => ([], nv)
  | prev, (u, v) :: rest, nv =>
    let pneg := match prev with | none => 0 | some e => bit e
    let cIneq := (bit u, Nat.lor pneg (bit v))
    match rest with
    | [] => ([cIneq], nv)
    | _ :: _ =>
      let e := nv
      let cEq1 := (bit e, Nat.lor (Nat.lor pneg (bit u)) (bit v))
      let cEq2 := (Nat.lor (Nat.lor (bit u) (bit v)) (bit e), pneg)
      let (more, nv') := symChainClauses (some e) rest (nv + 1)
      (cIneq :: cEq1 :: cEq2 :: more, nv')

private def symClausesAux (n : Nat) (autsL autsG : List (List Nat)) :
    List (Nat × Nat × Nat) → Nat → List (Nat × Nat)
  | [], _ => []
  | (ai, gi, d) :: specs, nv =>
    let al := autsL.getD ai []
    let ag := autsG.getD gi []
    let pairs := diffPairsAux al ag (colOrderNat n) d
    let (cls, nv') := symChainClauses none pairs nv
    cls ++ symClausesAux n autsL autsG specs nv'

private def autsL_g0 : List (List Nat) := [
[0,1,2,3,4,5,6],
[3,1,2,0,4,6,5]
]

private def autsG_g0 : List (List Nat) := [
[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],
[1,5,0,7,2,6,3,4,14,15,11,8,13,10,9,12],
[2,0,4,6,7,1,5,3,11,14,13,10,15,12,8,9],
[3,7,6,0,5,4,2,1,12,10,9,15,8,14,13,11],
[4,2,7,5,3,0,1,6,10,8,12,13,9,15,11,14],
[5,6,1,4,0,3,7,2,9,12,8,14,10,11,15,13],
[6,3,5,2,1,7,4,0,15,13,14,9,11,8,12,10],
[7,4,3,1,6,2,0,5,13,11,15,12,14,9,10,8]
]

private def specs_g0 : List (Nat × Nat × Nat) := [
(0,1,6),(0,2,6),(0,3,6),(0,4,6),(0,5,6),(0,6,6),(0,7,6),(1,0,6),(1,1,6),(1,2,6),(1,3,6),(1,4,6),(1,5,6),(1,6,6),(1,7,6)
]

private def baseF : List (Nat × Nat) :=
  ramseyClauses 7 466056 ++ symClausesAux 7 autsL_g0 autsG_g0 specs_g0 (7 * 16)

private def cube0 : List (Nat × Nat) := []

private def cube2 : List (Nat × Nat) := cube0 ++ [(0, 2 ^ 3), (2 ^ 9, 0)]

def H2 : Prop :=
  ∀ a : Nat → Bool,
    (∀ cl ∈ baseF, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false)) →
    ¬ ∀ cl ∈ cube2, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false)

end RamseyCubeCopy



namespace OMA.R45Rup

abbrev Clause := Nat × Nat

def Sat (a : Nat → Bool) (c : Clause) : Prop :=
  ∃ v, (c.1.testBit v = true ∧ a v = true) ∨ (c.2.testBit v = true ∧ a v = false)

/-- The two masks contain variables assigned true and false, respectively. -/
def Extends (a : Nat → Bool) (assignment : Clause) : Prop :=
  (∀ v, assignment.1.testBit v = true → a v = true) ∧
  (∀ v, assignment.2.testBit v = true → a v = false)

private def residual (assignment clause : Clause) : Clause :=
  (Nat.xor clause.1 (Nat.land clause.1 assignment.2),
   Nat.xor clause.2 (Nat.land clause.2 assignment.1))

private theorem residual_sat {a : Nat → Bool} {assignment clause : Clause}
    (h : Extends a assignment) (hs : Sat a clause) : Sat a (residual assignment clause) := by
  obtain ⟨v, hv⟩ := hs
  refine ⟨v, ?_⟩
  rcases hv with ⟨hp, ha⟩ | ⟨hn, ha⟩
  · have hf : assignment.2.testBit v = false := by
      cases he : assignment.2.testBit v
      · rfl
      · have hv := h.2 v he
        simp [ha] at hv
    exact Or.inl ⟨by simp [residual, hp, hf], ha⟩
  · have ht : assignment.1.testBit v = false := by
      cases he : assignment.1.testBit v
      · rfl
      · have hv := h.1 v he
        simp [ha] at hv
    exact Or.inr ⟨by simp [residual, hn, ht], ha⟩

/-- A single pass over a clause either finds a contradiction, forces its sole
    remaining literal, or leaves the partial assignment as it is. -/
def step (assignment clause : Clause) : Option Clause :=
  let p := (residual assignment clause).1
  let n := (residual assignment clause).2
  match Nat.beq p 0, Nat.beq n 0 with
  | true, true => none
  | false, true =>
    match Nat.beq (Nat.land p (p - 1)) 0 with
    | true => some (Nat.lor assignment.1 p, assignment.2)
    | false => some assignment
  | true, false =>
    match Nat.beq (Nat.land n (n - 1)) 0 with
    | true => some (assignment.1, Nat.lor assignment.2 n)
    | false => some assignment
  | false, false => some assignment

theorem empty_unsat (a : Nat → Bool) : ¬ Sat a (0, 0) := by
  simp [Sat]

private theorem unique_bit {mask : Nat} (h₀ : Nat.beq mask 0 = false)
    (h₁ : Nat.beq (Nat.land mask (mask - 1)) 0 = true) : ∃ v, mask = 2 ^ v :=
  (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo (Nat.ne_of_beq_eq_false h₀)).mp
    (Nat.eq_of_beq_eq_true h₁)

theorem step_sound {a : Nat → Bool} {assignment clause : Clause}
    (h : Extends a assignment) (hc : Sat a clause) :
    match step assignment clause with
    | none => False
    | some next => Extends a next := by
  have hr := residual_sat h hc
  unfold step
  generalize residual assignment clause = rest at hr ⊢
  rcases rest with ⟨p, n⟩
  dsimp only
  cases hp : Nat.beq p 0 <;> cases hn : Nat.beq n 0 <;> dsimp only
  · exact h
  · cases hbit : Nat.beq (Nat.land p (p - 1)) 0 <;> dsimp only
    · exact h
    · obtain ⟨v, rfl⟩ := unique_bit hp hbit
      have ha : a v = true := by
        simpa [Sat, Nat.eq_of_beq_eq_true hn, Nat.testBit_two_pow] using hr
      refine ⟨fun w hw => ?_, h.2⟩
      simp only [Nat.lor_eq, Nat.testBit_or, Bool.or_eq_true] at hw
      rcases hw with hw | hw
      · exact h.1 w hw
      · simp [Nat.testBit_two_pow] at hw
        subst w
        exact ha
  · cases hbit : Nat.beq (Nat.land n (n - 1)) 0 <;> dsimp only
    · exact h
    · obtain ⟨v, rfl⟩ := unique_bit hn hbit
      have ha : a v = false := by
        simpa [Sat, Nat.eq_of_beq_eq_true hp, Nat.testBit_two_pow] using hr
      refine ⟨h.1, fun w hw => ?_⟩
      simp only [Nat.lor_eq, Nat.testBit_or, Bool.or_eq_true] at hw
      rcases hw with hw | hw
      · exact h.2 w hw
      · simp [Nat.testBit_two_pow] at hw
        subst w
        exact ha
  · exact empty_unsat a (by simpa [Nat.eq_of_beq_eq_true hp, Nat.eq_of_beq_eq_true hn] using hr)

def scan {ι : Type} (clauseAt : ι → Clause) : List ι → Clause → Option Clause
  | [], assignment => some assignment
  | i :: is, assignment =>
    match step assignment (clauseAt i) with
    | none => none
    | some next => scan clauseAt is next

theorem scan_sound {ι : Type} {clauseAt : ι → Clause} {a : Nat → Bool}
    (pool : List ι) (assignment : Clause) (h : Extends a assignment)
    (hpool : ∀ i ∈ pool, Sat a (clauseAt i)) :
    match scan clauseAt pool assignment with
    | none => False
    | some next => Extends a next := by
  induction pool generalizing assignment with
  | nil => exact h
  | cons i is ih =>
    unfold scan
    have hs := step_sound h (hpool i List.mem_cons_self)
    cases he : step assignment (clauseAt i) with
    | none => rw [he] at hs; exact hs
    | some next =>
      rw [he] at hs
      exact ih next hs (fun j hj => hpool j (List.mem_cons_of_mem i hj))

theorem extends_negated {a : Nat → Bool} {c : Clause} (h : ¬ Sat a c) :
    Extends a (c.2, c.1) := by
  constructor
  · intro v hv
    cases ha : a v
    · exact False.elim (h ⟨v, Or.inr ⟨hv, ha⟩⟩)
    · rfl
  · intro v hv
    cases ha : a v
    · rfl
    · exact False.elim (h ⟨v, Or.inl ⟨hv, ha⟩⟩)

def passes {ι : Type} (clauseAt : ι → Clause) : List (List ι) → Clause → Bool
  | [], _ => false
  | pool :: pools, assignment =>
    match scan clauseAt pool assignment with
    | none => true
    | some next => passes clauseAt pools next

private theorem passes_sound {ι : Type} {clauseAt : ι → Clause} {a : Nat → Bool}
    (pools : List (List ι)) (assignment : Clause) (h : Extends a assignment)
    (hpools : ∀ pool ∈ pools, ∀ i ∈ pool, Sat a (clauseAt i))
    (hc : passes clauseAt pools assignment = true) : False := by
  induction pools generalizing assignment with
  | nil => cases hc
  | cons pool pools ih =>
    unfold passes at hc
    have hs := scan_sound pool assignment h (hpools pool List.mem_cons_self)
    cases he : scan clauseAt pool assignment with
    | none => rw [he] at hs; exact hs
    | some next =>
      rw [he] at hs hc
      exact ih next hs (fun p hp => hpools p (List.mem_cons_of_mem pool hp)) hc

/-- Reverse unit propagation with one supplied pool per pass. -/
def check {ι : Type} (clauseAt : ι → Clause) (pools : List (List ι)) (c : Clause) : Bool :=
  passes clauseAt pools (c.2, c.1)

theorem check_sound {ι : Type} {clauseAt : ι → Clause} {a : Nat → Bool}
    {pools : List (List ι)} {c : Clause} (hpools : ∀ pool ∈ pools, ∀ i ∈ pool, Sat a (clauseAt i))
    (hc : check clauseAt pools c = true) : Sat a c := by
  apply Classical.byContradiction
  intro h
  exact passes_sound pools (c.2, c.1) (extends_negated h) hpools hc

def repeatPass {ι : Type} (clauseAt : ι → Clause) (pool : List ι) : Nat → Clause → Bool
  | 0, _ => false
  | fuel + 1, assignment =>
    match scan clauseAt pool assignment with
    | none => true
    | some next =>
      match Nat.beq assignment.1 next.1 && Nat.beq assignment.2 next.2 with
      | true => false
      | false => repeatPass clauseAt pool fuel next

private theorem repeatPass_sound {ι : Type} {clauseAt : ι → Clause} {a : Nat → Bool}
    (pool : List ι) (hpool : ∀ i ∈ pool, Sat a (clauseAt i)) (fuel : Nat)
    (assignment : Clause) (h : Extends a assignment)
    (hc : repeatPass clauseAt pool fuel assignment = true) : False := by
  induction fuel generalizing assignment with
  | zero => cases hc
  | succ fuel ih =>
    unfold repeatPass at hc
    have hs := scan_sound pool assignment h hpool
    cases he : scan clauseAt pool assignment with
    | none => rw [he] at hs; exact hs
    | some next =>
      rw [he] at hs hc
      dsimp only at hc
      cases hh : Nat.beq assignment.1 next.1 && Nat.beq assignment.2 next.2 <;> rw [hh] at hc
      · exact ih next hs hc
      · cases hc

/-- Reverse unit propagation with repeated scans of one pool. -/
def repeatCheck {ι : Type} (clauseAt : ι → Clause) (pool : List ι) (fuel : Nat)
    (c : Clause) : Bool :=
  repeatPass clauseAt pool fuel (c.2, c.1)

theorem repeatCheck_sound {ι : Type} {clauseAt : ι → Clause} {a : Nat → Bool}
    {pool : List ι} {fuel : Nat} {c : Clause} (hpool : ∀ i ∈ pool, Sat a (clauseAt i))
    (hc : repeatCheck clauseAt pool fuel c = true) : Sat a c := by
  apply Classical.byContradiction
  intro h
  exact repeatPass_sound pool hpool fuel (c.2, c.1) (extends_negated h) hc

end OMA.R45Rup


namespace OMA.R45
inductive BTree (α : Type) where
  | leaf (v : α)
  | node (l r : BTree α)
def BTree.mkD {α : Type} (a : α) : Nat → BTree α
  | 0 => .leaf a
  | d + 1 => let sub := BTree.mkD a d; .node sub sub
def BTree.get {α : Type} : BTree α → Nat → α
  | .leaf v, _ => v
  | .node l r, k =>
    match Nat.beq (Nat.land k 1) 0 with
    | true => l.get (Nat.shiftRight k 1)
    | false => r.get (Nat.shiftRight k 1)
def BTree.set {α : Type} : BTree α → Nat → α → BTree α
  | .leaf _, _, x => .leaf x
  | .node l r, k, x =>
    match Nat.beq (Nat.land k 1) 0 with
    | true => .node (l.set (Nat.shiftRight k 1) x) r
    | false => .node l (r.set (Nat.shiftRight k 1) x)
def BTree.All {α : Type} (P : α → Prop) : BTree α → Prop
  | .leaf v => P v
  | .node l r => l.All P ∧ r.All P
end OMA.R45



namespace OMA.R45Rup.Indexed

/-- Each bit position names a clause. The six masks hold its remaining literal count. -/
structure Counts where
  b0 : Nat
  b1 : Nat
  b2 : Nat
  b3 : Nat
  b4 : Nat
  b5 : Nat

def Counts.dec (c : Counts) (mask : Nat) : Counts :=
  let b0 := Nat.xor c.b0 mask
  let m1 := Nat.land b0 mask
  let b1 := Nat.xor c.b1 m1
  let m2 := Nat.land b1 m1
  let b2 := Nat.xor c.b2 m2
  let m3 := Nat.land b2 m2
  let b3 := Nat.xor c.b3 m3
  let m4 := Nat.land b3 m3
  let b4 := Nat.xor c.b4 m4
  let m5 := Nat.land b4 m4
  ⟨b0, b1, b2, b3, b4, Nat.xor c.b5 m5⟩

def Counts.moreThanOne (c : Counts) : Nat :=
  Nat.lor c.b1 (Nat.lor c.b2 (Nat.lor c.b3 (Nat.lor c.b4 c.b5)))

def without (x y : Nat) : Nat := Nat.xor x (Nat.land x y)

/-- The highest set-bit index, within a mask of at most `2 ^ widthLog` bits. -/
private def loneVariable (x : Nat) : Nat :=
  Nat.land (Nat.shiftRight 0x8687f3884af49989544b60f5089ab78aef55594c00612af60e09c19b35b87d8bcdf05d56be5a754d42007862182ba6f7ac0f500a3ec2249cc63645b9927e678cd8ce00f1975eb55728bf7b5b7376a44e22436500b379a263a0191b2ceaa71df800ad2e108351ec0bca3fa9c3d5251f9dfdc7fa37e24600ba3a93af7fde68308de5d912cf6c0085f24998535f07b6ee5800290dc0347ccc5cbd74417717a5ab4f3d23c5449166d70096b4277a72a32164b2a19f1ae91cff2d82ebc9a8d41efcf9e10039aedd2fe4116b84485206ed000c33cbbc4016aa3cc490d695267120b19ee8fe81c8d3fbe038dce36a47050032bb153b8f9470b0e780d2dfdb690431148e6fe6d1da03136ed0026d010000 (8 * (x % 269))) 255

private def loneSlot (x : Nat) : Nat :=
  Nat.land (Nat.shiftRight 0x80180200c803e7d00d294804819e7e35f00eedd295688805fcb81a655e7faa136047300f4f7ede024296dd8689728806b6cfcc91081b3fc6566e8e80b09aa25c6361e9547489b010d294f87d6edfa280259db297e62dd961868a55d7292ac807557b6dab3fcdc8091107d81c0c83fdd04657df46e913be81831b0aadfaa36455c75e3362a09e96970475f3589ccd1011a57d2a3774f979a7d7422ee011ba295160267719dcc09298f0fe63aefddaef5619a5e68bebf55e31472ab732ad10a808dd3558f30b6e0e8ab46a0fce4d7c811f59120a607ea3b81d4520c95343fe633d0533c658fe3df5da46ea0ed13c233e82f08832b1ab0b1e6ae0961aa45b764666d5c82185e4f8c363e25a0aba8e97b95971d6a476a78f36b2989dab9cd28c30129d5a58d64d2b3b6378be14fa2be79b86b7d818342348bee11b311c841a2a88a517c420271bb7728d59dd6a5c0ae2d29950ff106c3e6445aaf05ffddbcb8ef6f1761a948a5f85268c839ec003c55f3a3315d3172b2eab742da2aefd310be52809ed9dd4e91559df0f3176db6f0a20e9214ab517f6a1944fcf17b4d8055c824101f6740913f530a724207f4dca3c59c81e7934532620ca578535c943ffb84634b4fd0605933dfa7659bd9fe414bdf6c2fda53bc6eb7ae0ee92813dc86234936e83d23f09e1f833bd3b1bf7eb0c32e1e70fcae141496212daa59cd5b871a64728666e7bc5c92fa219d4a5e51faf8d700364ccae266f9a0b269ba99a6e984a9b966ca972744d6b3ca477b21a794bbf37ca5b2a37e89e4b2abadb3cd39178c430301346e9d65dea59337d65c3dd2c73b3b77b7379f57be28f54fbb8d2bfe0479cead86cf5c7d999d184ce44240ab48c159ee2a021b42f311d58c8428b3a2bcc188bff2518246c431c4028f841bcc5f7732c78d6be79ded416a6a81c0b083e2ee4029a5c0510667f11b496c4fece6527d45b7eeaf14e0600fb5ddc5afcb9ec8ef7546f188fa61b12494934ba60a40853a1268dad883a713ec10d103d0675603253a4e6b3165a0d329f372cb122ebd14b7516c2db5002afe16fd4dc410c822e53b5d80ae7aedaa9edd53f9e92a2555ac7ddf1642f3279776eef2b700e50a36300ea1e3215b92ab63b31808876a24579453a0fd0ded17c40d4d9575056c2cc83bd04112831f7266741ca2914334f54eaa0a85892432c4080b464dd543a3d0ce59d16981f3f67941e04545722635860cb56f5793e953657cc95bc340044ab850d86353ecb50e09d0759305aacb33e539fa827065a076bdaf77fe557f14c990df7f4ac30461da6c983bd49c6ec1ed7af9c00efbc69297a113e04cc87786235403937095e84fc6d2482cf0a44de201ae834176bd49c8b1cb88f7f5aab0d0e032f4451e80db0fdeb2ae2764415a4a96363812e0bbaa65509ced1c5b93ef71b4ea648ed02877f466fb537bdc675ca1022fb08d21ae0cd4b8715e62d11fb4c3f8ed0a701250365722ccb22de275966fa153a0c39a26a0b5baa05d9a7434e99eb74aa044b97ace6cbf61973849745d90d6c3413cbbb0478611b22921a7a53c4bc198f38cafca6af7b2bfab37f74e89fae74b39b8abb273db47decd46ba9182048c565d304cf401429046f6e49d70795df41ea5a69c33895dd66bddc3e5fbd2d76973cc903b8f7a7b89a237ac39f588afbe3fe88f60634fca21b8ec282c0582e0598c79d1aaeae4e686d14ff5d1947da41a99e988185993ce51894258620ac19f48ddfa15ac1dee34f1a03fdd1b5f4d2f499711e3ad58d75e843c338b4952a2ca4fcc206e88c464ff3ce95198ba2476afc44da91c59ad029894f85fa01bdc9bc6018d774a6f2c86068d73c0be8d859df968d42ac36a749fa82429c0cb9f08438fe2f6efe4122229b35a5c1cff5111f0668866f1220fb4a0f76c57b2fed7e9e6663d27e3e445c9c37ef0b0af29584e17596010f2fb643adddb025b0b7dcbabc9ec91a3ef8eff547fbbf1992c8fb77b61c133125bbb94a7a434c491a61d9ba41f3f854141a13f6c68e64fad952e83b04f714dfeec262a0d243f03ec8a0683de5610c03265673a5789e6c15e317a325a1b3bd332389f4e9f72d909b1325b2ec406d15c21b764ce16dde22dc93a50187c2b0aabe171d8fd5098dc5ee710df27823c72e54e87b5ea9380b7ffe7b817edbfc9a9f4f5dd6b6a3fab07e93d27a26e6055b555c7e0c6df282f643a07f33a5579811976ff0def3ebdb71dd10e64d50a4450631fe10ebf061e45b5216e23b93a76ab79d33b42bc1811b18881b96a350d458cb69468373a12e8fd1ed7dee0a017d17940ef514da791576b82057bd7c2d7acc84d21bd132c4129cb2842f81f8cc82674a7742b1fca34b091546c335739f55b8beab99b0a9a0058acbf244f822c5d3f0815beb4727b4de5ad544122a3ead60cf32359eb1016ae14820e783f7c7b7950e31e13b1455deb573bce264332587b440cc3f457056d57a4483ea59153707457df48c961ebbc404a401fc444b174b860de0d976263654e3edeceb51100e0a2cfd0872059439805beb5acc84733f60f53acadfa9ae52716b865b28e07769abdb767f78c37fe6a1f5801a814d418991860df84eff4b3abc31a4d4628b8da7892c99a6d3be96649db9d6ed3581ee20d7b063b9c19560f0b00bc7efd92a1317a2d9913f64d04d628c880be787a302369074044cc938aa9096f25e857fdfc7b68d2555382da53f0bdcf44ef04e219d11af50b835ed517778fbd5d1f9c9cc6b1d46ab899fef805bc5abad4b0ee760e1de93303f24460721e9fc20dc54c0fe71eeb360dae328c765a1d4164eda4b890964356639afe12f64b0bc905aa77fb551dcd9cfed3d1d4685bae743f0fc071c28a4eb3546497f9ed1e722887f77f5ff7670ff9b54a8a7be672c686d15cbffb103e4b2fcb5608eced21ba8ce0df1ed4c7c0872bf25e76742d2dbc1fcc6a4c451df8f6d3d0b1cf7025cd251d53366ffd7232a7ccc10522e8bee28e4d5979316fb2fe154e3ba0db5839b16426b0900b624bbabcef05ec189a821d435f67e9aa8eeb82e34abe0f0456b3b98f20acf9006ccd4ef628de9747c284a9eb746874d91c48d6dbf4342b323cc5e9bb18e347967661230eb232d4922dada7bdbe53d7804bd1fe199389f39c6ccb031dca74c6af81c9b2c51ffac3d5380f9174f9798a06d5ae80354b4d0d9b99b1abc1d1274621db57047dfc50cd55cf6bb70b91925320502d8c6d5565e525305368cf57c7015fff2916854707256e58989d82a907a1385e0cce41fc06a5b10769da3833923095ef89d678c0bde488c3fe2a5fc84fd2ee4f76a94173d599c91fa43b9933f7b12a7b96fd9a33c737b300c3a8f2f591568b01c1be4e3dfe9fb28f7a0f0649f04fdb5aa22eefb8f39dc29c9f2c1166583bc0e0626d98d49979e0921ab5a7eaf0b84e7c6486e24d150431f5ebad19574b7dbcf141b5f899f060989191186c1a99494fce69aa18ad8242621f8637e60ad4371a077848ef69dfb3db15be9cc1e879ee4a904f2e5da04ebafdea731b62e5f4e7a92f54ad998d3c11fe113aeb4158e04775f2cc8446b5c3485d8b5b9a953d96a2df22a50508cc3ad106f60a88d902465351ff46ceceabef51ad508bbe38248f646b08dbc458e0daa3861c69769aec4d02a7c4895c03f8684cfa13c41be9edc9c496c6174818ed7f775876a70d392c9d93607bec8d8c4a3c1d7cbe9d6fd86d729e0bf69698ced43344ac4d896a8b344a0a66a833ce42ad75c0d5ebba0c57085bb33909e3e308e56f0f97e4247b223bf929c67835b0205c2614d0096c5123101f1da0669b258678d1f132d621023eb4b9240f8d466c6daf7b3ce0feea7d7ea347e67dc063e88327f53f3e5ac745d7829c4a467f04bf0b1d8caf32009598ab4e219b75a6ab60238b0f3755fb7f3b43bb37ddec6eb031155b1cb2b7e4a3cbb31fbcaf44ecaca91a4a69ef94c8f009fa548afafbca86f1a1cb92dc148fcb2e77c3d161d521134484126faebbc42d94b3d77a585934d382492d78a62f93d9ccdca42751f40c1085597b14297fa148a2f6d5ee68f6d76507d1adaaea52fba383c0370501467154b6dffc5aec3d0f62bea50d39bb44008803f9b3c8b983069abe3dfbb65621d30c12b73272765683933a662378aa18e6ddb715f9e6318706a338ed5a27e1b3ce33d34c522398a69f5cd7ea08e872e5d190a371b146bd25c6f32ed70d407f71d1691bc22f9ab772554cf73316e207de3e452dd02f93b5f25028c887d47e2b1d57aacd5de186601d9226fd6527099693dc6307ee8bfc10e36af285d6824cf7c7329fe557c9e886dbb5f017a9467b80c00080000be7c29381835eedc687fca654aa04724f6023dd7727b6b90f3fb6e7b085c5e9489ad287d5a279dae6161755c2ab556ab2c7f07c0c7d03df313a830ade6445e2a0896ff34cd0a5637679942111a515770c08f0eaeeef4a5debe313b72109dd2f2f0e769f4d61f40a5a3a45153363233bfe2da30ec232f07b191e59605b666c217f8be24ba7b94d69a77b28ab88c29d4d633b5be02bd86a18248a1b2840889c411ba8d46a4e2c50e6c24595fecb7f1694785183803b3a2d302e92d9fd2e51ed8e90def76c0a121317e94317a05440f73ff522414db59b792261577c93b83b4e058fa6bd814ac2e3bb7ad927c85935d22e1ebd2f7d32d0fb41312c9cc7192857bb2f9d491f96ffcc96f82689a54a86c97433c9b204baca437d4b1db291630246d5dd336c3c73a7b6f568f4b8ce03eacf5b99cce30aa158a012f258b8b2cc0ff12451c3f83c5e2c6be6d40a80082e3f5bf666b48feb27c7ed4dffb45aeec75458f912334aa3fa11ad77120d0066324e6a59f9f2b11d1316b4ffe15dc3821b5ce79a9d3f8a24c7c641796ef10e462f1e2b913b288645639fdec40c574c2bbcf282265ca1333ea95882c3b455420cd1683f51df57158556e3e857bbc24490d73ebe08592aca53826f075f7657e98ff49460c9749b1ec9bfbc57a004b785402094fc582b44c1ad1759c7b875a90df4440daeb1763a496370ba54fd1b3ee4e9ecf7f3b52c6610108ce0b8702d04c2d0924f72122c5951523990b405c433eb6043acdf60848d8f340baf61092053b197caeaf6faa74dae69b72727dd6b920365ccf328f6e307841d69b95cbdc5fa768c8ff799a1c388aefe7062a20c2758198b1a94e514e19341998799218886119edf9c1c4f0fdcf4c9963ac75dc32951a4e06d463ce88b96aeda89ac893f9fc9a18ca6e6053bfd84967ac249e428b9e38e6ee221359cfe1ef86520e0f67b17e863c3e39c20af9577580f1439b01b7cbc81a2efefba92b77a132bba7a3490d9af3e140f6b64e52d04edfd62943ec893dd0bf56678815da31b3a237e9e90825a405c204cdde193987baaa1d7097ee6f26c71e86a927fe816fc84f4b69b06d26e5f5540c582ea06a54118f0cebcdd04d444ffe0f055b4e22a759d22bb1b01b850ccb58362e7ed609f178f50790b81bd67abd2032b9ca2f7cc74a6b1e4af46b738b8a99a9ffcbef81d3e5bd27a5ac121ad5322b0fe13e77c7a0e23b0deabcd331b433f356c447590073f471ea049fc31730dd76154decd0ff2ce71f397eb484660ecacae46b728d699766c36a1e1a741785f4ee3aaa4c8b7891a6c965b9c35720c63a955affefc130d9864c6270bda2f9064cbaa8f247fcb67552a52dcef039d050aed478ed1ecc54699fd5bbad3e75de83f1071fc154b71d60c28ba1c4ec88f355afd64a9047fadcced2467e73fbf2893537f8e717f6ff6ff8a896716d0ffae4ab55ceca8bf1d7bfbf1673dbbc6951c6d21ce5ccd52ffc2a61048bde4c9302fde3ab5716308f24aceec1721cf66a8d2e2e0e6b2f1f8ffd4d8dd7c19ea873c47bf3b315e88e267530d2d3dacdbd77f1fd388c6b31c4c51c851e3d4f909786d4034d0c9b01d0620703c4f5ce70a25202cd545243677c6ffe6847248972a8137ccdc05106a3722ff888bf487e2984ee4e940598fa39321296fc3c62ff8f11551c0e3cfb1a0e9efb59eee39cc9e165bbf26c4980915a60b7c6324c430bac74acf05f705f190c1994e9a9d8121e7e5436777f683dae9b878a8fe5ceb9a722e47a84acd3be10b400462cb6b485cb99d95f21507ad06099013506cdbeed4fe37f638da8df385975c4c7c3c0284b3c39ec495747d7e875d38d92bebc49d7bd6ed71bf58cd343d88b33a653cdd745eac56bb29e28e4f9647abf867701f61396b30fd9fb248d02d523d923d45daecdfa7c346dbf88253eac6781a454bed8b1ff8aa19a6aa38a754f3ab36c6d114cb14a231ef43ca8a684c79f9af9a851cac13b2d3d0520483fad42c3d6858381d77f92cdb750c0f97a97e8a15ed6d67d0ae9ba20361454b5c59d0eea49ba0879b2982abdbb51d22b6275392622a17db69e57058ec7e0e32c518a5cd68e75d03706bc6f270cf7091af99254732206e4402e5f18c747dd56d5c65f225526692306bfb3695d5cf629e7c86da01667a00000a29235d68665347102272690e6e65c48997d49d96162aaab107bd02139add5e196eccf375420514c07aeda5c312108f2e69e1f3a3953233ada2231b1895f66bf8aba6d68b278c1d62bdf86948983fc408d3e2b6c15fdf1585003ad2f2d8e50e8f76b21294205373e24059a260c92b4dfa51493ba926934e1df7c0fa12b7187bad486fe6f79a46c83c84b937cdb13015dcc3b7b58f3e02f5ace21572f18b1ff01c2c5dbe5a7fe3e665fea7ecfb3ec68f8349a10711065e699f1d124fedc2b5ba9ca23640ef062eb9088539e40bc2a281ca0ea82c25411671de5843e7bc10d6e07ac926ef7598e45f49a9be79f78409382a1ac9c65a8443eb0a480b9d1a4e87f2c6508b86f4c124e22b1510b3432042f5fd8ebae91f196af574c9b67dc202cf26e241c95b5f9c8e9a08ad061c2698a4e419298618719dc1bfdb99575c95006cce76ad9abf9e18b604d83ac142738d220cfd8640f57e73e20ae757438b7b1a1fb9779bb948ff3df6a52cdfc43d3dc56515cb39e9d259c1fde087a1d6ee5c70a918154f3b05e5e0c4a05117ebb4d3fdf5b3a742ba1b7cb42e609ef4fb807aa32a2f64a54ae737999cbdd3d279120321e12c793afbccb4256b58ff46048172760ecc2cd396845cab6b6698c351a685e3a98b6a6bb9b20b954efbd97626a2e4caf23b66a51f0250978dcc49fcad2de707054a60ba1b88eafc903dcb466fbe352e70ff5a886cfe49cebf1cbf0dba51b1cdd512a58bc92fe39162249c16f652e16b18fe8dc9e9c46b308e130cdab77e38731b1c73d39770339af61fc4e70902b5237c5683896136c04a36f8748684d93ffa21283c58f01bffb09eeeedc9dbbe4975a5c6242f7495f618f94dd807e47763d9877e5ba717a7d3ab3f2ca85bd9450660834fbede368d9384c4bc013c2494d7dd37bead7ad708ccd87a64d73c559e1f95bf701e96ad9e8cf23cd44cde345881ac5a44d8a8a96a9753b351134a1f42a679f8a84c123cf48242b857d76cdac0e97d5ec7cfba1144c58ea3086981bb42b5391a169e48ebe318a48e636f6f1f6ff98731e435f047cd5b224691bfa5d429d6d967900935c65202190d5c37d3615ab0d01adc96d374513aec311f2d1f2531da1b1766aba5b26d6186883e8d26c0f140392d7e8e21105223f25fb4c148925e1c0f9717d476f66c74b8db05db7b4e01ce12f0fefc5ca7e6647ebec5348710e68d11dc1a9b63f62d88440a280ea75401dd3e60d5ac8f7445e9bd7838299c5442a47d197f108a4c022a0b2041d8d91eaf49b52016e195ac8d8acc254e398519cfda75b06b6acf9d603ac038ccfc0f43e1756b7afb8bb8f3c52b43c564b38258ddf1d5c6f814b040c31164d25b22b9cb309db7f3294a4736cbc278320c78bcb56af45171ecb395caa6971a53a8a6a20aefa6254c9b65f0178c9fbde6549a1aafbdcafbde6fa87e48f1bdb91cc2a492e161c152e08fd9e8b2f30b77d31a3d203261e708522682135a3548593e1278effafeecbbd5a442e5f594c7e33d8e5a7a6b3e85a50534ee35383c00493d36d798cba63c54f9401dd9d23bcdd880a438a8752112f419f7c11481856cd997c7ce143ea29802b4a158ea8a336ef6e7305efd5a6905d36d800865190c7d2aafadb373aebf2c530b16ba4d6083d6bf038e8d05125e147e1b7166f54b75dae002efc5b663ec470fd10a9a62c409ea61dc0d4f739bc828441d1808922904091d9b46e0c8cc24984fd906af9cabfcfb3e0b79bb752a5632571d48130c24d12b809c328735277c775691703946963a7209624b6478bde5a19dc9e6ee47db82a31602df9e730a319031707681a3493d8eeeeb5a35f47e2e59b3d504e34bffd358cac5301c23a87f8a71119f6480cd87cdea12b38e936d72fd595d200790baae372f2bb15d5f6bee8c25de1a6f45d92ee66270ea994081dbf72827d1722891c6dfc23fd8f9bcfab785292568124d009b734c7616f695208b63de4dc8e462a22de30903068093ceea5f3e58503bfe8c901b87e11047f7cc2b236cd58006aadf2ad5ee8be195d8661a981da8262276defd7cf952881109ac75694b62dc72a130867fee9e57bfd01a10f7cb36b005f29e8a5d7a978256ddcf8810c74b612a067ee560197ca004e89a966dc80fb6067d018003a9580e67c00280d001000000 (12 * (x % 4099))) 4095

private def lowOne (x : Nat) : Nat := Nat.xor x (Nat.land x (x-1))

def topBit (log x lo : Nat) : Nat :=
  lo + (if log == 8 then loneVariable (lowOne x) else loneSlot (lowOne x))

/-- A literal occurrence maps a variable to the sets of clauses with each sign. -/
structure Index where
  occurrences : Nat → Clause
  live : Nat
  widths : Counts
  variableLog : Nat
  slotLog : Nat

structure Open where
  live : Nat
  widths : Counts

def Open.assign (s : Open) (occ : Clause) (v : Bool) : Open :=
  let live := without s.live (if v then occ.1 else occ.2)
  let mask := Nat.land live (if v then occ.2 else occ.1)
  ⟨live, s.widths.dec mask⟩

def assignMask (ix : Index) (v : Bool) : Nat → Nat → Open → Open
  | 0, _, s => s
  | fuel + 1, m, s =>
    match Nat.beq m 0 with
    | true => s
    | false =>
      let i := topBit ix.variableLog m 0
      let next := Nat.xor m (Nat.shiftLeft 1 i)
      assignMask ix v fuel next (s.assign (ix.occurrences i) v)

def Open.select (s : Open) : Nat :=
  let candidate := without s.live s.widths.moreThanOne
  let conflict := without candidate s.widths.b0
  match Nat.beq conflict 0 with
  | true => candidate
  | false => conflict

def close (ix : Index) (clauseAt : Nat → Option Clause) : Nat → Clause → Open → Bool
  | 0, _, _ => false
  | fuel + 1, known, s =>
    let mask := s.select
    match Nat.beq mask 0 with
    | true => false
    | false =>
      let i := topBit ix.slotLog mask 0
      match clauseAt i with
      | none => false
      | some c =>
        match step known c with
        | none => true
        | some next =>
          match Nat.beq known.1 next.1, Nat.beq known.2 next.2 with
          | true, true => false
          | true, false =>
            let v := loneVariable (Nat.xor known.2 next.2)
            close ix clauseAt fuel next (s.assign (ix.occurrences v) false)
          | false, _ =>
            let v := loneVariable (Nat.xor known.1 next.1)
            close ix clauseAt fuel next (s.assign (ix.occurrences v) true)

private theorem close_sound (ix : Index) (clauseAt : Nat → Option Clause)
    (a : Nat → Bool) (hc : ∀ i c, clauseAt i = some c → Sat a c) :
    ∀ fuel known s, Extends a known → close ix clauseAt fuel known s = true → False := by
  intro fuel
  induction fuel with
  | zero => intro known s he h; cases h
  | succ fuel ih =>
    intro known s he h
    unfold close at h
    dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i c hget
        have hstep := step_sound he (hc _ _ hget)
        split at h
        · rename_i hs
          rw [hs] at hstep
          exact hstep
        · rename_i next hs
          rw [hs] at hstep
          split at h
          · cases h
          · exact ih _ _ hstep h
          · exact ih _ _ hstep h

def check (ix : Index) (clauseAt : Nat → Option Clause) (fuel : Nat) (c : Clause) : Bool :=
  let initial : Open := ⟨ix.live, ix.widths⟩
  let s := assignMask ix true fuel c.2 initial
  let s := assignMask ix false fuel c.1 s
  close ix clauseAt fuel (c.2, c.1) s

theorem check_sound (ix : Index) (clauseAt : Nat → Option Clause) (fuel : Nat) (c : Clause)
    (a : Nat → Bool) (hc : ∀ i d, clauseAt i = some d → Sat a d)
    (h : check ix clauseAt fuel c = true) : Sat a c := by
  apply Classical.byContradiction
  intro hn
  exact close_sound ix clauseAt a hc fuel _ _ (extends_negated hn) h

inductive Tree (α : Type) where
  | leaf (value : α)
  | node (left right : Tree α)

def Tree.fill {α : Type} (zero : α) : Nat → Tree α
  | 0 => .leaf zero
  | depth + 1 => let sub := Tree.fill zero depth; .node sub sub

def Tree.get {α : Type} : Tree α → Nat → α
  | .leaf value, _ => value
  | .node left right, key =>
    match Nat.beq (Nat.land key 1) 0 with
    | true => left.get (Nat.shiftRight key 1)
    | false => right.get (Nat.shiftRight key 1)

def Tree.modify {α : Type} : Tree α → Nat → (α → α) → Tree α
  | .leaf value, _, f => .leaf (f value)
  | .node left right, key, f =>
    match Nat.beq (Nat.land key 1) 0 with
    | true => .node (left.modify (Nat.shiftRight key 1) f) right
    | false => .node left (right.modify (Nat.shiftRight key 1) f)

def Counts.put (c : Counts) (slot width : Nat) : Counts :=
  let set (plane bit : Nat) :=
    match Nat.beq (Nat.land width bit) 0 with
    | true => without plane slot
    | false => Nat.lor plane slot
  ⟨set c.b0 1, set c.b1 2, set c.b2 4, set c.b3 8, set c.b4 16, set c.b5 32⟩

structure Data where
  occurrenceTree : Tree Clause
  live : Nat
  widths : Counts
  variableLog : Nat
  slotLog : Nat

def Data.empty (variableLog slotLog : Nat) : Data :=
  ⟨Tree.fill (0, 0) variableLog, 0, ⟨0, 0, 0, 0, 0, 0⟩, variableLog, slotLog⟩

def Data.view (d : Data) : Index :=
  ⟨d.occurrenceTree.get, d.live, d.widths, d.variableLog, d.slotLog⟩

def toggleOccurrences (variableLog slot : Nat) (sign : Bool) :
    Nat → Nat → Tree Clause → Tree Clause
  | 0, _, tree => tree
  | fuel + 1, m, tree =>
    match Nat.beq m 0 with
    | true => tree
    | false =>
      let v := topBit variableLog m 0
      let remaining := Nat.xor m (Nat.shiftLeft 1 v)
      let next := tree.modify v (fun (p, n) =>
        if sign then (p, Nat.xor n slot) else (Nat.xor p slot, n))
      toggleOccurrences variableLog slot sign fuel remaining next

def popCount : Nat → Nat → Nat → Nat
  | 0, _, count => count
  | fuel + 1, m, count =>
    match Nat.beq m 0 with
    | true => count
    | false => popCount fuel (Nat.land m (m - 1)) (count + 1)

def Data.put (d : Data) (i : Nat) (old new : Clause) : Data :=
  let slot := Nat.shiftLeft 1 i
  let old := match Nat.beq (Nat.land d.live slot) 0 with
    | true => (0, 0)
    | false => old
  let tree := toggleOccurrences d.variableLog slot false 128 (Nat.xor old.1 new.1) d.occurrenceTree
  let tree := toggleOccurrences d.variableLog slot true 128 (Nat.xor old.2 new.2) tree
  let width := popCount 64 (Nat.lor new.1 new.2) 0
  ⟨tree, Nat.lor d.live slot, d.widths.put slot width, d.variableLog, d.slotLog⟩

def test (get : Nat → Clause) (d : Data) (c : Clause) : Bool :=
  check d.view (some ∘ get) (Nat.shiftLeft 1 d.variableLog) c

theorem test_sound (get : Nat → Clause) (d : Data) (c : Clause) (a : Nat → Bool)
    (hall : ∀ i, Sat a (get i)) (h : test get d c = true) : Sat a c := by
  refine check_sound d.view (some ∘ get) _ c a ?_ h
  intro i e he
  cases he
  exact hall i

end OMA.R45Rup.Indexed



namespace OMA.R45Chronology

open R45Rup
open R45 (BTree)

def defaultClause : Clause := (1, 1)

private theorem default_sat (a : Nat → Bool) : Sat a defaultClause := by
  use 0
  cases h : a 0 <;> simp [defaultClause]

def Store := BTree Clause

def Valid (a : Nat → Bool) (t : Store) : Prop := t.All (Sat a)

private theorem all_default (a : Nat → Bool) :
    ∀ depth, Valid a (BTree.mkD defaultClause depth)
  | 0 => default_sat a
  | depth + 1 => ⟨all_default a depth, all_default a depth⟩

private theorem get_valid {a : Nat → Bool} :
    ∀ t : Store, Valid a t → ∀ i, Sat a (t.get i)
  | .leaf _, h, _ => h
  | .node l r, ⟨hl,hr⟩, i => by
    unfold BTree.get
    cases Nat.beq (Nat.land i 1) 0
    · exact get_valid r hr _
    · exact get_valid l hl _

private theorem put_valid {a : Nat → Bool} :
    ∀ t : Store, Valid a t → ∀ i c, Sat a c → Valid a (t.set i c)
  | .leaf _, _, _, _, h => h
  | .node l r, ⟨hl,hr⟩, i, c, h => by
    unfold BTree.set
    cases Nat.beq (Nat.land i 1) 0
    · exact ⟨hl,put_valid r hr _ c h⟩
    · exact ⟨put_valid l hl _ c h,hr⟩

structure Oracle (σ : Type) where
  empty : σ
  put : σ → Nat → Clause → Clause → σ
  test : (Nat → Clause) → σ → Clause → Bool
  sound : ∀ (get : Nat → Clause) (data : σ) (c : Clause) (a : Nat → Bool),
    (∀ id, Sat a (get id)) → test get data c = true → Sat a c

structure State (σ : Type) where
  store : Store
  index : σ

def add (o : Oracle σ) (s : State σ) (i : Nat) (c : Clause) : State σ :=
  ⟨s.store.set i c, o.put s.index i (s.store.get i) c⟩

private theorem add_valid (o : Oracle σ) (s : State σ) (i : Nat) (c : Clause) (a : Nat → Bool)
    (hs : Valid a s.store) (hc : Sat a c) : Valid a (add o s i c).store :=
  put_valid _ hs _ _ hc

def load (o : Oracle σ) : List Clause → Nat → State σ → State σ
  | [], _, s => s
  | c :: cs, i, s => load o cs (i+1) (add o s i c)

private theorem load_valid (o : Oracle σ) (a : Nat → Bool) :
    ∀ (cs : List Clause) (i : Nat) (s : State σ), (∀ c ∈ cs, Sat a c) →
      Valid a s.store → Valid a (load o cs i s).store
  | [], _, _, _, h => h
  | c :: cs, i, s, hcs, hs =>
    load_valid o a cs (i+1) (add o s i c) (fun d hd => hcs d (List.mem_cons_of_mem c hd))
      (add_valid o s i c a hs (hcs c List.mem_cons_self))

def replay (o : Oracle σ) : List (Nat × Clause) → State σ → Bool
  | [], _ => false
  | (i,c) :: rest, s =>
    if o.test s.store.get s.index c then
      if c == (0,0) then true else replay o rest (add o s i c)
    else false

private theorem replay_sound (o : Oracle σ) (a : Nat → Bool) :
    ∀ cs (s : State σ), Valid a s.store → replay o cs s = true → False
  | [], _, _, h => by cases h
  | (i,c) :: rest, s, hs, h => by
    simp only [replay] at h
    split at h
    next hk =>
      have hc := o.sound s.store.get s.index c a (get_valid _ hs) hk
      split at h
      next he => exact empty_unsat a ((beq_iff_eq.mp he) ▸ hc)
      next => exact replay_sound o a rest (add o s i c) (add_valid o s i c a hs hc) h
    next => cases h

def run (o : Oracle σ) (depth : Nat) (seeds : List Clause) (xs : List (Nat × Clause)) : Bool :=
  replay o xs (load o seeds 0 ⟨BTree.mkD defaultClause depth, o.empty⟩)

theorem run_sound (o : Oracle σ) (depth : Nat) (seeds : List Clause) (xs : List (Nat × Clause))
    (hr : run o depth seeds xs = true) (a : Nat → Bool) (h : ∀ c ∈ seeds, Sat a c) : False :=
  replay_sound o a xs _ (load_valid o a seeds 0 _ h (all_default a depth)) hr

end OMA.R45Chronology



namespace OMA.R45Chronology

private def unary : Nat → Nat → Nat → Nat × Nat
  | 0, _, acc => (acc, 0)
  | fuel + 1, value, acc =>
    if Nat.beq (Nat.land value 1) 0 then unary fuel (Nat.shiftRight value 1) (acc+1)
    else (acc, Nat.shiftRight value 1)

private def decodeLits : Nat → Nat → Nat → R45Rup.Clause → R45Rup.Clause
  | 0, _, _, c => c
  | fuel + 1, w, prev, c =>
    if Nat.beq w 0 then c else
    let (q, rest) := unary 49 (Nat.shiftRight w 3) 0
    let lit := prev + q*8 + Nat.land w 7
    let mask := Nat.shiftLeft 1 (Nat.shiftRight (lit-1) 1)
    let c' := if Nat.beq (Nat.land lit 1) 1 then (Nat.lor c.1 mask, c.2)
              else (c.1, Nat.lor c.2 mask)
    decodeLits fuel rest lit c'

def decode (w : Nat) : Nat × R45Rup.Clause :=
  (Nat.land w 4095, decodeLits 64 (Nat.shiftRight w 12) 0 (0,0))

end OMA.R45Chronology



namespace OMA.R45Chronology

def seedStore : List R45Rup.Clause → Nat → Store → Store
  | [], _, t => t
  | c :: cs, i, t => seedStore cs (i+1) (t.set i c)

theorem seedValid (a : Nat → Bool) :
    ∀ (cs : List R45Rup.Clause) (i : Nat) (t : Store),
    (∀ c ∈ cs, R45Rup.Sat a c) → Valid a t → Valid a (seedStore cs i t)
  | [], _, _, _, h => h
  | c :: cs, i, t, hc, ht => seedValid a cs (i+1) _
      (fun d hd => hc d (List.mem_cons_of_mem c hd)) (put_valid t ht i c (hc c List.mem_cons_self))

def initialStore (depth : Nat) (seeds : List R45Rup.Clause) : Store :=
  seedStore seeds 0 (R45.BTree.mkD defaultClause depth)

theorem initialStoreValid (a : Nat → Bool) (depth : Nat) (cs : List R45Rup.Clause)
    (h : ∀ c ∈ cs, R45Rup.Sat a c) : Valid a (initialStore depth cs) :=
  seedValid a cs 0 _ h (all_default a depth)

def fromIndex (o : Oracle σ) (depth : Nat) (ix : σ) (cs : List R45Rup.Clause)
    (xs : List (Nat × R45Rup.Clause)) : Bool :=
  replay o xs ⟨initialStore depth cs,ix⟩

theorem fromIndex_sound (o : Oracle σ) (depth : Nat) (ix : σ) (cs : List R45Rup.Clause)
    (xs : List (Nat × R45Rup.Clause)) (h : fromIndex o depth ix cs xs = true)
    (a : Nat → Bool) (hs : ∀ c ∈ cs, R45Rup.Sat a c) : False :=
  replay_sound o a xs _ (initialStoreValid a depth cs hs) h

private def bitmap : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | fuel + 1, w, acc =>
    if Nat.beq w 0 then acc else
    bitmap fuel (Nat.shiftRight w 12) (Nat.lor acc (Nat.shiftLeft 1 ((Nat.land w 4095)-1)))

def seedBits (w : Nat) : Nat := bitmap 256 w 0

end OMA.R45Chronology


namespace OMA.R45Chronology

def advance (o : Oracle σ) : List Nat → State σ → State σ
  | [], s => s
  | w :: ws, s =>
    let (i,c) := decode w
    advance o ws (add o s i c)

def checkPacket (o : Oracle σ) : List Nat → State σ → Bool
  | [], _ => true
  | w :: ws, s =>
    let (i,c) := decode w
    if o.test s.store.get s.index c then checkPacket o ws (add o s i c) else false

theorem packet_valid (o : Oracle σ) (a : Nat → Bool) :
    ∀ ws (s : State σ), Valid a s.store → checkPacket o ws s = true →
      Valid a (advance o ws s).store
  | [], _, hs, _ => hs
  | w :: ws, s, hs, h => by
    simp only [checkPacket] at h
    split at h
    next hc =>
      exact packet_valid o a ws _ (add_valid o _ _ _ a hs
        (o.sound s.store.get s.index (decode w).2 a (get_valid s.store hs) hc)) h
    next => cases h

theorem finalPacket (o : Oracle σ) (a : Nat → Bool) (s : State σ) (ws : List Nat)
    (hs : Valid a s.store) (h : replay o (ws.map decode) s = true) : False :=
  replay_sound o a _ s hs h

end OMA.R45Chronology

namespace RamseyCubeCopy

open OMA.R45Chronology

private def oracle : Oracle OMA.R45Rup.Indexed.Data where
  empty := OMA.R45Rup.Indexed.Data.empty 8 12
  put := OMA.R45Rup.Indexed.Data.put
  test := OMA.R45Rup.Indexed.test
  sound := OMA.R45Rup.Indexed.test_sound


private abbrev Snap := State OMA.R45Rup.Indexed.Data

private def start : Snap := load oracle (baseF ++ cube2) 0 ⟨OMA.R45.BTree.mkD defaultClause 12,oracle.empty⟩

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state0 : {s : Snap // s = start} := by
  reduce
  exact ⟨_, rfl⟩

private def packet0 : List Nat := [
0x540000, 0x228000a001, 0x22800000a003, 0x3a0000142004, 0x2d6005, 0x640007, 0x420000044009, 0x4a200b,
0x2a0002200d, 0x24a80000149100e, 0x5546ab010, 0x94d29a1012, 0x4200044015, 0x20c8002413016, 0x24a8001491017, 0x2100014018,
0x2a481543019, 0x940d281a101a, 0x14c800029301b, 0x16a8000002d101c, 0x6404c80000b01d, 0x124124824301e, 0x1d28000003a101f, 0x20a006,
0x546a8d1022, 0x13000000018001023, 0x55406ab026, 0x3200240027, 0x1d0000016029, 0x2a480000154302a, 0x154025, 0x564000002eb02b,
0x200000004902d, 0x14c829302e, 0x26a008, 0x6404c800b030, 0x292800001521032, 0x954094d033, 0x546a80d034, 0x24c840b037,
0x20c8000024130ac, 0x5640002eb0ae, 0x16a80002d10b0, 0x16a82d111c, 0x644c89311e, 0x2a7d07a120, 0x24cae9327a121, 0x17b5405aaa123,
0x116a3545aa82125, 0x148c0292807a126, 0x8c156525951d42beba13a12b, 0x1918099280512d, 0x108c20aa0c954354312f, 0x202eeaaa99d37714aab6ba13a12f, 0x674d955554965475995f5db770a133, 0x2aaff61acaaa564aa0e4bb413f,
0x20000035552a94f45d955b5db950a12f, 0x10eaa001f44aaa133, 0x80006694d2800113f, 0xce86003f44aaa14b, 0x250c0299d917b6a5aaa14c, 0x1b9079f40b50152150, 0x5233e40299d917b6a5aaa152, 0x400016343e8b2b2aa2cacaaa12f,
0x107b545aa80a153, 0x8000006e8b2b2aa2cacaaa12f, 0x20cba07aec152, 0x676f56090674bd02155, 0xc86014cec803a156, 0xbeaca695419d2d5546aec155, 0x43d054ccaca8f2baa6acaaa155, 0x3e605ec87d0215a,
0x4e955079a174d5215f, 0x105c124e805160, 0x130f3a05ece162, 0x37f3a6a846fb2317574d52163, 0x1d0252accacb8b2baa6acaaa155, 0x2997f34a9d9003163, 0x9c8165d3d747b4167, 0x118b2b2aa2cacaaa155,
0x13e74d2aaddceaab8baab26acaaa163, 0x8b2b2aa2cacaaa12f, 0x8d55902ab25155, 0x2b2aa2cacaaa12f, 0x13e74d2afdcecb8baab26acaaa14c, 0x85aa35ce9a554cec80541a12a, 0xdf9be9a500f56b2a15163, 0x3aa6aae9a554cec96bb24ecca167,
0xc8126397032aa2cacaaa167, 0x14d80533b2a1aaa93a156, 0x8126397032aa2cacaaa156, 0xcf9606646b59903167, 0x12c0ccaca9ad6643ecac168, 0x812597032aa2cacaaa156, 0x421fd0ba516a, 0xc894a6646e559903167,
0x155d02154ccebb9564dedea15167, 0x64b748333320c874c16c, 0x15d02154aacea9b9564dec3b90aa167, 0x812d7032aa2cacaaa156, 0x14d824290316c, 0x56a0d4cec8013a170, 0xa64a694142903171, 0x9a80003b4175,
0x75c0d2e80317b, 0x1bf0169ad4de655426a39d1aeaa17c, 0x14ccaca9b956643cacac168, 0x2d7032aa2cacaaa156, 0x43032aa2cacaaa156, 0x4072aa2cacaaa156, 0x8a7d07a168, 0x14ca6532990317c,
0x4a0b299280117f, 0x80003810810801183, 0x55c000a9b4186, 0x1000028000ca18a, 0x14c82955959590318b, 0xce82caa54a13293a18c, 0xec92a1954aa842432a18e, 0x4351c85b55fd1aeaa191,
0x32aa2cacaaa12f, 0x6ddcc0006b2a15156, 0x3f3a6a8552195d4d846b2a15192, 0xed80745551a5436aaaaa15197, 0x3a6a8577556754deed64c2a3db90aa167, 0xa64a6a84142d01198, 0x4d4eecc84c2eab766aa4cacaaa167, 0x3a4caca83b2aa5846ba13a156,
0x82eecc84c2eab766aa4cacaaa156, 0x1bbdd34ab2ad09853aaaaeab2a352167, 0x86ac84306eaaeaba350a167, 0xa4312aa2cacaaa12f, 0xb41fd0ba5156, 0x4312aa2cacaaa12f, 0x416aa2cacaaa12f, 0x6f4165410fa55e9b4167,
0x3a0b2b63599f4abc32a167, 0x20b2b63599f4ac9c32a19b, 0x800028000aa19c, 0x1d95b559c955fd1aeaa191, 0x3a778f5579d1aeaa191, 0xa54fd0ba519d, 0x2aa2cacaaa12f, 0xa4370cb7427191,
0x1b4810c8433b615e1519e, 0x7c006ad0d4319f, 0x674000b293a1a0, 0x74d2c857676d52a5f559b770a1a3, 0x40642bb3be375d91edcaeaa1a3, 0x1d9d04a2ce8d2001a7, 0xcda40864b33aba6370941a7, 0x10f3a05cace1a8,
0xa408642b2ababa6371c232a1a7, 0x11a932b2060404ace1a9, 0x10ac82535429d90031aa, 0x2047676a1d5d302a6acaaa1aa, 0x8f7408d6775b0aa6acaaa133, 0x520467599775b0aa6acaaa133, 0x21fe6b71aa2cacaaa1a9, 0x3b60b08033213a1aa,
0x3e6b71aa2cacaaa1a9, 0xa408dc2a1775f02a6acaaa1a7, 0x101d641b74eab251ad, 0x424a6b71aa2cacaaa1a3, 0x106426784990011a7, 0x54f72101dd5d995055264cacac1a7, 0x5419081080011b0, 0x41a6b71aa2cacaaa1a3,
0x26b71aa2cacaaa1a3, 0x1b480c857676da97dcaec19e, 0xa412b2a171aa2cacaaa133, 0x20956bf9ea2cacaaa19e, 0x12dbc2d211a7, 0x424ad71aa2cacaaa133, 0x15df001b419e, 0x2d71aa2cacaaa133,
0x431aa2cacaaa133, 0x200380000b014acb41e80a1a3, 0x200381a001e354d66f516b6ab213a1a9, 0x100000007819b94c316b6ab213a1b4, 0x40070340002d4d66f516b6ab213a1a9, 0x16c8935f3ceaaa1a9, 0x40070001e02a928552180a1b6, 0x108c34128011b8,
0x11ac825054a5cace1ba, 0x149295977530d5a377755cacca1be, 0x13eb5332abaa6ed57f507d21bf, 0x775a955955d537ad9e6b723770a1bf, 0x6fdba5955d5376abfa9e4739521c6, 0x14925955d537a8935755cacca1be, 0x560aaaeea61d8ef4eab251c6, 0x800348595597753b2aab46ee2cacca1c7,
0x80058d955d537a8935755cacca1be, 0xbcc16a08031bf, 0x100007955d537a8935755cacca1be, 0x202a9285521810a1c6, 0x4de5d064a5ecca1c7, 0x8dc1ea2cacaaa1c8, 0x420fd00ba51ca, 0x100f3a5cace1cd,
0x101555775505c17777755cacca1ce, 0x2a525642c2841d3, 0xdfd813aee5cace1d4, 0x74a4ac874f0beab213a1d3, 0x800024bed0655423f55368655f411d7, 0x4000125f6832aaeea3f5533655f411d7, 0x4000034b4bb2abaaad516aeaab213a1d7, 0x400156e9d431d8,
0x8d955d556a8935755cacca1ce, 0xa41ea2cacaaa1be, 0x290b21dd52ada433eba151c8, 0x42ceaea9ba956c6ebb3eba151ce, 0x2eb34ba8b5b559b73a1b4, 0x41ea2cacaaa133, 0xa46ccac98dffc577b5cacca1a9, 0x1dd05956caaafa5436aab213a197,
0x2364a6308d35755cacca1a9, 0x64a6308d35755cacca1a9, 0x20b2b63599f4eb8432a1b4, 0xa416552aa1f14f293a1be, 0x20aaab6350fa74eaf2a1ce, 0x20bf2350fa75c2af2a1ce, 0xec81533a1aab213a1d4, 0x32701d5176de633f5cace1d7]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked0 : checkPacket oracle packet0 state0.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state1 : {s : Snap // s = advance oracle packet0 state0.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet1 : List Nat := [
0xafe44c85b3a1a3ce1d9, 0x32a3578d35755cacca1d7, 0xec980ecf2a1aab213a1da, 0x327578d35755cacca1a9, 0x204165420804211d7, 0x105950ecaaa8eb336aab213a197, 0x64e18d35755cacca197, 0x97b25054a5cace1a9,
0x11ae952d8d35b5cacca1a9, 0x7656404dd994b43ce1c8, 0x1000b1ae9578d35b5cacca1a9, 0x20000ee9578d35b5cacca1a9, 0x2a2cacaaa12f, 0xa822dcec213a133, 0x15043d982168, 0xfbe40ea15197,
0x15d80a03e, 0x47aa056caa83040, 0x8600fd51ea151a9, 0x4cb69021dd00ba51db, 0xa4086575643d506ab213a1dc, 0x83d56664305eab271df, 0x4e005524ea151e3, 0xa46eaeaca6f6c32aba1acca1e4,
0x14982022cacaaa1e4, 0x1dd59f5552a55d4d846ba32a1e6, 0x20c840bd80011e8, 0x29579b35420a10cbb4198, 0x1481d554a9555337b72aba32a198, 0x75655aa154a9576fed746ba32a1e9, 0x2b5f5b754a955b36b2beaba32a1ec, 0xe9aa154aecaea4e5746ba13a1f0,
0x81b754aa855b37aa7db90aa1ec, 0x102154aa8555337b61db90aa1ec, 0x20195543ac821f1, 0x1054aa8555337b63cacaaa1ec, 0x1dd3542b2152aea6c3eaab213a192, 0x100b2a101654211f2, 0x1021590a9555337b733a30aa192, 0xa4130ba2cacaaa198,
0x413383276ba13a1ec, 0x14826022cacaaa198, 0xc852bf485211ec, 0x7403ab2db68eaaa93a1f3, 0x1d2ecac6a150a9564295071f4, 0xabb775635d550a956429514232a1f5, 0x800ea8b507aa71f6, 0x24c825d92a96421592851fa,
0x11f740eaa85542b210aaa942ba32a1f5, 0x20940ea837674f41fa, 0x194c94d280011fb, 0x6fc08575554b20a9df472a1fc, 0x4602c940039521de, 0xa408542aaa19313a2cacaaa14b, 0xbda2b47ca1de, 0x10633bdd5d49c87c6fab293a1f4,
0xa4142aaa19313a2cacaaa14b, 0x450000d431f4, 0x4142aaa19313a2cacaaa14b, 0x103a82f563a1f5, 0x42aaa9313a2cacaaa14b, 0x19083f264211fc, 0xa430ba2cacaaa231, 0xa8d06d63a240,
0xe8043325b5d086aaa93a246, 0x47b00d5555ed5092a248, 0x5546ea9021069d945b0c1fa, 0x1551baa405b2530ceca29cacac1fa, 0x290150aaaa94e576dd63cacaaa1fa, 0x202a1555529caeba823cacaaa1fa, 0x21555529bdb62cacaaa1fa, 0x852bf2a8521246,
0x5aa915aa4e805248, 0x14f942d00124b, 0x8616b565b23eec24c, 0x11efc56ab5272a92d21248, 0x1bf15abab2a19395dd1d432a248, 0x11ad5d55550c9caee82eaba32a1f3, 0x2155549bdb62cacaaa1f3, 0x42aaa931762cacaaa1f3,
0x55655541ba92aab23a1fa, 0x1486022cacaaa198, 0x25242d211a7, 0x22540b3a1e4, 0x86022cacaaa198, 0x2022cacaaa198, 0x36049743432a231, 0x21400001a52595507666eaaa248,
0x5e5d064a5ecaaa1c7, 0x2aa12ea5fa2cacaaa24d, 0x2aa12ec9fa2cacaaa24e, 0x3f66f0fa2cacaaa1c7, 0x4a2cce8034252, 0x2a15379d907a2cacca25d, 0x200cba7aec26d, 0x20000079459280126e,
0x7dd4c0ba2cacaaa25d, 0x42aa5995994a9ecf4278, 0x2a5995917a2cacaaa1a8, 0x10aaaa65429504f427c, 0xaaaa65429504795227c, 0x7ecc0ba2cacaaa1a8, 0x2000003d2595507666acaaa1c7, 0x2000183baaa0eeaa801248,
0x20001fb2a95531aacaeaca4c590c25d, 0x100003dd550775543c82248, 0x654000002ed27d, 0x29281521283, 0x1d000161ac, 0x2100000141e5, 0x5406a800d284, 0x124124800243289,
0x2d4028, 0x3a001421b9, 0x5642eb28d, 0x2a48001543295, 0x5406a80d1296, 0x2a49543299, 0x20ca41329f, 0x14c802932a1,
0x29295212a2, 0x134a69452a3, 0x6540002ed2aa, 0x29280015212b3, 0x6404c8000932b8, 0x1d280003a12bd, 0x1340a681452bf, 0x24c80000040b2c3,
0x1d283a12c4, 0x6542ed2c5, 0x5406a8000d12d5, 0x6404c80932e5, 0x16a802d12e6, 0x24a814912ee, 0x1340a68001452f4, 0x9540000094d2f5,
0x24c8040b2fb, 0x20820827301, 0x2080208027302, 0x1d2803a130c, 0x95494d30d, 0x12524a43316, 0x554000006ab31a, 0x24c800040b31c,
0x5540006ab321, 0x20c82413322, 0x14c800000293324, 0x20802080002732c, 0x644c80b32d, 0x940d28001a1330, 0x24a9491334, 0x65402ed336,
0x95400094d33f, 0x56402eb340, 0x100020c1dd96aeeaa801343, 0x52a950fa2cacaaa1c7, 0x7ec10fa2cacaaa1c7, 0x8123c000005aa85554b20f6c232a248, 0x567643d65c2a3424d, 0x14c9453b8525d,
0x2aa15552c83db5ceca248, 0x2a5552c83d755ceca248, 0x107b545aaa24d, 0x200000000d59d59683b379d1aeaa34a, 0x55575574a938d5542134e, 0x7ec0fa2cacaaa1a8, 0x2736b2a151c7, 0xaaaeace85f55ed3fa170a248,
0x1555d537a859379d1aeaa34a, 0x4e50ea86523b509bc81a34e, 0x12aaaaeceeaa5b26f27950a34e, 0xe83a5edd6421354, 0x5470408ef6dd57521368, 0x2aab6e0a85553f3caeaa34e, 0x15fb0542c9fedcaeaa34a, 0x10000097b52b33b2950f434e,
0x540061283354, 0x200000e2b456801368, 0x8006000002d54b25370b276ba32a369, 0x8d00001eaaa199bb4a8262caec36a, 0x2001800000b555d55573a5b6eaab213a36b, 0x1006ab3aaba15486eb2f0a36c, 0x541deb4aaaaa1536d, 0xaaa864ee96c9fedcaeaa36a,
0xfd8062cacaaa1a8, 0x4a00d2134a, 0x2040000072155550caecad9ccd434e, 0x10000075d5d0aa85aa97ccaa8d4336b, 0x42aaaa117a2cacaaa1de, 0x6c0fa2cacaaa1de, 0x192eceaaa43aa66aeaa34e, 0x1915432bab3257d506ab213a36b,
0x32bab2aa157db6a9fedcaeaa36b, 0x261b0542c9fedcaeaa34e, 0x20019200000392ca8642ab80a36b, 0x1000c000005caeacaa52ad53fd1aeaa36c, 0x2a190642a4e8536e, 0x4b2d590a932a5ece36e, 0x32d590a932a5cace36e, 0x170b52bb23ea8536ba13a36f,
0xd8062cacaaa1a8, 0x2101558c2a151de, 0xb410fa2cacaaa24e, 0x410fa2cacaaa24e, 0x542a49fa2cacaaa34e, 0x40000669554550a7542a62cace36b, 0x40000602aa150acc8ab6ea62cace36c, 0x542ad17a2cacaaa14b,
0xa8540fa2cacaaa14b, 0x83841faeaba13a34e, 0x20038000f0151b8aa96b80a36c, 0xbca59055aa7aec36e, 0x4000066955490a7542a62cace36b, 0x40000602aa52cc8ab6ea62cacac36f, 0x40000602abeed930836619cacac36f, 0xa940fa2cacaaa14b,
0x4aa1550acc83b3755cacca36f, 0x954a07a2cacaaa36f, 0x9540fa2cacaaa1a3, 0x20000334abad508a57b49cace36f, 0x250001e02bad50b64aa619cacac36f, 0xa40fa2cacaaa14b, 0x40fa2cacaaa14b, 0x8010a81aaab213a1a3]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked1 : checkPacket oracle packet1 state1.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state2 : {s : Snap // s = advance oracle packet1 state1.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet2 : List Nat := [
0xa854b208e2cacaaa24e, 0xa854a48e2cacaaa24e, 0x128000f34aa52acca5aaa619cacac36e, 0x954a48e2cacaaa24e, 0x955a08e2cacaaa1f3, 0x12aaacaa8a96c9fedcaeaa1fa, 0x95468e2cacaaa1f3, 0x12a8062cacaaa1b6,
0x11ab4aba13a1f3, 0x800e000002d54b2590b276ba32a1fa, 0x22f954324e, 0x200002c0542d08dec7262eec24c, 0x13aa9214a827aec369, 0x82a94a48e2cacaaa36a, 0x960e1002aba13a36e, 0x1080ab42aba13a370,
0x838479aeaba13a36e, 0xa4a48e2cacaaa24c, 0xa468e2cacaaa1fa, 0x148062cacaaa14b, 0x8062cacaaa14b, 0x5435f36b2a151a8, 0x10155b91c7db379d1aeaa1b6, 0x80aad803a2cacaaa1b6,
0x81aaa82a07a2cacaaa1fa, 0xaad803a2cacaaa1b6, 0xad803a2cacaaa1b6, 0x1b0807b41fa, 0x765656c6b329d90324c, 0x44cacad9e67d3b666aeaa19b, 0x10000c4cacababd57d3b666aeaa19b, 0xed80ecf2a1aab213a1da,
0x157172b2b679554e98fa30aa24c, 0x2b2b6f5506ae6e3acaaa24c, 0x80af803a2cacaaa36a, 0x5e4024e8054336b, 0x57de07a2cacaaa1da, 0x1b0f5937ab7f4eab213a371, 0x1b0795b7dd3b56aab213a372, 0x1b0d5400ea9d613a373,
0xaf803a2cacaaa1da, 0x324a86552aa1f4e9c32a18e, 0xf803a2cacaaa1b6, 0x2358154a11be, 0xa9207a2cacaaa1da, 0x2a72ee7083b379d1aeaa24c, 0x9a07a2cacaaa1da, 0x12b81613a24c,
0x81fa2cacaaa1b6, 0x9250001e02bad50b5aa619cacac1da, 0x96c32a8003a34e, 0x326eaa8009b436a, 0x56de48e2cacaaa27c, 0x10000016697fdd666aec36f, 0x9e55954aa852b257755cacca1ba, 0x7de48e2cacaaa1ba,
0xe83bedd642127c, 0x6434ed8c2dd95555955cace36f, 0x40001e694d2801371, 0x4a0127402aa93a372, 0x402e84368fa15373, 0x10f54bfb47776ab213a374, 0xf81a2cacaaa1ba, 0x2003800000d6ddc70b6eaab213a36f,
0x10162cacaaa1b6, 0xee81eba13a1ba, 0xfbe4ea151da, 0x800000e54ec952518236f, 0x12400006694c32350a417b49cace374, 0x124a0003c04c32350a55aa619cacac374, 0x9250001e027e723837535c9cacac375, 0x29d00d4a1377,
0x803a2cacaaa375, 0x124a0003c04c3232a552aa619cacac36f, 0x10181a2cacaaa198, 0x10f5908102ab213a1aa, 0x81a2cacaaa12f, 0x22cacaaa12f, 0x80000387d522e575434c14b, 0x8e44cec81198,
0x10000077a82d66434aa14b, 0x400000eba7618f3aab2ba13a1b6, 0x25b0c04aaa36f, 0x920000049e2cec81374, 0x10ec0a1d3ceaaa14b, 0x800003856de7ca572a8434aa374, 0x1000001fef2ed1da5aeaa375, 0x200000e15b7995acaa6f29b71aa374,
0x800003856de7cafe395081378, 0x80750c8f23154337a, 0xadf86140cacaaa374, 0x200000e15bff28f2ab2b2a74c378, 0x257952137d, 0xadf8602cacaaa374, 0xadf803cacaaa374, 0x9766de7cad3e81a375,
0x1d1bfb41e81a378, 0x10b6acaacccc96b72eeb2aaa93a380, 0x19537b790db72b2b2aab213a380, 0x248000001c59281381, 0xdf803cacaaa374, 0x119616ba13a1a7, 0x150aeaaacad7b2a7eb32a34380, 0x2a15d555958f2a7eb32a34380,
0x2baa1555958fb2aaaaba32a370, 0x264800a380, 0xa842b20599ddb90aa370, 0xea81397aa7385, 0x4a0d2137d, 0x805d086d1f421387, 0x4215906ceedcaeaa370, 0x2f04104007aa389,
0x802640002c568000138a, 0x803cacaaa14b, 0xcacaaa12f, 0xa6c55d955514b, 0x75547729bcb2a151cd, 0x7554a3738f4b2a34370, 0x3b23bfcbcb2a34374, 0x3aa5b9c6b215dd72a1cd,
0x2fab219eb2a14beaaa370, 0x1d52db72b215dd72a14b, 0x10c55d955538b, 0x8751aa2d640038c, 0x807551721d54138d, 0x10caaaa83fdff9559d53a38e, 0x4052aa0a8f69c232a38f, 0x640784b2972157391,
0x756431da5acaaa14b, 0x77555fd5a554caca8138e, 0x7564368e5acaaa1cd, 0x54321aadde5acaaa392, 0xca80d972a539e, 0x2a0612d4139f, 0x1551b60d5413a1, 0x403aa84b296aa1573a2,
0xeac86065acaaa14b, 0xeac80a5acaaa14b, 0x2280a1cd, 0xa8d2d63a240, 0x5556432ba83aab23a370, 0x2bab218e57b6bacca3a8, 0x10e2a840d7755b69573a9, 0x150a8555777d2b7af61d5a3aa,
0x82d42a68d7755cf69573ab, 0x150abdaaab8fd2aebaf61d5a3ac, 0x12abbaaaab8c75bd7b6dcca3ad, 0x10e4841f7574369573af, 0x13aeaaaaa7da775ebaeaa3b0, 0x105a840d7755ccb69573b2, 0x1002f6b2e275e1d5a3b5, 0xeac862c1acaaa3a8,
0xeac8606acaaa3a8, 0x75554265dc1acaaa3b8, 0xaac851aab253b9, 0x4000093aa894a8266aec369, 0x15294a9295565c4c3bd, 0x200d55741b90eaa7a3bf, 0x200003d542a61a95432aa6a4acac3bd, 0x7555426741acaaa3b8,
0xeaaa84941acaaa3b8, 0x2757755515d2a775ebaeaa3b0, 0x255d555143bd7b6bacca3ab, 0xeaaa8341acaaa3ab, 0x13a866c73aeeea3553f4baeaa3ad, 0x20b2aeeb64d7755cf69573b0, 0x9fa06cac833b8, 0x20003b01854269b6f64ce3c3bd,
0x100018342af63b9b55b6a951aa3bd, 0xeac8e1c1acaaa3b0, 0x2000160a2c8425433bf, 0x80006add73ba577516b6ab213a3c1, 0x200000afba50a857f7eaaa3c1, 0x21ea063fdb559d53a3c2, 0x1551ae1d5413c3, 0xc805550e086aaaa153c4,
0x42d540c761b559d53a3c5, 0x800009c55555503a19bf3f7aec3c6, 0xa9c2555555022df9feebaeaa3c6, 0x1501ebd413c7, 0xeac8341acaaa3ab, 0x2db019d01f4bd553b0, 0x203ce80faa7559d53a3b0, 0x8d0525423a87b43c9,
0xbd4aa2b45ac823ca, 0x10001ed2eceaa4b2f59b3b5dd72a3d6, 0x5b64a4a0095d553d7, 0x4fcd9485432a1b59bd5dd72a3d7, 0xbeac807acaaa3d6, 0x20000334aa1495425823d7, 0x40543228a373fd1aeaa3d9, 0xaeacb6451b9feebaeaa3d9,
0x202af66e2a84935ebaeaa3d7, 0xba80000a3dd, 0xb839950c96655e1d57559d51aa3b0, 0xccaeacb643b9feebaeaa3e0, 0x100003509bb6541aa810a3e2, 0x2e0000069285521823e4, 0xeac807acaaa14b, 0x54dc321a875d5dd53a3a8,
0x2f6f2d772742d1aaa3ab, 0x11d256e81a9fa53d6, 0x1010c92190f2043d7, 0x5ab2aa6f209b9c6a6ebaab213a3d9, 0xb86431725acaaa3a8, 0x170c862c1acaaa3a8, 0x742afead2aa555654b0c38e, 0x21eaca5a990acaa833ab,
0x864350f25acaaa392, 0x80001b459280013ab, 0x20900090e7dd432d72cc97a30aa3d9, 0xbbe812d5a3e0, 0x2196bb5f25acaaa3d9, 0x27caaeea82793caa813e5, 0xccaaacaaca67e4f33ba30aa3e5, 0x46800062ccac8061003e7,
0x8072c87b32003e8, 0x21400485ac9daaa5652631dea81a3ea, 0x80002e555666526ff2f9dd1aeaa3e5, 0x36e04295013ea, 0x4321b5f25acaaa3d9, 0xacaaaccaacca7d5e4aab2ba32a3e5, 0x5655566556653eaed5595dd72a38f, 0x86431725acaaa38f]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked2 : checkPacket oracle packet2 state2.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state3 : {s : Snap // s = advance oracle packet2 state2.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet3 : List Nat := [
0x75333a2a554f4392, 0x3a00ecac833d9, 0x5ed5ed55776d5aef6f61d72a3ac, 0x10c86a1c1acaaa3aa, 0x1502e86554f4040, 0x32b32ab20983eaffa30aa040, 0x403aa43d0ea971df, 0x8a19550842104f43ac,
0x10c862c1acaaa1dc, 0x10c8606acaaa1dc, 0x451325acaaa38f, 0x3b2b6f21d90986affa30aa3a8, 0xa5ee43a7211c1acaaa3a8, 0x10aa8e11c1acaaa3a8, 0x657428595d73a9, 0x10aa871c1acaaa040,
0x2a05d4aa833a8, 0x40d75a1308ee6acaaa36e, 0x10c8e11c1acaaa36e, 0x10c871c1acaaa040, 0x400001d5419080136e, 0x10c8341acaaa040, 0x17752b4215047aa3aa, 0xeaec955643b9feebaeaa1de,
0x10c807acaaa040, 0xa4708f25acaaa14b, 0x107d142b255cc8ed71dc, 0x400019a50cce8061001de, 0x41053249743432a38e, 0x1000003552c8567654f29f96bacca1de, 0x8090000668557554aa929c10d41a3ac, 0x2174a10e9402d73ad,
0x13e85d07a08023af, 0x20000dfb7ab2aaaa11d9833a150613a, 0x20000cf7d7755553f5fb319ece857f6541a13a, 0x81f4afd2e8023b0, 0x8003c04d2800113f, 0x4e04c8475001523b2, 0xab492803f40f9555157, 0xb492a8402f490865d53a157,
0x4f91c2ab772eff3a1eeeebaeaa13a, 0x1000795473acac955fd4e57d6f42af55dd53a157, 0x26480000a3b5, 0xa438f25acaaa13a, 0x80ac855900f20214b, 0x4904e801e106ba5157, 0x80d0003c6aacaaa556dd4c7f21086ba32a157, 0x9a0f6a8031de,
0x800036470aadba98cf67dab2b2ba32a269, 0xaadbacefb84155596bacca157, 0x6decb1aab25269, 0x2ab6ea1b84155596bacca157, 0x2ab6ea1b8455596bacca157, 0x1f242d212ac, 0x11855dd53a1f3, 0x2ab7619c55596bacca157,
0xa41b25acaaa13a, 0x200003d7dd561a8261abaec157, 0x26480a1b6, 0x4ab299280138e, 0x1555d5376abfa8dd743ac, 0x1382d410f2b7293a3bd, 0x100016934ab3a52a646ee1dace3bf, 0x10000b55f7537a4535b6bacca3ac,
0x152a89141acaaa3ac, 0x15489141acaaa3ac, 0xcfda56557565aa63fd735b5dd72a3c6, 0xee945141acaaa3c1, 0x533f6555995925d66173f559d53a3e2, 0x66c001e15553e5, 0xb5c14928013ed, 0x17842084208033f0,
0xa9bfba8325fd735b5dd72a1d3, 0x1489141acaaa1d3, 0xd86f6a833ac, 0xaaaeacb46a4feebaeaa248, 0x12aac0c1acaaa248, 0x12a8341acaaa248, 0x42d540da1b559d53a269, 0x200380000f5f5727c77b559d53a269,
0x80000f5f57682bbaaa61abacac27c, 0x148341acaaa13a, 0x15f7505b9feebaeaa133, 0x13cbba5599dd04a5c157, 0x96a5dd99559949eca5c157, 0x24e9d5727a1d3, 0x3baab2aaaa027acaaa157, 0x107ee874f08d43248,
0x267857757655652ebaae1dd70aa269, 0x132d6dd775566575327aa3559d51aa27c, 0x526939f800136c, 0xaba4ce9d50dd152a1536d, 0x1254a4a9407504392, 0x81f4af3412e823bd, 0xbed4ab1a8407501523c1, 0x36934dcabbadcacc3faee7b66b1aeaa150,
0x10fc001ea1536d, 0x9ed32a2bd80013c1, 0x42e1ba48053c5, 0x96a1579b1844b9feebaeaa150, 0x8304104f0c269, 0x21579b1844b9feebaeaa150, 0xab8c31e7acaaa150, 0x52678565754aab321bd577bdd70aa157,
0x40856575765543337aae1dd70aa157, 0xaa431e7acaaa150, 0x56e5daaaa7ac810a157, 0x107b543ac80a192, 0x37e079b5dd53a1d3, 0x1076d24a8031e6, 0x100005cafdb5543b9feebaeaa157, 0x1548027acaaa133,
0xb4f0aa7ca06acaaa150, 0x1bf34aa559d951c2f9d53a157, 0x84856ffca06acaaa1d3, 0x856ffca06acaaa1d3, 0x83d215952f546af2a1e9, 0x10adf8606acaaa1d3, 0x82d6ffca06acaaa1f0, 0x56ffca06acaaa12a,
0xadf8606acaaa12a, 0x10b0aa7ca06acaaa150, 0x10aa7ca06acaaa150, 0x159bb2a92ca8ebaab37a30aa12b, 0xaa7ca06acaaa12b, 0x1548606acaaa12a, 0x154807acaaa12a, 0x14807acaaa12a,
0x13ac07d5512b, 0xeab8015dd55133, 0x9da64c5a8314c, 0x105ab547a80a150, 0x22f81543157, 0x5635d34ee43a55551527e957163, 0x800019ac31616bacca163, 0x8606acaaa163,
0x8341acaaa163, 0x807acaaa12a, 0x22800a163, 0x22643aaa170, 0xcbeed211c6, 0x15f737a89553fd1aeaa1d3, 0xba80a1e9, 0x40d6552ab33e9f57f4baeaa1f0,
0xa84845555d55269, 0xf8ea2541acaaa1d3, 0xf8ea341acaaa1d3, 0x10aa2541acaaa278, 0x800e0000035b7778b77b5dd53a27c, 0x42ef50eea14beaaa343, 0x10aa341acaaa1d3, 0x43d64219776ab213a1e3,
0x2aaab2149df76ab213a278, 0x1555590a942dfeebaeaa1e3, 0x21f742eea554a5c278, 0xb5dbafddd0f3eebeabb2153c343, 0xbb746b3baaaa1aebeabaaa153c278, 0xba5656cbbaaaa1b7eabaaa53aa343, 0xbd656cbbaaaa1b7eabaaa551aa343, 0x54a5500954aa7a38f,
0xacad97755540feaf6aa551aa343, 0xf962541acaaa1e3, 0x41fcb1aa7acaaa278, 0x7cb1aa7acaaa278, 0x43ceaaa7dcbd95b94bcca369, 0x2713216cefb74e3ce1d9, 0x542ccfcfce97ae16bacca1ce, 0x80058d55f96b8a377b6bacca1d4,
0x158292a11f4ea5b41d9, 0x42ccfcfce97ae16bacca1ce, 0xf96341acaaa18c, 0xbbb406ba13a1ce, 0x1d080d4a11d4, 0x1122541acaaa1e3, 0x2aaaa5528c1db5dd72a1d9, 0x112341acaaa18c,
0x80000f5f905da09fecabaec1d3, 0x1001c000006b6ee0f7b5dd53a1ce, 0x800600000359554cac8557b559d53a1e3, 0x2a17d01a9feebaeaa1e3, 0x81acaa556647f57f4baeaa1f0, 0x2a901dbb559d53a278, 0x576fe646abfeebaeaa167, 0x150bf86abfeebaeaa167,
0x195573c8b77b5dd72a1b4, 0x20141acaaa167, 0x41c9d1cbb6aa93a18c, 0x10007899595757a8d3b666aeaa19b, 0x100003efcbc7cfeebaeaa18c, 0x19503d4a118e, 0x1b700f3a19b, 0x2003acaaa155,
0x5544ab80a167, 0x46a7acaaa18c, 0x8c1acaaa18c, 0x41acaaa18c, 0xacaaa155, 0xefa41318c, 0xf98e1951a8, 0x8e532931aa,
0x1d0c9641954c87c21b4, 0x2d552c9566543332abe0ce1ba, 0x8ee4b24aa643e0ce1c8, 0x64b250d7a4a9cca1c8, 0x1081d93754c4c1ce, 0x2a6cac9b2aa66cac1d3, 0xdc9677665aabaa7ce1d9, 0xeac3412811db,
0xaca8542159d953cc84fa1931dc, 0x36a3a8d9994bcaaa1e3, 0x1552ceca84153755fb29ce1f0, 0x1552ceca84d55f5a9cca1ba, 0x6d4751b320bcaaa1e3, 0x32fed512aaa4a9cca1f0, 0x15d977fff737547a1f3, 0x1db0016a803269,
0x207aabbffca9a5aeab23cca278, 0x365a8d9994bcaaa27c, 0xaabbffca9a5aeab23cca278, 0x15b7154fcd55975a9cca278, 0x6cb51b320bcaaa1e3, 0x1d55b7397ffd57547a278, 0x10e534a5ece27c, 0xd9603320bcaaa1e3]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked3 : checkPacket oracle packet3 state3.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state4 : {s : Snap // s = advance oracle packet3 state3.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet4 : List Nat := [
0x9603320bcaaa133, 0x80d55900002ab25185, 0x2000005aad8f654cb3b555997cca1a7, 0x1bdbb2533ba51a1e3, 0x400000bf57ca99676aab23cca1a7, 0x8000017e5a997aaab229cca1a7, 0x6d475083b323caaa343, 0x6d47503b323caaa343,
0x6d4751b323caaa343, 0xdca8542159d953cc84fa1931dc, 0x10021568042a5369, 0x6cb51b323caaa1a7, 0x4500d431d3, 0x1bdbb0df3ba51a1dc, 0x367b0df3ba51a1dc, 0x4b51b323caaa1a7,
0x9603323caaa133, 0x1d1c131a7, 0x19b01aa531e3, 0x41074a49741293343, 0x101f41e847d7372, 0xeaa856765420a9baabfaec9cac377, 0x21f013a378, 0x2a1dd950ef2e4caaa377,
0x6ec1503b27caaa38f, 0x6ec151b27caaa377, 0x6cb51b27caaa1ba, 0x7cb530eaaa4a9cca1d9, 0x1900b9280512d, 0x85756755556d7977d2faa1f0, 0x263254064ce377, 0x800ab43686a538f,
0x43b5b256accffa9542933aa, 0x6c151b27caaa1dc, 0x4b51b27caaa1ba, 0x336e12bb56aaa4a9cca1c8, 0x66dc2570eaaa4a9cca1c8, 0x2eab6e728efcaa4bcca1d9, 0x1555b7d4bf82a6eabba51a1dc, 0x2ab6fa9716aa4a9cca1d9,
0x960327caaa133, 0x15595dd3ea83595d71ba, 0x1000003c025590811c8, 0xbbdba8c66306547aa1d9, 0x8e96f99c3d0a1dc, 0x15595dd6ba83595d71ba, 0x2f90d50a67c21f0, 0x4f12b27caaa3aa,
0x556556774d93bd5d0beaa1a3, 0xaaa9baa74cbbf95d3eaa1a3, 0x9219295ad550811ba, 0x409bc8567742a6baeaef29d5530a3bf, 0xb8c02554813c1, 0x775c1740813c2, 0x13790acee9d46aef2e30a9eaa3bf, 0xccaeacee9ceaef2e30a9eaa3bf,
0xccaeeee994f6f2e30a9eaa1b4, 0xb454ab52a08033bf, 0xd9a9557b94a974a674813c4, 0x12c60bad2813c6, 0x3639aea6f2baa5599d33a5c2c3c4, 0x1000a2800063e2, 0x1b6d9aeb32baa559995338555c2c3c4, 0x6cf1b27caaa1a3,
0x10bfb4551a1d9, 0x20004079d3756c9b8b6f2e30a9eaa1b4, 0x4f1b27caaa1a3, 0x1147590071b4, 0xead32931f3, 0x85555eb1643a3aa, 0x56542aaba02aaaba0dca3c4, 0x12d556dce56f85543770a3e4,
0x2aab6fb651df85543d0a3e4, 0x2b36eb3651df85543d0a3e4, 0x800ac879163a3f1, 0x20000b555b759b2a57d5dd552170a278, 0x200007555b759b2a57edd552170a278, 0x33633cb5eaa69cca278, 0x66c67916aa69cca278, 0x5742b3a1bd5543293375,
0xeac94a596aaea811ba, 0x13d64a52ca5557543d21ba, 0x2595d294a2aaca833a9, 0x12d74a52fcad85543d0a1ba, 0x81727caaa133, 0x1d072931a3, 0x645369e5420dca1f3, 0x410df27caaa278,
0x205254acac8e106ba3a375, 0x2552955655545b94aba3a3c4, 0x2a4840eb0813e4, 0x1002159014a3a3f5, 0x2bb2aaaa714eaaa1d29eaa3c4, 0xaeccaa9c57ccaedd9eaa1ba, 0x4d0a9a152c2063f7, 0x6cd2b574a0033f9,
0x40aefd575754b0aa57a53fa, 0x536aab2b32f5539a9cceba3a3fb, 0x32ba7eab971556552a53a9, 0x21aaaecaac9e4aaab726ebaba3a3a9, 0xaeed55756555470aa57a3a3fa, 0xaaacaccbd546ebf26ebaba3a375, 0xaac9c33072a533a9, 0x14cbd55af995d29eaa1ba,
0x40df27caaa1ba, 0x17245a81a1f3, 0x36eaaaaab2d5ac32ba1aa278, 0x19379555596ac3733ba1aa375, 0x36f2aaab2d5ac32ba1aa278, 0x19379555d6ad733a5aaa278, 0x1d5555556974595d2faa375, 0x1001529652d4a13c4,
0x15d555555682d995d2faa375, 0xbd674d2bbb56473fa, 0x23c2d9955d68e67573a530a3fb, 0x23c23759d0b4632a83a3fc, 0x851b27caaa278, 0x11b27caaa278, 0x4aa93b4b6643a375, 0x2e75dabe40ea53fa,
0x201d5664796ab3213b9, 0x5ebb2ba791b86baba3a3fb, 0x2b325aa5cb2ab2a5ca3fb, 0x5655554235ddd7aedd9eaa3fc, 0x1d56946bd9d595d9573fd, 0x203323caaa375, 0x86b27ef92ba975523a3fc, 0x1002f8d2552a0023a3fd,
0x3323caaa375, 0x2000502d55642974b96555c0ca3fb, 0xace80bbb56473fc, 0x80024800043fd, 0x20003c05664b54b965554c0ca3fb, 0x1096baaa9bacaa526ea5955531ce9ce3fe, 0x86aab214b8e55aaaa639cca3fe, 0x401accaaa4eaea59d9d99723ff,
0x2aab214bad5aaaa639cca3fe, 0x17ace84b72565a13ff, 0x327caaa375, 0x405a2aa4748ea53fb, 0x92617a14853fe, 0x2ea6dabe40ea5401, 0x13effa5dcc0ea5402, 0x1059b802940e,
0x11416a82940f, 0x1909540e593a7, 0xeac5839410, 0x212a80093a7, 0x835d449839411, 0x5eead6849412, 0x8aad6849410, 0x10072a849412,
0x803cdb219413, 0x47bdc698a19414, 0x47bdc69839414, 0x7640fd25e1d415, 0xaadc16849414, 0xb541698e09416, 0x150416849414, 0x1141684940f,
0xa8d7b80429410, 0x98b7b80619410, 0x11469839414, 0x114684940f, 0x740aea494d414, 0x81cdd24da59416, 0x21b1a00009417, 0x1060a8169079417,
0x82a6ac83496b249418, 0x20000048000a82419, 0x25537437da47a49418, 0x1083c89900541a, 0x20c15019004941b, 0xac68585cdee1941b, 0x4682b4dee1941b, 0x8d05698a19416,
0x8d0569839416, 0x11e0098a19413, 0x10569839413, 0x100e4a829414, 0x5e6e85d2ca019416, 0x42f42e9659059416, 0xb8a1592d5ee6cd7a4941b, 0x1d3674c950cacad409416,
0x20e102ab25cec9ea4941c, 0x5cdd95857ce5656b24941d, 0x5c57bd30d2500941f, 0x1300016cac13420, 0xb8995857ce5657a4941b, 0x1712197cf66c3a4941b, 0x640e0000941c, 0x217a2e8f6c8f40941d,
0x400007e9b2b22dffb98e540941d, 0x8684d55d5fbadc832aa69422, 0x134ee7cb592429425, 0x84d55d5956fe472aa69422, 0x4000015cd9595ddffb98e540941d, 0x1038a10f20c26941c, 0x84d55d3d77646ab26941c, 0x200000ae6cacaeefcf647365941c,
0xb5e968541d, 0xac8d68e1941f, 0x400000001a480393a6, 0x10568e1941f, 0x1000154c8693422, 0x20000600211e08c209425, 0x89056824941b, 0x22646b4ae79416,
0x2000002d54278764eaaba09428, 0x40e174b2c9fa09429, 0x44c8d69429416, 0x8f0036c866941c, 0x44c8d6849416, 0x89056849416, 0x8380b6cac2941b, 0x20002c02b4d54ae931f8c209428,
0x101d37024209429, 0x646b4aee4942d, 0x646b4ba4942d, 0x402f4b9d0fa142f, 0xc8d68249428, 0x8b7f007942d, 0x1000160a02b2e1854dd7eaf60942d, 0x8000028b593fcf656eb60941b]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked4 : checkPacket oracle packet4 state4.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state5 : {s : Snap // s = advance oracle packet4 state4.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet5 : List Nat := [
0xc8d6942941b, 0x402f4b2c9fa09428, 0xc8d68493a6, 0x10568493a6, 0x2000000a900413, 0x8d0b3a409416, 0x4a00b4964941b, 0x2d3820002941c,
0x8d0b3849205, 0x1040255dfa49416, 0x20c103c25019232, 0x4ad01e901941b, 0x2704d51a32ad429232, 0x2098e1557febda9b619232, 0xeb55e791c0, 0x11a00849205,
0x200849205, 0x202400000078009232, 0x43a8493a6, 0x9e3e802940f, 0xa8493a6, 0x100c5849412, 0x1006849412, 0x2000000070014849416,
0x10e4801941b, 0xf8e19416, 0xdf84941f, 0x124034d425, 0xf849416, 0x448493a6, 0x849205, 0xcca9af076193a6,
0x1316b59755be96193a6, 0x1316bd755be96193a6, 0x40990ce869411, 0x4c5b4e4329619412, 0x23476ccdb8a19412, 0x2357a2b9db8a193a6, 0x98b538d20619411, 0x2357a2cdb8a193a6,
0x2ea7d287412, 0x6c32a429414, 0x100750e19416, 0x2354e769ada42941f, 0x468e6db8a193a6, 0x11be4b049428, 0x84810000d46b5c2ac29429, 0x1512ab9b9d5904942d,
0x200048000e82431, 0xc8000429432, 0x46af45908a19429, 0x100000662da722bdc8a193e7, 0x4000002d5c50c8c29433, 0x200000cc5b6c50c8a193e7, 0x1512f9b9d5904942d, 0x4000ae879434,
0x8d1c5908a193e7, 0x1550e19429, 0x5321fae990742d, 0x3ba3471cf647a4909a, 0x1480a42992429435, 0x8d1cd08a193a6, 0xc84293e7, 0x416ae02ab269436,
0x8d1cd0a193a6, 0x11a030a19232, 0x26f01e039204, 0x1b2c8000093a0, 0x262df2d04fe193a4, 0x98b1c3b8a191b7, 0x1512b59d0cdf8d409204, 0x8d05c3b8a193a4,
0x8d1c3b8a191b7, 0x46af468a191c0, 0x17301d210619204, 0x98b1c548a193a4, 0x98b1c68a193a4, 0x9544aa4e4b50293a5, 0xa8d4a80493a6, 0x544aa6c61950293a5,
0x2a255362dbc8c293a5, 0x2a25b62dbc8c293a5, 0x8d1c68a191b7, 0x13d8664291c0, 0xba86000093a4, 0xa98e000093a5, 0x10ec03cf36593da, 0x544aa6c79084293a6,
0x11a380219078, 0x11a2a80091b7, 0x11a00e19078, 0x5c25563917f6191b7, 0x11c51b8a191b7, 0x11c3b8a191b7, 0x26d800009232, 0x54170030c8393a6,
0x477001c8c293a6, 0x497001308793a7, 0x1004c8a193a6, 0x2018a191b7, 0x400000f5e802193a3, 0x102a80493a6, 0x1900e68293a7, 0xaf451a193d8,
0x11c51a193a7, 0x15e802193a3, 0x23802193a3, 0x200e19078, 0x80034009908391b7, 0x6cde000293a3, 0x8003c1000e793a3, 0x46be43b8393a4,
0x8d1c3b8393a4, 0x81f42c8ca093a7, 0x8003c100530aca093a3, 0x8000f0070c8ca093a0, 0x98b1c738c293a3, 0x98b1c68c293a3, 0x4c5be468391b7, 0x4c5adddd20293d8,
0x98b1c68391b7, 0x3f62d6b3e2dc293a3, 0x11ba42042093d8, 0x8b1c3b8393a3, 0x1000380038ca093d8, 0x83642c8ca093d8, 0x85dc00716093da, 0x5dc0010ba093db,
0xaddc2c8c293da, 0x8f1c2c8c293d8, 0x100048000593da, 0x83643187a093dc, 0xc84000293e3, 0x29003d7a09200, 0x8b1c68391b7, 0xc8a093a3,
0x17042d9823db, 0x89d01684a093e3, 0xa80014a0940f, 0x14829e4784a09410, 0x981bc784a09411, 0x43a49414, 0x3e3e4f215765940e, 0x8b1c3c29232,
0x9e4287a0940e, 0x98e968a0829411, 0x116380191b7, 0x45839125, 0x80209232, 0x106b8393a4, 0x2018c2909a, 0x1782839076,
0x201839076, 0x178059007, 0x20049007, 0x7d669027, 0x5669027, 0x2001839031, 0x14839031, 0x839000,
0x8019007, 0x9000, 0x22006, 0x40007, 0xe8d47215074008, 0xcb546a87504e6ab00b, 0x8aa3543a975460eab00d, 0x1576a8955506a085c0b027,
0xf94164128102d, 0x4328ea9553b8c3031, 0xc82d54e839062eb044, 0x92d6e839085f4151044, 0x800241ea0025074, 0x2ea5d6a8003076, 0x2b2353e9d93a53078, 0x56aaab372b8c309a,
0x1b6ab552aaa4ddac2e6ab125, 0x55416a80040b1b5, 0x2be76ca8564192eefa51b7, 0x175b3b5402c32b1c0, 0x1900f29e6ab200, 0x105e83d684204, 0xae520ed205, 0x6daa7faa95551a8ed55d5f42e6ab232,
0x153582b596b95c66d09a, 0x4395aba50f204232, 0x2b76a975aa0033a0, 0x2905cac83907a1913a3, 0x2a6b056b2d72b8c309a, 0x22ab417aa96d6bae6ab3a4, 0x10a417e38043a5, 0x15682b597a95c66d3a4,
0x66ced590aaa80efa12b3a6, 0x8cedd9555551ab56d6eefa153a7, 0x11eed2f9d00efa2b3a9, 0x376735aceaaaa80efa12b3d8, 0x54d60ad6432b8c309a, 0x94d6bab2aab6f1a9fed413d6, 0x6742a68547a9e6ab3da, 0x12854d6159555b9254ef366d3dc,
0x8cedd99555346d73577fd3a6, 0x32d53787547a96aa90ab3de, 0x22a9af556555461ba9dc66d3dc, 0xcc8137939f05413de, 0xa41e116a0c13df, 0x416a9655aa0033e1, 0x270a9ad6556555450bafca433e3, 0x4a35266555450bafadd413e7,
0x23a9ad6556555450bafca433df, 0x1535eaacaaa8c3753b8c33d6, 0x65aadd55955516ad7777fd3a6, 0x3a1535aeacaaa9372a023da, 0x2550c2d0013dc, 0x2a6b056b2d5b8c33a6, 0x4aa35674752b466ab3da, 0x255d5255655542c9b46a6b3da,
0x8505e8f6843df, 0x14eab755655542c9b5f5413e3, 0x52006b4e92b3e7, 0x2a6b05f27933b8c340e, 0x65aad56a8b93c0b40f, 0x8ea165543cb4e92b410, 0xa9af555555541d99dc6d5411, 0x15358755546adb33b8c3411]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked5 : checkPacket oracle packet5 state5.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state6 : {s : Snap // s = advance oracle packet5 state5.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet6 : List Nat := [
0x54d60ad643b8c309a, 0x21094aaa5e4123a6, 0x46926655541c823d0ceb3a3, 0x292cca64c2b29572b8c33a3, 0xa8c69550540e, 0x292cca646b2d72b8c33a3, 0x233966565555546a0d95c7a5411, 0x2339665656646b2195c7a51b7,
0x66f42eaa96125e5411, 0x4d610c8d6432b8c31b7, 0x4d60c8d6432b8c31b7, 0x4d60ad6432b8c31b7, 0x4d60ad643b8c309a, 0x400000028000e1b7, 0xa7d565435bd753b8c33a3, 0x174faaca86a7753b8d413a3,
0x10e400026ab412, 0x15348d65476adc66d3a3, 0xea92ab2b2f3c9acc6a90ab3da, 0x54c5ad643b8c33a3, 0x4c5ad643b8c309a, 0x4c5be43b8c309a, 0x8d528ceaa150c63a3, 0x54d65955b9ad8dd43bad53da,
0x9af642a373f550a8263ed413, 0xbc73e9507414, 0xa9acb2ab735b1ba877433da, 0x15358755546e2a95c6d53d8, 0x27a0f509575dc3413, 0x2a6b2caaf432b8c300d, 0x2b6acaeaaa8439346913d8, 0xb574ed5546e1b9750dc33da,
0x215282c73416, 0x10b57ed5546e11ba877433da, 0x131a92555d01417, 0x2a6b6aaf432b8c300d, 0x26b6aaf432b8c300d, 0x94c32ac8ddeefd4b3ba153da, 0x4c3aaf432b8c300d, 0x26b2caaf4e0b8c33d6,
0x9aca3b9addcafca433da, 0x16ab552aaa4dd9a42e6ab3e3, 0x26b2caaf43b8c33d6, 0x1bd525ed549559b3a433da, 0x845d3f39f03413, 0x2b6876546e17ee6418, 0x4d63b55b9ab86fe77433da, 0xacd6d5551bad64efaea95027,
0x135b557ad5b8c3027, 0x26b6aaf43b8c3027, 0x2978a6a7393b8c3031, 0x2697a86a7b3b8c3031, 0x2697a8e7b3b8c3031, 0x66754d3e1555097e57caeea6b3d6, 0x5aa69f0aaa8df56f7e7740b3d6, 0x102e6a3cca9433da,
0x4c3aae543b8c33d6, 0x4c3aaf43b8c300d, 0xb9ed452a98c3027, 0x4c5af43b8c300d, 0x26f6b9ec3c0b027, 0x98b1c3b8c300d, 0xa9ad642aaa356cbd87544027, 0x17a975aa950014eb031,
0x261ce85d552c50612b09a, 0x33aaaa5959d55501b0612b09a, 0x2ef2aff3baaaa1ed56f7e509a, 0x1906a3540013d6, 0x20742eaac9f20653da, 0x3b2aff3a15551a9ded56eebe53dc, 0xe80003e80753e3, 0xb80b534006a48441b,
0x80d556855e093ad524f5179, 0x643972adcaa42fa1d52a84e5550b32f, 0x102102152ca06541b, 0x25c954d7d5532aafa10fd85edc132f, 0x41954d7d5532aafa10fd85edc132f, 0x4aa6bf3a15551a9dfec2eebe532f, 0x25535e855546a72dda984432f, 0x9600351564ab41c,
0x16a96552aaa7a8ab4aeab41f, 0x6cc7eaa961487473428, 0x16a9654aaaaa0fceb4aeab41f, 0xc8652540e286429, 0x326350aca95555430ad9c21aeab431, 0x204c7eaac87b206541b, 0x1937d36555643d5504364ab432, 0x25535e855546a72ddb84432f,
0x25535e855546a5ddb84432f, 0x1929c02ca85431, 0x2556eaaaaaaa80eca985c1433, 0x925524aa0203434, 0x4b3750a1591aebfda86be5435, 0x954d7a15551ab6d526eeab65435, 0x41d4b2ad50f2084436, 0x4aa6bd0aaa8d4b2a9844433,
0x800d5154e4ab435, 0x138ad141c5581437, 0x8000ce84e8075439, 0x954d7a15551ab7f6d5dd5c1179, 0x42da1287155dc3541f, 0xb80b503ea68002362, 0x4aa6bd0aaa8d4b2b844179, 0x81bd52555555549bf1ec132f,
0x2585655aa1595002eb433, 0x40deab7555555541faddcb132f, 0x1509aa136c0043a, 0x1037aadd5555555012b84432f, 0x2a6bd0aaa8d4b2b844179, 0x10576cceabe432b844031, 0x1391cd0800132f, 0x4d60ad55432b84179,
0x10b684aa375faddc35446, 0x2d4eaa57e0841447, 0x45eab742aaa375faddd44446, 0x9f61242aaabfbf50e42461, 0x4d60ae5432b84179, 0x4c5ae5432b84179, 0x525994c8ecc32b844447, 0xa4a14c8ecc32b844447,
0x42db2914c32b85c1469, 0x745492900d546b, 0xa4b32a5284c32b844469, 0x525994aecc32b84446d, 0x4c5af432b84179, 0x472a92551ea0246e, 0x25535acccaaa83d68447a, 0x4b751a9ad75754e72ccca854a5,
0x12dcea6b0aea9c1d3a9844a5, 0x80000d6459161534dd, 0x4b73a9ac2bab7a0e9dcf54a5, 0x16bc3a28003511, 0x5de1d505aa003513, 0xa9af42aaa356e9dcf547a, 0x83ab7542addf5e854a5, 0x961d56ab5552bd4d81515,
0x4b0eab564aaa93bfdf2814a5, 0xa9af42aaa394e9dcf547a, 0x1f1527beb2a55b0014515, 0x1f6c954b2b2555b01c1516, 0x4b92a9af6655542da55c295522, 0x832a9af556555461db5c5534515, 0x190c3aa355466b5c295522, 0xea81d51ae02582,
0x1907aa1655466b5c295591, 0x83a9af556555461db5c5534515, 0x5babaaaa37d0dfc9c4418, 0x472a92552560246e, 0x2a6bd0aaa8e453b844418, 0x4d60ae543b84418, 0x4d60af43b84418, 0x203cba1840d568447a,
0x6c192a9a7d755546ff3b84447a, 0x1305e4e85515, 0x20caa69f0aaa8c1d3b84447a, 0xc83d5586bd2e9dcf5595, 0xa9a75586bd2d99dcf55ac, 0x100000d536f5563d593cbac9efca8c45af, 0x41d4c5af4a1b8447a, 0x54c5af4a1b8447a,
0x40001e0fc20429281595, 0x1907aa6855466b5c295591, 0xd8e75257555429cb4e92b5b3, 0x80000faab7aa8957f035b4, 0x81bd52575554619cb5c295591, 0x54c5af43b8447a, 0x8000000b5295ed2bdf772cb8445b4, 0x4c5af43b84179,
0x105d4f7bb4a876c4418, 0x98b1c32b84469, 0xba80247a, 0xb8c94a5543c1b5b8, 0x2e73e0c875bd, 0x98b1c3b8400d, 0xc861f182a0092b179, 0x8eb271eacea8b5f57041b469,
0x9733a63d595d591acda55ed66c1b5bf, 0x9733a63d595d591acda55ef6c1b5bf, 0x41ce98f7575647a1ddb844469, 0x4092550ac80ab826e5bf, 0x49937d3556564617bf51841ab41b, 0xce98f74b239557ddb84441b, 0x19d31ee96472aaf2b84441b, 0x4204c7eaac9f2046432,
0x169fa280035c8, 0x33a63dd2c8e5432b84441b, 0x4079a003524e6b5c9, 0x64da169280012535ca, 0x8fa535585765f77dfec2eefa15179, 0x832bac3ab23590eed4c6d55ca, 0x832bac3ab23590eedc6d55ca, 0x425e075155c4d5cb,
0x22fde908095c7d5df, 0x832baf575647a1ddb8c3179, 0x2575e96472a1ddb8441b, 0x641282fb4acce815ca, 0x95c72c8e5432b8441b, 0x33a63dd0ac8ecc32b844469, 0x2575eaeac8f432b84179, 0x4aebd0ac8f432b84179,
0x4aebd2c8f432b84179, 0x95c72c8f432b84179, 0x987a15dbbd6b9dc3b41b, 0x83820a65452b844469, 0x2042e855324a8546f55e0, 0x5ea525406ab5e1, 0x3ef5d29dd76fd5f6c92b5e9, 0x4a0e85532a2954c2f55e0,
0x45ebae54aa537538e6eefa55ea, 0x466000065ec, 0x94d57abaaa53b16edcf55e0, 0x12baf57557a1ddb84060, 0x2575eaeaaf432b84060, 0x3a630c9fa84a2975c3b5e0, 0x4aebd0aaf432b84060, 0x80ea354e2a845f1,
0xb4a12c94d00115f3, 0x19d31ee9b2af72b845f5, 0x4aebd2af432b84060, 0x95c72af432b84060, 0x1032b69507179, 0x3a2b9d7b6956815f8, 0x11d5ef4deb2ab3a33abfab5c65fb, 0xb961d285575741fab82e92b5fc]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked6 : checkPacket oracle packet6 state6.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state7 : {s : Snap // s = advance oracle packet6 state6.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet7 : List Nat := [
0x5cb0e98c332aba0fd5c17fbb601, 0x23dde98f75567460fd85dc0e5fb, 0x2bd04a16d504602, 0xdde98f4bab952fd85dc0e5fb, 0x37a63d2ead55432a984603, 0x37a63d2ead55432b84603, 0x6f4c7a0ad55432b84603, 0x8139aacbab952fd85dc0e601,
0x97b202ccac81604, 0x17597572a195c6e601, 0x2eb2eae5432b84601, 0x12f655ed5546e7e950ac8160f, 0x5d60ae5432b84601, 0x5c5ae5432b84601, 0xbfaabeb86fd5ffc73603, 0x8bd75ca954a6ea2954de5469,
0x10021552c802155ea, 0x2eb057a195c6e469, 0xb452ca8004d1603, 0x5d60af432b84060, 0x5c5af432b84060, 0x4bd90b95cb84469, 0x2aaab216cb97ce601, 0x2000045acec975664b29725760f,
0x5f4c7ba51c13b84612, 0x9525385cd6d376f69561b, 0x2e01741b47dd5561c, 0x1506a3545aecc8f5561e, 0xae98f564a3b86fe75c661b, 0x21d544aa84b297257391, 0x574c7a09c20b85fc561e, 0x2ab20555564b297257391,
0xe8c094c8761f, 0x5564592be5deefdb257391, 0x74c7ba51c13b84612, 0x800017a52ecac83d6b8161b, 0x1900125072d61e, 0x46ae815d3c206621, 0x25940d29820622, 0x2ab29d5550c9e5deefca7e52d391,
0xe98d251c13b84391, 0x1d30dcfaa7d9b784612, 0x5c5af43b84060, 0x276dd959d91acad98eed4de55bf, 0x2776359d9d91acf98eedde5623, 0xdc8ce950a53626, 0x336a3529647be52b84623, 0xbdaa03d404e627,
0x4a0b20940e404628, 0x11fc2aabd955d392ecfd85dc0e3a6, 0x81342559012562d, 0x554795993cecfd85dc0e3a6, 0x46b0ae85214dfc8162e, 0x472c8f432b843a6, 0xda9ce590a53623, 0xda8d75ae5db571b5c662f,
0x336a7d99d72ed98d55fe5c615630, 0xc98659285631, 0x49286dd3ac9495633, 0x472af432b843a6, 0x32aa53b4ab5c3b630, 0x45af432b843a6, 0x45af43b84060, 0x3a630c98dee61975c3b3a6,
0x3e30d8daabaa15c0e5e0, 0x1d3185adbb4a8746b62f, 0x2a6875b3aa48a53634, 0xda8d75ae7bb5275c3b5e0, 0xf86138e405bb634, 0x8b1c32b845e0, 0x8b1c3b8400d, 0x254852bafe743e060,
0x20855a95595bcec815e0, 0x5e3509b2aae3c8162f, 0x21312e9553eb5c3e62f, 0x130043b84060, 0x10043b8400d, 0x2357b855546b295c6e060, 0x20c6a1dd0aaa8d584653dc, 0xfa852bab23597a95c1ed411,
0x2b0210211c662f, 0x207749d555501253635, 0x2308d6b5550eedc7d636, 0x56ee640bd6a9274ceb637, 0x1f50a42b23597a95c7d411, 0x2285646abf2150c6637, 0xee92b2aaaa03b2ef2ed639, 0x80790806bba0bd5563a,
0x2308ed756aabe52b8463b, 0x2308ff56aabe52b8463b, 0x46a9d4a8dc2950c1d63c, 0x4611ad72be52b84060, 0x47eb54104e2a84636, 0x81357d5dd772c8d5cc3518462b63b, 0x204d5f5775d723573b4a8edc62b63b, 0x4cf492193024663e,
0x4611ad7be52b84060, 0x874c9e4232a98463b, 0x177d09542aaa356f9d5dc615640, 0x2bae12a855546a70a94d5e5641, 0x13dbd48757e95087642, 0x4613646aabe52b84411, 0x874c8d5cc32a984641, 0x2a309542aaa3573f9d5dc65643,
0x235d2a855546ae294d5e5643, 0x462a646ae6195da646d, 0x4613646b3e52b84411, 0x27d4856527e950a85642, 0x235d3646e6b6950e81642, 0x4613647be52b84411, 0x454b956432a984643, 0x276ac8554de7157465644,
0x2a28554de294d5e5644, 0x46ba90aa9bc529a84645, 0x1d0941a2b646, 0x461356b3e52b84060, 0x461357be52b84060, 0x8c26c8e5432b84411, 0xdbc032a85642, 0x8c26c8f432b84411,
0x8c26af432b84060, 0x8c6c8d55432a98409a, 0x8c6c8e5432a98409a, 0x15f585646b21194d5e53a7, 0x217f58555472395de0d411, 0x1f3e46aaa194d5e53a7, 0x11d9beab634aa9a950c6411, 0x8c6c8e5432b8409a,
0x8c6c8f432a984411, 0x9ffd642aaa3b3f9d7465639, 0x4c6a15555a294d5e563b, 0x235b2d55476294d5e5639, 0x8c6c8f432b8409a, 0x8c6af432a984411, 0x2a1554cb6294d5e546d, 0x8c6af432b84060,
0x1959526555554ff1a509a, 0x5c12a9646b2b6632a984411, 0x46c8d55432a98409a, 0x46c8e5432a98409a, 0x2a3646aaa195de53a4, 0x36e190855546d194d5e53dc, 0x23646aaa195de53a4, 0x46c8d55432b843a4,
0x8bd5242aaa375f9d5dc6125, 0x174812950873a7, 0x46c8e5432b8409a, 0x2105b23573bbf50c0bb125, 0x15d24b235732f9d5dc653a4, 0xcd81292873dc, 0x4f23b3b4ab5c3b411, 0x46c8d6432b84125,
0x46c8f432b8409a, 0x46ad6432a984125, 0x46ad6432b84125, 0x46af432b84060, 0x8e925406a48409a, 0xc8d6432a984125, 0x1063e55564d312fa53a4, 0x4385c50ac8d46a6350c63a4,
0x4194b0acbc0dc65432, 0xc8d55432b84446, 0x42e15646afa950c3b447, 0x646b2195de546d, 0xc8d6432b84125, 0x2e2646ef6950ac81446, 0x543e472a195de546d, 0x543e47a195de5411,
0x43e47a195de5411, 0x87c8f432b84411, 0x1f00614b446d, 0xba5214800d5bf, 0xc8f432b84125, 0x42e25ee61ab522b411, 0x41c04538aafaa4d446, 0x1509aabb38aaeb2a4d5ca,
0x521855d27d25c65df, 0x87ad6432b845df, 0x12b5ab573b4a856525630, 0x74c36bdcc165639, 0xfbb5ab573b4a87525630, 0xad6432b843a6, 0x5d2a09dd4550a8541b, 0x2000004805c954e48c0b5df,
0x1349f408001630, 0x2a0000f243eb63b, 0x402ca8039017a563c, 0x84094aee1954de5174, 0x8010aa9643c655df, 0x10150aaaea850dca76eead363b, 0x8001ca0492a85725eed215641, 0x94386550ae30a8ec3234641,
0x43ad9b8bfa5776ba84edc65643, 0x21fcddb3eee5776ba84edc65643, 0x467d8fad5995282a53ad22b645, 0x43d7a195de5174, 0xdeca4aaa6ff6295c7665ca, 0x4a1ed42a55282a630a8d5c2b45df, 0x56cd2af432b84641, 0x7cd2af432b845df,
0x8b2af432b845df, 0x87af432b84174, 0xfbb5ab753b4a856522b41b, 0x57a195de541b, 0xaf432b84060, 0x235f21954de5031, 0x235f2195de5031, 0x42e73e4e81125,
0x46be432b84031, 0xbb5ad39b4a85646b174, 0x10bb5a197730d5a7fb3a6, 0x1f769643ee76928a2b41b, 0xbe432b84031, 0xab5ad57b4a8746b174, 0x1bf79f57b68746b1dc, 0x11c32b84031,
0x8da1a99285060, 0x2a5954aaa8395684174, 0x83daa3d404e1dc, 0x2155242149402e423a6, 0x103d54a5ec8aa023e1, 0x4232dfe574fd65665499791c8c0bb418, 0x1f50d675555286a7a37e418, 0x7d5ab21591e97566f1fd41b]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked7 : checkPacket oracle packet7 state7.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state8 : {s : Snap // s = advance oracle packet7 state7.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet8 : List Nat := [
0x100000001600005bd, 0x20000000b00045ca, 0x8000000b00005df, 0x2000000580065e9, 0x800000580025f5, 0x400000001605f8, 0x100000000b663b, 0x80000000b4641,
0x1000028000e18a, 0x21480000249343f, 0x420042000047643, 0x2168000014d143b, 0x1d900000015442, 0x2a1000000215444, 0x2080208000732c, 0x148129000013644,
0x1680ad000011645, 0x1281a5000015647, 0x1501aa000025649, 0x1d00ba0000164c, 0x1d2800000701f, 0x12c800000991438, 0x16a800000d101c, 0x14c80000093324,
0x10c800001295443, 0x940d280007330, 0x148129000245650, 0xc8099000015654, 0xa409480000d657, 0xa80d5000017658, 0x420042000041659, 0x29280000145032,
0xaa800000d55440, 0x14a800000ad7445, 0x152800001a5343d, 0x10a40000124d42e, 0xa9400000d2d42c, 0x12a8000000d2f5, 0x11a0a4a84750143c9, 0x420042004765a,
0x2148002493407, 0x10c01faa06151a9, 0x21f800061536d, 0x29180525001126, 0x10a400124d3f6, 0x805d086d1f41387, 0x20416542080411d7, 0x100b2a10165411f2,
0x420042004165b, 0x403aa84b296aa573a2, 0x264800023b5, 0x1d00ba00165c, 0x12a80000d33f, 0xa94000d2d3f4, 0xa4094800d65d, 0x148129024565e,
0xa80d5001766d, 0xc80990015673, 0x940d280701a, 0x96c32a800534e, 0x674000b2951a0, 0x1d900001540a, 0xaa8000d55408, 0x1d2800072bd,
0x2928001452b3, 0x14a8000ad740d, 0x66c001e5553e5, 0x10c800129540b, 0x36049743434231, 0x9a8000d4175, 0xab8001434186, 0x2f04104007c389,
0x64dd550003436a, 0x820e9492e8013343, 0x10000000b0002674, 0x10c807acac040, 0x148341acac13a, 0x235815431be, 0x1f242c52ac, 0x19503d4318e,
0x216814d13cb, 0x264802380, 0xa8d2d65240, 0x1b700f519b, 0x15281a533cd, 0x214824933cf, 0x14c80932a1, 0x336002531e3,
0x807acac12a, 0x1d080d431d4, 0x36100141fa, 0x12c809913c8, 0x168ad01165f, 0x16a80d12e6, 0x12a800d033, 0x2928145283,
0x94d287012, 0x1d280730c, 0x1002156804a5369, 0x2082087301, 0x800ab4368e538f, 0x208020807302, 0x17b5405ac123, 0x22802163,
0x21694d1393, 0x3b23bfcbcba34374, 0xa4370cb747191, 0x214a493397, 0x42042047675, 0x2929452a2, 0x14a8ad739d, 0x14929245672,
0x4995d2641121, 0x10a524d386, 0x42042041671, 0xc852bf48451ec, 0x852bf2a845246, 0x1001d516a0f411f6, 0x264821b6, 0xcbeec51c6,
0x4a0c537d, 0x15d8203e, 0x22821cd, 0x1d50272f41385, 0x1d2872c4, 0x1d901539a, 0x12a80d30d, 0x1d0ba01670,
0x54fa01120, 0x19083f26411fc, 0xc899015668, 0x10c929539b, 0xaa8d55398, 0xa8d501766c, 0xca80d97a539e, 0x12c8991390,
0xf98e951a8, 0x16a8d111c, 0x107b543ac82192, 0x103a82f5651f5, 0xa94d2d384, 0x22643ac170, 0xaa80d553d0, 0xbbe812d73e0,
0x14a80ad73d5, 0xfbe41615197, 0x2a1002153d4, 0x21f015378, 0x40000000b2678, 0xacac155, 0x20e002, 0x80000005e67c,
0x40000005c67d, 0x40000000b000667e, 0x10000005800467f, 0x980000068002680, 0x800028000c19c, 0x22800002003, 0x6400004e1c5, 0x5400006c1c4,
0x1240001261c9, 0x21680014d1403, 0x16a8000d10b0, 0x12c8000991400, 0x1481290013681, 0x1680ad0011682, 0x1281a50015683, 0x1501aa0025685,
0x14c80009301b, 0x1528001a53405, 0x2a1000021540c, 0xba800023dd, 0x107b545aa82153, 0x105ab547a82150, 0x228002001, 0x64004e189,
0x54006c188, 0x124012618d, 0x25b0c04ac36f, 0x107b545ac24d, 0x4a00c534a, 0x22540b51e4, 0x15df00b419e, 0x10a4124d3be,
0x5556432ba83aab25370, 0xa49480d653, 0x1d900153d2, 0x10c812953d3, 0xa940d2d3bc, 0x129a501566a, 0x12b8161524c, 0x14929013664,
0x10c55dd5538b, 0xfbe56151da, 0x14c89302e, 0x2a1021539c, 0x151aa025676, 0x1529a53395, 0x11ca4131aa, 0x2736ba151c7,
0xba821e9, 0x5544ab82167, 0xcacac12f, 0x10bfb45531d9, 0x85555eb16453aa, 0x800ac8791653f1, 0x81727cac133, 0x3a0c131a3,
0x1002159014a53f5, 0x40df27cac1ba, 0x17245a831f3, 0x1001529652d433c4, 0x11b27cac278, 0x2e75dabe41653fa, 0x201d5664796ab253b9, 0x17ace84b7256473ff,
0x327cac000, 0x405a2aa474965375, 0x2ea6dabe41653fb, 0x13effa5dcc165401, 0x1000154c8b3402, 0x805e973a02007, 0x12405d006, 0x557ebab23d2da54f460d422]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked8 : checkPacket oracle packet8 state8.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state9 : {s : Snap // s = advance oracle packet8 state8.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet9 : List Nat := [
0x20b54bad500a4ab425, 0x3ea356aaa50d4f460d41b, 0x3ea1ad6aaa50d4f465418, 0x84be1ba485422, 0x2636ab5eaa595161542f, 0x461ad6aaa50d4f465418, 0x1f56b55541e9d4fc5688, 0x7d4d59597dd2da54fc20d68c,
0x3ea1ae46b250d4fc2568f, 0x461ad6aaa50d4de5418, 0x3ea356aaa50d4f46541b, 0x3ea356aaa50d4de541b, 0x843905d6ec8168c, 0x15c8c1668f, 0x3aed554bd55ff5e76521542f, 0x46356aaa50d4de15418,
0x46356aaa50d4de5418, 0x1f56b55541e9d4da641b, 0xa82060035412642f, 0x10194d2802c2545b4, 0x12ffd4361feca856d2faba545b4, 0x230151aa00561d, 0x15f50aaab952da54f4265b4, 0x22c85cb0800001632,
0x22c84086542800015a3, 0xfaad6aab950ada5c3a5525c9, 0x1900d39caa6ab632, 0xfa9baab952da54da65b4, 0x1f5375572a50d4da641b, 0x75cd292a592855b4, 0x8c6ad554a1a984418, 0x87556ed55b2359bbb372821541b,
0x875552ad5aaabadd9bcca822b41b, 0x151ab5552da54de541b, 0xfac9d41e5522, 0x11ab5552da54de541b, 0x4bb0dd6e855c9, 0x5c4caa8195b2cc6632, 0xbdeab55af5575b951615632, 0x20c83668c,
0xeab55af552caacde15690, 0x2f041047a802693, 0x2357065233a877d6a844ab694, 0x1d51af552cad4de55af, 0x2356aaa50d4de541b, 0x4ddd5c2d50d2ccaaa8345af, 0x80a8d590f202690, 0x1709332b23d2da54c7d5ac,
0x46ad554a1a984418, 0x2752556555461db5c321541b, 0x19006a035415ac, 0x819d70755744b57fc15af, 0x320c96847b5cb4695, 0x5649646b27054de55af, 0x40aaaba1e5beaa4ab695, 0x249646b2794a984696,
0x832aadbcaca8556d6b0d4516, 0x1900e116a0c1697, 0x81a140000d820b547a802698, 0x2356aaa1d4de55af, 0x1000079555b2baaaa286ff66434516, 0x9d495595551ae4e5af3295698, 0x55c105aa1501aa4ab69a, 0x83ab42ab2aa2d5af2aa4d69a,
0x564a15597aab56feaa4d69a, 0x546ad5543a984516, 0x46ad5543a984418, 0x32556ac855545fd486516, 0x1537555460d9a55d2155af, 0x64633aeaaa830cd43e1569b, 0x2a356aaa50dde56a0, 0xb92a5254a036a4,
0x4b05aa0796866a6, 0x2356aaa50dde56a0, 0x96d53665541ac9cd5a66a8, 0x106a5655b2a720dd954cb5a35180, 0x80000d5154e4ab42f, 0x2a356aaa5b4b8400b, 0x546ad554a1b8400b, 0x137ca41505dff281180,
0x46ad554a1b8400b, 0x152556555461da55c321541b, 0x405a8200b556846a0, 0x3607ca85579006686c526a8, 0x40001e341492816a9, 0x1b064f6d29dfd954aaa55d21726a0, 0x400007aa0cb5e10ab6a8, 0x2356aaa1dde541b,
0xa92ab2aaa30e4daf3290d410, 0x7400f47b4e4ab695, 0x41d5baab2aaa30edaf3290d6a0, 0x546ad5543b84410, 0x46ad5543b8400b, 0x80bd072a02410, 0x17242aaa779529fc8a2b418, 0x20ab52aaa3579529bcc8a2b41b,
0x15c831d698, 0x2a155546ae7d3b8441b, 0x8009950b569a, 0x124af732eb5d2156a0, 0x2495ee650dde56ac, 0x2356b250dde56ad, 0x2108210e940d2b6ae, 0x172432b73d99dda66af,
0x172432b73e9dda66af, 0x23700d25016b0, 0x336e04add9574e66b1, 0x8010e806d01c76b2, 0x11ceeea532da5da66ae, 0x1482bbaa6f995ff2816b1, 0x46ad64a1b8441b, 0x124ab597a5de5418,
0x24956b21dde5418, 0x492ad643b84418, 0x23712a3b864fe74e6696, 0x7dc0909b99c3ae66a8, 0xb8375d5b864fe74e6696, 0x231ea3b86fe74e66a8, 0x7de0109c9c3ae66ad, 0x46ad643b8400b,
0xec9bb6655564f559165418, 0x19d03b2b20f7e53a50b41b, 0x64a6ed90aaa8d7d6f5e67522b418, 0x2580082741efca410b696, 0x8b51aa062ab816b4, 0x17b53565764f376b2f32b273e536b8, 0x4d59997d592abdde153696, 0x1398d251c70b846b4,
0x4d59997d592abdde5696, 0x4204cafce816b8, 0x4a6aeec9e4bbf3bba50b6b9, 0x135432fab250dde5696, 0x26a8646b250dde5418, 0x10b2a116542001696, 0xc9dc59955518d6f5e675250b41b, 0x56ae2aacac8f5d6f5e675250b41b,
0xa809d3b814469, 0x956aaa50dde5418, 0x269646b250dda7316b, 0x269646b250dda616b, 0x46582a92bb3e6281, 0x4005a01f4d08b9142f, 0x12ad554a1b8416b, 0xad554a1b8416b,
0x4c36bdcc162b418, 0x152d565647a50dde541b, 0x7c230ea9ef6f5e675253639, 0x4bfab250dde541b, 0x956b250dde541b, 0x56b250dde541b, 0x265ce8a650dc7d639, 0x97f564a1b846b9,
0x9965094c3b846ba, 0x12ad64a1b846b9, 0x130c3a128036bb, 0xad64a1b8416b, 0x40bc21555959142732e5d59d553b9, 0x265aacacbce0b843b9, 0xad5543b8441b, 0x4cb559514ce0b843b9,
0x97f5643b843b9, 0x12ad643b843b9, 0xad643b8400b, 0x492be43b8416b, 0x17075429995bd70873b9, 0xa6cee41632b41b, 0x75c50552cecc8161c, 0x46be43b8416b,
0x9861d6c800b3b9, 0x80be43b846ac, 0x202657e74d36ae, 0xbe43b8400b, 0xa92baaaa375d9b5d21516b, 0x1f525755541ca9cd43e569b, 0x1f5242aaa375e9dc3e5316b, 0x1f5242aaa375e9dde5316b,
0x7d5452aaa75261841688, 0x1f5242aa77dd6e8569b, 0xfaa8b32aaa375e9dde56ac, 0x2040631aaa8536af, 0x8002c6ae0c8657ebadf7d6a846b694, 0xa933bfba50dde5694, 0x1f5514aaa9d5299f4e66ac, 0x3feaad90aaa8df56f7e74e66ac,
0x2f0ea82d5172026af, 0x152677f74a1b84694, 0x1f55142aaa375e9dde516b, 0x10ea83215554efd9f9525425, 0x10a12aad2816b9, 0x87541370aaa8df7f5e656522b6ba, 0xaa8af6aaa375e9dde516b, 0x21d50642aaa9dfb3f281425,
0x4f7d5552855e6516, 0x15515ed5546ebd3b8416b, 0x5492af4a1b8416b, 0x546af4a1b8416b, 0x100007a490cb7429281595, 0x2755142aaa376db5c3215591, 0x546af43b8416b, 0x17252dd5bb9087591,
0x82bb5654addf97855b3, 0x170642ab63df91e82155b3, 0x3274833f65d2ce5694, 0x56ead90aaaa756e57e75255b3, 0xb9293beaaa96674e6516, 0x8b7252d50a9eb5c956ac, 0x492af4a1b84516, 0x64ab1cc836591,
0x46af4a1b84516, 0x170642b29770dfce81595, 0x20f85770dfce815b3, 0x2e0c941770dfce81595, 0x46af43b8416b, 0x8d1ca1b84516, 0x8d1c3b8416b, 0x95251c70b84516,
0x829ba5643a375eb427d5b4, 0x4d2b974a1b84639, 0x4d2af4a1b845b4, 0x12af4a1b845b4, 0x251ca1b845b4, 0x2649f54a65d6b81612, 0xaf4a1b84591, 0x2649db65d6b81639]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked9 : checkPacket oracle packet9 state9.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state10 : {s : Snap // s = advance oracle packet9 state9.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet10 : List Nat := [
0x86138e405bb634, 0x11ca1b84469, 0x1000053eaa954ab7771b9577541591, 0x11ea115de64e7e77435b4, 0x1086c02a6b639, 0x2a2a54a1ef76ac, 0x10120000407256c954748c0b6b4, 0x10000663f74a3d0532026ba,
0x203a96ea474846bc, 0x800001676000016bd, 0x4d2af43b84391, 0x12af43b84391, 0x261b9d6542a1f94b4516, 0x1d1ba84a9529495591, 0x2102168540d0ab5b4, 0xaf43b84391,
0x5454a940d7591, 0x10f1c3b846ac, 0x11c3b84031, 0x82aa376acadefec81391, 0x415ba55656f5e6743e391, 0x205adcabcce81469, 0x2e9553e9dc6e391, 0x9f6dbf76ab214943bb6ac,
0x4000059dceaea55590a6743bb5e0, 0x400005b4eaea55590a6743bb5e0, 0x43b8400d, 0x3ae1becbd55429084031, 0x8c35ad555429084031, 0x1086e15551aacbddaabc8b3391, 0x435ad555429084031, 0x118d7aadaeaaaa847e391,
0x23152f55b5d55550c81391, 0x11bd954af55b5d55554815e0, 0xaebdad42aaa356a75746640, 0x231ab5555b7bf084391, 0x29b2a87d2b69550c815e0, 0x46356aaaa1bf084391, 0x8c6ad555429084391, 0x1b2d75743b74cc84640,
0x14aa84d76ac, 0x211575564daa1bf0846ad, 0x46ad555429084031, 0x23242aaa355b52aaff81391, 0x7d5a0ad554aa50871044, 0x5755495d550f2046b4, 0x8c35ad554a9084027, 0x8c6ad554a9084027,
0x108dfd5557fb5584044, 0x2356aaa5bf084031, 0x46ad554a9084027, 0x151565565a6a1bf084031, 0x230df664ee6a1bf084461, 0x2315565565a6a1bf084031, 0x1318a1259d0816bd, 0x4649646b2a1bf084031,
0x19d0069507461, 0x4649646b25bf084031, 0x463646b25bf084031, 0x2e30df5554de7b78336be, 0x10d81a9b36bf, 0x2174d9d35c4846c1, 0x2ee0000336c2, 0x494832905c4846c4,
0x3a0000336c2, 0x464855cb665bf0846be, 0x46356b25bf084031, 0x800990c8b36be, 0x324a490aaf8ca5b816c6, 0x8c6ad64a9084031, 0x237275656ee1bd30846c8, 0x3612755664a6a1bf0846ad,
0x94f0abdbcb8010b6cb, 0xadd5efe97732fc8de56cc, 0x24956b2a1bf0846ad, 0x36e0c86546af2a55573816c8, 0x24956b25bf0846ad, 0x7557c6956816c8, 0x9c80393f04e66cf, 0x20b48e90846d0,
0x2356b25bf0846ad, 0x204248557c6153f91846d1, 0x46ad64a9084027, 0x17a40559081031, 0x425385646a95f5846ad, 0x42585646aa94cc846d2, 0x327665eaa86a575f0845fc, 0x10b2b26ecc9f40cb816d3,
0x19d32f65eaaa1bf0846d4, 0x201d543aaa8026d6, 0x80956aaaa1bf0843a9, 0x6cecc39d55555fdbaaaa9cf81428, 0x55d6495d5593ebdfdcf81640, 0x54286dbbf554816d4, 0x956aaaa1bf0843a9, 0x327665eaa86a5bf084428,
0xce997b2f557fbf0845fc, 0xcaa8c6555681640, 0xdca8708adb3816d7, 0xcf97b2f557fbf0845fc, 0x6cecc39d5595fdfabcf816dc, 0x6d64555d97aababadaabcf816e0, 0x2aeb265964f233f59426e2, 0x26956aaa5bf0845fb,
0x956aaa5bf0843a9, 0x422d646afa9504b447, 0x2f6552a864c7cff815fb, 0x202b2150554ba5e87535fc, 0x45956b25bf0846e0, 0xe9869593b8036e4, 0x66cb5d0995cd4290846e5, 0x336a5e84ee65bf0846e5,
0x9646b25bf0846e5, 0xe986d5ab9bd57fc6b6e8, 0x1b951a4360026e9, 0x56c32cbdcc07b6ea, 0xcda8c32572ab9be7fc6b6eb, 0x239684aa95ca575e56ec, 0x56d43cba5cca90846ec, 0x956b25bf0843a9,
0x12ad554a90846d2, 0x211a42ab57d90aaa46b6e0, 0x12ad64a90843a9, 0x8d406d8fc4d6d2, 0xaca81df006e0, 0xad64a9084027, 0x1f50a42aaa373f2aaff813a9, 0x230a4ab735b2aaff813a9,
0xbfa85215554a420816e5, 0x3200755056ec, 0x230a4ab735b4aff813a9, 0x100000000d22a857b2aafb856e5, 0x8c92af4a90846e5, 0x3a5076473eaa15076ed, 0xea85215551b9fddaaf8b36ee, 0x19b724a0bdddaaff816f0,
0x84292adcd6eed57fcd36ee, 0x8dd21528570d, 0x657b7aa148555473eaa150770e, 0x109255b9addfabcf816ee, 0x492af4a90846e5, 0x46af4a90846e5, 0x425a9546e12aabcf816ee, 0x14a42a5001370e,
0x212cab735b4abcf81724, 0x4329bc985d450740b749, 0xf98725551bae9555e7c6b74a, 0x846190aa9cebae9557fcd0b760, 0x27e59f7b0ba9d9557ff40b77a, 0xf987255bbd9555e7c6b74a, 0x3b2a93f5900d3760, 0xea8725551bae9555e7c6b6ee,
0xabb4ef61753b4ab740b749, 0x1087255bbd9555e7c6b6ee, 0x1d9549646790a9ad3749, 0x6fed4a15700f374a, 0x208354b2a0d4eb77a, 0x36150169084788, 0x40001c90a86429054ca908478d, 0x2484154d6a74847a9178f,
0x8b2af4a90846ee, 0x4a6a8572a5bf084428, 0x4a69572a5bf084428, 0xac996a15b9adddaabcbc81724, 0x26a8572a5bf0846dc, 0x269572a5bf084428, 0x1486148056dc, 0x19932d42b2373fbf57381724,
0x75cb5d0a429b38178f, 0xcda9615551b9fddaabcf81724, 0x9572a5bf084428, 0x2532f4237532dff984724, 0x4a65e846ea65bf084724, 0x4a65b46ea65bf084724, 0xde8aaa15930ba9dddaabcbc81792, 0x6f4c390ac985d4eeed55e7c6b792,
0x6f4c390ac8dd4eeed55e7c6b792, 0x269647a5bf084724, 0x3365ae8521bfb38162e, 0x19b52caaa370ddaabcf8162e, 0x2a1542bdddaaff8178f, 0x9647a5bf08462e, 0x26332f467532dff984724, 0x4c665bc2ea65bf084724,
0x95676459f00788, 0xa55e77b2aafbc81792, 0x26957a5bf08462e, 0x957a5bf084428, 0x40001c90a8642a505c66909c162e, 0x8219646e190aab8c2d3724, 0x1000000007861753b4a9a73b78d, 0x11c6b61d4b2a5339f99c1177a,
0x644aa4a1552c805793, 0x104074abc5679a, 0x12af4a9084428, 0x23d6542a757f084446, 0xaf4a9084027, 0x2042042a0025428, 0xeeb756555541b96d7465341f, 0x3badd59993c855e656d5e541f,
0x1002e80003808000138a, 0x12c0ea0025446, 0x521b956aaa5b558438a, 0x65a12595528141f, 0x524956aaa5b558438a, 0x32e0b556fa51a2b62e, 0x1493b2f732daade56e5, 0x524956b25b558438a,
0x24956aaa5575584044, 0x24956aaa5b5584044, 0x124ab592daade5391, 0x24956b25b5584044, 0x131a94baab2f2c83b2f338a, 0x40a490aaa8b48e53391, 0xbfa94ab2ab2f2c83b2f338a, 0x4bb5d705543e95b93975552815e0,
0x24956aaa5f58438a, 0x46e09b855546a3b975f005e0, 0x2190346b4, 0x521b956b25f5845e0, 0x10b0104f20846cc, 0x40a490aaa8d46375f00391, 0x20522a8554de52dd2536e5, 0x1f0552a697d550e94e66ee]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked10 : checkPacket oracle packet10 state10.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state11 : {s : Snap // s = advance oracle packet10 state10.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet11 : List Nat := [
0x17000148b3724, 0x524956b25f584391, 0x24956b25f584044, 0x46e04ebbae94e638a, 0x2e0320ac9abaac94e6391, 0x2356b25f584044, 0x129d83aab2f0aaff465391, 0x94cbd9b2aa857f7de5391,
0x6ccbd55b4a857f7da65e0, 0x4cb9d932f664fa065c4d6d1, 0x41ec997b3274aade47d6d1, 0x10215342a0056d3, 0x20e659b4ab6456e5, 0x12997b365550afef84391, 0xdca9e936ddfacbf816d1, 0x7cdf7b0ca1006b6ee,
0x107b65e84f55f8477a, 0x9cbd9b2aa857f7de56d1, 0x8096c2aaa15f584391, 0x8096c2aaa5f584391, 0x3b603615550afade53a4, 0x81970bb323590afade5435, 0x40fc9bb323590afade509a, 0x134b615550afade509a,
0x847c98709ea49c13a4, 0x2696c2aaa15f58409a, 0x4a582659bbf56813a4, 0x470aa92151f2484435, 0x956aaa5b558409a, 0x436c9855ceefd65fc6b391, 0x80b03f248c33a4, 0x406c2ae65b5584435,
0x423dee61ab522b411, 0x66d439d972ab9be7fc6b447, 0x8d4392ba855ceeed57fc6b411, 0x80f346a49c1447, 0x1378000d15e0, 0x956b215b5584447, 0x8b0103f24845fb, 0x96c2b25b5584391,
0x21b43ee632b522b401, 0x1086d0977ed7fc4d411, 0x956b25b558409a, 0x956b25f58409a, 0x56b25f584044, 0x490aaa9d6d5c50009a, 0x40aa8b5550ab263c1391, 0x4080747b57a2b435,
0x5d4e0eacac8ab6b3effba50b447, 0x2324ab5552dbde5391, 0x7c351eb211740415fb, 0x23a87552aa1d1ed005fc, 0x1067461ed637, 0x1f6dbeaa5575565543b5a1eb433, 0x124ab5552dbde5391, 0x179f5265555545d3d064ab433,
0x25b574a0756ad81447, 0xdb574ad516d005af, 0x1f183215551afac9d9bcb8a3b433, 0x6fdad5067422ebb5ee65fc, 0x2b26de57d546599036ad, 0x5ad5275740bc965c2e65fc, 0x1f6b9d41d0aa92539c0ab6cf, 0x2a4956aaa5b784433,
0x24956aaa5b784391, 0x263512aaa04e57ff40e433, 0xb8a07d6e855fc, 0x17f5257555409caff846ad, 0x4fead6aaa83555684174, 0xfa92bab2f19caff846ad, 0x19d54857555409caff84433, 0xbdea826b5aaabadcab857e632,
0x2384994ac87928e0ab6cf, 0x2a4956aaa525e5078, 0x17064aa485554559e6ab632, 0xfa92593c8ce57fc7d174, 0xceaa4215553ace57fc7d632, 0x11c3aa994aaa879283ab6ad, 0x5492ad554a484078, 0x20cbeb83a17cbe9c8ca97e174,
0x1b5f8dcd293a6b03632, 0x4364beb9bb2a04f6d7c7d6cf, 0xbeb92a193c8ce57fde5174, 0xeb92a193c8ce57fde5174, 0x57e372575549d359a56d1, 0xb9257aa9657fde5174, 0x491b8aa15553a8d4f6d7c7d6cf, 0x492ad554a484078,
0x820b54eafa590a50b09a, 0x15895559b573d9ff84174, 0x419497652281391, 0x24956b25b784174, 0x42492bdcfdf7fde562e, 0x22655a7956846a0, 0x290552a697995ff2816cb, 0x492ad64a484078,
0xd82d505af94c97f40b174, 0x360c8dc1d293a6b508140f, 0x6c1041d0e8e5d6d65e5ff40b174, 0x11cfa3552acff84174, 0x11c6aa7573d9b5e509a, 0x148a0bba1508162e, 0x11c6aa75729d9fad8409a, 0x46ad64a484078,
0x9cbd5597bfafde509a, 0x1790869593a575e5fd22b174, 0x4d0e9ae66555641bbbf8e2b62e, 0x2fef972a9f9a5632, 0x5ce61cecc9e5ed6cde5fd22b174, 0x8345684a0b0e8e2b6c5, 0x8e554159597d05667647a53282, 0x67ccfd591ab77de5e5282,
0x1354323592dbde5174, 0x4ab5552dbde5174, 0x499d9372cccaaac9eba500282, 0x932ef61ceae9e285b62e, 0x404b23592dbda6282, 0x2950952b21e67566ab62e, 0x25952501a97566ab6c5, 0x492aa84b2ab2b249e75763b6cb,
0x179f30e42b2719de5fce3b6cb, 0x8721264006ab6cf, 0x98b599024816d1, 0x3a0323592babc7d61b, 0x134b23592dbda661b, 0x956aaa5b784174, 0x40b51abcbf8161b, 0x3e116aaa357dbb3704b6cb,
0x809646b2525e509a, 0x840c8654ef2f366026e2, 0x809646b25b78409a, 0x12c8d64a48409a, 0x1012ad64a484282, 0x8b2ad64a4843a4, 0xdf87255ab9badd9bb522b6cb, 0x3a61c9556f293f2816e2,
0x12ad64a48409a, 0x11a0bad5081174, 0xad64a484044, 0x2924a0bdddaaff81078, 0x32324ab735b2aaff8109a, 0xea8d93d59f55d55d01282, 0x22f434ae55147d3a4, 0x2a49572a5b5584282,
0xddba6dc2aabaeebb55843a4, 0x249572a5b558409a, 0x24957a5b5584078, 0x2f23052aaa370dd9bfad8109a, 0x24957a5b784078, 0x524957a5f58409a, 0x42d6eec87653282, 0x2a496c32a5795843a4,
0x2a49572a5795843a4, 0x8580796a843a9, 0x2a49572a5f5843a4, 0x249572a5f5843a4, 0x24957a5f58409a, 0x2554842aaa3749caff843a4, 0x19f5242aaa3749cadaf84425, 0x2387541370aaaa4efd67dfc6b433,
0x170125ee54c2fba72084436, 0x4b7bd50dcaaaa534caff84447, 0x5492ae54a4843a4, 0x41f08baaaa59281425, 0x20febb742aaa37dd39f184433, 0x6cd2b752d3bf91f843a9, 0x492ae54a4843a4, 0x492af4a484078,
0x20b9d6ef7215928109a, 0x23826554af92ac0b3a4, 0x8323707755545d359f2813a9, 0x11cfa5352acff84204, 0x46af4a484078, 0x17f32f641350adaef8409a, 0xcf8d2f3bdddaacbf81204, 0x2532f641350adaef8409a,
0x3212f42677b2aacbf813a4, 0x269572a15b558409a, 0x269572a5b558409a, 0x12cb233dcbacbf813a4, 0x212f42677b2aaff8140f, 0xa96d30bbdddaaff8140f, 0x9572a5f58409a, 0x43292a2ec6b425,
0x439785d4eeed565fc6b204, 0x4392add4eeed565fc6b204, 0x810eccaaea4b2ae6aa8751433, 0x957a5f58409a, 0x1501e41281204, 0x11eaa37d550ccbad813a4, 0x12af4a48409a, 0x10da12edadacbad81411,
0x86e75bbddfacbf81411, 0xaf4a484027, 0x4190c9be4321281044, 0x128034aaac5609a, 0x4190c97642681411, 0x5c90c9219166433, 0x201605e408c0b436, 0x210000f5447,
0x320407900154a5, 0x10c000cc83915f1, 0x9a054854b0866ad, 0x56329403cc86156af, 0x21900346c4, 0x2503c2a50136cb, 0x85df6968056e8, 0x40aea52ba025436eb,
0x134a5915a7cc86156ed, 0x128be9280076f0, 0x1040001e807551749, 0x86015340d5374a, 0x1b924203cc861577a, 0x80ee93ba001378d, 0x4302c8a0594eb792, 0x20000024aea5d2e80279b,
0x249cda9c37e827b0, 0x139610136f817b1, 0x94cb0aac8193f817b2, 0x191c012e80137b3, 0x12da2b455b566ab7b5, 0xe81fa0817b6, 0x9a0f28f08357b7, 0xb81b3a5cc867b8]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked11 : checkPacket oracle packet11 state11.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state12 : {s : Snap // s = advance oracle packet11 state11.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet12 : List Nat := [
0x932b2a040024d7b9, 0x9e0d52e80137ba, 0x40eaa5216d067bb, 0x9e0d504345517bd, 0x874e1e1959037be, 0xa6741632b7bf, 0x7495d4a9ae67c0, 0x54db752a42d0817c1,
0x12ea6674342d7c2, 0x8d50b2a0e45eb7c3, 0x1b264203cc867c5, 0x129a5952e80137c6, 0x82e005841ceb7c7, 0x8364c84070867c8, 0x12743c1737c9, 0x106e49080017ca,
0x86153400d537cd, 0x10f226403ca827ce, 0x5200d4a5ec867cf, 0x462c940395027d0, 0x1b3016a5037d1, 0x36f9d3d0007d7d2, 0xea8761569740d57d3, 0x1bb0c802cc867d4,
0xad8f6f6000337d6, 0x8ec1e968057d7, 0xfab9dcd280017d8, 0x437e9254a03a8e957da, 0x1d0001c137de, 0x29b31a4a49741c867e0, 0x10000e4a49480017e1, 0x41bb083a94f0867e4,
0x19083f2642017e5, 0xba400124d7e6, 0xca96101d9057ee, 0x8e14a4034137f1, 0x2518c0755057f4, 0x4a0000c57f5, 0x25aeb96013e67f6, 0x211c3600047fe,
0x272c2026d00801, 0x11c720004804, 0x112f2d68001805, 0x9ef2a09654003806, 0x1080bd905807, 0x85956aa840b502808, 0x8f2a09400295809, 0x4159242956a80380a,
0x8fab6000480b, 0x75bba5d80580c, 0xbb805d90580d, 0x1483f264204180e, 0x108bd9000580f, 0xe8b4c8007810, 0x23855ff540f09c3811, 0x4b6f2485525001812,
0x2a0610ad401813, 0x124c16a0803814, 0x1b952c36002815, 0x9865d4bdcce07816, 0x4e659415bf753c83824, 0x1538e6954effeea500825, 0x1d005a802826, 0x2ab34ab779f75783825,
0x4e659415bf75783824, 0x265845ff753c83832, 0x265845ff75783832, 0x94c0d79494b4834, 0x26594179f75783832, 0x15916dc083834, 0x845ff39f03835, 0x89bd2540a4d836,
0x27524aa775bf75783844, 0x13d817a283845, 0x400000f12e2d47a980846, 0x271403a1283854, 0x2600000058001855, 0x800001e734ab779f75783856, 0x100000057f94135979bf0a81857, 0xaafc2aa775bf75783858,
0x292caa49546d859, 0x2ab6b82a7f2a50a81861, 0x2f34ab779f75783825, 0x14b7c2e602856, 0x5406a802857, 0x2f9bd25542b735f957783862, 0x32734ab779fbf083863, 0x210061541d04864,
0x2f975d254ab735f957d183865, 0x1b950a0ea686866, 0x5a616954800d86e, 0x32734ab779fb783863, 0x55d7dccb50aa9ba5083865, 0x2ea5342aaa9ff93f083865, 0x5c6bb551d82e0541d0486f, 0x2b7ee65943597d7d183874,
0x2f34ab779fb783825, 0x4d0ab42156805863, 0x5dce5d65aabaaad6ba45eab865, 0x5cea4956e6a7535783865, 0x134ab7359f75783835, 0x134ab779f75783832, 0x20324e4c8c91835, 0x16ab755a968040ab844,
0xea82ceb00858, 0x2e7342aaa37f7993f083874, 0x2e7342aaa37ff93f083874, 0x2a6e1342aaa9d3755552e83875, 0x372a556ab81594ee86876, 0x1686a5536d05d882, 0x6f4c2ed68e6884, 0x2e7342aaa37f7993783875,
0x159b73b052a9f52ee8c0ab885, 0x33eb2600aebfd9e86886, 0x1f593079aebfd9e81d886, 0x2734ab779fb783874, 0x543a0855546e7af2aa103875, 0xacdb9baab5cf3594ee8c0ab876, 0x1929a5d2bb9bcc9eeb83876, 0x155b9b05cf35554ee81d88d,
0x1929a5d2bcbcc9eeb83876, 0x476eb0ea9c2c788d, 0x43524a06dd0488e, 0x2ab7234853556e87d88f, 0x134ab77979b783875, 0x546e7609555677d7df75f40ab876, 0x134ab779fbd183825, 0x134ab779fb783825,
0x476eb0ea94c079c832, 0xa576aaab76ad71ed41d0486f, 0xaadb9d82e79aaa8df7d46d874, 0x20354ba082875, 0xe8765a2b876, 0x476e5aca9c1e5885, 0xaaafd85d29aaaeee9e5886, 0x8f96b40d5a00894,
0x45555593b56b8f26aaa37d0486f, 0x3ee7609413555d77d18386f, 0x6cf909d81ee105874, 0x361f54ec12826aa177b3183886, 0x1256c23b895, 0x44a9f8eea1d5cfcbd9fa83896, 0x130c03a12838a4, 0x4a7609413555d77d18386f,
0x5248c25acac1e5886, 0x112aaba721855546e7277b2838a5, 0xae9c6ba054aa3b31aeb54363b8a6, 0x1b3d5472e6f76555f5733e9ad43668a6, 0x8955ddd2a87572dd048b4, 0x112aa1390c2aaa3733ca9d9fa838b4, 0x400e683a5536177b2838b5, 0x4a65956e6b2353d18386f,
0x13b07fc8665563b8b4, 0x8010eaad1c78b6, 0x2760fb590cca80b8b4, 0x265956e6b2353d18386f, 0x102a13b042aaa939bd2e858c4, 0x20012a13b042aaa9395d77f0838c5, 0x2001253b042aaa9395d77f0838c5, 0x11c6aa19d2a657277f038c6,
0x112aa1390c2aaa3733ca9daea838a5, 0x1b3d7ed59d5fb14ff4b668c6, 0x20012532c2aaa373dd753f0838a5, 0x15d3b042aabf663d50ea80b8c5, 0x13ce65941351ca9daea838b4, 0x265956e6b235378386f, 0x13817ad2818a5, 0x9802beb2150a818b4,
0x265956e6b23778386f, 0x253b0543ba6ef3ae6a028b5, 0x4a65956ef2377838b5, 0x27ed983776b7779592eaa818c5, 0x8000b165b2a152a96547d028c6, 0x265956eee6377838c5, 0x265956ef23778386f, 0x546a9dd4b20a838b5,
0x13734a496ce6bfa5038c5, 0x11cea4956ef3ae50838c6, 0x14895242aaa37d9592ea838d4, 0x1bb524b20eaaaaac3468d5, 0x6ed44ac8fc2aaa37393977c68d6, 0x1496c548d7, 0x26956ef23778386f, 0x4ec5b7d7f539d555387264,
0x258559954aacaa816ba, 0x13b04ba5539d59783264, 0x132cba5539d59783264, 0x5d454a9572a181793, 0x132cba579d59783264, 0x1524ab2559d6acaa818b5, 0x26956ef29783264, 0x262d556ed7783825,
0x13b0554dd5643d5553c836b8, 0x13b042ab237bd957836b8, 0x3200d408186f, 0x132c2aa757bd957836b8, 0x4c1ca9fc2ad0a818c6, 0x7c2a2b5d7ca6838d6, 0x3f32aad0aacdcbc9ab995f54d538d8, 0xeacab6565555b6b2b2028d9,
0x2535664d51f2028da, 0x13f3b042aa397b5959f038d9, 0x2ba16564e159590b58da, 0x82ba0574f59590b58db, 0x13b042aa757bddf0838d8, 0x132c2aa757bddf0838d8, 0x11a6654fe15354d38d9, 0x9eb92a797b5959b2838da,
0x132c2aa757bdd7836b8, 0x100ebb2df28b694b8d8, 0x20527aaccb7dfdef6978d8, 0x1f306b3277395bbf0b808da, 0x15599554eaaac9c2bb2028db, 0x2ba7a3cac9ded6ce7cfa7b8dc, 0x132caf739fbf0838da, 0x3e634855ee5539b28138db,
0xde99eaaab2db5d97b808dc, 0x26595767297836b8, 0x279515dd6463d9064e68d9, 0x80a8d54da80318da, 0x40546a86a4e87918db, 0x263d6aab2eee50a818b4, 0x262d666d7a50838dc, 0x80a9a154da8028dd]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked12 : checkPacket oracle packet12 state12.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state13 : {s : Snap // s = advance oracle packet12 state12.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet13 : List Nat := [
0xaccb554dd572b2eeea108438de, 0x200cbaf080ae8048df, 0x200ca74000a0ed6c9, 0x2000162b45680018e0, 0x9a7eab2aa99d591e95dcb667acd8e1, 0x27eab329959591ecbbbb96ced41518e1, 0x132cabd97777f0838b4, 0x4b0a532a51d4b2fb776738de,
0x265852901ef42eb8e2, 0x326df996aaaaa1acafbbcea838de, 0x1d27c268e3, 0x80750a00eb26828e4, 0x1277c1738e5, 0x100001e80e15518e6, 0x100aae7a4ec1953e8f67677dc38e7, 0x1f32cabd9d77f09828e7,
0x100001e8cbb3bf3658e8, 0x252f42eb756ec18e9, 0x27ef96aaaba32acbbf84fc38ea, 0x2a177cb5550be9565dfc27fa58eb, 0xa8df06a03438ec, 0x25ef96aaaba32acbbf84fc38ea, 0x400007a3ec876158eb, 0x15b2f7cb590be9565dfc27be58ed,
0x4fdaa15ecebbf84d658ee, 0x363aea8deba174018ef, 0x56ca7df90d642fa559d06c15365, 0x9fb542bd9d77f09828ee, 0x2b653efc86b217d2acbbf84f44365, 0x420a2c84c500068ed, 0x107a5b69d0108068f0, 0x132d42bd9d77f098235d,
0x266daac9d5e503365, 0x2e03a60d643573d7d92815dd, 0x42ee94a9b6b976766c48e7, 0x15b2ddf4c7db5f6767556c48ea, 0x2a52f422bbb756c68ee, 0x101d32d55643595977f0a815dd, 0x2932d555543595977f0a818de, 0x96751aa0058ea,
0x132cabd9d77f08335d, 0x5ecbdf06a1c5045dd, 0x85dd32d5566453d77d1835dd, 0x2932d755546a15977d1835dd, 0x98b599021058b4, 0x10d32d42bd9d77798428de, 0x21ea6dba86b3a9048f1, 0x10d32d42bd9d7779828de,
0x10532d42bd9d77798428f2, 0x996b32bd9d7779828e1, 0x132d42bd9d7779828de, 0x83fd32d55664535970954958e1, 0x132cabd959777835dd, 0x132cabd9d7778335d, 0x4074cb55959f4abbcfea835dd, 0x996ab2b3e95959f0838de,
0x8072e84768e1, 0x1509be0d420018f1, 0x4074c6d5df9595959590f38f2, 0x132cabd959d7838de, 0x105d32d565554775797838f2, 0x4a184eb7564e428f3, 0xa87b8aabb26abcfea8438f4, 0x7fca4a8a90f25008f5,
0x135840a935592eac96eb58f6, 0x54a05eb756e428f7, 0x125674dc5d3f5460caa818f8, 0x996ababd9ddf0838f6, 0x996ababd9dd7838f6, 0xa98b5990058f9, 0x132cabd9dd78335d, 0x15b300b722838de,
0x8d55902ab20058f6, 0x10242aa5502c21283ed50b169, 0x132d565435957557f09828fa, 0x55c3a819591d415c58fb, 0x80ac92aab2a1aebcbd95dc58fb, 0x132d42bd9579779828fa, 0x205d047a001c58fc, 0x8d01590ba1400e448fd,
0x7fc164fccfa76b263d516aa1b29e447d5, 0xdba7461ed8fe, 0x80e4fccfa76b263d51c2aaa1b29e447d5, 0x19308d7d75cc26555555ce5d5de6b3a68ff, 0x233eace98f5424c65083900, 0x8699f327555595575779a808ff, 0x132d42bd95f77982169, 0x40564cf5599b50caababbd640d29d,
0x132d5654359557577a8129d, 0x8d5592555654359575577838fa, 0x132d42bd95f7783169, 0x132cabd95f7783169, 0x265957b237783169, 0x13009e17aabbbffeaa98029d, 0x804f997aabbbffeaa98029d, 0xa87792bb25bbcaeec38fa,
0x101ce85755c49ab321d92872b5fe, 0xae40000120ed8ff, 0x265a857b2a5f0835dd, 0x203a67aec8e19b2b805fe, 0x10d31a55656475b39b283900, 0x9c849e93cbbbaddccaa980901, 0xcb9401e50793902, 0x265a857b2a57835dd,
0x132cfd64eb676a681900, 0x150d32d56555477b9f0838f4, 0x41b2d5d5712042036aaeb161, 0x86996ab2aaa39d7939f083438, 0x92a001d24f265eb, 0x2177d5f97174fd51832abf6728f4, 0x27eee1f97174fd57d06554f428f4, 0x130f32d56543597939f0838f4,
0x1f006ad281901, 0x265957b29f083438, 0x108351aa94818f4, 0x265957b29783169, 0x151fea4aaeaa8ab15c535d, 0x11fea4aaacaa8a72115e41438, 0x4020038ad0545a8025dd, 0x200d5201aee8025fe,
0x40950a800125556b8, 0x13b3fd0bedc94b595d92e8725558f2, 0x403406e5579f956dd4c55555590eaacd7900, 0x10601eaa003d43903, 0xa409496403c806904, 0x800005d592c129c, 0x13dfd0bedc94b595d92e8725552a9, 0x4020033d0b367b9549ccaaacceac86aa52d2a9,
0x13543239573975778329c, 0xacc9aa48129e, 0x82fa932b32b5795f17c12a9, 0x2000015c62d64a0a8f550ac0b438, 0x2e1e65d4686ab72db80438, 0x41dd49555995abeaabbddc0d438, 0x15d00b722835dd, 0x10b752542aa29dcbbf458de,
0x1590b9280058f2, 0x13543239573f5778329c, 0x4e3c9528e735b2838de, 0x2074ab4030eaac853fa52d900, 0x9800000c93fa4d903, 0x8074baa191caaacdbbd6542a4, 0x1354323d997577832a4, 0x100ac82b2ab2b55f557b283900,
0x67f41f7a12b80903, 0x9403856a77505d905, 0x1354323d9f5778329c, 0x13542bd9f5778329c, 0x134abd9f5778329c, 0x27e85d07b2022a4, 0x8bbd535755475d91475906, 0x2015255755475d914758fa,
0x27ea81d517202906, 0x5754d5d52c2035907, 0x105d5255655547f39906908, 0x138b5255655547f39906909, 0x8fd503aa0c690a, 0x100a92ab2b2b59f39906909, 0x105d5255655547f39b28390b, 0x139bea4aaeaa81795d8090c,
0x201354323959fb783909, 0x42ea81d0d5320290d, 0x2304012ca8390e, 0x1704f3eaf5acdeae85ce7560acab161, 0xa4df5242aaa75df39783161, 0x1700018080000190f, 0x8c956ac80d54033a0910, 0x8e4bf524af5573f1dcc81910,
0x8e439f503b23953ddccd80911, 0x1354323959fb783161, 0x105d5255655547f39783908, 0x1d5255655547f39783908, 0x100a92ab2aaadbf397838fa, 0x46e6fa9332aabfe5795ab80909, 0x1354323d9fb783161, 0x74d9952a426818fa,
0x219a869283908, 0x458094b9d04909, 0x14800184ed790b, 0x134b23d9fb783161, 0x134abd9fb783161, 0x8d5242aab2d9d2e8529c, 0x5547aa8d79d680910, 0xa94a139f525554655573d735783910,
0x8b524b27973d777832a9, 0x151929f5ec98f55d544910, 0x7c355f52542aa31cac9756d44912, 0x269647ae6377832a9, 0x26957ae6377832a9, 0x8f3ea4a835557777783903, 0x1095d46910, 0x2be1541dac85756c26912,
0x4b21cd974fd2eb98e4fe53913, 0x6c2af9b2aab230aeb9abec6913, 0x1367647b237783903, 0x840f0b6d557400913, 0x5c06de155080b6914, 0x269647b237783903, 0x26957b2377832a9, 0x128e75342aa3dbb9fea83903,
0x54e04ee8756c6915, 0x15286753576453b770ea83916, 0x2015255655547d5739383903, 0xa92ab2b2f9d5739383903, 0x251cea685547b773b0a83916, 0x641e815593c20642917, 0x46e19d4d5959f39dbbecca83917, 0x10318959b92eab99661de918,
0x2f18d4f199e7545c919, 0x15d31bfd4d5959309755cecb2ae7b918, 0xa80d527401e8025f7, 0x2013557647b27378333d, 0x13557647b27378333d, 0x4ea074a3d955554c51d903, 0x1f0001929c5916, 0x80ae815d01413917,
0x1367647b27378333d, 0x195055564c54903, 0x21a9c95d5551654e75d656c63d8, 0x4351a92baaaa31ca9c8d656c63d8, 0x4c07eb756c54903, 0x9830dd6e85918, 0xa895257555463377551ae83919, 0x2a4855546a1d555783919]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked13 : checkPacket oracle packet13 state13.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state14 : {s : Snap // s = advance oracle packet13 state13.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet14 : List Nat := [
0x269647b2978333d, 0xeaa53a147919, 0x9a81fa500391a, 0x2303d449bcc7322ed91b, 0x8c913ea24dfb2aa6e2acd91c, 0x8b3a819550dbd865caaee2acd91c, 0x26957b27378391c, 0xa9332aa7579377551aea8191d,
0x26957b29783161, 0x27eb96013e6169, 0x138f3672ca895fe85264, 0x87a9732b2bb397571c852a9, 0x945a9732aaa355b3f571c852a9, 0x945a9732aaa355b3f575852a9, 0x372a49cb9591ccabdba75e633d, 0x8d493973ab9573975568591c,
0x47601c9ba9a7ed0191d, 0x45a973ab9573f5535852a9, 0x89917a00191c, 0x940d2a84f0ac591e, 0x152cab9573f5535852a9, 0x44ebbede5400391f, 0x461eab66543c500920, 0x4e3faa9ea26de4ed575654921,
0x151863553d40dcb277be6922, 0x9c35f553d40dcb277be6922, 0x43d4b5552d5cfe4ee7566923, 0x4065aaeae55cfe4ee7566923, 0x4a00caacce805924, 0x5499502a6f2aaafa33fb481d924, 0xa806b5000166925, 0x9c075906d021000926,
0x10342b219b0b408643c55e5, 0x15a8203d4126927, 0xea98cb3e015d5f18b3a54928, 0x2a638cb3f54109292929, 0x15d5298e56cf57aeaf9bdf9ca692a, 0x54a63eba8175665ec3337e62b1, 0x101973abd73f553783923, 0xa47950b2a14c0692b,
0x8d4d7b2a15565556e4669095c0d92c, 0x109baaa7656cb9508b20b8a692d, 0x1183a72d57572ae7eaa610292c, 0x46a04c9baa9c67ed0191d, 0x973abd73f55378391d, 0x252742bdaaaaec2aa6102923, 0x3a143a9d0fda84d924, 0x1752d4095566747d28292b,
0x85499502af6aaa39b3f553486924, 0x2e31e540ae93a6948692c, 0x12cabd73f55378391d, 0x1bd03dbaaa8bf6e00924, 0x2375d4b9d5cabe9ba9ade692c, 0x271c6a36aa85fd0d864192e, 0x468d4b9d5cabe9ba9ade692c, 0x290d76ce593750bae10292e,
0xeba973ab9573d75312692e, 0x542d5f5182afd57d3d086e692f, 0x179509577c6ad52d4126930, 0x11a973ab9573d75312692e, 0x895d71a54aa71eca8ecb67392f, 0x1b952c2d001931, 0x2352cab9573d75312692e, 0x46eba973ab957d3753582592f,
0x360d7d46a95590d5f4ddc377f25932, 0x138472307a0025933, 0x11a352e7572ae7aea60292f, 0x5fdf2e553165932, 0x46a59572ae7aea60292e, 0x44caa81d55d027a0292f, 0x114a6f367aaae813d1d453934, 0x8b79b3d54b519ed9ad453934,
0x2a93f4a4029283935, 0x52aa53fb00e9283936, 0x422cb5b2ab2a1867450478e, 0x1165ad955950e5567450478e, 0x7c0056470c804937, 0x40594b9d0006938, 0x40055405a80b553939, 0x149655aaab9eebd66357,
0x4048d414bcc6a7d28f4aaeafa5881, 0x400007a3ea8f615883, 0x2019545ac82082934, 0x224365957ae63537982881, 0x224365957ae6353783881, 0xae8119eba0025936, 0x21365957ae6353783881, 0x9c3919dba0025933,
0x4065957ae6353783881, 0x46a8d55d027a0293a, 0x20b0b426502ae864dfd4eb93b, 0x200ca401f22c1393c, 0x237dd4b5555591ceebbbcd6593d, 0x4c07c9baa8d4baea0393e, 0x237dd4b5555591ceebbbda593d, 0xeaceccc9eca868403d5517d,
0x134a4aa84750015293f, 0x81f4a3f4ba082940, 0x2350a4a69542b002941, 0x9da9de64f6545e9c34e517d, 0x150a5426a8542007942, 0x52ab2bfd93b067774352bbbd4ce5943, 0x25957ae6353783881, 0x54b0a8ee17512691d,
0x12cab95732abd6692e, 0x259572ae63778392e, 0x2702c2e30393d, 0x87a96fe3b9fa9abd66944, 0x10f52dfc77319abd66944, 0x540b995319a5945, 0x4065957ae637783315, 0x402a5945373f535783944,
0x4a07eb75e6946, 0x25957ae637783315, 0x8951a9e0d5565ed337e542b1, 0x5dce599f2e521ebdbc6ab881, 0x225556ce5552e55565edf3ae32b881, 0x895396a15eccbaa9a5ccd42b1, 0x40734006d09cd192e, 0x469cb55d5eccbaa9a5ccd415c,
0x5495d5196013e628a, 0x157086a353d40dcb77be62b1, 0x468d4b555087af777677e6605, 0x37e5d919e9004d944, 0x15512aa240d406947, 0x2ab2b7bb7aaab78001948, 0x6c61d5519e5caaaa5327ed949, 0xd8c21519e5caaaa5327ed949,
0x469cb9d5eccbaa9fdb98215c, 0x8d1a9ea15b4ffd94cd4949, 0xa9c3530a96aaa34aaaba9bbe7394a, 0x1906a3540194b, 0x54e1aaad97aa3540194c, 0xa9c351a96aaa34aaaba9bbe7394a, 0x9c351a96aaa34aaadfbd67394a, 0x8951a96aaa34aaadf96d67394c,
0x469cb9d5ecfaa9fdb98215c, 0xb84351a96aaa5aaadfbd67394d, 0x138e352d54795554e8cd2694d, 0x8d1a96aa3caaafde8cd2694e, 0x471a966fa5d3556e952694f, 0x2a351a49d3556e87d88f, 0x8d3973abd9f5534b98215c, 0x158e33def4c2edb126950,
0x138e352d4ed5546f63553f182951, 0x8d1a96f6aaa37391aa9fdc82952, 0x36e1b0ea9c2c7953, 0x4724a06dd282954, 0x11a72cabd9f5534b98215c, 0x152975546587baaaa07e6955, 0x271c6a5c9e665557eff54d254881, 0x271c6a5ca8e665557eff54d26881,
0x9c71a83d555748d54ed754d26948, 0x9c73973abd9f553f0982881, 0x138e72cabd9f553f0982881, 0x4e39cb9dfd95554e8cd26948, 0x138e72cabd9f5537982832, 0xa6556c1d881, 0x148a352d5479555496cd26949, 0x11a72cabd9f553f098215c,
0xa451a9660ecaafadd98c6d949, 0x11a72cabd9f553798215c, 0x1586b72a0004832, 0x148e352c2aaafa154bcc5d94d, 0x272cabd9f553798215c, 0x2a70d46a34aad2aaae094e694e, 0x1386a350ae5e1551dda854e6951, 0x1386a352e74755f553f0a8194e,
0x105c6349faa0da4e92951, 0x10b2a165401c86956, 0x5549f73f339574eb32abaf7f6ebb6b1957, 0x6437f7518f41accaacbdfce811958, 0x15d06564e352eac2a065d44d956, 0x2705c6a34e9d6655565efedd4e6957, 0x10b2a16541c806959, 0xaa86f2ee6139574eaaaaaabaf7faabb6b192e,
0x820000f4d08b9195a, 0x274832149561025a10262c, 0x2ab77efeebea34bd555565565efe55540cd259, 0x27d2b8d4697aaccaaacbdf854e6259, 0x20cba07ae801462c, 0x4e0b8d46993aaccaaafdf854e6259, 0x138d6dc63d59906a0d954e65b2, 0x4e0b8d4b93aaccaaafdf854e6259,
0x153c2aaafb955094e65b2, 0x158e33def4d743b12678c, 0x138e72cabd9f553f083891, 0x138e72cabd9f553783891, 0x521d45acac72a528192e, 0x1b3d556d4b597eaaadf96d67394c, 0x11a72cabd9f553783891, 0x9a4351af83c348194c,
0xba471a8d32ab0aaafdf8544d254, 0x8e72cabd9f553f083254, 0x107d0ba7ae804776, 0x4a0b209400e4494e, 0x8e72cabd9f553783254, 0x272cabd9f55378315c, 0x555cf37196aaa01466254, 0x139d0cca5aa972aab2105d891,
0x555cf371b8aaa5180c66254, 0x9ce86652d54b95554bc6d891, 0x4e19954b57ecaaafdbd66950, 0x138a92cab959f577982956, 0x11692cab959f577982956, 0x12cabd9f5537982956, 0x157bf59ed5b92a944d957, 0x138d2cabd9f553f0835b2,
0x138d2cabd9f5537835b2, 0x2032cabd9f5537835b2, 0x12cabd9f55378315c, 0xed86a352c3aaffbd665b2, 0x2a530d6540cceb96a683950, 0x84cf775d35006956, 0x9c351a96a5caaadfbd6694a, 0x15bb1566d4b48742e80d957,
0x149b9b65bdaaa8d56905958, 0x1386a72cabd91a9f8566957, 0xaed86a352d755546b5255a5958, 0x15386a352d755546b59055a5950, 0x2a70d46a58555472359055a5950, 0x271ce5957b235379825b2, 0x1bf0546a7a43b525566944, 0xdf82b36a5b7742e80d948]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked14 : checkPacket oracle packet14 state14.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state15 : {s : Snap // s = advance oracle packet14 state14.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet15 : List Nat := [
0xba4050a94f608b694a, 0x17482a352cfd674f60e80d958, 0x520acda964e9aaffe8c6d95b, 0xba4050a94f604b695c, 0x17482a352ca1aaffd85566958, 0x290546a5877742e80d948, 0x520a8d4b3f555d70dacaeae80d948, 0xa4151a9655bbafca9d8556688f,
0x7cf5d71a52bb6f482b673948, 0xa4151a9655eafca9d8556688f, 0x1bf07540ca946b5347c944, 0x2e9056e54b5d597dd53a9fa4a53948, 0x5d20a8d4b50feeafca9da85a5948, 0x5d20acf96abbfbb23537835f6, 0x210bf5408001944, 0x5ecf595752d4ee55f56a683958,
0xba4159f2d43fbb23537835f6, 0x17482a72d43fbb23537835f6, 0xbd9fab7e0976de905948, 0x6e54b7b51941ca0d95b, 0x2e9054e5a857b23537835f6, 0x56cf595752d7655f56a683948, 0x544adca961382c795b, 0x29055decb5dd5cfcbd855a5896,
0x29054e5a857b23537835f6, 0x234e5957b235379825b2, 0x1db0cca5a94355f97b0a83896, 0x6cf3755021aa68395b, 0x270765a857b23537982254, 0xde872f2ae51faabba08295d, 0x271a5957b23537982254, 0x37e09bc8414aa8d6a6ea08395d,
0xd83e6ea0ceaa5b7604a9595e, 0x4065957b23537982254, 0xfd86a352c2aaa3995bf79825b2, 0x260e756cb0aa8d4aeeea0394d, 0x98b3fb2c2aa352bbbae95ce594d, 0x25957b2353798217d, 0x270d4e5957b2353783254, 0x2254e5957b2353783254,
0x1b006a94815b2, 0x9c3919c0fb4815f6, 0x22565957b2353783254, 0x2a705c6a5875f5fb0aa8194d, 0x4b529e50d55a02950, 0x1276ca000273957, 0x139fe5957b235378395d, 0x271a5957b235378394d,
0x2e6bea95d155654b559555167c9595d, 0x55c6f7905754b5d55548efa7395f, 0x17b5405aa802960, 0x250d4c9402d20961, 0xa5ee352cf9555b977a8178e, 0x4065957b2353783254, 0x3e5957b235378378e, 0x25957b235378315c,
0x138d2cab9599b778317d, 0x290ddc25866e5ea9481254, 0x271a59572b23778317d, 0x5262547a8213b3f5083259, 0x10416a08031bf, 0x271a5957b23778317d, 0x521d4b286b2fa152815f6, 0x40ae815d3d400078e,
0x148752cabb35db35b2833af, 0xa45b7357142300692e, 0x2f186991565f7e303943, 0x520adb9ab8afffbaaafe303943, 0x520dab9a96fffb66aafe303943, 0x107492900d520294d, 0x203d01e28408f4195d, 0x8b502016aa680295f,
0x10154bdedcd5c57f5d9aadc94fd45c2d4, 0x4065957b23778317d, 0x267312a5947973b3f5083259, 0x1498efaa5866e5ea9481254, 0x27312a5943555b97f281254, 0x52254b28eaa335783254, 0xac00773b3f503259, 0x158090d6462412d4,
0x9fe8a1d9500033af, 0x26b143b2aa16b56c651415f6, 0x25957b23778315c, 0xb9251dc2aa08317d, 0x27854770abfce81254, 0x2e4947739b7783315, 0x9c33b9255ebcaca9daea835f6, 0x36aee485557d5546a683831,
0x80000091dad814aa3802833, 0x4e59bea95654ab9573ddd282943, 0x9cd777154ab9573ddd282943, 0x270614abd737d7b29825f6, 0x270e54508001943, 0x455fd0ba128394c, 0x1914b22941c50495d, 0x869ca3d64ba08295f,
0x2000174ba082962, 0x1093867724ab9573753753f03963, 0x2701cabd737d779825f6, 0x2015461995c9955591aadecacce85964, 0x542cad879593a804965, 0x4e03957ae63779825f6, 0x2701cabd737d53f083963, 0x27f3ddb921555f553acaece83966,
0x2701cabd737d53783963, 0x15189724abd7357950aea81964, 0x1505aa0827804966, 0x4e03957ae6353783963, 0x2537ca4505dff281964, 0x2531c6e494773b97f281964, 0x94f3186ae76d03967, 0x129e15342a05968,
0x94f318ee76aa5083969, 0x4e03957ae6377835f6, 0x546a1a98407dd9566963, 0x12aea8ce1553d7140d406964, 0xabe946aa61d4200796a, 0x9c75f71542f5955f93798296b, 0x138e9242abd55f93798296b, 0x20a4954c2e49faf35a98296c,
0x138e371542f5955db37982964, 0x138e37242f5955db37982964, 0x271d248557aaa737982964, 0x27140cab959f57f098296a, 0x94f3f593a80496b, 0x1bd14ae2a956aaaabba08296c, 0x2700d4abd9d7537982141, 0x2701cabd9d7537982141,
0x4e19ac92feaaaaafd8f5665a2, 0x1d755084c6aa3735967dc667b0, 0x4e03957b23537982141, 0x271c6e4957aa3553b2a81891, 0x24954c2e4947fd5d0a83896, 0x13872241e1181964, 0x9c751960125563b96a, 0x151a8ebee28b5f5953b0aa8196c,
0x4e380957b2353783891, 0x4e19ac92fecaaafdbd4e65a2, 0x2701cabd9f5537835a2, 0x11a4029908196c, 0x4e1994b0d5fb48196d, 0x9c152b9250d55a02950, 0x4e03957b2353783141, 0x4e1994b0d9535b055a2,
0x9c152b9251d5a02891, 0x9c3328079535b055a2, 0x2525cc6b955bd0aea83950, 0x4e03957b237783141, 0xbe46e494357d5577835a2, 0x5238dc928ee6377835f6, 0x1035f930cca5a43573bdd0a982891, 0x5d2d29321d55416448de,
0x4fe4a132b8b2ab27559f595d509a8096d, 0x4de5a132b943aaaa7d0cbaeaae9a8096e, 0x27f250995c595593aacbe9ba9daea9a8096f, 0x4ae05642acaeceb80970, 0x3aa9509ddb8baa395595959753b319a80971, 0x2601a957ae6353b2982891, 0x2af2e3994b2a9ba48596f, 0x878ab21e543452972,
0x87455953d654087452973, 0x5ce132b8bab275df595d29a80974, 0x4dc1509ddb8bab2355d959753b29a8096e, 0x201a957ae6353b2982891, 0x43a12aca9eb2af04f45296e, 0x4142590995c595593aacfaca8754d4e596e, 0x19d9d579f3fb96f, 0xaa96426b28754065665655ce596f,
0x201a957ae63537982632, 0x203957ae63537982632, 0x15f3cae2a4357dd3b0aa81891, 0xb4657175647f595d2a980934, 0x201a957ae6353b28396e, 0x201a957ae635378396e, 0x203957ae6353783632, 0x95c5528ee6eaaa50a81969,
0x1f9314ae2a8547f5909552596e, 0x1f9314ae2a94779590aeaa8196f, 0x4e6295c5528ee6eb250a8196f, 0x2d72b8eb15a5971, 0x4b25b750add867e4335b2b80251, 0x203957ae6377835f6, 0x1590ab21400e44632, 0x56412aa9212d4aa364496f,
0x8e354abd9975537982973, 0x4207494f4975, 0xfe952a550a8755d55483ba92976, 0x23a4a159d91eaadac9bcd26976, 0x4caa38d2302dd9e6977, 0x8e354abd9f5537982973, 0x1b1d7dca155955570576cde6afe65cc, 0x1b1d7dc555d5550d76cde6afe65cc,
0x11c6a957b235379825cc, 0x2380957b235379825cc, 0x4d238dc550a8e757b481896, 0x11c6a957b23537835cc, 0x2380957b23537835cc, 0x52294b5286aabeae082896, 0x2601a957b2353798293e, 0x201a957b23537982896,
0x19d712e3954752a81193e, 0x2914ae2a943555f577a8193e, 0x201a957b23537835cc, 0x203957b23537835cc, 0x84f29e151aa05896, 0x85272b8abefa57fd294e6913, 0x27312e2a94755f57f0a81896, 0x27f2625c550a8feb212a81913,
0x4e625c5528eaa37f0a81896, 0x203957b237783141, 0x17480077a12b80251, 0x9543b9a5500e65cc, 0xbdf8a37154fd5547f5537835f6, 0x17bf146e2a8555465f5537835f6, 0x1bf146e2a8555465f5537835f6, 0x172a877242aaa399b54856466896,
0xaa84151b8aabb2a1ffd96466913, 0x5efc51b8aa15551ccffd856466913, 0x1d095a2b934, 0x4aa1dcd2a812547c93e, 0x2e55146e4855540ca9d855a596d, 0xb540c004aa80296e, 0x206e344aaa856b3235378396f, 0x8da00aca847e5970]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked15 : checkPacket oracle packet15 state15.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state16 : {s : Snap // s = advance oracle packet15 state15.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet16 : List Nat := [
0x9d80005d553973, 0x206e2407d0ae86dfe53974, 0x40dc6e494fca3aaaaaaaaeba852fe53974, 0x5c6fe3917dc1acaaa564ab0afc976, 0x2e346aa856b32353798296f, 0x2e346aa856b3235378396f, 0x10f22643ca802775, 0x2d55999095516567df67543d5951e9d96e42257,
0x259503f26403ca802624, 0xb8c1536a53abbaaeba9f86c65257, 0x175f705576dae3eeaaebbbb943611c624, 0xbae9b82abb6d74af5575df4a1b0afc624, 0x2e346aa857b2353783257, 0x2e346a957b2353783257, 0x7e5c5196a1555f579bab5566624, 0x37e01565697095ce1c775,
0xcdb8001494f4894, 0x2f6a16d7caba93aeceba9ba86b615913, 0x868cce0ea7ca8c3395c, 0xbaab9f2fe635d529d655575d4fd3761535ae, 0x104014aa87500296a, 0x367c9aad8a03b68596f, 0xbaa85f06a53aeaaeba9ba476535ae, 0x2346a957b2353783257,
0x46a957b2353783257, 0xb92505dcc6a08317d, 0x1bf0cae2a8555472b57b055ae, 0xdf86571552baeebb1665f6, 0xf980755182ea141624, 0x1790069680157b0, 0x404a957b2353783040, 0xa957b2353783040,
0x37e28dc550aaaad6a6a0217d, 0x522ab8c29d6ec81257, 0x95451b8aa15551cebac97554e65ae, 0x9491b8aa15555deb765255f6, 0x2346a9572b2377835ae, 0x5228dc97b5550aa6a025f6, 0xacc95a2a81775, 0x29146e2a855547763357835f6,
0x46e31abf8a72377a81315, 0x1480a595bb5b197554e6894, 0x20f8579f535165896, 0x2346a957b2377835ae, 0xac51b8aa50d64663035f6, 0x158a9252aa55b7f1846d894, 0x46a957b237783315, 0xd8bae240674815ae,
0x52194b5286b2fa63083251, 0xfacb52a50a81894, 0x4d7e5a675285542d913, 0x148652d5fe5a7232854e6913, 0x4c72f9f529a595c, 0xa43712a7eaaa3bbd735783970, 0x404a9647b237783913, 0x4ae48554a7f5296695c,
0x95cd2ceca803970, 0x12b92fe9d39f528566974, 0x257154a93b397d2854e6152, 0x25725fc539f535165896, 0x7dee6b15525974, 0x404a957b237783251, 0xac32b9250d646503913, 0x158657154b23d97d318566259,
0xa9647b237783259, 0xa957b237783040, 0x21dc3728f2353783152, 0xa451baa5aaf55919abda5251, 0x2f73fd15525259, 0x8a3754e8547919abda5251, 0x1486525cab9597592ea83315, 0x16bac53fd15525896,
0x957b237783040, 0x8cf493ba5081141, 0x20254ab95939bd66152, 0x2177d1b8d7aba3aabcabb8565552515c, 0x4063a9572b273783251, 0x404a9572b273783152, 0x893296b32b0b9de9ae4e6251, 0xbd817a2803315,
0x4e24b528a721737838f8, 0x52194b59953f9b9de9ae4e6251, 0x151c020847693e, 0x5219547599550bdc9bab565552517c, 0xa432a8eb32aa35b9309d7552517c, 0x1486551d42aa3557930af552517c, 0x19098e936564eeb9165604, 0x404a957b273783152,
0x100d4ab95939bd6617c, 0x12e641bc9cf8f4251, 0x250d4c942d200357, 0x13a541d242587420552604, 0x80017aeb572a9c32f595559f39bbb79fd74604, 0x23ca694b50804891, 0x8d1d4ab95939f84f4251, 0x1b915d23ea8775694ce15604,
0x11e80005d5538f8, 0x275bd9255555902b76ab2afe5553601, 0x11a3a9572b273f0831d5, 0x27092425aa4504251, 0xee8ae3dfd97aaaaaacbdce8dce1595c, 0x11a3a9572b2737831d5, 0x25956641bc9cf9fc195c, 0x2912e2a94790b9f85a34966,
0x46595c550aaafaaa8d567556554ce53831, 0x1704012ca83976, 0x118a0160ad22b978, 0x201a9572b273f083966, 0x201a9572b27378317c, 0x75e4396a15551aad9de9facaa9801d5, 0xa9572b27378317c, 0x46594b59953f9b9de9ae4e61d5,
0xa957b273783152, 0x1b02e551555665e37735382517c, 0x9572b2737831d5, 0x957b273783152, 0x207eb5664e61d5, 0x1012a925516a02791, 0x2d2a82f5590aabda5831, 0x8cf28f2155783966,
0x2551d54323d795b1acc81374, 0x23d425cbc9cf8f4979, 0x8db242bab23bdcda84b21533de, 0xa9572b29783374, 0x43d4750a8a721557833de, 0x8545b7939f083601, 0x404a485549f9558215979, 0x43cb50a8a721557833de,
0x252d52775995b1acaa8197a, 0xa957b29783374, 0x3ae00b8c23ddabd52343de, 0x1182a35c65a9dd5773e153297b, 0x1d7005fd64351aba8e6ce15397b, 0x497286b21557833de, 0x404a485541b0aabda5979, 0xada29dd4a4a8397b,
0x957b29783040, 0x4b52ae5646a602152, 0x940e810aa98770ac5161, 0x2f0acb643a02e022a9, 0x10aaa8551645374, 0x2502b2d0a85544a9b7c5161, 0x3a08564c3552ad8fa52813de, 0x7410ac98ebb3e555bb643d3de,
0x152ae5646a602152, 0x1b777efa86b2ba27fd4fd22b3de, 0x360a5caeaa81792cc803de, 0x17770be0e5647b5e72601, 0x3ae5a757aaab23dfb64e72601, 0x972aaab2799f396c803de, 0x42b983d12f2181601, 0x13f4c1e8979684604,
0x20133d555640bc9664a6601, 0x15fa5407a74284247, 0x1b0924200e4ce1d1, 0x417c7529d5556432021d1, 0x8d52a149564f2999198c3245, 0x42ff98f2aaab2791bcacde5245, 0x80c7529d5556432021d1, 0x201525574351bc95edc5245,
0x809529d5556432021d1, 0x1185d31f564351bcb643d247, 0x230131f564351bcb643d247, 0x1028eb3af559f39684247, 0x152ae564e602152, 0x11d542abb370aa85fc6b5cd, 0xa855766b536845cd, 0x8b296aaf6b25590aa9fbf81604,
0x130d54aa6f9d5553b5281774, 0x152af646a602902, 0x4bd599bd739f396c80951, 0x152af64e602152, 0x92155242aa03601, 0x55c39553aaab32f7d773582517c, 0x125d65565f217368417c, 0x22cea4aaac86ae7e725006e2,
0xb94359f93684856, 0x12af64e602044, 0x8094d2a8b52c5152, 0x25a94359f53568417c, 0x10b725542aa2edada6455f6, 0x21daa0cecf954ea6a02856, 0x152ae5646e0217c, 0x152ae56520217c,
0x4b50a8a675356841d1, 0x150a8a675356841d1, 0xa8ebf6775bb5535b184247, 0x96bf6775bb5535b184247, 0x152af646e02247, 0xa85453975539b1843de, 0x4a5c9676542a9550815f6, 0x152af6520217c,
0x81cbab755565540dab64a6247, 0x406a4ec86a75356843de, 0x85bab755565540c9ab64a6247, 0x156eec86a7535684247, 0x12ae5646e023de, 0x8430dd6e85695, 0x24deaaa87552b9846c6, 0x80d2ae565202245,
0x12ae565202245, 0x12af65202040, 0x54c359f1cb5d5b385fca54044, 0x82cb55423a826415217c, 0xb5d4928001245, 0x3271fd5435955aad5de4fd565ca617c, 0x10a8ab3e3c8615b385fca54264, 0x87a8eab3230ababbaa9fcc8317c,
0x4a4caba8eaaaab5d50bdf9a84a6264, 0x169bd567c72d74264143b2, 0x108f41280013de, 0x64ef559b3854755d37433a6413, 0x10e0a68400e452562, 0x5e1acd960073a926e2, 0x64a0aafaa86aaaaa1355559f534e84a6413, 0x32505567c7952daedbabdcb9dc0d5e5,
0x42aa8d43555551caacababbdcbb8a65e5, 0x22546a1aaac8e555555d5defded665e5, 0x940d2a852532c5902, 0x9cb51aa34e0290c, 0x87a8eab3239957b7553f08317c, 0x10f51d54239957b7553f08317c, 0xa44a8ea51aeabaeabfc87044, 0x32000228b35e5]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked16 : checkPacket oracle packet16 state16.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state17 : {s : Snap // s = advance oracle packet16 state16.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet17 : List Nat := [
0x3ef9953674001911, 0x179f37aef8e5ae94500921, 0xf86b2a0574001928, 0x23530d656c751d754228a6921, 0x148951d4a35d57577553f03044, 0x20151d4a355957b7553f03044, 0x1718951d7554770abfc8733d, 0x5c61acad8eba3c50092a,
0x9cc4a8ebaaa9f757757f30233d, 0x151d54239957b7553f083044, 0x1001529273954317c, 0x4075906a902100033d, 0x20516462803c53926, 0x640aa992be80b203ced92d, 0x237d5475597acaba9f5d65ca6951, 0x64a0aafaa8eaa939559f70ce84a54413,
0x450aafaa8eaab95595b70ce84a6413, 0x22957d547555caacadbbd8cedca6413, 0x10f51d54239957b7553783413, 0x179f31e55d470ccdced9f6ed4a926c9, 0xdd832a500003146, 0x2731e55d475d91ccabd876fca66c9, 0x4e63caba8ea51aacabdda9ea4a66c9, 0x151d54239957b7553783044,
0x6c1faa8eaa13acabaf5d65ca6413, 0x46faa8eaa12bcabdda9e8dca6413, 0xfaf655cb05538d4be66c9, 0x523cab96a15509a8d5ed4f5fe66c9, 0x151d542b957b7553783044, 0x21502a065dd55545d55306d43413, 0x9a8076f24aedadb540b6c9, 0xa99ea0555dd56415d9306d40b6c9,
0x2a3aa8572ae1553783044, 0xbf82fd674e4673945413, 0x131e55cb7f555d351a9f6cbe6413, 0x5dfd3b6595426adb5383d6c9, 0x131e55d4753f555d71a854f5fe6413, 0xf80f6ab24eab65fc1922, 0xa9f9aa040024d92b, 0xbaa9aa05fd55467d54acb80922,
0xaf801e29c5951, 0x7c595b2cee557ce5539c0d95c, 0x2a3a9572ae1553783044, 0xac7d751d470ada8fe4be5414d, 0x8e351d542b953aa9fcc835cf, 0x954c795751d55556150bdf9a84a6264, 0x238d5eaa0d557c76abaf3a92881, 0x404ded41755555d0c77ef7be6922,
0x11c6af5506aabf376abaf3a6881, 0xa9eb60004952, 0x4ae3ebabd555555732bf376af6f3a6264, 0x8e351d5555732aafb7ef7be6264, 0x156e8554c380012b1, 0x54efaa1530e1277f002b1, 0x11c6a3aa8572a7553f0832b1, 0x2351d4ab9570dbd66044,
0x9c750a8ee1b1655cf, 0x8f2ae36e8f0965a6881, 0x8d4752ae55c3602044, 0x74b5512aa24e02881, 0x8a551d42b2bb5dbf051922, 0x114aa3a856576bb6031922, 0x3e4c8450eaec2950195c, 0x54752ae55c3602044,
0xad8e1b2e303922, 0x6c70375971b4595c, 0x11c6a3aeae6555f5d7dbe6264, 0x238d475d3accaabebaf966264, 0x11c6a3a9572a7bf03264, 0x211cdd5d470f55555743b76b3a92146, 0x211cdd5d470f55555743b7f3a92146, 0x4000050ca8e952b1,
0x12accac2a170610e876c2b290d58b, 0x4795751d564395573ed869258b, 0x640000120ed92d, 0x23eba8eab21caabeded86658b, 0x11e55d475557aeaa8ecbb7e6605, 0x23caba8eaaaf0aabedec8a6605, 0x11f5d475508e654f602605, 0x23dca8e06e7d04921,
0x238d47550ae54f60258b, 0x238d4752ae54f602264, 0x3be2e85d0863486d58b, 0x5665772a503605, 0x7c5d752d642ed75949666c9, 0xf81b1e4aaaf7594b40d78c, 0x3e2eba8eabb2aeb2175949666c9, 0x1f146a3a85554732eb2a5036c9,
0x3be2e85d086368e678c, 0x290ea7c87d6a166921, 0xf8a352d643e575968e6964, 0xbbe92a49472966, 0xf8a352d7555461759552e83964, 0x37e00424acb54be6978, 0x22eba97b2b9551debc5949, 0x9daace82c26978,
0x1bd2c29003979, 0x8a352f6572aa3bd04949, 0xfea80e2dd97c, 0x8d4752ae54f602264, 0x11ac0aa49456c9, 0xbbae9a83c66949, 0x8cf51aa345964, 0x11af55655554375952a54595c,
0x3a2b8d7aab2aaaa1bedfa4797d, 0x2e92ec85555eeba28397e, 0x40b8dcbaa15551ccbedfa4795c, 0x204aa3aa85546173e9a6921, 0x54752ae54f602044, 0xec98e612d5646195042bff55264, 0x32f632eba8ea3856d47f25ff59142f, 0xaa98f365a8752e84b3a926e2,
0xd8e6151d5647332b6afbe6fefe6264, 0x236800099142f, 0x1b1cc2a3aac8e6656d5ecde4dcbe6264, 0x1b1cc2a3aacc8e655e75fe4be6921, 0x1b1c6a3aacc8e655e75fe4be6921, 0x554c79572d74b50ae85433a66e2, 0x2aa502a9daaa9c6532c595c, 0x1b1e55d4755997aada9ae854fe6929,
0x2eeea5acae98ea34597d, 0x4ef0d0674d2d97f, 0xd8f2aea3aca8459054fce6980, 0x3639854755990d5d55ddfdcfe6980, 0x363acba8eab321abaabbb94fe6929, 0x3638d4755990d5d55ddfdcfe6929, 0x1b1c6a3aaccae55e75fdbe6921, 0x74730a8eab321abaabbbfb45929,
0x74759751d5664357557772c5980, 0x11c6a3aaccae55e75fdbe6921, 0x46a3aaccae55e75fdbe6921, 0x119fba71abae66c1d981, 0x118eaab63ae96b6a6ba500982, 0x1b1d66c75d2d5d55f7dc6764d983, 0x23abca8eab2ba61aabadc6764d984, 0x11d7d475591a55d55f7dc6764d982,
0x8d4755995cabcebf966921, 0x4639854b55508a0ce840d6ee, 0x85955696554001982, 0x19b1d65d4755552d5d6f7d5543e617c, 0x8c7555b1d5554b57fdf70092a, 0x32e568d7d21aecabbaaefbac393f, 0x1b1f5d4755918655d4e77dbe617c, 0x11f5d4755918655d4e77dbe617c,
0x1b9515657c6a9552d412692a, 0x6c7db8e7655572aaa5d06e41930, 0x238d4755918655d4e77dbe617c, 0x8d4755918655d4e77dbe617c, 0x8100a8b50956a4ab3b2, 0x1b187231a86554b5d5095ee3b6ee, 0x11a8eab32b9572bf96617c, 0x4730a8eab321abaabbbfb4256ee,
0x3638cb5775590125921, 0x471a8eab321abaabbbfb4256ee, 0x11a8eab321abaabbbfb4256ee, 0x40995fa50d5fdf656be5929, 0x4730a97b21abcbbbfac6593f, 0x8cf5d02ba02597f, 0x5fc77f770565980, 0x2a31d5423baabbbf9a5983,
0x11a8eab321abaabbbf9a56ee, 0x3207529555555902436093f, 0x8930a8eaaaaab22fbece8425984, 0x363a8cb55555027165985, 0x4755b51d566572aee516594e, 0x23afa8eab32b9577f72c25370, 0x11a8eab32b9572bfb45370, 0x3363995fb2b21abfbecac653984,
0x231ceedfb2b21abdabecac653986, 0x449854b9590d5fdf677c65986, 0x8e351d566572ae57f03985, 0x2fe2ed972a117c00987, 0x2351d566572ae57f0317c, 0x54fdd3fadae664c273370, 0x2351d566572aebf0317c, 0xaa9ba815d2b560370,
0x4e7855541f7296456ee, 0x46a3aabde9d5d55ddfdbe66ee, 0xac96ae05936, 0x8d47557bd3abadbbf9666ee, 0x25915d400981, 0x46a3aa8572aebf0317c, 0x7432d3b08beb036ee, 0x272cfd555653ee5083983,
0x46a3a9572aebf0317c, 0x8d4755955551555dd7dc33e66ee, 0xf956412800197d, 0x205354ded475d18656d4d7747be35983, 0x8d4755995cabceb97e66ee, 0x133c00267840b985, 0xe865542abf486ab32a1e0ed7b4, 0x11a8eab32b9579d71266ee,
0x1286ca4a01720b3986, 0x40a066d473f576774b7e6988, 0x200b36a3eabf5755774b7e6989, 0x9d42a102d42a5352698a, 0xc81708ea5b0ca9774b7e6833, 0x46a3aaaacdeacaea874b7e6989, 0x1071f36a32eabf576774b7e6988, 0x11a8eab32b9572b837e6833,
0x11a8eab32b9572b97e65e4, 0x81542599f1d21aecee9526833, 0x8181aaf8f2ab21aeaaee9526833, 0x8100a8b50ad42a4ab3b2, 0x81a8c79559b0caeaaee964267b4, 0x2351d566572ae57126135, 0x9ab2b63aec86a0e9e5430, 0x1fd590ceab7664f550b5e7f605e4,
0x2351d566572af3ae0825e6, 0x2351d566572af3ae025e6, 0x9ab36a3aec86a0e9e562a, 0x10b36a3aaccae55cae026ee, 0x2b36a3aaccae55cae027b4, 0x2a6a79cb9508be2c3833, 0x546a3aaccae55cae027b4, 0x46a3aaccae55cae02135,
0x8d4beaaaaab0adbaace8e4c26565, 0x46a3aaccae55d602135, 0x8d47550ae55d602135, 0xa80097d41d04565, 0x4c1cda8ea6eaaaabae350be9a6413, 0x2351d76572ae57126413, 0x232d77553bf65015c5, 0x46a3aecae55d602413]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked17 : checkPacket oracle packet17 state17.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state18 : {s : Snap // s = advance oracle packet17 state17.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet18 : List Nat := [
0x11a8ea63d3abfbbe9a65c5, 0x11a8ea63d3abadee9a65c5, 0x8d4752ae55d602135, 0xeb8708e7655656aaa5d06e4117c, 0x2166d7aaaab2b5550ae82e3fd413, 0x66d7aaaab2b5550ae82e3fd413, 0x8519d7556656aaa15d05c65417c, 0xa8eab32b9575f8d263b2,
0x12a8eab2b2a2abaef94e65c5, 0xa8eab32b9575f9663b2, 0x80eca4b2aa0655565bb494f35c5, 0x40a7bcd8eaaab21addee95c6735c5, 0x5e6dcbaaaab2b5550aee95c66413, 0x2146355d555595aaa85774afae617c, 0x2551d555656aaa10e952617c, 0x27caa81d55d027a02413,
0x151d566572aeb052617c, 0x17915675574975dd1a815c5, 0x151d566572aeb12617c, 0x46aa8955550ea0e53b2, 0x137b0e7d6c55d92caf3b77a55e6, 0x4ff75b54aaaac9f57677c27fa56ee, 0x1f751d55564eaaaa10f8d657b4, 0x3a16565df676555556955d28e592c,
0x2551d55564eaaaa10f8d657b4, 0x65540eaaac813d16592e, 0xa9f2d6800192f, 0x1f751d55564eaaaa0f8d656ee, 0x1d0a6eb2efaabb2aa13d552ce8bf25930, 0x151d566572aebf1825e6, 0x2f206555564975d0d256ee, 0x155b1e55556409ef95257b4,
0x40b51bcbf6395d90f33abdd591932, 0x1751d5556572aebf03348, 0xb89553192aeba1817b4, 0x151eed4d773d0d25932, 0x1751d566572aebf03348, 0x151d566572aebf03348, 0x647bac16a9045e6, 0x21de6dcbb2ab2b5550aee956559d,
0x192e75ec3a2d41d047b4, 0x202b3295080a84ea1d9494f3932, 0x20e44c899529653cc293a, 0x3e0cba07ae80493b, 0x5e6dcbaaaab2755552ee956559d, 0x809bacbbeaaeaaaaaac9eaafbce95f2592c, 0x2a3aaccae55d608259d, 0x1518a959d9948fd047b4,
0x5e6dd332aaab24abee9d257b4, 0x2a3aaccae55d60217c, 0xa5bbe682348, 0x2a3aecae55d60217c, 0x1bb1e543ab75bd798259d, 0x252d5432ab75bd78359d, 0x12a8ea1d59dd5b3ce65c5, 0x54752ae55d602135,
0x43caba8ea38555dd77c767a614d, 0x2056540ae96aa5e80d17c, 0x655d47555590d55ef7c77e614d, 0x9bda8eab321aabdef8d2614d, 0x5ecf909c6a34528a, 0x4c2a3aaccae541052614d, 0x439bda8ea1593086cd5cbabfe55c5, 0x800a9bda8eaaab2b95575772e825282,
0x2f3279fd29a55c5, 0x1001530a8eab32b95575772e825282, 0x9854755995ca8208214d, 0x1f0b679baca9f5d42103282, 0xacad8eaa6e5aab94ff5e617c, 0xaaada8eab25aab94ff5e6282, 0x1196aaa5aabde9f665dc, 0xafa8eab25aabdef8d26282,
0x2efabeb2965e65e4, 0x15f51d564b557bd0526282, 0x54f595752d4ee55f56e58362a, 0x4cf59502ba14805902, 0x57645d29a592c, 0x4f595751d54dd655f5cae58362a, 0x27acda8eaa6eb2afae57b0ea8362a, 0x151a8eaa6f2b95b57750e82562a,
0x173e5540800192e, 0x8d4755995ca8208214d, 0x55c5775d300c66282, 0x2552d6469557bd126282, 0x322c92152826aad16562a, 0x32ab6e10aacc826aad165930, 0x405a4a6d416593a, 0x1132a508652001948,
0x195f70855665326aad165930, 0x54755995ca8208214d, 0x1000000d73740a83df33d4d3930, 0x652999528001ca65c6, 0x1785d0a787450693a, 0xc9ab26ea2ccdaf9b9baa86aaaaab212874a735c6, 0x10e61539faacae6555ef7c2b7a61d0, 0x21cc2a70aacae6555ef7c2b7a61d0,
0x26151d5556572a0f9661d0, 0x204ded475d1eacaabbaee83a73146, 0x4c2a3aaaacae541126146, 0x4c2a3aaccae541126146, 0xcad8eb2a5aa877cb7e51d0, 0x1032b63aec86a0e9e5264, 0x4fd2926641aabaea7564291272, 0x127ec9916a3d5c2c28a,
0x4dd6df2aaab21aabdebd5251d0, 0x4dd6df2ab321aabdebd5251d0, 0x9854755995ca8202146, 0x15f51d56643557bd0ce61d0, 0x8d4755995ca8202146, 0x54755995ca8202146, 0x130a8ea7721aabdebf4514d, 0x4f555502a6ea135c001d0,
0x46a3acacae54105261d0, 0x46a3acacae5411261d0, 0x17525465abbc97d55a02272, 0x6c9555b51d4d5e43550ebc6d272, 0x49555b51d4d5e43550ebc6d272, 0x4d1a8ea6af21aabdebcec0d272, 0x46a3aecae54112614d, 0x8d475d95ca820214d,
0x253f577741e61d0, 0x9baf9d757641355729ad5a34272, 0xb8cebabb209aabdebcd634272, 0x5475d95ca8202146, 0x1537b51d55ef4eaa1d50a2c14d, 0x4ee54e3bb3382d272, 0xacda8eaaf7a7557bb3122c14d, 0x8d47557bd3aabdebcd2614d,
0x1b2c2554081282, 0x8540975503b66430, 0x8d47557bd3aabdebd6614d, 0x2616c29003562, 0x10a95aa48365c6, 0x11a8ea63d3aabdebcd265dc, 0x8d475bbd3aabdebd6614d, 0x1537b51d575564d309d5a55dc,
0x32aa0554d6f4eaae7394256e2, 0x27ef55bbb338c65272, 0x4f95502d9280577b, 0xcda8eaaf7a7557bd79825dc, 0x11a8eaaf7a7557bd79825dc, 0x97611e52a9bf3d7a816e2, 0x11a8eaaf7a7557bd7835dc, 0x11a8eb77a7557bd78314d,
0x235853250aa99666fd5dc, 0x2551d432ab3a15532d665dc, 0x46b02aeb65a346e2, 0xa8ea55ca8202044, 0xc800032555135, 0x2371556643575db126146, 0x232d566572aeb126135, 0x755faeb2a0543146,
0x85abaa32c00e614d, 0x1026171574b551d9ed265a2, 0x6c9d7725675431df9665dc, 0x83d7725675431dfc8666a8, 0x261715564b551d9ed265a2, 0x1026171574b551dd9d266a8, 0x41ebb92b3aa18efdbe65dc, 0x2371556643557db05265a2,
0x171f74559591d5a1816a8, 0x4c2e2aacc86aa3b0ce6782, 0x4749291d2a0278c, 0x2371556643557db12617d, 0x1021021d55a0258b, 0x7c1ee93ba0035a2, 0x2372564b557bd0526782, 0xb8fba2aecc9e55a1816a8,
0x4c2e2aacc86aae71266a8, 0x465aaccae541126135, 0x8000000075096f7a30317d, 0x4ecb29145abcaff85525180, 0x465aaccae55d602078, 0x400104074d0ac91180, 0x87c170973217d37cdd427e5180, 0x84bafca5ef5b32aa7ddf7b30d8c71293,
0x1000024f009dea7575a551e7dc005cc, 0x46d00566747e536a8, 0x4f09b3a5c1034200782, 0x37f297bd6ccaa85f567ddde5cc3be91293, 0x213dc2e2caa85f56543be6f7be5180, 0x5557c1b293, 0x109ee17165542fab2af7bf37be5180, 0x10850b8b332b555573f8d65180,
0x21f1c2fa4925557c488f, 0x984b55995ca82082180, 0x103aee2aec86aad0d25921, 0x10f8f7ad55906a5b085495930, 0x2000004800a80293a, 0x7e400b0bc9594e, 0x21f1ef5b3215caadea842b7e5930, 0x1b52df5aa0790d6c494f,
0x10850b8b332b555573f9525958, 0x1f02eed55084957b2ea8195a, 0x984b55995ca8202180, 0x8cb55995ca8202078, 0x10021d4109c591135, 0x234ae2ae96aea35126135, 0x234ae2ae96b635126135, 0x9ee632766d2ad5165180,
0x1d033ae2a856c35db0d255c5, 0x95c555990d5d4e0288f, 0x4b55995ca8202078, 0x46e4abbaaaa8a70526135, 0x1d02a12dce3281180, 0x26171555ef4eb6712688f, 0x2371555ef4eb67126135, 0x12b8b25914e0288f,
0x7cf5dd1552003921, 0x2e2aabde9d6ce082958, 0x205c3a85640b2aebe595c, 0x42e2aa874eb6530d25272, 0x7c535d7156ed554f73b90a813aa, 0x42e2aabde9d6ce02135, 0x96aa15ca8202078, 0x261724fd5575aba2982135,
0x8149261555a02272, 0xfb976ab3a77d5531263aa, 0x1d0d57dc55dd34a602958, 0x21f02e939daace9ec10394a, 0x87742e80d95c, 0x7c51b9276aaaba7bd2e80d95e, 0x46e2a9dc86b670526963, 0x8cb5d95ca82082963]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked18 : checkPacket oracle packet18 state18.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state19 : {s : Snap // s = advance oracle packet18 state18.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet19 : List Nat := [
0x20cc2e49daaaaafca6181966, 0x1d1d7dc55dd34a602958, 0x7c51b9276aaaba7b77286d94a, 0x835f7154ed55575a530ce63aa, 0x8dc553b90d6ca61813aa, 0x985c553b90d5aa181958, 0xafb8aa1528dd46a181257, 0x8cb5d95ca82023aa,
0x85242a6304d41056562a, 0x3a1c9215d26da10294a, 0x2e550aea9dc826b67056594a, 0xaeb643a34958, 0x4b5d95ca82023aa, 0x86a6840da10294a, 0x291eb3a15065546d95e, 0x8dc5531e9d6ce082135,
0xee8aa12dd6181180, 0x985c5531e9d6ce02272, 0xafb8aa1528dd4e181257, 0x1719272eaaab2775db5a81963, 0x46e2a9cde9d6ce02135, 0x490aab74a382272, 0xb64aaaa954aace805963, 0x95c5531e9d6ce08262a,
0x5d20a8754baa7d81966, 0x5d20a865567754e18196d, 0x96a55ca8202044, 0x1d73007a283078, 0x26332d65564feaba2982135, 0xc932b22aaaaac86ba5054a63aa, 0x98f2b22aaaaac86ba5054a662a, 0x4c64aaaac86aef7608262a,
0x99e6fa4aaaac86ba505263aa, 0x1f06657ee85f5e85632, 0x5cf59502ba17c00977, 0x321add94a09770797e, 0x26fa4aaaac86aee505263aa, 0xb9eba94aca85f1766980, 0x4c64aaaac86aee505263aa, 0x6409be92aaab21abfebad6593f,
0x4dc2aaccad555d608293f, 0x56436f48001977, 0x4c5aaccad555d6082135, 0x4c5aaccae55d6082135, 0x1d32c2b235f99577833aa, 0x46aaccad555c360821f7, 0x26bdaaa8d7e460823aa, 0x2a1356555546beaafa08262a,
0x10aaaba63caacc8977078e9, 0xb9ea7f4aaaa85791cb6693f, 0x46aaccad555d6082135, 0x7c9d0af6aaabbb7b084f31f7, 0x1d1ed646e77548eb162a, 0x25257555546e772305261f7, 0x46aaccae55d6082135, 0x135755557d7d54608262a,
0x2766e106bfdac6ab8e9, 0x8027d41d033923, 0x8d550ad555d608293f, 0x1732d5dd65419957783980, 0x1f730bd2a0bfdb946ab983, 0x8d550ae55d6082135, 0x204ed5546a35d537838dc, 0x74ec1f72a501393f,
0x20655554617d553783980, 0x4a65aaaaac86f6ee02983, 0x1595b1d54dcb55729ade617c, 0x27aaaa95aba14805984, 0x2b2ee4aa9bc826aae1535a83264, 0x159f1d54dc9355729ade617c, 0x27ace982eab3aa9b3bf9a5985, 0xfa80a952805986,
0x33a4aacc826aaf7a08217c, 0x2e12ddd6552150b5e6264, 0x27e0b75d143a34985, 0x8d55995ca8208217c, 0x2e05ed55455d53783264, 0x479d2940da082988, 0x8dab3a4ceaaaaf85ce082989, 0x11aaa15ca82082135,
0x32a6e4aecf86ba48117c, 0xcad8eaaaa115eefcb24cd989, 0x9860950ce85198a, 0x4f592ccaee86bab6e5002a9, 0xba9b967657435d5b729c52a9, 0x4a63aacc86aebaae1812a9, 0xce98ebb32ef55d77a81920, 0x401aaacc8aaaee143989,
0xb810a47d8198b, 0x2531d56555545557777a81920, 0x367ca81d50be781198c, 0x323dd94a09770797e, 0x33e3aaccae55cae0298d, 0x5c198cde432b2b322faf6743632, 0x5c1ec9db565422fee9f43833, 0x4e3aaccae55cae022a9,
0x9c7550e9d5c2ae181920, 0x9c7550ae55cae022a9, 0x9c750a8eeba72181920, 0x11fa6ce86a1553c797e, 0x197731d656435b5755ea81198d, 0x8395b1d654b5755755ea81198e, 0x17240aa2ac85198f, 0x1507d96a43cec9c5990,
0xe9fbb20e8f9d04991, 0x19d31d5556435755b97a81198d, 0x272d4df57ceb7628198e, 0x41ec9bab565422cbacbd5dc5198f, 0x2531d566435755b737a8198d, 0x19d31d5556435779597a811987, 0x2531d56643575f737a81987, 0x13817f2a18198d,
0x9c7550ae55d6022a9, 0xb98e12ba2a81987, 0x74c793790d55ce181990, 0x177572d4dd555536eaee2a81991, 0x94c755990d55ce181983, 0x19d2555de4d55977a81985, 0x21532d54ec35575591574318c, 0x494a94b781990,
0x138eaa15ca820218c, 0x2eb6a4a84faafaaae022a9, 0x12a8aaa10d5d4e1812a9, 0x32ee4aecf86ba48117c, 0x1f1b259086cad50cb4438, 0x83f75157665d4aafb618117c, 0xa4552ae5547618117c, 0x6cb59b00f2183983,
0x436a3abecb40eddce56aeaf5985, 0x86d4757d9681dbb98e655d44991, 0xac85593dc3992, 0x10da8eaf2b2d03b7731855d44985, 0x10201e655c6993, 0x7657277994, 0x86d4a357951756643b7731855c6985, 0x5d4577d254a5001995,
0xda8aef2a2aaccaa876ee50a81985, 0xdc8267992ae86caa1950dc6995, 0x106fea2aacaacbd43a181985, 0x11aaa15ca8202135, 0x85550ae55e4608217c, 0x1550ae55e4608217c, 0x2e7de9aaab2b957757bf18218c, 0x26fabeb779086d2a9,
0x27de9ab32b957757bf18218c, 0x4f0aab32b957b7bf182364, 0x10aab32b957b7bf18218c, 0x87b77255556435d7f055c52a9, 0x13996a6faa49daa975ca6364, 0x215566572ae1bf18218c, 0x112b24ee86ba5d2825e4, 0x6cc5b592655655467350e954a662a,
0xda876a06554b5dbb054a662c, 0x42aaccae55c3608218c, 0x85550ae55c3608218c, 0x4619dac98f2ab325fbbced802a9, 0x2d30afb4095d83364, 0x3269de92ab32f55b32bceb821e2, 0x13f352c2095d8362a, 0x2ea59de98ebaf9550abecae8362c,
0x279dac98eaaaaab22bb9bbfea83413, 0x373a73bf3aca85f2aab5db801fe, 0x1bd255664357539df1821e2, 0xb667d4512ba6ea64331fe, 0x2026640f0803937d5, 0x41e529ca101500234f, 0x212a19955d357f1d43eb2a3dfd041fe, 0xa81550ae55d60821fe,
0x85550ae55d608218c, 0xc99614a6554249cbbcbb54131e2, 0xd861550a55555564932cb8fc131fe, 0x9a9e69b6aaaa845795ea84334f, 0x47a4baa515d5765f4a72736c5, 0x15806a524e5de5daa6f3844, 0x107867eaa76a9559559f59b532f8fc31fe, 0x40aa8572aebf1821fe,
0x9b99d427211e54f2aab25dd2a8034f, 0x206aa8572aebd28234f, 0x9aacabb6cae9be3943862, 0x12557268e8, 0x1d0acaadbb42a5acaa8028fb, 0x209904f2002e4136de, 0x105953b0a84d55da5950e5543c1390c, 0x43a15d50b4a5ae8142926,
0x82ca9ab854272e1d2ca9f6554107cc2926, 0x4a0b2094e4000c13366, 0x17d165ec790daeaaabadecabf8234d, 0x81550ae55d60821fe, 0x1550ae55d608217c, 0x2075554617d55378318c, 0x277a4aaeaaa8c2e1535a831fe, 0x200e566437b771a8643264,
0x2aa15ca8208217c, 0x8509593394d31fe, 0x4f57d31f7572be3d381264, 0xa8bd02bb21e75ed9334d, 0x546e9835990f20234f, 0x2e5007ce8b93366, 0x1bd31e57572b6b36198034d, 0x1d31e4ed5546355949645862,
0x3e3aa8572af3360234d, 0x27da9b932ab36b2b2ba50cca6862, 0x116b276dd599b2e97cb3257460f, 0x15b1eddcc7555d9b50ba9dabf94ca6161, 0x1f1d557572ae157f03161, 0x8c3bf1e574fab67695098060f, 0x1f1d557572ae1bf03161, 0x13f4a5dd065d0429d,
0x21de98f2ab27595db577a98060f, 0x15f0ec2ca97c3676d0980862, 0x5ccb7f9154ab279b3d97a98062e, 0x3e3aaaeae55c3602161, 0x7c7550ae55c3602161, 0x1d17aa2e8f99d5eecaeb34d, 0x204e6eaa995d9f5db59390cec360f, 0x409cdd553219f5d7559390cec360f,
0x1758000eac13886, 0xee8a73b54eac813d90cec38dc, 0xe8139baaa7566493d90cec38dc, 0x116f25764bd916c38df, 0x54db75342d0817c1, 0x8139baaa65566493d90cec38dc, 0x47550ae55c3602161, 0x15b0ec22aac87c36b27219808fd]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked19 : checkPacket oracle packet19 state19.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state20 : {s : Snap // s = advance oracle packet19 state19.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet20 : List Nat := [
0x36950150f296f81926, 0x37aa2aaae86aebb618162e, 0x7541548f6bae1818fd, 0x1bd51554ed65eeab36181932, 0x6f54555086aebb618162e, 0x6462aaae86aeab36181435, 0x7d545537555530c36181932, 0x10635d2aee86a990f4395f,
0xfbdaba50aca9e53c3962, 0x456ae95aa00413980, 0x1550ae55c3602161, 0x54d5d4575d7339f86b32aa17e6435, 0x400000b1c00540f362e, 0x4fbd31e57572aeaafa1980264, 0x74fd30d7740abac8726b7435, 0x1bd31e57572aeaafa1980264,
0x44e8b21d41c762e, 0x7c75d0b2a05478fc, 0x74fd30d65740abac9f65c2435, 0x65dcbf64aa8b506b2af3653904, 0x9fe3aaaeae55e4602435, 0x54a0151aa2a95c2904, 0x742eaa80b504932, 0x127ec08b506b2aea6e959,
0x800001ad00000962, 0x3e3aaaacae55e4602435, 0x3e3aaaeae55e4602264, 0x1319aeaf01435, 0x7c7550ae55e4602264, 0x13f49dd065d38129d, 0x64fbd31d566435b3f772aa81364, 0x2fa2de98f2ab326d779770cdc52a9,
0x5c0de98f2ab326d779770cdc52a9, 0x235749955902dd0818e7, 0xb8157d31e55664daef2ee19802a9, 0x1d16f4c7555593eabbcbbbd54729d, 0x1bd31d5664357539777a8129d, 0x7c7550ae55d602264, 0x80a9a15034729d, 0x2359505565554635577157432a9,
0x819f31e57647b6aeb2198034d, 0x8039509ae0e541364, 0xe8ffaa90d355587413413, 0x191da940b953b855dcc262c, 0x3a2aaf98fab26cbacbd5e42413, 0x4d4ad52ba8abb22cbacc9edcc262c, 0x40aaf98f2ab322cbacbd54e42413, 0x103f5dee31d6565eaaf2aee7e15ddd55315c,
0x23aaaacae55e460215c, 0x40b5b957928134d, 0x2796415bd7681469, 0x23aaaeae55e460215c, 0xca8a1952824812a9, 0x17177553be78162c, 0x2e2a9546fab7a181469, 0x21c23aa84eaaabb2ee021e2,
0x89086b2ab27955b39770e456ca, 0x11a3aa8572ae57f036c5, 0x17701d554cacc83aacdc36ee, 0x2347550ae55cae02158, 0x1f0d466ea0e845797286c65e2, 0x8039508be0e5416c5, 0x47550ae55cae02158, 0xbb8f0c942b324fccdb4c21e2,
0x47550ae55d602158, 0x56cd02b2aa11edadaf564515c, 0x7c05d08be0f41264, 0xad876115555423d755755ea8115c, 0x42aaaeae55e460215c, 0x155902ab2143582, 0x1303c200475e2, 0x6e44c81e2d816ca,
0xd9b5dd47295009ae656c336de, 0x366309aa8c509b7318564c336ee, 0xd9a63556c95455b950d5c337b4, 0x2ae62aa8c509b7318564c336ee, 0x9a1e4955c33844, 0x157315546d909b731856d426de, 0x19f515555555545557777a817b4, 0x4f9f51555743575f97a818d9,
0x10e63556ceca937a30818e7, 0x1551ea3543808ee, 0xaac15d2b545b464ed8f3, 0xcbc155550aceca92368c2d8f5, 0x1707c6aaaa1555d90d5d7d7aaa6cd8fb, 0x2157d5554aabb21abadab9bd55c48fb, 0x227d5554aaab321abadacbd55c48fb, 0xb80a81d5003a58fc,
0xaaaeae55e460215c, 0xad83565279bf5864917b4, 0xaaaeae55d60215c, 0x1bd51554fc77557d7a817b4, 0x9b8126da8028d9, 0xd9fea48554efba6b28169b, 0xfaeb5de5272afeee1818fb, 0x87550ae55d60290c,
0x1550ae55d602158, 0x263aaae86aae73e8115c, 0xc8f51aa1ca6161, 0x4e4aaaac86aafb61817b4, 0x55cc5551cb57436557b950e4c46ee, 0xed9e3067421b7e755c490c, 0x6d5c7551cb556436557b950e4c46ee, 0x645551c9655e19557b950ec45a7,
0x1355472d555cccaabdca9f6c4438, 0x1555d5ca820215c, 0x1550ae54f60218c, 0xde9212ba2a815a7, 0x1f37514ed55495d73ca812a9, 0x1901ea4cb80693, 0x1550ae54134418c, 0x2aa15ca8202135,
0xc8552ae55e46082158, 0x27f2a31bdc9473a615c, 0x1072a1969ba87523860ed17c, 0x3296aceae55c3608218c, 0x432d31aa8c6f2e3821f7, 0x419ba9b84aba0a54fdd646f76732a9, 0x170eab24ee941e860ed438, 0x642aceae55d608217c,
0x100d23a645d18c, 0xaca9b984e2ce9abbfbac8c6ab1f7, 0xc8552ae55d6082158, 0x674c7599528dd54618117c, 0x94c750a946eab361811f7, 0x67c752ae55e46021f7, 0xc8552ae55e46021f7, 0xce9a1550a432508112a9,
0xc8552ae55d602158, 0x8552ae55e460821f7, 0x22d4de652eeb33af2e860ed2a9, 0x575c2d31ac82fea0833aa, 0x42aceae55c360822a9, 0x8552ae55c360822a9, 0x8552ae55d60821f7, 0x37a685557521b0cd32a9,
0x1d31d4de55575c72e7813aa, 0x2732dfd57529284c3d438, 0x7c752ae55e46023aa, 0x6f4d0aaaea4361812a9, 0x157d51774af2beeb2181565, 0x1bd50555fd499b72ea815cf, 0x8552ae55e46023aa, 0x8552ae55d602158,
0x7cd3f5551560821f7, 0x1f12aaaa105564f929d4133aa, 0x1f2e5e652f72aa494c67f2a0ed3aa, 0x152ae55c3602565, 0x1f32cfd5575c6b7a025cf, 0x3ea49dcaa8a930cb46de, 0xcf92eeb21adadb9bd4dc533aa, 0x152ae55d26023aa,
0x8d52ae55d6026de, 0x7d75a5bb79579777f2816ee, 0x152ae55d602158, 0x26b6b276e175968e61f7, 0x1d34fd5575c2fb60821f7, 0x1d336d56563d2e853aa, 0x2aa10dc325f556e94d4565, 0x265856654eeba055cf,
0x2b3a4a9dc826aad5b82565, 0x190aa55ca82082565, 0x6574dd5abaaaabab36d0d46de, 0x13bd31d4fd554c2e72d5853aa, 0x10aa55ca820821f7, 0x10aa55ca82021f7, 0x2a55ca820823aa, 0x1f337d675c37a481565,
0x54f71faf5555756e52a025cf, 0x7d4931d86555a025cf, 0x2a55ca8202044, 0x2a086082135, 0x150aaf56a602158, 0x6cb50aaf5cae021f7, 0x6cb50aaf5e46023aa, 0x36a3aaea8caea7672181565,
0x899b2d665463375b5737835cd, 0x36a3aaea8e75d602565, 0x6d4750a8e75d602565, 0x6cb50a8e75d602565, 0x54750a946eba721815cd, 0x2a3a854a95f58476281, 0x800000580025f5, 0x800000780025f5,
0x10000002a8002680, 0x80000122866de, 0x20000000122867b2, 0x8000000002d007b4, 0x800001a086846, 0x200000001a086862, 0x800000000a90003c, 0x4000001684864,
0x1000000001684865, 0x1d48203e, 0x22a802881, 0x20a80002882, 0x1006800000e803, 0x40000000001d068a6, 0x100000001d0603e, 0x465a854a375f72ea818c4,
0x25a854afaea72ae50818e9, 0x6cb50aaf5d6021f7, 0xd96a155e82021f7, 0xa96151dc2a6a023aa, 0x5c57b555b9b95b77783469, 0x466b6a957b51be9fbbdd98f43565, 0x54750a8e75cae02469, 0xeb8aa1514dc2a6a02254,
0x291553feb3ad0a818e9, 0x25a8566e75cae0259d, 0xa455494bad2818fb, 0x4a7bdaa5dcec261a8191d, 0x4ae48554bad3fa81926, 0x4b50a8e75cae02254, 0x54750a8e75c3602469, 0xbd9d82baab2d9575785c2c59d,
0xea8ea155f5f95577ea818d8, 0x1d51d42abe39557d1e838d8, 0xbd9d82baab2d375b572ea8159d, 0x54750a8e75d602469, 0x11b8aa12dd6308159d, 0x33ae2a8557d6ba721815c5, 0x33ab2d4fad4a5018d8, 0xceb8aa1555b9bdb591c78e7]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked20 : checkPacket oracle packet20 state20.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state21 : {s : Snap // s = advance oracle packet20 state20.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet21 : List Nat := [
0x4b50a8e75d602254, 0xb8dc157b555d7b95b77783469, 0x2d6a85542b2a79550e559d, 0x54750aaf5cae02469, 0x11b8aa1528dd4e181257, 0x12dab542aabaf72a1357835c5, 0x4b50aaf5cae02469, 0x8d4750aaf5d6025c5,
0x5d2ad50caa9ba54e1818c4, 0x756c2a6838e7, 0x2e956a8655652a70c958c4, 0x215282c2c953, 0x2516675410545795f, 0x8095a1283554396d, 0x8cd5d5432a1550bdcadd98f42d58c4, 0x54750aaf5d602281,
0xb921550a4322815c5, 0x85c93ab323aca94f2d5cd, 0x4b50aaf5d26026c9, 0x4b50aaf5d602254, 0x1594cc843257, 0x235f4a85463775953185743281, 0x42a3c577559285743430, 0x207abca9e5743469,
0x46af2950a8c6ee350f43281, 0xea8ea1518ddc6a181281, 0x8dc90c94534e66c9, 0x8dc90aaf8dc6ea025dc, 0x20a8064d894, 0x3a5a8557c6efaea025dc, 0x985c928a6aeba2a818c4, 0x524b8fd7ca6a8196d,
0x5f5c550a8c66aeab250a8197c, 0x52a3da8d7da2a81985, 0x96a151ce8202281, 0xea8ea15285dc6a1815dc, 0x40bb52996528197c, 0x1196a155e82028c4, 0x101905ed542656ad9547989, 0x96a155e82021f7,
0x4c750aa832a135783254, 0x4750aaf5cae021d1, 0x2fa15645d5b5e851281, 0x19d31d42abe39557572ea811281, 0x19d31d42abe395b5737851281, 0x4194dd5aaaaa16caabacbd745134f, 0x4e3a85473ae93783281, 0x37a639557d7f5420a8134f,
0x6f4c7d5559ff3b3b397b8059d, 0x14811faf820a815dc, 0x3e3a85473ae9378334f, 0xcf98eaaaaab2d955b97a81413, 0x23a85473ae937831e2, 0xf8e12b6a3281281, 0x4750a8e75c2ea0234f, 0x132c2abebf32a6b0a81413,
0x2b2a5d559553dedaaaaac27c59d, 0x80a8d51f2500632, 0x23a85473aeb7831e2, 0x2730d4aa355b3755939f7080413, 0x10e775ab29146b59d, 0x4750a8e75d6021e2, 0x7c750a9d75c360234f, 0x67c750a9d75e460217c,
0x7c750aaf5e4260217c, 0x3e3a8557ae9378317c, 0x3e3a8557aeb78317c, 0x4e65bfa8529284c3d281, 0x23a8557aeb78317c, 0x4750aaf5d60217c, 0x8550a8e75d26021d1, 0x8550a8e75d6021d1,
0x150a8e75d26021e2, 0xfabdd5ed57d6ab2a6328134f, 0x2a4957d7c2b2481413, 0x173f5242abee95d32fa81438, 0x3229f55a555f1cc8360f, 0x3ea2a8557e6e5426a0234f, 0xa455096ebf5081180, 0x3206c3eb9996e83833,
0x150a8e75d6021d1, 0x8550aaf5d26021e2, 0x8550aaf5d6021e2, 0x190361fd5b993fe8334f, 0x7f40554d48708b3833, 0x150aaf5d260234f, 0x255155ed5429d97f281833, 0x212d6c96432aa8751874,
0x7d4550aa85ee5426a02833, 0x150aaf5d60217c, 0x98ea15505dc6a021d1, 0xe86e12ba52811e2, 0x2557babdaa8eeb2a50a8134f, 0x94950aaf8ddc6a0234f, 0x4950aaf8ddc6a0234f, 0x11aa155e8202438,
0x2a155e8202158, 0x8552af5caa60217c, 0x1b57cafd8ec2b65811d1, 0x1196a2dc26e5081141, 0x36a3af9aebee5081141, 0x33e3a97615935bd8111d1, 0x67df2bf6d5d575aea811f7, 0xcf8ebee75b3755b5bd811d1,
0x1f1d7dd766eab6e50811d1, 0x4e3a976ee135bd8134f, 0xa5e0d6d406d438, 0x2732de5d43babb25081281, 0x1f1d7dd766ebee5081141, 0x8552af5d2602141, 0x25166740d2d17c, 0x152af5caa6021d1,
0x17153eb7be7815e1, 0x277054bb771adef43604, 0x97cb23729f9baeb43a6d60f, 0x94af61775d5b0ef4774, 0x64fd97750bbaeadc9e6d774, 0x1041e4e805160, 0x42ecb65743aa384eaa577c3, 0x4752af5c32602281,
0x4752af5d2602281, 0xc811aa4b2135bb851774, 0x756ce12b837c3, 0x45a81d5097202833, 0x152af5d2602141, 0xf8e12be32811d1, 0x1b594ca43281, 0x4752af5c2ae0260f,
0x206953afea7fb76ffba5774, 0x476e92ad094ae68c4, 0x258952a9655ea1028dc, 0x10e534a5ec8691d, 0xe805b54f204920, 0x23801095ca2c926, 0x742ba52ceca9e6766d47945, 0x405766542159d9528deec974974,
0x450e9421d280597c, 0x237b6afb8e6cde5dce6dff43774, 0x4752af5cae0260f, 0x1089096a9481774, 0x214ac2c985, 0x21ebb32a10aceca946f77ad74987, 0x2b2b3baa159d959d57550d85413ad, 0x75557654ab2feb2135550ad413ad,
0x4752af5c360261b, 0x23e85d07a100987, 0x80ca69561286989, 0x4752af5d60260f, 0x8552af5c2ae0261b, 0xb8c551fddc2e328198a, 0xc83ee29bccabfc875b3, 0x127dd5ceb32b248198c,
0x8f52af5c2ae025b3, 0x152af5c2ae025b3, 0x8552af5c3602595, 0x942950654908161b, 0x152af5c3602595, 0x522aa5ab3ad0a815b3, 0x15cb57dd64bab3e1818e9, 0x152af5d602141,
0xb450ea95c4c595, 0xe8a12cce9b366aa8b160f, 0xf94a92a800598a, 0x5776432a55ff5768557f4160f, 0xaeec8654ab255768547a5c60f, 0x80b5016aa02d41751, 0x7450ecaa95d56cb369528e541198e, 0x1950a83a598f,
0xf94a928002d995, 0x4752af4f602430, 0xaeeca957dd5aae1d0a8e54160f, 0x8ea55e8202430, 0x422a4153b5d7f03595, 0x2e3157dc53b53752cca8160f, 0x323157dd64a1519e7dc18dc, 0xa957a7b38760f,
0x5c64b8ffd4a6a81861, 0x8c552ac955dce5008dc, 0x92e325fd64aaff250a81861, 0x2a55e8202044, 0x400000003a841b7b794d3141, 0x12aa5564aa281158, 0xad8e1a7a30317d, 0x7c7528ef23f03141,
0x3e3a95f2e93f031f7, 0x2192a8522811fe, 0x23a95f2e93f031f7, 0x1057a04430, 0xb96151dc2a6a023aa, 0x8f7b9be9b9afca4360f, 0x23a95f2e57f0360f, 0x21b1c29501861,
0x5a73e2ae8100b, 0xc93b2a49ec8dc, 0xe8032e80317b, 0x23a95f2ebf031f7, 0x23a9552ab293f0360f, 0x11d42aa9559f77f083254, 0x4750a8ee57f03254, 0x23954ef21f1aea813aa,
0x337b292aaa554eaaa5008c6, 0x4750a8eebf03254, 0x8dcb282a61775f08433aa, 0x46e5941533bafcc843824, 0x11bfb7ddaae7535f08438c6, 0xbfb7ddaaee1535f0438fd, 0x20b553ca9e5743469, 0x17507ed54bbf2a18162c,
0x2e4a87deb33a025c793, 0x108ebeea9559f77f08362c, 0x47528ee57f0334d, 0x47528ee1bf0833aa, 0x5e90aaed3db813ad, 0x47528eebf03141, 0x15b80931f7, 0x8ea51dd602141,
0x1f02d39fd7783254, 0x23dd832f7e30a8134d, 0xf8e1be328117d, 0x4e5f86aa3771857433aa, 0x202adaaa677433ad, 0x8ea51cf6023aa, 0x2e5ca55d5c7a813ad, 0x11d4a38202141]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked21 : checkPacket oracle packet21 state21.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state22 : {s : Snap // s = advance oracle packet21 state21.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet22 : List Nat := [
0xa95f2f213f083125, 0xa95f2e93f083125, 0xa95f2e93f03125, 0x1528ee93f03125, 0x5a73fa61a81158, 0x85d02154a854b4254, 0x56295546e6e154aaea8134d, 0x1b24aa4c840833aa,
0x82ac821047908c933ad, 0xa95f2ebf083180, 0xa6552a61737995fb50334d, 0xa95f2ebf03180, 0x106424ca8134d, 0x56295546f215fb5083254, 0x422aa6ecb2a6b281469, 0x22a85552ab275f083254,
0x22a85552ab275f03254, 0x5d5424ca81469, 0x7daeaee4ea835e1, 0x1157dc15373756dba8160f, 0x1157daeaef3e30a8162c, 0x24fda55424ca816ba, 0x21157dd2aaef2ad0a81824, 0x15cb75dd4b2a15fb50835f6,
0x1528eebf083254, 0x1528eebf03125, 0x2a51dd602125, 0xa4554964aad281180, 0x5422966ed642a950a81254, 0x22a85552aaf7a50a81254, 0x290a857d5e42b22a81413, 0x54a38202044,
0x251dd26082125, 0x4c079ad86181e2d81141, 0x6f453fd5cada9f9fcca81141, 0x152642f4254, 0x8a0b51564f4413, 0x118284b21d41c5551430, 0xc842b3a5abd93fa95515b3, 0x336ba159d55916e653e63ed5ee,
0x8cd9d5cabc9f9fcc83141, 0xabe9ceabab95795793c835f6, 0x741cab55aa1d653e4ed429, 0x33ab5557909fcc83141, 0x5c90aaa9d6d4a035f6, 0xabbc9c6aef50160f, 0x1083dd765463535f0aac8362c, 0x4fd64eb64c87824,
0x11255aaabdf9fcc83825, 0x80097401e80758c6, 0xc955576e4d2555416d55d0, 0x100720aae9cc83a6a83c3363, 0x4000000a459f2ebfacfaaacaeec96aa95344, 0x255aaabdf9fcc83363, 0xf86a3d7745d54aa875d0, 0x83dd4b957537d0aac835d4,
0x4ab555749fcc83141, 0xa87d6dbaaeaa8aaa132d83344, 0x179d3a8c10335d, 0x44a85eaaeaa132d83344, 0x45ae95aa1d64abe4ed363, 0x956aaaf213f08335d, 0x1577938d4c615015d4, 0x1d5b280c980025fb,
0x56c0b6ebb271a9eb9fbd835d4, 0x44956aaae93f0832a4, 0x3ea90aaaaaaa8aa6332d835d4, 0x956aaae93f083141, 0x1d6c9fe86a9929c52a4, 0x956aaae93f03141, 0x10ddc2aaa373b550a646d35d, 0x7540e826a99481d60f,
0x1bd51a7b35fb93981d62c, 0x4ab957909fc8716b, 0x24b855546e76aa132da8135d, 0xdea8d3d9afae9a5c6d62c, 0x56d5babaaaa9d5509945ed363, 0x9572af213f08316b, 0x9d46aaa942c3d35d, 0x9572af213f0316b,
0x9572ae93f03141, 0x119e5c1a2b16b, 0xa42e7eaa7b94bdae83363, 0x2a2554255ed8546b3df, 0xb8554f72a53f0a81363, 0x172a832a57b81391, 0x957ae93f03141, 0x9495adcbc820941363,
0x4970aaa66521281391, 0x4972b6dd21281391, 0x128ee93f03141, 0x1192ebaaabf3e535f03391, 0x46002a00253df, 0x1b0ba3b50649796b835af, 0x46795eaae57f083391, 0x191dc695eab6ba0255af,
0x17000018000015d4, 0x2795eaae57f083391, 0x190d594aac835e1, 0x418dd4aab2bb2a2aebafae8360f, 0x831ba9556575554635f55f08360f, 0x46795eaaebf083688, 0x8eba54aae94d5f1ae83825, 0x2795eaaebf083391,
0x46554aeeaaa8395165688, 0x479286ae57f083833, 0x4f286ae57f083833, 0x85b7432bbba75f038e9, 0x4f286aebf083391, 0x10e554aec96a77505d833, 0x4f286aebf03391, 0x25f8b2a10d5c2a6a02856,
0xf9401e2d818f3, 0x8995086ae57f083856, 0x11aa49faaa9d6ca63038fb, 0x899286ae57f083856, 0x101286ae57f08329c, 0x6c064aa079686856, 0x19286ae57f083385, 0x82beac8aa10d566a0269b,
0x1286ae57f08329c, 0x1286ae57f03247, 0x1f12a16554f7355f0329c, 0x2e04c96a77514a6370, 0x15036aba09f6e45916153385, 0x8995086ae1bf03370, 0x8995086aebf083385, 0x1065524fd5557675f036ee,
0x101286aebf083385, 0x45a8d516aa026ee, 0x15b0d439baee8baa6750815d0, 0xda86714dd755545555533aea818d4, 0x7656032632d4eea028fb, 0x19286ae1bf0838d4, 0x1286ae1bf0838d4, 0x2aea1adaa017556b838fd,
0x6d4351ab565755546397551ae8390f, 0xda86a314dd755546397551ae833d8, 0xda86714dd755546397551ae833d8, 0x56c30ea6e7eaaabbf555f0838fd, 0x102714dc2aaa39bf555f0833d8, 0x32750025a8028fd, 0x1286aebf083385, 0xda86714dd755545d533a9f813d8,
0x1286aebf03247, 0x233d7565ee1bf03370, 0x4678565ee1bf03370, 0x233d7565eebf03385, 0x4678565eebf03370, 0x855c70df9a5385, 0xa490a8a65905e5391, 0x2052485543aaaf9a53d8,
0x20c6ed59528332f230835d0, 0x418c9750a6f2f230835d0, 0x8cf0a8eebf03370, 0x40b954aa19d5ffd1afae833d8, 0x40b954aa9595b5fd1afae833d8, 0xb954aba15556caebaf9a53d8, 0x1b37c9b4b4cb2a025d0, 0x7d664a5b0da560f,
0x278565eebf033d8, 0x13b53b5b5d52b219378035d0, 0x3e7855de65735f035d0, 0x13ca785453fb97a8160f, 0x8702f614cb204825, 0xfa84a5b0da58d4, 0x4f0a8eebf08360f, 0x4f0a8eebf03370,
0x4f28eebf03370, 0x7dd4a130aae15969bcab756c6385, 0x27ea2ced8f55a53d8, 0x1010a8eebf03385, 0x2aa48555d72175f0329c, 0x98f5342b2100146e, 0x157025ed554d65371546b5d0, 0x1b524aa4cea8524bc1260f,
0x84d0ac9accb2a0246e, 0x179c05555410abbc3a280b5d0, 0xbce02aaaa08554de795f00b5d0, 0x2d9d5001ccb20460f, 0x4a046aa4855de7eee601b8d5, 0x4361507563b8e9, 0x12a830ac81f59fbaa9f563b8fb, 0xcea830ac824cb20460f,
0x10a8eebf0329c, 0x322d40546b385, 0x92a94aa9c1b3d8, 0x128eebf03141, 0x4970aabed4a013247, 0x9e7284cea7d5b3ea4b329c, 0x756c009f58e6370, 0x2a69cd0aaaaed564e47ab3e63d8,
0x20685435799b386660f, 0xa85eaaeaa3284a68fb, 0x8cd5086aeaa3284a68fb, 0x214785435799b12660f, 0x4b3a9a13eadac9c8d65dc58fb, 0x8f50bd55d546508090f, 0x119aa10d5d546508062c, 0x8790a86af3360260f,
0x190a86af336023d8, 0x564b3808d40be4d60f, 0xb99270219f26753ee660f, 0xb85d2cc9d84faa0ec9c58fb, 0xb967094ec27d5b32e9cca660f, 0x1027094ec27d5b32e9cca660f, 0x8790a86ae1b12660f, 0xb80aca95aa004138df,
0x190a86ae1b12615c, 0x2e175421d09f541d042a9, 0xb9675d50e84faa0ea4b360f, 0x98ea10fcc34a04128fb, 0x4c750e9fcff435db391865c22a4, 0x32150d5c360215c, 0x4e5f53aabfca032a4, 0x1002150d5d60229c,
0x20f42a1abad3e769913d8, 0x40d5d50d5d6022a9, 0xf9ba2caae86aeaa317423d8, 0xa87d1655743575bd17423d8, 0x15d50d5d62803d8, 0x54001fc8df26370, 0x1f340ca85eaaeaa32dc2344, 0x150e0656643575b592dc2344]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked22 : checkPacket oracle packet22 state22.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state23 : {s : Snap // s = advance oracle packet22 state22.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet23 : List Nat := [
0x805ac817224a0004, 0x10000015529e5326f, 0x1000c040840800012ab, 0x15b0ed6453b90bed5d4afabf65004, 0x52d01d4b4002d202ab, 0x895d50d5d602004, 0x15d50d5d602004, 0x2150d5d602004,
0x2151dd602004, 0xa754660e80215c, 0x410077640bd04176, 0x251dd602004, 0x81dd4cc854615782b7e34125, 0x421e5556aa8c21b3495c1141, 0x8990a86af30d4141, 0x40ee92150d41653176,
0x83dd52aac957d4a1d4865247, 0x1132150d5e602141, 0x32150d5e602141, 0xd83a54aba2d5a02247, 0x2150d5e602141, 0x418c7370aaaae5c6a02264, 0x5a155d081f1741ab729c, 0x8990a86a7b0d429c,
0x1132150d410d429c, 0x1132150d4f6022a4, 0x7dd4a35f025f4dac9756c2732a9, 0x15a89165667caa59538a532f2, 0x2be2839caf7fe5333e, 0x22642a1a8202264, 0x8f2baa1a820229c, 0x818f2150d410b52a4,
0x4a39b98c355bd2ea832a9, 0x11e42a1a820229c, 0x4dd937640bd062a4, 0x8a0b52654b42a9, 0x32150d4f602127, 0x9a516764039d062a4, 0x326091e9540a4a83128, 0x2ae78d554b2b3aa60bdcacbc74260,
0x239c1592f954b2a0226c, 0x642a1a8202127, 0x366964152a8c2d1f41260, 0x1b1dfde42ba15551ccb9fe74b4260, 0x13c2a1a8202040, 0x293c3af708eaa19507b247, 0x2ae68659bd50204b4260, 0x42a1a8202040,
0x4958a7fa2a81127, 0x855490aa8e950ce3b141, 0x42a38202040, 0x4a38202004, 0x361a8d543a85a1b3c3040, 0x895375cd5f09aa9cb6044, 0x26aeb972eeabad7b550a876141, 0x408d43686ae1553783141,
0x87cdd9005247, 0x1f0f52a0ccfd85616260, 0x45ab8eb2555b5a8d567f66264, 0x839b50f4aaa0ccdaa9cd216260, 0x831a9faaaaa087ed65561626c, 0x1096a6800329c, 0x41cda87baaaaa0aeb5555662a4, 0x20e5d5434aaaa80be62f2,
0x8d43686ae157783141, 0x2042595d4ea8d450ac13260, 0x52a0cac975272c2a4, 0x118aad55d594adeabca9bbbcc6762f2, 0x8d43686ae575583141, 0x3e002a02260, 0x151640275832f2, 0x543686ae57783141,
0x86ab768433e, 0xa86d0d56e02141, 0x8298f0d76ee7ed26264, 0x204a63c35d2aaa526344, 0x3605525d2c8ed06370, 0x86d0d56e02141, 0x2a795554f728476264, 0x13f555554f9096264,
0x646bd55005344, 0x81a8f0d5c36082040, 0x43aa816aa947045d3d8, 0xa8d2ace139504429, 0x41ca9aa83faaaaa0ccdaaa5216431, 0x214a814360246e, 0xe96aa042ca0824dd, 0x27caa955216d06571,
0xa8768ad007577, 0xa8f0d5c36082040, 0xa8f0d4f6082040, 0x13564150a6646afa494326c, 0x236aea53215902413429, 0xa541d252e2c431, 0x56724357fd5852a4, 0x151e1a82082040,
0x151e1a8202040, 0x11e1a8202040, 0x44abbe9753235f09aa9cb6044, 0xd86b272e2ceaae85b06141, 0xb821e339383264, 0x44d8cad0d5c2ae082044, 0x1072aefa5590ac921758413141, 0x272e0e9554190ba9c3662a4,
0xd8cad0d5c2ae082044, 0x17b8355005141, 0x4716420f086d434dd, 0x8cad0d5c2ae082044, 0x5c101bcbad6657a, 0x1b7074aaa0caeba9c3662a4, 0x2a693aaa90d4190c8258b, 0x1d1e4a80035af,
0x271dc61595d31c832ab26fd5bdb35b3, 0x8ed0d5c2ae082044, 0x6dfe59007264, 0x109cb42c36022a4, 0x1b0d6664b6e550b43260257a, 0x2066c57486ae1b948257a, 0x8395d2dbceaaaa8332ae0823d8, 0x20e55ddffaaaaa0ccabca7c33d8,
0x11b812e3390658b, 0x19b030d5c2ae0823d8, 0xadfe59007431, 0x1030d5c2ae082044, 0x1030d4eae082044, 0x8ed0d5cae0823d8, 0xa92aaa28521a8210257a, 0x24aaaa821486a5d5d0257a,
0x1030d5cae0823d8, 0x14a83ca2c4dd, 0x4007556eac9357a, 0x419845794876fbb77f6658b, 0x36e5bf4a9d543ab25fb3fc5b3, 0xdac90d56e0825b3, 0xabbbfd2a755b7ddbbfb3fc5cf, 0x26ae81486a0e9e55d0,
0x1b030d56e0825b3, 0x3a2bc3550eab522c57a, 0x26a8cb486a0e9e558b, 0x236d8def3b2aaa1b59ef855cf, 0x1030d56e082044, 0x1030d56e02044, 0x1181e13584e633e, 0x5c1d2c813912733d8,
0x1196785c26b08157a, 0x237548675555a372847658b, 0x82baa57643faa735548d435b3, 0x118ed0d4f6025b3, 0x95c1592c81390965cf, 0x8ed0d4f6023d8, 0x1030d4f6023d8, 0x12c96aa065b3,
0x232c17410815cf, 0x46ea9095554d6372847658b, 0x6de1e590075d0, 0x17b541681a8025e4, 0x46061a8202152, 0x25707755547b3597833a9, 0x2061a8202044, 0x400007a8d5950205152,
0x964b9f24133a9, 0x17bc17410813d8, 0x1029f55e6023f1, 0x2050d4f6023f1, 0x10d4f260258b, 0x10d4f6023f1, 0xb54010caa9f20258b, 0x4a05dd280f4005ee,
0x2016041e4080c0b2fc, 0x170000800000260f, 0x2050d5e602178, 0x40a1a8202178, 0x10d5e6022fc, 0x21a8202040, 0x47db41684044, 0x47db56e02178,
0x10dceef6dd98cb1b2fc, 0xda9e11d6a6023a9, 0xa9e11d6a6023a9, 0x138ae7353c33f1, 0x54970ea52a6a1812fc, 0xa9e11d6e022fc, 0x11820a5543c1b3a9, 0x29973daccea500b410,
0x5c17708a6e1550946b58b, 0x10611d6a60258b, 0x46db566a025b4, 0x2334f2a9379953185495624, 0x19b705dc2b2990a9a7c9562c, 0x2334fa9379953185495624, 0x8c7d08ee15734462c, 0x4669f526f32a630a81624,
0x118fa11dc2ae0262c, 0x8fa11d46ae02688, 0x80000e14341281694, 0x8fa11ceae0262c, 0x10611ceae0262c, 0x46e0e87526f2b250a81688, 0x118fa11dcae02688, 0x230611dcae02688,
0x10611d4ee02694, 0x24cb9d6521dd483697, 0x10611d6e022fc, 0xa8f1d6a60258b, 0x2702cea18162c, 0xa8f1d6e02178, 0x81db56a602410, 0x8c3e8ffaa60258b,
0xa8e556752945729e, 0x23031d6a60258b, 0x1031d6a602410, 0x23031dc2ae0229e, 0x466a8f526f2ee61a8158b, 0x23031dcae0229e, 0x1031d4ee02127, 0x4351ea43a61a8158b,
0x1031d6e02127, 0x8d4f0db5e602178, 0x151643638329e, 0x4c2e055ef26e372ea812fc, 0x202c55cb5e5410, 0x10412ca820594eb58b, 0x11830db5e602178, 0x232c2f79377d5ea8158b]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked23 : checkPacket oracle packet23 state23.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state24 : {s : Snap // s = advance oracle packet23 state23.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet24 : List Nat := [
0x230fb6fb26e372ea8158b, 0x1181db5e602178, 0x8cb96d85c6b08158b, 0x466b87526e372ea812fc, 0x1b0c2a928408358b, 0x11c612a96815b4, 0x152a5f425d54a55c2c58b, 0x1b0c2a9280361c,
0x4ae2ae57c73624, 0x8a01595040d53688, 0x405249545a8f5694, 0x8b51aa2d5400697, 0x40524855c3b8b5569b, 0x42e03a892553666b1, 0x1b7f7aaaeabfe9aae8d75c2c69b, 0x8009545a8f536b1,
0x2b6f54aaea87d55372a16ed6c6, 0x15025559550faaa4e12aaed6c7, 0x404aa71ddabd577572a4d760, 0x152a5f75615b378369b, 0x8d478ef37836c6, 0x469d73c2e35bba8157a, 0x11818ef37832fc, 0x204957b95591befb9fd20ab6c6,
0x23031de602178, 0x11b94aa1b803c2fc, 0x4dd96d8432b0816c6, 0x940c2773b53704d56c7, 0x252e43aae1709b975495760, 0x153d757b273783789, 0x153d74779bc7c366, 0x11acaa4c800b78c,
0x2a7ae8ef3783366, 0x2e6e9ef26195ea816c6, 0x25526f6dca6e372ea816c6, 0x541e8e1f378369b, 0x943eea941c75760, 0x252d2170bea9b9755455789, 0x20195472ac80279b, 0x17a49480e9d0425c,
0x2157dd420a855f65656756ab75517a8, 0x2ab6ea14ca855f65656756ab75517a8, 0x42f74a597674005ee, 0x8552ec9d9afa5f677756a0aed7ac, 0x541e8f2737837a8, 0x405249545e9c13717ac, 0x8790a95552a09c2007ad, 0x101716556aace169bdc7ac,
0x1017072556aace16cdc7ac, 0x12a9afaba5d93594b8517c3, 0x541e8ef3783366, 0x5478ef3783366, 0x56f73b99b9979d75caa8169b, 0x25346b6eff2764a836c6, 0x4a5b8c2e173f372ea817a8, 0x94b053750664e67c3,
0x4ae29de8a6e6172ea817a8, 0x19df0117c3, 0x25147a128380831, 0x20802a50051833, 0x6499559556fcaa87c15915cd, 0x25ee8ef3783875, 0x65f231f820a8188f, 0x818ef3783366,
0x46bfbd141a2b875, 0x4a582eb9d6dce6896, 0x25524e2ceb9d6dc6b8b6, 0xb9532f7aa0cebb856de2b8c5, 0x4a07eb9d6dce6896, 0x95c54cb4df5ab6e9f68d5, 0x1031de602178, 0x3e72a3043366,
0xa8f1c17838c5, 0x232c146a350818d6, 0x6d4e29f9ca8d75a55e1, 0x175b2cbaed8a63b0da58d8, 0x4a55575b3bf39fbaa8f555258df, 0x2371ef45379b51acaa818df, 0x75aa1dd3908d4e6eeda58f4, 0x261541c29038f5,
0x75aa13bf908d4e6eeda58f4, 0x171cff7d27b7838f4, 0x9843e8e7b7838fb, 0x157970d76c537d573e838d8, 0x461f7d27b7838d8, 0x8c3e8e7b7838d8, 0x4e955d53b6c9fbaab5da58fb, 0x1157f5b65d4b8369a,
0x127f7d25d4b8369a, 0x1187d1c178369a, 0x3e1f7369f5a58d8, 0x230012841a50b8df, 0x21371aabf6a553550f3791, 0x100000192a81d287, 0x235552080820f5548e532a5, 0x23031c17832a5,
0x4a59dace1f3ea8169a, 0x4a2a541993951aea81791, 0x4ae2a5419d533a84e67db, 0x19d714ef5410ad9f55258fd, 0x25714ef5415aabd665cd, 0x4ae29dea82b557835cd, 0x95c54aaaa965554108169a, 0xcd84a5b0da58fd,
0x9691c17835cd, 0x43efa417835e1, 0x87d1c178303e, 0x1031c178303e, 0x2536414cee8003124, 0x8016094dbc8a955d95775dbd797a947d7124, 0xd80076a81d268, 0x400005f14c2eabb2aeeba77375aa947d2d124,
0x466dcaa82b552c84124, 0x460638202124, 0x4997bd141a2b287, 0x12ba654ce29bea556dd22b2a5, 0x124aa9571aad81548e531b, 0x2063820203e, 0x130def7e7cde0a81124, 0x271f499919d7540cd127,
0x271f4379371af544d127, 0x138e0a34b4178, 0x4e3e9326e372ea81127, 0x8770519d426acd2a5, 0x1319ebee85c21972ea8131b, 0x1298fdf7755c2e372ea8131b, 0x4a639de8a6e92ea81127, 0xa5ef25246e150812a5,
0x52f731642e372ea812a5, 0x87725c2e370aea8131b, 0x2131ee8e1f37833e1, 0x46ee8ef3783410, 0x94c7484a6e90aea8131b, 0x261d8e64ab5bba81158a, 0x1d7096ea9ba8115cd, 0x2531efe554a6e92ea8131b,
0x8d48ef378331b, 0x45da86f26e370dba81410, 0x45817b7dd6a80b5e1, 0x45adae7cdc6e0a81410, 0xc831d5e1, 0xa8cb7aba5948556546b624, 0x5616654dd1d3250014b, 0xc80e8ef32d83698,
0x41dfd4738a6e928e3b69a, 0x84e8ef3783410, 0x1028ef378331b, 0x9a17d3c982c410, 0x1b6ca86f26e370cca81410, 0x11b94aa1bc803624, 0x2731cef7e7cdd20a81124, 0x2724ef7ce6e92ea81410,
0x476d3c293aa9ba81690, 0xd9aca505281698, 0x276d3b950b8f28169a, 0x4e639de84a6f0aea81690, 0x109db4ef42fe695a9ba8169b, 0x4ee4e350b80f36a0, 0x4e639de84a6f2ea81438, 0x3ba3bcfedc7c690,
0x774779fcc83690, 0x449e42ef26eefa0a8169b, 0xee8ef37833e1, 0x24aae43a4c9d81690, 0x24cfa83290aea813a4, 0x4e639cfa83292ea813a4, 0x148ef37833a4, 0x8ef378331b,
0x986f7a2800b3a4, 0x11c1684044, 0xa8d552ac9d656dc64fc3e1, 0x83df482023e1, 0x107a38202366, 0x44a8a77ab6799f1aea813e1, 0x1df4820214b, 0x297ba54199b51aea813e1,
0xa8a77aba599f1aea81516, 0x3a3820214b, 0x4c93ea95ea181366, 0x2a2a6554a6f3a630a811e2, 0x291dd6021e2, 0x52382021e2, 0x150f7e554a7fa50a81152, 0xaa8a0aac80b3e1,
0x238202004, 0x3aa5cd8527db8303e, 0x6ce0acf2ab29083044, 0x541d8527db8303e, 0x2a1ccae42f234b8314b, 0x5cd5904a1ed900152, 0x9ab2b65e84f6c8941e2, 0xc8ab2b634cae8654ed90031b,
0xa9cf772baafebb26e7730031b, 0xa56e308666665ba7ee366, 0x13429480eafad0aaeb3e1, 0x2a5cae42f234b8314b, 0x1b0a40963f1, 0x754e950de642d01516, 0x541ad2f378303e, 0x98039529a514b,
0xb8439d155642d01516, 0x421ce9d20caca850c58a, 0xbd4a2aa803595, 0x21ccae420eeb835d4, 0x100003ac82772ba12ab8025dc, 0x9635b26d403612, 0xacf94f2ae14da9b674d45dc, 0x435904a0fd04632,
0xacf836aaa7dacdca8cd53e5, 0x159f18208c2195900690, 0x33e0dca9d20eeb833e5, 0x4e0dca9d20eeb8331b, 0x36b950aa90e8053e5, 0x9bafbaf8f75774e282e5dc, 0x13bf06e5755fd575646afa6fe366, 0x25cae420eeb8331b,
0x43d55d53d7550ad5ddec0e366, 0x159f07d54fb530cac8753e1, 0x2a707d430dacdca8ec353e1, 0x41ad2f378303e, 0x55556ce50646ad08b531b, 0x9c3904d20fc9b83366, 0x9c32d2f3f083366, 0x5a1a992a8033e1]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked24 : checkPacket oracle packet24 state24.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state25 : {s : Snap // s = advance oracle packet24 state24.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet25 : List Nat := [
0x654150aa667540b2155d4, 0x149637553f554a96dcd6536a, 0x4b04d20fc9b83281, 0x4352f3f083281, 0x6556ce54c954b0861531b, 0x107d2ac1486366, 0x1309fa48055dc, 0x32be72a64aa954a98615690,
0x159b52f5fcd3e2a987369b, 0x466080e55a6e7fa1c6a0, 0x1555f2f764aa1154c1fe6bd, 0x159f2f5fcd3e2a9b8369b, 0x157d52f7554aa154c3de6a0, 0x128715542c0ac6ee, 0x1bf33952aa5548ed4cfa53716, 0x2a72f5fcd3e2a9b8369b,
0x159b52f5fcd25cb86775, 0x159b52f5fcd26b9a86791, 0x2a352f5fcd26b9a86791, 0x94c1bd0550d8e5798, 0xacf9eef764ab21abb80e864, 0x14a9ba8eae3c21d900865, 0x4bf72a140121918a6, 0x195b06f4a6979eca86865,
0x67c353e13783865, 0x9c353e1378369b, 0x2a352f5fcd259bb8736a0, 0x9c352f378369b, 0x9baf9d42999d54a8dd4dda5690, 0x1375f39521d6a8675a56a0, 0x32ab672a66754b0865865, 0x376a5e94d20eeb838b6,
0x6425e9d20caca850c58a, 0x84ab2154c954b09c138c5, 0x10f720a5c101086158d5, 0x20320a954cf26352d74eb21538d5, 0x4aa5e94d20eeb838b6, 0x277a658fcd25cbb836a0, 0x37e72e94d20eeb83690, 0x32ab65a667541a191865,
0x37e5e94d20eeb83690, 0x3212f4e906575cf458a, 0x929155542108f951c16a0, 0x4352f378303e, 0xacef3783281, 0x107d4b8414b8358a, 0x159b5f1de86427729ba543690, 0x159ff1de864277509ba543690,
0xef97a19d554a86745e69b, 0x9ab2b7e3b950c8e1d900716, 0x1595bf1dca86754e1d900716, 0x2b3fa2e74b959008b6, 0x2b3e0dca86754e195900716, 0x1b5e82554b4f5048d5, 0x9860dd24e28e1538d6, 0x1d5b75077564270cac82e8d6,
0x7cb906f3783716, 0xa4ed6f4bd55508058d6, 0x276b65eeaaa854b0868e2, 0x15e82554b4f50c138f4, 0x238c7550058f5, 0x9df97baaaa156faeb838fd, 0xacfe87f7555755439080e6bd, 0x1595b2f7555755439080e6bd,
0x7cb16f37836bd, 0x4b16f37833bd, 0x1b181fa2836a0, 0x36a26433aa5d16c0e6bd, 0x159fd0d33b21ca8ec6716, 0x159f3e433b21ca8ec35716, 0x83d642a1ca9561538b6, 0xef9f219d550ebca8ec0e716,
0x80af378303e, 0x1014178303e, 0x20009bf2f75642a2baeb8314c, 0x1595bd7eeac84e9504281, 0x1595b2f7567554b59003bd, 0x4af5904a1ed900716, 0x20001f97bab3aaa2baeb8314c, 0xf97bab3aaa29dc5e14c,
0x14acaa5210cbfccc9df6c353bd, 0x56b20941283590069b, 0xacff9219d553f91a8ce40e3bd, 0x3e1dee42a625c5e14c, 0x7de106432ae13980c13bd, 0x20564137d5d7b79b5375d950823e3bd, 0x564f4bd7b71a9baecf8c5e3bd, 0xacaa54a0956959006bd,
0x258fedf6a155d018b6, 0x401f2b6c8b38fd, 0x2b2b615e87656d900900, 0xcf97a14a9bed75c5e3bd, 0x9d9e97a171a9dacaada8c5e6bd, 0x4e955079a174d415f, 0x45d54a957d72ae14ace8215f, 0xeadfb7d72ae14ace8215f,
0xf97a14a9bed75c5e15f, 0x1f2f429537d85c5e044, 0xac9e97af6e93acc9e8615f, 0xacf97af6e3533a87df42515f, 0x11b80b5990531b, 0x1f2f429537adc5e044, 0xa52a4942100292b15f, 0xa564f466184f6c872b36a,
0x835904a0956d9003bd, 0x3e1c29537adc5e044, 0x7c3852a6f5b83044, 0x4efdd6e80514c, 0x1b0ba07540a8136a, 0x525fdb3b836bd, 0x42eac8542bb3b83775, 0x3e0f4afdb386865,
0x7c392a6f5b83044, 0x7c392ef5b83044, 0x556647e903e8b6, 0x15594a565654d4353b55507900, 0x564f4392eb53d83904, 0x4f59502ba149d400905, 0x67c392eb53d982904, 0x81590674210ddff37695906,
0x92055266c2c909, 0xe9b248566555212aaea8790c, 0xc9e8725d6a0982904, 0xaca815d5504d42a02e905, 0xcf8725d6a0982904, 0x9fe1c975a9ed5ec140f, 0x20ce84a9db5555c6590d, 0xc9e8725d6a08340f,
0xcf8725d6a08340f, 0x9205515556c6904, 0x193d2f555552b5754a98290d, 0xcf8725de0982905, 0x193d2f555552b5754a8390c, 0xcf8725de08340f, 0x4ecdf3abaab21d9abc8ecb360905, 0x10677299d50a86a1505cb2e90c,
0x17061e950790d, 0x1d0e54199554b6e6410090f, 0x6cf43a8a6aa75ba982905, 0x1b240aa4c8390c, 0x1b243aab21eabc964b2590f, 0xd9e87514d54e0a83905, 0x8a76a0575555525357095b6090f, 0x2b2bf0cc95cf60911,
0x1b5b2f555552721791ba98290f, 0x1780a42950a85914, 0x1b5b2f555552721794a98290f, 0x1bf2c2babdbacfda8178f, 0xf8725d6a08378f, 0x9e8725de083905, 0x22aaa80b90f, 0x20756fda96805916,
0x1b5b1e0bf9f95556c6922, 0x8b50216aa682923, 0x4fb5b2fc855552790d6c0e92b, 0xf8725de083044, 0xc9bb8d3aab21ea97cdec3b40f, 0x42ca85950628f5578f, 0x7c385a6f5b8340f, 0x193d2f555557ea151f81905,
0xcad972aab2f7f7784602d, 0x253cdd5554e353b5505c66d1, 0x33e5e85ef3ab83905, 0x327a5eaacad439b83906, 0x33e5e85eb55b8302d, 0x1072a05654b52bd4dec66d1, 0x33e5e85ef5b8302d, 0xf8472b77e0816d1,
0x1f0e13542081905, 0x7c385ef5b8302d, 0x1397a10f630040f, 0x64f4b9555556ebabd556c65906, 0x67cb55555556ebaabd56c65906, 0x2500005a4b0ceb922, 0x20022d5bef2ab36ab367b2af9396fbe122, 0x1d141d4760620,
0x80680a7b80754ecca9d965554dc35555d52a5aa52e580, 0x67cbd0b4eca083580, 0x14954f6618, 0xcf870b4eca083580, 0x116ad2caa8d5665466ae955396baabe02b, 0x40ca815d550d416917df, 0x33e1c2fb9774c83802, 0xcad9eaaab2b5b797aa833da,
0x33e1c2fbf74c833da, 0x19f2d5555640caa9556c35802, 0x83205531d56c6803, 0x41cad9eab32b5b7576aa838e0, 0xd9ddd4e0004906, 0x421ac83b20b658592b, 0xcad9eaaab2b5b7b6aa838e0, 0x459e972aab26a9b35b096c6191935,
0x479058eab6a6e93b, 0x2ee0e41282da87254ceb940, 0x67c385f654c83014, 0x3761ce84b74856473da, 0x21000003a9c9513ff, 0x8059201f24ac32b2, 0x459080ca855904a5a96404803, 0x33a78c00b550028e0,
0x100ea4eaccb8c5aaaaaaacc83af20ed803, 0x33e5e84eab721ba83803, 0x8b502baaaaa75f35f51c68e0, 0x4c079dca87eec342aa536642350, 0x8395b2e542755b5316ec610f, 0x1072b65e85f6506c610f, 0x1b3c4caaacaca29416350, 0x1735656cbd09ea99001e2,
0xc82195b2d55554357b572ac62b5de, 0x2a601c9082857f65fb2b7d0a9fb929, 0x2e01dc230acbc94ebab2bb57b9ddf7d0bfb178, 0x5c0cad96aaaab2b5b3515d6c65178, 0x5c0cad96aaaab2b5b3515d6c6178, 0x8195b2e542755b325d6c6178, 0x64097709d542461e2, 0x32b65e85f6506c610f,
0x107a94ae8f536d43178, 0x9e742e8f14ea6ab33d, 0x656cbd0beca08310f, 0x216f4bd559380416178, 0x1317e5cacc8373dd4133d, 0xa4207eaa57d23790aed5de, 0x108393d2d64279b3515d5a55de, 0x40ac825084b6a8e92b5e7]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked25 : checkPacket oracle packet25 state25.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state26 : {s : Snap // s = advance oracle packet25 state25.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet26 : List Nat := [
0x150b27a0d5564b3bac8e12b5e7, 0x8393d2d64279b3515d5a55de, 0x326e94aaaaaaab86a76aa015e7, 0x1597b2aaaaca5574b5d5d5505ee35130, 0x20e7cbd0beca083130, 0x1731e0c82c500178, 0x67cbd0beca08310f, 0xcf870beca083014,
0x56cb296aaaaaaa1aafc8dd6c610f, 0x400e005d2acbea947615130, 0x2a7e61ac825ddbdd55534feb1178, 0x1073e5e84caab26ba8310f, 0x8010ac89096e42140, 0x205763750ac86758e5178, 0x4dc48259501f6d413253, 0xdd8ebb1ba84f9f5e831580,
0x6c79f51d5555640caec696178, 0x26e067c69559f52aaaac837aad551253, 0x6ed4c61597df2ee86aaaa24a6580, 0x5c0cada8ef50aaaaac82ebab63551253, 0x40cada8fa350aace82ebaad551253, 0x33e5e85ef3d8310f, 0x67c385ef3d8310f, 0x19f2d5555640caa9556c6178,
0x8bf2d55423959d70857425253, 0x67cbd0bde083178, 0x116b63d6435936d43253, 0xcf870bde083014, 0x5c5ac98c33a30ac8cbeeb729610f, 0xabec0005d173, 0x1036b65e84cb230dd6c610f, 0x15f096dd8d6edd46178,
0xad97a17dce9eec6253, 0x43aa95521725482289, 0x15b2f42fb9d3d83253, 0xdadb8baab275f5d91c16289, 0xdadb8baab275f5d91c6289, 0x40dad97aaaaa71bdaab6c6289, 0x116b65e85f6f6a0833da, 0x9f62552b5b0caa96c640f,
0x4f57121d4246580, 0x2e3acc8aaaa0d554264258f, 0xbb97566459506aaa1320ce58f, 0x85a50b4a1ed0459f, 0x86ee46eab63096aaaaabaabefaff361558f, 0xe8000095516a6b5de, 0x800954005a8f535e7, 0x1bb909baac98c27aaaaad9aa9743e3750b5f4,
0x6ee46eab26316aaaaab66abefaf7f2150b5e7, 0x36696400075516a6b5f4, 0xca66425551dfeb84f56aa9552aea955c0, 0x425909baac98c27aead9aa9742b637345c0, 0xb86756ebfae12d5555575541d55b4bce139, 0xeaddc8ed6c6190d65557554ba15b4fe139, 0xac15449bbc6aa0d554154656f, 0x4e955692a2d54a0e82598,
0x1039506955574295d551d7554a0b85598, 0x1bb16d6d470d65556cd57df5fc35139, 0x4fb5b2f42755b715d6c6139, 0x2b65e85f653d83139, 0x200f52931409534695253, 0x40084aa7684ac8075353, 0x86a1ba95509b9de66541aaadbabf9697235b, 0x1593b5bbeabcbd555b752e872b353,
0xae541995951edd0035b, 0x4fb3d2da755b716ec35353, 0x4fb3d2f42755b2eec6350, 0x3aa6fa93b593184b08cd55daaaea1bce353, 0x6e4a3b5b0dd555b7576aab80353, 0x4d90d255541ce35b, 0x112b65e85f6fe083353, 0x2e9929774aa2d552482147,
0x2b65e85f6fe083147, 0x56c385f6fe083147, 0x19d91b8da6aacaaaec8db0fbb26f, 0xad870beca083139, 0x84dced26ebed0214a9a34fe147, 0x113e5e85f61506c6147, 0x113e5e85f6506c6147, 0x8175f587426a19b2eeec1178,
0x11b8b599005253, 0x22ab987d516a16c126f, 0x7cbd0beca083147, 0xf870beca083139, 0x13ce54856471ea5d642147, 0x640b529c12178, 0x9f7e5e84f320d6c6147, 0x1906b600041e2,
0x37e5e84f320d6c610f, 0xdb467282d7f4dbab5147, 0x5d4a592eeccc8b5595055754ba026f, 0xace96665567666543aaca82ababb3a026f, 0x4e09555401a8284ab21d43289, 0x800a5405a80f512c3, 0x9c0ee96974d5c3238555656533aaffa0289, 0x41bab377332ba6ae191e5555565652abaaef3a01ed,
0x40000f06864b332ba6ae191d655556564e6aa1779d751ed, 0x17b928dd7d41565555675d76eeeb5147, 0x4e50365676cb31ed, 0x10abe5e85eb53d83147, 0x10abe5e85ef3d83147, 0x113e5e85ef3d83147, 0x9cc610b1ca955ce5326f, 0x3ad0caebee574f5d081fe289,
0x15d35ae87b0753a98c2e4e2c3, 0x426b09de9b46ba7aeda98c2e4e289, 0x227cbd0bde083147, 0x40d8284e15979928326f, 0x200581bf2f5564e11ca574526f, 0x2000b2ca00acec980289, 0x2ae06d6d53ed3aab8ed676dc5289, 0x40da8084e1df92832c3,
0x7cbd0bde08302d, 0xf870bde083014, 0x36a03a6fd797568302d, 0x2a042aaab7d93f358310f, 0x1b5b2f5554d2fa55683139, 0x364842aa6fd7f5683147, 0x14abc4c26f, 0x6c90f7935b6941289,
0x1bf5877d33726a3941289, 0x2948554df2192e832c3, 0x6fcbd3eca083139, 0x1950baaaa697d7f5683147, 0x3aaae9777370a866c6289, 0x32a0575554d2fa55683147, 0x7cbd3eca083139, 0xdad873eca08302d,
0x1b3783aa6fd7f568310f, 0xaa84a535525147, 0xa67fd55de525543ac33d, 0x11a67fd554d2fb214a941350, 0xdf873eca08302d, 0xca81d55506b360110f, 0x195027eaaa6fd7f568310f, 0xe814b82376d83350,
0x103a084aa0025353, 0x87550217268235b, 0x654b731a8ba672aa83365, 0xad873eca08310f, 0x137ca754dfafe083365, 0x14cffaabbca14aa84133d, 0x2171cffaab823d3d941367, 0xf873eca08302d,
0x44dccabbc03a55110f, 0x6c14caaa953a0e6139, 0xab4ab2aaaa697bdb054eb1139, 0x1055640aac9eb20791365, 0x56cb9555534bdeda8ed44d139, 0x2b65ca9ef3d83139, 0x2b65e9ef3d83139, 0xad972aaaa697bd51cd65365,
0x56cbd3de083139, 0xa93f6b0806365, 0x10005bafdbffd33216d83367, 0x36b64ffa6642383367, 0x81d0255680a53b2, 0x32a3d9daaaf842b20e53da, 0x40e8f6554803e3e3, 0xad873de083139,
0x800a8f68e91367, 0x8325249c29023da, 0x2bee12ca9ef3d833e3, 0x429212a9e1496540f, 0x6fcb953de0833e3, 0x6fcbd3de0833e3, 0x9fba52acaca976f553fad7410, 0x7cbd3de0833e3,
0xe83957b0025438, 0xf873de083014, 0xaaaa8d2b6a0102d, 0xda8950c8b276083044, 0xdad9732aaaa35fbb5683139, 0xcad9732aaaa35f93b05a53e3, 0x555546339b504d56f, 0xad9732aaaa35fbb5683139,
0x45ad87a590f4003e3, 0x1b5b0e55ec359b35a5580, 0xdad9776f559b35a5580, 0xc8eeba61caa9d86b21b50758c, 0x36e00495158f, 0x1b5930e674359bd3db8058c, 0x36b65cebd55e083580, 0xcad87baab21d9dab5a558c,
0x32aea7eaaaa8766108e5598, 0x2075c5755d59500a559f, 0x195b06d56555543d751a559f, 0x40e8f6550017e5b9, 0xcad9732aaaa354dab5a55c0, 0xa855b2edd5554fb708f15c1, 0x855b2edd5554fb708f15c1, 0xcad9726eaaaa7ba9cfeb15c3,
0x2b65cebd55e083139, 0x400009b5bf054dd5555493b568413580, 0x150277a9b5b9d51255c0, 0xcaac85503a55c3, 0x32b64d9d86a3d51255c0, 0x2a0675555463bb50e65de, 0x2064150a42357d0ddfc15126c, 0x56c1ebd556a0835e6,
0x56c1ebd55e083139, 0x3e16d546e75b5125580, 0x6d6cb937555529fc9dab5a55e6, 0x4edc5bb71a14855e7, 0x5556cb93755929fab9ab7e5e8, 0x56cb937555529fc9daa55a55e6, 0x2a040262865e8, 0xad9726eaaaa5339dab5a559f,
0x56c1e86af05a559f, 0x15b16aaabf29f3865c0, 0xad83d0d5e083139, 0x2b63deab6505a559f, 0xdad9faaaaab27b3b05a53e3, 0x2b63deaaf05a53e3, 0x2b615d55557d7eed477beb158c, 0x1000006a92b564d3b3d8359f,
0x4000007aaaa8555f005c1, 0x3a6325665efa055de, 0x56c7bd55e083139, 0x37e095d5554a635d54a8326c, 0x103b60d855554a607fe3e3, 0xcad8376eaaaa53fbb54853e3, 0xcad825b04d6caa013e3, 0x81d02a154812558c]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked26 : checkPacket oracle packet26 state26.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state27 : {s : Snap // s = advance oracle packet26 state26.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet27 : List Nat := [
0xcad976eab25fdb548255e6, 0x195b1b7555555fa108e5598, 0xad8f0d5e083139, 0xbaaa9c65550a53e3, 0x1b503eeaaa77d2ab5a5598, 0x21d56d72d590d64005c0, 0x1b5b0d2aaaa37b57351da55de, 0x1123a8d5075e6,
0x1b5b0d2aaaa37bb351da55de, 0x19759380655f2, 0x36b615d554ee0ab5a5598, 0x2b63e4f36505a55de, 0x2b63e4f2f05a5598, 0x56c7c9e5e08356f, 0xd810eb644c83598, 0x1b0d69b9ddf9555a55de,
0x6fc36b4dc4c83598, 0x36b63ecb25b05a55de, 0x2eab3ea375b1a55f2, 0xa9abeeab3ea3bb05a55f2, 0x6fc36b9cdcde0831fe, 0x13ca0ba954f0be5a5598, 0x74c36bdcc1655f4, 0x36b61b5f25b05a55f2,
0x1b5b1ef9bbb05a5044, 0x1b5b1ef92d9eda53db, 0x10abf634bab921037e5de, 0x36b63df25b05a5044, 0x15b1f659bbb05a53b2, 0x1975780653db, 0x15b1ef9bbb05a53b2, 0x8b5b6bb5ee6332cd655f2,
0x2e156cf6f7cec9bfa535b, 0x2b63ecb25b05a535b, 0x2b63df25b05a5044, 0x17975820a8135b, 0x1f5a657dd2135253b2, 0x2b63df2f05a5044, 0x5413fb4c5d5f2, 0x13d2d74abda877daeaa1dacd5f7,
0x6d6c34aa9baa876d5b6bf3a05ff, 0xdad8575537edda8ed665ff, 0x13dd7c3d537559fbb0b5d56751623, 0x15b0dab269d9ecb659f, 0x1bb480391628, 0xb80eb5346e52cbb3a0a6633, 0x11329254a10800113b, 0x9f7e7d09babbfd9ceab5d5635623,
0x36b61b5f25b3d8359f, 0x6c4ac98395599585bf2ad915c0, 0xd800c977c60851623, 0x9eeab65aa9baa9bece7b59fdb515c0, 0x27d9fea6eab2a55b6cd551638, 0x1b00e047663f, 0x9f6b60fa9baa9bece7b59fdb515c0, 0x9f6b63df25b3d8313b,
0x36b63df25b3d8313b, 0x6d6c7be4b608313b, 0xe814b8296d8328e, 0x56c7be4b608313b, 0x56c36be5e0831fe, 0x1bfb2654533c9756b1124, 0x56c7be5e083044, 0x5460212803124,
0xe986d09424c8313b, 0x15b0b6b33aa75b3b8313b, 0xad8f1de083044, 0x6d40fc95599683139, 0x56032943cc861513b, 0x15b015e083044, 0x9e9e193cdaec897e139, 0x13bf1ef552ba82d7e1fe,
0x327a16deabfa02152d4, 0x171ef55fd01f656f, 0x1f1ef552ba82d7e139, 0x3e3deaa57505a5139, 0x7c7bd54aea083139, 0x1974dfaa9d86bb2012e1fe, 0xdf8f7aaecda555a52d4, 0x40de8b59180e556f,
0xa433d3d4ec35d735752a851fe, 0xf8f7aaecdb54d651fe, 0x44dba832aaaaab2b23acab7d36059f, 0xdf8f7aaecdb55a52d4, 0xf8f7aaecdb55a51fe, 0x9e9ef61adab86aa6b7e2d4, 0x10cfe9500759f, 0x13d3dec35f5350d4d655c0,
0x6c2aabbca852a1504d35c3, 0xdcb9eeeaaa135abbad8d423e5c3, 0x842936b655043e5f7, 0x1f1ef552db55a51fe, 0x3e3deaa5b05a51fe, 0x7c7bd54b6083139, 0xf9e10d6d5edaa6b7e1fe, 0x1b975add5546e635d54a8326c,
0x464f9e10d7dedaa6b7e1fe, 0xde9be38042d4, 0x3e3c352bab55a51fe, 0xa95612865ff, 0xf8f0d4aea0831fe, 0x3e3c352db55a51fe, 0x7c786a5b05a51fe, 0xf8f0d4b6083139,
0x6cf4fd5951bfb9aba9555a51fe, 0x9e8575553bfcdaa54d651fe, 0xd9e9fab2a37f9f12526c, 0x9e8575553bfcdaa55a51fe, 0xf8f93cdddb54d6526c, 0x1f1f2792db54d6526c, 0x1f1f2792db55a51fe, 0x3e3e4f25b05a51fe,
0xcbad7765730eaad7e26c, 0xd9e857570c85656caaad7e56f, 0xe92357280e5580, 0x8010aa4749655c0, 0xdf9657cecdb54d655c3, 0x37f61ca964abab3ab954863e37a, 0xf9657cecdb54d6537a, 0xf8f7cecdb54d6537a,
0xd9e857570c85656d2ad7e54d, 0xdf9657cecdb55a554d, 0xf9657cecdb55a554d, 0xf8f7cecdb55a5127, 0x37eb5bab9ea6b776aa6397e37a, 0xf9657cdddb54d6554d, 0x1f2caf92db54d6526c, 0x1f1ef92db54d6526c,
0x1f1ef92db55a510f, 0x3e3df25b05a510f, 0xda524d127, 0x7c7be4b608310f, 0xf8f1cb608310f, 0x13d0aeaa69790c975a5139, 0x40bab54b2bab3bb6148cce51fe, 0x55cf47bdcc16526c,
0x3e3df2f6a83139, 0x7c7be5e083139, 0xf8f1de08310f, 0x92551564206c0e139, 0x65419d92aaeaaab6d6555cb2151fe, 0x1f015e083014, 0x1d5d1655564b5517a5044, 0x3e0655564f50af6610f,
0x55d7652b2aab25cfa56dc3044, 0x175d94aaaaaac83f4a843044, 0x213955dd5554773b571851fe, 0x210555dd55499775482526c, 0x84e5b7555385dff754d6536a, 0x400037b2c2aaaa36daa55a526c, 0x363deaaf6a831fe, 0x80b516aa2d4136a,
0x83f0215901c6537a, 0x3a2aaaaac83f4a8541509, 0xaec876e00754d, 0x23deaaf6a831fe, 0x24c852bf48556f, 0x212f5565269f4855c3, 0x138d21bdfd25e5de, 0x85beaeeb2aff09645e5de,
0x4786af6a831fe, 0x421d564edf4a83044, 0x2baaa6f1adab43a5509, 0x1b2d66472db55a55c3, 0x426aea8b2a28035de, 0x17b3e555ee6550d5665f7, 0x1b3e657a5b6a8362a, 0x32aaae97d935b68541289,
0x5740dabe4165633, 0x13e657a5b6a8362a, 0x12d66472db55a5289, 0x213e555ee6550d5665c3, 0x5d741955556c9d6fdd543a55f7, 0x27cc8e5b6a83289, 0xd9dc9b3b3ab754a835c3, 0x150a81a55f7,
0x43c8e5b6a83289, 0x1b1f2f2db55a526c, 0x13c32f2db55a526c, 0x27865e5b6a8326c, 0xa52aaa6eab29dbb043a562a, 0x17b555375506f6c3ab6fa5638, 0x80750c87a1d43697, 0x2aff2feaa6eab293dd8d43a562a,
0x365a8472db55a53fa, 0x17f046aae083509, 0x965eea1002562a, 0x3678472db55a53fa, 0xa8645bb354362a, 0xbbb8aab2ab323abaa543a1c13a, 0x4a155375594eddaa5425ac698, 0xae96aa6eab293daa55a513a,
0x12954dd55d60aa5425e638, 0x278472db55a513a, 0x4f08e5b6a8313a, 0x478e5b6a8313a, 0x1b3e6477b55a526c, 0x13e6477b55a526c, 0xa9a152a42681289, 0x2fa1590aaaebbcf6e6f5d43662c3,
0x27cc8ef6a8326c, 0x43c8ef6a8326c, 0x2e0177520dd72c3, 0x2d18477b55a52c3, 0x230bf6dd75673754821c377, 0x278477b55a5133, 0x150c8a51ad432c3, 0x80010a55cf26377,
0x23082aa6eba9339b9dca7263fa, 0x4f08ef6a83133, 0x400000aa039081d2afb7263fa, 0x478ef6a83133, 0x427caa86a515da513a, 0x109eaaaaa3f3ad9dda51fe, 0x27caa8e5b05a513a, 0x27cc8e5b05a513a,
0x427caa86a5f38261fe, 0x749555551feabadb436610f, 0x4f9551cb608310f, 0x4f991cb608310f, 0x2e3daa86a26d2513a, 0x764d50b81651fe, 0x43aa8e5b05a513a, 0x43c8e5b05a513a]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked27 : checkPacket oracle packet27 state27.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state28 : {s : Snap // s = advance oracle packet27 state27.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet28 : List Nat := [
0x84db5d03d8126c, 0x87551cb608326c, 0x8791cb608310f, 0x1553755355756f6fa513a, 0x55dd5554cdb53b84313a, 0x8b50d4b608313a, 0x1779075566427b5b84326c, 0x109af2ab2aa13bddec26364,
0x109b2eab372e75b3b83432, 0x217fcbaacdd8025509, 0x42585764edcaa082c58b, 0x109af2bb276a65505d66364, 0x8b51cb608313a, 0x8f1cb608310f, 0x45a8ef06c613a, 0x8b509de08326c,
0x8b51de08313a, 0x174a5f6a15346d26c, 0x1166754175a8134f, 0x8f1de08310f, 0x9e1de083133, 0xd84b375d52aaeacac8745e12a, 0x6f644aab42d0113a, 0x2e04204201364,
0xd84b3db52aaeacac8745e12a, 0x1015e083014, 0x10e1354208110f, 0x872d5ae0112a, 0xaa8a7974a83133, 0x87551c5a83278, 0x1f3ddd65495b74a8333d, 0x7c09b7480d432,
0x27eabd545a83509, 0x4fd50d45a83509, 0xfa8ebaba373297a1d73fb, 0x3e7eabe4a3a833fb, 0xcd8ebaab2553b986dd7516, 0x2baab3b2a7550c9c255158b, 0xcddeeaaeaaceca9e5ec7a1d951516, 0x1935575a95591564915b3,
0xfb8ababbba6571742915b3, 0x7cfd51ca3a8333d, 0x27eabe4a3a831f0, 0xf8eeb6750adbd425e3fb, 0x494a9494c81516, 0x2baab3b2b97350c255b3, 0x860f54812915c3, 0x812baab3b2a7990e915c3,
0x4fd51cae0a83604, 0xec8eeae1b50d86abba51fe, 0xf80ab61840b62a, 0x1096aeeab3b2a755719c29158b, 0x84b5d559d9df9770c255b3, 0x1096aeeab3b2a7557481c58b, 0x4fd51ca3a831f0, 0x4fd51c5a831f0,
0x7cfd50d4a58431fe, 0x4fd50d4a584312a, 0x101320441fe, 0xb8d503aa0427c33d, 0x8000280d52d6a9c2003fb, 0x2000027d42950aab54f2f27aee5fc509, 0x400004cba8776ed55ff4f2f27ae56fc09f, 0x7cfd51ca58309f,
0x365257cafaab61843509, 0x2039d14ba7094f2d58b, 0x845ad95cca2b83509, 0x6ca4a86faab618435b3, 0x15fd38435c3, 0x12a97dd4f2e154fba815f4, 0xbdc3a1283604, 0x27eabe4a583509,
0x4054d0a8ad15c4c5b3, 0x1f255532a657b72b80565, 0x5e4955054ca2b8326c, 0x4054d0a8ad147c565, 0x4fd51cae283565, 0x4fd51ca58309f, 0x10000172559d9d577fba97ef4312a, 0x1d036be7ecf8626c,
0x4fd51c78309f, 0x259fe839d1a8312a, 0x9615282a194811f0, 0x8b50d4a58312a, 0xfa85f771a84326c, 0x8b51ca3a83278, 0xa8557ea005509, 0x8b51ca58312a,
0x8b51c78309f, 0x20000c05655555746eeffa2e9cd112a, 0x800001660000b11f0, 0x414ce4b8257f38312a, 0x4000181a8cd72ebfaf57415278, 0x854dd937540dc1ce, 0x4b072acee8fab5dd55565, 0x9d211ca538312a,
0x9e11ca538312a, 0x237094aa8645c1ce, 0x1f2ca9fbb70bda83278, 0x809654032a9ca551565, 0x1b0342b3b2a7552ac9158b, 0x7cf08f763a83278, 0x21f84b25345a965515b3, 0x9eae54aa8567657432aa6b6aa92adc1ce,
0x4f08f76e0a831ce, 0x1b2acec85676576d55d56ce14dc3fb, 0x4f08f763a831ce, 0x437965403a9ca551278, 0xf8f592a9dced4adf7513fb, 0x5d61e9282455f4, 0x1002559d953cccc9c253633, 0x644a85aeaaea63950d559d93638,
0x10150afdbaaba98e55e17aacecfc698, 0x86f2cabd9a2d4b2adc69a, 0xf9e11cae0a833fb, 0x656f2ca8542a6e95955612adc69a, 0x224b2a150a9b956f5542ab5d2adc58b, 0x4b2a150a9b956f5542ab5d2adc58b, 0x96a1592adeaabaa9f81c69a, 0x644a85b3ab3b2a1aba56c5,
0x404abeeb6aea6b59dbf374aacecadc698, 0xf96b6ead5bd55790a83698, 0x13000168f16c5, 0x4cf0b4074ac56c7, 0xb832e1d2fd9adaa9fccaefddc1df, 0xf9e11ca3a833da, 0x43d952a5dd066554cf214dc3fb, 0x10000062aaa84039502698,
0x8000387bd959d52aceca9dcde4fc214dc0ec, 0x9e11cae0a830ec, 0x87096a1592adeaabc9f81c3fb, 0x10e12d42b255bd5579081c3fb, 0x212d42b255bd5579081c3fb, 0x45bb832e1dd9fb35b935b995d4dc1df, 0x9e11ca3a830ec, 0x1f03eb2553b9bcfb831ce,
0x104092e80131df, 0xf9f6ead53cbcfb831ce, 0x92952852081343, 0xbd2afb3baa992aecdbaaf82c3da, 0x47950a843a55d0c9aec2c3fb, 0x5afb3bb21592a9dcdcdfdec2c3fb, 0x10eafb3bb21592a9dcde7dc7c3da, 0x2afb3bb21592a9dcde7dc7c3da,
0x4da00283fa4d3fb, 0x100b2a100016541182, 0x9e11ca5830ec, 0x8f1ca5830ec, 0x22654a0ea977f742a7ced10f, 0x47db7418310f, 0x19125dd4ac957dd54fc2baa0de12a, 0xc8f0aaeb255f77b5f79999f70b1ce,
0xc8ff1d5d64abeef736f321f3b1d3, 0xdb841fa53278, 0x10712eb255fb774a8312a, 0x42ec954a01550a52531d3, 0xa54a4a6645343, 0x2f0493a1a4eb3da, 0x14819643bbb21348e4250b3fb, 0x5216d4b2177d959098c2ab2a0dbb3fb,
0xbce4c865747a56ba5516, 0x2e126432482491565, 0x149d6b6087776754fd5321f751565, 0x112eb255fb774a8312a, 0x8f1f4183067, 0x64782beca9faaacc99d29110f, 0x839e177d953f977129110f, 0x8f1c5a8312a,
0x10ac2a6831d3, 0xc8f1eb2550aaaccfba813fb, 0x20e3d64aa19773b833fb, 0x8f1c78303c, 0x1014783014, 0x5435775f6a8303c, 0x547d5fb38303c, 0x1242aaa75f7fbd0003e,
0x4ceddd0ec842fab3eeeb26fafbe12b067, 0x55eaa1fb1a83067, 0xa86a1fb1a83067, 0xa8e1fb1a83067, 0x1063e555435fd5055c609f, 0x42e03541610ab0ec, 0x7d214b8c92d41610ab108, 0x55eaa1b5b383125,
0x400160ce2a85646976c612a, 0x4183d0ac9f2084653fb, 0x6df63c2b3e1f095655c23b12a, 0x40055eaa1fb38312a, 0x100048516ba5a8555ec2f63d4b430, 0x131d32ad5995950212ac80b513, 0x98ff72ad779595536deed65a12b565, 0x42c87d516a2843b58b,
0x2af550fd9da2b430, 0x56600164ed565, 0x263a7476b32b2aa6853324ed5a7, 0x23f9f43b2aaaaa69ad9566c19c5cc, 0x55eaa1fb38303e, 0x5ba15557d70bfc9e83d125, 0x250069508712a, 0x279d490aaa8dcf20860d41c,
0x212254135b79798641c, 0x922b775555527e52c1d430, 0xa86a1fb38303e, 0x409f810ac9f20846125, 0x225554ee13f570b83125, 0x216c29003511, 0x17d854ad2aaeac835f3, 0x1d1c8d546a750ce85c35603,
0xa8e1fb38303c, 0x9daac9d434603e, 0x80b502016aa682067, 0x10f423f0aeaaaadeaccaada8f5cdc151067, 0x2af550f9dd6c6067, 0x40a490a857d42c53125, 0x4f55f772daeeacaaa1d4e0603, 0xb9f2bd18001622,
0x20000007835f715756576f6556ceebaa73ab603, 0x10b9214816a8362a, 0xa94a52a86c6a76a03633, 0x55eaa1f3ba83067, 0x55eaa1f6a83067, 0x57faaaaa6732abaac9472e12f, 0xa86a1f6a83067, 0x49d55553a956f6d5ec612f]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked28 : checkPacket oracle packet28 state28.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state29 : {s : Snap // s = advance oracle packet28 state28.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet29 : List Nat := [
0x55eaa1f3d8312f, 0xabd5436a083603, 0x800abd543e08329d, 0x8151a932aaaaa7ad954dec63fb, 0x10a35066555541ad954dec3b513, 0x851a8332aaaaa7aaba4dec63fb, 0x12aacac80b513, 0xabd543e08302d,
0x80d4135b0aca9544d12f, 0x150d43e08302d, 0x11aaa77d2accaaa83067, 0x87fdaaca9b8312f, 0x151c3e08302d, 0x151c278302d, 0x8075502017268203c, 0x2100003a81c951067,
0x855eab6153ba83187, 0x55eab6153ba83187, 0x800a86a4e8e19129d, 0x9490abd566e564f5fc63fb, 0x193ddcb2b2b2bb2eabb2ab3eab6fa729634c, 0x327e98e7565765d5566555cde556dd6e4234c, 0x21fc11aefa855555e756dd6e42130, 0x2907caa95a1534c,
0x2e7c98dbb2b2aa0655556dd6c641c, 0x11a157aaad67dd6c6130, 0x279e150a86a4e8e913fb, 0x1292157aacdcac9eb8453fb, 0xcaa95ce1541c, 0x42950952abaa13920e8243f, 0x43c25591eba2ae82513, 0x216867c1fd5385655e55556dd5ce543f,
0x851b32a1ac8d656dd5a543f, 0x10a366543591acadba8343f, 0x201d412d95d521aaacaaaae83ae4ed142, 0x2342af555acfba83130, 0x1347634baccacda956cde57dd6e42067, 0x42af555acfba83067, 0x10edad654fd57b54f452130, 0x2e0001d6403ed142,
0x80459098a0ab2aa07eab165, 0xac613bb5865eab2ab27b1affeaa9fb17e, 0x1002157aaad6f5d6c6184, 0x8107d57aab98d5ef54d527d, 0x2157aaad6f5d6c6184, 0x56309956197aacaac9ec6af3e53217e, 0x20042af555adeba83165, 0x42af555adeba83165,
0x21db5ac83d57b57c52130, 0x100332a1ac8d5dedd5a15130, 0x20042af555a9dd4d5130, 0x3603855e1d97a517e, 0x4a78745d0a5e73184, 0x400855eaab53ba83130, 0x154b4cae6ae85d5d0a8327d, 0x855eaab53ba83067,
0x424dd55d69bacaab8cf6130, 0x95cdd555556caeac854b6165, 0x805d5d5f55731ab54b6130, 0x15f1c84e07cac974f627d, 0x55eaab53ba83067, 0x1092575554559d5485130, 0xd9fcea6eaaafa6ddd57655a532187, 0x362d495d5551bddd57dd5a5187,
0x105355654354bc9eba8327d, 0x20042af557c9eba8327d, 0x9eb242aaa75bdaadb81529d, 0x6c5a9215551aa9ddd57dd5a5187, 0x6cfd5242aaa3553bbaafba8413187, 0x20042af557cfba83187, 0x6c53a9baaa5babb9dd476527d, 0xd8b5242aaa73abba985d46b529d,
0x1b16a4855546a7577530ba83130, 0x400855eaaf3ba83130, 0x9a157aad967dd5a15142, 0x100aaa3d552aa841173, 0x24a942a92aea9261792815187, 0x1257cea92aea9276eeab3aabeb5187, 0xfbfcea92aeaa8a76eeab3aabeb5187, 0x1f7f9d5255d5514eddd54aabeb5187,
0x3e69d4d5d551eddd57dd46b5187, 0x9a157aabe7dd5a15142, 0x56695499d5928c227d, 0x21d754d5d52c20629d, 0xfbfd40d2791eaaa8557c22b2, 0x1b534e0432791bbcadba8c22b2, 0x9a157aabe7dd5a5142, 0x32a351ceaab64527d,
0x6c09d44aaa9c36eeabeebaeb0d187, 0x66de155052f0, 0x1342af557cfba83142, 0xa8c332b9abaf9733c965253187, 0x42af557cfba83142, 0x2b496754955d53583173, 0xdaf87dc2b210aacaaadccedbbaa54955187, 0xdaf855905565556e675d5dd75dd49552b2,
0x3a1546a80dd5532f1, 0x1342af5579dd5a15187, 0x230fb856455d52c21c132b2, 0x1342af5579dd5a5187, 0x15d92420812b2, 0x7e4001bb5cf262f1, 0x26855eaaf3ba83187, 0x855eaaf3ba83130,
0x55eaaf3ba83067, 0x200000701254a69407504130, 0x206151a42d28e155255423aceb130, 0x17080001d52b142, 0x100215192d28e1552955423aceb130, 0x1501327c800bd55165, 0x855eab61592a83130, 0x3ed0038e552fb615165,
0x214a84a955d509d574a682187, 0x8784ab23d7450233b, 0x4f0b6b32a7d591ac954c4e165, 0x81855eaab592a83165, 0x408dc90a86af928253187, 0x807b0e5032aaa754bac95c52e251, 0x5a00aaaa855a1533b, 0x36006af555aca854d5251,
0x855eaab592a83130, 0x9eea50dbaaea86b2315a191165, 0x81855eaab56a83165, 0x20524855eaabb02e17e, 0x99c29908001187, 0x2ba70000212b251, 0x201ecefb0423a92168233b, 0x855eab6156a83359,
0xd807b0e5164a1c20035a, 0x1000e0020ae2c94bdb73a8335a, 0x200002af555d83ade37a, 0x1480614853fb, 0x855eaab56a83130, 0x55eaab56a83130, 0x159a5524aa180165, 0x124321535754b0bc940fe359,
0x25914be05a94eb535a, 0xbc03505bc95413374, 0x1d68a5f1acacfa96cfd4fd5d5c15335a, 0x2b35de5465cbdc537a, 0x9e71aa79557c955c7535a, 0x105a823d524823fc, 0x400079124a65569907eed413421, 0x542590fbcea95b6aa7cbc5643f,
0x80359043e08d54ac9b6ba5302a, 0x200755b27046ac80655116d, 0x2ba6b99ffd791fd643b6aabaaa6aea6f302a, 0x13ce6855eaaf92a8302a, 0x56695492aa545e16d, 0x1b02e1535755470bc940fe2fd, 0x401aaeaabe96cfd4376ba15349, 0x807a841faa106359,
0x438991200fa68235a, 0x2246055e554555d555196ced5432767e19137a, 0x27342af557c954d513e, 0x15b40592a83349, 0x4f90aea6755561d5768541337a, 0x4e6855eaaf92a8302a, 0x85242550d64206513e, 0x81855eaaf92a8302a,
0x4f71a157aacbdbe5a513e, 0x154b4dc4800143f, 0x5c6855eaaf6a83513, 0xa864c6168575542007572, 0x2abb630b8d77de55675f4aea6b65935b6fe35a, 0x96c91aefbcaacacfa96cd6cc7265fe35a, 0x807a9417aa504575, 0x83187de556543590e8e4c4e35a,
0x231b5fd425955d55195d4d6cb3aba5421, 0x81855eaaf6a8302a, 0x85c00b74a941d52b16d, 0x855eaaf92a8302b, 0xa86a4940ca10612b270, 0x372599c255550abac87cd6cd52b0ceb270, 0xdc96670ecaaa855d643e6b6677df0ceb270, 0x5625546f0957c62bc,
0x1b92cce1d95550abac87cd6cce3f0ceb270, 0x8017b7515c2bb71d7554abba1df0ceb166, 0x4001c896c955f229e52517a, 0x803c6a5a6ea157aa8dddf6c7e191166, 0x4f4f53384aa902c32b17a, 0x2ba0000e12b251, 0x855eaaf6a8302a, 0x4f73dd67543590be64a5302b,
0x5cfb9d5d3ac85f26bbb302b, 0x80d5eaaf6a8302b, 0x40bcaf59003e166, 0xa9741d5555186cd5d52f6a0de166, 0x55eaaf6a8302a, 0x95c4aaa9d7ca0302b, 0x152fd5546abeabaa081067, 0x540d655546a355d550a5130,
0x540d655546a355d5507130, 0x2b12aaa355f55d53ba8102b, 0x12fd5546abeabaa081067, 0x6c06ac8aae3f6130, 0x879b7758425aa9c55bf0aeab108, 0x8ff64aa8b51eae3fc166, 0x10e37758425aa9c55bf0aeab0ec, 0x55eaab594830ec,
0x800abd556a08309f, 0xabd556a08309f, 0x42af557ca5a5008, 0x98d490a86a3d7284650ec, 0x409de92150d5208465108, 0x855eaaf05a5008, 0x55eaaf05a5008, 0xabd55e083008,
0x159c75900702a, 0x1283755929fabdb545e02b, 0x4a0dd5475bd54825067, 0x86a86af6a83067, 0x5ca35554a93b53b8309f, 0xb940d2aabdc50ec, 0x20aa254bea968b51130, 0x10d50d5e083067,
0x9c4aaa8dc5548509f, 0x10750642aaa3734dafcc617a, 0x2a0caea826a3d58617a, 0x1077c02a6831b4, 0x2150d5e08317a, 0x150d5e083008, 0x927eaaa77d9d54a83067, 0x3eaab7d90a55a5179]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked29 : checkPacket oracle packet29 state29.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state30 : {s : Snap // s = advance oracle packet29 state29.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet30 : List Nat := [
0x56efdc2a6a81117a, 0x25242aab7d93b54a83270, 0x49701955553bdab9ada955a0d28a, 0x42ab5b5d593b9ceabc9410ade2ab, 0x2e05aeac9c2106ba52b4, 0x42ab5b5d593b9ceabc9412de2ab, 0x109abab2792dc955a52ab, 0x5564ee72e05a52fd,
0xb94d955553bdab9ada55a0d28a, 0x852425591c2065303, 0x11abab2792db55a528a, 0x2600000012000002ab, 0x2600000003800012fd, 0x2600000000000a033b, 0x26000000001800135a, 0x130000000007801360,
0x26000000000200037a, 0x980000009000063a3, 0x1300000001800013e3, 0x980000000780013fc, 0x98000000000056430, 0x98000000005801511, 0x98000000001006513, 0x4c000000000d0658b,
0x98000000000381598, 0x4c00000000005459a, 0x4c00000005800159c, 0x4c0000000038015a0, 0x4c0000000010045a3, 0x4c0000000001815a7, 0x26000000000d045b9, 0x260000000000525c1,
0x260000000018015cc, 0x260000000010025db, 0x130000000007815e4, 0x13000000000d025eb, 0x98000000078015f0, 0x130000000010005f3, 0x4c0000000002e5f6, 0x4c00000005801603,
0x4c0000000080660f, 0x4c00000000381625, 0x260000000068662b, 0x260000000380162e, 0x2600000000804633, 0x1300000000684638, 0x2600000000181640, 0x1300038000001645,
0x980001200000680, 0x980000380001680, 0x98000001800169a, 0x9800000a00006cd, 0x4c00000078016d4, 0x9800000020006d6, 0x2600000010066d7, 0x2600000058016de,
0x2600000003816e5, 0x130000000d066e6, 0x1300000580016e9, 0x1300000500046f1, 0x130000003801775, 0x130000001004776, 0x98000000d04779, 0x130000000181782,
0x98000900002789, 0x98000580001789, 0x980000380017a9, 0x980000500027ac, 0x980000018017af, 0x980000010027b1, 0x98007800017b2, 0x98000008047b4,
0x98000038017bc, 0x13000018000017c1, 0x2600009000067cc, 0x260000000380017df, 0x4c000000780015f6, 0x130000780017e1, 0x2100f519b, 0x210014098,
0x130000008061fa, 0x130000000001a007e2, 0x4c0000001a007eb, 0x4c0000007817ec, 0x98000001817e9, 0x130000003817f2, 0x210f5378, 0x1300000000005817f6,
0x4c0000009000047f9, 0x4c0000007800017fb, 0x260000009000027ff, 0x26000000580001802, 0x13000000380001803, 0x9800000000581806, 0x9800000000d00816, 0x2600000480004819,
0x2600000780001819, 0x130000280000281b, 0x130000800000281c, 0x4c000000058181e, 0x4c000018000181f, 0x260000050006821, 0x260000078001822, 0x4c000000d02818,
0x130000058017fc, 0x98000006867f8, 0x98000580017ef, 0x4c000006847e8, 0xa8202040, 0x40800061536d, 0x32016531e3, 0x4500d43157,
0x1926c51c6, 0x108e951a8, 0x450d4324e, 0x74a484027, 0x19d0f17c3, 0x12c278302d, 0x290c2d00124b, 0x20407d5512b,
0x13641615197, 0x8000380810801183, 0xb42c928013ed, 0x1d01c12811db, 0x253404ac36f, 0x9af6a833ac, 0x136561503a, 0x124032a851da,
0x105e4e85515, 0x21482c28043a5, 0xe80b4c8761f, 0x6520ed205, 0xb41e9680510a, 0x208c908001642, 0x12743c167c9, 0x640000120ed7ca,
0xb6c928001245, 0x1d50581007d7, 0x216c29003562, 0x2592d400824, 0x1277c16828, 0x108bd9005247, 0x2702cea0262c, 0x9401e2d81829,
0x109fa48055dc, 0x1121e950782b, 0x1681fa2836a0, 0x19b780653db, 0x25480391628, 0x540612803124, 0x113e9500759f, 0x1bd3428042d4,
0x23d3843062, 0x1096a6831d3, 0x10d5e083008, 0xa4d273000036c, 0x1033e9507414, 0x81bc3cac1ba, 0x108416a6b5c3, 0x11c9d41e5522,
0x109417a485422, 0x840fd6e85639, 0x22a869283695, 0x4fd70007e6169, 0x6400b0bc9582c, 0xf8e1be30317d, 0x1265c1a2b16b, 0x1d141d5a0620,
0x94a92a800582e, 0x94a928002d82f, 0xd9dece0004838, 0x26306af01435, 0x1527c50806365, 0x10841fa53278, 0x1080001d52b142, 0x10741ea6831b4,
0x4205ec87d0215a, 0x8b70cb747191, 0x10a492a845246, 0x7640fd25e6415, 0xf8f6f6000337d6, 0x1041c84070867c8, 0x40057e74d36ae, 0x11a80db183d6d2,
0x1f57383280017d8, 0x10f226407a827ce, 0x36f9df0007d7d2, 0x6e44c81e2866ca, 0x9cb42c36022a4, 0x21b280c980025fb, 0x1181e1358e633e, 0x273e2ae8100b,
0xf81ebe32811d1, 0x1f75820a8135b, 0xe923b280e5580, 0x80010a55b26377, 0x100eaa061d54138d, 0x425e0751547d5cb, 0x118ce950a53626, 0x14d9d80632b41b,
0x9862dcc162b418, 0x44ebbefd4003839, 0x9cc2ed68e683b, 0xbae9a83c6683c, 0x1281f593a80483e, 0x173fd15525259, 0x8bae240674815ae, 0x80a9a16da80283f,
0x42e4aa079686841, 0x10b575460002614d, 0x1060a5543c1b3a9, 0x5a73fa6183158, 0x9dcc9d434603e, 0x7e4004b5cf262f1, 0xb8b4a5543c1b5b8, 0xad8651dcc07b6ea,
0x825083a94f0860e2, 0x3ef7369f5a57e4, 0xf872b77e0816d1, 0xe814b8296d83350, 0x171aa0754084333d, 0x87fdaae9b8312f, 0x4607ebbae94e638a, 0x2386ff540f09c3811]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked30 : checkPacket oracle packet30 state30.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state31 : {s : Snap // s = advance oracle packet30 state30.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet31 : List Nat := [
0x494a55424ca816ba, 0x219bee632b522b072, 0x3eb4ca952135253b2, 0x2303d45bcc7322ed401, 0x1f2df5aa0790d6c4842, 0x8d3ae785c60ba8157a, 0x80000154072103a5477263fa, 0x4a68d6ddce764a8307c,
0x540d41dac85756c266c6, 0x839e177d97f977129110f, 0x1240005d844, 0xc80012555848, 0x2142c2903849, 0xc89550003484b, 0x8351aa948184c, 0x9b400507f41846,
0xb452c8014d184e, 0x804b80800017b2, 0x800918080001789, 0x10004ac7000067cc, 0x20009580800017f3, 0x4000978080001680, 0x8001c0058001b645, 0x800014068001b81b,
0x20004838080001819, 0xb80000007808015f0, 0xb8000000783000023, 0x800048780800015f3, 0x10000480cf000027ff, 0x200009018080001802, 0x20000481cb000047f9, 0x4000090380800017fb,
0x40000482c7000063a3, 0x8000090580800013e3, 0x10000090786000002ab, 0x10000090780800012fd, 0x400000145c7e9, 0x5c5c7e7, 0x400000780c67d, 0x6c3e7e8,
0x800000243e7f2, 0x800000780e67c, 0x400000004f27ec, 0x8cf27f7, 0x4000000f012678, 0x8000000f014779, 0x800000014b4782, 0x9cb4641,
0x1000000024766e5, 0x10000000f0166e6, 0xac7663b, 0x178607f8, 0x40000001e0207eb, 0x4000000068605f8, 0x40c078002803, 0x8000140780027c1,
0x10001800080025f5, 0x1000000780084638, 0x1000000780381640, 0x800b8167f, 0x2000000780581625, 0x200000078008662b, 0x800d815e9, 0x800f81817,
0x4000000780781806, 0x8000000f001005df, 0x1001181816, 0x10000000f001815e4, 0x10000000f001025eb, 0x20000000f003815a7, 0x20000000f001045b9, 0x10013815ca,
0x40000000f0010658b, 0x1001581674, 0x40000000f00581598, 0x100178167e, 0x100000001e002007e2, 0x80000000f007815bd, 0x20202d4007b645, 0x2020354007b5f5,
0x54e07120, 0x4043ac170, 0x27cac000, 0x9401e2867c1, 0x32480653db, 0x55e083008, 0x202d4007b645, 0x40406a80025f5,
0x159d41e5522, 0x1f007e30317d, 0x105ece00047f6, 0x8f6f6000337d6, 0x800afc8936ae, 0x157383280017d8, 0xf81ebe3031d1, 0x14ed80632b41b,
0x1709a83c66818, 0x2502393a80481b, 0x80a9a6da80281c, 0xdcc9d434603e, 0xf872b767816d1, 0xe8178296d83350, 0x11aa0754084333d, 0x106daae9b8312f,
0x1d7096ea9d8115cd, 0x7d69952a420a53b2, 0x2303d45bcd722ed401, 0x3e5b92a0790d6c481e, 0x8d3ae785c60d8157a, 0x540d46ac85756c266c6, 0x839e177d97f971e9110f, 0x25242aab7d9d54a83067,
0x471aaacffacea83f26270, 0x2e512aab7d93b54a8327d, 0x40546a8f68f181f, 0x54f3cabd9eeee7ef5c31823, 0x402f9bbb6a8327d, 0x2080951823, 0x2e512aab7d9d54a83270, 0xabf7d5654a55254d33fa,
0x805f3656a83067, 0x44de9b3a6941270, 0x11361575df9d35a527d, 0x150b23c8000e827, 0x2e13542f92db55a5829, 0x4ab1eca404de837, 0x170a9ab2aa99bdb54a982838, 0x5c2042f92db55a5829,
0x129a52e820a81838, 0x5c2042f97b55a5829, 0x155acbeaa9c077e83c, 0x8556b2faaa0deadb4d65837, 0x957afaaab72eaa5552583e, 0x42042f97b55a5829, 0x2e3542f92db55a528a, 0x5c042f92db55a507c,
0x5c042f97b55a507c, 0x4042f97b55a507c, 0x13d740acac8eb2a0627d, 0x933ef1aca9fab6bff22acd28a, 0x5c2aaa3f5555551a55cd6c7f22acd27d, 0x4a78567d0a5e628a, 0xb8555415555551a55cd5d52ab24cd27d, 0x2503aa6a94bd08f1363,
0xb8085f2f6a8327d, 0x8085f2f6a8307c, 0xd8750a17268227d, 0xb8577d5dfd55caf610a56529d, 0xa665ecab32f5d2565303, 0xb94bf555bddeaa55a529d, 0x5c2a25577deef552ba4cd303, 0x17297eaab7bbd54a8329d,
0x2a17bd427951826b7e303, 0x402f97b55a5303, 0x1509fea1bd93b546d401, 0x805f2f6a83067, 0xaa4a57b3b8307c, 0x800a8545e879129d, 0x1728f472ab2aa12bd9dd66303, 0x20c82401,
0x253ebf554e6520b8342d, 0x400000b001555d080515e8, 0x217250584a7ced5ee, 0x5aa060026406c621, 0x3e0ba04f450007a8, 0x2aaa264001c806614, 0x10e5542eca4948f210aa8042c329, 0x100be5e083067,
0xa99e1aa7db29966b0ceb03c, 0x202f9b2b54d6503c, 0x13d80d1177, 0x202f97b54d6503c, 0x2f97b54d6503c, 0xcfdc820a81122, 0x23512ab6172eaa55525122, 0x23512aab72eaa55525122,
0x2f97b55a503c, 0x5f2f6a8303c, 0xc9d7ca13b83122, 0x2939cb72305ed2500b, 0xbe5e08300b, 0x2aaeb2ea9dda503c, 0x542fe535525067, 0x97eaad52eab5a503c,
0x20ab2a6aa84bd08f116d, 0x5ca2555aa5d568316d, 0x25350c2081179, 0xfa94a57b3b83353, 0xabe57d566754a151ba81363, 0x10d51de08303c, 0x128f76e55aa39b3b8316d, 0x20ab2a2ea84bd0ac151353,
0x400000095bf75d476a57b3b83353, 0x2011de08303c, 0x13bd6aa3755d975844d16d, 0x151de08316d, 0x42c86c76a39b3b83353, 0xfa5e0832a5, 0x8fe6eba152eab5a535b, 0xad8ed74a0a8134f,
0x11de08300b, 0x56f1caa7f5380e03c, 0x17287b57f55d779045e07c, 0x1975786516d, 0x2e01c3e08307c, 0x255a8e5f77755503e2a5, 0x255a9c29b77755283e34f, 0x201c3e08307c,
0xaa47a0832a5, 0x4c69950aba480219134f, 0x14cb64e7f7554aa04afbb353, 0x2b950aa90e80535b, 0xa65b273fbaaa5516ee3fbb353, 0x2efebfdd559955d294d5c0de353, 0x32e7b9fdd559d51e545fe3c6, 0x10ddd552a801342d,
0x6e5ce3fdd559d514e5641fe3c6, 0x4aa04b543491469, 0xb9e0536556833c6, 0xb9e136556833c6, 0x1700f6556833c6, 0x1372aff75566557674aee6fe353, 0x1372aff75566557674d2e6fe353, 0x173c0a6ca083353]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked31 : checkPacket oracle packet31 state31.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state32 : {s : Snap // s = advance oracle packet31 state31.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet32 : List Nat := [
0x173c26ca083353, 0x2e01eca083353, 0x2b7ca67c75d9554e9b822de3c6, 0x103764bd03358a, 0x2e01de083353, 0x255a9c2a15b72a9dc5e3c6, 0x95603d92a81e609, 0x192aff75566555df554de6fe5d4,
0x107a6ca083366, 0x201eca083366, 0x7467d550ad8d5567dda53c6, 0x234e8ef7640cec98b35d4, 0x201de08307c, 0x4fe4360b895505e2a5, 0x2a190e9fcea9542eeaab729f0ceb353, 0xb9da193b52aaeacaaab6c6191366,
0x15484ecce12a9ed4e5647d52b3c6, 0x54321d39f3f2aa86554f46d0ceb3c6, 0x5e083008, 0x2e09708d4a0100b, 0x5ca35566d54e1948107c, 0x17517543aa9b37fe53366, 0x4dd450aa8359195eda533ac, 0x6ca6eaa97a0e53c6,
0x5d45087555aeda53366, 0x4394d297b2043ac, 0xb9e02aa2d5a5366, 0x1f93156b3acaa9ab33376bf21d572, 0x477292baaaa3dbda5e1d184, 0x173c05545a83366, 0x130e1226d20572, 0xa957e15553afdb9ba55a55d4,
0x17061227ca0614, 0xa957eb2aaaa7f5b974825617, 0x4a6bfa8ce9052536af, 0x9e02ab6055a55d4, 0x13c0556c0a835d4, 0x2a512aaa355dd948e53617, 0x152afd42a5eca5b266bd, 0x54ff06ab26d8c2617,
0x13c05545a83366, 0x13c1545a83366, 0xb944aaa8d57d54208100b, 0x4add5d5555a5cfcb7365140, 0xbf9ac3aaa6daaa5b7605d4, 0x40a490aa8f48e5360f, 0x54add5d5551cfdcb8dd5a55d4, 0x106a535ea95e991e15614,
0x2e70048f4e6fe617, 0x46a9eab6055a55d4, 0x8d53d56c0a835d4, 0x14b7fd5546abf214c81617, 0x103d56c0a835d4, 0x4e4572b42baa5badb8edce5617, 0x5c6a9eaa2d5a513e, 0xb8d53d545a8313e,
0x4b2005e83de184, 0x205248355fd0817e17e, 0x2e05aeac9c2103f0e2b4, 0x4080a9eab20d5a517e, 0x8d53d545a8313e, 0x256ffaaa8d54e14c8107c, 0x103d545a8307c, 0x200d45a83040,
0xadc72c8dc2a68307c, 0x6dc72c92a68313e, 0x252575554ee5b74a8317e, 0x2e0274cddf8dd5a52b4, 0xb94d2c8dc2a68307c, 0x5c04e99bbf4a832b4, 0x25257554c3bfd253366, 0xb96461a83a956815ae,
0x10bf32ae6df87ceb15d4, 0x2e55fcaaaa9bf4ef653f265ae, 0xae4a0a83a95285617, 0x850acaa6755427c845acd6af, 0x1d0b929408040b6bd, 0xb964baab2aa6fd3b77484551617, 0x17292b2aaab7d375774a835ae, 0xac9577550416751617,
0x5c6a9f3694a835ae, 0x5c04f99df4a833ac, 0x108215950407266d1, 0x21b01c9516f2, 0xb8d53e434a835ae, 0x835292a1504f2045d4, 0x40a490aa85b718e5825, 0x102a5255dd5410adbb5a5829,
0x2a52575556e53974a83837, 0x40a94950a82f48b3838, 0x9642a83a9568183e, 0x92a152542a00383f, 0xd92a52542a0803842, 0x2ab07c8ee5497543843, 0x8d53e434a8317e, 0xac6aca41ca65ae,
0x8c0fd03f26837, 0x855490aa8793c5847, 0x11a0e434a8317e, 0xb809f25f4a832b4, 0x1728efaaab72abb8dd5a53ac, 0x10a53755754b548b5184f, 0xd8083a594803851, 0x17013e434a832b4,
0x323ac4aacc82af737ff263ac, 0xd8080c9e1781852, 0x158e355d514d55ee5b263ac, 0x40055664b50aa8c951853, 0x152fd5654a55254d33fa, 0xd9a596eeaca57f6bff26377, 0xd8eeaba2eeaca57f6bff26377, 0x102eaba2eeaca57f6bff26377,
0x1703e434a832b4, 0x404f92f8dd5a5856, 0x809f218dd5a5856, 0x809f21a55a5856, 0x1b1aa685641b566ab857, 0x1013e434a832b6, 0x103e434a8317e, 0x42adba54af22b4,
0x17292baaad52db8dd5a52b6, 0x1292baaad52db8dd5a52b6, 0x129baaad52db8dd5a52b6, 0x2a5255dd54129cbb5a5829, 0xadc3ac924c8302a, 0x129baaad52dba55a52b6, 0x2537555aa5b74a832b6, 0x97eaad52dba55a526c,
0xb947b955955096dd5e477263ac, 0x10d51c34a832b6, 0x3ae0184f, 0x159af6a6e557baa95a5853, 0x252542b2557b8dd5a5853, 0x2168542d0a83856, 0x129abab2a1599548555253856, 0x98cd7b53700a53858,
0x25342b2557b8dd5a5853, 0x2011c31ba83853, 0x29156d6da552cec81180, 0x152936aead2fba47e85a, 0x251f55d4f6f771821c85b, 0x2011c34a832b6, 0x201c34a8317e, 0x201c5a83040,
0x129a55515208117e, 0x1013d5493832b6, 0x1013d54783140, 0x2020d4783140, 0x100000e5902aa09575565ece6232, 0x5cb20aaaaaa82f71ab832b6, 0x5ca4aaaaaa82f71ab832b6, 0x2525655556ef71ab83324,
0x253655556ef729b83362, 0x4000078409a50c947c36f, 0x2142b250eaaa47908b3439, 0x253655556ef73b83324, 0x1292ab2aab73cb8d5da5362, 0x46a9f216da5362, 0xa94950a827948b3614, 0x5ca33aac82f971a8263ad,
0x1292baaab73cb8d5d663ad, 0x29575b955cc126614, 0x5ee6bcb83635, 0x8d52d642d8363a, 0x8d53e42d83362, 0x8d53e478307c, 0xa540272506da5158, 0x2079514bab6a81d362,
0x809f216da5158, 0x1012d642d83324, 0x840b24f0ac33ad, 0x1013e42d83158, 0x1013e478307c, 0x8010aa964348e53158, 0x4394d2b54f204324, 0x252575544e8fd253366,
0x25257555aaf71a865366, 0x252542ad57b8d5da5366, 0x852b757555aaf48a7336f, 0x17292ab2aaeb4bb8d5d662b6, 0x25257555aaf71ab832b6, 0x80000280b4c84e636f, 0x4a4a855aaf71ab832b6, 0x214ad0eaab4348e53366,
0x129baaad57b8d5da5366, 0x251dedd4129f9dd5253439, 0x214ad0855aaf48e535d4, 0x8000d3c04ed65a64ff43617, 0x8000d3c04ede32a64ed74361b, 0x200034f1737a29536aebba5361b, 0x25342ad57b8d5da5366, 0x4a6855aa7971ab835d4,
0x10a51dc2ad54ba55c367361b, 0x200034f1736b1a95327fa6d617, 0x8000d0b7cbacaab54aa593b5db3ed63a, 0x42c77d556a95766d5d4e663a, 0x10001a1caf9757756a955ce761b3ed617, 0x80000328eeaeead52aba55c3673617, 0x4a6855aaf71ab832b6, 0x1096ea855aa151655c65366,
0x11a8a126552155d4, 0x4a3b855aa5094dd5215617, 0x214a6855aa5094dd525366, 0x4952b54249ba841439, 0x4380b43d086617, 0x4a0b192126549561b, 0x251dcad57bbf9b81363a, 0x257cb854f62ce9ba81644,
0x4af970a8250ce9ba841644, 0x2021c78307c, 0x103d5478300b, 0x1181fa084e6140, 0x124fd556ef71ab8317e, 0x40085574af7147224, 0x416a97416922b6, 0x94bf55fd7d5f76941324,
0x1f006484e92366, 0x2524fd556ef73b83224, 0x821d5d2ccaa6754e63e4, 0x106e1e42d833fa, 0x97ee6155d66439, 0x103e42d833fa, 0x2505ee5542115fcdd4e6439, 0x5746b559500543a]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked32 : checkPacket oracle packet32 state32.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state33 : {s : Snap // s = advance oracle packet32 state32.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet33 : List Nat := [
0x29978d2170857cdd459363a, 0x103e49383439, 0x10a2e478316e, 0x103e478300b, 0x15b41551b97dda7fd159, 0x42c05ab968616e, 0x200d4783130, 0xb7c6ad57bc95a5224,
0x1096b555aa151655215288, 0x12c6ad57b9dda5224, 0x2142b2592aa8743908b51288, 0x2524fd56c6be171a826232, 0x2524fd55abe171ab83232, 0x228ca9283288, 0x2524fd55aaf71ab83232, 0x252fd55aaf71ab83232,
0x27b85454ab46190a87512f3, 0x4a58d5aaf71ab83232, 0x169da4ee1ba4d2f3, 0x1091c72d50fef9b83303, 0x12fd55aaf729b832f3, 0x201c78300b, 0x116ead04754b5b65040, 0xbee8ea16c76507c,
0xfae8ea16c76507c, 0xcae8ea15d4765040, 0x41980d536eb7365130, 0xae8ea15d4765040, 0x4e39d546f0cdbc8107c, 0x575646b5b790a941232, 0x9d7ebaaaa3eca5d47262f3, 0xcf92baaaa3eca5d47262f1,
0x1d1d42ba83040, 0x5542ba832f1, 0xa9c6ac924c832f3, 0x13b755dd5546b50bbcaaa81303, 0x200001e53c6a1647592e83de184, 0x872c8ea4faa8c2184, 0x55491a83184, 0x24cb820303,
0x42fad541ce1ba, 0x1d698055552ecbc821d5551324, 0x82e95643e9548f55745128, 0x27808de12aece97a9d5578530a, 0x2060d545a83128, 0x9cda921550f21421dc, 0x941d08ea58547651dc, 0x20d545a83074,
0x5545a83074, 0x2a7242b204e7fdec65128, 0x20d20cb46f3971a865184, 0x150c94a6b1ba, 0x27242aaa379cb8d5ec65128, 0x2aa16da5184, 0x9cd0aa8cf2104e61dc, 0x5542d83125,
0x54e35546b50966c6184, 0x103a164dc753edec65108, 0x40554dc753edec65108, 0x25001a286232, 0x4225f4103cb5fc42a8, 0x2aa49da5108, 0x9c90ac8de72f3ef77252b2, 0x4225cd516a1cdec73166,
0x1b0100e12d812a8, 0x106aa3da512f, 0x2aa3da5108, 0x554783074, 0x2a71aa0803108, 0x401a87b251d5a5125, 0x107215d5a512f, 0x9c71aaa810cdbc8107c,
0x138eea6eaa53b0ba8eed525166, 0x43d3296ba83176, 0x32505d5a5184, 0x3215d5a512f, 0x27242aab729ca6c726184, 0x1382d504a4a831e4, 0x13bec2aab72db8ec7262a8, 0x642ba8312f,
0x20e45a83125, 0x645a83125, 0x2725755540db8d5da5128, 0x20d235acaa825396b81312f, 0x107216da5133, 0x40a49b75550125176, 0x29255dd55545b97125176, 0x8149215530246517e,
0x10723da5133, 0x32506da5176, 0x3216da5122, 0x323da5122, 0x27242aab729cb84ed66133, 0x4b0f277d83176, 0x11a92155052f0017e, 0x20e42d83133,
0x94c650ccea81179, 0x271c6aab729cb8d5d6612f, 0x5642d83176, 0x642d8312f, 0x6478302d, 0x86a16da5040, 0x9c6aa8dd214c81074, 0x20cedd0aaaa43c65122,
0x86a3da5040, 0x277d8555aaf4ba83122, 0xa8e505d5a5125, 0xa8e15d5a507c, 0x4e49564aa50c855525122, 0x138d59f753cb8dd5a5125, 0x9cd2aa85494c81128, 0x4280d4336eb637e12f,
0x2d48d21550a866dd552512f, 0x13c85592805133, 0x271ab2553cb8dd5a5125, 0x1000214a9c9112f, 0x8e15d5a5000, 0x2677d8555ab906e07c, 0x2712aad57b9555a5067, 0x9c9f7592a87dd2ad7e07c,
0x8e2d5a5000, 0x11c6aad53ca55da53067, 0x2712aad57b8d5da5067, 0x8e506da5067, 0x4e39d55290ca44d074, 0x8e16da5067, 0x8e3da5000, 0x10d4783040,
0x277bd64aa35544d067, 0x4e355aa50a554e6067, 0x2903aad529ca55d673070, 0x2703aa7752a96d5d4e6071, 0x271aad57b8ed66070, 0x11c783000, 0x4783000, 0xa802008,
0x463df21f682500b, 0x1500d565014, 0x8c1b2333d2502d, 0x7c0387ee452d040, 0x2f493ba4e803067, 0x46595f2fb1825040, 0x46595f2f6825040, 0x463df2f682500b,
0x10e676cb2e2d3a002d, 0x1002107c08c7040, 0x230e675f21f0d3a0070, 0x432c8674163b071, 0x130da19596ec87d2072, 0x461c95f21f0d3a0070, 0x15dd3dcca8ee199d01074, 0x155902aaaa9df1564eb07c,
0x84c1b9597c87ed36a2eb074, 0x2a156c5a946694f51120, 0x40cba836ab2a3ba677cf51122, 0x2b1aaadd83b2384082125, 0x17695addd14026ab128, 0x8cb9597c87ed29d5b074, 0x4235a8d5d50512f, 0x26aada836aaaaa3bdf87e0acab122,
0x11972b2f90f869d5b074, 0x8010b7d40c93122, 0x54f5552e840024d128, 0x232e565f21f6b82122, 0x232e75f21f6b82122, 0x17a4948e9d00128, 0x95ad03e1e0eab130, 0x213056a9f0a5c7e6ab140,
0x4d555bb076433e103f63b159, 0xbd290f4ee82166, 0x46595f21f6b82122, 0x86138e4075b140, 0x986195152a05176, 0x10dc6aebbf36ea160179, 0x461b9ecb214a53a0179, 0x93e1ff0417e,
0x23d0207a2e82180, 0x461b5f21f6b82067, 0x98c195292a05179, 0x216ad20184, 0x4608e54ef614a53a0191, 0x11ac95a149c294821ba, 0xc96fa2a9c87d5c6e7ed1dc, 0x4263df21fb1b821e4,
0x8009741e8751f3, 0x87975b38f47b68be61fa, 0x83d23a75e95224, 0x3363df21fb1b821dc, 0x463df21fb1b821dc, 0x463df21f6b82067, 0x5c2ad86d59007122, 0x542ad8b528c04f51120,
0xd87332a3bee877e7511dc, 0x44adf9aa51eb527acd1e4, 0x1993b2654a32527acd1e4, 0x2132e75f2fb1b8207c, 0x5c2ad83dd5802230, 0x232e75f2fb1b8207c, 0x2634cca8efd382259, 0x13656c6a5559528c04f5126c,
0x15b0e5565471e8c36b67511dc, 0x855b07bbbef0cf328e, 0x232e75f2f6b8207c, 0x1990a542a193d19eb60ed1dc, 0x5406a867c9073259, 0x46595f2f6b8207c, 0x664c1ca8546027acd1e4, 0x8386950a8c95035126c,
0xbdaa02e406c1c4, 0xaaba9f43baaf32e1187e7512a8, 0x135e5c72101d5fe732b2, 0x32042001422b4, 0x20e5c72101d5fe732b2, 0xfa9f43baaf32e1193262a8, 0x21555d4e2a8546037e751120, 0x556cf63dd55b915b7e751120,
0x404a6a8545e8f1138, 0x2307baaf32319dd261c4, 0x983950b2a051e4, 0x463df2f6b82067, 0x44e832fa644d07c, 0x44954a30bcb644d1c4, 0x9732a73eaea64e62d1, 0x460f4f32f6852f1]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked33 : checkPacket oracle packet33 state33.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state34 : {s : Snap // s = advance oracle packet33 state33.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet34 : List Nat := [
0x460f5f21f6852f3, 0x460f5f2f68507c, 0x224adf2fa644d2f1, 0x463df2f68500b, 0x1060cb204067, 0x41ca8ed785067, 0x11207cb20407c, 0x8c7be458500b,
0x20c1940007c, 0x430e9d56472b822f1, 0x430e9d5645b822f1, 0x41e9d5645b822f1, 0x41e9e645b822f1, 0x430ead6472b822f3, 0x430ead645b822f3, 0x109a96168ba30030a,
0x41ead645b822f3, 0x4a186552a6e950b66324, 0x41ebe45b822f1, 0x6c610cadd9ad80132f3, 0x941ca9d756a281329, 0x260f4f32fa4852d1, 0x41e9d5645852d1, 0x75d430cff9e8601335,
0x941caa4f56a281337, 0x4c1ead64585350, 0x41ead64585067, 0x41ebe4585067, 0x940da867c5b822d1, 0x9c0da867ce6812f1, 0x4c7be56085072, 0x10a7d6fdf257c85350,
0x47be458500b, 0x8c3695d642e582067, 0x21874eab2fa558202d, 0x152e654e17d91e6070, 0xb86001ba4d072, 0x8324200ba4d2d1, 0xa80d50a8b504350, 0x402caeaa8c950435d,
0x83f2c014692363, 0x13580014d1367, 0x233e556dd2a13246a748436f, 0x259bcba97c2767559b5ac9cd1375, 0x4d79750c3baaeab2eab50262a8, 0x5565555b74a84c299b53e8464d375, 0x66c30e9d565c58202d, 0x8c30e9d565c58202d,
0x430ca9d754ea03067, 0x3b61ccca9c2e551663a3, 0x861d3aac808202d, 0x4c11ca949591a86067, 0x128b61503ab23003b2, 0x3ea5cac9e65c5823c2, 0x565d4b9593cc8082074, 0x2a5cca9c2bb0a6146,
0x8c1b9d3cc8082074, 0x20d54ad3c04fa0cd3c2, 0xbaad83d3aac808200e, 0xbcd83d3aac808200e, 0x17183d3aac808200e, 0x15512aa24d4006120, 0x2ab2aaad9365cda9f42fa4d138, 0x4f597526c399b5a865263d7,
0x1183d3aac808200e, 0x83d3aac808200e, 0x260e5527ab78602d, 0x2a1cccaaf54ea033da, 0x8c399d5ac80823da, 0x404a6967c90733e0, 0x15066f762b567c999fd6ed3e4, 0x179750f5657567c4c823e8,
0xbcd861d5ac80823e8, 0x546a641508f59003fa, 0x2e05412eeeac0695421, 0x171861d5ac80823e8, 0x15975066ebaa7b5d03e6439, 0x10737e0ac8567c999fd6ed43a, 0x54f555b74a84c299b53e8464d36f, 0x41cd861d5ac808226c,
0x40cba87ab2bab3f6ab02636f, 0xcd861d5ac808226c, 0x27af9d4205a929236f, 0x11861d5ac808226c, 0x12c1638082375, 0xa80dd58a003da, 0x4c39c86dd58023e8, 0x4c1ad86dd58082122,
0x861d5ac808226c, 0x800a545a8f513e8, 0xcaa9553b2d4aa9d5545acd439, 0x839bb265527a265c7439, 0x945b0a8e753473b2, 0x4c1ad83dd58082230, 0x5e6c11caa4f44c8243a, 0x41cd83d5ac8082138,
0x6542aaa83e3d5863e0, 0x410cf8f4f8082439, 0x1685556ec9d4f8082440, 0xcd83db0ac80823e0, 0xcd83d5ac8082138, 0x2fae35b1caa4f44c8c13e0, 0x1183d5ac8082138, 0x83d5ac808200e,
0x4732194cc803138, 0x831861d3cc808226c, 0x102aa6874a733eb50436f, 0x11861d3cc808226c, 0x42ad861d385638236f, 0x861d3cc8082138, 0x41aad83d3cc808226c, 0x41cd83d3cc808226c,
0x20555d41e9dce4d0436f, 0xcd83d3cc8082074, 0xe8c94c807191, 0x1098726dedf6dfe626c, 0x2156c1e9c3eb2382230, 0x83d3cc8082074, 0x983d7c8082138, 0x4f5972c00e9236f,
0x151aa0b0863d7, 0x1f1f42c3e0, 0x546a8ab6795386421, 0x4fa6cac80343a, 0x20e5c57dd094169247a, 0x376a7bd796a954a30056e, 0x9aaab764ca867c9482572, 0xaad83d7c808256e,
0x1506f671552b64aa85c93572, 0x9a534a5b40160ed342, 0x3619956fdcdb43a5255aeae731ea, 0xbedacddd52177b795292ab3336e731ea, 0xcd83d7c80822dd, 0xe9c56a807342, 0x46a642556d8ab3323ced429, 0x217cf2bab2a95b24336d93429,
0x153656fd565aadb26664b556a, 0xf861d7c8082324, 0xf83d7c8082324, 0x83d7c808200e, 0x2a14070d81074, 0x55529dd3844d81138, 0x54c30ca94321346b2dd, 0x32e9182aacbfce6324,
0xcd83d3aac802138, 0x1183d3aac802138, 0x8541ca9d740c4d2a8, 0x13072a518181289, 0xae424c800b2dd, 0x83d3cc802138, 0x2a94eeaf4b4812f3, 0x57c1caa7c4d81329,
0x4c30caa7c9083b3a4, 0x3a6a715527aeba1d8156a, 0x8c1caa7c4d81329, 0x5fc1caa7c0c4d56a, 0x83d7c80200e, 0x21d6cb4941324d07c, 0x5406ead6a03138, 0xe986d5ac8082329,
0x74c7ad6404b2b337, 0x574c7ad64047b130, 0xae98f5ac8082130, 0x2156c36ead6382122, 0x9b2b61c94327aea11d4a61dc, 0x835b1e38021e2, 0x9aaab760ec867c20523b159, 0xaf8f5ac8082130,
0x3eab261c85432b6bf081d159, 0xa80d50e83d00337, 0x15d32c2a195b3abc724d159, 0xaf8f7c8082130, 0x1096150c8ab2300159, 0x98f7c8082329, 0x8f7c8082130, 0xe98f7c802159,
0x6d40da867ce1d81074, 0xf8f7c80200b, 0x1096168ba1300074, 0x8f7c80200b, 0x816fcaac808200e, 0x4b955775f795748556409cd1130, 0xbaa9ad3aac8082148, 0xaa9ad3aac8082130,
0x1502d3aac8082130, 0x102d3aac808200e, 0x4b9557755b7d3548556409d491130, 0x1755093aac8082130, 0x155093aac8082130, 0x150d3aac8082130, 0x10d3aac808200e, 0x1502d3cc8082130,
0x2eaae28e542ef6739a6148, 0x54f55577000ae6159, 0x155093cc8082148, 0x150d3cc8082130, 0x2154d0e94c2694b5148, 0x10d3cc808200e, 0x15021d5ac8082130, 0x1f7c8082148,
0x135d54b7eafc80821f0, 0x402caeaa8cea052c6, 0x1755095ac80821f0, 0x27aaabb89680e6159, 0x100feac80822f1, 0xaa8d78e7086329, 0x155095ac80821f0, 0x40a9eeef2bab3e755186e6363,
0x150d5ac8082130, 0x7427ecd6406c51f0, 0x10d5ac8082130, 0x171403a3802363, 0x555c51ca876c9029236f, 0x107e0002923a4, 0x150d7c808236f, 0x137652a12b541e8753b2,
0x173492ee8e16d73c2, 0x9b32950ecaa56c06cc43b2, 0x10d7c808200e, 0x4b997b5b7957908556409cd1130, 0x4d73771ed36eab271a9a6130, 0x107b545c80822ed, 0x1066eee0876eab22aa9526130, 0x8397f5719e185d55466cd36f]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked34 : checkPacket oracle packet34 state34.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state35 : {s : Snap // s = advance oracle packet34 state34.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet35 : List Nat := [
0x135cddc50a1aebac8a6418, 0x12800001c2e8000112d5, 0x1066eee1aeab219aa9526023, 0x2013aac8082023, 0x80ca4958a00130, 0x83377704959f0cd65f6732d5, 0x1397d7b8bbe2ebc13569, 0x41c84eacbc80822d5,
0x8300eacbc80822d5, 0x43a49480f656a, 0x2600e57567c9016259, 0x2015ac8082023, 0xfcaac80822d5, 0x13aac80822d5, 0x15ac8082023, 0x810b8d1c1261f0,
0x4d737704af75d65ee6259, 0x15066eee035ecadc8a542d5, 0x10033cc80822d5, 0x2013cc80822f1, 0x852e794aee94629e55556d, 0x1692bba0814556e, 0x800001690a5eca555dd1434191352, 0x4ff6fccc8082352,
0x168001459156d, 0x2e48b25dd1cd04575, 0x5406a9641e897157a, 0x25fccc8082352, 0x8005808108001580, 0x104fccc808122b5, 0x5cd71b42ba59b255e6f52ed, 0xfccc80822b5,
0x13cc80822b5, 0x80b8d1c12922d5, 0x129dbd2e07c059c2f1, 0x2017c808200e, 0x1342950ecaa56ce14c4352, 0x17c808200e, 0x106013cc9400023, 0xe95d64e0a5148,
0x1296e4e3062b5, 0x41807ddd64e066221, 0x1f482e575f7ce6324, 0x13e403b37275f026337, 0x3e900d75f7ce6324, 0x830095d64e3026337, 0x4182e95d64e07221, 0x106013cc802023,
0x3a4974b7252b9a5221, 0x10033cc9400221, 0x10033cc802023, 0x1700ba3940020f, 0x15346e254b20f7cb4221, 0x13cc940020f, 0x4ae2a5419d53394e6221, 0x9d564906268,
0x80a84f32b50b62b5, 0x9d5656052b5, 0xa80d50a8cd0c13337, 0x205dca95f4d0c13337, 0x13aac802148, 0x1009e64165268, 0x9e64165023, 0x13cc802023,
0x15ac802148, 0xbc875b20d3fb16b, 0xbe4b60320f, 0x17c940020f, 0x17c80200b, 0xa95f416500e, 0x4c1ca95f5c582023, 0x4054b0ab8e151e6067,
0xbc086169c9504148, 0x6ce5918307402ed197, 0x1b394caa0c13b0eebac8a620f, 0x83795002c2d221, 0x134aa2d755c271a523520f, 0x265a9c59545a8f5268, 0x13cc2000262b5, 0x1b3955460c1d59d5d702b1197,
0x2a34cfa821c940b39c337, 0x20a2d4eba4a4b5197, 0x23d4b0a9c2e12d26070, 0x40c5a9d75c5821fa, 0x132cebe2ca85464a9a7320f, 0x45a9d749482148, 0x4c1ca95f4b38212f, 0x8b53ae8082070,
0x278643ba1914e612f, 0x2ab33ad55144d148, 0x20d215d12e93c2ab176, 0x4a07eb9fdce6197, 0x8c1ca95f4958112f, 0x8b53ae802070, 0xa966feb364a7a9a7312f, 0x27cfb8c6d92805148,
0x152cdfdc064a7a9a6197, 0x1356257554671a526197, 0x1585549080011fa, 0x25aa94a1167425790420f, 0x40ca95f49482289, 0x153ae808229d, 0x44a95f495811c4, 0x153ae80200e,
0x983d0ba025070, 0xcc8f5c2b821c4, 0x260d666fc2bb20129d, 0xb8ab51f42afee2aaea422a8, 0x4b339a8bf32ab7a493652d5, 0x40e10b5d2aaca55406ad930ac, 0x80f081eba00c7324, 0xa84c78d574948232b,
0x12ddf4c673caadebbe753615337, 0x2695252a466802346, 0x13715756d5d4a73e355db7a8a960ac, 0x263c6aba4a5650ac, 0x12cfe4d41ccaa9c90b1154, 0x4c78d57494820ac, 0x119ea50170861d2, 0x233965666ca7186565281,
0x25504e12523002d5, 0x9ab2727bbd99784082125, 0x2a5caccd94e30c82125, 0x2a5e9bcd94e30c82281, 0x4b5555042d9280532b, 0x478d57494820ac, 0xf9b8460f99b00347, 0x1f02a6e2aae9bcbc04f335d,
0x4c39bc8f4b382375, 0x132a97bab7ed5990538a, 0x1072ad9b7950372d8b338f, 0x2ab3672aaaccbce50538f, 0x2b3672ac9bcbce538238f, 0x74e0852d59905391, 0x2a5e9bcd94e538238a, 0x8f1aae80820ac,
0x7e4cbd3728c2948238f, 0x1d900c123a3, 0x26390ead969680913ac, 0x1f932f4de75f49482411, 0xa99e126cbb84cab0cac8ec38121d6, 0x253965674349321e7, 0x1b5932fde5ddf494821d6, 0x1f932fde5ddf494821d6,
0x3b265e9b946f32aa0341f, 0x1195555564cb50cac986c05436, 0x98f75dd64ca7b579777dfd3c7315e, 0x42fd502d92805172, 0x2b265965e574948215e, 0x32a6af65b56edc2462f6, 0x3265965e574948215e, 0x4c39bcbfc18c11d6,
0xa82a152eac04695339, 0x32ef2e399904ae6b435427, 0x8d4c6aa150cac8c9528c1427, 0xcb8d54fcbab26433695339, 0x3665fbce8ce34821d6, 0x132f4de75f49482339, 0x7e4cb50caaa8ec382411, 0x2b2b65a8655546b5b06427,
0x265967d74948215e, 0x132d74080011411, 0x19327e675f49482154, 0x10c8b2a77a427255663b75337, 0x7e4cf0caaa8ce3482337, 0x75e0d3ba14872427, 0x4b5555933c2aaaabbba1706427, 0x277204332159d5d718543e,
0x55421ef747a, 0x9d85d5500357a, 0x6c5d5032d2b802580, 0x2b2b2678655546755b0658c, 0xec9b936f3215995559718543e, 0x12d4590ca54a5eca8c0b58f, 0x326485e75f49482154, 0x9ce6d5219553808c1337,
0x4b55505420a94bd0243e, 0x4cf34203e875599, 0x6c0933ad2b8a005ab, 0x96a6e0aaec86554e2aaf855b4, 0x12d67c6aa50caa9c55550243e, 0x8094d0a8c95045b4, 0x263e7d749482154, 0x7e4cb953728c948215e,
0x7e4cb97728c948215e, 0x7e4c1bb95f49482161, 0x2bb265cbb946755b0638f, 0x2b2aaa608d67646755b0641f, 0x15d93948d67646755b0641f, 0x15959307d77646b5b065c5, 0x10f4db712a12764d5cb, 0x64c1bb95f49482161,
0x1306ef61db7a7d4141f, 0x7492a833ae0e764d57a, 0x4c79d749482154, 0xda8d53ed4a015cb, 0x1f7512f76fab5b065cd, 0x1551ae1d54015d1, 0x7ecb29d7494825d4, 0x5c592429d58a005d8,
0x555d5c1bed8494825de, 0x250fbaa59d5d0c8345e7, 0x4d2429d580825e8, 0x65dd41eea9dc22b825ee, 0x65dd43ceab84e35282418, 0x7ec79d749482418, 0x15d7512f76fab5b065d4, 0x96b2ae5b64bba14855f3,
0x4b595752fdf64c275b50660f, 0x96b2aea1e7554c3eaaa05614, 0x1fb25542195d02f261b, 0x56c79d749482614, 0x5ddd44bed85c22b8261b, 0x55ddd4b50cac9849086621, 0x1577752fdf64c2355f08657a, 0xabbba8979555d59d5d35086621,
0x157775297b2613aada9a636f, 0x872baeb0a76462e9265d8, 0x6c79d74948236f, 0x1054150acac8eeaa6e728c1418, 0x2eb6750acac946eab258c1418, 0x2fea350deedf4948c1418, 0x8e6eb26a350df64c2355f2c112f, 0x1d9f503b26bae55694357a]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked35 : checkPacket oracle packet35 state35.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state36 : {s : Snap // s = advance oracle packet35 state35.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet36 : List Nat := [
0xa479d74948212f, 0x2aa31a86f76fa3db2c1418, 0x11e57c6a1674b950c157a, 0x479d74948212f, 0x564231e949599b00154, 0x43625eedf56105154, 0x98cd3ae808236f, 0xd8f3ae8082154,
0x10a417e384375, 0xbddbbaea7dead3418, 0x8f3ae80820ac, 0x6fc90ddc958112f, 0x966745b0d81154, 0x6c79d7490612f, 0x402aaeee91429517c, 0x89085dc958136f,
0x25f8e75c95815d8, 0x479d7490612f, 0x6c4baf4b481154, 0x8fd7508184117c, 0x21e7646f142d32f3, 0x10ac94590736f, 0x76740d935d8, 0x225f646f142d32f3,
0x5fe509aa6b614, 0x1f1cf769b7529413432, 0x8f3ae8020ac, 0x3a4caccbc948212f, 0x4a504296aaaaced317c, 0x4a16647a12dcf3282, 0x94a0fff0842f3, 0xb929242aa1013432,
0x7c6a9f6a5550561b, 0x1d265666e7427582282, 0x32ee4e86ca3d590561b, 0x84dcaae8082282, 0x19172a165404161b, 0x94f2741e73621, 0x10bfabd9a43aaee487c5915db, 0x2137aba4a4b535db,
0x2137aba4a4f35db, 0x426f57494825db, 0x84deae8082282, 0x2b2084332aa72643fa155db, 0x1d0b32aa7253fa155db, 0x1d0b32aa7253ed55db, 0x56410866554e4c85615626, 0x3a166554e4a5615626,
0x3a166554e4a4b55db, 0x8eba04219280413626, 0x848d5749482627, 0x3a4ecec984948262d, 0x1fd2875675761fc13633, 0x25718652b802634, 0x3fa05675671a4f3636, 0x128759d52ceae9a8ef463a,
0x3fa056754e715f41463e, 0x7f42ceab84e348263f, 0x3ba166554e4a4f35db, 0x1dd17567562dfc13644, 0x3ba056755464a7c13698, 0x3a167554c271a4f3698, 0x8dc0a85dd5351d416a6, 0x1d7702badddd5338dc16af,
0xeb8cf928056ba, 0x2a5287776476194b56bd, 0x2efa29deecbedbd4b66e956c3, 0x80c9d74948262d, 0x7f4d0eace348263f, 0x2e69552d55571853698, 0x6552990eac07c1516c5, 0x12e8206865560665cd16c7,
0x40482079244a9e4151291, 0xea9eba9eccaabcafe9bb2f27b3291, 0x3a990c865560667c10b308, 0x2133eba4a7c133ff, 0x2133eba4a4f33ff, 0x17345d77b42ed41a, 0x1735c3e76efb1c1341a, 0x424eba4a4f33ff,
0x42aaaa8216c97c1061532b, 0x5475d04203e9c1541a, 0x1dd3432aa7246fef45d9, 0x268664f61cd46c5, 0x3ba686554e4a4d432b, 0x149abaa1ddd955351855d9, 0x10835d02ba1436c5, 0x2993aec1a156c7,
0x849d7494823ff, 0x2ee175463dd59055d9, 0x1fd175675672fc13627, 0xace8deefb23b3e527362d, 0x159d2b56754e03f673633, 0x56740a9beaa8c07c1362d, 0x10193ae80825d9, 0x12b9a1dc2aa01362d,
0x800ea9c07c13633, 0x27eb81e1528b73644, 0x84cfae808258f, 0x1093ae8082282, 0x2ed99485754a38023ff, 0x2f0d950a540d5358f, 0x194857565667464aac861535d9, 0x5655b2b8f63cc826c3,
0xfcba82a6eb32f1cfaac8735d9, 0xb665215d5294669e536c8, 0x37aba4a4f36c9, 0x8f2e3084332bfa2ac961536ca, 0x100000464853ab26667c136cc, 0x40e75d253fa5316a, 0x81ceba4a7c1316a, 0x40f3eba4a56536ca,
0x2487567646694b536d2, 0xacab6571ec70826c3, 0x40f3eba4a4f36ca, 0x81ceba4a4f316a, 0x8075016b201d43327, 0x80d50416283d413328, 0x37e166555c24a97c1330e, 0x333eba4a4f332a,
0x2a52b775547e0fc135d2, 0x64eba4a4f316a, 0x4eba4a4f316a, 0x2529dd664dd55581432a, 0x4d7324854a38025d2, 0x43e6f574948232a, 0x128759dfd5ad8fa3463a, 0xb94ad59d97d70afbe345e7,
0x2f93712b2b2a1dd9516e956c9, 0x1302e74b90846ca, 0x43e4eba4a5655e7, 0x87c9d74948232a, 0xc9d74948232a, 0x8f2a4ca82aabaf2d506155e7, 0x226490c865643eac563a, 0x9d74948216a,
0x3e05665e755d0532a, 0xdeae80825e7, 0xccfae808263a, 0x193ae808263a, 0x13ae808216a, 0x215c9185282, 0xdeae8025e7, 0x9d7490663a,
0x9d75e036bd, 0x42c9c234a7413614, 0x13ae80200e, 0x265cacc8f494820ac, 0x43cc987494820ac, 0x16ca5552a51c91c13125, 0x114dccf237528e4cad415116a, 0x21306b3733a4a4f3176,
0x10ce001ed729d, 0xa40949643c86339, 0x2130f3733a4a4f3071, 0x263ecbd0d565176, 0x1307b733a4a4f3377, 0x130f3733a4a4f3071, 0x1307b76fa4a4f3377, 0x261e6c3a4a4f3071,
0x7d41caba875c1c82335, 0x66c1bb8159539653377, 0xba972b239d0a53f673418, 0xba972b239d253f67316a, 0x1b06b3733a4a4f316a, 0x217512f76fab5b06418, 0x360d66c3a4a4f316a, 0x46352cac8e71c84725341f,
0x20d66c3a4a4f316a, 0x21e6c3a4a4f3071, 0x4c1ac85dbd0c116a, 0x4c3cd87494821dc, 0x360d66c3a4a565335, 0x6c1acd8749482335, 0x231a965653e4a4721533c, 0x41acd8749482335,
0x43cd8749482071, 0x3265cacaf4948202d, 0x41aadb55fab70b7c4ac0ac, 0x20e6daafd5b85be7dac0ac, 0xd83590deeb53eb2530ac, 0x3aad0b57e51dc, 0x132c25b8533e4a81fc335, 0x43cdb43d58084233c,
0x1b06b21bdd6a56530ac, 0x3260d657a4a5650ac, 0x260d644ccb964d418, 0x132c3609d33e4b4b5141f, 0x235ecb74af5c093440, 0x45db54f21bd2536ef5133c, 0x11360f7567c04f328e, 0x3260d657a4a4f302d,
0x64c1acaf4948202d, 0x11a4dd654c72fb66faa73ba93c10ac, 0x25ca9d983b66faf3ba9550330ac, 0x56cc7eab42d01357, 0x260d657a4a4f30ac, 0x4c1acaf4948202d, 0x556cb2eef810820ac, 0x179b2cbbbe4a7c1341f,
0x1fb2cbbbe4a56c135cd, 0x1b02f3bbe4a46d35d2, 0xbcaf491b825d4, 0x179b2cbbbe4a4f341f, 0x454a54bbbe0667c135e7, 0xcfc9b7cbbfa48656535fe, 0x19fb2cbbfa4867c135cd, 0x1932f657a4a4f35cd,
0x132f56c3855665c90735d2, 0x3261e57a4a4f35cd, 0x33e607ddff404d45e7, 0x64c3caf494825cd, 0x2e2ca8550765c0c865fe, 0x12e54de55d2ecb8bb3bed35fe, 0x54eccbd9ddf25764f3614, 0x8e9287653e2ec9c1363a,
0x4261e57a4a4f3614, 0x1717412a83b2e6ac866bd, 0xb8d26b20d74197156676c36d1, 0x37e9d04a07c06956d2, 0x54777379574197155564ead36d1, 0x25bb9bcaba5d971555656d36d1, 0x64fd3b2a6314bb2e2ca7c16d8, 0x5ceccbd9ddf25764f36d1]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked36 : checkPacket oracle packet36 state36.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state37 : {s : Snap // s = advance oracle packet36 state36.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet37 : List Nat := [
0x8b6f4a83b2e2acc866d8, 0x261e57a4a4f3614, 0x1020954bbbe6acc826d1, 0x6533aa5ddf257646956d9, 0x4c3caf4948202d, 0x1752f6777c94825cd, 0x215cb0ceac5b82614, 0x157527e75671df826dd,
0x2eea0f754ee16cb825ee, 0x361e57a4df825ee, 0x56c3caf494825d2, 0x6c3caf4948228e, 0x3e5ecaf4948233c, 0x25ecaf4948233c, 0x1b166a76a850f9e765d2, 0x43caf4948202d,
0x204ddaf5c582071, 0x3265ceaf49482161, 0x15b1c2952ca54ae2a8ea6b28e, 0x7c70a54b21955defa8ef428e, 0x540aea54af72b8aabb3ef433c, 0x64cb2af49482161, 0x3e3852a5fb955defa8ef45d2, 0xab4194034845e7,
0x15bb6dba54af72b9fd433ef4171, 0x3e0bdba54af72b9fd433ef45ee, 0x406cb2af49482137, 0x6cb2af49482137, 0x6c7d04a07c0695161, 0x203ca64f2055900171, 0x8b2a159d4eace390825a9, 0x80002833df03ab38e667c135bb,
0x7cb2af494826d2, 0xf8d7b2a594a94b4846dd, 0x1bf4df98db6f2ab3faccac16dd, 0x204cb2af494826e4, 0x20cb2af4948254d, 0x2b6f276ec7e4cae9a46ab46e4, 0x8f5ab32aaa7695edad643eab46e4, 0x1480932ba0416ea,
0xca96154942a056f3, 0x195bfa767403484713, 0x4b2af49482071, 0x43f3b7d653129, 0x2055cb4eadc2b82137, 0x2020002923a4, 0x101121fdeb7cf354d, 0x4047a86452cb55a1,
0x1717540cb765c50b35f3, 0x81572fed7a4a4f36d2, 0x102b63d7a4a4f3023, 0x815027b6bd7166ee724, 0x815026795fdb0e6fd749, 0x2056c7af49482023, 0x4c017e4bc553724, 0x2e2e93b21d59f1547f6d35ab,
0x103a63d7a4a4f3749, 0x41c969d58082750, 0x207c7af49482023, 0x74c7af49482749, 0x7c7af49482023, 0x4f7550a7ec37ae2fc13749, 0xb9f663495756f4948276c, 0x215ec14eac5b82770,
0x5dee53219559fb1e67c13308, 0x363d7a4a4f3308, 0x5cfb50a4f6d7a39f0543e4, 0x3648664ba90b454d, 0x13dd76527b6bd253ef43e4, 0x64c7af4948254d, 0x6e567dfd72d9caf4749, 0x6c7af49482308,
0xa65c2bdb5d0a5e3e4, 0xb40d2b8a0054d, 0x263d7a4a4f376c, 0x23d7a4a4f376c, 0x4c7af49482357, 0x47af49482023, 0x1b1eb27ed2a7cb141302d, 0xc98fb0e8082071,
0x11b2ab7ed2a7cb053308, 0x175a575cb5d274b021e8, 0xd8fb0e8082071, 0x8fb0e8082071, 0x2eb009eecdc0f630a, 0xd8f5e808230a, 0x8f5e8082023, 0x8b2d6acaca7c0c873071,
0x1992aa565653e4c8f330a, 0x8d19baf6c708215c, 0x4796e856564156fcc8653357, 0x764fd241e66c3, 0x16e8565653e4a56536e4, 0x422acaca7c94826e4, 0xd8749482071, 0xae8abb3bbe4a4f3749,
0x815d14fe777c948276c, 0x5408657a4a4f376c, 0x540a57a4a4f36d2, 0x54257a4a4f3291, 0x1b1e5450ae92a5cc86153e4, 0x9fbdd767564c84f36d2, 0x473b3915ced65ecef2aaa085376c, 0x8eaaa287567567c550353772,
0x428657a48dcf3789, 0x65c1ba437a4a4f379b, 0x41b551427f3ab3e4a4b53772, 0x428657a4a4f36d2, 0xcdaf49482289, 0x4357a4a4f3291, 0xae8abb3bbe4a46956d2, 0x5c04ab7d53506772,
0xa80caf494826d2, 0x2e694b29d5485789, 0xa84af494826d2, 0x892af4948279e, 0x86af49482291, 0x24ccb5aba4a8036d2, 0xecaf4948215c, 0x408657a48dcf3636,
0x6408657a4a4f375b, 0x20252777d6a0379e, 0x408657a4a4f3636, 0x3a056754ee115f41463e, 0x4739d70fb8764a7cc95c175b, 0x810caf4948241a, 0x80caf4948241a, 0x803857a4a4b53636,
0x40a57a4a4f3636, 0x814af49482636, 0x84af4948241a, 0x7757a4a56153636, 0xc80b0a5e663e, 0xa57a48dcf35d4, 0x47c8b484f08235636, 0xa57a4a4b537a8,
0xa57a4a4f35d4, 0x8c05a9d548dc179b, 0xa57a4a5657a8, 0x14af494825d4, 0xaf49482071, 0x2e4953ef68515c, 0x17042cb802289, 0x224155e01291,
0xbcbb0e8082351, 0x1019b0e8082351, 0x19b0e8082351, 0x10caf45b821c4, 0x8abb3bbe2649641a, 0x4cb5d0207c0f35d4, 0x46195e808274d, 0x2195e80821c4,
0x24ddeef8082351, 0x12cee31cb765c50b3627, 0x295e80821c4, 0x15e8082023, 0x80d875605071, 0x101b0e802071, 0x27edd295ce6811c4, 0x80af4906351,
0x12eef84023b0, 0x10765d2e03440, 0xa419951765c2d413627, 0x80af458510f, 0x1015e802071, 0x290daaf90c8110f, 0x1b0e80210f, 0x12af4906158,
0x255e80210f, 0x52586740d2b158, 0x15e80200e, 0x26596f42bf026023, 0x27a792db49482027, 0x74c392db49482071, 0x10f967653e4a45d10f, 0x4c392db49482027,
0x9e96f66c3995386c071, 0x977a4acaeead922c10f, 0xa46ebb37fe4a52610f, 0x265ecdb49482071, 0x4cb2db49482023, 0x64f42f253849482027, 0x1930e764e126fd65071, 0xfc99657084948210f,
0x64c39d93849482071, 0x4c39d93849482071, 0x64f4f253849482027, 0x2b7e5950cac8c9482154, 0x64c3929c24a565027, 0xc987253849482027, 0x987253849482027, 0x64cbd93849482071,
0x64f5e5384948210f, 0xac9965384948210f, 0x64cb97728c9482154, 0xc99653849482071, 0x4c3c9deb3204110f, 0x99653849482027, 0x15b0e76777dc1c82071, 0x1b0e76777c9482154,
0x1b2f6777c9482154, 0x15b0e6ef77dc1c82158, 0x400006a9d92a777c5950215e, 0xc987251c9482162, 0x2b60d9777dc1c820ac, 0xc99651c9482154, 0x987251c9482162, 0x27a59777c9528216a,
0x9c9e75dd7653e2acbc13125, 0x291554a056c595021c4, 0x47b5d2f653e2aaa8f31c8, 0x81397afbaeca7c5555021ce, 0x400008e9d552a777c5950215e, 0x1b5b306f6777c55550215e, 0x7c35b33c3bbe4ccc821c8, 0x99651c9482023,
0x9965bd08082027, 0x1f02b214aec9c2fa9382154, 0x132ca708082027, 0x9965b68082154, 0x2b61c9777dc1c82071, 0x2b659777dc1c82071, 0x132ca38082023, 0xeab7dc332fd6a8f5027]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked37 : checkPacket oracle packet37 state37.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state38 : {s : Snap // s = advance oracle packet37 state37.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet38 : List Nat := [
0x15bd2c9ef43ad48202d, 0x8359d29537aea4dcb850ac, 0x22e432484aa14dcb853154, 0x15931f7a11cd5fcf3154, 0x15590acace853158, 0xbc0d2c80a5315e, 0x2b263ef4239a4f3154, 0x2b263ef424a4f3154,
0x564c7de849482154, 0x1326f4eead59905162, 0x10cafc2556eac67c1ce, 0x976e1df7094a9af841c1d6, 0x976ebbbefaa48775d65caf0c1d6, 0xc98fbd08082154, 0xe98fbd080820ac, 0x1b535ffccbdc27041d6,
0x11aa14a841427041e7, 0x98fbd080820ac, 0x15930da708082154, 0x1593d29e65564a4f3215, 0x833ed0b80728e, 0x564f419c24a4f32a8, 0x1593f19cde5564a4f3029, 0x1d2ceef6eba15b0b31eb,
0x564c79c24a4f3154, 0x1d29cee10021eb, 0xac98f3849482154, 0xe98f3849482154, 0x2649ceead59905162, 0x2159f6655403a1531eb, 0x1379585e56dd54a13431eb, 0x131e7080820ac,
0x1dfd29e664fad504154, 0x656fd7f32fd6a946c162, 0x74c1accbc952821eb, 0x74c7c9b494822a8, 0x1590cfdbb84ee40aed2f6, 0x5460b2954caad2b2f4bce30a, 0x2b27a3ac8e139a4f3324, 0x774f47590caaacacaaca9a87d337,
0x2b27a3ac8e39a4f3324, 0x1d5baa96e190cfea554a15afc337, 0x1b155554b7032fa9039c341, 0x1593d1d647254a7ed337, 0x2b27a3ac8e4a94f3337, 0x2b27a5cb824a4f3324, 0x1505640a3bb337, 0x92feab29f7ffa41343,
0x472a537dc00291c347, 0x3a7a5cb824a4f3324, 0x22aaa800b351, 0x3a7a0eda4a4f335d, 0x21f75904b252ac502362, 0x8f5933d564737dcf3362, 0x32b215f70cbdcfeb54a7fc335, 0x43aaaae826a371feaa54ae0aade25e,
0x5255d0207c165338f, 0x2b27e4cb8239a94f3392, 0x92b215f70cbdcfeb54a7fc335, 0xb6554aa903fad0733ac, 0x135764294867c90733b0, 0x2b27e4cb824a94f3335, 0x2b27e4cb824a4f3335, 0x32a7ea0ac84e39a9464d341,
0x26368522a67cd033362, 0x2e34a9250a4e68e3e392, 0x2767e2ac8e39a4f3341, 0x4b25249d2100362, 0x3a7e4cb824a4f3335, 0x3a63eda4a4f3341, 0x40832ee76b237fd6a94d4343, 0xee965df455b77b528a9535d,
0x3ad719ddcd82a05392, 0x74b3a77b7fe4a4d4343, 0x7c5d6afb96ffa775010c392, 0x74c7db494822a8, 0xe98f1cb382341, 0x155b0dbbbe4a5c553343, 0x74f4ed1c04f3343, 0xe9e9da38082343,
0x74c1ecbc04f31eb, 0x564f41cbc04f3215, 0x74f41cbc04f3215, 0xe9e831c04f3215, 0x13c855540d34324, 0x1d3d0638082215, 0x74c3ccbc04f3029, 0x74c7cbc04f3029,
0xe98f1c04f3029, 0x1d31e38082029, 0x3e64fccbce700c1d6, 0x4c1ecbc04f31d6, 0x4c7cbc04f31d6, 0x5200be4bca1531eb, 0x10a14a775a0f57a5215, 0x130c2b2380822a8,
0x4cf5591c77282335, 0x327dbc8529086d06341, 0x1f0c852908fd00343, 0x17790a4cef73e4a7c13341, 0x13f803528535d, 0x20f0abbeac867f5af37592de392, 0x103cccabbeac867f5af9592de3ab, 0x103cccabbeac867f5af956de3ab,
0x261e47d5b94f33ab, 0x203a42e14ae863b0, 0x4c3c8e3b94f32a8, 0x4c3c8e3acf32a8, 0x1bf00c2d01335, 0x40b156c52c13341, 0x2dbb2a7493dfaeac33ab, 0x20915540a2cd3b9,
0x98791c04f32a8, 0xc80a1d58082343, 0x98f1c04f31c8, 0x40e1021005431d6, 0x46ddeefb82aeeabf852a8, 0x1bb2a7493dfaeac33ab, 0x236ef657df4929debacac32a8, 0x131e38082023,
0xfe8e0c807029, 0x5239f155b297c8b30ac, 0x1f0c2a2c8031c8, 0x1f2e5665e4a4f3281, 0x7cb935738494822a8, 0x1f2e765e4a4f3281, 0x29509afb764b2ba13e8732d5, 0x3e5ce9c24a4f30ac,
0x3e5ca859959c93281, 0x1f2e56477550c27fc281, 0x3769f756ac6c2a8, 0x1fd7c9da7c94822d5, 0x2b7edbb4fbbcb27fc377, 0x3e5ce8e4a4f30ac, 0xcfe967e6f43ad5282281, 0x106b2ae31b8425525d65dcf32d5,
0x1595718dc3277519dd674f32d5, 0x1f067e4e1d59a4f3281, 0x3aa990a4b276a9e532d5, 0x3e0d64e1d6a4f3281, 0x4eaf37a2caeeae92912d5, 0xfeb6d64e1794acf32d5, 0x8b737a2caaceae9291377, 0xf936b32f794acf3377,
0xeaa53aad94ad674f33b9, 0x7c1ac9c239a4f32d5, 0x7c1ac9c24a4f3281, 0x7c1e9c24a4f3230, 0xcad833f321fd6a946c154, 0x86b20940f802162, 0x15bd1d647d539a4f3281, 0x15bd1d647d59a4f3281,
0x1525d641f703faa9500c2d5, 0x56fc72771fea9cd27fc25e, 0x7dd555aab6e0af635042d5, 0x2b60d647d59a4f3154, 0x65320dc00291c25e, 0x3e0d647d59a4f3154, 0x7ec2c2d01281, 0x1d575b3653fa9507330a,
0x3e0d647d6a4f3154, 0xb41fd03ce30a, 0x2b7a3ac8e39a94f32f6, 0x56c1ac8e39a94f30ac, 0x15590aca9b80fc2f6, 0x7c1ac8e39a4f30ac, 0x4efb295b703ee138e91c362, 0x7c1ac8e4a4f30ac,
0x361ced3e39a4f3154, 0x369fd4aa4f3377, 0x2b616d3efa4b823ac, 0x369fb27cf33da, 0xaa8d24aaa7087341f, 0x81af69f156665615425, 0x15b0f5747b7a4f3122, 0x3238093427,
0x2b60f47b7a4f3122, 0x3e0f47b7a4f3122, 0x7c1e8e4a4f30ac, 0x106b2a952e832a74ace82122, 0x32b60d66f43ad5282027, 0xad83590b84735282152, 0x2b2a952e832a74ace82122, 0x5656c60832a74ace82230,
0xad8359384735282152, 0xf9271fbc725f5cb5230, 0x2b608f6f43ad718202d, 0xad835938473482152, 0x9ca8357b80742d5, 0xf83593849482027, 0x6522c9774735f29502d, 0x40f83591c735282152,
0xcad8fde9fd6b8c691c2d5, 0xad8fde9fd59b8c691c377, 0x56c1ac8f6d34821ba, 0x1375b3fbeac8dfc2731834269, 0xad83591c734821ba, 0xf83591c73482152, 0xad83591c94821ba, 0xf83591c9482027,
0x4609d8e39a96c15152, 0x419d8e39a4d4152, 0xaf83d38494821ba, 0xf83d38494821ba, 0xdab9c125a7086230, 0xaad83d1c95282268, 0x40001a8a71827637fb5a866c15269, 0x2b67ae8f6f4822d5,
0xad83d1c95282230, 0x139518261a807268, 0xf83d1c9482027, 0x1f06b27080820ac, 0x22aab654291cd041ba, 0x85b1f9e471d4fdc6c230, 0x5d60bd5505268, 0xa6414c89304269,
0xad8c1591c77282230, 0xad8c1591cd282230, 0x11abad5080012d5, 0x564a8ab6e91cf182362, 0x216c7ef1c755182377, 0x15b182b238082230, 0x15b06b238082230, 0x215165740a807268]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked38 : checkPacket oracle packet38 state38.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state39 : {s : Snap // s = advance oracle packet38 state38.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet39 : List Nat := [
0x8e55aaa1d505abd41377, 0x2f7f835240aa4d38a, 0x1f06b2380820ac, 0x360d753e33e421d230, 0x9d8e043fa5377, 0x82753e1e0ed38a, 0x1f07a38082027, 0x42d817938494820ac,
0x5e53f6d582230, 0x7ec0bca7c67482377, 0x56c3c8f6f4820ac, 0x2f270808c141f, 0xf8791c9528216a, 0xad8791c94820ac, 0xf8791c94820ac, 0xad8f384948216a,
0x1f1c734821b0, 0x1285b5342b201425, 0x22c2daa7c90c82429, 0xad8f1c9482071, 0xf8f384948216a, 0xf8f1c9482071, 0x15b0f27080820ac, 0xad8791c75820ac,
0x15b0f2380820ac, 0x1f0f2380820ac, 0x1505d40f616a, 0x20f6cb90a7c212731e8, 0x15b16a380821e8, 0x15b1e380821e2, 0x1f1e38082027, 0x835553847582071,
0xd83599780820ac, 0xcac8ebd31d411ce, 0x14e9ce9d42928c71451e2, 0x291c6a494613aec51e8, 0x364debf8c27582230, 0xd835928c7582230, 0x1b06b2518082230, 0x8e0f53e13acf3308,
0x219d39b33a85238023ac, 0x86471a923840823ac, 0x6c1ea7c27582308, 0xa76c1ac8e325e473436, 0x6c1ac8e395cf3436, 0x6c1ac8e3acf3436, 0xd83591c7582308, 0x2a19978645141ed93356,
0x10109aa1346680235e, 0x1b06b2380820ac, 0x41ac9c23acf3230, 0x41ac854613aec151e8, 0x83593847582071, 0x37654ea8a0faead411e8, 0x83591c04f3230, 0x106b23840822fc,
0x106b238082071, 0x107a7080820ac, 0x83d1c7582146, 0xd83d1c04f3152, 0x4d7c530d413650c1ea, 0x107a38082071, 0x85b1e7080820ac, 0x1b1e7080820ac,
0x11e7080820ac, 0x1b0f2380820e2, 0x10f2380820e2, 0x479e1d58082146, 0xd8f1c04f3152, 0xd8f978082230, 0x4cf7b5342b2012a8, 0xf86026402a6b2fc,
0x87b29638082308, 0x87b1e38082152, 0x1b1e38082027, 0x11e38082023, 0x19577355754aba15557073027, 0x544aac9c24a4f3027, 0x9a4864238082071, 0x5450ccc8e02390ceb0ac,
0x976f1dec0820e2, 0x13fd5665ee2cd40ac, 0x1526402f4146, 0x2a3dcaac9464a4b5152, 0x540caac94639a4d4122, 0x92fea0c807230, 0xa895593849482027, 0x665e6fb820ac,
0x2a35665e4a4f3122, 0x255d0292c80a53152, 0x547bd5928c04f3308, 0x540bbac9464a4f333c, 0x546ac9c24a4f3122, 0x21dd665e4a4d4356, 0x2a5bbdcb84248dcd428e, 0xa81d59384948228e,
0xa8d593849482027, 0xdab86501d565423eb122, 0xa75a9d6805328e, 0x2e35665e4a4f312f, 0x565bcaac9464864f335e, 0x13c6d6eac8f61cb551377, 0x8cc3eac8e486561551377, 0x5c0eac9464a4f3392,
0x46ac9c24a4f312f, 0x2e35665e4a4d4356, 0x5c4ae94648dcd43ac, 0x64276b2f672536ab215156, 0x17682b2f6a3246f6aa953da, 0x5c6ac94648dcd43da, 0x7c9280e15ceaceb429, 0x8a1d4c94668e0eb436,
0xb87b21928c95d9d74ceb429, 0x4295b2ba392bb373215436, 0x5b6a0c9655647257473215439, 0x5e09154124d43e, 0x12b65564a3243373215436, 0x2a5bdbba392bb37295439, 0x2ef1caac9464a4d4436, 0x5c3d93f97f192bb3ae92b429,
0x22806a483d00439, 0x5c0caac9464a4d42ed, 0xbd647755797d41429, 0x8a79591dd5418c1436, 0x295592b4321002371440, 0x107d0ba7ae86513, 0xa5565fcee190940f71440, 0x2ef1eac9464a4d4436,
0x75ca0557f5b900571, 0x65c0eac9464a4d4572, 0x5dc17b0c84e486741457a, 0x5c0eac9464a4d42ed, 0x8d593849482027, 0x10193849482027, 0x23ef646e2cf312f, 0x540a7646e15c695137,
0xaa81dd3849482347, 0x4fd5032d2b802356, 0x254ae8100b7fe3da, 0x2d956eccaeeac04d4343, 0xa81dd3849482137, 0xa8dd3849482137, 0x87dd1c551b8c1343, 0x8195d3849482347,
0x81dd3849482137, 0x21b28c9482259, 0x1093849482027, 0x36aeeb51a83e7555707312f, 0x25aaaa82103fa28f3137, 0x2a0756427257dc6d3259, 0x540eac84e48dc6d3259, 0x2a0756427257dcf312f,
0x55dc0a83ef53506137, 0x540eac8ca48dcf312f, 0x540eac8ca4a4f312f, 0x8aaaaba056c555502259, 0x2f7284ef747f3aa5ca531eb, 0xfbca55a91c50c932c6, 0x3e0756465257dcf31eb, 0x5dc0ee84f66e71b82215,
0x95e1e5552809c2b2, 0x96ab25590a53e483ed32b, 0x15592ac8756433e4830aed32b, 0x1f6aa92102d43ced347, 0x2ee0756427257dd653215, 0x13baac955207c9073436, 0x172ac8291c100a6572, 0x1b594c84ce328aaa5bf3fc37a,
0x20756465257dcf31eb, 0x1b5952c84c2e38aa957f3fc215, 0x40eac8ca48dcf31eb, 0x102c867c90873215, 0x7e5cc0bee84f61cf337a, 0x1d3b5371ef56427f5a565332b, 0x5a6e3deac84e4864f332b, 0x8cc3eac84e486565338f,
0x7ed4dde3338f61d273436, 0x640eac8ca4a94f332b, 0xfb8795594fdabf66c5337a, 0x40eac8ca4a94f312f, 0x40eac8ca4a4f3120, 0x25da53e4a4d0c12f, 0x250eee8e48dddc14138, 0x7c0eac84e48dcd4138,
0x81d5919491b82138, 0x2a35647b55a6e410e2, 0x201ea7ea8f1137, 0x2d94aaa952380213d, 0xb98650c867c90c821eb, 0x4dcb2630c84e4866cc141f9, 0x64add5919494821f9, 0xc81d5919494821eb,
0x2b6879e4b67568051f9, 0x81d591949482120, 0x40eac8e4a4f3138, 0x81d591c94820e2, 0x1791c67185120, 0xda810c8e4a4f3138, 0x745bc8e4a4f31eb, 0x810c8ca4a4f3125,
0x102191949482125, 0x810c8e4a4f3138, 0x102191c94820e2, 0x4dc2ecaa7c07452125, 0x540ee8ca4a4f3125, 0x1758ca5001138, 0x410ee8e4a4f3154, 0x40ee8e4a4f3125,
0x74ec6fe4a4d4154, 0x5c3293f0aaa8051eb, 0x321774abe4a4d402d, 0x5c69d94648dcd4162, 0x8195d1c94821f9, 0x81dd1c948202d, 0x56d3e4a4f3125, 0x95de15b5242b201162,
0x10291c948202d, 0x1091c9482027, 0x81d5997808202d, 0x1f03ab2380820e2, 0xaae95d46a9949564d6ccd2c108, 0x151aa03d500125, 0xaae95d46a993564d6ccd2c108, 0x546aca7c5b82108]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked39 : checkPacket oracle packet39 state39.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state40 : {s : Snap // s = advance oracle packet39 state39.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet40 : List Nat := [
0x81d591c5b82108, 0x1503ab213810821f9, 0x6e5540ee80bcfa525e, 0x40aa81d591c5682143, 0x15503ab2380a80143, 0x15503ab238082143, 0x21755a54a7cd0331f9, 0xa81d591dc58225e,
0xa81d591f4282143, 0x1503ab238082143, 0x2364b633b591cd2821f9, 0xc81d591ddc28225e, 0x32f19dac8e695261f9, 0x6409dac8fef2821f9, 0x1032f19dac84f61d4a6269, 0x87d740800126c,
0x2065e33b5909c054a6269, 0xb9aa161d95032ed, 0xc81d591dc5821f9, 0x81d591ddc28225e, 0xbdc03a12803269, 0x81d591dc5821f0, 0x8dfab238082143, 0x855dd969ded8fc0ac131f9,
0x103ab23808202d, 0x103ba3808202d, 0x116f27080820e2, 0x3e043238082108, 0x1027f238082143, 0x20432380820e2, 0x4aeff0e75550d3108, 0x205238082027,
0x563808202d, 0xac9c2697c130e2, 0x85ac9c2e15cf3108, 0x81cac9c2e2cf3108, 0x5d402ed143, 0x11d428e2c95c931f0, 0x201591c04b531f9, 0x19092aa1e6e25e,
0x85ac9c2e2cf3108, 0x20d3a3a8002b7, 0x11615938407c319f, 0x6455484553f5e4d2ed, 0x12bc08e6974142ef, 0x4c1d545d280f4308, 0x22c2b270808219f, 0x1b5a80d430a,
0x10b5938407c31ce, 0x3602b27080821e8, 0x56a33c9c2e395dc14329, 0x10b59384045d1e2, 0x216b2708082108, 0x52934203e8e15319f, 0x1b1c96545085eea7e835531ce, 0x15938404f30e2,
0xc875010b8eae61ce, 0x455938407c31e2, 0x92906640f0c1e8, 0x15938407c31e2, 0x2a4fdabde40f4308, 0x2159384d282329, 0x263c921dd2840f432a, 0x42b2708082071,
0x4c6177d5d45b1414329, 0xb813c94603a0fd2ef, 0x2b2708082071, 0x643ac80debc30e2, 0x891e8e3acf3108, 0x80ac8e4a7c131e2, 0x252d8d64055554d7467c2ef, 0xac8ee48fc13158,
0xac8e78fc13158, 0x1591c07c13158, 0x642f53ee2cf3108, 0xbac9cbbdc7bd5d7c0ae9c1e2, 0x2eaa59d0837d6541e9c2ef, 0x12fd9a101f47d553329, 0x9b697fb703e0643e9c32b, 0x3720b219f34a5ae9c1e2,
0x3720b219f34a5afc1e2, 0x101591c04f31e2, 0xbadcbbdc7bd5d56c0ae9c329, 0x564734a7ed2ef, 0xac8e694f32ef, 0x1591c04f3108, 0x4b353e694695158, 0x86a7c04d0c12f,
0x10b591c045d1e2, 0x216b23808213d, 0x100c9591cd282156, 0x400000b591cd28213f, 0x1591cd28213f, 0x2016b23808212f, 0x2b238082071, 0x12b831edc2aa013108,
0x2682cdec8dc58212f, 0x217a70808212f, 0x217a38082108, 0x1b1c04f312f, 0x3a708082108, 0x3a38082071, 0x40c9c24a4b53108, 0x40c9c24a4f3108,
0x81938404f3108, 0x1938404f3108, 0x8196e86de5aaa5cc832b13d, 0x87c8e4a4b5313f, 0x87c8e4a4f313f, 0x653e6fb820ac, 0x10f91c04f313f, 0x67dd55c3082aa3f5b6153154,
0x191c04f30ac, 0x32380820ac, 0x40e38082027, 0x238082023, 0x6424aa800b027, 0xbbec91b8502d, 0x26e156405bb071, 0x23802004,
0x97c2a780200b, 0x148273ed20100e, 0x148353c04f3023, 0x8034505b0ac, 0x5a2aa9407504108, 0x12c208418a00120, 0x9be153c04f312f, 0x565759e6fb8213d,
0x41584180213f, 0x325959d29f65b0873154, 0x8390a9e2aa4f3156, 0xbb8654a153c55504120, 0x8b0a9e2aa4f3120, 0x15c80a1590712f, 0x116153c04f3120, 0x5f2a992acaa4e2aae8355113d,
0x16cb64a149c9504154, 0x194ac9bebba9e2aae875113d, 0x8160c50f1154, 0x26e95931bba9e2aae875113d, 0x13d0775d4f155752f313d, 0x32dd0aca9e4cc8353154, 0x665ad5d3c0f3156, 0x26e95d0aca9e4cc873154,
0x5a02aa94007504158, 0x9efbc6a7bdd5752f301c, 0x10b53c04f301c, 0x6d21578404d4023, 0x22c2af08082023, 0x216af08082023, 0x1386153dc728200b, 0x112153dc728200b,
0x86153cb382120, 0xc8c061590713d, 0x112153cd28200b, 0xa8cf50614a6473120, 0x2b3e3d49e14a82f2b154, 0x4f64a9e398dcf315c, 0xfdca976004fe162, 0x52d24a149c9086197,
0x554764a9e11a9ae873156, 0x499383756ef821b0, 0x2b3e3d2a9e14a8f2b154, 0x2a6fef31a9e14ae8351ba, 0xba5278021e2, 0x4f64a9e139a4f3156, 0x4f64a9e39a4f3156, 0x9c1a9e398dcf3120,
0x5655a55d3c295044154, 0x4e6ba9e139a4f3154, 0x9c1a9e139a4f3154, 0x9c1a9e39a4f3120, 0x9c1a9e4a4f3120, 0x84a9e4a4f3120, 0x138353c04f3122, 0x10953c04f3120,
0xac82509e14a8e92b122, 0x9c9b53cd282154, 0x5775745eac156, 0x138353cd282154, 0x936af0808215c, 0x106af08082154, 0x15784d28200b, 0x100019494e92b15c,
0x2b1a830fd82ae92b1b0, 0x2af0808200b, 0x216a7808201c, 0x2a7808200b, 0x756ed54a07c55550201c, 0x43c18082023, 0x13bf0f545fb49aaad85120, 0x2690f545fb49aaad85120,
0x2693d53bf6935550201c, 0x42c1808201c, 0x67cf506eaaa481c120, 0x9cf506eaaa1481c120, 0x1035bbe2acc8613f, 0x2a73d53bf72135902120, 0x41808200b, 0x2d1c9f6f0c8201c,
0x19083a8d507023, 0x1fbd2ec01c0e120, 0x13b5bf7d95614ae873154, 0x4052909547808217e, 0x4073770214950418b, 0x55fc39e4864f31b0, 0x8b72a14558021ba, 0x254e9ef861495041eb,
0x6fc39e4864f3154, 0x3210e780821b0, 0x13c5b821f0, 0x14873c04f300e, 0xca8376a0c8c0695154, 0x742a1509d214a96c51f9, 0x290e7808200e, 0x29d04a0cc80991154,
0x15e825177c950331b0, 0x741318ab3e2aa89753154, 0x490f694851b0, 0x200fc04f31f9, 0x21e93e2dcf3154, 0x363ef81fc0b5161, 0x2901404f3154, 0x3e1e93e2dc7b1b0]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked40 : checkPacket oracle packet40 state40.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state41 : {s : Snap // s = advance oracle packet40 state40.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet41 : List Nat := [
0x7c61d27c047b13f, 0x5202808200e, 0x20e1ec38213f, 0xab829e39a4f3154, 0x80e77599f73c95041b0, 0x9a55badca53cd2821c4, 0xdc97642125b086215, 0xd829e39a4f3154,
0x40d27733aa1f0a2aa8f5231, 0xd8129e4a4b53231, 0xd829e4a4b53231, 0xfb810940c50f1259, 0xba8129e4a4f3259, 0xa5b2a5b7ac50b3130, 0xd8129e4a4f31b0, 0xd829e4a4f3154,
0xba8129e3acf31b0, 0x150fc1ea105231, 0x1b0253c04f31b0, 0x1b053c04f3154, 0x10f3c04f3130, 0x4a9950aba4802191154, 0xb532a7d9fd3c0b51b0, 0x2a172feb4761cb51b0,
0x8ba1d372d2264b51c4, 0x21e78082130, 0x406808200e, 0x6e54bb02e9c1fe130, 0x2be1dd9e4a4f313f, 0xf82bedd3a4d2821b0, 0x57c329e3acf313f, 0x7c329e3acf313f,
0x2d59f6b68201c, 0x8653c04f313f, 0x57a36ca0317e, 0x2bbba59d3d42c1318b, 0x253c04f313f, 0x2bed59e4a4f3130, 0x1397a117420118b, 0x3ed59e4a4f3120,
0x2d59e4a4f3120, 0x5ab3c04f301c, 0x2fdd3c95282120, 0x439e4a4f3120, 0x873c04f301c, 0x2b3c04f3120, 0x13c04f301c, 0x27808201c,
0xb42404f3120, 0x475bce040f3122, 0x1000c04f3130, 0x101404f3120, 0x404f3120, 0x47582122, 0x20018082129, 0x10078082130,
0x1573820001413f, 0x848082156, 0x808200b, 0x490600e, 0x101470700e, 0x8a0001c, 0x802000, 0x9df96aaa117fc6fe3ed004,
0x9a4b595953faa46ee5aed006, 0x9df872aabaa77950aa8dc2ed004, 0x4d25acea997d52beee5aed004, 0x52a02e5676cb3006, 0x9a4b59d53296a7aee5aed004, 0x2738035008, 0x11c1e5420cab2ef2d75300b, 0x83eea994b7597796baed00b,
0xa4b59d5328d2a7aee5aed00d, 0xa4b59d53296a7aee5aed004, 0x102b2e542001006, 0xe92b764d00d, 0x10669fd3f9555374ebeb63ed00e, 0x4ec0acace837778301c, 0x4d25aaaaac8ba6eeb5d96ed071, 0x269fff55555926dde565d40ed00e,
0x1968d4003071, 0x2696facea995bb2b3a5aed00e, 0x11263e56749bd16c3073, 0x41986d959d26f67436d53075, 0x642b795977c0b077, 0x10661e86743fd26d460ac, 0x1066fa154c8d3b3be815120, 0x170151aa0091122,
0x153c554ca947d2e9c91129, 0x4d2df59d532b467ba5aed00e, 0x23025570c2ae082075, 0x4d2df59d5329e7ba5aed00e, 0x52df59d5329e7ba5aed00e, 0x4198ca995950ea55033129, 0x1734c654cacac8f95033130, 0x20cc6fe0aaaac83779503313f,
0x2637f6aaaaac89795033130, 0xa5beb3aa653cd25aed00e, 0xe8309503145ed156, 0x2e6adbb96ab2b2e26564ed553161, 0xa85cb59d5329e7aee5aed161, 0xb852959d5328d2a7aee5aed00b, 0x85cb59d53296a7aee5aed00b, 0x85cb59d5329e7aee5aed00b,
0xcbcc064a87161, 0xa854cb555559242e02163, 0x5beb3aa653cd25aed00e, 0x5a35292903e17c, 0x2d1aa844cb83de17e, 0x26372d6754ca30bca94b53130, 0xb9a63d5565649bd1760073, 0x106692d565649b771760073,
0x419a4b559953fa854fcdbb3197, 0x131b96b3aa6519dcf7561531b0, 0x8c0a5cbe157056531ba, 0x2005d2e821c4, 0xb80826f5007e1e2, 0x854b46baaa62ee9744e1e2, 0xa5beb3aa653cf74b531e2, 0x5a355080b83de17e,
0x106692d57554c7bd05760073, 0x131b96b3aa6519dcfed6153073, 0xebd428caa651854de6ade1eb, 0x14b7d6754ca369a4b53073, 0x173415565641e9e5b601eb, 0x833496abaaa62ee9ed7601eb, 0x9a4b555d532f9ee9ed7601eb, 0x14b7d6754ca79a4b53073,
0x542e5aaacaa98e705651e2, 0x9376aa52a42a6021f0, 0x13b7d55754ca33975651f9, 0x5beb3aa653cf74b531f9, 0x276faaaea994670565259, 0xb7d6754ca79a4b5300e, 0x2b38035073, 0x9965d990ea8f4aac931f9,
0x2696af54ca34a9a4b53140, 0x8153b77c253790ed8f51f9, 0x41a85da7599282b2a773a4ed259, 0x20d4204201268, 0x153b77e554a6e2a9a4b531f9, 0x2b6af54ca34a9a4b53140, 0x407aa5370fa5aed1f9, 0x16af54ca5a9a4b53140,
0x2d1a80e9563de259, 0x16af54ca79a4b5300e, 0x10000064a49005140, 0x3360007ed282, 0x32130dbba91abed289, 0x2173aa63d4c6e33bed291, 0x168e754ca5a9a4f3291, 0x16af54ca5a9a4f3291,
0x96c0005d292, 0x10b974c6577f26527ed2ac, 0x2042e5d31954ca4ca49732ac, 0x16af54ca79a4f300e, 0x1770095291, 0x10e40004ed2ac, 0xe87b72805532b7, 0x8000b6560ed2b9,
0x87b72805532b7, 0x87b7009532b7, 0x4e5064263d4c6e33bed289, 0x9564ee642653cd233bed161, 0x168e4272dc396de17e, 0x2d1c84ca79a4f3161, 0x274c82b32254c6e7e9c17e, 0xb85ad9596860822ba,
0x2d584ca79a4f300e, 0x466000161, 0x2b17a652d4d25aed17e, 0x10df842aa3c6a7aee7ed2ba, 0x21f795ab71abcaac5d2c6, 0x1d042bfd2aaea4dc6faa6b2ef364d2ed, 0xe86833a5ded2ef, 0x15f893296a7aee5aed17e,
0x2152ac732ba, 0x4360d47b645ed2ed, 0x83d2900f4ee8228f, 0x15f893296a7ba5aed17e, 0xe8ea10703529a, 0x96c5d2f1, 0x41ea6331ba5aed1f9, 0x20e652d4c6e5aed004,
0x20e652d4d25aed004, 0x86de4995bb2b2ee5aed13f, 0x10614a6540d765df56c1317e, 0x21b0732b467aee5aed13f, 0x10dbc932932b2ee5aed1f9, 0x21b07329e7aee5aed077, 0x2b07329e6b2ee5aed00b, 0x2b07329e7aee5aed00b,
0x86cf55d5faacaa9945ed077, 0x1055530c3608213f, 0x2b07329e7ba5aed00b, 0x86c1cca4ca94b53077, 0x560e652656ecb53130, 0x560e653cd25aed00b, 0x5a0e652646e5aed163, 0x20e653cd25aed004,
0x436f2a85b1abcb85300b, 0x21baaa66aa6746d3163, 0x36ef0d0eaec851f9, 0x81df1c9a657154d65e9515f, 0x560e652d4d674b5300b, 0x21bf055478d4ddddd65315f, 0x560e652d4f74b5300b, 0x1748001a5315f,
0x6dfb2a0152851f9, 0xac1cca5a9a4b5300b, 0x560e653cd674b53077, 0x830a532a3d576774f31b0, 0x21bf085543e5dddd6531e2, 0x560e653cf74b5301c, 0x4184a854ca555d05653077, 0x21b78542a6527e55d6532f6,
0x2b78542a6527e55d6532f6, 0xac1cca79a4b5300b, 0x2d78542a652d4d65dd6501c, 0x20e652d4f74b5301c, 0x41cca5a9a4b5301c, 0x42cae526775653130, 0x105ab8d05652f6, 0x1294d395042fc]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked41 : checkPacket oracle packet41 state41.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state42 : {s : Snap // s = advance oracle packet41 state41.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet42 : List Nat := [
0x41cca79a4b53004, 0x4e5054a63d4d674677300b, 0x274c8d73e5bace8201c, 0x272ac9a652d4d674677300b, 0x3a7a944cbbdc82308, 0x27a94c32ca9b8c973289, 0xb8f7d73fedd182308, 0x20e652d4f74f300b,
0x41cca5a9a4f300b, 0x1196c00096289, 0xba8c57280f504308, 0xcbc0a4a8730e, 0x1bd585cab205cadd82324, 0x41cca79a4f3004, 0x560e654aa674b5300b, 0x21b3d547afaadb85300e,
0x103fa7a854cad7959182163, 0x560e652d7f4b5300b, 0xac1cca5aacb5300b, 0x2a1532a5533af2ad32c6, 0x2d56d83518f550943329, 0x20e652d7f4b5332a, 0x41cca5aacb5300b, 0x25b84efd2542a49c32a,
0x1342df72e98dd03332b, 0xadc31f8233c, 0x21b3d674c3bd9cd813341, 0x4dfd2d5557409ed98cd53343, 0xfe96aaaba0ddece6cd53346, 0xca9ea125901347, 0x560e6526ce74b53341, 0xb9b6f4ca81dbbaabd841314d,
0xd8612de554e5fd8542a95332a, 0x292dbb4a1380e6f3346, 0x6c30b7de54a6a5cbd8542d5334f, 0xdb957e082352, 0x4d0a52d535092eaaeefed5332a, 0x85296a9a85baeaafbed5332a, 0x2685c69950a995f6eaafbf67334f, 0x4360e653ff4b5332a,
0x153567a854ca4d9c6d3353, 0x5cdf74ceca81decb8b3355, 0x3a6f2cace8377f03356, 0x1fd2d5557409ebaa8cb53357, 0x7f41ccab2c8cb53357, 0x13560e653ff4b5335e, 0x133d6b2a854ca4da8c6d3362, 0x560e653ff4b5332a,
0x20e653ff4b5332a, 0x6dc0c954ca4d994f3341, 0x86c1cca7acb53197, 0x26fe96aaaba3ecee4d531eb, 0x1550a3317a0ddecb7695343, 0x3fa0e6526ceecb53343, 0x2056b2a854ca4da8c6d3353, 0xac1cca7acb53077,
0x408419dd30e1283197, 0x81b3d42a6526f6cf3343, 0x10c3a06a6526e56cb5357, 0x41cca7acb5300b, 0x86c384e5aa9c97300e, 0x1fd3d4a652e4e74973077, 0x102b3d4a652d7f4f3163, 0x2b3d4a652d7f4f3077,
0x1908096c676163, 0x567a4ca5aacf3077, 0xac1cca5aacf300e, 0x6c1cca5aacf3077, 0xadc0bd5052c6, 0x10416a80093329, 0x21df1272d56f4f332a, 0x41cca5aacf300e,
0x1fd01c13077, 0x1342194826525d6ddfc1314d, 0x210ca4132b75d6f7c1314d, 0x215d94826525d6f7c1314d, 0x86c1cca7acf314d, 0xfe9ea1532b76ce77c13164, 0x3bf29529bf8612831fb, 0x83f74ceca81abecb8b32f7,
0x2b3d4a6568ff4f3164, 0x2b3d4a653ff4f3164, 0xe9ab3861283253, 0x643668062f7, 0x1737dd2aaefb3a60776d542ad3032, 0x1fd38132b76ceec973032, 0x1fd38132b76f6c973032, 0xac1cca7acf3032,
0x8ec1cca4d9c97314d, 0x10b836164, 0x41cca7acf3004, 0x23420e656fafe8200b, 0x37634ca87f59530600e, 0x86c1cca5afe82032, 0x40ac72552981e6b044, 0x560e656fafe8214d,
0x815acaa5300941fb, 0x107fa78f975f06253, 0x9ba4b2a12a03429b, 0xac1cca5afe82032, 0x1583994b5582032, 0x80001cd2800114d, 0x10cc03ce85253, 0x10414aa800730f,
0x15298c12f432a, 0x4367a94c3ef894341, 0x74de504cadd04d4343, 0x1074aa82d410034f, 0x24a4a549406682353, 0x1d31a554c395542a19fdfdd0ac85355, 0xac1ccad1fe82357, 0xac1cca7fe82341,
0x86cf52987d074357, 0x150ee0852e519cf7ef435e, 0x2e6fb955574132b74f7ef41e5, 0x1583994f582032, 0x2783aa854ca58f7d411e5, 0x6c1cca5afe8200b, 0x6c1cca7fe8200b, 0xd96aaa10150d8c100e,
0x806656e83ef41fb, 0x81dbd599254cafb3d822bb, 0xd83994f58200b, 0x43a0c1fd7f4d4341, 0x41cca5afe821e5, 0x41cca7fe821e5, 0x5655508096cd4343, 0x8741ccadd04d41fb,
0x83994f58200b, 0x4e14c8407504032, 0x2f284aa809fa4aad31e5, 0x852aa10e9830a9acd9821fb, 0x42990caa809fb8caad31e5, 0x9b6ea5555d081f566f32bb, 0x42bb2b3b2abe17d7f7c131e5, 0x83b5416a08b31fb,
0x10a4dc3aa30550c13346, 0x136dd4b2ba1013eb9413353, 0x42bb3bb2abea07d7f7c131e5, 0x8576532abea07d7f7c131e5, 0x1704f7bb201b75953073355, 0xb6cf2a639512159531c13357, 0x16dd954a0b6e350435e, 0x47dbbd959d05b75953073355,
0x1704f7a52a89b759531c1335f, 0x1000486c21a8cd1a9ac8b32ed, 0x400121b5955466bacaf8b32ed, 0x5cdb3ca98e5574c7595555531c13355, 0x1342bb2b3b2abe5caaaaa9eac132bb, 0x42bb2b3b2abea7aaaaa9acac132bb, 0x42bb2b3b2abea7aaaaa9eac132bb, 0x10004843267d518f5350c13355,
0x2a0b08d43357, 0x400121b59557d41aaaaf8b32bb, 0x200090d9eabea3d7f4f31e5, 0x400121b3d46a3d7f4f31e5, 0x1b06a90052bb, 0xd9ae7280732ed, 0x1dbd90542617d7f7c13355, 0x4ce90574d741ed5335f,
0x20048b7ae1f5a8d4a9a7c3362, 0x9b7694aaaafa87a15350c13363, 0x8b254c86557d56ca955350c13363, 0x100245b186532abeaaf6a9a97c13362, 0x2001b7a7f72a8d4a9a7c3363, 0x8f674aaecaae9a8e502d5335f, 0x40036c6bb3bb2abeaaf6a9a97c1335f, 0x40036c6bb3bb2abeaaf0aca9a7c1335f,
0x20004d9eabea3d7f4f3355, 0x40009b3d46a3d7f4f31e5, 0x854a9955d352b765677c13355, 0x5660208235f, 0x8be2aa407d00362, 0x47d96b640053371, 0x10dbd75540f65df4f31e2, 0x10db46aa3d765df4f317e,
0x10d835f52b76774f317e, 0x10661aa554ae525d6f4f31b0, 0x4360d4653ff4f317e, 0x4360ce53ff4f317e, 0x8ec1a8ca4974f31b0, 0x360ce53ff4f317e, 0x4365eac9dc81e8121b0, 0x112aa6eb3b26aaf87721ba,
0x1b5750676dfd21aaaf87531e2, 0x1b02fe93ff4f31e2, 0x361253ff4f317e, 0x20c21990c825d6d42de1e2, 0x9d9212a003a531e5, 0x36484a8f928fa153259, 0x10000e0c21990ca815fd4a0de1e2, 0x10000242194caaf81a86fc131e2,
0x854a9955d352b7656efc13129, 0x854a9955d352b767efc13129, 0x10a9532aba6a5267efc13129, 0x4000090aeca65574d4a786fc13129, 0xa89b3d57c0d4fd42de1e2, 0x4767aaf81a86cf31e2, 0x57c0329a94995282259, 0x10b29a95bb3f7ed53259,
0x100001d4614a6a5267efc13259, 0x10ba413346, 0x6c1a8ca7acf3129, 0x6c19ca7acf3129, 0x4365ee9dc9a08321e2, 0x55cdd2b5cb2d812259, 0x20000001ba93aabb277279ecf32ed, 0x3605fd4a3ecf31e2,
0x6c24a7acf3129, 0x419cda4b201d90317e, 0x1751a816f41e2, 0x4e5d5259909d07417e, 0x32f2796ca856ababd41353, 0xdacbaecaa6574d434aab86f4355, 0x2bb2a5955d351ebfbef4355, 0x2bb2a5d5f55096bfbef4355,
0x56432c94d43bb98dd65377, 0x6c1a8ca7fe82355, 0x2a3d7533f7cd52377, 0x159eb3fea61eacd437a, 0xac1994a1eacd437a, 0x1b0b515640f52380, 0x36d3d66c6a0aef894380, 0x6c19ca7fe82179]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked42 : checkPacket oracle packet42 state42.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state43 : {s : Snap // s = advance oracle packet42 state42.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet43 : List Nat := [
0x1b12aa6eb3b217f4b721ba, 0x5b213aaa154b54d55ea4d355, 0xaba8321d555d550a7bbea95355, 0x173dad9210aa8542a9cd4380, 0x1b02fe93ff4d41ba, 0x964eeee40f4d52355, 0x4365bfa864c3538a55238a, 0x6c24a7fe82179,
0x9c2997b9550328ea3e1ba, 0x4365aaaf83acd417e, 0x2b206b363d437ef41ba, 0xa547ab29d55b570608c12f6, 0x566f655aabeab21c37ef42f6, 0x8ec69555040a86c69538a, 0x33692c924eccd8238f, 0x5f669cad87391,
0xaaae94d3d0d41392, 0x6cf55194f58217e, 0x86cf5394f58238a, 0x547aea6786cd52377, 0x2ab4decabfaaea542954e4612b3a9, 0x6cf5394f58217e, 0xd83394f58217e, 0x6452ce9557a075377,
0x964eed5e42a4cd5238a, 0x2ab09690a854df0353a9, 0x292ac66023ac, 0x7ec62a45264a953b0, 0x96696452c873b2, 0xd8494f582129, 0x27390972b2032af2f4aed179, 0x9ce574b959f38abfa7ed179,
0x4e63a6421280317e, 0x1fd2d5564a127f4f3179, 0x1d2d5564a127f4f3179, 0x263a964215080317e, 0x20cfb27acf3179, 0xafb80f99382205, 0xe856a9aa865c3b9, 0x819ba8540dd373023bf,
0x13b3d2d5574ba2afe82205, 0x192e490013c2, 0x2767a5aaaf8c0afe82205, 0x657f5ca955350d413da, 0x13dd2d557c6057f4f33e4, 0x32bfae6aa9acad413da, 0x191f4a05caa9c8b33f1, 0xc82e94f2bfae4aaabc8b33f1,
0x1fd2d557c6057f4f33e4, 0x3a59a52374f33f1, 0xaed9972bfae057f4f33f5, 0x2000bdd2d557c6057f4f33f5, 0xbaad8f6643ba5d0554d65ed33fa, 0xe94075955053ff, 0x40007d2d557c6057f4f33da, 0x4e54af5dc3775823e4,
0x1254a4a8b5043f5, 0x1398e42aabe3725ff46d33fa, 0xe972be373ff4f33da, 0x12e4e53ff4f33da, 0xe8b3a9aa865c3fa, 0x8f950d9552833ff, 0xca9a2a9aaf9413fa, 0x8d4b3aaaaa0eb656dec6d341a,
0xfe9ad2b22ac50241f, 0xee96aaba5d2855d5d540de421, 0x1d35a56425df968f3425, 0x10e02a150aa7e7c92b250cc4009, 0x6cf43955098f6d76dde6ec53261, 0x408655415ea5eb2531e5, 0xee96aabfae054fecf3261, 0x1dd2d557f5c0a86cf3261,
0x3ba5aaaf8c0a86cf31e5, 0x9dca654d6cadf941261, 0x1d2d557c6054fecf32e1, 0x3a5aaaf8c0a86cf31e5, 0x46a6390aaaf8dc970d8c1261, 0x1d2d557c6e786cf31e5, 0x3a59b8d23ecf32e1, 0x25c9ca7acf31e5,
0x2000bdd3d5654ab22afe822e1, 0x11820c80933da, 0xe93ab29592ccfe9c13fa, 0x40007d3d5654ab22afe822e1, 0xe8b54a82a053fa, 0x20ce53ff4f32e1, 0x112f2a2815285418, 0x151540a7e41a,
0xbbca8aa770a85523ac421, 0x419ca7acf3179, 0x1d2d55554a157f4d41e5, 0x89559d99d50840f42e1, 0x3b2aabab2b2a108abfbeab43fd, 0x13d4fb25afe821e5, 0x19055432280f43fd, 0x2e552cea941974d4425,
0x13d4fb27fe821e5, 0xcacdcb655540657d6ae6425, 0x5f4ef55432aaa1537f472a90d429, 0x20cfb27fe821e5, 0x2fb2b3aaaab37615437eab42e1, 0x1d3d66d74386cd42f6, 0x3a7a8d74386cd42e1, 0x641550eac854df1d412f6,
0x40be9cb2aaa1517f6e3fd3a9, 0x419f64f5821e5, 0x25aa9ca5acbe82205, 0x425aa9d6ca19509894221, 0x25aa9ca5afe82205, 0x749751a871cd4221, 0x1b29557aee1bbacd42e1, 0x27a9ca7fe82205,
0x3a5855f5c08f4d4363, 0xe9732aebe057f525437a, 0x1d072aebe057f525437a, 0x5f4f504f43a9, 0x419ca7fe82205, 0x204ee800fa1c537a, 0x1d2d547ae4ca86cd43e4, 0x22f4a5595952edea8e76d73fa,
0x1000001e6e9ad2b22ac50313fd, 0x4ec2a5595952edaca84e7729913fa, 0x74d69591572d0313fd, 0x13d2d546b2e3d96cd43fa, 0x26810ca8a75d0c96153fd, 0x3a5aa8d65c0a86cd43e4, 0x3a7a8d65c0a86cd43e4, 0x3a7a8d7c0a86cd43e4,
0x4f5394f582221, 0x83394f582179, 0x4000017567674155719411e5, 0x1953594dfd2e2abce8c1205, 0x42aa66806221, 0x2a52e82501261, 0x13d73a5afe822e1, 0x2760a94a6adb9bc138f,
0x40055740f085d003e4, 0x20006ecb407a2b3fa, 0x2127aca5afe82205, 0x27aca5afe82205, 0x27aca7fe82205, 0x3a58554f5c0f4d4255, 0x23abaca5542f6aa1502bfa6fd2a8, 0xca9755757742a69c6dd2e1,
0x424a7fe82205, 0x4f595c95821e5, 0x1d792997ecb2d822a8, 0x29d552aa97554d97480380, 0x15d552aaeceaa86372a80380, 0x4000000b252a2c8254338f, 0x57556764cbf65a86d7c1185, 0x964eed5d542a4dc7380,
0xa9dcc94cbf65a86d7c1185, 0x4f594f582185, 0xb954aea68061e5, 0x8494f58200b, 0x1b306aaa03600129, 0x106a1013187185, 0xca9eaa03187205, 0x572aab2a908f9528c12a8,
0x12800dd033380, 0xb5e64fee6b433d38a, 0x1d6bcad4a6b433d3fd, 0x74b5a9495681410, 0x74b5a9491f81252, 0x646bb23bff8141f, 0xbc3abff81425, 0x74395a94d1d813fd,
0x80b476426, 0x3a5a9d4a6ff81252, 0x74b53a945f81252, 0x9d5764770ac8142e, 0x3a5a9d764d6813fd, 0x74b53aec84813fd, 0x7cb3aa9495681436, 0x1f2ceabb26ff8141f,
0x25a9d764d6813fd, 0x4b53aec84813fd, 0x96a75d00813fd, 0x4939394d68138a, 0x119f77d605ded41f, 0x75dae6737292bfe1ded42e, 0x200000001b4b4381, 0xcadf764a6ff81438,
0x1d0dcce6e5257fc33d42e, 0xe86e6737d9257fc4d42e, 0x1d0dcce6fb24aff8142e, 0x1d24ce6fb24aff8142e, 0x1d2774dca4a8744d43e, 0x3a4ee9b94950e8143e, 0x3a499cdf649568142e, 0x3a4ee9b945968143e,
0x3a499cdf64d68141f, 0x1f70d26fb26b44d42e, 0x1907764a6ff81438, 0x124ce6fb24aff8143e, 0x1f2526fb24a8744d440, 0x2499cdf649568143e, 0x124ce6fb26ff81440, 0x1f2526fb23b8744d443,
0x3e4a4df64770e81443, 0x2499cdf64d68141f, 0x9bca585e44d43e, 0x4f5c15644d443, 0x49339bec848141f, 0x857644b5c643e, 0x4b1a9d9b804e372445, 0x4b55e85681516,
0x217dfecb2e81531, 0x5cb528dcb31e81147, 0x1f1fdde55c7e8117a, 0x9743d04531, 0x4b55e82e81147, 0x96abd0081147, 0x4b3aa949568117a, 0x2fe054a3ede8113fd,
0x2fe7b0a94770e811410, 0x253deaa94d0e81141f, 0x4b91a94d681436, 0x96ab0168117a, 0x96ab0681147, 0x132b8cf68117a, 0x541901081252, 0x9e571858117a]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked43 : checkPacket oracle packet43 state43.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state44 : {s : Snap // s = advance oracle packet43 state43.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet44 : List Nat := [
0x9eb1858117a, 0x2e1a96764950e8141f, 0x137d3be6744d436, 0x170d26fb3e977381516, 0x1254a6fb26cce81436, 0x2e1a94df64d0e8141f, 0x24a94df64d0e8141f, 0x8000000030286b57381436,
0x2b383554d, 0xb86937d9f5aaa44d564, 0x2e1a94df6495681564, 0x5baa592a803569, 0xe92a5f5c8156b, 0x3f60b2ad8c9753572, 0x2e5f49becfdfbaa44d42e, 0x2e1a94df64d68142e,
0x24a94df64d68141f, 0x27257dcb2585e44d42e, 0x49529bec848141f, 0x9e570681516, 0x2ae1d64aa49546d564, 0x5c0674855433d573, 0x5cbea59d374fba8644d564, 0xb86a555d94fba8644d2ef,
0x82e500afd95a12b564, 0x170d4aabb23bfbc812ef, 0x170d4aabb23bff812ef, 0x54beb5055564, 0x2e4af42ff812ef, 0x170d33b3e970ac81572, 0x2e1a955764d0e81572, 0x5c95e856811aa,
0x6452aa94d6812ef, 0x533763bfbc81438, 0x1254aab766ff81438, 0x4f580ff81438, 0x9eb016811aa, 0x9eb0681147, 0x3ae33f59d9d1554eeec0ed17a, 0x2e1afbaaecb554eeec6d1aa,
0xb86beeabb3e92ac821aa, 0x7526b6b3aaba2aaaaad8b32ef, 0x170d25fcbc9b33fd, 0x7527eb3aaba2aaaaad8b32ef, 0x92a555d96aaaaf83d2ef, 0x1254aabb26fe821aa, 0x12da5aa1052ef, 0xda95a082d438,
0x26955764d5821aa, 0x9febfb8e75549d0dd813516, 0x3ba4ee967329c5356b, 0x13fd728e7554a0a9ddd813572, 0xb5cbeb3aaa5f1a9ddd8ca056b, 0xb86b3aaa5f495645d56b, 0x170d67554be92ac8256b, 0xfeb9473aaa5036ae67ed516,
0x75cbeb3aaa5f355cc5d516, 0xb86b3aaa5f356453d516, 0x269554a6fe821aa, 0x4d2aa94d5821aa, 0x20009745d56b, 0x21a056c08c2d572, 0x20aa71aadafaad5c2cab573, 0x2d72fafb9becffaa9955c73d575,
0x4b5db538d56d7d56ae7fd573, 0x3ba7db538d56d5e556ae69fd573, 0x15512aa2d40657a, 0x3ba7db53beaadabcaad5c92ab573, 0x2d72fafb9becffaa9955c6d17a, 0x5c35f737d9f495645d148, 0xb86bee6fb3e92ac82148, 0x15076a533ada9ab27ed17a,
0x2e5f5f737d9f355cc5d17a, 0x2e7d529b9402ed573, 0x5c35f737d9f35645d17a, 0x40793b6a2e86575, 0x19b1cdff76d654d557e54604eba5331, 0x171cf5cdcbe6a86148, 0x2264a694a786564d17a, 0x2aabaafb529556d5e55a6e7fd331,
0x2e9253251d326fd361, 0x2abaa4afbcecf9e726fd17a, 0x2e5f5f737d9f3ce45d17a, 0xadc72c924c83331, 0x4d31c94d0757b, 0x112baa0565755ed2c5580, 0x98fd503aa007584, 0x154b97d657540aa9ec653d58c,
0xb5cbeb2baa56aa9ec0ed58f, 0x16b86b2baa56aa9ec0ed58f, 0x100001e042900559d, 0x32751aa0559e, 0xb5c795d550b5567ecb1d58f, 0xf8c6d0075a1, 0x322c8556dc1590365a3, 0x9b2baaa137d6491d5a9,
0x231bdac854fd2e8a05ab, 0x43ab7d9481532ba8135ac, 0x8d3f2155b075ff45565ab, 0x9b2baaa137f491d58f, 0x14daeea815143b605a9, 0x5c795d52b547fdbb35a9, 0x2d72facaeaa81504b0e5ab, 0x2d2565755420ac954b0e5ab,
0x80001e1c180f0e5ae, 0x9b2baaa137f49658f, 0x13642ab6e686c91d5ab, 0x5c795d528f9fdbb35b0, 0x2fe94a8931ac84e05b1, 0x171e5754a686c90e27c, 0x4d3594d0727c, 0x5db72baa51f3e0ed57b,
0xeb8f2a5b71d42ee2ded58c, 0x171e5755425b491d57b, 0x8c6bed00758c, 0x8235fd0f8c2a0558f, 0x20000062b45007368, 0x13adeea9742a0558f, 0x7d769528055a3, 0x1917754a59645d5ab,
0xc8bbaa56f8745d58f, 0x645dd52b7da4dcd58f, 0x191642ab6e9185dc5d5ac, 0x207d07a0825b3, 0x1365755425b491d57b, 0x5c795d52b4bfdbb358f, 0xb8f2baa52db6a0de58f, 0x173dacaea83aa075a3,
0x8250a4152e835a9, 0x400000739d754a3a644e5ab, 0x1d24b0b855ac, 0x4ea1a9407e5b0, 0x64595d52b7da2dde5b4, 0x9a61b280557b, 0x1b3895158f, 0x176bd54ab345d5b4,
0x17980792814135b8, 0x5e601e4a05ded5bb, 0x5c7370a94705d516, 0x40000001a07a8f0c825c4, 0x974596a4342d5c5, 0xb8e6e152800d516, 0x40005b9d3aa9d0da656535cb, 0xb8e6faa9d0da644e5cb,
0x5c7370a97436025cb, 0x171e42aa12caa99e45e5cd, 0x5c7370a95b6025cb, 0xb8e6e1528e025cb, 0x100000001ed0ceaaa85217825cd, 0x5d7b3aaa5064e764252e5d1, 0x5c7370a95a07173, 0xb8e6e152805173,
0x171dfd55423a8745d243, 0x5c733a947283d243, 0x17981771cb256f8e4c53d2d2, 0x5c733a94705d243, 0x5e61d2a12aa945504d2d2, 0xb8e6752800d243, 0x80000000e125950814132d2, 0xbda2b472ac823a6,
0x100000001c24b2a1d0ab8bbb3516, 0xb9c2feaaa16da85657603a6, 0xb9c2feaaa16da8565653a6, 0x2e399d4adb2a863a6, 0x5c733a974285516, 0xb8e67528e5003a6, 0x171d2a0554cf23dde576, 0x20000000f9530614aa84709cd158e,
0x80000000f71caaaa16d9ce452e576, 0x80000000f71caaaa16d9ce44e576, 0x2e399d4adb486576, 0x5c733a95b602576, 0xb8e67528e023a6, 0x800000001876feaaa1056b24bde2d2, 0x20000000f90ce16a84f5900576, 0x2000000006edb7f5550b74f27de2d2,
0x20000000cd90ef5edaa1d995fd00576, 0x2000000006edb7f5550eeae9e44e2d2, 0x2003c000015daeafeaa5064e656490e50a, 0x80000000eefaa955d2aa85434c6150b576, 0x2000000006ed757f552b74cb2e4de50a, 0x5c733a95a1e02d2, 0x1b09247c861550a, 0x10ea3545ac82576,
0x5c733a95a072d2, 0xb8e6752805173, 0x3229554a3ab45d243, 0x320954a52a8b0c8712d2, 0x3229554a5b45d243, 0x9a6752805173, 0x2e1a94add570d83243, 0x170d4a6fb239ce45d17a,
0x170d4a6fb23ab45d17a, 0x204000cc83912d2, 0x200000000cee5959d3729f2baef3d3a6, 0x102f5080f086516, 0x43d425902a787c2d58e, 0x4000000f1212d0075b4, 0x2000000028d6dcb2bee6e53e57453d3a6, 0x1b2a841243cc865cb,
0x25933292830c845cd, 0xb9466b2800d3a6, 0x1682ab6741292b5d1, 0xb8e6b2800d17a, 0x9e5212ca920f5647d3a6, 0x5ed06c94f016573, 0x2f3186ee9b940b3d5bb, 0x17941d56ee9b940b3d5bb,
0x964d7d754b2bee6fb2784d3d573, 0x12c9afaea9657dcdf64f081d573, 0x26bebaa595f737d92d655547d573, 0x19054a6fb258745d573, 0x9a6b2800d17a, 0x14a9a6b28b00148, 0xdaac9d5e5569, 0x9a6b28b00148,
0x1254b3b234e44e243, 0x170d4b32b20b6c4e27c, 0x56328e5705e569, 0x9a6b2805148, 0x139dacaeae81ac82173, 0x232d564100117a, 0x212c8ad300243, 0x5c3530d87a8627c]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked44 : checkPacket oracle packet44 state44.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state45 : {s : Snap // s = advance oracle packet44 state44.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet45 : List Nat := [
0xab8351aaa083573, 0x5c730d87a8627c, 0x2b20acaea81550bd8357b, 0x190565755645553d81357b, 0x400001d640aea9aaa08358e, 0x4d30d87a8627c, 0xa55c3595d5d6caa85dd4b6580, 0xb86a61b02f005a3,
0x14dacaeae860e825bb, 0xb86a61b0f005a3, 0xc82b2baab22bf4f35d1, 0xb4fe950075d2, 0x2b22eeaa8153ba8358c, 0x322eeaa8153ba8358c, 0x92a61b0f005a3, 0x171e556664551c965d1,
0x82ea05d2e825d3, 0x6756df32aa90015d4, 0x12ab8cb2abab21e95dc965d6, 0x98f21557ef8dcf65d9, 0x131e42aa5f8dcf65d9, 0x1571e55655640ddc965d6, 0x11b8b333ab24a9dcf65db, 0xbb8dfe665564305dc965d9,
0x171e55655640ddc965d6, 0x1d05a825d9, 0x9a61b0f0027c, 0x170f54b22aaa64b65a3, 0xba6d65755643b4aa8435db, 0xb86b2baab24b6c965db, 0xa5ea0f33aa8435de, 0xab8f2baab24b9ec965d4,
0xab8f2baab24b6c965d4, 0x5d3f2baab24b9ec965e3, 0x20e43321f954f65e7, 0xb8f2baab24b6c965d4, 0x10000075917755645552ac8435db, 0x1000005793fc855429cfc8435e3, 0xc8b2baab22aaa64b65db, 0xac8b2baaa5bb6c965e3,
0x9b2baab24b6c965d4, 0x100001fa14324eaa545e5db, 0x9a61b00727c, 0x9ea6e3802165db, 0xb8e6e1502f00173, 0xb8e6e150f00173, 0x10000000120f5555564a151cf3580, 0xb8e6750f00173,
0x191656555640f49657b, 0x9a6750f00173, 0x200006dd9a025247cc8257b, 0x1b5066943da082580, 0x134aa15294a00358c, 0x10000000ab8ded656656457e8257b, 0x965eb3c845bb, 0x85a42a55bb00535d1,
0x12b9a590015d6, 0x104732b2b26eb22c9e4d65e3, 0x4000000ae3995959375936f5564755e7, 0x9332a595915646e65abdd5e8, 0x2ba9559595937591554f2fd935ee, 0x15d4ccacac9bac8aab7b25abce5ee, 0xab8ca6e502f0057b, 0x177dacaccac8aaa7005e7,
0x19734a50015f3, 0x575aa05d1f835fe, 0x5c653728178565e3, 0xb8ca6e502f0057b, 0xb8e6e502f0057b, 0xba6d6564dd641d3d835e3, 0xb8e6e50f0057b, 0x40006242490015e3,
0x100018094d2940f45d5e7, 0x207830006cacabfca51a92aae7e09fb5ee, 0x57674d93600, 0x100040000aba6d76656457e8125ee, 0x80004adceb2bb2772a3f5456607, 0x10000002bae5764dd65417aaa82608, 0x2001e3414d00160e, 0x10f22643e8260f,
0x100000dd72bb26eb2a3dcd5456612, 0x4001216e355d295643e82614, 0x200080001570d5de4dd6457e825ee, 0x177dabbccac8aaa700608, 0x20ebbc9baac6aa700612, 0x20008000570d5de4dd6457e825ee, 0x2000160aa48d406607, 0x2ae1abbc9bac860e82608,
0xb8e6b0f0057b, 0x10001a0d5a0ac830e825ee, 0xc82bb26eb2a3f496608, 0x2146b2af6b2ba15953f576c0d612, 0x428d6542b2ba15953f576c0d612, 0x4001002c28d654b2ba15953f5566c5614, 0x4001a172a15956aca9ebbb63ce61c, 0x428d6542b2ba15953d6576c5612,
0x200080005905764dd6547e82608, 0x11849492aa105612, 0xeca8576564dd641e8965d1, 0x361d5405c82614, 0x100019a2a83a4824561c, 0x400022c1459001620, 0x100007aacaeaacae85641876c5623, 0x226542ca80f6626,
0x2e03d682491627, 0xc85756564dd640f4965d1, 0x190856564dd640f4965d1, 0x2000011acaeaacae85641876c55ee, 0x137fc155592450fac561c, 0x8bf0555655b214f576c561c, 0x200001c8575764dd640f4b55ee, 0x9a6b0f00173,
0x3bb6bb26eb2a4caec8357b, 0x170f54b22aaeec835d1, 0x174daec9bac850d8257b, 0x125541fb5d1, 0x211ed76ee54f1d825e8, 0xbed764ee4c23554c80b5ee, 0x1dd7daec9dc9860d82608, 0x12a4e4aa80b61c,
0x195597baaeaa9dc86e2982159, 0x5d36a657007159, 0x1376555646186c9657b, 0x76764594836623, 0x5d36a6b007159, 0x107767646a7d82629, 0xb86a657040762d, 0x275e9675254c83633,
0xb86a6b007159, 0x10c87ed764ee4c35bd82608, 0x5f6a6570075e8, 0x5f6a6b0075d4, 0x23fd319a46aaa0d825e8, 0x99c195319a4d1d825e8, 0xa9e524a86d82608, 0x92a6b007159,
0xbe5f655564286c9657b, 0xba65f65556416c965d4, 0x10775576416c965e8, 0x9a6b007148, 0x4971caf8d00159, 0x1f05402eab173, 0x5f67f32b32d559f0027c, 0x200e43ccc8257b,
0x276a159554be5cc5ab5d4, 0xb9554214cacb76f56dc51ab5e8, 0x1591421fb608, 0x12aa827f32b32586cc7b5d4, 0x5720a65641866453b5e8, 0xbecfe656645e8227c, 0xbecfe55542d559f005d4, 0x2fb7b9950b0027c,
0x174dee96543ac825d4, 0x11c029014135e8, 0x1019133ba3ea8b3629, 0xbef76566543e8262d, 0x80000035f7baaaaf66fe82633, 0x10000003d9becc997b2a6f8540baeb634, 0xd80aa52e641ceb636, 0x10c94a938263a,
0x5f6e3950b0027c, 0xa5d73ab3b32d553a8662d, 0x1043067402ed633, 0x5d73ab3b32a1d6496634, 0x2eb93b59d9937d649663f, 0x252667767640d2d650, 0x21d5403ac82690, 0x1b2542a14aa80040b698,
0x8327f32b326fe8262d, 0x5d727f32b322f496634, 0xbae4fe656645e82634, 0xca64332b32587496626, 0x6533ab32b32a3874f3698, 0x8327f32b322f4f3698, 0x20003c55bca676543e8c16a6, 0x103001b2d5b92aab20abaac83d6af,
0x1064fe656645e82626, 0x497b9950b00626, 0x6f749dd01783362d, 0xad5e5490a76643c86634, 0x2f019252d40a075cd127a, 0x5c371cac8185627a, 0xb86e3959030027a, 0x16c9bb2b3a3ea856290,
0x1b7cee8b3a90800d327, 0x92e3959030027a, 0x1000001ab5f2800e7cd1290, 0xaaade300327, 0x800000d5acadcae54941ca4a0328, 0x2f0e44c89784345, 0x200000357ab5b97654b2195a4a0328, 0x92e3950b00159,
0x2485567645e8227a, 0x2fb3f99959536f49627c, 0x5f6679959536f49627c, 0x5f7ab332b36b3ac13328, 0x800002beccf32b22f49627c, 0x470a5448565400eab43b, 0x5f67f332b2a1f4b55d5, 0x10852a242b2a06aeab43b,
0xbeccf32b2a1f4b543b, 0x14bef5666564538b3328, 0x93e950490035d5, 0x5f7ab332b22eccb53328, 0x42022eea8a90629c15626, 0xba6f5642a2beccb34626, 0x7d2aad245e894634, 0x2a0494b0832ab698,
0xd846afc80026a6, 0x40010000057d99e65645e8227c, 0x124e7e7645e8227a, 0x190bae774b20e5656c13328, 0x20801b85545643b, 0x11a0bad50016af, 0x406c2e355071ce754566bc, 0xd9dca01555992836bd,
0x5d73ab332b206f49736bc, 0x20015645ab6bd, 0x800002833ab332b22f49736bc, 0xc85d73bb32b20e754b3328, 0x105864784b936be, 0x12525503f5e5556c8, 0x16bc0003a2b6c9, 0x102001747d52b6ca]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked45 : checkPacket oracle packet45 state45.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state46 : {s : Snap // s = advance oracle packet45 state45.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet46 : List Nat := [
0x8349329999d2e8c3dd90b6be, 0x42c0ceacccac856576d41aade6cc, 0x42c0a66674bbeb2bdd550b6be, 0x2036175ceaccce9755d55556d536be, 0x6dc59333aa9157d747d52b6d1, 0x5d73ab332b22f4b53328, 0x2e02c8790846be, 0x20e400026ab6cc,
0x2000800002833ab332b22f4f3328, 0x75456aac7a956bc, 0x158209509d4756d6, 0x42e759dd995917abe90d6d7, 0x295bca4a2bf4b56d8, 0x42eb9dd995917abe90d6d7, 0x41bfa9214cce8056d9, 0x41c84a5a05dd71b6dd,
0x8592ab3ab333a95d53d5df9d556e3, 0x8377d0a667766741579046e4, 0x20f7429559dd99d055d574f746e4, 0x5d73ab332b22f4d46d7, 0x112e61ab754320cadae83746e3, 0x116a2af9e52d7556552b698, 0x450e84b2968056a6, 0x8aa76df79dd9d93e64f7650,
0x261afbceacccacb56d6554f74650, 0x74b3ab332b22f4774650, 0x400100000506756665645e82328, 0x5f7e7766754100ed650, 0x40000b1a80d52c56698, 0x10004000096833bb32b2a955518b3650, 0x800200000a499e65645e8227a, 0x249cfc945e8227c,
0x5a76992805650, 0xb8def564204cad2ded6d7, 0xbecfe554c374f36d7, 0x2aae37bdd99d6aa9da5b36d8, 0x4a05dd28f40006d9, 0x1152d907766406aaeb6e3, 0x23f4a82480d56e4, 0x17d99d54c374f36d7,
0x2fb33aa986e826d7, 0x5ab277abbad7e821d0, 0x14ade77642a9d6653ab6d8, 0x238dd3aa365215b48336e8, 0x92e390f00159, 0x64eed4caca840ef36d8, 0x1699e555542a1f4f35c4, 0x179e555542a1f4f35c4,
0x9e390f00159, 0xa6c2042075c4, 0xbec2baa6becc966d8, 0xeaaceb006e3, 0x2d3b3fd5592fba9dd4b66e8, 0x956f55655643077c36eb, 0x13b5d559769ef7c303e, 0x2307cd0016f3,
0x400001823f0aeac86e382711, 0x5f676baab2e374966d8, 0x4fd554942a3826e8, 0x92eb18d0003e, 0x4e77a481ca06d8, 0x2d3bd0a941590666eb, 0x10001c6bdaedaddb7676c53e2, 0x10000d5a9956a6da02711,
0x4e7676baaa1b265646c3e2, 0x169d9daeaa86c0ac823e2, 0xb4eced755422d64963e2, 0x202e55bd513a284ca0711, 0x800000f6ad6f57554367532d8413713, 0x4000007a835bd509742240b716, 0xbeced755422d64963e2, 0x150b575742aab694ea993713,
0x14a9de855422dd4c966eb, 0x5cab7abaaa128cbbe0ed706, 0x2e55bd5d550db5ff496706, 0x47ca852e86a9283d713, 0x2b5bd5d550db5ff496706, 0xb8def54adb095dc96713, 0xbeced755422f4963e2, 0x2506ed76422d67c136eb,
0x92eb0f0003e, 0x2e733aaca742aa08ca03e2, 0x100000b699d565543a15505663e2, 0x100000b79d565543a57c823e2, 0x5a1a992a83706, 0x40000057a84db2e82713, 0x179d565542a1f4963e2, 0x100000b74ad6555a1550566716,
0x100000b7ad6555a155056658e, 0x2000016f5acaab42a38258e, 0x5a7b6ab2ab3a1f49601c, 0x1000000bc2a59001716, 0x4002d4054a854c83413724, 0x800005b954eab2ab3a771fc13749, 0x1000001b45500574d, 0xbc2b0f0001c,
0xb56ed7642a1f7c133e2, 0x9eb28b0002d, 0x1000003c2a1590016eb, 0x9eb0f0001c, 0x13bd5d59d6b544fc02d, 0x139de92d6a8703e, 0x4eced755425950ec8302d, 0x20001aca64a10a947d033159,
0x6533ee15d528eb3b236de159, 0xb4dd4ed75542d56d8202d, 0xb4dded75542d56d8202d, 0xa5d757554361d3d82159, 0x854abf4855ab, 0x1739baeaeaa8561d82713, 0x169baeaeaa8561d82713, 0x169bbdaeaa8416d8202d,
0x16a8020836713, 0x169edaeaa8416d8202d, 0x52eba0a0836749, 0x40000000f0bf5542d5687750, 0xab8575542d5687750, 0xa9d75542d5687750, 0x174baeaeaa8561d82159, 0x174bbdaeaa8416d82159,
0x17bbdaeaa8416d82159, 0x17edaeaa8416d8202d, 0x17edaeaa846d8202d, 0x2f3aacaac8a0d82159, 0x2ef6abab21bb64b6750, 0x3b6baab2ed76aa83522, 0x5e175d5500502d, 0x5e1bd5500502d,
0x800000d2c8a0836159, 0x5d2ebba5001522, 0x8000000a996a9dece9a083751, 0x5eea76b32b32d94c83757, 0x42b38433a06ddd75b, 0xe96552082ab76c, 0x219243332b206ddd75b, 0x100016c9655576d,
0xbeced665665a0d82757, 0x5e1750a9a07757, 0x10f8433a5264b675b, 0xbdd4ed665664a14aa83751, 0x5f676b32b32bb4aa83751, 0x5ded57564130ec96750, 0x5ef6ea15005750, 0xbc2ea15005750,
0x44aa85455533866751, 0x177da665641e2c757, 0x490000001e02c8099375b, 0x8000001cd7a5d42ab3270e823ced76e, 0x2a0b5417820076f, 0x17d8556555416c9676e, 0xbc361500502d, 0xbc323007361,
0x1b7d006750, 0x5ef6e1502030e749, 0x5ef6e1502036749, 0x3ee50c92903757, 0x865d7400176e, 0x4054d5d50341770, 0x200000035ef6e150201e757, 0x85675a082d771,
0x5ef6e150207749, 0xbc2e150207749, 0x803d5ed5037757, 0x400000016bdd757564ed51aa813772, 0x21a5d493ffaacf4773, 0x116ebabab270ea8d54f4770, 0x16bdd757564e1d51aa83770, 0xbc2e15007749,
0x17ba85555675a0d82772, 0x857674a4c813773, 0x12f84aeab25b0da554f4776, 0xbdd6dd5556746d82772, 0xbc275007749, 0xafc3332b2d94c813788, 0x1000020000a541d590acd8fc766ebb789, 0x115aba5951820078b,
0x200000002bdd75666565a0d8278c, 0x190193d866747671aa83790, 0x200000002bdd756665646d8278c, 0x20064ed9ddefe555790, 0x83e94a3a6472d791, 0x200000002bef56665646d8278c, 0x89550a8a0d82751, 0x7dd419003791,
0xbc2b00702d, 0x412854ab0ec96361, 0x20ddaec9a0d82749, 0x82019d5c9678c, 0x4f75d55005361, 0x2dd4c942a4c83749, 0x10675655675a0d82771, 0x657e15d0ac9daa00792,
0x4f75d5007361, 0x41755165a4c83771, 0xb82abab32b32d94c836eb, 0x20c9daccac8a0d826eb, 0x4179165a4c83771, 0x20c8665556561d82792, 0x20c9daccac82d826eb, 0x16ac866764a4c83792,
0xac107b906d475793, 0x4000000050675666565a0d82788, 0x106756665461d51d82789, 0x170675432b361f31d82792, 0x20c86cf095556c0e798, 0x419d5999595b5ec7b79e, 0x9eea1007361, 0x82952920d826eb,
0x2d77a95555f6351c83788, 0x20c8555567473d82788, 0x1066dd656746d8209f, 0x4fbd5007788, 0xb9455b7559d9349665fe789, 0x117422e83d02792, 0x1066dd56656473d8202a, 0x1066dd5665646d8202a,
0x9f6100702a, 0x9eb00701c, 0x273bd56c80502a, 0x420a2c8254302d, 0x20babb332a1856c3673147, 0x17eabdb857d982148, 0x20baa55595e95cf6361, 0x11bdeab43d2e82605]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked46 : checkPacket oracle packet46 state46.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state47 : {s : Snap // s = advance oracle packet46 state46.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet47 : List Nat := [
0x5faae9b75e96cc96361, 0x2f4deab6407e788, 0x17eabdba45d982361, 0xb64f6ef21500413789, 0x400002e4734359285798, 0x100003c049005140, 0xbf55e4360e96cc9679e, 0x174dbbc854737c10b7a8,
0xbedde42a3bcaafc137a8, 0xbc2f332a3f8f7c13789, 0x2000016fb7790fbcfbea4fc13716, 0x80001ed785e664a5994a84137a8, 0x2fd57b701d982148, 0xeaecaa8af00361, 0x5e17d5dd6aaca4b6716, 0x9cced5498757a8,
0x5c277ad558757a8, 0xbc2fabbad7d982716, 0x17eab852d7d982716, 0x2fd570857d982716, 0xa4d6ddda70ebfe827a8, 0x2fd570a45d9827a9, 0x5faae101d982148, 0x5f5def74a36974f3716,
0x2fb77d0eb6dfecc96789, 0x5f6efa126dff4b5379e, 0x1095545b28757a9, 0x11b9292c8057ad, 0x5faaedd6dbfd982789, 0xbf55dbadb2d982789, 0xc9eddf742a955948379e, 0x17eab92db2d982789,
0xba6ddf43ad78567ae, 0x2fb77d0eb757f4967ae, 0x5f6efa1d6eafe827ae, 0x26000000000000360, 0x200000000020007b1, 0x80000000010067b4, 0x9800000000006511, 0x4c000000000045a0,
0x20000000010027b5, 0x26000000000025cc, 0x10000000010007b6, 0x4c0000000006603, 0x26000000000462e, 0x2000000008047b8, 0x980000000006d4, 0x800000020007b9,
0x260000000066de, 0x13000000004775, 0x98000000027af, 0x80000010027be, 0x10000008067c1, 0x9800000047bc, 0x8000008047c4, 0x11a0a4a8750143c9,
0x3a041740014fa, 0x24941490034f5, 0x268414d0014f2, 0x14a40290054f7, 0x4084084001734, 0x2a043540014f9, 0x2041654200411d7, 0xaa40550054f6,
0xb5a12d0074f8, 0x5a2b45007733, 0xc940590034f3, 0x108c3410031b8, 0x26854d0014ba, 0x2495490034bd, 0x3a05740014c2, 0x2354046816fb,
0x11aa354007737, 0x4084040816f8, 0x2a07540014c1, 0x14a4290054bf, 0xb45016816f7, 0xc94590034bb, 0xb5b2d0074c0, 0xaa4550054be,
0xa49014816f6, 0xc84990014b8, 0x524a49005732, 0x94d012816f5, 0x2097410034bc, 0x4ab29900338e, 0x4a694d003731, 0x2000007945900326e,
0x2a354281453, 0x1132264005736, 0x2174042816f9, 0x4104128144c, 0x2a354081451, 0x2a142540034fb, 0x200000010067c6, 0x100000010047cb,
0x40000000010047cf, 0x2694d08144a, 0x24a49081449, 0x2486490014b9, 0x1081010816f4, 0x400001d541900136e, 0x4000000008067d2, 0x3a174081452,
0x24a4928144d, 0x2264044816fa, 0x168ad681450, 0x1492948144f, 0xc899081448, 0x43ac170, 0x800038081001183, 0x13000000067d3,
0x24842490014f1, 0x10ba174003735, 0x20943410034f4, 0xb42c90033ed, 0xc840990014f0, 0x4a0b29900317f, 0x1081081001730, 0x2a16540034c3,
0xa8d548144e, 0xc89928144b, 0xb800000078001000, 0x174a83aa9592e556cc93b5f0, 0xa541d52aa8755559dfd550b7d4, 0x2a15505df43a7aaaacefeaadbb7d8, 0xb9554177d0e9eaaaae6a7d550b7d8, 0x20432a0eac8565336b32faad2b7da,
0x204aac9eab327ed7db, 0x32000e45cab7e0, 0x13ac7d50161007e3, 0x5f6efa1d2d566ccf37d8, 0x2a1515df43a7eacebceafbb3ca, 0x2a1a4806ab7da, 0x542a2bbe874fd59d79d52b3ca, 0x104159075ba585e4ab7db,
0xbeddf43add1d9825f0, 0x1905ddd9951f67433737ae, 0x873003747d50ab7d8, 0x17eab92d7d9825f0, 0x2fd57057d9825f0, 0xa5f6efa1db0ff496789, 0xbeddf43ab07496789, 0x54a97bdd0acd87fbe0eab79e,
0xbc2fffab06ccf379e, 0x52f097f415907527db, 0x9e425fd37f4d47e4, 0x83a4a124e0566ab7ea, 0x2fd57245d982789, 0xfbc9eddda38ff52679e, 0x5faae01d982148, 0x1156a55f96eccd45f0,
0x2fd53c5d9825f0, 0x5faa04d982148, 0x1595d9996bf7c35f0, 0xa64134959285789, 0xa5e13a560e8279e, 0x5e10bc5d98279e, 0xa5e108b0fd9827a8, 0xa5e108b7d9827a8,
0x5e108b7d9827a8, 0x17a6d6576643074967db, 0x29591c230037e4, 0x400000022a95646b6bba2fba9aac3a537f6, 0x8c6b7f23b9339da11c57fa, 0x14bc21052d9827fb, 0x40000f4abc2107a283724, 0x14bc2104d982518,
0xae4153343592a837db, 0x80000005313e6732fcacbbc3a537fb, 0x4158b255d0fd0337fc, 0x10000016718d2b2d5d487d0337ff, 0x4000000319b85555b2679ff5acf1d7ff, 0x2ea05d2e82801, 0x133abde4c2df95975a837e4, 0xbc21052d9827e4,
0xbc2104d982518, 0x52e9b738f2d982724, 0x52fb73857d98279e, 0x2974dbbf80955ccf37a8, 0x52e9b7705b2ab9827a8, 0x5f76ddf4c51d95dcf3716, 0x52e9b7705b2d982626, 0x216155daec84eb38b3716,
0x1064ba6ddcd496d5cfc137a8, 0x52e9b77057d982626, 0x2974db85d96ccf3716, 0x2159c202a103527a8, 0x3217da94a3d55cfc32607, 0x52e9b70b7d982607, 0xa4ea69280216626, 0x52fb70b7d982607,
0x149d4dd742d957bb00626, 0x11361931b655ecadf6716, 0x12a76c32636cabd94b6716, 0x254ed864c6d957b283716, 0x2fb77063b2d982626, 0x4000000790eaa55c72a5f54ea2cab79e, 0x17db9c50d96cc967a8, 0x2fb77085b2d9827a8,
0x17db8b0d96cc967e4, 0x40000001796b54d0017ff, 0x11200484ed7802, 0x10000001537d2ec9fda86ccb2b808, 0x2fb7705b2d982626, 0x2eead29daaaab4d2b7a8, 0x10000003c32aa3b71ca7fa7aab36a2cab7e4, 0x200000078655476eea592874ddd6ced410b808,
0x190ac82b3bb276acad41380e, 0x2afb770a17d982808, 0x54baeead29fe8eccb2b7a8, 0x2fb770a17d9827a8, 0x2fb77057d982626, 0x80000ca4a98d3219745ab7a8, 0x2fb7161b2d9827a8, 0x2fb70bb2d982716,
0x4a4a98c90e986cc0fb5e7, 0x2fb71617d9825e7, 0x2fb70b7d9825e7, 0x13cea0c8f012607, 0x56fb716b2d982620, 0x645294959285626, 0xedae96436ae812716, 0x52b20ea5541ead4137a8]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked47 : checkPacket oracle packet47 state47.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state48 : {s : Snap // s = advance oracle packet47 state47.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet48 : List Nat := [
0x1000ba7acab7db, 0xadf6e04d982620, 0x14d87fcc1d2e82605, 0x755fe63026aea03808, 0x54bd755d9318d6032812, 0x5f6e052d982605, 0x80eac93ab2003724, 0x8499083f245808,
0x5f6e04d9831812, 0x5f6e04d982148, 0x652000518, 0x56ff3167ac8315e7, 0x56ff3167e8315e7, 0x8f407fd3e80605, 0x56ff3167e825e7, 0x10000001e5ad537402eb620,
0x11e805d9580716, 0x103ea80bd55d2feeb79e, 0x12a4a1240e45cab7e4, 0x2a34a92db92ba0e45eb80e, 0xa84c955572afa0c865d7541ceb812, 0x56f5d16f0e831812, 0xade116f0e831812, 0xae41492155551a84813,
0x89bd2541692819, 0x3292875aa1f543d50ab81a, 0x13136760c96b2aaaabd50ab81c, 0x1680e4803a2b81e, 0x652a5dd6ae97abdd52b825, 0x56f08b3f4b581c, 0xade1167e825e7, 0x15bc204e825e7,
0x433229be8d53c8c10b7ae, 0x5fe604e8317ae, 0x15b0dea105812, 0xbc204e831788, 0x5fe604e827ae, 0xbc204e82148, 0xacf167f815e7, 0x10c0da07cc37788,
0x867b0b4607c5d1788, 0x2b7840900788, 0x10f616946817ae, 0x293c60820a8181c, 0x527b9ad5952a81826, 0xa4f6b40f81827, 0x17840900148, 0x2f7252bdf6c1eb788,
0x191c76f055fcc7b829, 0x56aa38c9176c1eb788, 0x56aa38b176c1eb788, 0x4a78ede1cbd8282a, 0x4aaa38c90fec1eb798, 0x15bc22c5831788, 0xade11dbc5382798, 0x4a2b76c0fb829,
0xade1192f7382831, 0x5d2a0864a575aed812832, 0x15bc23245382798, 0x5e0322676c96831, 0x4c484e69b2bafaaa841327fb, 0x2502b3a80481b, 0x15bc22c5382798, 0x226c3eedd55bc837fb,
0x44d865de4af1d8127fb, 0xc8e324212b82832, 0x15c8e3d6efbccab82838, 0x15bc23245827fb, 0x56a043321e5ec99282a, 0x57b22b96d6c96832, 0x15bc22c582788, 0x208951798,
0x1b4a8214acac3a15eaaaeb7fb, 0x2e5551c76d05ddec1eb82a, 0x15bc23b037083182a, 0x44d87ce952bbd812832, 0xade11d8d77082832, 0x4a787ced50bb8b2838, 0x12d44d864a79d5cb72839, 0x12d44d864a095755cb7283a,
0x15bc23b03708282a, 0x89b09644bbc851832, 0x1b524212809dc55838, 0x89b09641bbbd8283c, 0xade1186b84b583a, 0x15bc230d708282a, 0x11361680ac85183a, 0x44846e7b19656c75583c,
0x56f08da5b9cb583c, 0xade11b409cb583c, 0x65b2555906a9d03383e, 0x10fc1a474c812842, 0x56f08ecab2fc13843, 0x56f08ec717c96846, 0x15bc23b0338283c, 0x137284bef3ab2f7548534846,
0x544d864a1e9ecb72847, 0x26e5096d7f5477548534846, 0x12c816b60384a, 0xade1181d9cb5851, 0xade11869cb5851, 0x15bc2303b382852, 0x15bc230d38282a, 0x15bc20f38282a,
0xa541d590acd8fd7ec7591831, 0x1dd0acd8fd65ec757283c, 0x83d5416d5506851, 0x2b784767b7cf32843, 0x56f08ecf2cb5831, 0x6552a95dd0acd8200843, 0xade11d824b91852, 0xade11d824b5831,
0x113677fa7a827fd852, 0xade1189584b583c, 0x100016aa8f55852, 0xf9a0e96805853, 0xade11892cb5751, 0x7e74a255cb5839, 0x15bc2300cb5751, 0x2b78460182751,
0x2b7840282751, 0xe867df792cab46cd788, 0xe9f4fbef25906d26788, 0x149e30eddcab64d9182a, 0x5e118929cb5788, 0x55403aa83831, 0x19d2dadaeca8461d3d821f0, 0x5e11da926821f0,
0x5e11d9a6821f0, 0xe87b3a0e94d7283c, 0x12c6a1fb0032846, 0x5e11869cb5788, 0x755fe5bb4aea9cf87829, 0x5e11d824b582a, 0xbc23040cb55ee, 0xbc2300cb55ee,
0xbc23b04821f0, 0x674dc594836724, 0xbc23f0a082788, 0x1498e1928382a, 0x1d2bcbcb82d8283c, 0xbc23f0282788, 0x96452e83683c, 0x12c6bad003856,
0x1784601821f0, 0xbc2165825ee, 0x800000005fe62d6082788, 0x178410a082788, 0x293cf25f96c96789, 0x178402821f0, 0x5e169f2035ee, 0x964f0be81751,
0xbc2172035ee, 0x1137aad9bb9074295788, 0x5e13da07068, 0xbc21607068, 0xbc2d0e035ee, 0xbc2d0065ee, 0x178460203788, 0x17840603788,
0x8370f51567c52789, 0x1784004068, 0x2b3dc9696f4b5148, 0x11b5ce3a9f6cd4e151f0, 0x80000000a999d9dd0e83eab2ef7a1534d, 0x6dc3a9200f47d52b5ee, 0x45db9646e716f2baa7d553788, 0xa4a1d6a87d595eaaacab7f6,
0x192ec84d5916d5643ed7fa, 0x1b72adce02aabaa7d5551788, 0x560005747d557f6, 0x22c24cca4a0d74e1d557fa, 0xb9ee716f2bab3e1343ca, 0x14943ad50fab2bd50ab81c, 0x2164cca4a0d74e1d557fa, 0x13dce7beccb5148,
0x278596eccb721f0, 0x13da7beccb5148, 0x22cd9d01e5561d361f0, 0x21d2ab3b3ba1592e5561d363ca, 0x13dcef0aa8d6cb6788, 0x7dc2edabc9804826, 0x13dce7aa8d6cb6788, 0x27b9cf7d982788,
0x27b4f7d982148, 0x80000537484b2a52c97aaabe2ed788, 0x9d40d0aaabdc5857, 0x32195d04da71f5557c153788, 0x1003aa865550062d9, 0x16acb8d74de7b3271f5557c152d9, 0x13ddc2a3656554752d9, 0x404e12ca5a5842ed72e2,
0x800ee85643aac82590, 0x809d743686155185c5787, 0x1075d140e9eb2ab9d52b788, 0x80b8754b290e9eb2ba7d531b858, 0x217ad99d590a8bebb2fd52b6d1, 0x200080000f7084b3ab21596f8655612b858, 0x153dce7bf4b585a, 0x202573dcee1d655565c21573a,
0x173dcee1d656554e1573a, 0x13dce7bf4b52d9, 0x567b9d56150d49673a, 0x2a041ea105231, 0x567b9d4b50d49673a, 0x567b9de17e827b3, 0x567b9cf7e8273a, 0x27b9cf7e822d9,
0x8005824f69c5aa8273a, 0x27b4f1ee8273a, 0x27b4f7e82148, 0x12801ea95c752d9, 0x84a69ace73a, 0x4a3aa852a18d5d74b5787, 0x9daa0f074f37b3, 0x957aabad5187c7aaef685a,
0x4f686e82148, 0x2a78daa5caca81285b, 0x2f041043e8285c, 0x27eb825caca81285b, 0x80a8c594b4b0843785d, 0x20008000f01384b3ab21596f8655472b858, 0x80020003c3d9c59d590acb7d7654b2b6d1, 0x2753dc96be54b56d1]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked48 : checkPacket oracle packet48 state48.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state49 : {s : Snap // s = advance oracle packet48 state48.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet49 : List Nat := [
0x2753cf6be54b56d1, 0x83a4a1d6a87d595eabfb788, 0x2b3cf6be54b56d1, 0x4000e0015647b85e, 0x10a5e9285f, 0xdbc3d7800fbb860, 0xad43d0274b2b860, 0x809d74a03842ed55862,
0x56785be54b56d1, 0x2000800005b28f3ba1592d5556cd4e17285b, 0x56785bf4b56d1, 0x10000001cceab28f43a155518567a9, 0x56783ed7ca8263f, 0x26b3c7bef215538567a9, 0xacf04b7ca8263f, 0x21f737935bf7c37a9,
0x13c1f6becc96147, 0x9e3d3d7aa8fcb63e2, 0xacf04b7e8263f, 0x13ae86fa1d0a7d755c57a9, 0x5678c3a10d574967a9, 0x200308ddd270b85b, 0x800a8400f0837658, 0x2000b3a9e5f6c87d656d413860,
0x2b3cbe3d565496860, 0x5678c3a0d56cc967a9, 0xacf0b7e8263f, 0x527bcd938756d1, 0x4f3db9ebc8f027a9, 0x4f0697ca827a9, 0x12a9e309abeab3ebb3860, 0x4f0b7ca8262d,
0x4f04b7e82147, 0x4f0b7e82147, 0x1f15640e0e82361, 0x9e04e82147, 0x27b4f48cb5148, 0x27b4f2cb5148, 0x4f69e582148, 0xacf0b2cb53e2,
0x4f0b2cb53e2, 0x200000c02993f4fd935db, 0x9e16582148, 0x9a631c682159, 0x4ea7bed8484d43e2, 0xb9407739b50c755a3, 0x9d4f738484b53e2, 0x4f01fe40e62d,
0x272ff6a3f1556c6563f, 0x54f6824b53e2, 0x23753e865561d555162d, 0x14854dd542375187fdecb562d, 0x741f3b54ac9cda9e85ecb3463f, 0x9a1f470ba8536d1, 0x4f6824b53e2, 0x4f0d24b56e8,
0x9e014b53e2, 0x2e999599d590ac94b2ef3a1fb13ca, 0x5c19d55d590acade65dec9b13ca, 0x1383a9ba5ad0de4b66e8, 0x9ed0482159, 0x7425557b2c9f552f761fb131e, 0x13c0282147, 0x9e324f00148,
0x9644a495159, 0x9e04875148, 0x13c0900148, 0x54f6bd230231e, 0x54f1d871e8431e, 0x207141c250ab813e2, 0x45908b612855d47437, 0x4e02d1554bef75e7,
0x2a7b43bcf531e, 0x9e036a80b5e7, 0x2000212843d52b793, 0x45bcf2d4f0861579b, 0x100001cf2d6c2508612b79b, 0x85e8a0e10aac957a9, 0x40000faa796b6f3284331b7a9, 0x85e8a0e296555826,
0x54f6870d5173, 0xe83a14b18131e, 0x1061f64bc805e7, 0x153c6043027a9, 0x2a79e1b54f53a5, 0x54f6814f5827, 0x94084b24a862830d82c, 0x54f68b383516e,
0x54f68b09516e, 0xa9ed0083522c, 0xa9ed003516e, 0x1d6a4b181173, 0x14943c1b8422c, 0x94f1dbc072a9, 0x8390735cddce12b3a0, 0x4f6848b53a0,
0x14940d298357a9, 0x9ed003516e, 0x46a79e3d4f52a9, 0x54f01ad4f52a9, 0x54f0354f52a9, 0xa9e004f52a9, 0x8007824f2d5628432b3a0, 0xa9e0358353a0,
0x54f3c78353a5, 0x9e017382353e2, 0xa9e068353a0, 0xa9e00f5062, 0x149e00f52a9, 0x9e00f5062, 0x13c00401c, 0x13ae9654a63370a7d565475062,
0x40010001e02709675642b258655475068, 0x547f219bb37d3e54b5062, 0x20001a75d2ca94aaa14faaca80147, 0x547f219bb9d3e54b5062, 0xa83219bb37d3e54b5147, 0x9d767654a155525d6565491b148, 0xa83219bb9d3e54b5062, 0x84e85ed666dca6b3aeaaa82068,
0x1782081d5545d147, 0x8002000b3ae965764a3d5555475068, 0x232c1741001148, 0x427575fe5263359d7656c516e, 0x9d75fe5764a91d5cd54752a9, 0x75f3ebadd569654180328, 0x75e75d73eab4b2b25380328, 0x46a575fe5764bb2550ed80366,
0x74ef51ab25033a0, 0x809d75fe755a50add9ac84328, 0xaebfcacac94a4bb9a82328, 0x575fe5764a53dcd4b52a9, 0x206e12ec8cea6075747b328, 0x15064337653e54b5062, 0x80000123e432abaf64ae8eb2ab2a1aceb068, 0x200000049d64f69bbd2e5565475068,
0x400000093ededca825956bb9aa802a9, 0x1519c337653e54b5366, 0xc9542a1dd0ac9f2ab2bd52b3a5, 0x1524337653e54b5062, 0x13aebfca94a6b1d555475366, 0x9d47f3f7766355555475366, 0x8000001275d2ca94aa3d5554753e2, 0x9d47f3f7763d5555475366,
0x8f3aebfca94a6753aecaa803e2, 0x81575fe56eca637aeb9aa803e2, 0x1013aebfca94a675acacaa80437, 0x575fe56eca637aeb9aa803e2, 0x2124aacee8540f4b5437, 0x575fe56eca633dcd54753e2, 0x8142ff2aa2ab575e55dec5445, 0x9ce7950b2b251415ee,
0xa8ceb7690caaaab4e546617, 0x575fe56eca5785cd5475617, 0xa8fe537653e55475366, 0x9d767654b3a3d55554753e2, 0x47acbb2bee533a4f57545b617, 0xbe85509bb3500620, 0x40aa5d95294c6f0b9aa80617, 0x809d74a038665c15751,
0xad4100fa7ed788, 0x5767654b3a578655475617, 0x5f5e75055285e751, 0x1506537653e55475366, 0x84eaebfca94a675acaca84216e, 0x46a5641d041e8f33e2, 0x8f3aebfca94a675acaca84216e, 0x1057d0bbcccae941aaaac942437,
0x20825d040d53617, 0x832412e97434153751, 0x8f4aca96564eca04d5667c153751, 0x81d5557556564eca0e5555542b528e, 0x575fe56eca6378655c5516e, 0x190564a82c228e, 0x102a8fe5674aa178655c7437, 0x2fa7592a19952a47751,
0x1000002c120ca94aa3d556c579b, 0x1033ca6533a1d6555645480e, 0x13c89901840e813, 0x1033ca6533a1d555555cc6826, 0xb929243b454827, 0x82d7b3655ba2d67cc7382c, 0x47ab847f2a59d53d5555555c782c, 0x16c877554329287504841,
0x81beaca965252e9d65ddcc54854, 0x235de0ab741ca9cc73858, 0x1bfdd52ca7dd5cd504841, 0x40df5654b2a59d50bd565ddcc6854, 0x105af66cab745a9cc6153860, 0x40df575fe54b3aa178655c5582c, 0x427575fe54b3aa178655c5582c, 0x200000582554ab2a59d53f55554d4863,
0x40aaaaaf6b2a59d50bd5de55c7863, 0x400000b04ca654b3aa0d555555c779b, 0x21e44c879502752, 0x8032990cea9eaaabae29ee752, 0x2585f22647ca9c93826, 0x81575fe56eca578655c55437, 0xc8bbaae079952a47445, 0x5c33aaa82a17ea8c769d,
0xa85c899007752, 0x75655fe56eca578655c55445, 0x5430212800369d, 0x7575fe56eca578655c55445, 0x2db0212800379b, 0x575fe56eca578655c5516e, 0x15052665674af0547a95437, 0x17120aaa19d001445,
0xacb665554eca507e55c5582c, 0x237564595514ea2e84863, 0x109596ccaa84aa3515654b5863, 0x575fe56eca53e55c5516e, 0x1064f55ede9247751, 0x75767654b3a6378655c55328, 0x81bea832a52abdbede55c7620, 0x1033ca654b3aa0d65554d480e,
0x40df5654b2a59d50bd56655c7480e, 0x11aef055baae4ca9c9382c, 0x213ab2b3b2a59d50bd7655c780e, 0x10370a6654a5569d6654d4147, 0x105ae74ccab755c0a9c550b841, 0x4275767654b3a578655c55147, 0x75767654b3a578655c55147, 0x40ab3ab33bb3a0e5575c93328]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked49 : checkPacket oracle packet49 state49.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state50 : {s : Snap // s = advance oracle packet49 state49.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet50 : List Nat := [
0x540612800380e, 0x56567654b3a630f875c7328, 0x1b184a8aae70fae41826, 0x11ae39505545573aac9d98d4826, 0x15d80002841, 0x2033a6ce83d02854, 0x8d71ca82aa2abdeaac9d99c7826, 0x11a0a68750143c9,
0x46b8e541554eabdeaac9ac9c782c, 0x114002e82864, 0x5767654b3a578655c55147, 0x849332b3a529832b37a92b328, 0x84eddcccaa84aa325654b5437, 0x40df6c732ab6e529bfe55c52b328, 0x1506537653e54b5328, 0xabed6eca53e554752a9,
0x152537653e55475068, 0x55f6b7652eaaabec7366, 0x200000028000c3a5, 0x152537653e54b5062, 0x2b067755c62d555475068, 0x1507509aa11c6165, 0x1506536f3e54b5068, 0x234175a2d427ceb328,
0x6c2f555555647a105504366, 0x654ed5555f6cecc367690d5542755366, 0x8d9294bad0013686, 0x10652a8543ba1d52e6430aaeb751, 0x40000642aaab25dd5dd505d75743550b751, 0x275d1da5ecc15555475366, 0x8e1aa0095374a, 0x152536f3e54b5062,
0x10000b484b2a4875014068, 0x80003d75fe575aa0d674d4068, 0x40e12ea920f5e555366, 0x2b52eeeb547e82751, 0x4000d2a8540e90ab2f8, 0x2aa54a92bb6aaeaa19d0d457501f, 0x15065747653e54b501f, 0xa575fe564d6aa0f74b5068,
0x575fe564d6aa0f74b5068, 0x14ae96564d6aa0f74b5279, 0x150655f653e54b501f, 0x2354aba1595145a84b5371068, 0x8b74b405ac82279, 0x15065746f3e54b5279, 0x113ba2eaa9b4b930bc12f8, 0xb861dd51fec9acc18f4d42fe,
0x170f7ebaff2b6f77212ad964734068, 0x8d4a8fe55ef3e54b34068, 0x14a8fe55ef3e54b34068, 0x113baa0ec9b5e451e8c12fe, 0x2e32ac6303866ed6f5319, 0x5a7dd506564d66e168f4659332e, 0x23774ff2aaad37990af94ab53825, 0x8d4a8fe55ef3e54b5825,
0x14a8fe55ef3e54b5068, 0xa8fe55ef3e54b5068, 0x46600000825, 0x8933a832b26d79968f4d482c, 0x11a950655ef3e54b582c, 0x894abaf64daf228f4594863, 0x2950655ef3e54b52fe, 0xbdf575b207ee82c,
0x84a2bde555dcb22f819ee863, 0x150655ef3e54b501f, 0x85e94326e0caee9d643e95068, 0x3baa0c847653e54b5068, 0x100068fb0af2aa9dd0fe8695279, 0x52a0c847653e54b5068, 0x274ae9642a53b3d6655494279, 0x52a0c846f3e54b5068,
0x217aba528b21f6c5279, 0x8000f09f5d7f9d6eac9fb72952fe, 0x170084538e4709c56e9, 0x2075067c2b653e54b342fe, 0x2e19ea0ce85784f25c70a, 0x52a0c87653e54b342fe, 0x42f576ee745993f465c70a, 0x563574b3a2aac9fbae3ac70a,
0xac0eaedd9415990bf421dc279, 0x158d504070844c862, 0x52a0c87653e54b5279, 0x4000001ee484b32ad3bd2c9aec9c12fe, 0x13ac2a2c80370a, 0x46a574b3ad375590f654d42fe, 0x81c568a384ed7863, 0x81c599569baac964d764f34863,
0x82f35acf5865, 0xac2a2aa800b867, 0x52a0c86f3e54b342fe, 0x800000a9152a0ceb5211a84f91863, 0x158d5040cc8eab3333e153868, 0x158a95d281991e667c56e9, 0x8000000295d2ceb655643eab3217ade6e9, 0x52a0c86f3e54b5068,
0x2a0c86f3e54b501f, 0x11d212a080a552b068, 0x8f09506652bfb27bfb279, 0x10555f1aacc857f64f2b2fe, 0x100f21f47b6e9, 0x82cfedec857f64f2b868, 0x8d176aaad3bd0acacf91869, 0x152564e3d3e5469586a,
0x12942957f84a9d5597714186b, 0x40028002a454a93b259994da84f2b86c, 0x200080028d4abed664b210aad94f3486c, 0x152564ef3e54b3486c, 0x5430000212b871, 0x152564e3d3e54b5869, 0x94a14abfc2548565ddeed386a, 0x80028d4abed664b210ac8e4e95386a,
0x131c0b3a54857ddd2ab50b86b, 0x80028d4abed664b210ac8e4f5386a, 0x47482aaab5210ee950b86b, 0x8e90dd2ccc857ddc3aaeb872, 0x2a7d4a55f7ad99909c55ceb873, 0x152564ef3e54b5869, 0x15255ef3e54b5869, 0x2055274ef3e54b586a,
0x55f67677370b5ddf463e86b, 0x540000612b86c, 0x1003d6caace9d6642e92b871, 0x15274ef3e54695865, 0x401e41ac8b386b, 0x4b282c8327ae8e150b871, 0x11ca02641a12b872, 0x15274ef3e54b5865,
0x2a486f3e54b501f, 0x15067527eb255b054062, 0xa40949675203865, 0x529d0ace8d53869, 0x1342a90a80386a, 0x8dfb527526f3a9570353871, 0x46a833ba59593e54b53873, 0x158d50454e8565ddc5fc874,
0x5635411647e9c15875, 0x56ff2c80f484876, 0x4a3e459ab5877, 0x2b316a08003878, 0xa55333ab79593e54b1c879, 0x2b52baa82cb42aabb6a55afc87a, 0x6eca71a95296801587b, 0x46a5419ddf97593e54b1c87a,
0x320000c9187c, 0x7c1da822c8742b3be55afc87e, 0x2af7ac805578487f, 0x1f796d416410aaacb235881, 0x5fe643b590fe6aa749eb53311, 0x7de5b51fe6aa3aad84ab53311, 0x8d4a833ab97593e54b1c5f9, 0x14a833ab97593e54b1c5f9,
0x46a5419ddf97593e54b52f4, 0x3ef2da8ff35576aaaacab53313, 0x8d4a833ab97593e54b52f4, 0x2a25419ddff593e54b5313, 0x14a833ab97593e54b5062, 0xa833ab97593e54b5062, 0x10b2a116542012f4, 0x522aa9674ab2500a535f9,
0x5542b3bb2b215500212b5f9, 0xa833ab97d3e54b5062, 0x1f342a928035f9, 0x15067526393f4d46e7, 0xca833abd793e54b5869, 0x5419dfdd793e54b5862, 0xfda833baa7793e54b53871, 0x7c1da83a99355557eeb53874,
0x43bfdac83b7e723aad84ab53879, 0x520aa54cf33a3b80387a, 0x11bf6a999db79395790aaaacf53311, 0x14a833ab9b93e54b5311, 0xa833ab9b93e54b5311, 0xa454a832b3b23f2abc9b3871, 0x1f152a0ea540acafc55187a, 0x20c32a0cac85410ac8e4a5750b87a,
0x2195065642aad0ac8e4f2b87a, 0x1954ccac85413e54b2b87b, 0x46fda832b2155395f0aaaacf5871, 0xfda832b2155395f0aaaacf5871, 0x1506757233e54b5062, 0xca833a92c875f76c1c311, 0x470d5680d5871, 0x158d506752d0f4f291c874,
0x2950675a193e54b34879, 0x1506743b93e54b345fb, 0xca833a950c875f74f387e, 0x1583b50674d93e56c15874, 0x36a087659b6cca82882, 0x75259d0f695883, 0x2b55bc94a34784b55884, 0x522fda833bfe193e54b5885,
0x562c856525095784887, 0x14a833bfe193e54b53874, 0x7cba3b504035c2882, 0x8bf6a0ce86545e9c15875, 0x11b2f6a0ceb5211a84ab53863, 0x2950675a193e54b53863, 0x9d8aba0db803874, 0x36f75d6adb803874,
0x1506743b93e54b55fb, 0x16842ca15fb08f67c587e, 0x522865419d4afd8565f67c3487e, 0x432a0ce8633e56c13487e, 0x5a170527ec2384885, 0xa450ca833bfff61595814888, 0x2fd286549d6fd9f2b3695889, 0x1f021aa900588a,
0x16b406480488b, 0x432a0ce8633e54b3487e, 0x237ed419dfb5fb0af94f5889, 0xae5bf6a0c87b0aabfc588c, 0x5eb705954afd85f3b69588e, 0x52a0ce8633e54b3487e, 0x8f7aa900588f, 0x924fca9effbff4f23e891,
0x40000048eca2aaff7ffecf95b94fe891, 0xaab83afe08003892, 0x957fbfff615508a3e893, 0x10000002674abfdfffb0aaaace3e353, 0x2a0ce8633e54b3487e, 0x4482ce97ec2a503893, 0x641bca4aa62547a9fb6cf, 0xade67506564da75908f6e412f8]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked50 : checkPacket oracle packet50 state50.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state51 : {s : Snap // s = advance oracle packet50 state50.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet51 : List Nat := [
0x11a950677ca33e56c152f8, 0x2352a0ce8633e56c152f8, 0x32b3aaa9d569c732875, 0x2352a0ce8633e54b52f8, 0xef8a950674bb3e56c5875, 0xbd6e0b2a95fb0be743587b, 0x52a0ce8633e54b52f8, 0xa84be36556156cf,
0x476551ff2a95f132b60ade88c, 0x3eaea555056f3a95f132a5ade88c, 0x5754ad1e5cd561588e, 0x2a0ce8633e54b5062, 0x2950674d93e54b342f8, 0x8d506754e393e54b535fb, 0x14bdd2a0ce82b32557846e7, 0xaccf96d406abcb653873,
0x8774a833a673b990aaaafc153879, 0x11a950674d93e56c15311, 0x19506756393e54b55fb, 0x43bfda833a93b992aad8743536e7, 0x11a950674d93e54b5311, 0x544a833bfa393e54b5313, 0x2950674d93e54b52f8, 0x11a95067523b0acacf34311,
0x52a0ce853e54b34311, 0x29506756b3e54b5577, 0x2352a0ce853e54b532e, 0x52a0ce853e54b52f8, 0x150674d93e54b5311, 0x2a0ce853e54b34313, 0x2a0ce853e54b5062, 0x148a957defead2032f8,
0xdbddabdeaa573864d557942311, 0xc8e5ee2cd93550d7cbeeb525b, 0xa666e5d2ee095ee4b26aa30acacab525b, 0xa666e5dee095ee4b26aa30acacab525b, 0x10ee952757233e54b525b, 0x4a482ea6740d2b309, 0x95455d954bde8642f47b313, 0x1505aa9750e5c1654b532e,
0x128aa954bde8642e54b5353, 0x11a952757233e54b525b, 0x1000001376af7abef432ee3e54b5311, 0x81bb25e872b353, 0x40000049494abef433a3e54b5311, 0x190001326577, 0x11a952756b3e54b525b, 0x77c05f7bf66394de872b2f8,
0x13abdea971e42e54b5311, 0xdff83533a95f032b5fb, 0x3f202a49701ab619, 0x27252a9738642e54b5311, 0x52534ad0c843e4232e, 0x80000071e954bde8642e54b5311, 0x2952756b3e54b525b, 0x52355f7bf66b0aabcf52f8,
0x200174323b311, 0x56643b50007656e7, 0x3e19b0daa4c01362b784, 0x1dd682ab5bd719ad7555567fe2f8, 0x152756b3e54b525b, 0x46a55f7b2154857f64f52f8, 0x1254001726862, 0x2013c7a84f5863,
0x2352a4e853e54b52f8, 0x106e1648345869, 0xe8e01954a84570232b869, 0x107a2ee552a4acacf5869, 0x52a4e853e54b525b, 0x100b905b42a85e12b01d, 0x2a4e853e54b5062, 0x52a0cdacc72550f0c15b,
0x27b80003325b, 0x177800064d27f, 0x150628ea032f8, 0x2ba0aa4ac803423, 0x8efa0aaa6384203c441, 0x3ad066db732102afc441, 0x5a0cd95cc697875444, 0x9b52003a9c1fc6db,
0x52a0c8e393e54b1c15b, 0x52a0c8e393e54b515b, 0x2e1648345441, 0x3a95066d6b33211e8730c444, 0x752a0c8993e54b1c444, 0x11b82dad5211a91c607, 0x3376d50400a956db, 0x52a0c8993e54691c607,
0x52a0c8993e54b1c444, 0x1280490afa974bfb607, 0x49705933ca42384869, 0x5dc164d6b210e8e42f2b607, 0x52a0c8993e54b515b, 0x10000001afb50dca190f4444, 0x1776bed41375990aad94f5873, 0x10d2a48e393e54b52a9,
0x52a48e393e54b52a9, 0x52a48993e54b515b, 0x200012ee95254aabaaf67ca8a02a9, 0x7f52a48eb3e54b5147, 0x752a48eb3e54b5147, 0x52a48eb3e54b5147, 0x1776936b597b3e54b516e, 0x86950645550012a9,
0x1582aa82aaf611e894444, 0x1582c82aaf611e894444, 0x12d52a0c8aaaaf611e8734607, 0x17f013210afe8b3620, 0x752a49a53e54b56cf, 0xea549013e54b516e, 0x4e00005ea81ab31a, 0x834203c807557210ab424,
0x5d2a49a53e54b52f9, 0x52a49a53e54b52a9, 0xa549013e54b5147, 0x2a48993e54b515b, 0xad411b9640e54b516e, 0x56a0d7362654b516e, 0x549013e54b501f, 0x152774bb2553d83062,
0x2a4e86a9dd5642c6147, 0xa82b2162ee15b, 0xbb82ca9dd5664055147, 0x1d4abef4eeab32550d5147, 0xa462ac80e015b, 0x14a93a7bd93f4b5147, 0xa454abdd74100116e, 0x12a5dd2afbd0cc8091c2a9,
0x4682ea6740d2b2f9, 0x2ee954bde866740d532a9, 0x195485470d83309, 0x14a5d4d001424, 0x4cfa951574cf3ad53d8134a5, 0xea549d0cceb54f66afc4a5, 0x2e6ca86964a026bfb607, 0x1d4a93a199d6a9ecd532a9,
0x9fd2af75d0cc809516e, 0xa549dbf37d6a9ecd516e, 0x15275a192a9ecf0c2a9, 0x11abad50014a5, 0x1d4a93a955d92a9ec7c607, 0x1770612a0a805556cf, 0xb430d6aa875046e1, 0x20b2a955d6aecd2b6e1,
0x2952741d93f4b5147, 0xa93a755f93f4b516e, 0xa93ba3f93f4b5607, 0x40e8b75d3bc81c33751, 0x75b2a34874b53826, 0x169c0320cc803869, 0x179c2554001873, 0x5f6705953bcccbc367af53826,
0x3a95274e793f4b1c751, 0x293fb5eebad003826, 0x295274e793f4b1c751, 0xe82cadcde5a280b826, 0xf82ca9a1eca92b875, 0x149fd2afbd6a4f00879, 0x5ed20b20806b2b87a, 0x295274e793f4b516e,
0x103a9515743256a9ecd53751, 0x3a9590756393f4b1c875, 0x9ce0006c19f5587b, 0x2e5370aed406ed82755387b, 0x3a952756393f4b1c875, 0x527f4abdd7400187e, 0x2952756393f4b1c875, 0x10f8d5000726881,
0x5cab2d2aaa98def432d3f427b888, 0x5e1d7d254385b889, 0xb95452aaa98def432d3f427b313, 0xb8e169ebdbe8642b2514d650b888, 0x103a952756393f4b5751, 0x17daad24a856d372fe5c8b2b2d0, 0x77d22a86fa197f93f4b50b2d0, 0x3a9590756393f4b532e,
0x3a952756393f4b532e, 0x2952756393f4b5313, 0x103a952752a16a9ec0fc32e, 0x23e9867b26c03fc607, 0x3a9590752a192a9ec7c607, 0x53a952752a192a9ec7c32e, 0x295274d93f4b1c32e, 0x201954a9fcbd76c67b607,
0x294eb5d37a953f93ecc27b619, 0x77d22a86fa97f93f4b2b2d0, 0x3a95274d93f4b5147, 0x295274d93f4b5147, 0x29526ffc72553d8316e, 0x52a4db472553d8316e, 0x2f28000530c313, 0x2fbb7c85201332e,
0x17ddbe422c6c3aa, 0xe82cade65a280b5c1, 0x20000002fd2b20926a9eca92b607, 0x84eb0b5640f1b619, 0x2d74ddbe664aa080b619, 0x93219ec9003751, 0x3ad93ddbe665200b826, 0x52a48993f4b5147,
0xbef5639dd04f416e, 0x15bef5639786ccb1c619, 0x17bef5639786ccb1c309, 0x3a17b0f5340993619, 0x3f69b74942ba6c976fc993826, 0x10d99e476a14d6ed827553875, 0x152756393f4b1c309, 0x152756397874b554c,
0x12bec9fb382ea0e1a4f387b, 0xbec32d8002888, 0x150df56393f4b588c, 0x152756393f4b5309, 0xadf7ad0cbc3665afc54c, 0x5f7ad0cbc3665afc54c, 0x843909906640955784, 0x86ccf61b50a97f6ed8755388c,
0x15274d93f4b1c2a9, 0x15274d97874b5062, 0x150df4d93f4b52d0, 0x15274d93f4b5062, 0x2a48993f4b5062, 0x157dead6553890c147, 0x1d35c9ed642bb486afc2a9, 0x1d4ac9ef561b2a86afc2a9]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked51 : checkPacket oracle packet51 state51.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state52 : {s : Snap // s = advance oracle packet51 state51.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet52 : List Nat := [
0x2e9b1c3690d1c2d0, 0x2952756b3f4b1c2a9, 0x87ef5bf6907c309, 0x16b464804784, 0x14ac9ef5bf690d1c875, 0x332000035587b, 0x427c921d568095587e, 0x52a4e853f4b1c2a9,
0x29b55c9ed52bb165afc875, 0x152756b3f4b1c147, 0x11aaa255403c86249, 0x2b20e853f4b1c12c, 0xbde9a7fd700132c9, 0x294abbb8ca5dc98075532d0, 0x46aaaa742afd0ca804597, 0x46deac857473ae7a2747553134,
0x2a4e853f4b1c12c, 0x152756b3f4b34134, 0xf83a0aaaa00d3147, 0xe9e0b2a00555285, 0x4fe959074061002a9, 0x74d6fb590ac907532ab, 0x29590756b3f4b52be, 0x2080009512d0,
0xa9e12d00742a, 0x1020b2a90055a4, 0x2952756b3f4b52be, 0x7cb01ae810f4b50b6a3, 0x54ea6c85626ccb50b130, 0x6c2d4b2d08d4b6b72b6a3, 0x4ab27b590a8255396426d5, 0x152756b3f4b5134,
0x329d33abef742a5959f2c12be, 0xe99d5f7ba152ecad96952be, 0x3a675277493f4b342be, 0x21ac15557fcdf065ee, 0x10a12aad0036d5, 0x8cc3370ac83bfe9d9b3c1783, 0x194e9b85641dfffb2d85e6b795, 0x33699592c83a0092b7c7,
0x10f4d6fbd680d2b7c7, 0x74cea4e853f4b342be, 0x86e3d3dcafff804875, 0x10c942a5593defff8015288c, 0x41d52ac9ef6d7fec30334694, 0x19b4ea9564f6480d2b88c, 0x3a959077c73f4b34694, 0x292854aae1eff80f5288e,
0x653aa5574defff801488e, 0x46d05593241e12b891, 0x43d54ba6d65bf6514cb2b896, 0x2f62aa95c3d6a7c00897, 0x3a95277c73f4b34694, 0x752a4e853f4b342be, 0x46ff0d372adfb3ecc692b694, 0x841f0d36aaadfb3eca92b898,
0x52a4e853f4b342be, 0x8532eb7f8485dbe92b899, 0x65c72eb7dac85d09aca92b899, 0x2aa498d5f64a43032b89a, 0x423f0a9af7aa900351f, 0xeb54a65801c489b, 0x20030ecc64ab89c, 0x836ea0ef55d7c1c3fbb51f,
0x4b72ac83be387ba5fe89e, 0x20ab20e853f4b34899, 0xaa927eaa49292cb4cb2b89a, 0x106ec369b55557183872b89e, 0x4b7ba6f5a9d0ecc66b77c, 0x19d1dd42af53c1f4b2b89f, 0x23577de4dd0748a1, 0xe8f61574ad8a157f4b2b89f,
0x747b0aba6d64b2157f4b31b8a2, 0x1b56842b61eb5360d48a3, 0x325d855d36b363f2ff4b31b8a6, 0x20aa4e853f4b3477c, 0x17292b2a94eaaaba97215899, 0x5a2bd4004bb8a3, 0x20000001d72775d6fd8555d75f2158a6, 0x4000000032775d6fd8555d75f2158a6,
0x2b20e853f4b348a6, 0x13952b6332eecc6ee8a7, 0x2a4e853f4b342be, 0x20e99d64f6b2dfbd9b07532ab, 0x4ceb20e853f469577c, 0x4ceb20e853f4b52ab, 0x3a7531e9ee55bf7a0f277c, 0x83aaa590565a9d1acd50b783,
0x20ea9564f7b63fbd1acd50b77c, 0x52b20e853f4b52a9, 0x4b53a850186cc2b50b2ab, 0x4b53a850186ccb50b2ab, 0x4eb20ac853f4b5130, 0x4eb20e853f4b5130, 0x15524c6a49292cb4cb2b2ab, 0x4b757f7deab8c50eccb50b51f,
0x20ab20e853f4b551f, 0x2b20e853f4b5130, 0x4f4ee774deb7ec072a9, 0x10755756c39557183875351f, 0x10752a4e853f4b52a9, 0x752a4e853f4b52a9, 0x46ff0d372adfb3eccb2b51f, 0x5f5aa6357deb7c0f2b694,
0x841f92ba6f55293eccb50b711, 0x52a4e853f4b52a9, 0x410aead8617183875351f, 0x82b7f000b3694, 0x20aa4e853f4b52ab, 0x2a4e853f4b512c, 0x2fbb526d203130, 0xc86a1a080a92b134,
0x1b34a4aec8529b062a9, 0xb96a12a080a92b2ab, 0x469590ac82480a92b2be, 0x12d642b2085297a9692b2be, 0x9e9593d85297a9692b2be, 0xa5641013f4b52be, 0x5641013f4b52be, 0xc8e0b2080a92b51f,
0x27aa9fea000fbb607, 0x21eaa9feaa080d2b711, 0xef9cbd2141ee77c, 0x215d0fe4dd321f06ccb31b711, 0xbfd42b61c9ba641a92b783, 0xb9e12a080a92b2ab, 0x13d54ff550471d4a92b795, 0x4204e5d292ece813481a,
0x549013f4b501f, 0x15902c500062, 0x1074340281112c, 0x20234f22be, 0x20234b4711, 0x2b29d70ca5518cd5177c, 0x1592c5000783, 0x1156421b6ac681795,
0x22ac82027f81795, 0x12980f9181a, 0x9ed70f4ea2fbdc953875, 0x9e9575ceac5b5149551875, 0x13d2ae1ead6551495875, 0xea549d0a7875879, 0xa83ae194c6a015187a, 0x10956461e80388c,
0xbdaaccd9dd66755383388c, 0x2ae399b6ad228187a, 0xe854216fa10588c, 0x1575cdb56787587a, 0x2ae1db5678757ae, 0xa4e12a901738187a, 0x1d4a92027875879, 0xb54d6a08028187a,
0x22a92027875795, 0x2197544eda7d4c350b1d9, 0xac820278751d9, 0x10fd2aeb9d0a55149577c, 0xabae475ddaea495875, 0x5419d0a787577c, 0x1027d846316d492b128, 0x549d0a7875128,
0x6ed6e6f00377c, 0x5ca052a98cd5795, 0xa9202787501f, 0x8d4b5128, 0x363840bc1f494f41d9, 0x23b0caaaff9d1d603436, 0x6c350aabed647295e94d341d9, 0x41d4aba6d647295e94d51d9,
0x7543d8ff494d347ae, 0x7cf5493ba003875, 0x47c94d28eb0d5879, 0x87aa1552565693ae94d3488c, 0x173c2554001891, 0x66433d2127094d5896, 0x3a9570d647293ae94d51d9, 0xaaa6642aafb529a5073ab88c,
0x20dad4950c274b5898, 0x8aa4ac8e4274b51d9, 0x4f4d9baad2074b589a, 0x41d50aabed64ae95ca94d3489f, 0x41d4aba6d64ae95ca94d589f, 0x3a952564ae93ea9cb589f, 0x8aa4eac274b51d9, 0x10ca655432fb78394d5898,
0x329d6ba6df673ea94d5898, 0xcda75ae9b24e7094d589a, 0xdaa4ea1557d9d8ecd094d589f, 0xeaa6f543d9bab4e06cd347ae, 0x157a9e907caa9cb58a6, 0xea549d18074b5898, 0xe9f7a1e4e7d5017289f, 0x13dea856cb4c9c087589f,
0x1b0c29574d9db41d094d58a7, 0xea549d00f4b57ae, 0x834336f4b2b898, 0x4115495918074b588c, 0x212dc324bc1ef4b2b89e, 0x411549d18074b588c, 0x10051bf4b58a6, 0x42080747acbee372b8a7,
0x10ca4de52e1e8f594a372b8a7, 0x11549d00f4b51d9, 0x549d00f4b51d9, 0x420ea85549494909cb57ae, 0x10752a4d853ea9cb57ae, 0x153eb9a50188c, 0x1f0f52a4d9413aca94d589a, 0x3a180002ab8a2,
0xd9e12a90078a7, 0x1f0f52a4d853aca94d589a, 0xb87a9b4dc9947e7d50158a8, 0x1b70f5423daa99c3eb90558a9, 0x752a4d853ea9cb57ae, 0x1154903f4b57ae, 0x426a55c3b0b09cb5896, 0x83ea15b0e4ca3f59ecd2b89a,
0x27a54d73855163b8a8, 0x54903f4b51d9, 0x4fa9b1ccc873eaa49727ae, 0x20ea4d950607c957ae, 0x53e356833ad0281896, 0x1b94feb807b389a, 0x27a5419d00e4f5232, 0xa85a7c95440]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked52 : checkPacket oracle packet52 state52.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state53 : {s : Snap // s = advance oracle packet52 state52.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet53 : List Nat := [
0x27a549d00e4f5232, 0x1d4a93a01875210, 0x104d6a080281232, 0x22a93a01875210, 0x154b41fcacaa4957ae, 0x1d951aae1e9da19dc95755, 0xa93a01875210, 0x49b0a1a8dc95755,
0xac6aa495756, 0x41d4a92078757ae, 0x4939398f68187a, 0x1d4a92078757ae, 0x84d50c94b600b5896, 0x14a92078757ae, 0x1b3b54004eab896, 0xa920787501f,
0x1f71610e61d9, 0x41d31aaca5de467caab95a30d210, 0x822a82eb70039c7ae, 0x83a6b0766c3732150cf587a, 0x292af9d652ee6cb55ef09ad9c89a, 0x841d31aaca5de461eaaaab94f09c210, 0x208aa0bfe83211cf1c7ae, 0x106405cac89a,
0x2557baca5dcd96abc0aec8a9, 0x841d33aca5de461eaaaab94f1c210, 0x41d6825b08ca109587a, 0x13fbba93207aec8a9, 0x16a8a7f7753d807c8a9, 0x41d4aca5de461eaaaab94f1c210, 0x1006083c2021008a9, 0x83a9594ec8c30f654b5210,
0x41d4a82ef2395877f4f1c332, 0x20ea55d6ef2395877f4f5332, 0x10752a0ec8c30f654b5210, 0x20ea54128c30f654b5210, 0x8905dd2b268d43654b51dd, 0xbc94d280bcf5332, 0x20ea5428c30f654b51dd, 0x20ea5652fe571ceacaacf5210,
0x83a959494aeb3e54b5210, 0x1045575bfe83211cf55c7, 0x4106ddb80f57ae, 0x86d365dd540f654692b7c8, 0x10752a0956b0f654b5210, 0x406520ca417845c7, 0x9429594b8722cc9a940aec87a, 0x159bf7fbb97b9ddb0928aa,
0x329d4aca5fcb219d9557280c87a, 0x3a076a5909664d4a74bfb8aa, 0x83a959494d90f654b587a, 0x216ad200008aa, 0x10752a094d90f654b587a, 0x194ea541776c8067b8ab, 0x20ea5412850f654b5210, 0x83a950bb292f654b2b87a,
0x821e1c84060fb8ac, 0x20ea542850f654b51dd, 0x8201dd6412e83210, 0x10752b268e6c21ed98287a, 0x41d0d3f201c2c8ac, 0x83ad74cfb96e41b3838ae, 0x10752a1472b0f74b587a, 0x1000049850bd34e4548ae,
0x2000483a959376413eccb58af, 0x100026c354ba7e7545d39ce4331b8b1, 0x10752a156b0f74b348b1, 0x10752a156b0f74b587a, 0x15d0379779b942018b1, 0x83a95934762f6ccb55ed, 0xca75ae99f73cc8038a9, 0x10dae9072171c943ec8b2,
0x20ea5428c30f74b55ed, 0xc9869593cfbfc8b228328b2, 0x83a2b866d676451ac7c8b3, 0xca752b2ff2c83d9828b3, 0x129ea1354204018b4, 0x10d8e1482436028b5, 0x10752a15cf0f74b58b6, 0x10c94a977840018b7,
0x11d86550ab250038b8, 0x20ea542850f74b51dd, 0x104551fc723cdb9cb5210, 0x83a959356b3f4b5210, 0x41d6ba67df64f094d55ed, 0x83a95707c727ae94d55ed, 0x10752a156b3f4b5210, 0x83a95935a36f4b587a,
0x83a9574cf8ecd094d58a9, 0x83a9574cfb9cd094d58af, 0x20ea542853f4b51dd, 0x4000001c3d6cbfdf43d90d4b5210, 0x369d4aca4a6f33b3255b294287a, 0x21ea565fe395ecf954b5210, 0x21eb65fefeebd559703587a, 0x2a356520d57848b3,
0x13d2b22ccea81f068b6, 0x8a95949665542b2555a942887, 0x21ea565feb5ecf954b5210, 0x21e81dabe9e738387a, 0x43d4acbfc723cad9cd5887, 0x10f5b279f7f0078b9, 0x21ea565feb5ecfa4b5210, 0x10f40ed5f4f1b94d5887,
0x87a951fc723cabb94d58ba, 0x3a959356b3f4b5210, 0x292ac6e00008ba, 0x10f5ae0fbe8254b58bb, 0x6cc34ab8f3333b23cf58bc, 0x10f52ae0f8e4f0d4b58bc, 0x4aaaa10baca283848be, 0x4aaaa10b9e283848be,
0x10f5ae0fbf81cf58be, 0x13d363aaccaa8197d0208bf, 0x10f52ae7ac2654b58bc, 0x10f5ae99f7780558bf, 0xd986d74fccc965a28c28c1, 0x10f52ae0f8e565504d58c2, 0x21eb5d33ee00358bf, 0x43d5d12aa55002b8c3,
0x752a156b3f4b5210, 0x2aaaa07ee3942018b1, 0xda75b2ff738a5a828b1, 0x179b33933bba2c874018bc, 0x66d22aca74259990afe83558c2, 0xcda455914376193e54b58c2, 0x41480a828c4, 0x752b22c8c33e54b58c2,
0x2e1ea564d92ccc857f64b55620, 0xbdc3a128038c5, 0x752b268c33e54b5620, 0x1b4ea565ef33b29d9f2848b6, 0xad9a5900078bc, 0x752b26853e54b5620, 0x87ad93cfb8b1acd587a, 0x3a35dd14e7164b06887,
0x19b4eb64ff32d99d9f383887, 0xcda75b27f996ccecdac955887, 0x4148048b1, 0x10f5b27f992cccecdac955887, 0x21ea564f3e3b4ecdacd5887, 0x752b26853f4b5620, 0x21eb5c1f70154b587a, 0x21ea55c1f7031cb587a,
0xe867aca2c803887, 0x14925d03210af742c8b6, 0x21ed8dd7b2d9990af4f58b9, 0x21ea55d6ff37690aabcf58b9, 0x6ed3aa97adcb6421d51c1b8bb, 0x10f52ae0f8ed250d4b58b9, 0xda75aeb7792c8b068be, 0x5cf0d52aa8b5048c2,
0x369d4abadfe765255b2848c4, 0x7433d327140d2b8c6, 0x10f52ae0fb5250d4b58b9, 0x566d3ad74cfc8b2e0f58c4, 0x8917e03c2c8c6, 0x43d6ba65e66ed2514d58bb, 0x55eca16ba40342c8c7, 0xb87ad749e42b32d14d58c7,
0x87a95707e6ed25504d58bb, 0x566d3ad74cfc8b2514d58c4, 0x43d6ba65e67652514d58c4, 0x24ea542853f4b58c7, 0xea542853f4b51dd, 0x800120ea5653a59d594aabf435210, 0x5f26ece8005620, 0x401a4caafbb7412106b87a,
0x205da1280038b9, 0x803dc1992c857540a106b87a, 0x8002de53231aca41550755555cbaaf2b87a, 0x10000641d4aca74aaa10eaaaab97432b87a, 0x800120ea5653a555d50eaaaab97435210, 0x1000241d4ac8a555d50eaaaab97435210, 0x9c9948332ab20bcf587a, 0x1f3dea541776c80d2b8ab,
0x41d4aca5dcb32aa4ba743587a, 0x41d4acbdcb3aa1d90d4b5210, 0xedea99dfe4a80c3587a, 0x83a9597e87d91cb5210, 0x93a12a0cc8038bb, 0x49d0d0664f0848c4, 0x87a9597e94f90d4b58c7, 0x9e4022ac8034ff,
0x87a9597ecf8421974841b5, 0x3a9597e87d90d4b51b5, 0xa547d287575838c4, 0x10f5b279d9f0852038c7, 0xea564013f4b51b5, 0xbd97a2803210, 0xab83a50ca3828c7, 0xfbb8ec752aeacc8565f674548c8,
0x752a2c793e54b58c9, 0x100026ceee9571ca550eaaad974358ca, 0xb816dd84242a50353f, 0x10005bc832d575e94a5d555b0433453f, 0x1000066cf2a9575e94aa1d555b0432b53f, 0x100026cf2a9575e94aa1d555b0432b53f, 0x8001367d4abaf4a550eaaad97432b53f, 0x8909577d8048ca,
0x20069506dd65f67432b8cb, 0x3e0ea55d6ee555d50eaaaab97432b53f, 0x2e4aab55d7a555d50a55f4a30fbb8cc, 0x752a2cf3e54b553f, 0x3670864d295642c68c9, 0xfd9dec32ff2941d06c358cc, 0x3e092ff292192c2c8ce, 0x2000bf04215534a52eaaf9ce43348cf,
0x6fd54219010aa805348d1, 0x7ecfaa15534a550eaaf9ce43348cf, 0xfd9f552ff295421552c3538d1, 0xfd9f542aa694aa1d5514e4358cf, 0xf83aa90c2a2ad9ca77466b28f, 0x10752a2cf0bf4b528f, 0x946a281c0e32c, 0x10752a2cf3f4b528f,
0x87a9571dfe7419506c33441e, 0x74fae3574fb9f4952c3538cc, 0x3a7d4aba7dfe74a1552c3538ce, 0x752a2cf0bf4b58ce, 0x752a2cf3f4b528f, 0xea54093f4b51b5, 0x3a951fdcd3ea9cb51dd, 0x3670554d294e3096c33428f]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked53 : checkPacket oracle packet53 state53.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state54 : {s : Snap // s = advance oracle packet53 state53.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet54 : List Nat := [
0x1b3ea55d3f7655f51ea96c3528f, 0x752a394d3ea9cb51dd, 0x273484eb0028f, 0x83a06eba6bf3ea9741541e, 0x83a95749e4a73aecd5436, 0x41d4a8500f4b5436, 0x2781dac8ae7094d553f, 0x1d4a8500f4b50c6,
0x1d4a801f4b50c6, 0x9a95935dc93e54b51b5, 0x12857595dd4b3292c351dd, 0x1352a095dc93e54b51dd, 0x4b7ea19367546a8e74331b436, 0x14b8c2a500035ed, 0x1352a15dc93e54b51b5, 0x8002df2b1e80153c541dd,
0x1352b20dc93e54b51dd, 0x21a55d6b79dd93e54b343f0, 0x8e571abad6f3a578654b34436, 0x3e5b0019d9cbb692b87a, 0x14d98000e92b89f, 0x1352a0adc93e54b343f0, 0x4feddae775833ba7b4353436, 0x4fc325768183b435387a,
0x1352a0adc93e54b53f0, 0x1352a2dc93e54b51b5, 0x26a5641a82654b51dd, 0x434abad6a58565f64f343f0, 0x21b346e0fb9e95b033436, 0x1352a0acf3e54b53f0, 0x25bf50aa8b50718731b436, 0x43e925201564,
0x1352a2cf3e54b51b5, 0x4e90957f0211c3341dd, 0x11b5cf297f770707531e1, 0x2354b8d652e5707503531e1, 0x1ff71ac9ce10211c3533f0, 0x235bf4acbcae6cea9a94f51e1, 0x4cf2127df5452aef8b2b5436, 0x20abdc8682909c17aed87a,
0x52b20cf3e54b51e1, 0x83ed71feca3e5643348a9, 0x3a5f6badfddc93e54b51c0, 0xdea5dae5d9d50130946436, 0x41f6badfddc93e54b51c0, 0x1b3b4b5d6fee0106436, 0x41f6badfdcf3e54b51c0, 0x52a0acf3e54b51c0,
0x8cd62ba7e5dd4a52adb46436, 0x472a115d3f2eea59d2adb435436, 0x466b15d277b2c8a3008ac, 0x9d2d74fcbd96657656e4aaf53436, 0x52a2cf3e54b51b5, 0x43fe9d3cfb8b0ecd341c0, 0x1281f97df4f341fb1e1, 0x36ffe95939dc0ff6cd51e1,
0x5ca6afaa1326a006436, 0x12801a970158a9, 0xd97d2b273b81d86cd51e1, 0xbfd2b273b81d86cd51c0, 0x26a5641836ccb51c0, 0x6eec61512107043341e1, 0x3265f4aba4e1035d008ac, 0x2e992bb87a5339828af,
0x6ec2ba64ae4ece99ccb538af, 0x365f6ba67ddc904f6ccb538b2, 0xdddfb5d33efa1eec99cd58bf, 0x5cb7e550d03068c8, 0xdddfa55d33ee7eec99cd58bf, 0x1b0d2a15cf0f74b58b2, 0xef86a8486eec3348b5, 0x1b9df6ba7e5eca286eec358bf,
0xdddfa8542a826eec3348c9, 0x1970adfa854341d494e4358cc, 0x3777ea15b1d542e8deece4358cc, 0xba67dcfd494d2358ce, 0x1b0d2a15cfd0f4b58cc, 0x1b0d2a15cf3f4b58b2, 0x1352a15cf3f4b58b2, 0x800000ab6518555ed729776f6cd348cc,
0xd8695167e9f74b58af, 0x8f254006a2a8042fa, 0x1b0d2a2cf0f74b52fa, 0x3766aa8b79d2daeeccb5325, 0x19096c32b34b, 0x5d3e5281c2c5fd, 0x1b0d2a2cf3f4b52fa, 0x1352a2cf3f4b51c0,
0x9642ac983d932fa, 0x27bafa52aba7ca5296ec72f93325, 0x86957364f0f74b5325, 0x10d2a0e4f0f74b5325, 0x3b77ed74fcbd947875178, 0x1d2fa564ff215364f7aaed616, 0x10d2a2cf0f74b5325, 0x13d2a6b9c2ae94d2b3f0,
0x13d2a6baa81ae96c353f0, 0x3a5f6ba7e5eca286eec35178, 0x10d2a2cf3f4b5325, 0x1d000663f0473436, 0xfca5ba3f750655b0435616, 0x10ca43719c20060647, 0x1f1f86e39b5700ed8e08af, 0x7c7ed7c94f0f6ccb5616,
0x230784486eec32b8af, 0x52a2cf3f4b51b5, 0x3ab7606a006cb3a92b1c0, 0x2178ea0e43d6f4b51c0, 0x86cbe95749dc0f56ecd5325, 0x26a5458374b51c0, 0xa5458374b5178, 0x25f0dd285bfb776550ab1b5,
0x1bf1bae8c04e821c0, 0x4b22a84d5280f52325, 0x26a54182774b5325, 0x152a5365ac98fd303535ef, 0x2ff4aba4f26e27f6ec355ef, 0x25b0d4397908139ec331b1e1, 0xa9a957fa41f6ce4351e1, 0x9a957fa41f6ce4351e1,
0x37e07f69000616, 0x1352af1c1f6ce4351e1, 0x1352af1c1f6ccb51e1, 0x25f0dd285bfb76f50ab1b5, 0x85fed749e4a12f6ce4351b5, 0x9a957f83f6ce4351b5, 0xbfc0d6c592f5d4d55ef, 0x1352af0376ccb51b5,
0xb96c1e101194351e1, 0x1352af1c1f764355ef, 0x85a4d97a5365f41ddd8ac, 0x864a7e957cfc96dfafbba2fb796, 0x169417a28038b2, 0x1352af062f74b5796, 0x1352af03774b51b5, 0x666564d91c8525ef,
0x432772b1e9403c332796, 0x5fe9504b26e265f674351e1, 0x1d59954d8c173fbcc9664d764f2b151, 0x26a5402f76435151, 0x6efd2a0bfcc8953415158, 0x26a5402f74b5151, 0x42d26d2b5280f52158, 0x52b2fdb00dd9821b5,
0x1693695a964294d5158, 0x4d4a830174b5158, 0x1b75f03b5931e12831e1, 0x19990210172280, 0x37630a55d27929a10172286, 0x37694a8280f4b52f5, 0x4361181dac9b89094d530b, 0x4767e9579cde64086ecd5314,
0x6c34a8280f4b52f5, 0x6c34a801f4b5286, 0x86544abe7e4decf094d52f5, 0x4d60615f804314, 0x546021283317, 0xe8fc5faa84486eec3531a, 0x747e9579e4dc486ecd52f5, 0xa941503fd7674d9131a,
0x15281499684a6bfb325, 0x2a0cc80435fa, 0x13fd82a07fae94d9161d, 0x17b87556b8, 0xde8c750a2df7baf9131a, 0x4d4a801f4b5151, 0x13a521facaec80d34158, 0x14a8fa50ca2982286,
0xa5418276ccb5158, 0x4f7e9579e4deec514d5286, 0x1bf00ccc83c352f5, 0x3f72b332d7cbdfac3439131a, 0x4f700456add6c3b61d, 0x2b21247ea02c2c796, 0x13dc0ba2b7f6ec3b87f, 0xcd997dba397b79d37f6ec35796,
0x3eaa9247f21501e087f, 0x52a6a41f6ccb5286, 0xa54141f6ccb5286, 0x532b27e9579e42d0ea46f5796, 0x46800000a929ae90b0ea467d8b5, 0x8695341fb665ceb8b5, 0x10000012b21246f2a0c8f008b8, 0x10d2a683f6ccb58b5,
0x52a683f6ccb58b5, 0xa5402f6ccb5158, 0x100003808001286, 0x1918992800158b5, 0x746a723ac95400a956db, 0xa54182774b56db, 0x1bf099930d80558bf, 0xa4a4aa93333a0ec8e7468c1,
0x4663370554d3f333a90e8dcc27d8c4, 0xe97d2aff9379d90565f64f58c1, 0x2957fa41f74b52f5, 0x86957f82af74b5647, 0x174cecb654dc72d90062db, 0x86957f83f74b51c0, 0x33f29b1bc002f52db, 0x2957f83f74b51c0,
0x4e903755931cbad65f64f52f5, 0xceddfa54169421ef5593, 0x52a683f74b51c0, 0xa5402f74b5158, 0x37e12130d80551c0, 0x52a0df23f4b51b5, 0x1dbbf6be7e4c7ef096c351e1, 0x13dfb5f3f26b7786ecd51e1,
0x14a54123f4b51e1, 0x2130d8a10152f5, 0x26b0348fc0f531a, 0xa54123f4b51b5, 0x14a801f4b50c6, 0x2b593f9643ece426151, 0x4a0541c80774b5151, 0xc84e00174b2b158,
0x17fdd96c342c178, 0x20541c80774b5151, 0x3ebe7a87e9017061b5, 0x139c0aa2a8071e1, 0x541c80774b5151, 0x2a102af3b85be875178, 0x42e77be7dcf3f4b531a, 0x87554000d2b512]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked54 : checkPacket oracle packet54 state54.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state55 : {s : Snap // s = advance oracle packet54 state54.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet55 : List Nat := [
0x2054580774b5178, 0x11a56a395c2f747b593, 0x234ad472b85ee82593, 0xafc0aa0c807514, 0x84697be5e6dca3f4b2b5a5, 0x4154580774b5151, 0x6c329a501b06593, 0x52955b3bc03465ef,
0x10af657cba4a3f47b647, 0x54580774b5151, 0x641eec6f8dde6178, 0x5458374b5151, 0x4a054120f74b2b178, 0x2502a6a4a0f74b56db, 0x2502a69a0f74b5178, 0x2502a683f74b5178,
0x6f76def9709b9421a4b56db, 0x320eaf5a9641550d1c796, 0x8cdd6b57b8400187f, 0x8157f9a0f74b56db, 0x102a69a0f74b56db, 0x755c2e66555a11a4b5796, 0x1970aec2c611c89c, 0x102a683f74b5178,
0x205402f74b5178, 0x2a1425366f523540e, 0x4a054123f4b540e, 0x100396f4b56db, 0x40a801f4b5178, 0x20aa6a4a0f74b540e, 0x2d90757776807517, 0x4154120f74b540e,
0x11bad473c9411ee82517, 0x54120f74b540e, 0x1041a1550015517, 0x66fed6a3fc9da81f0355ef, 0xabcaa85541f252e647, 0x2377a5fe42aa68f74b2b647, 0x2377a5fe42aa68f74b5647, 0x2a6a41f74b5647,
0x54141f74b5647, 0x101c84a1f4b2b6a3, 0x5aad505a12803796, 0x5402f74b540e, 0x4697be5c6fb23f4b55a5, 0x52f7c9cd616f4b55a5, 0xa801f4b50c6, 0x432a92281151,
0x2d75292281178, 0x42fe909514a50ddc3540e, 0x4ef0cd2c897b815a5, 0x7cb7e95d2e9674a5515c32b5a5, 0x96fd2a2dcb66e8755a5, 0x2503efdc34955ef, 0x12dfa545b85e8755a5, 0x5a97f485429b581647,
0x154ea448182c, 0x13f2dfa541d24a63515c32b89c, 0x12dfa5458a6e8758a9, 0x25bf4a8b00e8755a5, 0x2d7ffd941ef81647, 0xdfa5458a6e8755a5, 0x321b7c800b8a9, 0x2a0aecb25ef818ac,
0x4fcbba95d7fd24a63515c32b8af, 0x7ca00d30b5fc358b8, 0x4a94a8b00e8758bf, 0x294a8b00e8755a5, 0x33e0554ea835818bf, 0x14a8b00e8755a5, 0x25bf4a9a13b80591647, 0x41f4a9a1504138758ac,
0x4b7e4ebfaea54914958c1, 0x96fd2aff341e8758c4, 0x8d2fe4a8522818c9, 0x2790b747e380c9578a, 0x6fd2aff341e87578a, 0x25d772a8752486818c4, 0xa52aff341e87578a, 0x14a55e2c1e87578a,
0x14a55e06e87578a, 0x20eb52fe68522818cb, 0x56d7cb9a0f7c958cb, 0xa55e2c1e87578a, 0x40194c95544ab8cb, 0xa55e06e87578a, 0x4b7e9536df66e943589c, 0x96fd2a69ae6e875647,
0x6fd2a69ae6e875647, 0x12a52a69ae6e87540e, 0xa52a69ae6e87540e, 0x97226416c52647, 0x9521a080d9189c, 0x13a5ad5d1dcc8052b8af, 0xa5a99d18e641492b8af, 0x5c29484baba282818cc,
0x14a54d341e87540e, 0xfe85977525cd5818bf, 0xa54d341e87540e, 0x1095d460058bf, 0x14a805e87540e, 0x128157ffbc1e8755a5, 0x8157ffbc1e8755a5, 0x2502aff341e8750e6,
0x102aff341e8750e6, 0x6c03c800b5a5, 0x55e2c1e8750e6, 0x55e06e8750e6, 0x8d4000b578a, 0x22800020e4, 0xa805e8750e6, 0x4b7e90ffeca16fdc3540e,
0x41974abc049435841, 0x1bb0036eca92b8cb, 0xdfa55ed0687540e, 0x4b7e550fd75a16fc95841, 0x1bf1b8463d00df818c1, 0x125daff3434958ce, 0x170955a97f0b6406b2b8cf, 0x1bf4abc0487540e,
0x294abc0487540e, 0x17fa55ea906875841, 0x47be12b6f936eec2350b8ac, 0x17fa55ed06875841, 0xaa80181385, 0x124032a800511d, 0x9c757ad87fc2df818ac, 0xfed83a374b42df818c1,
0xfa55ef058758ac, 0xa8d54ba80181385, 0xfa55e025e95841, 0x10d64ebbca4ad4a5e428c1, 0x1f4abc0487540e, 0x14abc0487540e, 0x1504062d8354b, 0xf9401a6169435841,
0xf9401e169435841, 0x54106aeec32b870, 0x96fd2a6fbc7872b8ac, 0x6fd2a6fbc7872b8ac, 0x4b63a8201eec32b8b8, 0x36d07e8508dd4558c1, 0x2a1b1d416e8559432b8c1, 0x96fd2a6db86f59432b8c1,
0x12dfa54db70c49432b209, 0xdfa54d35c4872b209, 0xdfa54d347872b209, 0x37e06043df818ac, 0x37e95003872b209, 0xbfd2a6da8a26ec32b20a, 0x1709571ed80b818ac, 0x169e4b818af,
0x1b5b41db5f1a80b818b8, 0x17fa54db51449432b20a, 0xbfd2a6d9226ec32b20a, 0x1df030afc1bf818b8, 0x77d2a6d922674358b8, 0xfa54d35c4872b20a, 0x5411321ecd2b8b8, 0x3bf7ead0cb4d58758c1,
0x3bf7ead084cae2ae4f918c1, 0x5ee6c51b4006f918c4, 0x321b5dfab574228038cb, 0xfa54d347872b209, 0xa8e043df8120a, 0x4a94a9a0c4872b841, 0x21e859d548346b870, 0x14a9a0c4872b514,
0x14a9a05872b209, 0x295003872b209, 0x9408aeeb7e192a6ed490d514, 0x254859d506641495841, 0x9408aeeb65b92a6ed490d514, 0x25bf4a9a058751c0, 0xf8aefef92a6ed44d28e, 0x1bf4a9a058751c0,
0x866d6d4ce8dcad4a491c514, 0x866d763365a129ab6f915ef, 0x8fa1764b3bf81841, 0x2ff4a9a05875514, 0x1f4a9a058751c0, 0x86ee12a48029c514, 0x14a9a0587512c, 0x29500387512c,
0x54d0626cd51c0, 0x20dba5fdc6209, 0x55ef50074b8140e, 0xa9a0c4875174, 0x54363846e04df811c0, 0x10557fffb84875375, 0x16c862f81514, 0x10557fff878751c0,
0x2a71d655204df81375, 0x4155fe058751c0, 0x26bdef3eea59256fdc35178, 0xebbcaa664b754813c1, 0x55fe05875178, 0x23b0151b811c0, 0xa9a05872b027, 0x86e4a92831c0,
0x22b76452a95495375, 0x4715bb22b8eed495375, 0x4a52a95495385, 0xa9a05875027, 0x13ca6a495174, 0x1500387501f, 0x463aa85574064d50b027, 0x15241f9860c6,
0x23aa85574064d2b027, 0x6ca90d0419d54d2b0e6, 0xa93e2f8712c, 0x17fa542f6055c4e178, 0x9ea48406a90821fa, 0xabed4ef3204fec4e20a, 0x174f9254b7c0e28e, 0x235f680556c0e375,
0xa83295f873c1, 0x82aaa9ad6c1e12b54b, 0xabfdbaae6a4b2b28e, 0xba6f5a90b555fc35ef, 0xb5eafb25fb0a946fbb81f, 0x157fb42e6a4b2b20a, 0x15d0fd75459a5fbb28e, 0x157f9ae6a4b2b0ac]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked55 : checkPacket oracle packet55 state55.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state56 : {s : Snap // s = advance oracle packet55 state55.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet56 : List Nat := [
0x17fa542f6055c6c178, 0xbfda1737ec6c20a, 0x157f9ae6a4b50ac, 0x20003aa10615607, 0x55cbaee357992cd25fe81f, 0xab9565d2ae12cc6e5fe841, 0x1574cba55c2598dcb2b841, 0x1574cba55c268dcb2b841,
0x1b2f43fce455b870, 0x112955abc855555406fe141, 0xaad5cddc6b2e0cd25fe141, 0xab9565d2b2e0cc6e5fe141, 0x1574cba565c19a4b2b141, 0x1574cba54e6a4b2b141, 0x1074c942c102e841, 0x157cba54e6a4b2b141,
0x2974de857c6055cb58b8, 0xda7d4abe10cfd5cb2b8c1, 0x2974db57c6055cb58b8, 0x80000000257d4aa2a92abe6e8cb, 0x25a85545516f58cc, 0x14b9cec76beb516f58ce, 0x12abed5ee4617925cb2b8cf, 0x1574daa57c28dcb2b8c1,
0x8554d04ef58cb, 0x1574daa57c2a4b2b8c1, 0x9e4e5f830ab828cc, 0x99e4f60f8c0ab828d1, 0x3b36bed7ba86eabe6e8d2, 0x2b59342aa29f43af918d3, 0x157daa57c28dcb2b8d4, 0x157fa54e6a4b2b141,
0xba7d2be17d5cb1c8d5, 0x263596842aa2d46f6b758d3, 0x157fa57c28dcb1c8d3, 0x17fa57ce50951c8d6, 0x157fa54e6a4b5141, 0xba6d4ef2e30fd5cb2b8d3, 0x42ae9f3badcfa84f7cbbb8d8, 0x1bb0775541fe158d9,
0x1574fb54668dcb2b8d8, 0x4e075081e4828da, 0x1574fb4e68dcb2b8d3, 0x10fb0ac9fda3f45cbbb8d8, 0x21593dac9554139d4d2b8d8, 0x12c94ed64b2b76f63b5bf6fbb145, 0x2157fb547618dcb2b145, 0x157fb547618dcb2b145,
0x10ac9ed64aaad535cb2b8d8, 0x157fb54668dcb2b145, 0x157fb4e68dcb2b145, 0x47cbe9642cf4b68e, 0x8035680d5871, 0x4d2ba6d67dd541c86741b8d2, 0x87ca95541caec828d3, 0x2355d36b3eeaa2fce47b8db,
0x46aba6d4ef2e17ce47b8db, 0x4fd6472fbeeaa2fce47b8dd, 0x87aaafbaa8390c828d3, 0x268564f6b3eeaa2fce47b8dd, 0x23564f6b3eeaa2fce47b8dd, 0x157fb4e6a4b2b145, 0x12940d395048db, 0x157fb4e6a4b5141,
0xaba55d65655c07d5c7b145, 0x2a1b19477508dce6e829, 0x1574dacae838dcb2b145, 0x14bef54aa2fd5cb2b8dd, 0x2ae9f0668dcb2b145, 0x10a92b2b2496ee55c7b8de, 0x21593abacae838dcb2b8e0, 0x42a2ceaa85a56158e1,
0x21593dacae838dcb2b8e0, 0x1593212642018e2, 0x1917212642018e4, 0x2000005593dacae838dcb2b829, 0x4d2c9d5d75e17d5cb2b8e0, 0x42a2ced8542a56158e5, 0x2e639075529f08ec7b8e9, 0x2e63907552a578ec7b8eb,
0x2aff0668dcb2b145, 0x1574dacae83864b2b829, 0x2ae9f066a4b2b829, 0xbed6564d29aa8f550e8, 0x36a686ecd506f58e0, 0x26315755295591fd828eb, 0x1492a56caeb5a55868ec, 0x2aff066a4b2b145,
0x2157dacac858dcb1c829, 0xa955401573878e0, 0x8555efed65744bca4b1c8e0, 0x200000557dacae838dcb1c8e1, 0x80000000e374d84aa2fd5cb1c8ed, 0x14bef54aa2fd5cb1c8ef, 0x2aff0668dcb5829, 0x7d5d2ea1b0eaa0838e1,
0x152bef5a4cdf83c8ed, 0x42aff066a4b58eb, 0x2aff066a4b50ac, 0x1780ce8550e8, 0x2a067acaa9aea36c3f2e7690d141, 0x215739fba86d9e432b141, 0x41a8d51e09c591145, 0x16806655e5f3ab0cdbe5c52b145,
0x6d5a01955571e4e10cdbe5c52b275, 0x21574adc85fd6105232b275, 0x46e1f643b53f033f0, 0x2157fa5425d9cb2b027, 0x54778c355d015141, 0x55f2e0c14b2b275, 0x42aff495c14b2b027, 0x12bed52be1f55cb2b280,
0x2157da9557c164b0ab3f0, 0x2157daa57c39cb2b3f0, 0x57c035375536566c2177548b5512d3, 0x42a6caaa97aa06153829, 0x5ded5eb72b3610536ea3aaeb2d3, 0x2157dacae8485cb2b2d3, 0x2abb24acac8eb0d5875, 0x2574dacac8990d58ce,
0x1057268e0, 0x10a92a5292ff366afb8eb, 0x42aff4ac14b2b027, 0x46afb54a8285cb2b2d3, 0x42aa14aa5425d55d010d8f0, 0x46afb54a829cb2b2d3, 0x42aa4acaaa8735615428, 0x2357daee8485cb2b428,
0x2aff4ac14b2b027, 0x95f6a5906e032d3, 0x2fbbd1a5201332e, 0x27afa812abe6e428, 0x9a157fb41186faf2b569, 0x2157da9de56185cb2b569, 0x95f6afa36f8f6c7b5c2, 0x4d0abed6452fbd5c7b8da,
0x4a06bc8f6cb2b8f0, 0x155a6d555aa9909547e8f3, 0x54369b555f7556c84aaa35ade8f3, 0x10ac9ed64aaadb1dcb2b8d8, 0x2157da9de4685cb2b569, 0x10abed4b32b1a9f8d58d8, 0x541e8b554878f3, 0xa4925290a8b5271a,
0x10abed5b321564e47b8f4, 0x492abed64ceab7b2123b8f9, 0x92557dac9eba8f66def6d251b71a, 0x2157fb4fa24b2b71a, 0x101aab5e6c828d8, 0xb74aa3b3bd68163b8f4, 0x4d0abed5b325074e523b8f4, 0xb925574dacfba8cae082d88e,
0x15a8d5001668f9, 0x1528abbeeaad7b5d058fa, 0x24a855f6a7751fbbaaee863b88e, 0x42aff69c14b2b569, 0x2152b546f325db1a8771a, 0x20e7eaa14a9de4d09cb2b71a, 0xa8125554ead8e4b7552815233, 0x2aff69c14b2b233,
0x2157daed8b09cb2b235, 0x52fbd6a940ab82569, 0x807a57aa0615371a, 0x4a6edadaf56e7555a12b71a, 0x55fe0c14b2b027, 0x2157f946e2b55f44233, 0x961248401c2921e0, 0x20204211e08c11f8,
0x9baaaef9b97502af73ee6af531e0, 0x800d5d4ac93235, 0x2157cba54fa305cb5275, 0x2157cba54eb51cb51e0, 0x2157cba54ef1cb51e0, 0x55fedd5ab63aae8d553275, 0xa831f96a03561, 0x855f6a953f77b55c6c233,
0x2157fa54ef05cb5233, 0x2157fa54ef1cb51e0, 0x42aff4a9c14b51e0, 0x9d5427748909ec15141, 0x1000019d56645085509cb5233, 0x157fa54ef1cb5141, 0x2aff4a9c14b5141, 0x80000000a574dacae849cb1c1e0,
0x2fb0c921907c233, 0xad64d08f0464d275, 0x2157fa56b51cb5561, 0x2a51554a02035c2, 0x520aaca9d810c8745571a, 0x2157fa56f1cb51e0, 0x42aff4ac14b51e0, 0x42aa12aacea8529ec15561,
0xa9565aba0c11c15371a, 0x12abdd567541fbec15829, 0x2aff4ac14b5141, 0x20000957fb7538b5548931e0, 0x85607d00bad3561, 0x1000001e1559795a4dd29d7774b724d875, 0x6ce05ec83d03388e, 0x800000f5d559795a4595929d75decc6636ed875,
0x4a60fdd90038b8, 0x2157fb4ef1cb58ce, 0x42aff06b51cb58d1, 0x10abed764fc775483c8da, 0x215165dfecd507c8e1, 0x9fda6e556fc734b1c8f4, 0x542aff06f1cb58fa, 0x42aff06f1cb58ce,
0x257dab9e4b707c8d1, 0x12bed5dfed705ac8d1, 0x981b53bc81a1c8da, 0x855fe0c14b50ac, 0x55fe0c14b5027, 0x421cba95a26cb2b0ac, 0x42aff4a82cb2b141, 0x15292a501b063f0,
0x2574aba8658fec7b870, 0x21574ada6cb51cb2b870, 0x21574ada6cf1cb2b870, 0x2574ad868fecf0b8c1, 0x95d2aeb216b74fec7b8c1, 0x42ae95b4891cb2b870, 0xa5ea008d55c7b8ce, 0x2a57ad8548fecf0b8d1]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked56 : checkPacket oracle packet56 state56.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state57 : {s : Snap // s = advance oracle packet56 state56.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet57 : List Nat := [
0x4b269a7b75838e1, 0x152bd5d642d48fec7b8fa, 0x26a56df6cb2b8fb, 0x854959d75b5d57ec7b8de, 0x42af5b4891cb2b870, 0x42af5b483cb2b870, 0x20000957fb7538b06cf31e0, 0x42ae9f483cb2b8fa,
0x21596aaa4d692cb2b8fc, 0x42aff483cb2b0ac, 0x8dc79644d82141, 0x2f180355870, 0x1006a009538fa, 0x96aa25540058fc, 0x4f512aa166828fc, 0x831854bf9764c6a6fe8fd,
0x1026328297f3fa86c27558ff, 0x76654d93900, 0x42ae9f483cb5141, 0xb8c284b2906cb53902, 0x255924326aa9ed8572904, 0x98cd7873950332905, 0x42aff4942cb5906, 0xa94555908c3554855907,
0x4ab24864d554855904, 0x44dee836955398c1908, 0x42aff4852c69590d, 0x42aff4852cb590d, 0x42aff483cb50ac, 0x42ae9f71434b5141, 0x2a5536d9de296cb2b2d3, 0x3fef4ab64d2b3f7,
0x2a57adca4a906cb58d1, 0x42ae95b0d2cb5145, 0x855d2b601cb5145, 0x9aa193ad80ad7e5a152d3, 0x12c9d6e417d7ec2b52d3, 0x42af5b0d2cb52d3, 0x855eb601cb5145, 0x11b871520d822d3,
0x855d3e01cb2b76c, 0x2e334d3542afab5577f, 0x5c6e38b3270ec75583f, 0x15a5e5564af62955cb1c8eb, 0x855d3e01cb5141, 0x215164eab4fb4b2b76c, 0x897964152c83c8de, 0x42aff3412cb58eb,
0x152bdd567cb6906c6c906, 0x5cafb59d04355398c1908, 0x1905320bc10690d, 0x10d6b20e8782fa4d911, 0xa9a1aef83912, 0x42aff04d1a4b34908, 0x42aff04d1a4b576c, 0x5404ded52e83906,
0x42aff0d2cb576c, 0x4b2d973ce1d828eb, 0x855fe01cb50ac, 0x5419e96ad82141, 0xb434dd7545590ccbc3bb2bd55145, 0xbf8036a8776c, 0x13ba56e432549eecb58f3, 0x13ba56e42d49eecb58f3,
0x4155552aba0dd52b908, 0x2ae95b0d2cb58f3, 0x2ae9f0d2cb58f3, 0x168a1bc147a645d913, 0xb40525643251b9ece4750ab915, 0x2d0d4aa8b216a7e6ce4b2b915, 0x2af5b0d2cb5915, 0x42bca93296ac83917,
0xf847606bfb91b, 0x9faacb55ad4b7c2b50b8fb, 0x27eab325047692cb2b8fb, 0x3e118077291b, 0x21495555432549eeec1591c, 0x2aff4852cb52a5, 0x2aff0d2cb52a5, 0x206c1a12b8f3,
0x19f7779554d2b8fb, 0x9554ef496bbfed4d2b915, 0x83a64a02b47e841, 0x25553bd25a2a5cb2b8fb, 0x2557b06f7d06d4d2b915, 0x4aaa77a0a2a5cb2b8fb, 0x42aa1f51e734b5263, 0x9b5e0c9452a8212b8fb,
0x5d2ea373a806915, 0x2ae9f480f84b2b8cf, 0x4ce2cc864a0a9540fbb91c, 0x2b27f480bcb2b91c, 0x2aff480bcb2b8cf, 0x11ca14ace843686ba1591c, 0x1386a3555400391e, 0x2ae9f480bcb5829,
0x2aff480bcb5829, 0x4aae975494d470d5434, 0x56412e171d612b8cf, 0x2aff04bcb2b8cf, 0x1487de4e793f96ec11c91c, 0x12abdfbbcb635d611c434, 0x2aff04bcb5434, 0x1000000004ceef086c619d5cb2b829,
0x2aff483cb2b8cf, 0x2e97549ec35a9828d4, 0x1494134fae1bb79f9391f, 0xa5efde642d3e9eec11c38b, 0x2aff483cb538b, 0x2a12bcf27d3d828cf, 0x2f653696c3798291f, 0x297bf7796c35a9828d4,
0x55fe01cb5027, 0x418dc7faa5cffecba150ac, 0x1000029a928dd2b4ad953a152a5, 0x4d52b96e52b39aba953a152a5, 0x4d52aee52b39aba953a152a5, 0x2a50752b6becb52a5, 0x8ee0151645bb38b, 0xb8b51aa1003414,
0x6e55c174ac14b5434, 0x955c174ac14b532f, 0x955c74ac14b532f, 0xaa4c0c804414, 0x954d4ac14b532f, 0x854d4ac14b540f, 0x55c174ac14b5434, 0x82b51aa00381f,
0x10001b35b12158d9, 0x4e29d5c77183cb5367, 0x217e942a17a90291a, 0x55c74ac14b532f, 0x94c5a832a52946e03367, 0x94c5aade56756383a7e367, 0x54d4ac14b532f, 0x80a409968b9140f,
0x12bbd542514cb2f7fa191434, 0x10a9a0c14b51ba, 0xd807549e682434, 0x42ea8d500d581f, 0x2d5aa5216d0c918e5, 0x54d35c14b591a, 0x5af59b9f700091f, 0x55c773414b581f,
0x170baad003920, 0xab8e0c14b581f, 0x1316bad003921, 0x118cb59006902922, 0x94a4aaaafbcace9fdaf55baa5e923, 0xa9a0c14b51ba, 0x4257956ca4a8332f, 0x8541d0a0a95545e81f,
0x11e37be8dda5095545e32f, 0xbdf549912af67e91a, 0xa9a01cb5027, 0x54d69c333ca811ba, 0x401abbec05c24d32f, 0xa8d504074b813e6, 0x854d495c30d51ba, 0x94d0f75d8140e,
0x10a9a0c34ca8181f, 0x150295dc4d8ac, 0x24836b8191a, 0x94d0bb7b81923, 0x10a9a0c30d51ba, 0x8b2acec9581f, 0x9e3f72aaa81924, 0x40a9e0ae5495924,
0x40a9e0af495924, 0x8200a55546b925, 0x541d02a6546b927, 0x139a0552bb818ac, 0x54d06079fd2ab, 0xa9a0c0f0d2ab, 0x2f3b2656493432f, 0xa9a0c0f51ba,
0x15029744d2ab, 0xa802099d5544d32f, 0x6423b4c99e549538ab, 0x55423b4c99e54958ab, 0x1292a7d06281924, 0x32083f281928, 0x1524ec3d381929, 0x854d0d904d0ab40e,
0x2aff0d904d0d40e, 0x2a0e2d8192a, 0xa9a0504d0d40e, 0x5a1075bb1aa8192b, 0xa9a0504d540e, 0xa80fad644d8ab, 0x169d9ee5f72ac81927, 0xa9a014d540e,
0x129aeab01281927, 0x4d283a506c284929, 0x11aa6c85641b5c52d92b, 0x2685653b21d7fa9b4e4d92c, 0x9a1568643ab39acdc252d22d, 0x42ad0d853b4d50d22d, 0x207a83321b4e92b3e7, 0x8083558410fb815c7,
0x8ea353643b2339acdc252d92b, 0x54d34196810d22d, 0x54d0d96810d22d, 0xa9a056810d22d, 0x23564abb2d7faad47d3e6, 0xa9a050d0d22d, 0x9a0552bb813e7, 0x2f59265652131b5c7,
0xa9a050d51ba, 0x15340015027, 0xd9daa4952ca809c1ba, 0x46abef5a0f4a6f9c22d, 0x541eb15cb0d1ba, 0x4ed524a64e4b0d40e, 0x1175ca92b8ac, 0x46a8527e96acb54e464ab923,
0x2a0f59659fd923, 0x139cdd5520c8272be90ab92b, 0x541eb2c690ab92b, 0x1286ca7402ed92c, 0xaefa8e64cfbb6f72bb279dd92d, 0x1d5d7deaa566ddfce545aaed78f, 0x83e923a6472d930, 0x541eb2cb0ab78f]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked57 : checkPacket oracle packet57 state57.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state58 : {s : Snap // s = advance oracle packet57 state57.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet58 : List Nat := [
0x541eb2cb0d1ba, 0xbbc61a9d4cd478f, 0x2a5874a655c5d78f, 0xadac61825bdd923, 0x8bae18fcb592b, 0x102b2a900592d, 0x543cb15cb0d923, 0x547018ae59fd931,
0xa8a7ea97dde94b53933, 0xa8e0315cb0d931, 0x55f7adb7c86afc933, 0xa80915cb0d141, 0xa878c304b3478f, 0x54b90755487923, 0x15702d7b83931, 0xa80948cb0d40e,
0x32a90aa4f6725aeab297, 0x540f46d52e83442, 0x543cb2cb0d6df, 0x1b340a90ab935, 0x4995d51775469ca8b553937, 0x2042116542001938, 0x22c95577baa4bf9ca82b6172937, 0x115af573b0be9dc32a5d5b0bfb2c7,
0x64af75dd5d6bf9ca82b61725be, 0x5af75dd5d6bf9ca82b61725be, 0xa8092cb0ab297, 0xa8092cb0d141, 0x2a5c9a2d5c5d1ba, 0x21d9db4d2ca809c297, 0xa82d414b0d2c7, 0xa868c14b0d40e,
0xa83c14b0d1ba, 0x152e4f3e9ec6c2c7, 0xa87814b0d40e, 0x21edb4d2ca809c297, 0x2a29ad9a77531ca835be, 0xa82c24b0d6df, 0x15000cb0d141, 0x200000010b7ab9239a34fbb1ba,
0x54309a971cb2b22d, 0x103a8b3565297, 0x5419a971cb522d, 0xabf64b34ae6cd42c7, 0x2af29a934b2b1ba, 0x2d5fdbafbe9a55d2aa7ee02b, 0x5419a934b51ba, 0x20541e522d,
0x17a9cdae496cb912c7, 0x2500219140e, 0x2af017ce8c692b446, 0x2af51a9538cb31b1a1, 0x5d754aad49555a12b51f, 0x52af71632e8c692b3e5, 0x25037ee76c692b59a, 0x55e023e8cb31b1a1,
0x5f7aa556a5fed612b3e5, 0x1342ba3524d34b2b2da, 0x55e023ba4b31b1a1, 0x55e023bcb31b1a1, 0x2fbd54e833b365adbb446, 0x2af017cbcb2b2da, 0x12bd5f54dae1496cb2b2c7, 0x17deaa74b77b365adbb3e5,
0x17deaa75f7b365adbb3e5, 0xe93e12f85446, 0x2f75d590e854b7767dbb594, 0x55e023bcb2b1a1, 0x2f2870c2c7, 0x5d7553a495412fc2da, 0x55e023bcb51a1, 0x465ac803dd023e5,
0x541e3e8c692b51f, 0x541e3bcb31b51f, 0x541e32e8cb2b594, 0x541e3e8cb2b594, 0x250557437df576a835be, 0x541e32bcb2b38b, 0x541e3bcb2b38b, 0x10a4e5b283c51f,
0x541e3bcb51a1, 0x541e0f5cb2b38b, 0x541e3dcb2b38b, 0xa83c14b2b38b, 0x43183ad52ca81c594, 0x95f7add2bd8741eac59a, 0x541e0f5cb55a3, 0x2a0f5b7cb55be,
0x36148fbb766eac6df, 0x541e3dcb51ba, 0xa83c14b51a1, 0x29b954846aa8ca01ba, 0x2a1e7ca5cb2b263, 0x543c3a5cb2b263, 0x2f51852138d55c20fb38b, 0x5f7a190b6e7d5c27b5a3,
0x543c3dcb2b263, 0xa87814b2b263, 0x5406ca5cb2b38b, 0xc8b60b55a55be, 0x205c1a12b719, 0xa802a5cb2b38b, 0x549d71ae9dee7d5c24bb569, 0xa8035cb2b263,
0x15000cb2b263, 0x408061538b, 0x5406ca5cb55a3, 0x128a11eb6501609, 0xa802a5cb55a3, 0x218fded52ca81c594, 0x4b6019ca867c719, 0xabada417a153271a,
0xa80915cb5594, 0x154bfb5dedd549771a, 0xa8035cb5594, 0x1500184b55a3, 0xa87814b571a, 0x3e69640b69e53770, 0x83ee56552baa5ae835776, 0x15000cb5141,
0x20105554d0b1a1, 0x5406ab54d2b1a1, 0xa8095504d2b263, 0xa80d504d2b1a1, 0xa800b54d2b263, 0x6654a5bcecf2594, 0xb984ba4dd46b594, 0x25856ba4dd46b5a3,
0x1500104d2b1a1, 0x541e1b4cf5232, 0x54b93c14a9b81263, 0xd9a9054cf2b43e, 0xa82ea1c190a981b594, 0x1500154812b5a3, 0x150016812b232, 0x541e1ad4f5263,
0x541b93c49d813a7, 0x20b83343e, 0x150012c32b594, 0xa82e48c9050d5a3, 0x2fe7b0a4770e811410, 0x150010d2b1a1, 0xa9723c281232, 0xa80f0f5263,
0xa8020a55544d32f, 0x15000d501f, 0x3ee6b872accea83027, 0x12952ed0014141, 0xfad2f20061a1, 0x5dfee6d855575dd4f4263, 0xb9ae6d855575dd4f4141, 0x1735cdb0aaaebba83141,
0x40000d77fb9b6a5552a83263, 0x3ee54b8bd551a532f, 0x10b81296853a7, 0x3ee6b8b955554a41410, 0xb9ae6daeaaa8dd4f4263, 0x135cd5aaa8dd4d5141, 0x9ae6d95575dd4d5263, 0x3e5cbb429f5285594,
0x1d480352855a3, 0x1f2e54cd4bcace856d0, 0xbb43275519c571a, 0x9ae6bd575dd4d2b263, 0x4d736fde55fd4cb2b28e, 0x94a976840f56d0, 0x135cdb548dd4cb2b6f1, 0x135cdb68dd4cb2b6f1,
0x15f2e54cd90baadcb815594, 0x26b9a38dd4cb2b141, 0xe836148d51d4, 0x15d6e855ecb7e558612b263, 0x135cd1f5eccb2b13e, 0x4f5c90815d95507594, 0x20000680356523b6f1, 0x4a6b9a38eccb2b71a,
0x26bb4238eccb2b77c, 0x1735cdb5d955308c578f, 0x2e695f6a5907793, 0x135cd1d7eccb2b794, 0xbda281d647b813, 0x1484abfe8a11c33711dd, 0x200000009a6feea5d1576e4abe1344dc, 0x1739a50f9d656e54af31b1dd,
0x15dd686ecb7e5586150b4dc, 0x4f5d242a900a12b251, 0x135fde38eccb2b71a, 0x26b9a38eccb2b13e, 0x135ffc365551b815141, 0x4f5dc773ca4aa10371a, 0x80000000e0611aaf804314, 0x200000005a94b6b6efb2eaa11ce55615365,
0x19292a1599fb0aa87ce92b77c, 0x135c6b1f5ddcb2b365, 0x135cd1f5ddcb2b141, 0x26b9a38ddcb2b141, 0x4a6b9a38f4b2b365, 0x135cd1f5f4b2b410, 0x26bb4238f4b2b5e3, 0x1739aeb61f1aaaaadca84331b1dd,
0x135fde38f4b2b1dd, 0x17db254555758d55574e131b444, 0x26b9a38f4b2b13e, 0x2535da17a9dd4d2b141, 0x5a14a8296a831dd, 0x3ee6b8f52550ea83365, 0x2535c7a6a85dd4d2b365, 0xfb92aef4ee875563b410,
0xbfbac6fe003444, 0xfb92afefbd95391a80b4dc, 0x129ae6d954fddd4d2b365, 0x129ae6bd4fddd4d2b365, 0x5cd718a92ca83410, 0xfb9aee94af675264dc, 0x100caa039744e5e3, 0x2535cdb3ddcb2b130,
0x4a6b9a25dcb2b130, 0x1718959145141, 0x26b9a25dcb2b130, 0x4a2cb9cf65530b5365, 0x4a6b9b6155312354dc, 0x2535cdb2ba64b2b77c, 0x4a54b9a3d28d5794, 0x4f52b7341a6829]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked58 : checkPacket oracle packet58 state58.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state59 : {s : Snap // s = advance oracle packet58 state58.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet59 : List Nat := [
0x4a6b9a274b2b830, 0x1708371a85516684f, 0xad5d2e950074864, 0x17d0aa0258cf, 0xa9ed2e9501c14864, 0x1305fa5038ef, 0x135cdb25f4b2b8f4, 0x135cdb3f5232b8fb,
0x135c6bb3f4b2b748, 0x135cdb3f4b2b748, 0x26b9a274b2b130, 0xfb8b2e704aa10313e, 0x1132a655800b71a, 0x1000000571a855345748, 0x12ae81d4c800ed830, 0x1f735cf93ddd23b8f4,
0x5cad096521ddcb58fb, 0xa8ad1d62b906, 0x3ef2a9e86d1d62b922, 0x4a1db873ddcb2b923, 0x4a6b873ddcb2b8f4, 0x4a6b873f5232b923, 0x4a6b873f4b2b8f4, 0x94d70174b2b8f4,
0x2a4a410653255345922, 0x2a499c185d321550b45923, 0x15252032993f6c592b, 0x4000d524ce0c2e990bf6c5923, 0x5f495338bff2993f6c5933, 0x26b9c13f5232b0f7, 0x26b873f5232b0f7, 0x210edfc93f4b2b781,
0x13a57e99999529a2b8bb, 0x135d469294ab20baea8612b923, 0x10edfe413f4b2b781, 0x21db9c13f4b2b781, 0x1019295674a00b8bb, 0x135fe413f4b2b933, 0x26b9c13f4b2b781, 0x26b873f4b2b0f7,
0x46e0fcdd2d59063b781, 0x774185d2e074b2b5c1, 0x4d70174b2b0f7, 0x4e3bb9ce2a65235130, 0x1d160875c1, 0x26b9b62d232b77c, 0x1f735fe412adfc83781, 0x4a6b9cf651cb2b027,
0x4a6b9cf62cb2b027, 0x4a6b9b62cb2b027, 0xfa8c13570aced8d9df09fab28e, 0x26b9b62cb2b027, 0x94d73415232b77c, 0x4a6b855df87794, 0x94d73414b2b77c, 0x54971926fb292b8f4,
0x54949255978200906, 0x4d739c15232b134, 0x4d73415232b134, 0x9f5c00ba858f4, 0x5250b674c0e9615933, 0x12ea65c13e15937, 0x14b664b3a3074bb75939, 0x148742e6caefd55a12b93a,
0x1485aff22dda9555a12b933, 0x9c1e821b54d593c, 0x26b9a3dcb2b93a, 0x9ee0b4c8793c, 0x435773414b2b28e, 0xba492acbc103d93d, 0xeeb755ed65ee5348612b93e, 0x4d73414b2b027,
0x9ae004b2b027, 0x8000002a541785de60f7, 0x25164b27b2a9dde6134, 0x326ea0976efc23528e, 0x19b75b70976ede3528e, 0x2000003046ab6eb6729d5de3528e, 0xc80b25d23b77c, 0x2535a7b3ddd232b933,
0x2534afb3ddd232b93a, 0x15292bb7e93ddd232b93e, 0x4a683b3ddd232b933, 0x5421d95543e54692b58c, 0x5ca1d964e25dd612b58c, 0x4aa550cdba82505cb57c8, 0x43f08260175612b93a, 0x2242557db61529a12b893,
0x12bb6da7b3ddcb2b93e, 0x26a843b090dd4c7212b5e3, 0x2a10eda7b0a5ddcb2b940, 0x954aae0095dc7b12e, 0x2a10eda7b0bddcb2b940, 0x87b98e4eaeb2594bd75d5a131b266, 0x21bcaaea0174f0b5a8, 0x131cadd5b290bdd4d612b941,
0x23b98d5765675a9d3e8e31b942, 0x115a5d90643cae84945, 0x250eda7b0bddcb2b940, 0x5421ba82aa595305dd612b5e3, 0x250eda7b3ddcb2b266, 0x66cb5928558c, 0x98d639d9b1d56e55d5a2b93e, 0x3763aece825940,
0x46eb63ae9cd825941, 0x100000531af5e42b63aa8d5d5a12b93e, 0x129b3aab63aaa8dcde5942, 0x100000531af5d2b63ad5dd612b93e, 0x957733b27ba8d5d5a12b942, 0x3265ece85945, 0x36eb65edd834947, 0x4b7ab6eb65ece82153948,
0x4b72ab6eb65e9cd8215949, 0x255d9bb4e155dd612b942, 0x52f5555bbbd5ae9cd82594a, 0x8000039bf2b7765deab821594b, 0x52f5555bbbd5aedd821594a, 0x2535a7b3ddcb2b266, 0x5421d83b0bddcb2b6cf, 0x2303e4a5ec80693a,
0x5421d83b3ddcb2b5e3, 0xb9afa8557565435bd555530e12b5d5, 0x4a1d83b3ddcb2b5d5, 0x290c2042075e3, 0x17192102196856cf, 0x109a4e9681593a, 0x4a2aae810bddd612b942, 0x44aacaa82f5612b94a,
0x4a683b3ddcb2b266, 0x4ce5f7549c7a0215285, 0x4aa14c8641d55b0655d5, 0x1297dd6df615564b2b933, 0x4aa152c849d55b065942, 0x152bb6da7b3f4b2b94a, 0x4952cadd49bb3f4b2b933, 0x94aa52801212b94c,
0x2a50eda7b3f4b2b94a, 0x21bd2ae015647b94e, 0x9c15555ab76139e12b94f, 0x250eda7b3f4b2b94a, 0x4a1d83b3f4b2b933, 0x4b676a150181d94a, 0x4c6e3a55d615593083594f, 0x269556cbd582950,
0x4c6e0b8dd5d615591835952, 0x15192a52c852b265ac9cc830d955, 0x8b931b9ede42b672e8e4b0d955, 0x32514de4a7b3d65235956, 0x2535a7b3f5232b958, 0x4a683b3f5232b958, 0x4b676a15018694a, 0x4000014c6e0b8dd5d61555835952,
0x251dda7b3f4b2b508, 0x12956150186959, 0x26bee3c855d6155b0835877, 0x4a2aaa5413d65612b94f, 0x2535a7b3f4b2b508, 0x4a683b3f4b2b266, 0xf85556758a35508, 0x251de4a793a9dd4d2b899,
0x25155642a5dac954a95933, 0x4a6b4e25dcb2b958, 0x4a3bb4e274b2b95a, 0x4a6b4e274b2b7e0, 0x4a4acac8e075235958, 0x12b86bab761add74b2b89e, 0x2570d77ece05dcb2b89e, 0xa964151605dcb2b95a,
0x252577ece05dcb2b89e, 0x94d06274b2b266, 0x4d09550abbdfbfde8757e0, 0x9a12aa157d5b55375538e1589e, 0x54d5c29b755d9db5aa9a4be12b95a, 0x1751a86f2577b5aa9a4be12b95a, 0x8fd6e800212b95b, 0x74d09548f08f195d,
0x45ba8d43790a80fe12b864, 0x1000057181293c5295e, 0x10d5dae1b3f4b2b864, 0x13967001a12b95a, 0x890952acdadaa9bbf5612b95f, 0x10d5da7b3f4b2b864, 0x4259bc94e2565232b960, 0x5ce2cceaaeddeede8e12b961,
0x1738b321577bb4de8e12b7e0, 0x8000007afad4855c2565612b7ae, 0x8b738a6f2101212b961, 0x2bae6c87ceabaa032962, 0x11ddae1b3f4b2b7ae, 0x2e716642b2955d51a12b7e0, 0x11dda7b3f4b2b7ae, 0x1352a7b3f4b2b7e0,
0x135a7b3f4b2b7ae, 0x2683b3f4b2b7ae, 0x4d06274b2b266, 0x94d4a8206d232b7ae, 0x943b90a8224d6157e0, 0x94d4a82055cb2b0ac, 0x94d4a8206cb2b0ac, 0x94d4a8406d232b7ae,
0x94d4a806d232b7ae, 0x943b4a8055cb2b864, 0x943b4a806cb2b864, 0x131b8e957aefe4d2b893, 0x94d4a9c14b2b280, 0x1f3d557de426d23b2a5, 0x26943b682055d612b89e, 0x1072bb5d4eeaa0d33be12b6f0,
0x20e50dd4eeaa0d33be12b6f0, 0x17c99615552aa83c48d2, 0x4a1ba9de5206cb2b89e, 0x235eb9557cee36eac94528ec6e3e132, 0x4a1db4e3dcb2b132, 0x943b69c14b2b132, 0x168ddebb2ef294a555a2b14f, 0x148eba76f17e5a12b1ff,
0x943ec8076554b, 0x2b31bbd765de5206d62b14f, 0x94d69c14b2b132, 0x12922840d5c7b14f, 0x20656151ff, 0x943752b840ecb2b280, 0x2025164a0032a5, 0x5c90c9206d23b5ce]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked59 : checkPacket oracle packet59 state59.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state60 : {s : Snap // s = advance oracle packet59 state59.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet60 : List Nat := [
0x861ebace97654e1595417e66f, 0x322c32bf0d9ed62b6f0, 0x10d72325774533ecb2b66f, 0x11b2325774533ecb2b5ce, 0x4a4aee980ecb2b5ce, 0x525086fd204e561566f, 0x250dd77ed206cb2b6f0, 0x54a1baea4e0d5cb2b8a1,
0x2a50dd76fce0ecb2b8a1, 0x949b53820d5cb2b8f0, 0x250dd77ec26cb2b6f0, 0x2e2aeaa5206d23b8a1, 0x57cb5595b005612b8f0, 0x128aabb7e9696cb2b120, 0x86fd21b056595f, 0x2515576fd206cb2b0e6,
0x1528aab2b7eeb95530b5120, 0xa4d2c83aa007418a1, 0x2515576fc26d232b120, 0x2a1da12b8e9, 0x129a0c14b2b0e6, 0x17550a804e5612b120, 0x10b8601d5c7b132, 0x17392b3aaafb9065a12b5ce,
0x43b4a9c14b2b5ce, 0x84d790816d232b6f0, 0xbaa855e306d612b8f0, 0x1d03a06642af7965a12b960, 0x4d4a9c14b2b120, 0x26b4f62cb2b5ce, 0xb7ce4ab64ed90610ab6a8, 0x4d69c14b2b120,
0x9c959592a5655533ef55a2, 0x9a0c14b2b0e6, 0x4a6c85412a9dde35120, 0x4a3ba543ddd232b266, 0x4a3ba5413f5232b28e, 0x4a3ba543f5232b266, 0x23ba543f5232b266, 0x4774a82d232b266,
0xf9369280728e, 0x4a3ba5413ddcb2b5ce, 0x4a3ba5413f4b2b5ce, 0x4a3ba543f4b2b5ce, 0x955ed542a19d51d5cd62b6f0, 0x170ded542a19d51d6562b6f0, 0x23ba5413f4b2b5ce, 0x23ba543f4b2b5ce,
0x4774a82cb2b266, 0x4a4ab43f5232b068, 0x212d740015ce, 0x4d4a82d232b7ae, 0x4a1da5413f4b2b8f0, 0x109d612b93e, 0x4a6a543f4b2b8f0, 0x26a543f4b2b6f0,
0x94d4a82cb2b0ac, 0x4d4a82cb2b0ac, 0x116cd2d266, 0x2637703b3320d5dd232b6f0, 0x131b83f3b2193ddd232b6f0, 0x4a6b413f5232b6f0, 0x4a6b43f5232b068, 0x5234592aadd632b6f0,
0x80c9f6e74a00b77c, 0x40000abba6ccbb86756556f65a32b279, 0x26b413f5232b279, 0x26b43f5232b068, 0x4d682d232b068, 0x4002c3c96764d99905d5664f2b279, 0x4a1abb43ddcb2b3f7, 0x8c9531bb57b22f53e12b41e,
0x462aa943b0eccce96d665e12b41e, 0x4a1abb43f4b2b3f7, 0x996525643c1b41e, 0x4002c3c98dbba5999055f5ccf2b279, 0x4a1db423f4b2b279, 0x4a1db43dd4cb2b6f0, 0x4a1db43eccb2b6e1, 0x25b7555b57fb4bf5612b5fb,
0x4a1db43f4b2b279, 0x4a6b43f4b2b279, 0xb9d259f77b9d2de8e12b3f7, 0xa8a5556cc8036e1, 0x14fbb43f4b2b3f7, 0x21db43f4b2b251, 0x26b43f4b2b15e, 0x4afb52c89b06251,
0x943b68505cb2b279, 0x943b6851cb2b279, 0x943b682cb2b279, 0x94d682cb2b279, 0x2aabeeefba53783328, 0x4d2c82cb2b3f7, 0x4d682cb2b068, 0x414669561075de4232b0ac,
0x64a695635de4232b0ac, 0x55e92643a080a90d15e, 0x200000030f25345930d6f5fc235279, 0xf832564163b328, 0x156ae4c63fc9b965abb6eb27690ab30b, 0x2af4de837a080a90d3f7, 0x9477480ddd232b30b, 0x94d0a822e4b55fb,
0x1f73666742df0c8c161d, 0x9477480f5232b30b, 0x7d2505555680d5604, 0x4a6a4a3f5232b0ac, 0xfb92b3aa7fa1ddd26635, 0x52a35c5ab6a8, 0x94d2a80ddd232b635, 0x4f954941632b6f0,
0x1167b055557543b67378375f, 0x94d480f5232b0ac, 0x21a43552b325e8a32b30b, 0x157a6c7a90b4209dd4a90ab353, 0xa87b1856ccf8ef5d5632b353, 0x150f631426daafca85290ab635, 0xa879318a137c7b6ebee90ab635, 0x150f2630b25996a9dd5632b353,
0xc94d96ccb555f5ccee32b279, 0x947702ddd232b635, 0x101eab25996bdcd232b325, 0x55e9b18ec2816357ae, 0x947702f5232b30b, 0x4a69a3ddd232b279, 0x3ee4a95fc0ddd26353, 0x94d02ddd232b279,
0x4a69a3f5232b2db, 0x94d02f5232b0ac, 0x129a01d232b0ac, 0x987925643c1b279, 0x17f06928072db, 0x3253665532955b0612b30b, 0x4a6a4a3ddcb2b328, 0x190b9280015635,
0x20005364a51b20aade8e1537ae, 0x1000070f250ec5994aaabeb8212b864, 0x8198c0055f5cc2e90ab893, 0x1000750f26314325994aaabeb8210ab87a, 0x947702ddcb2b30b, 0x470d5b00f587a, 0x9a3e45941b893, 0x4592b429280a12b898,
0x139e368d9d48e5e12b89e, 0x1000b1ea55c6d0b320de8e10ab7d8, 0x94e173d703523008b5, 0x113250ee459d2abea8612b867, 0x1132536459d2abea8612b867, 0x947702f4b2b30b, 0x15b06a48074df, 0x4a1d9a3ddcb2b864,
0x4a69a3ddcb2b328, 0x4a69a3e54b2b864, 0x4a69a3f4b2b328, 0x1160ba1c10612b41e, 0x64aa9d5908ec5718212b864, 0x22e4a4acf8fb0612b867, 0x64a4acf96c1b0612b867, 0xc943b02ddcb2b864,
0xc94d02ddcb2b41e, 0x943b480ddcb2b864, 0x9f3e3a9fcabfc1a12b893, 0x9563480ddcb2b898, 0x94d480ddcb2b864, 0x52aa0a55c007b898, 0x6eca9bb90ec1b0612b76b, 0x33a549daacf96c1a12b893,
0x94d02ddcb2b41e, 0x7cd31a94b216eacafa5653864, 0xc94d02f4b2b893, 0x94d02f4b2b30b, 0x192876005cb2b328, 0x45c9495934105a12b41e, 0x1929a01cb2b328, 0x12876005cb2b280,
0x101fa4802150b41e, 0x1b35f28297ff5196c2b576b, 0x9563078dcb2b841, 0x3eed9559d044ab82867, 0x366be152fe3196cb2b893, 0x94d4838dcb2b328, 0x128b2009cb2b893, 0x129a005cb2b280,
0x129a01cb2b0ac, 0x4e14d0eefaf2b280, 0x9d4ab7fa999995505a2b30b, 0x421d952b1656432b2cd, 0x546694ab32aef200b328, 0x116e70a01c612b841, 0x2e3546303866ed6f5319, 0x400000b1aa31acd066f53e12b893,
0x8d3c801cc839189e, 0x21d954a68e54b2b1ab, 0x2ea295574cf32ab3203230, 0x83a54ab6d02ac822cd, 0x230412ac800b328, 0x21ab94ce3f4b2b230, 0x21ab9523f4b2b1ab, 0x9456a55efde6e2e47b230,
0x21d8dca3f4b2b30b, 0x190ea5641a2b319, 0x21ab9a3f4b2b1ab, 0x21d9a3f4b2b1ab, 0x269523f5232b230, 0x15718a05665200b2e5, 0x269a3f5232b230, 0x233346e00002fe,
0x40000001738b32128337aa5f0ceb30b, 0x269a3f4b2b152, 0x4d342cb2b152, 0x4d02f4b2b1ab, 0x84d483cb2b145, 0x4e924ba994c83230, 0x4d483cb2b145, 0x9a01cb2b027,
0x25165c7eee25dd26068, 0x263165de6ee25dd22c068, 0x4a6b8cae2752350ac, 0x4a6b8ee275235068, 0x4a3bb8eef51a11c0ac, 0x5c307b547c0e6, 0xfb8aaae329203132, 0x1f7255fc323dd4c6c145]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked60 : checkPacket oracle packet60 state60.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state61 : {s : Snap // s = advance oracle packet60 state60.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet61 : List Nat := [
0x9879d6a81c4152, 0x3ee4ab8ee25dd61c145, 0x4a6b8ee274b5068, 0x800000016534b3f36553b811c0ac, 0x4a6b9a274b5068, 0x1f735fd4b21f46c0ac, 0x1f714ddfd321f46c145, 0xa4a0b19dcd50d18e,
0x4a3bb8e3ddd2351ab, 0x4a4abf81ddd235230, 0x4a6b8e3ddd235132, 0x251ddfd23ddcb50ac, 0x4a3bb8e3ddcb50ac, 0x250edfd23ddcb5145, 0x2535fd23ddcb50ac, 0x9e83773781c4145,
0x4a6b8e3ddcb50ac, 0x2535fd322e4b5132, 0x4a6b8e3f4b50ac, 0x94d70174b5068, 0x263164b277a9dde60ac, 0x4a6952e25dd2350ac, 0x200000006d04eaa854b0bb82132, 0x4a69642e25dcb5132,
0x4a6952e25dcb50ac, 0x4a3bb42e25dd235132, 0x2515566dd422a9dd5635145, 0x15064127c1ab, 0xc80156de6230, 0x4a6b42e25dd235132, 0x8000000d31f96a5355abe0f9c145, 0x4a69ae25dd235132,
0x2e785542b54d1c145, 0x13ac7d55280, 0x11b8f36eb6e2a9dd5a11c2e5, 0x25366ec2ef53b8211c2f9, 0x4a69ae25dcb50ac, 0x3254aeacb5540ef5132, 0x119a63531a83b22f53e152f9, 0x8c5931a95564bb22d653e152f9,
0x4a1d9ae274b52f9, 0x4a3b952e274b530b, 0xa4a08450c9765c319, 0x256cc8dd423d65235325, 0x2aa52865b2d2bc9e15320f, 0x4a3b9ae274b530b, 0x4a6a4ae274b520f, 0x251554ef3213d646952c1,
0x2a5285543b271bf47552e4, 0x251554ef323d64b52c1, 0x4a69ae274b50ac, 0x947790e436811c20f, 0x2525642be5b54d1c2e4, 0x4a4aee9805d4d2352f9, 0x1f725764a4a9dd47c30b, 0x203f554f3756531a,
0x4a6a5625dcb52f9, 0xeec9a5302325, 0x2515567de5c753b811c328, 0x1f725655a63a9dd47c32f, 0x4a2aaeaa841f4b531a, 0x10000557f155754a93ddd235369, 0x1000097f155754a93ddd235369, 0x94d0625dcb52f9,
0x4ce5f753c7a0215285, 0x1931a6ee4aa3b9d1cb531a, 0x943b06274b5285, 0x947706274b5328, 0x129e155001532f, 0x4a6b4e274b5369, 0x4a695e274b5592, 0x94d06274b50ac,
0x94357480ddcb5285, 0x12a5574e7075f5dd6152f9, 0x1dd94854aefbb21c328, 0x1590abdbab590fac369, 0x84aaa5556d902592, 0x1509567652aa97ee82592, 0x3bb290a95df4a1c328, 0x2d75bbcd8dd2d0391604,
0x1509565dc6373bf74b5604, 0x16c95764b21e665e1916e1, 0x9435702ddcb5285, 0x4a3ba5423ddd235604, 0x1529533b37e1dde42c723, 0x4a3ba5423ddcb5604, 0x260f4c273723, 0x8fc3ba9827c8,
0x215642c7d8, 0x57dcd2821dde42c7e0, 0x12ef4c273841, 0x3ea02153877, 0x1d31c86664c363d074b53893, 0x3a69ff5c7074f518be, 0xf8372ab6e639b255d4dca153893, 0x25aaea54323427048c1,
0x95df29bb0ea87dd4cb58d1, 0x4a2ca4c610bdd4cb58d1, 0x131aec36e2adba8774c61538d2, 0x11a7ba5b99b0dc94fd7dd4c2f38df, 0x4a2ca4c613dd4cb5893, 0x1098e756556c373211ace828d1, 0x4a2ca4c613ddcb5893, 0x1529433213bb9d4eebee90d8d2,
0xeb8c0f92858df, 0x128b336e5973a9dd563538d2, 0x365792c85755a538ec, 0x29717c334a3dfc8f0, 0x4abb99b7f797082ea6bb4c8ec, 0x4a3ba4a3ddcb5604, 0x9477480ddcb5604, 0x94590a81ddcb0d7e0,
0x33e0dcaab5609690d3f7, 0x2a51645909ac6ee59fd8d2, 0x54a2c8c721725d4d2358f0, 0x13b54aa4cdc8bae3f9c8fb, 0x2e5164590b92eee29fd3f7, 0x12ce824c6038fb, 0x2e55dc8a9725dd23538ff, 0x4a2c84b213dd4d2358f0,
0x2a5164590b46ee59fd8d2, 0x2ba990ea645a81ed8ff, 0x2a577c84b213ddd235887, 0x964014c94c21ed908, 0x14cc81955680d91915, 0x54a2c84b213ddd2352c9, 0x4a2c85ce13ddd2352c9, 0x1d15ae1082389,
0x2a55dc84a06aea7be153777, 0x521ca1523f2ed778, 0x2992cac8665b20aade8e1537b2, 0x54a2c85ce13ddcb5777, 0x251642fb63ddec15778, 0x2e516425909eee59fd3f7, 0x259364592abae4d184e, 0x4a2c85ce13ddcb343f7,
0x251642fb63ddcb5778, 0x12c84ee425793ae50aed887, 0x131c9b22c955d72fe15384e, 0x12c87642549eea6efe15384e, 0x4a2c85ce13ddcb52c9, 0x4a3b8d3ddcb53f7, 0x947702ddcb5285, 0x3e4aba944be4b528f,
0x95df3f77613d64b53f7, 0x129b2f77720fe823553f, 0x128b3f77613d64b53f7, 0x2371fdec50cfb422c1d9, 0x412bbe7eca191d64b553f, 0x251dfeca13f4b51d9, 0x251dfeca3f4b51d9, 0x800028007aaea543210964270453f,
0x80164ae9b9756664c37321acac823fc, 0x80162b66575403950253f, 0x25164337613d64b53fc, 0x2577c864a13d64b5604, 0xa4097365c55777, 0x4a2c864a13d64b53fc, 0x4a3ba4a3f4b51d9, 0x9477480f4b51d9,
0x23164aa63508b20aa9d3e1528f, 0x1b916c6d08b20f52f91604, 0x4a1ab9a3f4b561d, 0x1000f931bad665a2e64f50d6c8, 0x4ae0b9a2d74b0d777, 0x4ae0b9a13f4b5777, 0x3618391778, 0x134b360e7acaa83917b2,
0x192c96665b20f52f9184e, 0x259b2b9a3f52358b6, 0x2528dc6b93bba358be, 0xc965b32d906b2a57ccd8c0, 0x4a3b9a13f52358b6, 0x4a32b9a13f4b58be, 0x192cb665b20d654af9184e, 0x4a3b9a13f4b561d,
0x74571bf4b5777, 0x4ae0b83f74b56c8, 0x84ad09cb58b6, 0x947702f4b51d9, 0x2571fde13ddcb5285, 0x4a1d9a0f5dcb52f9, 0x25167de13ddcb5285, 0x4a1d9a3ddcb52f9,
0x4a69a13ddcb5285, 0x2537de3ddcb52c9, 0x4a69a3ddcb5285, 0x250efd563f4b52c9, 0x1f715565de15779384c2e5, 0x2537eca10f74b52f9, 0x2537de10f74b52c9, 0x7cb5597b2802d2e5,
0x2537de13f4b52c9, 0x4a1d85a0f74b528f, 0x4ae39a10f74b52c1, 0x4a0ac8aaa3f4b5132, 0x98e6c6bad9087d754af52f9, 0x4a69a10f74b5132, 0x4a69a13f4b5132, 0x4a69a3f4b5132,
0x12aa5765ec77215551b8215285, 0xfbb57674bb2951b8528f, 0x12a942aab2483452c1, 0x4a1df8075dcb5285, 0x7cd31a94b2192eacafa5652c9, 0x4a1df80774b5285, 0x3ee2aac8fcc05dd262c9, 0x2537ec28f5dd2352e5,
0x7dc5559084ec3bb822f5, 0x2537ec28f5dcb52e5, 0x2537ec1f5dcb52e5, 0x4a6f8075dcb52e5, 0x2aa0a55410052f9, 0x54c7537555042d64f3353, 0x4a6f80774b5285, 0x4a1da453ddcb52e5,
0x4a1da41f74b52e5, 0x95abb3a6f94a8dccf528f, 0x1528555665642ab075cd5611c332, 0x3252956642af6c96153f7, 0x865553fd0943e823fc, 0x5421d83f5dcb5332, 0x47a554b33a150dfafe8e153f7, 0x4a1d83f5dcb5332]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked61 : checkPacket oracle packet61 state61.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state62 : {s : Snap // s = advance oracle packet61 state61.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet62 : List Nat := [
0x27ae3f9d49654a7003f7, 0xac15557fcdf0654c, 0x4a1d83f74b52e5, 0x4a69541f5dcb5332, 0x4a6a47075dcb5592, 0x876ea637baecccbfcaccaabaf811c5ee, 0x4a6a41f5dcb5332, 0x4a6942f5dcb528f,
0x4500e84bed06592, 0x13ee55642a1b0774b1c5ee, 0x4a68f075dcb55ee, 0x128aab32150e8555f5de31c61d, 0x24a55557ed4df066c8, 0x4c6575752943a1554821c6e1, 0xfdd98cae19421d557182573f, 0x134a57b55997b50ebf5dd61c6e1,
0x4a683f5dcb528f, 0x4a6a41f74b5332, 0x278caeeaab32f6a12f7744353, 0x4a683f74b5285, 0x860b09cb1c28f, 0x94d480ddcb52e5, 0x94d240ddcb52c9, 0x94d02ddcb52c9,
0x4b5950c81e352e5, 0x19372bed67552a955d0152f5, 0x325256423b687e4b52f5, 0x3251556413b4cadd635332, 0x94d02f4b5068, 0x1f1c002c930ac, 0x2e74cbbbaa8be558611c132, 0x1751ab742aaaad0fa84be11c1d9,
0xb9d33b765bf2afca153285, 0x4f092baa90072c9, 0x173a9675c6b5aade8e11c132, 0x4d0eb574a5d06f57ca153353, 0x21db8c1f74b5132, 0x173a677dd4376a51a11c3f7, 0x173a6765eceb6a51a11c3f7, 0xb9d4b3b276ab5aade8e11c1d9,
0xfc80b54024a153285, 0x22b9d33b26f2bb55d52c611c565, 0x10ed2b3774b51d9, 0x2170ee5dd5b2a1c6c3f7, 0x455718ed3615c6b2be4ed565, 0x3616ec85bb27825ee, 0x45571a55766dc2b2371ea819c565, 0x10efec1f74b53f7,
0x21da41f74b5132, 0x10edcd3774b51d9, 0x294cebccbe52033c9, 0x4d0ea5574a55906f54be11c353, 0x2bba955d7f90cb56f5543e11c3f7, 0x40456860020202fd, 0xb459d909542a368d0850c565, 0x21db82774b51d9,
0xa424acaaab56ec2051c1ee, 0xb847d55f6fac8f75611c1ee, 0x1577d54aecbc8e55b03524a, 0xb9d33b32a5d06f53e11c353, 0x66cf1b4006f0d3c9, 0x2ea3367c2749ef0d3f7, 0x6e45b1a557455592f52f5565, 0x8d518121184a97556c,
0x21d83f74b5132, 0x10bea550423082c1d9, 0x2e7076c7b6167ca1531ee, 0x17b5403ac8224a, 0x2e705ddd57cfe558611c1ee, 0x9aba064aa14cacde8e11c353, 0x135c6b3774b51ee, 0x135cd3774b51ee,
0x26b8c1f74b5565, 0x10000024cef285f332aa0356c, 0x2e70564a6f6ade871c56e, 0x26b82774b51ee, 0x2e716675540aabae9431c353, 0x1738b33aab5aade871c353, 0x5e4575183b27ebb55d52c31c565, 0x1352b3774b5353,
0x400000b0b36043a01c565, 0x2d0566755ba1cb5574, 0x2f22b5aba4814a153285, 0x20dd460bbcbab9c0e8709c59b, 0x26a41f74b5353, 0x2683f74b5132, 0x42e6b8c4a9dd47c1ee, 0x4d7180f4b51ee,
0x124af6804353, 0x4d7015dcb53c9, 0x1000002cef285f21553482353f7, 0x465cbcc817e656c, 0x800001677bfdb8095652353f7, 0x400012926dff6190d51d4, 0x15dd6aaf85ab9329c1556e, 0x4d70174b51ee,
0x4e3ba469dd4d1c3c9, 0x4d480f4b53f7, 0x4e078f6dd4d1c56e, 0x4d02f4b5068, 0x1d70095132, 0x94597183a4b51ee, 0x257cbc9668dcb53f7, 0x152bfd2bb0af8dcb556e,
0x12bfd2bb0af8dcb556e, 0x12bfefd668dcb520a, 0x12bfd2bb2f8dcb53f7, 0x4c6571a4a4dcba81c56e, 0x25352bb2f8dcb53f7, 0x17f165d2001574, 0x257b9ba454dfa811c59b, 0x2a57fa452f8dcb55bc,
0x3ee2aace83256ab825ee, 0x257fa452f8dcb5428, 0xb833748c1ab559b, 0x2a558d3252e6dcb55bc, 0x4a6a452f8dcb53f7, 0x257fa44f8dcb5428, 0x4a6a44f8dcb53f7, 0x106e6e918071c428,
0x945928757b061556e, 0x54aff48a18dcb5604, 0x177f365253fb8dcb5617, 0x4aff4838dcb520a, 0x94d4838dcb51ee, 0x94d483a4b51ee, 0x4774838dcb520a, 0x4d4838dcb520a,
0x5df21550645a6464d3f7, 0x4357483a4b53f7, 0x1dd6acab8c675099cdcd556e, 0x5b2559594c814a153285, 0x274ccaa463552e561559b, 0x10c8d608555bc, 0x2e3596aceaabdd67d65e4d1c604, 0x217cea856359552ac8361d,
0x2e3596aceaabdd666e5e4d1c604, 0x43b2a83a4b559b, 0x43b483a4b53f7, 0x2f97483a4b559b, 0x2ff483a4b559b, 0x477483a4b55a2, 0x4d483a4b51ee, 0x1b1520d8220a,
0x46e99770f80cb53f7, 0x128a6ee1004b53f7, 0x257b9b9c38fec6c56e, 0x1f77cb9ce0fd5c6c59b, 0x4af97078dcb559b, 0x4d1a83320dec6c5a2, 0x5c9b9559d551fdfecb1c5f2, 0x9477078dcb559b,
0x257daba81cdf875a2, 0xfbbdd564ec92ffab825ee, 0x1f77da9ce08fd5c6c5a2, 0x257baab84e1f0ec6c3aa, 0x4aff2a418dcb53aa, 0x4aff3418dcb53aa, 0x257dab8a1cdf875a2, 0xfbbed67448fd5c6c604,
0x1f77da9ca18fd5c6c5a2, 0x4afb5714bb06251, 0x4aff2858dcb51a9, 0x19b125365fecf35ee, 0xbcbf85e537fd5c6c5ee, 0x4a1ff04b8dcb5604, 0x4aff00f8dcb55a2, 0x4aff078dcb51a9,
0x94d7048dcb5251, 0x4d1a8320e5ec6c3aa, 0x269415550a840d8d4d52a9, 0x4a5d69491cbd823f0, 0x94d04b8dcb5251, 0x94d078dcb51a9, 0x4d078dcb51a9, 0x3eeff9fb50657fec6c251,
0x1b19fa2832a9, 0xa943b0761a4b53aa, 0xb754c609b9276c8ae9556e, 0x1254c609b8aaa315e4e4b556e, 0xa943b243a94b5285, 0x4c630cdd5099e4f4593, 0xa943b243a4b5285, 0xb943b0761a4b531a,
0x526fbca4df5aa1fce5c73aa, 0x943b243a4b5285, 0x943b07a4b5285, 0x94d07a4b5251, 0x2174ceb84a75956d82285, 0x1043d0608331a, 0x259d4b32a52bbd56fcdda153f0, 0x4374c855405c8256e,
0x92990aacacfdaa870c82593, 0x43b243a4b5285, 0x43b07a4b5285, 0x4d07a4b51a9, 0x87601cb51ee, 0x4af7971d83431c251, 0x200000034af979085505cb5285, 0x257cba6c371dcb5178,
0x257cba6cf05cb5178, 0x4af755718d0d5285, 0x1f7155675fc155dc663f0, 0x81df7ab2a3fc98fa5c59b, 0x257fa6cb505cb55a2, 0x95e05575d0211c5f2, 0x95eebb6f64bae854d1c145, 0x800000b1a515d7574c5d0d5dc555e2,
0x257fa6cf05cb5145, 0x257fa6c3dcb5145, 0x95ef2e3d03ef2b22afc178, 0x54a3bc8764151cb55a2, 0x11b81292c855e2, 0x4af9748905cb5178, 0x2a57baaa749554855604, 0x4aff485505cb5617,
0x54aff48905cb561d, 0x4a7e87741e6635, 0x7c00eaa57614766f, 0xfbcb5567423bb55dc766f, 0x4aff48905cb5145, 0x94d48724b5178, 0x257b9ba6cb9498231c251, 0x4aff4d814b5251]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked62 : checkPacket oracle packet62 state62.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state63 : {s : Snap // s = advance oracle packet62 state62.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet63 : List Nat := [
0x4af97483cb5428, 0x4aff483cb5145, 0x7dc593e834aa83251, 0x4af7557079487285, 0x899532d807c2f5, 0x4aff7780cb53f7, 0x128ee53004b5428, 0x46e345ff75b8259b,
0xa95f2e0105cb534c, 0x46ff96cc9d5d642a6fac5a2, 0x4af970f0dcb55a2, 0x44bcb235b50ea811c604, 0x10f6aa745bd4ac553617, 0x158005b407564ed31f, 0x13e85d007a08242b, 0x17a865431eccdb9865556640d4c1cc,
0x95f2e005cb51cc, 0x54aff0d15cb52c2, 0x9ca06955f442d8, 0x54aff34505cb52df, 0xa95fe0105cb52c2, 0xa95fe005cb52c2, 0x1735fd46b720a87554d1c2df, 0x1f7d4aac8fcc0d5dc6631f,
0x26965aab2af0e75ba95333, 0x4aff0d505cb52df, 0xfb8b2bf569db57c4152, 0x23b95542f7aaa591ebb9ec6c31f, 0x42f42e8173a0226a, 0x4f04a00165d2822a6, 0x4aff34505cb5144, 0x95fe0105cb5144,
0x95fe005cb5144, 0x95fe1814b5152, 0x99c00124d16f, 0x95f2e01cb51cc, 0x495f77baacb424e4649c1cf, 0xb9af6aabeb720ab4dca5c26a, 0x21be4a03a6464d270, 0x95fe01cb5144,
0x1000002c22cba80cabd94c691c145, 0x2ff0d232cb5152, 0x214fb9ba41b876ec11c1cc, 0x214fb9b864b876ec11c1cf, 0x17fa6d234b526a, 0x2ff0d234b5152, 0x1000002c22cba871976cb1c1cf, 0x5fe005cb51cc,
0x1000002c22cba8374e4b1c145, 0x5fe01cb5144, 0x94770d15cb5145, 0x54a2aa8ef9550c8534152, 0x94d0d15cb5113, 0x9a3529520ca81c145, 0x26305dc353f7554d1c152, 0x1b04d70b871cc,
0x26eba82685decb1c1cf, 0x128ee005cb5152, 0x94d0c3a5cb51cf, 0x12bdce4794d520f, 0x26f9ec9fbadfd34b50fb, 0x94d0c3dcb50fb, 0x94d480a5cb5145, 0x94d4825cb5145,
0x134fa51fe76c6c152, 0x129a005cb50fb, 0x3e59bfd8550e862c113, 0x1f48cdd746ab6d26145, 0x94774d814b5152, 0x94950dc3cb5178, 0x94d4d814b5152, 0x1f1d4dd4ba4a876d22c113,
0x94d4843cb5178, 0xdf8064d1cf, 0x4a2aabbc99483c1f8, 0x2a5055553a4aaa64d1c20f, 0x94d483cb5113, 0x1f1d4dd47e4a876d26145, 0x94d243cb5027, 0xe94d70c86145,
0x129a01cb5027, 0x477483cb50fb, 0x4d483cb50fb, 0x238267656566113, 0x9a01cb5027, 0x7ddea1a45bb82068, 0x942852d555481530fb, 0x3ee524590abca4f3130,
0x1167e42152e555542b5144, 0xc92be1908015152, 0x321295543c4178, 0x876591aaa52f564b51a9, 0x4a3bc2aaf4b5130, 0x25155a96aaabeb8150fb, 0x4a282157f5dcb50fb, 0x4a0a157f5dcb50fb,
0x493918dc5e82152, 0x49680f5235178, 0x3230aa0251a9, 0xbef4231abbaaafa8e51ee, 0x4af50c2aaf4b51f8, 0x56329407c861520f, 0x197f6ace846ea953c861526a, 0x9430c2aaf4b51d0,
0x95eeba12aeabbcafaa8603c, 0x12bdd7425075f564b503c, 0x4af1c2ac8f4b503c, 0x4af1c2aaf4b503c, 0x8e5095545861ee, 0x209423b0caa8fda51f8, 0x2d14194aa5406d270, 0x5abafe5d292a7a8360d285,
0x1282aba14ac8567e55e10d285, 0x94142ac8f4b51d0, 0x94142aaf4b503c, 0x4a3bc4af4b50fb, 0x49391a45e82130, 0x4af1c52af4b5152, 0x4af1c4af4b5152, 0x941452af4b51a9,
0x25779d5dd3eab5462fac1d0, 0x25065a187fd75c51c26a, 0xc956f27615cdbb94d5d5a11c1d0, 0x94144af4b503c, 0x9477891cb50fb, 0x49b1816cb509f, 0x10a5a0866152, 0xfb97671b66de5545e178,
0x12828551cb5178, 0x9e6ea100e3519e, 0xad52ea6ea1f2f66555a151a9, 0x134c36125ef2aa7ee1d0, 0x94144cba4b51a9, 0x4af50c4fc84b51ba, 0x7ddeea761495dd6de555a3426a, 0x9450640fc84b53285,
0x4af1c4fc84b51ba, 0xe93fa518526a, 0x3e085d4290aade554f41d0, 0x94144fa4b51a9, 0xc94b6ebab213b4f26afc1ba, 0x95e3891cb51ba, 0x4ec225567554d1c1d0, 0x6c75d51a4c83285,
0x4d3a852570e4f42a6, 0x1282891cb503c, 0x8318724b50fb, 0x128283cb503c, 0x83180f4b5130, 0x8280f4b5130, 0x831891cb509f, 0x82891cb509f,
0x8283cb503c, 0x2687e84bed01d09f, 0x23e85add4cb50fb, 0x7dc02056e5cda54130, 0x812fa95516b32a5aacd178, 0x4a3e85addcb50fb, 0x1000035da02d55526130, 0x105147baaa12d665523531a9,
0x23e85ad64b531ba, 0x23e85ad64b51ba, 0x23e85af4b50fb, 0x1156dd4bf61550d51ba, 0x24d8519e74b51d4, 0x4183aaddcb51ba, 0x943085add4cb512e, 0x117c2fdddd4cb527c,
0x564dd23a674d42a6, 0x117c2ff5d4cb527c, 0x2a128542d2bc9d75d2352c2, 0x251542d53c9d5dd4d2352c2, 0x9418595dd4cb527c, 0x5c9390b538b32c2, 0x4185addcb512e, 0x4185af4b50fb,
0x47d0b1cb512e, 0x8307505cb51ba, 0x86101d5cb51d4, 0x4b53730572cab8226d, 0x115d64dd23ee952330c18f, 0x830b05d23518f, 0x830b05cb518f, 0x830b1cb50fb,
0x250d4c82459112e, 0x3e0cba07ae8418f, 0x43503addcb51ba, 0x2286426393ddd2351d4, 0x5263f75d8642b33ed0c30c186, 0x4701a95ddd23526d, 0x21fa12fb7745d27c, 0x7dc7f6eae97e5d40ed2cf,
0x239668e5d4cb0d2cf, 0x7450a5a96852d3, 0x4701aaddd2351d4, 0x20000002525f46d50f426d, 0x453f90aeab56dddd7421342d8, 0x2000072f6b215d5695ddc690d2df, 0x4701a95ddcb526d, 0x9743d18032df,
0x4701aaddcb3419d, 0x4701aaddcb519d, 0x1167dd276190accfb744f9c186, 0x4703addd235186, 0x4703addcb5186, 0x860b09cb519d, 0x4305addcb51ba, 0x4551cf1d2351d4,
0x25a9dbcf81661e8, 0x8039548ea68226d, 0x366fb93a954bcaf5d2628f, 0x1294baaa157c95dddd23528f, 0x2039548e2e822cf, 0x8abaa557cadddd23528f, 0x448295ddd23528f, 0x40695ddd23528f,
0x23715742a7fde62d8, 0xb8abaaa54957fde62e0, 0x4a2546a84fdd2352e4, 0x8aba92ef4fde352e5, 0x94508f5bf042f5, 0x4482addd23531f, 0xb8aba4ea7fde62d8, 0x406addd23528f]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked63 : checkPacket oracle packet63 state63.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state64 : {s : Snap // s = advance oracle packet63 state63.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet64 : List Nat := [
0x4d3be2ddcb52d8, 0x171575ba2deb8531f, 0x32ab7fb670a8dca15320, 0xefeaacab575c20d982328, 0x40695ddcb5199, 0x406addcb5186, 0x42c84c63d5235199, 0x1197c93d655552351ba,
0x11656c93e55555235144, 0x108de5d6941f45d28f, 0x251fc93d655552352b6, 0x11fc93d65555235144, 0x4703af5235144, 0x12df26b7a15d50fbbe15199, 0x87452eaa4ba0e745d1ba, 0x4703af4b5144,
0x22417f75235199, 0x4482af5235199, 0x1274959736523525e, 0x93a95d53e55552352b6, 0x1719f5ba0e555526130, 0x9a4dba7c6a1d5545d31f, 0x406af5235130, 0x5c37b5407c199,
0x2d2757fa2cb3416e, 0x93abf3f564b516e, 0x11477baa55dd953a8f5215, 0x8af5382aeccb525e, 0x433940aeccb528f, 0x219637af4b5215, 0x2f5382aeccb502a, 0x75bbaa37590acaaa8d5da1525e,
0x4338c1aeccb502a, 0xb94d97752aeeb52aaa1184e2b28f, 0x218d7af4b502a, 0x174aef54aaa4ad5cd6153215, 0x43f0956403ac822b6, 0x21a37af4b5215, 0x20f7aeccb2b31f, 0x8cfaa37590acaaa8d5da1525e,
0x460f7aeccb5328, 0x20f7aeccb5215, 0x57de675aa5d08d654e12b25e, 0x251acf5c90b4abb2a0131f, 0x20f7af4b502a, 0x3bb7ba4a803215, 0x5a2bd464a814125e, 0x4305aeccb525e,
0x230be9ac228d656152ec, 0xbda2b407c8231f, 0x405a8002328, 0x97df4d15f5656152fd, 0x4305af4b525e, 0x118d75a193d6561528f, 0x95eebbfe1d5d53d832ec, 0x1504b26ebad595d4f8b2b2fd,
0x2f07af4b5030, 0x1282abbfe1d5d53d832ec, 0x82abad5d93d656152fd, 0x406af4b502a, 0x171d6fc5b55d26030, 0x52737568166130, 0x2f2e5bbd92fbde7d5c6c144, 0x2f3c6f05d235144,
0x8918305d23516e, 0x41ef05d235144, 0x80d05d235030, 0x1570d7b83144, 0x89051d23516e, 0x80d1d235030, 0x5f20705cb516e, 0x8e0705cb516e,
0x431af05cb5186, 0x2e31aeb7454a851ba, 0x2ea4bdea8a55faa8321d4, 0x5eebaa55d16fd55a151d4, 0x4b20ea8c7a94a8520f, 0x42bbbdd7546fa50dfaa8325e, 0x12bdd7546fba94a8520f, 0x46acaadf83a02528f,
0x8b77baeadcbe9756fd55a525e, 0x2f017f8dcb51d4, 0x175d52a8a90211c20f, 0xdcaadfedfc876dca1525e, 0x5e02f05cb51d4, 0x75bba5d8525e, 0x137dc155d5bf39d6fe5a52e4, 0x41790945265a1524c,
0x1955bfdbf90b85ca152e5, 0x41e3d05cb524c, 0x41ef05cb5186, 0x860b05cb519d, 0x252975bba9b1851d4, 0x94aaeebbeb56adfaa831d4, 0x5e0f05cb51d4, 0x20bcc8eca1d6c8324c,
0x80d05cb516e, 0x11e40ef1cb5186, 0x431af1cb5186, 0x41ef1cb5186, 0x1f7257af2bafe08319d, 0x3e374aee826e17f9c821d4, 0x116ef57d0657577fce5651d4, 0x8b77deb5657577fce5651d4,
0x80d1cb502a, 0xb8ea0de482030, 0x833414b502b, 0x65aef68040fb, 0x7ec15d12928716e, 0x1d27c2185186, 0x83c14b502b, 0x1000cb5027,
0x209dbfcb9e081502a, 0x218d7add4d502b, 0x21db8d4ef5b81502a, 0xb82b25281ba83030, 0x11f4d7add563503c, 0x135fe5cf04cf51ba, 0x17164b277a9dcda6134, 0x11f4d7adde3503c,
0x20ac95542add5a12b134, 0x23e9af5b81502a, 0x43512f5b81502b, 0x23897add4d503c, 0x26c85412adde35120, 0x16bc0cb81134, 0x4712f5b81502a, 0x41a541d264e602b,
0x21db8d4e70dd5a1503c, 0x10d56fb4b4cf51ba, 0x435d344b8151ba, 0x20acb8d411bb54d51d4, 0x20acb8d41b5d4d2b1d4, 0x1165ce7b4b4cf51fa, 0x47d344b8151ba, 0x10d7cbbdd68151d4,
0x8e244b81502a, 0x2a0b0d811ba, 0x26b8d76155328a351d4, 0x26b8d4eb55328a351d4, 0x26b8d4eb50d8751d4, 0x4a29f976932ad8124c, 0x2137cb786fce62e4, 0x4712f58751d4,
0x8e24487502a, 0x82769500a8151d4, 0x459739c34a8151fa, 0x26b8d4ef6a81524c, 0x47f2c368152e4, 0x8e25e081524c, 0x26b8d4ed7a8151d4, 0x8e2478151d4,
0x171a85516451fa, 0x135c6a77a9a569524c, 0xa87acec952e4, 0x8e25e01524c, 0x8e240f502a, 0x43574a82968151d4, 0x43574a8553b81524c, 0x7cb953f90aa2812e4,
0x477718953b8151fa, 0x21dbfca42b2108152e5, 0x12cdd4c6d0acade4e602b, 0x47771895b81502b, 0x129a1590aa2811fa, 0x435770b825568152ec, 0x4357738553b8152ec, 0x45970b8255681513e,
0x477738553b81513e, 0x2f2b51d92356852e4, 0x47770b53b81513e, 0x47770b5b81502b, 0x23ba542adde35120, 0x45990a82556821513e, 0x4774a855b815120, 0x19164251eeff5513e,
0x4774895b815120, 0x13665dc12adde3513e, 0x23bb42adde3513e, 0x2d0876525592c8118e, 0x2db768255b81518e, 0x43576855b81524c, 0x47768255b81518e, 0x4776855b81513e,
0x5c358ad56a8318e, 0x657732d96adcd551fa, 0x4b2d939c992810d24c, 0xcb667ce13dde352e4, 0xcb667ce3dde352e4, 0x4b2d939c99281524c, 0x8ee015b81502b, 0x47771a8296815120,
0x14ad9c594c9652513e, 0x435773893b8151fa, 0x47773893b815120, 0x43576893b815120, 0x4776893b815120, 0x10861ba4851fa, 0x3e4aba55254a495287, 0x1348d42f7a10edd9652151a8,
0x4357680fb8151a8, 0x4357687b8151a8, 0x3ed9683a485287, 0x477687b815120, 0x131a542f763994b652516b, 0x11a6ecd990c9654d51a8, 0xa6ec36399dd681516b, 0x86ae05b8152e4,
0x26a4c61d7768152ec, 0x14ecb94732968152fd, 0xa7656399d7768151c2, 0x8ee05b81502b, 0x435768296815120, 0x86aed042815120, 0x4596829681513e, 0x8eed042815120,
0x92b605c1a8151a8, 0x8372d02c811c2, 0x449baa52e0f4951d4, 0x17caa432e0f49524c, 0xa932f64e812e4, 0x22cb432eb4a81524c, 0x16aac36812ec, 0x64dd53f6e0d64951d4]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked64 : checkPacket oracle packet64 state64.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state65 : {s : Snap // s = advance oracle packet64 state64.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet65 : List Nat := [
0x8eed02815120, 0x43571a9681516b, 0x86ae34281516b, 0x4780ac8118e, 0x899519e424e811a8, 0x196c9b3294a8151a8, 0x1526424e81046, 0x11dc0081502b,
0x1548306c95120, 0x5de0b332618116b, 0x5c0c10cef823516b, 0x3ed96827f811a8, 0x477682787516b, 0x47768787516b, 0x8698fec951d4, 0x16e8b74aa49524c,
0x135639990ed8a35279, 0x805b0ece352e4, 0x8ee0587516b, 0x11dc001502b, 0x499184a3649516b, 0x4b1b93213dce35279, 0x2e63a42812fd, 0x8e1843213b815320,
0x2e3d0b32e36810d332, 0x16bbd4327c95333, 0x84a0a4fe338, 0x8e184323b815320, 0x8e18427b815320, 0x1d558100332, 0x46ef1414b644d34c, 0x4628aad4b644d34c,
0x8e1923b815365, 0x8e187b815320, 0x8e163b815365, 0x8a0d2c811c372, 0x11c00b8151d5, 0x1d15ec602320, 0x22a754a125644d365, 0x11c30281516b,
0xb8cf2119f4e3534c, 0x11c0381516b, 0x1570211d6d2151d5, 0x25fab93212ece35279, 0x8dc10fc69163529e, 0x1f0df75451d6ce3534c, 0x8e192387534c, 0x4336c95365,
0x11c008751d5, 0x495570224ec95279, 0x5f43b2127495026, 0x8cb051e96ce633e, 0x8e1829163529e, 0x8e189163529e, 0xbced2b6bf1c9533e, 0x8651df5dce30d34c,
0x11c300635174, 0x11c30055174, 0x11c0075026, 0x413b684673b81502a, 0x24baaa541a5e49502b, 0x413b6a8a3b81516b, 0x413b698273b815174, 0x1d3db9c2f676908151d5,
0x830aa1d8e12b279, 0x5db6f7a73a6dd4d503c, 0x43b69c63b81503c, 0x41596893b81513e, 0x4b969a30bc8116b, 0x4d69c63b81503c, 0x4d685c4b81502a, 0x1686c6ad4c94cf516b,
0x4a6b7c6f08751d5, 0x4d69c4b81502a, 0x10edaa594b54d503c, 0x21db55a93b81503c, 0x43b6a853b81503c, 0x2d0b4149dd4d513e, 0x43b68293b81503c, 0x43b6893b81503c,
0x321049542ad0ceb13e, 0x3e33da99e152a855499113e, 0x94d7382f087516b, 0x43b6827b81513e, 0x43b687b81502b, 0xb80c03c, 0x22a8213e, 0x22a8000216b,
0x20c80002174, 0x800a28000416b, 0x4b5554827f811d5, 0x4d687b81502a, 0x2500f102b, 0x5a5867b815279, 0x10c500b815279, 0x4b555867f8129e,
0x9a05b81502a, 0x43b0b1d4d911a1, 0x9ad0428151c2, 0x2a5aacf86084e4b5279, 0xca81e4a872e5, 0x9afb565c3298e73fa1532e, 0x2a5aaa92a124e4b532e, 0x54b55386084e4b5279,
0x54b5502138ce4b532e, 0x5d4e595056a8733e, 0x250608734c, 0x2a5aa9c3924e4b5381, 0x54b5538604e4b5279, 0x54b558604e4b5279, 0x54f58604e4b5279, 0x8dc321970c24a87381,
0x214caaaab8629cad87385, 0xa56c6b2a149c3bb2f2b25323b3, 0x11d975555c351b6ce5ca153381, 0x1196aaae1accbece561536c, 0x37b2a635950a76c32bb2f2ad323c9, 0x6ddfaaaae1accbece56153d1, 0x2fe5aaab86baa12e8323dc, 0x132d554959924e561535e,
0x1096102ab20c8336c, 0x265aac8155956c8336c, 0x25aa9c3924e561535e, 0x84cf5012e6c53d1, 0x6d4cf502e6c53dc, 0x132d554959924e5263e7, 0x12d54eb9924e4b5305, 0x25aa9c3924e4b5305,
0x1f3016a105306, 0x2a7d0650135e, 0x4b5538604e4b5305, 0x4b558604e4b5305, 0x4f58604e4b5279, 0xbbbb8b2a149db672f3a53305, 0x75dc55557b4a8db672f3a15336c, 0x27e65aaa92a124e561536c,
0x27e65aa9d624e561536c, 0x64de552aaaf692ad6ce4f3381, 0x4fccb55380ce5615305, 0xbbb8ba14deb6ce5c9336c, 0x3ea6f2d5557b4dea56ce5cc733b3, 0x1f53792caaa92ae0ce5cc61533d1, 0x3e65aa9ce34e5615305, 0x7ccb55380ce5615305,
0x4cb55380ce5615305, 0x7ccb55380ce4b52b1, 0x4cb55380ce4b52b1, 0x26794ad95531615304, 0x3e6794ad95549b83305, 0x2eaa6ead167ecdd635381, 0x4cb5580ce4b52b1, 0x20964c833b3,
0x2a5aaa8d24e56153d1, 0x2a5ca8f73d8663e7, 0x2a5aaa8d24e4b53d1, 0x46b294ad24e56153f0, 0x4f580ce4b5279, 0x4cb55024ec952b1, 0xe83a09468131e, 0x26794ad9571615304,
0x996a6ead6ca8ecdcd5381, 0x4cb5597209835381, 0x4cb559649835381, 0x996ab0198352b1, 0x99eb0198352b1, 0x4f539649835381, 0x4b555f8a09d813f0, 0x4b555f829d813f0,
0x4f5e8398353f7, 0x9eb019835279, 0x85e4a9742d012b1, 0x85faaaaf6a56cdad87381, 0x132d555ef24e5615381, 0xab56542a2f4af2ad33f0, 0x2175a9d002d3f7, 0x13750555674bb7d7f7956ed3f0,
0x1f32d554b6f24e5263fc, 0x132d555ef24e4b5381, 0x4e58525d28b5dfd6ed3fc, 0xccaa9fccaeec8395dfd4aed3fc, 0x265aa86f24e4b5381, 0x3e67aa975a49c823fc, 0x265aaa8d24e4695392, 0x4cf530da49c82409,
0x4cb550124e4b5381, 0x3a94854ad6a87392, 0x10a9403dd3fc, 0x42f4854ad6a87392, 0x132d65ef24e4b51ff, 0x3e65965674a719c82392, 0x265a8ef24e4b51ff, 0xe9803952c87392,
0x135e5015409, 0x20d833a52646d40e, 0x4cb50524e4b51ff, 0xe99eaa5b6daa56c690d305, 0x233081e1283381, 0xe99ea9756daa56c690d40f, 0x132d5523da8656c690d410, 0x4cb5034e4b51ff,
0x7ccf50124e4b5413, 0x4cf50124e4b5413, 0x100000001fccf2aaa87c8241b, 0x4cf0524e4b51c7, 0x2dd0a082413, 0x74ec959951fdf4a7ed428, 0x15ecb52a1a776464d42c, 0x4cf55014e4b5433,
0xceec9654aa1a9776464d42c, 0x100d45a64652d43c, 0x3a52ca98d43506ce4b542c, 0x2bd96a545a6464d43e, 0xeec9654aa397ee464d43e, 0x4cf5024e4b5301, 0x4cf034e4b51c7, 0x9afb675664124e5261ff,
0x4a56afce7c3301, 0x98c0d2ca86640f, 0x754b55339249c821ff, 0x21507aa6e71afce74442c, 0x841bdca804e526433, 0x96aa77a2ec954fe5454, 0x82d645a6464d46b, 0x575ba6eaaaf6abb72e5348615263]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked65 : checkPacket oracle packet65 state65.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state66 : {s : Snap // s = advance oracle packet65 state65.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet66 : List Nat := [
0x25aa80afce4b5263, 0x10972a613e55774dd6632e, 0x4b550124e4b51ff, 0x25cb472ce4b503a, 0x5cb5d0a424a87263, 0x3aa5a98e495f9c8232e, 0x6d4b5928aa4873d1, 0x1b52d4c66e2acaadfc832a3,
0x12e5ee54a58ce52642c, 0x6dd4b2cac9d9600454, 0x6d4b52aa942a12a8746c, 0x25a83fce4b52a3, 0x4b553725a086632e, 0xea96ae13e557765663d1, 0xa96a772966765656646c, 0xa96ae17296557765663a9,
0x4b5034e4b51ff, 0x27a82fce4b50c6, 0x54f5295248662a3, 0x4f5024e4b50c6, 0x1000000006a7a554259f1c832a3, 0x4f034e4b503a, 0x99ea0498350c6, 0x2679ac991f9d811c7,
0x99e0b2098351c7, 0xc9acf286c951ff, 0x99e0a498351c7, 0x99e0698350c6, 0x9ea0498351c7, 0x25c9ac5c86c952a3, 0x4b02b574e62e4, 0x9e1a098352a3,
0x9e06983503a, 0x9973bb20cabcd9e820c6, 0x8572294325011c7, 0x4cb551b81d9ac821ff, 0x265c956deaaaf367b2f660c6, 0x4dd41552adbd555e6cf65c30c6, 0x4b9f7530035279, 0x1f32d5522e6de4b50c6,
0xf96ab6eaa29f5fcb50b2a3, 0xf96ab76a29f5fcb50b2a3, 0x132d5522e6de4b50c6, 0x265aaa40ede4b50c6, 0x4c9751b81d9ac821ff, 0xa841d42ba169c62a3, 0x2762a8642635d52995c32e4, 0x7cc975481d9ac822a3,
0x267a8640ede4b52e4, 0x267aa40ede4b50c6, 0x33af6b32bba3f55641cd1ff, 0x3e65aa8dec2acaac82249, 0x33af6b32bbba0f55645d1ff, 0x14bd4d0012a3, 0x47f9dbbd77741a864b51ff, 0x3e65aaea9b81864b51ff,
0x10000001e0b2990032e4, 0x2a10ad56fc0f566463a9, 0x41e5d0fa7ed3d1, 0x2baaa5552cee972ab323ed42c, 0x7ccb5509b81864b51ff, 0x7ccb551b81864b51ff, 0x84c6ab299906b3a7ed249, 0x4de1593f2caa84aa0f4f2550d07c,
0x74c2b550ccaaa657e574b0d07c, 0x3a615aa866543864b5249, 0x4c2b5509b81864b5249, 0x2900d2506100433, 0x855550cee972ab25aed46c, 0x10aaaa19dd2e5564b5346c, 0x4cb5509b81864b5249, 0x4cb551b81864b51ff,
0xf992ea37b12aab2ae2aed249, 0x206ea995d2d54f2d9146c, 0x17a455900148a, 0x7cc97509b8babf2b2ae61aed249, 0x54c012b322fd46c, 0x4cf51b81864b51ff, 0x15552acb5372b2f20ed249, 0xedc8c20a9540f5645d4d9,
0x3e65aaee81864b53249, 0x6461054aa06b2b27ed42c, 0x8ad1754fd5004d9, 0x7ccb55481864b53249, 0x7ccb55481864b5249, 0x4000f2337854aa06b2b27ed4dc, 0x132d55206bb25aed500, 0xa95410dee4f3508,
0x20f219d53f55644e51d, 0x4cb55481864b53500, 0x4cb55481864b5249, 0x24a4eccf62554f2d5312e, 0x1bb50a4ddba0d555543ed500, 0x3e67aa40c325aed500, 0x3a92c2aa152f5567c351d, 0x7ccf5481864b53500,
0x267aa40c325aed4dc, 0x10f0aaea9eaaaab25ade549, 0x4cf5481864b534dc, 0x3e64ba9540e5564d4500, 0x4cf5481864b50c6, 0x13aeab65460bab323ed1ff, 0x57552aaa3505b359976aed249, 0x3e65aa8c26de4b53249,
0x15852af3cfab323ed4dc, 0x267aed8eaaaa143500, 0xf996aa7f0f2ab27ed51d, 0x869d49afce96ab32fa53549, 0x841faa96a0d354b, 0x7ccb55184864b53249, 0x7ccf5184864b53249, 0x7ccf5184864b5249,
0xa9baab554a60bab32e0ed1ff, 0x2b955595154ce7acac8c1500, 0x1537556aa854c175665c131ff, 0x106a10b502500, 0x830a995c29e8251d, 0x7ccf505864b531ff, 0x7ccf505864b51ff, 0xf96aa319432501249,
0xf8351aa34346c, 0x1f2d546a1aaa86b32e0ed560, 0xf96aabe30e19957aed563, 0x1f2d546be1c3321aed560, 0x100000000dfcb95f1954355db37aed563, 0x3e15f1eba7ed565, 0x267a8c24325aed560, 0x7cb91a872aa0dc13563,
0xf96aa35f0ebb321ade563, 0x4cf5184864b5313b, 0x33e0aea5cfa7ac82560, 0x800f2dfdfb21533ecbe564b5563, 0x4cf505864b530c6, 0x4cf505864b50c6, 0xe941e9ee08213b, 0x1554acb552a85516351ff,
0x43a9cb552891d2351ff, 0x2b3a633baa8545e8e9532563, 0x5f4c9b01d0947c568, 0x267aa41dde4b53571, 0x267aa435e4b5343e, 0xe940d70c86571, 0x4cf502e4b5343e, 0x4cf502e4b50c6,
0x41d26b16b323ed43e, 0x3ebd54aa94df643aac82576, 0x15eaa554a6fb25eaac82576, 0x36b3299319b81eac8257c, 0x1b584a05a81ed594, 0x33ea14a864d4156564f3560, 0xedacca64ca12b2b3ed53560, 0x77ccf384864b53560,
0x329096565ab20d562acd59a, 0xca754aaab3a6393d5562ed59a, 0x14ea95575642b27aac8d41359b, 0xc9a8f552ab2b26393d5676c1359a, 0x4dc3aa955247947559b, 0x7ccf384864b530ed, 0x964eed2374b34560, 0x107ea30802ec35a2,
0x7ccf384864b50ed, 0x1077be67a54ba11db87357c, 0x5f6c394a497aa86c539, 0x267a541995280fc5bc, 0x13d65a6f209556ef55657e5ed535be, 0x77ccb5681864b53539, 0x1055b2952960057c, 0x7ccb5681864b53539,
0x7ccf582864b55be, 0x7ccb507864b5539, 0x7ccf07864b50ed, 0x1932a448b541b, 0xaccf3b81864b53539, 0x2f77d3f6a94df41ea8753576, 0x2ddf3cb3b27aac8355be, 0x2fdd3f6a94df41ea8753576,
0x16a4cf3b81864b55be, 0x4cf3b81864b53539, 0x4cf3b81864b5539, 0x45babe85a190e85805be, 0x364aabba9212742c7554f, 0xbdae99e65548f7d557547535c7, 0xaccf384864b535c7, 0x1316baa042075cb,
0x200080000d357d3fd0a4b25aaaaaac805cf, 0x8002000035df4fdab2b26393d6564f359a, 0x6574fdab3a6393e674752d2, 0x4cf384864b532d2, 0x870ae99e65548f7e5754734176, 0x4cf384864b5176, 0x8eff4fcb29928052d2, 0x277732836dfbdd52cf33e9,
0x9dda0daa56ef757ffcf33e9, 0x411dfe9872992805539, 0xe9836093a03459a, 0x176836a5552eacab7cf33e9, 0x2b2d306d52b675555538f35c7, 0xaccb5681864b5171, 0x259df0355280153e9, 0x99c121480550c,
0x2d3f4c69590a83ab04111, 0xcee996a555bbdd55b0753111, 0x40451e02059a, 0x4cb5681864b5111, 0x4cb507864b5111, 0x4cf07864b50ed, 0x9843ed02a1283111, 0x4c1b53b8157b2982171,
0x4cf380664b5176, 0x4cf38264b5176, 0x4cb5680e4b5304, 0x4cb503e4b5304, 0x4cf03e4b50c6, 0x472fbaa5aabd9bdc8d77f764730ed, 0x7754b5509b8c0eac820ed, 0x7754b5509b81eac820ed,
0xe84b529b81864b5176, 0x1065d40ac84dedea05c24f, 0x107d49508ad50d646c2cb, 0x20007795b7eaa9f9b81eac8224f, 0x7ed4b5509b81eac8224f, 0xb4b529b81864b5176, 0x80ac8dedfa05304, 0x37a5aaa84dc155d53ac33a9]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked66 : checkPacket oracle packet66 state66.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state67 : {s : Snap // s = advance oracle packet66 state66.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet67 : List Nat := [
0x6f54b529b82abaa7003a9, 0x3b65aaa84dc9db087543e, 0x5650ea8192cec80191172, 0x4b529b81864b5176, 0x102b3e3004133a9, 0x4b53b81864b5176, 0x84b5550d6ba14343e, 0x1309ea550430c82567,
0x83c8542a3f7c3597, 0x754b550aa81eac8243e, 0x2f6a5c8556de70ac82505, 0x291bad87c25900d15bc, 0x8001e5d490a957413eac825c7, 0x1975275542aba1f564b915cf, 0x4b550c81864b543e, 0x854b6add9600454,
0x984f4a82bab600505, 0x3aa5aa54babab6005cf, 0x1528614a87ac825ee, 0x3b6fd06ec0d75f2, 0x11abf5ab77baa01718b, 0xf96a555bbd7964b518b, 0xfd96aa555d93f564b5512, 0x4b52c81864b518b,
0x4b5681864b5176, 0x152d546ba755d5e8218b, 0xf996af0c20743e, 0xda542bb2ba6be1f5665c3512, 0x84b550984864b5512, 0x4b550984864b5512, 0xabcaba92ce9eb2b7a5549, 0x212d764b27864b55cf,
0x84b57f8f025ee, 0x1575295752639d3d654755f2, 0x4b52984864b5512, 0x40006987b2bab5b17ab3ea92b5cf, 0x84b5384864b55cf, 0x4b5384864b518b, 0xda4990a472ac82249, 0x20e4f57e521a3b300512,
0x15f6aaa8527eac82249, 0x132d5542a65f955579482512, 0x4b5505864b51d2, 0x4b507864b5176, 0x105a821f45d18b, 0x100000003d03bab3210fa7ed1d2, 0x100000003d032bab321d2d554f31d2, 0x10a9ebbb27e5eaaa821d2,
0x279dec4864b512e, 0x128424b3ba5e875511d2, 0x8a001764f2d249, 0x94f29b81864b0d25b, 0x94f29b81864b525b, 0x1132a9d00150a, 0x4f3b81864b512e, 0x754f52ad9c30c8225b,
0x2a7a8556c4eac82512, 0x2faa2cca942a2d567c3567, 0x213d53a0d6664b55bc, 0x15280c525cf, 0x4b59bb242a55042308b11d9, 0xb4f50c81864b51d9, 0x4f50c81864b51d9, 0x4f2c81864b51d9,
0x4f681864b512e, 0x4f51aebc8031d9, 0x1b07aaffa0d77443ad, 0x6c9729a82eac821e2, 0x54973a82eac821e2, 0x754972a9867ac823ad, 0x1b2e554001574, 0x4f07864b512e,
0x4234aa94dc286ecd26176, 0x1d53d426e2eed5cd261e2, 0x153d426e2eed5cd261e2, 0x4ea5aafdc92073ad, 0x4f51b80e4b53ad, 0x1d52d4a6fa486ecd265bc, 0x42a5a94dc286ecd2656c, 0x4f3b80e4b5172,
0x84b5553817663ad, 0x98c0d2c8e355bc, 0x1184b70c865ee, 0x84b5518264b53ad, 0x4b5518264b53ad, 0x4f518264b53ad, 0x25aaeff80eb15f2, 0x25aaeff80e65f2,
0x4f38264b5172, 0x1bd52d54ab6fd708b53ad, 0xb84b554a8551665f4, 0x4b55480e4b53ad, 0x4372bf081b665fb, 0x4065566549db0ac35ff, 0x9d5e56ea55b2d4edd54f665ff, 0x84f5480e4b53ad,
0x4f5480e4b53ad, 0x4f680e4b52ef, 0x4194c343ea4d3ad, 0x2a7a94c1a86f4b55ff, 0x4f03e4b50c6, 0x85d97ec9512e, 0x9ea3701835172, 0xc995c0f56c952ef,
0x20452c8495604, 0x267b74550f835514, 0x265ab7490f835514, 0x248e0d81571, 0x1585549001606, 0x9e7701835172, 0x9ea7028352ef, 0xaaafca7f81514,
0x9e704835172, 0xa9e75542aa4e95fc90d60b, 0x9ea058351d4, 0x14a942244d2ef, 0xc99d27ead812ef, 0x20a94244d60b, 0x9e0783503a, 0x2659b8dede5c820c6,
0x4259ba752a12ac83172, 0x74cb371b93ae0821d4, 0x132cdc6fa95956d821d4, 0x4b91be94325011c7, 0x3e659ba743caac822ef, 0x4cb91b81864b50c6, 0x2e0e6fbb20cab6cf31d4, 0xfaa52a6fbb2992e4f32ef,
0x54b371bd890c8260c, 0x2a59ba743da9c82172, 0x2a59ba743f9c82172, 0x3aa5ca743864b5611, 0x36a59b8de54b23ac82067, 0xec9e761420662ef, 0x4b91b81864b50c6, 0x266be84a1950cf5172,
0x2ba990ea645a87d60c, 0x76fe4efbaaa12d6741cd60c, 0x80005ea9afbaaa10cacbee8260c, 0x4d7d7757f0caf954b51a9, 0x210b5900160c, 0x6d42d76c8095611, 0x1143bab3ba38745d613, 0x831b81864b50c6,
0x2ee37b7b7e4b531d4, 0x12e776419ce464d615, 0x418dec264b51d4, 0x26ba64119cdcc64d615, 0x26b8f5c5b387617, 0x25c8df5654c821c7, 0x135c6fa79cdcd26615, 0xacb374c8320761a,
0x831b80e4b50c6, 0x25c8d744f9c821c7, 0x12cdd66d3732a051d4, 0x10246a1d645d33e, 0x3659b8d7448652610f, 0x259b8d7448652610f, 0x1f06ad003615, 0x831844864b561a,
0x25c8c27ce4b5617, 0xd966eb376a1f5645d1d4, 0x2167552b2aa959d0c33f6661d, 0x41b40acfeb8402d1c622, 0x4000f7d2d02b2e15759d999042d5627, 0x1d1f4cfaa95485654020ed62d, 0x23ea7552b2ba1595952a9b66634, 0x1b2e57fc58652351d4,
0x12cdccbe59951e633e, 0x25c8fc58652351d4, 0x54f33baa92c9eb2b2b7a5333e, 0x21f32aa95d590ac9fab3fa5333e, 0x40001200069b9dd5dd0ac9eaaab2b7a1534d, 0x42aa95951dac99bab3fa1561d, 0x2048d43ac82627, 0x3a1932e55ab2a12e56562d,
0x1b2e5476a1f56561561d, 0x19072d65622, 0x10a54b6e0762d, 0x3aba1dab2a34eac82634, 0x4952ac82a5bfb50c3636, 0x25c8fc5864b51d4, 0x841aa65b2a70261d, 0x4cb9184865235634,
0x4b9184865235634, 0x4b9184864b51d4, 0x54d732bca82582339, 0x83184864b5172, 0x83184264b51d4, 0x6c1af8264b5339, 0x20d7fc2e4b5145, 0x41af8264b5145,
0x8318264b50c6, 0x2990eceee9ebb27ed145, 0x1901ea4da80172, 0x1bf69ba8774f0c82145, 0x195df6ca8527f9c821d4, 0xceaeaeee9fab3ea95257, 0x25cab45864b5145, 0x106a1900151d4,
0x83501e4b5145, 0x8302e4b50c6, 0x645e9215906d26145, 0x80fa8552bba1d3c33eae6257, 0xba952bba1593c33f635145, 0x64599c2a95906fc3158, 0x75ecbd5999593f5654e5248, 0x20000064b32aa95d590ac92fab2b7a5257,
0x3af61ffc5864695339, 0x842aa95d590ac9fab3fa536c, 0x436eaaf57d3f17ab3fa536c, 0x2f61ffc5864b5145, 0x21aab4321db17ce4695248, 0x32aa554aee8747d04339, 0x1b0ffe2fce4b5248, 0x1fb0fe9f3d64b5339,
0x2b6d6a5a2d654a633e, 0x2b4aabba8fb39fd33743f215336c, 0x2affa7ea94cce8053c9, 0x20e5ef5cdd9598f7f57a1528b, 0x200000642b214dbadfe99bab3fa134257, 0x809c2d4b4b08433c28b, 0x46d285ba2d6741b330, 0x2393f27fc5864695257]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked67 : checkPacket oracle packet67 state67.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state68 : {s : Snap // s = advance oracle packet67 state67.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet68 : List Nat := [
0x23bf27fc5864695257, 0x3234a80ece4ae66e84e153330, 0x23bf27fc5864b5257, 0x158a76a94a9ab98e7cc8391330, 0x1698f5067402ed5f1, 0x754f3b590a543333a7732a05617, 0xea8da6e2400c7543f, 0x1bf27fc5864b5257,
0x43baba93aa67d559d3d64b5330, 0x361ffc5864b5145, 0x3ba59ab8e3595f035248, 0xa561338552b20d82158, 0x41cbeadbbad3d55436ae6257, 0x800200002c2355dd5dd0ac9eb2b2b6a95257, 0x21f27fc5864b50b0, 0x106aeb7a7eb27b39f7733743f215257,
0x2df27fc5864b5257, 0x7d6a5759dfd3e6569528b, 0x1f27fc5864b50b0, 0x21ffc5864b50b0, 0x6c3f84864b50eb, 0xe8197520d82145, 0x21fd67864b5248, 0x43f84864b50b0,
0x21ffc24e4b50eb, 0x4a7eb741e6248, 0x80018ca0d494d30b5257, 0x21ffc2e4b50eb, 0x43f8264b50b0, 0x41427ce4b50eb, 0x82a40864b528b, 0x203f6a7eb208d5745d330,
0x8284864b50eb, 0x4bb7e9655765656615a, 0x828264b50b0, 0x101eaa9474c820eb, 0x202a77aab3a7f9b83228b, 0x159677aab3ad1f9b8328b, 0x12f5e27ce4b528b, 0x84deaa945ac8230a,
0x139097baab3ab216b86330, 0x3ab6e2eeaa954586339, 0x276b65eeaa954586339, 0x277e5e96422e4b533e, 0x292f5a7e5864b534d, 0xaecd2c83d0436c, 0x525eb4c4864b534d, 0x25eb4c4864b534d,
0x25ebc4864b528b, 0x169677abab27f9c8234d, 0x2d2cd5f57564f0c8234d, 0xacb3bd5d590acaffd82158, 0x21a5e96425864b5392, 0x10eea42b023b9, 0x25e9645864b533e, 0x25eb45864b5158,
0x4bd03864b5158, 0xbcfaa47c8228b, 0x1355381e4b533e, 0x80364b50b0, 0x3ed3bf48d42810c6, 0xb4bdd30890835158, 0xbf655ab2155ac4d33e, 0xbf4dd74b2155ac4d1a7,
0x322c9d0ac83ba6d34d, 0x1d6a94681392, 0x1959655333a1570f44d3de, 0xc8750b46ea2ae813e4, 0x190bf5c6159b755ac4d3e4, 0xbf5df42b2155ac4d3e9, 0xb4bdd3090835158, 0xb4bdd0b0835158,
0x40cb375b5090d813ae, 0x1697a070835158, 0x4d21ffcecf08353ae, 0x25ee9f8b08353ec, 0x4bdd30908351a7, 0x4bdf0908350c6, 0x97a0708350c6, 0x10e0708350c6,
0x82a41f835158, 0x25caf86c0fd811a7, 0x25ca82d6a49533e, 0x85bfec9512e, 0x4b95f048351a7, 0x190d97521d0a9df744d33e, 0x21f6eff8583533e, 0x36ddd5d69dd4298034d,
0x1f6eff8583504c, 0x25eff8583504c, 0x4bdf0483504c, 0x97a0383504c, 0x10e0383504c, 0x15b0f9bc2810c6, 0x5252c8049512e, 0x9732a50428114c,
0x102152a46811a7, 0x217e85542b2155ac4d33e, 0x96b0908350c6, 0x1050908350c6, 0x2f2300490d14c, 0xbc96126ed33e, 0x100683503a, 0x2ea0aaacac986edf77956ed04c,
0x44bab952045d0b0, 0x17556aaacac8aedf77956ed04c, 0x96aaa6ea1b1a9ae7ed0c6, 0x12d554dd4363535c5d0c6, 0x12e5554b6735e4614c, 0x25ca9b98ece0e47303c, 0x12d5564b63535c5d03c, 0x12d5564b6758dc5d03c,
0x25acf864eb1b820c6, 0x5612816b3a7ed158, 0x4b555d3f54aac6e7ed33e, 0x4b555ffb1aac6e7ed33e, 0x96aabff63558dc5d33e, 0x525cab6c2eb48234d, 0x84b554caa4b6bfe3de365, 0x9b72481c0e3ae,
0x17485574a92baaf9433de, 0x96aabff675a4b5333e, 0x96aabff675a4b533e, 0x155328dc7b035365, 0x12d557677755736fe0ed3e4, 0x20000001e5aaae95df55736fe0ed3e4, 0xa9a1525c64d3e9, 0x3e7aa9a10edc5d3ec,
0x40000003cb555d2bbeaae6dc5d3e4, 0x4f50ac6d5823f0, 0x109eaba54a85d57c7e3de, 0x1dd3b554a94df41aaaa875343f, 0x2e7663dd59d37dd1d555764355143f, 0x2041955959d9d06aaab3e1d55346d, 0x4b73b31eeace9bee8eb3aabd555143f, 0x20499959f77706aaab3e1d55328c,
0x25b9d996b3eeee0d4aa3aaabe28c, 0x40160968159d55eaaaeb01d, 0x2e095655ddff4759d59b2aaabe01d, 0x867ca8a5d3d574f32b8, 0x7532559141ca87591318, 0x4b555fd74a9d525ade01d, 0x12d67d2355a4b501d, 0x6c555d2e84eb2aee7ed28c,
0xd8aaba5770adcc25aed28c, 0x96aaba577b75c84b0d28c, 0x1047fa533e4, 0xf9eaa3411823ec, 0x12d67d275a4b501d, 0x12cdd5b675a4b50c6, 0x12e57d275a4b50c6, 0x1f316a100514c,
0x6f40bb58dd5c7228c, 0x56de9233e, 0x1496f6abaaae758dd273228c, 0x108d6ae380634d, 0x6fc62a41526c695363, 0x1f2ddd542aae355a52372363, 0x12cd5daae75a4b7228c, 0x12f7d275a4b501d,
0xd82aab3b2f2ac9464d0c6, 0x12d5565429748d5cf30c6, 0x11552aaabfeffb5061b0, 0x12d674c2d4a8dcf3255, 0x12d674c32568dcf3255, 0x25ace98640a4b51a0, 0x12d5564c76568dcf328c, 0x86aa0aac95edf57f7fd34d,
0x10d5415592bd2a37f7fd363, 0x25acf8640a4b51a0, 0x105aa1241aa0eab28c, 0x2000000d50ac8575a15c6f6a0eab3b0, 0x4035160f95413374, 0x2594a864307caba153429, 0x12d55742ae56a4b5187, 0x40705ed50c131d8,
0x12d67fec0a4b533b0, 0x12d67fec0a4b5187, 0x8ba1d52eac5021b0, 0x41e5d03ae7ed3b0, 0x84b555d9ddb56c84b533b0, 0x2a6cb867696ed42f, 0x25aaae9beedab65ecb5343f, 0x4b555d37ddb56c84b533b0,
0x1096aaa5ddb56c84b341b0, 0x152b4b2377524d43f, 0x644ca8532a2c10d4346d, 0x1950a654321ac9656ad91400, 0x13b3f6aa84df76d65fe6decc10c1cb, 0x25aaae9beedab65ecb5009, 0x25acfa40a4b5009, 0x12cefc33ee1526187,
0x4b375550aa80e61a0, 0x9655d97f73dc64d127, 0x25efa40a4b5009, 0x33a5dbb5a7c301d, 0x25cac98f43c73127, 0x207501d65187, 0x25aaac974ab1b821a0, 0x1f6ce98f46d50c131b0,
0x547aaaa95559bbd1b46ff6541cb, 0x25acf844a4b51a0, 0x25aaae8564ab1b821cb, 0x1593a82aaadd0a9ae7ed262, 0x400005ac9cabb2add29d46fea953274, 0x12d555ab255a4b531cb, 0x564ea0aaa921535c64d262, 0x11555c7b274,
0x4fa555556ac956befef4262, 0x9f4aaaaad592ac6fef4262, 0x12d555ab255a4b51cb, 0x3212d455939b0dcda813262, 0x12d65ab255a94b53297, 0x150aaa5774fd64e6dc3be7be15512ca, 0x15b7556bbffac855d67e7af532ca, 0x12d67fc15a4b53262,
0xdaa54b3b254aad6ecd4297, 0x12d67fc15a4b51cb, 0x25acd8d646d0353262, 0x96aaad591b7d5cd4297, 0xacbdba485bfbea4d34d, 0x8ecb555b9b52d9fddc4e1f9, 0x4b7a79dd55156401ee359, 0x12d67fc5a4b51a0]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked68 : checkPacket oracle packet68 state68.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state69 : {s : Snap // s = advance oracle packet68 state68.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet69 : List Nat := [
0xaf7cf1b821be, 0x12e564ba558dcf3127, 0xa937ef41cb, 0x25cac974ab1b8201d, 0x972b25d3fecb0d127, 0x966eb25d3fecb5127, 0x25ef844a4b501d, 0x966ead592afd5cf3127,
0x12cdd5ab2558dcf3127, 0x12cdd5ab27a4b53127, 0x21aab49d28e54bfa341ad, 0x4d2aa5745eac1b0, 0x4f2a553756ac956befef41f9, 0x9e54aa6ead592ac6fef41f9, 0x3212e56cf23554a4d262, 0x13756a96ddaa97ee297,
0x966ead593fecb5262, 0x2530d55a6955bbe59ee1b0, 0x12cdd5ab27a4b5127, 0x229dec31b0, 0xde805255d43d1f9, 0x103a472a956153262, 0x1d5bb56ee8566c50751297, 0x151555d4f134d,
0x25ef84a4b53172, 0x37a6e925255c64d1f9, 0x1b54a94ad4aad55ecd71262, 0x25ef84a4b5009, 0xb4f255c5d01d, 0x84aaaba7ffe0ac6fead3127, 0x7d41d0a87dbf7ed53172, 0x21ffc5a4b53127,
0x2000007decafffc158ded541172, 0x3bea68545aba82d1a0, 0xae8cf7a157b7d5c5d297, 0x406aa4368ea952ca, 0x203f421b4769eac2f6, 0x21ffc5a4b5127, 0x574ba126fc13172, 0x13ca4d654bfadcb85359,
0x10936b2a5d095d65dfc3363, 0x2126d654ba12b8dfc13363, 0x10fe7ad3ed53224, 0x4783d52ef9cb7ed5284, 0x1b093ffa0d5d65cc1ed363, 0x7d76a0942a50413369, 0x849ffd1ab2ee7ed36b, 0x2f64daadc10a4a5e375,
0x13965d76afba6354853b0, 0x1093ffa0b75dfc13359, 0x21fc253ed5316b, 0x1fd31b42083224, 0x1f27f4c6d2bcb5284, 0x3e1fc27ecb5359, 0x8746e376ed369, 0x24e9da9d5f40a3e337,
0x43f84a4b5316b, 0x127f4c6d2bcb34224, 0x21fc27ecb5284, 0x24daca977fd55f646d342ca, 0x43f84a4b5009, 0x972a76bbfe1dd82127, 0x106baadd256cb516b, 0x4b95d5dff0eedc93127,
0xbaab555655febb7eaafe0ed04c, 0xf803555d680151dc, 0x5ecb951a355fbf6aed224, 0x4732aaa2847ca945d284, 0x5ecb951a39fbf6aed224, 0x84b951a39fbf6aed04c, 0x116195552ca47ca94f3224, 0x2f7ea95557b48f2b7723de224,
0x10972a3473f7ed5304c, 0x10972a357f7ed5304c, 0x972a357f7ed5304c, 0x12e546afecb5304c, 0x972a71d7eafef4127, 0x12e546afecb504c, 0x10ab64df55c613cadd82127, 0x260942c931c6,
0xb8652aefaa93d6d5dc931dc, 0x54dc21ace56c3a953224, 0x425bb81d6edc5531dc, 0x1f2b64df55c6151cadd82127, 0x97a357f7ed531dc, 0x1502aefaae328e56d5cf3127, 0xd96efaa92ad6d5f433127, 0x54dc268e56d5c69551224,
0x12f46ad6ecb53127, 0x5675abbaa931bebcd61551154, 0x2b65bb849570ed61551154, 0x12f46afecb53127, 0xfb5c7aad6d5cd71154, 0x12f46afecb504c, 0x96aabaa73ad677c3127, 0x46055574679195ded541075,
0x47d09550812f273154, 0x238ded5aaabaa68e75dfc13075, 0x23c87daaabaa6af5dfc13075, 0x2787daaabaa6af5dfc13075, 0x23fdaaabaa6af5dfc13075, 0x25ca8d5a4b53075, 0x212e5740ad3ed5127, 0x212e546ad3ed5127,
0xf83538e0cd41ad, 0x25ca8d5a4b5075, 0x25e8d5a4b504c, 0x64dd55532b32a2e54a7ed075, 0x810a9a15007127, 0xdbaaaa55566545ca94f3075, 0x87daaabaa5b56d5cf3075, 0x87daaabaa5b7d5cf3075,
0x752aa5d1e955040c6, 0xffb555754e56add821dc, 0x12e540ff7ed53075, 0x46dab55542a2e5674f3224, 0x87daaabaa72b5677c13262, 0x8308e43d2b82284, 0x172d542a2b97dddcf32a8, 0x87daaabaa5b75dfc13262,
0x207ed5aaabaaa3a55674f3224, 0x207fdaaabaa72b5674f3224, 0x25ca81d3ed53075, 0xb96aabaa72b56ecd42ca, 0x211a555754572feb822f6, 0x4b55508096cd400e, 0x1096aabaa5b7d5cd42ca, 0x12e5742fecb3400e,
0x12e540ff7ed52ca, 0xb96aabaa72b5674d413f, 0x1096aabaa5b75dcd413f, 0x12e5742d3ed513f, 0x25ca81d3ed5075, 0x7daaabaa5b7d5f43313f, 0x4b9503a4b5313f, 0x4b9503a4b500e,
0x4bd03a4b500e, 0x27aa8a95fd8204c, 0x9eabaa73ad6765c3075, 0x9eabaa73af5de5c1313f, 0x1f3d5754e7df4821dc, 0x27aaea94ceb1b82075, 0x841ae813aa4b53032, 0x841ae815a4b53032,
0x841ae815a4b5032, 0x20194b2e8213f, 0x41ae813aa4b519f, 0x41ae815a4b5032, 0x4323aa85404d674d4075, 0x41a8d5a4b5032, 0x202a68545e8ed304c, 0x22dd4d0a8bd03304c,
0x436a2a854272ca94f319f, 0x420d742d6ecb519f, 0xb816152c871dc, 0x10f2a15507dd666556c0e224, 0x424ba854a106655cf32a8, 0x420d742fecb519f, 0x20d742d6ecb50c6, 0x20d742fecb50c6,
0x852501eca94b3416b, 0x41a81fecb50c6, 0x43e2a84a74aee8219f, 0x424baaea94209afb82224, 0x12bf82aa7723cba9b9b84d52a8, 0x495a981954cf32ca, 0x841ae85a4b532f6, 0x841ae81ca4b52a8,
0x841ae85a4b5224, 0x41ae83aa94b52a8, 0x41ae85a94b5044, 0x10ba529e76774b52a8, 0x41ae85a4b5044, 0x83503a4b5032, 0x253584eda58d5cf51044, 0x8703a4b5009,
0x212d557dc2aece8300e, 0x940d50c895032, 0x212e57dc91ac94b1c075, 0x2106a01370150c6, 0x212e57cf3c94b1c075, 0x4a2a84db8aa9519f, 0x425caf828ecb5075, 0x212e574dc2acacca8300e,
0x1397aa9003224, 0x2a35f77ef429a, 0x212e574c076ecb500e, 0x84bdf035505224, 0x425ca8dd0acd822f6, 0x425cae981ecb500e, 0x841ae981ecb500e, 0x1534e1583337,
0x832149741338734d, 0x191b7e755295359, 0x41ae981ecb500e, 0x41af828ecb5075, 0x12e56c60bbea9bac98234d, 0x8573e30043362, 0x12e57c36ecb534d, 0x25caf81ecb534d,
0x1bd285a1284336b, 0x41af81ecb500e, 0x425ca87a8ecb5075, 0x197a549f7ea94d5334d, 0x1397ad003373, 0x10431ca982375, 0x1097adf7ea94d5334d, 0xbd97baa3dddd6cb53385,
0x212e57408f6ecb529a, 0x4b909e572b82385, 0x425cae819ecb529a, 0x425ca879ecb5075, 0x84b95016cb5075, 0xfadd421f5d67e43529a, 0x10835016cb5075, 0xf8351a495432f6,
0x15590a92fab2eb2766ed33ab, 0x12e546bea8ecb51eb, 0x25ca8d1a8ecb51eb, 0x25ca87a8ecb51eb, 0x9f210abbab766f53004, 0x124aaa55525f5ddd554ec533ab, 0x25ca879ecb5004, 0x4b95016cb5004]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked69 : checkPacket oracle packet69 state69.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state70 : {s : Snap // s = advance oracle packet69 state69.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet70 : List Nat := [
0x8350506cb51eb, 0x835016cb5004, 0x11372aa94cacbd942d5300e, 0xbd96aaaba3d5eeccf3075, 0x11372ab63cacbd942d5300e, 0x9403f7570151eb, 0x84b9501b4b500e, 0x1083501b4b500e,
0x1097bed7ea94d530c6, 0x425aaaf9e0cb5319f, 0xbfb55426e59d6f4b5305, 0x84b555d302104b34305, 0x425aaaf9e304b519f, 0x4259baf9e0cb53305, 0x42599e42acfb85343, 0x212cef4c085ff4b34313,
0x425caf9e304b5175, 0x2f4aaaaec8559508519f, 0x427a94c196f4b5253, 0x83b70ca556574c13bba94d5305, 0x84b555d02304b519f, 0x84b5551a304b519f, 0x10e12ccea9054dfdd647253, 0x84b951a304b5175,
0x15972b634f8fddfc319e, 0x84b950f04b5175, 0x84b9503cb5175, 0x1b18b5d284319f, 0x3fb2bf085508ad5253, 0x841aec92304b5279, 0x49750a98c0954fc3291, 0x10835d0304b5279,
0x10835d00cb5253, 0xafe52aa639f7e829fd15e, 0x1083503cb500e, 0x25cae83b4b515e, 0x41ae983acb5175, 0x25caec8b04b51ad, 0x4b95d0304b51ad, 0x4b95d00cb515e,
0x1b080e95175, 0x2b302d9821ad, 0xbe99361b6f7776951f6, 0x567c9b50a8157b015253, 0x3be4da8542a9ba94d5253, 0x92b7032a982279, 0x8350f04b5253, 0x83503cb5004,
0x425a9be9b855d0a8300e, 0x2a12ddfc5abb94d515e, 0xbcef56c19e9ec691c175, 0x1f32d67c5ba8ecb5175, 0x15f0ea9b8fc9b70151f6, 0x212d67c5bab4b5175, 0x10966afb3ad0eeaa831f6, 0x20d9aba8ec9094d1c253,
0x1f32cd5d5a4db94d1c279, 0x212cecf64ba8ecb5291, 0x4259d824ba8ecb5279, 0x3e1b86bbd875291, 0x212d67c5db4b515e, 0x212f7c5db4b515e, 0x425acf8b1cb500e, 0x212f7c5b6cb50c6,
0x425ef8b1cb500e, 0x84bdf004b500e, 0xadd742afb1a8e4c634c0c6, 0x841b59d552ddebabec9820c6, 0x84b59d552ddebabec9820c6, 0x17082ab210c82128315e, 0x1312eab2ba119deca54fac175, 0x3e65acab49704751c175,
0x425ac84bab4b50c6, 0x425ac84db4b50c6, 0x425e84bab4b50c6, 0x425e84db4b50c6, 0x84bd091cb50c6, 0x84bd03cb500e, 0x108703cb500e, 0x29b72eb8060c6,
0x7fdaa6fee4eabb94d515e, 0x234acfb8c904b5175, 0x12d67dc2bab4b515e, 0x7c137f483015175, 0x292d6492cab6cb51f6, 0xb544d864a1ea8e4cb5279, 0xfb567c5bab4b5175, 0xebd656d24ab4b5291,
0x12d67c5bab4b515e, 0x837ab695ccbcb5175, 0x12d67c5db4b515e, 0xabfa43b7015175, 0x1b13add2ca8755cb51f9, 0x1f0c02a2c8320f, 0x1574aec321595ea8e4cb5279, 0x12f552b20bab4b5279,
0x12f7c5db4b515e, 0x13e7d27acb5175, 0x12d65ab2d5704b51f6, 0x14a407d505291, 0x2ae19299d50852ca, 0x292d64195bbb86cb52d8, 0x12d65ab20bbacb51f6, 0x42939e55755cb52da,
0x4b5954abee57f4b52ed, 0x25acf8b1cb52ed, 0x4d5343d5382305, 0xf8ecedaa0ceacb5313, 0x12cedaa4bb86cb51f9, 0xac276d596ab974b5253, 0x12cedaa4bbacb51f9, 0x97aa9590aecaacb5253,
0x12f7cfd1cb5253, 0xfe8b292860e82257, 0xbaa43abba151b9cfafe822e1, 0x7552b2084b2f75313, 0x25ef8b1cb515e, 0x25ef82b4b5253, 0x21fd27ad615175, 0x13a8d501e482241,
0x85950b2a00e400259, 0x268436542ca8173a9082241, 0xa4a1b169001e4502258, 0x4b59f004b51fd, 0x12f7cd73cb51fd, 0xfe85432f76b32aa4beb212b241, 0x4bdf0204b5241, 0x4bdf004b515e,
0x7f42590caa56682175, 0x4bd0724b512a, 0x4bd0096cb5175, 0x4b59013186cb5186, 0x259d87bacb51d0, 0x4bd03186cb5186, 0x852d50e8551f9, 0x1375d3b05764a950a64d51fd,
0xa4b590416cb51fd, 0x1059f75595d0d7774a7fc241, 0x4b590416cb51fd, 0x4b59016cb51fd, 0x4bd016cb5162, 0x12ddd7424aaaa94d5175, 0x2000053bf2d675433675375283186, 0x4bd0334b51f9,
0x4bd03cb500e, 0x8703cb5004, 0x2e5bd3f4cea85009, 0xdb8674a4c81300e, 0x6d6c0f550cec83044, 0x5ecf2410a7c0e12a, 0x1b080e190515e, 0x96a535bee76cb5044,
0x96a75bee76cb5009, 0x96b5bee76cb5009, 0x365bf9bbb2aa83044, 0x25832d526cd4162, 0x1f2d5c2e531a84d7d5cf3175, 0x96afe6b7dbfab82044, 0x12d4eb7d96cb5044, 0x12d6b7d96cb5009,
0x37e1d0655755cb5044, 0x12d26b2676cb5044, 0x12d6b2676cb5009, 0x4b7e325545e044, 0x12efcd64bfab82175, 0x25ad6496cb5009, 0x214b76df9382175, 0x12d27e1676cb5186,
0x833295ce1d821be, 0x2ae03a28031cb, 0x47ba8555d4ecbbba6c4be1d0, 0x40d45592ea5545e1f6, 0x109668155051f9, 0x96aa19dd1555dec2b51d0, 0x11a152b5433ba70e84b53105, 0xad8d2aa19dd14f5ecb5317b,
0x25a4c0e76cb517b, 0x25ac0e76cb517b, 0x25ad4796cb5186, 0x15532a47b0351d0, 0x554fe640c9f8a531fd, 0x4b553f991eefe5a5253, 0x96aa6791eefe5a5253, 0x212d5433a75a9f8553258,
0x4142aaaeaceeceb9cec7e259, 0x4b55d59dd5baa9cb855155, 0x7cb58196cb53105, 0x4b58196cb53105, 0x940d2ce83d02258, 0x106b60004259, 0x7cf5d59dd5d9d9b853425a, 0x4b58196cb5009,
0x12a7674b0b3105, 0x5a1a992d820017b, 0x85950b2a0e4000186, 0x5ad328328f50155a00149, 0x101d503aa2d4000254, 0x40941947a80aba1682149, 0x3e5b81e76cb525a, 0x25b81e76cb525a,
0xad96abaaabb22a964d5267, 0x25852676cb5267, 0xd96abab27faa9d615321c, 0x2a528ee501271, 0xad8d2abaaaba6a98e4d517c, 0x2583676cb521c, 0x10254b3b360e961525a, 0x7cb502496cb5267,
0x4b502496cb5267, 0x4b0a496cb5267, 0x4b06a86cb5155, 0x2750fcaaba1f9ac856151b5, 0x7cb0696cb517c, 0x4b0696cb5009, 0xfb9ca14aa83155, 0x4b53480ecb517c,
0x4b7480ecb517c, 0x3e5a986b2930ed61521c, 0x84b56ca829283267, 0x12d4c3594a76cb521c, 0x25a986b2076cb515a, 0x25a995636cb515a, 0x4b53281ecb515a, 0x12aade7c64c8321c]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked70 : checkPacket oracle packet70 state70.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state71 : {s : Snap // s = advance oracle packet70 state70.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet71 : List Nat := [
0x4b7281ecb515a, 0x1f2d4f56276d615273, 0x4b9f29c178200279, 0x3e5a98e276d615149, 0x25a98e276d615149, 0x4b531c16d615149, 0x4b531c16cb5149, 0x41b50cace801c181,
0x25a983f6d615186, 0x4b5302ed615162, 0x4b5302ecb5149, 0x4b702ecb5149, 0xa994e39d5cb5044, 0x52506db95a1515a, 0x25a9665418ed615162, 0x833a52640ed17c,
0x25a94d636cb5186, 0x25a9d636cb5186, 0x4be015d4aa8321b, 0x25a932076d615273, 0x25a93236d615273, 0x25a93236cb5273, 0x4b50236cb5044, 0x8332947d82181,
0x13f04233d82186, 0x4b5285416d615162, 0x4b5298c16cb5186, 0x10bd74a6db95a1515a, 0x215a81a5f6d2351be, 0x1bf280755de565661fd, 0x25a85421df6cb5032, 0x96aa77b206fe5a51be,
0x4b52981ecb5186, 0x4b5381ecb5186, 0x252ad4aa48ef6d615253, 0x250aacb215ef55566273, 0x12803d096c22c27d, 0x4bfa592757655556627e, 0x2625c29059eba4ed294, 0x25a92276cb5253,
0xbf872a59d2ce96555a5273, 0x25aa9faaeb7564de555a52a0, 0x10f4b24e9665a532ad, 0x439550ceaa77de555a5273, 0x21caa9fceb755d5e555a5273, 0x94bbe95d68d57ed61532ae, 0x400012616d542a153d7ecd42af, 0x4b52416d615162,
0x4b52416cb5162, 0x4b5036cb5032, 0x9ae6501ab82044, 0x10acdf565649530b5162, 0x458c6ed0aaca81094d4a31c186, 0x96006cb5009, 0x4b532e8304d5032, 0x25a9a47c94cb5044,
0x25a9a47b4cb5044, 0x25a9947de875149, 0x8955d92afb6ef56172175, 0x4b534834b5044, 0x42aa4921283175, 0x10000000055764c6a2aac94d5186, 0x25a95c7b4cb5186, 0x96ab326bea2aedd8321be,
0x4b52b82ccb5186, 0x4b52b834b5186, 0x2f67925d0a56ec11be, 0x129564dd2a5b174d4253, 0x1932d54defd40dd4e451b1be, 0x4b55834b5044, 0x96a600ccb5032, 0x25aa9f9be980ba982186,
0x12d5426faa2aac94d51be, 0x942b5298594cb5176, 0x4b5298c494cb51be, 0xa9665299314331d0, 0x252d5433324dcad831d0, 0x1573964c803253, 0x2db2aaa8ab3249d853273, 0x9555433ab32559318532a0,
0x1399ea19d5914f55d4cf32a6, 0x129d553ab229eaba9822ae, 0x96aa19d5914f55d4cf32a6, 0x8d2aa19d592f5d4cf3273, 0x1d31b5426eeea12eceb8c113b, 0x84e55524a4e852a6, 0x234aa84df541eba982273, 0x56fcbaa19d592f6ccf3000,
0x4b5298c34cb5000, 0x128417b210a83186, 0xb84a07d4b8b51be, 0x13294f3ab3a4aed8751be, 0x942f2c85096c35273, 0x4665a4a0cae96c352af, 0x4cb5294494cb51ff, 0x4b5294494cb51be,
0x132d57555743eba9821ff, 0x12d57555743eba9821ff, 0x272955542aba098cf5d4e4732af, 0x4c69529412a4cb532a0, 0x4c69529412a4cb5257, 0x4cb529412a4cb5257, 0x2732d542abaa7ead9822a0, 0x546aaabbec1e12b2af,
0x74c695294134cb51d0, 0x212e42abaa7eae822ae, 0x4cb5294134cb51d0, 0x4cb529434cb51d0, 0x4b529434cb5000, 0x4b93db00551be, 0x4b538594cb5176, 0x2bab326adcad431d0,
0x2358554fcdec4ebb821eb, 0x130e675de4c2acae821ff, 0x85ece169253257, 0x960030ddd2732b0, 0x17f2d54fcdec4eba982257, 0x5d5432b2aa5d97a56ccea0ed2bc, 0x158554fcdec4eba982278, 0x4b5383ccb5176,
0x42f5d95936deecd515a, 0x467aecac870b853186, 0x77652169253184, 0x564fcbabaaab21d75d4cf3257, 0x96a014cb5000, 0x25a9ac4de875032, 0xa9210aece853149, 0x12d54fcdf4a15d31b8213b,
0x4c7dfb34024c7315a, 0x131f7ecd550321f6473176, 0x3a61ca93a3c956153176, 0x64fb652f47b257, 0x74c69538c3cb53257, 0x84b5524ba4852c7, 0x469538c3cb53257, 0x2046a2a801e2d8,
0x7c2b5241b4b5307c, 0x10a764ee93a052da, 0x4b538c3cb53257, 0x4b538c3cb513b, 0x4b5242acb5257, 0xbadbd654b3a5d1caa43532a6, 0x21d574b3a0f5756152e1, 0x3ef59524594b532a6,
0x7c39524594b53176, 0x7c695243cb53176, 0x4695243cb53176, 0x4b5243cb5307c, 0x4b5243cb507c, 0x232d54fcdec4ebb8213b, 0x4048229f5dd23551176, 0x8b593f2eaeac85f061eb,
0x996a7004b5257, 0x2b27e5d5d599274d774b532a6, 0x996a01cb5257, 0x96a01cb5000, 0x25a5fc594b5044, 0x54b4b811acb5040, 0x25ba7c3cb507c, 0x4b71c3cb507c,
0x96e014b507c, 0x25a5fc3cb5040, 0x4b4943cb5040, 0x132e4dd5ed4c28745d044, 0x8000000f0ab721855641d0ddd273162, 0x96900cb5009, 0x9602cb5000, 0x82bc396d5cb53009,
0x13a87e15555926e6ed615040, 0x642fa642355cb0d044, 0x200003731e56dcaaab32355cb5044, 0x10eb6feeabb20e5dc69507c, 0x191e54215555992e6756153162, 0x9e6300cb5008, 0x8332ac4ab82044, 0x4f2b834b507c,
0x253fdc38deed615162, 0x236fb94286d61531be, 0x87a59275765555661ff, 0x4a796431a99d56c2731ff, 0x27fb94286cb53162, 0x27fb94286cb5162, 0x1283dd52ceb74b4c1be, 0x23694ba486cb53257,
0xe8392ebab3b7676128550e8, 0x4f294286cb50e8, 0x4a7fb8e0ed615162, 0x4a36a864212ddca8531be, 0x13fdca2eed615257, 0x253d4321096ee555a5327e, 0xc8616f2eaa11aa85552f2b215182, 0x27fb9416d615162,
0x2794a62bed615009, 0x2794a3bed615009, 0x4f294c0ed615040, 0x23694a366d6153182, 0x2794a2eed6151be, 0x12ff42e832ca4b51f6, 0x46d29416d615182, 0x4f29416d615009,
0x4f294c0ecb5040, 0x4f29416cb5009, 0x8cf28d4525615040, 0x1292ebab32e0ad965a15302f, 0x2794e2bed61502f, 0x27945bed61502f, 0x921cb810e15040, 0x467aa664b51870e8,
0x94f5d599916fd66c6153021, 0x4f2826d615021, 0x497acb8107502f, 0x4f2826cb5009, 0x4f294c35615021, 0x408595d5959d0fa5aacd0e8, 0x2794a67bcb50e8, 0x4f294c34b5021,
0x233d756652155b0c50e8, 0x4f29c34b5021, 0x9403ccc94e461502f, 0x820fd6e85040, 0x7e6f42a55d51d9977643530e8, 0x7c6d2940aad615311e, 0x46d2940aad615311e, 0x4f2940aad615311e]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked71 : checkPacket oracle packet71 state71.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state72 : {s : Snap // s = advance oracle packet71 state71.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet72 : List Nat := [
0x2fef5d577ded854f6ccb3412c, 0x12fc9550923f5615162, 0x4f29410aad615023, 0x5e12940aa4d61512c, 0x128ec6a12a503176, 0x4f2940aad615023, 0x128601590a84d65311e, 0x94f281baa8d61511e,
0x4f2942a9d6150bf, 0x37636a942ad3d7377d91dbaed11e, 0x3636a95755a7ae6efb23b75311e, 0x236a9575477ee6efb23b7530e8, 0x4f29412ad61530e8, 0x4f29412ad6150e8, 0x4f2942ad615023, 0x94f2850c9d61502f,
0x2502f66ef54e46530bf, 0x9c2994aea9eaaab667ed0e8, 0x195553f5694a1fd8cd61511e, 0x363b194a1fb4d615311e, 0x363694a1fb4d615311e, 0x9dab32555d53f56cd61512c, 0x263955d2943a8cc721515c, 0x23694a1fb4d615311e,
0x1d553f5b7d2ce8beab3667ed162, 0x2e001745ab16c, 0x47632940b4d61530e8, 0x921ba14a8311e, 0x2925250a80d1162, 0x46d2940b4d61530e8, 0x4f2940b4d61530e8, 0xcd99e950766ef56c5412c,
0x4f2940b4d6150e8, 0x6425596ea9eb2b2ab0aed139, 0x5a32940be46153139, 0x1bb784b3a5d09ea4615315a, 0x7c182baa7caa8e53102, 0x4f2940be46153102, 0x1081fa485137, 0x4f2940bd6153102,
0x961e49dbbbfa15139, 0x6cf2940bd615011, 0x4f2940bd615011, 0x8cc07db94e461502f, 0x4f2943d615011, 0x4f2940aacb5023, 0x4f2940bcb5023, 0x9403cb95d6c2602f,
0x8cc091abfbd830bf, 0xa4cf57b9d5154dfdd6c26036, 0x4f2943cb5011, 0x20f7652e90e5023, 0x9ebbb29d9b3825023, 0x9e500cb5008, 0x10300cb5008, 0x802ecb5009,
0x10014b5000, 0x2798dfc7b50855004, 0x268f2181008, 0x2798dfc77855004, 0x360aeb40a9fac81009, 0x112aa48758100a, 0x2abad1ffcfe81011, 0x4d295dda9d701d,
0x12d77fc9d08a15009, 0x4b52499318a1500a, 0x27eb49b70215021, 0x25bb6cab3ac81023, 0x4f31bf828a15004, 0x4f50bf8150855009, 0x10fc793e8100a, 0x4f50bf812855009,
0x150ed9581011, 0x4f2bf8508a1501d, 0x27afc9b70215021, 0xc9fcab5781029, 0x4f2bf828a15004, 0x408e74f6150855009, 0x32b0015501d, 0x408e74e1f0855009,
0x9e6328508a15009, 0x4f2c8d31ac81021, 0x2796749b70215029, 0x9e632828a15009, 0x81c861b5085506c, 0x40e74e1f08a15070, 0x40e74ef08a15070, 0x40e3c9c5d5507c,
0x4b914ab3e810e8, 0x205691e81102, 0x9e52828a15004, 0x4f2be8350855009, 0x239955516555a5a87d07c, 0x25a95f49970ac810e8, 0x54be095f5e4370ac8107c, 0x2795f49f08550e8,
0x554afa72bb856525108, 0x9e570308a15009, 0x2918d1046, 0x9e57018a15009, 0x811cd870ac8107c, 0x4f28bf08a1506c, 0x9e50908a1506c, 0x4f35d8151e81108,
0x190a81bdc9f743128, 0x9e5048a15004, 0x4243eccac81009, 0x40dfc285644d021, 0x9e5703085506c, 0x800e5644d0e8, 0x9e504855004, 0x11564143e06c,
0x495bf852c81108, 0x4f2bf85055128, 0x40dc5aaf87512a, 0x13d7a4cbfbc8112c, 0x96a57030a1512e, 0x4243ec9525139, 0x9e57030a1512e, 0x4240e7644d139,
0x362a876bf875142, 0x131832a5003146, 0xe99d432aab25adb945ed14b, 0x96a57d3954f65e4e6007, 0x9e5703055007, 0x40804f2128, 0x4f2bf809512c, 0x9e570075007,
0x4b53581e875032, 0x9e6328505512c, 0x4b90ce8505512e, 0x49b4e815055142, 0x169d565ba3c95e5c6146, 0x4f294d90a15146, 0x2d79baa41c95e4e614b, 0x212eb5e75f8114d,
0x4f294d9055146, 0x9e528505502f, 0xf81219015031, 0x96a528703512c, 0x96a52809512c, 0x100175747d55134, 0x4655fba8aa6a643e142, 0x1060a137015146,
0x24bb7409843fe142, 0x4976e8130875028, 0x9e52890215029, 0x9e528e0615134, 0x2e90cd1142, 0x9e5281215029, 0x9e528095028, 0x3695ab4555029,
0x96a630905502f, 0x9ea11c305512b, 0x96a50905502f, 0x9e5095015029, 0x9e509055029, 0x94f3583a11835502f, 0x5aa0d9f4081031, 0x10dead281032,
0x2b2aa6dc3a3b281032, 0x4f6d833087502f, 0x15955367d1dec81032, 0x9e500d5004, 0x17e9b7e4950855007, 0x81bf850855007, 0x40dc7af875021, 0x16a9d9ec2ff81028,
0x81bf85055007, 0x4d755a80b5028, 0xab40150ac81029, 0x1d0ac820dcff745102f, 0x1709dcf624fd2d91032, 0x81370852935c81108, 0x103703055007, 0x10328150855021,
0x81194f7055070, 0x1032850855021, 0x4f2357dcd5504f, 0x103285055021, 0x6c1a856457070, 0x4d77a80b5028, 0x103090855070, 0x10309055007,
0x81bf812855021, 0x20c0aa4cb8004f, 0x150ea4fe05a, 0x811bf82855021, 0x81bf82855021, 0x81bf8095021, 0x2a031e811023, 0x10370075021,
0x1030252855045, 0x108e031e811070, 0x372b3ceb46181073, 0x103282855070, 0x4b32cba3781073, 0x10328095070, 0x102304855045, 0x10304855045,
0x10300d5004, 0x4f53da850ac81007, 0x87580f5011, 0x84f850855007, 0x42e56f055009, 0x10080f500a, 0x84f85055007, 0x10385055007,
0x833da833c8100f, 0x1038095007, 0x10903085500f, 0x96ab03055011, 0x9eb03055011, 0x96f0305500f, 0x1090305500f, 0x100b055009,
0x833d87781100f, 0x1000f5000, 0x21da85055004, 0x4e1c8955007, 0x576289085551009, 0x15785d5500a, 0x1246185d5500f, 0xda94055011]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked72 : checkPacket oracle packet72 state72.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state73 : {s : Snap // s = advance oracle packet72 state72.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet73 : List Nat := [
0xda85055004, 0x2182af055011, 0x21d89055015, 0x15d9c3055018, 0x15d89055009, 0xd9c3055007, 0xd89055004, 0x42303055007,
0x4303055007, 0x11f8c3055008, 0x11f85055008, 0x11821c8d5009, 0x32b0155011, 0x23043055009, 0x19181c8d5015, 0x32303055015,
0xcbc17206018, 0x2303055008, 0x103055004, 0x1992e8095007, 0x20cece8d4035007, 0x200000794059281008, 0x3601094d91009, 0x19061c8d5007,
0x320c3055007, 0x10a454c8d500f, 0x1061c8d500f, 0x420c3055015, 0x413fdb5dc0b750b018, 0x169c305500a, 0x20c3055007, 0x320505500a,
0x2102c8d500f, 0x554a6bf805015, 0x19f2e740d91018, 0x102c8d500f, 0x421124895018, 0x205055007, 0x1906c8d5008, 0x654202e81500a,
0x106c8d5008, 0x320d05500a, 0x1b16a1cd5300f, 0x20d055008, 0x1055004, 0x4004f2007, 0x32b0075008, 0x3720c075009,
0x3720095009, 0x2b0075008, 0x10079100a, 0x4e58d5011, 0x11858d5018, 0x11db401501d, 0x10e28f72021, 0x230075018,
0x10075008, 0x20c075009, 0x11658d0d00a, 0x322c075007, 0x11658d500a, 0x22d4035007, 0x22c075007, 0x4075007,
0x40015009, 0x2009500a, 0x1000d5004, 0x15000, 0x44004, 0x14005, 0x14aac83361ccd82007, 0x14aacaa566c391a80008,
0x17bd741001009, 0x9860ed2e8200a, 0x4cbd0461fea8000f, 0x26e304391a80008, 0x132f54ef361cbe81200a, 0x26e30439182008, 0x270801d528300a, 0x4b59568c30d831011,
0x257d82018, 0x4295d049d528301d, 0x4bd26c538301f, 0x26e30430d82011, 0x132d655b361fe82021, 0x3e24ee4a33bd98dce91025, 0x253d4ee4a33ea98da91025, 0x253d4eec633aca98da5025,
0x26e3043582008, 0x269043582008, 0x833eeab2ba1aea6ec65c011, 0x27b537568c173831021, 0xdc87025, 0x65200026, 0x17021013187027, 0x32d94a9bab46b3d701028,
0x27026e3047382027, 0x1026e3047382011, 0x12d654fb5add82021, 0x2f7295d00c9d87027, 0x26e304682011, 0x26904682008, 0x4cb55526c30d82011, 0x4b591f8c30d82007,
0x425ac9361ccd82027, 0x754bd00aa9d87028, 0x54bd5b0d805029, 0x54b595fdbb6ebe98202a, 0x96b230430d82007, 0x2155285567d74a13ed82011, 0x1535543e2bcaaed82027, 0x46aaaaaea6c3a082028,
0x2f708d35b2a83c02a, 0x495591821aed82011, 0x92ab230430d82011, 0x2e2aaaa84caaed82028, 0x173192fb075654df47c02f, 0xb8aaaabea5eacacac83031, 0x8f5591821aed8202f, 0x15591821aed8202f,
0x2ab230430d82011, 0x150c1430d8202f, 0x124032d82031, 0xeca6555476a950cea87032, 0x17d065555e5411c9baec8303a, 0x3aaa2aa842950cea87041, 0xbeaa565555f411c9baec8303a, 0x2b230430d82007,
0x2eb041d82011, 0x2b0430d82007, 0x83506f31d82032, 0x132e54766db947c03a, 0x11fdca84cb7775731982044, 0x996aaa32f5d5cdf4c6c045, 0x99eb041d82021, 0x3e96bec154947c045,
0x152d546a5eabfac8304e, 0x1b2e54265bbbac8cc6c053, 0x9eb041d82021, 0x175d5396800c032, 0x40ae84d59968304e, 0x103e84335691053, 0x17555551e55d4de5a76f61c04e, 0x1582f2d8204e,
0x102750421d82053, 0x1d155554760eae98c7c055, 0xdc8d4b5556c8305a, 0x10275041d82053, 0x1d7daaa830bae98c7c05c, 0x11ed96caaae86d503705d, 0x102b0421d8205f, 0x7e40ef823ed82069,
0x9c0ac1f4ed82069, 0x4b61ea12a83c06b, 0x2a596aacaea6d5208206c, 0x40ac1f4ed82069, 0x2b20aaa843b30edd81206d, 0x102b041d82053, 0x17055554f60ebedd8205f, 0x5deeaaabeb670babc8c7c05c,
0x3275041d8205c, 0x2e0aaaaa87edd8205f, 0x32b0421d8205d, 0x819df041d82055, 0x19583e2d82055, 0x32b041d82055, 0xbe832aaaa722fac9a8e49705c, 0x5f55b2aaaba11fac9dec8305d,
0x1583e2d8205c, 0x2990aacacfdaa870c8205d, 0xec85565555e54725dcdc7069, 0x5e452cac8306c, 0x2b041d82007, 0x9cb5924195505011, 0xa4f5509955382021, 0x4f55187955382021,
0x2a5aaafa9cba280b04e, 0x8b0a4aa104dd83053, 0x872aabeb2bedde82055, 0x1551a9cc66e0705c, 0x292aaaaafa9cb2a128305c, 0x10e5557d4e51dde82055, 0x265ef8bd528305c, 0xc9b96eab20c084c06e,
0x836aabebb0e9746c070, 0x1370c8dd55549b69746c06e, 0x4b59f50468204e, 0x21caaa85251dde82055, 0x260daaa8525dd5283070, 0xd96b2304682055, 0x96b230468204e, 0x9f230468204e,
0x290555557d497dd982055, 0x255155557d495add982055, 0x1155557d493aadd982055, 0xca4a1d6a8c083ab06e, 0xa806b500e682070, 0x1055556a8e404073, 0x20e15525557d75b2e1298207c, 0x202faaaa4caf850747b070,
0x326acfa83325982098, 0x80becaabbe57c592747b0cd, 0x57749555f18e49000d2, 0x64d59f50641982098, 0x23081650e8, 0x14aacaaaf8c724d982102, 0x809e54aae01747b108, 0x8559f50641982098,
0x17955d402e82119, 0xaa4a5555f18e40411c, 0x4d59f5064198207c, 0x159f50641982055, 0xabb866ed43e401b07c, 0x86e54003098, 0x86daef3213064282102, 0x86eab213064282102,
0x1b772edf6555dfa3c500120, 0x56af579508724e82120, 0x1bd2c1040f2682128, 0x80b49e3b90012a, 0x1085a815098359d00b12b, 0x206bb2aa2aaa84c19f585b12c, 0x6c036aabb555083795538212e, 0x1f54932a1185e300132]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked73 : checkPacket oracle packet73 state73.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state74 : {s : Snap // s = advance oracle packet73 state73.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet74 : List Nat := [
0x9ab230641982102, 0x4bb7529421072b6a03134, 0xdbf95416a0e82139, 0xdbab86bb3213065408213c, 0x2ab230641982146, 0x2b548527dcaa94d6514b, 0x5e95700afaadd98214d, 0x230ab23064198214b,
0x20eb23064198214b, 0x85dc3755509671d98214d, 0x9dc37555087320d982151, 0x2b230641982055, 0x102b2a015505102, 0x87dd4720724ca8207c, 0x11572a055505146, 0x54555550724ca8214b,
0xdbdcb8babeaee59b55d085134, 0x4325cc8dd7362b82134, 0x2ab23064282134, 0x153abb402e8213c, 0x11cabd5e57c59b7e8214b, 0x2b504c02e82151, 0x472a1bca839b7e8214b, 0x7c61cafa8e95505155,
0x432a1baaafa82e76aa700159, 0xf8cb5345550515a, 0x32a0caaa85ae35551c8415c, 0xc9ab2306428212c, 0x15a956c02e82159, 0xc94a5555f15cc603162, 0x1fb5757aaaf8ae7ea0311c, 0x9ab2306428211c,
0x3fa4cafa8e155550512c, 0x17a55c02ac82155, 0x17a954d402e82166, 0x5ea5570b4aade8216b, 0x21d25557d4173f538e516e, 0x21d51555460b9fafc8e516e, 0x2b23064282055, 0x11bd65400111c,
0x2ae5ed972aa083134, 0x1b0daba7d547af95551d83162, 0x8009550d50f678416e, 0x1592ab230468216e, 0x29b7aaaa83bd5d83173, 0x92ab230468216e, 0x202b500166173, 0x56aedb5016de82176,
0x2069555daaaaa4f6e08a3b178, 0x40d75555576aaaa3cdbf8f523b17d, 0x64d59182f698217d, 0x55eaeaaaa3cdbe97526182, 0x415dcaa9cb64083ab184, 0xc9ab2304598217d, 0x200020647ab191, 0x46aee93be3001197,
0x43e55d615060647d198, 0x11abba4aaaf96bab0019a, 0x21f2aedf5060647d19b, 0x11a1d25557d475d5555b0019a, 0xc9ab230468215c, 0x206955155556c5bd53d80b178, 0x3601b555daaaae8995538212e, 0xa491aa927400117d,
0x9ab2304598212e, 0x1164c6fe555569c083d134, 0x9ab230468212e, 0x8ddc5555502ade8215c, 0x643af852fa0516e, 0x32e2aaaa8c57d5555283178, 0x52e2aaaa8c574add982178, 0x10001f66be550aaa8c754fe8217d,
0x206ab230468215c, 0x4585dc559506b907178, 0x45cbcbc832a0ec2700182, 0x2ab230468215c, 0x17a955c140e8216b, 0x10eaa85565555f4754a9cd982069, 0x15dd25557c772a683d178, 0x1282b23045982069,
0x1282b2304682069, 0x2d065557c559eda0d178, 0x8754ceb2aaafa0d87e6da0d178, 0x10bbbb5d55460deafcd83178, 0x10eb8d5dd557d41bd551c8412c, 0x10ab2304682069, 0x82b230468212c, 0x26e5f795197a12982178,
0x2b2304682055, 0x2b577ea8a3f45d069, 0x10695284dd4996aedd8312c, 0x32a29baa8b2ef1e8212c, 0x2a509ba932d5d28312e, 0x2a29baa8b2f24e82134, 0x65453755165c0e8212c, 0x5453755165c0e8212c,
0xe8a6dd98212e, 0x878ab21f45d134, 0x21f40ca942bfa2e8215c, 0x2e5caa84b2ef1d98215c, 0x5cb3755165c0d98215c, 0x3b2d3755165c0e82168, 0x32d3755165c0e82168, 0x4b3755165c0d98215c,
0x5e5d0923f45d178, 0x150e9757542dd2acbc6180, 0x453755165c0e8212c, 0x21abaa8b2d5d283168, 0x230d51e0864d178, 0x541d55165c0ca82180, 0x3ae0bba8f47a15550a5182, 0x3230468204e,
0x2ab04682055, 0x2b04682007, 0x265eaa54676c83008, 0x269abab4676c83008, 0x20c1263cb8004e, 0x1281ba3cb8004e, 0x2a1ceac8566c1d8204f, 0x2518c241cb80055,
0x2a59dab6e41d82180, 0x541bd549c1c83182, 0x11a4299001197, 0x2ee3041d82008, 0x9872760ce28304f, 0x2659d8d3270ec83198, 0x4cb95685a128319a, 0x4cbd1823ed82198,
0x997a3041d82198, 0x439d1a641d8204e, 0x439d1823ed8204e, 0x541b3b1a641c83180, 0x469d506544d8219d, 0x541b375685c1d821a1, 0x4bd1823ed8204e, 0x97a3041d8204e,
0x150c141d8202f, 0x21525666fced61d82180, 0x4aae1caaa76c1d82180, 0x8000000db0aa8a150aedaeee9526198, 0x100000003aa8b235db39b7dd8205a, 0x852496ec5198, 0x64b3a15d69d5a001a6, 0x94dd19ce41d8205a,
0x87294b2a953aee836d71a7, 0x4a6e8d323ed8205a, 0x26e8d323ed8205a, 0x205da12831a8, 0x13861270ecb801a9, 0xa9ae08e7451ab, 0x2a4cab755c1d821ab, 0xa8507aa1d8202a,
0x4dd1823ed8205a, 0x9ba3041d8205a, 0x1705565553b725d821b2, 0x8b55d19ce41d82045, 0x155d19ce41d82045, 0x19d19ce41d82045, 0x19d1a641d82045, 0x115d655ba7325da80055,
0x20000003e4a52caaa40dd70fb, 0x177bacaaa74e41d82055, 0x1154141d821a6, 0x1d1a641d82045, 0x23ccaa5755c1c831b5, 0x172ddce2831ba, 0x5c1995255c1d821b5, 0x92a296ec51be,
0xa92ae0eec51bf, 0x3a3041d82008, 0x23041d82008, 0x10e7552a378ecd65045, 0x40847aeece8204e, 0x1b4954072e8205a, 0x461ceaa54606cd65045, 0x1771a6459821b5,
0x8b2760cea08304f, 0x265eb4dd52831ba, 0xec95432ad3bbf3f1ea801c0, 0x55c1ac75556831c2, 0x15d52565553b7271d9821c3, 0x204aeaaa9e85f553b6f185b14e, 0x10ee5553b7271d9821c3, 0xaea92b2aa9db7dcd9821c2,
0x10ee5553b6f1d9821c2, 0x20000003e4a52caaa740d70fb, 0xaeca9bd65553a51dde821c3, 0x4d375514e40d982184, 0x2a5caaa76c0d982029, 0x12ba66655bb6f1d9a800ec, 0x643abed214851c0, 0x14ae4021cb,
0x19729655527633adae821cc, 0x23705565553a4afd9821d1, 0x11e65553b6f1d9820ec, 0x23c9baaa76c0d9820ec, 0x251407555801d1, 0x21dd24a479276c51d2, 0x2371565553b7271e821cc, 0x17971755f6bfb2821d2,
0x2371565553b6f1e821cc, 0xbbee5553b6f1e821d4, 0x945b274ba2b801d5, 0x46e2acaaa74a32d9820fb, 0x1375514e40d982029, 0x1f1aae9b95010aa85e60ec, 0x2a909baaa85606cd4a60ec, 0x5fcaa1954a8febfabe4d0fb,
0x1d1a6459820ec, 0x9aee3046a8000f, 0x41ab49d90516e, 0x25b7aeadf92a05184, 0x21e5f56fce355c81b1b5, 0xddd861b0ea051cb, 0x1f0dea1051d4, 0x4dd1a64682184,
0x1d1a646820ec, 0x2b574baeb7543e82184, 0xb87a1aa02451da, 0x10dd75baaef1d982132, 0x326e8ecef69821db, 0x92b7a59821dc, 0x20002aa49c51e7, 0x26e8ecef69821db]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked74 : checkPacket oracle packet74 state74.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state75 : {s : Snap // s = advance oracle packet74 state74.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet75 : List Nat := [
0x4dd1d9c59821db, 0x260de8dc73add9821ea, 0x43b5a96dc24a8c5001eb, 0x20250f493def9461ec, 0x45574baea42a3bdf001f3, 0x20b52746e7ea318ecc5ab1f6, 0xabef46e7ea31afd9821f6, 0x9ba304598204f,
0x4d771d9c68200f, 0x4155acab755c0ca8207c, 0x155acab755c0ca8207c, 0x205ea1051db, 0x24acab755c0ca821ea, 0x326cab755c0ca8214e, 0xac6a820e27c51f6, 0x4dd1d9c68200f,
0x98749aa105123, 0x10275bbd556a4e2ca821fe, 0x21dad6fe403e82204, 0x22aaea4fd5c0ca821fe, 0x24aea4fd5c0ca821fe, 0x22cea4fd5c0ca821f6, 0x83ecaa9b5f57f63591c94219b, 0x9ba30468200f,
0x4b771d9c5982045, 0x1531a5655baa30d9cd98204e, 0x4bd1d9c5982045, 0x2fe550e92a71fd98204e, 0x252975baaeb61d98204f, 0x325a9db9f41e6191, 0x252975baafe1d98204f, 0x65c553b685c0d98219b,
0x5c553b685c0d98219b, 0x210a5de55cfaaef1d831e8, 0x197275baae06cd6504f, 0x1d1d9c5982045, 0x152f46e7e75de8204f, 0x325aeafc1e61e8, 0x17157527ea33fd9821fe, 0xceb774951dea4d65204,
0x3a3045982045, 0x152f476ddd550509a, 0x2e2aeb755c0ca8207c, 0x1d1d9c68209a, 0x152f46e7ea6de8204f, 0xbbbd7527eadd51a82121, 0x3a30468200f, 0x2285643aaa9559505045,
0x2304682008, 0x104682007, 0x265eb4e3ec982008, 0x4c1bd58641d8200f, 0x265ac9361aec98204f, 0x112f2d0a128309a, 0x265ac9363ec98204f, 0x4cb59061aec9820ec,
0x536e518060c6, 0x4cb59063ec98204f, 0x4cbd063ec982008, 0x997a0c1c982008, 0x2a2aac94a0eaec98200f, 0x43baaaa9674a4c8301f, 0x45bbd9f755528610c946c04f, 0x14a940d70ec,
0x26ac92723ec98200f, 0x26e92723ec98200f, 0x26e9363ec98200f, 0x95455d28c359505180, 0x4a694a9680ad719a, 0x4aafb596dedbeec6c19a, 0x6ed6652a90c211c984204f, 0x94d5909f4211c98202a,
0xac9ed6421d8f6ec0ec04f, 0x94d5909f411c98202a, 0x4d59063ec98202a, 0x4dd063ec98200f, 0x9ba0c1c982008, 0x195cbbb76c30c98200f, 0x8e50a40ec98202a, 0x1d7aacfef82128304f,
0x21cac9361aec98206d, 0x25ac9361aec98206d, 0x25ac9363ec98206d, 0x175493270d76745172, 0x10e75bb61aec98200f, 0x21ce9361aec98200f, 0x12f5bb61aec982172, 0x25e9361aec98200f,
0x150e74b3a569dc83172, 0x2a1c9d94a569dc83172, 0x12f5bb63ec982172, 0x25e9363ec98200f, 0x8cbd2cd80606d, 0x22e861283172, 0x75cf59505182, 0x4bd063ec98200f,
0x97a0c1c98200f, 0x2e2aac94a0eaec982028, 0x5565bb63ec98201f, 0x575bb63ec98201f, 0x75bb63ec98201f, 0x2e2aac95fc10ec982028, 0xae9363ec982028, 0xe9363ec98201f,
0x1715564b361aee87028, 0x96a6ea51861283055, 0x171574a3d3aeec83028, 0x174c855405c8205f, 0x234aacac96542aca9b98219a, 0xcbbbaa956564a2ecf5cd651a1, 0xeb4e3ec98219a, 0x1d063ec98201f,
0x5c55d0d39504028, 0x2aa5d04a52646d19a, 0x75542ab2b2d54aee9da9c82041, 0x19d79075aa3057ce5c71a1, 0x1d790565aa317ce5c7041, 0x3a0c1c982008, 0x4cbd280add98200f, 0x175075bb60756501f,
0x54b253dacf8e5041, 0x21d00605c, 0x1b0e54dca505656eda505d, 0x190d64b3a6add98219a, 0x10000001554ecaabb94a06ecd651a1, 0x11b80b50b9651a6, 0x25eb76c598201f, 0x16aa4570041a1,
0x106b201f45d1a7, 0x1b0e74afe6add98205d, 0x2d085651a9, 0x82fe2aafb851ab, 0x439d26c598205d, 0xca6d642a5b3ea95a51b2, 0x4bd26c598201f, 0x97a0c598201f,
0x17b51555b776753d83055, 0x12575bb6f698205d, 0x24aeb76c5982055, 0x101ccb87d65a77b4d60ab05d, 0x101cc9fd65a77b4ec20ab05d, 0x1075995530f5a7027fd3ab0b1, 0x193565bb6f698205d, 0x326acb76c598205d,
0x26a536f1e820cd, 0x415557fce715a2b132, 0x40caaa52eb4e04fe3b1a1, 0x26acb76c598205d, 0x19375bb6f69820b1, 0x1375bb6f69820b1, 0x137524e40d982029, 0x26eb76c5982055,
0x2e2aac9676d670005d, 0xaeb76c5982029, 0x191e92a8581000b1, 0x469dc9d6e8025132, 0xeb76c5982029, 0x26acb4e2cd65055, 0x82aaa9ad6e4083ab19b, 0x546ef84ea7001a1,
0x4d5969c5982055, 0x4dd69c5982055, 0x5c555928f5670006e, 0x15969c5982055, 0x1d69c5982029, 0x4955926c5982055, 0x24a87f724e8219b, 0x4d5926c5982055,
0x4dd26c5982055, 0x155926c598204f, 0x15926c598204f, 0x1d26c5982015, 0x4ddf164198204f, 0x9ba0e4198204f, 0x841a549592e80e6055, 0x9ba0c598204f,
0x2770dd642aeeb3aadd9820cd, 0x3a0e419820cd, 0x8429595550ae81250d2, 0x3a0c5982008, 0x3e37a9d94df4295186015, 0x25e964e35551c84015, 0x2f555b97900301f, 0x4d5969e4282029,
0x20aaaa555500104f, 0x4d5969c682029, 0x5c55592c9d670005d, 0x15969c682029, 0x495d69c68205d, 0x326eff9c68206e, 0x26eff9c68205d, 0x4dd69c68205d,
0x15d69c68206e, 0x1d69c682015, 0x4d52b3c84029, 0x9ba0c68205d, 0x150e9900106e, 0x3a0c682008, 0x4f3726c1d82015, 0x264dab4e76c83029,
0x98769c1d82029, 0x4ef2d900305d, 0x8969c1d82029, 0x9e6e0c1d82015, 0x4f969c1d82073, 0x8769c1d82073, 0x5b2d5500307c, 0x169c1d82029,
0x36b182a083073, 0x4f926c1d82087, 0x1b5b41d82095, 0x9f20c1d82015, 0x10e0c1d82015, 0xda5573ea083087, 0x44e9de556655f633862c0b1, 0x93320c1d820b1,
0x117320c1d82029, 0x3320c1d82029, 0x860a0ed2602f, 0x20c1d82015, 0x932e578100029, 0x27aa854ff50706b, 0x293065d4aa63ea9bfba83036, 0x99f20c5982036]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked75 : checkPacket oracle packet75 state75.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state76 : {s : Snap // s = advance oracle packet75 state75.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet76 : List Nat := [
0x84f550a8d55050b1, 0x4f93b45982053, 0x9f20c5982036, 0x9f20c682029, 0x93320e41982036, 0x2a29bc94c7dd52982053, 0x93320c5982036, 0x2bad50cabbee5406053,
0x3320e41982030, 0x2e29bb4c7dd52982053, 0x3320c5982030, 0x1498f3aa5797be43b036, 0x10320e41982036, 0x81a40c85cb360d26053, 0x10320c5982036, 0x1255d542af9f59483053,
0x320c5982030, 0x320c682029, 0x20c682008, 0x5b725d82015, 0x4cb53b8150ed82029, 0x4d532cb41d82030, 0x1b74ea94c7361aed82036, 0x43209646ce87053,
0x1532cb41d82030, 0x2679543b6ed8a0072, 0xbfaa9415907078, 0x1536b41d82015, 0x9aa651430d82030, 0x15329c055c5d034, 0x4d5328a3ed82034, 0x9aa65141d82030,
0x15328a1aed82034, 0x55eeb2bb2d57f99db54a8e49700e, 0x15328a3ed8200e, 0x2a65141d8200e, 0x272802d030, 0x54fd55545d09bad82034, 0x2a6241d8200e, 0x1527c1d82015,
0x4b538a3ed82034, 0x1538a3ed82034, 0x25cea984a2fd82036, 0x2a7141d82034, 0x4b52463ed82036, 0x4b5163ed82036, 0x21715542aaaf3ae9566053, 0x15163ed82036,
0x20f24e2aac7053, 0x80001c1972555506082063, 0x2a2c1d8200e, 0x4055529aee4282034, 0x10000055db39203036, 0x4b5298e6e4282034, 0x1b2d4b332a0aaaadd83053, 0x12d4a6faaa4aadd982053,
0x4b528566c682063, 0x2a6514682034, 0x9fc75907053, 0x2a624682034, 0x8f05550ce8d406063, 0x8d015554e921283072, 0x2a714682087, 0x402ea4162801d09a,
0xd805291c29552e80650b1, 0x17bd45ccfbd650cd, 0x263800242d0d2, 0x46a8b93bd650cd, 0x8d517277820cd, 0x149c0619283120, 0x44ba4a71aaaa96c6121, 0x1516f7820cd,
0x234255eca74eac2d121, 0x2a2c68200e, 0x11ad0ed42a1ccbcaad65034, 0x2600022ac2d050, 0xb9612ac8208e0063, 0x5a6a85433caad65034, 0x1d524176d94a2aae96c3a0072, 0xb4d50a86795582034,
0x84abd946a905ca0d087, 0x46b43b535b92756555eec26072, 0x13b8e59d6eae96c2609a, 0xb4d50a867d582034, 0x4d50a867d582034, 0x46a9cf68037760072, 0x4b27fbc64d09a, 0x200000246a9cf57b9d38e5a6e5b3d072,
0x100752857d4d000b1, 0x10950a86795582072, 0x10950a867d582072, 0x150a867d582034, 0x277165fd55e75350c66047, 0x16872e542aba6fb9466064, 0x9aa150ce38202f, 0x10000002c692996a8342d047,
0x168b3d42aa18d4f6d564c26064, 0x36f19ea59005072, 0x2a150ce382015, 0x2a11ce382015, 0x27a00402f, 0x4a482018, 0x2a1c682015, 0x22c68200e,
0x250c682015, 0x21a1c682034, 0x2f26ef7c2751ca6047, 0x21c682015, 0x4682007, 0x128e46008, 0x32aa94e876f3656caac96c600e, 0x2a395ae3a9cdaeab65564b63b3d00e,
0x252b423b738550566015, 0x2d354fd542caac5d00e, 0xa8e5094a826594a0d015, 0x2d354fd542eac5d00e, 0x169aabaabaa2aaab87d018, 0x5a6a855422eac5d018, 0x8d05592e8147026, 0x2d70d55754271cabce82034,
0x5a6a85542caac5d034, 0x5a6a85542eac5d00e, 0x11212a9d001018, 0xa8e559ed00a0d034, 0x2b3d4e6d431eac5d047, 0x565aaaeaae9ce03063, 0x84a85542ec8c5d064, 0x159ea19d275dfc5d034,
0x84a85542eac5d00e, 0x877bb6d42abaad9094e41d034, 0x225ee2d57546295c2d047, 0x1354fd542eac5d064, 0x8edc008764e41d072, 0x74f730972482782087, 0x1165a65433aa2eae41d087, 0x81d96ba652baad9094e41d022,
0x20c1252807072, 0x54fd542eac5d064, 0xbdc2b94928c5d095, 0x4126a85542eae41d09a, 0x2f76da8557546319641d034, 0x17bb6d55dd574e31e41d047, 0x26a85542eae41d047, 0x26a85542eac5d047,
0x542aba4ec8c5d095, 0x542aba4eac5d04c, 0xa85542eac5d00e, 0x1083aaa150a0a982047, 0x4d50aa85d582047, 0x10950aa85d58204c, 0xa855749d582063, 0x150aa85d58200e,
0x1264233807047, 0x20860ca4190304c, 0x85d615fd004063, 0x105554ca9c504064, 0x4d50c85d582047, 0x86955518d463d58204c, 0x4750c85d9182064, 0x7552285d07072,
0x150c85d58200e, 0x826e91a50982047, 0x85d615d2e80304c, 0x5c750a9f925182064, 0x4d50a849d9182064, 0x823a94c3ecfa82087, 0x5c750a89d9182047, 0x4d50a89d9182047,
0x5c3550a849d582064, 0x8419550a9e9631982095, 0x5c3550a89d582064, 0x5c959d5082b28209a, 0x2eaa1750cf55e3c820b1, 0x419550a89d582095, 0x4af2750cf55e549820bf, 0x1051c9dd642a7a5bbbfb820cd,
0x47aeb22aeaa5a5901116, 0x49550a89d582064, 0x5c755d2ac803095, 0x2e3aaea4dda328209a, 0x10ecce9fc86cbe842c0cd, 0x4d50a849d5820cd, 0x4d50a89d582047, 0x2e3a9f8dd582064,
0x5c7508dd918209a, 0x5c3550949d582063, 0x5c35508dd582063, 0x5c7508dd582063, 0x26a9f8dd582064, 0x49550949d582064, 0x495508dd582064, 0x4d508dd582047,
0x2aa650c207063, 0xf9eaa343082064, 0x1550949d582095, 0x1d02c2a50309a, 0x2e74aa852d3eac10cb, 0x190d555f7a157860cb, 0x360aaa82aecdc820cd, 0x4b55524f08611a,
0x9a8350a5a5304120, 0x15508dd582095, 0x1508dd58200e, 0xcf8d5907047, 0x24c86749d582095, 0x1047a9742a5030cb, 0x42eb0aeaa9545860cd, 0x4990c85d582095,
0x66642a4ec8c7712c, 0x5c390949d58212c, 0x92675865182141, 0x5c3908dd918214b, 0x2499c6ebfb8214d, 0x4933adea38214e, 0x55c3908dd58215b, 0x4193b099cd6a38215c,
0x5dc333a987d728215d, 0x5c3908dd58212c, 0xb92671a5182141, 0x5ea0bc3d50a9acb8314b, 0x20000000173bba3e45d15b, 0x1950a8665743bbea6862b15d, 0xa85421595595ddf5076562b15b, 0xbcb5655643be31bbc8215b]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked76 : checkPacket oracle packet76 state76.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state77 : {s : Snap // s = advance oracle packet76 state76.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet77 : List Nat := [
0x1950a86656543bbea68615d, 0xa854332b2babbbea6c8215d, 0x36ef7595d5ddf55bec8215d, 0x49908dd582095, 0x8108dd582095, 0x43908dd91820bf, 0x10ac3d58212c, 0xc854dd77fc1ce8214b,
0x43908dd5820bf, 0x972a142a50314d, 0x190c85d58215d, 0x190949d58216b, 0x101908dd582171, 0x135d754ce7aec82175, 0x320d4001176, 0x190a89d5820bf,
0x1908dd5820bf, 0x108dd58200e, 0x56e3bf81d573a83047, 0x549553f0ee382095, 0x49553f0ee382047, 0x56e3aa8dd56a83095, 0x4eb37b72a0b566ecedc27709d, 0x37ab36755556b566f7cc2770bf,
0xa92aa10ee3820bf, 0x940f9592e850c2, 0x5c9529415fa98210f, 0x92aa10ee382047, 0x549553f1a382095, 0x49553f1a382095, 0x549550ce9251820bf, 0x2afb5508d2eb8209d,
0x5495508d2eb8209d, 0xa92aa190a0b820c2, 0xa92aa11a0a98212c, 0xa92aa11a0b8209d, 0x549550ce92382026, 0x5655ba083d55952feeb0bf, 0x2759055541156ece64770c2, 0x152775fc55b0ab9820bf,
0xa92aa1292382026, 0xa92aa190a51820c2, 0xa92aa190a3820c2, 0xa92aa11a5098212c, 0x21b7f95ab605643d15d, 0xa92aa11a518212c, 0x2341554df5077c2d15d, 0x2a000d6c081ab16b,
0x3291554a95b5077c2ab15d, 0x2915542a95b50765c2ab15d, 0x365b555d53db6fceb98215d, 0xa92aa11a298209d, 0xa92aa11a382026, 0x6ddab2a5282698209d, 0x333aa959555d5500a50c2, 0x9552b2aabb37211abc9e50c2,
0x92aa190a38209d, 0x5c9555d28b2820c2, 0x9255706a298210f, 0x4cf53acb8312c, 0x92aa11a382026, 0x2ff2ce81c2c047, 0x12a9aa190a0a982095, 0x2a57fa9cbc857c8209d,
0x94a4da85ce43b0c2, 0x12a9aa190a2982034, 0x12a9aa11a2982034, 0x10a3241f46095, 0x20231402c609d, 0x2a6a84aa7c856460c2, 0xa9aa11a382034, 0x45f54e942a5030c2,
0x2beef9750ce8b28210f, 0x212af6aba534eb94a0d116, 0x297fadbce9c62982022, 0x9dfebab3a7f514e46116, 0x420d7555564fea35082121, 0x549d0aa564e2e8c0d14a, 0x290e85756564e296c0d14a, 0x52ff50ce9c62982022,
0x52ff50ce922982022, 0x176aea542dddc82047, 0x84a9574a62b9c65015, 0xa52ababaaaba715fe46510f, 0x57dc17750ce839198210f, 0xa4d50ce9c62982116, 0xa4d50ce922982022, 0x2370c16518210f,
0x46ef972c85bb0982116, 0x100000001c6e6a956c39b3b82121, 0x80000000904695018614a, 0x15f769aaba97c39b2b98215d, 0x8300f15af716b, 0xa95fea190a298215d, 0x100011742f7171, 0x11212ae485200177,
0xebbb4d55d4a3a95676643b17b, 0x1b396543002180, 0x52ff50c86314e4617b, 0xebbb4d56f67d5e3c82182, 0xa5fea190c6298217b, 0x8e5d9154001182, 0x40cb2b210aa9b861496565182, 0x2137d09aaba86d496560ab182,
0x52ff50c8514e46116, 0x8dd526aa04d4c8213a, 0xa5fea190a2982116, 0x46e6a956cbb3b82121, 0x8234a8f28614a, 0x152bb6d42f78f664615d, 0x2a571d42f78f664615d, 0x1529aa190a298215d,
0xa4a162eb8317b, 0x21b254beb0dcaa46182, 0x2a5d4aa8003076, 0x10ea55755df4e1497ca519b, 0x1dd77d55d52adebefddcdca51a1, 0xa43b50c8514e46182, 0x10bbbe54ab6b0db5651a1, 0xa4d50c8514e46182,
0x1d1557554326d5075f4250fd, 0x105e4e800451a1, 0x4a15aa4a8692c8311a9, 0xebb8276bb2aae5dacec505f, 0x149aa190a2982022, 0x149aa11a2982022, 0x9aa190a298205f, 0x9aa11a2982022,
0x149aa1550a0b8205f, 0x2ff50aa857c820fd, 0x95df42a60c10fcc82116, 0x13be8575433a9909e5ca5121, 0x21b254beb99938615d, 0x149aa1550a382047, 0x11b9aa130539a8205f, 0x14ac6a190a3820fd,
0x1529aa190a382121, 0xa4d50ce92518205f, 0xa4d50ce9238205f, 0x149aa190a382047, 0x12b9a51a1a8205f, 0x8005aebb9baa840792820fd, 0x9aa11a382022, 0x257ebdbaa8f682026,
0x21502190a2982034, 0x2d06dede77470e82047, 0x56eb0aeaa95458604c, 0x406520ca4178405f, 0x215021550a382095, 0x4b0bc9d81e820cd, 0x15bcfb2b325ecaa820fd, 0x52a5bdbce834a82121,
0x21502190a382034, 0x1381b7550a1a8204c, 0x1502190a382034, 0x10d9ddd1d664ed2d04c, 0xa5408556f5d98204c, 0x8000126e1d1adc843a3b5b28605f, 0x204165495f48546d7095, 0x190a810a895d98204c,
0x2000058080010f6, 0x471553aa2d200121, 0xc854085ef6c982121, 0x64b20caa43e9e5140, 0x8000126e1d1adc843aa95b2b8305f, 0x40c9553b2a13d5754aa95dda7215d, 0x3215021512298204c, 0x215021512298204c,
0x2150211a298204c, 0x2399f4137524b083d05f, 0x4d0abc6159023820bf, 0x10aad461512382121, 0x11ccea953b375309cb0ac8215d, 0xaee42b20ee97472aa8216b, 0x5eb18554aa5e852aa820f0, 0x10abc615123820bf,
0x2150215123820bf, 0x404e2ca5a5842ed70f0, 0x202734ced3b0f864b70f0, 0x11642b20ee965474a820f4, 0x6da6757d9ba8cea9f2aa82121, 0x321524dd75fe4b4a820f4, 0x2150211a38204c, 0x1502151238205f,
0x10151a926eba59d0f864a770be, 0x150211a382034, 0x250275386a08304c, 0x94a590aa9de298205f, 0x1294b21550a298205f, 0xc94990a895d982095, 0xa52b480720be, 0x1032d6aca92be6860bf,
0x1929321512298205f, 0x129321512298204c, 0x2a71aa08305f, 0x128170ac357583095, 0x8109b5e2982095, 0x10213162982095, 0x10211a298204c, 0x4ee49babbaa9547682026,
0x239ad42af66ea7e672f556562b095, 0x400001c5823b545aa820be, 0xbbecdd754ce5eea82095, 0x9321512382026, 0x16926f6f32a2e76c5095, 0x5e032d4bf8309c22b0b1, 0x2e49bae9acc990a82095, 0x249babb9b95474a82047,
0x4a79bace941bd5000b1, 0x2e49bae9964f820be, 0x932190a382047, 0x134b20a4b2a3eea820b1, 0xb926ebaff2a3caea820b1, 0x93211a382026, 0x1021512382047, 0x811aadda1a82014,
0x27033609600095, 0x2902190a70820b1, 0x2902190a382047, 0x4a1d675499bd020b1, 0x102190a382047, 0x10211a382022, 0x265aa9cbc8d495982026, 0x1bf33d2a6cdb526034]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked77 : checkPacket oracle packet77 state77.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state78 : {s : Snap // s = advance oracle packet77 state77.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet78 : List Nat := [
0x2003307526047, 0x2054ed5549d5e8204c, 0x4c2f69aaa12830b1, 0x4a6aa9daaa855d9820be, 0x546aaa9faa8f1d820bf, 0xe80debd820c5, 0x5a04a954f08e4d26050, 0x94d553b5550a2982050,
0x52615aa8dcd9b5830be, 0x400000051ad54ed4dc2aecc5d0be, 0x21a5f640aeacc8ee382071, 0x4a6aa9dac9de2982050, 0x9cd553b5550a2982071, 0x4e37a864f718cd260bf, 0x26aa9fc8d5e2982026, 0x26aa9fad5e2982026,
0x4d555d550a7082029, 0x129972a504aea00050, 0x26aaaeaa855d982071, 0x4d555d551862982029, 0x4d550c8d5e2982050, 0x13972aa05e00071, 0xaaaaca893f982064, 0x7415555953862982006,
0x27aab43eac5064, 0x4d550ad5e2982006, 0x4d90ad5e2982006, 0x205433aaf714e46026, 0x5267aa74553c603a, 0x23081aa128303c, 0x4b75b7551862982050, 0x25ba9daaa9ee382075,
0x99ea12a12830be, 0x4b753b5550a2982075, 0x49b5916f6000bf, 0x850ad5e2982006, 0x4d550bde2982075, 0x8150bde2982073, 0x269bcccce82382075, 0x850bde2982006,
0x26aa9cbc8d5e382073, 0x12e4ed647398747b0be, 0x26aa9fc8d5e382073, 0x4d550c8d5e382073, 0x4d550ad5e382064, 0x5612ca5a2f47b073, 0x4d550bde382064, 0x40adbad5e3820cd,
0x130ddd5dd5e1b5b70509d, 0x40aeabde38209d, 0x8150bde382064, 0x850ad5e38209d, 0x850bde382006, 0x40a9fc9ee382026, 0x4d5539790a382064, 0x4d553f550a382034,
0x9aaa155186382029, 0x4cf5d152a105034, 0x4d553f90a38204c, 0x1534e1682064, 0x9aaa19186382029, 0x4b553f728482073, 0x9aaa1586382029, 0x265aaa92d578609d,
0x9aaa11a382029, 0x102a19186298204c, 0x1325d4e7d2955e8203a, 0x8153f90a1a82026, 0x102a190a2982034, 0x102a190a382026, 0x4ddfdd6d1e42c034, 0x102a11a382026,
0x4d93f90a382029, 0x9b2190a382029, 0x64a00003a, 0xa9e05ea0504c, 0x9b211a382029, 0x10a11a382006, 0xaa9fc9ee382026, 0xaa9cbbde382029,
0x8d2aa528293282050, 0x82aa9faa9b21382075, 0x1550ce82aa1298209d, 0x2d2e776454de820be, 0xaa9daaa850de82075, 0xaa9dac850ed820c2, 0xaa9fc9de1382075, 0xaaeacea4238209d,
0x554ed5542fee8209d, 0x557566549f4820be, 0xa54b5509b81eac820c2, 0x554fe4ef5e820be, 0xaa9fc9de382029, 0xa96aaa505e00075, 0x1553971a13820be, 0x2aa190a13820be,
0x107553970476820cd, 0x2aa190a382026, 0x4b553f70682029, 0x11a55765fc19b7382063, 0x195771961382073, 0x11a55765fc9b7382063, 0x1550bde1382044, 0x1550bde382044,
0x8b95d05a1382063, 0x2aa11a382026, 0x2101a1682029, 0x7450ea741ec81d044, 0xa9ea55d53dcd5745d044, 0xa9ea155d53dce7646044, 0xadbaae921382044, 0x2a76b3b63595e82063,
0x272e54c6ba7f55728609d, 0x10b4a8152bac820be, 0x2a7f3b6790de82063, 0x54fe76cf21382063, 0x54fe76de1382063, 0xa9fc9de1382063, 0x2a7a855741aa945d09d, 0xa9fc9de382063,
0xba93676b3ba55f738209d, 0xadbce921382044, 0xa9fce921382044, 0x10b50974b0c8209d, 0xa9fce92382044, 0x153f90a382044, 0x150ce92382015, 0x4a9002029,
0x1bf7caacca83aab600063, 0x1095a128bd0409d, 0x6d5526f21502ae08209d, 0x37ef955995042b600063, 0x2a1550a38209d, 0x2a190a382015, 0x7543e9752704044, 0x2a11a382015,
0xc9fce92382026, 0xc9fc9ee382026, 0x176839566741d43d034, 0x193f90a382026, 0x13f90a382026, 0x10c9de382034, 0x152cdd76765479282067, 0x19b790a38206d,
0x32190a382067, 0x2190a382026, 0x466a5ee94551d65034, 0x10bde382034, 0x2a6bae9752704044, 0x19b71a382067, 0x3211a382014, 0x211a382006,
0x536abf7a1e9745d00e, 0x20e15570d57d5f430747b014, 0x2a4aaa7437d58200e, 0x1b576baaa74972e82014, 0x82aafdebc500015, 0x1576baa9574972e82014, 0x2a1baa95749d5382015, 0x8000005ad5da03fe82022,
0x2a1baaa6549d582026, 0x150dd553a4efe82014, 0x2a1baaa749d58200e, 0x2a4aaa749d58200e, 0x2121baafba945ba982014, 0x4aa07199e150186015, 0x5e7029536baafba945d982014, 0x4f0555fb007026,
0x1072aa9b5d57dd4a3bfe82014, 0x543755485d5382034, 0x4c79083f2560044, 0xb98ff1801560055, 0xa8d574adc844ceb560044, 0x2f22a955c76eb332bd1ceeb8a0067, 0x150dd54aa77cafe82067, 0x10f74abaa954f772e8206d,
0x10bc8955355363aecbbb82070, 0x52a1baa9542bbfbb8206d, 0x52a1baa9542bbfe82014, 0x150dd54aa77efe82067, 0x2a1baa954efd582067, 0x2a1baa8dc2efe8206d, 0x2a1baaa4efd582067, 0x95f336eaae5cafe82070,
0x2a2aaa9542efe82071, 0x5455552a85d582071, 0x2a4aaa4efd582067, 0x82aafde835d00073, 0xad5dafa021e82095, 0x1735369bd283a7d0009c, 0x5cdfbb0303d0009d, 0x1576baa954ef91e820b0,
0x275b90aab74201040, 0x29594caa954ef91e820bc, 0x2a1baa954ef91e820b0, 0x4aaed755485750e820bc, 0x2a1baa954ef5e820b0, 0x5a1a9530d55e5d4e12acec8120bc, 0x5437552a9de3820b0, 0x10555f571e1000bc,
0x20000035437551b85b0e820bf, 0x100e90050c2, 0x2a1baa9542cafe8200e, 0x2a1baa9542efe8200e, 0xabb5d57ed253ee82014, 0xb9a9595da956c399368209c, 0x2b2bb52aa4b229820cd, 0x5437552a855e8200e,
0x5eb69500ab82014, 0xa86eaa550a38200e, 0x5437554855e8206d, 0x543755485d582034, 0xba55d57ee496ad812073, 0x82aafdc83d04095, 0x21ad6caa0f33aa8309c, 0x2f5ac9d5d57ee5e6c8120b0,
0xa86eaa90a38200e, 0x17abaa9542efe82034, 0x2776acaafba85590a506d, 0x21baa9542efe82034, 0x82aafba85b08e506d, 0x437552a855e82034, 0x437554855e82034, 0x41557ec5e9e5073]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked78 : checkPacket oracle packet78 state78.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state79 : {s : Snap // s = advance oracle packet78 state78.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet79 : List Nat := [
0x5c3755f7500d82073, 0x86970c039c82095, 0x86eaa90a38200e, 0x101555f7504b6100034, 0x524aa954d99368204f, 0xa49552a85b0e8206d, 0x549552a855e82073, 0x549554855e82067,
0x5522aaafba8f1d82073, 0xa49552a85931d8204f, 0xa92aa550a382071, 0xa92aa90a38201f, 0x49552a855e82067, 0x643fabd9670206d, 0x92aa90a38200e, 0x400014b5d5d31fbafba80ab5b01f,
0x80001e9571bada9542ceeb8a001f, 0x1f03fb485d00044, 0x1041f1801e004f, 0x2a1da9542cafe8201f, 0x15d5f05d7dd42ef9c2b055, 0x103aa135420401067, 0x14a42a5000306d, 0xc8350a95ad007071,
0x15d5590dd6d5d45eac2d071, 0x215555254aa15dff47b055, 0x52a1da9542efe82015, 0x2a1da9542efe82015, 0x263c854d99748201f, 0x5741ba9540afbbe842055, 0x4086f86ac83d071, 0x81bafba85939900073,
0x52aedb52a8591e82055, 0x100000000c5ada9542bfbe820b0, 0x43e2a54d6a87d040bc, 0x52aedb52a855e82055, 0x263c855499978201f, 0x2aedb52a855e8201f, 0xa543b52a8591e82055, 0x543b52a8572e82067,
0x543b52a855e82015, 0x204374ee4ddf0001f, 0x4d612d9003040, 0x2957adae9dc85ab00055, 0x11b9c2a370a1a82067, 0x541d51b855e820b0, 0x543b54855e82015, 0x206a55357dd472ee86055,
0x2af5b5f7500d82014, 0xa876a90a382014, 0x5af5b52a855e82015, 0x5a14a9e682055, 0x81bafba859b900073, 0x852aff60010b0, 0xb43b52a855e82015, 0x43b52a855e82015,
0x2ef5575f7500d82073, 0x876a550a382015, 0x876a90a382014, 0x10aa899b00015, 0x2026e95502045073, 0x5f47aa00f820b0, 0x2d96a83c60bc, 0xa54d52a855e820bf,
0xbcd52a8591e82063, 0x54d52a855e820bf, 0x526aa42b6e460cd, 0x22cafba8d2d8a0055, 0xa9aa550a3820bf, 0xd8c53790aa815e820cd, 0x4d52a855e82063, 0x462cb540b6e4608d,
0x9aa550a382063, 0x10b2aad00308d, 0xa9aa90a13820bc, 0x32ba2967d6745d0bf, 0x9aa90a38200e, 0xa4d552a855e8200f, 0x4d552a855e8200f, 0x8152a855e8200f,
0x56dca9555fb007014, 0xb8542ad90a9fa08c1026, 0x102a550a38200f, 0x1552a855e82026, 0x190526e9550205034, 0xaec96a1142a05063, 0x152a855e82026, 0x1577d952aaafba9a7a08c1014,
0x2a550a38200f, 0xa8b2195fb9003014, 0x42eee124256af45d026, 0x2a90a38200e, 0x4236baa94fb91e8200f, 0x4336d75528991e8200f, 0x404ad1841fafe82014, 0x42c35f5098359d03034,
0xf9a5283c1500040, 0x2036aea1a942ace9ae82063, 0x83fbb54da944cfae82067, 0x107f76a9b528991e82067, 0x21619fb5285597718206b, 0x27d8dc75f74800d075, 0x536d75528991e8200f, 0x7541f4555035772e82014,
0x206baba2aa944b9747b014, 0x536d7552895e8200f, 0x4f79f730f42600014, 0x7c68e057b6842067, 0x20361adaa84cf55970606b, 0x217ab75528199782014, 0x219d3abcfb8f2e8206b, 0x42c7f077b682067,
0x87c1baabc2c2a503075, 0xa477552895e8200f, 0xb4163582014, 0x1097531e426e6ac8f56506b, 0x206133ee84dda13cab8307d, 0x1097533eac84dc0af56506b, 0x1240ae38207d, 0x212ea4c864d55518e5087,
0x8f7552895e8200f, 0x20000000d4db6d7dcb27cca82060, 0xa47b52895e82060, 0x8fb52895e8200f, 0x540a30d82060, 0x86957550d6d8206b, 0x148eeaa51238206d, 0x148f6a51238206d,
0x10daeaa512382071, 0x11eeaa512382071, 0x11f6a51238200f, 0x6c0331804b06d, 0xac7b909b815e8206d, 0x454abc94dc36d65071, 0x3eaf5ac80bd04087, 0x10ceaaaa684bf6d820bc,
0x8f6a51238206d, 0xa49b485ce82071, 0x36a51238200f, 0x216aef5550770de8206d, 0x52b27759f06304365071, 0xa5495528375e820bf, 0x87bfdde84dcd2de820c0, 0x42d5c35528550de82063,
0x7c590acb64161000c9, 0xa549552895e820bf, 0xa54d52895e820bf, 0x55c3552890ed82027, 0x52b27759f70619282071, 0x14a92aa512382071, 0x14a9aa512382071, 0x2902a51238200a,
0xb49552895e82071, 0xb4d52895e82071, 0x9dc5555f05d820bf, 0x169aa512382071, 0x212a51238200a, 0x86d42864b70de82071, 0x2a4aa944ccde82063, 0x12a42c2d01098,
0x549552890de82063, 0x20aca00000ca, 0x56ba9590775e820cd, 0x4d00f87ed060ce, 0x36ae3a942acbed9820d2, 0x9876b5177cbedf060dc, 0x36ae3a942acbee820d2, 0x55c3552895e820d2,
0xb85a42ac8e5427b0dc, 0x212a6a940aacbee820dc, 0x36b22a942acbee820dc, 0x549552895e82063, 0xab86aa506e382027, 0xa92aa506e382027, 0xa92aa512382027, 0x2b514ec996af646063,
0xa9aa512382027, 0x12d80c20041046, 0x4b552895e82021, 0x10d9c8eaa1301d82063, 0x9aaa512382063, 0x16835094f0e82069, 0x102a512382027, 0x1074d65dcb50b46ea7500063,
0x5c35528991e82063, 0x6cd7caa190c575e82069, 0x1d3597924ad4accde820d2, 0xdbcbcb664267aacbee820dc, 0x495528991e82063, 0x49552895e82063, 0x4d52895e8201a, 0xa97cb92d8201e,
0x148c00165063, 0x92aa51238200a, 0x190064a870ac, 0x9aa51238200a, 0x2a51238200a, 0x2072a9b7907791e8200f, 0x19570f56ed495d538201a, 0x265b75dbe052a518201e,
0x432ae3a86ccde8201a, 0x432a6a86ccde8201a, 0xfcab8ea12a382021, 0x201e66fd36ef00027, 0x432ae3a84afee8201e, 0x57c6ac82ab37e9d5d3506021, 0x8654d50d91e8201a, 0x2036a9bf07791e8204f,
0x36ae186fc95955820ab, 0xfba8e0852a51820d2, 0x10ff6a4cfa835a9650dc, 0x21fca1cf8d415a85d0e2, 0x1f286abea5cccda85d0e2, 0x1fb570d57d4b999b5020e2, 0x7ed5c750555993820ed, 0x947505559771820ee,
0x7ed5c75055597820ab, 0xfa54feed72536e79000e2, 0x52aedb50d91e820e2, 0x2be0ed6490495bb030ed, 0x29590756ed5215b7050ee, 0x3f6a4aafa972395020dc, 0x413e85d569470f0, 0x3f6b361b50555993820f3]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked79 : checkPacket oracle packet79 state79.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state80 : {s : Snap // s = advance oracle packet79 state79.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet80 : List Nat := [
0x3f6b2bb50555993820f3, 0x2a1eed656eabe7cae9adf820f4, 0x1499d64155f187560800f7, 0xa543b50d91e82021, 0xa545950775e8206d, 0xa55c750d91e8201a, 0xa54d50d91e8201a, 0xa54d50775e82021,
0x52aedb50d5e8201e, 0xa55c750d5e8201e, 0x14ac83beaea9d55b728306d, 0x95630212b42070ab, 0x3678c064f09e35830c9, 0xafe8590babbdd455b50e820c9, 0xa54d50d5e8201a, 0x1000000025ad5c39f183e8201e,
0x54d50775e8201e, 0x56ae3afaa837e82021, 0x56b21bff090e820c9, 0x15354f7ccde820dc, 0x212a6a81686f47b0e2, 0x212a6a86ccde820dc, 0x2b0b5566ed521f5060e2, 0x4254d50d91e820dc,
0x75aab1f654600420ed, 0x11ed6b21d555f51f46000ed, 0x54d50d5e8201a, 0x20cee6c8dd4775e8201e, 0x43d503aa1e0021, 0x8c39f0e74010c9, 0x439dc3ff550c2f000dc, 0xb4d50d5e8201e,
0x4d50775e82069, 0x52e1ffaa837e820ed, 0x4d50d5e8201a, 0x42c35f0776d8201e, 0x8316eaba9003067, 0x14a9aa0ee38201e, 0x169aa0ee38201e, 0x14a876a1a382069,
0x14a9aa1a382067, 0x169aa1a38201e, 0x540a1d82060, 0x541fdbd436002067, 0x54d53d2e382067, 0xa9aa0ee382067, 0x56af5ff55060d82069, 0x278386ed4956d8206b,
0xefabdf5e66d45f1d8206c, 0xa9aa1a382067, 0x9aa0ee382028, 0x86970c5081d82069, 0x9aa1a38201a, 0x4b9f18e0e8201e, 0x2b33d65d547bee82028, 0x336b4a941f0cb51c1067,
0x228dd75541f0cb51c1067, 0x6c2ebaaad5f0cb51c1069, 0x8150d5e82028, 0x150d5e82028, 0x4cb954a9a1283069, 0x102a0ee38206c, 0x102a1a38206c, 0x2a1a38200a,
0x42d43f2b4ee38200e, 0x52a4c96c975e82009, 0x216a9b7907791e8200f, 0x216a9b790775e8200f, 0x3e2ff8ab29900301a, 0x36a97b9f0aa0e82028, 0xa549928375e82009, 0x40e543f50c8552b230004f,
0x7ec9b574abca854ab215f0606c, 0x5e4f9564df42aa16ac8e4b7074, 0x29576bc955cf91e8206c, 0x41a564ea30aa84f06074, 0xf943f6b2931d425a854a4e075, 0x52a1bc955cf91e8206c, 0x2036a4c952a950de82075, 0x85aba57ca6b4acbee82034,
0xf9c75067490654f742770bf, 0xa57e5d0d0ca9d42770c5, 0x7c1dabae7496aca9ee8420bf, 0x10b576bc94e4b591e820c5, 0xf9c75901e1000ce, 0xfa455553420420110d4, 0x11d76b275ff768a3000d4, 0x65d2bf9002c310e2,
0x52a1bc96cf91e8206c, 0x52a1bc96cf5e8206c, 0xff9fed5c0d4d5fd0009d, 0x1fb50de542aabad5557d00074, 0x52aed7928991e82034, 0xa5437928991e82034, 0xa543792895e82034, 0xa54992895e82009,
0xa54990775e8200f, 0x14abd5f56ed4955e82034, 0xa55c726f2ab76a9d559584021, 0xa5437990591e82021, 0x14abd5e7d5f279c5027, 0x7fc19740f08404f, 0x7ed5d733e30cb6e67c506c, 0x29575cc9aad91e8206c,
0xa543790d91e82021, 0xa543790d5e82021, 0x80aeaddaa42a045027, 0x87ba5d67e6f5643a300034, 0xfa57f37aebad00c2074, 0xc960b23b005c2076, 0x52b27b90d5e8206d, 0x52afb90d5e82034,
0xa54990d5e82009, 0x17bd7de7af56500f, 0x543790d5e8200f, 0x87bf435e82021, 0x549928375e82022, 0x9a01f7a803034, 0x1021b574bae8642a5ee8206c, 0x1f0c36b20e852ad5e8206d,
0x2a4cbcf5e8206c, 0x21b524ec32beb55e82071, 0x42572b6f7e82075, 0x54992895e82022, 0x436a90cf8907526028, 0x54992c35e82028, 0x86d49d2560e8206d, 0x329180007071,
0x1072d593baeadd8d6a045032, 0xad5eebab76ba6b55e82032, 0x5f60fa48045075, 0x15a8aa77f6ba6b55e82032, 0x54990d5e82009, 0xa540bf435e8200e, 0xa547b2a56e38200f, 0x2957afbcf5e82022,
0x8154b4be004028, 0x22ffdab55fede42ad5e82032, 0x115eca96accde82045, 0xa5410bcf5e8200e, 0xa540bcf5e8200e, 0x52af5f2c35e8200f, 0xa543f2c35e8200f, 0x52af5f0d5e8201f,
0x7c1da820d5073a0022, 0xa543f0d5e8200f, 0x14a810d5e8200e, 0x540bcf5e8200f, 0xa810d5e82009, 0x17abcbcf5e8200e, 0x102f2d6500f, 0x2d52846ea95505a501f,
0x21e1bcbcf5e8200e, 0x5a4cbcf5e82022, 0x2e1fecb5a382024, 0xb40bcf5e82022, 0x3fa095eae12b4207028, 0x106757775aa382032, 0x2770de7d7d2179c5033, 0x3a1ef5f04d5e82035,
0xb43f0d5e82032, 0xb4992c35e82033, 0x403eb7560e82035, 0x2777ba9baa957742a05044, 0x8b296ef426e5494e7565045, 0x2d7dc86af565045, 0x5afb90d5e82045, 0x5a0aa9d8dd74d6a382027,
0x94a0fff04068, 0x64a5d559042951ec2502d, 0xb4990d5e8201a, 0x16810d5e8201a, 0x5fcaa195254e0e82022, 0x24cbcf5e8200e, 0x40bcf5e8200e, 0x2974db9db4d5e82015,
0xa6ede5c93756d806022, 0x6dfcaa1d2560e82027, 0x49701aea5a58202d, 0x96ba9550180032, 0x15701aea5a582033, 0x4999055e82040, 0x8f76fe50efbb4f282045, 0x24c86af565027,
0x4990d5e82015, 0xa5c2a4b07526022, 0x2a0d1edea05027, 0x810d5e82009, 0x102a55e7deb2f608a500e, 0xa5437979e382015, 0xda81354ee38201a, 0xa549979e382015,
0xb437979e38201f, 0xb49979e382008, 0x5437979e382015, 0x87bf436d8201f, 0x549979e382015, 0x10d2e5f7d2416d82020, 0xc8b254e1d82022, 0x49979e382008,
0x43f79e382015, 0x8179e382008, 0x1f912f57095774207015, 0x14a86f21a38200e, 0xa8ab25861382015, 0x54559356e38201a, 0x14a9321a38200e, 0x1686f21a382024,
0xb8ab25861382027, 0x94a5d6e80b82028, 0x169321a38200e, 0x2d021a38200e, 0x433aaa8baa97dab6d65024, 0x10a87e05a1382032, 0xa93ae35d68fec27b03e, 0xa86f21a382024,
0x86f21a382003, 0xa9320ee382015, 0x13c1ced2b6f56d8200f, 0x13c1f553adb056501a, 0x4b50dac9ee7c7a5cbad812020, 0xa9321a38200f, 0x9321a0b82015, 0x9321a382003]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked80 : checkPacket oracle packet80 state80.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state81 : {s : Snap // s = advance oracle packet80 state80.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet81 : List Nat := [
0x1021a382003, 0x526cbcf5e82008, 0x4085d320b50740ce009, 0x26cbcf5e82008, 0x82cbcf5e82009, 0xcbcf5e82008, 0x105979e382009, 0xd8eb364d53ba56d6500e,
0xd8eb364d56b9ed6500e, 0x1979e382008, 0x179e1382009, 0xbcf5e8200e, 0x179e382008, 0xacb954aa42a05009, 0x20b21a382009, 0x21a1a382009,
0x199055e8200e, 0x190d5e8200e, 0x320ee38200f, 0x321a38200e, 0x21a382003, 0x212824a96747f582006, 0x82aaeace8782006, 0xaaeace8782006,
0x2684aeeac9c2065008, 0xa809a152863582009, 0x26d0282006, 0x130f55bcacea9c7045e008, 0x14a92aab503182009, 0x41248200a, 0x4b33a8aaaabab0dbba5545e00e, 0x85978f38200f,
0x8c00fd49e5010, 0x14a932f0282008, 0x16932f0282008, 0x20b2f0282008, 0x42a1690245009, 0x12d6f7950943f2a82500e, 0x4655a83a183074500f, 0x2a355f6aa158482010,
0xa92aaf028200f, 0x493b318abeea0182010, 0x92aaf0282009, 0x2aaf0282009, 0x32f0282008, 0x2f0282006, 0x10155556a8245008, 0x1502b0482009,
0x2a040182009, 0x2140182008, 0x40182003, 0x200000aba09203006, 0x36a03b82008, 0x4c5aea8ba283009, 0x23aac9a6e382009, 0x1b69268200a,
0x11faee65dfff870200e, 0x4db4a84e8200f, 0x9b6e1530282010, 0x8fdd32efffdaa70200e, 0x26dff84e8200e, 0x4db684e8200e, 0x20000005842dfcbf838200f, 0x1b4a84e82010,
0x82dff84e8200f, 0x40002aa8e7d5d017e82014, 0xdff84e8200f, 0x1b684e8200e, 0x36d028200a, 0x2ae0ae38200e, 0x84bbd641386c500f, 0x26abfdd81e82010,
0x26abfd86e82010, 0xabfdd81e8200f, 0xabfd86e8200f, 0x21dbcec8a5831010, 0xabfec9238200e, 0x157f03e8200f, 0x2ba3003014, 0x2ae90482015,
0x2ae18782008, 0x55c0082008, 0x8f4dc387543d00c, 0x3602e8200c, 0x6c0082008, 0x2b146e67cece8f0200a, 0x4f52dd9238200c, 0x152c9ab81e8200e,
0x4000781cd0e8452baac83100f, 0x742ded861968382010, 0x400006a4d0cdab81e8200f, 0x152dab81e8200e, 0x9c09554ad5d3a8200f, 0x4d52aa940dac8200f, 0x4585cf6855ae82010, 0x10552da82ae82010,
0x3be503f50cf82014, 0x152da84e8200e, 0xa97f46e82006, 0xa74de45e82010, 0x152f84e82006, 0x43b25bbab6c500e, 0x8767c6e82011, 0x128764bd2e82015,
0x151d87e82017, 0x2a184e82006, 0x985815d5283017, 0x2a5b50282014, 0xa74f47d82017, 0x2a5f0282014, 0x8767c91f82017, 0x10eaa873d82018,
0x5430282006, 0x14f84e8200e, 0x29f028200e, 0x23b860e82010, 0x23b81e82010, 0x23920e82010, 0x2384e82010, 0x470282006,
0x1569d81e8200a, 0x2b14c7aa667541c8b100c, 0x47829bcec9978200e, 0x8f05379d9238200c, 0x209d81e8200a, 0x21d81e8200a, 0x15786e8200c, 0x4001000010533aa943cc8200e,
0x1054aa9542bc8200f, 0x2186e8200a, 0x20da0e8200c, 0x21e0e8200c, 0xbad9ca6e7d96bee55427d700e, 0x25597385aa5280cf100f, 0x20dc3e82010, 0x20c6e8200e,
0x29281e8200f, 0x2903e8200e, 0x207e8200a, 0x43048200c, 0x290e68200e, 0x11cf58200b, 0x21e682006, 0x40582006,
0x23aac9ee382007, 0x125ae382007, 0xb56e382008, 0x20ae382007, 0x20e82009, 0x1707e8200a, 0x202e8200a, 0xe82009,
0x20a682007, 0x2682002, 0x40082007, 0x82002, 0x2000000005003, 0x106006, 0x2000000007007, 0x1006003,
0x3323c03008, 0x4a000009, 0x5fd7fa4a8300a, 0x414100008, 0x3e5b410000b, 0x8001007, 0x20004001, 0x400400c,
0x4100008, 0x20695042a09100b, 0xb853fa48500d, 0x102e1c2a0500e, 0x4052500100f, 0x202a59042a02500b, 0x15929500700f, 0x93faaa0500b,
0xb93faa04d100a, 0xb93fae0c500d, 0x1200e, 0xb93faa0700a, 0x6400200b, 0x4050000a, 0x100008, 0x20700a,
0x4002009, 0x40100b, 0x20000d, 0x20400f, 0x406010, 0x1007011, 0x2000000000000012, 0x20000012,
0x40005014, 0x806004, 0x4005001, 0x101001, 0x202002, 0x104001, 0x45002, 0x0]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem donePacket : replay oracle (packet81.map decode) state81.val = true := by decide +kernel

private structure Good (s : Snap) : Prop where
  valid : ∀ a : Nat → Bool, (∀ c ∈ baseF ++ cube2, OMA.R45Rup.Sat a c) → Valid a s.store

private theorem transport (s : Snap) (p : {t : Snap // t = s}) (a : Nat → Bool)
    (h : Valid a s.store) : Valid a p.val.store :=
  p.property.symm ▸ h

private theorem nextGood (prev : Snap) (ws : List Nat)
    (p : {t : Snap // t = advance oracle ws prev}) (hprev : Good prev)
    (hcheck : checkPacket oracle ws prev = true) : Good p.val :=
  ⟨fun a h => transport (advance oracle ws prev) p a
    (packet_valid oracle a ws prev (hprev.valid a h) hcheck)⟩

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem firstGood : Good state0.val :=
  ⟨fun a h => transport start state0 a
    (OMA.R45Chronology.load_valid oracle a (baseF ++ cube2) 0
      ⟨OMA.R45.BTree.mkD defaultClause 12, oracle.empty⟩ h (OMA.R45Chronology.all_default a 12))⟩

private theorem good1 : Good state1.val :=
  nextGood state0.val packet0 state1 firstGood checked0

private theorem good2 : Good state2.val :=
  nextGood state1.val packet1 state2 good1 checked1

private theorem good3 : Good state3.val :=
  nextGood state2.val packet2 state3 good2 checked2

private theorem good4 : Good state4.val :=
  nextGood state3.val packet3 state4 good3 checked3

private theorem good5 : Good state5.val :=
  nextGood state4.val packet4 state5 good4 checked4

private theorem good6 : Good state6.val :=
  nextGood state5.val packet5 state6 good5 checked5

private theorem good7 : Good state7.val :=
  nextGood state6.val packet6 state7 good6 checked6

private theorem good8 : Good state8.val :=
  nextGood state7.val packet7 state8 good7 checked7

private theorem good9 : Good state9.val :=
  nextGood state8.val packet8 state9 good8 checked8

private theorem good10 : Good state10.val :=
  nextGood state9.val packet9 state10 good9 checked9

private theorem good11 : Good state11.val :=
  nextGood state10.val packet10 state11 good10 checked10

private theorem good12 : Good state12.val :=
  nextGood state11.val packet11 state12 good11 checked11

private theorem good13 : Good state13.val :=
  nextGood state12.val packet12 state13 good12 checked12

private theorem good14 : Good state14.val :=
  nextGood state13.val packet13 state14 good13 checked13

private theorem good15 : Good state15.val :=
  nextGood state14.val packet14 state15 good14 checked14

private theorem good16 : Good state16.val :=
  nextGood state15.val packet15 state16 good15 checked15

private theorem good17 : Good state17.val :=
  nextGood state16.val packet16 state17 good16 checked16

private theorem good18 : Good state18.val :=
  nextGood state17.val packet17 state18 good17 checked17

private theorem good19 : Good state19.val :=
  nextGood state18.val packet18 state19 good18 checked18

private theorem good20 : Good state20.val :=
  nextGood state19.val packet19 state20 good19 checked19

private theorem good21 : Good state21.val :=
  nextGood state20.val packet20 state21 good20 checked20

private theorem good22 : Good state22.val :=
  nextGood state21.val packet21 state22 good21 checked21

private theorem good23 : Good state23.val :=
  nextGood state22.val packet22 state23 good22 checked22

private theorem good24 : Good state24.val :=
  nextGood state23.val packet23 state24 good23 checked23

private theorem good25 : Good state25.val :=
  nextGood state24.val packet24 state25 good24 checked24

private theorem good26 : Good state26.val :=
  nextGood state25.val packet25 state26 good25 checked25

private theorem good27 : Good state27.val :=
  nextGood state26.val packet26 state27 good26 checked26

private theorem good28 : Good state28.val :=
  nextGood state27.val packet27 state28 good27 checked27

private theorem good29 : Good state29.val :=
  nextGood state28.val packet28 state29 good28 checked28

private theorem good30 : Good state30.val :=
  nextGood state29.val packet29 state30 good29 checked29

private theorem good31 : Good state31.val :=
  nextGood state30.val packet30 state31 good30 checked30

private theorem good32 : Good state32.val :=
  nextGood state31.val packet31 state32 good31 checked31

private theorem good33 : Good state33.val :=
  nextGood state32.val packet32 state33 good32 checked32

private theorem good34 : Good state34.val :=
  nextGood state33.val packet33 state34 good33 checked33

private theorem good35 : Good state35.val :=
  nextGood state34.val packet34 state35 good34 checked34

private theorem good36 : Good state36.val :=
  nextGood state35.val packet35 state36 good35 checked35

private theorem good37 : Good state37.val :=
  nextGood state36.val packet36 state37 good36 checked36

private theorem good38 : Good state38.val :=
  nextGood state37.val packet37 state38 good37 checked37

private theorem good39 : Good state39.val :=
  nextGood state38.val packet38 state39 good38 checked38

private theorem good40 : Good state40.val :=
  nextGood state39.val packet39 state40 good39 checked39

private theorem good41 : Good state41.val :=
  nextGood state40.val packet40 state41 good40 checked40

private theorem good42 : Good state42.val :=
  nextGood state41.val packet41 state42 good41 checked41

private theorem good43 : Good state43.val :=
  nextGood state42.val packet42 state43 good42 checked42

private theorem good44 : Good state44.val :=
  nextGood state43.val packet43 state44 good43 checked43

private theorem good45 : Good state45.val :=
  nextGood state44.val packet44 state45 good44 checked44

private theorem good46 : Good state46.val :=
  nextGood state45.val packet45 state46 good45 checked45

private theorem good47 : Good state47.val :=
  nextGood state46.val packet46 state47 good46 checked46

private theorem good48 : Good state48.val :=
  nextGood state47.val packet47 state48 good47 checked47

private theorem good49 : Good state49.val :=
  nextGood state48.val packet48 state49 good48 checked48

private theorem good50 : Good state50.val :=
  nextGood state49.val packet49 state50 good49 checked49

private theorem good51 : Good state51.val :=
  nextGood state50.val packet50 state51 good50 checked50

private theorem good52 : Good state52.val :=
  nextGood state51.val packet51 state52 good51 checked51

private theorem good53 : Good state53.val :=
  nextGood state52.val packet52 state53 good52 checked52

private theorem good54 : Good state54.val :=
  nextGood state53.val packet53 state54 good53 checked53

private theorem good55 : Good state55.val :=
  nextGood state54.val packet54 state55 good54 checked54

private theorem good56 : Good state56.val :=
  nextGood state55.val packet55 state56 good55 checked55

private theorem good57 : Good state57.val :=
  nextGood state56.val packet56 state57 good56 checked56

private theorem good58 : Good state58.val :=
  nextGood state57.val packet57 state58 good57 checked57

private theorem good59 : Good state59.val :=
  nextGood state58.val packet58 state59 good58 checked58

private theorem good60 : Good state60.val :=
  nextGood state59.val packet59 state60 good59 checked59

private theorem good61 : Good state61.val :=
  nextGood state60.val packet60 state61 good60 checked60

private theorem good62 : Good state62.val :=
  nextGood state61.val packet61 state62 good61 checked61

private theorem good63 : Good state63.val :=
  nextGood state62.val packet62 state63 good62 checked62

private theorem good64 : Good state64.val :=
  nextGood state63.val packet63 state64 good63 checked63

private theorem good65 : Good state65.val :=
  nextGood state64.val packet64 state65 good64 checked64

private theorem good66 : Good state66.val :=
  nextGood state65.val packet65 state66 good65 checked65

private theorem good67 : Good state67.val :=
  nextGood state66.val packet66 state67 good66 checked66

private theorem good68 : Good state68.val :=
  nextGood state67.val packet67 state68 good67 checked67

private theorem good69 : Good state69.val :=
  nextGood state68.val packet68 state69 good68 checked68

private theorem good70 : Good state70.val :=
  nextGood state69.val packet69 state70 good69 checked69

private theorem good71 : Good state71.val :=
  nextGood state70.val packet70 state71 good70 checked70

private theorem good72 : Good state72.val :=
  nextGood state71.val packet71 state72 good71 checked71

private theorem good73 : Good state73.val :=
  nextGood state72.val packet72 state73 good72 checked72

private theorem good74 : Good state74.val :=
  nextGood state73.val packet73 state74 good73 checked73

private theorem good75 : Good state75.val :=
  nextGood state74.val packet74 state75 good74 checked74

private theorem good76 : Good state76.val :=
  nextGood state75.val packet75 state76 good75 checked75

private theorem good77 : Good state77.val :=
  nextGood state76.val packet76 state77 good76 checked76

private theorem good78 : Good state78.val :=
  nextGood state77.val packet77 state78 good77 checked77

private theorem good79 : Good state79.val :=
  nextGood state78.val packet78 state79 good78 checked78

private theorem good80 : Good state80.val :=
  nextGood state79.val packet79 state80 good79 checked79

private theorem good81 : Good state81.val :=
  nextGood state80.val packet80 state81 good80 checked80

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem cube_closed : H2 := by
  intro a hF hU
  apply finalPacket oracle a state81.val packet81
  · apply good81.valid a
    intro c hc
    rcases List.mem_append.mp hc with h | h
    · exact (hF c h).2
    · exact (hU c h).2
  · exact donePacket

end RamseyCubeCopy

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1.H2 := RamseyCubeCopy.cube_closed
