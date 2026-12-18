import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.lean

/- The bit-mask propagation verifier is adapted from the merged anchored cup-cap
proof in Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1. The clauses and trace
below certify the present branch independently. Each unit is inferred from its mask. -/

namespace OMA.CupCapBranch

private abbrev Clause := Nat × Nat

private def Holds (val : Nat → Bool) (p : Clause) : Prop :=
  ∃ i, (p.1.testBit i = true ∧ val i = true) ∨ (p.2.testBit i = true ∧ val i = false)

private def Extends (val : Nat → Bool) (known : Clause) : Prop :=
  (∀ i, known.1.testBit i = true → val i = true) ∧
  (∀ i, known.2.testBit i = true → val i = false)

private def clearBits (a b : Nat) : Nat := a ^^^ (a &&& b)

private def remaining (p known : Clause) : Clause := (clearBits p.1 known.2, clearBits p.2 known.1)

private theorem remaining_sound {val : Nat → Bool} {p known : Clause}
    (hv : Holds val p) (hk : Extends val known) : Holds val (remaining p known) := by
  rcases hv with ⟨i, ⟨hi, he⟩ | ⟨hi, he⟩⟩
  · have hnot : known.2.testBit i = false := by
      apply Bool.eq_false_iff.mpr
      intro hn
      simpa [he] using hk.2 i hn
    exact ⟨i, Or.inl ⟨by simp [remaining, clearBits, Nat.testBit_xor, hi, hnot], he⟩⟩
  · have hnot : known.1.testBit i = false := by
      apply Bool.eq_false_iff.mpr
      intro hn
      simpa [he] using hk.1 i hn
    exact ⟨i, Or.inr ⟨by simp [remaining, clearBits, Nat.testBit_xor, hi, hnot], he⟩⟩

private theorem not_holds_empty (val : Nat → Bool) : ¬ Holds val (0, 0) := by
  simp [Holds]

private def point (i : Nat) : Nat := Nat.shiftLeft 1 i

@[simp] private theorem testBit_point (i j : Nat) : (point i).testBit j = decide (i = j) := by
  simp [point, Nat.shiftLeft_eq, Nat.testBit_two_pow]

private theorem positive_unit {val : Nat → Bool} {i : Nat} (h : Holds val (point i, 0)) :
    val i = true := by
  simpa [Holds] using h

private theorem negative_unit {val : Nat → Bool} {i : Nat} (h : Holds val (0, point i)) :
    val i = false := by
  simpa [Holds] using h

private theorem extend_pos {val : Nat → Bool} {known : Clause} {i : Nat}
    (h : Extends val known) (hi : val i = true) : Extends val (known.1 ||| point i, known.2) := by
  refine ⟨?_, h.2⟩
  intro j hj
  simp only [Nat.testBit_or, testBit_point, Bool.or_eq_true, decide_eq_true_eq] at hj
  exact hj.elim (h.1 j) (fun e => e ▸ hi)

private theorem extend_neg {val : Nat → Bool} {known : Clause} {i : Nat}
    (h : Extends val known) (hi : val i = false) : Extends val (known.1, known.2 ||| point i) := by
  refine ⟨h.1, ?_⟩
  intro j hj
  simp only [Nat.testBit_or, testBit_point, Bool.or_eq_true, decide_eq_true_eq] at hj
  exact hj.elim (h.2 j) (fun e => e ▸ hi)

private def unitPropagate (database : Nat → Clause) (known : Clause) : List (Nat × Nat) → Bool
  | [] => false
  | (i, unit) :: rest =>
    let (p, n) := remaining (database i) known
    if p = 0 ∧ n = 0 then true
    else if n = 0 ∧ p = point unit then
      unitPropagate database (known.1 ||| point unit, known.2) rest
    else if p = 0 ∧ n = point unit then
      unitPropagate database (known.1, known.2 ||| point unit) rest
    else false

private theorem unitPropagate_sound {database : Nat → Clause} {val : Nat → Bool}
    {known : Clause} {hints : List (Nat × Nat)} (hk : Extends val known)
    (hh : ∀ i ∈ hints, Holds val (database i.1))
    (checked : unitPropagate database known hints = true) : False := by
  induction hints generalizing known with
  | nil => simp [unitPropagate] at checked
  | cons hint rest ih =>
    rcases hint with ⟨i, unit⟩
    have hr := remaining_sound (hh (i, unit) (by simp)) hk
    simp only [unitPropagate] at checked
    generalize hpn : remaining (database i) known = pair at hr checked
    rcases pair with ⟨p, n⟩
    split at checked
    · rename_i h0
      change p = 0 ∧ n = 0 at h0
      exact not_holds_empty val (by simpa [h0.1, h0.2] using hr)
    · split at checked
      · rename_i hp
        change n = 0 ∧ p = point unit at hp
        have hu : val unit = true := positive_unit (by simpa only [← hp.2, hp.1] using hr)
        have hk' := extend_pos hk hu
        exact ih hk' (fun j hj => hh j (List.mem_cons_of_mem _ hj)) checked
      · split at checked
        · rename_i hn
          change p = 0 ∧ n = point unit at hn
          have hu : val unit = false := negative_unit (by simpa only [← hn.2, hn.1] using hr)
          have hk' := extend_neg hk hu
          exact ih hk' (fun j hj => hh j (List.mem_cons_of_mem _ hj)) checked
        · contradiction

private theorem rup_sound {database : Nat → Clause} {clause : Clause} {hints : List (Nat × Nat)}
    {val : Nat → Bool} (hh : ∀ i ∈ hints, Holds val (database i.1))
    (checked : unitPropagate database (clause.2, clause.1) hints = true) : Holds val clause := by
  by_contra h
  apply unitPropagate_sound (val := val) (known := (clause.2, clause.1)) ?_ hh checked
  constructor
  · intro i hi
    cases he : val i
    · exact (h ⟨i, Or.inr ⟨hi, he⟩⟩).elim
    · rfl
  · intro i hi
    cases he : val i
    · rfl
    · exact (h ⟨i, Or.inl ⟨hi, he⟩⟩).elim

private def addLiteral (i : Nat) (b : Bool) (clause : Clause) : Clause :=
  if b then (point i ||| clause.1, clause.2) else (clause.1, point i ||| clause.2)

private theorem holds_add (val : Nat → Bool) (i : Nat) (b : Bool) (clause : Clause) :
    Holds val (addLiteral i b clause) ↔ val i = b ∨ Holds val clause := by
  cases b
  · simp only [addLiteral, Bool.false_eq_true, ↓reduceIte]
    constructor
    · rintro ⟨j, hp | ⟨hn, hv⟩⟩
      · exact Or.inr ⟨j, Or.inl hp⟩
      · simp only [Nat.testBit_or, testBit_point, Bool.or_eq_true, decide_eq_true_eq] at hn
        exact hn.elim (fun e => Or.inl (e.symm ▸ hv)) (fun hm => Or.inr ⟨j, Or.inr ⟨hm, hv⟩⟩)
    · rintro (hf | ⟨j, hp | hn⟩)
      · exact ⟨i, Or.inr ⟨by simp [Nat.testBit_or], hf⟩⟩
      · exact ⟨j, Or.inl hp⟩
      · exact ⟨j, Or.inr ⟨by simp [Nat.testBit_or, hn.1], hn.2⟩⟩
  · simp only [addLiteral, ↓reduceIte]
    constructor
    · rintro ⟨j, ⟨hp, hv⟩ | hn⟩
      · simp only [Nat.testBit_or, testBit_point, Bool.or_eq_true, decide_eq_true_eq] at hp
        exact hp.elim (fun e => Or.inl (e.symm ▸ hv)) (fun hm => Or.inr ⟨j, Or.inl ⟨hm, hv⟩⟩)
      · exact Or.inr ⟨j, Or.inr hn⟩
    · rintro (ht | ⟨j, hp | hn⟩)
      · exact ⟨i, Or.inl ⟨by simp [Nat.testBit_or], ht⟩⟩
      · exact ⟨j, Or.inl ⟨by simp [Nat.testBit_or, hp.1], hp.2⟩⟩
      · exact ⟨j, Or.inr hn⟩

private def ofLiterals : List (Nat × Bool) → Clause
  | [] => (0, 0)
  | (i, b) :: rest => addLiteral i b (ofLiterals rest)

private theorem holds_ofLiterals (val : Nat → Bool) (xs : List (Nat × Bool)) :
    Holds val (ofLiterals xs) ↔ ∃ l ∈ xs, val l.1 = l.2 := by
  induction xs with
  | nil => simp [ofLiterals, not_holds_empty]
  | cons l ls ih => rcases l with ⟨i, b⟩; simp [ofLiterals, holds_add, ih]

private abbrev Coloring := Fin 16 → Fin 16 → Fin 16 → Bool

private def Packet (h : Coloring) : Prop := ∀ a b c d, a < b → b < c → c < d →
  (h a b c = h a b d ∧ h a b d = h a c d) ∨
  (h a b c = h a b d ∧ h a c d = h b c d) ∨
  (h a b d = h a c d ∧ h a c d = h b c d)

private def CupCap (h : Coloring) : Prop :=
  (∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧
    h a b c = true ∧ h b c d = true ∧ h c d e = true) ∨
  (∃ a b c d e f, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧
    h a b c = false ∧ h b c d = false ∧ h c d e = false ∧ h d e f = false) ∨
  (∃ a b x y u v, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧
    h a x y = true ∧ h x y b = true ∧ h a u v = false ∧ h u v b = false) ∨
  (∃ a b x u v w, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧
    h a x b = true ∧ h a u v = false ∧ h u v w = false ∧ h v w b = false)

private def Anchors (h : Coloring) : Prop :=
  h 6 7 8 = false ∧ h 7 8 9 = false ∧ h 5 6 7 = true ∧ h 8 9 10 = true ∧ h 11 13 14 = true ∧ h 9 10 11 = true ∧ h 7 8 11 = true ∧ h 12 13 14 = false ∧ h 6 9 11 = false ∧ h 9 11 12 = false ∧ h 1 2 3 = false ∧ h 3 4 5 = false

private def atom (a b c : Fin 16) : Nat := 256*a.val + 16*b.val + c.val

private def value (h : Coloring) (i : Nat) : Bool :=
  h (Fin.ofNat 16 (i / 256)) (Fin.ofNat 16 (i / 16)) (Fin.ofNat 16 i)

@[simp] private theorem value_atom (h : Coloring) (a b c : Fin 16) :
    value h (atom a b c) = h a b c := by
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  unfold value atom
  congr 1 <;> apply Fin.ext <;> simp only [Fin.val_ofNat] <;> omega

private def lit (a b c : Fin 16) (bval : Bool) : Nat × Bool := (atom a b c, bval)

private theorem block_if (val : Nat → Bool) (test : Prop) [Decidable test]
    (xs : List (Nat × Bool)) (hs : test → ∃ l ∈ xs, val l.1 = l.2) :
    Holds val (ofLiterals (if test then xs else [(0, true), (0, false)])) := by
  rw [holds_ofLiterals]
  split
  · exact hs ‹test›
  · cases hv : val 0
    · exact ⟨(0,false), by simp, hv⟩
    · exact ⟨(0,true), by simp, hv⟩

private def packetVariables (a b c d : Fin 16) (skip : Fin 4) : Nat × Nat × Nat :=
  (![(atom a b d, atom a c d, atom b c d), (atom a b c, atom a c d, atom b c d),
    (atom a b c, atom a b d, atom b c d), (atom a b c, atom a b d, atom a c d)] : Fin 4 → Nat × Nat × Nat) skip

private def packetLits (a b c d : Fin 16) (skip : Fin 4) (flip : Bool) : List (Nat × Bool) :=
  let (i, j, k) := packetVariables a b c d skip
  [(i, !flip), (j, flip), (k, !flip)]

private lemma packet_clause_sound (h : Coloring) (a b c d : Fin 16) (skip : Fin 4) (flip : Bool)
    (p : (h a b c = h a b d ∧ h a b d = h a c d) ∨
      (h a b c = h a b d ∧ h a c d = h b c d) ∨
      (h a b d = h a c d ∧ h a c d = h b c d)) :
    ∃ l ∈ packetLits a b c d skip flip, value h l.1 = l.2 := by
  fin_cases skip <;> cases flip <;>
    simp [packetLits, packetVariables, value_atom] <;>
      cases e1 : h a b c <;> cases e2 : h a b d <;> cases e3 : h a c d <;>
      cases e4 : h b c d <;> simp_all

private def guard (p : Prop) [Decidable p] (xs : List (Nat × Bool)) : List (Nat × Bool) :=
  if p then xs else [(0, true), (0, false)]

private def slot (w j : Nat) : Fin 16 := Fin.ofNat 16 (w >>> (5 + 4*j))

private def premise (w : Nat) : List (Nat × Bool) :=
  let a := slot w 0
  let b := slot w 1
  let c := slot w 2
  let d := slot w 3
  let e := slot w 4
  let f := slot w 5
  match w % 32 with
  | 0 => [lit 6 7 8 false]
  | 1 => [lit 7 8 9 false]
  | 2 => [lit 5 6 7 true]
  | 3 => [lit 8 9 10 true]
  | 4 => [lit 11 13 14 true]
  | 17 => [lit 9 10 11 true]
  | 18 => [lit 7 8 11 true]
  | 19 => [lit 12 13 14 false]
  | 20 => [lit 6 9 11 false]
  | 21 => [lit 9 11 12 false]
  | 22 => [lit 1 2 3 false]
  | 23 => [lit 3 4 5 false]
  | 13 => guard (a < b ∧ b < c ∧ c < d ∧ d < e)
      [lit a b c false, lit b c d false, lit c d e false]
  | 14 => guard (a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f)
      [lit a b c true, lit b c d true, lit c d e true, lit d e f true]
  | 15 => guard (a < c ∧ c < d ∧ d < b ∧ a < e ∧ e < f ∧ f < b)
      [lit a c d false, lit c d b false, lit a e f true, lit e f b true]
  | 16 => guard (a < c ∧ c < b ∧ a < d ∧ d < e ∧ e < f ∧ f < b)
      [lit a c b false, lit a d e true, lit d e f true, lit e f b true]
  | i => guard (a < b ∧ b < c ∧ c < d)
      (packetLits a b c d (Fin.ofNat 4 ((i-5)/2)) (i % 2 == 0))

private theorem premise_sound {h : Coloring} (hp : Packet h) (ha : Anchors h)
    (hc : ¬ CupCap h) (w : Nat) : Holds (value h) (ofLiterals (premise w)) := by
  unfold premise
  split
  · simpa [holds_ofLiterals, lit] using ha.1
  · simpa [holds_ofLiterals, lit] using ha.2.1
  · simpa [holds_ofLiterals, lit] using ha.2.2.1
  · simpa [holds_ofLiterals, lit] using ha.2.2.2.1
  · simpa [holds_ofLiterals, lit] using ha.2.2.2.2.1
  · simpa [holds_ofLiterals, lit] using ha.2.2.2.2.2.1
  · simpa [holds_ofLiterals, lit] using ha.2.2.2.2.2.2.1
  · simpa [holds_ofLiterals, lit] using ha.2.2.2.2.2.2.2.1
  · simpa [holds_ofLiterals, lit] using ha.2.2.2.2.2.2.2.2.1
  · simpa [holds_ofLiterals, lit] using ha.2.2.2.2.2.2.2.2.2.1
  · simpa [holds_ofLiterals, lit] using ha.2.2.2.2.2.2.2.2.2.2.1
  · simpa [holds_ofLiterals, lit] using ha.2.2.2.2.2.2.2.2.2.2.2
  · apply block_if
    rintro ⟨hab, hbc, hcd, hde⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, lit,
      value_atom]
    by_contra! hn
    exact hc (Or.inl ⟨_, _, _, _, _, hab, hbc, hcd, hde, by simpa using hn.1,
      by simpa using hn.2.1, by simpa using hn.2.2⟩)
  · apply block_if
    rintro ⟨hab, hbc, hcd, hde, hef⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, lit,
      value_atom]
    by_contra! hn
    exact hc (Or.inr (Or.inl ⟨_, _, _, _, _, _, hab, hbc, hcd, hde, hef,
      by simpa using hn.1, by simpa using hn.2.1, by simpa using hn.2.2.1,
      by simpa using hn.2.2.2⟩))
  · apply block_if
    rintro ⟨hac, hcd, hdb, hae, hef, hfb⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, lit,
      value_atom]
    by_contra! hn
    exact hc (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, _, hac, hcd, hdb, hae, hef, hfb,
      by simpa using hn.1, by simpa using hn.2.1, by simpa using hn.2.2.1,
      by simpa using hn.2.2.2⟩)))
  · apply block_if
    rintro ⟨hac, hcb, had, hde, hef, hfb⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, lit,
      value_atom]
    by_contra! hn
    exact hc (Or.inr (Or.inr (Or.inr ⟨_, _, _, _, _, _, hac, hcb, had, hde, hef, hfb,
      by simpa using hn.1, by simpa using hn.2.1, by simpa using hn.2.2.1,
      by simpa using hn.2.2.2⟩)))
  · apply block_if
    rintro ⟨hab, hbc, hcd⟩
    exact packet_clause_sound h _ _ _ _ _ _ (hp _ _ _ _ hab hbc hcd)

private def premiseCount : Nat := 631
private def finalIndex : Nat := 1032
private def premiseWords : Array Nat := #[
0x1b92c71f4c642e0a64d23000172e480014ec091972ca2e1ec6420e01752a6d00152c67150e78500c4274101db15ed01526d83016f2ba8f01752ead0a42ce100c62b4101b95ded01b2b5c70001b70c91972a86e1db8ca6e1b2f9cd001db70ed1db19ed012a4d430042c6e0f1692f84f1692fa4f084a2e0f1692fa6f016ea84d,
0x1b950a14a99a7014a4d830086a4e0f1fdb2c0e0175308d01db0a4d0170ea8d000000021db8de701952642e172d58b01db9462e001752ca0c655830000c64290ca878501b2b9c70152edcb001fd6e8d1fdb2c2e171d5ecf1d4c642e0862ac100018c8670ca8642e0ea8d25001fb930d0a86d4301f8c642e10ecb28f1b8a642e,
0x12e558300e28520f0e84d230016e420d00152ea70ca8620e1dac620e10f4d84f01752e6d12a8d47014ca860e0a862c10016e842d10f4d86f01fdb6ad1db94c6e152ed870001b930a00e8620d10ead23019730ece0010ec8701db0ead0000000401752e4d10ead270152eb87001750e8d152ad87010b4f86f01b90e8d00000003,
0x1698da6f152b9a701f8ca86e0a8c6e4f00eca20d0a462c0f1fdb862e000000160000001501b90a4d01fdb68d1fdb2cae0a86d4101284d830152878300ea8642e0a862c0f001b968a0e42d2101718daaf1db92c2e16b53a8f001972c9000ea64a1cca860e064cae2f084c6e2f0e84320f152e642e1db9460e0e4c722f1b539cd0,
0x1fdb860e00ec620d0170a82d1952e86e000ea86b1fdb820e10b4d84f042a6e0f1718da8f0175304d16f95aaf01db084d1b94dcb01524783000ea640d1fdb8c0e1524d8301fdb8cae108cb24f0ea8520f001752a812a8d8700175264d0e64d23000152ca91db8c62e1694ba4f0e46320f00168648000000130a84ce3000170e4a,
0x18ca620e0e48722f000ea80a16f538af1db952ce0168420d152edc701b2adc700016e648000e840a00172c6701750e4d10f4784f17193aaf18ca842e171b5caf1094d84f10b4784f16f93aaf10e872500012ec091d719ed01084723016f4b88f000eca4a00152ecb084a6e0f000c6427084cae2f172d9a300642d41010ecb26f,
0x1b72c64e1b4adc701fcc642e0e8a522f16b53a4f00eca64d1db92cae01fb950d0c64b43016f53aaf1952a62e0ca634100012864c1284b8300170ea4d1308785016f4d8af01fdb30d1972620e10b8fa6f10e8724f00170e480194ca8d172d9a701fdb94ce000ea42a1b72ca6e1db52cae0172e64d001930cb01b90a8d00195269,
0x1692b84f10b4da6f0e64d83010e8d2500e8274101fdb92ce1b50ec6e00130e8b10b8da8f0a64d43010ac924f00194a290018ca671cca642e0a864e0f000ca86901f70e8d12a59a3010f4d8af0eac924f01db72ed1db92ece01fdb50d00130ec90170e40d0c6438100170a20d0019530a10e6d230172d587010f8daaf,
0x1528b870001b96ea01fd70ed001730eb194c642e150ad870001d72a81db39ed01972c60e042a8e0f1b72ca0e0e48320f0016a8481db94c2e10a8d27000152c69016ea42d000000120ea8522f10f8da8f0ea4320f10b4d86f0014a8670170a42d0864ce30016ea64d152adc70130e785016f53a8f12e4d4301b2f5cd001752a8d,
0xe48720f1952ec6e10ea522f0a64d830152ed8b017153aaf01750a8d14a8d8701d8ca86e0e4a922f10ecb24f0014c6490170a80d016a842d00ea840d16fb3caf01b92ead172b9a700a826c101952e42e10ea924f12e474300170e82d0170e80d017530ad00170e881098ba6f14c6420e0e64d43001b90e4d01db6e4d1094b86f,
0x1d6a84d1db95ed00006420900192cab16b4f88f16b91a8f12d93aaf16f93a8f1094da6f00152c290014ca470170820d10e87230172cd8100172a84d00170a88172c781010ead250001b70a7001526291db92c4e1b72642e0a642c10152a78500c643410108c522f172cb89010e4d2301d4ca86e0864ac300012ca8a1fdb8c2e,
0x174a64d0ca6420e1f952c6e0ca8745001db0a8d0e4a920f0170e42d18ca860e08462e0f10f8da6f18ca642e1b94dc700a846c300170ea0d104a722f000ca8670a8c724f001db9470ca874101b50e86e172d5830172ada7010a8725000170ea810f8ba6f14ca842e10b4f88f1694b86f01db0e8d152e78500012ec2916953a4f,
0x10ec926f001db3081952de701528d8701db92c6e0168640d00ea820d000ec84a00ea842d000000140a42d2101cc6420e0ca4743010f8da4f1eca642e01750e2d0c8274100c8474100012a84a1db972ce172cb8700170e64d0170840d0170ea6d0e8c320f0ca874301db8c20e0a62d4101526b830000eca8a1db92a6e00192c29,
0x170a40d0172e42d0c64b830104c922f1b72c86e1fdb2c6e1b72c20e1db94c0e0ca274100175284d1cca620e1b38dcaf1b2edc701db8deb00ca9587000e8640d108c724f1fdb942e10b8da6f01db6e8d0170864d0a426c100a284e0f0eac522f0170e84d1972c62e1718ba8f12a87850000000171db8a86e171d9ecf1fb8a20e,
0x1b96aa00130ec710e8d270108cb26f001752a600175306084c2e0f1db92c0e0e8c724f152f9ad00642d2100000000101752e8d10ec924f1db59ed00a482e0f108a724f1538daaf0018c6491952ec0e01752a4d0642d8101db52ece082a4e0f1fcca86e01b970ed0ca87830016e864d001b530a0170420d1692ba4f0e8a724f,
0x1d8c642e084a6e2f0170a64d0642ce101fdb90ce0170ea2d130ed8b010ea72501cca842e0172420d0c86b4300170860d150ed8b0172c7830104c722f1084d23000e8420d12a6d41010f4d88f1db95f0f14ca620e1952a86e10ac522f1db8642e0c847430042cae0f150f9ad01fd4642e04286e0f000ec64a0c4278101db52c6e,
0x192ecb0010ea8b01db530d0a842e0f0e8474300ea8d2701b92dcb00a64ce301fd8640e001b72c90012ec691fb94cae0014ca6710b8da4f01b90ead1db8620e14ca642e1fb9420e104a922f0a846c1000130eab17395acf001cca671508d8700018a86710ea724f01d70e8d000e842a1098da6f1fcc620e00192c690ca43410,
0xe86520f1694d86f10f4daaf0c847830172c78500010ea861952a42e18c6420e01fdb6ed1f952ece10a4d23001b9084d1fdb946e0a84d23016f2b88f1972c42e1db52c2e01752e2d016a840d1cca862e130f9ad00e8a520f0108420d14ca862e1b93ded018ca862e172d9ab012a558300ea4723001fb530d10ec724f0642ac10,
0x16a99a70001952a9000000111d739ed000ea420d1fb94ece08462c0f0170842d172d5a7016f8daaf086cae4f01b9530d0170e86d1b92dc701db2ec6e130ea86e01750ead08426c101fdb8ece1fb4642e172cb8301528785000a8420d1714d8af0174a84d0016ea88001db8c712e8642e16953a6f0170a84d0175084d1952ec2e,
0xa8c2e0f1b52dcb00ca47830130eb87012a47830001730c610b87a4f016a420d0170e20d16f4d86f00170e8a1b8c642e1b935cd01fdb8c6e0ca47410000ea84a150ed8701094d86f1fb94a0e001b93081b953d0f0a842c101952deb0]
private def learned0 : Array (Nat × Nat) := #[
(0x37c0b7c,0x2900490),
(0xab88e2249,0x3380380),
(0x37c097c,0x3b00490),
(0x55c02c,0x3e00380),
(0x3674db626f,0x4380830),
(0xb50dea471,0x4480790),
(0x6f85b3aadb,0x4780830),
(0x6f85b3a0db,0x4880830),
(0x2b7ab3ab5b,0x4a00830),
(0x26b0514,0x4b80410),
(0x6f8473a03b,0x4d80830),
(0x6f84f3a07b,0x5000830),
(0x3588ee027,0x5100790),
(0xab892224b,0x5200380),
(0x8de26e,0x5280790),
(0x9624ae,0x5400380),
(0x56766b6d37,0x5e00830),
(0x6f86b3ad5b,0x6400830),
(0x1ce44ea029,0x6700780),
(0xad8dae46f,0x6c00790),
(0x4e75a76ad5,0x6d00830),
(0xd5c46c,0x6d80380),
(0x3784dbe46f,0x6f00790),
(0x1d69a726d5,0x7100780),
(0x26b513b,0x7200410),
(0x4e75e76cf5,0x7500830),
(0x26f8f38,0x7580490),
(0x2b7cd5e46d,0x7900790),
(0xb58d6e46d,0x7b00790),
(0x6f8673ad3b,0x7d00830),
(0xb68df6471,0x7e80790),
(0xb40d2246b,0x8400790)]
private def learned1 : Array (Nat × Nat) := #[
(0x117c,0x24024810f0),
(0x5675ab62d7,0x8980830),
(0x34e4daa06f,0x8c00780),
(0x356cdae46f,0x8e00790),
(0x1e72f15,0x8e810f0),
(0x2fc117e,0x8f010f0),
(0x1ef84f8,0x9100490),
(0xb58dee471,0x9200790),
(0x1b5c8de027,0x9280790),
(0x12328f2,0x93810f0),
(0x26b0b14,0x9400410),
(0x11e4090,0x94810f0),
(0x11e4290,0x95010f0),
(0x4d7166cb19,0x9d82980),
(0xb68d7646d,0x9e80790),
(0x6f85b3a2db,0xa080830),
(0xab8d1e46b,0xa180790),
(0x22e9a728d5,0xa300780),
(0x4df4e72475,0xa580790),
(0x4e75a764d5,0xa600830),
(0x16f8b19,0xa702980),
(0x1e9a720d5,0xa800780),
(0x369a720d5,0xa980780),
(0x50027,0xaf00790),
(0x35837c2d9d,0xaf80830),
(0x1632af2,0xb4810f0),
(0xd69a722d5,0xb600780),
(0x2b7d59d,0xb780830),
(0x15e40b0,0xb9810f0),
(0x1b7ab3a75b,0xba80830),
(0x2b6cd5e46d,0xbb00790),
(0x9e4250,0xbd010f0)]
private def learned2 : Array (Nat × Nat) := #[
(0x1abc8da027,0xbf80790),
(0x4e756766b5,0xc100830),
(0x11628ae,0xc180380),
(0x36745b602f,0xc300830),
(0x15e46b0,0xc4810f0),
(0xde4470,0xc5810f0),
(0x1ae9a726d5,0xc600780),
(0x2f3ad39,0x63404180780),
(0x2b84d5e46d,0xc900790),
(0x1b7c8de027,0xca80790),
(0xd3a,0x1a803c01970),
(0x179d,0x15f81970),
(0x273a6d5,0x67004182c20),
(0x2e7517668d,0xd180830),
(0x2e71174919,0xd302980),
(0xdaa26f,0x69c03c01970),
(0x11e4490,0xd4010f0),
(0x1ef88f8,0xd680490),
(0x6f86b3a35b,0xd780830),
(0x1d695b68af,0xd901a40),
(0x2b837c2b9d,0xd980830),
(0x5675ab60d7,0xdc80830),
(0x4df45aa02f,0xdd01970),
(0x4df51aa68f,0xde01970),
(0xae8db646f,0xdf00790),
(0x26b913d,0xe200410),
(0x117a,0x71c161810f0),
(0x37855be8af,0xe401a40),
(0x3688f6027,0xe580790),
(0x1139,0x9801e008001d50),
(0xcf4,0x3a008001d50),
(0xf39,0x14e01d50)]
private def learned3 : Array (Nat × Nat) := #[
(0x137c,0x14902d70),
(0x3508ea027,0xeb00790),
(0x36726baf37,0xeb82d60),
(0x273a0d5,0x76404182c20),
(0x26b1159,0xed82d50),
(0x1b511e6691,0xef01d50),
(0xd14,0x77c0ea81000),
(0xd1a,0x30c16102de0),
(0x16fab7a,0xf002c30),
(0x5784ebe477,0xf280790),
(0x36722baf17,0xf301000),
(0x2b84a2027,0xf380380),
(0xf3a47b,0x7a404180790),
(0x4d6d66e8b5,0xf581a40),
(0x4f42d5,0x7cc03c01970),
(0x11d15e64b1,0xfc81d50),
(0x2b6a276af3,0xfd01d50),
(0x15e42b0,0xfd810f0),
(0x37c319d,0x7f004182df0),
(0x3408e2027,0xfe80790),
(0x367cdb646f,0x10000790),
(0xdb46d5,0x10102c20),
(0x22fc8f2,0x103010f0),
(0x1ad08d84f3,0x10381d50),
(0x11766ba,0x10401a40),
(0x2b38d5a,0x82c16c01970),
(0x2b5cd5e46d,0x10800790),
(0x1e744f6029,0x10880830),
(0xda86d1,0x10b02d60),
(0xd3c,0x85c16c01970),
(0xb40d6246d,0x10c80790),
(0x2b7a73ab3b,0x10d00830)]
private def learned4 : Array (Nat × Nat) := #[
(0x1b515ea8b1,0x10d81a40),
(0x2b7d35c,0x10f00410),
(0xcfa,0x88016102d60),
(0x2b88de027,0x11080790),
(0x1b508dc4f3,0x11101d50),
(0x2b8135c,0x11180410),
(0x1738ad5,0x89816c01970),
(0x2b6d15e26b,0x11381a40),
(0x378338339d,0x11402c20),
(0x2b5d15e26b,0x11481a40),
(0x1b3913d,0x8b00ea81000),
(0x2b7d15e26b,0x11681a40),
(0x9aa24f,0x8c403c01970),
(0x6f86b3a75b,0x11a00830),
(0x56866b6f37,0x11b82d60),
(0x37c0f7c,0x11c00490),
(0x1b6c8de027,0x11c80790),
(0x8f44d5,0x8f003c01970),
(0x4d6de6e2d1,0x12082d60),
(0x23d4d2246b,0x12280790),
(0x1b7cd9d,0x12300830),
(0x35695acb19,0x12482d20),
(0x5742d5,0x93003c01970),
(0x5704eba477,0x12680790),
(0x37c2f9d,0x93804182fa0),
(0x15e68b1,0x9440ea81a40),
(0x4efde7a6d1,0x12902d60),
(0x1b7a73a73b,0x12980830),
(0x11e4690,0x12a010f0),
(0x2b3935a,0x12a80410),
(0x12b8d2246b,0x12b00380),
(0xeb86d5,0x96016c01970)]
private def learned5 : Array (Nat × Nat) := #[
(0x3682fc337f,0x12e81970),
(0x914,0xec020825e0),
(0x514,0x140825e0),
(0xb14,0x151025e0),
(0xd36,0xcc0cb825e0),
(0x1159,0x16e025e0),
(0xcf6,0x29c16b031c0),
(0x1e716fa8b9,0x13001a40),
(0x26bd19d,0x98c02080830),
(0x6f85b3a6db,0x13500830),
(0x1abd39d,0x9ac04182c20),
(0x3674db646f,0x13600790),
(0x11f28f2,0x136810f0),
(0x5e4030,0x137810f0),
(0xd18,0x9c816a81970),
(0xd1c,0x3414c03260),
(0x1aea2766f3,0x13a01d50),
(0x44ed1e66ae,0x19402bd104249e457f081b004425c49468079032e01e00ea81a40),
(0x4d6cd2246b,0x1d406142c2c94b925e0),
(0x22b6d9d1681b41164af2,0x2360c8c4ff087d05ec090c15e02b1107204e8487831d0),
(0x9adce748de027,0x3040450b1305b22b0496d825e0),
(0x3dee6b62d447ca2d8496b3a,0x1240233211828c812f825e0),
(0x1b3ead436a23d4d5eadb,0x590076081112ec027023cc4ea81a40),
(0x36a13d5b3a6db,0x2b705f80188991827c0),
(0x4d76b7e8af2799b58496b37,0xfc012c04ec015c8ea81a40),
(0x7becd76b7f39d457a3e49e624b,0x139012c0cb494412b9117a20641980230065e0080424029b15f8234052392f803c200480e5091f02884c884d2031c04bc0b0c16b02c20),
(0x1ef735dadf91be6b4027,0x9d805e820a220e4b0495c084710722be000901e101420af453e823000b00728462831c03aa097816b010f0),
(0xf7b16a1ac26b4b36,0x83801e217a406403c825e0),
(0x7bdacdeb3aad426a1b51abe46c35aace84986b0,0x38a009c56e8022008402d0d420acd064008c88680906356a015c90a12c120544bf055b8a5c018e253c48392bc151a21e40d201d50),
(0x37c0b37aceab509a86d46af8b408d86b559d12649ea2d6,0x18402bcd900284120c6ad416682c1247e2874015110310fa00484421109148604d017c0a97056220e404e08472668001c48f830705e8044887f806f04f401e412f010f03480754161831b0),
(0x97b9ce9265ab46b1,0x5408fc03e808424860a5c15888390138211c991096200d80bd008912c400f2043c0d201d506360b5804182c20),
(0x6f8166f59d9ce91b0d6a499,0xf6017803fe062812c81b025900a8441508222428251047188d0057a241c8348b3605322cd4002806f04f4047c183828c05560b101488b2212c401b01468ab9163201e40ea81a405ac020c16102c30)]
private def learned6 : Array (Nat × Nat) := #[
(0xf7b9ce91b1ab46b0,0x3d805e00ff818a04b206c096402a11054208890a094411c6234015e890720d221b014602c406442a3458c807903aa069016100830),
(0x3ded66f39d2361ad4930d5a,0x320020c6308960910b317600a8841087d03fc290c1588839008e4ce0191096200d80bd008912c400f2043c0ea831b03480b5804182c20),
(0x166f59d1681b411640d035a92601acaf2,0xc2064002bcc831ab502122a1056090112176020843e82430562234801c810f0),
(0x166f59d26a1ad49300d647c1ac08de24a,0x2100b436400adc4831ab501326a1056090fc217601504f789d50),
(0x4e751f08f3,0xe2802715ba008814602c400f206900ea82c20),
(0x37c0b37acece748d86b5,0x67607c44d8018a114c4b201508b3c008e2ce8119105723de21441668339066e0ae448f83070556058803602f402244b1005602db063207540d2008305ac0c6c16102c30),
(0x3deeb3b39d236124892224b025bcdcd266b0,0x11a8320024260b8d400185336c65e00718acd057a28304ff833810d22af0436028d13aa0c6c04182c20),
(0x1ef759d9ce91b0d688f2,0x24301044ac441c8047267c06b04ea0a970382662812c831405900a844b1006c02244b100e8110f03aa097818c831b03480b5804182c20),
(0x1be059bd67673a46c,0x2e4070c4db09e4209c01a018182f72464215c8288338108e2cf056e802204764cfc15b80cb15de0cf4146891f060e0a3008912c40634069004181d5021e0c6c16102c30),
(0x1ef6b37acece748da8f3,0x15c119005105ee03405499247228845c459e082205180c8858882bc15ec258803601a40106075416b02c20),
(0x4bdacdc5a846d2489a4d5bc0265ad2ce849a2d6,0xb819009d4146a4178cf890bb11fe4484c03929414182af057b096204bc0c6418d82d60),
(0xdf0670166f59d,0x42023f217640a882f09d803a800b8990084221da6a645a1025c15ee0a0017912b8052647740d60a9706280b201508b41029e283055e0af6168005881910ac405560a30036002515200a20437827a023e0c1c03c825e0632075418d82d60584020c18e02c30),
(0x456e73a8f2,0x7740d6080b052e07d018a02a1108a2a30195811225e80b100b1006c00402c64041831d05840b5818d81a40),
(0x456d67739d,0xb505de07d0949800b12e220881a2032b02244bd00b102f725720b10146006c00402c7404181a403aa0c6c16b02c20),
(0x8b489da3cd5b64f3,0x3f00f81304161000c457e08c911640b904960105004403184798b2903aa01e40cb82d80),
(0x22d11e66af56d94604a26d4,0x310608076007e02052164054809792f3238c05c850701c31180279082702dd01f025e417f8022018c21e40ea82d80634065c0d203190),
(0x26b68b445781444dc028,0x1200bd993f20e0427c92f02d60),
(0x135b45a44ed1e6adb,0x4fc0030848138604dcd0711c615e62d20163829a01920d1c15b80e701962d1801100c616520b5812f031a032e0b6008781d50),
(0x9ada2d22768f3,0x22a01c84970af3126e0d200db8ab701ce0638482896a15c800d842402c70534032400c089d2224027051d82bc05d00d2401100c6165203e052f010f03aa0c6c03c819705b00c700d203190),
(0x97b046a2c4d62f37acece74494026,0x2060a640028336117648745488ad60),
(0x1b84dc4929ad8944d22f37,0x66059008a847c0006213a24fc18c82d60),
(0x5becd708f535b158abd491824a,0x49601ac08709332),
(0x7becd6cd5e04936d2be49262d5,0x22010113a0222c8a510ae059c01b092f031903480b6016100830),
(0x26b646b,0x2a903402af45628aa814f22bf840d802216282ca8413999703aa069003c80780),
(0x4d6d6326af27991bcdb4027,0x80808b208842cc177932c257029780d202980),
(0x3df66b6b19024a3e5b3a6af2799b6849739c,0x2ef0294411055d810110e6022c8ac80b3036e06748660b4f04bc069014c01d50),
(0x9ada3cd1f2af936d13cc49739d,0x800d14874832d0662a4e48820896023e0088183828c00d80a54944119d21982d3c0d202c303aa0b08041831c0),
(0x4d6d232b19024a3e5b3a6da279892e7386af,0x2f0054c2b1855d8acc060e25281601351a5de2110480888b216609780d202980),
(0x26b691958c81251f2af96ce9b689e624b,0x2b2034cd8381a114fc49ec17f095d103600884b89353004a4d2844590b306a40a840db819d21982d3c0cb807803aa069014c025e0),
(0x135b48cac640928f957cb6748de4f3,0x2202e244585a822fb23e00d5019188fc160820c455081d50348065c16c00790),
(0x135b4799b691f2051128bdf4496ad5,0x2140148984117e02284ce88d4136e234c82401a0034221189548025257a231041092c512b20ca4946827b04f22bf848b028c218c006c1a7825e03aa065c16b807903480b6016100780),
(0x1b3a6da58ca3e5efa04b125a2bc92b39c,0x26205760638039808b22b202cc0d202980)]
private def learned7 : Array (Nat × Nat) := #[
(0x9ada3e4496f7b45b22bf38339d,0xbdc1698b2d060041b016100830),
(0x9ada465b3a46f,0x14010a2aec42d8055017e0500045099d11a826dc5ab8b580090036489e11f4301625c441103560272425808f8205016e0a7855b80e7016a22045aa8247241827148d8821f0476454487e0add02244c1059188e010622a209a782a10348097804181d50586043c18e831b032e0b6003c831c0),
(0x26b6d9d36d22bc9ea494,0x500428abb10b6015405f8140056e039c066108a133a23504db8b4f0348043c0ea825e0),
(0x1b511e6491,0x620c100ec00fc01f021e40ea83190),
(0x4d6db3a6da457a3cc4a202f,0x358027243648ac8896023e07d0d4f08b5110221ccca292bb159c2a2092391c525ba0d3c10f835a009004f09060a3b2224402c4b88a0506b60bb40d202c3063a043c0ea82d804bc020c18d831c0),
(0x159c36d2be492a48c,0x2581838139352a492045989dc11166030921918e22244bb40d202c20530097803c031b0),
(0x26b6d9d36d22bd1e6251,0x183834e754e46284c08b59228a0bf047388b714c42d700d8835b06ba0d68024013c241828ec8058971148e471496e834f043e0448976828825840754087831c0636069012f00830),
(0x4d6db3a6da45780b8d688f3,0x177814a256e26c41af02dd069e0bb40b889a40),
(0x9ad9b508daaf2,0x614004857b12f8157800e412f010f0),
(0x4d6defa46c9ce2bccd6a6da,0x57008b320e4404023884425da069012f01d50),
(0x3df48d8ada57993d4db66d4,0x257020e4cbc42389d50),
(0x26b68f22360b555b4af3,0x22b00f6452444701011314250852d107035e60b9016380c906c40d840e089d4009002f809e131104182a84551819900960b201648b24118c2a3443612e6163209780cb82d80636020c16101000),
(0x135b5791b555ea27b,0x6b03c2492c8748a2e211a23e4d2d109f24f00bcc03d1ab404a02b1c0130b0905c8032407600d2059e23c055d00390638040004182d80348043c0cb831d0),
(0x56715e46d547a92305a915d,0x494001882f0ab70590005c4b688f90080094044e0abc05340b90064810005b0065c0d2031d0),
(0xaf236a8b515ea24d,0x7b03800a2811b122405622a1c06900b6158e0c6c0cb810f0),
(0x4d6d5e46d557a89337c0026,0x164006632da23e407481e131b8224c938124a12182ad0128089c15780b1c013083906120b90064836404f0040018e02d8032e043c0d2031d0),
(0x26b6af236a8b515ebbe0,0x3a801709b29ae511d206388f0990e169ac93c9b3827805104ba414d002616120b9006480ec01a40b3c4780aba00720d9812f031c05b0069008781970),
(0x15e46d516a2bd404f35b,0x15b819320dc412842401e2355a067c581005c250606ec9908ae516d00bb44d4818e221c293c87600d2059e23c055d029a05d2009841c830905c8032412f019705ea0b6008781a40),
(0xaf236a8b515ea027,0x3f0150820524b24adc058105922b60058d3c021210a2218c1829264162a2a401b48133249e4a3c8888a9a058820984d482e906120b9006480ec01a40b3c4780aba0072075404182d80348043c0cb831c0),
(0x15e46d5247892d17335a,0x870164015c03dc4b800f41a780424214441a030524b62990412931515200a3c8888ac411060c7818e01970),
(0x5791b545a8af5,0x4fc0ea086610bc6b20086904a133e2c080dd9321147a6da01b2036b022849c09250b6a06cc03b001308d2059e23c055d0039058e0bb458482e401920b5812f02f505b0065c0d2010f0),
(0xaf236abcdc04d35b,0x1f105cc0d311250af3137e01f484f8163127e00e404e0abc01c00a6816382e401920c6416b82d605b0065c0d2010f0),
(0xaf201301d84ecd5a78d89d04968f3,0x6400de81d10386270006588f523a647a08f7015411a40ac456788f0157400e418d010f0636075416c01a40),
(0xaf236a809a6b448c,0x5cc0bcc51b027010ee04504b31a5a06d62870cc5019905900a84425836e015449285218ab111920b1c12d882520c601444888a1214c82a40162094d00680c5454790181636040018c831c0106065c18f02d80),
(0x5791b55e6e026,0x2560874402013401764c484b5117410fa2dbc13d00cf10680c148278b1515200db41588aba0072038014792c4158e0aa805b0b1b01060b600cb810f0),
(0x579009c91a6d5,0xb009a00a2218c0610b1514c8251c09f98d132aa20484c5092e104c654444f0109161205a890689ab20fa2b9015502c41534044454790e0019202d85588aba00720a1c069008306320b5812f031b05b0065c18e010f0),
(0x15e402736b5674eb4b1b,0x109015e4044942081c059a042c46901fe157025c455d003905622c780d2010f0),
(0x579009c91b35a,0xbac05600c405b602e8532132011844dc815a8315152004488090af815824a8083e82f406e200e416b02d7021e097818d81a40),
(0x2bc804e48d,0x1880bac42809cd06e60c20809087d05f02bd01b8803905ae0b5812f010f0),
(0x2703711e9e6f35b,0xdf800632c624fc16b82d60),
(0x15891d091ed5a03b3c6c05a8f3,0x18f035407b805689d50),
(0x2bc804e24e,0xfb02aa0a901508b7601ca07a88a392e9055402d858480511222218c1090a6412b80b8013c0305251e496c412929005882c545ba801216d80b981798aaf15c80324099924f21ea04244d5928701a40b3c4780aba00720a68089024315622dd018d8319032e069016c010f04bc0c78041831c0)]
private def learned8 : Array (Nat × Nat) := #[
(0x15e4027,0x3f0150820524b24adc0581059202c6ddc0ad82780424218c182905114c82c5454803750266493c80908f506d80424573030903564bcc57202c41534044454790c90224090c5ba02af15622a1c06902cf11e02ae801c81d50106097818d819706380b600d2010f0),
(0x2bca6b46d5,0x2606120048172036f06e0232401c837804bc065c16c010f0),
(0x113c24c93d1abdbe0,0x1020008233c53d02d60),
(0x4588235e6e46f01b25f677e6d7,0x19000100f1133644088a4082a30e221e416b01a40),
(0x2bc9ab42d5,0x29407f80cd810b247e4dec03780cf14f4030850782ca204a499056702b220d841c44b88aba052004d003e824302244ac457a02d10394404857c0b79051020e41598af115860b600cb82c201060b5812f010f06380c6c0d200790),
(0xd5a4591accd326d6,0xba813d08c220de242cd1f9ac30),
(0x2b3a8b22379acdac1be1,0x2f806b8c19181525600b2803c83270),
(0x15e4d5a,0x83c030037b36f4433c53d037e02602094991001f30546df404210bb23fc220857b016206f80b440e5107d043a2048521813405f0244897a037905200a205598af115622af0038883906f001e416b025e03480c6c18e010f0),
(0x45891ba6b648d,0x61200981720012019204fc97a087d14bc065c16c02d60),
(0x15e46d7,0x5cc0d901b6081206e024481218b80062a014494d803905622de01bf825e03480c6c041810f0),
(0xf3724c94da2b9be0,0x1ca02c223a453d02d60),
(0x5795670a6c6da,0x52c0a9c06681ae12f827b4988038201880100428091b32742c188ff0b6011764208585031500242be041c8243022444441c082b116f00b5c18d81a40638043c12f031d0),
(0x2bcab38536,0xfe02f8274840412f917040b68571082336464e0c128087d05e807f85b008bb21042c2818a801215f020e4121811222220e041588b78064e01e418d81a40638043c12f031d0),
(0x6d6359d6ff7c2da0,0x7f017c13a420208891111064e0c6c0d2031c0),
(0x2bcab39be1,0xbe01ed235c646cc119385027421f412182f4060c47f85b00af915b42aec848038403ee20744968a1d16f009dc185031502680448958881215f024441c0803900f20978087831c0636069016b831d0),
(0x15e559c,0x176000a010000104678a7a070c0c0815d9090070802108fb88bb203a29dc041092d16140c54038881215f0287449a037800fa090c08912b110720bd0088838105ac0b5c18e010f0636069012f00790),
(0xaf2,0x6201b4153e0a38421800f04b62308412926410082d2c85d91fe11042bd8067896200de0b44081915704f40a400e5129905124a205598b8700fa08744090a4302680be048912f402220e041bf837805780ac441c82d7063c0b58161831c04bc069018d810f0),
(0xaf4,0x83018d83880),
(0x8b1,0x18883880),
(0x4be91beb3ab37ce0cefc93224d2499a64d26d5b,0x14a016503a00a0005c8a0a2384277414708072110003c14c821500de0c6418e02c30),
(0x670456ead5,0x34203d053d82fe106a006c03c01970),
(0x11bdb7f3bf12591ddabcad456ba2d167a6b5,0x5ac02d1152209c059c580802205ba03bc0159ae1201c0a180700ad803aa043c19301970),
(0x6d456a2b5c0508f3,0x301009c208816e81d50),
(0xf7b36a356a338ad6,0x38a009c56e8042048e232807698d020f206901c503880),
(0x168092cd5c8f2,0x7740d6081b152e0a1498a02c805422c640cb80780),
(0x8de6af7bdd6773822d5,0x49014815e408505c7820f05322990559115710d8411c4700a900510265c18e02c201060e200ea82d80),
(0x2b505a046b,0xc500111297104e675403c81a40),
(0x1ac0d5ead7138092c9248f2,0xf6017803fe062816402a11),
(0x2379abdefa02623bb57a77ead716a22d1b7e24b,0x70c0b910cb171a04b080989ec12ce27149c7082205ba0e4c0f890e3157a21a4579004711c02e480b100c61634043c0ea831905b0065c16b03880),
(0x46f357ef82b3a6d7,0x5c200ac40700ef2384274047e10bb245447c09ca030c14ae222c87992252064683c4a400ae0124041c9790391071e033c4129264109e2c8812e082a326a2a8014d904711c0253c582083114f4047c183829005102c98087831903aa069003c831c05860e2016c01970),
(0x1abc5a88f26ad1ac0da8ad6,0x21011f90bb272a01784ec01d400de00b893d029325700c805750907071e23409c90162018c2b2008f82c916482bc452f02c307120b600cb82d60),
(0xd5e8f2ace9b5cde646f,0xb201773064605495802ca003e6e5483c83270)]
private def learned9 : Array (Nat × Nat) := #[
(0xd5e2d44793568d606d4,0x1c9825903604e5c0718abd10d22bc810a0b9605422bc458c81d50),
(0x11e479d13701d95ae492,0x9a0b980018af313702968142918a04b20a844cc804b059007541c401000),
(0x56a23c9ab46d5,0x51c0aa881623924970134899412ac22381cc80ed00842c24173826410c600d017202aa058e0b1054790c9016c2a84552029005102bc458c838801060b600cb831c0),
(0x1abd1e4d5a,0x31402988d810d51722ae3c107802524c82ac88361398408e2e68148028815e223185508ac8023e0b245920b19032e0b0804181d507100c7016182d80),
(0xf7b6ad9ac15af59d,0x666055c1a18a99042a6a249440b1c0),
(0x91ad5b36a2b5c5a8b36,0x21405362a344b8001e2202006403c825e0),
(0x11e4d5b36a2b5c5a86af,0x1c980e314b20af44d8106915360bc810a0aa1108e275418c83880),
(0x9adab5493202f12a9b6a2b9be0,0x4801610576231484008e914f402109a7831c0),
(0x8f26ad9b515ae2d4,0xb20177333e29f843a939f0080299cd680865131006844ea00bb204a413c42312fb02ba2a309940abd118826c0010927b04f2296457f091600360e408ee8a8d073c097c5ce8162008a2a8c13402c803582d3c18a839c008e247c1648b2415422bd412f02c205ae0c6403c819705b001e016b02c3071007541c5031d0),
(0x349ce705766ae,0x9419409a1357a208493d827915fc206c0ee8a8d00f2065c03c03190),
(0x479356cda8ad7,0xc280ed09d413140760cd8129b04282e841870ace00d84e800d60b4f062a0e701508ac8023e0b24592084714bc0c6416c02c201060e200ea82c30),
(0x8f236a00ba6b646e,0x18501da13a826280ec19b025422b2012f03190),
(0x4791ac073a02e9ad9abc8def37,0x1c2017640bc8ff90cf14f40358141123a13a0239810c11a214b8262844901ce15d84c2018101da256c03cc405930a0278017047792a11590053c582083116320c9804183890710075403c810f0),
(0x23c8da8ad416acd6c92646c,0xbb038447fc91d08d601ae018481790e9119e29e8141121824b826885710b0201cc0738584032e50164d38ce08b631124041c82288ef25900b24592094f160820c44ea03a4074607740d60b4f05422b38051804716380c98041838804bc075416c0197063201e4087831d0),
(0x2d534cc570e6dbe0,0x230048823a453d031c0),
(0x11e42d5ace1abd1ea46d,0x16401c2667c553882c274c00d8820084f1480266c8fa1ae812942ad88228aa300d84604567034f062a0e2017a807905b00b08041831d0),
(0x479356cda82d5,0x4040a108d6216447fc12c83a513822d8c5d381d407480e8c0ee81ac169e0c5414c92ce02ae228c1508a680590011c44403a204bc0e2018c82d80638065c0ea838a0),
(0xf7d57cb67a2b8da001d8935efeb36,0x4c40771919250423a483098d713980bd418e025e0),
(0x8f256b3682b7fbe1,0x11f016413a420209c403270),
(0x8f236a2b58d5f35b47a89288d8adb,0x5e07084678a7a07540be443f9a3a175200b450c12e4115662ec92e09a211cc07384119b0805c42c0819728f31016411447792ee15922c90444014f160820c44ec01072124011c4e08ac8064c01e4041838803aa0c70087831d0),
(0x8f236a2b58d5f59c47a892805e46c,0x10c037c81f128e117649704748a7a03002c00996029521182aec5b098442080236492b8b6213e86eac04b01c1120e41145648b24108e212004e93150628053c582083113b00b20161025e0710075403c831d0),
(0x9ad91bc05eada56f0954932b3734cc570969be0,0x576020044802ec12c206d453b11c2119e23a453d004f15ee297c5740b880),
(0x11e46d456b0b52b388f5,0x54c0aec4b400e112c827b496603ad047421004421261303227d0c5d906514b82b00949901e356c4ae01d6014f157a2c1053e803110b0062002f09d8013a411455182c8062807740d60b9202c40a8444403150710097803c81d506380c6416b031d0),
(0x48c11b004c79e4becefc96824a,0x1781c213a022ec92c8b190),
(0x11e46b016a1abd5b624b,0x178018006280ff81f125422b200718abd10d22ad818c81d50),
(0x8f236a2b585a959c,0x23a075e29704678a7a029e28609d501a2160827384119aec261000c44d8025917600be444902da16040ad8079880b227801704ea0bae062a03bc82389dd03582e480b102a1111007541c4032600f20c64041838904bc0c7016b010f0),
(0x9186ad9b508d559d59bcefc04c24a,0x14f04b84c105c5a031110846c005d9259135829e81a1928923aa0e2003c83190),
(0x11e46b016a1a4cd5f59d06b46704e024b,0x50004844db198532f008d44c501ff03e24a8456403190),
(0x479356cda846c,0x56e0264c5a12b503de2a1056091d013600ec852c8bb30084233c4718a64109e2af45a0086913ba06b05c901620542222014492cd05200ccc1440bb107440ea0023891f05922c9058c81d505860e2018e02d60),
(0x23c9ab66d4,0xb819009d4146a4178cf890bb11082484cb2928005282a4c95c03b400de09e814c8289276207740d60b9202c40ea004403a205422b201c4825e06320b0c16b031c0),
(0x23c9ab624b,0x11c062843d9a5a25e608ac173094910bc04044ea0142103624fc8ba1a8520cc2a845518199009609a016402c705c8032418a805122222ed418c825e032e01e016b008306380b601c501000),
(0x6d524c94da2b9be0,0x1e102c223a453d031c0)]
private def learned10 : Array (Nat × Nat) := #[
(0x11e4d5b01312bc4aa27a,0x1c2059059089ed276e01004fa1a7531264114576897e362a01448888a5c15ce0aa805b0bb501764ed81c402d8032e0c70041831d0),
(0x8f26ad80995a88f5,0x23a020228ac4a1087b20e06bcc1dc0065117c0a8c06482c7062a01448888a5c15ce0aa805b0bb5011c09645db02a114bc0c641c402d8032e020c18e038a0),
(0x479356c04cad4,0x179809f04ea04fc09e01d41772023806482c7062a01448888a59176c0a8452e0ae7055402d85da82d60712097818c838805b0065c041831c0),
(0xd76ad5,0x8414682fe118c01e40cb82d80),
(0x11e4d5b,0x20206948a490ae01ba24408ea01ab26ea2ee844703bb04b22ed818a82e700a24b9015502c4157c4a6808888c9016c2ed41508aa404d00b201648b2414bc0c641c4008305b0065c18e038a0),
(0x11e4ad4,0xf4100894f141e00949820ab220d840c44b109e3062c4a5c95e82f403ea06b0050939a03ba4a8458a029005102bc4465097127364ef00ea8388032e0b08041807905ac0c640d2031c0),
(0x15aa027,0x2fc056e2bec5718916057c0eec4cb82d80),
(0x8f2,0x516014c0d8038c1084296455e8abe004a4990542827917762a3080d83bd05200a205788bbc05900a8458c819700f20b0803c031c0),
(0x2b54db5be1,0x8100d608951130467c53f087522ba256802789f1261c068453d802525184ca486301f016b60af81dd8bbe055000a08d002a9058a2bf855e8a7910360a6017a807900f0065c0ea81a4077e0c6416c02c20),
(0x2b54db535b,0x356056e039c066119d136e234c8ac83070780071495401a005520b1455e8a7915ba07c05ad82be07762ef80d08a7b003600949461329218c0bf85df810f03aa097816c0197058401e003c81a40),
(0x15aa46f,0xa2805d124602e04299a6e242a2c545e0811f060e0f001458ad011102ef81320abd14f22e3058701a114f6006c012928c2652431817f09d505860efc16c0197058401e003c831c0),
(0x15ab59d,0x1380fb081013dc014c1328215106a02205c6082525ba068015482c515fc2af453c881b024629905461329218c07c80e188cb15f80f081df02be07762efc0cb831a021e0b60161007900f007540d2031c0),
(0xad5,0x148085017e01200c20920108c4c541e1808a11a826dc4699159053c2adc073808115f80f080e292a803e026801ad82dd0552068455e88c4157c0b14412932924f609e45df03bb15fc245814610c60036097808781d5077e065c16b81a400f20b6016100780),
(0x8ae,0x440efc0ea83c40),
(0x46b,0x4e069003c83c50),
(0x68e,0x3c00d203c50),
(0x6ae,0x5c40d203c50),
(0x8d5,0xb3c16c03c70),
(0x918b196d02ce2b7c79c,0x6300a7448d10b132c040fcd8f82ac149027704d2025e0),
(0x237092c96024c,0x127829a03a60bf095b88c714b8065c0ea83c90),
(0x46e0351a404dc6d4,0x3c8070c15b80cb13e44bf0087831a0),
(0x9ce2be4daa02745944f0498b3a,0x84c0f1197c128e067c4aa8a83064226ec8970b07113c04244a888ae31664a681768b0905c8032418c82f5078a0a6016c01970),
(0x4d6cf3a06e13713d49188b4,0x454039092e15e624dc1a402b701ce06dc496118e178a043c12f01d50),
(0x6d5125893496a4f3,0xe807b999f164226ec9838a43115c62cc91b123d34e66b981798a5a009e274c0829ac415da2b900648132000245d096382f505300c6c0ea83c907140f1416c01970),
(0x36a892c49ab36,0xf9013e43a4179807a33c269cc06b88ae053c22d44408bcf03980324162080122e84b1c080008306380c74087825e07140f1416c01970),
(0x9ad91b8daa24b,0x10701c3138c2bcc5baa13c0690012047380cb179c44b097283d0079605d094d02c705c80324173803610302c681e2838904bc043c0ea838800f20c7016c01970),
(0x6d547cc57126dbe0,0x1e1020823a4583831c0),
(0x56708dc6d5,0x51c0aa89e2225c284c04f010912a225f043691ed25060c845e9024b2080217c40b9b25032224f88a48901134a4f340d5904f126c0ba051782b7148e40c0cb5120d16ea281442a119813e00f4418480ad15c800d84bf1aed15882a680648018162a0c641e28298063a075412f03c407100e2818d83bf00f20c700cb82d80),
(0x9ad9b50a3025123d6f85676adb,0xf40f28139806133980a94972880c24864d1d83f193830602448863814f1612020c18e025e034801e01df83c8078a0e200ea831b0),
(0x4d6cda8518128bdf48f5be1,0x1af032104ae2f500570295148e471496e83c5077e0b081c503c60),
(0x9ad9b504a2d9d,0x120197913c26bc602c52f0389078a0efc1e400830),
(0x4d6cda8518128bdf62b847a,0xa94030924321d220c05ea811222706b945a3b25707ac091c8e292dd06380f141e403bf07140f180d2031b0)]
private def learned11 : Array (Nat × Nat) := #[
(0x2b3846e,0x7940184d2192e411ae22c85eb82e510184d1d83f193835c4295c1eb0205053c291c95b80cb116a22044e292fc06b60b7408913d3062a0c701e281a400f00efc1e4038a021e0c741e3031b0),
(0x5671b384f2,0x18415293ca10ae603092192e4168ec1f8c9c18b217ae095c10282e2153c2adc06588b511022c5414d8af102244d6c12391c525ba03805ec031c034801e01df83c8078a043c18e838a078c0b600cb831b0),
(0x56709e6adb,0x1841e50aa520ae690c8a908b2125e47c05720aef2610073843f1938356c03cc54d8af102244d6c0700bd8063806901e282d807900efc0cb831b0),
(0xace3670db4027,0x22816c899e107807b44cf917c235c646ccff081a35702c5409d0912260401b49838a5737b40f6412391c525ba03805ec025e05ea01e41e4038a078c0efc16c019705300c7418d81a40),
(0xace367116a6da,0x6b80be09fe133e252881612ce046607c05ed835b03620c081838a57348e471496e824300da4f681ec811221c02f601e402f505b00c6c0d2019705300e281e303bf0),
(0x5671b388b5,0x233014627c05410b0801cc0f701ad81b1060e295cd2391c525ba090c03693da07b204488700bd8032e0b6018d81a405300e281e303bf0),
(0xace36704966db,0x1f1012a028c4ac1a8213a42020873002335362bc40d8830714ae691c8e292dd03582544436911221c02f6017c89cf32022f741ed03d90632065c16c032700f209781e3031b03480a601c503bf0),
(0x5671b3824b,0xf68209312a49084f892ce14c2652816012ef140861105ef031503620c1c52b9a47238a4b740d6095110da4f681ec811221c02f600808bdd063a0c6416c03c804bc0f1818d81a4032e0a601c503bf0),
(0x2b38d9c,0x1ed830823e00f7c1ad80e017b00efc16c01970),
(0x2b38027,0xf6817c233c69c4c45090915b2265896a0aae006e29fc0e60307123661109b0a9fe15de4068da82b2c257024e84891323156e2f585f000e017b00c5412f019701060e2003c83c805b00c7418d81a40),
(0x2b39be1,0x4a812633da4b301309aa615804bbc5049844148424044f8923333020a9c0d60b59256e2d741ad01bf17ac2c5412391c525ba0c8c5f001f017c20d6c0700bd807900c7412f031905840efc16c019707140f181e282d70),
(0x159c,0xd7c0220abb020221cc0459159015c0c1c1f1035203e02f841ad01bf156e2f585918be0048e47149ad82dd01c02f6018a83c5077e09780d202d707140f180cb82d80),
(0x15be,0x15983e30),
(0x135b,0xa2018e03e30),
(0x113b,0x14803e50),
(0x23e5ef646d,0x10a052822a414c828001a02a4c979124723480f8c1e4038a0),
(0x69023601a84d86b4,0x3c8070c15b80cb12e44bbc087831a0),
(0xda8f7bce0cefd67ad5b,0x798080c54700b907d00614827007410482428454828005a62b3414c800f07ce071496e81a407c60f141e303bf0),
(0x6df892cdb5be0,0xb405ac1f403cc12a447b05caa167171c285042b00d007d2004c44590cf115c013c5a00be7068642f408f8307048e471496e82ed05b00f201f183c5077e0f100d203e607ca0b0c1c503c60),
(0x1b7e24b36d35848d8ad7,0x15202d6422c82d10b307d00f3052191ec103e259c5c70a1410ac044896e82ed052a2fa816c01a405300f2003c83c5077e0f10161031b0),
(0xdbf1259b69ac246c,0x7c08582fc13fc248c18680ed37d60a240610aea07d40448976807907100c6c0d203e30),
(0x36744966da,0x133001f23582bf04a88923061a03b4d7913ec046a27c495902b025940a2417503ea02244bb41860879078c0e201e40319032e0f8c0d2031b0),
(0x3ded5f246d,0x11105ba41440e288d017ce4bc898e03bf07c6020c1e303c80),
(0x49646e7bdabe63386d5,0x1bd0320470c4f7011722462adc065899a026c45b84c3899427960340173805110c600d01550111151e42d858d03c9077e0e2808781d507880f141c403e301060b6018e01970),
(0x1b3a24b,0xe802a4166828001a021a0c2b1bcc338a4b741f7826416802fb805e8001223e05d0983827c06424c8c1f682c307140f941f303bf078c0f141f181a40),
(0x36a009c8ded5b,0xfa4067881315a2015c9a19332417a047c1838289248e471496e82a023480f8c1f283e405860e281e303bf0),
(0x4946d4,0x1840ba80859b0713fc247c58680d037e2085095012fc156e2ae0523920513e007149ad82dd02244b0c1e4038a078c0efc0d2031b0),
(0x24a,0x68024722fa647c02a130f060e02b457e8851160a4aa80f0931712222a3c85b0bf203302e281e282c303aa0efc1f1808305b00c701f201970),
(0xd9d,0x1f803f30),
(0x139d,0x8016103f40),
(0x113d,0x18103f40),
(0x119d,0x9901f303f50)]
private def learned12 : Array (Nat × Nat) := #[
(0x19c0,0x941f303f50),
(0x6d5,0x3ef023e00049838174260a4b1c14790e007ee0fcc161838a078a0f8c0cb82d80),
(0x8b3,0x2240c6c0d203f90),
(0x691,0xb741df83f90),
(0x8f8,0x7141e303fb0),
(0xaf8,0x91c1c503fc0),
(0x1ab4ad7,0xde8190238627b80f21123156e032c57e019a072a861c431830520680b2c836824322ce285042b031a07920efc1fd83f7021e0fe41c503e307900f14041829807e80fe81f981a40),
(0x1ab4ad6,0x1f002a099804a9235140867c48191ab205940bf04d60b071246054448f88ed361a0340dfe838805860fe81e303f907c6065c1f9831907e80fdc19380790),
(0xd5a,0x1ff83fe0),
(0x6d7,0xa2020c1f184000),
(0x1be1,0xa241f184000),
(0xf7c,0x18384020),
(0x13be,0x33c1fb04020),
(0xf7a,0x47c16184030),
(0xb3d,0x1f483f9080a0fe020004040),
(0xb36,0x17a0f941fe84050),
(0x8b4,0x26100c1fe04060),
(0x0,0x570802069020384080)]
private def learned : Array (Array (Nat × Nat)) := #[learned0,learned1,learned2,learned3,learned4,learned5,learned6,learned7,learned8,learned9,learned10,learned11,learned12]
private def unpackLiterals : Nat → Nat → Clause
  | 0, _ => (0, 0)
  | fuel+1, w =>
    if w = 0 then (0, 0) else
    let c := w % 8192
    addLiteral ((c - 2)/2) (c % 2 == 1) (unpackLiterals fuel (w >>> 13))

private def premiseWord (i : Nat) : Nat :=
  (premiseWords[i/32]! >>> (32 * (i%32))) % 2^32

private def learnedWords (i : Nat) : Nat × Nat :=
  let k := i - premiseCount
  (learned[k/32]!)[k%32]!

private def database (i : Nat) : Clause :=
  if i < premiseCount then ofLiterals (premise (premiseWord i))
  else unpackLiterals 150 (learnedWords i).1


private def exceptional : Array (Nat × Nat) := #[]

private def lookupUnit (j k : Nat) : Nat :=
  if j < premiseCount then ((premise (premiseWord j)).getD k (0,false)).1
  else (((learnedWords j).1 >>> (13*k)) % 8192 - 2) / 2

private def unpackHints : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | fuel+1, w =>
    if w = 0 then [] else
      let idx := (w >>> 4) % 2048 - 1
      let slot := w % 16
      let loc := if slot = 15 then exceptional[idx]! else (idx,slot)
      (loc.1,lookupUnit loc.1 loc.2) :: unpackHints fuel (w >>> 15)

private def hints (i : Nat) : List (Nat × Nat) := unpackHints 500 (learnedWords i).2

private def checkStep (i : Nat) : Bool :=
  let p := database i
  let parents := hints i
  parents.all (fun j => decide (j.1 < i)) && unitPropagate database (p.2, p.1) parents

private def checkWindow (start : Nat) : Nat → Bool
  | 0 => true
  | n+1 => checkWindow start n && checkStep (start+n)

private theorem window_sound {start count : Nat} (checked : checkWindow start count = true)
    {i : Nat} (lo : start ≤ i) (hi : i < start+count) : checkStep i = true := by
  induction count with
  | zero => omega
  | succ n ih =>
    simp only [checkWindow, Bool.and_eq_true] at checked
    by_cases h : i = start+n
    · exact h.symm ▸ checked.2
    · exact ih checked.1 (by omega)

private theorem derived_sound {h : Coloring} (hp : Packet h) (ha : Anchors h) (hc : ¬ CupCap h)
    (checked : ∀ i, premiseCount ≤ i → i ≤ finalIndex → checkStep i = true) :
    ∀ i ≤ finalIndex, Holds (value h) (database i) := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hle
    by_cases hinput : i < premiseCount
    · simpa [database, hinput] using premise_sound hp ha hc (premiseWord i)
    · have chk := checked i (by omega) hle
      simp only [checkStep, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at chk
      apply rup_sound (hints := hints i) (database := database) ?_ chk.2
      intro j hj
      exact ih j.1 (chk.1 j hj) (by have := chk.1 j hj; omega)

set_option maxRecDepth 10000 in
private theorem block631 : checkWindow 631 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block695 : checkWindow 695 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block759 : checkWindow 759 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block823 : checkWindow 823 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block887 : checkWindow 887 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block951 : checkWindow 951 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block1015 : checkWindow 1015 18 = true := by decide +kernel
private theorem allChecked (i : Nat) (lo : premiseCount ≤ i) (hi : i ≤ finalIndex) : checkStep i = true := by
  unfold premiseCount at lo
  unfold finalIndex at hi
  by_cases h823 : i < 823
  ·
    by_cases h695 : i < 695
    ·
      exact window_sound block631 (by omega) (by omega)
    ·
      by_cases h759 : i < 759
      ·
        exact window_sound block695 (by omega) (by omega)
      ·
        exact window_sound block759 (by omega) (by omega)
  ·
    by_cases h951 : i < 951
    ·
      by_cases h887 : i < 887
      ·
        exact window_sound block823 (by omega) (by omega)
      ·
        exact window_sound block887 (by omega) (by omega)
    ·
      by_cases h1015 : i < 1015
      ·
        exact window_sound block951 (by omega) (by omega)
      ·
        exact window_sound block1015 (by omega) (by omega)
private theorem finalEmpty : database finalIndex = (0, 0) := by decide +kernel

private theorem anchored {h : Coloring} (hp : Packet h) (ha : Anchors h) : CupCap h := by
  by_contra hn
  have contradictionClause := derived_sound hp ha hn allChecked finalIndex le_rfl
  exact not_holds_empty (value h) (by simpa only [finalEmpty] using contradictionClause)

end OMA.CupCapBranch
open OMA.CupCapBranch in
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1.H2 := by
  intro g hp hyp0 hyp1 hyp2 hyp3 hyp4 hyp5 hyp6 hyp7 hyp8 hyp9 hyp10 hyp11 hyp12 hyp13 hyp14
  apply anchored hp
  refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ ⟩ <;> grind only
