import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
  h 6 7 8 = false ∧ h 7 8 9 = false ∧ h 5 6 7 = true ∧ h 8 9 10 = true ∧ h 11 13 14 = true ∧ h 1 2 3 = true ∧ h 13 14 15 = true ∧ h 9 12 13 = true ∧ h 2 6 12 = true ∧ h 12 13 14 = false ∧ h 6 9 11 = false ∧ h 9 11 12 = false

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
  | 17 => [lit 1 2 3 true]
  | 18 => [lit 13 14 15 true]
  | 19 => [lit 9 12 13 true]
  | 20 => [lit 2 6 12 true]
  | 21 => [lit 12 13 14 false]
  | 22 => [lit 6 9 11 false]
  | 23 => [lit 9 11 12 false]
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

private def premiseCount : Nat := 791
private def finalIndex : Nat := 1331
private def premiseWords : Array Nat := #[
0xca434101074f84f0a2c8e0f0e86522f01f74a8d0014e847010a842d1708d8700e8c522f00170ea814eada90152ad87012ead85010ec522f16f4d88f1692ba6f1678da4f0175302d0018ca4510a8d2700ea8d4500128642d152ed85008624a101086d25000000001130ad8501db52ece0152860d0170620d010e862d0175086d,
0x130eab0ca8420e01730a8d08642a0f1714f86f170a9a6f1fcc420e1fb94c2e10ecd25001fdb6ed1524b8300a264e0f001b966a0170ea4d0014ec090e86d8500014e6471750d89001fdb70d10b4d88f1fcca64e10a8d250001952a50ea4d4300019530c01752ead16b4f88f01750a6d01b8c42d0172642d0175262d106eb24f,
0x1fd930d00170e880864ce100e6a522f150cb84f001730eb01750a2d001db8c916b93a8f062cae0f1508d87010ead2501db8c20e0842d2101694b86f0a846c100864ac101d930ece10f4b84f01b92ead16ead8701714986f010a642d0e86d450175dbf2f00ec642d16b91a8f01fdb72d0170820d10ec926f16b4d88f0e42d410,
0x1d4c842e16b51a6f16e8d8501930ec2e1b72c80e1fd4842e106c924f10ead290170ed8901fcc864e00ec842d1db52cae01b9086d016a840d082cae0f1db8820e10ecb28f01752e6d1686d85014ca420e170ed870172ad85001750ead01b92e8d000ca6450170e20d001930eb0170a62d10ecb24f0010642a0174e86d0e6a520f,
0x62c8e0f1af93caf1cca864e00e6420d0a864e2f1fb94c8e0000001312e4d8301db2ec8e00eca20d016e642d106a522f00170c650864d410001db8c70ca694500a284e0f0150842d175b9f2f010ea42d01fdb68d0012a86c172cd8b0016a842d001972c9010e420d00000003152ad8900174ea6d16f8da6f1b752c0e106c522f,
0x14ca864e1b2b5c900014ca470170e84d000ea86c0012e62a12e494301aeadc900000001201b90e8d1506d8500170a82d16b53a6f0152642d0170ea8d0170a86d1692fa6f0152c42d1fd4420e017530ad000e842a001fd8c710f4d88f1ca8420e1b2edc90010a420d1d4c420e17193aaf1072f44f0152a42d001b9525082a4e0f,
0x1fb92ad01b90a6d175dbeaf1072d44f1d95242e0016e8661fb9460e10ea522f1970ec0e000e860a130c582f0016ea6600000014152ad85010ae926f00ec820d0170842d1b8dde9012a4d4300172e42d0a72f44f00152ecb01fb930d10ea926f08264a0f12e4d43012ecb88f19752ece01fb8c4d14ca842e0150ea4d1752d890,
0x1752a8d00ea420d01b9308d00c8642d016c642d06284e0f1718fa8f0ea4d41010ac926f10f4984f16a6d850000c8647000000170e8a522f01b90e6d1712faaf0a6c8e4f1d4ca64e1524d830175dbeef00174ea617193a8f0e64d4100012e86c0a842c1010f2d44f01752a2d0a42d2100170a60d16f4d8af086a4e2f10e8d250,
0x1aea9c500c42b4101092b44f1fcc842e000000111068522f086e502f1950ec2e1daea42e150ad85001fd950d10f2d48f170e986f1fcca84e0194e86d1b28bc501b28dc5001f7506d01750e6d0170e82d1db2ec6e0a92f46f0170860d0014c64701fb926d150ed85010ecb26f1b8edc9010f2b48f175d9f2f1074d84f170c986f,
0x1b90ead0842ac100c42941010b4d84f1528d870172d58700a26520f001970eb1712fa6f10b4984f01fdb66d1fb94ece0170862d1db9464e126c984f1086d85010f53aaf172c9870001b950c16b4d86f1fb8ca2e108cb26f150ed8b00ea6d8500a64320f001b96ea1972c60e1d92640e166cb84f10f4d8af00192c6b0012ea6c,
0x1f7530d08642e0f1752d8b00a4c8e2f152cb88f130ed89000170a681092f46f0170e42d0174a82d00e8420d1b52dc90001730c61286d85010f4d84f01fdb30d1952ec8e0150ea8d084c320f152e98301b2edc500172e86d0e68522f01752a6d086eb04f0152ca4d01752e8d00eca86d1072b44f16b93a6f130ed8501b70ec8e,
0x1b9306d12e4983000152c09086c2e0f0018c64514ca840e0175286d001db2e70086420d1b295c501fcca42e16b2fa8f1714f8af000e8645086cae4f106e522f16f29a6f01b950ad170eb88f1db8e84e00194a491db8c80e10ead27001752e2d0862ce10106a924f170eba6f16f93a6f001952e50c84b430064cae0f1aa8dc50,
0x175306d16953a6f172ed8b0152eb88f0152ea6d01fb4e6d0a482c0f19730ece19752c2e14ca640e0a42d4100012e6450006420a00eca84d084cae2f14a8d8500170642d1b8fded00150e86d0a68502f0016a86800152ca910ac522f172d58900a648c101b2edcb000170e68172ed8501714f88f150cb88f0150e84d1db2ea8e,
0x1fb94a0e16b29a6f170eba8f1ae8dc500014c84917193aef150c984f0a86ce50130eb890170eb86f0012ea2c0a64d41010a6d8500628520f10ae522f170ed8500e26520f001b8ca70a8c4e2f00ea842d1fb94cae01fdb50d0ca47410062a4e0f00eca42d0150642d1fd9242e001b752b1970ec6e16f4b88f16753a4f10a8d870,
0x12a8d850000ca84b00192c89010ea84d1db52c8e0e84d4301d4ca42e01b9508d10f4b88f1db9484e0eac522f10b2946f0000000212a4d830000c86450152a86d16ead8500a84ce300e28520f0a6c4e2f1b94dc9010a8522f000000000152e84d16991a6f00e8642d001b0e6a1064d4100c86b450042c8e0f174fded00a862c10,
0x1b8edcb01db8c86e1b2e9c501db8ca4e00194a290a92f44f12e4b83000172c670018c8471fca864e0152e42d0152e86d172cb8901930ec6e1b2f5cd016b8da6f1db94c0e0a64300f16b2fa6f001972c7108a522f1972ca8e14c8640e010e842d16793a4f0018c647130ad8700e84d410152ed8900a84d43010e8522f0ca49430,
0x1750e8d010a862d0ea6d4500a86522f0152a62d00152c8900a8642d15249830001b96aa16931a6f1b2adc50150ed8900172a86d1dac864e1950ec0e0000001510a6d25012c8d65019752cae0018ca4712ec984f0194ea8d1b2ebc900173086d1db8a20e01750a8d000eca4c170f9ad00170e62d0ca8620e0a86d2500170a42d,
0x1b970a000ec42a01fdb6ad01b930ad1750d8700a6c2e0f1752d8700012c6470170e60d0c8434100a84ce100175308d0106420d1308d87012ecb84f001b9308150e984f0a62ce10108e522f170ed8b001750e2d0174a86d108eb26f016a620d0a86d850086c4e2f12a558300a428c1016f53aaf12ead8900150a86d0c847410,
0x1b8cbc90042cae0f16b8fa8f106e924f014c642d000a8647000eca68016a642d1fca420e170ad870000e642a0e64320f0842d4101db52c6e0108642d0170e86d0008642a0842ce100168642d0175082d1cc8420e0150a42d001753060a6e904f0864320f12e8d85000000016016e842d01b9530d1db52c0e10ecb88f152ed8b0,
0x1530a6d1526d8501718faaf0ca49410150ad8900c64941016731a4f0ea6d2500150e42d0012ec2912a8d41000130a6b150ad87001fb90ad170e9a6f1db90ece0ea8d27014e6d85016f53a8f1b2b5c500a86d45014ead8501db9480e1094b84f170ad890130ed87010e6d250001b930a1712fa8f001b968a00a6420d1ae8bc50,
0x170ea60a684e2f1b72ca0e1528d8500018864901fb8e8d0e86d2500a642e0f0a92d44f1b94dcb00a42ce10000c642a1930ec0e0e68520f0152ea8d001b974a1fc8420e1b52dcb001fb908d0170ea2d00130ec908264e0f10ec924f000a864916f2ba6f0166420d175b9eef130ed8b00ca874500826520f086a4e0f00ea642d,
0x16f8ba8f00192ea70019530a01f74a6d01752c4d010ea86d1cca420e01fdae6d1b95ded0150eb88f1b752c8e1b2a9c5010e8d2701b9cdeaf0ea4d830016a860d170cb86f1304d83001fb92ed14c8420e17591aaf1cca842e00ea840d1b8ddeb001b9506d1950ec8e00196c490a684e0f1930ec8e000ea6471b750ece0152862d,
0x1750d8b000192ecb16f93a8f016ea86d001708660152842d14e8d85001fdb74d012c642d0a64ce1001f7508d01f750ad1672ba4f0172ea8d1db8ca8e12a6d8501db8ca0e108c522f1db8c82e1092b46f001b9527010e642d001730660152ea4d1306d8500a86502f1952ec0e16f53a6f1db30ece12e558300174a60d00194c49,
0x17539ad0000c842a1672fa4f042a8e0f1714b88f166eba4f0014c429000a642a1698da6f1b2adc900ca6b85017593b0f106cb24f1b9d5ecf172d58b000a8420d000000040170ea6d1714fa6f016a862d10b2f46f1094f84f1fb94c6e12e6d8500e42d2101db972ce1072944f1b2ebc500ca8640e0a84d4100ea6522f0175042d,
0x170f58d0130ad89006284a0f1d4c864e10b2f48f1706d8500175282d00192c49170cb88f001fb948016ea42d1952ec2e10b4f88f1fb9482e0170a20d0128420d0012ea671308d85016f93aaf126cb84f0a864c301fb9420e001b8c87]
private def learned0 : Array (Nat × Nat) := #[
(0x135049c2f3,0x980070),
(0x13519e64d1,0x1c00070),
(0x2350d1c6f3,0x2180070),
(0x4e7e276cf3,0x2780070),
(0x13515e64b1,0x2a80070),
(0x1e72f18,0x2d80070),
(0x2b5095c4f3,0x3200070),
(0x1e76f1a,0x3300070),
(0x2b5115c8f3,0x3800070),
(0x23515e68b1,0x3c80070),
(0x44ed9e62d1,0x3e80070),
(0x2b3b35d,0x51009a0),
(0x2cea2fab19,0x52809a0),
(0x26b0b14,0x5680860),
(0x22d0d186f3,0x6480070),
(0x338113a,0x65009a0),
(0x93a276315,0x6b00d40),
(0x12d04982f3,0x6c80070),
(0x2efab02b59,0x6f00b80),
(0x3380b3a,0x70009a0),
(0x13511e6491,0x7080070),
(0x24ea2fa919,0x75809a0),
(0x3efab02f59,0x7680b80),
(0x2decd7246d,0x7b00d40),
(0x2274914,0x7f009a0),
(0x2b50d5c6f3,0x8300070),
(0x456de2e4f3,0x8380d40),
(0x338073a,0x84009a0),
(0x456d62e4b3,0x8b80d40),
(0x34e4daa06f,0x9300f40),
(0x2becd6246d,0x9480d40),
(0x1a69a726d5,0x9780f40)]
private def learned1 : Array (Nat × Nat) := #[
(0x246cd2646b,0x9880d40),
(0x2f7c77c,0x9b00b80),
(0x1d69a726d5,0x9d80f40),
(0x22764f3,0x50806a00070),
(0x1ce96fa6b9,0xa1809a0),
(0x277d13c,0xa880b80),
(0x24ecd2a46b,0xa980d40),
(0x236a2768f3,0xad80070),
(0x2b01358,0xb000860),
(0x1ce9efa6f9,0xb2809a0),
(0x1b515e66b1,0xb500070),
(0x8d4026,0xbc011c0),
(0xdb647b,0xbe00d40),
(0x2274714,0xc0009a0),
(0x1e724f5,0x61406a00f40),
(0x2569a728d5,0xc480f40),
(0xe30472,0xc8011c0),
(0x2d6d16e48d,0xc880d40),
(0x52026,0xca011c0),
(0x2272cf3,0x66407a00070),
(0x2b69e72af5,0xcf00f40),
(0x26b0714,0xd000860),
(0xe2c472,0xd3811c0),
(0x2b7d15c,0xd580b80),
(0x45ede324f3,0xd880d40),
(0x2c6cd6646d,0xda00d40),
(0x22ea2768f3,0xdc00070),
(0x3cea2faf19,0xdd809a0),
(0xd2046a,0xe3811c0),
(0x1139,0x1a581ca0),
(0x3ded5f24b1,0xe800d40),
(0x2ced16a48d,0xf000d40)]
private def learned2 : Array (Nat × Nat) := #[
(0x12504942f3,0xf100070),
(0xdb646f,0xf380d40),
(0x14e8efa479,0xf4009a0),
(0x34e55aa8af,0xf580f40),
(0x1af4d39,0xf680f40),
(0x22766d1,0x7cc00381ca0),
(0x22e9a728d5,0xfa00f40),
(0x11b648f,0xfc00d40),
(0x36722faf19,0x10281ca0),
(0x1228692,0x10483550),
(0x15b64af,0x10680d40),
(0x456de2e0d1,0x10901ca0),
(0xd1846a,0x10d011c0),
(0x11d116a28d,0x10e811c0),
(0x22ecd1a46b,0x11400d40),
(0x233b13a,0x118809a0),
(0x8e4026,0x11a011c0),
(0x26b0914,0x11a80860),
(0x2274b14,0x11e809a0),
(0x2f7cb7c,0x11f00b80),
(0x2b3935a,0x12200860),
(0xd3a,0x22007a02460),
(0xd18,0x5501aa82460),
(0xd7a,0x1ae02460),
(0x3ced1ea491,0x12380d40),
(0x26b1159,0x12503550),
(0xd3046a,0x127011c0),
(0x8d424b,0x128011c0),
(0xd2446a,0x129011c0),
(0x8e0251,0x12b011c0),
(0xd7046c,0x12c811c0),
(0xda26ae,0x12d01d40)]
private def learned3 : Array (Nat × Nat) := #[
(0xdac46e,0x12e011c0),
(0x2b84a2027,0x12f81d40),
(0x22f9b3a8db,0x13002110),
(0x8d8026,0x131011c0),
(0x227b13a,0x132809a0),
(0x1350de6471,0x13300070),
(0x1b6a2766f3,0x13380070),
(0x56752b6097,0x13502110),
(0x3d6d5ee4b1,0x13580d40),
(0x3d6cdee471,0x13780d40),
(0x233af1b,0x9c410881ca0),
(0x4d6ce6e475,0x13f80d40),
(0x16286b2,0x14000860),
(0xd6046c,0x140811c0),
(0x2b6a276af3,0x14280070),
(0x8f0026,0x143811c0),
(0x235091c4f3,0x14500070),
(0xcf4,0xa3000381ca0),
(0x22760d1,0xa5000381ca0),
(0x8dc24f,0x14a811c0),
(0x2b7ab3ab5b,0x14b82110),
(0x4d6d26e495,0x14e80d40),
(0x4df55aa0af,0x14f02460),
(0x55f62b2f17,0x15101ca0),
(0x22768d1,0xa9000381ca0),
(0x4d9,0xa981b780d40),
(0x456de2e8d1,0x15381ca0),
(0x3380f3a,0x157009a0),
(0x1b511e6691,0x15a00070),
(0x1f7c6fc,0x15c80b80),
(0x26b513b,0x15f00860),
(0x1ab64d7,0x16080d40)]
private def learned4 : Array (Nat × Nat) := #[
(0x277f13d,0xb1000381ca0),
(0x4d6de6e0d1,0x16303890),
(0x11c916628d,0x163811c0),
(0x44ece2a473,0x16400d40),
(0xe72718,0x16503550),
(0xde4470,0x165811c0),
(0x2b3b35b,0x166009a0),
(0x36751b628f,0x16702110),
(0x36755b60af,0x16802110),
(0x2cecd6a46d,0x16880d40),
(0x36755b68af,0x16902110),
(0xda846e,0x16c011c0),
(0x2f7d57c,0x16c80b80),
(0x3d6d1ee491,0x16d00d40),
(0x24e9efa8f9,0x16f009a0),
(0xcfa,0xb7c1b683890),
(0x11d15ea2b1,0x171011c0),
(0x179d,0x5ce084407a02460),
(0x3cecdea471,0x17480d40),
(0x117c,0xb805c02f00),
(0xf7c,0xdc05c02f00),
(0x137c,0x11405c02f00),
(0x97c,0x23005c02f00),
(0x77c,0x19c82f00),
(0xb7c,0x1b582f00),
(0x157c,0x1d202f00),
(0x117a,0x9001d483ab0),
(0xf7a,0x49c1d483ac0),
(0x97a,0x98c1d483ae0),
(0x77a,0xd01d483af0),
(0xb7a,0x8601d483b00),
(0x157a,0xa441d483b10)]
private def learned5 : Array (Nat × Nat) := #[
(0x16b4ad5,0xbc807a02460),
(0x2275159,0xbd404d03b10),
(0x3670db4699,0x17c03ae0),
(0x8d824d,0x17c811c0),
(0x2bf0960479,0x17d83af0),
(0x2d6916c919,0x17e03b20),
(0x3cf09e8479,0x17f03af0),
(0x36726b2d37,0x18003b10),
(0x1674af9,0xc1404d03ac0),
(0x44ed22a493,0x18300d40),
(0x4d6de6e2d1,0x18603890),
(0x2b6915c919,0x18783b20),
(0x4d5,0xc401b680d40),
(0x4d1,0xc640e503c40),
(0xe32473,0xc4806a03b20),
(0x1ab4f19,0xc5c1d901ca0),
(0x338047501391ac920adb,0x6f404c8454993f33d20d481b31193028a0e881d0032701882ccc0ea00d40),
(0xce04d6522e027236ac65e32f9c,0x3f03ba07a4111887812d628940468304030608b45e4001416e006704fa8b36106249f814d80c416660e4c06288b314742dd002b082826b2211c5ae83270764084406a03ab023802181db83890),
(0x1cec8ea02778c92c15beada,0x2ba011a0c101168bb20),
(0x19c09ac809c8d6adb,0x3ea0dc04b91bc813fa03105c980c5116628e85ac884716ba0c9c0ea021102380edc1c480d40),
(0x73b23a9c6404e46d78cbe755b44b0,0x10001b717942a8c90883b20),
(0x6702b01158,0x8282301498693cc0d035704f827445af89b921e00a480ce0014279805785e583c9030c45689708b7400942da01a4086310ac29d045b0ad605aa043c1958333072600a09c5039006fc03144598a3a16800d644238b5d064e08441e280d4076e04701c480860),
(0x19c08acbc655b4027,0x36106702f045b2008f1342293c81f0182000c40bc43c0a4b12d62a588e180c417140e401ac884716ba09cc1470382163e0e4c13c033b064e0b80461022d171e0d5406a03b7076408441d8811c0),
(0xce05601e32ada,0x62c0d7c5c20a2211e00d444dc937b16862f380ce0014229e03081700a2d17200c9c1398382163e0e4c0628b40071e0f341e280d4076e0ec81d883890),
(0x6701e2cadb,0x18e06a405c8db31343128a0de41d103a003fa031053c033b064e075010880d40),
(0x6702b00026,0x18b035f17082888478035113724dec5a18b9004e60e0858f839305c022c81778386064e0f3c5e8038f079a0f141d883b70),
(0x3381580,0x6c20ce05e08b64011e2684527903e017a00188178b3f049625ac54b11c307a200cc1e78ae0170c0f4013c038f079a031059d838a07200d644238b5d064e09cc1470382163e0e4c1aa80d4076e08441d8811c0),
(0xce01a315f048d,0xe80e1016101d84ca8915934910542cac1cb0b28201e032c55e0b6800762d205cd834d011c4f48193809a07560e241e200860),
(0x67015ecf9c,0x66c021013f0286209425689a40b9b069a0798592808e27a40d644238b5d064e0eac08e009a0),
(0xce0123df3a24b,0x4141180a4c349e60a09c5036805c2218c5cd834d064e0dc404713d20422026808e00860),
(0x6700d188da,0x5b408a09e9117821305e9881a17aa0f5000b12132374040413e08781124266c5c08b9d02c82e4c1870b9e172c20944f30b2506e808cc5b482e110c626189a40b9b069a0aec4950ba2128a2310414110e16e202389e9037e06b2211c5ae832704220ec81d9811c0134021806a01d40),
(0x338068c,0x2c0384080004213d4070026dc44688f0344a4d7c0b583d600b80ac00950ba2128a2310414139002c82e4c1cb090e16fc032c55e084a13cc2c941ac884716ba0d205b402e110c62e6c1a6832706e202389e902110764075004d011c07120f1004300d40)]
private def learned6 : Array (Nat × Nat) := #[
(0x3380f9d,0x37a037422a4c9f99e902da04504b91ba003fa0f0c84f120001882da0170886315b841b89a40b9b069a096c5a90366256e26e4deb8374005040045198b6906b2211c5ae832706e202389e902110764075004d011c010c0f1406a03b40),
(0x19c0,0x9f81ba07400de81e190a9307e67a41d2806210624a1894d83d806a4096c5b313d705b841b89708b7406d00d204318a3317360dc41b4834d011c4f481ac884712c82e585ae80282726031059380d40768047004d00860),
(0xe324be248bcede7a690,0x164074a4e584310b7c065c0cf41a00979218a4984cfa927216e02e241db83ab0),
(0xcf0124eb0313b,0x36902064f0458d91ca0),
(0x3469c655b424b,0x1e1803f35b8496c437137316d00f181da00d40),
(0x1f3868d38cab695bcf3b4791358db4919,0xe80de81c2065c41889d288cb12c82af05a00b6c018a4c0c1c609f5200409c85de903124d86dd01e188fa00322da01e3037013d22f701c483c4076e0eac06a03b20),
(0xd048da45d5b449148c2b79ab66f4126abd4968027,0x269032c6e300f8036c148261bc4af111e11a0293c90883b70),
(0x8e68f20681c5491a69056d22bc49a027,0xa5834c16e020844f48a96307e2d4c92893ab0),
(0x4732791c5677e69079db56cd282ae56aa2f8574026,0x1ac06d8262c5c6917a15782c20862919223ea49741050bbe23f4421c5c38bd907880e241db81d40),
(0x68d78b44ecd2246b,0xe181b1094f12e406e4cea03c50),
(0x34691ae77e2f3013ae7527a8af,0x88003a26b04acc41f889e34b62c605ec83c40),
(0x68c348892962af9c,0x9f819b10b126ec00ac8c6088914bc42f08189b6407560f101d800d40),
(0x3461c601a069138aac5449848d,0x3580951428400c5ab89681648487c058902b21e803501d583c40),
(0x1a322b68da38c45601a069157a009c49513a,0xdf811020744dd84e5898a04202cf842d002500b009f0844901a27c8063c1f18296267a20841be0b6a068a0d901a403b0078802681d383d90),
(0xd1869189d456ce30027,0x6be0f9603b0a4f26c60e481100b2c17720c1c9d5089611b621f892e8348068a01b88348a9a36c802f084d03c4023803501da03b30),
(0xd18ada0132cedeb624a,0x1b60135271a432c4bd0abc12bc47449ab8b0825e2422c5d08b7b17b20e241e203b70),
(0x68c348c4ea2b6718,0x36c026a4214c65894915782304802117d20a8074c16a02f722ce24748e793e702e82878c458b97031e0e845e38a7e1648405c85890a714f82cd01af8825102023c01081336270e2dec5f3011907240aec5100b42165827e412e839c169002f094d1b6212e40d901a2836a07720cf45be0bd907120f101db8211075e0ec81d383ab01a8072812301d40),
(0x68c348c4ea2b7358,0x65408ac8b09b49107440a851383242034287c0ad127c14e821684e5938d06d804d4865897a15782d005b5003b167c2cb48c780fa16b2211c486035f10ec293c9b1822016d002601320a9a367a2df04c20849372e0f1c42f932c14600b844318bc6077200c4d6e13e800dc4d901e283ab07b20e241e200d407680ec808e03a70),
(0x3461a4627515b,0xd5c00d0b2424f825688128a1026ec06fc888103a244e074456d8aa102bc23045f4835f10ec293c9b18220165828c004c018f067c2b8453208fa165a4da00318adc278c0fa0037103135346d884b9036406d40ee419e8b7c17560f101d803c5076e0e241d383d90238075006a03b40),
(0x1a30d2315a38c9bd0495359,0x1ab83242034256898992ec22de0744591895e118a269454d1b6212e40d901d583b707120eb40ea03c40),
(0x68c348ac5517a0276f0d6066b648d,0x195022b22c26d2441d102a144e0c9090f80b120564f141d583c40),
(0x3461a46274719,0xe0c09d08b401cc0dd840a921014ea2c240ad026820344fb00e5938d06d804d480290cb12f421bc55e0b4017d60d7c43b0a4f23082ea84b98849373a0e5c02f086c178e236002f939414724d64423890c0130063c19f0a6411f42cb49b402dc20762f180371031368a0da819e8b7c169e24b85f50382163e01a454d1b6407600f101d903d90712072808e03a70756026806a03b40),
(0x46b3589c5562a718248809e6b0f379ae123163135b,0x11b071a000c4bd0a2f167c219402c021021124dd812790b427320e0c4118b9c176002681e2011c0),
(0x2359a44d253bf479009deb48b9,0x268017c51393c7014c2e5c42481f2004c05d454d1bc507120ed81d803c40),
(0x1a30d2313a013cd60918b18,0x1bf8347227c01e842482ad261600b406f89f0142040c85bb0227049e0630576808907de04d45b60bee016222f09b5000826600cf45be0b2c11962af0402906f1754225846d887e24ba0d201f6834500dc4d3c4970bea07042c7c0348a9a36c8091810883c4078a0f6404d0389023803501da03b30),
(0xd1869189d009e6b048c,0x4d00d7c40d1076149e450406c001727e009741a4029a36c80d141a109f907382fb405e13b203940eac12303c40),
(0x68c348c4e804e48d,0x1f2029621b0005c858902b26d40d084fc839c10420c1c9d5089611b621f892e806e20d22a68db200bc268a0d201f681ca07640f1004d011c01a80ed01d982460),
(0x3461a46274027,0x6c024f002e4068058931322de0c8c46289a517e22fc81f5025d06900a68db20345068427e41ce0bed017847281d90389076e0eb412303c40),
(0x68c348c4e8497359,0x2fa001002a015511320474845888714ee01e80c783a116a0066015b027e1648405c85200dd11624aa01899323118a26945a2834f125c2fa81c10b1f00d22a68db20348068427e41ce0bed066c42f08080b87104a28409bd8bf306d40ee41088389074e0f641d903b707620eac1e203ad075e0350123009a0),
(0xd62af2236a2d66b0b19,0x9a836c12e82214d0f1b5f12922e5c07803a1178e2504192101721962af05ec83b203940eac1c483c40),
(0x358809916b35879b94dc0db35b,0x149025062148770b5f10a823c011d815007840dec4080b8714220e241d780d40),
(0x8f49df91e491824b128d6751ae48f,0x237060401cc1618175277c27c8840186917b20ec01c4809a0)]
private def learned7 : Array (Nat × Nat) := #[
(0x3461a4627448c,0x5d03be161402609a390f010f42fdc016839710920c2c09a8b6c17ec0a6447200b117ea068800290cb10de2af05fa016715e22cf45be0b4f125c2fa81a109f9073822f09d5089611b621f892e834807da0d14037138711be28409bd8bf306d40e0858f806915346d901ec8389048c0ebc1e2009a023803501da03b30),
(0x1a30d2313a,0xdb01e11135239e032c5f3806f157825d04af121e33a24e5c1ab8bc71648405c858902b27f00dec5f983aa112c2aec46d8b4210fc47e412e839c16900fb41b5034500dc42f09b1097200d22a68db203d907120f101d903b7075604701d980d4048c02680ea03b40),
(0x3461a4404c48d,0x17d056201500231099067047ec1b0822b17822ab08c68b51270800acc588b2406ae473c5c10b1f00d22a68d9102bb170c021c59d8010170e28a45978b7b169423144e8895e169a2e6c5b40bf906c425c81b2021107600ec41e203ab03a80edc1c483b6075e03500e5009a0),
(0x1a3126c06a,0x16019f12b120082d901d8009a0),
(0x233913b0130b68d6c6b3,0x27a055e4e600f7884805840af4956135126f62e1c5a68b9b16d02ebc05c03b10),
(0x1a30d22026,0x17b8048023a4b50487918f03a64b8093f0b24244442c48538b16100c2e105fe00cc313241504be83fb05e22fe80e888c112bc23145af8b4d102023c019b139b116c421c5c38b7b16d022f09b1097207042c7c0348a9a36c800a099d832207200fe405c03af074e0f641db83ab01a808441c481ca010c02681e201d40),
(0x113b12522d4498b15,0xd5c192101a14024c584030b5f10ec2e401d580d40),
(0x2359a4404e93627acefdbc28b9,0x44e00e8550814c067c25d442c029a378a0ec004d03c40),
(0x68c348cd648da48d,0x3c1031a2d84514891a32d02bb41ff80ab1090040c56a938f14f04ba082c8882077e4a604fd831b2676030453e103e00504d7c43b0b90065e28ac556135127080ff814b12c9018a2c1c9d508bc23a225785b10972049e4ff41c50173173a0df81ac884716ba0fe41c10b1f00d22a68db200b8076208441e2009a023807501db8389076c02181aa81ca0),
(0x3461a466b246d,0x45206348b40bc105420d8459f0b3810b001180449400065e2e0858f80c116be21d85c8038407fc0a5896480c5160e4ea84348a9a317847444af0b6212e40d9012793fd071405cc5ce837e06b2211c5ae83f9076002681db011c03a80edc1e203890),
(0x1a30d23359,0x4805aa4440c17903a211e489c1e081bf15420d844c7833e1670297842c004603184dd8600827c207c0ff814b12db13a22b24060895e118a20c4db1097207042c7c0141307275421a454d1b6401784d7c43b0a4f27fa0e280b98b9d06fc0d644238b5d07200fe405c03b7078a0ec01d383d901340d541c4811c078802180ea00d40),
(0xd18691,0x1d83ec5690263c00d0b9b07c60c585a68340164a10081af8876149e4ff40b98b9d06fc0d644238b9617200e281ae83f902380f641d383ab0),
(0x3484d62276491,0x3a037a07081971062274a2d004658abc1650403c1b4027212c82d4c8c3137e06b2211c5ae834817360d341cb0bab023802181c483c40),
(0x4683c6492024a,0x7806be27a483b0bb20),
(0x56051a071901391b5b3af5b57912bc4968db,0xcb804211203700259844688f0344a4a409af816b019e0eac10883d90),
(0x1a326b113b,0x65c02e4c421166166c29f800b110524264930c8081ba080c101420202bb15dc21701c30381174422484b20b6026a645688250986273a07985bf011415c22d645b4034810c6211c5cd839617200d74014114516c8100c1928340169a0dc41d582110764047004301d40),
(0x68c9ac1c651bcf19,0x9f819b115a2094259806910b9215025e449c0baa173a0aec4360a2d16b22e884238b6023480d4c8a28b25067a2df060381052228300c1d5811c0764072810881d40),
(0x58a9c64d6a46d,0x192015a274248409d583c40),
(0x11ace766d5,0x3440538248859b92460),
(0x92c04e8de279b56de3759d,0xf704a867304f802110),
(0x68c9ac092c91e719,0xea0013838300144db020582c502aa4d3c4970b32251a05004350b4218140e146048012119a256054400db26824dd404b12f726fa0c988c3031d181005e859f0aad34986cb49b402dc278c01b89b2032506e20d9c59e8b7c180e03501d603b302380f101d583b40),
(0x68c9ac23691ea475358d6fd1bd35b,0x5e819f095510b002d04c6137614f2209c1c189e426c80ec004d03c40),
(0x2c55a6f19c125923c8eaf1b78c23cc962b1846f3cf2b3a027,0x8401bb00df03dc44dccca920115d06a588ac025432fc00c820599f001542ab4c6589cc17880ec010883890),
(0x68c9ac092c9208da247bc6de304b1358ac62b7e8de,0x55023730722c0806382c3054a0a64413884d11c80ef853c9a10270e2dec607036c181a02a099282bc16ce2cf45be0c0704ba2d201a68023173830301288c0307b202681e2011c0),
(0x3464d6049649046d123d5e4f18,0x16183be160427c891b808031540ae05b609e4354a0a64413884d11c809e4d08138716f62474d26040f069e24b850a981715de00cc1288c03064a0cf45be0a5d169010301a6806a16e205005b38c0707b20e2404d03c40),
(0x4f279b8b59e78026,0x18e0ef84438b871),
(0x1a326b024b248236891eaf2,0x4dc1008a54352c504406f8a1026ec07b887891cc1150447481c81f005700db04f21baa1042009c5ce822320d82f1c46c035326a0104015d8b2506ce2cf45be0c0704ba2d201a6835911f8225020603c407600eac10883d90764072808e036e0),
(0x22bce2b19c9df892d1b448f239a2c1e308f335a2cdd1bc027,0x5fa09d84ac01f0081662a84790b7d112c2db0544108535ee459c556983f24220f1008e03ac0),
(0x7159df892c8e64af479acdd1bc479126bc6eb3ad5b,0x2ce078c97b89d805a82e30067117620720ae01d783d90),
(0x22bce2b3bf125923c8e68b057ca3cd66e8de23c8935e3759d,0x113030215a808dc17b92aa02ce230c47180aa08280bd01ad8bc017b20ebc1d982460),
(0x22be6b119c9df892d1b448f239a3d55e6af94799ad126e8de,0xa803a0077029304aa259c037838d010a27909b60415034405549a7892e125468e0079090e10202df447f8b87113a504c1b8831c06420778116936215e80d341ad894914220ebc06a03c4023809181d9036d0),
(0x457cd604968da239a3d566e026038d67eb7f35b,0x3440a3c86e0aab34aa259c037808513c84d341c38baf0)]
private def learned8 : Array (Nat × Nat) := #[
(0xd1935812592411b448f,0x89816a0302117e48dc03d92aa02ce2bcc46188803378238c05502b816d8305c1a78916125c22ac8951859147003c8487081016fa23fc5c3889d223a693020b017a1292222c5d08bc014a22e1416e922d26840c8418e041206c427e417a025d17382d20206035b128a300c1a6837106ce2cf45be0c0703bc0ebc1ec83b3042203501e2011c076409181b681d40),
(0x68c9ac092c9208da,0x1a4010120f443d4a0c01de06c80d341d9036d0),
(0x457ac5677e24b46d9a388e48d4,0x468225224021a04bc8a90245a2ac009c096612d6033c1d10847175423c0db011a402820d4c8250986273a03e098d035f06902da01d903ab04220f6408e01ca0),
(0x8af9ac092d1b671901382391aef19,0x1e036c0c2407301b2202a45344050a5724ea21bc42513aa180cce740b2087110d021b05b600d1045a2ac01ac889b26022e7c1d1084713866f1c5b011a402820d4c9928340169a03501d9011c04220f641d581ca0),
(0x58a809d2b68d723813cc8def1b158ac60d7359d,0x612062881a913e24f62548096837f01362f101db03d90),
(0x9ac467004e8d578c11c08deaf2,0x1d40027070600289b6041c016807709a788d5025c2d585991017151a00cc0a0086a164a0dc41a3921b157822588ac08cd16ea0c7446a03b0076604701e202460),
(0x26b04f502400c4e6f35b,0x1b002d20e0c00510d40),
(0x68c9ac092d1b6472,0x122038c0eb809b16d8307816281dc269e24b8599122c10ce0ca415a8a88131030245c2830d26840c7020e8290219e020c5ac8a2527460c7860500cd12b02d049ba809626622df40c3031d1836086c5a3907c08340da01a40b5b128a2c941b882bc16ce2cf45be0c0701ea4d7c1b203b304220f641d603c4023809181d681d40),
(0x15a8715239bc61ab449604b0a58df246d,0x602048d4913e240803fc198827d13c222f844890e306ac03549978bc615e80f101d983b60),
(0x9ac467277e71846abc62b3a46c,0x3dc02609d508a0109a200c10201d631024df449f141d251a04245a1092d070a2dec1bb0b4d00f803f044a01f90738226c50d8abc16fe0d1c9d8038901340f101db024607b204701b703ad0),
(0x78c1ac849caf2,0x65039a405c57783c50),
(0xe2a718257bc61ab40963593c6c4e224e,0x4fa06a4091831c0844000c04093c40),
(0x4af0473c61ab409658dbc6c49e027,0x5c0919201217c44f489f1a252),
(0x9ac4efc91cf1814b11b404caf2,0x2e81df0a99104e2260872027931e0205c5778210264a0e1c5c483c40),
(0x56a4d623393bf24711cde3159d,0xf080ff12460c702128424084608100790b7d112c237c6100a1028420c281bf81d701362c941e30af400f80d1c90d887a169a0af05e2011c07b2084412303ad0),
(0x26b08db257cd6d5e646d37901c66b8026,0xe5404f99c6174244c0ca480d320c226688d31071022c486406e1b01173e06881de135a202029545c38b1c00de09048200b25025464385b8836211a808441d783c40),
(0x26b119c46d92bd1aaf189adabcc8da6f2,0x34c112005d161a4894a1381dc269e24b84951a38040804385b882bc10f80c70037824120802c941b108d407580f101d682460),
(0x26b119c46d92bd1aa6d478c4d6ce6caf3,0xca411600d31254452449703a1169e0f004ee1a2521aa4b1444e809626fa10a01978b8506840dc415e0b6210f803501d6011c07880ed81d682460),
(0x4d623388d5237bc615e4470,0x107404e811c0),
(0x8e78c3c5c04f15b,0x38605601c903320),
(0x13582474d6cd6246d,0x13815024f263c05c483c40),
(0x2b526b119c9dfa36c8e6f18,0x1a7812e13b870ac05a0b7b06ec30b0177806a18520e0c5b6042606e20af057a007c00f42d341af802313f20e705e30bb0048c04701d683c40),
(0x3464d604968db,0xf002420dec4a481c321a645c404a880312ba428081080bb00142904411006f17062ea85b6039d01364e7c0360bc716c045041a9942d06b2208c47e0a1b10f80d885ce089400f42bd01e30c1f06be0d6c4a28b4d05782d9c59e8b7c180e03501ec83b20756072808e0246075a0db81e201d40),
(0x3464d6049735b,0xaa834f134424b85fb127c31c802c45fa81210292047484291c202ce21888e793a5178405905a008cb15782d9c603806f16f62e1c4bd08e91754225846d887e20dc4d9001288d226e02d4c992837100f40da052788d8069a077815d8a2d17442d808a28a51265830646170403075e0f101d901d407560db40e5011c01a80ed01d983890),
(0x1a326b024b,0x1db022420e409a8b6c185e0f1c528932c183230b820180cb15782f641e203890),
(0x4948da35901284e448c,0xc54001806502b429a080d13b20),
(0x68c58abd69e3248d,0x5d0058900c30564e5c1e38abb145a2e885b0114517640f100ea03ab0),
(0x68c9ac56751b4491,0x171008250c45788432068c07944a590d223e00dc05e38b5324a2406c5960b25069a10c0089093511962af0601821107560f101ec83890),
(0x58a8929e30b181588120dea494,0xd41be83090408272c8a513c40),
(0x11ad62b3bf125009d1e6f18279ac61e362b13479ae527ad5a,0xea801a884d16120758cc512fa015c25dc21a01ee05e627c88f5031432a402a80f88b591746102819e109a07880ec01ec83890),
(0x46b38b83592b4049,0x348009647148499bb20),
(0x11ad62b1588ce4efc49559d46d12411ea48c,0xea801a884d16120758cc5103a122010d021b01ee039822a083b91f0057010d403f81bf16ec284047c0065125c2a7c90a9aef051a05004350a68264220688d691de02ac0560456087823d24cf85d3124521340f101d8021107b20ec81d6036d0)]
private def learned9 : Array (Nat × Nat) := #[
(0x22beb3a8f3246abe5e3604b,0x7601c602e3322647c015c00e312f668441ec83b30),
(0x3464d62b3a8da,0x196009c07c01c600e3157461b4c4a800311f650e010200f2130c21ac593021426ae2a8019210b1205650dc0a58b1e163a256043c10ac13d24558219836406b625146018325069a0dc41b38b3d16f8301c2180211076603d006a03ab07880ec812301d40),
(0x1a326b159d,0x122038c1c2830d26840c702150ba308140d0484b109b13ae0df4112921b168e4618158031e17104da01a4095812d60e886168a3f1048450497f887626be10e41b2035b128a2af05b38b3d16f8301c21803b307880eb008e03d9042209181d903c501a807281d581d40),
(0x9ac46726b6f1827993d4062470357d6fcda88db,0x6201c2841e36840b1421509dc271045ac1af82bc11062d645d180962758084408e03c40),
(0x346092916a8b0,0x6ae0f004d68add2),
(0x1a326b06f3,0x180055912530ee70d0a068ba8202e2bbc14683211634277821d834f125c209c0378332201448b043380cd12962d6002c8958163a2e34041886c22f42d6459f0ba3074c502806d934126ea0258a1e033116fa0c989ad894510dc4d90201832506e20d9c603843006d810e81b680d404220eb01d9011c07880ed012301d40),
(0x1a326b0f18,0x71a05284bd086f067c27909d3142d248a4d20196014b140806185288b1d16c80d6c4a28c0306ce2cf45be0c0708600db021d043d07580f1012301d40),
(0x13589ad8340de88da35909c95e48b5,0x19411793f5000610248908149010a4c94025091c0),
(0x9ac4d6c1a049413922c5168718,0x880d99b83146c208c4b3800307382d201a6811c0),
(0x1a326b0719,0x3b840812020d901af8876138401889d2896416a64db021d0405128210c021f04030680232c55e0bb207120f101d581ca0),
(0xd19358,0x220043f057628b4620811b271a03488bd0b7016be23a45d10c0510ec2ea85b0114101b00d4ca1f039d087a0db021d0430069a0c940a28c0307640eac0e501d40),
(0x47a892c8ea6f446d4efc04e6b9,0x12600a8026407b859e13b00),
(0x68c78ca368e2c46d,0x11d031e02a013f08f1116249f04128b3621e00924e02837003ea25040ce0223257628b45d10b60228a2d4c8628aa816462694424010f271e263883c0c0308840e9c1ec83ab01700ec41d903ad076e0e240ea01ca0),
(0x3463c651b4716,0x44306f60dd86220048021e50141b801f5118a25040598a3a18840ea85ce806c16b2211c4d20353271e263883c0c0301700ec41d903ab023807281db83890),
(0x3463c651b4472,0x9f819b115a20942bb096a8048320a42a0d2618f51270240408a0b6806902d90202837003ea25041d50b9d00d82d6442389a40338088c95d8a2d17442d808a28b53218a31081c7898e20f0300c1d5811c017008441d903b1076e0e240ea01ca0),
(0x1a31e328da,0x23a063c054027e11e2239091d905401320cd8843884a167a29dc0298aec26f828300cc008202de00a045200dd116c6b982230445033803045119323134a2d40202837003ea2314621040302820aec5168ba216c045145d50b9d00d82d6442389a406a64e9c1ec83ab042204701c483b7076202181e200d4076407280ea03ad0),
(0x9ac92388e6717,0x3d0345056c00a046e88b6376202181e200d40),
(0x4f279d8a69e78026,0x2fe0ef84438b871),
(0x3ced1a0ada0473ce049a027,0x464033451299c33),
(0x4d649e4f3b4682b695e48b12470238534af5,0x1200879181389011245b40c4a071e22340611014169822e01d880d40),
(0xd18f19,0x5aa0120dc789fe34f047d84e19a9023dc2bb0dbd8376109443c08ce044b00e223441808b9f02d6033c1af844707542e7415d886c145a2d6460283a2108e2dc01b011a402820d4c9a8014513ea2314621040301700ec41d8011c04220f641d903ab03940edc1c481d40),
(0x8d03589b6811e8db,0xdd80f890f022d64d7c1d802110),
(0x38a9238d1c8da,0x1a4010120f447781d9036d0),
(0x4579c5562b3bf1259238d1c8d4,0x106803d144e0),
(0x1a3004f13b,0x362028e0e189df82ef12d65134dac89c3008e256019f939006ba0cec1ad89451884094462604030422047012301d40),
(0x346009c91c251,0xaa0224042b069001f00870986189e0df44560375128a2c8c4d28c42065809446260403068a0da81dc833d16f8314007a9364048c0eb41e201d40),
(0x1a3004e8db,0x2b505102a409d088cf0780220c5c2830d212c4d0818e037d04724d64435010e05fe0e2c45188e7315e08948af0ab610f80d885c4131e12b031441af835b128a310822603b9067a2df062803ac07b204701e203b7076209181d681d40),
(0x8ac0931678f16,0xe141d0804c17802d64544030d2716225898e031816fa01a8116010e07660eb008e03c40),
(0x68c01393cc49824b,0x204804a1510075484b133e16fa0cb48c302dc26902b98829996f0550020819910e718a60bdc926186e26c80c8c4d28c4c06d40ee419e8b7c18a003045c409de08a407444af0b62163c2d6c4a28c4202380eb01e203ab07620edc12301d406da0eb406a03b40),
(0x346009c9e624a,0x7540b7806516644a7c835081715de0cf85908ba6287809149b20323134a2cb01288c4c08060ee422801de018231480e8895e16c42c785ad894518840eb01db824603a80db41e203ad0),
(0xf1858aacf08da719,0x12c0a209be8409130c04701d603c40),
(0x2cf08da6f9,0xf001d090d525100cbc5d603b60)]
private def learned10 : Array (Nat × Nat) := #[
(0x1a3004e4f3,0x5cc014cd5400820664439c4870b7d112c315c1a4045607762bdca2a0a4c38aa07444af0b6217102c785ad894516462694626036a07720cf45be0c5003bc0304629044207620f1008e03b706da0eb412301d40),
(0xd18027,0x17400a401040aa008a8a15369004384c30b7d16ea256022c01de08a40ee422800c51646269462102511898100c1d883c406da0eb41db83890),
(0x34609462b4b3a,0x9900a8213451d827935de0c8456e88e407800c902260010170e22900628a1026d400a05bd8ab604ee066006e8aa8064626945b40c590884084404d03c407560e241db83ad076202181d780d40),
(0x68c359235091804a,0x390152901715de0c84555132c04a2313020183c40),
(0x1a304a315a,0x177831c14f243fc82681d3113261504a7045b06ae116817300c116be266015b02102288112085200dd16d40aa001408c516462694626036816f627444af0ba210202e1c62c814518840f1004d0211076e0ec404301d4075e03501d683890),
(0x1a31e2f15b,0x7802ef06be04a85c9021504a23130201837b174420405c38c59028a27501d780d40),
(0x1a322b46b1,0x72001715324d0862601f907382f185b40c5c14204da80140b7b18b20f1004302460),
(0xd1915a,0xa7005408b6074c1ab83c015ba43fc590831c05de317817300c116be266015b02102288112086e8b6a055000a059189a518980da05bd89d112bc2e884080b8718b20514621021107880edc1d8808603a80ebc06a03ad0),
(0x68c,0x7802ef06be0e1819f939007722438a2e8c5f074420405be8b8716f62274a2c82511898100c0a288d4075e0f1008e01d40),
(0x3c615e5159,0x24001c27302ab08859b82142e2684dd50b1f073620f80268b4e000c49c0d1e0a4b14724d645ba8a96208e25601c5035d067603145700bb916e22d0c1b909b911640d88503003301700ec423003ae06aa026806a03b7078804701c483c50),
(0x3c615e515b,0x85c1cc039b10900da8592880d36900b54903818614724cd05be8b8b14022dd451f829622b00d8c1990033002e2d0c1b909b9116401a863083ae017011801e203c50),
(0x8b158c2c54dea6d4,0x9c075402d4026880d24e0647004d04600),
(0x458ac622b5359,0x15e0e2c1298a3908c605640ec8323118a26945ba09b916d40d3c4970b6710502f101c483b7075a02181e284600),
(0x3c615e46d5,0x48022116e001080ba82ea11b402249b6082b10146e204ef00b5104e213458480cd12b027fc4d711d6331448fc412110c27160de0423923906744c7454680fd26e606e45b5033d16f820a06320462002e22c81db03b007b20f1006a036d013408441e283890238091804304600),
(0x1e30af2,0x19a0530420903a203e07c015c013516d82e0c811890217382d200c308a626fa267c0f9009c135c001485808b5004e318c406927038ca032c55e0c64069e2cf44e4012e16f82da81b3882818c40dc85a181b9102e22c818e8a1107b204701e203ae07120f1423000860),
(0x78c1ac405759d,0x10d01426c800d50a8421c604cc06d02ea16744de0586908a16c426a05dd81ad164207780ff8824271608e41a110fd26e60a24151831c08cc0ecc10883d908c00f101b6811c01a8091807a01d40),
(0x3c60d6335b,0xe340e70a6e00a229149900b2c021a23cc8a3016901a6202899a8067019a2c744450b62135026b459081de03fe209087e9373051206941120253269e24b8599122c17720c600ac0a3f16ce2d7442390af271608e41a1130d27760a8c18e046607580f1006a011c078a0eb4230036d0422091807a01d40),
(0x1e306b1,0xf0c142104421c6119c49982ea16d831a00d68b2103bc0b3c8ff8b3006c420909ae8b0d23502dcc07e938b06f0211c9dd828904720ce89518342263811981d9821107b20db41e200d403a8047023002460),
(0xace893004e69959e935dabc293,0xbcc1dd10ae36b229b417d0b8b13d82b3c1b481a506460cf45be0b96073c0f641e203ad0),
(0x78c56744989181489abcd32ad7,0x2f3077442b8dac8afa14da03f040c005d112801a4102018617544df4545884408d402c00f910ef332e02f859e8b7c172c0e7807f81a810222e845e00b0d263811981c2846907b204701e2036e01340eb81c481d40),
(0x78c4efc49829159eb784dea471,0x3a042c006002e886904080ea89be88ff063811981e2009a0),
(0x78c567515c24c,0x10b003a23d82b3c0220a8b28d806d442900b00718061c81611f00570048c635801116e424ac004093411c442dc486825106400e845e1808a17802d8858691a811fe0c701c2846906d20d9c4200b25034a0c8c233033d16f82e581cf03c407680eb810883d901e809180ea03ad0),
(0x3c62b3a24d127809dab446a,0x54808f995813800de45dc0b8e025621a08369123016e2e505ba0b5418cc0da40d2832306ce2e581cf023927162f641d683c40),
(0x3c6233824d013b5688d68f2,0x1b40918172016e294423301d40),
(0xace89348f24af79d81344a2ad7,0x5860ef858109f220400768d9e8b7c172c0e781ec83890),
(0xf18ace8934494026,0xef80c390c722ec40e415c012318e0057c541014610d2242814d197200be29440790b2c10104df44ab13871686227498e036906ce210059281a50646119819e8b7c172c0e781ec809a0788075008e03ad0),
(0x567449a02725b1a4492646b,0xe301348aba30e825c80041369034a0c8c1b38b96073c07501e203ad0),
(0xf18acea2b8494d5b,0x690061840f937d10826dd44ac004e271800b089581c806e82dc863900d0116e217c5288320032c662c0f802b803580e14234836906ce2e581cf013511962af04d2832308e211b41e203ae04220f641c483ad0),
(0xf18acea2b849424f,0xf206340548ce2111f32d80700007001202b02ee0445024521582c80996046f08dc083c97f9367172c0e78238846d08e60f6406a03b301e809181e203910),
(0x3c6115c24a6ad36744e4919,0x2b820400060c68080937a06bc07108fb936626e800645ac884712d800481bb8bb8148a4bd8990132c05520e80007005f07864e1423481d407640918230011c07660f101ec80d40),
(0x1e3119c45709344940276ad09c923046b,0x6340710902096c001c004802b9bb8171c0228122900306404cb01af02dc18de0d9883710d4076607501d680f4048c0f1023003b40),
(0x236a2b8d228f3,0x37705ec411c807023901140e50990111c01a80f1007a02460)]
private def learned11 : Array (Nat × Nat) := #[
(0x78c567515c24a,0x63c01b49c7092300e402dc486847706a831d8022047502b02b3c840923f104851d0239847108cc0e14234834d06d206941918367172c0e7823683ad03a80f101e280d40),
(0xf18acea2b91e4d5a,0x47002be2e1c491846f38da02dc5b38b96073c05c80348a9a3504042802f880826e631e01b481a50646094418e046607880eb404d01d40),
(0x78c567515c8f2,0xc7077c257c5c38bde030e43388190176207207c015c04790754225846d894610d22d8843f110a053465c805e805f14a20100592846601962af059e8b7c18da01b88800a0230e82d9c5cb039e000220209b98c7806d20dc40d2832307b2084408e009a076603501e201d4075a11801da03890),
(0x56744968f356dad6dab4026,0x1fc0410258c04b80aa025806bc479081010f40df45c38b68113a4d340d2832306ce2e581cf035e06cc4dcc50881d407b203501d783c40238091823003ad0),
(0x3c62b3a8ae,0x15807100de449f9c7b0358262c5dc0b8e01140c80a3d035e06cc4dcc63c02bc134a0c8c1ec83ad01e8091823003c40),
(0x159d45792351e6ad7,0x33a072844cc5aa0a840180091810884600),
(0x78c46715acd5a,0x4b037d01aa23c8071912338cc0cbc5c2846902380f101d983b60),
(0x78c567491a8f3,0x4b037d01b623c80d191d834d861b89aa0394071808e4889937805700ba81cb847e08fa0d9c5cb039e08f804701e203b308c00ed006a03d90),
(0x3c62b3a8f26f083596b4470,0x216007447b05678044151646588da884e00a4056062b90db06ea027404b138508d20da40d28323067a2df042f890d016e2d9c5cb039e00fc42f41e203b4023803501d983ad0),
(0x78c56751e4de106b3cf16b4699,0x3a100220f006361b0d232c41380ac0841203e0d0c05801c800dc2c70233038508d20cf45be093511962af04d28323021a02dc5b38b96073c0d200c30b7d19000eb81da00d407880f641c483ad0),
(0x78c567491ad5b,0x31c1df095f170e2f7806713aa11c4051843489340214000443a0900153460209011b7209020d8857a0348030c2df4640038c030e40c8089903903e00ae018e034d06d20dc41b38840164a11980658abc134a0c8c19e8b7c172c0e781ad8c7c04a2017c45e847f01340f1023003d9042209181c483ad0),
(0x3c62b3a48d,0x6800da4e8c235ab3a025604cc5ba0b7216860a10060047e1904043402f8c7f06d206941918367172c0e781ad8c7c048c084423003ad0),
(0x15e648c,0x2405fe27fc90789de164246b49b980fd24b60350108824607220db408e04600),
(0x78c1a4c49c8f2,0x2cd0742257855f8ba0128c41a443900183088043402f8b8508d20090964880a219a2c745b6048319080c70233024d159e4cc01dc833b12b028fc5db809a03a80f101e280d40),
(0x3c608d424e,0x7380b4838d034a01445370253266a09149ca1477265812141a7892e166448b05dc836710144cec466895810ce08fc4579318063a2e14234836c09063210233035416e60dd05d683ac048c0f1006a03c50),
(0x9ad809c5228f59ae92beb7eb37,0xf30574234c54780d40),
(0xf182354d61e6d5bf,0xc3407293c0023c0d5c8ec81000664521c0ac086815d044ac121807506380d0c068081926b22dd05b98369057828805b8819510de067c5c1881d128c04341ca0a39271632181aa0b6c090632102330372175c0f1008e03b20),
(0x78c11a9e2f15b,0x6f205601d00332025411981a183ba26b22e2c64303721),
(0x3c608d4f37,0x6f203341d0000a14820db02418c8406860ee89ac8b8b16e42b4c590820f25fe52181b98466063a23501c882460),
(0x3c608d4251,0xba012180dd11480d3c554012e133e32241c18a2010462ee41b38b9c16900e184c30ba016fa2de49ba8b6c09063210233034307744d645b90b9414724e2c643035419140f101d7011c0),
(0x1e3046a,0x30d078003949d0911e059a05785b10b1e11040838244134f13b204b84738c8904402ee41b38b3b12b0322c24500d01728206491c9359171632181ba0b7306a82d0c18e038508d2120c6420466076e0ec41e203b20),
(0x3c6004e25056d1c5da6e8f2,0x510072995e110403881a4014622680b7054d185f14a20c70037100a219a2c745b604831908119800413300676256064603b707620f1006a03b40),
(0x3c6004e25056d56fce2ef17,0x96058a4df420f0a0410ce05289ac038d04dc0914947906f007e2b9004f195e26402410596048d01ce2808e4601581014433458e8b6c09063210233008a12380eb01e20460076e091807a00d40),
(0x46b013c4e95a8f16,0x5c01f10b3e15802e9886d909626402df4110022c021c01b89b313b9067a2df05d6046002380f1006a03b40),
(0x78c009c4a0ada,0x91c0d3c554012e1254723c0450c831908119824603671676256047a02460),
(0x3c609e64f556a8928d28f17,0x20f02c500a0225898d0b7d0408219c0a5135800ea4e341a7897a10de04b8507133221ce2d781b3148c00144db02418c8408cc0d9c59d8b8e075804701e203b7075a035012304600),
(0x3c6004e250,0x12c0111055205c0441889626b04df4116010e09220cf85d3124526b224fc9960047171c09445bb8b1e22e466a017b1362001c124019e8bb906f82e2059d88cd12b02c745c2846906bc0d98a4603d9075804701e203ad03a8035012304600),
(0x3c6004ef16,0x9441a903e1191e4d98a46038e16f2524823003ad0),
(0x1e3113b,0xb9025106c40d481c3146606cc52300ea04600),
(0x1e30027,0xfc05603201658094454d114601044ba006e88a4055004a8d20936215e8124c1a40186171c2df45bc937519240db02418c8408cc0b4c4dc9c8c063a2d1424a03c407620eb41e284600),
(0x3c611e6ada,0xee0344095442a0a8f20de070404f195e248400405c388f212082808c6b839403f20e705e30a3803c84974596036c09063210233034f125c2854c870b7d113a4ee41af887a06d032541a2835e06cc52301b38c94075e084423003b7048c0f1008e00d40),
(0x1e308f3,0x95401b09a200de082043a920e212e0bd049601af16c412581a789e4225c297450a991516580db02418c8408cc0d9c4080b87147004385be889d27720d7c43d0368192a0d1424a035e06cc52301d78211076e07501ec83c4048c118008e00d40)]
private def learned12 : Array (Nat × Nat) := #[
(0xf18,0xbe827700a8066004c80dd11480aa00a3112a3482457c4348b6212140a68cb9005f14a2125c087081016fa2e1c5b4089d27721254004133009280b4c4dc9c8c06d8120c6420466063a2e2410883b7078802680ea00d4075e047023003c50),
(0xf1a,0x4e41d984980),
(0x4f3,0xd401d904980),
(0xf3a,0xd4c1d584980),
(0xd1,0x1b00ec80e504980),
(0x8d1,0x2820eac0e504980),
(0x6d1,0x3480ec80e504980),
(0xd9c,0xd801d584980),
(0xd5a,0x1e384980),
(0x119d,0x1c104990),
(0x46e,0x11c08e049e0),
(0xd9e,0x164108849f0),
(0x4d7,0x1cb84a00),
(0x6db,0x1ac84a20),
(0x6d5,0x8e41e204a20),
(0x6f3,0xd812601d904a50),
(0x470,0x1ce84a70),
(0x6f5,0xea824d84a80),
(0x235a4d8d2406a,0x32d067c44288020bab0),
(0x2b688e735948b81acd2202e,0x6e8198155009dc4c1997d13826c8c4d28bc4076e0e2423003ad0),
(0x56d0099e6c4f4,0x30e0278c240183021e4aa05df10a436d02e1c59189a510de40044a4181415242e3c4a791b9368628b463000b8076212601d903c501a8126c1d684a90),
(0x56d00991b4f36,0xa580c629562704c2a0099095812a80008948318220505a6086f25242da04438b8f129e46e4da18a2d1936118024f8211076e035025483b109300ec81e2849a0),
(0x945e6e4f5,0xdb001c900a318e03501ec84a00),
(0x15b4f3745701ac05d35b,0xe902f405f4cae13c2018a52a41db83890),
(0x257809849b59d,0x840149187141625d889a8839057006e4c658abc167a2df05cd934d018a4da05df14ae095a0d7c4ef8a5b16862d884438b8717b2128024d0460076e0e241e203c50),
(0x12bc04c8ae,0x3b8124085412f412bc4ae136c09600688002934f107a24b8485018337860e1c400880826d20314a56835f13be296c5c7894f23726d0c5168b62193e08441d7838908c012841d8849807640f141e203b70),
(0x2679ba45d15f35b,0x34403b88029248169e25e8097099d256e6ac8c2a09c1021406f888c109501a626e4c018bc616942400501180826d205e44108187113c6d0c59e8b7c17364ef8a570087170e2d340629368175e0e24250849f042211801d580d4076e12681e203c50),
(0x95e026,0x10a077a00f49c604b016d832c804f1cb1000220209b480c5295a0e3c5af894f23be29b0cdc9a5b168628b45b10c6007880e241db83b109480f1424c03b20),
(0x3d68e364f6,0x1a4003c203e40c09d904a80),
(0xaceabd12306b11280a362b88b0,0x1a4003c238a43a8c640044045c41fc1bb0b46043c2b4c90589f006d204d44658abc134a0c8c1d904a8076012901ec838907880eb410884a00),
(0x159d146ac60056719,0x19003a8508083c02b407c0192813511962af04d2832309500f101d903d907120eb410884a00),
(0x4f59d57a1a4c51b15c,0x1c500fe03201bb0a1010ca28bc8018348096c01101171171229825d081d100c335c12d415c034d067a2df05cb039e003248a8058081a16e600349928041296807201b9080816d204d44658abc134a0c8c0f803b0078812701d904a4078a084425003d907120eb425083ae094c118025484a50)]
private def learned13 : Array (Nat × Nat) := #[
(0xace8930d6315b,0x174043c68048250b3404e8281c406932506e204d44658abc134a0c8c1d904a4023812941ec838907880eb425304600),
(0x27ace89315e8693,0x43c01284ba0257116a52dc4970cb804540da40069325026a232c55e09a50646129008e03b2094a12841ec838907880eb425304600),
(0x13d674d26af4,0x1518296377628a825c9369034a0c8c24e03ad0),
(0x12beb3a693,0x15d008d030e005065d00b016e420205168b6219660da40d28323067a2df05cb039e093603501d704a907880eb424c03b20),
(0x12beb3aaf5,0x63003f34ba23401ef434804d24ef409c138c030e4394ccb1aba311a00505168b6219660d340bf02bc13e00cf45be0b96073c01d04008b71034a0c8c12d8a6c36e812ec24d84a0095212701d580d4094811801d684a104220f1024c03b20),
(0x12beb3a24d,0x16e03bd06902e3001092ba352c72cc1a681a5064601b89361b74097612f024e04a408c003501da03ad0),
(0x12beb3a918,0x974063124f307e6340175904132e2000c4048b4802680b70659834d00e821b892d8b4605a652f007c888d197a08b45b10a0b13726dd025d813511962af04d2832303e0126c24e0460042212801ec838907880eb41e28498076403501da04a10),
(0x95f59d,0xe3008993bd278632f81361a5b16e812ec15c036218c0129025003d90),
(0x23c895e919,0x9501a62f7c4018900169a080c062900203ea40c49a400fa07baedc0500140512dc20fc44f19b934b62808dba001917862d88659836c097e035024e046007120edc1d5849b094a1290108849d09300ec81e283c40),
(0x95e8b44581c544e624c,0xc502004a488699014212a22345168b6216d812fc1c483b701a8126c24c03b20),
(0x4af48c22bc494692,0x74c1ef0abf10422a58e6083480002200c42a0adc17720d1410181c1013c66e4d01186e278244d0085007416e80d845b10cb3080a234065004a90938126c24f821108c00f141e203b401a8128424c049d0),
(0x2bc8d2646b,0x14900c510284da44a4000833726e241db849b01a80f1023003c50),
(0x12bcd271589ac1ac449915b,0xd3020027b05fa924d0402412842b133404e828b45b10b6c097e0da4103880d264a035008e04a5094c118024c03b20),
(0x246a2c88e88b5,0x324016a4d5c9b283ab0),
(0x257a46091a6938ac3cdcd6224c,0x16b82830094211013a81ec202a234c4800cc50706067c002934f125c33101b90b4d06d20c4409e100b298608b45b10b6c097e003499280c52938047025280d4075c0e2425084a608c00edc24c03b20),
(0x95e9182469a4d160af4,0xa8c14b1bbb198c08a81b480c5252452cc1c7894f245a2d8864e0389076e0ec424c03b20),
(0x4af48c1234d268b0,0x90061cd6b12ba32b261bc84682412028331c1c7894f29660db025f80b016e4330c1168b62117012a424d80d407620eb824c03b20),
(0x9cd2669979b1ac62b624c25ac56277e915,0x216007440444c783a114fc2c9099b120120942cd01761207101a4da81678233349a0564dd703a707b20eac08e04a908c012981e204a50),
(0x139a6566c6b125acefdbc26b4,0xe80e68216043800445e283ae0),
(0x22d88e48b3,0x2ae0ab09cd01a13762128423004a50),
(0x4e4933499a666b2b36358c56c499158,0x25040903cc20f866584ca01562d205ed9b9b0660332410b839800900b588859959318a228c48e04a506aa128c1d700b809520edc1c484600),
(0x4af2499a4d5e9359,0x70156104833426e6041f0217100c4e6c5258b4e05c028f05dc8ccc052c476456481593338042ccaf08c5196612fc1b90cc3045a2d885d884a1017011802528355075c03501db849c09520e2424c03b20),
(0x257a46115e48d,0xa8c14b1bbb198c08a80378b7106d213341381cc80984034041f8cb3093812a423004a60),
(0x12bd23048c,0x64a0034e6680d0103449c0dba0b7303ba296c1168b6218c0129824c03b20),
(0x3cdeb7f35d,0x283890),
(0x4d6de6e4f5,0x500d40),
(0xd2846a,0x5811c0),
(0x962af5,0x5006a049b0),
(0xd26919,0x6425283b20),
(0xe70474,0x11811c0),
(0x4d66b033be,0x2400b80),
(0x1a4e2b6917,0x2b04a50)]
private def learned14 : Array (Nat × Nat) := #[
(0x9c40520ae,0x2b81d40),
(0xd5e4ae,0x3404a20),
(0xd3246b,0x1b806a03b40),
(0x1e6d358,0x3784a90),
(0xd2491a,0x3a04a10),
(0x11e68da,0x1e024c03b20),
(0x4d65a6e0d5,0x4103b10),
(0x4c250,0x43849a0),
(0x15b4ad5,0x22812300f40),
(0x55c02c,0x4b81d40),
(0xd32f3c,0x2c025483ae0),
(0x4e0275,0x5d84a90),
(0x26b2f37,0x3141db83890),
(0x2b691ea8ae,0x63049b0),
(0x11cce2ed36,0x6e83c40),
(0x11e6491,0x19603c40),
(0xd20695,0x7484a90),
(0x2368e3268e,0x8083b20),
(0x11e55b44ae,0x9203b50),
(0x15b62af,0x4b01ec849f0),
(0x22b515d,0x9704a10),
(0x1e78719,0x4e025483ab0),
(0x4d6cd2a937,0x9e04a50),
(0x1a4de6c917,0xac84a90),
(0x15c049,0x5880ea04a80),
(0x1a444d6029,0xb4049c0),
(0x11acd224ae,0xb901d40),
(0x1a666b8736,0xcf83ae0),
(0x95c24c,0xd401d40),
(0x2b3aad7,0x6b01ec84a00),
(0x15b6b9c,0xd7849f0),
(0x8d68b1,0x6e41e284600)]
private def learned15 : Array (Nat × Nat) := #[
(0xd1e48e,0xe904a20),
(0x11748d5,0x1af02460),
(0x11ad7c28bf,0xfb84600),
(0x9449ea2ba,0xfd049b0),
(0x8d68b5,0x8081e204600),
(0x9624ae,0x10303c50),
(0xb4576b9d,0x10402110),
(0x236891c4f5,0x106049b0),
(0x1a64e2913c,0x10b83ae0),
(0x8d68bb,0x1b304600),
(0x15b4af3,0x8b424c03b20),
(0x1a4e276915,0x11984a50),
(0x9228f5,0x1b8049b0),
(0x9c92224b,0x127849c0),
(0x8d648c,0x12d84600),
(0x117c8db,0x1bd049f0),
(0x15ea8b1,0x9c025304600),
(0x1e2c250,0x13c049a0),
(0x9c49a4b1,0x14b049c0),
(0x15aa0af,0x1c703ad0),
(0x22b2f17,0x1c783b10),
(0x15b6be0,0xaa424f83d90),
(0x2b68d5c719,0x15803b20),
(0x11e6691,0x1ca04a60),
(0x26b0d36,0x15e03c40),
(0x15eadb,0x1d0049f0),
(0x49134812f8e32f3d,0x1ed049b0),
(0x122eaf5248ab6923024d013ab792364b4,0x7bc127025484a00),
(0x8e67159df9a5117c2ae56a8098d202ba,0x7c0126824d84a00),
(0x494490,0x101424c049d0),
(0x257a4626b0693,0x151850a0776331811504b3099e0da41b8824119b62db025f83621),
(0x12bd231358,0x50a004213041a4000315b833c427b84fc09b424d01ba051609d029044bd04db169a12cc0ae14ce199e0db025f83621)]
private def learned16 : Array (Nat × Nat) := #[
(0x257cd64926af4,0x37409ee333494904e40),
(0x11e44af,0x4e60690137855402dc11ca060ce6d0d13000233701ba02ba3a18332044680c22a10134c68c00d01a0a0724272051709ca333866784c0097e12cc28103621),
(0x4ae23591cc49713a,0x13f828a04fa09c204fc68684eb09ec142c2700b3d15e821e81be0b4509f2140427404f21),
(0x4ae235a3d677e026,0x77c13ec50514fe19f4138428684eb09ec13a866f83871),
(0x126cd648d4adb,0x9ac0b589729d0c13ec342452c13791a1a14445a184e206e433bc1ba0ce40),
(0x12ba6b246a,0xe6026b050005ac4bd0e860b480184543828104e00a3813bc1ba0b7219e813f466c8ce40),
(0x12ba6b2ada,0xfc1c384e509d4541828a8d0413ea33c868e84e40),
(0xf3612582b91b4027,0x3ec13fc1bc893f3),
(0x11e5359,0x8780a439ac33ec68d8cdf06d0347c28384fe19f4138428684eb09ec144468f05151a0834304fa898e29e4347427205190),
(0x23c95b6026,0x19e851476f833a017a0b9b29f413c85b40b431a320d34290050d09fc338427584f60),
(0x15c02725f2368d20719,0x9f851519f0144927484ed1),
(0x23c95b6718,0x26c04e3100600880b8938319a20db027a898b19aa0bd05ce0b480a320d3428804db1a400de469085111),
(0x23c95b646a,0x9a013cc5a78b8319d80a0c66b8844049a2c4411714ee05ca2db019e8cf516f8262c681892b19a80dd05b90cd219b22da41b8851009b6348027803791a222960a90850d09e814642768d230),
(0x11e4adb,0xa0e1488a7d04f21a48148c12c15210a1a144467a05190),
(0x8f2,0x34805e854382700525069a148026c8d190),
(0x491,0x27385260),
(0x8da,0x26e85260),
(0x691,0x28785260),
(0x24a,0x28a85270),
(0x48f,0x1af85280),
(0x8be,0x28385280),
(0x46a,0x1aa05290),
(0x8bb,0x280852d0),
(0x48c,0x283052d0),
(0x113b,0xd48293052e0),
(0x4af,0x77c295852f0),
(0x27,0x15214b0295052f0),
(0x473,0x51a0a6214b429505300),
(0x0,0xda029985320)]
private def learned : Array (Array (Nat × Nat)) := #[learned0,learned1,learned2,learned3,learned4,learned5,learned6,learned7,learned8,learned9,learned10,learned11,learned12,learned13,learned14,learned15,learned16]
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
private theorem block791 : checkWindow 791 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block855 : checkWindow 855 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block919 : checkWindow 919 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block983 : checkWindow 983 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block1047 : checkWindow 1047 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block1111 : checkWindow 1111 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block1175 : checkWindow 1175 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block1239 : checkWindow 1239 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block1303 : checkWindow 1303 29 = true := by decide +kernel
private theorem allChecked (i : Nat) (lo : premiseCount ≤ i) (hi : i ≤ finalIndex) : checkStep i = true := by
  unfold premiseCount at lo
  unfold finalIndex at hi
  by_cases h1047 : i < 1047
  ·
    by_cases h919 : i < 919
    ·
      by_cases h855 : i < 855
      ·
        exact window_sound block791 (by omega) (by omega)
      ·
        exact window_sound block855 (by omega) (by omega)
    ·
      by_cases h983 : i < 983
      ·
        exact window_sound block919 (by omega) (by omega)
      ·
        exact window_sound block983 (by omega) (by omega)
  ·
    by_cases h1175 : i < 1175
    ·
      by_cases h1111 : i < 1111
      ·
        exact window_sound block1047 (by omega) (by omega)
      ·
        exact window_sound block1111 (by omega) (by omega)
    ·
      by_cases h1239 : i < 1239
      ·
        exact window_sound block1175 (by omega) (by omega)
      ·
        by_cases h1303 : i < 1303
        ·
          exact window_sound block1239 (by omega) (by omega)
        ·
          exact window_sound block1303 (by omega) (by omega)
private theorem finalEmpty : database finalIndex = (0, 0) := by decide +kernel

private theorem anchored {h : Coloring} (hp : Packet h) (ha : Anchors h) : CupCap h := by
  by_contra hn
  have contradictionClause := derived_sound hp ha hn allChecked finalIndex le_rfl
  exact not_holds_empty (value h) (by simpa only [finalEmpty] using contradictionClause)

end OMA.CupCapBranch
open OMA.CupCapBranch in
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H1 := by
  intro g hp hyp0 hyp1 hyp2 hyp3 hyp4 hyp5 hyp6 hyp7 hyp8 hyp9 hyp10 hyp11
  apply anchored hp
  refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ ⟩ <;> grind only
