import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1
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
  h 6 7 8 = false ∧ h 7 8 9 = false ∧ h 5 6 7 = true ∧ h 8 9 10 = true ∧ h 11 13 14 = true ∧ h 12 13 14 = false ∧ h 6 9 11 = false ∧ h 9 11 12 = false ∧ h 1 2 3 = false ∧ h 9 10 11 = false ∧ h 13 14 15 = false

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
  | 17 => [lit 12 13 14 false]
  | 18 => [lit 6 9 11 false]
  | 19 => [lit 9 11 12 false]
  | 20 => [lit 1 2 3 false]
  | 21 => [lit 9 10 11 false]
  | 22 => [lit 13 14 15 false]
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
  · simpa [holds_ofLiterals, lit] using ha.2.2.2.2.2.2.2.2.2.2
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

private def premiseCount : Nat := 1040
private def finalIndex : Nat := 1929
private def premiseWords : Array Nat := #[
0x10b2f48f010e840d18c8620e01b9508d0c62b810172d9a700e8c724f01b94e4d00ea620d0174864d12a8d8300e4c922f0eb8da8f01b9304d000a8649001972c712a8d81000ea840d0a52742f1490b64f150ed870130cb86f12e8d87001db0e4d10b87a4f1fdb8a8e04286e0f00150646010ea20d150ed8901eca620e192ede90,
0xea640d17299a70086cae4f064a300f172cb89014f0764f16c6381017519ab01518da8f00192a891daedeb019730ece000a864a0eac924f14b3168f0174a64d0ca298100150864d01db0e2d010ea42d0152a86d0ca47810172ad8700152a64d10f2d4af01b8e84d196c620e16e8d81014b8da8f0a684e0f1fdb8c0e0152a84d,
0xe92d46f18ca842e0150420d1518daaf10f8da4f0150a20d1fdb8cae000000130ea4d230000000020a98da6f0174e42d1092d46f000ca649170b9a700e42d2101752d8700eac724f16cb9a9016a8da700ea6d83010ead2501b72ca0e172d9ab00a84d83014f87a4f0eb2d48f104eb22f14ead89000150ea900eca84d17519af0,
0x174ea6d12ead8701092d44f1ec6420e10ae724f12ead83001db0e6d0c86b8301fdb880e1512562f01b94a4d0a52d42f010e640d130ed8b0000eca4a001930e70153086d0174e84d042a700f172c987000ea842d1750642e0174a42d01fd74ad0ca8785010ac926f06428a100eac986f1308d830175b3d0f14e8b6701db8de70,
0x150ea4d0172ea4d01b92a8d1fdb8c8e1498fa6f000000040172e64d0108620d00192c691f8ca60e10e6d2300c8638101306d83000130ea90ea8d250001db7481092744f1f8c642e042cae0f1db2deb00648300f10e8d2500e64d210172ed8700a64d0301752d890001b930c00a8620d0864d830000a84290175042d001b30eb,
0x1750c8172b9a7010f2946f010ea64d000e6429171b3caf130e642e18e8642e17193aaf104a722f108a724f0012ea89000000010ea4d830172d9a900ea2d81016ead83001d70ead0eb8da6f1490f64f1262d8100e6cb24f042e720f0152e64d0172ea6d00192867001530aa172c78501fdb92ce10f89a6f12ea642e1286d830,
0x1518faaf0e62d8100852f42f00a8420d000a840a1db19ed01fdb972e001530a6014ea82d0ea8d670150ed8b01ec8620e000e864a16ead8900017308a10a4d23010ac724f0108640d0ea8d8700012ea6b01db0e8d0a648c3000192a6900196c690150a84d16cb9a700428700f001db6e810b8da4f1492f66f1928de7001d50ead,
0x14b2f68f130c986f042a6e0f0018c8670172a64d14b93a6f010e864d18ca642e172d9a301fdb820e150cb66f1f8c860e0eac926f01db308d001952e5064a8e2f0018ca67001730aa00eca86d10f2b48f1498da6f000ea42a1286d810001750aa0a82d81012a99a701738fa6f10b89a6f1b72c60e01b92a4d0a864e0f12a6d810,
0x1b8ca8d1464d630130a7850172cb87014b87a4f01b8ca6d18c8642e01db0a6d1750ec8e1fdb90ce0150e82d17189a6f01db74ed1b6c842e084eb02f0150a86d00ea864d001db2e61518da6f166478300152ca4d1fc6420e00a8640d12ac986f1fdb8c6e1f8ca20e00108646010a420d172ed8901966420e0152c42d10ac522f,
0x14e842d0a86420e0c84783016ead870001db6e61512764f08462a0f0a98fa6f12a8d87014b8fa6f00150a881972c64e001b8c6800130ec512e6d8100150a40d196ca20e01750a4d14e8d8700a52942f014a840d00150848001972e51db93eaf106c924f0e86d830172c78100a92744f16c6b8300150620d01db6ead0642ce10,
0x1758da8f01daea4d001b72a90010e6460a842e0f10ac924f064a8e0f14b0f68f16e8d87000192ca91714faaf0ca8642e0018ec09150ed67000150e880850f42f0eb2d46f150cb64f192edeb01318faaf01db30ad0152c84d064c8e2f17593aaf150f9ad00864d2301508765012e8d8300a64d23010ec926f1738faaf0a4c720f,
0xa4e902f064cae2f001db5081d5b7eaf01db4ead0e64d23001b9286d1db59ed01fdb2c8e0018ca8706482e0f1752d8b0150ad650151b3c8f00186429064eb02f08462e0f00e8620d0c427810000a864616ca983000192e87150c966f001eca87010ea40d01db504d14f89a6f014e864d1f930ece01d50e8d00196c4906428c10,
0x10ec522f04286a0f001b50eb01fd50ed14f0b68f086a4e0f1092b46f12e6d83001fd4ead001b752b01db750d0a8c4e2f1098da6f0012e86701db2ead064e300f0e52b42f172f9ad01518ba8f00eca42d0a86d830001db4e80150a42d01d4a84d1db8de901758daaf00150e4810b93a8f0ca8781001db6e8d14b8da4f001db2e8,
0x150840d12a59a3001d750ed00150ecb000000001512f68f16e6d8100ca498300018ec2908426a100a486e0f00064209001530eb1fdb2c6e18ca420e10f2d48f1fdb4ece01db0a4d1fdb882e0c659a3013187a4f084e702f01d70a4d1fdb52ce1086d2300150a60d012c864d084a2e0f00150a48010ea84d0170864d17193aef,
0xeb93a6f14b8da6f172d9a50001b70e9151b3caf14ea765000130ea700150e8a0014a64812e2d8101092f44f001b74cb16e6d8301db9ded000eca64d014a842d150e7650014ea64d14f2b66f0018ca47001752c5001b30cb0a62d8100c64b83012ea7c500852b42f00148648150c964f10b8fa6f1fdb864e001b6ea91972c62e,
0x14a86800130e691b72c80e0ca698301084d23010e8d23000ec864d170f9ad00642ac1010a8724f16f8da6f150e964f0152e84d1930ec6e00150ea8172c783001730a8d1512f64f1fdb2ece0174a84d10a8d270001db70801750e6d1b72ca8e0e8cb26f0eb2946f12ec784f01750e4d10ed9a30104e722f00130ec910a8d250,
0x10ea926f0a482e0f1fdb952e0a486e2f1738ba4f12a6d830001db527010a864d16c79a300012ec890012ec091fdb8a6e000c864910b8da8f1b739ed001daea8d10ec724f0000001210ea724f000ea64a19530ece0ea8d83015187a4f1ec8642e064eb22f0a42d21008426c10001db2a80174e64d1708da700c6438100a86d810,
0x1db8be7012859a3008642c1001b930ad17539ab010ead2300a642c101f8ca42e108c724f0150ea2d1086d2100172e84d10ecd250042a8e0f01b92e8d12e4783014b0f64f01db502d0842ac100e84d23010f93a8f130c784f0ca83810084a6e2f108c522f010a620d150ed6b016c8b83000190c291318fa6f1f8c820e00196c29,
0xa4e722f0150e64d08642a1001daa84d1518fa6f0010e64a130ed89000ea820d010ea86d10ead29010b8da6f14f93a6f10b2f46f0152c64d01db50ed14b2f64f0152ca8d0018ea67130ed8300148640d15189a6f172c983018ca620e12a2d81010ecb28f14f8ba6f1512b66f084cae2f010e420d0852d42f0152ea6d0864ac30,
0x10f8daaf001972c914f8da8f0a64ce301fdb2a6e0ea6d8101493166f14a8d67010f87a4f0e847830000ea84c0172ea8d1098ba6f0ca63810150eb68f18ca860e10b2d44f001930cb064e902f172cb83001db0ead0ca878300842ce100864ce3012a4d830001b7507000a64291498ba6f01db4e8d12ecb88f0018ec85130ad890,
0x1db9de70001db0a8174f9a900174e86d0ca6420e014a420d0170ea4d00e8420d01730a6d150cb68f01b92ead0c843810014e420d0150e42d1930ec0e0a993a6f01b92a6d17539ad0084a6e0f00130e8914f8daaf0152ea4d01b8e64d1d759ed00e98da6f000ea64b14b0764f01db484d12f8da6f18ca862e0a846c3001b9308d,
0x1718daaf14f2b68f01fd70ed0153042d00ea420d001b974a16c8785000192c091f8c620e1fdb0ece1d719ed00018c84701db708d14f0b64f01db0a8d014a640d174f9ad00e52742f10eb9a901508d6701f8ca82e0150860d0864d0300e4cb22f1490764f01db084d14b3166f0e84d83016c8783014b2964f00150846192ade70,
0xe98ba6f0174a86d0642d210000eca6a1fdb842e10f8ba6f10f8da6f1db8deb00e64983010f8da8f1eca642e174ed8b016f8daaf1f8c862e0a84d230001862090153084d15193aaf0173064d1512b64f014ea86d18c6420e00e8640d1728d87012b8fa6f000ca865014a864d042cb20f150ed6901304d830000000151092b44f,
0x12e59a30192ede7010a8d2300010e648001db3080170a64d1972c86e0e8c522f0e64d8301738daaf064a902f001b72c700192ea70150a82d0c82781014f8da6f130ed87000170ecb14a8d8701518fa8f0ea8d81001b8e86d01b92e6d0174ea8d0175084d0150ea6d1fdb2cae130ad8300eb2d44f01db746d0018c6290e4c722f,
0x152ca6d00196ca90152e42d10ae926f1064d23014e8d67017389a6f1b752ece0a4c8e2f0c8478100150e86d1eca820e1eca860e1ea6420e064a2e0f000ec64c1518ba6f0e6c924f12ec986f104c922f10b8fa8f01b8ea8d12ea78500ca478300e86d8101db39ed001b950ad0a284e0f082a4e0f00192ecb10f2d46f0150842d,
0x14f2b64f0a462e0f10e4d2301fdb2c2e1512b68f01db730d0a92f46f1b72ca2e01db748d000c642701db506d0172a84d0019286b0a92d44f1b6ca80e0017508a00174ea81972ca6e0a8c6e4f172c3810000e864c1758faaf0150820d01fd748d0a4278100a92d46f10ecd230172ad890150ad6700a64d830012e864d1750ec0e,
0x10f2744f1042d2100018ca6b104c722f084a702f0a84d03000196c8917387a4f1282d81010b2744f1930ec2e001730cb0e92b46f01daea6d0150e84d17593aef01dae84d0eb2744f1492f64f0000001101db4e4d12ecb86f10a6d2500846300f15193aef1f8ca86e16c99a7010ec924f042e700f10ecb26f0174ea4d0a426c10,
0x152ea8d1f8ca62e1718da6f01fd4e8d01d50e4d01db74ad16a6420e0a84ce300012ec6901db4a8d1492b64f108cb26f192ade900150a64d1fdb860e01b92e4d150e764f0148420d0014e6481db59f3018ca820e10f93aaf12e4d830000eca8a1508d6501fdb8a0e01b8ea6d10ead27014b89a6f001b50e914b2f66f1972c20e,
0x108cb24f0019752b0018c609001750ea1738ba6f150a765016ca78500018e8670e82d8101fdb8c2e1eca862e001b72e900192c8917593b0f010a842d10ea924f10e8d270108e724f000e842b01b9306d06482a0f01db70ed0a72d44f1284d830001b6ecb01750e8d0ea8d2701daf9ed0196c642e0008642901db306d14f93a8f,
0x1db4a4d0e92744f14fb3c8f0862d81001db508d14ea964f01750ead150eb64f01db4a6d0eb8da4f192e642e0a8e704f150eb66f010a840d150ad8701fdb8ece00150a681512f66f10b2944f0018a8671264d8301fdb8a2e12e8642e0152864d1098fa6f000ca8671db93f0f00196c6501db50ad0eb87a4f0152e86d0c649830,
0x14f93aaf010e620d150c764f1fdb8c4e0ca4381014fb3caf0108420d1714fa8f1b6ca42e10b2d46f01b8c86d1484d6301fdb862e01b8864d0170e64d00150eaa172cd8301fdb2c0e01b8c64d0ca698100a8c522f16ca781010f2b46f01750a8d0150ea8d14b0964f010e842d0c86420e00192e650a48702f14ae964f10ecb24f,
0x150ad69010b2d48f1512f6af172ed8b00a4c6e2f0000001616ca78300642d81014ecb88f001db4a813189a6f130ad870000000141308d8700150a80d00192a670010a64601db70ad0010ea8612ead8901b72c82e108eb26f1493164f0152c86d01b8a86d001b72c9104e922f1712ba8f1fcc642e0e993a6f0175064d1d5b7f0f,
0x1db304d01730a4d0ca2781010ae924f064e920f0c6298100a4c722f130f9ad00150640d1758fa8f0a42ce101fdb886e16eadc70000c864a010a640d0e52942f]
private def learned0 : Array (Nat × Nat) := #[
(0x1a69a726d5,0x3680590),
(0x9624ae,0x3900570),
(0x1b69e726f5,0x4480590),
(0x2b84a2027,0x4700570),
(0x11e9a724d5,0x5280590),
(0x1bcc8e2249,0x5d00b40),
(0x1f7ef7c,0x62809b0),
(0x6f8737f79d,0x6d00590),
(0x115c68c,0x7700570),
(0x2369e728f5,0x8200590),
(0x2af8f58,0x8a009b0),
(0x1ae9a726d5,0x8e80590),
(0x1ef8af8,0x91009b0),
(0x1e9a720d5,0x9300590),
(0x1ef4f3b,0x9500590),
(0x1a28cf5,0x9980b40),
(0x34e4daa46f,0x9a80590),
(0x1f7ef7e,0x9e009b0),
(0x2350d1c6f3,0xa180b40),
(0x4e86276cf3,0xb200b40),
(0xab88e2249,0xbf80570),
(0x1ef88f8,0xc1809b0),
(0x95c24c,0xc680570),
(0x2af9158,0xcb009b0),
(0x135049c2f3,0xd000b40),
(0x1e6ef16,0xda00b40),
(0x1139,0x6a016405a01bc0),
(0x1a2ecf6,0xde81bc0),
(0x34e4daa26f,0xe080590),
(0xd5c46c,0xe900570),
(0x1628af3,0xed00b40),
(0xcf4,0x78805a01bc0)]
private def learned1 : Array (Nat × Nat) := #[
(0xd14,0x21004300),
(0xe71e3a2d1,0xf201bc0),
(0x237f17c,0xf5809b0),
(0x6f8677ef3d,0xf704300),
(0x16288b2,0xf8042b0),
(0x9e9a722d5,0xf880590),
(0x22766d1,0x7cc05a01bc0),
(0x36722faf19,0xfc81bc0),
(0xb511e6291,0xfd80b40),
(0xde86f3,0xff80b40),
(0x26b7137,0x83005a01bc0),
(0x1ad08d84f3,0x10700b40),
(0xd7a,0x4402c820f0),
(0x1b508dc4f3,0x10800b40),
(0x3682f8337d,0x109020f0),
(0x1a80d1,0x10b04300),
(0x11a88d1,0x10b84300),
(0x22d0d186f3,0x11000b40),
(0x5b42d9,0x110843d0),
(0xae91b228f,0x112843d0),
(0x9a84d1,0x8d005a01bc0),
(0xb515e62b1,0x11d80b40),
(0xab892224b,0x12280570),
(0x2b5115c8f3,0x12400b40),
(0x5342d5,0x92c02c820f0),
(0xb6a2762f3,0x12700b40),
(0x23515e68b1,0x12b80b40),
(0x236a2768f3,0x12d00b40),
(0x5742d5,0x9b402c820f0),
(0x1a76d1a,0x13784310),
(0x1c512b2697,0x13d042b0),
(0xd3a,0x9fc02c820f0)]
private def learned2 : Array (Nat × Nat) := #[
(0xd1a,0x22704500),
(0x11e88f3,0x14680b40),
(0x22760d1,0xa4805a01bc0),
(0x16286b2,0x14c042b0),
(0x9e91b228f,0x152043d0),
(0x1c516b26b7,0x153042b0),
(0x22f8918,0x15a009b0),
(0x6f8637ef1d,0x15b81bc0),
(0x1b40d5,0x15c84500),
(0x11e91b248f,0x15d043d0),
(0xd58,0x73010782c20),
(0x1b69272695,0x16480590),
(0xe28472,0x167042b0),
(0xd626ae,0x16e80570),
(0x2af8758,0x171809b0),
(0x1a32cf8,0x17781bc0),
(0x1b6a2766f3,0x17800b40),
(0x26fad7c,0x17a820f0),
(0x11aa68f,0xbe802c820f0),
(0xcfa,0xc0c22804300),
(0x2afaf37,0xc6416104300),
(0x15b4ad9,0x18f843d0),
(0x4565e2e0d1,0x19081bc0),
(0x23696728b5,0x19280590),
(0x5a82d1,0xc9805a01bc0),
(0x740d5,0xcb402c820f0),
(0x15aa6af,0xcbc02c820f0),
(0x2af8958,0x19c009b0),
(0x4df55aa2af,0x19c820f0),
(0x137c,0xcec04d842b0),
(0x135c,0x65c161046e0),
(0xd7c,0x231046e0)]
private def learned3 : Array (Nat × Nat) := #[
(0xd5c,0x75422d84700),
(0xb509e6251,0x19f00b40),
(0x2b50d5c6f3,0x1a180b40),
(0x235091c4f3,0x1a280b40),
(0x1e711b268f,0x1a304700),
(0xd18,0xd5410784310),
(0xcf8,0x23004760),
(0x22762d1,0xd5805a01bc0),
(0x1e708f4539,0x1ac846e0),
(0x11b48d9,0x1ad043d0),
(0x5aa02f,0xd8402c820f0),
(0x1b515e66b1,0x1b280b40),
(0x6f8573a0bb,0x1b3834d0),
(0x11628ae,0x1b480570),
(0x4e837c35bf,0x1b6846f0),
(0x6f84f3a07b,0x1b9034d0),
(0xda86d1,0x1bc04300),
(0x2af8b58,0x1bd809b0),
(0x1b648de249,0x1c2043d0),
(0xcfc,0xe2023804770),
(0x22f8f18,0x1c5809b0),
(0x1b511e6691,0x1c800b40),
(0x22d09184f3,0x1c880b40),
(0x11b48d5,0x1ca04500),
(0x1e78f39,0x1ca846e0),
(0x6f85b3a2db,0x1cb834d0),
(0x11e95b24af,0x1cd043d0),
(0x2e70d74739,0x1ce046e0),
(0x135a,0xe7c02c82c20),
(0x1137,0x21d848d0),
(0xef46db,0x1d2843d0),
(0x6f8573a2bb,0x1d5834d0)]
private def learned4 : Array (Nat × Nat) := #[
(0x37c2f9d,0xec41a684640),
(0x2b5095c4f3,0x1e080b40),
(0x1e95b20af,0x1e5843d0),
(0x5b42d5,0xf4002c820f0),
(0x6f84f3a27b,0x1ea034d0),
(0x2b6495e24d,0x1ec04700),
(0x6f85b3a4db,0x1ee834d0),
(0xd3c,0xf9c237020f0),
(0xd1c,0x72c21884980),
(0x14512b2497,0x1f5042b0),
(0x11aa28f,0xfb0237020f0),
(0x22f8b18,0x1f7809b0),
(0x3688f6027,0x1fc83f40),
(0x9e95b22af,0x1fd043d0),
(0x179d,0x10601a683fb0),
(0x139d,0x1480d3422803fb0),
(0x119d,0x22e0d3422883fb0),
(0x159d,0x43c12341a683fb0),
(0xf9d,0x24883fb0),
(0x2b69e72af5,0x1fe80590),
(0x133a69b,0x10141fd834d0),
(0x23eaafa959,0x20384a30),
(0x1b3913d,0x102405a01bc0),
(0x16284b2,0x207842b0),
(0x8acc6f9e2ef1c,0x92a006c086843e291e320c464895303a001e800483fb041e11b81fa043d0),
(0x22b251748b93d4f3a4f22492bf4db68d4579013449a4af,0x317038a005022a88dc03462054141124417b42a5c1a08c8b138604205cf048005c412541fd834d0),
(0x115928b8c5d22e4f53ce93c89244b057e9b6cdaaaf2,0xee08709629b2834880aa4a4f0493029e32a80168168090012540590ca51822412450a8c1c28dc083c1fd834d0),
(0x115978b945c62e91727a9e749e44922582bf4db66d5,0x3b821c258a6ca0d2202a9284e1278249848b044c12ac0248a151838470c240049508dc083c1a683fb0),
(0x22b23173ce809d738ad9,0x21c00ee2ca0d629c270926122c0e1848008d630b8589924008dc0fec1a683f40),
(0x8acbc5ca2e31748b93d4f3a4f224912c15fa6db,0x68200b40a78226195a08545af0c2e1626491017094ac05c40e781200480092a0d341fd83f40),
(0x8acbc5ca2e71736d1a415fa6b1,0x62018d0a09310863e80b502c4127631e81d6148a013a07800570b4d07f611b81fa04a00),
(0x115978b9c5d5ea69025901249628d8,0x58020a31ec5e2823e01f405a81620bf40)]
private def learned5 : Array (Nat × Nat) := #[
(0x8acbc5ca2e7177df2bd4f38af236d1ac8d2046c,0x82831822c2326c0ff00f418ea12c00af84af180402f448c03de01920fc04358bf4041e11b821e81bc0),
(0x115938b9bd4d5eada37911b44968d9,0x47b028808e8123007405ee4c3c84e891318f4326c46583f408dc0d341fd84700),
(0x157c78b945ce2eb1748bbef9e748f73ce2bc95b06da,0x144092809182450468102822d452c095521fa43e80b502c419640f685a98a9c014452c40830b1b155a2c904a988f02192106c0358a9605d403d814b842807e80fec21e84a00),
(0x115978b9c5df7cf3a5791abd15ed9c3791a4049646d,0x96000a1155223463e80b502c416a632c807c98a2252c0ba81fa04a00),
(0x157c78b945ce2eb1748bbef9e748f73ce2bc95b06d8,0xa01a312346b488af88fa01f032c05620b3c01ee31d445f920201e8033460100bd196802c85ed09ae120c2fc056583a106362ab4592095317bc106c0358a9605d403d814b8428021032cc1fa020f08dc0d341fd84a00),
(0x6d41268134db24b5,0xf7007408600a0840a069a0fec21e84700),
(0x1e74ad93571b649e426f,0xfa04bc512020c804e135c21d00b60130015647a0a3982a90092291064809b50248009811902ea06e212585330c2e08e00d341fd843d041e11b81fa04a00),
(0x4f556c92b804c8af,0x2a902d829104d70492009c07a461e834d07f611c0107846e0),
(0x4564e2e4f556c91ac4a299d,0x54222003c1920001c02482a912d425b050491ae0310016410783fb069a11b821e83f40),
(0x4564e2e4f5235894451e2ae,0x222049002d421241209aa917f6083c23703f40),
(0x22b2f1738bbce8da8ad935700988d64f2,0x74015649786368930097400540590cb902a632dc970824415d4106425c049614cc30b81b8846e087a083c25003f40),
(0x115978b91c8da84f3,0x48302a610f84ae93f40),
(0xabe3c5ce2ef3a47b9e715b2026,0x3e81620b1b18ea32dc8fd0ae10976291060d811806e212f000d886b1850031c63803f408dc083c25001bc0),
(0x55f1e2e71779d23dcf38ad9,0xb1023a88fa23f424fca0c806216642de8c3304bd085c031c60d811808500fd023801bc0),
(0x4564a2ef3a5791abcf386d9,0xbf059a233465b00bd105a05a0029804f29062a58175001b18dc0fd010784a00),
(0x115978b945ce2eb177df2be5e74af23ce1b6092446c45a89355fa03a,0x35c0d18a1915a4500064a047a091402741d50bda115c32c45038a0238d408c814b03de08040c9056680bf219a22f457503fb069a0fd023704a00),
(0x115978b945ce2eb177df2be5e74af23ce1b6092446c45a89355fa6da,0x68c06b92d224322f686000a0718f4116404e8022075422b86588a32052c0c9056680bf219a22f457500f811ee33001a683fb07e811b810784a00),
(0x8acbc5ca2e71758bbef95f2f3a5791e70db049223622d449aafd,0x800086488d0c751028035c47a01a311642b488d70bda17420b2c0840cc101f023dc660029607bc02f45fa020f08dc0d341fd84a00),
(0x4565e2e51738bac5df7caf979d2bc8f386d824911b116a24d,0x432100051f147511e8126c63d80d716300160108815f0984046014b00bd18040c9065001bc0),
(0x115978b945ce2eb1748bbef95f2f3a5791e70db046c,0x22093a42b85d1821111ae48646000c7511e80ea84ff0cb112c20b2cc16890509860cf005f90cd117a28c814b02ea07bc0fc05920906155a21ac5a683fb07e8083c23704a00),
(0x8acbc5ce2efbe79d2bc8d5e8af3791a488da2d5,0xea825a10cf191428e864a0c7b04640f6854e010610d62fd01fd84a00),
(0x55f1e2e51738bac5d22efbe57cbce95b079c,0xaa816504b00b8085a832338d0122804e82f716a029185169144398a0f6856c8a9c05ac63e4e620106196a8ab44a98cbf00d628c814b022611ec0a5c21403f407f60d3423704a00),
(0x4565e2e71748bbef9e74af2357a2bc4f446d,0x3e80aa8ae024b00d4045a822d264671a01ed0c8a01fa441857b896a05882b889568a4615b2315459b8c8322886a7016b18f93196014c4358a32052c10d81fa03fb08dc0d3410784a00),
(0x115978b945ce2eb1748bbef95f2f3a5791e74d626d8,0x10c80d71754268c6000caf25a451e80af8b3c013a0160815113427b42414571110617e021f419b8aad16482f780358a32052c018421b0495019a2ba81fa034d07f60164250020f0),
(0x22b2f1728b8c5d22efbe27a9e74db64b0,0x4ae02be27404a3090d291e32541fd83f40),
(0x8aca45df7caf545791e80f4d9c258abd804e48d,0x2dc0f301db833c01b0084457b909220d07054237020f0),
(0x55f1e2e51718b9c5d62e9177df2be5e74ad8,0xe482000a0628b420cc0590cca094a241420891db20b0213c664839b121a4e7824789081906232466400bd198e10d824a84800386131814b80f6044c306c214029606e2083c23703f4069a0fec21e84a00),
(0x115978b945c62e9177df13d55b279d,0x4120992122c09a01c300b431985a683fb0),
(0x11ea6d447b1ab8db624a,0x92001240e481e8103405944a00b8327f6083c23703f40),
(0x22b2f1738bbce95b26d447b1ab8db646f,0x7a00248965192032ec4e482cb046412f00358a0f08dc0fec1fa04a00),
(0x115978b945ce2ef3a56c9e711ec6db,0x8b802501c503d031d44b289fa127e5064199086604880b84a5b83de199c133408c023206e212f000d886b185c031c507846e07e811c025001bc0),
(0x3ef91ead9c3571b68924691,0x7b4111c0fc0b5008da012814419e8179c0fd0237020f0)]
private def learned6 : Array (Nat × Nat) := #[
(0x2af8f1728b8c5ce2eb1748bbef95f2f3a,0x8320cc849f9866097645942680106155a2324267842e0978031c65f101b199801686330ccb06e208c80358c2808e00fd021e820f08dc0d341fd84a00),
(0x56c91b48d6027,0x20c8332127e619823803f40),
(0x8ac9c5d5b24f527911b409246b,0x974005409808b214bc12e420c82441970134824b0a66187a083c23703f40),
(0x4565e2ef1d38ba3e5ef6ad927a9e708e06da,0xb1023a88fa23f4334c03a015815b4446002d0c661978006c4358c2e018e31c01fa046e041e0fec1a681bc0),
(0x22b2f1728b93d51ea79c35713c8db646a,0x244045c2b849e3012410344f784e49490009401240f408fa138a0b1063a89fa1230006c61e83f407f6083c23701bc0),
(0x4565e2ef1d28b8c5ce2e9177df23e5e76ad9,0x2140846320c4590953097201d09220cd319a4135426a042e0978031c40d8bb6199806ec1d781ef031e4168633086b183e2fd0107846e08e010c01a683fb0),
(0x4565e2e51738bab6049668e37aabd4db66d8,0x4b201f262f407a10b2135c2e840a98bde044c23d80b50bf4041e11b81a683fb0),
(0x8ac945d5e46af37aabd4f386d9,0x16680bf296c03344b4002d017a213c8298483103631b81fa020f0),
(0x115978b945ce2eb177df2b6049668e3481bd55ea79c,0x25900f02962135c592095319b0089847b016a1),
(0x8acbc5ca2e31738bac5d22efbe57cbced5b046b,0x264830a1268070c26c83fe075e07bc05c918f2234498844e88d304b025549c18c1f144c2a5c1a683fb07e810c023704640),
(0x4565e2e51718ba45c8e4fbe79d93d55ea79d,0x91003e84bc03cc02602648a31161432540e1806107e811401fd834d0),
(0x4565e2e51718b9c5d62e9177df23e5e76af2357a2bc8d4f38,0x6780b48d7b90f810be63dc5ed09a304040b2c0840b8622b0086447d090610e810005620aad12a62f7823a8cd80036336c1db0bfe075e07bc0358c1f13f42460237020f069a0fec1fa01bc0),
(0x2af8f1778e945c62e71758ba45df7cf7c,0x32202b03068084009d031e137026d029701ec089866b041f19a2109820e8428069a0fec218046e0),
(0x8ac945cdb42da57a2bc8d5eaf9,0x123016c893b16466b58d0418bd016024f460f8a96169a0fec1fa04a00),
(0x22b33a028b83685b48f479da2c8964492358a2c4092475,0x29104ba2864494926924d06bac16682a5328447d41bc924f204a44145ed0bc408180b785d61c590370107c65003fb07e8128c23704640),
(0x456462e0da37a11bc0e0027,0x47900ee218464e88aa30fa6d341fd83f40),
(0x11599d03c5ca2e31738bac5d22ef39,0x59a050893018b3320a33800ea09ba16e02be0873013b19be100813e927207680ee426f041f16d025d05920bde08002a5847b022612c406e020980c9083411e82520466092e1228084009d00b400880c7846e09460fd0250043d08c80fec1a684300),
(0xabe3c5ca2e31738bac5d22e4f557abef9b3a026,0x3b909a221609b519051488325024504bc01300420035897412c4125c214043d07f60fd0228034d0),
(0xabe3c5ca2e31738bac5d22e4f557abef9ef6d9d,0x9c81c3113d243222f45e2929c29c410004b500f6044c226023d04660210027402d042807e811401a683fb0),
(0x55f0a2eb1748babd5f7cd9c01391b88f0af8,0x7241000503145a106602c866504a51900070c0720411203611f80ed904f14e40ee420d8428041e11b81fd834d0),
(0x55f1e2ef1d28b8c5ce2eb1748b93d4deaaf547abef9b38027,0x9b003d81130cd603ea206880d8cdb09a213901ef09032596523c4fb03701242719c0358c2809ba083c23703f40),
(0x22b2f1778e945c62e71748b9bd55ea8f57df3cecf3846e,0x26c00f6044c33580fa881a27bc206c637020f0),
(0xabe3c5de3a51718b9c5d62e91779c3ef9b38af9,0x9b8136814b80f6044c33580fa8a2d21f023dc5ed0a02020c21d01568953190653980fb037019b60ed8668806b19ba13940dd83fe075e07bc214020f08dc0d341fd83f40),
(0x22b28d058b91c95ea0262589ac516246f,0x8642000a3e222643d0019849b18f60c6002c010511ba30081f8096d16482e186419421114431c01fa020f0),
(0x55f1e2ef1d28b8c5ce2eb1748bbce1f7cd9c,0x20a0e6c42c090d286c125400d848f109e2f38674027207680ee427384e5023001ac4f783af07fc06ec21403f4041e0fec23701bc0),
(0x2af8f1778e945c62e71758ba45de70fbe,0x1c3021914e40f14a688c0012d4107c04c047a09c63388084009d09d207bc1ff042807e811401a683fb0),
(0x11594681c5d62eaf52589ac5162d9d,0x78a08642742386109e10004b5009808f4042004e806b17e811401a683fb0),
(0x8aca340a2e71758ba45cdeaaf579fbcf5b42af8,0x4141cd8858121a50d808584950540006c027888f191e2a1027581c804e40ed01dc83f4041e0fec1a6846e0),
(0x8acbc5ca2e31758ba45c9eaaf557e9b6c04c79d,0x58020a32b88a30b9b13a02434a1b0495091e2fd010783fb0),
(0x8acbc5ca2e31738bac5d22e4f537aabd51eada157e9b6d5b6026,0xe8134c45594d508e610b802488c71920253c492023915c20af0522084f2978006c676806b17bc223c507846e08e00fec21e83f40),
(0x115978b945c9ea8f536d809cf38ad9,0x4d209aa10b806389d01206523c63803f40),
(0x8acbc5ca2e71727a9bd55ea8f536d9b6404e79c,0x9b003d81130cef0)]
private def learned7 : Array (Nat × Nat) := #[
(0x8acbc5ca2e31738bac5d22e4f537aabd51eaf7d79fbcf5b42d9c,0x1c8021652b895004f0028c274048194ee07bc223c6478ad405080708676011807e80d341fd81bc0),
(0x56faaf93be9d03c5de3b15c,0x80802f45f212d617bc03d811308c908cc074c084005a09e200d80e10cec070a0604211010f082e13a80dd83fe075e07bc27083bc07480cd81178167023010a01fa043d069a0fec24201bc0),
(0x115d06d145c8de027,0x8280308c9d10fa6d341fd83f40),
(0x22b2b1578bc5748ec517,0x5980e0020a26909dc807c29bc104c25201ef16d4491067982f8297803d812e006b100a4f781a40022091402600648108044c319802d014809460fd01fd834d037810f422804a00),
(0x2da3479c5627a46b,0x6201fb0a0931086d341fd83f40),
(0x8accef922ad9d1299bd15f68b23591c5cdf6af8,0xce04e4086441794f507e6304040989e331be489c0260bb400440420245016a08f4027422e886b19400fd01fd834d0),
(0x456677c9158aeb675ef6af21299bd162e717,0x6200b645919ad6317a04f467b00f604b81228233005a01c0100063d009d06482324084034d07f60fd0251843d0),
(0x9df24562baada46d1b685b4f7b579094d5e8af9,0x31c0b6441792d639ea03fc00583ad2820204c62e8b23308a65c4df590bd04b002c049e88d3169a0fec1fa04a00),
(0x4564db4af857da2c8d2446a,0x19c09c810c882f2),
(0x48a83685b48f2235a458d1f13d,0x1cc026e065411740320cf5210c0bac53499b807e8128425184640),
(0x13be6ce894d5e8afb38b11acd1b13c,0x25e01623020022831c28200e08011049409140fd01fd834d0),
(0x8accef922ad9d479094d5e8af857d9c588d668d,0x4dc0e60a2e832a01fe419067d088609f609c88671022013a04201758a69337012281fa04a1094611901fd834d0),
(0x22b33be48ab6755e48f2129abd11e8af857da2c8e2c6b0,0x4f501fe10404098be637304e30204045d15ec682c52c0cfc05d629a4e7c83eb217a008804e81080370122825003f4094611901fd834d0),
(0x8accef922b15d6cebded5e48f2379094de72b17,0x9f213d41f98c101026278ce2e88df24b6289c17c10650098293c67e84f706483000470002208f4032420d041309f012902450108013a016825003f409460fec1a6843d0),
(0x2c562ba0da46d0b68da825337a2c58d22917,0x1be078c0428013024e2e6453099ec15da04d825004a30),
(0x8df2455b3a02634991b04e268c,0x15383a833f8437cc6e888502da20880d40c940914128c1fd834d0),
(0x46fa2f915d6ce80984a6af447a1bd162c46a,0x4c061624e85bc99c007b42e3c86f8af82388032015909ec2a00078c1b9881304fa4fccdf5802f19fe0c88469045701de1270011009d013004200dc048a09460fd0250046407f611401a6842b0),
(0x11599df46fa2f915d6cebded5e48f237900984a6f39,0x38c08100e6058e13e6071a004c17f0a6139fa4d9853e9bb016e60c749758a693a0213f827c041308341290069045701de1270011005a013a04200dc049409140fd025004a307f611901a6842b0),
(0x456562af3b56d23685b4af279c092d63a46b,0x3100824c72886706e629f49ff10a807da49604aa9263046a2a949758a69310872200dc034d07f60fd025184640),
(0x22b22d079c092d164af4,0x1900de49ff12750),
(0x2d652b31598df45f1e76ada46d1b685b4af24790099e704f4,0x16c827415ac6c8cc5e807f1a080dd4186102f154a66ec91a800a21f4340c0d78aa711a247f094d8b6f14a24d38869045701de12700ab81b809280d341fd83f409461190228042b0),
(0x16b29598accefa37d17c8aeb675e76af24791bc8a2c026,0xbf412210bc26d43414281005e10b40274084048a083e2fd01fd834d0),
(0xd08ae809c9248fa,0x30104d44bb481384a30),
(0x162a0da36a009d1e849225923ec8d8b16,0xdb8301019004d84f6119f161023844718a07363a00a44c5037311b23164250048e0),
(0x22b2b158ae83691b46da7bdabc804e8f424912c91f646c,0xdb81a306020338956921919f22f14832827b18002380284013d217a31e804c00c907e8128c21e84500),
(0x11598be03422ba0da56d2368db4f7b1682bc804ef39,0xa5c01793a7227e496017613eb26cc219814e1a7d3a12141c03e138f2826106825200d208ae03bc24e046602426fd0251842b0),
(0x15be5aca566af93be9d046fa2f8f17,0xc201f4c0408d0056427b08c50ac6180c44009ff109f001441fc87d08bd178a4a70987034b0134342824e89213a0c13d008f91531588289862181b80192026023d0466083e3228084009d00b400881a4014809e412a4233842808be03bc24e034d07f60fd0232043d08a012800de042b0),
(0xf16068009c964af2,0x80c062805001f21),
(0x5acc6f922ab1578b367404e8f2,0x3f80708c7c06d6143000412b213d84b18480114526e22144d49827820c221f4c5b0a38060229a89a90152122c033064504590130127460988a91854242014e147312ae01681e2942314be2484caa002209100274250034d07f60fd023204500),
(0x24562ba0da23522bcd1a06b,0x2f031c4b6451b1201362871641a683fb0),
(0x3d6637c91558abc5a2bad9d0139a4115e68d,0x800c2262850392cf21c604e0d5f802a20fa70f0a1f0a93100c743815909ec28b20260084049d153851cc4ab805a02ca4f14a118a5f124265500110488013a0d341fd84a000b20fd023204500),
(0xb597acc6f922ab1578b4575b3a027,0x52609e0803186111d421f4cfb88d0045814305360c4b1220543c2240c860a1a0f14a118a5f193a2484caa002202ae0168244009d013004201a683fb07e8128022804640)]
private def learned8 : Array (Nat × Nat) := #[
(0x5acac54db42d401311a89284b3,0x2a308b82a6c8fb88d11),
(0x16b31598df2c55e2c0da36d0b691b08d401323ccd1846a,0x18807a64354dde9b3f043a04c40828d11071248b0050026c112c2374600144b14be25b450c911021a820d04fd0c940882121804c034d07f6128005a04500),
(0x115958abc59b3af38235ac7449aaf2,0x29600b0740e050005a013a1250245038319400fd01fd834d0),
(0xf598df2c55e2c8da16a0098d1846b34d2c75160b16,0x6dc073894a114438e40dcc00480e5214666205049c2314be23c4e340afe1058244446c8c8807e80d341fd848e0),
(0x3d651b42d401312d09184f3,0x34008d02a50a4394720),
(0xf598df3c5a2ba0da46d0b6804c8af14811c8d1824b34d22c09688e0,0x74017601e2097c05190091a2a0120a0403e814984b644c4096929280fd01a683fb0),
(0x55f237cb1578b4575b3a0264799a308d64b2,0xfa016c88e8362a65d8078825f0810108c0b512092a2c09a096785140896144c08289af183610a0011047a091011204ab805a087210686290b1c271a113044e849407062210e45034d07f60fd025004500),
(0x4d5,0x2dc02e4277820a934d07f60fd0107846e0),
(0x4d1,0x22285180),
(0x2d65e2cd9d35b9a3de3a46b,0x5ec12f8362014650684c40ba2141269a4c421c2a113a06e024a048a07e80d341fd84640),
(0x16b31598df245562af166ce809849824b,0x104c0f1890010bc3400516992b105e2d480a90d12240047b0464088323f8408823d00980928122800983f532101468136084b2578419c1b98974220a458824b8488013a076094d926627e80fec1a6843d0a3002d025004500),
(0xb594acc56637d17c78b367404c24c,0x104c0548d0515f04da88ae09c4052c2fc8159088b2124678494c90dd2a360f20025937312e84af0933110521a4115c077849c0854216804e81080914058824b83f40946128005a0518087a0fec1a6842b0),
(0x2d652b31599df46fa2f8f168aeb67404cf39,0x34814184f90c3a08a40a5844984130834129002d009d02100344a8e00ef0938125024504a001680fec215834d0),
(0x78b0b40d248f2,0x269005e0c580a90bf40),
(0x4acd5f237c91558abc5a2bad9d01312c9e706f4,0x28b815521a81120643051e07504a9c4fe136f169c4da885e0af835d422680ab805a013004200dc049409140fd025184a007f61190228034d0),
(0x2af91be58abc5a2bad9d01312c91e646b,0x51702aa51204ab805a07e811401fd834d0),
(0xd5e6904579a344daae1,0x5bc1cb00020),
(0x8df3c5a2ba0da16d0098de66af28a9a4115e68d349245cd684f2,0x990394263056d818e05b2348405b805e130c20245a683fb0),
(0xf598df3c5a2ba0da36d0b6804c6f33579a4115e24b2351a35164692,0x2d9031c2b58c241c3c190e34880150abf12704b3c09b102f202611844b2934d07f60fd002c84a00),
(0x22bad9d1259a351648b5,0x6402cf25a444e0c840494091412801fd834d0),
(0x2d66af91be48aac55e2d15d6ce92c8de68f3,0x27405b22728e9080b700542afc692005e125625bc15691a81a4607b08b295121a400a9c4fe1299111631206430428004411e8244009d0130032424a048a0a20106c239895700b4004c2308908069a0fec02c80b40a301280228043d0),
(0x46f922a0da16a1abc4e09162489a4cd6024b,0xb6413a0802339465c00e002a7145207f09a683fb0),
(0x2da3799abde3a46d,0xb6416d8ad636466d341fd83f40),
(0x11be48a83685a802637a9abc4e09162489a4c8d86b4,0x7b4149805b10cd0),
(0x456637c91506d1b685a02d479c1abc4e09162489a4d16424b,0x3f82321a4c34101169ca00),
(0x9598acc6f922ab1578b45741b46da16d009849af3835789c1e3a9162489a4d67068d,0x6d40a584ae0b8637e40f20167936b24d06d381bb036f2a5207b084c01b80928128023204500),
(0xb594acd5f277d1be8be3c5a2bad9d,0x116810001ba2b188b68d2a005454a029382692a3c2d4818b01521198349404b0c7314be25eca8f851d01a2547028804940370055c245010800b4008820d842801a4115c077849c00b20fd005a046408a00fec1a6842b0),
(0x78b4575b38f1d01322c84a0ada,0x15c07e40f2002e92802),
(0x2d6522af1679c23c84944af01391e80f4adb,0x47e079001a082591d11608240099502f9345045b881589cd122c054845a05180),
(0x8df367004e07a58b22c49668b2,0xb7019501880bcc1590d190),
(0x1e2cd9c78e8b40d5e46d,0x2e7050049f4c7c9bf40),
(0x122af166ce3c74926ad5,0x72416d023804be30702128c90042a11b402483f4041e0fec1a6846e0)]
private def learned9 : Array (Nat × Nat) := #[
(0x11599df3c5a2be46f36d91b096ab17,0x1ee06fc10102bc1804012c59209dc03e4120c965834d07f602d028c03f40),
(0x1b38f1d3579b50090af3,0xf900802a0023e03f40),
(0x78b3671e3a6af36a22c88e0048,0xe207e40f200f90d320),
(0x4ef804c48d27a8e7011a8b1,0x300032425704491d180),
(0x9598accef922af168afb671e3af5f2499abcda86db246925d16439c,0x37e0f6c15e09cf209631f01e40d3407e414c41bb00bf216c34bc21902cb092a2b8859b8a38069c063c85a051808dc10c01fd83f40),
(0x25662b33be48aac55e2d15f6ce3c75ebe24a2499abcda86db,0x29601246ed8de405331a64080847b8535018607188f0936f21ba4b2c0c793832470128028c03f4069a0fec23704300),
(0x256677cd9c1251b69162026,0x284018606484e3109236de43748c793832a300fd023704300),
(0x5aca56677d1be58abc5a2bad9c4790928d5e6da,0x64c080017b33a243e04f088f7156411a852b1c4016e6248414e15370790097c02e928025b443c08c790cc162c0fd0107846e0a300d341fd84300),
(0xadf2d6562af166ce3c7452224a03d23515e448c,0x25100a26f00149802430b84ad48b71af902b6040028609d121ba063ca20041e0a30083c23704300),
(0x46f9e2cd9c03d2bc9164027,0x14302970c40083c07c85e4020f0),
(0x2b7cb594acc6f962af166ce23c849447a03d09e91a8af2,0x4620d382960b6f2a740a58434189233c254e423f03c804a4263c86609160940146023704300),
(0x2b7cb594acc56677d1be48aac55e2d15f6ce23c9ebe24a,0x2bc061234b4c258a800a7602c86528c950900070c208901b0a6c34e01d003750a6000bc5808b8324a4263c866095211681460107846e07f60d341fa04300),
(0x245522c491125abcd5b679d,0x6940e0044603f850d82070c950900111c90783fb0),
(0x245522c491125abcc0582d4,0x34a070022301fc2),
(0x12455b66b035780a0de604b,0x3dc07c0273012c0a380b80b4d07f6083c23700b40),
(0x91578b3671e3a916248892d5e66af,0x3dc10100f8047007f00e00d3f04be2834525053211f223c0514847c003634f4140034d07f6083c23703f40),
(0x2455e2cd9c4793c74496af3,0xf7007b819b007c10c8955802f0a3c4dd4aa0004b1500054858b046d188e4d481a683fb00ae02d028c046e0),
(0x16b2b1579c1a4492224b58b22bcd5eadb,0x1ee080807c001a045a0400163110a03d8206c64a88b914ee032053108f010be25dc5a683fb041e11b81fa04640),
(0x16b31be48aac562baf3878e9a4492224b128ac5916239c,0x68829b135e09449861d07288008c493b9c1e092a120000d81ec058c2320480123216f249a491699fc286403e0651820f07f611b825003f40),
(0x5acc6f962af38248892c4a2b1645880988d42d4,0x68829b135e09449861a3124ee725400d81ec058c2320480123216f248b4e3484a307f6083c23704a00),
(0x16b2f166ce3c74d2249101d11a8da868c,0x2da04be2808c45101a03262400163110a031e51a823704300),
(0x9596ce2c58d5e46a0172c75e7a6da,0x24d0474230c9b9828424ac463ca3704300),
(0xb594accefa37cb1578b3671e3a691248892c4a2b164589abc07446a,0x1db00c30a6629349010d46065c0a584c908c805642e18cf615450902006c64a8c7b086c55100c7926a188011a81fa04a0041e11b81fd84300),
(0xaf056f96b29598accefa37c91558abc59b388f2,0xd2808c82b1147c284cdeb020018f60444531010028d2255485c9baa34d2151c07b854308bc11f817383c803e435041c70d3c06fa2d4818b01d9122c03304ce8a52131e546023203f4069a0fec23704300),
(0xb1538a9240090b16358a36cd1c2d5,0x52a04a00118408134e0ec043390b2135c23dc22488f8041e11b81a683fb0),
(0x456637cb1578b4575b3871547991ac090af2,0x40b067e0ff0098818a09020340a0883a1212c32940d7007804be22c80bd9067175e04381b98c0824fa4c70a34854902344b5c17380a003e429b04c7908b141e0fd005a034d07f611b828c04300),
(0x11ad5e66b1,0x3d00590a14294a3084208947c2126283c23700b40),
(0x22b2f168aeb670e2aad402411b4d642d4,0x3b000ba43e4e398a5f12f64ebc204131c231e4fd023704300),
(0x456637cb1578b4575b3871547991ad166048,0x40801ec44a0a991a9520f4203c211844b009c42c840d89ae192a23dc08d1449186c43e0109854c02322d288200d4b0a9407a442109e118e0083c237034d07f60fd028c00570),
(0x3c59b388af024abcc8da2d5,0xad025f0454312c239811b116428e8cd708f708f6112447c01e9141e11b81a683fb0),
(0x8df3c59b380495798ac05186f2,0xf000c0157031201e23094940025f00f42d341fd83f40),
(0x11be58abc59b3846b45981255e646d,0x936032c21194731a9e0bf8623054e0234484c08c8b4a23d221084f08bf40a3011b810780570)]
private def learned10 : Array (Nat × Nat) := #[
(0x78b4575b3851535811b133a6b2,0x17807f135d230c2a4c205943e044e0e848fe8bcd11e021741b9942e10f006b820884a507e8083c1fd834d0),
(0x1e2c5153581abd33aadb,0xbc03f89ae91861526102ca1f0018074247f45e688f010f006b820884a507e8083c1fd834d0),
(0x237cb1578b4575b3851535811b05a88d5,0xd780d124ac6af05d09961187c20241401d520aa2104425281ae03fc02c80258ae7185c2fd0107834d07f611b828c00b40),
(0x46f962af168aeb670a2a46b4599ac08d82d4,0x3440d782bc14266f1408d1c231aa6012c5738a5f141a2fd028c00b40),
(0x237cb1578b4575b38515235a2cc0926b0,0x108c0590a3e335c31ec2248d5404be28346a802e7141e11b81a683fb0),
(0x2c55b38f1d58b12c533a6f3,0x8160ff019f818a026203409d0909615b401e022481ae0902104425283f40168083c1fd834d0),
(0x16b31be58abc59b38f1d58b12c4d1c46c,0x34414d89af03b02710db1116115b065ecd88825f0aac11240d701fe0164019c5b9898f29460fd028c834d07f6083c23704300),
(0x5acc56637cb1578b4575b3871528aa3cc8d68b3,0x11ec2348a3a04fa155c08d12d7014007c85360d4b18bc15542a683f40),
(0x115978b4575b3871547991ad1642d5,0xebc204115a261e64a092f829528460ecc08d122a10be25dc42e811122aa51206258049116432404d708f7089a312447c018f27062fb89fa020f08dc0fec1a684300),
(0x22b2b1578b4575b387153580b50d1c048,0x3c0846401c12f884902f655311d7834a281041004c7931c20b2083c1a683fb08dc0fd028c04300),
(0x8df3c59b38515479abccd602b01482b6c0928d5,0x6d805d82a78a5f089031cc0248d52200e22c801e020f08dc0d341fd80590),
(0x22b31be58abc5a2bad9c38a94551e6af33580b515b668e,0x224036c28da25d8212954f14be108c2ad855a088c10e423703f40),
(0x11598df2c55e2d15d6ce1c54a2a8f3235abcc5a8adb,0x44808da25dc120811a3ab8152c23703f40),
(0x456637cb1578b4575b3871528aad651e646b,0x11102aa4174890055d0ab20fb8aac03f40),
(0x3d648e02d4357ace04a046d,0x1b701ce25284510d4e03f40),
(0x122ad9c2482c7562c916257893cdb624a,0x3100c5096e36825200072001b04702b2c9808a9907f6083c23703f40),
(0xf598df2455b388f32352bcc5a8b1d58b245891aada,0x12180b28c2d157e4a081691d6004ac0dcc6af842918e41248417000905ee4a00cab812002360cb04458a0f0a3011b822800b40),
(0x48ab6711e66f358eac5922c48d146ab6c9e6ad4,0x450158099508f016d8017c2490c731890222c68c00b40),
(0x237c9156ce23ccde62d458eac5922c48d1469a4d5b64f3,0x1fc054e0a644ca19f8139270f860e0490042a0128024856201162fd010783fb069a11b828c00b40),
(0x14551e626a1289458db6ad5,0x700b7835d090c017860e041408fa08540250049041e0fec1a6846e0),
(0x7acc6f922af166ce14551e646a5798b51164b16,0x1d001b226022a6402f84481ac803ac16d0186152600246b18561035020bc57980c8026c297c596088b10962ac868c00b40),
(0x479abcd5b6f1d128a2bc0d4027,0x4660ab84c20ca51900104480d8486200c2fec107846e0),
(0x28aabcd5b6f1d46da2bc4a66d5,0x179030d04b20ab84590a6b194a325424004112036083c23703fb0),
(0x5154799bcd5e668d56dacf5e3a25128b236cdb6ad4,0x66a02fc87390b7192a2928571096f06ba12182b3805f10bc2a646b3028304e211cc624088b18dc0fec28c00b40),
(0x8acc6f962af168aeb670e2a5154799bcd5e62d4346ab6d67a4f2,0xab801e4a2f0c900ac891ac024856805b40b5c0c30a9300122fec107846e0),
(0x8acc6f922ab1578b4575b3871528aa3cc8d4af316a2b6c9e6ad5,0xca02a7105e27f081c129911fa47e04e49c3e1ab8107022f0c90042a11ac025004901162fd010783fb069a11b828c00b40),
(0x8b256d93cd15e6d5,0xc5c23a0bb3016421a06528c800386104480d8177141e11b81fd834d0),
(0x2af93be8df245562af168afc575b388f32352bcc5a88b2,0x2fc1a00c9515284b886988acb066e30f86b5843c21f223c06398c481ad411c82b481dc00ba159410c8c1b08500e0820804a704be2cb04458c6e07f60fd028c00b40),
(0x237cb1578b4575b385152352bcc5a868c,0x208847c294a154cc59044b222040d0507846e0),
(0x46f962ad9c2580b5116606e03d012c49648f,0x6881af0578284cd030b173),
(0x157c9df46f922ab1578b457e2bad9c47991a95e62d4,0xacc017813885671500084c0c30a93001226bc63a015b2adc01b0007844b0164329464000e40822406c0f6056d008427846b60410094e012c507846e07f6015c28c00b40),
(0xabe4efa37c91558abc5a2bf15d6ce23cc8d4af3,0x202087c29581b988090564217494019ec250668e8888096f159411cc6240c4b090c0124459081b15a212404d70c9511ee11ec2268c49186c43e02b7825f1658222c507846e07f60d3428c00b40)]
private def learned11 : Array (Nat × Nat) := #[
(0xb1547991a962c4b146d9b6cd1e2d5,0x1a004c450111b62594121800d8895192a23dc21b10f8041e11b81fd834d0),
(0x2c589628db34789c0d204b2,0x1e043a0cfc0c501310),
(0xb599df2c551e646a58b12c51b66db7af9a3c4e06d4,0xfc1518c95147e43dc54c8ae215364808165833711a223400fb8d72077c0b280b29486011635c423703fb069a0fd028c00b40),
(0x58a924162c2b146d81e84f448f,0x10102dc416c54c8305227c2c5c55a8d180),
(0x15e0adf2d652b357c9df4e8237d17c,0xbc818c021f031404c40ad9574092a120000d8573012c30e42b884410164355c6ab0a8703302b6816b80a007a228dc0f90a6c1ae0097c5960d5e011635202080382094e14ac129099d1a1603bc069049c08ae10a01fd820f08dc02d028c042b0),
(0x56f96b2959abe46f9b3a8f3,0x4be05eca928d1f01a2546c54c8d10050208f41290c1a1898222c5621452183610a023d009d092812281fa04a0016814601fd834d0),
(0x12b357c8df3675e2d15d58a92c8de86fa013124c968915,0x284093c9bb0a4206de52900fe0d1f10b41250245042a18dc128c1fd834d0),
(0x959abe4efa37cd9d78b4574d2269358a92c9676471,0x3c8019c41cc4a6828111e635dc10c8a68254e0c308828ba83732448457c197b30b404200aa0022092809a48dc048a035e22d025184a007e811901fd834d0),
(0x9598df367627a8b335991a8d1a471,0x36f06b6271852e844f053e288c89c99c432422be0caa00220448122825183f408a20fec232034d0),
(0x16b29598df3674de513d459c4ecd66914,0x1a480df112826ac22e892c03a2096c5da928a1af20b18555103225a001c001102240914128c1fa042b091c11441fd834d0),
(0x1b3b13d89d9a480d4027,0x7d00c208ac0d60abd118c7274411010807e80d341fd848e0),
(0x5acb675ef68f28ae9bca27a8b389d92ccd24470,0x7840a9494d90dd1af60f0c8938b0815da056081790fa19ea03fc22e8a5b176a408804e81080914128c1fd834d0),
(0x16b29599df46f9b3af7b4794574de4b14,0x17826925da4bac1cc188c056209b822b045d04464be0ebe006417e635e804414a808a808f461a814c104404200dc022409140fd025184a008a20fec232034d0),
(0x11599df3cedb3a8f28aeabc8de451634944f5164691,0x2f057b09fc54380dd8a97026c4864417900a24d2507c411010808cc01680dc048a00e022181fa04a1091c11901fd834d0),
(0x11599df3675ef68f28aeabc8de4b1528b24555f68b247d91ade72917,0xcc0bb0684825810bc0554a7f1297026c4088084046600b407f0a4a040d254a4e0c645041a013a0fd01fd834d0),
(0x11599df46f9e76d9d47945755e46f258a9458d2513d,0x9b822e839821fe4ca827d0d7f0a066e0c47d02eb1afc04644320a6117ea2534043041f1044016804e8108091401c05fa04a3094212381fd834d0),
(0x4565e760da46d1b685b4ad88aeabc962a5163491454924691,0x509053841780f190df20f8426417c1413058e249c5cc89bb152e0bb401791a6101449a4a0f8c8803700fd025184640),
(0x2d662b33be8df45f5e76d9d47945755e46f258a9458d2468f,0xbf827e9366171829f4dcc0b7307cc13e027f041a09480394a8199af11a24a6c5431408022a49308c4085e14126f1420f89b800e02bac5c1888431f416040830b1c27041250208058008cc0168084009d0044122825183f4069a0fec24704640),
(0x11599df3675ef68f28aeabc8de4b1548a94551f67163590125e72253,0x5fc13f49b30b8c14fa6e605b983e609f013f801101080370125024504a400b4106804e84a307e80fec1a684640),
(0x16b31599df46fa2faf3b6cea3ca2baaf23792c54a2c692,0x5d80d9852c086604fa64fce84805e0b0610682819bf012323020033916a2b040e0c47d02eb1b02041858e1410070416000380c1f10440420233005a08f4122004e81b80928122825183f4091c0fec232034d0),
(0x56d1a4ce2a6ae,0x14083753016655c25004500),
(0x4ef81b46da58a809cd62914,0x3e8061045606b055e886e34f62fd44a6828111e632745fa034d07f6123825184a00),
(0x11597bd83691b46da8aeabc962a8f447d91c08e40272362bd122a6b2,0x209838f17fc3424db993f01),
(0x4565ef60da46d1b6a2baaf258aa3d11f647001391b122a6f4,0x142403e138f2),
(0x2d662b33be8df3cec1b48da36d45755e4b15235456d1e88fb23811c8d5e027,0xc201f4c0408d0056426284f61406258c227c08014131b100ec8ac3858600fe42f454e149d183e255004c034d07f60fd022804640),
(0x22b33be8df3675ef68f28aeabc8de4b153499bec04c2532363ce5676915,0x13a0190086c4f6102911be34000e000d913c60e3ca7f001307e6608804c02ad21920be0a4504130210123825003fb069a0fd021e84500),
(0x12b20da16d1bc8df60261299c5892713b,0x6ac1b788df2934048c161909418ba296c57c13f40),
(0x9598accefa37cd9d7bda3ca2baaf23792c54d260261299be89e8915,0x6e609f48e213eb056433f825201e1269c23749b791fc10b406e024a048a054e0ea0dfa04a30a300fec232034d0),
(0x25662b33be8df3cedb3a8f28aeabc8de4b1534980984a6471,0x1e80b1149a05c4227845d05ca288c8a6828111e636301b512f83178307c41102aa244812281fa04a3094011441fd834d0),
(0xb598accefa37d17d6cea3c88ecb1537945755e4027,0x100ac84c509ec280c4b184308bfe213e040083e9c1314700e3c6838d894b0c01fc80510bd11f4207454e12aa255a56142c2045d169013d012d8a5f293a2484c2d009d02a8008804c00c902100890245034d07f60fd025104a008a210f422804640),
(0x2565b3a02623813d122a493,0x1a7041316de4e3c4fe0908092812281fd834d0),
(0xb598acc6f9b3ab1579d91c0d266af47a2454496f38,0xa5207b08cc8ac6113428d40801022013006e024a02ad219204201551224091411441fd83f4087a0d3423204500)]
private def learned12 : Array (Nat × Nat) := #[
(0xb594acc56677d1be6cea3c962a6f28aeabc804cf3b2381a4c4a6915,0x149004f01ec2b14340013e91e307d6104c25205900602163c00983f3313006e020f8a8a16d4491057e8d8508ba296c42d02ad2192002887d0aaa2448122808404a007e80fec1a68451087a128c23204500),
(0x2d652b31599df46fa2fad9d47911d962a6f28aeabc9e76470,0x1da00b0209844481ae036f1934162c96193f5129a0b4014088f31b2201786c204f40514297c81101080914163820f8ca3091c12801fd834d0),
(0x16b29598accefa37d17d6cea3c88ecb1537945755e4f3b,0xb1a01786c2000514b84be0ec9048a0b1c128c1fa03fb0),
(0x8be8b50de4f3a,0x1e9017b23424ba81fa04a00),
(0x2d652b357c9df46fa2fad9d4792c54de515d,0x13300d1141a15e092f851e162c11f01b582262b2630a0233005a013004200dc00cc123e510c22f8594092812281fa04a007f61190228034d0),
(0x2b7d57c9df4e81e3b15c,0x27902520),
(0x12b31598df0368db42da46a3c762bab1578b1abc4e0f3848b1244d269152350099670af3,0x14a80880abc1896012c45a05180),
(0x5aca5662b31be06d1b685b4f1d8aeac55e2c6af1383ce05229162489a4d22a46a0132ce096224d,0x200051496312961a540160e4a04a00),
(0x16b2959abe4efa37d17d6cea3ca2bab15,0xda80ae0a9617e40248cf090dd24a2146c14d959801400f200f90d97005454a02868a692a4e0a0428f0b52062c054848b0413112c31cc630895328743654614002202ae0168244009d019204200dc049409140330650051800b20fd005a03fb08c810f41a684500),
(0x15be5aca566af93be9d046fa2fad9d,0x2be841f18c201c451e8d990b2c03306bb0108016812801a683fb0),
(0x15e0adf2d652b357c9df4e8237c6f2,0x65815780458d48029056581e9007a185010e0079814c07041040253859a0aea02d028c01bc0),
(0x5782b7cb594acd5f277d1be6ce3c60de715d,0x179021f063004c40828d0c22b651002ba041e092a120000d8573012c30e422085710164355c4cc0d56150e0b5c16d03d1146e0a680f90a6c1ae015780458d48033a2520a1400f302980e0820804a7082c283c1fd846e016814600de03f40),
(0xaf056f96b2959abe4efa7411be,0x4a90b2c29482ce059b087016682ba84280),
(0x56f96b2959abe578277d3a0,0x11b807310f6322802d019200e2329c5b18081274c0bf022c017e0b3a0d341fd80b40),
(0x5aca566af93be9d0b6751e515d,0x1424005150701f428e086813c5253841f4987034b05fe02686850121383e34181a404f402a628986959599485008f414082fc110c309044e81540044119802d0098019204200dc011f2886122822f83f409400fec232043d069a114025081bc0),
(0x22b20da16d0c5c8de4b27bd9bd096a6f9,0x10509c009808dd09d41),
(0x11599df03695b46da16d23c8a2e31738ba45d5e48b22591249e7646a,0x102825d25a44b20c9c9bda15f064845b805a0059a0cf007e094224fa53e4dda04de082612900dd880a243223e84aa01b809280f7807b0466055a232420f8ca307e811b821e84640),
(0x456677d3a106d2b691b46da16d23c8a2e31738ba45d5e48b235912c8924f3b,0x804103093e9025176804ec0fa88d326344a9492c080113102bac4aa920934d26210dc18da1083e26e00b5047a052e11981fa046e069a0fec25184640),
(0x56f96b2959abe4efa742d9d,0xb5801b00bd03843010676038503021088087841709d410685750296046416881f2136812e82c9060008f6044c2f781de03a4066c094811781670b3e110406609620192122023d04660aec125c24501d30210027402d002208500bf04430c2417e80fec24204a0087a0d3425081bc0),
(0x2b7d57c9df46f9b3915c,0x13c41c28181021e105c27501bb07fc0ebc25481ef07780e9019b0252045e059c214018f29080fec23704300),
(0x2bc15be5aca566af93be,0x1790318043e0628098815b2ae81254240001b0ae6025861c84410ae202c86ab8d56150e066056b82da01400f4451b81f214d8297c6b8032c1abc022c6a4019d129056902d182fc171a0a0411e8086102610906cf042807f6083c23700b40a3006f025004a10),
(0x173a8bb,0x1c1fd834d0),
(0x2274514,0x984a00),
(0x1eb44f6,0xc84a20),
(0xf386d5,0x6c237020f0),
(0x22b4916,0xe84a20),
(0x1b3a0db,0x881fd834d0),
(0x1b68d6ab39,0x1500590),
(0x2d652288b7,0x19042b0),
(0x3efd5c0afd,0x1b03fb0),
(0x11748d5,0xf010780590),
(0x1a448d64ae,0x1f00570)]
private def learned13 : Array (Nat × Nat) := #[
(0x1e70d2a939,0x1f846e0),
(0x55f5e2f159,0x2084a30),
(0x115c48c,0x2100570),
(0x1738ad5,0x124237020f0),
(0x15aa0af,0x128237020f0),
(0x962af3,0x12c28c00b40),
(0x55ecdb4737,0x2802c20),
(0x1b3aadb,0x1681fd834d0),
(0xdc079d,0x1841fd834d0),
(0x9c8da08c,0x3303f40),
(0x4564e2e473,0x3583f40),
(0xd346d5,0x208820f0),
(0x2276f3a,0x3880b40),
(0x44ed5b4af3,0x3980b40),
(0x16b44b6,0x3b04a20),
(0x11bc04e6e1,0x3e83f40),
(0x245c926d36,0x3f05180),
(0x1e7af1c,0x4080b40),
(0xb688d669b,0x4203f40),
(0x55ed1b4937,0x4382c20),
(0xb488da6b3,0x4403f40),
(0x11e6491,0x22c28c00b40),
(0x4efd5c0b3d,0x4683fb0),
(0x3684db646f,0x4783f40),
(0x2b7f57c,0x48809b0),
(0x2bd516248d,0x4905180),
(0x15e8af3,0x4980b40),
(0xb50de6271,0x4b00b40),
(0xdb46d5,0x4c04500),
(0x2574df4697,0x4e04a30),
(0x1b3a8db,0x2741fd834d0),
(0x16748b4,0x4f04a00)]
private def learned14 : Array (Nat × Nat) := #[
(0x2bd4d6246d,0x5103f40),
(0x162eb14,0x53048e0),
(0x13388d5,0x2c8237020f0),
(0x45f5674b19,0x5c04a00),
(0x11acd228fb,0x5c83f40),
(0x8e2250,0x5e03f40),
(0x1e70d6ab39,0x5f846e0),
(0x22b0d16,0x60045b0),
(0xdb46d9,0x64843d0),
(0x1abc8da28e,0x6583f40),
(0x166eb16,0x6c848e0),
(0x1b411bf,0x36c1fd84990),
(0x45755f4b17,0x7004a30),
(0x16744b4,0x7184a00),
(0xdaa06f,0x390237020f0),
(0x1632b14,0x77842b0),
(0x11c516028c,0x7883f40),
(0x1eb4f3b,0x79048d0),
(0x73a03b,0x3dc1fd834d0),
(0x7382d5,0x3e0237020f0),
(0x1abd5b646d,0x7c83f40),
(0x1ce96ba6b7,0x7d84a00),
(0x1a6c24e,0x8105180),
(0x1dec04e479,0x8183f40),
(0x1b3a6db,0x4201fd834d0),
(0x1a3c8d68db,0x8d03f40),
(0xd746d5,0x20e020f0),
(0x3408e2027,0x9083f40),
(0xf40d5,0x20f020f0),
(0x4e81674bbf,0x9483fb0),
(0x2d74df46b7,0x9b84a30),
(0x1a34df48bd,0x9c84a30)]
private def learned15 : Array (Nat × Nat) := #[
(0x9c8d668d,0x9f83f40),
(0xb508da6b5,0xa203f40),
(0xb508d6695,0xa383f40),
(0x36722baf17,0xa401bc0),
(0x2d66afab3a,0xa484a00),
(0x23408e228e,0xa503f40),
(0x1b40d1,0xaa04640),
(0x22bc8d668d,0xaa83f40),
(0x15b4ad5,0xab84500),
(0x1678b39,0xaf046e0),
(0x11bc04e08e,0xb083f40),
(0x9b44d9,0xb1043d0),
(0x274313b,0x21201bc0),
(0x2bc8560473,0xb883f40),
(0x55ed5b4b37,0xba82c20),
(0x277e8d5,0x5e01fd84980),
(0x1b415bf,0x5e41fd84710),
(0x1274694,0xbd04a00),
(0xb50dea471,0xbd83f40),
(0x55c471,0x21283f40),
(0x2c7516693a,0xc284a00),
(0x11c099d,0x6201fd834d0),
(0x1b38f39,0x63c23704300),
(0x3c65e7517d,0xd084a00),
(0x2b7ed37,0x6a41fd846f0),
(0x11bc7386dd,0xd683f40),
(0x133a29b,0x6b81fd834d0),
(0x56fdebacf7,0xd803fb0),
(0x277e6d5,0x6cc1fd84980),
(0x5b42d1,0xdc04640),
(0xdaa26f,0x216820f0),
(0xf3a47b,0x70c1fd834d0)]
private def learned16 : Array (Nat × Nat) := #[
(0x1b6c8de2ba,0xe483f40),
(0x1bc0d9d,0x74c1fd834d0),
(0x1ac55fa73a,0xf004a00),
(0x2c5516648d,0xf085180),
(0x15aa8af,0x7a4237020f0),
(0x277ef3d,0x21a03fb0),
(0x4f42d5,0x21b020f0),
(0x11bc04e0ae,0xfc03f40),
(0x11aa08f,0x7f8237020f0),
(0x1a3c8d68e1,0x10483f40),
(0x1b417c1,0x21f846e0),
(0x173a6bb,0x8541fd834d0),
(0x2b7f3be,0x10d046f0),
(0x44f4e2a6fa,0x11184a30),
(0x5b42d3,0x11204510),
(0x3c751e693a,0x11604a00),
(0x1e748f4,0x11904a00),
(0x55f5738b37,0x11e02c20),
(0x2274b14,0x11e84a00),
(0x1a3c8d62ae,0x12083f40),
(0x3d74dee73a,0x12a84a00),
(0x4574e2e6fa,0x12e04a30),
(0x11f48db,0x13104640),
(0x8da24c,0x13303f40),
(0xb408d6691,0x13483f40),
(0x23c8520473,0x13703f40),
(0x2c5c966d36,0x13805180),
(0x4efcd6ab3d,0x13e03fb0),
(0xb40d6246d,0x13e83f40),
(0x2274914,0x14084a00),
(0x5f85b4157f,0x144845b0),
(0xdf4470,0x14504a30)]
private def learned17 : Array (Nat × Nat) := #[
(0x3671a6f57d,0x14782c20),
(0x16746b4,0x14804a00),
(0x1a34e748bd,0x14884a00),
(0x1e74af4,0x14b04a00),
(0x1abc04e46d,0x14e03f40),
(0x5f85b4117f,0x15b04760),
(0x237ef1d,0x22c03fb0),
(0x2afb57a,0x15d849f0),
(0xa28252,0x15e848e0),
(0x1b6c8de027,0x16583f40),
(0x4575674b17,0x16784a00),
(0x1228492,0x168048e0),
(0x1abc8daae1,0x16b03f40),
(0x15c0b9d,0xb641fd834d0),
(0x35004e475,0x16f03f40),
(0x12c55eed36,0x17205180),
(0x277ead5,0xb981fd84980),
(0x1e746f4,0x17504a00),
(0x11f4690,0x17584a30),
(0x45751f4917,0x17684a30),
(0x22c8518473,0x17b03f40),
(0x36715b4b39,0x17b846e0),
(0x11c4df62da,0x17c03f40),
(0x22b4b16,0x18304a20),
(0x1b413bf,0xc1c1fd84980),
(0x2c751668fa,0x18604a30),
(0x8e246e,0x18885190),
(0xb50e2a473,0x18e03f40),
(0xb68d7646d,0x19183f40),
(0x2d66afaafa,0x19584a30),
(0x1235a6c8b7,0x19985180),
(0x8de26e,0x19b83f40)]
private def learned18 : Array (Nat × Nat) := #[
(0x15aa2af,0x236846e0),
(0x277e2d5,0xcf41fd84980),
(0x4575e2ef3a,0x1a404a00),
(0x2c548da6b3,0x1a505180),
(0x3ceaafaf59,0x1a884a00),
(0x15f46b0,0x1b304a30),
(0x3c755e6b3a,0x1b584a00),
(0x27415bf,0x23f83fb0),
(0x1e744f4,0x1b884a00),
(0xf3a07b,0x24003fb0),
(0x3d751ee93a,0x1c084a00),
(0x8d624a,0x1c183f40),
(0xdb246f,0x24183f40),
(0x11b5a6c6b7,0x1c505180),
(0x2274714,0x1c684a00),
(0x44eaafb159,0x1c984a00),
(0x1b3a2db,0x24503fb0),
(0x1b6c8de29a,0x1d083f40),
(0x4e822751bf,0x1d303fb0),
(0x23d48d6691,0x1d503f40),
(0x173a2bb,0x24803fb0),
(0x1cec5b4475,0x1d603f40),
(0x11c4deaf3b,0x1db03f40),
(0x1a3c04e46b,0x1e283f40),
(0x277e0d5,0xf3c1fd84980),
(0xf3a27b,0x24a83fb0),
(0x1b3a4db,0x24b83fb0),
(0x3d755eeb3a,0x1f004a00),
(0x1a451fa73a,0x1f184a00),
(0x11bdbc26df,0x1f203f40),
(0x9dfbc5849a2b02388a34d2cadb,0x16c018b024d18900c4895609070472392472086041),
(0x15e646d2793ced5b4d9c,0xcc60538c04963d0500646c2e58dbe2)]
private def learned19 : Array (Nat × Nat) := #[
(0x55f162d3bf78b12c95e6471,0xa3c11201ba93a72c7a4538331951f9ce018b82df166f02220bf8861964218e428342f086031bd8175823603a41b923904244861608d2110033484a81314172c625860008f8183422306520),
(0x7acc57677ef1657a9abdb3a8b2346ce8492c46d,0x2fc0165089032181a90a2d257e58842fd0524029c571c1b78e3d0c6a383432086520),
(0x7acc57677ef166cea2c8d1a25124b11a9670f3a,0x48602ca2d4855f922d2a480dbc4288e590c42183432906690),
(0x2af8b169dfbc58db4af53581abdb3a28d4594e85e30251,0x6a41218514996516de2afc87f10162436238457a0e730b5800a44090672015a51c860d846c0bb62e906e48e0d0ca416ac33081110),
(0x1eb315d126b67516468d1281259670026,0x9a02e80b400a480a509b78e610),
(0xabe2c58da8f1658a92c116113a34791c9b3a28c,0x34c0cd840ec9ba11152cc650cc30305762c34170c1a90910004229d84f60e1401b04bcc6e48c1b08d812082ed8e610),
(0x9dfbc58d1a46b,0x112018b0df82c52190423486520),
(0x13bf36d1abc9e6b39,0x63d0878371c6d60dfa1),
(0xabe457449ad9d4591a36742250237ace0d6ab3b,0xcea17005bb12a104d0506c23606610),
(0xabe2c5a77ef1636d0935b3a28d45911c237eaf3,0x264033859b0aea0679039e40a46af8678087c2a4c73a047c0b96306c2ed8ba41b923834329011108e63904331946114be277421986370),
(0x2af8b169dfbc58db44b26ce8a348e11bf,0xad08e42dbc8ae0b791a184f2033d01dd0c6e10cc2360469088019a40c503f201900bf8a540e520),
(0x157c58b4efde2c6da259367451a470,0x2d600291a54349c1a900cc1a2015d833d862e0b9811cc6308a5f183610a023604820bb62e906e48e41091218580c505ab0cc200bc73b8111026c2bf8a540e520),
(0xabe2c5a77ef1636d12c9b3a28d,0x36f06f227185e400c32ce2380c6f6067c0cee032008882fe28d8122430b04690ca4110033484a81),
(0x16b26d434611c5e3046a,0x2b2121856310d42),
(0x157c58b4efde2c4b26cec4e8d18471,0x107443868314867e00ce0dcc4ee862d0cc658dc21982e70a3f39087388e031bd811b024103a41b92380030684890c2c11a432904400cd210a86540e2e0),
(0x157c58b4efde2cb156ce8a30d1e4b0,0x112c33b28a01c001834326065f04c26bcc6e786520),
(0x456677ef162590935b3b13a347abc9e7646b,0x663000266bc9d10d132c3418a4244861608d219482150ca81),
(0x55f162d3bf78b1b68964d9d,0x866321aa75d890e81161014251448002c62d0218d059f80583b6c1a002e6042314be39fc0f60a6135e639f433085cf0b9230a023604820c00183432904890c2c12a0498818a0),
(0x55f162d3bf78b1b68964af2,0x10744386831482c603d82090a820bc016de2a18954137e2c98198ca19865f035e43f49fa9a5630ce0dcc71a0e2d00b0743097380a00b9230a023604820c001834244861608d219482200669085432a04c506820),
(0xabe457677ef1658ab6709608b038a9a3ca2a8b3,0x3b06980df89461c3302ee57206af4dea04282d48566111004ec36cc4f60e140b92306c21404820c92383432606520),
(0x157c9dfbc59b38af53581abc8e48b223545f67426da,0x1884116994e26de38f431a8b52039e121854611651698267081d92a825804df887815c9183611b030686520),
(0x2af93bf78b36715e713a45911a8db51bf,0x1a1433194330b9631f0306864c0cbe19481ba802f107043f48d30e0004a4372471706410),
(0x157c9dfbc59b38af389d22c88d46da,0x15940660686050061748781375005e20e087e941b0c8219481290dc91b4e18b80d30e000),
(0x1eb33bf78b4575b38af389d22c88d48f3,0x2198565a58061748ce0b4722ca512064306491c1a190432905a70c5c044062586000),
(0xabe4efde2cd9c579c4e916446a,0x41c146053e188e4990580835203b2254874401cf20a611cc52f8a382c963720343841b0c92390432902521b9231f0306862e0),
(0x55f277ef166ce2bce2748b2,0x846097c6f515e122ee2ab002e8111283239dc744864914a4372462586000),
(0x2af93bf78b36715e713a,0x97c21185e12d084bf8745065f0b4e19481290dc9185e36d862586000),
(0x4accefde2c8b035844ed5b66f3,0x1a9022938900dbc5a7134711fc4b84c880a930570285021f00180b90025c1bf846128e6308c7248e000c1a190424486160),
(0x157c9dfbc59b38af3,0xcde030c87585e10c06375812f868c0b7c3a2c223047c089616d863606000c1a194824486160),
(0x1b393a036d123116a68d,0x4ba17b802b19383),
(0x2af93bf78b3672276471,0x176044410e422613161c5219f8347002116f24dbc45694380938378055883f526c457206390e031bec17b032585d608d812083248e0d091218582208600088019a41e405db16e638b417384690ca407c874685fd1),
(0x5accefde2c4b189d9a3cdb668c,0x9441709a9b25702874842800625a603d4243044c26a4206888002c62912185810a0293087c17203248e0d0)]
private def learned20 : Array (Nat × Nat) := #[
(0x4efe27668f258894496c8f3,0x29b043a401896980f5090c1130b248e0d0),
(0x55f277ef1689d9a3cd1a6db,0xff014d8ab814d425c00e8812c02b24d483488230287012706f009ec31903730197129304be22801e401f2187c1a3c34685c80bd232083248e520902183422006690),
(0x2af93bf78b44ec8d468d,0x27017b84108a5d2bb62de4af803c803e42dbc7238dbe038c39842dc00c32d1e580c6f6025f08c21a4823604890c2c11a432904400cd217f44d30e000),
(0x157c9dfbc5a27646a,0xa3c11301f988fd2d2022802d68c4b158c4440b4981a61904180023486520),
(0xabe4efde2d13b,0x4be108c34785ea2b9e313098b0e290d28180023486520),
(0x157c9dfbc588d668e,0x3150bc20538225866327fc07c82bb167f77ac48888bb0408075e59087018df607e0297c03394230b9230a023604820c92322430b04410c00188c326065f0d2a106473b8c39062c38a423486520),
(0xabe3c58a2ab1538a91ad1e71be,0x15782bb0c2808d812081290dc91),
(0x157c9dfbc588d6d9c,0x29b00b02a18850037e2d1a120832606681b9028507248c330c680004b319697062c397c31185a70d2a186834b03a21c5211a4329042a1),
(0xabe4efde2c46b,0x143029b222a43446e186821cc21a6031d837428845650400966328661a5c30305c81c3408507340e9607442c5873b8e2909041924634842a14a437246d386230c98197c34a86520),
(0x1b508d42da0131255eba8f3,0x32d838932ca4a6464305c60),
(0x5a82da27a8a4492224b,0xc420da8d169b8e1),
(0x2af93bf78b367404c24c,0xda80ae0e3417e41728b0a08dd2d360d4808b069a02f82f445e402510b6c14444ba129b25784414ae48c280904183432904890c2c188c34a86990bd219842fe066b0),
(0x4accefd22a6da01312d0d5e24a,0xc7a02d82e38dac1bf42dd85b793da2),
(0x16a3c58d6049135789b4096ae1,0x2e6025f12e02834401063d1),
(0x256677ef1689d367404cb3b57a9ac09688f2,0x9d03268aa711f8198c2fd014e3b8e18f834f021b2c422700114822d33f85a741ba851e16a4054872084690ca418b82f486610),
(0x157c9dfbc59b3a026,0x2dc02f0d21130c371c73c0dac1bf42afc5d389652890321834f8138243229a0a3e040017fc18ec4f9068251a25a7020d842808d818343208652091218581290dc91b4e188c34a86990bd2198423d05cf0),
(0x7accefde2cb1536d009e2faae134822bd1ee68d,0x57e19e009c12931ba82018cce0b1403d858342398a5f1bd8310033486410),
(0x2af93bf78b36755c28f3,0x30832d85c002f827dc46803d11d04312c600111024325a840b29448190c10a0300060d0c821a642f4847a0b9e10cc33195106d4018b81290dc91c46106c24106950),
(0x157c9dfbc59b3a8f2,0x8f80f204e78b862cd838d015092ff2b8002d851c0301158c29a8932095926a407644a90e0d0d32026864486160cc6477431b84330a20d8b81290dc91c461a5420d84820c6a11cc52f8dec188019a432086a00),
(0x7ac9b5162a6da8bea3dd16a68d,0xba8067049c19ec2),
(0xabe4efde2cd9d,0x32d80c22b8005f04fb88d007a23a086258c0022204864b5202bf0bf4171c0b296a2190c1a8c33194330a20da8023d05e90b9e106c21404820c0018341290dc91c4618b834a86990),
(0x13bf78b2c54d1ed9c58b12c5eba8f7,0x3400988dc8036c43f447a848604fc07643248e0d0),
(0x5accefd62a46a58b22c492246e,0x16301ec1200432040d1b2e29121858240860d0),
(0x5accefde2cd9c5791a44db48b7,0x16d026c14be30cc7018438132625644800652091218582430e0d0),
(0x55f277ef16,0x2ff013437002f60e63253618d055911d8170c67b08ef92c616ee3aa00688a563d0637207538352090c259475303731c5a05f057380a007a22f200f90e8d0d4a069874c86230d2a172464106491c001834244861608d2194822006690),
(0x2af93bf36d1a44d1ad9c,0xb500781272182e07a01c314ea03760ff81de03a4066c08bc0b385f41850183432084890c2c06785320b1b283617642e48ea90),
(0x157c9df9b68d22af236f2c5d1608f5,0x18f405e85ae18082708611041704e433a81de0336045e059c329900a33d010a032084890c2c06785320b1b283617642e48ea90),
(0xabe4efc8d46da5791a34dbcb17,0x89036f154e0d3893a1b6a2c7c091071e86351b0a193465e045d117a17f8017887f10f626ecb108eab070c4ff8236060d0912185831b899e14c82c6ca0d85d90b9236e033086aa01f42b1063d00fd234c380021406a90),
(0x2af93bf36d46f95e4ada16d3cecd26af5,0x2240dbc553834e24e86da8b1f02441c7a18d46c2864d1978117445e85fe00fe21ec614046c0c1a122430b06a90),
(0x2af93bf36d46f8d1a0da16d3ced22c491349abd004c24b,0x1d781992b1646ac2f80e3c04ba2fcc82f0a9f1c462a8872511ec37aa4a94e820b7928d81834234865202a6376421406a9088609d424486160),
(0xabe4efc8d46da346bced5e8026,0x9780910b26036a189e4d380e3136f2d5c11b030686520c6e26785320b1b283617642e48dab0cc21aa811a802f1376402887d0ac418f403f48d30e000d5210a024486160),
(0x55f277e46a36d2bc88de68d,0x2b2076a6020edc81d1131432746e0026a280c57b0757809f0d5a00bc51a81bb2014594c1d20eac0cdc19843090db80b561aa813c948209121858220066902a638dc4cf0a64163643e85620c7a01fa46987000428083617642e48ea90)]
private def learned21 : Array (Nat × Nat) := #[
(0x157c9df91a8db468c,0x194c0051ba41200100096312192b923208244861601f42b1063d00fd234c380021406a90),
(0x157c9df91a8db4af2,0x1d104d44cb8b5782750d5a00bc51a81bb2014594c0b38bde2d60322430b04810c1a11003348637133c299058d941b0b9229e4aec84820b70198435506b101f42b1063d00fd234c380021406a90),
(0xabe4efc8d46da,0x11306b208cc16e035506b101f42b1063d00fd28501aa40d30e000),
(0x55f277e6db,0x95c051867805e809dc070856a03b9182e013ca7501bb07fc00245ef09ef01342ef01d20336045e05f84b3843e0c9637d06e4048f1bd2372461406491c1a122430b06a90),
(0x55f277eadb,0x7409a6380c25e00f6175e16ec0f7833602ce10b82fa08f00b70372470686520912185835989531bb21ad021406a90),
(0x55f277ed9c,0x1f606e0305c30184ea075e12a41de03a4066c08bc0bf09670be8372461406520912185835486b40),
(0x55f277f15c,0x1c2077236b8258096920e8105c30d0603052e13a80ba0bfe02d40ebc25483bc07480cd8117817e12ce1724644861602a6376421406a90c521acc75a04690ca4119835a847a0b9e17f033586b60),
(0x1e7046b46d3cec9e4250,0x30e0cd0426852205d61),
(0x1e700d0235a369e76027,0x61c026873415ec1),
(0x2af93bf,0x503035e32a04c01a9b1d7209449b516b8097818a831b894516c6394c35b823515882a94a3d06610b9e1ad81130c660d6a190c714865c0d663ad0354844008d2122433486520c1a185821404820),
(0x55f1e2f15d,0x2cd050b1c6e368c5b18df42b9231b024106ba0),
(0x2af8f17,0x16582d18ca90b4825f875d85c9185011b024106ba0),
(0x55f1b3b1be,0x59a0a56694875e05a31d7411b024105c91),
(0x2af8d9d,0x7b046e06482df05bd0b84398c71b86bd0b4639842dc05c918d8120835d06bc0),
(0xabe3c705a88b3,0x56e001e01b023a0c4b0ba6129472d05df0b7836a470a01ec001216d86b6826c0d2e43301c102fc182009486e48ebc0298129c35d06be0),
(0xabe3c70da82d4,0x2fa0134cc4960a0776217c6f18a942532280831d061b01e02d1ce398c481ad401742b28472083610a02d2ac6c04a43724479807a0b8c0b2824301ec24f244406258463180649b034b90cc082005301c106bc0cba30f840482fc194e1af835d04820),
(0xabe3c716766d4,0x3230177257e312047e91382b680808f328de3089a379076001101896118c56501652806521821f0c1b04d8002434b90cc08200bf04a60382094e1af835d06bc0),
(0x55f1e386d5,0x15ac02e84481aca1afc2da06170c3839a82f58da9183609486e488f304d8002434b90cc08200bf04a60382094e1af835d06bc0),
(0x2af8f1c,0x25606e62ac86a709ec289024406da0202389619946f184631c7611346f20aca08065b047600486087c3b0834b90cc001209b01290ebc0b9225301c1041005f8329c35f06ba0),
(0xadb36a1a345aa8f3,0xa0c0b78c48190c0b442f185e41c2e36d03328c4d1),
(0x2af8af32351b508de2d5,0x80829908f016ea00bc4a90ec40b6819946f1844d1bc83af007984a70d740a0035f06c30220312c2318c032),
(0x55f08de6db58c91b096b15f,0x6e6014869883e10850169575d046c0904172475e061b0b9059a85710e500),
(0x157c57991a8da84f3,0x26817d0776262482f8a99189037180b186c6068018282eb85e3187848082f2853218e62acc46895b40cd42a5095e0e651c360b8871d06110b904b680ae94720c981b1413c91101896118c60196500cba30f860d85a558d812082e48ebc02980e0825386ba0b6c2a0035f06c30),
(0xabe2bcc8d44f2,0x10e00568be106de586c0d90239374014c01808d4112a435c0875837c25261695636048204a43af02e488f302980bf065386ba0b6c2a0035f06c30),
(0x55f15e646a,0x68089021b0696b20625780c246490c741b680ab86e9861c194a39a832d06100bd6377c2de0da91d8e3b2024106bc0c0e03cc25386ba0b6c2a0035f06c30),
(0x2af8af3,0x2a086971cb81b2435e00f302980e0820802fc194e1af835d06c30),
(0x55f0d2246b,0x562195051f091907ac080063d864a2c4e0400a3489111baa1990b1495f80904181c0a602fc194e1af835d01f218fc0f2036506bc0),
(0xabe23c8d662d5,0x667018614cc5269202165c095831a08c805642e18cf61545090216a43350de30c2e379063604820c0e053017e0ca70d7c1ae836181f21790117817386ca06a41b2c18b06bc0),
(0x157c47911b0d1a8b3,0x4d415109c70c400a7297b432d05a91c2807b02e48e07079004581a906cb062c118c6ab88a00d86053017e0ca70d7c1ae824106cc06e627c876506bc0),
(0x157c479235049479d,0x29d866a0cb418402e48c6c09041af00a602fc194e1af835d06ca0),
(0xabe23c88d88b2,0x438015a31c85f0836f22b8386c31d05c8247016a4367030116f2295806403f20564369563605c911e60f20060915218c6355c45006c302980bf065386be0d74120823486cc06e627c876506bc0),
(0x55f11e446c,0x8e02d4863a1d9c0c0469c00dd045a240016316cd1c281b3c366046316e6355c636048204a4372470380f302980bf065386be0d741b0c0f908a008bc0b9c365015216a41b2c18b06bc0)]
private def learned22 : Array (Nat × Nat) := #[
(0x2af88f2,0x24d0474230ca3d86671c6831a45438dd12c5a5b40365831608d8181c35f00a008bc0b9c36506bc0),
(0x2af879d,0x2f2043e0c60098818a02b655d0335065a046e11042e98556187215c42ab8a8709040b5c16d025f1658371836180a003e43b2834b941005f82e0835e014c094e1af835d06d10),
(0x15be5aca566af93be,0x5e080c4b993c7147e78281f081fc2546178c70d82991b620a6c90105c82c7407dc46888d00ae4042824301ec1b521b482e605710aae2b68143825f16582b5c1f706972b8c1b4406090a003e43b2836182fc18200e080a600f3094e1af835e05a55),
(0x157c,0x6d30d74120823605c91),
(0x157a,0x31c06d40),
(0xf37,0x23286d40),
(0x15e4b1658ab6715ec46f359a3ccd20f16,0x165053c3578198106900c670401c1060b1bb819241d20e362cc41720b2c00af27ea17f461c066024ce2ee8a5386d40),
(0x5791b5162cb156ce2bd8d668f3,0x30e8600174846c42fa0ed7090c094c3188ed40),
(0x5791b5162cb15248236d5ec6b3,0x3380fd0c00172070e8601174857d05a916d804a618c46e78ed40),
(0x9626d458b2c549208db,0x93617681f48b200bd459445960604150e2dcc36c86401c62373c6db06d40),
(0x58b2c551b424d35911ad5a8d9c,0x688652025e0bf0b30011924c2684cc888df804a018c465386d40),
(0x962b1658a92411b446d,0xcac18b44599e0e0cc21b6c3288b2c0c0839501438e280),
(0x2bc962cb1547aa368d66d9d,0xe9032c024c300278182e1861a01f400286ca049c1018200c5f108e917743930330065f09280fd4f3085e90c90219c24406d40),
(0x4b136a2c5962a490,0x61a00020cb02ca03d20ca410e032c0e1d09382e908748b022be836c81a916d80c8038c476e806706e63b7024406da03e836d836a06d60),
(0x5792c5962a49146d11b1b3846b,0x63a18a41169c690ca418741d215f4177439801309911102459701b98ed40),
(0xaf236a2c5962a8da6ce11a91ed158,0x3f80ba006e88543bd8068862003d92cd219481e9060c1c3a18b821c03a424c2785024e0b022be830b01e480e9177437603188ed40),
(0x5791b5162cb15248a3688d8d9c,0x630652392431b15c8215e4fd421c066024ce3b8003018fa1dbe094c3188960294e17185b98ed40),
(0x1b45158ac11be2ba027,0x1040d7ca7994590),
(0x49106d0b68a2a9158ac11bc91915d,0x19101740aa533f8437477104940),
(0x2bc8da8b1658a92451b446c,0xbfc0548dc00bd823740fe0ae800a866885ec960c1cb038241d216e30c28034024e0c2c025c4f2409780e91bb018a46f10e600c5c169c18e8621192818381fa9df70dba79842f485ab0dc20dcc76b06d40),
(0x12c48da2da,0x6560c5a22ccf0706280),
(0x4b136a2c5962a8da,0x316847805ce1980ad90ee000c063e876d96311cc23b943288e041ca80a1c71406e40b6c171876f06d40),
(0x4b136a2c5962a46d,0x4780a5e5980ad90a6c179257700f615c8206843f46f50be90936376819006511c082a1c6db02530c62373c77306d40),
(0x5792c59b382d1,0x5f407482ee870e8e600ca431e06348ed40),
(0x236c8df5bf,0x3e901fa18002e40e1d0c0238c46e78ed40),
(0x2589b5162cb15,0x178c115053427e40d380f6136f21ba4b186a12159230e0ca403480633c9218d8ae4163a015e4fd421c06291cc0499c58b03c8070e57d01d20ee90dd009402358b73185c3b9c1298631194e181c2e78ee60b8c3b782db06d40),
(0x1b516288db,0x3f41f485c81c001924529814c2c62329c2e78ed40),
(0x15e517d0680b42b7d15d46d23c85a8d3636d2b68de4d9c,0x1ba090cb27928506ee03b0cef9817106238a471685ec062c0b9c1e901872be810e00b016d40),
(0x3405a15be4790b51a6c6f216d11b0d62f16,0x374327924326ee0a142f795ce2062205c72714a6049e4e64b238dec0c52297c18b06d40),
(0x2c51a6c6da16d11b116248d,0xc42f7864e26ee2338f238e4f02da4ed421a86580bfa31843118ed40),
(0x79d83422ba46f379036a2b0027,0xd100990882015233ccaf60ed60),
(0x3cee2ba8f279c1b68de42da8ac092d2ba46a,0x2a40cc96472356173857400171c8812981529a35001443e876b06d40)]
private def learned23 : Array (Nat × Nat) := #[
(0x4b136a2c5a77ed36,0x18a80a28be207442930b0306290b86186837802851486637477786ee0b641bb41c0007f217a3b9473085ab0dd811840bb95c814a00fa412985b6093837806de845308f00e9072c05fd1910113037586231dd4192472086520912185836b06d40),
(0x227715d46d0b6a2b046b,0x181830d024c11fe0f8862e8e2a028a2e8871485c30b7a11e022606d60),
(0x22ce27715d46d3ce01b46da16d092c918f17,0xc8810a07c417c0b130e471134066492e89ab053e2ba0325164403ae2a94c6f0235050a0028b7808fa1de418dc5b18db20b7a19602fe8c4c08c2112836b06d40),
(0x116713b8aea369e700da36d0b6916224b,0x2e173825302851c8e38a4552995134be0c581a906f306f251e032c05fd1898118422506d40),
(0x22762da2361ac4494471,0x5ef06ee20c459d1e4e22da493c86e96471bd8199c6de84530cb017f476b06d40),
(0x4b136a1e7162d3bf,0x8280410c9d168863740990db2076a42a452f96f50de80e0003f90bd1dca318433085e90b5618c4b7884890c2c16d821a85bd074839602fe8e231dd61ba836a06d60),
(0x1e7116713b8ae83685b46f22361ac62b024a,0x8280410c9d168863740990bb521523bd42de86d60),
(0x3ce22ce27715d46d0368db42da2361ac637d158,0x322075c48500de07c417c0942862614ba3738b238a9f102e22a432514a608260a94f7a2b792dee07d000510fa1de411e032c05fd18981184225038000fe56f436b06d40),
(0x2589b50f38b16,0x173800b8a85194c0544dcc96f51c8e38a452f83160b643be031b8dc2032421fc85e8c4a0dca318433085e90b56129c4a60ef608981bac1d20e5808f017f46de8623186a1ba82db06d40),
(0x6cea4ecde4f3b14809340924b7,0x1ef80ac13322f104548e3012ec6d60496800e0b5619842e205cf0b6e17a436b06d50),
(0xd9d235bcecd6eb5d,0xc3830d10a91c0c391c9b20def1b9e170c33086d60),
(0xb172361bc9e76048,0x66704a801d060116d60),
(0x4b158bb6748d6f3b,0x30d000107d2196070483c02df41bf037d80311c9c42ccc828eb9028a37dc2d584880dca22f88f915b608342e88714860e075c4e24b010df30928197033085c40b9e1b5036a86d60),
(0x258ac5db3a46b,0xcd0041407a00581c681bf41d713892c0437cc32e04880b88173c24a00bd1dca39842db06d50),
(0x4b136a3674d1af3a,0x3160844b1296131ccc58245a7864005d2281070183862caa190831a05b70bd2125005e8ee51cc216d836a06d50),
(0x79c6cea2c8922b58adf11d096424c,0x377024a6470dc90c9d14d444140350df70b5616dc2f486d50),
(0x2589e7162ed9d4593ceeb7c470,0x705bf01584bb8cb801ed17660de49ed0c061e0002409ab966603322f104548e301bee16ac2db860e03e8002887d0bee1c9c4ef02ee90ce370001fc85e8ee51cc216d82f482191dfc1b5836a06d50),
(0x12c4f38b176cea2c9e775be,0x6ee17bc99d1e471cce3c040188e4e219c6e0003f90bd1b6c17a410c8efe0dca398436b06d40),
(0x4b136a1e71b3a8b2,0x5fe02a46e005ec17b41704598845706f22558cf682fb264e6f5c929860c1cb03824381064e219c61109c0007f2bc43bfc10c8c2c0bb016c80f915cf0bd217dc2d5860e017a3b9473085b60dfc1be436b06d40),
(0x2589e7162e0da46d1b685b446a47aa2c6b7cf3b,0x55008e4018e4e8a9e220a12945ab921d266839980be08ea1142229c4b2904422d620286f10db70752371036a06d50),
(0x2589e701b4736adf13d5eb0027,0x8e05f042a8b4f30a2527471f84590),
(0x2589b50f38d9d,0x19b41a808fa1316388071293893ccc48b49d7035701ba2414b82826c140825f870180581caa194cb2c86420c681c1030489a317fe208030a07030dfc12502db85c4091019842f485cf0b5617480f916f90b6c1b5036b06d50),
(0x3671eb046f7ae9bd409203a,0x20405e242289011c6a0),
(0x258b671eb04b22379ac9ebaf3a,0x2f10c744810482860300b037902f18f07080417443210634010019007188ed40),
(0xb1769b11bcd18027,0x334021907d20ffcb0c8dfb0),
(0xb176ce11bcd64b58adf1b68de846c,0x23e04320fa41ff95d30c1631ec2248875020a3c2419d13c006ee077cc188c020c5638c476b06d40),
(0xb176ce3d608de6b2358ad6115f5be7ae9a49e766da,0x2df0bf0009086788fd24742fa423d849b18d22ee06ed062d2cbc1c283338a0405e258c462f06d40),
(0xd9c7ac1ac96b08afadf3d74d1e46b,0x8f8201047b0cbc51a45dc062920486a7416f8a7e2bf017a83188ed40),
(0x2589b50f395be,0x10c81bc85e313da080819398cf04323c301f483ff2ba6182c5ed0e620c741c2c38400542b8229b04be0bbc02fc37d07158a5307ae42001980c7e05d219007188ab02e0c10b02ec05b203e45be42db06d40),
(0x6d469b22c56b13a1168034092468d,0x5fe02a46e005ec17b40de471a09ed070c6c9cd2986d60),
(0x12c4da879c,0x863417442160f14861a020a2864384870e0b822cc422b815635f658b4220046907fe4f5833486520c001ba4b060e581c3a1c341980ae901000f5c92986401c562ac0b188f06085817602d901f22df216d836b06d40),
(0x1b50f3ad9c,0x19401710253026818c473506d40)]
private def learned24 : Array (Nat × Nat) := #[
(0x2589b51a6c46b,0x7481bd1e0d0e1d1c462e887788eea0222296071486fe2bf019702db04690c2e19a82d585cf0bd2198412805f90b701c4038786d60),
(0x2589b51a6c68c,0x170b9c12983238aa5315207d0209800a2de8a3e85428ba4189816f430e8e2314867bc477500dd17fe65b450c91102c2e19a82d585e90910173c3728e610e20170052985b91e1e1c4436a06d60),
(0x12c4da8d36,0x1560c18315c61603311bb00becad903bc2bba4f5c8f915c12dd42f68b77337913da19388671b8000fe4c9cf7f87120b80294c3200db918d2185c33505e9017a3b9473087100e1e16d836a06d60),
(0x6cebced22e493,0xc6017585e2036a1ccc475804806610b6e17a436b06d50),
(0xda06e1458a2c892424a,0xb800cb81ed03921),
(0x5791b50dc20d01683676b7c68d2353ced162b17,0x10506ae4038b3300ac278825c03180dbf0332399c9771b3a03da2ecc1bc926a1e2a1c500fa000a21f42fb85de01ec2bba574824085ab0cc216dc32710ce3bd21b5836a06d50),
(0xb401b48da36d0b68d1a8b18aea2ce27624b,0x33a082607b477a2b792c9c4338f6b06d40),
(0x12c4da868d,0x8ac31c8dc0268863740990bb521523bd438b84610c4630d41d20eea0e2c0e0003f96ff002416e462005ed0cb411a430b866a0b56173c2f480bd1dca3984388070f0b6c182478986d60),
(0x6da01391b80e113b,0xc720d10d1594610),
(0x12c4da824a,0x1d400180b5880a10401ba87118719063c04c84f31634109e62a46e015ec175223741c9165c1b7231002f6865a0b5617a42e205cf02da3c603728e610e201c3c36b06d50),
(0x2589b5162ef3b,0x63c07988031dc0220a0eb890e938921d422844b5880a1b7236ac2f486610e340ea46e205cf00400864b7f07100e1e1c6036b06d50),
(0x12c4da8b17,0x66d06a023e84c58e201c4a4e24f3313ae06ae04149360dc0140825f842c084f0caa194cb1a071b065828b481002192dfc07c8adb05b91c2e19a833085c40b9e16dc2f487100e1e182478987180e341b5036b06d50),
(0x9626d4,0x6f01d7250a06442e7145d002e3878653010a0c8e2a94f14894c115207d01d10616182610682448c4a0b7a1bd17118ba412223ba838e071a04b03c603048f130cc217a42e785ab0e2011a430b866a0e1e16d836b06d40),
(0x9624b3,0x1dd05f40cc00e9048f1e2b2b6c18402d48e1d1c62253025385e91b9a383478e86d40),
(0x962b16,0x4370cc04ff0497918a0c1e1c7438f06d40),
(0x96224c,0x327837707242608d03116e320a01a86ef865a0b5238747068de702961c781ff95d3094a36f05980ab02858176001c971f0c3837ac7200e311bd2373478e86d40),
(0x4b1,0x7b40121282227c6f005ed0875380c3c801980ab02b8230b01de05d80be820e48f9171f029609403200c400b6818c46e986170bda187470e0de9194a39a832d060f0c1a37ac6e68dbc1b523c742db06d40),
(0xaf4,0xa2c36b07210),
(0x125a2c891ed9c357ad6116eb5d,0xef80311cc45768705849b0ba62fa46f51219064e494c2d4866a127c00903188ed40),
(0x126892d16448f6ce56f8918b58,0x11f021908040c9c9eb93d60b520a54f350de308f6185c6f208750cbc4f001dc072303da23209d983200c2a36cc7188ed40),
(0x9344968b2247b672b7c48c,0x57c18bc9ce89be205062eccd190e7370c48646f50afb20422fa41eb90392c44174c2d4861c1c1639243350b5e137208e4d8485e501e025dc4c387240640043030a88c82b6638c479106d40),
(0x125b672b7cad5,0x2e058087610fd250a3844b120a4334a60fa422685eb0b5e199430e05a60ca216d07188ed40),
(0x964d9cadf22c15b4f16,0x4bc330005d2b7c49485e40ed40),
(0x12c849a24b459123db395be,0x28c04c82d085581060385803e86ec01b12b641c9c2318c032bf0294c16f860f130e4a0802f9a500e4c193c2e50f250c623c8436a07220),
(0x24b69b4e851a86d456a0b51eb0f17,0x8b4037862100c0653887d0e3d0bf022f412c002823624940190004622a04d0879107210),
(0x22c8db46928beacf167646a,0x7ca04e08d112191),
(0x96424d125a2c891ed9c,0x6e800b070d05f80e5418c86e385f20c7a0bec1601485173a3ca4158105427ae50b01740dff025e37600fe12392b903980317032004a0043012983e90bfa1948320860d0c00196070e86011e5018c476a06d50),
(0x6ceb4d91c069a45a9aca2b0f18,0x2fb0be4375031903742cb029489261be21c98197c2df1028353432146fc85b80928198430307210),
(0x2369a6c8b1,0xcaa0d089f6984639101b5039087220),
(0x496d9d69b2bc8d22f3b,0x265050a205c72c04a6029c78f81529e4d1c7a07d005e800a20fe37a41900243392819842fc0a580e5a173c12805f90b701b5039106d60),
(0x24b4593675a6caf2,0xde08b4b2a86210e5c0180c7d0df814b00fb86e685e90928198412805f90b701cb42e786d40),
(0x24b4593674d5eb17279a45cd1b15d,0x10f031e88ca0c7c38700c70848390e38ec69206610)]
private def learned25 : Array (Nat × Nat) := #[
(0x4593674d6517d34911aa77e46c,0x72a0ba838b017d90291bd217fc2dc06d50),
(0x125a2c9b3a6af78b2c5c9e691735945f4d2446a,0x72a0c64371c2f9063d0e6218741291730043237a424a06610),
(0x4b2125a2c9b3ad36,0x72c0058370c30d05f80e640150a428bd725d02e744f2812f13f8598031705be20507cbc1f4832004a017e42ff85b80910173c2e685e90928198436a06d50),
(0x2352b7c46b34d4560e2ef16,0x30d0606184629304f502521),
(0x2b685b48d449b56f88d6f18,0x2fc002c04c6005897a0de10b280f4805f173407c43930330065f0b7c512c14d0c851bfe17cc24a05c3074438a430707220da81c8436b06d50),
(0x6d2b691b42daadf11ac4a2f3b,0x598303034c1c341004d870358240822a452c85e125aa4058566102c1bf0098c17a0bed1bfe17102e186021be612501d10e290c1c1b5836a87220),
(0x1b3a46b37baced738f5d,0x10900523868b268606148e05986e785ff0b70170c33086d50),
(0x3676b7c46b128812516ab3b,0x5e844b171869649ac0c0106981cdc2d30837102c32203010a041c0619080f393421caa1cd82dc05ab0be6125033085c40b9e1b5439086d40),
(0x4962d4adf1a34d6a73a,0xfdc2f30a5d20622b48afa95d007e258cc2f90ed40),
(0x125b675e2e73b12889b0d22af3,0xb5004b8d57986f11584b5480c0229308631f02d585b80b9a16dc2f486d50),
(0x24b6ced6f8d1af1759d9a444a26b5,0x2af015856a009d012e303e01bc51696550c4201fcc5e8f3a04363ce42f90dab0b6e1250330802101da44e0af485ff0b701b5039106d50),
(0x36748d4f1735a00b04e2f3b,0x66806795aa06244358c4d0004233241ec73085ff094836e039106d50),
(0x1258b511ecf3a,0x6f045a595431086d40),
(0x24b6ce91a8de4f1735a3d75e7602c,0x31f063d048e2d2c10208a91624633c0cd12d525d0210c4d598042e7836c832688290bfe16e003d8e610dac1b5439106d40),
(0x24b6ced6f88d46f278bacecd226b4,0x1a5863d215238f872392651b9c2a144e39a492e7c005c65302a533e80028b9e82641c9a2d50c1485ab0bd217fc2dc04940cc21b5836a06d50),
(0x26125b676b7c46a3469bc9e2eb3b,0x6c00910b33073b1e721cfc07d08ed227057fc2dc05b70bd2125033086d50),
(0x4b2125a2c9b3af16,0x8643980f3518e62ba04f2839d13d404bc4fe16600c5c16f892908a01bf216e024405c40b9e125033086091e661b5039086d50),
(0x4968b26ced6f9e2eb172351ad44a315d,0xfa01da5ceca92063b1bfe16e010c8ed50),
(0x24b6ced6f9e2e46a3469ad44a2b3b,0x1f403b4b9d91382bd217fc2dc06d50),
(0x26125a2c9b3b5be78bac5c8d46b5,0x1a305a4595c6e80743001225f87a1024416c0599839c85b7092819841c312191b9a17a439106d50),
(0x13092d164d9dadf3c5d62e46a,0xe800f28b190f44043237fc2dc06d50),
(0x2612583695b42d42359bc91ea68d,0x1248190048829782d402fd10e80fe0f0186321e7a39082f90263302437e0aff86d50),
(0x1322c9b3b5be2359bc916ab3b,0x30180741c841ce0b9b024412ba391400b0dab0b70173c24a06610),
(0x4b2013092d164d9d,0xbd03ce595c5a1087a1caa05f86f90af42c7658c83a3802c1e8c0e8845f16290be61d140978db20e82182479984940c1c17102ff86610b9e16e02d587210da81c8836b06d50),
(0x4b212680984968b2,0xc40ef91872cc44f006ed09b934a601d4d90010c0b7811242da061d194a182c2d30c9b0c00374c6d7894b1e5638c47a406d40),
(0xd9c357ad756b08d5,0xcc4077c12980311b781768652860b0936174c7188ed40),
(0x9648b36ce56f96baada,0x5be01403980afa012f27482ffcfa50187264018c470a8db31c2812a079086d40),
(0x162a24d459b672b7cadb,0x2802258df402204e906f50bff37d207b06e985a90c1639a84bb89b9061204303188e151b66385039086d40),
(0x25922cdb382d5,0x4281010dea11fa284c1f481ec14a606bc6e985a905f8382c7350de30ca4312470b8de41950329c3188ed40),
(0xb15126a2cdb39159,0x74c0cb016f86fe88a01cc056c879086d40),
(0x2590935166d9c,0x1d2c1e009b93c3a382c3000dd317fe04bc7a700753e9a04303188e151b6638502540ed40),
(0x23522b068c38bd6f8d34f16,0x11008961cd10500f210)]
private def learned26 : Array (Nat × Nat) := #[
(0x4cd9d45a9a30518472adf3c5e37caf3,0x7380488395c03a015d10f422f8af981100bc2512c24405c40b9e125033086d50),
(0x4cd9d45a91cab7cf1757911c15ee46b,0x18c839c05f2048822f403a015d13ce42f8af985c40b9e125033086d50),
(0x964026459b674d351be,0x14e0cd09d48f520684380c32a864207da668c7a88605035e37100108dff0b70185017f0f500c122ffc4978be21c98197c24a066103d837342f4866004c272a064405cf0e421b5039106d50),
(0x4b201322cdb3a69a,0x1b1817e0c6e1d4c3a801ec1b9a17a41f10e4c0cbe1250330860917fe24bc7300261395032202e786d40),
(0x259093404c8b3,0xabc12208ac26c0421433300a1114e36a03028044335e2d084bf0e550ca642809f69c4b17522440ae18f540c122ffc49789ec1cc016dc2e682613b88122033085e90b9e16ac3a784a81e421b5039106d50),
(0x49a493adf3675e3a917,0x30980bd12be37c84c58e571c6418949020e0304d07998b2a86420582024038a15ff0b7016dc2f484940cc21c8436a06d50),
(0x46aadf3c5db3a916,0x31f063d062036143268be218ba22f42ff007f10f6394c06b0bbc105e36a86d905b80bd2198439106d40),
(0x9348d449347956f9e2ed9d,0xbf00cc2ca65d5878a17570),
(0x8d44934790936b7cf17,0x1de05c12be838c47ac06d40),
(0x9355b71bf,0x10c0c8208e457e15dc194e18c46dc0ed40),
(0x9355b73bf,0x43011c8e410c9238c46dc0ed40),
(0x259093404cf16,0x3290c6c4034cd5105226e620e470e0e6a16bc379411c9b090640043029803f300c663cc3ad80cc1eb418c465385b81b7c20bc730126712a42e1c8500e5c17b44dbcae30a992e923d5436a07210),
(0x12692c804c8b2,0x31e80bd029c01fc6ca05c818ae20a0990030224a60cc472906410c1a1704b2c0e1d0c1218047ac8db20eb8171854c93da2cb83d2476a07220),
(0x12c849a026,0x3ae87550),
(0x24d013b4d95e4ad4,0x195403f9b422c744540d2980bd1bbe38d41a0832002181b5039107210),
(0x9da6cad5,0x12985eb0c3058702da85b41),
(0x12c849ad36,0x94832c06e2154276ac2ea0ac015f652145eb939d125e370033005a704a600a46df15ff0bbe20a0f1a81b236821d7c590010c0ec01d7836a06d50),
(0x27adf03691b46da59b2ced1646b03ce3c5deb06b5,0xf180db93bf21da40841320138208e686442a8e6801fc64240708c9d1b6e18fc22c86d50),
(0x4f5be06d2b691b46da59da2c95e646f,0x3e82f889e821da40b03108010269676e831a90290ec40b548218a520b721b886e005f90bfe02a46f60df708f817342d386600b7c5b5436a06d60),
(0x4e0da56d2cede2e46d,0xfa0be227a0876902c0c4200409a59dba0c6a57e42ff80a91bd837dc36b06d50),
(0x27adf03695b48da36d2ced164af3,0xf180db901a21da4084310813823cc686458f0a1401fc642407088291ec8079461f07630cc011f02df15ff0b9a1b5836a06d50),
(0x13d6f81b4ada46d1b696768b2,0x5b9008e3700132081a077e6f184db91a3070c415450c88512cd0195432c862101c223d003f9829117a3d901f708a02eca12746ff84880b9a16dc31f84590e441b5039086d50),
(0x96424d,0x6bc0bf0e052ca642808751bed38962ea44881668021200a46dd0810133e00b04f60f660bbc281cee685c4091017fc22c85e90b9e16e02d586312c123d843af04a81e421c8836a86d40),
(0x12c9a6eb3b,0x22019a00f609090ecc12a055e06091b5617342f480291bfe16e03140c4b0910173c318902d2ece1c8436a06d50),
(0x964f17,0x1205f872b963b2ed00d80b1f85b708b217a42d586312c1220a055e002d231451ac6170e281ece1b5436a07210),
(0x964b3a,0x175017d948517ae4e7470686600c3a18242de8a5225e858ecb14098a2ece1da436a07220),
(0x9655bf,0xb80094c150860d0cb0387415e043c25263da40758e281ece1da07b507210),
(0x9646d4,0xdc416ac2d382c018c223c097d963a27ae494c15e042e14be37587b40c85173a20e4b0e08ca1ed410f094988eb1c502628bb382521ed61da436a07210),
(0x4b2,0x73402e816e3bd239682e68da91ed809487b585e70ed03da83b4818a2578109c7b387210),
(0x1a6c6d5,0x1b030a02062792112c15e06600140234448f1df40298052c1d20ca70ba6185c30e8de9194a39a8308060d1bbe17346de0da91c565c8436a076d0),
(0x34d804eaf2,0xebe00b43b007210),
(0x1a6c027,0x1e4866003d856f8a178f6f02203cb433400fd27d2186447813200bf618e8bb0062b24a61db836a076d0)]
private def learned27 : Array (Nat × Nat) := #[
(0x34d95e68b3,0x65400803b6ceaa8dea022007b063e076e0b6819946268df40748387471593e90896174c3058c4918200bf0653866119283948468842f15783dc0390876d0),
(0x1a6caf3,0xb7c08a8f3013f207925dc412805b40cca378c2268de411a210bc71592bc1ee01b503b687210),
(0xd36,0x1f805c50bfc02f430f807b10fe39842f48608187052704748db205344280bb9062b2eda1c8836a07210),
(0x15bf,0x30487730),
(0xd9c,0x18c436a07730),
(0xdb,0x2d587750),
(0xadb,0x2dc07750),
(0x6db,0x2f487750),
(0x2db,0x33087750),
(0xd5,0x22c87760),
(0x6d5,0x2e687780),
(0x737,0x16dc36a87780),
(0x2d3,0x30f87790),
(0x2d5,0x24a07790),
(0xaf2,0x5e807f1b8a36f422a062311a260b43bc07220efa1db43bf07210),
(0xb14,0x217877f0),
(0x113b,0x16f83bb877f0),
(0x46e,0x1a01db43bd87800),
(0x24d,0x1a21df83b687800),
(0x514,0x2d387810),
(0x1159,0x198036a07810),
(0x26,0xaf039087830),
(0x115d,0x37107820f0a1e103bb07860),
(0x475,0x18fc3bd07860),
(0xb16,0xe903ba07870),
(0x0,0x3570eda1df03c487880)]
private def learned : Array (Array (Nat × Nat)) := #[learned0,learned1,learned2,learned3,learned4,learned5,learned6,learned7,learned8,learned9,learned10,learned11,learned12,learned13,learned14,learned15,learned16,learned17,learned18,learned19,learned20,learned21,learned22,learned23,learned24,learned25,learned26,learned27]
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
private theorem block1040 : checkWindow 1040 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block1104 : checkWindow 1104 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block1168 : checkWindow 1168 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block1232 : checkWindow 1232 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block1296 : checkWindow 1296 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block1360 : checkWindow 1360 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block1424 : checkWindow 1424 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block1488 : checkWindow 1488 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block1552 : checkWindow 1552 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block1616 : checkWindow 1616 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block1680 : checkWindow 1680 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block1744 : checkWindow 1744 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block1808 : checkWindow 1808 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block1872 : checkWindow 1872 58 = true := by decide +kernel
private theorem allChecked (i : Nat) (lo : premiseCount ≤ i) (hi : i ≤ finalIndex) : checkStep i = true := by
  unfold premiseCount at lo
  unfold finalIndex at hi
  by_cases h1488 : i < 1488
  ·
    by_cases h1232 : i < 1232
    ·
      by_cases h1104 : i < 1104
      ·
        exact window_sound block1040 (by omega) (by omega)
      ·
        by_cases h1168 : i < 1168
        ·
          exact window_sound block1104 (by omega) (by omega)
        ·
          exact window_sound block1168 (by omega) (by omega)
    ·
      by_cases h1360 : i < 1360
      ·
        by_cases h1296 : i < 1296
        ·
          exact window_sound block1232 (by omega) (by omega)
        ·
          exact window_sound block1296 (by omega) (by omega)
      ·
        by_cases h1424 : i < 1424
        ·
          exact window_sound block1360 (by omega) (by omega)
        ·
          exact window_sound block1424 (by omega) (by omega)
  ·
    by_cases h1680 : i < 1680
    ·
      by_cases h1552 : i < 1552
      ·
        exact window_sound block1488 (by omega) (by omega)
      ·
        by_cases h1616 : i < 1616
        ·
          exact window_sound block1552 (by omega) (by omega)
        ·
          exact window_sound block1616 (by omega) (by omega)
    ·
      by_cases h1808 : i < 1808
      ·
        by_cases h1744 : i < 1744
        ·
          exact window_sound block1680 (by omega) (by omega)
        ·
          exact window_sound block1744 (by omega) (by omega)
      ·
        by_cases h1872 : i < 1872
        ·
          exact window_sound block1808 (by omega) (by omega)
        ·
          exact window_sound block1872 (by omega) (by omega)
private theorem finalEmpty : database finalIndex = (0, 0) := by decide +kernel

private theorem anchored {h : Coloring} (hp : Packet h) (ha : Anchors h) : CupCap h := by
  by_contra hn
  have contradictionClause := derived_sound hp ha hn allChecked finalIndex le_rfl
  exact not_holds_empty (value h) (by simpa only [finalEmpty] using contradictionClause)

end OMA.CupCapBranch
open OMA.CupCapBranch in
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1.H2 := by
  intro g hp hyp0 hyp1 hyp2 hyp3 hyp4 hyp5 hyp6 hyp7 hyp8 hyp9 hyp10 hyp11 hyp12 hyp13
  apply anchored hp
  refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ ⟩ <;> grind only
