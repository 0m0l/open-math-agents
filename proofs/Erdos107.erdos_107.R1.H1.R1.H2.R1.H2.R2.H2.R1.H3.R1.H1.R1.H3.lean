import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1

/-!
Erdős 107, case H3 with g 6 7 8 true and g 7 8 9 false.
Credit: @manolosake for the new branch certificate and replay.
This adapts the certified verifier and chain lemmas from the merged neighboring
proof Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H2.R2.H1,
originally from commit 7414cd75797ba9e3ded0e6921083ce214e8ca907.
The split variables are g 10 11 12 and g 7 9 10.

The SAT encoding uses one variable per increasing triple, the no-alternation
condition on every packet, and clauses forbidding monotone chains of lengths
five and six and the two prescribed pairs of chains. The fixed values
are propagated before the individual checks. The new CaDiCaL refutation is
trimmed backwards from the empty clause. Each retained implication is
replayed below by kernel reduction, without trusting the search procedure.
-/

namespace OMA.E107H3R1H1R1H3

private abbrev P := Fin 16
private abbrev Table := P → P → P → Bool
private abbrev Clause := Nat × Nat

private def Packet (g : Table) : Prop := ∀ a b c d : P, a < b → b < c → c < d →
  (g a b c = g a b d ∧ g a b d = g a c d) ∨
  (g a b c = g a b d ∧ g a c d = g b c d) ∨
  (g a b d = g a c d ∧ g a c d = g b c d)

private def NoMono5 (g : Table) : Prop := ∀ a b c d e : P,
  a < b → b < c → c < d → d < e → ¬ (g a b c = true ∧ g b c d = true ∧ g c d e = true)

private def NoMono6 (g : Table) : Prop := ∀ a b c d e f : P,
  a < b → b < c → c < d → d < e → e < f →
  ¬ (g a b c = false ∧ g b c d = false ∧ g c d e = false ∧ g d e f = false)

private def NoJoined44 (g : Table) : Prop := ∀ a b c d e f : P,
  a < c → c < d → d < b → a < e → e < f → f < b →
  ¬ (g a c d = true ∧ g c d b = true ∧ g a e f = false ∧ g e f b = false)

private def NoJoined53 (g : Table) : Prop := ∀ a b x d e f : P,
  a < x → x < b → a < d → d < e → e < f → f < b →
  ¬ (g a x b = true ∧ g a d e = false ∧ g d e f = false ∧ g e f b = false)

private def Anchors (g : Table) : Prop :=
  g 6 7 8 = true ∧ g 7 8 9 = false ∧ g 6 7 9 = true ∧ g 6 8 9 = true ∧ g 3 4 5 = false ∧ g 10 11 12 = false ∧ g 7 9 10 = true

private inductive T8 where
  | z
  | l (a b c d e f g h : Nat)
  | n (a b c d e f g h : T8)

private def T8.get (t : T8) (sh i : Nat) : Nat :=
  match t with
  | .z => 0
  | .l a b c d e f g h =>
    match i &&& 7 with
    | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f | 6 => g | _ => h
  | .n a b c d e f g h =>
    let sh' := sh - 3
    match (i >>> sh) &&& 7 with
    | 0 => a.get sh' i | 1 => b.get sh' i | 2 => c.get sh' i | 3 => d.get sh' i
    | 4 => e.get sh' i | 5 => f.get sh' i | 6 => g.get sh' i | _ => h.get sh' i

private def c3 : Nat → Nat
  | 3 => 1 | 4 => 4 | 5 => 10 | 6 => 20 | 7 => 35 | 8 => 56 | 9 => 84
  | 10 => 120 | 11 => 165 | 12 => 220 | 13 => 286 | 14 => 364 | 15 => 455 | _ => 0

private def c2 : Nat → Nat
  | 2 => 1 | 3 => 3 | 4 => 6 | 5 => 10 | 6 => 15 | 7 => 21 | 8 => 28
  | 9 => 36 | 10 => 45 | 11 => 55 | 12 => 66 | 13 => 78 | 14 => 91 | 15 => 105 | _ => 0

private def tri (a b c : Nat) : Nat := c3 c + c2 b + a

open T8 in
private def triPacked : T8 := (n (l 0x148048238138038128028018567467367267167067457357257157057347247147047237137037127027017456356256156056346246146046236136036126026016345245145045235135035125025015234134034124024014123023013012 0x14a04a23a13a03a12a02a01a789689589489389289189089679579479379279179079569469369269169069459359259159059349249149049239139039129029019678578478378278178078568468368268168068458358258158058348248 0x57b47b37b27b17b07b56b46b36b26b16b06b45b35b25b15b05b34b24b14b04b23b13b03b12b02b01b89a79a69a59a49a39a29a19a09a78a68a58a48a38a28a18a08a67a57a47a37a27a17a07a56a46a36a26a16a06a45a35a25a15a05a34a24a 0x78c68c58c48c38c28c18c08c67c57c47c37c27c17c07c56c46c36c26c16c06c45c35c25c15c05c34c24c14c04c23c13c03c12c02c01c9ab8ab7ab6ab5ab4ab3ab2ab1ab0ab89b79b69b59b49b39b29b19b09b78b68b58b48b38b28b18b08b67b 0x58d48d38d28d18d08d67d57d47d37d27d17d07d56d46d36d26d16d06d45d35d25d15d05d34d24d14d04d23d13d03d12d02d01dabc9bc8bc7bc6bc5bc4bc3bc2bc1bc0bc9ac8ac7ac6ac5ac4ac3ac2ac1ac0ac89c79c69c59c49c39c29c19c09c 0x46e36e26e16e06e45e35e25e15e05e34e24e14e04e23e13e03e12e02e01ebcdacd9cd8cd7cd6cd5cd4cd3cd2cd1cd0cdabd9bd8bd7bd6bd5bd4bd3bd2bd1bd0bd9ad8ad7ad6ad5ad4ad3ad2ad1ad0ad89d79d69d59d49d39d29d19d09d78d68d 0x5de4de3de2de1de0debceace9ce8ce7ce6ce5ce4ce3ce2ce1ce0ceabe9be8be7be6be5be4be3be2be1be0be9ae8ae7ae6ae5ae4ae3ae2ae1ae0ae89e79e69e59e49e39e29e19e09e78e68e58e48e38e28e18e08e67e57e47e37e27e17e07e56e 0x1bf0bf9af8af7af6af5af4af3af2af1af0af89f79f69f59f49f39f29f19f09f78f68f58f48f38f28f18f08f67f57f47f37f27f17f07f56f46f36f26f16f06f45f35f25f15f05f34f24f14f04f23f13f03f12f02f01fcdebdeade9de8de7de6de) (l 0xdefcefbefaef9ef8ef7ef6ef5ef4ef3ef2ef1ef0efcdfbdfadf9df8df7df6df5df4df3df2df1df0dfbcfacf9cf8cf7cf6cf5cf4cf3cf2cf1cf0cfabf9bf8bf7bf6bf5bf4bf3bf2bf 0 0 0 0 0 0 0) z z z z z z)

private def triCoord (i : Nat) : Nat := (triPacked.get 3 (i >>> 6) >>> ((i &&& 63) * 12)) &&& 0xFFF
private def triA (i : Nat) : Nat := (triCoord i >>> 8) &&& 15
private def triB (i : Nat) : Nat := (triCoord i >>> 4) &&& 15
private def triC (i : Nat) : Nat := triCoord i &&& 15

private def val (g : Table) (i : Nat) : Bool :=
  g (Fin.ofNat 16 (triA i)) (Fin.ofNat 16 (triB i)) (Fin.ofNat 16 (triC i))

private theorem tri_roundtrip :
    ∀ a b c : Fin 16, a < b → b < c →
      triA (tri a.val b.val c.val) = a.val ∧
      triB (tri a.val b.val c.val) = b.val ∧
      triC (tri a.val b.val c.val) = c.val := by
  decide +kernel

private theorem triCoord_valid :
    ∀ i : Fin 560, triA i.val < triB i.val ∧ triB i.val < triC i.val ∧ triC i.val < 16 ∧
      tri (triA i.val) (triB i.val) (triC i.val) = i.val := by
  decide +kernel

@[simp] private theorem val_tri (g : Table) (a b c : P) (ab : a < b) (bc : b < c) :
    val g (tri a.val b.val c.val) = g a b c := by
  have h := tri_roundtrip a b c ab bc
  unfold val
  rw [h.1, h.2.1, h.2.2]
  simp

private def pt (i : Nat) : Nat := Nat.shiftLeft 1 i

@[simp] private theorem testBit_pt (i j : Nat) : (pt i).testBit j = decide (i = j) := by
  simp [pt, Nat.shiftLeft_eq, Nat.testBit_two_pow]

private theorem and_15_lt (x : Nat) : x &&& 15 < 16 := by
  have h : x &&& 15 = x % 16 := Nat.and_two_pow_sub_one_eq_mod x 4
  omega

private theorem bne_zero_iff {x : Nat} (h : (x != 0) = true) : x ≠ 0 := by simpa using h

private def Holds (v : Nat → Bool) (c : Clause) : Prop :=
  ∃ i, (c.1.testBit i = true ∧ v i = true) ∨ (c.2.testBit i = true ∧ v i = false)

private def Extends (v : Nat → Bool) (s : Clause) : Prop :=
  (∀ i, s.1.testBit i = true → v i = true) ∧ (∀ i, s.2.testBit i = true → v i = false)

private def OptOk (v : Nat → Bool) : Option Clause → Prop
  | none => False
  | some s => Extends v s

private def AppOk (v : Nat → Bool) : Option (Option Clause) → Prop
  | none => True
  | some none => False
  | some (some s) => Extends v s

private def bindOpt (o : Option Clause) (f : Clause → Option Clause) : Option Clause :=
  match o with | none => none | some s => f s

private theorem bindOpt_sound {v : Nat → Bool} {o : Option Clause} {f : Clause → Option Clause}
    (ho : OptOk v o) (hf : ∀ s, Extends v s → OptOk v (f s)) : OptOk v (bindOpt o f) := by
  cases o with | none => exact ho | some s => exact hf s ho

private def clearBits (a b : Nat) : Nat := a ^^^ (a &&& b)
private def rem (c s : Clause) : Clause := (clearBits c.1 s.2, clearBits c.2 s.1)

private theorem rem_sound {v : Nat → Bool} {c s : Clause}
    (hc : Holds v c) (hs : Extends v s) : Holds v (rem c s) := by
  rcases hc with ⟨i, ⟨hi, hv⟩ | ⟨hi, hv⟩⟩
  · have hnot : s.2.testBit i = false := Bool.eq_false_iff.mpr fun h => by simpa [hv] using hs.2 i h
    exact ⟨i, Or.inl ⟨by simp [rem, clearBits, Nat.testBit_xor, hi, hnot], hv⟩⟩
  · have hnot : s.1.testBit i = false := Bool.eq_false_iff.mpr fun h => by simpa [hv] using hs.1 i h
    exact ⟨i, Or.inr ⟨by simp [rem, clearBits, Nat.testBit_xor, hi, hnot], hv⟩⟩

private theorem not_holds_empty (v : Nat → Bool) : ¬ Holds v (0, 0) := by simp [Holds]

private theorem exists_bit_of_and_ne_zero {a b : Nat} (h : a &&& b ≠ 0) :
    ∃ i, a.testBit i = true ∧ b.testBit i = true := by
  by_contra! hall
  apply h
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff]
  cases ha : a.testBit i
  · exact Or.inl rfl
  · exact Or.inr (Bool.eq_false_iff.mpr (hall i ha))

private theorem extends_disjoint {v : Nat → Bool} {s : Clause}
    (hs : Extends v s) (h : s.1 &&& s.2 ≠ 0) : False := by
  obtain ⟨i, h1, h2⟩ := exists_bit_of_and_ne_zero h
  have e1 := hs.1 i h1; have e2 := hs.2 i h2; rw [e1] at e2; exact Bool.noConfusion e2

private def bitIndex10 (x : Nat) : Nat :=
  let (x, r) := if x >>> 512 != 0 then (x >>> 512, 512) else (x, 0)
  let (x, r) := if x >>> 256 != 0 then (x >>> 256, r + 256) else (x, r)
  let (x, r) := if x >>> 128 != 0 then (x >>> 128, r + 128) else (x, r)
  let (x, r) := if x >>> 64 != 0 then (x >>> 64, r + 64) else (x, r)
  let (x, r) := if x >>> 32 != 0 then (x >>> 32, r + 32) else (x, r)
  let (x, r) := if x >>> 16 != 0 then (x >>> 16, r + 16) else (x, r)
  let (x, r) := if x >>> 8 != 0 then (x >>> 8, r + 8) else (x, r)
  let (x, r) := if x >>> 4 != 0 then (x >>> 4, r + 4) else (x, r)
  let (x, r) := if x >>> 2 != 0 then (x >>> 2, r + 2) else (x, r)
  if x >>> 1 != 0 then r + 1 else r

private theorem pos_unit {v : Nat → Bool} {i : Nat} (h : Holds v (pt i, 0)) : v i = true := by simpa [Holds] using h
private theorem neg_unit {v : Nat → Bool} {i : Nat} (h : Holds v (0, pt i)) : v i = false := by simpa [Holds] using h

private theorem extends_or_pos {v : Nat → Bool} {s : Clause} {i : Nat}
    (hs : Extends v s) (hi : v i = true) : Extends v (s.1 ||| pt i, s.2) := by
  refine ⟨fun j hj => ?_, hs.2⟩
  simp only [Nat.testBit_or, testBit_pt, Bool.or_eq_true, decide_eq_true_eq] at hj
  exact hj.elim (hs.1 j) (fun e => e ▸ hi)

private theorem extends_or_neg {v : Nat → Bool} {s : Clause} {i : Nat}
    (hs : Extends v s) (hi : v i = false) : Extends v (s.1, s.2 ||| pt i) := by
  refine ⟨hs.1, fun j hj => ?_⟩
  simp only [Nat.testBit_or, testBit_pt, Bool.or_eq_true, decide_eq_true_eq] at hj
  exact hj.elim (hs.2 j) (fun e => e ▸ hi)

private theorem extends_or_neg_mask {v : Nat → Bool} {s : Clause} {m : Nat}
    (hs : Extends v s) (hm : ∀ j, m.testBit j = true → v j = false) :
    Extends v (s.1, s.2 ||| m) := by
  refine ⟨hs.1, fun j hj => ?_⟩
  rw [Nat.testBit_or, Bool.or_eq_true] at hj
  exact hj.elim (hs.2 j) (hm j)

private def maskL (a b : Nat) : Nat := ((1 <<< a) - 1) <<< (c3 b + c2 a)

private def maskRGo (b c : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | k + 1, d, acc => maskRGo b c k (d + 1) (acc ||| pt (tri b c d))

private def maskR (b c : Nat) : Nat := maskRGo b c (15 - c) (c + 1) 0

private def maskL2Val : Nat → Nat
  | 2 => 0x1
  | 3 => 0xe
  | 4 => 0x3f0
  | 5 => 0xffc00
  | 6 => 0x7fff00000
  | 7 => 0xfffff800000000
  | 8 => 0xfffffff00000000000000
  | 9 => 0xfffffffff000000000000000000000
  | 10 => 0x1fffffffffff000000000000000000000000000000
  | 11 => 0xfffffffffffffe00000000000000000000000000000000000000000
  | 12 => 0x3ffffffffffffffff0000000000000000000000000000000000000000000000000000000
  | 13 => 0xfffffffffffffffffffc00000000000000000000000000000000000000000000000000000000000000000000000
  | 14 => 0x7ffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 15 => 0xffffffffffffffffffffffffff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0

private def maskR2Val : Nat → Nat
  | 0 => 0x400200200401008081042258004004008020101020844b0010020080404082112c008020101020844b004020204108960101020844b01020844b020844b04225844b12cb7
  | 1 => 0x8004004008020101020844a00080080100402020410894002004010080810422500100402020410894008040408211280202041089402041089404108940844a089425148
  | 2 => 0x100080080100402020410890001001002008040408211200040080201010208448002008040408211200100808104224004040821120040821120082112010890112048200
  | 3 => 0x200100100200804040821100002002004010080810422000080100402020410880004010080810422000201010208440008081042200081042200104220021100220080000
  | 4 => 0x400200200401008081042000004004008020101020840000100200804040821000008020101020840000402020410800010102084000102084000208400042000400000000
  | 5 => 0x800400400802010102080000008008010040202041000000200401008081040000010040202041000000804040820000020204100000204100000410000080000000000000
  | 6 => 0x1000800801004020204000000010010020080404080000000400802010102000000020080404080000001008081000000040408000000408000000800000000000000000000
  | 7 => 0x2001001002008040400000000020020040100808000000000801004020200000000040100808000000002010100000000080800000000800000000000000000000000000000
  | 8 => 0x4002002004010080000000000040040080201000000000001002008040000000000080201000000000004020000000000100000000000000000000000000000000000000000
  | 9 => 0x8004004008020000000000000080080100400000000000002004010000000000000100400000000000008000000000000000000000000000000000000000000000000000000
  | 10 => 0x10008008010000000000000000100100200000000000000004008000000000000000200000000000000000000000000000000000000000000000000000000000000000000000
  | 11 => 0x20010010000000000000000000200200000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 12 => 0x40020000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 13 => 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0

private theorem testBit_maskL_imp {a b j : Nat} (ha : a < b) (hb : b < 16)
    (hj : (maskL a b).testBit j = true) :
    ∃ x : P, x.val < a ∧ j = tri x.val a b := by
  unfold maskL at hj
  rw [Nat.testBit_shiftLeft] at hj
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
  have hlt : j - (c3 b + c2 a) < a := by
    have h2 := hj.2
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at h2
    exact h2
  exact ⟨⟨j - (c3 b + c2 a), by omega⟩, hlt, by dsimp only; unfold tri; omega⟩

private theorem testBit_maskRGo_imp {b c j : Nat} :
    ∀ k d acc, c < d → (k > 0 → d + k ≤ 16) →
      (acc.testBit j = true → ∃ e : P, c < e.val ∧ j = tri b c e.val) →
      (maskRGo b c k d acc).testBit j = true →
      ∃ e : P, c < e.val ∧ j = tri b c e.val := by
  intro k; induction k with
  | zero => intro _ _ _ _ hacc hj; exact hacc hj
  | succ k ih =>
    intro d acc hd hle hacc hj
    apply ih (d + 1) _ (by omega) (by intro _; have := hle (by omega); omega) _ hj
    intro h
    rw [Nat.testBit_or, testBit_pt, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | rfl
    · exact hacc h
    · have := hle (by omega); exact ⟨⟨d, by omega⟩, hd, rfl⟩

private theorem testBit_maskR_imp {b c j : Nat} (hc : c < 16)
    (hj : (maskR b c).testBit j = true) :
    ∃ d : P, c < d.val ∧ j = tri b c d.val :=
  testBit_maskRGo_imp (15 - c) (c + 1) 0 (by omega) (by intro _; omega) (by simp) hj

private theorem mono5_forbid {g : Table} (hm : NoMono5 g)
    {a b c d e : Nat} (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e) (he : e < 16)
    (h1 : val g (tri a b c) = true) (h2 : val g (tri b c d) = true) :
    val g (tri c d e) = false := by
  let pa : P := ⟨a, by omega⟩; let pb : P := ⟨b, by omega⟩; let pc : P := ⟨c, by omega⟩
  let pd : P := ⟨d, by omega⟩; let pe : P := ⟨e, he⟩
  rw [val_tri g pa pb pc hab hbc] at h1; rw [val_tri g pb pc pd hbc hcd] at h2
  rw [val_tri g pc pd pe hcd hde]
  cases h3 : g pc pd pe; · rfl
  · exact (hm pa pb pc pd pe hab hbc hcd hde ⟨h1, h2, h3⟩).elim

private theorem mono5_forbid_left {g : Table} (hm : NoMono5 g)
    {a b c d e : Nat} (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e) (he : e < 16)
    (h2 : val g (tri b c d) = true) (h3 : val g (tri c d e) = true) :
    val g (tri a b c) = false := by
  let pa : P := ⟨a, by omega⟩; let pb : P := ⟨b, by omega⟩; let pc : P := ⟨c, by omega⟩
  let pd : P := ⟨d, by omega⟩; let pe : P := ⟨e, he⟩
  rw [val_tri g pb pc pd hbc hcd] at h2; rw [val_tri g pc pd pe hcd hde] at h3
  rw [val_tri g pa pb pc hab hbc]
  cases h1 : g pa pb pc; · rfl
  · exact (hm pa pb pc pd pe hab hbc hcd hde ⟨h1, h2, h3⟩).elim

private theorem mono5_forbid_mid {g : Table} (hm : NoMono5 g)
    {a b c d e : Nat} (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e) (he : e < 16)
    (h1 : val g (tri a b c) = true) (h3 : val g (tri c d e) = true) :
    val g (tri b c d) = false := by
  let pa : P := ⟨a, by omega⟩; let pb : P := ⟨b, by omega⟩; let pc : P := ⟨c, by omega⟩
  let pd : P := ⟨d, by omega⟩; let pe : P := ⟨e, he⟩
  rw [val_tri g pa pb pc hab hbc] at h1; rw [val_tri g pc pd pe hcd hde] at h3
  rw [val_tri g pb pc pd hbc hcd]
  cases h2 : g pb pc pd; · rfl
  · exact (hm pa pb pc pd pe hab hbc hcd hde ⟨h1, h2, h3⟩).elim

private def m3Loop (pos b c : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | k + 1, d, acc =>
    let acc' := if pos.testBit (tri b c d) then acc ||| maskR c d else acc
    m3Loop pos b c k (d + 1) acc'

private def m4Loop (pos a b : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | k + 1, x, acc =>
    let acc' := if pos.testBit (tri x a b) then acc ||| maskL x a else acc
    m4Loop pos a b k (x + 1) acc'

private def m5Loop (pos b c : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | k + 1, d, acc =>
    let acc' := if pos &&& maskR c d != 0 then acc ||| pt (tri b c d) else acc
    m5Loop pos b c k (d + 1) acc'

private def m6Loop (pos a b : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | k + 1, x, acc =>
    let acc' := if pos &&& maskL x a != 0 then acc ||| pt (tri x a b) else acc
    m6Loop pos a b k (x + 1) acc'

private def mono5Mask (pos a b c : Nat) : Nat :=
  let mL := maskL a b
  let mR := maskR b c
  let lab := pos &&& mL
  let rbc := pos &&& mR
  let acc := if lab != 0 then mR else 0
  let acc := if rbc != 0 then acc ||| mL else acc
  let acc := if rbc != 0 then m3Loop pos b c (15 - c) (c + 1) acc else acc
  let acc := if lab != 0 then m4Loop pos a b a 0 acc else acc
  let acc := if pos &&& maskR2Val c != 0 then m5Loop pos b c (14 - c) (c + 1) acc else acc
  if pos &&& maskL2Val a != 0 then m6Loop pos a b (a - 1) 1 acc else acc

private theorem m3Loop_sound {g : Table} (hm : NoMono5 g) {pos : Nat}
    (hp : ∀ i, pos.testBit i = true → val g i = true)
    {a b c : Nat} (hab : a < b) (hbc : b < c)
    (hv : val g (tri a b c) = true) :
    ∀ k d acc, c < d → (k > 0 → d + k ≤ 16) → (∀ j, acc.testBit j = true → val g j = false) →
      ∀ j, (m3Loop pos b c k d acc).testBit j = true → val g j = false := by
  intro k; induction k with
  | zero => intro _ _ _ _ hacc; exact hacc
  | succ k ih =>
    intro d acc hd hle hacc
    have hd16 : d < 16 := by have := hle (by omega); omega
    apply ih (d + 1) _ (by omega) (by intro _; have := hle (by omega); omega)
    intro j hj; split at hj
    · rename_i hbit
      rw [Nat.testBit_or, Bool.or_eq_true] at hj
      rcases hj with hj | hj
      · exact hacc j hj
      · obtain ⟨e, hde, rfl⟩ := testBit_maskR_imp hd16 hj
        exact mono5_forbid hm hab hbc hd hde e.isLt hv (hp _ hbit)
    · exact hacc j hj

private theorem m4Loop_sound {g : Table} (hm : NoMono5 g) {pos : Nat}
    (hp : ∀ i, pos.testBit i = true → val g i = true)
    {a b c : Nat} (hab : a < b) (hbc : b < c) (hc : c < 16)
    (hv : val g (tri a b c) = true) :
    ∀ k x acc, (k > 0 → x + k ≤ a) → (∀ j, acc.testBit j = true → val g j = false) →
      ∀ j, (m4Loop pos a b k x acc).testBit j = true → val g j = false := by
  intro k; induction k with
  | zero => intro _ _ _ hacc; exact hacc
  | succ k ih =>
    intro x acc hle hacc
    have hxa : x < a := by have := hle (by omega); omega
    apply ih (x + 1) _ (by intro _; have := hle (by omega); omega)
    intro j hj; split at hj
    · rename_i hbit
      rw [Nat.testBit_or, Bool.or_eq_true] at hj
      rcases hj with hj | hj
      · exact hacc j hj
      · obtain ⟨y, hyx, rfl⟩ := testBit_maskL_imp hxa (by omega) hj
        exact mono5_forbid_left hm hyx hxa hab hbc hc (hp _ hbit) hv
    · exact hacc j hj

private theorem m5Loop_sound {g : Table} (hm : NoMono5 g) {pos : Nat}
    (hp : ∀ i, pos.testBit i = true → val g i = true)
    {a b c : Nat} (hab : a < b) (hbc : b < c)
    (hv : val g (tri a b c) = true) :
    ∀ k d acc, c < d → (k > 0 → d + k ≤ 15) → (∀ j, acc.testBit j = true → val g j = false) →
      ∀ j, (m5Loop pos b c k d acc).testBit j = true → val g j = false := by
  intro k; induction k with
  | zero => intro _ _ _ _ hacc; exact hacc
  | succ k ih =>
    intro d acc hd hle hacc
    have hd15 : d < 15 := by have := hle (by omega); omega
    apply ih (d + 1) _ (by omega) (by intro _; have := hle (by omega); omega)
    intro j hj; split at hj
    · rename_i hne
      rw [Nat.testBit_or, Bool.or_eq_true] at hj
      rcases hj with hj | hj
      · exact hacc j hj
      · rw [testBit_pt, decide_eq_true_eq] at hj; subst j
        obtain ⟨idx, hpk, hmk⟩ := exists_bit_of_and_ne_zero (bne_zero_iff hne)
        obtain ⟨e, hde, rfl⟩ := testBit_maskR_imp (by omega) hmk
        exact mono5_forbid_mid hm hab hbc hd hde e.isLt hv (hp _ hpk)
    · exact hacc j hj

private theorem m6Loop_sound {g : Table} (hm : NoMono5 g) {pos : Nat}
    (hp : ∀ i, pos.testBit i = true → val g i = true)
    {a b c : Nat} (hab : a < b) (hbc : b < c) (hc : c < 16)
    (hv : val g (tri a b c) = true) :
    ∀ k x acc, (k > 0 → x + k ≤ a) → (∀ j, acc.testBit j = true → val g j = false) →
      ∀ j, (m6Loop pos a b k x acc).testBit j = true → val g j = false := by
  intro k; induction k with
  | zero => intro _ _ _ hacc; exact hacc
  | succ k ih =>
    intro x acc hle hacc
    have hxa : x < a := by have := hle (by omega); omega
    apply ih (x + 1) _ (by intro _; have := hle (by omega); omega)
    intro j hj; split at hj
    · rename_i hne
      rw [Nat.testBit_or, Bool.or_eq_true] at hj
      rcases hj with hj | hj
      · exact hacc j hj
      · rw [testBit_pt, decide_eq_true_eq] at hj; subst j
        obtain ⟨idx, hpk, hmk⟩ := exists_bit_of_and_ne_zero (bne_zero_iff hne)
        obtain ⟨y, hyx, rfl⟩ := testBit_maskL_imp hxa (by omega) hmk
        exact mono5_forbid_mid hm hyx hxa hab hbc hc (hp _ hpk) hv
    · exact hacc j hj

private theorem mono5Mask_sound {g : Table} (hm : NoMono5 g) {pos : Nat}
    (hp : ∀ i, pos.testBit i = true → val g i = true)
    {a b c : Nat} (hab : a < b) (hbc : b < c) (hc : c < 16)
    (hv : val g (tri a b c) = true) :
    ∀ j, (mono5Mask pos a b c).testBit j = true → val g j = false := by
  unfold mono5Mask; dsimp only
  have h1 : ∀ j, (if (pos &&& maskL a b) != 0 then maskR b c else 0).testBit j = true → val g j = false := by
    intro j hj; split at hj
    · rename_i hne
      obtain ⟨k, hpk, hmk⟩ := exists_bit_of_and_ne_zero (bne_zero_iff hne)
      obtain ⟨x, hxa, rfl⟩ := testBit_maskL_imp hab (by omega) hmk
      obtain ⟨d, hcd, rfl⟩ := testBit_maskR_imp hc hj
      exact mono5_forbid hm hxa hab hbc hcd d.isLt (hp _ hpk) hv
    · simp at hj
  have h2 : ∀ acc, (∀ j, acc.testBit j = true → val g j = false) →
      ∀ j, (if (pos &&& maskR b c) != 0 then acc ||| maskL a b else acc).testBit j = true → val g j = false := by
    intro acc hacc j hj; split at hj
    · rename_i hne
      rw [Nat.testBit_or, Bool.or_eq_true] at hj
      rcases hj with hj | hj
      · exact hacc j hj
      · obtain ⟨k, hpk, hmk⟩ := exists_bit_of_and_ne_zero (bne_zero_iff hne)
        obtain ⟨d, hcd, rfl⟩ := testBit_maskR_imp hc hmk
        obtain ⟨x, hxa, rfl⟩ := testBit_maskL_imp hab (by omega) hj
        exact mono5_forbid_left hm hxa hab hbc hcd d.isLt hv (hp _ hpk)
    · exact hacc j hj
  have h3 : ∀ acc, (∀ j, acc.testBit j = true → val g j = false) →
      ∀ j, (if (pos &&& maskR b c) != 0 then m3Loop pos b c (15 - c) (c + 1) acc else acc).testBit j = true → val g j = false := by
    intro acc hacc j hj; split at hj
    · exact m3Loop_sound hm hp hab hbc hv (15 - c) (c + 1) acc (by omega) (by intro _; omega) hacc j hj
    · exact hacc j hj
  have h4 : ∀ acc, (∀ j, acc.testBit j = true → val g j = false) →
      ∀ j, (if (pos &&& maskL a b) != 0 then m4Loop pos a b a 0 acc else acc).testBit j = true → val g j = false := by
    intro acc hacc j hj; split at hj
    · exact m4Loop_sound hm hp hab hbc hc hv a 0 acc (by intro _; omega) hacc j hj
    · exact hacc j hj
  have h5 : ∀ acc, (∀ j, acc.testBit j = true → val g j = false) →
      ∀ j, (if (pos &&& maskR2Val c) != 0 then m5Loop pos b c (14 - c) (c + 1) acc else acc).testBit j = true → val g j = false := by
    intro acc hacc j hj; split at hj
    · exact m5Loop_sound hm hp hab hbc hv (14 - c) (c + 1) acc (by omega) (by intro _; omega) hacc j hj
    · exact hacc j hj
  have h6 : ∀ acc, (∀ j, acc.testBit j = true → val g j = false) →
      ∀ j, (if (pos &&& maskL2Val a) != 0 then m6Loop pos a b (a - 1) 1 acc else acc).testBit j = true → val g j = false := by
    intro acc hacc j hj; split at hj
    · exact m6Loop_sound hm hp hab hbc hc hv (a - 1) 1 acc (by intro _; omega) hacc j hj
    · exact hacc j hj
  exact h6 _ (h5 _ (h4 _ (h3 _ (h2 _ h1))))

private def addLit (s : Clause) (v : Nat) (sign : Bool) : Option Clause :=
  if v < 560 then
    let b := pt v
    if sign then
      if s.2 &&& b != 0 then none
      else if s.1 &&& b != 0 then some s
      else
        let p' := s.1 ||| b
        let n' := s.2 ||| mono5Mask s.1 (triA v) (triB v) (triC v)
        if p' &&& n' != 0 then none else some (p', n')
    else
      if s.1 &&& b != 0 then none
      else some (s.1, s.2 ||| b)
  else some s

private theorem addLit_sound {g : Table} (hm : NoMono5 g) {s : Clause} {v : Nat} {sign : Bool}
    (hs : Extends (val g) s) (hv : val g v = sign) : OptOk (val g) (addLit s v sign) := by
  unfold addLit; dsimp only
  split
  · rename_i hlt
    cases sign
    · simp only [Bool.false_eq_true, ite_false]
      split
      · rename_i hne
        obtain ⟨k, h1, h2⟩ := exists_bit_of_and_ne_zero (bne_zero_iff hne)
        rw [testBit_pt, decide_eq_true_eq] at h2; subst k
        have := hs.1 v h1; rw [hv] at this; exact Bool.noConfusion this
      · exact extends_or_neg hs hv
    · simp only [ite_true]
      split
      · rename_i hne
        obtain ⟨k, h1, h2⟩ := exists_bit_of_and_ne_zero (bne_zero_iff hne)
        rw [testBit_pt, decide_eq_true_eq] at h2; subst k
        have := hs.2 v h1; rw [hv] at this; exact Bool.noConfusion this
      · split
        · exact hs
        · have hc := triCoord_valid ⟨v, hlt⟩
          have hv' : val g (tri (triA v) (triB v) (triC v)) = true := by rw [hc.2.2.2]; exact hv
          have hs1 := extends_or_pos hs hv
          have hs2 := extends_or_neg_mask hs1 (mono5Mask_sound hm hs.1 hc.1 hc.2.1 hc.2.2.1 hv')
          split
          · rename_i hne; exact extends_disjoint hs2 (bne_zero_iff hne)
          · exact hs2
  · exact hs

open T8 in
private def pktTabPacked : T8 := (l 0xffe1ffc1ffe1ff81ffe1ffc1ffe1ff01f0e0f0c0f0e0f0807060704030201000 0xffffffc3ffffff83ffffffc3ffffff03ffffffc3ffffff83ffffffc3ffff1e02 0xffffffffffffff87ffffffffffffff07ffffffffffffff87ffffffff3c3c1c04 0xffffffffffffff87ffffffffffffff07ffffffffffffff87ffffffffffff1e06 0xffffffffffffffffffffffffffffff0fffffffffffffffff7878787838381808 0xffffffffffffffffffffffffffffff0fffffffffffffffffffffffffffff1e0e 0xffffffffffffffffffffffffffffff0fffffffffffffffffffffffff3c3c1c0c 0xffffffffffffffffffffffffffffff0fffffffffffffffffffffffffffff1e0e)
private def pktTabGet (idx : Nat) : Nat := (pktTabPacked.get 0 (idx >>> 5) >>> ((idx &&& 31) * 8)) &&& 0xFF

private def pktMaskOf (b0 b1 b2 b3 : Bool) : Nat :=
  (if b0 then 1 else 0) ||| (if b1 then 2 else 0) ||| (if b2 then 4 else 0) ||| (if b3 then 8 else 0)

private theorem pktTab_valid :
    ∀ m : Fin 16,
      (m.val = 0 ∨ m.val = 1 ∨ m.val = 3 ∨ m.val = 7 ∨ m.val = 15 ∨ m.val = 14 ∨ m.val = 12 ∨ m.val = 8) →
      ∀ p4 n4 : Fin 16,
        (m.val &&& p4.val = p4.val) → (((15 ^^^ m.val) &&& n4.val) = n4.val) →
        let r := pktTabGet (p4.val * 16 + n4.val)
        r ≠ 255 ∧ (m.val &&& (r &&& 15) = (r &&& 15)) ∧ (((15 ^^^ m.val) &&& (r >>> 4)) = (r >>> 4)) := by
  decide +kernel

private theorem pktTab_monotone :
    ∀ p4 n4 : Fin 16,
      let r := pktTabGet (p4.val * 16 + n4.val)
      r ≠ 255 → ((r &&& 15) &&& p4.val = p4.val) ∧ ((r >>> 4) &&& n4.val = n4.val) ∧ r >>> 4 < 16 := by
  decide +kernel

private theorem packet_mask_allowed {g : Table} (hp : Packet g) {a b c d : P}
    (ab : a < b) (bc : b < c) (cd : c < d) :
    let m := pktMaskOf (g a b c) (g a b d) (g a c d) (g b c d)
    m = 0 ∨ m = 1 ∨ m = 3 ∨ m = 7 ∨ m = 15 ∨ m = 14 ∨ m = 12 ∨ m = 8 := by
  have h := hp a b c d ab bc cd
  cases e0 : g a b c <;> cases e1 : g a b d <;> cases e2 : g a c d <;> cases e3 : g b c d <;> simp_all [pktMaskOf]

private def addBitIf (s : Clause) (mask bit i : Nat) (sign : Bool) : Option Clause :=
  if mask &&& bit != 0 then addLit s i sign else some s

private theorem addBitIf_sound {g : Table} (hm : NoMono5 g) {s : Clause} {mask bit i : Nat} {sign : Bool}
    (hs : Extends (val g) s) (himp : mask &&& bit ≠ 0 → val g i = sign) :
    OptOk (val g) (addBitIf s mask bit i sign) := by
  unfold addBitIf; split
  · rename_i hne; exact addLit_sound hm hs (himp (bne_zero_iff hne))
  · exact hs

private def applyPktQuad (s : Clause) (w : Nat) : Option Clause :=
  let a := (w >>> 12) &&& 15; let b := (w >>> 8) &&& 15
  let c := (w >>> 4) &&& 15; let d := w &&& 15
  if a < b ∧ b < c ∧ c < d then
    let i0 := tri a b c; let i1 := tri a b d; let i2 := tri a c d; let i3 := tri b c d
    let p4 := pktMaskOf (s.1.testBit i0) (s.1.testBit i1) (s.1.testBit i2) (s.1.testBit i3)
    let n4 := pktMaskOf (s.2.testBit i0) (s.2.testBit i1) (s.2.testBit i2) (s.2.testBit i3)
    let r := pktTabGet (p4 * 16 + n4)
    if r == 255 then none
    else
      let np := (r &&& 15) ^^^ p4
      let nn := (r >>> 4) ^^^ n4
      bindOpt (addBitIf s np 1 i0 true) fun s =>
      bindOpt (addBitIf s np 2 i1 true) fun s =>
      bindOpt (addBitIf s np 4 i2 true) fun s =>
      bindOpt (addBitIf s np 8 i3 true) fun s =>
      bindOpt (addBitIf s nn 1 i0 false) fun s =>
      bindOpt (addBitIf s nn 2 i1 false) fun s =>
      bindOpt (addBitIf s nn 4 i2 false) fun s =>
      addBitIf s nn 8 i3 false
  else some s

private theorem pktMask_agree {b0 b1 b2 b3 q0 q1 q2 q3 : Bool}
    (h0 : q0 = true → b0 = true) (h1 : q1 = true → b1 = true)
    (h2 : q2 = true → b2 = true) (h3 : q3 = true → b3 = true) :
    (pktMaskOf b0 b1 b2 b3 &&& pktMaskOf q0 q1 q2 q3) = pktMaskOf q0 q1 q2 q3 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases q0 <;> cases q1 <;> cases q2 <;> cases q3 <;> simp_all [pktMaskOf]

private theorem pktMask_agree_neg {b0 b1 b2 b3 q0 q1 q2 q3 : Bool}
    (h0 : q0 = true → b0 = false) (h1 : q1 = true → b1 = false)
    (h2 : q2 = true → b2 = false) (h3 : q3 = true → b3 = false) :
    ((15 ^^^ pktMaskOf b0 b1 b2 b3) &&& pktMaskOf q0 q1 q2 q3) = pktMaskOf q0 q1 q2 q3 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases q0 <;> cases q1 <;> cases q2 <;> cases q3 <;> simp_all [pktMaskOf]

private theorem pktMask_lt16 (b0 b1 b2 b3 : Bool) : pktMaskOf b0 b1 b2 b3 < 16 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

private theorem mask_bit_imp :
    ∀ m x : Fin 16, m.val &&& x.val = x.val →
      (x.val &&& 1 ≠ 0 → m.val &&& 1 ≠ 0) ∧ (x.val &&& 2 ≠ 0 → m.val &&& 2 ≠ 0) ∧
      (x.val &&& 4 ≠ 0 → m.val &&& 4 ≠ 0) ∧ (x.val &&& 8 ≠ 0 → m.val &&& 8 ≠ 0) := by
  decide +kernel

private theorem pktMask_bits (b0 b1 b2 b3 : Bool) :
    ((pktMaskOf b0 b1 b2 b3 &&& 1 ≠ 0 → b0 = true) ∧ (pktMaskOf b0 b1 b2 b3 &&& 2 ≠ 0 → b1 = true) ∧
     (pktMaskOf b0 b1 b2 b3 &&& 4 ≠ 0 → b2 = true) ∧ (pktMaskOf b0 b1 b2 b3 &&& 8 ≠ 0 → b3 = true)) ∧
    (((15 ^^^ pktMaskOf b0 b1 b2 b3) &&& 1 ≠ 0 → b0 = false) ∧ ((15 ^^^ pktMaskOf b0 b1 b2 b3) &&& 2 ≠ 0 → b1 = false) ∧
     ((15 ^^^ pktMaskOf b0 b1 b2 b3) &&& 4 ≠ 0 → b2 = false) ∧ ((15 ^^^ pktMaskOf b0 b1 b2 b3) &&& 8 ≠ 0 → b3 = false)) := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

private theorem xor_bit_imp {a b bit : Nat} (hsub : a &&& b = b) (h : (a ^^^ b) &&& bit ≠ 0) : a &&& bit ≠ 0 := by
  intro h0
  have hb : b &&& bit = 0 := by
    rw [← hsub, Nat.and_assoc, Nat.and_comm b bit, ← Nat.and_assoc, h0, Nat.zero_and]
  rw [Nat.and_xor_distrib_right, h0, hb] at h; exact h rfl

private theorem applyPktQuad_sound {g : Table} (hp : Packet g) (hm : NoMono5 g)
    {s : Clause} (hs : Extends (val g) s) (w : Nat) : OptOk (val g) (applyPktQuad s w) := by
  unfold applyPktQuad; dsimp only
  split
  · rename_i hord
    let pa : P := ⟨(w >>> 12) &&& 15, and_15_lt _⟩
    let pb : P := ⟨(w >>> 8) &&& 15, and_15_lt _⟩
    let pc : P := ⟨(w >>> 4) &&& 15, and_15_lt _⟩
    let pd : P := ⟨w &&& 15, and_15_lt _⟩
    have ab : pa < pb := hord.1; have bc : pb < pc := hord.2.1; have cd : pc < pd := hord.2.2
    have e0 := val_tri g pa pb pc ab bc
    have e1 := val_tri g pa pb pd ab (bc.trans cd)
    have e2 := val_tri g pa pc pd (ab.trans bc) cd
    have e3 := val_tri g pb pc pd bc cd
    let p4 := pktMaskOf (s.1.testBit (tri pa.val pb.val pc.val)) (s.1.testBit (tri pa.val pb.val pd.val))
        (s.1.testBit (tri pa.val pc.val pd.val)) (s.1.testBit (tri pb.val pc.val pd.val))
    let n4 := pktMaskOf (s.2.testBit (tri pa.val pb.val pc.val)) (s.2.testBit (tri pa.val pb.val pd.val))
        (s.2.testBit (tri pa.val pc.val pd.val)) (s.2.testBit (tri pb.val pc.val pd.val))
    let m := pktMaskOf (g pa pb pc) (g pa pb pd) (g pa pc pd) (g pb pc pd)
    have hmAllow := packet_mask_allowed hp ab bc cd
    have hmp : (m &&& p4) = p4 := pktMask_agree (fun h => e0 ▸ hs.1 _ h) (fun h => e1 ▸ hs.1 _ h) (fun h => e2 ▸ hs.1 _ h) (fun h => e3 ▸ hs.1 _ h)
    have hmn : ((15 ^^^ m) &&& n4) = n4 := pktMask_agree_neg (fun h => e0 ▸ hs.2 _ h) (fun h => e1 ▸ hs.2 _ h) (fun h => e2 ▸ hs.2 _ h) (fun h => e3 ▸ hs.2 _ h)
    have htv := pktTab_valid ⟨m, pktMask_lt16 _ _ _ _⟩ hmAllow ⟨p4, pktMask_lt16 _ _ _ _⟩ ⟨n4, pktMask_lt16 _ _ _ _⟩ hmp hmn
    have htm := pktTab_monotone ⟨p4, pktMask_lt16 _ _ _ _⟩ ⟨n4, pktMask_lt16 _ _ _ _⟩ htv.1
    have hpb := (pktMask_bits (g pa pb pc) (g pa pb pd) (g pa pc pd) (g pb pc pd)).1
    have hnb := (pktMask_bits (g pa pb pc) (g pa pb pd) (g pa pc pd) (g pb pc pd)).2
    have hmp2 := mask_bit_imp ⟨m, pktMask_lt16 _ _ _ _⟩ ⟨pktTabGet (p4 * 16 + n4) &&& 15, and_15_lt _⟩ htv.2.1
    have hmn16 : 15 ^^^ m < 16 := Nat.xor_lt_two_pow (n := 4) (by decide) (pktMask_lt16 _ _ _ _)
    have hmn2 := mask_bit_imp ⟨15 ^^^ m, hmn16⟩ ⟨pktTabGet (p4 * 16 + n4) >>> 4, htm.2.2⟩ htv.2.2
    split
    · rename_i h255; exact htv.1 (beq_iff_eq.mp h255)
    · refine bindOpt_sound (addBitIf_sound hm hs fun h => e0.trans (hpb.1 (hmp2.1 (xor_bit_imp htm.1 h)))) fun s hs => ?_
      refine bindOpt_sound (addBitIf_sound hm hs fun h => e1.trans (hpb.2.1 (hmp2.2.1 (xor_bit_imp htm.1 h)))) fun s hs => ?_
      refine bindOpt_sound (addBitIf_sound hm hs fun h => e2.trans (hpb.2.2.1 (hmp2.2.2.1 (xor_bit_imp htm.1 h)))) fun s hs => ?_
      refine bindOpt_sound (addBitIf_sound hm hs fun h => e3.trans (hpb.2.2.2 (hmp2.2.2.2 (xor_bit_imp htm.1 h)))) fun s hs => ?_
      refine bindOpt_sound (addBitIf_sound hm hs fun h => e0.trans (hnb.1 (hmn2.1 (xor_bit_imp htm.2.1 h)))) fun s hs => ?_
      refine bindOpt_sound (addBitIf_sound hm hs fun h => e1.trans (hnb.2.1 (hmn2.2.1 (xor_bit_imp htm.2.1 h)))) fun s hs => ?_
      refine bindOpt_sound (addBitIf_sound hm hs fun h => e2.trans (hnb.2.2.1 (hmn2.2.2.1 (xor_bit_imp htm.2.1 h)))) fun s hs => ?_
      exact addBitIf_sound hm hs fun h => e3.trans (hnb.2.2.2 (hmn2.2.2.2 (xor_bit_imp htm.2.1 h)))
  · exact hs

private def applyClause (s c : Clause) : Option (Option Clause) :=
  let r := rem c s
  if r.1 == 0 && r.2 == 0 then some none
  else if r.2 == 0 then
    let i := bitIndex10 r.1
    if r.1 == pt i then some (addLit s i true) else none
  else if r.1 == 0 then
    let i := bitIndex10 r.2
    if r.2 == pt i then some (addLit s i false) else none
  else none

private theorem applyClause_sound {g : Table} (hm : NoMono5 g) {s c : Clause}
    (hs : Extends (val g) s) (hc : Holds (val g) c) : AppOk (val g) (applyClause s c) := by
  have hr := rem_sound hc hs
  unfold applyClause; dsimp only
  generalize hrem : rem c s = r at hr ⊢
  rcases r with ⟨p', n'⟩; dsimp only
  split
  · rename_i h0
    simp only [Bool.and_eq_true, beq_iff_eq] at h0
    rw [h0.1, h0.2] at hr; exact not_holds_empty _ hr
  · split
    · rename_i hn0; have hn0' : n' = 0 := beq_iff_eq.mp hn0
      split
      · rename_i hp; have hp' : p' = pt (bitIndex10 p') := beq_iff_eq.mp hp
        rw [hp', hn0'] at hr
        have ha := addLit_sound hm hs (pos_unit hr)
        cases hadd : addLit s (bitIndex10 p') true <;> rw [hadd] at ha <;> exact ha
      · trivial
    · split
      · rename_i hp0; have hp0' : p' = 0 := beq_iff_eq.mp hp0
        split
        · rename_i hn; have hn' : n' = pt (bitIndex10 n') := beq_iff_eq.mp hn
          rw [hp0', hn'] at hr
          have ha := addLit_sound hm hs (neg_unit hr)
          cases hadd : addLit s (bitIndex10 n') false <;> rw [hadd] at ha <;> exact ha
        · trivial
      · trivial

open T8 in
private def origPacked : T8 := (n
(n (l 0x81d4492075123861c9169fcbde0048e74379cde57225ac059def85cc91401239e9fe6b780123579f722ac09cdef0d677be5c978a0048d64359cde67f36fa8f9ade4a0dd14039def9f662f19fcebda3a6b368e9abd0167378039cde0048de54c796b571e5ad4c596b 0x82a4de15c798b01e737829cdef0e737bd5c798a00677bc579def0048e26072135006737a07312545cd49118572401e77bc0125794a15cd0029cde81cc5168f9cde4e9e11a7e98bd04e737801237c9fa6b354c896b571e5a94c576b81c48d67e9abd0de77bd4a5978 0x821c48d2a394657625ad5d796a97de77a7ec8ad4e9611917253405677be3c978a460dc90239def0967378029def8a4d15e3c946b575e5ae3a9478535e5ac579cde04e77bc0123ef97a5e3459cdef9765e325d978a08e73780129de9725e2d2a3846531e1ac159cde 0x49e7001239c0de337807cdef1e737bc01237e0048f3a7f9cde57631ac01237d4148c5012379d0048e7c01258945c8d14013def0df37be3c7589535e1ae0a91234a8e5e14c586b008f37a3a957800f37bc0129cd4e9651801235c41cd44801245941c8c513c784b 0x41cd4523c978b8f1d5a63c946a575f1ae7e98cd825448e5f9ade8f2562801245741c4c9219324509e73792a7856008f7be3e978d4a9e11a3d978c0048dfc57cdef0048d795c786b531e62d1837250048f794a785601737bc01235f4615c8e5e9acd53165aa2a9346 0x531e5a80123cf97722ae0a91370d1e7365fe9cd82a55e20a9157004de720a91274ede5293a597856de5aa3c948a15e2f3401245c53565ac13cdef8a4d1625e79cd5b632ad5d798a0d737bc0124795316628123cde048de7218723509677bc19cdef979e27401279d 0x48e7bd1827451e337be5f7cde5355dad085712824c49001248900de7367ec9bd04915fc125def865491d3c594b4f1e52e1a957897b1e363ed79c0048f34349cde15e337801245f97b26f65d978b8aa4de21a9378048de7e19325704915e412579c004b7be5e789c 0x4f3bc12457c4b1e12e1a923597f6738129def4a960d92a58468ffa734279def4a8e51d4c5a6b81cc9165ec8ad824c4950735240d5e77a3c957a575e5b20931279fa62b4349def4e9651d4d7a6c97f27794d598a53625ae4c578a048df3412357f82448d5051324) (l 0x975e272087245420d4525ed78c575e1ad5c7a6b8f251ea0531248254491183524015e73617523404916701235798aa4d627d98ac04973790712458f65e2a5f789c97de2765d98ab97b5e725dc78a0048d765d78bc9771e2d4c598b0055e7001259e41c548d3d784b 0x922712c456b97a62f63d957c57229ae5d98bc8f1522508351241cd04a5ed78b015e7780135790056778012cde41c944c1237de4f2252d08132486a48dd2a783604a737a5f789e821c4954d586b0d5e7be2c3457825c48e0871455be73796e9cbd57671ae3d7589 0x4d6254c798a82484d62a9357468a519082314825449d1827344a964d13c5a4b048df393c584b004f3780139ef048de7a1a92454ede9181239de09737bc179def049e778578ade004a7bc015def53565a94b596a531e56c0123df975daf14d5a6c4f5f1695d7c89 0x8f967354d598b0049e793c496b86548d11a782400737bc1237ef048e2720912374f2292e19324705e737a2c978b82a449401259d4b1e5ad6e8cad8b0d1e40125cd824c51d2a38454e9e1593c596a53629b002479c1e2af795d7c8b0d1e77801457900d73792c398a 0x8a54d1d2a5834048d7bc12359e864c96023479d4a9e0d18fdeab08d5e712a59464a964da1a927886a495e2c958a460dd140139de008e7360951280d5f3793c795a53671ae3d958a8f651ae3c956a8f255e13d596a8fa55f54d798b00915e65e7acd575e62d3c594a 0x56e25a94d5c8a8b0d1652a39458f71e2a2c3489575f2ae5e7abd57225a94b796a8f655a802458900922754c7a6b8f655e83478ac004de755b798a00de77a0a9358055e7352a497815eb3793a57464e9652001245d53165ec01579d0049e7e09213700497392a5948 0x8f151e64f59de53565e80359de535f22e4d578a57632ae07513408f37bc01259f04916781235ce4f6252d2d784b04de7793b7846048df3c1237df82a45e0123def048e7362c758905737bc27cdef97e73796d9cab08d1e722a934786a49621a9246004967002cdef 0x8f255ae3c546b048d7361c237986a491d07152408d1f7a2a935600495f52a3958420dc514d796a535e9ad5d7c8a535f1ae3dc46b57a26f67d98ab00915f12c397a8f15e2857abde8f715e609324797e6378037cde420dc4a0931574b11dae3d946a575e6325e98cd) (l 0x579f234378ade53631ad4c587b82a49223d579c8f2562d5d7a6c8f1d2257ecd8a4611c955d8a6c8f651ea4e59cd15eb7bc035def00d5e724d58bc00491f001579e81c85162d978c008e77812459f4f11dac015cde04d737813589c0491e7017cdef9ff27793b894a 0x575f1a93c796b9ff67391a3925575e9ad07134586548de7f98de005f7be2dc78b09e33794d5c6b04973bc12589c08de77907123404967be2a9578049e77e2c957a864915d2a37468fa6b363ec78d4a4d51c378bcd00515f22c5489824c5154d596c4a9e1154d5cab 0x82a49153d5c8a0d5e7364d98bc00de2b17ecd8b4b4e62a3f59de0de2f7a3c948b0d1f37801245e420d04a5d97ab8f551e55d9cab821c49001257f4b165aa0a92788ba5e342379ef00497bc23589c08d73782379cd04917361972459ffa73412357e4f6292c12359c 0x97de33a1952488b255a92a5978824495d2c793b979e3341279cd81c49140179de86a4d5e0971254b0e5a92a39568fb5e2e2c54798b0d5e63dc78b0d5e738379cef8fb56723f79de575e6f22d34794f1e5aa3d578a4f1e56d5e8cad979e2b54c895b57625b0035cef 0x4d7be0a9357015f37a0a91244615cd22c938a00977bd2c486b82a48dc12457e04915f4123cef8b24de93d584b0deb37a3d956b04916753d796b468e55e0a91354f1e92e1a935857a35ac135def4ed691a1a9238048d62412359f579f67012479d095e7362c9578 0x8b25e2a2c948a8ff277a3ec9bd41c94523f9ade5b5f2ae3e79cd0de2b355e9cab8b4d22a3fd9de82a4514014589536256c03589c8fa56354d587b15e2b360952484f1662908572482a491a3c947881cc4910847124b125ad5d7a8b535e62a3d948a53165e92c498a 0x579e6f52d596b6bf3af67fcbde048d73e0c123787248dc3469de4b5e9b01379cd008f37c3469cd048d5f51a3825048d7792c894b82544dc1235df468e49e19723582a44e20914574b1e1ae5ed8ab049f37a19235746964902579de6bf36f92a39571e2b7bd2d796b 0x979da74378cdf531e16d4b896a8f656310837244f1662e3e579d97f9e750a392497a5eb4357ade82a491d2d456b00de2b401379e535f2295d8a6b57a76ae3d948b8f152292d498a4695c9001579f82a4d1a297358420944c0127cd82a495d4e89bd4696090123479) (l 0x4b1e0ed2d783b4b160ec12589d8aa51e22e958d8f9e274579cef52d5daa2c35894b1652c012cef8f662ae2d378a0051678378cef8fb22b63dc79b0deaf7a2d379c8f65e2e2d3489824c5212b3a45825451c01459d0d6b7bd085714535e1b12935488f5d6723e759d 0x97e5f39081523049177d3c794a0491e7a7e98ac9ff237a1c327982a48d53d8a4c8f151a58ecdab8f1d5ac12357c975dab17ecd9b4b1e5aa1d3279055e2b401379f8b655e908234542049161a9356048d6742379cf009737a2c936a9765eb12a573600573be2c5349 0xd1e7395c7a8b0d1e2b4347ade9fb62ae5f7ade0051e7001479da3e6afa4e579d00d67bd4d59ab00d67340578ad8254d1d5e9cad01e337d5d9c6a468dc900578ac8b1ce252a5947009f7bd1825348b1cd2402379c8748de423579d004977c2347cd4b57128235def 0x575eaf22d3459004d67002579c008d5e53d7c5600de37a3e75898f5d6323e75ad00915fa7f98cd055e7783589cd52de95802457d015e7390a3724824c9200359df15e2f78245cde00916700249de825491c02479d01e33783578ac00492764d56bc979daf54c795a 0x4ade118017cde8724a2812579e4b628ed2b5836049f3be0a9258005e73423479e579e6341279ef095eb792d596a095e73e2d957c8ff673a3ed78c004e2752a3856864d15c027cde8fb1e763f9cde42964de3dc8ab8b0d16038abde0d5e73c01459c0d6b37a3d789c 0x4d677a4d579c469651d4d597c048d224579bde97b1e74137cef4ede56878acde870c95d3b594a4ede5195e8c6b9ff63393b796a56de1a8135cef4f5e9b20951384b1612c12389d0495e7412579f87549e62d978b8b651e8578cef41c94d12a57468b251ad2b7836 0x575ea323d74894a9215a09312857631ec09bdef0055f354c578b00567be2c75694f5e1311a29570049f7d3d4a6c8b1cd211a293708d5e7e09235708d67be2e54ad8a54d222c93474689cd92c594a08d62751a274663f36ac1245ce871c9141245cf535f2ae5f97de 0xd673bd4d5a8b428e55c078ade4ede5595d786a8f5d6b13d795b975e2b002457f82a456003589e162af78057cef8f7162a0c357900d737e4d978c00916754c7a8b8f6562c0249cd00492703578ad9365e2a3e54798f71228479cde579f62c3479cf814449001247f) (l 0x495f781259de86a49200259de535e5b11a384683244952d398b8b6562e2d958c4b4e5695d79ab8f662f21d34798b4d5f12c794b464d49d2a37458b251ea3e98cd4b0e1ea3f579e53569ee4d578c535f1aa8f9bde4f5f2294c5a8b4209452093257825c4a22a3457 0x825c4d401359d04de2b413589d4ed61193b7a5686a48d93d796a468e09a19345882448e219523808de3362d956a8b14d1e5f78cd865c9622c956b049f7be2d547987095e53c786b005f3bd2b784a9771aad2a483687249202579ce41c54d108253487149e4015cdf 0x872491c12479f4f5712a4f579c4215c8d4e7d8b4ad15a813489d04916261953484f5652d4d59bc4b0e5ad2d794b4ee291834abde04df378237cde9ffa334358cde05e337a7f98ce8fa62f413579c004e2721c3245870d5e53d7c468725e2a4e57ad4f569323c7469 0x4b571aa2c735808d63342589cd824915e1d23898b8de353c486b831c4961923478b1d2263fe7cd870915d192347091e73402379d08de77c278acd82484e23fe59d004973e2c937808d227423589f8248d615e7cad004df3c1247bc97f9f341579ce97f1f7a1c5247 0x420d4925fd79c8f95eb401247e0d2b7bc0245cd00d5e7a3f547900d5e74037cef8324de00379ce00de7bd2c498b97a6af40379df00491f43479ef8f651f15d89ab00df37e0a9147824d15d0845128fd627003479c82a4d215e9cbd00d27362c746909633793d476b 0x41c90564d76bc8fb51ad0824150d62b363e97ad814448d2c39478f55e324c978b53569ad5e79ad4f5e56a0c978a009163209714557626f00137ef0d1af354d896a015e73c0579ef418d4913d597a8314de54c8a6b53169ec02459e0d5e3354d7a8c5315e2a3d58ac 0x4b628f22e3457831c48d5e7d8c4b4f1692c395a830c49d2d7c6a8b4d6712c384b4b0e52e3ec58d0d6af7a3e97cd091e77a3f97ce9fa62f14b786a832448e0932588fa56b64c578b820c5155e89ad0d66f7a3e589c8f1d6294d5c8b4f1e62a3ec57d0deb7be2d358a 0x418548d2c785b41c8d163d97ac08d62b4578cdf469e0962d537997f67791a582604b37bc278bcd04967351a78264b1a8ee4d58ab8648d621c927a4a91cd94c586a87249e02579ef8b2562e5e98ad4b164ed1a592742054d1081234092737a2c578a82449612d583b) (l 0x870d1e63dc4898724e2a1c93788f715ac1237bc87248d55d8c6a87255e15c786a004e7341359ef4b569b21c32585be76fa7fc8bd8f716256e9dab57a75ad2d8a4c874ca25081524468e4a12b7a56468e4927fd9de57a35b15d896a4f1a92d2c8a4b04d627d1a4826 0x93d5e7a5e97cd97a5ef65d78ab055e73e4f5cde04917794e7d8c535eaf24f579d93d6b7a18723446964d14d597b865c92012489d97f1e793d786b8f1d1ac01389e870c9652d576b0d627396e9bad5b9f2b52d594b0de6f7a1c3289048e2b13d5a4b04de37a1c5379 0x83084dc0279de824855d2c794a08d5f7823579e08de738278ade468a51e2d958a45c8cd20a91464608d1402379f8bb5e322d938a8bb5e2c025cef8b8deb62e358d8b8d67423489c08deb7a2c537908d73be2c9358004977a2d937a468dd194e8cad539f2b52a5734 0xd233792a34784b4e1e95e8d7b0d1f37e7f9abe0d1f7bd3d594a8f5522803579f935627209534800d1e7403489c00491620a913400567352b79468b1d5ae1c23890915fbc27acde82484952a59374a9e0d53c564b08d1ef00127ef4ade8d1085713428a55e2d9347 0x91eb4079bde57631a54b795600de3340247cd004df7a5d769c055eb7a0c557900d62752c378a52de6294d578b004d77c245def4f566293d598b4f15d2e5fc8de015e77e4d58ac4291c492c496a0d2273a3dc47900e73bc348acd935e2712d496a0d1e3352d498b 0x8b0d2295e8abd8fa6af63e978a8f9eaf63f98de09162752d397a8f552710a37148f95e350a37128a8d1612c3579830c51e3f789c00515f8357cef52d662a3fc7de831cd662c358a4b0e62d2d3a8b4b4de2a3f97de0d5e77d4d576c8f711a80137cd0091eb00359ce 0x575e1b001257800495f001289c4b4f228357cdf0d6273e3f789d4b1662a1d958b4b4e5a8378def8b0d5a60c31254b566292d395b4b5e5694c6a5b8b4de321d34598b4d6261d348953965f62c378a4b4e5ac038cde575ee2a2c94578fa51f52b3978830c9e5082714 0x8754a241257cd8764a2a2d946a8b552294d5c6a15e37bd4d586a87649e81258cd8b55e321c92584b168ee1c925a04962781258de535e1a94c587a095e2b12c7a3b9325e2a1c52894b624ee1c72895355da90712240496b792d783c46964a14d586c8ff9e762e35ad) (l 0x4ed5d181359df4f5593013569ca3f6afa5f79ce05e73be3dc5695bf36fa3d75695ba72ad3c596b04d5e768f9ace008d67c01359f4b15dae0913574f569ad4d795a42864de1d923746ce0953d7a46162b7be0931584695c991635248764de8123cdf4ace15a1d7289 0x4de7bc1378ac4b561ad4c59784b161ac179bde095f37a7fc8be5762daa7ec8bd9fb67361973584b625294d785b4b6252d2d584b57a31b52d5a4b4b6292d2d785b4b5e92d6f7cde870c91c3489cf53572260c9137871c8d41579df4f5e530578bce8f651b001359e 0x877091c157cde87249154d79ab00562721c54798f952b54e7c8b97f5f381247cd4f56a2d5fbe8a9765ef11b572482545223d948c8f552321a9234871492118472304d1e761953474f125ed2d4a6c535e6f11b782457e72fa5ed9cd4f55d2e3d58ab97f9eb56e7cbd 0x8b8de7402359c08d67793d496b4f529ac2578de8b14e292d7c4a831449e2c53488b54e29192345008d6252b583482a449a2d97ac97f1ef94e7b8d97b1e6d4d7b8a97f1ef65dc79b57f3af64e579c055f3bd3c498b4b569ad2d486b539f2340137ce97a5e2a095237 0x429651e2d947c824851c479def468a4e22d73894188c522d936a8bb5e70257cdf09eb7bc0127cf09e73bc0259ef0095e7c02579d8a5cd2002379e87091e62ec78d08e2b362dc38a8308de62c33794f6312e0c912782a48e12d7a564204d142579df8f71eac239cef 0x82544d0013479004d27023569c4ede12a2c54698b715a53d894a08d5f3d2b795600a737e2e75ad8b14e267ec8ab08e2b3827abde4b169ad2c3a6b09627bd1a274509e33bc0127ce4ad65294e89ad09e2f793d486b091f37a2e947d091eb7a2c947846494d1192537 0x576b1ac3478de00e737c348bde93de2715eac8d830c49034cdef935da710a39474a9255c037def824c49a09712441d144a0934584b11e295e7d6b93d62712c497a4b516292d497a9355eae0c957842964d0037ade82a4d1c0358ad00d22b54d9cab4695cd0013489 0x9765e720c71458aa51614b586a01e33bd2c3749825c9163f759c015e378358ace8f962b12c39484f165e10a571253569f23e57cd4b0d6290a59248324d5e0c5247830c91c0249ce0091e794d7a8b4295c900124ac4b1256e3d547c5355e2a3dc49b4b529e001249f) (l 0x9355e2e5ec78a4b0e9e22a34784a4d5192b3a784b0d5240145ce8f1d5e50a27148b8e7363e978c57e72f4079cdf0048d6001457f8f7162e5e78bd532296c01457d00516302459cd579f6ad2d394a4b4e52d4d5abc8fb55f12a39484ace9193b598a4695c8c0245ac 0x4b5e5591a384552de1591a28468fb62ad2d598b468e5151a39784b4e9592d7c5a870d15e3fc59e004d7780123ac8b251615e9d8b4b0dd2d2d397897b22f54b587a0d62f7879bdef8f9e2723f79cd8b25168348ace4b0ea2c059cef4b4f1e90635144b4e9e12a3578 0x4ae28d92b5a36005e7bd2d583c4b561321a93478ff9e711a3948418d4492d586a8b4d6323d957805277bd8fceab8bb56320c51238fd73792d5c8a8f155e55d9c8a4b4f2263f7cde4b0de263fc7bd4f5e62e0a9128976a2f21d54798b6515e2d35794b5e5a92d7c56 0x575e6b12c8a3b53975ac01589d87649e029bdef049737e2d578a418489012589f5ba32f55e7c898b1d1ae1a92564b5e12a1922584b55cec12489e4b5e8ec1278de9395e3509124587149262c546b4b570ee1c528a97b27341578ac049e73a5f79cd41448912b5a46 0x4f565ad3d7a6b4205095081325048e2b62c946a8244d612c564b41c50961d956a4f561a91a37268764da90613244b1e92d2c7a5b4a8dd581278cd8f65ef13d5a7b864c9226f7cde08d1a722dc58a4ad60e8127cdf4ade0e92c893b0962b341259df0495ef60c9278 0x4d7340237cd04d737c013cdf0d227352c596b1e2afbd5e9c6b004d5f40458bc8f5d5b16f9cbe048def4178cdf048d6315e8b6a8f5d1a61d72590d6277d3c896b469e0d801357f04de77e1d53798f552262d956b4f1e96c17adef048deb52c4a6b005e2b61d938a 0x4f5e51a1dc379535f2260c1379870cde41379cf830c5e50817248724d620c913804916f16e8dab57a35a95d7b6a5be6f793d795687148dd3d7c6a87709613d5c6a05e2b7801357e4b569315e896d0d227781245ef04deb78378bce579e5b53d594c57de6b52d784c 0x97a5e315d9b6a0566f7a1c938b04de7392b7856870d1652d895b531e96d1a47268f5d5ae6e7abd4f1691a7e98ab57a2db41258bc092af796f9ebd5bf3af56f9cbd0d5a738237cef05e33be3e758d57626b12c5a4b8724da93d8a5b870ca292d8a5b0d5e3780235cf))
(n (l 0x4f525f14e8d7c97e63393d496a048d2f13d498b4695cda3e749d53625b15fceab46de4913d794b8765e293d7a5b004e7395f9dbe04916321c7248875cd255fcdbe0491a700135ce8fb22f61c538a4b0d5ae3d546b8f151aa1c956a055e3781247de4f1e9ad3c5a6b 0x53626ad1a7834831c8d63dc4ab83245e13c785a53571ee5c778a4f5f12a0c52374f5e52858cdef46960d20c91584f5322a1c52348fa52354b5a788f952764f57cd055f37d3b5a48428655e1d9247056b7bd1b582487549250814234f5e6290714238fb52321d3245 0x8f255ee4f57ce04d22724e57cd939627048abde9395af55fcd8b464d4a12c896b4f125a93c498a04d1e715eacbd8724d6d3c785b539e6f55fcdab57f7aac569cde055e7be1c978b04922714e7abd97e5eb94e59bd4b525ad2d476b46d64920c1235870c8d61dc58a 0x82548e0259cef468a0da2d546a8b562ac2359cf4f129ae2a93484ad64d12b5a344b5e52a2d95ac46894d11a583608d1ef402589c8b54d242378ad8f65eae09215883249602346bc52d65ea5ec7bd57a6eb61c75891e2f7bc0137bc57df3794e79ad539f6295ecd9b 0x8a5d1602489cd08d5f352d7a4687495e6072134009e2f52c7a384f561302378de8b70de50a293787491e62ed39c83248dc0278ac8b71e2a2d945808e277d3c8a5b824849e1d238a8648d1802389c8ba5eb53d7a4b08d673423589e8b952742346bd009737d2d594a 0x4b532260c5124420904d3d896b8b551f22d758c825c49a1d93584f1a52c569def8b54e262d9378418944e2c934b095e3350723158b9d2b4235ade08d22b12b79348708d1e0c2135095f7be2d948c08d1e7e2c934a09277bc278cdf8248d1e5e979d0095e7a3e78cd 0x8ff1ef82347ce468a4d0278bce09e2b3a2c938b00495fa2e3579008e7bd2c598b468dd14346bde8b8d6b10a2713428d448027cef8fde338023cef8ff1e792b395a53a72b42479ef81484902358de091e73a2c93488ba52353d486c4691cd907241383151e42479cf 0x4ad6518279bde4ade5aa2b7389095a7782569ce53159aa2dc5894f5a92d4d785a535a96d4b6a56a3e6af42358cf8a9cd622dc34b08d5ab12a5938092b37a2e759d8b1cd662e758d4b1e9ac2589ce4ade91a7edabd4ade8d53d5b4c8f655b13d586c4f5ad30257cef) (l 0xa2af00279bc009e27c02789e009e27402789c0095e24024789009159c0237890066af0017abc005e27c01789e005e27401789c0055e24014789004de24013467004d17401345c004d1640134570049e240124670048d9c012345095a7352d59464ed612a2dc389 0x1e27340789bc0166af0058abc015eaf00579bc015e27c05789e015e27405789c00e6f34039abc00e2af0037abc00de6f003789f00de27803789d00de27003578900d1e240345cf00d17380345cd00d167803459d00d167003458900d15f003457900d159c029abc 0x4a6af01289bc049e27c12789e049e27412789c0495e24124abc0491e2412468d04919f412467c048de24123467048d17c12345e048d17412345c048d164123458048d15c09adef026b37809abef026af7809abcd01e2af00789ef01e277c0789de01e273c0789ce 0x5e277c1789de05e273c1789ce05e27341789bc0566af0158abc055e6f015789f055e27815789d055e270139abc04deaf01379bc04de27c13789e04de27413789c04d5e2413478904d17381345cd04d167c13459e04d167413459c04d162413457d04d15f0134579 0x8de27823789d08de2702368bc08d5e24234abc08d1e2423468c08d17bc2345df08d17782345cf08d17382345cd08d167c23459e08d167423459c08d163023458908d15fc23457e08d15f423457c08d15e4234567066b7bc19acde066af7819abcd05e2af01789ef 0x9e277c2789de09e273c2789ce09e27342789bc09aaf34258abc09626f0257abc095e6f025789f095e27825789d095e270256abc095a6f024abcd0922af02489bc091e6f024789f091e27824789d091e270246abc091a2f0239abc08e2af0237abc08de6f023789f 0xd1627c34589e0d1627434589c0d15fbc3457df0d15f783457cf0d15f383457cd0d15ef03457ad0d15eb034579f0d15e7834579d0d15e703457890d15af43456bc0d15ab034569c0d15a3434568c0d159f029adef0a6b37829abde0a6af3427abcd09e2af02789ef 0xd1e6f034789f0d1e27834789d0d1e270346abc0d1a6f03468de0d1a3343468bc0d19ef0345def0d173bc345cdf0d17378345bde0d16f34345ade0d16b34345abc0d167bc3459df0d167783459cf0d167383459cd0d166f03458de0d163343458bc0d162b43458ac) (l 0xe6b7bc39acde0e6af7839abcd0e2af3437abce0deaf34378abc0de27bc3789df0de27783789cf0de27383789cd0de26f035abcd0d66af0358abc0d626f0357abc0d5e6f035789f0d5e27835789d0d5e270356abc0d5a6f034abcd0d26af0348abc0d226f0347abc 0x1e2af34789def1e273bc789cdf1e27378789bde1e26f3459adef166b37859abde166af3458abce162af3457abce15eaf34578abc15e27bc5789df15e27785789cf15e27385789cd15e26f056abcd126af7849abcd122af34478abc11e27784789ce11e27344789bc 0x4204d19081256420491908123681d4d1a07524681d451a07512681cd15a07324681cc51a07312681c851a07134581c491907352641c951907234641c551907153641c4d5907134641c495907124641c48da05213481448d105123426b37bc9abdef26af3bc9abcde 0x429e4510a7912825cd1609557882551e209537882545e2093578824d1e209327882495e20923788248d160915788244de209134582449e2091178424d1e2087346821cd16087246821c51a087126420d099082746420915908243642090590823464205d19081456 0x85cd15a17325685cc91a17245685c8d1a17234545d149917354645cd49917342645c951917253645c915917243645c8d5917234685488d20c79ab831de260c59ab830e6ad0b569a42d1a690b459a42cd2690b269a42c96690b249a42c5a6a0a9345429e4d50a7924 0x8648de219234586489e2187456861cd16187246861c8da185236860c95a1832464615d191857364615c991847564611cd91847264611499183746460dc99183546460d4991834264609d591827464609cd918254646094d918245646090d918234685d491a175236 0x4a11cd92837564a0dd1928354689d4d1a27345689ccd192735468771e261c93ab871cd161c5789870de261c24688708d161a9345469e4d91a7934469e4a11a7926469e4951a7924469e48e19734586555e21954788654de2195278864d5e2193478864c9e2192578 0x4b1e6ad2c59ab4b126ad2c39ab8aa4d152a89464a9e5612a79564a9e5212a79464a9e5152a79384a9e4d92a79354a9e4d22973458a555e22954788a54de22935788a4d1e12945784a4d5e12934788a1d15a2873568a1cd1a2873458a14d192857464a15cd9284756) (l 0x8dd515a2e37898b71e262dc4688b55e262d39ab8b4de262c97ab8b256ae2c94ab8b24d162c79ab8b1de262c74ab8b1d1a22c73ab8b1cda22c73458b166ae2c58ab8b15eae2c57898b152ae2c54688b14eae2c53688b0e2ae2c37ab8b0de262c36ab8b0d2ae2c3468 0x8f15e263c569b8f152ae3c54684f1e6ad3c59ab8ee515a3b74684ee29153b7a454ede5163a94588ea515e3a94568ea115a3a74564ea25193a89454e9e5613a79564e9e5213a79464e9e5153a78458e5d1623974578e555e23954788e1d15a3844564e15d19385745 0x8f5eaf23d745c8f5d1663d74588f566ae3d57894f5f1153d7b458f262ae3c97ab8f25e263c95ab8f252ae3c945b8f2516a3c94588f2515e3c94568f1e26e3c77898f1d6ae3c759b8f1d2ae3c74688f1d16e3c74598f1d1623c74578f166ae3c58ab8f1626e3c57ab 0x52a25594a7958529e55a3fc9ae8fe5e263f59ab8fd5e263ed9ab8fb51723ed45b8fb1e263ec45d8fb11663e97898fa51763e945c8f9d1723e57894fb35163dc9ab8f71e263dc45b8f711663dc4588f7115e3d9abc8f65e263d945c8f6516e3d945a8f651623d9457 0x571e2ae4f59ab93d5e264e57899366af24d7abc935e6ae4d5abc93566ae4d5789535eda24c98ab9325eae4c79ab931e2ae4c789b931daae4c59ab93162ae4c589b9315eae4c579b9315e264c56ab9315a6e4c568b53226ad4c79ab531e2ad4c59ab53162ad4c57ab 0x5b2262d6c79ab5b1e66d6c78ab97f66ae5fc78997e5e265ed9ab97b5e265ec78997a5e265dc9ab9771e265d9abc9765e265d968b975eaf25c98ab9725eae5c97899725aae5c87ab9721aae5c79ab971e2ae5c789b971de265c76ab971da6d5c89ab571e6ad5c7968 0x9ffa2727fd89c9ff227a7fc89d9ff22727fc89b9fb6af27ed89c9fb22767ec89c9fb226e7e9abc9f722727dc89b9f66af27c98ab5be27796f79de5ba27356e89bd5ba26b56e79cd5b9e6f66d7abc5b62af16d89bc5b626b16d89ab5b626716d79bc5b226ad6c899b 0xd17780345bc8324d28034abc97a5b34049abc53e72f40134bc53966ac01349d6bf7af29feacda7faaf69feabca7f6b3a9fdabea7f6af29fcadea7f2afa9fcabd67f7aad9fceab67f36ad9fbead67ef6ba9edabda7b6af29ecabd67b36ae8e9abca366af27fe89d) (l 0xd22b792c495882a515d2c495a0d1eb3a0a91484b5315e3c44790d1e77d2a4958420d49801479f4b121e92c4a78004927834acde00e37bc04589f01162752b4a784715dad2d478a97a5eb23d94ac01177bd0a573400d167c058acd8214d1a085124015eb7803489d 0xd166ad073426424d4980148ad8e5115e175245825455d4e5d8b8325e2d2b4a5853de6ad2d49784ad25e23ec49d8f151652d487a0d237bd2c457901173792c458a8254d5e4e789c0d1f3bd5d7968464d15d2b487a0d1e2f00379cf00492292d4c8a830d1e63c448a 0x464915d3c594800d627e0c9358428d4920c924853631ec02489e8fb1675283447015e33402489f45c908d5ecd8a4ad69e0025ade0d5e2f0059cdf009167c057cdf97f1e6c0245cf00926f27fcade832491c0247cf9fb2af63e957c0091e7c01248c4ad25ea3d95ab 0x166f7a093246531a56c369cde824c9154dac6b00922b25ca78a00917780279cd4ee29e00258ad830c9214b8956830c9254e9c6b8dd11582458bd0055f797fdeab824cde25c768b832455e3f759d00923350a782401e2b3402458a579e6314d5a8c9365a314d8a5c 0x5177a5ed78d8ff166c0145678fb27342458ab575f26d2c394a091673e0c3145830cde60c514783245163e579c8b0d1a8346acd57a76322d34578fd62750a5914429655e3f5ade8b0d1a52c37694f15e24379bcd4ede1163d745b820c91a3dc47a00d5af2072245 0x4711dae2d347c420dd193d5c4b4f6712d2d374b5ff36ae2e347d4751dad1c276b53561e824589e97def7a3c778a825c5223e74574b0de2c03acde00517340358cd8fe56310a5714428d4525fa8de8fe51682459ce8fd5e7107241200d6b7a2a357809173be3f59cd 0x42c52691a782347515aa2ec45d41cd0590d579a47515ad07351600d6378049cde0926af10924784b4d5ad2d3c7b4b4e5ee3dc57b42d5e690d459a4f6b1a53dac45008eaf12d384b535f16c07bdef4f5f12c06bdef8b711e808cdef830a6ae0c89ab42094580147ad 0x4b4de2e3d95ac8b6516a2a94579ff6b392c39578b4d5e95d7c684b4e55a3fc7894b4f1a80125678b4d6b22d36ac0e2b7be2d356a4aa25592d5c890d22f352b38454b4e96d2d5a8b428e4952d795b46ca9162d3abc428e4492d3a6b469e5161d379c5b62ab01479df) (l 0x9769ef12d3a7b4b0d6263fd8ce4b0e5623dc59b8f655ed2d3c568f1d26d5e7d8a4b15e2a3c95798fd5f362c389b4b0e1163f78cd8fdd7352b378a8fdd6255e7c8b8ff5f3a7d989c464911d285745004a2752b5a4587656321974578fdd1663f579d420dc8d5d8abc 0x4922f01278ac4b624ea5e769c42a251a0812464b5f0ed2d793b4ad61192b59360566f352b79364b5a8f01249de8ae4d14129bcd8fa5e74347acd979e2f22e358a115e77a7ed89d535a9712b3a56051e2723f549c4b165e8358def4b4e1aa3fd5de4b4d5e5193547 0x85c89582578ad04962b41345cf86549622d546b8b55eb22c536a166b3bc58abcf8648d216e8cab4ad58e92d583a049e73d4c58694b568ed2d783a97b1af52b463a42918910724368244d1e1c926a4b5a8ed2d473b8b251ee2c546a4b564ec578acf979de352e579a 0x424495d2735568b70d1828cdef8b20d1a2c934608d19fc2589cf4205cd878abce579f6b25f78de04a737e1c92575315daa1d9257876496a5ed78a8754a2a2d59ab049e2b40345df8b64d164d98ab86509e13fac5d9355ab24f56ac4fef1162d579c4b165ec236abc 0x535e96e1d938b8f666f12b4a5604df7bd0a19468b66af12c4a5b42094923d758a008df7d2c364b468e51e3d94564f5ea321d348a874ca2a1932468764de01578cd81c48d81359ce87649611a39268f551a92c574b4f2256d2c795b8ee55e12b384608e6f392c587b 0x874c9640237de9ff62fa1972568f616721d72389ff62ae3d76ac048da717ecdab8fb56302457df4f225281389df875ce2609723553f355c9abcdf4f566321d738c865c8e0138acd4f165183489df874d5e65fd7894f5691a1d358a864cd5e1d538a04d5e7e1d9458 0x87248e012389f87248e83569cf871cd653d7c6b4b561b17fde9c005e3341267de821c4d63d76bc005677c1289ef4b62530135adf97a5ef12d8a5c4b5e17035abce051e77817abce049eb793d7a4c4b4e5312b374604d5f354c57680d2337d2c48694b2256c137cdf 0x8fa52f53c7a564b5592c356ade575e2ad2d574b048e2793d5946004d73d5e9d6a4f571194d7c568f7115a187356535f16a1dc38a8724d5c01389f0e337be0c145886e491a9fecde4f5ed5a1dc2894ae252a2dc4ab0519f3d0c12688b0d19e2834564ae29193d8cab) (l 0x5e2b16d79ab8f5d1ac12468c5ff7a2a3e76ac8f5d1a17fcebd8fb12f41257cf97a1ab01258efa3faaf456abde8e5d5e23ec5695ba72b63e756c979e6f61c72598f9d6713c586b9ffab341289dea7b6b367edacd870d5a23d756a860891a2c356a8f711a2192237 0x5b9e6b53b596a4ed65e12d3c6b97b1e2e075236424d4911935248724dea19335804d6278158cde4f161aa185246864c8d63e578c04e2af10a1324864cde21c37ab4285c920931784691c94138ace46ce4963dc4698fb26ad0713258fb1e2e1c348a04d5e7a1c358a 0x8f15e2e3e74ad57dfa74135ade9765a30358bcd0491f7e5d96bc57b36ad4d795b57eb7395eadbc9fe62b4135acd0495f7d0a34268f5d2ad5e8dab5315da52d456c8fa5630017cdf975daae1d72498f5d270178acd04962b01248ac04922b41246bc4ed65192b384a 0x562b34159cef8fb51f13d578b87655ea5f97cd4b0d1ae1d957c8fb116e2d36bc9365e2e1d534987552295fce8b4f526293a497846920d91a382453225ed2c376b86148d21d92488f651e21d934804d63351a592681444d14e5d9c048d2764d569c85cc8d14d798c 0x8df3d3d578a83055e60c7135875cd2a1dc78a871de2a5d768b57eb37a7f98ac4f5722e1c958a9765aad3d7c59871de254d7c594f1e12a1c557957671ee0c51794205c8c01589f4f161e93c584a4b51db12d786c4b521b21a93484b529ad2d7a6b11a6f353c4769 0x57ebb367f98ae9fe6b3a5e98bc8fa51693c7a58872562e3e745d4f1691e1c934704d5f7a4e5abd005e2f209115781c48d012347c939eaf41247ef0d227bc135ace8714d263e547d8f55e2d3c5a7b0d1633c01589e4f165e847cdef00d673c56adef87715e61dc237 0x468d4911a47234f126ac157abc97b22ae3ec48d53961ee5dc7ab04d227847abde04d17781358df8724d214e8c7b8f952361c548a97b1e725e979c0491f38569bde57dfb361c7349871c9263ec47997b1f341257ef86dc914017bde0562b3a1c957a97a62b0349bde 0x9627c02589d4b515a95fbd8a004d6f12b356a4ae25aa5cb7ab04d16f61c36ab52d5de94d7b6a57e7af67fc9bd04916b15f9bde15ef7be7fe8bd4ee2514145cef53972b65cb6ab824491d1a37259fe6f798fcebd04927bd0a17238715eae1c95ab4295c8d0a1523) (l 0x8fb17363e959d8b8d1661c34898a94de12c5948008d67a5e98ab468a4d92c5a46009677e2e97ab83149e508271353632ae2d54ac0966af229534657631e94d79ac5362af14d78ab53566b0235cdf8b552722d5489008d6742359df4104c490423124695d192d5a46 0x8b726ae2e357d4b1651d2c3a5608de2b22c93578b64e2c0239df08df37d3d7c8b86a4d1a3ed56b0d5af340238ad97662b02348ad4688d1a2ed9ab08d1ab13d8c4683248e002389f0d5b7bd1c236b0915af11a39464648d1802389d8a5cd1a28334689ccd163fe5cd 0x539f6ae2d937c8b70d6a2d74ac8b1d26e7f9acd4b0dd623984570d627792c7a4681c8d1508273487096291a295897f9e712c7a584b0e1263fc79d08d1f7d4ead8c8a4cd5e1d258a874922a2d948a8b24d6a2d748900de2f23dc48b4708d1e3c748a82485161c238a 0x870d1ad0823150d159fe2c74594b0dde65d79ab470e1262e749d935e2ad4d8a6b935e2f22d749c8b5cd24027cdf8b64d6c234acd8b70d1e2dc48a08d1f3e2dc5798b70d242349cf83095e62c5579832495c2347ac08d27342489df8b6522e5f9ace4f5ea2e2d934a 0x53d76722d547a8b65e293d7a56468a55a2d935a824449e297357055f7bc2356ad8bb55b00278cd08e27362d735857df6ac256acd4b164ea2d73598b5d6725d96ac57a76b22d56ac81c84da1dc3478ad52240125bd08d26f046abcd4b1e5203456ad536316d061412 0x8b15e2e2ec5cd8b951f42478ac8fa51661924584f51db14e598d08d277847abcd8b651e00124788bb52321d23458b64d222d548c4f121ed4d577b8724d162dc4794b15e254c57798bb567025adef9f6a2f12d4a8b8b54df0247def11eb7bd38474511a77be2ed47c 0x4b162ad2c38ab4b0e5e12b795a97de6f4235abc4b0e1665fc9bd4ace5e91a78458b0d6ae5f9acd8b951e4247cef8bb11f62ec59d86491e0247abc8b65ead2a58474f631ad2c49388ff96362ec48d93963352c48ab8b95234248cde46494e14e8c7d8b1522a2c547a 0x4b0e95d2a375897fab352e3557096af7805abde8f251ed2c795a579eaf52c3a5b8fe5eb92c3a7b8b24ead0a23148f222ae2e758908d6b3802389e8f9d6b23f789e53225aa3e74894689cd10a25134f1e2ad0a5713468a0d20952784aa24d13c58ab8b952b002589e))
(n (l 0x8f1e2ae3f57ce4ace6295e7b8d52d5e2a5ec89c97a62722e389c8fb1e70258ace4f1e62e09734857a32f53c5a8b096b3780138ac0922b3a085123418d048469cde009e7bc0127bc004b37d07131241c50480127de4ade0d0237ace01e73bd2c395b57a26f12c5a8b 0x95b378579cdf4215d1a2c74589ffa2ad6e8abd00de2b96e8acd824916056acde421151807abde9fe62780279ce0d163382357ef979dab24e58ad97b5e755f7ead9ffaaf1182735468a4d53b78569fe62f53d8b4c4ade8e23fe59e8ba4e74239bcd09227393c57ab 0x8fb16263ec5799325aae4ca6ab4b161a92a58378ba55f62e578d81d44d90735468b95e26085126a3f2afa5e76ad4f5a9302389de8a5d1e15e7c6b8bb16342358ce9fa62728ecabd825cd62092278a3e6b363fe7890e2b37a0921464b0e1a92c786a8f5d2f12b7a36 0x830915e2c335708d16f12d7b564ed65e80235ce08d5af12b596a4f5e12a2ec7895356da92b395646ce1163dc45a4ace5aa2c536700496b13d9b4a008e6f11523348adcd615e9b6a08d5f3a2ec5698b9d5b22b547900496f27e99bd4ace55e3ec7bd579ee2a3ec79b 0x8d7363ed79b8748df22c54674ee25a92c58399ff26fa3c76ab095a7bd7fcdbe091737d5e7b6a57b35a82357bc8b5d5b22d73698b5d5a434567d8b70d592d7c464b5e51a3c54678b70d612d5c468b715ac2467cf4708da16d78ab 0 0 0) z z z z z z z)
z
z
z
z
z)

open T8 in
private def pktPacked : T8 := (n (l 0x13723588acd13792478357c023457cd58ab34780379458a59de278a23781579257845ab478a346b4bcd1245cdef9cef014545790579246b456a1234579d589d2346123712356abd378a379c1247245701343479bcde589c012325791257234739cd456b012479cd46ab357824562379579c23579cde4578578a59cd6bcd3579 0x245b127c256b3bcd357e357a79ef47ab59ef457a239d237a29cdbcef15890346acde1347359d358a456c347c357d1458245809ac1389279c2348bcdf457c457dabde89cd4589489d4abd145639de125823592356237c246a579e248956ab247978ac479c57de379d02455bcd9bde0125145712791357245979de0135346a234b 0x589b0378478b48ac579b479d459d89bc034703452349238969cd59bd46ad68be235a46bc257a5acd58ad247a14781578489c347a234a6acd36ab8ade79cf245c258a58cd146b8abd68bd79ce79bd12487acd078a48ab9def258949cd0359358978de0456bdef78cd023702796abe68bc57ab245a5abd024758de0357236b46ac 0xabcd8abc7abc789d789c6abc68ab679d679c679b579a57893789345a345934583457278923451345146a356b134634ab57ce7cde59df348a56bc589e68cd179c234c1259246c39ef79df389d247b379e58ac359e02390246238a459a478c457e459c0578469c578c59cf24ab237d78ad78ab59ce257c57bd017937ac35ce35cd 0x457f8bcd2569459e035809ab68ad689d689c689b67ab5abc4abc479a4789379a345c3456079a259c13581348137c157c579f39ce45ad356a47bd46bd69bd378c78df69ce23cd178a25ab4acd0127237b9bef3abd256a257d02576abf89de58bd379b359c37cd0235123c029a379f458b458c127835cf569c45689ade05899acd 0x239a125c346c35ab2369123813cd7cef45bd5cef457b1236569d45bc0139235c89ce347b38ac357b6bde35de1359235b5cde9bdf27cd259d8ace279d247c6bcf389e047a069a25cd235d359f147a57ac578d37ce357f347d7ade037a0248024979bc59ac589a568a469a39ad39ac469d027a248a035a034a049a459f569b1567 0x7abd9bcd9adf9ace9abd59bc568c568b567e567d567c489a468b468a467b467a456739bc389a368b35683468346729ac267b256724682467236719ac146713671267489b47ac059a57ad127a089a04790457015789ad79ad79ac789f789e789b69ab68ae68ac678d678c678b5679345f345d345b279a17890789239c237e137a 0x459b7bde67bd5ade589f157a48cd58ce478d45cd34ad59ad247d7bcd8cde68af1289268b19bc69de178c269a35699abe046a236868ce289d37ad023829ab59ab258b3abc2568248b12680189248c468c467c1239123d078c78bc158a125a37df68de039c39bd156b039a016a35ac38ab38de069b079b014637de367d14ab079c) (l 0x267d045825ce4adeadef9aef46ae369c89ae349c34ac35674679239e89cf578b389c345e057a35ef045a259e367b57cf25de125d48bc015c045c45ac7ace479b137869bc127d238c258c012929de3cef3cde025989ac134a5bceacef 0 0 0 0 0 0 0) z z z z z z)

private def origWord (i : Nat) : Nat := (origPacked.get 6 (i >>> 5) >>> ((i &&& 31) * 26)) &&& 0x3FFFFFF
private def pktWord (i : Nat) : Nat := (pktPacked.get 3 (i >>> 6) >>> ((i &&& 63) * 16)) &&& 0xFFFF

private def tautClause : Clause := (1, 1)
private theorem holds_taut (v : Nat → Bool) : Holds v tautClause := by
  cases h : v 0
  · exact ⟨0, Or.inr ⟨by decide, h⟩⟩
  · exact ⟨0, Or.inl ⟨by decide, h⟩⟩

private def decodeOrig (w : Nat) : Clause :=
  let tag := w >>> 24
  let a := (w >>> 20) &&& 15; let b := (w >>> 16) &&& 15; let c := (w >>> 12) &&& 15
  let d := (w >>> 8) &&& 15; let e := (w >>> 4) &&& 15; let f := w &&& 15
  if tag == 0 then
    if a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f then
      (pt (tri a b c) ||| pt (tri b c d) ||| pt (tri c d e) ||| pt (tri d e f), 0)
    else tautClause
  else if tag == 1 then
    if a < c ∧ c < d ∧ d < b ∧ a < e ∧ e < f ∧ f < b then
      (pt (tri a e f) ||| pt (tri e f b), pt (tri a c d) ||| pt (tri c d b))
    else tautClause
  else if tag == 2 then
    if a < c ∧ c < b ∧ a < d ∧ d < e ∧ e < f ∧ f < b then
      (pt (tri a d e) ||| pt (tri d e f) ||| pt (tri e f b), pt (tri a c b))
    else tautClause
  else tautClause

private theorem decodeOrig_sound {g : Table} (hm6 : NoMono6 g) (hj44 : NoJoined44 g) (hj53 : NoJoined53 g)
    (w : Nat) : Holds (val g) (decodeOrig w) := by
  unfold decodeOrig; dsimp only
  let pa : P := ⟨(w >>> 20) &&& 15, and_15_lt _⟩
  let pb : P := ⟨(w >>> 16) &&& 15, and_15_lt _⟩
  let pc : P := ⟨(w >>> 12) &&& 15, and_15_lt _⟩
  let pd : P := ⟨(w >>> 8) &&& 15, and_15_lt _⟩
  let pe : P := ⟨(w >>> 4) &&& 15, and_15_lt _⟩
  let pf : P := ⟨w &&& 15, and_15_lt _⟩
  split
  · split
    · rename_i hord; by_contra h
      have f1 : val g (tri pa.val pb.val pc.val) = false := by
        cases hv : val g (tri pa.val pb.val pc.val); · rfl
        · exact (h ⟨_, Or.inl ⟨by simp [Nat.testBit_or, pa, pb, pc], hv⟩⟩).elim
      have f2 : val g (tri pb.val pc.val pd.val) = false := by
        cases hv : val g (tri pb.val pc.val pd.val); · rfl
        · exact (h ⟨_, Or.inl ⟨by simp [Nat.testBit_or, pb, pc, pd], hv⟩⟩).elim
      have f3 : val g (tri pc.val pd.val pe.val) = false := by
        cases hv : val g (tri pc.val pd.val pe.val); · rfl
        · exact (h ⟨_, Or.inl ⟨by simp [Nat.testBit_or, pc, pd, pe], hv⟩⟩).elim
      have f4 : val g (tri pd.val pe.val pf.val) = false := by
        cases hv : val g (tri pd.val pe.val pf.val); · rfl
        · exact (h ⟨_, Or.inl ⟨by simp [Nat.testBit_or, pd, pe, pf], hv⟩⟩).elim
      rw [val_tri g pa pb pc hord.1 hord.2.1] at f1
      rw [val_tri g pb pc pd hord.2.1 hord.2.2.1] at f2
      rw [val_tri g pc pd pe hord.2.2.1 hord.2.2.2.1] at f3
      rw [val_tri g pd pe pf hord.2.2.2.1 hord.2.2.2.2] at f4
      exact hm6 pa pb pc pd pe pf hord.1 hord.2.1 hord.2.2.1 hord.2.2.2.1 hord.2.2.2.2 ⟨f1, f2, f3, f4⟩
    · exact holds_taut _
  · split
    · split
      · rename_i hord; by_contra h
        have f1 : val g (tri pa.val pe.val pf.val) = false := by
          cases hv : val g (tri pa.val pe.val pf.val); · rfl
          · exact (h ⟨_, Or.inl ⟨by simp [Nat.testBit_or, pa, pe, pf], hv⟩⟩).elim
        have f2 : val g (tri pe.val pf.val pb.val) = false := by
          cases hv : val g (tri pe.val pf.val pb.val); · rfl
          · exact (h ⟨_, Or.inl ⟨by simp [Nat.testBit_or, pe, pf, pb], hv⟩⟩).elim
        have t1 : val g (tri pa.val pc.val pd.val) = true := by
          cases hv : val g (tri pa.val pc.val pd.val)
          · exact (h ⟨_, Or.inr ⟨by simp [Nat.testBit_or, pa, pc, pd], hv⟩⟩).elim
          · rfl
        have t2 : val g (tri pc.val pd.val pb.val) = true := by
          cases hv : val g (tri pc.val pd.val pb.val)
          · exact (h ⟨_, Or.inr ⟨by simp [Nat.testBit_or, pc, pd, pb], hv⟩⟩).elim
          · rfl
        rw [val_tri g pa pe pf hord.2.2.2.1 hord.2.2.2.2.1] at f1
        rw [val_tri g pe pf pb hord.2.2.2.2.1 hord.2.2.2.2.2] at f2
        rw [val_tri g pa pc pd hord.1 hord.2.1] at t1
        rw [val_tri g pc pd pb hord.2.1 hord.2.2.1] at t2
        exact hj44 pa pb pc pd pe pf hord.1 hord.2.1 hord.2.2.1 hord.2.2.2.1 hord.2.2.2.2.1 hord.2.2.2.2.2 ⟨t1, t2, f1, f2⟩
      · exact holds_taut _
    · split
      · split
        · rename_i hord; by_contra h
          have f1 : val g (tri pa.val pd.val pe.val) = false := by
            cases hv : val g (tri pa.val pd.val pe.val); · rfl
            · exact (h ⟨_, Or.inl ⟨by simp [Nat.testBit_or, pa, pd, pe], hv⟩⟩).elim
          have f2 : val g (tri pd.val pe.val pf.val) = false := by
            cases hv : val g (tri pd.val pe.val pf.val); · rfl
            · exact (h ⟨_, Or.inl ⟨by simp [Nat.testBit_or, pd, pe, pf], hv⟩⟩).elim
          have f3 : val g (tri pe.val pf.val pb.val) = false := by
            cases hv : val g (tri pe.val pf.val pb.val); · rfl
            · exact (h ⟨_, Or.inl ⟨by simp [Nat.testBit_or, pe, pf, pb], hv⟩⟩).elim
          have t1 : val g (tri pa.val pc.val pb.val) = true := by
            cases hv : val g (tri pa.val pc.val pb.val)
            · exact (h ⟨_, Or.inr ⟨by simp [pa, pc, pb], hv⟩⟩).elim
            · rfl
          rw [val_tri g pa pd pe hord.2.2.1 hord.2.2.2.1] at f1
          rw [val_tri g pd pe pf hord.2.2.2.1 hord.2.2.2.2.1] at f2
          rw [val_tri g pe pf pb hord.2.2.2.2.1 hord.2.2.2.2.2] at f3
          rw [val_tri g pa pc pb hord.1 hord.2.1] at t1
          exact hj53 pa pb pc pd pe pf hord.1 hord.2.1 hord.2.2.1 hord.2.2.2.1 hord.2.2.2.2.1 hord.2.2.2.2.2 ⟨t1, f1, f2, f3⟩
        · exact holds_taut _
      · exact holds_taut _

private def unpackClauseGo : Nat → Nat → Clause → Clause
  | 0, _, acc => acc
  | fuel + 1, code, acc =>
    if code == 0 then acc
    else
      let c := code &&& 2047; let v := (c >>> 1) - 1; let s := (c &&& 1) == 1
      let acc' := if s then (acc.1 ||| pt v, acc.2) else (acc.1, acc.2 ||| pt v)
      unpackClauseGo fuel (code >>> 11) acc'

private def unpackClause (code : Nat) : Clause := unpackClauseGo 32 code (0, 0)

private theorem unpackClauseGo_mono {v : Nat → Bool} :
    ∀ f cd a, Holds v a → Holds v (unpackClauseGo f cd a) := by
  intro f; induction f with
  | zero => intro _ _ h; exact h
  | succ k ih =>
    intro cd a ha; unfold unpackClauseGo; dsimp only; split
    · exact ha
    · apply ih; split
      · rcases ha with ⟨j, ⟨hj, hvv⟩ | ⟨hj, hvv⟩⟩
        · exact ⟨j, Or.inl ⟨by simp [Nat.testBit_or, hj], hvv⟩⟩
        · exact ⟨j, Or.inr ⟨hj, hvv⟩⟩
      · rcases ha with ⟨j, ⟨hj, hvv⟩ | ⟨hj, hvv⟩⟩
        · exact ⟨j, Or.inl ⟨hj, hvv⟩⟩
        · exact ⟨j, Or.inr ⟨by simp [Nat.testBit_or, hj], hvv⟩⟩

private def assumeNegGo : Nat → Nat → Clause → Option Clause
  | 0, _, s => some s
  | fuel + 1, code, s =>
    if code == 0 then some s
    else
      let c := code &&& 2047; let v := (c >>> 1) - 1; let sgn := (c &&& 1) == 1
      bindOpt (addLit s v (!sgn)) fun s' => assumeNegGo fuel (code >>> 11) s'

private theorem assumeNegGo_sound {g : Table} (hm : NoMono5 g) :
    ∀ fuel code acc s,
      Extends (val g) s → ¬ Holds (val g) (unpackClauseGo fuel code acc) →
      OptOk (val g) (assumeNegGo fuel code s) := by
  intro fuel; induction fuel with
  | zero => intro _ _ s hs _; exact hs
  | succ n ih =>
    intro code acc s hs hnh
    unfold assumeNegGo; dsimp only
    unfold unpackClauseGo at hnh; dsimp only at hnh
    split
    · exact hs
    · rename_i hne
      rw [if_neg hne] at hnh
      let c := code &&& 2047; let v := (c >>> 1) - 1; let sgn := (c &&& 1) == 1
      have hneg : val g v = !sgn := by
        cases hv : val g v <;> cases hsgn : sgn
        · exfalso; apply hnh; apply unpackClauseGo_mono
          rw [if_neg (by simp [c, sgn] at hsgn; simp [hsgn])]
          exact ⟨v, Or.inr ⟨by simp [Nat.testBit_or, v, c], hv⟩⟩
        · rfl
        · rfl
        · exfalso; apply hnh; apply unpackClauseGo_mono
          rw [if_pos (by simp [c, sgn] at hsgn; simp [hsgn])]
          exact ⟨v, Or.inl ⟨by simp [Nat.testBit_or, v, c], hv⟩⟩
      exact bindOpt_sound (addLit_sound hm hs hneg) fun s' hs' => ih (code >>> 11) _ s' hs' hnh

private def initPktList : List Nat := [0x679a, 0x689a, 0x789a, 0x9abc]

private def buildInit (s : Clause) : List Nat → Option Clause
  | [] => some s
  | q :: qs => bindOpt (applyPktQuad s q) fun s' => buildInit s' qs

private def rawInit : Option Clause :=
  bindOpt (addLit (0, 0) (tri 6 7 8) true) fun s =>
  bindOpt (addLit s (tri 7 8 9) false) fun s =>
  bindOpt (addLit s (tri 6 7 9) true) fun s =>
  bindOpt (addLit s (tri 6 8 9) true) fun s =>
  bindOpt (addLit s (tri 3 4 5) false) fun s =>
  bindOpt (addLit s (tri 10 11 12) false) fun s =>
  bindOpt (addLit s (tri 7 9 10) true) fun s =>
  buildInit s initPktList

private def initState : Clause := rawInit.getD (0, 0)

private theorem buildInit_sound {g : Table} (hp : Packet g) (hm : NoMono5 g) :
    ∀ qs s, Extends (val g) s → OptOk (val g) (buildInit s qs) := by
  intro qs; induction qs with
  | nil => intro s hs; exact hs
  | cons q qs ih =>
    intro s hs; unfold buildInit
    exact bindOpt_sound (applyPktQuad_sound hp hm hs q) fun s' hs' => ih s' hs'

private theorem initState_sound {g : Table} (hp : Packet g) (hm : NoMono5 g) (ha : Anchors g) :
    Extends (val g) initState := by
  have hraw : OptOk (val g) rawInit := by
    unfold rawInit
    refine bindOpt_sound (addLit_sound hm ⟨by simp, by simp⟩ ((val_tri g 6 7 8 (by decide) (by decide)).trans ha.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 7 8 9 (by decide) (by decide)).trans ha.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 6 7 9 (by decide) (by decide)).trans ha.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 6 8 9 (by decide) (by decide)).trans ha.2.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 3 4 5 (by decide) (by decide)).trans ha.2.2.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 10 11 12 (by decide) (by decide)).trans ha.2.2.2.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 7 9 10 (by decide) (by decide)).trans ha.2.2.2.2.2.2)) fun s hs => ?_
    exact buildInit_sound hp hm initPktList s hs
  unfold initState
  cases h : rawInit with
  | none => rw [h] at hraw; exact hraw.elim
  | some s' => rw [h] at hraw; exact hraw

open T8 in private def ml0 : T8 := (n
(n (l 0xe011 0x6a09d 0x9d8d4 0x9d91c 0xf013 0x12013 0x1201f 0x6b09f) (l 0x10015 0x13015 0x13021 0x6c0a1 0x9f920 0x2283c 0x2383c 0x3185a) (l 0x3285a 0x32862 0x46884 0x47884 0x4788c 0x628bc 0x638bc 0x638c4) (l 0x86904 0x87904 0xb395e 0xeb9cc 0xeb9d4 0x12da58 0x1d6baa 0x6d0a3) (l 0x740a3 0x740db 0xa0922 0x750a5 0x750dd 0xa18dc 0xa1924 0x11821d) (l 0x6f8d2 0x6f0a7 0x760a7 0x760df 0xa28de 0xa2926 0x1191b1 0x11921f) (l 0xc8183 0xff1f1 0x141275 0xd0183 0xd1183 0x1071f1 0x1081f1 0x10820f) (l 0x149275 0x14a275 0x14a293 0xd9183 0xda1b3 0xd0191 0xd2191 0x1071ff))
(n (l 0x1091ff 0x149283 0x14b283 0xd9191 0xdb191 0xdb1b3 0x112221 0x152283) (l 0x1542a5 0x1a2341 0xd91a1 0x11a1b3 0x11a221 0xd1992 0x108a00 0x109a00) (l 0x109a10 0x14aa84 0x14ba94 0x199b30 0x1f4be6 0x111211 0x153295 0x1111b5) (l 0x11b1b5 0x11b223 0x154297 0x1121b7 0x11c1b7 0x11c225 0x16bac0 0x16cac0) (l 0x16cad6 0x5404803 0xd404803 0xec07803 0x28426803 0x19409805 0x31c09805 0x75c09805) (l 0x96c09805 0xf409805 0x28c28805 0x2942b80b 0x29c2f817 0x84c4f849 0xa5c4f849 0xccc4f849) (l 0xfa44f849 0x6d48f849 0x9e8ab 0x28c29807 0x11c1380d 0x2942c80d 0x29c30819 0x84c5084b) (l 0xa5c5084b 0xccc5084b 0xfa45084b 0x68c6c84b 0x6dc97875 0x9f8ad 0x23811 0x37c32811))
(n (l 0x7bc32811 0x3b447811 0x83463811 0xa4463811 0xcb463811 0xb34eb811 0xda4eb811 0x107ceb811) (l 0x2942d811 0x29c3181d 0x84c5184f 0xa5c5184f 0xccc5184f 0xfa45184f 0x68c6d84f 0x6d49184f) (l 0x6dc98879 0xa08b1 0xb64cd8b1 0x84c5385d 0xa5c5385d 0xccc5385d 0xfa45385d 0x68c6f85d) (l 0x6d49385d 0x6dc9a887 0xa28bf 0xd289d 0xb550989d 0xdc50989d 0x109d0989d 0xe254b89d) (l 0x10fd4b89d 0x11659989d 0x6dc9c89d 0x16c93b 0xe356093b 0x1175ae93b 0xe3d6b93b 0x1185c593b) (l 0x1940a809 0x23c0a809 0x31c0a809 0x75c0a809 0x96c0a809 0xbdc0a809 0xeb40a809 0xf40a809) (l 0x28c29809 0x7c41d80f 0x9d41d80f 0xa0c1d80f 0x2942c80f 0x6bc8180f 0x29c3081b 0x84c5084d) (l 0xa5c5084d 0xccc5084d 0xfa45084d 0x69473877 0x9f8af 0x37c32813 0x7bc32813 0x9cc32813))
(n (l 0x3b447813 0x83463813 0xa4463813 0xcb463813 0xf8c63813 0xb34eb813 0xda4eb813 0x2942d813) (l 0x29c3181f 0x84c51851 0xa5c51851 0xccc51851 0xfa451851 0x68c6d851 0x6d491851 0xa08b3) (l 0x84c5385f 0xa5c5385f 0xccc5385f 0xfa45385f 0x68c6f85f 0x6dc9a889 0xa28c1 0xd289f) (l 0xb550989f 0xdc50989f 0x109d0989f 0xe254b89f 0x10fd4b89f 0x11659989f 0x6dc9c89f 0x16c93d) (l 0xe356093d 0xe3d6b93d 0x1185c593d 0x23815 0x37c32815 0x7bc32815 0x9cc32815 0xc3c32815) (l 0xf1432815 0x3b447815 0x7f447815 0x83463815 0xa4463815 0xcb463815 0xf8c63815 0xb34eb815) (l 0xda4eb815 0x107ceb815 0xe052d815 0x10dd2d815 0x11457b815 0x7fc1e815 0x2942d815 0x6bc82815) (l 0x29c31821 0x8e4c8835 0x84c51853 0xa5c51853 0xccc51853 0xfa451853 0x68c6d853 0x6d491853))
(n (l 0x6dc9887d 0xa08b5 0x8e4c883b 0x6cc8c83b 0x84c52859 0xa5c52859 0xccc52859 0xfa452859) (l 0x68c6e859 0x69475883 0x6dc99883 0xb64d7903 0x68469843 0x6cc8d843 0x84c53861 0xa5c53861) (l 0xccc53861 0xfa453861 0x68c6f861 0x6d493861 0x6947688b 0x6dc9a88b 0xb64d9915 0xd28a1) (l 0xb55098a1 0xdc5098a1 0x109d098a1 0xe254b8a1 0x10fd4b8a1 0x1165998a1 0x6dc9c8a1 0xb64da921) (l 0x16c93f 0xe356093f 0xe3d6b93f 0x1185c593f 0xf8847 0xff847 0x141847 0x83c69847) (l 0x8848d847 0x8d4ba847 0xae4ba847 0x53865 0x8446f865 0xa546f865 0xcc46f865 0xf9c6f865) (l 0x88c93865 0xa9c93865 0x8dcc0865 0xb44f7865 0xdb4f7865 0x108cf7865 0xe1539865 0x10ed39865) (l 0x115587865 0x84c7688f 0xa5c7688f 0xccc7688f 0xfa47688f 0x8949a88f 0xaa49a88f 0x8e4c788f))
(n (l 0xb4cfe88f 0xe1d4088f 0xcf8c7 0xb55068c7 0xdc5068c7 0x109d068c7 0xe25488c7 0x10fd488c7) (l 0x1165968c7 0xd890f 0xb5d0f90f 0xe2d5190f 0xb6519969 0xe355b969 0xe3d669d7 0x1115669d7) (l 0x117db49d7 0x1185c0a5b 0x8dcc183d 0x8e4c883d 0xb4cff83d 0xe1d4183d 0x6846883d 0x6cc8c83d) (l 0x84c5285b 0xa5c5285b 0xccc5285b 0xfa45285b 0x68c6e85b 0x6d49285b 0x69475885 0x6dc99885) (l 0xa18bd 0xb64d7905 0x68469845 0x6cc8d845 0x84c53863 0xa5c53863 0xccc53863 0xfa453863) (l 0x68c6f863 0x6d493863 0x6947688d 0x6dc9a88d 0xa28c5 0xb64d890d 0xd28a3 0xb55098a3) (l 0xdc5098a3 0x109d098a3 0xe254b8a3 0x10fd4b8a3 0x1165998a3 0x6dc9c8a3 0xb64da923 0xdd4da923) (l 0xb64db931 0x16c941 0xe3560941 0xe3d6b941 0x1185c5941 0xd28a5 0xb55098a5 0xdc5098a5))
(n (l 0xe254b8a5 0x6dc9c8a5 0xb64db933 0x16c943 0xe3560943 0xb64d991b 0xd28a7 0xb55098a7) (l 0xdc5098a7 0x109d098a7 0xe254b8a7 0x10fd4b8a7 0x1165998a7 0x6dc9c8a7 0xb64da927 0xdd4da927) (l 0xb64db935 0xdd4db935 0x16c945 0xe3560945 0xe3d6b945 0x1185c5945 0x16c9a5 0xe355f9a5) (l 0xe3d6aa13 0x11156aa13 0x117db8a13 0x1185c4a97 0xb64db939 0x1c7ad9 0x22fb75 0x1185c6ac1) (l 0x1185c7ad7 0x440d002 0x5403816 0x4c02818 0xc426002 0xdc26002 0xfc26002 0xdc28004) (l 0xfc28004 0xc42f016 0xdc2f016 0xdc29006 0xdc30018 0xb43101c 0xec06848 0x19408848) (l 0xe40584a 0xbc0184e 0xe40584e 0xec0684e 0x11c1184e 0xbc0185c 0xe40585c 0xec0685c) (l 0xf40885c 0xc43b002 0xdc3b002 0xfc3b002 0xdc3d004 0xfc4000a 0xdc4f048 0xdc3e006))
(n (l 0xac4100c 0xc44100c 0xfc4100c 0xdc5004a 0xb442010 0xbc0189c 0xe40589c 0xec0689c) (l 0x23c0889c 0xf40889c 0x2745e010 0x27c248aa 0x284258aa 0x31c088aa 0x28c278aa 0x29c2e8aa) (l 0x31c088ac 0x28c278ac 0x29c2e8ac 0x284258b0 0x2942a8b0 0x29c2e8b0 0x27c248be 0x28c278be) (l 0x2942a8be 0x29c2e8be 0x31c088d4 0x3dc018d4 0x404058d4 0x40c068d4 0x4340e8d4 0x43c0893a) (l 0x4ecb602a 0x4ecae00c 0x4ecb2018 0x4ecb702c 0x4ecaf010 0x4ecb4022 0x4ecb9036 0x4ecba03e) (l 0x9d9c0 0x9d9ce 0x84c4e9e4 0x9d9e4 0x540481a 0xe429008 0x10429008 0xcc2c00e) (l 0x1042c00e 0xcc3001a 0xe43001a 0xbc2d012 0xbc3101e 0xe43101e 0xbc32024 0x1940984c) (l 0xf40984c 0x11c1284c 0xec07850 0x10c0d850 0x11c12850 0xd40485e 0xec0785e 0xe43e008)))
open T8 in private def ml1 : T8 := (n
(n (l 0xcc4100e 0x1044100e 0xcc4501a 0xe44501a 0xcc5004c 0xe45004c 0x1045004c 0xbc42012) (l 0xbc4601e 0xe44601e 0xbc51050 0xe451050 0xbc47024 0xbc52056 0xcc52056 0x10452056) (l 0xbc5305e 0xcc5305e 0xe45305e 0xec0787a 0x10c0d87a 0xd404888 0xd40489e 0xec0789e) (l 0x23c0989e 0x11c1289e 0x284268ae 0x31c098ae 0x28c288ae 0x29c2f8ae 0x284268b2 0x2942b8b2) (l 0x29c2f8b2 0x284268c0 0x28c288c0 0x2942b8c0 0x29c2f8c0 0x31c098d6 0x3f4048d6 0x40c078d6) (l 0x42c0d8d6 0x454178d6 0x4bc3b8d6 0x414098d6 0x45c198d6 0x43c0993c 0x75c099be 0x7fc1c9be) (l 0x84c4f9c2 0x84c4f9d0 0x75c099e6 0x6b47da04 0xa5c4fac4 0xec31020 0xf40a852 0x11c13852) (l 0xf40a860 0xec46020 0xec51052 0x10c51052 0xd452058 0x10c52058 0xd453060 0xec53060))
(n (l 0xf40a88a 0x23c0a8a0 0xf40a8a0 0x114108a0 0x11c138a0 0x2845e014 0x28462020 0x28463026) (l 0x2942c8b4 0x29c308b4 0x28c298c2 0x2942c8c2 0x29c308c2 0x31c0a8d8 0x4140a8d8 0x434108d8) (l 0x45c1a8d8 0x4c43e8d8 0x43c138d8 0x4641d8d8 0x4cc418d8 0x46c218d8 0x4d4458d8 0x4641d8e6) (l 0x43c0a93e 0x6ad040b4 0x6ad050ba 0x6ad060c2 0x6ad080d8 0x7fc1d9c4 0x6bc819c4 0x6cc8a9c4) (l 0x84c509c4 0x6d4909c4 0x6dc979c4 0x7fc1a9d2 0x6b47e9d2 0x7fc1d9d2 0x6bc819d2 0x84c509d2) (l 0x6d4909d2 0x6dc979d2 0x9f9d2 0x75c0a9e8 0x7fc1a9e8 0x6b47e9e8 0x7fc1d9e8 0x6bc819e8) (l 0x84c509e8 0x9f9e8 0x75c0aa06 0x6bc81a06 0x6c485a06 0x6d490a06 0xa5c50a48 0xb049fa48) (l 0xa5c50a56 0xa0c1dac6 0xa5c50ac6 0xccc50ae4 0x23862 0x23c53062 0xf453062 0x23884))
(n (l 0x238a2 0x2942d8c4 0x29c318c4 0x37c328da 0x3b4478da 0x43c9c0a2 0x878da 0x4641e8da) (l 0x4cc428da 0x46c228da 0x4d4468da 0x878e8 0x4641e8e8 0x46c23922 0x46c23930 0x46c23940) (l 0x49c32940 0x4d447940 0x5a4d10da 0x5a4da122 0x5a4db130 0x6441e97c 0x5d42399a 0x6b5060c4) (l 0x6b5080da 0x7fc1e9d4 0x6bc829d4 0x684679d4 0x84c519d4 0x6d4919d4 0x694749d4 0x6dc989d4) (l 0xa09d4 0x7bc329ea 0x7f4479ea 0x834639ea 0x8ccb49ea 0x7fc1e9ea 0x6bc829ea 0x67c629ea) (l 0x6c4869ea 0x84c519ea 0x694749ea 0x78c23a08 0x7bc32a08 0x7f447a08 0x87c87a08 0x8ccb4a08) (l 0x6bc82a08 0x6c486a08 0x84c51a08 0x6d491a08 0x6dc98a08 0x96d5d17c 0x96d681ea 0xa5c51a58) (l 0xb04a0a58 0xa0447a6e 0xa4463a6e 0xb34eba6e 0xb64d6a6e 0x9cc32a8c 0xa0447a8c 0xa8c87a8c))
(n (l 0xadcb4a8c 0xb34eba8c 0xa5c51a8c 0xb64d6a8c 0x9cc32ac8 0xa0447ac8 0xa4463ac8 0xadcb4ac8) (l 0xa5c51ac8 0xb04a0ac8 0xbddc72c8 0xccc51af4 0xda4ebb0a 0xda4ebb28 0xe052db28 0xccc51b28) (l 0xcb463b64 0xe052db64 0xccc51b64 0xd4cb4b7c 0xda4ebb7c 0xd74a0b7c 0xfa451baa 0x104ca0baa) (l 0xfa451bde 0x116ca0c1a 0x46c238dc 0x4d4478dc 0x46c238ea 0x6bcf7064 0x6bcfe08e 0x6bd060c6) (l 0x6bd000a4 0x6bd080dc 0x6bd090ea 0x8e4c89d6 0x684689d6 0x6cc8c9d6 0x84c529d6 0x68c6e9d6) (l 0x6d4929d6 0x694759d6 0x6dc999d6 0xa19d6 0x6cc8c9ec 0x694759ec 0x6dc999ec 0xa19ec) (l 0x6d492a0a 0x6dc99a0a 0xa0d5d17e 0xa5c52a5a 0xb04a1a5a 0xb64d7a5a 0xb04a1a70 0xb64d7a70) (l 0xb64d7a8e 0xccc52af6 0xfa452bac 0x104ca1bac 0x6c5000a6 0x7fd080de 0x6c5080de 0x6c5090ec))
(n (l 0x684699ee 0x6cc8d9ee 0x84c539ee 0x694769ee 0x6dc9a9ee 0xa29ee 0x6cc8d9fc 0x6d4939fc) (l 0x6cc8da0c 0x84c53a0c 0x6d493a0c 0x6dc9aa0c 0xb64d8a72 0xaf4c8a90 0xa5c53a90 0xb64d8a90) (l 0xa5c53acc 0xb04a2acc 0xccc53b2c 0xccc53b68 0xccc53b80 0xd74a2b80 0xfa453be2 0xfa453c1e) (l 0x104ca2c36 0xd9a00 0xd0a10 0xd9a10 0x8e4c8a12 0xd0a12 0xd9a12 0xb651aa94) (l 0xb5507a96 0xb04d9a96 0xb5d10a96 0xb651aa96 0xb651aaa8 0xb64d9a74 0xe355cb30 0xe3d67b30) (l 0xe2d52b32 0xe355cb32 0xe3d67b32 0x1185c1be6 0x1185c1be8 0x6dc9ca10 0xb64daa94 0xafcd2ad0) (l 0xb5509ad0 0xdd4dab30 0xd6cd2b6c 0xdc509b6c 0xe254bb6c 0xdc509b84 0xdd4dab84 0x1044d2c22) (l 0x109d09c22 0x10fd4bc22 0x116599c22 0x109d09c3a 0x109d09c54 0x10fd4bc54 0xb64dba96 0xdd4dbb32))
(n (l 0xd75c72d4 0xe3560b70 0x1bab88 0xe3560b88 0x116e212be 0x11062e35a 0x104e222d4 0x104e2f370) (l 0x104e30388 0x110d60c26 0x1175aec26 0x1185c5c26 0x215c3e 0x1175aec3e 0x117db9c3e 0x215c58) (l 0x110d60c58 0x11156bc58 0x10ae3038a 0x28140261791c8a6 0xa0500b813 0x60140a00f02e17c9da0c410841128c6 0xc0281401e0442fa3946a7b954827 0xc0281401e0442f93b) (l 0x302803c088170be4e96ab8f 0x180502803c0885f 0x224ed6a8c61044e42db8f 0x881218c2089c85b47318554a10 0x180901e0440905e276b54630a6 0xc0781102431853a398c2aa508139 0xdf14f1854885d 0x118c2a4475885) (l 0x44090df274b546308227216cc838f 0x2f2d954ee25c585d 0xa78c2af45fa38 0x300a02407811 0x30120409d05e0c82980e9908c0b656785d 0x409d05e18c2980eacd8c24cd1aa90 0x5b0b03114a2d9 0x2029c2c46103aa55ac8a4) (l 0x180918c1616081d0c4e25538c5 0x181018c4e052826 0x301203c080c65aa29c2c2398c2af56081d 0x180501203c9d0df18cb5453b8e 0xc0280901e408632d514ee3c2c01d 0x6024078100bc1916a0a6 0x208445385871e0755e8a4 0xc0781018c84c2c138) (l 0x17832ad9 0x302037c130580ca6d89a9338c2a39aaaa9 0xc080df0b0194db13371e7b047225 0x60402f0bd04c160410a6 0x6040810260b029c9cad328063d6ca90 0x60240838e27028c52ad4 0xc080ed04c0802c07c30449cc0b8e36eaa50601d 0x301e3b4321b411ea39538b0) (l 0x3028040810c70b029dc7a39272500fea0c 0xc078101da31c2c1820c8e3cdbad5 0x603c630de 0x180501603c0813a0be299c70c6 0x2d990528160290b109e64d53ad9 0xe389cb3026878e15c60 0x71c2f42d9b6528cc02c08226839c0d2d9 0xe3847935))
(n (l 0x301203c0838e18e6d86f04f7889c96988e 0xc078a671c31cdb8df 0xb66dc2c2d9 0x230b8923211dc50b1 0x602c07b8e04c6dc6f058 0x2636e13d392d9 0x301ee38131b709e7b1381ee10b1851a939 0xe9c70261bc13c47c6146ae309c389) (l 0x300a0240580f27417c5338e 0x603c9d05f71e16099827 0xe3c47935 0x71e4e42d8a5 0x371e6d86e8260b637a3088e 0x180b01e0409d05f14ce3cdb058 0x180901e041c79b61b8f08279ec14437987133 0x5305b04c294d7a08) (l 0xc810a65b06dc4105b04cb54d93324142946cb8d 0x6e3c410265aa6c9052d626406866974 0x2982d8a5504e30bac60 0x1c7ad5232b58238b1 0x180b01e0488105f14ce3cdb858 0xb0be298db864 0x3a204e3cdb8dc09e0986f210 0x38f04c23d08ad5) (l 0x180936ef08279ec6182141330e18e84cd938d 0x301ee3cdb84f10a84d60939 0xc028090160340793a 0x60246f8a603b18548a59 0xc0480f0204ec531336b21916ab8e 0x60240781014e8e560abd0b11856a827 0xc0480f0204ec53359266e396a827 0xc0785f266e3d12827) (l 0x104dc60dd0b6378bac60 0x301203c0813b0be298db058 0x140380901600c0680f 0xc0493a14c1f03201d57aa51482d9 0x60249d0a60f81900e8bf8c2af56ca94 0xc0480d14c4c42cad18c2a9cf78dd 0x28090160340713a0bc298db38e 0x140480d01c178531b671e49230082) (l 0xc0480b2742983e0885828e4320816608310438d 0x240680e14c4c5c78642491855e882 0x60240585e14c4c49ab8f8c22045fad5 0x34070df36e37013882 0x2726dcf785d5a8d6cd938e 0x3453827272a8e308c7 0x602453c1324e149c719354ea440ec60 0xd0b2a46308dd) (l 0x12034070a758304c9385271cb5492082 0x341393971e2950fad7 0x1a0385390e272b05c7858 0xd01c29d609275b0490c9b8d 0xd71e165068dd 0x901a038539b60a4e3c92082 0xca13b 0x10113b) (l 0x2602f 0x28033 0x2b039 0x10213d 0x29035 0x2c03b 0x4103b 0x30043))
(n (l 0xbd96e 0x10313f 0x2d03d 0x4203d 0x46045 0xc5970 0xa0930 0x104141) (l 0x146141 0x10419b 0x32047 0x47047 0x92918 0xbf972 0x99918 0xc6972) (l 0x8c8d0 0xa1918 0xa1932 0xf89ee 0x13aa72 0x188b0e 0x9a91a 0x9a91a) (l 0xc7974 0xff9fc 0x9a8ec 0xa2934 0x106145 0x10f20d 0x10619f 0x1081a3) (l 0x11b211 0x1091a5 0x160abe 0x16bad4 0x1b9b70 0x1c5b88 0x220c3e 0x16cad4) (l 0x68a727304cb9b8f1064c9c6460 0xc0480d01c4e8539b6 0x341388e36ed15c7133 0x120340708e270e3841858 0x6024068ed14e6dc2cad9 0x30120340713a08037c53b8e 0x3012034070a711c6ddc7933 0x480d01c238c11b771e20c5e858) (l 0x60240680e1f829c8713871e165082c0 0xa771f1850105d 0xc04b8f8c283051821 0x4738f8c28084681d 0x60140480b01a0389d05e 0x14ce389c8a5 0x2c0693a0be37cda027 0x180901a08167b8904e46c5108f) (l 0xd01c6423090e4e463d4aad9 0x240680e3201646f20a8c2af487082 0x680e249185c604720a48cb9ad9 0x1a166308db2e6ae546b89 0x680e71c6dc328df 0x340738e04e13cf708d3d83a91a89c 0x80230a246a4e076212 0xd71d184b48a31068cd46b89)))
open T8 in private def ml2 : T8 := (n
(n (l 0x300a0240580d01c4e85338e 0xd04ec3909b71 0xe17613cf702018ae1d6a45f5730fc6308c 0x3012039c484f1443715c8db 0x5f71e05e30864 0x5b011cb9a08 0x1ae3c1304711e164b9ad5 0xc04b8f36e080870de11a28876a10) (l 0x18090160340738f36e080870de268b55060a2 0x3012039c79b709e7b846c601b8dc07508e 0x2008d180513703f84e1692c1 0x118100b701d47f04e9ec52cb0151919 0x60240738f36e13de21ee11b1850988e 0xe3cdb8472d2b563004f 0x680e71e6dc132d5 0x140480b01a00c0713a) (l 0x18095aa37c27a11 0xc048a68c2b546fa11 0x60240704623608051174 0x8d4db8de04011851210 0x601c0480d01c4ec5338e 0x180914f1851ab8a36e16d6a8a2 0xc0480d01c4ec53b8e 0xc0480d01c4ec539b6) (l 0x60240713b0c0179c79380b71816a853 0x68a704ee3c2ca1070eae51a973 0x180500e0240580d 0x30120409d0a632016e302d959ee24f0821 0x6024531900b31816cacf71278431864 0x16b65c48a204e1951c852 0xc048fc5b2464b983b 0x180701202c0613a14ce38db460) (l 0xc0480b27429a30abd5b208032389 0x180701202c9d0a636cb542cc612e6b6410064 0x6025c62bd57609c512d90403791c294 0x301202c138a20ca6c1548df 0x180901603230b8c57aaec138a25b208032b89 0x301202c060a636cb542c85b8c25cd1a821 0x58a65ab184b9a350c6e2568864 0xc0480b01c6da30827144195538df) (l 0x300e024058a65aa1663097346a18d4a864 0x5ad58c209c512970ca51108852 0x180701202c9d0a636cb542cc6104e5cc51ad9 0x300e024058a65aa166309730c6b451a864 0x3012038d903b0c6b65ba0a2 0x1809016038db2d50760811a8a2 0x1809016030db0a48c211c6d8892e83ad46973 0x1490902416823d1a827) (l 0x60240580c14c6de30ad9 0xc048a671c6de30a35718288b9b89 0x1809016298dbc6146a2881397552eb5568939 0xc0480b018299c71b7232b509c821 0xc048a646a28c29065420b4cb9827 0x30120311aa330a420d4b8b404837047a12 0xe0240580c14c00dc71b7 0x601c0480b0184e85338e) (l 0x1104456e24c57a458 0xb71e6d9c6ad532618d0606404a43840330 0x11cc4571a36c471934204d4278de 0xdc7a3971ab55040de61c0808688c 0x301202dc79b646a5cc2c85b5aa37473821 0x1809583181c48db2e616d08821 0x1809583181c49730b284431864 0x48532350ba3716a862))
(n (l 0x1214cb06303890ba37108862 0x380b274299c79b6146e341388e 0xe4e451a354244d012027 0x2dc7a3542011c2b973 0x180701202c060a671e6d85184e46ab555e88e 0x18070120305338f583181c48a34221655e864 0x7018e3c46a1357a0906388e 0x60240580e020299c79b68c228813ad5) (l 0x180971f1856a2d01d24c427821 0x581071f1855ead40b6b40759d4 0x701202c060a671e6da308a2 0xa671e6dd6a864 0x480b0183f05338f36f180512d5 0x1c79b78c028909a01040368f51ec3dc7f07509d 0x18090160307e0a671e6de300a2 0x580c14ce3cdbc601461f16a88e) (l 0x300e0240580c14ce3cdbc60146b54120df 0xc0480c71f1809c07c4200906f046 0x240580c71f1809c05f42011cb4b8c 0xee3c51ad21d809cbaab9 0x300e024064601464e109ad204831c47846 0x771f18051883426468b49b2 0x300e0240580c274298dbc60 0xc04ad64204e0318a2) (l 0x38f8c28085184f 0x301202c060a671e6de30ad5 0x301229a30a1142637c74b8d 0x1809024298d9862 0x18090160305338f36f18451064 0x230a1371af00f50e9 0x1dc79b7426b485187c04823d60827 0x380b018e3cdbc61426b485187c14809047ac1) (l 0x18e3d1c99341a0806ead5 0x16030539b60a5181c78a2 0x1809272e3c51821 0x180901603053b87146844311d58beae4b98a4 0x60240580c27429cdb460 0x58a724e14a30abd1443102dad9 0x3016030539b60a5185c70a2 0x180927318451821) (l 0x3068b8e040165080c4 0x29e30abd1463156c993 0x14e4e630863 0xd7630abd040294260c4 0x601c0480b0184e8539b6 0x6024080fc14e6de300a2 0xc048a736f18051ad9 0xc048fc146e3c10ac0) (l 0xc0480b0180407e1b78c028d6c021 0x1809016030539b78c028c100a4 0x60240580c14ee3c52ad54184d1c2ab946a18d11973 0x380901603053b8f040295602d5 0xc0481014e6ddc70a2 0x306f8201068d5090c4 0x5c615a68d4b9b892682346388e 0xe0240580c14e6de30b8e) (l 0x14f185c785d 0x18098c2e3c51821 0xa78c2e3d04063 0x164e230b8f404234310a4 0xc0480b01c0405382736f185c7ad5 0x2c7693804084c3138c598464c90a4 0x180500e0240593a 0x480c2766da302d50b6e1503056))
(n (l 0xe0240580c276298db460 0x60240580c14c6da30ad546a1642d821 0x180701202c533598c2b55c72350b218cb9864 0xc0480c2766d9548a446a28d68856 0x601c0480b0184ec531b6 0x601c0480c14c6de3038f14684023024 0x180500e024058a6 0x601c0480b0184ec53c61) (l 0x180500e024058a3 0x500e00c0480b 0x1e30b5d5522d045935 0xc049b65523641c941 0x180501202a308a6146148db13b 0x6024291b64248d41c81a5522d047827 0x601c0480c8c228c5d9b64248d519839106069082a9 0x3013184530c5176b5568a352e6a34f7b89) (l 0x60140480a8c2298518526ba15d69ad146a5cd00a10 0x180a22ab41c51c01403704f047 0x30146d8272d0422e28e21c038428023061 0x6014038098c2298519b6 0x301202a308a6146140291b771c06908389 0x78c21f09c1b252e5d021846 0xc02807013184530a3 0xc038098c2e395ead11b61d8c99730c218c32389) (l 0x1807013185c71b642436c3b1932e618431864 0x71845102504ee38db1fe0a41d84717304006832a10 0x18098c22996a8595a25cc5db8946a374f7a8d 0x4610b2b449797346aa31f30b4 0x18098c22982c85b5a24bcb98bb0c8841c4a35 0xc04c6114ce382c85b57ab446d87c0ec4bcb98bb0c806d08389 0x300a02630b5d0ae16cb9a1002ea5463235 0x1809019184530a271caf568849096185c4864) (l 0xc048a236c0807683b 0x102d91b43795ba94 0xdb0205b2369460b4310a8919876 0x6014038098c2299c71b6 0xc04c6114c6dd6a864 0xc048a236eb54278db 0x8c2e3909b89 0x601c048a60c28454a8df) (l 0x30126dd098650347ac76ad1 0x18098c228813b8f36c18432ad5 0x8c2af4102131bc3b49aa94 0x301284de0427 0x1608201bc36951a94 0x36c4283b81a 0xc048a25ac6dc31a10 0x118102d23d5099518ec3f8e315fad0) (l 0x180500e026308a6 0x301229c31061 0x539396e23161f45f 0x6026308a7272af451290 0x38098c24e03e3710c0080b9b7487c2385a01a 0x29d08863 0x4611bee3908b89 0x301236d08a972e620d1aa12) (l 0x18098c229dc79b6 0xc04c6114e09dc7ad5 0x300a01c04c61 0x1809015181c70a636c28c2903b 0x6025678a636ce245103b 0x180914409c7688f 0x3013181c71b642009cf086554e3b5c38e94e44354081a 0x60140380971c298db210))
(n (l 0x8c0e38db05252c2d0329e1034b9085827 0x180500e025c70a6 0x2011181c70a6 0x10082886c89c85e71203497a91 0x40223038e 0xabb8f61c7f845444 0x1578c0e3cdb01909ae1c6f3c461c8415c88e 0x272134258a1) (l 0x2ae09e301b601a135c39ee61c84445294 0x1a03c8c83b 0x10088c06d83080d 0x1a8158c0b60db0de09a06cbaa10 0x8c0b046f30e2ea84476a94 0x71e4e4268a1 0x10088c06d806065 0x1a8152af181c79b60c02816ab0e) (l 0x1ab8f272034539194205102ca25 0xabb8f14e280ff444 0x2011180db00d 0x9c79195aa51081a0d 0x38f0c81856b81b 0x10088c06d826a10 0x2011180db04d 0xe3c9c8a114eb540da25) (l 0x44e40604c0784f8c9172 0x2011180db0a7 0x4022301b6 0xd40a9578c0e3cdb8a74200348c8a0 0x80446014e8402680d 0x80446014e840060a0 0x10088c029d0804d 0x89c04c0180f061172) (l 0xa9b71da07c8c83d 0x201118053a10 0x206ae3c9c2130842296084c 0xd5c78a75a406d609b3 0x15f8c6026e34d9919 0x23019014edc00db8d1406bd52903 0x4022300a7 0x10088c0e301e210) (l 0x1a95771e8bc09a11036c388cad5 0x236e2980984c 0x40223038c 0x201118026a10 0x135088a1 0x804460 0x988e4247f845973712b6042b8e 0x80403c09829cdba10) (l 0x1184098c6366e2552919 0x1184509395aa06dc4a0d 0x8c24d40d88b 0x8c229c9c861 0x40201e04c 0x6e24648b38e6e90f86322e 0x40201e21014ee30301b7 0x8c21349c8a1) (l 0x358c206d4aa970bc95408b81 0x20100f1080a7 0x80403c42006dc71b7 0x8040615a66d84529452089008a2f 0x1a8150c2e315e81b114a594a2d9 0x3502b18426a1014ce3c851b7 0x46109ae3d020a1 0x40201e210))
(n (l 0x6a55e30a11036a554bb740ee17808a12 0xd500b8e03629d66c45 0x80403c71c6dc0d8a7 0x152af1841e0ed71c6dd5481b788a548b389 0x1578c20f1c727222c1ddba43e21431824a12 0xd426b8e788b44fec45 0xd47e84d71c641e22725a2d6c45213 0x20100f1c71b7) (l 0x8c284dc68a7 0x80403c 0x10460988411a8de 0x1008 0x92471856a9380c218dc4864 0x20a446c41847 0x9c704c4206dc9901a 0x104c232b4c0da3746a8309a0b2) (l 0x24508a38c2b4dc4a01 0x105b0991856aad3272aec0db89 0x38e1b318508b89 0x40f5c704c 0x20b6e3826c61420e24dba354628cd6081a 0x980e900e4640783b 0x81eb8e8c26c89c23546206c4fa005285014638a260820b4061 0x1462a70c04641003b) (l 0x28c54e29c519155ae03417863 0x484d8c2e24508ed22ea9403821 0x40f5c7461420e24dba354628cd608a1 0x207ae3a30a107126dd1aa31466b0430919 0xa30a107128c41da95 0x51856aad37126dd1a8a014e3b5c51190742c059063 0x3d8c2e2560b8a232a343102f 0x103d71c8414b1b7) (l 0x28c2e245306346aaa41da24518118978df 0x236c185548b4164920138df 0x4051c704d8c2841c49b60c218c8c8db46a8c5c503b 0x5323501e1186fa00 0x11b60c2298522a91682c9240df 0x146136c29154b7d1602c82907a2e822c2391b 0x405230ad37122808c8db462e2d1203b 0x461272185c580f518ae40d8df) (l 0xd91392745009e00d036194ba0a3 0x241ec611b6e2c1d053 0x8521403682c845858 0x483d8c2e306d93c3685c5c5853 0x139718af4522d926203d46046036195190a3 0x9029185082d31400ed18b8b440b3d4615d 0x5184d929636c280308632308d16cb8a 0x11391400ec9e047) (l 0x81eb8e8c28414b061 0x13185c49390c0aa46d83b 0x6f8db0c6144223e7 0x103d71d18508296 0x952e085e243f 0x2420dd06e2200a10f81311a 0x103d71d185081b7 0x2554939826084620a3) (l 0x207b1850829727304c1d8a7 0x103d71d1850803b 0x8414a8a407403d1a80c 0x138e09b185082971486d81d0e90a4298318a3 0x413630a1052e2901d0db14c18c51235 0x42a9736d17d6b882 0x207ae3a30a10 0x424b4c6b0391449b8ae81b46a8c49c01e))
(n (l 0x4051c74614222801da96 0x2305036607832804 0x38e6b66cc6f11b 0x4e3826c61422a5c070a3 0x4c61076a5c230a246a6c81b863270848020e9 0x971d18508a9704e1188295f1444611a9b20c64e109004 0x483b52e18c76c3f 0x4c61422a5cae8533fcdc44508d) (l 0x230a972ba1dcff2120922293945e 0x24dbad50c6195098ed 0x230b888265c80da130925d461c5e 0x241eb8e7104146d036 0x971ce206985336e6cc6f35d 0x241eb8e076a5c828530c6d716a0ed 0x38e230af4d98a60ca3b0c711b 0x12e39009056b8b5046821) (l 0x207ae390883b7101188285346a6cc9c063 0x907ae390083b52e41509862 0x2508a976e857c9c8370c68481089f 0x207ae3a3083b 0x1eb8e8c28441d389 0x1ea5d0905046a4e0230a6 0xa30a97424141be85946a09863846 0x42a1101e36d09ad5) (l 0xe3807a971481496a45d3aa1180d938 0x6d9eb5a917568851 0x207ae3a309b2 0x4e38079b35a828c28065 0x907a844079b300e14c232d5 0x40f5c7461 0x14605b2b2cd903b396a59428a3 0x2426c6042036c1da97) (l 0x40f5c71b21b60ed4b1cb 0x103d71c8406d83b 0xb3c9e03a01e2915300c 0x32861036ca4028df 0x82db8e8c004051a9614c09887846 0x82db8e09b1801d010146a5823063 0xf56c8c587e5cc0281f 0x81eb8e3640e851a96) (l 0x103d71c8406d8a3 0x4605b206dc49930c62c9538df 0x207ae39080db 0x241ec605b2b2c6d1720ee72d33a96 0x240a2cb2780dd54006 0x40f5c7210 0x207ae381d8db 0x207ae3807296) (l 0x2d952e18dc48444dc9c819235 0x40f5c703b 0x8501e1414bb89 0x81eb8e 0x103d8c20ec138db8b284031972 0x12e3c1da132324c560938 0x4e3e3083b42228c3e119 0x483d71f1846d210) (l 0x942618e13821 0x4267f4469ea 0x207b1846d1b2 0x2309b31bce255291b 0x26309055800861308d 0x920a14c232356e0b0022c27 0x4c6120a3688c2356e06cc31b89 0xe3e3083b5a46ccf82c1))
(n (l 0x25c7c610764156921336618dc4021 0x8c24146d1b31bee315fb89 0x40f63080e 0x38f8c2145020a3 0x40f63083b 0x16dc7c6101e82074846036148532d3 0x38f8c203d022084041180d8a6402291608a3 0x1c7c6132003d0813208c06c29063040804522c1) (l 0xf5c7c6101e8408cac0 0x40f630a10 0x10ae3e3080f422299682cc036a5c51050 0x8571f184c800f422290318520f81180dac1 0x8c284dc68a3 0x858c284dc68eb 0x2163080f42284c6db8d 0x1e84c531a408c6dcd98a3) (l 0xf41d2cc52c6dc462c1 0x910ae3e3080f42229c510db 0x81ec61 0x25c78635aa29c918b5 0x103d0c60eca22d50a429d42119 0x40f56a80e08cb04531192461146f938 0x40f41d8e9420574290465824646f138 0x256a8a3272ca6228b5) (l 0x25c7c602ba28dc384d5aeae45ab30 0x1c795d1461356ba25 0x1c79fe2ba28c50444 0x103d0c6840070a3 0x25c785366078c22ad7 0x233305821149138d 0x483d71f18031a102be119f333070eb0554021 0x241eb8f0a6cc0309403c606c102d7) (l 0x7b180af846660ca1608202447f1b738d 0x241eb8f8c018d0815f08ca51f333070eb049c821 0x103d0c636d0800e 0x38f0c60ed0800f4106dc23221 0x1eb8f0c60ed0800f41028999138 0x12e3c1da130f84e160919 0x483d71e0ed69283 0x12e3c3e1b75828842191b) (l 0x46042628cae91856a1ddb29b2 0x98c00ec3e37057e4e160119 0x207a18c1d8db 0x12b62302d7572085e2230 0x207a18c1da10 0x95b118031ad70888c1872b9 0x103d0c60389c2d7 0x12e3c3195f5aa35918821) (l 0x971e18c1d851422574afad5088e1c452b5 0x25c7863442b546b021 0x12e3d0095f462085872d3 0x942608587371 0x1218cae95f0ee84d5ac1306ee25c3821 0x2429a01426ae62288d18a5d506b71 0x971e14d0095d56a06c1bb8988a31506ad3 0x98c018c29918288804ae95f36e1dd6a2b956a1100d9b2) (l 0x241eb8f0c614d0095f5828c4d9821 0x90c684db8821 0x4853402b51b888d18a5d622ab9 0x241ec600c614c2320120ab00d9821 0x1236882a35580b5022b71 0x131806d2c054a115b81ae 0x207a18c07138 0x207a18c1d95d56a8d4102d5))
(n (l 0x40f43183b 0x120f5c7c600c60e960821 0x207a18c102b91b6465ae853 0x138f0748d48cad52704d00d8ed14e7f16b209 0x81e86346a4656a9382681186fa00 0x138f074ae48cad5418e1c9c01b1be8056b209 0x38f0748d5061b61be894530b05921e89a8c6 0x9c78630748e55c8e95aa831c29b60365d46f8a3) (l 0x318db1be11028b31 0x7ae3c3183a46ab54db0df2628949aa08 0x1eb8f0c60e807a351d2b55061b614c4c512864 0x103d0c60815c9b20a4b549c846 0x9c7ab9270164282d204c28076175 0xe807ab94222914a00c 0x418c1d2b9422290283898bed9426827 0x103d0c6b05c60db) (l 0x241eb8f8c00e9608da 0x38f472e349d2d51462349c931148140130650c20340d8df 0x71e8e4a02d514814006804 0x4e3d1cb8d2804e8d91ae5aa28c469b6262290281b404c19487975 0x81e8635826c96a8a3 0xf56c063472e34411932665cc6fa08 0x81e8635826c96aab9 0x241eac11b6e34b9853) (l 0x18c07a39582e34c9a0831823832330 0x8501e36db8ad4 0x40f431ac1 0xf58041428208 0x138f01eb009212620a84106050 0x40f431ad5 0x20c6b01008a41d2dc02811b886e2c130a3 0x81e863) (l 0x483d71eb547483b1186dc98119 0x121881085254ee2e209b4 0x38f14e7f5b7b2c 0x241eb8f582b547483b1189608c9b7 0x103d582b547483b2060d15a119 0x103d582b546d80e 0x483d71eb056a8e90760844600f6648312c0a3 0x103d582b546d83b) (l 0x907ae3c5383a2320849aa0c 0x81eac15aa36c51821 0x2d86201e64846b33 0x40f560ad5 0x207ab042903b 0x3d71e18960a1307403cea9b7 0x81eac1 0x81e83b) (l 0x16dc78625804e00790514683622ad5 0x103d 0xec0d85f1123b452119154aa4088a7 0x1e03b11c03c0d85f1121888cb8e 0x96083b 0x2074e38318a7 0x480f0c64e003a977888722f821 0x480f0c71856a9b70ca01cb985310a8451a821) (l 0x24079340ca5ccba85346a2354ba12 0x1203dc70635aa6dc9a06528801cb99751b4844d92d8 0x2407ad5268194a21732ea14c871b25b2a5c46a35 0x48411a8de 0xf8c2b5462a352e609d46b89 0x81d38e0c629a308a44206d91a864 0xf14caf4a0027470a40938b2 0x1395aea5e2f89f)))
open T8 in private def ml3 : T8 := (n
(n (l 0x81d4615aa4e5089440ca1651a8db 0x201e18e30ad552a510328bd46a368db027 0x4ac101e46dc70635a84d03288500e5cc29827 0x2d45a3174288db 0x3e302d90caa5c87027 0x3d67b890ca78c6d827 0x4b3c1336f03c7f5c0b28 0x2582465c7063) (l 0x98c2aed1bb8902a5790517d 0x1229c9c0152e045c0685b 0x2232b451a8c60b0159c5290 0x9270a5c2f015 0xf0c509d1aa954b25cc02859 0x465c70a75aa318b805a0b0e2819a90 0x8c229c9c85f 0x53abd2723182d290) (l 0x8c229d6993946a5cc2da90 0x230ad146a8402d84d188e042c16f 0x40e9c706214eaec9cad81b65cdc485b 0x8078628c229d6a9394728d46d97352eaa46305b 0x46104c31dc5813 0x26308a757a4e56c815 0x7803c6fc61718b4cdb2d902816d48b89 0x791971c188538605a8050038a4) (l 0x361885301557a3716ca94 0x103a71c18a308a65aa0555e85b 0x2074e38314617182996a815 0x256793c06828953006 0x201f1816cacf8bcb4c53815 0xf0c51816cacf14e01cf0b89368a446e859 0x4b048cb8e 0x71f1845385f) (l 0x1c7c6118c759d60a5 0x4b8f8c229d5e815 0x71f18453863 0x1e38f8c21780385b27007d02016 0x100f71f1842f0070b64e00f93420a7f5c52d5 0x7ad618031082a0c 0x71f1842d8a5 0x2582e3e308a7) (l 0x12b040db8f8c22982d815 0x160934410b4887026 0x960b8f8c216c9c2d5 0x16081b71f1856929020a0987610e 0x960b8f8c22903188542284cc810f 0x12c12331842d938 0x12e3e308a600e2203207d 0x4b05c7c611480509cad5) (l 0xb05c78a64224d031864 0x4b048cc61 0x95820e88cb8f8c016c53815 0x5831805397336ee1c52063 0x5831805397336ee1c5232c 0x12c123216c53938 0x71e29c9c863 0x1203dc7a3700e4e49aa0c324b5e2cb8d0bcae8af821) (l 0x82db85702af55c85832714428021 0x201ee3c03b890bcae505acd17aa54422f4 0x25824642d8a7 0x1e4e199c4504ef110e09e 0xf71e4d0329732eab5508a35 0xb063005b14c6dcba8a5 0x7b8f2e684d5c82761cb4441849 0x11814bb32))
(n (l 0x25824642d938 0x971e2986f993472b540c835 0x25824642d815 0x100f71e16c530072e6b555eab936c375c2864 0x1ee3cb9ad546a35832827 0x12c123216d6ab8c 0x807b8f0b62980397371a6d9082b9 0x16080f71e2996ab8d0c863031b30) (l 0x1e2c101ee3c530075aae343220c31807c10b30 0x16080f71e2996ab8d0c8cc104063 0x2407b8f00ee349e13a36c8406f02731ccc0af821 0x88e3c9e13a36c8406f0516602356908e 0x807b8f028e349e13a36c8406e0de04e14519b30 0x1203d6c01400ee349d1b642037813bc488a21598821 0x2213c0a2cc446935 0x201ee3c0a38d2784e8a11b6338840328c6) (l 0x3c58203c0db8f272b55c68a470e194638df 0x25824642dad5 0x256080f71e16c5313902884cf79b7 0x1181c4b86 0xf426dc432827 0x4b048c85b 0x2d23927231853a0c 0x25c785a5aaaf4db0152e0034178a7) (l 0x2074e3c2d2d557a6d80a972 0x3dc7a352e631d6b827 0x81d38f8c01696ab8c 0x16085a420e357b1b7 0xb606ea3971a319d608426664cb9a0c 0x25824656a815 0x4b048cad5 0xa91642284c3005f) (l 0x12c1 0x5800543201b71e370932d5 0x88c815 0x40502dc4371ee2d080a7 0x2028491c7a100ca499060dc 0x44642dad5 0x71864d660a7 0x44642db8c) (l 0x2407a1310ae2e2fb6e3ac0840baa1 0x80a21371a3b506abf10a07dc5c5f6dc05ceb134 0x44642d8a7 0x426e363089f 0x202884509b8d4184e1c5827 0x416cd920c 0x202816d08a1371a29906c61 0x405092211426e345344341ae2c13938) (l 0x108c4357e37db6863 0x6dc07b8d04e3195f933 0x202816d08a1371a298d044341ae2dc3827 0x88c85b 0x1e5fc539d741b1855d827 0x88cb8c 0x16000f24aafd54a0d6e023a301b2 0x23203cebabf41ae34d9827) (l 0x2 0x8c8ed8c2b540a86236e15c9a03d 0xa78c26dd1a45e 0xa78c2b54299381160151a1b4 0x16c53c6171204444a8b 0x53c615aa6dd1a061 0x29e30ad5418054299380786b91a012 0x29cff0a4658dd0b9c5e))
(n (l 0x14edcd1a388 0x23229e309442720f00d83b 0x46453ad77120e490926 0x11914f18506014146234b904c034a9d6ba9071249118853 0x58229e30aa771214891861 0x14e2341da97 0x14f18446a97 0x900f) (l 0x230809 0xa78c2848af8c52725c82baa9 0xe3053c61424830af8c52722908a972 0x14e02046be9 0x21202a4c84197352e37030235 0x71816cd90df8c2a45c71b602a038b9b89 0x4610c0054a1381108a3c28812 0x8c28482e1b60c0054a117352eaa46e235) (l 0xb63b5098600781449a01a 0x119364b05adad40420f49a938 0xe302d91936409c53c61 0x4643235d5aa184264595ac0ec198af 0xb64656082714eb54db83c71ee0430172 0x19014f18029ad936828953850 0x1587e0f0a21ae0c0a4428812 0x14e4e5c7861) (l 0x5b23229c2cad52720f1c7972 0x14eae509973106a540db89 0x2d919364b04138a78c0ae5ae815 0x11914e820b92230a014c03063 0x8cac16bab549c23771e180b9012 0x501e813 0x609c4ad918a60596821 0x2bd272e24a01440c0a341001a) (l 0x29d6a93971e08451a25 0x11914e0f56a939472e3d1885904202caf8a3 0x29c428db5aa4e5c780b0a711498a25 0x8c8a7028b549ca3971e8c4b90a3 0x5b01c4e493b8f46a5cc5a2d7 0x16d5c8092e6e1c51821 0x16c04b8f5aa294fc8b5 0x53809270e3d09a97) (l 0x1c605b2326c8138a7 0x4641ec6136e19451815 0xb609c7480827019451ad9 0x8c228dc7853 0xdb8c228d46853 0x4f1851aa8d0a409047a12 0xb609c7480827019451ad9 0x71816c8c9b204e0f630938) (l 0x8c24e451853 0x29a30a391466d96a82001620dac864 0x278c2195468df 0x1b618e308511be4d41093f 0x2320f431c61462b4c1c8511be4d445821 0x8cc614721846cad5072190c9b8b 0x2326405303d8c28e5188611b22d56a9b65a60e428864 0x2320f63093971c8d51884642014432815) (l 0x2320f63093971c8d5188460a6b541c8510ca57d00934 0x464c80a607b1849c972572e391ca35462289ae80a 0x2326405303d8c2e391ca311446d805864 0x2320f63093971c8d5188a26ba1949a039 0x232640138a607b1849c972572e391ca354628cc5135d 0xc802714c18e309392e4b64418a3 0xc82d91b20e4c9a35 0x1608db8c24e5c79b7))
(n (l 0x71816c8c9b204e0f630972 0x11842c8525aadc405a11 0x7b184b98b552a15d08235 0x6c9608db272e3829a11 0x7a18e309392e6e38520463262d5ba43e0988e50800a 0x5306352a01805864 0xf6309730ae84146a35 0x4e0f6309732ea84032a35) (l 0x57a2986d863010b6546064 0xe302d91936409c1ec61 0xb609c530e98c04e051b8e 0x232b045303d8c0ae55a93801ce3c05172 0xdb146e3d04853 0x5809 0x2d91958209c5303d8c0ae55a938 0x299c7009) (l 0x27228dc7853 0x29874ab927228dc3b8f08c0256a8b5 0xb049cb8f0120e46c941 0x1608a60c6316302b9712e15c78092e68242c864 0x9dc7a350ca5d504a10 0x8c99014c0f6302b92722885238e 0x46056a4e45138f0100941cb870cab55100df 0x2b52723641c87d71657d03225) (l 0x70e7f857a8a50a8056b8a1 0x46560abd14c0f6302b5272289c7a3946a14c12839 0x8cac157a2981ec60572ad49c8a2148e3d1c853 0x16082714c36c31c60572e3c049750b25cd04ad5 0xb0431c60272e3d1a8090b25cd08864 0x1c605b2326c81383d 0x8c83c27019407172 0x2a9c96aa13) (l 0x2308150ca4c8419732ea8d54aad5 0x791849c06501c439c7a10 0xb06308152647b9c7ad41b041076812 0x4c0d1b626a20d452a9 0x5b364af45303c8c2191c7172 0x2bd14d1841086471c5cd68863 0x2bd326e38b987a528a41060c4 0x29a308155a27f8093e25149c1b69ef) (l 0x14c054091276dea295038a 0x530151be04c45085 0x2980a8df52a28009885 0xb66400a9ef52a039aec135aa7b075a13 0x379e221036ca5e2f88e 0x8c83c8c2135c583b 0x2308150ca3694a9732eab551a885 0x57b1840abc471c844c6b89) (l 0x230815272379c7a10 0x1185e21ee4266d96808e 0x8c2890880510223cde0db 0x2981e46036e194bab8e 0xf15c9340c6194b9932106845c7815 0x118108b8f01223540ad5 0x9cbaa1171e8d447ad5 0x4eae4baa0171e01c760a3) (l 0x5b232b04138a60791815c938 0x2981e0df5b2e2407172 0x1c788b09acc0fead7 0x8044738f26a5c0098d90c2188502d7 0x2bd14c0f06f99371e02108972 0x2d919320b055e8a60791815c864 0x4641e06501cb65c4972 0x7818c0ab8935ca540f812))
(n (l 0x2b902ae24ba88f 0x4641e1390ca039c7972 0xe3d1a81561c5cd08ad5 0x2302b971e024b9a11106235c488e 0x278c0ae5c78092e65d5088a21d220c46b89 0x9c53046572195c78092ea6d9c3a10 0x38c0b6464d9027 0x1184b4b8e0b24e108389) (l 0x2d9b201011c9c297 0x36409a3038e 0xa00f 0x71816c8c9b2 0xe302d919 0x8c46171c4e05091b02437822389 0x231185128a12368486f0a252e57c3da31 0x462309b2572e389c015) (l 0x231184d938e36eaa4af8a7 0x231184d938e270048530a3 0x1188c2e389c2d30241948d823088e25008a1 0x2311856aa252be2888da971bc8c43d8a1 0x23087d3fc57c10a9746a8c4baa110f613445a12 0x2306c88db882ea87e22290 0xb54af82146230d48a6c 0x4616ba5c83ea972ea12d390e9) (l 0x4610fa57c8da974623f42681b4429c90da12 0x2301848da978beb5cba0a1 0x8c461364ae5c7138 0x8d431a104102b802175 0x230851236054db0631b62b8ba0df 0x118428b895a68d4508a60c684002975 0x231184d938e272e2518815 0x8c20e5c71397128c4af8a7) (l 0x1188c21188db890c25d0268df 0x8c20f41cb8e5aa4e5c40a7 0x11854a8a60be285ac8df 0x1188c26c95cb8e 0x46171e29d03061 0x462309b271eaa5c48a7 0x4623091b71284c6f0a1 0x1188c26c95cb8942637826975) (l 0x42606de2427 0x8c461364ae49c389 0x1185c738d 0x118413b895524bc5f00f 0x8c2e382d3895a22900c97154eaa46112f 0x23085a52a2902981b05c5c56aa35 0x1b22331849cb8e 0x6dd0981501c3ac0dc1f) (l 0x46171a844308df 0x230a3714c16dc6a1114084c2c815 0x1185c7a9552e8445305a 0x36446630939 0x23714c16dc6a110b318509815 0x1822331849c0a6 0x23085a71231c0fa8b 0x60a3081514ae3c2c2d5) (l 0x3051845381514ae3dc4858 0x6c88cc61 0x5a64f9c492709880453033 0xf09d127018298191e0 0x3651802d38e 0x5a71e054629325aa7ec0f812 0x4600b4b60db81542083560a34 0x7682704ab54fe88f))
(n (l 0x914628596a13 0x169c7a37472e249c814 0x2d38f52eccd09938 0x71e1649c8a5 0x2d059026e15050c28a2ae51a971 0x11802d38f4721649c8a7 0x2d38f0b204c531f05aae155ca0d 0x5a71e8e42c8110262996a935266e155c8c7) (l 0x6c88c85a 0xb6e349c058 0x13214edc1c581503630882012 0xe35098a701ce2db70150366bc09885 0x426dc429809 0x11927084c32b71 0x38d2708042b932268379b8443716118138a3 0x3644649c2d4) (l 0xe3d6a8a716828626201 0x1c7ad536a5103001a 0x71e29d601b10121483e061 0x71eb5453ac036228c04934 0x1380121806201a 0xe3d6a85324428c0fa01 0x1b2232e3c9c0a7 0xe356c2120c6b05999320a60f087014) (l 0x1c7ad514c195c58a301209c101b1 0x5aa6d45181221e11826051 0x364465c7938 0x232e35c7a374724e560ad5146050818a7 0x1c6b8f4725016a8a336883053064 0xe35c79395aa28c9301a0123f1198b5 0x71ae3d1c939582b54519ae0ca068858092ea09c1290e 0xd911971eb056a8a3) (l 0x1c6b8f4725116a8a214e170da009 0x1c68db020144b9038 0x8c85b71e8dd1c939582b54510a7 0x1c79f02e618c32444 0x36c8306f88c18511598863 0xe3ca02d50c218d11927 0x641c6b8f582e1d6a9f01442982c8272e645506052 0x1c6b8f4726d96a8a20280f02981a) (l 0x1b885344111491c58 0x1c693958205431b3031c014af88e 0x16c01536857511120 0x13584c55 0xbcc0dc51 0x2626ae5 0x6e0f9d3 0x24e2c1b) (l 0x1840dbc5 0xda40d9d3 0x25b29c5 0x117db19bf 0x3659884d 0x30d9681b 0x25948b5 0xc3c3081b) (l 0x2429b0b 0x257a821 0xe3d639bf 0xe25458af 0x1840da73 0xe1426a6d 0x250d8fd 0x245aa09))
(n (l 0xb5457a07 0x24299eb 0x135689e9 0x134f49ce 0x135b69e9 0x134f4c23 0x24ea821 0x6dc510108c0024538fc) (l 0x4e8048fd 0x4e88581b 0x247487d 0x84c73877 0x1646e80f 0x24298db 0x135088d9 0x1346ca95) (l 0x2462821 0x245a8be 0x3645f04d 0x116457b27 0x51460240380b 0x268a1 0x242e053 0x1642e00f) (l 0x1785c 0x282b04d 0x1400204d 0x1784e 0x1840d84e 0x2404d 0x9c3280f 0x9ceb80f) (l 0x245100e23611810174 0x1101781c 0x37c3081b 0x7bc3081b 0x3b40d88b 0x6c61a0d 0x6d669d3 0x680a) (l 0x2009 0x3009 0x4815 0x4835 0x1115639bf 0x36426be7 0x6ce99e4 0x8dc2697b) (l 0x4e826921 0x245a8d4 0x30c0d8d4 0x364268b0 0x1789c 0x244e07d 0x2704581b 0x2431821) (l 0x783b 0x16dc7b8702a841129ef8be03809933 0x2a0f0319ae8b2cc40f812 0x364465c7ac1 0x465c7ac042229a22ad5 0x36ee1c0a97e0c803a2e933 0x6c88cb8f 0x641c6b8e5b2b3dc59390c60f6210df))
(n (l 0x2cf27ce241e8b58b2a982b9e1 0x14070e2900700950a4cc28192 0xb3ca038b0b2188da1e1012cb62c8c5 0x2cf7120548703c0c6a54d71b001caa22a9e1 0x38b36c055872a9 0xd9119 0x1cb8b0c236154935 0x11871e4546f135036b55062d6) (l 0xe49cb8f2803656aa09 0x38f6e24d50888b 0xd938f6e23789aad6 0x58218d10b318bc46c10c43 0x71a19500c453f809d5c975 0x3644e5c7b8d1bc23c45ad6 0xd938d1165d22c846 0xd91398c0e3431ace) (l 0x3644e5c7b8d0c6b4d98ad6 0x14098801188a2 0x6c96c01471a18d6b88b2e88786c0a2 0x6c89cb8f14e8408aad6 0xd91398c0e3c0a38d 0x724e5c786344237c6c85123650103ad5 0xe5c7abd14c37c6ca11 0x6c89cc6002818d6b0df) (l 0xd946071e0515cab54423786c8a2 0x6c89cc6002818d6b0d9 0x76e255c86314446d09809 0x2c1272e3c268da4264d0458ed 0xd91398c005031ad6 0x706314446cba009 0x4e5c3b8f462b5cfd0512be805428a1 0x39272e3c108a3) (l 0x1b2273181c7814 0x39272e3c8d8d914c5002886344281d5e8df 0xe410a96088ae50981e 0x3644e6302d6 0x3644e63038f 0x6c89cc600c6735c58a1 0xd91398c018ce6b8d 0xd91398c018ce68a1) (l 0x6c89cc60 0x3644e4318d9 0x3644e431b89 0xd9139 0x6c831c6071e3640a0a0 0x6c831c6071e364508df 0xd946071e2846f009 0xd938f02828429ad7) (l 0xd90638c0e3c6c814 0x1b20c7181c78d9 0x1b20c6e3c6c0df 0x612683b599c59 0xd938f0c2194af827422b544630f 0xd90de1dac38bab8d 0x1b20c7181c7a21 0xe3d1a8a65a6ccc210a3) (l 0x36418d1ab3342411851009 0x36418e3038f 0x6c831c60 0x1c7a97426134458ed 0xd9063 0x6c909809 0x364e3e300a0 0x1b271e1316a809)))
open T8 in private def ml4 : T8 := (n
(n (l 0xd938f142b5451333 0xd938f 0x1b2 0x1b4 0x1b6 0x220 0x234 0x200) (l 0x210 0x212 0x236 0x238 0x5a918051009 0x8c011804119 0xa023029830862 0x14014c8c0610c6094100df) (l 0x2d41a6e3421ac1 0xa0230095601160ca1448284c 0xe342184d886ae4f1a0e 0x5a8119c684320a1346d1a2 0x80a646053060 0x1873c457f10db78ed 0x6cf71a5 0x16a4601402885338d) (l 0x38f01018d6091b 0x2701701380f 0x8c029d6003554adb0df9ae 0x1b6afc6e119 0xe3e300a0 0xe3e30009 0x1180508a270ea9482b62 0x5091871a834302a4) (l 0x1180c016c0201a 0x71f1805138d 0x80a468823065 0x1c7c60 0x46108ce3450119 0xe3c5138d 0xe3c51119 0x38f14418d5f91b) (l 0x14c8c063140184128df 0xe3c230612341941dac1 0x8c0a004a194d184c 0xe3c510a0 0x71e288d7905 0x1c78a2 0x38f 0x460) (l 0x9 0x38d 0x389 0x296 0x375 0x23119 0x1a613421b5d 0x4d086b04d745d06ad54f1a0e) (l 0x510a0 0xa2 0x139 0x53 0x47 0x119 0x6 0xa6))
(n (l 0 0 0 0 0 0 0 0) z z z z z z z)
z
z
z
z
z
z)
open T8 in private def multiLits : T8 := n ml0 ml1 ml2 ml3 ml4 z z z


private structure BR where
  wi : Nat
  cur : Nat
  rem : Nat

private def BR.at (t : T8) (wi bit : Nat) : BR := ⟨wi, t.get 9 wi >>> bit, 1024 - bit⟩

private def BR.read (t : T8) (br : BR) (w : Nat) : Nat × BR :=
  if w ≤ br.rem then
    (br.cur &&& ((1 <<< w) - 1), ⟨br.wi, br.cur >>> w, br.rem - w⟩)
  else
    let got := br.rem; let need := w - got; let wi' := br.wi + 1
    let nw := t.get 9 wi'
    (br.cur ||| ((nw &&& ((1 <<< need) - 1)) <<< got), ⟨wi', nw >>> need, 1024 - need⟩)

private def readOrigIdx (t : T8) (br : BR) : Nat × BR :=
  let (b1, br) := br.read t 1
  if b1 == 0 then br.read t 9
  else
    let (b2, br) := br.read t 1
    if b2 == 0 then let (x, br) := br.read t 10; (512 + x, br)
    else let (x, br) := br.read t 12; (1536 + x, br)

private def readDelta (t : T8) (br : BR) : Nat × BR :=
  let (b1, br) := br.read t 1
  if b1 == 0 then br.read t 10
  else
    let (b2, br) := br.read t 1
    if b2 == 0 then let (x, br) := br.read t 8; (1024 + x, br)
    else let (x, br) := br.read t 10; (1280 + x, br)

private def readPktIdx (t : T8) (br : BR) : Nat × BR :=
  let (b1, br) := br.read t 1
  if b1 == 0 then br.read t 6
  else
    let (b2, br) := br.read t 1
    if b2 == 0 then let (x, br) := br.read t 7; (64 + x, br)
    else let (x, br) := br.read t 9; (192 + x, br)

private def runProof (t : T8) (ci : Nat) : Nat → Clause → BR → Option BR
  | 0, _, _ => none
  | fuel + 1, s, br =>
    let (b0, br) := br.read t 1
    if b0 == 0 then
      let (r, br) := readOrigIdx t br
      match applyClause s (decodeOrig (origWord r)) with
      | none => none
      | some none => some br
      | some (some s') => runProof t ci fuel s' br
    else
      let (b1, br) := br.read t 1
      if b1 == 0 then
        let (delta, br) := readDelta t br
        if delta < ci then
          match applyClause s (unpackClause (multiLits.get 9 (ci - 1 - delta))) with
          | none => none
          | some none => some br
          | some (some s') => runProof t ci fuel s' br
        else none
      else
        let (b2, br) := br.read t 1
        if b2 == 0 then
          let (r, br) := readPktIdx t br
          match applyPktQuad s (pktWord r) with
          | none => some br
          | some s' => runProof t ci fuel s' br
        else
          let (code, br) := br.read t 11
          let v := code >>> 1; let sgn := (code &&& 1) == 1
          let subRes := match addLit s v (!sgn) with
            | none => some br
            | some sSub => runProof t ci fuel sSub br
          match subRes with
          | none => none
          | some br' =>
            match addLit s v sgn with
            | none => some br'
            | some s' => runProof t ci fuel s' br'

private theorem runProof_sound {g : Table} (hp : Packet g) (hm : NoMono5 g)
    (hm6 : NoMono6 g) (hj44 : NoJoined44 g) (hj53 : NoJoined53 g)
    (t : T8) (ci : Nat)
    (hprev : ∀ j < ci, Holds (val g) (unpackClause (multiLits.get 9 j))) :
    ∀ fuel s br br', Extends (val g) s → runProof t ci fuel s br = some br' → False := by
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ h; cases h
  | succ n ih =>
    intro s br br' hs hrun
    unfold runProof at hrun
    generalize hr0 : br.read t 1 = p0 at hrun; rcases p0 with ⟨b0, br0⟩; dsimp only at hrun
    split at hrun
    · generalize hri : readOrigIdx t br0 = pi at hrun; rcases pi with ⟨r, br1⟩; dsimp only at hrun
      have ha := applyClause_sound hm hs (decodeOrig_sound hm6 hj44 hj53 (origWord r))
      cases hcl : applyClause s (decodeOrig (origWord r)) with
      | none => rw [hcl] at hrun; cases hrun
      | some o =>
        rw [hcl] at ha hrun
        cases o with | none => exact ha | some s' => exact ih s' br1 br' ha hrun
    · generalize hr1 : br0.read t 1 = p1 at hrun; rcases p1 with ⟨b1, br1⟩; dsimp only at hrun
      split at hrun
      · generalize hrd : readDelta t br1 = pd at hrun; rcases pd with ⟨delta, br2⟩; dsimp only at hrun
        split at hrun
        · rename_i hlt
          have ha := applyClause_sound hm hs (hprev (ci - 1 - delta) (by omega))
          cases hcl : applyClause s (unpackClause (multiLits.get 9 (ci - 1 - delta))) with
          | none => rw [hcl] at hrun; cases hrun
          | some o =>
            rw [hcl] at ha hrun
            cases o with | none => exact ha | some s' => exact ih s' br2 br' ha hrun
        · cases hrun
      · generalize hr2 : br1.read t 1 = p2 at hrun; rcases p2 with ⟨b2, br2⟩; dsimp only at hrun
        split at hrun
        · generalize hrp : readPktIdx t br2 = pp at hrun; rcases pp with ⟨r, br3⟩; dsimp only at hrun
          have hq := applyPktQuad_sound hp hm hs (pktWord r)
          cases hpq : applyPktQuad s (pktWord r) with
          | none => rw [hpq] at hq; exact hq
          | some s' => rw [hpq] at hq hrun; exact ih s' br3 br' hq hrun
        · generalize hrc : br2.read t 11 = pc at hrun; rcases pc with ⟨code, br3⟩; dsimp only at hrun
          let v := code >>> 1; let sgn := (code &&& 1) == 1
          have hv : val g v = sgn := by
            by_contra hne
            have hflip : val g v = !sgn := by cases hv0 : val g v <;> cases hs0 : sgn <;> simp_all
            have hadd := addLit_sound hm hs hflip
            cases ha : addLit s v (!sgn) with
            | none => rw [ha] at hadd; exact hadd
            | some sSub =>
              rw [ha] at hadd hrun; dsimp only at hrun
              cases hsr : runProof t ci n sSub br3 with
              | none => rw [hsr] at hrun; cases hrun
              | some br4 => exact ih sSub br3 br4 hadd hsr
          cases hsr : (match addLit s v (!sgn) with | none => some br3 | some sSub => runProof t ci n sSub br3) with
          | none => rw [hsr] at hrun; cases hrun
          | some br4 =>
            rw [hsr] at hrun; dsimp only at hrun
            have hadd2 := addLit_sound hm hs hv
            cases ha2 : addLit s v sgn with
            | none => rw [ha2] at hadd2; exact hadd2
            | some s' => rw [ha2] at hadd2 hrun; exact ih s' br4 br' hadd2 hrun

private def checkOne (t : T8) (ci : Nat) (br : BR) : Option BR :=
  match assumeNegGo 32 (multiLits.get 9 ci) initState with
  | none => some br
  | some s => runProof t ci 5000 s br

private theorem checkOne_sound {g : Table} (hp : Packet g) (hm : NoMono5 g)
    (hm6 : NoMono6 g) (hj44 : NoJoined44 g) (hj53 : NoJoined53 g)
    (ha : Anchors g) (t : T8) (ci : Nat)
    (hprev : ∀ j < ci, Holds (val g) (unpackClause (multiLits.get 9 j)))
    {br br' : BR} (hok : checkOne t ci br = some br') :
    Holds (val g) (unpackClause (multiLits.get 9 ci)) := by
  by_contra hnh
  have hass := assumeNegGo_sound hm 32 (multiLits.get 9 ci) (0, 0) initState (initState_sound hp hm ha) hnh
  unfold checkOne at hok
  cases h : assumeNegGo 32 (multiLits.get 9 ci) initState with
  | none => rw [h] at hass; exact hass
  | some s =>
    rw [h] at hass hok
    exact runProof_sound hp hm hm6 hj44 hj53 t ci hprev 5000 s br br' hass hok

private def checkRange (t : T8) : Nat → Nat → BR → Bool
  | 0, _, _ => true
  | k + 1, ci, br =>
    match checkOne t ci br with
    | none => false
    | some br' => checkRange t k (ci + 1) br'

private theorem checkRange_sound {g : Table} (hp : Packet g) (hm : NoMono5 g)
    (hm6 : NoMono6 g) (hj44 : NoJoined44 g) (hj53 : NoJoined53 g)
    (ha : Anchors g) (t : T8) :
    ∀ k ci br,
      (∀ j < ci, Holds (val g) (unpackClause (multiLits.get 9 j))) →
      checkRange t k ci br = true →
      ∀ j < ci + k, Holds (val g) (unpackClause (multiLits.get 9 j)) := by
  intro k; induction k with
  | zero => intro ci _ hprev _ j hj; exact hprev j (by omega)
  | succ k ih =>
    intro ci br hprev hok
    unfold checkRange at hok
    cases hc : checkOne t ci br with
    | none => rw [hc] at hok; exact Bool.noConfusion hok
    | some br' =>
      rw [hc] at hok
      have hci := checkOne_sound hp hm hm6 hj44 hj53 ha t ci hprev hc
      have hnext : ∀ j < ci + 1, Holds (val g) (unpackClause (multiLits.get 9 j)) := by
        intro j hj; by_cases hje : j < ci
        · exact hprev j hje
        · have : j = ci := by omega
          subst j; exact hci
      intro j hj; exact ih (ci + 1) br' hnext hok j (by omega)

open T8 in private def ad0 : T8 := (n
(n (l 0xb3cecf3b66ec73b1cec73b3c6cf1b3becefb3b6cedb3aecebb1c6c71b1c6c6fb1bec6fb1b6c6db666d97b656ce9b3a6c6bb1aec69b1a6c69b64ece7b396ce5b38ece3b386c67b19ec67b646d8fb37ecdfb636c65b196c63b18ec63b186c61b186c5fb17ec5fb376cddb62ec5db16ec5bb16ed89b166c59b166cdbb36ed87becb 0x8cc7198632fc65d8cb7196632bc6558ca71946327c64d8c971926323c6458c87190631fc63d8c7718e631bc6358c6718c6317c62d8c5718a6313c6258c47188630fc61d8c37186630bc6158c271846307c60d8c1718261fec7fb1fec7db1f6c7db6aec7bb1eec7bb6a6da7b696da3b1e6c79b1dec77b1deda1b1d6c75b67ed9d 0xd8dd71ba6373c6e58dc71b8636fc6dd8db71b6636bc6d58da71b46367c6cd8d971b26363c6c58d871b0635fc6bd8d771ae635bc6b58d671ac6357c6ad8d571aa6353c6a58d471a8634fc69d8d371a6634bc6958d271a46347c68d8d171a26343c6858d071a0633fc67d8cf719e633bc6758ce719c6337c66d8cd719a6333c665 0x758ee71dc63b7c76d8ed71da63b3c7658ec71d863afc75d8eb71d663abc7558ea71d463a7c74d8e971d263a3c7458e871d0639fc73d8e771ce639bc7358e671cc6397c72d8e571ca6393c7258e471c8638fc71d8e371c6638bc7158e271c46387c70d8e171c26383c7058e071c0637fc6fd8df71be637bc6f58de71bc6377c6e 0x7fd8ff71fe63fbc7f58fe71fc63f7c7ed8fd71fa63f3c7e58fc71f863efc7dd8fb71f663ebc7d58fa71f463e7c7cd8f971f263e3c7c58f871f063dfc7bd8f771ee63dbc7b58f671ec63d7c7ad8f571ea63d3c7a58f471e863cfc79d8f371e663cbc7958f271e463c7c78d8f171e263c3c7858f071e063bfc77d8ef71de63bbc7 0xc8859107220643fc87d90f721e643bc87590e721c6437c86d90d721a6433c86590c7218642fc85d90b7216642bc85590a72146427c84d90972126423c8459087210641fc83d907720e641bc835906720c6417c82d905720a6413c8259047208640fc81d9037206640bc81590272046407c80d90172026403c805900720063ffc 0x7c90d92172426483c9059207240647fc8fd91f723e647bc8f591e723c6477c8ed91d723a6473c8e591c7238646fc8dd91b7236646bc8d591a72346467c8cd91972326463c8c59187230645fc8bd917722e645bc8b5916722c6457c8ad915722a6453c8a59147228644fc89d9137226644bc89591272246447c88d91172226443 0xcbc995932726464c7c98d931726264c3c985930726064bfc97d92f725e64bbc97592e725c64b7c96d92d725a64b3c96592c725864afc95d92b725664abc95592a725464a7c94d929725264a3c9459287250649fc93d927724e649bc935926724c6497c92d925724a6493c9259247248648fc91d9237246648bc9159227244648) (l 0x50fca1d9437286650bca1594272846507ca0d94172826503ca05940728064ffc9fd93f727e64fbc9f593e727c64f7c9ed93d727a64f3c9e593c727864efc9dd93b727664ebc9d593a727464e7c9cd939727264e3c9c5938727064dfc9bd937726e64dbc9b5936726c64d7c9ad935726a64d3c9a5934726864cfc99d933726664 0x6553caa595472a8654fca9d95372a6654bca9595272a46547ca8d95172a26543ca8595072a0653fca7d94f729e653bca7594e729c6537ca6d94d729a6533ca6594c7298652fca5d94b7296652bca5594a72946527ca4d94972926523ca459487290651fca3d947728e651bca35946728c6517ca2d945728a6513ca2594472886 0xc6597cb2d96572ca6593cb2596472c8658fcb1d96372c6658bcb1596272c46587cb0d96172c26583cb0596072c0657fcafd95f72be657bcaf595e72bc6577caed95d72ba6573cae595c72b8656fcadd95b72b6656bcad595a72b46567cacd95972b26563cac595872b0655fcabd95772ae655bcab595672ac6557caad95572aa 0xee65dbcbb597672ec65d7cbad97572ea65d3cba597472e865cfcb9d97372e665cbcb9597272e465c7cb8d97172e265c3cb8597072e065bfcb7d96f72de65bbcb7596e72dc65b7cb6d96d72da65b3cb6596c72d865afcb5d96b72d665abcb5596a72d465a7cb4d96972d265a3cb4596872d0659fcb3d96772ce659bcb3596672c 0x627204dfd5a532dc6f000d6049cf091579ac0a65ee08002bc5f7db7a998eba098c0cd20062b9ce077710bbc1bb5f6c17f82f70dc71623411bcdd46eb3761bb4c544499d7d802fb136843bb485ee19cdd657d72fa65f3cbe597c72f865efcbdd97b72f665ebcbd597a72f465e7cbcd97972f265e3cbc597872f065dfcbbd97772 0xaccad3f5e194cf5bd50db0612dadb04bd58c589a0189830f1ae4283031d84243714962e92097aa9358cd0091581000af2666904cbac4971f1604f497027381ee292c29cba09c58601c4846051cc2bf39ca21859697000afc61d08bc4e7b45df704180e2c23130001cc35d90301838243941c4d7c6bf3601ec19810c0c311ec0a 0x62c0d2c654453189ce741c96fcde849c4bc15c0ed2541764340adc2a8a7aae4d767724c71d10a86a72b508aa6d62962cc30330835d163886480c62186012d336b9000bb2aaf3761344a9a8293639ac8afe635bf3d209804160dae57ef188b4880247a048020052b037514cbd4dc6fc84837741a5fac507b636d7df65820f799 0x42009eeb10c645b86b82181515b9a448e6030f05a5514052bc29c0b08f4acceae6bb2c81a11286282b588ae6d829617fb167f94981840dd78590219203188618b44492bf1b54db240221502a3a40e84961d9591906ee8359916cbbd4825e0015a7f2b2b81792009b68825eb045936c11e8be93101217f70885783c11393336f4) (l 0x3506607c5416d115ce9420c840b64e647242ee1415c240a75e16ced32dc6f110bb640637f9afcad3f5d9af09180802b93116f9b80d7e462f273ee13719cdc81240e2097b11c0486007cb20c8cbb64322c03a6a2a280a22482142a0c8930708860600dba20c129d924472bff9bff101da0012d833821f1524e790f0d722a0006b 0x14c8ae4c4302e7c3ede36f9b808c5ec19738c905122915816d9b70dba47c34320f9679770f6c2750446be206a0f83c11fcd0cb724b004319039f858a4e3c10148e580673e21f004341a1dcdba4232c8c09abe0cc549301e109daa36d10008134a5b25057aec8f05c86e89514c0583e428483b94c230296513a557c49a164af9 0xda74c3865d03819c90bb856bf0c5c1f1d422017206612176083446d3a61d0317bb8ce73a110bb64306e695141f37348903045494c2df00c846000202182fc01ca85418f9c32e311b4ba056bf750b0360f00090c6c08103950a81a2e81c623698bdc02273a110e484317775eea8793a6160086320527bfc938969f4c08208c04 0x19206a0f83c11fcd0cb72543a420b00431908307303d7858a4e1918240b00300980020c81494d7259a5c5317bd9843e0f077450a102811e94b68b908508a25ce2200022ea926fdb067c5c53991c90bb842b75450800c0e69c2080a472e8343c10f83b900c8086dd2118980001f06f367109087c100b90da7a152c4039000431f 0x33751e5629a3a96ee8105171d422a1b3c9d4811429a8b8e934e06054d32021820033285db068a546770ff2b2f19ecb369ee03370e72fe14848a4bba7700780829b028a7481b974c8542796ec8e62001cc046e91d003c39480449e40890d48249a821ba241b2e39738c905122915816d9b70dba47c34320f9679770f6c2750444 0xc8507b811c0108800b0aac9e02e1fe988c02a2760ad7e1f06657c609c593502aa98236f0bba000408aa208ee120c01401856046054ed12161b40b2a6535c96a9b50dac41db27160e42df01ce7e72c2f21ca88985e323b18b81958307740c9d370e82009060379ef0ca1c3fd300017708a8581f080ed0011070bbc485b1d4c307 0xca04319039f859d4553446120c864e0ccd3722e1d440a2a68033800a14461415c5357fc0e0e44125a61600a88022ef1660502200c3a453475ab091705a2eb9b44d80d497f05344fa5d09934e3a4028a9a658430406565e42e71cb4bca433285db068e4da7b8881061921978552ee99c063282c03754bfc5233180002a9ac41d 0xc63bda000c6a4e22271f72b57a68661bd2004c824e22151f62e27b05e7511f990ce786452011719f332229cecc886463b11d0b02144a59144214d067e91496641406766c9bca3a9305605144a28951085341d790f7191d80c864df22097d8c8456000a48836120a77ced84ea0b084640d41f0823df27219022481e83372c08c) (l 0x8c0029634d2659020eda6c9bfa0cccc2780806868c81a3a6e04be0700c47a48723711b4b308d4ec45b01d5988f007cdb096611cc21b546fca6e138218102173b090d1c1958343364df5307e9b9be204d16e4140300dcaae8f7b60ecc1b86b2351ecba2b450b342b0cdc8708a6c19a1233735a24e2740c848e5108a0544a6c804 0xb52b48c5229a3b07b93e4b5c1f1ad03d27c98303995affc2275ed24c467643f30118149da6403c02771364050762750ef1000824500938810e7276b2eb014415105014904d06360482698182699ce2c4d028d1f842a008130eb08c1a40e84b82733abd59a795401d10a8e62660985594ac2614d4529cc3adb0607ab10adcda79 0x2b10552b69463bca8a8c925585e96eeae090d0748b64d4c0020c22820105623415d8ea053c80ac6e1f8026243b81d70d82273af9dccf883cc828bc4ee86282219794f04834f364051e21dd5b914500c1d44424fbbe056c630123108e825b065872e2299194e925501d5ca265332a198f553ac1c74ed4770262034b1d48623a83 0x6fb60d2080c54075644dd88964cb440398f5c3af989cc8846ef11ce8677120f3703bb9369cc40187242121a312045002d70180066f93a9a02500201088283b8d04f2deb229834a2d2b68175c1a0d4c191de52590c8809e0d6b414dc3f21093050526189ea1022c1b8c9024ff37c91e088c5e83281059034ded1044f671cb5d8 0x429106ae05888594a985b3ac7c8364d4c16215185702be522f180caa351e67b13dc828bd88aff496ea0fdb6c9c02050ea03527d6ae204d185bbe8120c050b3d89383dc8b260e2b5fcb075132d9267fd32894ec050762050f410610164122d7fba9de902c7c651a8134150143a802cbbeb584b075132d9267d0723f212c9e5456 0x3f0ffba3d14e9e04a820b2aea270a511a03f1072010392c2f84525320d6c0a009276205551ca8a5516f410482c9769631c3f0087c1528938e1141c7273a116c1b1902088a6c67841f0233ad7fba9114d8c1f1e10457228aec0adcee475260494ab543b07717906c93b1642944f32700a2f622bfd25ba854c092919c8a6bdd485 0x6836719cde506c6104f0cbd2d8633c4b020e87acbd87473079271b020e27c1930a9c200273038180625c0c1bc28c409eaeb2ef23908643b02810737e19348004012a980448328164c942ba3d01a8a74019018ac8e150724aa520b5e08a4aa1d89780287a0824164bb4d68e1f804d4dae00c404ee6561dd080e74828390d7c816 0x10bec8aff4927713640202b2575d23a6b390011de4ac8138042894c3b86051085346171a035709c10b2817906c819f8554272c82bc8e027e10217d915fc96f04d8733640dac0406030de8c8af23f0c24444522a44331b8bea1643de9675232f9119def3161d84cbc5982c717bd88974cc07482c3586efdf08065b06d058673c) (l 0x41b18763106591bc9000ec07b0f0e8a041d9f2947215d0a81101ada8e45320f0abaf4926c9a9810a390764542c8159206e010fd3a2161fd0913eb79133058d69f12c93c1f83410c25cba9e4013bc912cabeb020f831bec60887482f798bdf792b22c81c04f03da5ec23b0ee268150c3161edaa1d87906c8771340a853c9be49c 0x18d81bdb8841a79b20104e0eeae08e5a5b5b4d4bb06c81bb8002896c4d8373018d8d897666775249137895084229b0ef5e604c2d1b126a510a8a4d0785ed209d78008891077018829de8d90f302213a886de50ca058205341a590528396603d0342d3e3e0132233b11ed24be076828569610d2532622cc43836719c7950825e2 0xcb44554f1257d0e5ab28a842c0760024022341e23a980073025cbb7e78940400425194dc80640c3ec5c5f038c51940f8e0c726c633014c6623c158d0778d0f0075c46e4a842c07600240220193eec60246511039a916619f9d00eb246623c1990cca6663339627db597d88dde963832331565075862ed836f29c1032043013c2 0xc9605604601510863205272712d3f318c4fb71406f3821b10b9c175e604f4132f63422be889e8f33b4905d1e84502244b452c81007005d31560dbc55113d594bd495249bf70d6148b9c3492e51228817f8868a550b00901bf80220600e6107093a9ac091028792d08d049723d18183399cd8a71680401c1c3598130154ab18ec 0xa481489c79914091607c6d0c57a2e4a74562729944f2079a720829c0297f917bc6c2092260fe17481520422ca4c81803421991610d845154c25d90701e2100f8da212c5140220e2366974180342b1246c8966975c5a15cdf804818062387fc52ce4ad7efd11b0c5494c2df1acba4b180f03e42586a4512fe981cc5efa61c67d6 0xa0b719e6e2131d70ecc406360541ed681d8060f0eae633112b9e08f0664b2c5d88826323011058b70802cc8564503081d6cc267b2c0df83085469a41812ccc1848922c914dc670f91a9c1885860c2c59a7018c92cd0580611c0a62d2a918c01690f8332be0a4bb803cc40e002854602e881cc0081494d7260841db14c2df0b8b 0xc31d9091e48e244dcac4243061d50631634f4279d79c416c3870706a6d6a8df918c4209a0874866e2790c8e1aa163524112c8a27cae52329909498c4209a0880866b5ff9c416c3870706a6d6a8df94dc2701292384626e2baa386a858d49044b2289216fcae52329951ff083ac28ac33037f5921021232b1164938a3926d38dc 0xcd8ae61b12710a4fc629e8c6998cf1176c658c921c597c1e43489c95e84499b92597a54824b333011cb080c1860a18cd511a992cbd285020fdca842128418788400cd0579b9b020a6a8b08f4a1409036c638e9707ee5432b1084e1075851586606f938a392fe1369d8c3317e319be29e06d905011108cba80602d955d4ba65f3) (l 0xc9cc3af2d33711411ec4502284002009260a3270f201100c92a41f210da15cc6960042559a7101a8a74f025400290902218df13c3c16bc5b8031133b9af0636c5504f49d7556059086d2c4d08b00f3002c80200504e224635dac2060188e84b82304e7a99d5ca731edc75521f06ef4648fca7101a8a74f025400617f09b4e089 0xcec0e408026fa278a1a0901008df110b0e5de41b2028a4b7513991bbdbd3e31dc346a28928ae2d258caec5752c7c81008df246037e9beceb85c676c1be16e0df849e58c15c814639d0314e0485e14620012960323180c44540101f1500726f18dc1638ceb90add1d3bba52b000871e7317a11695f04c4460d3021d2eb3304141 0x3e2ec8a81a19d48e8620217164d8ef0baec7583aca04da22e4a60514e330bec80a4a62621940686fc3ae90c5c641b4e293eec73e21f1e78a65dfc42e701cbcab8d26701437c90008b68682404b979d08b686824040237c442c3977906c817115571a5362c83d08100348affad9cf4b3058c52c6ef04c240f4e78a65dfa569f58 0xd815f9b8e424933e1be32997d0c140cc8a2f0d7af904e1722c959102e4338bddbe33e01363dd2990d483808e5e212169f0ccb900d4ac08c062012f0e6cf61f8b531040becc8275471666c1186502b1a9b9da1e74aea236cc6065e0dcca065e336086695bd08517010b1e6be88c26fc2e33b60df4b706fd3b1986c856e6d3cec4 0x83838b21f66932a2a095e92999b8f4a2ecc9266823961410e086a50db2dc864560460310d837d2097b2063888280a8ba899ca1764b9258b736159978b1fe287db7b0e0f2e4042419868df442c2a9a068d6d837d3a01719f713b1986c856e84da0f720975cd65c286fb37d15312a483e4204297d13c8a093409e4a0a37c6532c7 0x916d0f5df677346c98c5ae0424022059ff731c589a0189b8d4eca09c8067715181e14621bd37e1d74825e9093c56c4435f5f446137f1a3d60e6530f8e33ea74e203514e9e04a800037e9d00f3e532cda7cf8ae61f1e788a4e4b93a55fa7000140917d92680201e164af83326a454c609067083181c83869c3883b6c187c540c 0xe205928c8e848321207a412532f53e7cad3e4e9086d0acb3331d3880d453a7812a06eec39b6a581a42b7dd0ce26fb38293f8864140909c58cce41a35960d9274a1596668f406a29d03a4203ba19c0df4553bf8b8ce9600c2b70242364ee6e647daca8c6255190b09e93ac13210dcc626102011ccc81981e9009cbc28c4025e9 0x1b3ac40781893e9bae9d47aa3d10a645630b90e7c2e22b48782a92d09d00a641208866a3a00b7c5d317bee041bb7a96fe4f35830430988ca761283342ca95b0164c83ce3d4f00501802a321ef40b3a59906000083c27971c8742092730ebcd4cec4ff3d90502ca91c359604102494052138b9d4ce246fd2a6acdc86fe470ac08) (l 0xb40400a09cf416616741d39d8436fbd88e2ec2d0641276238301c3a17b71446d6842f1e00b2840035d6020486c8028c74a8125ce150ae46320238b438158509bd6a9f40a00120914973d9458745329e95ad7f152aacaa40da06972283c53c85d5151120005d850939048900e43191c1843620280048ee7d02ce966436fad7e1d 0x5b3dc16243e61b2329dbcc4e53011864dcf6a64cc0d0260d655383cb25e64adc9a300b7b6c938cdfe149e00eddbb28e80f12e156876014091049f49840c859817921433812192307660ebcc8f991b76c4601d1aa1504127903c8e87ca0650a81107c227d0783dd3bc9a98406521d5b3ac98224645dc92c28ee1913058079600a 0x4361c208500021d9bb607864581dfac2414004f289e06a464fc431ec5f5761619c2e7763171cfc814b30b3a0eecc9d912dc2e2a2b5af5038987c90cdd0c584a022016a4b4a72010000352a850f027733159a910804110e10414240692241b48e0c200018408025e011ca8d544823bfabdc4c5276f3141ce886059d2cca9d48b0 0x78e42bb4d93edc856fd41984950433719e3121e1720beabd205020158a7e54c9ca0272e927cc945fdb7eec85b7e6c81b7defc2d1fb47edf5b476d1db46ed1bb7cedf1b466d19b7bededb7aede9b45ed17b79ede5b78ede1b21eddfb776d15b44eddbb766dd7b756dd3b746dcfb736dcbb726dc7b716dc3b706dbfb4cb3d6cf8 0xd8cd84d03d09e0020a120348041344a62b62ee13a01e2d0588431a9907762b54ac7882b5feb0037e7403cd60b41e0104340473572431d388727d02ceb73236fc9256807456c4f008c1a0978d9c7412b19bc94062f7aab06d0704f35da297329934c8800ecb28e650c6c97b50b89ee4f3a100b4295894045ae2f73f4d34b8306d 0x50870048047685827c1333197c80660e2687954f003c50c75732d92b4cbc41e428aa11f68300280600e23e8bd48ac3d515b532a6d985629f9451694f8c593653dc49652d4d2d0cff27d2a9d7ac428a921013a65f2480204904002aaa25ccf4a9903c2b1ac1680107807b23413010d4cdc4a732a90ce4b2e2fd55836833279a0 0x7b0031522f5c9c674a1fc408014660073ac2b6a658db30ac53f01c5e5164f9332893c8c69657ce61a7211ad28dd264193388ad4bd12cadb43b4d033471e30cc041a3de8fc4a81370bc08d48782b08a73f2883ac9994860239b30ac44104c46a5b73b1907954ac31b50a940a082030655c47185ceac758216f99c7ac3c51ddc80 0xf5e4da7d0b418293f90501b07ff9222c197732e61601e791b20f1080b00c8dad1021871e221e59421cf83cb038a18ada56e4a91860bde90e2050230ec9ca5e0060eb72860a1c40a0765522ac13200f00ff43cb2dec39b31078ac14f8814021ab9858c3442df018896ab9de48b5ca477a26899a084865ac57a2b932ce0b1e001e) (l 0xdea2a6b84aa4241b3039d8e62c2631d44ce440f46423a0bc9f14541428672ab5cb27c10926532a903684a32a1a654744581ed83d7144683aa90964080145f8020f64b7a9e496449a61407816197b07a66d80ea12c8100289a3d05980e9c36fcd494eaacaa40da130f76511b5a11564a95d71784cac7cd317b9e6b06086349134 0x40121e00227411d8120905488001240fc9b40111e16f8ed441e552ad06202a51b40280400e07be868c3c75e3c890b7c13958efc7b1334914e2f74589417d13c00f1469d788187cd38be0193549309b09b017d2d3e02108480a4063331028f8676876a66d364103d1908e8aa1a209687c90200e0e184c27508e67e6d8aad2 0x92757671b3ce0cf40934f40210140282dce243d92e2aad5419a60d007eb2312030f9cf6a8201f191a35c448001599604246f3ad3ac287985e62e08624344b5371c183acada46140335720b23c6d05c139e0c16b9e0cf649c2babe4221bc81810200e15625e8719b08640fc4ab92c13c08f08789f94799acec066a22c30e5185e 0xc500a0d12151744ecaf21a40e84ffdce6049da18339e3ea104be602569758cc1ad12b49024836b0672e8ad2b81a890b89fe2203eda4f648393809a25684b9aa1896e597f45efe01f20f9275677646ef3cd0144bf3dd1369c0b23125b551e4140a7690321be41a5168bc26e17247c91308818f11a905079ada94c34e12f4af87a 0x5f164283d4bbb2097cc041e4569b380da7f89b864c34691f8b495fcaea60c6b4550569018ba9714b8c6ce0c69c4f020836aae4bb272bd685692c0b31ef0847db316171275880e7991f8b825d53cc17d7167bb214012fdb49ec9072cc38fef5a150c4b7349c5efec922bc48b81051b71930fa01f931da457f3f890a0e31604890 0x3b316640214704104c5ac4053261a408fc6cfe62bf9b6896275f25e97e155e8624c85c3f9d8ccb9763b70066c6416478664db40062ea5c52e31131b306238a4062ea4d4784525c000e6e292c4bdaa94403216406ba92f48c401c80c5d4824c08a4bbeeb9f2fb25afdf551f3c03cc25c108cf111b8eaac1b40311f939bcc17d0b 0xbfd99ba12f49528b81040602139b5b91f80c444622424c3da0010322ee8ec5a4141c005608624788e0fb8d74937e70954fc02119e598279845b264229b87fcd2d0cfb3c515c17b47d9306f305f5c590a001904bcbd3469accafe40825b9901cca3689e642b3ba15c13cc17d716412f9bc982663349850fb8c5eff791a8bfc525 0x742268e41d680311a07d6668d8b15e52c81f4e418f1b196008992e4d204fe43129309fa823b431b337435310009e6a81014adca4c279add0cc069e23e9304f4056bf667d451a80a6a7e62bf9600db44fe29d01a17e54f5b19ec08026b15200ec0a0d74ec840225890c9af9d8cb3367e5480b48762e33689e666320c1e7c85656))
(n (l 0xd087e6b20131d13e60500703710c1082cd58c7febcf0243ef0c881055891e3b79b487715619043034b20405a36c558b7a34002639c7cc0a0370821df8ecc40e16c71801247a00cd94832a1063c6d04a0c546b043d0002233cd47933379038bc2c607a0062104d93ce2010131f403710200019a0adc4a00767f62cd38241e0818 0x31371ee0717c3f7794558133f3b19c4ad3fc89486fcd27fae6898c45070a0baaf68f3306050754b2052e36c020cdb84e3366111033c8018843eb4862ed9612dc5eff095c1398be85ac12ff249b4e071149c1a34aa0902c0003c01968fd256d40400720419c0971ec69ab8b1c40c0a5aba57d20437b3c0166bc2bbcde58c27719 0x8c4aa855118656950c143119c224de7ca2e1fc78ac90e80907b26e2b4fb701f8143da3ec9e660c0288fcdbcc8e4ba1b85780615a54844011e8140c2902c98e4cd2069b31ef0ba6de76d25e90c832ac60c291e8030356e30591e3686e671804750868018c210f9c3d0000f875488ae0997a6934f40543a84066086108e81f03d2 0xe57047ef2031f349e04ff4ac276229f66569fd0e2f7428aeabda3ec9837998305f5cd10a1fe904bffe23c931899ca70b38ef80e519c34fc8349159884cd29a1a74d3c6cc01065b357120c8fcfe0b1c59bf058e00b410f80a089082c8f1b986842051890fed00d9f05a550050c75f0a4d668c32310066e04357730591e19bb0c4 0x8c59cf53841d5f01ca19a6b72ce5a5b2860fa53c67e7086b63e01000d326a03579638b1e4016462f493a21a77250430c8703e0283703121dcc82c8f0011e108b0e04d2a8062120902d3f2213a3f696600679e4b31010ede552f9d4280062cab6c3b990d58f158a014cfc034f086cc7806b54062b4454aa4d094440bf480e0685 0x2b661d8068b8246235c676c618040049e2be62141e660cb888dc4040909809e299d70dc40409076480c00fe3190846020007f859520f17b407fc4628380459d30b48430c5c5af9f3116f52fb4f3e812f34cedc41e3e71f3caa66d3ed84457703690021ca4f72eb9018c4138c1a43a90008ba83ff0786b9152730ebe88dc64ce1 0x423123cea42b2164c970210313832410f52373f2f883cdaa90fe64153bb9dc482c6406cc3b0311ae18600143c8a0fea1e69730b9e2b82f68f3183e7c825e9117a95667fe2143e720b95a7c673b637c25521a08046cc0e7261398ee24430c5e1229c9d98b320608c4a60352186878aba8b2677721923c6d0768800900756233a0 0xfa4020652331e7d56c85070eac0004c25468e34d29788787b51aa5e8508152446033369f6e226bb42ea3f59a3cee44b2618dec8082d883b6b183c0f003063010947d99a1c9ec68d3d910687f2a94d94593377153d034ac52244dc274141b89de082c67e734b4343cf1044037b4799cf90a004a18114ebb206a097f8a4d33b301) (l 0x3d0a190880697c878dc8b3c653145a6eb3b810008347bd1f897928297812f10f13f2b13c113548a61836615888e098209311da954ae30908780828209c29e6d7e5f1475309bf0c16e4844bc48256e9763070c803c03fc6e7ea40027b9f54d1c7b32259e80ad3e1510acd105025d02194bc0e7d33be400f6810028fc1c19900a4 0x1a36c0002401c171ff01018ef00319480800004acd9078bda03fc7a446b4f82668916b8bdfa1539887ea90c5f753ea1175dd8ee64da7014c6262e2293c6046223190288ee7b835220004906426d004746440721a7732cf5b0023c0289b18f8f664674bf958c1e07878c060c7db1dc48f41553e4d207b530810a6de42e2cf3861 0xc9de89749489b805cabc4012d28f4744936484348fb040720c13fd02c78f2baaf68f33a52097d9867ec0419f72d441320390082dac18f33a520978f467cddb95a7c1314b344c5eff99e857d84286c0ba484284a81e8c853e85e4381418f8a054a143381237224d26a1549da2391b30be28182da77cccc6b84160087c4c28cf7b 0xd93b09f64ff40401c0f4a048a7a98baad3f5d1075454a4b7d21c18baaf68f3183680dd290a010bf61ba4ee6412f1658bdc2557d407a102d382ae25a1f240819ff07070c266d827555696f5c1194f9d255248ec6e366073948a0c3b0eee484221862f4119322800602cdc9f23da3327761f0339b91dd10c12c51a4a9caa453f2c 0xbd2460ee4a081c19422837b3bb9df8c78034a2a78f3ed1f64f33a5214021412fb30d058f819c091b912c56f44d13ba93f14fc998a18acbe3cd826a43559ae8b3259a20599109d1a072307ce207142ef7a2b8954be7501e4214281655bb98f158a040cfc060f1e7a23663cb26d3752422d40dc5e57f25942089141c4a7b056528 0x240c09e4020ab12f4424d843207e25f49609e04c443c4fcad4d227863c81790d5281e620b4042008014e24ea7211683c1dbccc400209eea429213d8dcfe08027d734793ec8f414e923db9175dd889e7a33b99d0f9d291da06b4fd1862f70a888e42b201100cf5a673fa4ed016bf6cd266ee3f79e8d4cc78f29f966485ac8c4e8 0x583c0944bc48dde143a246e8293d83098e2e278044032ad677fb3c4d3e4c507a949ac4d87b47d92149ef4ab4436081e2f15218317311680d7ad01202c740f50f44160c93850121da7e22ef3a45511320d3a8121d84f841e0b6381ccc74011209574806a1411603cae551057a1903f12fa4b04f026221e20a4fcad4f0c5da4850 0x7fe3e14408243c48441c153110cb3437282ff43469b380f2104c661970915b1e42c240de01605a240008825e81a000d624fb3ee19b0ac5d5847e36651bf88cc20a2960b286863ca4b352b65cb2a4281d8018d01790efe6af5240b24ca1830891684c59fa95b304ec00c004c559986842ec99827a0066f00d82d062f5a3b4ae90) (l 0xf86a48d203b106d239928e89108311ec293e031058522018151a037a164cd5446ef415389e8a14ac844751501f08d2275ad6320b03600c288cf9b10c797e100c0598106956569104170d08480088e9c22aed410348bfea2ef41952ea13e951bc4003f5103c887df9a04fb87c03471d880a023482abf0ff2050f5a7f54744110 0xafc842b4062d1ae02c1ad24400034241900884c03058f4eba65616213942c032b490587303600c0a8511a33622f72000234118280893c003120150594f531c20e932060161125d308514260047a842304c8004a486aa9a41960e05007884042348e64a0c4acd0d499d28d00600244200c4287000bf09a17167e0301200246942 0x6b72789a4cd6c44821915a3ee66b2a994290d090e57a8e035d1ac496a99e35e2878daca2084a2685a20502128e2e1ffd047d5ad2193902d41998b445a520d1018f916b0fce5f3f2cbe6686166a56d210649d8018f896acbe7e510a0011010afe82a210893b598c343981b3780b4664d7840835813603f0282c5946d9b38488a1 0x9693b17f10a004105508097c410f1e4d42ee9ac2760060500cd7746a12c21403533586fc20d6212d2c1f3ee10324df864448fe24f2d1034a914ce36c0d5ab9c442b6a13037a92f01b05a4fa5112371a1b1a1eb69e90d8043d4e135f2e3cbf2a480065232851900a5694dc0b69cf9d86a89a7e79141d5856b13b4850205a50d3e 0x18b842d984023c998cc9bf3d497c60173244c3bc8ec686d810cc03261ad3e021450718536a9838eda9f508a0e029ba480c4361e645a5867aa3631f08f2c6481da52932014acec36045070a15293dcd326938bdd0e21499c0c4a8a00a436144470011141c6fe141104888636c14d2a416508b2b43e320141d32f9c81900191804 0xb1ca6853a1ea4be300b9921b9920019e4c937eb4fc809bca2e4d14f2c6253445370fcc3088bf87a36b8806140ec0a0018db97ecbe6a7a92021781a29264032458e2a96760500502650850ce404904c4b247a33b02816f2cd24c04a934345a0682d1322989c0884c361e03688c0b02874116e8224ed8e4d5b4669e92cd2240402 0x80a0e719260e3faa4d304be9720b93d88827f126d3a183f16f4689c7a9dd1631000ab099a0b4a0c86c5b4f546dc23176b0143da4f33f0c31a288e036228018908e94830fcbea097016962011f7f88dc15545c825e341914d7e9ed36b0141e67e030386100480834cb8ffd498763110829b87f6b1b24d9448d499403b00f844a3 0x481d06403f2a0c2546be4a5694db604ec00c3a0beea8652084330b42d933810ac911a3b08664a8a706a426bfef00d83160b2bd38490a1cf420910549d06a04d1b9066903d0884668cc990922831702104584382a424aa49168bc831b42e0048841ea10e068ad521255713dc3f58928246560e0504215ca03ffd620cbf915afcd) (l 0x16218bd7a7f22b5f8506e0be6bf268fc870423381b17840085105a01655a06c470190820184156ca3fb100ec723f0a3e68c900c876a80d7c2001014d813b00300d2011313849c0c81c4c31652b486a495da34805560a4a3c84420c47b06180403c92580008ed62110856bae3426260058190408980153cb458d365c3f044f2c6 0xcc9e86c15f32ad45c7d14a272456d39690d5e9f58942ad7f4216696396cc7e2d86ed25b96d8a1c4312c24021782881b11c22878cfec45a5085ff36391f9e19024c068b55602439012ae8ac27a525e03650850b43f1fc20300310ff223c17dc862e5e03650857423f00a27a1a1081847e22641234d906570fc264fe10187a100c 0xb7a7048088a8e013c96d2c244d1b60229f85de0da89a1f67be1f09a4b1904596004e3d4c7083a4c8050003ccafe122ac851603c421383a952e19283d043b0f8a4d0a83a08f81d0ee0080469815042044e962a0447e869b21eb8e63418004b5421b90e16eaba2b092f0d2386720413ccfc0c4987386918b0d88b92f1f42d60842 0xc6a7204a69043f6f450c6f50293483720189467e0a203287c406baa4a72c830122f102100011a0201b0d227842d0dc85a5227fe20e003047fff353128c34010b581e90115292b13b31e02460a3e711683e01958f2c414401ca08a4e3fa8f020413c0ae8b356314353660e0030c5ca31bbffc35191f81a2d027f92152687f19a8 0x7307f100d834a90c80007ea3980c11d1f15e90ce4a67f1695d09607a60d00600909bd1820c1cc45355110e73609062f549047d43055119c022e4934f93428d29ac45db27277c2c5a9d0a042902a1791f86874641084a64e1411588952077e5916161fb8845a4f4e60f929125c1d0ee01603c01855ab0d17cac90ec2407b02454 0x480c058071a632f08b84b613d15829bcc941e8d704422d2c4686a01119c1c0724794284008e94002969acc9a757172ca3a4985043e07f197cf5664838677314003044717e4163c6bac4c29e9d2f8348280fe27f9de8d31697c3aa6178e950ba8f7c474ead07f6b151f0379f20fe30c1b80ea8500950886c74fa4338d2d8226f8 0x62d0d30a008f902e4260051d2e225a3ae4081c3a31d6ab1d42642600cc6807ab9480636a7c9168040e184c275208a722d05632d716bc98ad8c8c822c73cfd84307418c121ccb8269862ea188cfff91a88025cd32213a3f694b2209eb4f3c9a43cea108acabaf3d51ec4a5ab985c638c0fa2225baa294a06248026a610c8e3971 0x6dd22980046e17a90894097df7c40e0185e57e5f8455022505a588d0c83371928ed921a0bd53035b10c5b708a62278504a396a8f60a4817c000b524794174d59e8d52dc722811a00c1c8888ed8c1634d63953a54391a4141fd7ae37a35470b25a1c34b6e8c1e4699c132133ba3cc0a01109b8d0d802945492aca60975e82541d) (l 0xdc3000efcb948dc335b8ce344d231458545d0ee4c26bf5049b5804036514688e4e591229669d68445b3b644573e458444a0f24fa5ee34de02009b38402465842ad45665522060bd2af997cc0e7c85ac0aecbc34e9108c3044530c89532fd2b50901a22cd90b18f0a2044e073143319229a7ee1405b68b303a500ca34c4d6e435 0xb0690aed0c5f04c23fb9048915df648438e40c308ab82aff8066a3224187880855720292106d00e018fa8af2bc93b71563e290eb168592b251669a73045e08f80c44d53737190d15e914c6e1aaad3f7b1ba4dd450d519403b80fc44a3b9c80e4d803c4d26e8634962ae22899430dc84f23e650f410ab507937a3025505642543 0xe6445f00040121318248c1060e663110e2334c0227caba9320ee10e178960d0706ecd0e8c821003fe065d931c2dd1592ae1b502996ac9081695310008dc4f070a009690a9a52b29d11d8480f6048b00d767fc35c11614aaf28ab0718006031d121411056e010455aacbf880070c28621e39814750048b4a8c9f4bf4f966e520e 0x2e904fd430e826f6a0c841d2264285c8140a0380d16c90cd962d3f6525b088c669fdc994713169ec08f90c67869e6a4796d628c1b0c912db46ca413ac4483808cb95d8a33903ae8d117e8633a2a0a00144cdda4de36a6ac3ea1ba49a47f4b0c82156a0d232a5855462ec86bfdd072421c1b23d825f16d1a776d8a3110914001d 0x89f0367705ab740e90b520f00ff1018e923804a28388a4d02806d53689ba8b516ecd0666c2ad23cae3390adb251b39c10f0b92da27c3c83020a133c369669f58b40c803cb295b46a1c79119201ddb07b2400144dd30eba8eda27c34961001b119d8b20a23e6d8211909084e892c0439404ecd3a91ec56034e794fa8496121728 0x3988eef0014a0b6c2c1acba090c0800e00330e9185c1c5116239a7a2aa912209ec8d609f22e26828a5a92e824302003804c045a042742378617ab48a2e1a3b34199b0b1899a92adba569f0048045a021b046b6f09d08991c550d478e9358160c65969a8f12455091844520ca84166811f7a89f0367705ab089080189c1e2d07a 0x218b1123211004000427430ba0ee08a51c5645170450b29ea63841d26416106014512580813000111fcb51485638b52e4758380f10802286715903fc8e6746c624eb6f9255b78a4a7080e0fa883a488b0e9022e91625ac6d2276a4cb6f15f0c51359bd04008f6828a91c4cad49a932fa75f20018b8a3852227e1c737f9b6cb46 0x42384100423a40025256c48320893a3a05ac13e0758045a015aaf23c610b55afc0331b141dc01256a28b80840537214ac9a7d9ad009b03b5719ecc20390f0b9033e4cb56e538c911fcaa9890dda4d03d092621119004c8a96e22022d5213a11bd6891992d08380f11838f1101361503c8282127c0414240692ec1a121c01035a) (l 0x41165be60e24a5b63841b8ca5e49a018158071d4233a9a91512e2a71f5cfb07d92b1878019dd614a86b6f9088fd4a9d7ac614a145498e9840901b8892046010131bb2cb2c4d62440d88928682439aa31749a9f3f3e7320946b1055779713c48310c008991ed4d8405fe400257264c47327c0414240692ec1ad10c48834256104 0x94c42df2e5594dcc55220e053ba4ad3e09be893e6145f34061c5f13009ba86c25ba55f29f23b281200c6171b8a0aaff875e8769887751b8c8047d830e532326051ee208a000da026060002422982052bd36808b7ed55fc2d554481c6e0ba65d02a6ad215858386411603c0d534c6e27af68a1534b94c8051d72e890797f1d226 0xc09e4020a39463b816093e4765824ea1c30dd0473644b55608d5364083205aa761c6fcfce50375988385a7ec74302040ea1ba0f6c9d336118e211dd2569f62c88c6a64b24f58a7c8eca04803185c4ad7a5842c127c750e184bb566289c8103f0de17c0421114490001b42e3eba2245b107ce63b2421bc26d00801c0f7d4d9f6c 0x60122deb742c2edd27055826cac59060df9768bae56957d5a03070c803c42028a07f8dc5650089a7c9a62e965194e16f0374905011a3ed1a81311f94090062f10609a9f74fbe7e021e3baee62d57b0e3284e663c2c9454533b5a0ace58220e198242e8e62d222b16164c1d4d3b948108c811a8a4ab40b18500036c475d18b128 0x6eb37314e0ad7e8ab1815609b2dde5932f0a0242d41a3225ef4d5b96629f2412ed1c48a6c453da82458842269f0598ac425dad4e2d20a03628be410186166a35879c44fda4a36accb59350a9a4f92090c1c012ac1365bbc958443b4d53e5527cc44dcc5382b5fad3e1d6aea28bf7093230c43032611bea42d4001042108c1c31 0x8026d459a9c72b810903b09025a9eadea6db23716940221e00337714f843910c5861cc4892077090c4c8048218fc871e38462e2420a92ad0360006780001205c78461130b388928d0640016b235a489001ee5427dd2df56f89b82aba0607303667455a0004000a4823850111c3f904860ea98d6b4a24441925460038e9ee52d0 0x22bc9c6aec92dbb8125d6166a915061b88865dc086a6faa9cc26f2cd062e0e11220e84931f2bea09263e530e826fb3d0a8111052114ba44580f10801fe21868c4c16050e6c0c5569fba8a786dac13b809caa32efe988c5074d4c5ee70a6d388c452734f9318caf42c127cb39091e4c0c424d6e094733d846464c4140036e15c4 0xe64423b8028358661bdfa22294195520312e04186a9110cbbbea5f54051123b5ce729c5400c430c5d085dda128cb1bee4f407846803103127c17d8b88eb0aec4409c289a795790f81696826afc0fa30b398a1767a150300a2588d3c8865d120435309be004c1a9c4b0a22a4e1358887ea25c4b089368211d12c341a22a9944d6) (l 0xfd4487e711201880543dc824fad2417df2885c3a244e185a8585761631e468181620a269e6004c1858c295c26d9f10443b80208209ac23488ac68f40b342403170000e0274209445b45125808008260345ca4d82d3f8e958ce310e4320b0287ce4f5e94360036a0588b0f458c84a717cf80fb87de25846558c044b3e2c902c93 0xbd5de20b1bc05a07ee10c3c2f71b4d60675c2456099b0b80ac5b668cbad3f88900db970b23f0294a32e89e1f78fc06486e65195789e1768c885802866e075f40128a8d65dac030a01e9b01617821ac7494130f407a0041408d65dac030a01f12e15ca569f58df727a05007801881ef43c82d18943d12786e94f08b4ce4d289b7 0x467c0482281d1debb150e9b68670d26ec4c8e187600ec3796596e52b0d6587e146199b74d765a33ba2da1a46d8962a4625d34421b91681c14f0e4a70d3dfac08d789ee33714255ac0206928a39c5b6258ad508764f222d0f3221872452c31b0b0ab92f01d19b8bdc43b22d0f32218784467271819b2cb8be1a2e5370142177cb 0x245b946e7e670c38410a528f0f2baa8723482824c3b85662f85d929cad6792bb7dc8a0468030160956d71fd6233b8be130de0a01413ee5da2d19e8eaffe765417513a69918bd24e8be1ec9410381f04c8d267df3f11140217a4802c1c4af242804a84430b46c5084966811f7f4dba45076e85ea12109cee49302d22b3e0a7c13 0x437a1c78e498d49082c081640e62e60c505a76d3a040e058c79a11569ec02c15e904010940f4023488a2c9166811f000b99920860e09e944456ee5ad32d644af018b8b717d2d4ed572379957c83814ef62371754c331b95a7d3555ff64c4940c206903caf28204d845ef7810449fadee7522a6b231df99a1078e8845a64a4386 0x70d3c69b3c9fb66b84f702c1286b9de1a6b8cc526b7cd6da9e35f143ecbe5049d2b64ded413f68c1ab607b07db225db8c45ea22ed7c43a5ad7327929125000c145b4aa49208704c89f8784e8871937a168c0120210f0029018f8484b7178803b12cc790fc43a7253a21ec9346051b511daaf45b495c8f22d493430e965ce4a74 0x7e442238210d39b6bcd0096e54decc805003fd0e195883e3f0d77ad651400088ae140928168f71354433d50207e03b27d30d25605b5e224d8db2d258502c5aa8085ac0008b8256e08287207b465b180206d22917fc9d28a0ee0a992d54052fe3484580f00ff6bac25f8063443f51e97397d514b04eb31eb5a7fd929b988cd3f 0x27eab4ffb840334d9a88b5feb08b5f62d521c1c5695fba4f945a42b18088b64280faee834858a6e0c906bd34c12e9a310e4e2645a0061d1c348b68314a3f80d724ba1b87e08a01f0c8c5af704cf4c95788027709e8141bd0f20b46250f846cf525d3c934104971eaca104c8a7532f19be572c2a79083697fc9d28a0fb01c143c) (l 0x5e8a16a90c4872d635c7f231812f1221826e9d25a1154a0875a2bf2130c8706233830c4f22a104bc5a098004e2e403008912971e0015254350d9689c50c343c5082c90f9c8643b5406e4900080a7f49d80182d118861804565170ea64013b21b030b845820105a4bb02a71c48ac6032698044894507238848815330fc04f97de 0xa7b6d8b8283a28a2eb0ba99d548524317938efccf084c74c21f9169969c648707654751b801ff6714388112528f172caa287962b6263e0673800587df2279719fde304ad878dd7a74d345b0b1f0f509e4e0db4eec63782eccf317f80248d46b306bf1101c86643438791b8c8bbb0ce07254322a150b1696026c1c223c048430c 0x8f435c4c8a65c3dda43623719545175a88f48255a7f2638c9c68b9abb280788112528f172287fbe763755ec8f1976950477c9b8141f51800d65867ae03af292acac6cf8a9b233b4b43212a43930876c38af198dae0b1df21411408d028f2cddf2ff11400324b2f9839ed8f850363692cdd5970e5f2bf2133e33029d64937e84d 0xfd9c549bae507e129ed8666b1279193880043accb234b072618fec4b242d0002863e121a90082d179421136809a1ae2645356fed33fb10a9387f090cc908fd4edcb251648ee098e938825e2e095b838a1c83edb2b5485c57b2578ca4e36b2acdb27592ad13e63c6550112fd6b23f5566296b3ffc250c386afb84768a0fa54856 0x80659354d2e240002090649f03ac2af555465bfca8c4364a24ce7c261a0cc81f24601c3bb3e326d3b3a9a7c9d3c6a52b8bad95657691a05217002287fbe69d2118f40a109dccc0b8e07f197e8ce65f06e3676041c27b6cdcd9992cf846e5f22659b2f1abe1b9b70882041157971558181cf0a18938ec05dd43122d2d327d32d3 0x8186b4386568abe3a6d3d2801390efd27e2523a514fcfc64ac7ac5910400948670ab531495c04fc24da71b8cea69f269dd90eebabae100080246d3f2102487803881e6f921014281e2102a48da75f05ea6d2cda3833be088124fc4a25a36d0c3726f8b67e2fdc0d2850ce01440e2079be4b624d62445f94d8101c82c68f6806c 0xeda8c8ed10207bdd15ca07d136be037d7d23560001538f1d331f92105d12e1eb304d7c20e3e32812050aaaa2ab2c6fd2b496d6c29e006a63f0941edb57141eda985c7acb845645334ad3ec98e282c427b7a082e4c801ff7d15f0d71359e4211ed053372b5264da1238a121500dfe427307a2fd5bc0100e05c0f45a7c95b133d0 0xd836a7f92911b43602fb03811251c5266c12c6d612fbaff36dec0d9bec87809ca988da728c003f110048047e52051e4cd31b8bc86ddcc126dcc357e4a45109a6a0d55515615b00edb52df96dbc0a7b6d64e1c97b5f0790d265e74e3fa1ec90e7b7189cc825b92161b672b42c95aa80805808d15ea5008cf5396d8c0a7c16bc64))
(n (l 0xa40004c46c6d735310c8312f2d794a8825e12e1ed748621a07010e0c4670618f44143b0a148d09124872bd50cdec45f545728aa7881182808834284521c1c50900c5c045d5a80a188283590bd800436037f0826dfc563d547e629ab8e9868aea7c55a54b541df1c2a5933878add9f21a8cfd06254d3c7c80651a32a24a852871 0x46736d8cee7cd5449a20ec0b440a2bd47014230926e0ca4fce7b3181516b16c88638a380a1184974a80022405b2a2b90900c46720b01197958e014a334d1c3c408b845000a20119688140445006574414886b0143b0429510512491b804482e8a0c480020190d90d06968a20091c946e4322b4954a3af98a030c9b11a90d9250 0x3600861a09be5989749ba27307254b178c9e73c9f3909c61c9178c801b145f3b922644df2cc5141749ba28e0e606cfb0639119f162dc390fff4ce14a15537a3c8d094c9867322b1de64b87c98806b5bb0aa92e4649d2a91805360e33dc247e00c5b34d534c0923eb06a5189b68fcdb28fe378dc9f204d71a637a1a16cab6151 0xc58dc725bccaa2e4871938e170fcb7464a8cb80a7463f60362a046c4316211442a81c7c88401096e8c950775b8ae64ba4733c750d28d2ec0d60280d8a2f9808423726540a32f4791a129930ce64563bcce324b8780c327988e36e0800b54daebca4340e021c108ce0c35d8409008904130dc785d20296e2c7004201059c186bb 0x438f9540e247f0c22b7662e91cc6ebde8256bd7f434202309a42d4376da1bab3fa812374e6f0ec3ec374677d2fe8c24340d605fedcf9714dcd8d4ff99441b973d42d10280d8a2fa0aac14da04eb3fa8123c46f0ec3cf4aa18b42738c24340d605feb8a301224a8c3441d816886bf2e5dea028c801b21a182b2521100354fc422 0x7e1c9c362382888a002173e2f91b8e6a113aa6aa9be0e6656384534f1e2ba9535c908024002ddd9b47a49f0417bfa29b43c47c179ea4027f1bc2a88510de86805fedc1fa011042006e1f9676c28fcdb28fe51a4b87988c3b76d3c84ae0ce334dd8a39c848ec5486f360158f5802dde47ca47019c376e00890441dc4c2de642d4 0x700fd4f311a142486028c7eaa50c532400201119f65c86c6356787223b4118b54c8024e56e4283b8d0cd8c1a84cebb9555c9895a8dc7555a7cd3225c9cb8cf951c808046194a3030a4413bd0f192b631248f353b0a207ea0505a292cd46482cf33f1451e4339ed46972de384f3378677146250e0286682779134c3292b63137 0x4f0f09338d9a8761ec090bb9395bd4a10e342e4269912e4e4267069a613f94bc77020d0fe4c796157a682274593347348d00b547514d552420b80c246037a6083ea3004884055060ab96b9f9610a14a001a6486418979690a4a994382119c0d88c363d510b69379e13eca3913dc132c74a4ab1ea880e69bcb28e59958f4c72a2) (l 0xbe3281e10a9308b28d499c669ea2734a22b7be5a497a9bdb3e7ebe04ff1fc919e9a8d49c2eb32155bc0bd4e615f0692353e7a3f810a13de144affd9588470fdba232ed242273781c14a27e33d2f61c90bc65bd703062137a4e60e6a0636da060c426f49ccb6932e7725b69885032060730f020a944d988ddf6a06e3aabd2412f 0x7c938e182e1faa2d806fbcc7a120c7a105cdf58f6f3094436e11a20910360a1618b5548006f82a6accaaea093a84240ba53c0e606c3091b0c68fde5682243624f032b488b41120df3a11491baa5e2102407a42d66520218d4db45706719a39a63527f17c0a0e2f508470ffd545cad30a18978ee277e764140c26da1fb6155b29 0x13acf110802816128bfd42360b71049851fe480044206008d32000000c22d3081e2109e00091200202a575ec87a82ca34884e90801445840711f01b36b2316ab12ccdb8a174287ba647308837fe28815abe88ec4121869bfb3d078d084e6fddd32d6be9d05477d42c850f37e63981b0887b857445102b5b4935001119f108d0b 0x83000bf280ed74b014382119c0d88c30248147362018d018e5ac2ffd08e44a5cac7e51c077e7819715625099cad282a843ac4579622206134c1930b9700c28b859434a7e142a61b2032663329049eb230b12003999080c00d904390a400f6e9ca58e01809188635a620c1c381480515092144c000046c43e09749321cc861044 0x77031cba0044b8764cffe460185b82e0249a81c80b007b018e09a1f20638044c1b162cabcb703cf878d48d43d046900a9290f18708c46b861a0fe4960004c004432047a118d5467c2212059d21436f322a019c1ce065c3f5d571562596b0bfff3550b816a8121041cfae9542ffae95006187ab2808422ee0426b010148859225 0x5c80c02064467c320044b87240b3a4286ea76f2051a74bc6e0f9d35014d6301237750c5ca9560306270430652430ac432528546a43111a00241210044200c7251b3dc1b5c4fb83020154d6001abd42abd050c21a95c68d24a43846235c30e0154d6001abd42abd050c292831001235246908187cdf58a3602482c01836798650 0xbb4aa1e15520b531b3c362b286b602108b41970348426b01014ce03f8bd698740a35301828f9062e0048ba1c40e3e7ff3e9f1eaa640f03021b78e2c2e781258104062831c273b28040981208cf8e0c0cb8ab12b87e216489708d31960cbe7b08095542fca658a959d84690e11d0aa10594826b80306cf565000f410f8c7611a3 0x2e23bacd4288be7608317d94af1c08aa2c81e0181bc9c903a01600cb0d17cf115648f60f0091841c24b22a2c9a32cd37424ddfa4266d9a2f886f479629e145772d70062ec4922e199c2f2aa55b21bdada6886d676c36ba8f8b9250c68425b46d70161d86016de5d94be1225c2b292e0cab91525550fb091a586a7020e6a05602) (l 0x50835020aa6b69024c4f6beac0a5f3d841eab097e56dc0c8d819007611a45240a2873cb4ce1823910687e6133ada7d557519295ca3101813c70dc3528a0c5851a00c9d48fc4322a6b89c50a72fa6a8ae1f93a5ab21437c33ca0597e5644b7aa10ea6a17f8185c678bc83257334c2632317a49d37e7645fcd04158b00625bdccc 0x2dc4b1a3f6c19a7064ddacfeb7954f132299e9e819db041630aa01b411b629875e3997c0d502c88779ce0583711c5f1c43387e53d0346a4c1849db4e8b792f8c021355a7e0d26e1ab3d1c104ec0a04680d28b4b3016519eb85bc82c9d4b4642ad70060d9eb59148c87270edae17c3349300b201ce4468c6879496bfcc267df48 0x149f753c6bac4f59594af83498572637a2129a0065118b1080293f06f016346033102d6a367f06406304a1437f33ca2ca2f51f8590af8f7138a6020b2286f4153db449db108e658030b0b1648b350ec1e012169f00dd3176c7271809188618be1e42ff369d0321e1c33029149ca97e919a0a864d2130164841c4f7b481a39470 0xca50e853f0ce4c8210f48670227a4bd1429d8ce3e29f05381b401e83af548b2114dcc1a00f82061e8c0735a5d06156442ef360cf858a6824a4dce700a5eead5ba8f80a66f91129267edd47c2db541373b750a5e3e14d7f20d524cf818e6e270756a521f01d100460550aa16517c9295ca3106a4e1f8065642021e8c52b0a0469 0x8452b0a04691496692610e4d715981c3453eca716cb59eb10a4618bf152a84393d65642be0d261593f72637a3ae1ab3be9565267e330986f0164ea5a3019c191b3dba1ec615004cd2c12850dfccf2e1e431f0a849d9cc14ed602702a40eddd1ce0dd938ae3c08c167f7701560f12e156a1943b090048c3ca14150c2f2f6d2c87 0xd496a0b041ad45774412247a66d289ae40f016ac808c04058cbfe9d318fde4671c6b7a4b02f47201d187288a84260aa422d187041ccbe4e04355174e338bd5ee0382f8aa8810591437a74cfe3daf22460247ce90bfc6432924638c64e9bf3b240a6db45f2dd4063c5367c000228a5f0380a45c5f8349b86acac87a3717c66f80 0xd08452283bcd28a1f9915e4e3444f26d3ae6e33c4abdae6678e31ea04934c3029d6629bccc62a2891e060c427809ccf618c1b3511fed710f8b5a4761200901f9cac80043c080453f210f6d38eef29eb2a742a1952214840b61cb89200818b90f01f9438852670260c31c029b06b50316b05a71ccb293502a598f42a39c6f1fbe 0xeb0b3f941dc3c2b640626310c40824390919c03480000e422d772b62b80112746b01252084708c066f2aa3baae68afa05d98a24c6226aaac9a44790a248d67688491c0da08086394705dc9ffe039cb886c350ad5844351797e71c7f090e71ec5d24d6ce620a8d81ac120d9e91256404613a219a8ee2711448c2ef2a12b855a7a) (l 0x18c438082848ce01a40d9588e315dcb0ebca31656264e71c03c492e98426004233f0428612640c110af2adf19b51c02c270fe7168960e03c4215ca06cd949622ee40404eb272f72153c111c3f738845e05dc0b60216342a21042722db41011361622d872e2e439772e41804410b273b41ccc22387e89ba6063f0631c42bca81e 0xe29285011273289818ea9af672f2e1ff0742169583502081eef1014045cf0000241f0028da9721157d821154c0a1c933c4156cc92227cef260aa8f9c8155c6a2882b42d106c9e0241c8f7748840aa68149cc0d98f27036392e1d012aab79818e11844060bd9d38c6e7523aa128e0d430f7a5678c12a0ee372656694453961431 0x211eaa4c98210c0ad9c30aeaa8fb9361612f65cf2e710615ba808c346756895e33070c803c420631c9772a9ff4b59cace5272729106b48521108001308cfb9e422f02ee05b001486cee565c462e135dc8287887da08b0010a02308822173c9a8c0b4ebb607237d5dd23980c15a25f6fd9df49a83ed0aae3514415a16883628b 0x20ae457a59c8b04e4f851f318c987e6286f8c429212eddc22f51176be0224b2673212b8137051a92a90382dc68427e21d3c01cc08085a300088072c20090f02094610045ef40d0c62f265930e9cc8a11eea173ce05db096480a513031e842cd20e3e26022d49cb8aee40320215693813f0d1f709c92991554304707b308c8200 0xa373422ba565a5acc184695244fee2db0b04a3e041cdad656e23e0cafec42aa842b4289bc3442ba9165dfd7272d890191c10585f071519430a06cc644281e80191e9a04be6b4b1d9765648e8c5ca72d056b25e036115bf262b3f615a56e46145e0725efa728c901f72160361b0167e8323427b23f05d412f34f412eaacb9785d 0x860c2ec8f45088d0c65eb4769710680c0000fc48012d91e20d05c628c29f172c2a53830a2e2c194455aca320118f8d9c0790ac65b0e027203fa57143e16c3f63e044a15a7c28614ed2842b5944de143904bdea0d00b0c1a40288a068033a8966cbe2e90562f4c23f1b34b528c50f5cc6d745300b9415d88084d30d499240641c 0x4a4043201b380f2158cb71c0cae280024a0680aced4ce400d8ce9d2880a562c5d48e34e23f3512d9a6a947a3972572ecd6abea2878359860095e0996573825ca89b4e6986e4d80ea80c5cb73966c4b5b4ab4f810c2a842b5dbcb78510746302b9497d5670d260011a1f12d680b0f42329c03c412f8e579cab382e3ea51db62ad 0x48c9931141ae564317fc0bc9330be2a67ef1f88d064da79a4f424be23288557830213d07600920107250d2296c362f057e2d1163569c751340b42b49e8e450fe4cb72e7c7482c11c908ace2516f28f8a10161e846517c2151a0001250163e14e5f80636840c7d68b71830bb2a107a23631d16d08d8e0191852b5a94fc511751) (l 0x6354b95bce105cd30ec82d50da733d4c16648aee950b795c8a8361dd9deecb26550ae6e183baa8e7338910b50ec9da5345c92e65993a8d5adf3cf880ae2b79955c319459015c8ab58d29da05aa6e3c227f2e638b3f730c65f839ecf1509401ca10e1c32711f74fb26014ff483bfe4f68fb66c55d00ad664d6406432b79c983aa 0x5beb285285c4ae8543b506e33b0eee31b3f3e2fb3d7ca9440a77bb40017dce3e8986b15ccd01815e199c9a2caf642e5f21cc4cd67a330ab969f689b4ed29cf0cca8027e35333093fa286395040438bd622d772b401509d315e4b6a7da3ed960ce4a46356fa5bcd2e5974cf1c48e10542635ce667134011e1650870e516d4dbe8 0x2e84002cc21f51d19415f4b9051d43cac9cbe44712f67393da1cccb0a728060be444928405ebe54ba1160cda12313a21e48da737d961062e6da1e4461712da18790af6ca981187559cf95528713dcd719df420c540e38afe0009185c4e50f9163e4920028af608936840036faf955284ce84389f439101fa3d62eba249f1af91 0x53e71033e19e48eca967cc519f0048046690268cb80647c7cc6157e5283b8c68775f11f90fc272c2aeb70ae18227863e2d6e2780a61f52eb0ea2c394a7000d0e688201129ee22fe6469c22b02583c05565e111adb9de1c1dceb070e14db3281f4e73ae04c3160098c4c3545be8e5078b1e952c670b289954e71ae04ce1525e54 0x3de00127818aeb0c8c500438b58e50533fa8c42fd24257f988125853f5973ed9418a2c009e187449e19943ea2cd204c020f8865f88cd4508eebf425618814093e19e4d2c6797c85503baf88fc87e52e7bbe74bd71bdb3aa4366d36c138223260d45757583da671308c6b9e4d2c950d015e08004082c5804314a64173ccc4166d 0x2d022181011e53b15604d6e839d0313df14b989a58c62e886902c315094610c95c0b2c20fa6651c6c61618802458f245b288542f849e3d067d65878600e4023f29033ea03823ec23a07c44ae6053341dc2d53d1a2cd1868c200930ea635563b273fd8f1c30b05cfa696293e01138ea30a6e2573020e3c42fd27e8318a7fafa8c 0x7ad9b42cda944737f433e310290d0228e9004fe82e0d2a5c87c2423165c100593010413447c00324b34aa4bd2a7f62407643d008c8601c5a042bf9a016ffa92952e4001288fcbe6560beb3e3f89ec096a866adbd325077010c6284bf3eb1eba39a4c80e4d3c85624d0ac6ae6840d28fa659999ca8bf0a62365d0b0407a1821a8 0x514be417373f59a95018804692203904089cc98ce2fc898ab2c100298e011010f3e63712080901a954f2551521bd50ee9f7c8d5953619dd2a593c60d027ea510a8817e8a548b3e7ac866be12cf3e948f2640b144057492c59261a29600b5057e3c5aac87a5409f74d2c3dd3a1e0bd01c49233691e4d41d14b40a50c01cf4fe05) (l 0xa795819691d2c6b65117b23883408860025c2dd17766fab2b02bf6ac900b9d5cc82f5f62248f168f2563f482c19d49a01ec8e82459b336a2054a2e55722c8b2f93a26168c8b1268d301c70b50f49e2c13715da62fccb1950a17959351878c5611900299f5a080b53dc69e03f111aba25014c928066f3d28866c61a458f59559d 0xc08ee241009a714650e686244c20c4421d2e521511a169c902168d8b220510a88d5044b871c10b3e7bcbd44335f296788f204d942c71935055d34de7a59ce0c82b1e4980a5e001a4c8104112c6901c8064545d4983209b42ae95999a8c0023507b4cea8895c88be4cdaba136ce4905ebe742221f4ce2c901628f59b531131856 0x26973b83db916ad2b0a61144cee44aae784152b4fe705133110874d900080640b20396448608da080678e390cd43ca80b2e5913f69f28ce27bf239cf40bd3349873c3013b902aa820003d0000dc8299559467e560f882e4803443db1fdc8027ed488fa6728b9d9050fde6b5733326ab4f81440632cbde9008b2051b4182428c3 0xdabee5762f0175a1a9871f253a360adc2f573a78b04f3e3f91b15a95e4c122698b66995d448a6072015c572015d1225000d46495458769282e4012e01784fcc57424c5022fcfb4b125c83a710302d7be62ba12628117e7a6cb3ed28fa248f168f2cf4ab1e049961a696fccdad1acc2ea0453268cc196cf1489165c96c98c8000 0xda7de85170bd13afe86cd45b34daea6453748dce9e2c0cfd75f94a6609e805c571f513aa00a9483bf4292012b08540e5786c3248a0010048326094032e11fe883aa2540606a32c16ece938820980108f31b2c17d9e35c45d3465867e4183a79008c62b825224e8903121a448f542db9d235dc86a61e5d1f445fde816f308b32d 0xf152ea67f735cb3cbab114cac4052264ea9bc13e4fb8fe086acae578a2df833b2a5f996bafee6b967975622980be067ed2827a19715c0039d9cf08045c520e1018db2fd0533bbd164235f28a00a7cd2643048892754894d25d32061a159e1a8dd2b3e4295fc14a06853a660d4d12440970ff39bb90b6e1a87aab853469a24f80 0xcd0205ad450a7e344bad112bd78b241d5a30ff1878e919fcb825563e45e913a87855dcf473d2949b0ccac9acbac40c14cf40885818fc53e4758baa6783a698799502329882fa448a940cfb14cac000d0a2999f9a8e0d52b00e0b860c115ca507e2bf04f91d62ea91f93429ca0026564ec61e046400a620bf782fb88d5a4485b 0x8134113a1ce3a08db80cd3488103a44adb6f0ba662e1ee72001004e649605cbf0974bc18228b4648025e40668103e470cd879f8e8052d212bd1aeb644ada43f52fa5242b5b2cf19e2ce9cc19e1008a3ca586465ca019658931715c325569155f5ceba7fa239930975010eb075f376b78a998128427ec312a059171cde1678e89) (l 0x8ac2113aac819e011e454cc1941d704f4c212903c8067ca3789c11f9a4094b9afcd8455824cb98e9fbf255a265101c775bc93d58b961a8e8a03de6e74534712a52e178a38c32e9609400977902514c7a4dc972c81a818400209bc5e92422299b4096b4080334e91678e9d833541b7a59871f574dc1a256fe1e5b86910202b6e 0x4ff7b08940350250656f4b9e41d74d21310408084003a2115864bf795581aa49936a8000e16a982865c38128011ce20ca0aa83bf967796a73fa1490130c94c74001499198b9ea58e906a31e52ac750d3e9aa0f1831d192ea24b94e59fa17d2a294a101f59d1688b42730305df5be4b813000c95504c94012f16f29361d16204a 0x614adf95f62e9a54332a7f20fa2b6dd4b506e21661e3bb083d802861927acb965ce2d597c8c003252a00c3365025386c72021560932e669e569f361ead5421fe84ade92f41055075045611f99905033eab200100480679d4283571075c022031048a6612aea38d178151d5f8a6648f2a547a606258248aa4d244b940c5a04c54 0x178cfa0499f8994087ff3c18b0fd10bb67c8f19240a21c6fdab02ece16e15d33a51033ebd6796dd4013d2a0ab86b7b94cdf43aae859098350001004bd661c68e4257fb4da07cb260a80056117e0ebe71aa8b328b402070c58f245d94fa4d3251e7b07d73a59a8d9a421d8103aa69fcd0059943fa8bbe8022eb99943fa040ea79 0xb55715fdc2031f3cbaf60b907abaeee182f1b5b2d407c599de6823738eb9a0efa390512010b01e00016c0fc87dd3ef9d34d46182695067691a3500e27d0572ec4d81061fb24710b86176ceb79f20fc9d6b394177c07990d3625c3c54bf553b16a064264b6a0642759d431758c19a757cdc7c5de30b952a4206dde69d5b429faf 0xb90d2629d92e1f53200908001169480806ce68f991ba8400f6ef342032a4d8778b5069883acf6768309b625c37bd5b45bc541dc0035cac8af94fde4305a9693900cbb0622bde32089878192a308f0fc08609930682f39b33069a30ed86123500459ecbc643d2e33bafe083fd5291610a39819e02136bf4f214b90a297df8533 0xcec990234c5d8f3abf1eda19ed419593f154fd9328a2f58386a86f54d998ad1028bf43c35337a20119a1b12003d322d58237d0a31c3f719d077d48885b4c836489886051ad4c206a0c3ca30ed45b33091a87b65d8b2d3ecd29d041130078e2f550ec40236851fa6c91c640460dd54607b79511726ea1ed8365d8710c177c1829 0x26d99fa1896d33f945720853164711f4ed392cf6dcbe81c1ad170fed96f951e635f4ae46e33b05cb0bad0b0510f90072c162f787279cca098ad1cfe177468d6506e14393f75f6248d2489224f908af01fe956d96f959adf45b65c67768d0a054f15c060db9b50bb3e16dced4f544ffda0810533004862e5abb475d5d9b3ec765) (l 0xabbc4012e338045c57425160051201335b747ee2fa2db2029f9cfd2513d5cd47e6b50b72b82a06387ae72816533010bba6bb302188d458a903500affa6228b941daf7f481871c77c98aa04a0c9201e1aa976acfb05f70008e121d2069d4044095f61049022fcbc55eca38190a9034e85f302de8fa1e900074c2d41095245da8c 0x7516da7554122bdab218a4ebb6984db62ea9f99f62d4bc6baf0dccb2a0802b8a30315301a2d6a95e3aa51f4d02238c81477aeba80822b633ea9699f43fc4d30043429493fda28d3b6ea41722b95083e9492e1c5fb440d98a48b2a115ecd6fa2bc2ed989efed0d401558af33bdd15c518460c1438153fd7486784ae1fdcae0add 0x238b324b0ae0c3050573436e4183b7e8951c97ca01eff35509d288bfe3d50b50659c63d2008dd9d78b87e2507c08a8aaf52b9867540c20297788b28005ee2481224a9ccaeb2420120d60afc6a8e681011c26c3c64002d3a47d0f4982c032023662b1e54be12937029000b50e9cb54547b47d0406a8de6b2a47078c9ffeedd9bf 0x2948afd8c8e7ff2c8570fc0c35e901c8086fd71d5c67b00819ff2a99e0abc846d5e32e2b80a51f20890288b0bad21a8b0180c84b2c0a7b128ff118573cbc246575c21219a44f3020bae4c734bb04714617260541851c9969770ce6038f0e4ff50f6ae45112107d53f6a10b2f8417ec8ea034de4af14f5716a0123fbd28b56616 0x5e942480e5c02011194695243a24daf38d09432ea92e33eba6a33c0d421a51d15e901c8027f25531772c9e95103c35e316a516edc48ea1e93606160c28b28e86a537855e16c76c8b28f4ab12381ec3b8e88034a019f0830591d573a008a92ec178d6240697c200651d401188092266b7d030582d4197952ae320d943fed6303b 0xa9790e12b886983d82d82e1d9cb058025e33bd16a136139b185d4e9068e09decad2e0013057c4b7e723960259dd0ec28286cd4152011034842d2ad3a45e75f4bff43098073091185451a98bb9e004aa721d93de8973ea2f5a6af5f2e894915e9000e485103c35e2d81183c0217e6680b537841245ca174cd6fa296387f1119f5 0x65351bbbe008bd046940037d6f92164068e2ad88065ec387eeed9b9f28560bd5c8045e820011a5beb85901a389c42019c8e58136e61c04603240a42a3cac22c8202106486ad52819e00ea6762906880e412316a78d297630fa9820d0002e2950e3e530461b4609023bae20d06e80037e6861301c5e53896ee9af2d1d54722f55 0xa94edd2e943246d7870814c30235205611651000b8be0679eca9554f69370165d00863e42cd64912902f024083651d58918ddee31db4de2adf2f2940921abc08cb6102d301489875a9c6b529f4f2c17591aecd704784e41c35004b8aee33d8e41c2049050807a998364386fc78120d1c6230d87849160b2acca3c035fc8fe27))
(n (l 0xf4efe6ca2381846d046ef1d550d4a7c35559fd2a6cd3a69c2f939024460434021637023520581d04a6315521888d34195536e583f077d3bd9e08d945183081cd233b691bbec818e861f5365e73471f237a60430c0b611a902c144950c2ea90bce62222ebc51ce7d0a3845fb7a4a7b961bf9decd944703081bbc755430f5ab5da 0x4ca82a92a9a87b6a8a8993aa47feb691033ff33641155779cf1780241d299c380083118265ea83823c0557cb31d37a7943bc6fd0ece6a3ae0ff4922e9d3c828037023520581d462ab83162b30c429a8390e494d14fb1957e0d945183081cf6836ca377982ab942d4aa2b82de9a390c0b6102fd020bae0d986214e43920cac206 0x7d8af18045f23b3918bc7ab1819f4daa7624b069c72c061611fe8ff0a0cdea9df72ac9181c3f0220aef98783bde77ac26a313862b18ca8c37da05cc668560928544994ff77749b5e42bbea0014997ce7ea29cb419400f61fc88c4e275719f123b298c9030400fa1395ec2099bc0a82a92a9a93a84be5c09941852c400f614e50 0xff897514b1bc4ffb3b61db4bc6ad101caa04c37b0298c664c0fc08456d964c9c172f2848c0445a09a100083e7132c6de301494c6f344f98195f9a91c25000121f9c5f03c06cd8ab1e3544ed4354b952e7900c926001871079f80ffc6ed462f1f2cfc6d6317266b7d0effba561c4c7f11004b9e5a2d4a77808ddeeea77ec183ba 0x8104ac7ca7960e487151e9e60e29a70fec5d0309a69912c7d000384e310cb993f913354510e002259db66e1f80a7b347483e5f72063ee66733fd0845ba593eb4f725aa56e99e1219403cc96006614046112cc31a221057243851fe2732593fa10a80ff54dd43ceaa53f0605da26021eccbca54f3e2bb8afb936bf4d76d50778b 0x6041c357e0ea2ee2bcc61c7be9e0f240b74b7c7e109a70c90e9e0b40646372d5b274e3b32193c0e333cd61386cdef2ea1d05fdcb944ca5067f33fe1e00f324cd69303effa5ba60222e944e1c01a82a818f6d964c9b71c5034002ce919d8d647a32ce3985387b93251000dba5274b41937f4f66d43b934d184c012541bcd13710 0xab5f118d1b78d0c68d74a29421dd380000d5a85cfdd0c8e1c97e28d505488400cf7eac41b53d5422718d592caa011143d142fab328144a046aa89484708ba1450963f5a38b3cd267814922fe4393f751aa190d7eabf100e463f0fa98c56e17eb990b1a9e689a3000c0960c76595bd489ff17266b7d0196f0bbe55e132a3631ba 0xd4db8e9a472445801e4a95f2123929004c860113ed10a8b2270f1009a22fd5d2d2bc6a287f72ab440333512810a0f344d15c0604b1296960c76be0afa91b77d903b5a940e2ff17b0ed2f1280a4062ab917bde70720cae7084222156182b97b9194d5ab7e2701b113d7ec3b11a257096185c002c56180a548e4193da51192db39) (l 0x4d128ff137e1c10829b082a60f610c2280b98f998befca72fa88186258cbe425600afb31f12e0861eac2e004c18f86c412ac96028bc90084c95359f108e0f344d2a476d78d5457eecaae68e2212932e238ac478ff9e45000b2280c4072ac17b4dfe865b56a8e4c6ce9a40032d6016318ac300a2a009ae433c1e1b5c84067000e 0xbd64b0894f139ab47da55d0e40e1652b0c3294486a128aec40b85a47e91273974f12e18516209564b3072fd008337947079a269562a2bff2ffa8a1fbebcea19966e238044032d0adea099028ab842ff010aa6f017c4c067a15e233c3e994910b335ab54ef2924b3f40036eccdec8017000a39dd12846cb262119928227626a35 0xc258c6380507ba1c0a01064a90c0020092580a072001e199c951e042e6be1f68b22546b15f869d2180ae3c56851099267f2a3a823740313252702808e0135e20f344d5245b945628ae8f15c245fb7a82677d79d5f4025b91de6af9711fcd5fa648662d497d455cb8391183319a2248628859a788a0eed3ef301794afe1061896 0x68c43d57fd439129465210e76628b98c48050964c0564072a2fd0c9531696bdb9fe5030007d8977494deea355ba7e9901bf8b5592c78dc393ce0cae708422f8f0c5d24ae2b2df840136485fa4b5ac451c372ed4515e3841ca2b9909238f19aff432d864f0e4c30f17819f70803d8a8e57012f03b2505f72038398a91807e87fb 0x5acaeb2432471751fa005d38e105e3a9286af2186771c0b583398155739ba125105cdd098ee62011620c31141c078fc1d24a5004550001c090285e3b78641b5592c32b4a9004550009916c66f5d4bb15ebc20725d8ff5254929401154002466f5d4c0900595bf739a48c34564a8af10066b7f899adf4065d9c42e2a891096025 0xaf426526a14482e0ff9da8a4bc64b045397799ab4c34088a8ae95a046f8e3da1e3cee5966fa03542a35aa5a314794d7918e5238c0d3447e801694a0138cb49526b309a0b885a63110a98a33da9e054968c50154f27aec201182a3fa65a314465a60e585e63181f9959630f25932fa98b0c0ed0547ecb50b26222854791d2d18a 0xf6280f4ed09d84cbc4801346ef88049d5e5381402894343cd6c2a2b81a6a32e23c187c17e1519f10954102bf25854a7448bfac487860142430a10e08387902081cd0b18ba8d5c56acb61989c45e85e5b3cae569832a602130444f00c3749c68a55b5592c0d6c67f16c331388bd0e28c5c84db549a60742742015b0558a072070 0x11b073d2b4b6188084400dc47799c6a7be88e54027ce3db10f550501c804621929798c345b075e192c0a89625e0e008a41d39a0eeb25357901c8041f00417eb90e802500f318c062a2b8124b5b8814da4d5eccc42af5dd0fa179102885c008aa00b3e1a55f3020c9602832ba7034387741d0022a81c834187b52e268458f8de5) (l 0x93a64e243b13cee333d6c318aa2bdd643b54f967d2168b9fa717a9e105e01cfb056260210f13ce600cde813420295501700b383af0daac960280598a0fa56e200bc393912f37800f1540495799c8944a1a782fc2c8f6a2b8d1e7e14f08753b1c15628bd880568903939124f1e6b6e5d3c0e1474a5a314bd4dd661a538e105e0 0xa7182fd710a9aa56bc05f9ca2041a7b32bd65c00e3759c70a55f302586561add3830d112a203d069d8393140709745761145ec58a44800f6a17034bbd4d5e61a28ae08db88e099830fcaf82fc2eea519f2cc3c45bde109e7f2687f600a5b02170a44bfac1d19abc330912ca7039002f3cf63e94b85e00b0aa02400c94897f593 0x13559a98917f797ad6e23c1e60d7f17cd7ed5672d99467c705e6011e4c876413213907cc2e7d561829627a1c332bd899c83957ba2b97d9230631bc4806e5693f07118c9bd8851b529a602103b41532635089e0d36525cee40013050025f407aa8292cc25004702423128445a1a5d2d2bac3b57a9abcfe6349b26318e685cde6 0x68ca55640af9d245fc40840a82f6c57af3531c24b50026f3393100fcc5affca500018527a4c701cc3804a1e418b5911c98c865c3846111e8f0075a1006c885fe20f521dbcccc2202848c190452f2580a0cac6830e4971f180769a031d685e8b4b833d468a90666180ae7e823096a14be9f4553b38b050314144a1a1e6b79515c 0x6a004de64645f82352502580936256848c044004994aacd447b9245fb88f021e80a9ae1289660480539a1681799de0c05d8288d4d9e447282345b075e192c70015178258a2d401f4a17fc5e03aa0a80018b5085f28201f8a02389e079a8af5a1818bd2e4c10e123100864a8c60661042386418b5270b8114bc0925ad844030d3 0x2cc5274790ca151f65fe5073e0830d17d5088fb85732f99e6880468a3f5bcc7392a415d6162d0be090880729808e401b9f866a6fd2d00c837992cc963d688d5160643fcaa00241d556863b44529d03319019049c2e0452f41510e930006e011cfc25ad9f57e9640641bcc839e03988c8448e5194aac815d447b9245fe6a63849 0x635254008861240007eb31b90b810a0224acc85d292c84428f10ccf40817b3f114bfc22d6abf0565524824f3968833a3a13f1b400259f64707d8fd1a422fef4d9f3f34519c92bf00b49d60073739c1ea8c4e7d02c8b8f1c75118016d11e72009710250e82446b527030b4c723413f479c894bc4f1c73b3e116b5e55c8c50f085 0xb5587497e42858e028ffcc1fa31c9ea25639617898cb7af7a1cf8c7abcc37f14b905aa49b00ce85ca6e13589e85f950077796f9245fd74400312a169874c0284a5f63ce90148045e92d10674742fd200119919cafd30f93a0652b0245f805a4eb3939d1c08f5848c25a8cd310a161870eeabea79c30f13392d01991a49e73de9) (l 0x295f8412bf4918e0103572a36f1e9f25c8e03801c505c04bc0030f97b4feac40519f0abf1cc7ab815f83cf9010412c84e5288c00b688f51010b8800825003abc9d0bf8d704b74f5104744a3d442d58e438a38185a3413f4e85f95007517fbd0bd679139f1f14c7abed61e3bcbbf1143cb3efc9783801d22dd064db909c068cf 0x4bbfe501b5b6719947a8d3246050f7c0f6452d5c6a006c464f30d6c52f3a0d52ad8d6240420397ecfc87a2205188886457b2bd10a8bdc7844f518020728f88f1009e7000b06304bf5e11e8000d68394e00044b9406f5721dbc44198909dc012fc9e80ff2c42403aece004e80607a54b74f61ee5054a55b5ad4ab7666535591f0 0x980c41080d776130e2124490b49325ab517a5dd2807352e9d7c404f0e8aed02c970f559ef3af06a7154000f8a8026bd2011afcfe8ff028a006e9011086a30559c04b92ab76f069f6664aa04ef361622d022cf5652e56f0e06924884c728e11412211941989523e4330820c3e7fba33e97ad24c1e9ae5eb0ad406dbd4e22cbde6 0xe5721b94c5087140d39800162eec04d387e023ea15a5e0223c2f34dde51e117f3d10dcfa28ac53041cab32403ee90e90cfe7b0c5b3062f5fab538623055764ba50641130097aed10fc5e9ab41917759b12d8f5b86ab47e80efe0cbd66b593d5e9790e1ff5467c02eb63751c5486eb283949afcf407853ce31921c6841a59e0ca 0xaaae4a18207b86eadc40019ab4682814f585ab4f6bb9807a813be71202043d5971186185835b9314f699f621ea978f6780038c165d0d66cb8bd9668587bf883011ea48ba805310686af06eb5544624e8d358518f1407f1a8a4757e10c9b60cfbd8e6a970e6ba2743c5788385a3411c0670362e6cc007a72f0a1d7c487d320d0f 0x406c77c70491b0d88216943c4614695af5bf24c20d2305531a9cb8c924b884c962641a2d4002c9822ab7186e30f5f113a1f4a22fa870b198002b805b274520e30022e6a0497b6d059c394a36d6381fb16986ca609c62d4a90c2a40574c03510d7e828e1ca2c2d6ffe864fb54e0836191aec1bac354286022c9703934d47c9108 0x2d52979c9111803386877ba834be956c6b73fd2103201f24f9471b3691018c6aac450347ed36096a260a2030b12abe78e31edf7da53a4a760010048db6008f381b5d0a11b4c02f8bdbed4a6693a325a90938d524715c600c7b62eea61c62569f00c8064d10076c835d11b3dfe95bcaa70699cb0109d01108340010d96775bb8a 0x1014a56d926c500de82c97f70e9e7130136f521fb2024e787b92f4aa4154368006b40840a31f21aac36f80b206180d1c43afe787917f3034a10e3cda82f271e8dc61864db84da2ea2cec92187dfa7fe23c24d142479826c3d986bd23678015722a99b5e026e1c72ac02d19fb2c9d0c6081e6102033f6e412346a23919882843f) (l 0x8f0b9830910375c602c93a013a0211b6c019014f381b5cf7b805f7058cc67bcc99adeb521289aa8d5847d5c632e8093dc930d69fe5080c40fbed8ba2804403274802672c0731a1ffd1a0a904244617507cb3ab2d4235d915586a7bbcf759483008092682000c1bae71ca1ed8ab69ee70dce74530d3dc61b8cb71ee0810515543 0xa86217915ed60575839d9d50d0a96603effe8d0548212230ba83ab001236b0b94c54104c35ce1b1480a1b8cd926a7e0b2b7140522a9efb01061d3dc16dfd487ec8d358c98f8b921d7f943dc97a5000a900c968006b40840a3ca1cf08005274e20d358c902ca3880c3018ebe84384ba01ba58d1e046fe14b3b24861fff1bf49e5 0x2901883641a3e068b51bdc332472511c490de64a83ca17033149cfe40d28f31abf490274aa0dde3597ce46eb6925eff798a031b53801912a12622a1906942e06766110861c6a4ad22313a0045e95d141031a101f40dd0c91e2c6488c00081ff416aa1c6488c03481c7a424dbbd2c246c9259c207f3361c03b2cb8c3a18c1b48d 0xea183530c16d8f488ac65834d7c9fc8cd4d54182170b940cd868fd848142e4aa5f13062fed27c3c0d3fb2f858aa08ce8800036d9099f21f30802493315956c6574d54325762011e78e169f071c0ec4ebc43af9fc80642e7da45d401db648843323814840bd14bd9c0d881a46b25d80cea10ed1a94b4889c596200acb954e1720 0x1c8b3ec612056a8a45f97e431d106f61f3fd06393094e5fc35e8527169705b6693051697189aa9010006dc21ee80e6700f8bbf932d9233f5e0c7a91b70dbc4165f39f3c8dfe19926129c80252a492936e9aa014a9466481ab34417d8f8827a516367f260aa01154e1a204107f41940920f1ad5144874048cb47a3117d6e91bed 0xe16329929ce00092483819a06546e13c3056f3c44af59319050e0e4dd2f680ffe8090cb0849b27c9ceb20d2df23a54f1f2346265a544628419d0c94802470306063c378a18787f760a2a1f3483bb94221300a011130a3c8c4c2c7ec39213a14ca066c8670c40f2c2541672076c7a32599787c7cf8d863741c5be5380b741fdf 0x9790e6c139c1e2c80316ed00030895710247cbc95173005d200308615efa24c25df3493863108a5aa18e843b699fa8fd85b3894c80693a90c40d15d07ec01dc23070f715b0c8e0c7480dd838cb4a89933262f958d9fc84966c60b9be68d02a3e11b31d24ec44930c480072847a6222009b1515489a6f56054033229ed4ccc0e5 0x260db61470a37d0203f801fba08026d7384aa90f9d92003c9f374286173df1eaced648ac8c7fbcb66c609c65090cc50424d6908a6693875fb49ceb0d4ca7a840932b121d00f62316128005f331affaa135d11a8cd5901c00044f450910488e1de05c09b7ce2156097ba59a0271f596310abf696ce263209a4e11230b89a831ab) (l 0xaf924c31d09dcd0632ec6d39ba4861fd005e22b1a4e297f0215efa64ca7ae428d361232f1098f08ac0048105a62061938c2c4f440923a2c41de055be915b97e242d30f9894fea7714394002d29a4c1940ac063261028fec238d9603da842547d0c43a2392b923003d886735d2b8a14266aa909037223300030b91980419f3f0e 0xc3f313701b988e46e2bbc121172b7d2d0c186cbe8e91cc5862d7d8371906b023c1fddda954e8838fa4a32313351aea42590071b6ea4662d5b75e2888548e1249690b9868d3cf688116d417590615b25c003092843aa03bc07238b86385caf09694f0124767a242e60c0f285c87d4d6400389a35d0788cd59000873d443bb441 0xccc88c0008e5ebb8c3479a340924c5c6457553b71520bb2bc01318bcc346202a11480e560081f2467c7274dc7403a2100c765771eb8eac7e2322a009c5cd2c01dc04783fb164f644e4fb8cc486ec2d9ab9489ba011944b1a6f5461392b1aa07921926cbac3f1a7d3d862f00d2884c0935d84467564764432d00a6cb0c431a76b 0x330f1890800472768874823b2990f6475a274b3025541af1b37398a09b0e2ea30cb36550c3c013956033de0451d008e3a705465322a1168f08032099174a847d5c395a863ea6d0501dc019b94f6864c377113f40021fddfa8c64b3635c6c8f0801208916cc4a7fb206993cffc7733999359294188e3447840010408b44145711 0xe8c57134fb380921e2198883154061da0e6e40b32790c37f921a6fb86bac1dd5d8d81528d1bec6329f01529c4540ae5420d935935e46cf00480a415386a3392a838fbff20a2b98e6e446008472f43c64d3191955b9cc504b37d7dab24b3ac9dc8df2c506523f3107cde441adf5b383e101f50c96569425d0af5482ecaf005463 0xeb1510453d8a63142c324781da8901504a7a84742f69483ed64d9ea190d48c63948f00adb8245faf483f5d1c904f00ea4d94c51e3ce4de64de26c306f1062cbd429b2d250e3ce202db7c1d48548bc23c6b0917f63918f3c25630d4f922878d06582a21dc7a6476000793058de46eb229ea9abfc3151000c4049d60c4cc42e43 0xc401ff8c20a35943860b61989c46c67402396dde69816cc30e21f6f33cb6321fa370396a22f3ca6000a53960889972e11712e9ecad00802612ff78fb440370fdba057a59de06f922d6861f7913d80111b880c6d626e2182907113aa2c28d71757c100f792251440cea5b37b115f6ef3eb14e162a55c298dd80012119117250e0 0xd4b2b0e1231e792313a1e8e3a387430daa92e001bf48bda10fb68b92c38080a7a2a18024b600a5324e200ff970fc440391099ab58f3c7dcd2210e0002bb948bf1a9000522a9709e4cd27920e7e1c039da385be18b8a30a95fc08e77d922545e473761eaf22984e56159b48aaf9e0004b2f402399b63204ba57b00907e9b82649) (l 0xe0640d3e396753f0e9114ac4f04a84d94c505668e5f830b07dfcfbd840f1087ddd669016ece21522b1a2a3b050f2ccb8fc389205103c266283b884a8ba4d4a718346cfcab34f4947625ca126fc240e2b52cae5f2383e536c912b3794027c2019000b584072992c40f205585ca8c8e15a4280467c2abdc8c4cd274b5cf3c0052 0xc1bc02c872dca6b9226ad1e8e5f8b045e29b384e8354be633016d1618e4b7386da1016986782661ca58711421b9170530aab9190c59808dc86f348a9557da25c0d87dbcdc28a4e0590e11b1b9488289addcd28e8e5c52a50f6708473b62e8180b03c016e9b298a0e66061c726b2023ad07ac5c521439649d890ab19410056dd3 0x21c450ea6c6d00c67e6d8414e549054c5ea9f97421f9217e4c6f38045c3558aff8fac7a474f4a447376fcc4161eaf22b84e51b48dc426b9316e029ca3a59af43cae8b401233f4820090c359c2019566c03330bc78d20a3701231686bbf39a4c30f01cb743d819e8146fa37d99301fa915172b6f3389c8cbf1e3dfd4db548ae14 0x9a4987da033841b0d77032049030df86fd2326dd2e9254a1ecc5d0b0c1485fa07962849e9270320017ebd2dd995efd594420efc491b3eb147cddb0f0a7494013a8a3c1f8cd260811616cb8e25598d9c70d349c48004793fd9c0c9b89fa773c4cd4b3661d870369254af25dc7e8c94a0013f3e948e1e8c74a62db3891c8cb8ae0 0xb84b11e07efd6412e02c97004d8de1e9f8ea2a92c9c4c003f39f98a880908611d8692b5c8eb64a9b92d136c9378170c1bc71158f949a49fbb254b5885cb8556ee88252afdb9ba0b0f90ddc0012548da46a111801903fdfb35e4a01a79918039874308c1af69800a438d70fe822fe22aff30e00211d5c0b6d4ad9ad2a8049ba0a 0x8210f600631b87ff593549bc549d1b46baadaa9192b8a0004fb1e4880aa0b0c050ebe10cb20ccd459f48a48206a0c288024a8401918c0ff4389aa857a33eac8714c88a5d2780d94c50112147861e00124ef92111381948c8e096b08a63b0902889b48fa5c63f4105480840422b14d52d1b50a88b5c8158ec150b8447458a8164 0x6455be246417012fd68ab833982b6113d8287b4a6f23f861dcd2e0fa40b24858a0e02233bca95c47e4960ede5b83b5bc3898e617963f270150c0a32202a813bfb81d9db111d8c0198a358fad68ab8339bb3dc2b8d68b0caf9469291d00664a801a26dc154a2aaa2144bca322454e615c44cdd9ee0730b8097c7e465705450f08 0x49b86ee0e1a31cc44ed422700c9bc68d4a37410f4e55cf2367861e7b0082069738f1290c41e2553205393922a4840a524520ea7b0b22f49b8aaaefc0b846a32a51e2a8701dad80a5500020090e00518b94380d28eafc87f00b0fa43b9bd263caf22b81dec3b780021307676c447633f8e1ddc053b1f40aaa01b91b54bca32055) (l 0x127f5d2229186e24043bf8014055a8073c718df13d3e180746e14690935aa3f81dd099a09792632ee22403c288e5a05395c3fa67f3cb1bc8c6a5e58c65a42aac029cae2075d1aadc806a46245fe3e8154ae3766a85615c632310adc8172175a38896c52e5700b31fcb043f24203bd6e622d9af0e402251674a03124cf9434dfc 0x652884490088a6109ba12c89f005eb367de86171174a3a592f00010a96580808025d6234e96abb80396f9341cb24559d4b16813c90700e7e1dfd2221e0c9aa9e8c8c994b81fc98c7851000bfc6994b9c9e8bfbe5f52543a5004808866420a04aa4bd4e429cab9e466d224c8c450f46010a39e2655c5965b54fed8163481025c0 0x9728062de8c7a31ec6468d1634a1453020abffd4a47909ccfe4fa3f4ff0bf491c9f4df5245f4c0e7f67a419452037c0393891136452561be72c210ff39844062ee43500af46aaba4421be5c24bc0a4c650385c2fd5bb9dc5a5845900809ff040322984467a3a110a923c715c6a5dc8ca50e00af120aba4df00e018f1020ed386 0x855fcba44ac2e06690cba58481008098a5b8aed980840074929be4e85b153c72c219178ba5205ca0059a1c5caa406f9ff0ac72c6c52883ea5e3aa44514c2781b908618b827369715db301485486ef2cb031f4722eed0048bfd6c9a003040b6aa6f82930a6f86b37fadd2159fe4501cea2463f018ffa90188f0e34514bffd23ce 0xe3961782051e3d532d123ea5e25db30fc032f57cf93e81d248190a7e9d200b75664f01e45c1c5733480867431a0915d219f4560cd31b00c00a49b7c28a406f89e0bc0a4cb511f58833882a4377d2c44dfa19a4fa1206492003a4953896f84cb15f9584f1cb08645e2e948152943c7b2454cb448fa97800c8f160e903c8fa240c 0xa09cba5ce4a98df09e6292e728f02a53696510e1e8413feeace7124cb24900099a4013c562e59ff35caaf58041291a002248a2b0d9fe480bb01c0304dbd969fef3f49200d46f8652c289444f02932d447d620ce217768023779f4bf970ac9259440111c90fac5c87d52b032f452063ce5fea6332ccfa3f400cd9667120119f49 0x5c24d00a551b2cbda0ba6063bac9d0f884e02b0a3a7045fb7c17f6564f4796502884463800d5118a106741e3d9ce424062017e4a4b10b881e6862eb0b800462450a40bf18b74f0022fff844468a7823ecb4c3880444e5ea9944057e3c8d124841578b7aafc0024e84875912a7c90aecaa1c1d1200144ad8e94e6444093affda5 0x555c80266198804a1274399291ba8012772f429a31027492e12687ac0220291f5165841fb41000ce87f440618ee15e86a6d0534194a2462c87d42500e018b485189db3964db9677606a25499d591a02dc20a278350ca4cea02dc7706ef004c94af4221985a7492e126bd3008ed040323519d5761294952c8d12087930f16010a))
(n (l 0x609c3b910317b1bf546c25082a4f540356fc2a4031bd4844e071eb3eaaf610ff7215bcaf69f9526dc50f9582936965fbe88957d79e48f2c7d97dd600f074e03914e8e3f4a446a0ee4f10d882e50f44a2041a4170c8423ca55c91018e7f86ab30197c802ef29baa986194016631298d20c00e58dc43b0bc908038001159919da 0x104012142e919197a513b84d4c805c703aaca208d040222160638086682affbeab8c6ee111aacbe168db9da936e019dc8855f5e4fa1caf02ede76a2a50f421a05bd4a96468ee43c99d6018601325c020dd81a921a24d08c020f34028807a31d0456af9f080a456da8e6054462849ede729390ac60ac0d41e5def1192dfd9032c 0xb34d1d205cc3f8a5010e50e0832724201e5648cd004a909519ab409964d67f79004eac43a4ff09e52c4e13ea8d7e142e911b02844a2871a49f2513fd4c0dc86f418bcc466133411934d174c36e094488204114215d440e080574ff228592236b033c6ea256a7f8b8ea04850ad72d8be465e9870b30682001c95298d30dc25565 0xa4c4069b7620016ad0186acc496e60dfa2ead21581988424bc280ac1900023ca755bc1013b742212034c3cfb0440461b88f36341403e70df8528bfa48c90f2e4b3a3cc96a600aadccf4c0e403672888287441b396923b40317f458dc98e46609004bc60192888025c42c2ab301cf340f3794223002da20005c400ba0104a6445 0x4425272c489729563c8405299210901860c95a88ba128a8225575503d2770003379004c84df48047304e066e393280cc8026795e0fdcc9aa62e4b47724d41d9bc155202f502446452bf43f42bb8063ba603e942124ba65dcd85f8d4808bf361000a648424a43655805505203ca92d5a05606621097344a9da488c2d5c87a3086 0x44bc6aede5071a4ee904482648144a395601607696447bb40862513f6810358a08d144aaf9e5544e9942a50c07e36b5a5cf093bb78203b4fe47b70f664cd62a79aeaa0f5ea2090ae7649cdc54db81eac3fac9d02036b6d1406e10156e5431e9d6e0101b5800aee3c278d7e31b1ca4045fae4bce4012992710212a70c8401080a 0xf0a48cd0919fc2100892ad3e47af718815d0298dd502780333b9812c92334246b94a233f8420212cc7bf4f84063298a24955d544e8029e314e142b6f5af0c4e8062923342467d66e2b8fc4435781784069b8420610300698bd660db89233433029f23ee81ae255b98b4f923aaff8e3a079c8c2b39b100e0470a5f9e927b46fd3 0x2a38d277c91280ce38e826493cfc8079c1ce4941a0a90434b422610b481c62f41936939a9819ca07cc0a8081ae2654997304b2161cf893fa0a104880581fa067b284016d165ac5126aa62e56a000405b4c031ee063358aa84a2c5cad4d7cc0be36b31ed59f004ada81c61f1d3c1e2b037c3e1a8b2a6a06d9ac40b68956bd2cca) (l 0x81f778206b3959baa6f20299e492a93a864cecb6ca7666a4b2f8620298123d4933102040e25c6ab0b9803110901ff9b11eb4b3b4bb283dfa7e29d2be3272039c1338c0f5b459aa85d04630ca77009204136be4216582acf267739b12cf353c31361c002081b980590559dc83240d203910956607f826e2b927a016aff80272af 0x7980f5989069a1090c7221fb403984600840ff6dd57c40eb17401170c4465dce9800a013f22cee73633f15590398fef57fff314b7996e6496ba14b8d7f1d414a5009a06795568b25a1ac554016d8c95a9300023037803330dbf8e3be81c61f1d3d1e2b037c3e1a8d2aaad600db452c5ad92accaf8e6c48cfe1893a8086a123a6 0xd52e2687c7162c547720081d12e0fae7f4843f21a3650d4591761d6726111981e23121e6498f96a68d38c0522345668254a54420ce80c608ebfc412d0bc80244e34d1a899c921d3f0dc03e9b8143a28414f69f3511ce487481fc3a3040f9e1f2c2b1f809db4c981ec6c7dd8529510e8021a3678eeb9381dd35608e96da35f9c5 0xd0680914c0ae554b574b6cd6af0c85ca0994ae14a083790a983225c00053807bbce306b1b24a000001b7e8bd901e6408942365e7190cb87e90ccae6c620290080264eb5c926746530b3b88170121bb84e0500002073ed57566164c45011409462b09300c931bfa3a3200d87db5ecbee46a2ec51b2f3081decd9d111480425d71 0xe0047c0321849a5c3f80643f0de80a46057fc326c21fa81d2a097a7aad5f8994601900846eba28265aa54e925a6c214c3825cf926f981441c0074e90d02b900ca504ab3cc520100008878ea9703526800768b14fa590970a040a4f05043bba395262d482a50000c4ae6c620956798a4020561645db190c8d4f40525404f19b18 0x22a4e13fc7000017781711821564d0035533124953032920ba1dca2504cb944e2f03c13804a174a849a97052787e010580010b807d96458aa4f046a701dd14a11444d0122ba5424d4f56cd6af2375d14b5450fc4cfd30517ab38df23952f00b10f0c5200271d281b9dc4d138b28a0018d02733a338a940520002803aa5e11a04 0xe993e80ae807be981c5abca15095802197cf57d79535ff50f75dd4609083ef228633f34cb46b021233e9158661cc848124ee7a67d00a20105cd4a1002b8079832685c38c0230cc39ff0093e99f40288dde10f92609d8642276f582c91ba6c214c9b70701a20c229662a56ead3e061034cd5878589403361cc322d9038f7a4c05 0x1cd0c565579405d765830d4cc9160e47e33f5ae2d0c4997d328600232ab919c442e3267d005d0cc80d765830936e8c9143e08b0ceea996b06735e84c120aa7eba29743d33c89083d2acf314807d8ac47647df3f5fece44fa658c67e4915daaa6ad9ad5f219910d22f2e74e301900cd4240b306f6ee8f606e82558a45f89c2fe5) (l 0x71c0002496d7786c2a1cd0c4266346112421b50e6377825f211192d1bb2c184b9fc4f933a717f98fa825cd8bc126bd0e7e4154ff32444ca26a14202cc3f1af4280900d327e99e44841f221a25000c11e838bd585c24c12f7d8f844de43f3b2b4ff12a45c6216894003b712514aa8508932e91b24252a82662a5cf91bab8a6c2a 0xd1a114f02912a6427be4013bbc524a32d0da64629501949e052310335826ca629b2557552405c60dd6ae3589d20c9e8267886a555607e4fa302d6a6b028c9143ca2da3528eeb5992275c02dc0117884163d59c6fb109943193d744885a189bcb2b4bd2a67c095590d1078860141fb09dc9e512a6c93d3f80b9952b090007c42b 0x953e24dafa28fd7411f60e8857e0044ed52a85c6d57955f5023457555104edad5bf28e1124b6bea9b2acaf9a85fb28202b0108680700180641322093208c07de2f2d0268a2c08b7b056ee80788a839b0f6429008514f7974209f66ca91919009c6fa9250636c9baf2d0253c158824a06e65a000c904020f8004927a1922b3550 0xe30b119888e4192553874d0a3f7a2c03287542a0447bad3c1112d2a27b281441320a13eb01880a4432311328eaa40120a9939419150b20a00aca1137405272c4041400008c882046a4a02905749e02e025f69a4352c5b18270681b334965892a50456043f5b9c40201adb54a76993a550b8daaf2abea0468ae80c5c5b088b2dc 0xe080ff0d400bc3f98fa52e1780a81101aeb2ee501380ac852786c4052088010d5a8f893ca202a9a4928d7d427703fd4411503a07c30c4b90a9a2082240ff0024317058500564293c3939441150a72080004a0290042170aa03041c00613b825e0112194a2803356124c566b240521a09cd8353c5f95361d0540034c10288124c 0x6f51a9d490e582ecb720535866566de307204bf2c3a7968b1480768e5b05b8587000859a2b2af20e034194d54815d7c5114d12349070bfac344afd735008c16682bd5312a5f46e8218ef0c15608fe0a75f2add2c412477a6c177a2a60e957e1eeca500b80979e6290080004d035e9435ab8a9ab273951aeccb8828cb22883419 0x8ef860ae855a20adc0208ab9558cbf8cc88b75081ed56e544f2e0bea128b87524f6da34ab54a5a110154e8c80042e168eb90202a8d2aeca39862ee19b0e486a52427718eee346a500525eebfac3661961c23678024b1d75501083c4d322619451915f2b125d697f928a692b2121eb0b2d8bc8e92a522a20893040861c95a14a3 0xc65b21bdf8007a6d6289eb8808402208587ff780ce8083a9d44023456a1210592a95ac0ff6b74acc9c5aa8d632d4d9a90155491008195bfb6c87482cbba471df68baa1dd127a097ebc403d5c97fadc22d0080b82ccb256e1168041f428c0069c044c0112860b012f9700b20bf079ea9bc90b5c39a933fd104ac7f7607af15b80) (l 0x4fd4a4daa00d7e584d1435613bd660878803208aecda4420670070b42d02e8128e70ce815e88b78c912c8182274a4d36bcfd4b3000bf05150136282acb869b6314c52cb5d3215173a28780586ba6c929b57951d4a2d5a514c713b31148987bd79014900641043aae8d22ad12103382204ca0005194703b29215171aa0a68a32e 0x409682200c576404dce0491a4400acd59fe8043080123a1caa89d51708350e571c4009f0017a45ca2a9a474820068a0677215e1178ea80d5a08ab19c1f819400f5414ac002796178ed574827d78657410069035120548e9175a57ed017709063861f98ec807865a409473841867e84faf0cae8200d2338443e0116dbcf54e5 0xb86a5d88019720380608bd36beec0e9a02e85e820658158056577f0828b04348bf0009a2812c802058f5a407814df089016fa08024854e9f6262921be9b64d5d2ef6c829cbb512d34a4d5c514c733b4101c8a84c5d63007004dc710d4709069ad0419e43fce940fb009a011e1045fc52435db1ca6ac19610dfeb2403b527ce5a 0x4c9d143c032cc1638a0c4e4acd6451b3e0b3661260a4a1de9be53547722c1db8ed840b23320d747a97dad628dd02c410b48640dbd62aaaa2902ed20994d9c9a2bfa78c40a038044c119000009642151ba62622b12f74aad625da881252d4c7d004d9454147523e79f820801b6bd36a90819c0ca5b860b202eb400817fa204c3c 0x306375a59207da51010bf0054d30662eaf904daf04d5d55976920501c0464027a628a99209940060a08020c462113401f148a9d91486631827004eb7a8400cde00cce8c85006a0a4837de1f8009c84a68963214286657c1d74183190a00a406f60db002e546b028a64984ee09818038001b7caea97fb7010eb4daf21882b802 0x3a43fc7ed0637ec2016d13ed2d02c120606754c9fb4af2831acc7815b59a2ee1f26cd6c6482300ca5c614bfc1d6805467a839d6118a252a3ad578f8095409dc1357556562b0280e023200433e318e5c104633d00c8aa614881b1d695d5594ca1a2bfa46898ac0a038044c11900008993a07fd7a45614652a838dfb10157ac6b1 0x49a398a1f2ab159df59ab2bf59d41350522fc012a506cfab0b2c07759549fd0089c445b3b790388b86dc202a0110cc5f5db8983b28b151cbd050ba43fc4e11fe51151965256512a741aeb7341d45da5d5459773296c1b689b6ba87f4d3c845a202ec4fda7b622c91cd8d41bd000eda40c2d000e013a3508130dadfea0eb05ae3 0x435335a98d4a5566a87a833ce9080911cfde46378c1d3b314d500078c151bfa3be040406402ae899020abb186024e10cca9802a83cd393e325522a213bac3690ac817e82a93f9ff139099bfe915135516b40ffa98d4a61e41de828c0b89a545f50404ca372adc3051ae402a4e154c3010dcac6767fc9198073d4c6a52001d448) (l 0x50edc7cd2ba01c04640389219ab716d969158c4101b5a127f03f8907b5995022d82b40da66d52f1ece61031b5904efc0c1fe713c94597aa0e0fb41ee6496d9586cdb5d435222298c8880aee03daccaa5073ea1a797900712c8e1da0559569f33747b2c2a42a30f46cf74fb927192c35ba4001170b42ee040f3f52031c90a635 0xd085810d8d087db1a9203413de1083b905e7c170a0735a3496a0ef5355d42445ba5a16c7369118db35b49841d6396496e95f510564a9aa109f7fc330aa5073b48daa4a2de41646b9008866020d50cc282e400289773170c566a099502b8b4a9a98ba45fc5c47d2c6a3678025ba40116a5dc882245e2729d3c80a89f4332fe0a4 0xa41412c9e0240185d26b6211b14422126736995b92bb918d52fb53f25a6c829e1a16680662ff8f5d59c62d824d0cfd8892886ed422e1ed35298402bbda12680095cd1c09440b2608b423d0ff6362297c22604b400209e903b1c1e111a912b41d7dd3ef189075e917e417bf6311897af99d04023ab22248011ed58a7b32001843 0xcad96be3621255612e1ad6a80268608f7ce2bd39e9045c41980db2d91dab3e2c97301796c32dbfdaa8745c92fa841a001350bbadd0f380c85c6e0c9522e1f8027542a9e87b911435c618600083447a2554c09017ab01864980ef220d0982d856908c000741111dfacba11869a710766de8a9c90fa609118682b62f6beb135c9c 0xbc100047a38bcc14060002311116ca60e1f8988f81468640e9be111bdaa12a8e31634f5279681e59c1525438948642a0e2a9dba4cbe2aa20bd0c529b5f78a170421ac89330cf1d038d60611b045a322fc11a9281824c02001bcdc64f0ff97462409331b4dbd00cf4d89078902c8004a01192c088718a5a010ef2766812411716 0xe78e33823b1901095643cd2b893b6a50031b3c5edb4c33890d72936e6cecea8a763124d6970449efa7d9048c667c682a61337fa73730979da7446181703a2840a36bb37b925912a8a92d18341b2c156907e0e841da12b4608460343717f13510d1119c174e321273547f04aab04967a52afe4c24620dc1ba11908f9015300835 0xd68431cb6419f1a2920cd0a1a13f42768cb00adc092250e4471a41d5c870963bc804239745316c4049d21f75d5866ca9c64025d64c7d33f56b739750771b3ce317b4d9d0cc9b724d9d62ff010ec6743719c0100ce62a200b813be047053a6a2f6e4244540d383f694f2c26e0c5c2648ae8048431aa81a6e85305bf2cd36b92ab 0xb2cf5c35a04874ba535f5724176c4443a5026401ffb0a3b9c00ce0f536fe06101ac5e9c00081520662b8c98d65d5f440f2230d34e200ffb10b5ad9040d3829d3530c3a055a35bab838c01036214f13546b5b20e4a40261040358d077d0f8023622c4d8865d4421866b23492c098d55c10b8b9726a1e6804c20d884825b2a741a) (l 0x33a0211fe482a2a88e36212c020af074b1d50440496c118f6356a0292f79a284fed890219f3a63e99fa0194da18beca81240b3739467c27dd14d389f129aff8832bfa201f98b4519c5519b681fde5d0e7582423b364409d9b9932f34049d619b2ba6a04936f40b268698fa67ead6e72ec2246cf3276d9376189ca0ee08bacb25 0xafe918f265f4724b1886ba8ddfec98ebb608c7bbb18d5525eb830a5ac42353b5e084212c1517825888a4aa084f0d26212c390b9b25d5d80e80b046f1a560418f58c292f912569023655009165b0e91006958139a1d01189ba18c63d03fee3be8d40618d50954170f9d29b45ed04bd13a589926081547fd6bc23d1966c42027a1 0x47442c0e8039b10c588fd4aab7e3be19515f80e9ed911110ae3ff4b6530188e1f824046ca4085373411808fb022ca463d525daa0bdb92902c894c20ee856300f8028835e50e7d923e3082659b10eca9d01090adae816f66e10f112c368a205e1b99dc8d0e46958102a148b5ae872881781b47733b91855d0a9a14f68a42a0a5 0x69a11f61674cf6029a190b1abe521670eaec38d19fe00de296ca2221e21b161ae2aac4217172c062211a33592ec1b3da96354a6dcc890b69f1cc03d409df38ffce98444d3b54f8ffce967e13ce29860c9c3fdf8a75e3a96ca15f6e786a029034e044dafe0080c4e1d5d871ad6e64ee0a70622f68c0eff91b5b32d8ba8c3898d7 0x20433e749309f6354317af8b52da040c31d7a0b4093f34023c09b1096265165d43cd143c5edb20866e8a4db991b02ae0b06a31ed261eab40e7ae8296cafa31d786b5c17dd42c0e8039b10c588fd4aab7e3be19515f8056c3a7b64445ef93ff4b6530188e1fdc77d16a84aa04be7c664485b7fc43d50b5a3e5cc0b65b9e1a8276 0x1e6fa2405b4141adda50840c03e00e26bfc21e2f0ea40006ed6b435b986b83051180e872511250a20e88ed3473901d6310d851bbef33d341444cb918b417d924ea62e99db0b78fefbdcacf780a7e680249309f6355d146cf56b17b4d7466aff09426a47328f44836e1452bad0d6e49e43aae915e7c30125b04b4d3374fed7791 0x683d78cb7926a4e082118238201904d3650f857a96a680d4a50690cebb524690251cee811d3c80472288243331731405ed1f6de33ba51c6f112da78b1ca960cca4e6c45c5040cae5eccc9024e576c5dd85ed5a1048c2e2218dff9bc1bf185dc112cc5088bdf23b2fcf7055a18310b98460ecbdb200bef8782242f86140112596 0x92504cc4359bd57b0ae778b48ac40148808a03368d5a6b6c7280c6096194334c027efcc431d0188349765bc4b91c01e5556c12e6c5564514412adc808ecd0773590085cb04bc047dca84273042622d6c530eb0aa6a6c62c2fe20ac0ea3aa00133d29f6d3012b7207330c057022002500249a07a1013834d1d8a5010ad9221072) (l 0x8002021d97da3a41a94150e84b81d97da27891c74720f6884f0bccd11468702a7e4b1c3f16bb0d07d2e1fc3bace07ab218745038121a49342b42722f3266100497490e3620409ba024e4de88deebe9034cc488a86630769c82991a236c4adac70622995433d69c214d0c1811f34c056eaf2b4333462a088180ae63a5d40e0835 0xe41584ae907750f91d0009d19f863ded9f4bcd9352ad724359065ecc0cae5f80490577c0257db37b30348cae43c82a1d09703bafb64f228ada8be12b35d8276cd506fa396c8603a000e61bc411a8ef4968cff781c037e9c9b0c59c3fbcd2737616f96c6001373735235e8dba376a1c49342f428251d946bc5ac45e01265cd352 0x726dcddd9653b74dfd7e55a7c67d9753cb452f44892687ec5fe86682c42c2149b28ac41c5c097011684cc740dfa699fb0664529bdb0cad02de324a1ee8729ae9bd5732998f2a0019095927b3fd8471626c7140796314403400cef836e9915b4ce4c413b0dda37e8e3a8810f36254ddd8556b54b4e295964cdda410c99a757c2d 0x40ffb228e8dba287802e0a9a4bef0437a231bf473d027f43908cae899759cdfe4ecd70fd6b73f346cfe35b7cc6ae6ab25e6a40db32162473172a388bc6bbaa077a1466cccc96662eb866db9f054a077b3612c29504d57cdd51494280601130979c289e859f2b22b90a33322c68bba047f067ceb87ea9dfe4ecd4535835adc12 0x8e04654bce1261027e1f934c33915cbdd04451fc303434621ec393ce10ee7082b6810906d2080008e0465725650cf8017bcb35026004433682b21cd7c2f615c04c8302cb723234e902c502c76197014eb9bda963a433aed491a1a74143dd22a40010251c238118302b864e87298a002e48d78c409dd0b1da38de208ded4ae03 0x25a559b5b7c910e2613ec3809ea220c54b951c45044e60a5840004c0247333b3111511eb0d22669d084cce409fbd724c2325152bdcb9c23f295934c7502600446e9ac50d9887310fe126fbc5ec86bc37e813ffd90e56667322180ae5ee82208a821401f4285e8246930a1ab152cdf70d38720286f38b1d842408494106d20800 0xf042ff458ac3015c0409f3a0c7830c8c8d3a0a1060256fd0269140e04167c4637edfe409f0f90e059cb87e8368079994077a3718766a33efb0a149eaca8d367003eccf0c7cb91441219815fc376635436e5cb961002f6791b1152930a9b24438e00225f64b0b3049ea220c0004c2c4919fd988a7a47a048db64e8492e1e44cd8 0xe639b23a11c149d37a811510a20af72871d0577c21c316371a2bd81ca2b80a9a4bef07e6e64472d70fc0e2df28a043786fd1c7473d457409f1b3cecd90503cad6f4f10cd3c470acf08be658e0259e5184818246db324a266c12dbe635411234fa58426103048899ab180840c3023a8266f24596ae7f9c70a0ad69b051c445a1b) (l 0xcc8a03bd1a0dae306300f98224b49264a9f11c21cb152ad645bd9b1841cc5b40e546496138e0f68885cc5ccc22538359ae13254f82a5024d0a918238a3bb87e4336940a388b1c102c859ec1a27b841cc510195102891ea138e0a60825010aa00800ef6215e74059751991115387e097f06242de09ab4e86a35209b0f6b89da04 0xdf866e88a408afd833274118c38b2003c8f5a1f6a8ee4e24169142cf02095aa2d6694bdd16529543a6225ddba38be54d20339424a792ce47e40236f4b1800131012900a269b020b9516f5082880045442912641d082c39e223cf3a54fe90666180ae7781c0e1f95a9ed782e0ac6741f26f901c7638a037e8e3a40b7f93fb409f 0x3776fc2381672bb982570fdf300cbf2886b4fc3be2515072caef882a6c248342a5cc5ce51150b1b951cdce2a80c4123869905e45137453b74e927984f8876d38d952d9e45bd23d492c276d98254e06a00b8a7443aed757510eab4c3ed70fc40470cc5208b12b3cc92db64072319a02113e7d5029e226c0a5930108b2252aa567 0x88a727ca5b428f8727aca3549f2055c44faa84e12ec0e487bca979f9b3ad8d9eb802ef258fea0f9c38a6e8072092ef348a1f68f5a061698113332b891ade9186a5a4f62228dfb3c60286a350e42af61eb19f6e02084b842110e16e0e1e74e76a3b93086406aa0da001c2046390ae43c6c0c2ef120020e7d5add0c26d69c5b781 0xbbe054d1d058d681057c25da7ab7556b184852a225ddbaa404426fff33208904fd2c21bbc79620f82b65d90fb9f61c0f186724b91048514097ade00839f507738b2610c80d504bc096023486ac0bbc00090cc888a919f3837823fd08f493ae0ef384da9461db648a3026b384391c04981c210888ab02ae87cdc72190830727ac 0x93868019df46df26de8cfa49a1fa167c9ae72b0931eab12a8bb54db65c37e910024ddd965a4c7ad0fb6914ead881c67f8a5e6fec3ac5a83422bc24e8c89c9101a28116622bc0d33422f06fdf7c813f999ce088abfa706130736116e9056c0b19765a0415f3ec12ed3d5041d840723808c84f943fe2ad59e61fb0126d2181eac0 0xf0e74d38dfa1987bab1863e99a8d75900a555c4dfa5abadc80061b5d9c3a9497ca0a7a84bbd7560faa04488e28ef672941f582ceb2cc41e1710b2f2a733462a1f94cc80845b8f859d1bf4330f7563220b2b88cd5659c80e0ab11bf5dc16aeb7200186d292f9414f50f884bb8796bab07d50224c814779a5217ce2b92440d472 0xd07761aab81ed4023212f7cd96726024bbcaac8022f6bef9e5d2e0c99f42ef2b9a8a07020b3c70d1cf51223d6de7c30a30fb49343f409fb54c0a8866b1be443605c9188a97f0289ec42e22fd520a962130b8bcac8bb250ce5540875025e493556ce3871a788d5829ed750cd6bb101699d7b6f936f45941236668c553320202ce))
(n (l 0x5ad2e2230dc909041408126a0018a19d21cb475d1db60140120798900b0c94e727174a2058097a276e74059cdd7659b3881c812369c3154cc1901ab659e5d024bbcae682ef7419417499caee1998b29156887dfb056b43a9d059cf0d1ea9d637cb2c935975f5441b4125de4e5d08942787159ed10d7e01f6a8ef332e6411235 0x6d98080b7852470a3a56f0aa842020110045c47809115852470a3a5444e888d80a234c2c168f5510c4f0a0072218cc010a8ef698e070fcfdd000936e1a90b3c052746d02a3643230eb0ca5421d82c3297354c55802483c700434bab00119e3851196000e32875f048240a211821915eb5cb27c825c041d8d395b0918e04cd6a9 0x5446f88db12a5c1477a9817ea7be7147922a4429082db33aa8c09011c608132a46f88db382af44c0bf53c51461c91522141cf16229c8248d75e8254fea78a3c915262a4953c51235c6da315142f6d99d524000905ccd302215c738e0a008cbe9440301607831032f200d010a633851196c00019211048240a230158819d5061 0x66b479ec0903b14444a8024930d4a37a8f10e08044033d937b3be026724b7082f617911db3b439b08cd1486abc3b85441308755a7e281c087cd1ff6db33ab08361490390080e73324e12898bd3163b0ba01ed588dc473b8e02ee0216f24a158d91d8481442d3eeda07175291a616066ead1e7e6ad77f6a7b69b5f119a22f7fe6 0xa404930dca3ba1d123cc76a5711eb892a317648cbbd047793c42332b3a41c61f4b2f26286aef484181464204dc2f44ba88ef6328466565b830c207c1773540009e06294131810be6cae90946433711cb9d52023277b23ac5310b9371217c084521629cf1e8c9aba437973a232f411d688fc5310b812d8c4fa49cb4b741607e68 0x5063d0b8c2140289825e40fc55800624f466e23e3e4024e1adc8102b8db84496369004af2448e3c9ff821d0de5003703af9f023dd4025d41d2f448c4bfd3e088c6e007f96c18f42e103e10a6a8fe2243075e378673893b31049c233ff540289a8fedd0ded008dc5da61980c40420290389261c147b43b2909280ddc529d01e94 0x3d8120761205112ca49874520d0f4c7a9a3a0396e83d71cb1494f920c8f00093717a08ff73c23b452d028c5a1bd0ddac8adc26472001210db293b52b8bccc8ab6abdd68c5b93cd4de7126260a0ae355179a8024da5792827f040241d041b1112862828981d0dc24bbcf2980029c3f600afa943de111f60e97a0bfd118e981fea 0xa0e621ef0625f1e0896c962026dc01ea0a200148344f0590ff51d1521267cf07fafc81d1bc13c13cda58b62c09b7007a828805940524cbb88fc1119115104b3ad44aeb1171c21163a8ab4001c6529c29c81098a19f6153a354950adf05393c102a6286ca0a3d53ff8c03890ee030f6191298747e8817707404bf012562435891) (l 0xbadf010209570d083762a0091f037826db70f919e26a8fe095418fc4c4f88a660988c07328cda5412f200484644d6899c61e80841607447b77397511ee08104a9b870d08360123e06f03a04c14b4daf6e11318c7f8f535425505c000dc5861e4cbc9c5c478cc12f004806408205124d22d0fcc8ac82859e04949487841221331 0x29850c836d450e1c02f2223c481a28302feb98de4c2b36944fe52881cb4817f14c477b70cae6330a7380bdde45706da242c48385e589850f13db8f477a9810c8346fbe724548b2fc0aaf2120689dc01196d07be7968808266024a3461e915c044919398df05293cf7e354836d99fe318a6e00f21584061e39c4e68b12ea89bc1 0x4639061186346f926f80997298a4d2e21cb53912a79492051120ab4fe74882d217486d6e9b1886906898600530c76a2ae2e62daafb5b20bd0de712f1a41fbeb550cde71a4260a0b73010f8aa3ba69ea47a2379e7a81df72a07a026801a936e9c8a3c323086769834381aa43050cedd0e8e1bc4856d3054516b94cdac965de52d 0x698b090280e0804041a7629b29a8e1514bb00670b8c8946a1462d03009800d5490c3db6b950579648027aa000583265c980a2e8169e5b54a29cbaa15a04ead3e3f692693680440320b1100a5244326d00c124c849b40303c3b31450d080d002826d32e40700c077a40ea062fe901e3bf460d26dd7e100d5830e86ac50381211a 0x32b2d19608abb74a681644dca711068b24203204dd012727304054b2f83a89a0cc00d30769de65966e28c9b58abf939b73601ee149191016be79ae5452ad2a17801486a1284aebb1412f8a7c3791c4bb84a15230a061e001b60279490380601c6d28dbbd99203404026d30803e6b2929e2060d719a85da4818ce8ba013011a99 0xef5802ab7907a455039e95401267a5d1d98256698b1b2c0104101341f4f9da1508c11338ae0501c1000cd05f26041e92695e9f7b66b38ab4f80e44529711209efb5eb789ac502080645170108364c54917455e169c0328087c222dc4898b562ab454ece868a4b0bae890f404690b43383ea889b404ab1151a7a20824359577e1 0xda2082480c3baa010909d24f48a4330334ed4c6d03f60b1a10012f9e98a200898f78a2cf5344389072890f0fc9d750134e2d0ce156014b67a891b208655df801feae7d6ab402295d0458d19809800821a50204b665d284e86631390cad53895d05a22788cf43f22a9a7004224ccd50a415b70b748b416634a3d45329f597a903 0xb4334d09262594c744e2071014d4594763ca0751a820ec1d19e468682740b5510307d6f12f1a80056022225976e43251a868b992a2e921d2f45f2ec02706024e13fc45500ec055df2c674418c9f59d00033939d2d72268330034b6d857e1a2d38f67d2a49399e3943698b2f237c11a76c5583052d5633d49ba008cf4248c48f8) (l 0x1a04c0329c6f7247a5cc0d0692cb12c08497b43513180e9b5002e025e1d3ba2756316e5ac56e6055dc56af010a788d0da88231c40c69ae81ff159aee341fe623062d34340429e2a883a6b540b812da65a313ebc4443a094ed3388ecd61101817f79227705226862008eb0c47088841356fd077a25084ad3f698044e325f51344 0x24bead3e09c58656fd04dd74c50381129a4b6931a4cea6c493134a67a281a4508c82040723507b44958094a94505f6a1d3295dc919b4862331bf8ef26a66164d3b062c3993e8b706cf2e9ce11fb406d3189dc92d08c00482ebcc26c1db4964fe02e025f210f1d715d5331fa5e16000108a28746a915fb702b00317822bb00fa2 0x44af4002e81550147c619e8c9412b34cc0c0a10043749332c682fd4826b4a1d5000038c2801c5ae0c3c6acd40906d821a6e535d1448274ab78124bc2a2bc0d41ed12568890bccd1083fc300422404ed3128b4d65061dc00d87f127d417b01ac0c1cd8409c5c1739af112acd10d44d1167a2cb018a2c74fa80045aec30104c1f6 0x5c4c2e60683c96ec61acf14195cb9336ce97c3ca9548384b27f340ee0fa534001a07690fa0b6b0c98d33d004a07a856a17a91ed8c58c49202317229a0db31945083b89804c93140d3a82640a202138c0229b68a66b1426200158088896476ab20913208f0d45be8b6d12a6f92fa7e1f101d4350d0d1499f2f004d6e10bad2875 0x11831d62b02a044e96ee0012856cce6c16ad6a00d1a2206a45ce229c9f296d0d47083f98f9484eccc6bd4c4f356c12d700c8150222a9467d28f44319046a148371150222a573144300882fa2510113ede3e413b6b9eeea1507d990a25b941ad510d1276bc1ecb17198479f07923d524dc3ea001ef0e7880830fa4637315df103 0xaaa38edfa7de6301955440581d0eac002009008b186a81707c6a05120089fec25b98d41d174a21b369b65b153c178648a4d20e24662215d98a15dd2a2fb23a03a78879a54411831cda473251c353f3bb1cd016074000a68250c32a004927e37d27da2d11f086ecd46cd6b958c45d65e02708a43a08b427011b0a81d01d39a4b4 0x2119fa8021be618bdb581441f20b1cc8a25b379b851c34acd271acb181b315077b297aa0599b89262e150b45f366a19104081c782341dc5fea06c94b45f6ef97785780fc5b344013bd8a62f72bca2f306d6119d3a44a584e74063408f68cfc5de67bfa1266d9d863ac07d110496841a10eb0c507511d9b8dbad92957b653bf3 0x484d6940085d5139d4f9461e2ad5fe68324bc062191a733813581054e1541c4d7f9a0c88327009201861f04143d4134627110f326988934e0c8ce8e93035d00e08020be2b21900c7a30b4be86a3844fd1ba9dc460e8c82a0440a44104d6940085d500530005d19d0554f32f18221015d234cc0c1c10046f4933287a82fbd0120) (l 0x86a1f4b66880f05282b1891af94537d1cf6ff3ef3180caaa202c95d0740088065125c69da631501836a817143d154825e3e9440bc2505de9ef0d8c48d537d251c353f3bb1cd016074014a68250c03158c042b7ddc6c62a005c50f412f1106fa65dc7c6a440020098c92fa063c8213f5022761010456420f8d470803911167a1 0x28276ea18be2c90811938dc579c480641220a1068ce4493180a8da3196001d09643d6a21a51dce4ea032363318f817b63415504c00b67c127610d242c636020de31dc148a2b5ae4a8db2a0e257f96918023f598a8b1e41255056fc63042e3dc0ac23170741110185aa12c912d9bcdc2a93a52a097c626b2bf288f4261730c30d 0x76ddf536bc9e24fa146849a431230e1a6c24018daa6359d3b64c081b20329c81a2ea0e22190dca5cd13458dfe120ec34c646ef8afa9817c40194c683459d1c447c26e51341b5c12c9a744253c00b8d9e51c4803fc1ac863612070adc253c01a58c9a237add741da5835b2efb01ce5667871c3080455e5e7131840906d8a3efe 0xbfc26ef99469df9c4ba037a7114854d537965687e73fc62574403b46cf5f561a7b1249e821aa56b868344cf28cbdf9de040137e891710c64d5bc075a5c6c09746568c9d869058b3c89b22304db03fd5e26ce89130964fe02e28fa097a5fa0d75a1c38e1851049e81bdec488c0589b805d49e83a12c82e025fb31d408aa802213 0x614cf5074449925634312a6720dea495a94ea4c255abc06568a82b7b18ac0a1009e480042311c86695ea8fa8c6cea6f96e554dd2b34abd049153adda4cb44010c9e48fdef38a201412860868007b66086634dd79d2c6475aea032106467e8cec36a9890e6377c66ec38a2faafab4be45b29199b0571327924c5e0c887e24ddb9 0xbd8c56050801dbb6ea00bb4f376a285204415e43b0e8c252e970e07049b0496c076f2dda2b34aed2bf54e29aee7672c2f22027d27d45f73d60e2976a95b356936e784daf04c9352f4682a4e80c45346f678382b78af4104540ea83beae02c744e01894e5aa900c0c1628ea00116b90ec3198a91a8cecec6fd6e954ed2b75bb4a 0x8d3ccaacca351c244a819315e88bf37c94d16df1a58520ee49268e4d44a04a1d52574a16825fb41d38b30057543d5d04fadfd468e257c4c2064c4ad9996565f81dbc8fca1e017a0e08004600135d46746271ab6d844581476008dd43951ba6b154042774e346cf255d056093af82229b2dec62b0284000012aec01028e445365 0x9c45bf500880e42b21f11a0e7e85461454e410001b090319694104b6962b32878aa4610419712c6d8be2cc6ae023c0bd3c94f8de52dbc0023c68402180aeb9002f715423100af062786b9416790cc43495008c15f277c1116f6606c5640000002412456695faa714bb54ad027ea466ce2c81ee3c933283da0c6933ae106a46a6) (l 0xa9746946a51c6dd5235f045a2ddb4b20117cd12d60309cea65af228d6c6d7d6c99800076572947dd00ca55a8fee8067c38aa3611a4e0287e42c2a6e81070b39fa1504a9af803364188eb7b30362b20000104cc0cd9bd57b0807a8018ad683310192a29792ce010d1a4b870048249bb457695fa596aa2538d4c754dd79123db3d 0xa03205aca4b7aa03252910a239180a0acb6f0d133c48527a82d6818a4b7ab21d865c3aac80c38c1c5c84cc7891af67b192e625bdbc92cb4b4d54340343969de813e1368e60094d354fd02885c48bf24c6b2aa154746e378a40b0308eda8152a4113d015dc30cf803f4963352e1849ad05767a008519fb4c867f5a101bfa26138 0x8000c6e624bc8dd8a07027552e742cf54dc3ddcef84b3d2d34b6d558a05a009d01155bbf9854930d25150a7a80058467c7413a2146b4b7d28b02b7f9c71cad1e48de4d8a0ce93db1304046de064d1b59fe36292ee91968649393bd543499703f61af1831b391dd8d8da71d3ccd5a5fa08ee3c521d6cbde4f02887c4a4725297a 0xa30103943918c500f030280e0232003524d638b202f1c3a3830d47085ebe59357e85b04b26b637f7624521edbe19d28863ac16cb3b5415ef400ba6b386fa9c6be638944b40f73520112d04bd838020dec8e5cb881a346f63e58ddc6afdeccd09000493c8b823997bc92df569f6ed6f453dd2d00cf85e07004048ee76a62439b0 0xa25b860ad8c35d9bc1d249b1e82e8084b2df3008aafa3999553c756e46cb0723e74b3df7892ba439d94cc7c115575f31c8e6c40324012a17084524ae928035bc19d608380237e13a0a4fd4bea39b0d4200b840211f37e59c39d91e0c90cd60c72e14840082ee834c4ed708782221a0dbc29cab2b74517e04c7268e3c47780cbc 0x8db31069d252ed4f2e46449aede5a99a9a3b43c21f7c9f5b196441359e682027b7253eb0c4ed4bc86efec48a4ba0ab6800451701f433415c0139b941dd8678076629b69b2bdf29e009b819473e44365e5ef9384910766331f0675a236b92fe979221bc198191d288608a75a2297e6e4762880f89203d8866a11a03eaa717fe5a 0x80cf52421d686db32206bd91102b41ab02c8983707460454e1289909a2eb81218b89e4712586965ab3a0768a5fb2914d5341f508d018c66ac6be60211d48025c6749f60a6fafc04445b29e14ab0d80859b8d0f14f5443461868b984c263087473d98b105334521106d527d6ea5b064eeec65869e5b1d38dd60e47d6969bef98e 0x7230b80881374e44857508ebda12df901e6e7a0200a0936a6595b6a966273a18ebf82a343ad0db434d261d8f2c88835e05fc322f2035624b6644485b6c70cbd239c9857258136ae28c384a46513075722e94ad0c5c0020beef6ace51d59187d94ebc7813bd1a4d08d43b406319ab1a596f9808559d1d481da00909373729cebf) (l 0x45a1d02140b90b805950d7f2898e6596f9abda3d10e0486927ada2262d97a1011c2b562f2192384a3b300256a0c7902bd070be6948535c9e40004ea705bcb96506825c04029da44081c30116d8198c180683adba569ec05b42b09dc526778578d53fd7cc0723c1024a37a08e80840222026b9324f38b68800270a05bc0417cc7 0x5440476fba81f7553c833324fb7e73fcbc9647128f7e731db8737541508b496ae5981e80889e069de414fb6aa2a2fce493dfc54df489b8b9f5555ed47b414d57bc003db9263c6e299579043a2a280253edc69508be73a4a701a4e2ff26dffaf61211a8639d1c514d2cb7cc0a2afe8f64072e18185b7407594a08c3fb494d5411 0xa41b1e1bb839b13711326995220feb0e1e512b3428d0af438430da88746a8fe0022097a83b91106cc0bd9b68e03e79991477e1912da0477dac99d0174d6d3808c8e4d6769e24dd20e0af78dde70945740d2596f9ac1a3e1ab974063bb034e286fc83a4b5515045a3b724c78dc532af2094364cba2ffd6b4fb7e62b7099307454 0x787424f40228cebe64010534112c91c45d6ae18820eb90da8730e9b5925f5b7432211807587a7203a1d083f008bf311865dad4999358bd114a407423f70d68288fb452901d266c2300520225a9a0a8f2cdc29951b801482581df7a101dfcc01f42b3a9c7f4a1ac3ad5075f0411e3a912071068abdea50a5d7f017033b4df31f4 0xaf982048120df81bb036e36d75004f7d323225b5ed64ee813a6d6cc89fc6dc415d1902058b40fee4f9033ec0e0605dfd41e44e4101c404083874322624afa6dfcb4458b1d002648401861edd27f0036939bb69020b86899b4528461b81fd37081003a5aa05c2d008019f4c48644e4ea000913ecb4686398ddea1932e001898af 0x61fc3849c451338d2097853a021dc4915ed4499f7d87402b7018b220feb0135ac07dbae36e3ad7f612d0b71b8488039d265ff573831e7ac85d11f80bfc6b1f695b869dcca9b8454e928551d49341ad09dc39d0cc9b704023685daaf7f9e4b1d0c3545d10b4002021014a57ae1a51a596b2e9b0e04102c81a514d46b412319ac9 0x8f9d02b1f191875ab408dc8cb54087e8482a63800d173b35575a63df011f2ca1558f6c703aa2e7d631380043bdf65026f562f990678c31eb949df35da8b65ac9a0a1513536df750048245ce6c6732422a70944c267da011fec186b58598a2e87da236885b96906fc0dd8b4029b1e9b8033221900db89ed05b49a332445d09f74 0x40ae3f774c5e43fc09f41047e60ab497b9650c2c2296db2ca0ab611792d9323138004012356b790fb7e1545d4d7423ed50a744ad53008eda54cd40be3cb65fb2fd2acfa0217cc1528c6917e0b9218ad859251871144c8984d39e4324097410387c69e8482a63800d173b35575a497b9650aac0a967bb2161095fb1f7895f47d6) (l 0x918da8dc0eb1960083989f45cf48ffe209b99008e80b3c6e440024021603c33e235e8dbb11a26ccbca520882a3a0191604d7a3ff4c40b10481e1b4b9e198835ec7f652bca324d0f0012d9e144347dd1ff450f000f7ae7673734993564f933a1e106a2c69f7b5b9660a00ea56758a00c128b611c8930b7593ae18b588cccd33f 0xa308c291aca92eb8788004102e694cc0f2fe9903d2058d388c0e2e598f138e820d56f40d29eae3a07f55add884db8a81d28c62c694899d68893e116923520a31a7c99d1484ad6f063574357e23a9b108ad15f430f4636be5de8886c44ad0005c64b981440170bff932a087e906ac6910645070d203856d024c806b88980d9dd5 0x5893289bf4c4ac9292ac028de801f155c047df4a0230802e6cf8181460e0758a93a0a12c1a2a906d34a84826004026668411eac1a0cb9305c4eb0001071d2eb67939b53064493740238c25d5ce2b1c300470220cda716eca52fd00090c90be95080a4ea33ecb12eb87c80241124dd8c21808e12caeb150168c6e0482e904cb56 0x3c7cf432a3502115ef800071ceb0a0a72143282478ab90b43370006dd4cad7f9e0e416004c82841728cbf644627711c183c31267589d26dc66d58349bd271cab680ce81ad1a0c9027eb52a76aa3a82ba10e04959f40bd069a81908c23afd0af41593109c31608e5fed5f026fd20f9a8160ec000138b9a508ca120980108187c0 0xa48cf82447152b4e4a2c07212ddff13e047961970e3ea440cc3b2a57ae0a72967c87876841324d7b3c4c40814d488043ebc70240f0238410a8d467c087d48ea677f3c1928f4a4d297546105b470b01c82010b01e00a9274c46789cf484e719c04b03864ad02a5c944e5ac3a4e2e7519a91ee5d4c901a40ea37a41696039096ea 0x5c1f1060b8046004d711c7002240002078813adb02c0cc2072d312744a899028c044b1c1c74eedab8000087acc8c4e856a1270bf15595e1cb3c420067e2a001c859e1f075839058000026408790ac51eea67f95bd9203407dc4b0615615056780814328e471c090580142a0acf0e0a8651c8e381204db2c09fa20111c120411c 0xaada31399488cead5492e47c84f38186a678639909b790cd09d1c4b74e443273327de9fba81193a8c3e2a03119ba02ec4109db5c4040960072d3a242f33089e3104988043c55b1ce209801143769d5bf564719011828f4a5dac9582525a007c44ef8305c0eb098326405d89db7046e21ddaa3bd44b37408aac15909d7146b3e5 0x676c421878ac08896ea3c390f81c670605c380c75320592c9c3198d68d26de7447699044408838e82240000e7c54a2c20066202273a99160eda9a168c807f0f01bc8005adc0b33420ab4180b090dd342d196a01e03795e8828073d6623085dae1ccfa81a40e3a99ee8721f0204719c22018552f4b751e0ac2e1cb270c49b7ec8) (l 0x81b64db92008e3b5112740dda409230c82381041035df2089f2b12b44bd51fca2c0725c39382437c54bac20067139d190862c0780de46b2500f32a0ad01d30b2e7227d47805882ff858a70d40120760de7c546b2063be030948a0714e009a3cca8039e2ebe1cea0495b58540142f440d348a071c4009a3cca810763919b428f2 0xa02a452c9ed125b40c24ff8c20216a4550123a882e661814604470fc154b8715911c88650d55cec0ffa93f67d88c2044a8ba02920b734008cf9a9951803ebb65c3f27dc00fb1c1efb9609f313deeb0d423d4c843e6905a581461c87c15b1265ce97b0495d865c3c87e90ec652c120ef87cb4c9eb137ac4e82f79995a3419204f 0x5a16eb50075d3eb24a0eb89955a0bb4027dd42b56958306ff040bb77400d8cc9405be1fc5ff53df4ca05295a8112a2e80473455840422f1a3549955937c3f8a7be8204f94b076068d586b2a5c3f4c43e145a81e66419204f88293d6678c4e404dd1d325ff8321003aa022c9ed102ce9e7fc0036a02d4ce6611007d70fe4acc84 0x489e435912c04383ce46b3bd382a31454b4d10a230d44c20013541535a05cd9e1ce0e0390009e04af4078c0efa447214460cb01a5f4b512e3383b6cc81222a5b600d3512503a9a4c42a52c089818ea16da61ceacbe501b3c704390009850aa229b5477e20f1425f49b70f8b2a81d0f688b907bc793fb419204f890b46204681 0x3e4a70f00a14c08e45b6da50470a6046580f9711721e3a102bb282b960b0c0020f91d37ed4172915d572626847494b109f77fae38cb078bd803e2fc94f3e014298070fed4081f0c43e07c9c41415c9ef68a8e4160b0d69d4cb5032600d9914ce4a0b10cd6a486601a3a42fd4d34549a898400268004b205283c6435077c7f2b 0x14a39a4d9a45f139688d2047c57e5018fb2d866d00e0b594c213535d07ac44ea47a9ab7985fe817f9167d55f40fd04c980a7f8a069296c3e6a275739a08ad41740fdd6cd26e33cce93e109b48a8e694165956e4a00077ed35bf46ed287591d26dd56d5c3508728f503084848b423946e501dab7e8406e2526a01ed64cb088bd8 0x1a345c3da6b7e93facb14ad26dd74d0f8c2bc5106d04b48bde40800298566e7c248020da002498026e62d1c83de0394ca892b401ee89a396aae67c8105800320215785669247286d3e607c639c402e4b93a2205eeec407d1e74f6d0cd02ff22cfaabe81fa376ad7e3befda879d6154000ef88c7512066800298566e7c1948080 0x3e4633e0810721456a56b95734cc23200bb448142b8e87a8acb38e8689bd3a8ee0a2d1bf41f3141e4814ca892b420007b01604954c4481010e1a22a74f7418a6784d0da62c87864bc41955cb07f382232f602c161970e23103f751206684881db43ce248004b07125ca24ab4a53112058b00870751345e96c1f0192938647858))
(n (l 0xd3eb40cd00088e823f58100944d8b4b4c80d6012814d34089e9c414f39a81f726699ec461213084ff884434bfc2d621a511d014285cc4abd3902186984073cccb19097f176acc4a6a0408a207e071994a1306bacc7f226a541c1c8328f80b258042324cb976a89b1714ca49aaf9190b27227902070a611427f54548318d31d0a 0x7e2468ac5f76e424dbacfabf6a10e101028ad9a0ef81a66ac152b2685e5194c6298b09ef1e58885a14a1e113d0b8c188a841608a05a4da11af6a81e22c0b0bd4271b2028dd496aac7080d00480464036a96d506c80a46c2151079c503ab4406818353581429811ac8080bbe829a45083ab08213752338c210c070c711b46507e 0x889403a6788f700048d60750389311942c9661021280d4132ead08a098281fe00b20614d37f42c9a030a69bfa177133a4f82e02c564a1838f9a157a7bb5f29245a943e286d77a7706609345468f9a487b8cae9573005c6e464211917f992809c0b201c228496a87a4beaf2de7ef21b50bfc54229826e3a10b4b247276920bead 0xa94645a7010ec8a12465841c0030003174ed541036d1725031d514814542b7e9b0b5f20d6dae47125c3930acc13d54ac4d35128319362ee06f2810041f98f50d60128092490da00fec4900246f5d2924b880f1cd56aae4bac12e1fc94ca1383401725c80cef08415d0bb487d41345420eeebe41ad5afc3340908e81c2f4e70e9 0x2c6e944752290b52b779e2287b92902933a5c38a87603b09d7c835b610c672e5ca23ac8e6349533e043c5337252c80b11212fba10e81fe16b698ac26dc13b0083fa106887a27e84e84740e023d8010003245004140ff144a029740882ab252804f50ddcb04f9a0468a89232c1ab80060010f00c6d5010b9a8ca6ac413d014882 0xf1008464d314a0250beaad039b0b00730a0e8441d6d8baeacba0ee861e30e845800e708384090047b623719800c61b5630102a11304c0535db567d5f747cd421c138e89b08e4a09ab5f936e14dae669c3c5337cc9a03feb684a0d54630605a3aa36d9e51766d3e07f82ed5aaf7cd39684d1d33c801a42018daa0fd8c2194104f 0xf00ffa51aa9640b13552b134d44a0c64d896c46f2810041f99e3a7a86b02c24000885c887d2486d050f0f04e0d02e406778420ae85da826866b5fb9415083bbaf906b4f2050b7439459740021e2d33688a689fba627884a1ee010941ec15a00260b59f217f543d039d989baf703d31280b00ea91dc9008e0e64da104145f9d2 0x69d9a95edce4aed2b7648f49160f5d00189b24382873176d8238a4d01ff5b4250790c6490691fd6104674d44345de115f59e078d809b445341fd13f76138b2c05fc00ca2c4c98e2472050862403681609c00642cd09d03801cec008088f8a1e49623e80c58c041300cd69f1c4827f334d4f509418c0b13625b148f6f98e90c62) (l 0x9e3ea9c3c41e64b21a48a01849362bb633458e967a56eb8cabd70564975bc40520df87fbb714d138ce021925331a1a3952bf4b4d71960ac95b5aea56a3c4b01b12e1c5606644a4ea031098806472d2a01927d2eaa540b0d20e6a43c058161a56e984924ce4a710aed143431ddacc34a6d41d21680109ab32c63175d478151a44 0x28f64b0049c40ff63348e36e29a26b7e4a3228927c0d0d546136e29ca1fe8ada00978ddd4e20047e062456fca02a6206b8ce0019306aac6d26c3086f063775388019a4c88254074d2410649fc8c6eea71131dfc1baa7505a0faf882a08a01815bb19a4ef4b1d2cf4830ab51357304480a428f22d68881c3074a6d524a5208828 0xdd42d21e9dab0a8b634657adc83315b091d43743c30b2aa0442b64444000015111628566fb4632d1047e9eda9ae950288426c06a2625aa809069a8fea44c7838a4f07504374c2824669376638dd2502511960d92cc2c24af4956fe88481d8b4fc94e30982a31bba9c400c9104d546101a07fa2b68024207136e3881018b4d20c 0x456a8aa6f410982a7186e22d8d18886b780296a08a2b041e253582688ad947d948220a27ef5ac5dd49d9101381e6540425c2c97e0bcb87f199062323055e34d457390fc841e28acaa2ea28aa6e4c10a2768892ecde3927a7d6a73a011d164b720034b6e625ebc490f8e9eac15826d054028a820b150c50001004d928c010cb94 0x50c4af5a6a2de4dd24213054e34ad8d1966a0522215b095d4477141209d30a8efaaa1a828885213bdd18517895dad8aa08800840a56ab66a8984af751f749c3fb279dca94296fa07f950da8ea2acd47430450045ea8aa6f4a4f8004c000240235ab4ca70a319d2907c5911918a860579d3516f06e83b499b96a2ac944a304500 0xedd78a4fae629d80049972b500480478e2be688c8d45bd9bacdf04ed4bad20c33268a011300019af53a51196f44cd4322751445382008c4ba0a8896f1c75258a0ea5700a84b69487396a0a3a568bed14497b4a9fb9e80ffba92639381e65402200641c74bed498673912da9e6a006c76f6204fb87e019ae518c8306fc433253b 0xf82f3d4638550308686d5210694482a01248cd0ed00450b008c4ba0a88a6aa8e40ce0b524752226bcf081575404574009f68f894bb1005a5cc53b047f5e2a85cc1e362114d0109a5ea8ac141bfcf0a29a10ba4cb14663a9a9a8804824e079a29a462d41558ba9f80a427da02194bc8805a0bee764404e079fc607f9500099108 0x85d0242902137d2009bc51802190618bd2375b046d80527f44720239c67ea0110e0c9ae08f4e0d4734bc2232d0d04ce48981b2560193089110c4bb07c01a412326989047100e3c161c178f49463885d5501e450ddfc895a287ad6e82b781719d7cd05cdf84cd4e14372081378d184ce44dc2a80bd173c642c4527100b3267a42) (l 0x5322e97f81fc1e1923d275ca56e93bbc518021e02862f68a699fa8c682a239011c00241f80b742faf82bae19cdd9ba113b43823b1e3d25d5515803cde0450f6e83d60fe80677d2126f386eaf545ab228ed82abc50a81c21804868d3627852042076a366fa421ddcbdc4cdcb7d2a00a37049a009018f38642d5fd20f01519f2f5 0x99c1168c464626b04293c525804140124984488ce10c538a78c383c0022b044ead1f51e55d7374323a088c93251949b63c0523b5255a09a43ad821f200bf8ac80903c0762d3eb9dd58a767f2e94241486c2081fbaa211c837e51fa645d2ee87f81fc4990e894830050326c3c1ca1086da32e96b245fa1350903c0760685a7c36 0x9fbf9948908ac782413c2d6e750317e1895009909fa52798214962a13920109e16b72051c4011d93d1674d44e99c7c4118e45418229ec46505850fc49699140ab7f7c1719c0820c9100b0bb8294154a5080bd6ab8024e648c594fa218284f30085000325427240203d2751444a22aed0e86f1ba9bd12efa009e5887664df0340 0x2ea37e27e96e97cd0049c42a1c3113f5227e661142431e278099237e7511c3a618b80e786254026427e80451c1028e23a6023b13ac9e8b3a6a288f88231c8aeaa818229eb6651da6450fad01179640406de88940080b100c8086515cd9014a809c14deb8625408338fa024296eb7a22500200e455de188842780b1e189500990 0x5c312a12738a4568294c4bafa94f0127344ec4317d00a8d515ccb4b99ce925d5f340120199c115000081c56b70c5f2260474105688837829134cb444a239c280056c345d3c049cd12a0210042a026f5c3170dca8d4974f3008940467ed3290bd00c7d140808f28ae6c80a4832a1c3142d426b7a3c31938c54145f085c6102649 0xc07600242bd0a3507734b99139a295df21544c80d97f06f191046f2735f1597098218bf5cdf49bc3f81119264d19e0b20e7a93ad1da4b83a35344d21e03b028d41dfa0106281047d214ef5d8af0146c6da342f82bae2b8339bb37d22beba7119bc1d8f18c722baaa2b02da060944428d143e514049ad01179640406de8ce0a6f 0x914347483494aeb7babee234344f3342bb894c0106190b29081b9baa50f8a1b524ad88009358490e9572cda8cc0b840bced722e1a49c23601c32b48a193a52d8cedc4c8346b50d477229851e7cab4fb8c966d478e6a2b05230414cc1b2289e001158227568fa8f2aeb9be9088c9325194888f0148ed4956855ec9a4b20130903 0x4add93bcc720d2998ac644299bc7899a4308daa4810d18da2294f1ff8beea0ee71000231cb2aa1bf83f14ea0b48d87ca52d93801c62f4ccd004ab5a68e9a5a147855ac7ab9eaaad3a1982618689ff1291a1e603426c008c2a930510ee2983f07d0e222838e59401396a281f000228ca960130c3404700c8ac415154c86533150) (l 0xf99c11d5d110048d574f3a062488852f8904772469355baca48252221c11e14e8ad6c204970e8000471804f3a63da90c57184630e345bd2d3531d014a6aab2aa28b84a211400927d8943c47b927bbe20100718d19cd1214a16d80986ba2d1f21662a9876010a2b6a81a2c993cc340d80fc0a5255b1b3a625612027f7cb02c0b0 0x2d4b845169fc5092491a5111005244737442b7b5b0c642b3a204217d5518021d661de80c18d697194317f7018a214906e1fe6aa8a8c078634900a425a17cdf4759a2a20a2fd13485e253196c09c4bf49a420a759a0a10f84b49a322e92180800663ae215a29f4f1dacc38dd653a95c11143b5a4ae0882402553ce81893545a4a 0x879a023906a4ab6ab2a309fe1320a570a6119a00228b4d7817913fc16e1fcd651169a2c4e2d8be9a6a0014cb4012602001103315b1004a06083c20ad610e8d35990513b44145e2db64ff2c4e8e6ab7a4f79700080114e0cce9140d06a2c20ac2d661deeca80c5a7c365a6b320fe45688b4271a2efa2d8d35b90662b62002db53 0x163b92721389a136468301620abd3d74b546ef49522d12e84e267a11d92e1d4170e72269474ad0b204e082a22570ba139abe75ada5ed6b480ff4011d12e29c7394a0e2df55cd27bc4307001b43a6c2c24862fd610c51140d029c6609d661e680c363569f779c8926811ba7341326426c9391142eedaace3cb5140f8189000209 0x48cda31e979b7396cc6ad719f94233e8a1e07104c8e1a01af2aaab33a1a10998d39322429d231901ccf580c48721a05300c130f7659562d3a805a27856e9d4cb818b86282af912b7173099c2b2723f8a3268c8b427097411d8ea7e023155817fc99e88289a4fe2d4d4901d088fa00170ae6ae729629d81680025c002285962ca 0xf34b5bd094484f8506827801068144024af2b4a31b14c06c38ca07c0c4854a0593f05e00a312a5c3846e9905dd914943d392f884d31a3bc281f0048086713bd403734d4159ad1ab5a4d361618464202387e463a55a650308261fef1455c40c24c50991d4308c9af99c51d5d110099355ba6713bd404702512080d231d2ab1cee 0x9431a11a1e613649860c002af37a484004a98cb5140f8165115487e4160c744b4ca01104c3fd01cec6b8a6129639e12c34343cc0208380000e986f404a348710ea023f28ba5131d88565f57d9a75e3c4c21a4dd19e12c34340104eaffe6368ba406baa5dfa8090c3aa5e9a40250dc90b4219c43a808f8d5a207b06e981e4552a 0x32b96efec95f05bc7b21761e285a0d16cbada218d65485ab2948dc828028e88ff061608fd879078c0c0f0319ba335c599021b2f9a2c166d180c363a54257947d718481e1f1174f4fcd160881a34100011c9296c7b01baa5ec834003a1430d3cf603946d34a0c82614af0009efa7ceceac7c31b579d479cca3292513a2d2d72c7) (l 0x2f07123014842f07022f12b5299b384e021789fae0d9040900071c9ced07095012053ba52f006a2217094e65b01513cd000910ee0865e8c50071a0a89e6946824704860bec206efad60095ee55295a52705c673d7514829bda4ac10a6b34cb4f453384ff0a9ab2e15ae0520303341ce401b9e9444187d47db118091902a957a 0xe8aa6531d1fcfc512124c1b0c527453d7a04383a87946a01315b50cd4d88768f6446738de5d6976c55421afbd81a1885ea19bda108cd27f5322044e5b9d29f910c2b94bf43c07478444fdbf142a5b1dc206965546b29cc153c13a326556c28ba3a1e748e88580b1815f73a7a321bdf6a4f7d94ddf93755c1a29eca0123ac 0x70174bf13d0280060004bedc5800994ec5eabe19a22c8682dba280dc00465008ce140032098b5a02127865eb53a9002c54044e193a89e944d90010a42098a62d6db29b9aa13af3fc9443513d9f5ee49afa141719e3620ef929b4cba27183252c066f4e8fe6a327d0a7f0644982ee8f463d050914c340f84354772c9509d9d52b 0xa64d75459659f01279c49a7cce206e6a92fada6d801941dce4231cd4180a803e54603782aa05fe49eb2a4f6a7b42a1240c60d1ab42d349bdfae33886f7690866406ca2b5eebd4a2c69fc5f12477ab6190644e1c68a870afbf0a0014d17d3d9457d661089eaa68c0208ca865b027153d204988ae57d925f2aa2a97d1ca7e2a0c7 0x2f56a55f8d7f372d2fa680cf61cecaba198170e52f899f243f5e5d0005333e6b68480086d8fa6971e83b832fe49eb2a4f6842450f05e07c0e5039c4eae0c55439d624262066d7b37a04f8262feb98baa224a951c07274902274055c8710bcbe530c3ff4488731253988f75d51ec0a24749680ab90205e5f2e682a2c622092c7a 0x7334c484a06d871cec533125141e98d03e6f889028c5684be50f8dca3114d42698b0003db1261c50731817cb518b82a3c5f2af0009ad86d6ce7aeaaf1d6a5478cc0b829ad720a6709fff4a273240ea85c315ae7200edad2113e68061f9205c0045345f494bac12a98dad953d2a5ae55aea9906605c06cae409fe09926d083e30 0xf4a02bc9146d140024c5612ad96c09c56b4747b27d337eb7d0fe339b5aa04ea39a4413934ba5f2a2dbaf2b051b1af2aa5955c123fbc43c5787be57e4c804044e6c8b00f5132638028001e5d7995fc4450788b04cf570be2058084e34c28187925905ac626004359a83bc35cf59527b421e1852722c0f0da09d4101ac484c36bd 0x42526190400890e9c68cfa3fb999719c27300a7180403b5f32d0e8ae45a389a15af2ea43a287a41a8eea58b4c3343f49b740c7d317fbefa141174b85a469e51185cad6959d1a2d240b1363a2a680cc858018b0b9e91806ae9adb2b1873728902ae2e86040239bac182633e91851947a0ba02c91880048b3ba0f2394b5101a655) (l 0xae014125776e41b1dd1e4075eb1da916076bf1a12b9ec090b70edcc2c95cd88ae9ab757eb43d4127bb730b35c588b99140343a076e30edc8d83a758ddcc8043a43a83bf8640ed501af0831b3f345c635684c7f93e396e7699b41be3040d1d146a14752b78cdf9d56229c89a1d03b58c254981a0d863b4eed39128eba24043f8a 0x8d70168845f563e0c000081208cf810e118f04a9738dae76d3b7931271ce56a60d1102ae2317ae4122c5a2401e32bdb60452004357407c8463c1a6ed72dc6d73b4277525c067080fb05cfd7e35077084b8ce21862e2a99dd2828205ca34d4f8720009500e50129b820028a0313ae55116c70fc233dd186170b88b990fe343baf 0xfc4b1e070c2eb6044409b5841d453b2159c67df5c824397620186a58b4b4b384551a7842f31d5e8320b6055aae02220a4eae8941d9d9153ee0c000081208cfe6e8115b1a0749c685e1caaa252c3825703a617447fcb06291b1207cec2aba0aae33ef105e01abeb904872eac5bf1654da9fb1792bf81e3b21905b0266be205218 0x3c929ec40a5a7c7145d50ac1b2a1239f4260d3a6d7f865e0de2990193cc241dc9c5e758bc965c40af14ab681a1028aa704b63cf45e0baa848261b5e21178378a427279021c0671cfb73e19e2d0e0af0769178020602a00f951f6e6bc4b2606c9ca860f045eedc8416090c2f008746b4497a2f0cafc01038334380b384a0ef24a 0x52d5b086759ab6555b800bc822b700188d2d38e55b125f1079f4d3ba32d199148d62f041fcb8fc6810e131180e7c50f676c460a80be550aaf00e1461db2a147802474b3e9a072a35ec9a48d62f041f021f2439492e0481e03b3d8283bbbfb2cd865dd64f8a62a2dda1f11843b10688bc509454205187e29096c0d2d8048bc52 0x5b1a57ae7022c5aa4bd4372e1add6e3ad53974021c60ea043842894f60e4c5f8d41dc595424e33a3fa906a3ba90ea589694b7e96eddd99854c8c2b9ad155e96dd18a0350eeec80c2638194066ed01dd11c34a35841497e09320aaf4b663bd146bba2c8a0bfc365582641fc8ad2464da17820ff0096bc5558e2c5e54d3ba23812 0x3625cb03451d0908097c52129c45175cf11cfa34e9b5e71bf1a043bfa9862115210e8b26562b2a2bf05b0620327c32e1b8082acd5eb64b70aa0334054d18057a525b1a106deb93500c15b0ad257b554784525eb56517114e44d0e81dbdb93a766e4de0193e19500f63441487e14b8e1b02626f19104c436012444119d6c6c696 0x625b06276e6167865c37146ee37dd7f25b9dbe041b8e2c05d974d62a1ba8b516c20d0460b9000d069676131467ebd7c531827450349d578a42526a05d469d02536bce3b25b75b85c453911fc68740edf0c849e7ccdbadc7fc91b0a4a20d142e0008cecb9e80ce2c1620b9767519fcacf86424f3e65fad094e22e864cb84c7c52) (l 0x3e0012af58600a1b75c453f8d0e81db4135f4fea099e0116bc806c04ae7b12aac76e47b9956ec45decbe5a119b75df091734bdd1e410c0142233b5fb59a7f504cf0028fddd11b075eb1db88a0a12add84214461a92e32e810f3ba505728b75081245cd2e229f0e4060acf11cfa132e2cdafe287b0152dc14843a2c9958aca881 0x8029ef482265df00a9b5e26da6c0084f0e301087afe476751ed47f520d4875fdd027c131a3405db1507bc55fadd7644a000ed018cbb618d157672beccf6c6c5423f28003b4062e5222284975d0611bf01483593cad557c807371fe4fe4f7a51ed47f521dad51a74e5d0d8bf1ae33a587d340820699dd2829484102df1a6bdd1 0x2e4a59a8980d03d1260dbab4f93c367400252ebe1b2f58a1f33f67acb23de93b854198c27a3a240b3220d0f312e93703afcbcec58c6a14c01202a2eaefee3415517c2a3426121ab1efb040fb60cdaf4511b0e39fc8504cc1f300bb2f1947562bb2231d28003b5a0d62928e86c010e0fb971b579df146b74a4c031648400cb945 0x96d06b7c621c97958852f34ddd3a348fd019d65da4dffd240833a8610cd2bb61d67257ca540f3a28aebe411af47e25f0012b36a7581c4ba0d0d2d6b42513623d08029d11280fad6f23d0a11194a57abc97ccc529d112897bc0ff8831afd83a0b1d7cfc13b6c4a3c82824c2a5a6cf88b3bf7e716484b01821dacb8500a3d0f409 0x1d7b538748acb555e2489e825fb62a495dafd6167094abd43001126dfa2d094476a13abced7aaad539972982bda839a2f1c485aa48884a35523b579d2b0c5caf6ba160e683ba2d12574032fc1008dba936f9d9cf4970e706bf2c1aab7fc59a8cdfd719e2965f73c5f1190462ff80740434014ccd388c9134514ccd388fca2c70 0x305982ca8fbda83ee58a981c4c69f4d0bf089fa80cb6fe495d9e53b025097a7b81a03777a75a93e8860820196c2506b66034bfe9cc3f35303d21b133afd2dab09509d5e750c3da96280220e6806e55ea52bf9b16a4db87c780308a706c529c9a72eadaa1a9bfb518a58dba009019eda75c1d882abea60af6a0e68be462b1c849 0x5ec3f4471d8074bdd89d130e988d30faf202ca61b54b730b85df17951dcc2bc727cea6fa0d5809b06bc529db08ba5808d6a39aa12e28936ecaa02d20cfe05b3d7974aed73f6ce459efda47d429493317fc66feecc265afc994b4d000800404d9e53b02513079ee0100d1ba14c013a0e6f7eabc40f2f4069109447eaf3a561a73 0x8026d217018b0603114475efd143d28d4ab4acf04c68c9148c31313818fae92962ab980ae85230c04c6d54b49a663c94acb0cfa00b8a1ea30187a0419d3f7598d3ff516d2b1c9a281b5f348f59452f05b4f6d6ab4f9dcc5ce54af4b30874863e71258a8f625351412f9824f48c04bc80b4952363664c96bb40610165c04a79c) (l 0xfcd2056feaab213283066631e906470ac7344301e8996490bae1f946346d74f35290443ce0ab6eb07201dd64115a6511f8d40d6a2fad236a046a335720c3d12d5e8c6512d453713c557c3422d77b4bbd79774527268a1e446821a439f3ca68897298af00bcfa00114b46c4f4a5e0a5a3618204be71d0040c9430b9f3cb596df3 0xbd86a2cc54707aaa830474d38ea7a41358324bc26c8084fad9ed1480108148a404c694b099c306829bb502af572d36c6488802fbe8a34eae600ba28024a260c3d22d6688c864289ea2bb89b3bb19a7c7753211e9107d029a2260bec50d09aa62b7825e8d152cfb2382869a815ae6906025e22fe5d77001dd16b500d5ef484d84 0xe138ba3027b46523ab46ef0cc1432ef656fb9acadb55803bc320c41d11865d6251a46068239605b04e430055b4905cbece8073316601717db25427323f6ea6519d06b672dc3fb4932a041024c460514d11224b3f64cc86f28a267e6b69a50198fc41ab8116a80c26b6dc9784f90cede49525146e09acd2263b4c6e98cc61a98 0x2ad91580446c0dbe71d064993d2917dd8f92f0023f71b24d8a01bde912fefe42e9a52500640433ea9f1101a02931740c7ab1b3a0189800081e7e7c4b9f46741ad0cd17f511391beb92254c960e13a69575a326474d08e64086b2495a45b0744272d8b2bad5408fb2b9c7329555250c47b02101ac9e15c62255508592ae8a40e4 0x658c015de7984baf620b33ea540ffd6e762a3d57b6bcab0aeb75ba6104b67546d218692a5ddd9dcee5966529d1052003029004450341fc099698c9f0d84f4c64013fe4a4858bcef965315f704e49200033ea6c94f8806f02dad8a0f517f7f70e2d00943114173ef96ca45f763e0025315f730352c1240d8018cca630027faf36 0x91c1434d40ad734897860117f2ebb80176f4289292bb1692676b6210e8e0433d260fbc4ccd3cb084cb602a2f1b192fd0910d18196918c029c833b5922d241b4868818022059b34123915977b67826006e218e92c4a62363f00988fad5db4b80148880024034e746ef00084deba87d6c402e02500120111877441483300526885 0x4003bbc0b32d86c411a049d45304128a2a1194caccae024c05b0477367a407919b46c6cc91397810b98005f4ced3cb2bbe7a52f066d1b00ceb04985097c2320087468642e7c003ea90ab506d6ab50ad4135bed77f44ff08f73d2086a2ffc6a00930fe0259fc44aa2e1bd128e440821ae93474f4c10a6f1e9a5492b57a45f9d7d 0xdefee1d7a012862282e7e6548348f355401c881ddf50cdc906d13fdfbd9491f186d028a62b035a4bf7179b156c8ae3e4a4fb8d926c57aa7db21bdfda67e4e9a52501867c40fe818e06961b489dfb80fe81640e32f10879491f25e01840b386a5254cbe56d301a3738daf33b4f2cc068a8ea81767226895634d4b9f99520f355))
(n (l 0x13a6aa1562165335b731c8442e940fe8540e12e8a667065a45fea46039ea66365ca9ef533316377876ab858a9c881dd01c80a48842040a50be89fe5d3fe466f16bdbbb96bbd95bee6b2b6c79973e086f1ad228064a8745cbc30002108f417d9f0a2fe43e96669655124e5242c60b7d4298afb82729f9364a7c5ea907f5b141ea 0x9a4822e8543ff3f212434a9d40b57fddcb6901197596c1d109cb354624204c368b99ccb636641517bd769fb92e1a3202c3144189468883b80441dd09bd750ffd8805c04a1ffb337b6a6ba8c643778cdba21a2148220f6210205285f5e2d13fd9245b074427207f4c14575bd3aa1750ae71ccb455494311ec03593c2251868ae3 0x2832d00089a8240f0240426ad3e37e8e0ab0958458100912d37916c1d109c81fdcc5177621d9e5188f604213c28ed82ad596108a40540e17e2652c1fd73d49c48c605458ddeb601dd17f4884cee0ad13c095c81ebd8c8e17d13fc3b55c23671ad22d640c00ee9bc87c49808c75851830798081975c41b7430d1c0b922f229790 0x9247c38207e94e5ee900096c1397ba80129200227e6a6c3c0301cf43ea7c51283c0761ec5a7c032446da4a851f480a43bd2809606524306274af3ed99fd4306e02729dd047a7c39426c18742531e3b12e80286213c2e801922f4ae25c3da2f610bd86b6f566b40feb9c3f8c92141dc1073f64865a4dea2db3fa061c70397ac43 0x7ed675e25c3ec79c18774527f701399f8d7b779ae68750e75d2f9696a5c3f82761ed0848065ead294cd06608fb2a9b50d3edb1629c568aaf842fb83e4df250d5f0a67f07c8a54df258d7a596dfa6006f00003a88f540d84e1ddb0f6a25a1ff480e8aef4cf6000932830667e8a88b42731d4bbc45c65059172b55322b463d0fb5 0xa4398da528c183dc47c701815e002422fff203a69504f63105215e6d29460c1f34999424f7347b35433d81ef6d0aae7584c04c6b89f5aae8b20f554af311ca80586b6c3bd7836d8496946adf85ee3c173013b812d290661a6572029d07f4e34c36854091ce608ad71f401f2202510cb10084bea3123180a83bd7c56c39a2c23 0xebac114bd64c6866e27c745a545205dd9a8cff213b586d713efc0f2ffe41211004b590400048233e11a8c48c6030734f9e86c5bfc82a26033efac0240017e0239a6d9aa2713285297fe412328cd516b657789e700e919f54b6d134ba53265060ccca3ab84c6a8fe11630389dabd6c36ca6da030398004845ffe4074d2a09ec62 0x2456879a4ca6a057b829d075dfdafd5254f5937e2417e2bb410a0c45688580271c74595e6239125a1f20a0c4de915a21600909fdff926f495b638299075f3b956dcb7f1993aaf685011b9ae5a0c199a8c230a52f15518c83805de16245c650532201c13f94a5b420c0a31906c712696ff04a4c09fe9881008da89375550ad147) (l 0x2da6ab10295b41300140b214e839ac1145535383e4002c32dfd4e7be49fb45df38af80fda5402461058da722b4aa7048646f563570022c8b3328068382465fb4db04fb4003c18e584c2474015f6286a08458a715a03df3c52cd9698650037937af0e8007ed26d3ad37dea918c0e51e7076b30eefa596a4527507669509fd6748 0x3ece92c0650037c1ba21c43a5c949f41b31b8be521c2adb05ec013357892c5e0004384302d552354bd0c7c38556999ded887c2e080dea2ea87debb2a82b4d3d24743832291dd091222cd693dd2d88c2a77a203b4115a1e69329a8458bc543e4a2a608456d5764cabe116a46cf6f91b9b361626c628bfc07ed2516c744a0d0681 0xc4534bdd05524f42621c0b03255a1c12d65c4b019400de0aa49eb9c5075cc6f8a69f391c116066d1cb2428752df1f399717787a52c065051c47a396037a8fa39d88b8e289a620be535b8eaf5383c1441205a7fdc04e6d8dc5710e22d0b1c5277bf5c3f24b495d010befa5512e8807a04fa645349acc3822bfcda0afb72c90a01 0xb1a827b12c457a299af51584498151d85e141dd0e2eae814495d0a0c49a5610e08cea39a0112bfd9d22becca0a645838704e4228d098a1439369a4544896c8356a0094d3514d35b46df698895927a1310008a4e2980e4a645839c80e090a1c9b4d03042048ca8fbf392a748a249ec51a4802014bb6410e09324d36ad4012819e 0xab6f15f001d704883d8b9ed10c0959899360d389a60c0f94b77a4bef06219400dffd1277629d70fe14d0addf9d807602d53f60ed0389805077719e2fd0b1d0dd00cbb9a0292c0bfbb992738b0146d53354562f23980060ed8bb4bf28b1310ca08e712fbc7148d4e5d284ce920019f1147845ba5f1ae80d69482210f697a40022 0x85011a8c060ea6ff4531decd33ded59b4d3c29b3cc11f63a1b3659207d2824ea72e98517549d53366948aa50b09fec6784551a6c70044a415a6ae957d97be5bbba5b152d8c50721ede70877295b10eb78a143509b0c143a6bf10feee52c2d152141cac4e5a0c199a8c51fdee454b939535549d9f57060e22b94d7612762e060e 0x4ea20d7428d304953e7934d73032d400a12e52183c09022c40e318126742c2b52285525000802428b0f016098ea69a15fd3c949545d5275154a168225b17375c94587895d70b5a245ca03a4080028e7746f179cfe14dae72561ab4a8cc00441dd74b634d9f500441c4d2a8a74087008cfa827b1a801d587bb18a74b7f52b462f 0x5b420481ab0215653718b130a88c40bcfd510ca390935abe93b42811518a8962124ff5d8cb171626a48106baba2e222ec52a58a266cdbe53b54fd31112e880e35147c9e35a656686630bfe92c751bd14be2cd60ddad30c813e741d30b129b6c48f94b7f99fe49865c37de4d261916634c2d2a742b77e34e344befdaaf764400a) (l 0x63549b87104480020099b9c1be852618cd24220106baba317ba09ad549098d12b6b1b092d0209203d614bc28f7d27ec20916c31c46d1e6b52d4a5fe90d57a7602db451d062cdde4b31a8de953a819865c3f7f3604d9c50a2e11ac57ab2d3c2858a706b0b148e118079f123d7624def08800cffd25deb266c06c21899097d25ad 0x4143a6f75f0a01196520d46d4de653f4b553949a3196b903cb4bd4acd10023bbc0052a6ef32be160d61b031759adad97d69981ac775368b34ffc9f8de860eb4639846b4b9f5b1568c5e0e2ed88665fe886c9a061b18c344d336afcaaf83c86437d68d4c726626eb098e3189c4549d5d0098b82c6d5d09fd4db7f32d6a7411102 0xf4ce2ba0297002407403ea46531e4d40ee3441609951a6695297a82c741e715eedfc80067076a42c36703294891f10366ff5f028742870a7a92ad0874782653ebc7a81ab7eba2b2046050a672059610c679026dc68acd2397f04510a7a50ecdf6b6092a378ffa40d4b1f0e0969782f6d14789ff095a4332df482f63004998449 0x14165c5334a0b1a033bcda83b85362c5c58da921980b35e1d02896462b90189c2c7aab29d0db2c1c46aa399e28b1aad6ab9a62230d8ff55ed18be3ed88f409f857605d31f4cad26de0cd60dc3f8df4cf215b955a05987378531c6c09a0712f9096446d0236804149a925c817022d857af068edaaceaa020b79755dd40e1bd8d 0x21125b17253028812264223b578959728b837efea814298079a71f0dfa053894d0a220139c6c6a7cf08fc72dff32e265c42be1d56496c5c94c092050a14bea48fe7e80e235aea8b5e4e50493605802a2651faa09382ff16160a6d38b8ec224a54f57438aa7134e1e9e10d667df6a144741181240172b15c697d575571557d72d 0x769f8de881e846d18e64a1ee4f2bd80587880434c5ec0940589c9d0ef95e8ae40412ef7f720615c7066c7ae0b5062a90072364866838a4c4b479e2abaa09acc208d843422d07707880ec61a37226d18bc02d1ab40b64ebe299a061e96484d3a7230536451033af06818bc12bfeaae8d5d068162c69a2ac055f74a4c2a646930e 0xa89cbccb00bde58b90147e72b0336a49755c5c049014239690b4e4cf00bdd8c0141958541a32d2fb513c4e6c960164e151188650e40f9d3652cf44054abbd50424ba1015ad573462f019c332eb4bdd3d0c7da297bcda031039ec1f16fe22c4c800eaba814070cc0073e4ad29e1212dc5e212cc2215e80cb78257fdd9403b3c88 0x27bb0aec0baa169e2abfead68c5e5958a63c7a073b3507543dfc58df55019e49b757b50315112e6098636975a0291cb70d083ff914f622098003ac814cfd0a8fd8826502be1492eab6d117253179c12434ba4249511c83440ca4bd8b402070d757dc1b5e0d1872d79507f559586b0054462194013a2f04328ca6413f96b45a6f) (l 0x46e451149b3a1a1c4307cf5abcb451e844b200bff9065098f368e0829719e55ff5734b1f0e58e69fea0fe011010ec63b99cfc5a12c3c526ba3ad12b0c00026220f5732ca14811a156521459a54cc059b99739d891f7255d8bc0500829305169cdd490cc1100b35e1d2c8d2800a211d859a662815f728354e668ff630d247c0c 0x63beab3aad6f7aa4da31780e82972e81254e9e11004ea94923298f36969a679417c08d130d860014e053e000802413b6b54041667956fc39dd5d149a4436a4cc269964779898408d4975a1db0c0029c000802413540416679715e7acf4229c11a34b086c23ac9157deb52ea9689d2c081c39d1d4024512fb604ea464720e77f8 0x8b9aff23a200d688b3716662f13daaf83c9a1a2c914d1d7cfc26736a01fa208100d070f553d37f62dd0c5354b0002f565d0008ac4cf4dcd129c7a0be35da699d0972283b6d0815382a33243753135b3725ddc11054d23a10d952041518b2f396b7726893af40c1dda1f140cb2b7ec4540005390420d53a9a044221340a81704d 0xb3b1b4203e4244019010e78e081922f8a2a82da4cbaa9bc51030f02b1e4164d1d0909e40c08b0463275f1788f547900e3dca7e271425732001fd928a1e04bb488103861f0355bbd5034c6da64991b1269ac452fb4cf6d8034152211018a1e8a231676309daa711e37f887a07744fb4eb61914eae213d854790b335908bc4f6ad 0xe8d8d29010fca04840638fe9434b03afcede040b36ced6217e46d358abdf92a2b0002b4ec8ba59fa7670202f9292ad701232254153abaa4dc02e952fa3a65468280280afa7f16e106367e4a8ac00088877326b1025d0c3861aa00948b43300ce64e7507ce842c002144f321b37ceba729888aa0b6810eb6dbc8262d97a0a9c76 0x60099dfd2622d1d42b870087ba87967883ee8aeee4ea42838b8c84f77d672228d033f7720011b919680c8cf4da33bda0c45a3a8170e391a160fc0c60469b24a6232bdc9ddccb20fd2df40dd4b54df46c0c8857d0abcebebd5a06eac9ae8a9d505569996848cbb0a9d9e3820649139dcd3326b01558fe0afa15185d36642d0ceb 0x893c18b0018e08a0217e3a2982559d65903ba81878159ec1ee022904014928da50b0631f44509bd41724b26a0f60f701148200a4946d298c7d17a80b08b22941d78653eb3ef4efd88c50f025c3e50682ae06a1aa8ba64ebe680c457a4c00c224957fd2ad070971b0d681a40626e90e36ba1981701e7a6a45300ad37081ba89ba 0xe037315fefad4d3d084414c8009b8511d006e3f6817a118142980e0ecd790756a52989a19fc6721d3010964008ef462bd265cbdd0bdfb4570bf2a302ac86300fdb80dcc57fbeb5d080091fb532014070766bc84a53134330088064d3b308dc0185eec471b6c6ba0eb8a1e25926004bb65da67c6b8624a5d13c39c859e2041c89) (l 0x2b9485c27e8d6248bb4aeb10215032cb3e3c2ba2e78390021de8c2ba5eec57a4cb9300bdc56198e150e749cf4f16606ebe3d7a00fd029d5400379fbca6a4eaa2e3695a020bdf5025a94c02f62bd55b450f57755fd40e4dd101cdeedeabd3a1e2b035ca18ca3158aeed22804750114503542d0336f3ed15c2fca8c0ab218c03f6 0xb559585f4bfd0d11c69be67b702ad065f1b5d9ecd15fcf5e131b827ab3b58503d08d0de33d3a7a33aacf3e357f857814804e8b3b20c1d7cb3cdaba003e1c6907a6605c13040bca63e3aa16bbfa04ede65a5a79778af6af62e84ed52d2da729897aa1418b0018f3c9824fc7199278f0e4f956021d173e014298f21294c4dd0571 0x16370b5309ee2116a03d7250f70b4f5b482140231882c0dc38825233219c943dc2d3d6d2085b500104a0581b925ec99a0ebada94e86804ad06318688a57374e5d15d2bbb1cedc5b0892bd81b4ffd143c96b0186d744d260e86670957fc0320510808224bcd0acdc6a661730f35eed380da0a664229a996ad4e605822860d9445 0x3c815990f4faeda80850026d0237028497a0ebc46279040c73a04b8688eb4e12287a25b8610ae421bad0225408b79e27c36c884340c6c9da2b949941cf7e1b010af06ca3adc7a79a316842856ed71031b992fa3eba12f80412895ec0da83b889e0e38a2ee3561b8061296172d5c7650d008ea28acd95d509842283669c49eedd 0xced9111aee6ac5a5ab801d9074002316bebab6b89ab5abaea06bb68b89f3c813911b3e5bb64c0d96ae000d4abebb98a469c4de6d56b7e1445b1a4308f0b392430436823a798102294caf19c40a1fe14f2056643d3ebb6a02153e38b3208ee5aa1808bc8c237003f0048c73521713daaceea569948a1445d55b54434d7f02bf85 0x60e6058228d99c84b5b3c46d0fea3090102282ba4f07192805b90958ed4f43157351cdb15f91488836e84aaaaa7a6c8d4bd60b60c64fa6cf505282db0b06b1f6d13fc25d3617c16db4e2201fea42181012421997ba706a73a451070b40c7d140bd2817a066a4c162cb6ab8eaeba0068fdb2507a0946c08a347ef4e1201fea28a 0x1c66433a10bbd40090b1bc0003286ca3b7014cc1d73601a0addce51a0c18fcb4d3a59cc403f0088c65180665042a107086accb40d6836647188f4c1d86f5bad32f49c1c9a2910588084e9d0c5f783218914ec0084fc62b0b53ad86f0ad3ec0041f06b0a20006e33036ca3661a23edcd538f4d8373a7299f7d3eda7d7052bbc45 0x22e20dfa001e80430200382eb39d194da52b352b20efcfce228009f50b90ca219c6fa6269cfaa06b7ba6768aa4e927823a55cfa957f3ca22c61d2640280e16b44303c1ce4b5f49283542177fc3089e0ac67a9141c34e26b242bb05290846abdea8f52b00090b0451d85bc16340816a6d64ae28d6178de0f505971c900240037) (l 0x5c1d4cce3e553b49143093b8f5d4e0125a6549c3ac890c6862e923e5cf492312361e6c0e5ae21c8988cc22c0063cf44100c38e248aa959680277d571d7502042e6204962c00639aba20b04000706574d657c860403574e2420b082d71564ac0e5ad0028da240115707c59f00a14cb284c105fe201f0c92e1681857e3854109eb 0x2884894df400202d8045a9d19fb00f70940a28044b635d4937d1f01627fb063686a1106cf8a36beb74cebd3601a00c78290a8cb4a10458da2b7b74b82965a50822c004fa81106cf8002d6c26a08b811601ee4fee008d6b64a0b6326fa1604405b71d73f9b6aeb82e9cfdedc0063ac5b3acfd6a455a68341afe0b3133236ca5ce 0x4e70794a00cc0af5d794789a9810770b5393c8540880f6c009135408145a0c9ae4e32ff9591803402ff4df402268008c42f12e99ba1a2e2061e16031bfb02a15e5aaa24b829416054184a4e062e28a48a07d5a0b247888e659e8cc1444df42b43a000202dad4f3ff82942402c6aabd48d1b209140fab411ba8e625cb954e90a8 0x3f88583f4c083f0df43eca288fa2790f93a10f822723dcaf83d8cd68f524a0f4224a3ccec88f22323b6342621b140b85444451f6ca389b306d026165a0e4a501ea02c32aa01c193de55240f3bcbb8b2a6e567703b5806156e999da71f0280c2e1210bbb47a0d8385a2e1e653274ee3052145150000ab47ca93b50803c0200cad 0xac0498a5849496769211a09193a75223411921340f9202716a3e43e23c43c23a630d470e1651b34911a35911929911820f1172a011627f1152031142a81133ee24488dc444dc44409b043ce3250e26410d212990c215590b20ef90a27224248a042099841c9f84188996414d036410fdc40c910408cc8404a2c4009e83fc96ce 0xad025c5822d99ff51dd6675672eeab4fd947959df48125711c88c0682f0d7a36018f27e9cad2f939494e0704a64ecb3e57895353f21413e32913d25f13c2776a765d827447449c99289c15b09b9a0ac9b19dd26a7462686827266648d4c8c91a9894cd30299a5e4d34b8db04b4f044b09c84acfba92a23012922af9283c6949c 0x5341e1b40e6ba944b3a53bf95cdaf5f41d90822c2d9c99083b560050a603850d062e0150223822832aa406265fcf956837b2ed6018ca87a573bef2525fa4632196861b546efe7703b580614034d2e1210bbb46c030f10b14cac67a006078150a0af41ba58d5cf3c31183ae93ed0bb419bea2581508807f0b693850367ad48b43 0x409485223e019460b5c0332dac2e0cb55a02772e6662e40569bc023f31abc89270ad04ee98ccc0b824d0aa463443f4ac540aa5a558cd1290c6cbf8ddeb60974d174f35a497074378ad0163849b34ad0791df408ec2520b0c220d9f28128ae802b22e3c830d09c0e741e6867a45054251640683801928232819e815f0460a42a2) (l 0xeb8565a316cb3aa110c3c830d14cecf5a916a07c406cf85b527d0eb4b8f40158e8c002fc06ee482df40c792927484e468ae1172a20998451ff00256c2bf4c5b9452d74b6f0b25a5452341df412932ff7565aedf40d51c06514c0225c42e701bab719352df412905861106cf96d632d5685cdbc5c8c89f51d045298cc0b840bc5 0x2fe98dc5de9d25a9c642245c017178528440a701bdc2c54088cb15600b1d41f91ada54b73326bf112008a0efa32c84a4a1165fc3dd1b02621e74a330a246972f035ef2254da28932d12fe61ead814089cd102e0c3d2fd4adb91079d1d088fadf66fa1f0961d6db8e3ac44058ecb1235b4a987abf112008a0f5a57d196425265f 0xe0d9a36e8c9a3d1260e8267c7ad22d5a9ee3561b801c2e9eba5a018c5a187ac61d17515c826d560ba50b83954da801f0fc9c44b77560a12c46232d003e24d92ff42380a271adab178f621386ea0e8ba882c44da1780090b10b817936a356c0870e88588b770bc126c0128d64d2171f175d05c1536ae886f9f28a655ca10c0439 0xf8bcaf161a5a9d7e22401142b89807ba3ce8988512360c3d0288a044e1be893f088000fbc30f59dd0948f3ae8e9c4a10411f8ab30cda23130f4002186ca8f6c88cecbf8f819522a8082a423890c9b2a28530a363ce8cda366d5fa3d12620fed2b0227a18206c509e195055e30f52616de13104a76e0f3ae86ba3a04172129094 0xdb213a26a5134b95dbcb6b52637c2a110c5f294c0048342f9a3df4a8440ff058371075cb02a06bba875aa56812ed0ea65b696afa7452e48384bd36d61d17515c826d56017174ad851cab62400f81476ace342f054088d0022908c8bc26baa95d4997f69526d6c49d45b0a0e88b80b1088395560a16c5b9a83118950eba9246cb 0xa8973b6c37a986c82ac1ae18044632906d05a4211d4837e06ece5ed0ded256cb77146dd1bb40a2316970983b56028160f4e0d50c8f5e1a6ee044343d03424ced8d4b31a6eb71b496f0488492119178b7a8910e6e9ed0d6a19cc0079d2ded641a96744e56269dad50c6601f6186d0788767ca28443af05836a68e945aca0f3433 0x43f897f468a2977fc3c21391c486fb43d810168b1903fa0f6a10514ba9e2210dc97884b343b85bd9c0a290ebd52d75816594d257dc9c65fd55d03d22c8212259a5925b6080b42a7b94a54b4b7f059613893f6c4ec98a1cdae2e5445762f46e718c3e20b0302187b4636787e55bbaeec0832fe807e59967f43dd5234097004d2f 0x3b7424e8a1bf4392249ac059786fd51d24596861b00438724c6d9d5082e3fa040eb0b4686c02e96e55d5d75b5d8d43551480df9707bd12156bae96a863e6b3fa187eca9036f764755a1736f1ae152d61372e525a3779681eac0802f2dfeeb29a320d464af69e9a1fe86da18e8c8a442031b95a20c183be48b3f0202d00ae827b) (l 0xb1288826481f56161d5d511e7400438fd4144eb0e231c0a37a04c2b21b5edb7ac9c150090c8f778cf6be2aa74458ccf3bc9a05175f24080b444dab7ad3513d28a440f09883c5a8d3951a844475f137ba2f11ac0025a02cb0202e0cd5e8bc2e0c0804c2da684884fb105c5e510e89136ff9ea5bd9b5f1ef47cd67f40671ceacd1 0xb7815014fba03b40c51de444d20c50745512bc519c47551a509483141479be891b119c0521b983dd881cf5268030f2e8d13a04b9384a3681d8875a4d52f532d3eb99b57124dfc12aa65d901897047c245920b4635ac2749185a55f86ed1d3457219932f65dd30c9576a11672bad779a6a740f5054263149212f89668932aa82d 0xa3c5c7818471034d0109d40251e891c062e3191ba6beb1c2e2d1101448d2a28cd021fad3d289f096a89b062414344b8bfd31740870969aac312249b10627856b4954f018469608baf9acaecc61a689683125fed6c0108284ea12eb6aeb81e89d2c3170888c6eaa1134b874f28a0eeb25964e3bc1bbdd141447108dd07931c140 0x44032492ce20697811fa1a10b8838403f328f19740e90022eaa0458032bc09205c6ce206a23075d36d5c94a02e41988da7a9149cc2012828f171e06121a8e20c646eb1c12d06268ab514e050972efc025a0c497fb5b0ea0284974d1713903dcb934828a5f2b59beab44caa7692ca2520c53aa844d0f745071aec92f30804a0 0xcfe6876945980134221b436bab58284b9f19ba77b8004c621317775e0d8eb70b0d48e3a66e80268af452f062ce0e1a38e86a4cdd3149236633c4418d04c5dddb85cd520f75b5f93237785cd9a5d965367eb8579af0ef101b3430f6388010313ca4c4923aa98e2068c21244dd24c4874acd9afb42a9d6daa83ee0a1cbadd5408b 0xf0b4a545725280b9275abddc36886d9a871a0b48704b2729840b722882848925cf8a94e81d25571cc427916090da0838f54c9a54bdd55bac0e4e86d176d00279178c9aba10236a9f9965c2c06740bfc93d60d1e2159e946293baab758b040e4e6274968013ce6aba5ba0217843685a7f2066545a8b7188a6a17364db65941a26 0xee9a6ad3e3d659c5a80e64d5b5a3b8b0aa30d45f9cacdd4f4a0a9b2340223d15830014898da0011d00214983969746fb8985a0a13580408a02847a09a87409c4c2d18d0dfa719a24c62131158406aa5ad4ea75b0cb6aa2c1a1c41d9cb0d1a2c0e923135cc5a02ae0b044f3d80b025c4224ebea5e4107124741671034e17c40ef 0xe933e16148c6d551ec6a91fa6812320c5a20d1327494dacbc8db3a34c16190d42223548fd3406cf8dde98e967156d9455340923c68404172646d19e7c9e2cd6c369140820b1000802443d1df68cb100759449d18e3f7d09d24b44cd4cb55fb8bf5b3d5736d2e1976e111a53fac1d35549897a0108624ac0fc13344a2a5b146a0)))
open T8 in private def ad1 : T8 := (n
(n (l 0x444f7d580bc8bfac808633fdcc6a933e2c10a54a682bb08c433270e8fc3f889db3b1b643ea17005fa8df11e4d2e72c9392909da6ea2b09d21eb5a9c06262dd2ab41acfeb27a21929af18e441e35c03edff85d3a3409ca85938fab01746da7b42e3240d256a7071cab105bc8a157746b81078cfec5f5a22fee68bd6b741c00665 0xf649536d2cc0e220133740a25eafb2100e0d4ec81a6ac6f58344482246c028f9a41806497d14762dd030bc660002204948c5b2656eb0bd33ebb284869a055740a329a16080c42956f02bb08c695433270e86856b47e1fc44ed000beacec80b6d9645fd640123d2cdd0080d1a550afd2a3040bc457222932f695402056e014fe8 0xc80245f22e939b404d40c8046095b6d0d51ac33b42570bee760386a8093a41c12933b2a079547386322e10dc9a1a3ee9cda81140cd67a0118250d51ac01499da2f10083e05f291a4cfc0853e33b45f2d2ea463779fb635f88b719ff27fc24cfb6c80334719a17a95ac504c43b010929a6801d41b2bf6b0062d559d0c3d40d8b 0xaeae89248334b24ccbd273456d1ebaaf403f70ef2394d3d0d08a0e00148c0224beb4041121b234345b22396a762b461e98cb446201508b8030806600732cb168175c128bc547d061d54b4759a171f119da2f108ca082e9c15f84a25b7ea40009300ecd27a70efa85c8a5ea7843327b455d27347df0fdb04a1b92452bfa3f1b34 0x45070088ea84664d40724e6b4a4162130c75ca056d090a32a3ad2e86e03925068c245821110848b3a4fe8944d3d358081164a0c4ebd2b084100080841320092e824233b46c237a276ed8bf80c84233400905e98df6b79b306bc6696892526094333457d610c7a82450420713a74ac20c71844b94d10713fce48c400090389af 0x44fe28f342521b952d2977d3026284111c6423812ecd26a9551dc2ebd47985734ea5d00032125540c7105115a6e680245720fa52d124ba628437343823210909b1a51690ba28e933e73224917560a88e682925c21353076ac0702d1ed1de09c8afb6d6edc0448f450f44a2d3e29690da41943a2de8f5d5fa021178d53ac36b1 0x2b9191b7ba27f88684937345221e900e99d34b1bbcd4d29745fda3dc16bfc5976e141c1729329cd593684d1afc43736ca39dff08064a0d6a488a84e4b314b0c3eb302cb1865d41a2a169e3bbe1598807e871128ba0a3148b5b5212d06ab236ef43c21291734a4de1890da5d1a2d0d042ea5e8d8d0fc880530d16d2d3ab36a167 0xbd6249158ae46d9473aa5e81868fb059e1eb46e2cf3a64003834492cb07ac472a625a9ca5d0009dbaaaea904aad1874020864340fc20c55d9d8536804428236394ba283dd423b4e0d00dc8ad26f523b5347246d14388864a8d3cb47e27843cd7fa531821f09c4d01791ac9b5a009800600e0d008804394a681ac9b5bb0a171b5) (l 0x947a89b8be362347c5d70fc0262da9176e70763dd0008cba75ea987231388084abd287600db6f4032a368aa966159640cda83c4683b62e985e1926d1b000149825001209910ec3545df8bf452187ad8dd63cbffae3ecd2bc3bd5622a6be8066dad3ab44d25068c9aa592ab40220e92e824236340b20511a89776411752ac1c1b 0x7eb27112e554e2db750988865de545a69e9a5baa86ef1aff654a9b1a09c1a0013eb2ceb3d64359233aaa4e94da7368cbac70f8d4589a05b34202e2e8024145110dbd1b0946c74826f3a085132aa9b2c15717758425a131393b91966c899c5907464d3675d54c70f7d4549a05af41f2e26800405260200567b32925a3fc0a9050 0x13b2a6c6a27168004012179ad7592d2a34e8d025c67d6387d6a304d02ddaa5e861eaaeb8fb22680659433ea5984465170d4012e5e9673ca109008cb2b958f468605a690505e496d7f103e41ad36404785cd2534832434b9717269209be9a2dda5ba8e24353af248b642d2f1c5c59a151a5241148d206c2134586586a642d2e1d 0x5c8a2403fa512aa7ae95fb88ab902e4aee965a34e828a220464ded95580346c622b91a77e80044c4e66e46291fc15c0a5db7f5420624703246d0cc450b4c1891f0bf88212e572ab30b0a7c82898d06b4d90bdb29225b48324b49e642ebc8bc712491a43eb85421961b93b93ac9392ab30a726e4288a5de0dde9268d7f483b6d4 0x423114e45c2794c125b07926112534f609448c00231a93a34ea724fcd58498c54ad2cc0121219cd07e86e3c806ed01ca459c7a2c914c0d4c220391e05fa38f40bb4d810d970279f9904240943c02d10ec84be31b87ef3e90752e9bba696346a704fbd580a91a6295274b308cefc40023912eec491364eaa6387469f5ab40add1 0x89214a696c28413eab0e920460291080471b722366cfe83621e14034f83700fd0f444733fa0d8878500d3e0dc1360f4447244aa054e557f63290974bcb4fcbae01e585b2534d9b39f6bed386c9ff187483a677184dd07ad4e4063973e0aa0013d825095d48c012318d5a9d13f75622187a95a63952f40225984a4352c92ba344 0x5788a16697ae3cf645352120316a3617a62f3d4c6b7ba59973e0700c533a2516fb4bd69173008651f222178c5271889a28ae6cbd00fc0309c8027464492e50807e902362348ee1d1b60da68124944c595216128e1c98b452f1298812414fa1e68a581066b038060582381a6345d21c10cb1dc86668d73004c4002a769cba339b 0x3890122561b5f4d28dc1d33549105aea0b426752265ce79d1074f3d1b345c4f687d41138b242b425a34b8d85e98bcf531adee9665cf87ba2960700c114c55a676c3b19ddbed98e6dd058dc5e6053f4572418a4e25118cffd788ba10207d68e68a3d83161c2d7c36910c8b3f48784d40e00e30dac46cf287f25ed8a4d0e6c0946) (l 0xb90681680240222d100c85440420e99d57cb5d1d0d501cf4c032a8e8b2691f52367cffce44013f51f47153dc1cd10047720f6b27a56a6aa87f8e5b3ca20097b6297439b025195e2a85ba5eb80c182e60661f9827a6d22e63148c48cf278c4a1ecd6291babeea4c0085cf8c66ccd480bc62212f5008d2aaa1a59850513160e200 0xe00e4d1ac5eb1ba64a918061610189801b13ea011f4d9df5d3d0d57e0498073d373b4354763b62e985e1934d1b0071af59e75d7d4985df84a3abb50a87f9f1a01916c95da81c1bb7468004b94052a9e9661590b5c922a48c2ab84ce4ff4bdf63a881a297b1620e8189f35f3d3db46fd128001f152289301735caeb6beba18ab4 0x1d01b5b4b1d1d74b3b22c98945d09e1e5a2c9ae5b459af585d60f6d14a920d9141c7345c21508fa692708846cddb83d0342bbab4f8944905e687c48cf1309ba87a403f2cc0a35aa59edd5a181b336c9d00c8086914012b0a0305985e433b2f4093542814e2a10d1e1bb5a1f085c4082ab690442b74a80218811cd1408b244d40 0x64d45d98ee4aaa7e45d7871382a5d082349b9f2eb94925ca0ba31cc875f3cb730018f210b9f9ab6001f91f8f283cb69330fc4292b0a2e7c2a2389963692f32eeadee12d256b45717ebd4434e2a228d028bab5502495660013cb443226a5600091049ccaf4ddb83d15ddcc0ac68945a7ed262c9241263aee267b68b452f5f410d 0x452866895625e566029a75098d58c104090108064e6419002173e19c66e2fece8f9d00090769001249a48b052ccb6db3f4062b068aa919e073d3008d27e147eedd01cab7a76a2010cc81a57843f9fe497da2010c881845a28a26ad3e81f95092b6f4c52d31483f45efa580a447e22ad87e5424adbd314b4389a4ec2911f8914 0xb040cf13dcd2c7bd14c595502ec93489b050ed57357320092cc362081200be597c6e50a10432411a194eb4a5a94710446af51268608642d311c406378b54b5ab0a7ad3add187b413b1f0f6ac82b67569187d4a896fae27a4870f4b5d96b5ded5bf6ed4f02001b1f5a4dcc162a5986840e34ea7ea6134fa169a3c69cc80423cfb 0x3a9f94b0a49cf1d89dad23a216c29029d51d5cd3022a91148a0f7f0842369148991a01f930583569f42f6f32ef7302e7b6aa1c1004824460d1988ec4c7d0dccd3a00104487ea735c8081245e903a44a4e5529e1d886da5e5a7e4001eb8c2d9b366aafde9f9b556902866a72b498c26e956ea489fd08e44d288e9f06e01fa22c8 0x608bdc3b202105485c59638a97409a8102499228a1ba63ed2ae5e1fb55efd00c828562d4751a887446d20507356800e067b7f0852f18dc453209932740221c9465230b3c0b3d003a66267f68006f1575d028d206b2e6a20c9234480159818ac54bd34420c6524499a3571d663f1344347354a998520b78d8483b0296800e065a) (l 0x20b5d40aae954159dbbd1c9a369039d4b3b8d408790ed031da40b8ae8922b408eb4b6d86573d67eaa0700c14c8134b6d250b75d2c62490010ed32347d42e12eda57c16b959ed102e067492222be0065c81eb515b62d843e4c00e05fe060002283a27a009b2f781695b01ae85edabab1eaedb70b676b57a846a428d6569f008e 0xf0d8ce97321ae13683fa31922fc052e2fae711a0253e2301184917a04901cd5da031ac74063d4a031ec5014f6a8086bad00c8eb6011afb40136368004e72b16e1aaefb72a0298bdc0020b12cc3c23e9b61133a8c10a5341cfc14531b51a09b678830019e40da47944f50ed3236fd499d00cbe5abc6c3c4ab34b7a96b0b855544 0x6fcdec0b26430721091a513b431ecdbe312213a26680ade8c54246ecf1a5f92288ea4d1da3163a08b198b47ad0ed3266552cca63c5e245d14468f46ef6e0966ea8bc65f1516fea62d4c3a98313f6eceacca5fd4bdacbb685eb8d004b31e4e1264c981bd1c2e0569186c9ba5dc82385fe0182c21091448d242954b00f6c7bbbf6 0x1eddaaabbe8f669100415a94aeadc02d0af6866a17a0412fad9cbc600d275109d51910040348c06284ead5a3f902b5f124647e80a44f38ea0d68366d95407b4cda9973284b1f178c36b1fa0db9fad268cc911754606d313ec4ea21dc0f40bd013447b87361dd8ccbe704fadae80440a203101c80ba9d292245134b4d1d3fc8a8 0xdda7768dc56e89ed9f7a2a07186c301bea6bd0168ce513d4474254ea6d356030b3ffc8ad616601b6cb816fa9a702bb04eb5e9b3dba7603d04c919e041031e33335008812496d028820414209117c825b3d68201fd30050c0b20564ae8c66ae8f76a68db0a4f97cb23482075917d6000f35f4a97de12b0b6cb50022421a67c531 0x60210016da9d64a5ae6b24897de6b0bfe895abde01920c882339014818481f0ab326fe3cb869e85c6e25ca117e6e4530edac1244aadb74376a2fb4ddb274d6018b36e86ed435a6dc667a0a84a8ea75e973013c832208ce56a28ca9bd3a805a15ed11d095c0734d9808fc3b6f4d85f40c207b80c49382b5014723715ee2c05b6a 0x45cf1aba6a69245ac5b80049b58008602a5a2a3715d248f3c9ac103f4129104916000818d5d35341007de9e74602009b7054692472746d6b500f240fedc8d070008fa61e0ac590682a09682ba86a44129893e474239944f7ae9bf33c484f74f6e4d601031244883016f2847f50d631d3574d4dca105c6e45e25248eda8bf3187 0x58ed50c6523ca5952ac2b749923e92e524294847923c144c2e714279d5f2c97205a6293d642622da12bbacbe978c22a841e01901081a407229381c40f24deb07a28382e41220a104c830419392adb0871060daf74e18e8701b4a6393af150406d6c8eb27a0810cb48123c903c88eba389d02dada682a47f4c028242eb838d2a3) (l 0x7e8fe766273692a47fda475c5f000905a6764111d0d55a4392348fc4812f1cb59f494b71369b5add11d105af9817aab3383f4a5510bac046c88f2536756a00276e4f964b99114123675a456e01005c65a840fedc835dc0b2bf54b405d8336c8e8959e6e5fb9b04dd2da564f595d20cb8be01120f11d234a26d9b2c837688d6df 0x5fa5b3949f5e3df79fc2a75c45fd3a6a73c906da88d7ba72c437cf4209de8be12a71de6a5e20a17dadb5a4e9258895a2a68d5a6e120365ad4f2bad95454c3c60816136a5d2f349122ed8e4f02eb2290e40020d104cb3468c97da29eaacfa54415b8041156e969afafb69527d3424ec88f25089c2db17ee59992ada56af4802f 0x9c5b612da37417d066dbcd910179a9e70d83c76dc15a42af02036b008ad4734895903edba0d905de04056900894c7f82dcb8b5cd2256367816966253afa69166a9d26f41a229397f6df5c57602d2e7607d8274042a8a09928340320b90648385732c096eb24a78c5691e4a59a5bec0facca44907082a69df7aa8466a76ccc790 0x1a436a4a8bb4096c29a05102d557a2939e7ab96541380951af1955800e8024152516977a1aa06c8a0e0298274c2d81360bdc5f4062c5683241f2101078acc388fae83e4192746ad4f752ffc03103759209f6bed95e47b2b50e8d15ecb025da063b608e8d008fba95a6832ffc06eb242bc8f64003fc16e39a44ac6cf004c39a03 0x5f4fc25a10448265663609264255838319ac2eabdee8e9e0503c574f42081000949ace1c7083241c20d113dc0120d986f4ef21c04321082f6716e35a0dec65b1987dae66b3671b20d10648424c2395a0a93809a47ef5e32103b8c003ac929ef53d607ecdf68e6001308e56e65ab282a6443f7afce838422f2fece2fa6ba9a6c5 0xff942ed9b00163c9edd9076ab3bf3ae7bae5c3eba7ec8c00e212eb87acf100c80240020e909083c415d3ccb9ce4ba311d6d3ee2cfc1dd11ee34d8db6332f9c8c910359d201129740020e908c83e42021c20ad83740e24091d1d4f9bb54dc44f91d4b7884376d50c6a7283c40c71d2db2a6e2c2b7bf423d7cb4222467db5932eb 0x9a27f801405582f2529270f284cf55d645d3a74e8d088813ea8a063802628d2308044033846c57aaf7dfba0e185f416255683e4272293b444072029010842426205aabb524dc450ea623cc1738afda83c5714e577ac87b39a214f5ca82d087aaad40e385ea92ab1c3a80ca0b80fad016e8029084e5c06083e527d300dc002554 0xaebe9604254f969ca000db3b22e9a364390b7cf46855ae46c3dae16dbba257f1985980e27cd90e8b3780022136801f02d83e1302d5098a5341202ad231c0f2149bba74e9d1a4e15756e0811027c1425d121ca26e9ea68c0317c62c08029f2ca520010017dad959559bc301d640484750254de125d270a8c883378b5022268390) (l 0xd3431760ed004b0280c4072d2102484642a2141d7d6d8b8016243640020bbc42e8105b38376edd853400203108884e4bc2175813d919fca0d6a1429c8e0a88d50f91803361194c7ce8d5480d6921b54954950d8e9706b4b9404eabfed26a30066c282119025c11241e41a4e144e1cda5f5a1d71b59dd1d3d50bb99616dc4124f 0x672747302c9eda61223757535d02b6153d4a067c1484dfbb77e917ef26a1c82070cbbd70cdde255035e37156f3491da84b71ac116ff4002d2902884842a21490034c0b02bae70be24392c07a6c51a00104ce45a05e839b0f6d33a11eb91bc035f551397a52302f30d8c53400201988c0529ae959a4b9ad7612d857790179a293 0x8cc0214d5fed59dd1b4dc619cd64b0b4868402200680ae8b5181ea8bdeab8720b0866406203900cc59a21930609368c12a645d92772bd0b3724d8cd28227e80c40121910108067c54012001e2c80642820114188044012d39000bacbe54ac25912c4d45608bedbb4d5e16d69f592d0275a9da4c2520010a88585ce550878303f 0x696a4aad6a123a419524d6fc57638d0d0abde7a69d48f90df66d1480bdd67c501ae6b76fb58af60b2a5740d289b784cb585605d0b484ae079a92d523aa43547ef350236f52857972a3b62085a416f8a7735e836d7534352169233de4d4b480c42c204b8524232179149c0225be80e43020490b88084332e9a6f880bec39546ea 0x55ad8ed048b524c950363e4f3b3c6e5c3db4f5dcbb72fd25086fb15e9026a5b29eb3220d3dd48131f29bd5a7cc9b084ef59764c724a174cabb0236a5716a4b22eb2000d4a622bf6d45565a92f6f02d677592c312019419c2e762288b3fcaf96591068eb2303c0012f6ea4f15f616d9b04ceeb258064d0720ca92009083d30404 0xf0304b0469a0f951b72ed248855851b156d4baea685e61b1906d4ce608e01483c5a5a7a0bbc496df5bf0a40f83442748c25498bed0c4c43e05abd8a83b0669466c1d8874362293c41a68ec35a0016c500c971a17902080a40a21a12474aac1a1eba5a9cd885d6a98c7bfd4be0b3c0f1244e5ba89fbab6613ec53b526b61ae9eb 0x861e07b85fa061000acae02107081c4032011a9ad8fe80a46c77434052d63a4432340b202178c0e33ae86a405213f84be27ba46e079000b7be687863e610022a8681a4022001011c032f2e868732c022483b8a800491f0b1c51f0a9c07200185340d2e668644022b4fa0cea6e8164002343c81a189004b89a1a9000a6a86f 0x2a6f147a1b10189d2e00903cbb7a1b1) z z)
z
z
z
z
z
z
z)
open T8 in private def allData : T8 := n ad0 ad1 z z z z z z

set_option maxRecDepth 20000 in
set_option maxHeartbeats 320000000 in
private theorem check_0 : checkRange allData 903 0 (BR.at allData 0 0) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 320000000 in
private theorem check_1 : checkRange allData 134 903 (BR.at allData 27 467) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 320000000 in
private theorem check_2 : checkRange allData 88 1037 (BR.at allData 64 1015) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 320000000 in
private theorem check_3 : checkRange allData 63 1125 (BR.at allData 102 276) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 320000000 in
private theorem check_4 : checkRange allData 81 1188 (BR.at allData 143 461) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 320000000 in
private theorem check_5 : checkRange allData 84 1269 (BR.at allData 182 912) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 320000000 in
private theorem check_6 : checkRange allData 100 1353 (BR.at allData 220 975) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 320000000 in
private theorem check_7 : checkRange allData 91 1453 (BR.at allData 259 160) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 320000000 in
private theorem check_8 : checkRange allData 70 1544 (BR.at allData 302 384) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 320000000 in
private theorem check_9 : checkRange allData 77 1614 (BR.at allData 341 633) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 320000000 in
private theorem check_10 : checkRange allData 99 1691 (BR.at allData 383 734) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 320000000 in
private theorem check_11 : checkRange allData 62 1790 (BR.at allData 422 594) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 320000000 in
private theorem check_12 : checkRange allData 131 1852 (BR.at allData 463 74) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 320000000 in
private theorem check_13 : checkRange allData 94 1983 (BR.at allData 504 606) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 320000000 in
private theorem check_14 : checkRange allData 36 2077 (BR.at allData 545 339) = true := by decide +kernel

private theorem core_false {g : Table} (hp : Packet g) (hm : NoMono5 g)
    (hm6 : NoMono6 g) (hj44 : NoJoined44 g) (hj53 : NoJoined53 g)
    (ha : Anchors g) : False := by
  have step := fun k ci wi bit h ok => checkRange_sound hp hm hm6 hj44 hj53 ha allData k ci (BR.at allData wi bit) h ok
  have h : ∀ j < 0, Holds (val g) (unpackClause (multiLits.get 9 j)) := fun _ hj => by omega
  have h := step 903 0 0 0 h check_0
  have h := step 134 903 27 467 h check_1
  have h := step 88 1037 64 1015 h check_2
  have h := step 63 1125 102 276 h check_3
  have h := step 81 1188 143 461 h check_4
  have h := step 84 1269 182 912 h check_5
  have h := step 100 1353 220 975 h check_6
  have h := step 91 1453 259 160 h check_7
  have h := step 70 1544 302 384 h check_8
  have h := step 77 1614 341 633 h check_9
  have h := step 99 1691 383 734 h check_10
  have h := step 62 1790 422 594 h check_11
  have h := step 131 1852 463 74 h check_12
  have h := step 94 1983 504 606 h check_13
  have h := step 36 2077 545 339 h check_14
  have hlast := h 2112 (by omega)
  have hzero : multiLits.get 9 2112 = 0 := by decide +kernel
  rw [hzero] at hlast
  exact not_holds_empty (val g) hlast

private theorem packet_middle {g : Table} (hp : Packet g) {a b c d : P} {t : Bool}
    (ab : a < b) (bc : b < c) (cd : c < d) (h1 : g a b c = t) (h2 : g b c d = t) :
    g a b d = t ∧ g a c d = t := by
  rcases hp a b c d ab bc cd with h | h | h <;> simp_all

private theorem chain_triple {g : Table} (hp : Packet g) {S : Finset P} {t : Bool}
    (hch : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → (∀ x ∈ S, a < x → x < c → x = b) → g a b c = t)
    (a b c : P) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (ab : a < b) (bc : b < c) : g a b c = t := by
  classical
  by_cases hcon : ∀ x ∈ S, a < x → x < c → x = b
  · exact hch a ha b hb c hc ab bc hcon
  · push Not at hcon
    obtain ⟨x, hx, ax, xc, ne⟩ := hcon
    rcases lt_or_gt_of_ne ne with xb | bx
    · exact (packet_middle hp ax xb bc (chain_triple hp hch a x b ha hx hb ax xb) (chain_triple hp hch x b c hx hb hc xb bc)).2
    · exact (packet_middle hp ab bx xc (chain_triple hp hch a b x ha hb hx ab bx) (chain_triple hp hch b x c hb hx hc bx xc)).1
termination_by c.val - a.val
decreasing_by
  all_goals
    first
    | exact Nat.sub_lt_sub_right (Nat.le_of_lt ab) bc
    | exact Nat.sub_lt_sub_left (ab.trans bc) ax
    | exact Nat.sub_lt_sub_right (Nat.le_of_lt (ab.trans bx)) xc
    | exact Nat.sub_lt_sub_left (ab.trans bc) ab

private theorem card_cons {a : P} {S : Finset P} (h : ∀ x ∈ S, a < x) :
    (insert a S).card = S.card + 1 :=
  Finset.card_insert_of_notMem fun ha => (lt_irrefl a) (h a ha)

private theorem chain3_of {g : Table} {t : Bool} {a b c : P} (ab : a < b) (bc : b < c) (h1 : g a b c = t) :
    ∀ u ∈ ({a, b, c} : Finset P), ∀ v ∈ ({a, b, c} : Finset P), ∀ w ∈ ({a, b, c} : Finset P),
      u < v → v < w → (∀ x ∈ ({a, b, c} : Finset P), u < x → x < w → x = v) → g u v w = t := by
  intro u hu v hv w hw uv vw _
  have hab : a.val < b.val := ab; have hbc : b.val < c.val := bc
  have huv : u.val < v.val := uv; have hvw : v.val < w.val := vw
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv hw
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;>
    first | exact h1 | omega

private theorem chain4_of {g : Table} {t : Bool} {a b c d : P} (ab : a < b) (bc : b < c) (cd : c < d)
    (h1 : g a b c = t) (h2 : g b c d = t) :
    ∀ u ∈ ({a, b, c, d} : Finset P), ∀ v ∈ ({a, b, c, d} : Finset P), ∀ w ∈ ({a, b, c, d} : Finset P),
      u < v → v < w → (∀ x ∈ ({a, b, c, d} : Finset P), u < x → x < w → x = v) → g u v w = t := by
  intro u hu v hv w hw uv vw hcon
  have hab : a.val < b.val := ab; have hbc : b.val < c.val := bc; have hcd : c.val < d.val := cd
  have huv : u.val < v.val := uv; have hvw : v.val < w.val := vw
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv hw
  rcases hu with rfl | rfl | rfl | rfl
  · have hv' : v = b := by
      rcases hv with rfl | rfl | rfl | rfl
      · omega
      · rfl
      · exact (hcon b (by simp) ab (bc.trans vw)).symm
      · rcases hw with rfl | rfl | rfl | rfl <;> omega
    subst hv'
    rcases hw with rfl | rfl | rfl | rfl
    · omega
    · omega
    · exact h1
    · exfalso; have := hcon c (by simp) (ab.trans bc) cd; exact bc.ne' this
  · rcases hv with rfl | rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl | rfl <;>
      first | exact h2 | omega
  · rcases hv with rfl | rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl | rfl <;> omega
  · rcases hv with rfl | rfl | rfl | rfl <;> omega

private theorem chain5_of {g : Table} {t : Bool} {a b c d e : P}
    (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e)
    (h1 : g a b c = t) (h2 : g b c d = t) (h3 : g c d e = t) :
    ∀ u ∈ ({a, b, c, d, e} : Finset P), ∀ v ∈ ({a, b, c, d, e} : Finset P), ∀ w ∈ ({a, b, c, d, e} : Finset P),
      u < v → v < w → (∀ x ∈ ({a, b, c, d, e} : Finset P), u < x → x < w → x = v) → g u v w = t := by
  intro u hu v hv w hw uv vw hcon
  have hab : a.val < b.val := ab; have hbc : b.val < c.val := bc
  have hcd : c.val < d.val := cd; have hde : d.val < e.val := de
  have huv : u.val < v.val := uv; have hvw : v.val < w.val := vw
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | hu'
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hv hw
    have hv' : v = b := by
      rcases hv with rfl | rfl | rfl | rfl | rfl
      · omega
      · rfl
      · exact (hcon b (by simp) ab (bc.trans vw)).symm
      · exact (hcon b (by simp) ab ((bc.trans cd).trans vw)).symm
      · rcases hw with rfl | rfl | rfl | rfl | rfl <;> omega
    subst hv'
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · omega
    · omega
    · exact h1
    · exfalso; exact bc.ne' (hcon c (by simp) (ab.trans bc) cd)
    · exfalso; exact bc.ne' (hcon c (by simp) (ab.trans bc) (cd.trans de))
  · have hv' : v ∈ ({b, c, d, e} : Finset P) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv hu' ⊢
      rcases hv with rfl | hv'
      · rcases hu' with rfl | rfl | rfl | rfl <;> omega
      · exact hv'
    have hw' : w ∈ ({b, c, d, e} : Finset P) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw hu' ⊢
      rcases hw with rfl | hw'
      · rcases hu' with rfl | rfl | rfl | rfl <;> omega
      · exact hw'
    exact chain4_of bc cd de h2 h3 u (by simpa using hu') v hv' w hw' uv vw (fun x hx => hcon x (Finset.mem_insert_of_mem hx))

private theorem chain6_of {g : Table} {t : Bool} {a b c d e f : P}
    (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e) (ef : e < f)
    (h1 : g a b c = t) (h2 : g b c d = t) (h3 : g c d e = t) (h4 : g d e f = t) :
    ∀ u ∈ ({a, b, c, d, e, f} : Finset P), ∀ v ∈ ({a, b, c, d, e, f} : Finset P), ∀ w ∈ ({a, b, c, d, e, f} : Finset P),
      u < v → v < w → (∀ x ∈ ({a, b, c, d, e, f} : Finset P), u < x → x < w → x = v) → g u v w = t := by
  intro u hu v hv w hw uv vw hcon
  have hab : a.val < b.val := ab; have hbc : b.val < c.val := bc
  have hcd : c.val < d.val := cd; have hde : d.val < e.val := de; have hef : e.val < f.val := ef
  have huv : u.val < v.val := uv; have hvw : v.val < w.val := vw
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | hu'
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hv hw
    have hv' : v = b := by
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
      · omega
      · rfl
      · exact (hcon b (by simp) ab (bc.trans vw)).symm
      · exact (hcon b (by simp) ab ((bc.trans cd).trans vw)).symm
      · exact (hcon b (by simp) ab (((bc.trans cd).trans de).trans vw)).symm
      · rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    subst hv'
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · omega
    · omega
    · exact h1
    · exfalso; exact bc.ne' (hcon c (by simp) (ab.trans bc) cd)
    · exfalso; exact bc.ne' (hcon c (by simp) (ab.trans bc) (cd.trans de))
    · exfalso; exact bc.ne' (hcon c (by simp) (ab.trans bc) ((cd.trans de).trans ef))
  · have hv' : v ∈ ({b, c, d, e, f} : Finset P) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv hu' ⊢
      rcases hv with rfl | hv'
      · rcases hu' with rfl | rfl | rfl | rfl | rfl <;> omega
      · exact hv'
    have hw' : w ∈ ({b, c, d, e, f} : Finset P) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw hu' ⊢
      rcases hw with rfl | hw'
      · rcases hu' with rfl | rfl | rfl | rfl | rfl <;> omega
      · exact hw'
    exact chain5_of bc cd de ef h2 h3 h4 u (by simpa using hu') v hv' w hw' uv vw (fun x hx => hcon x (Finset.mem_insert_of_mem hx))

end OMA.E107H3R1H1R1H3

open OMA.E107H3R1H1R1H3 in
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1.H3 := by
  classical
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1.H3]
  intro g hp hno5 _ hno6 hcent hsplit
  by_contra hnj
  have hm5 : NoMono5 g := by
    intro a b c d e ab bc cd de ⟨h1, h2, h3⟩
    apply hno5; refine ⟨{a, b, c, d, e}, ?_, ?_⟩
    · rw [card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl|rfl|rfl); exact ab; exact ab.trans bc; exact ab.trans (bc.trans cd); exact ab.trans (bc.trans (cd.trans de))),
          card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl|rfl); exact bc; exact bc.trans cd; exact bc.trans (cd.trans de)),
          card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl); exact cd; exact cd.trans de),
          card_cons (by simp only [Finset.mem_singleton]; rintro x rfl; exact de), Finset.card_singleton]
    · exact fun x hx y hy z hz xy yz => chain_triple hp (chain5_of ab bc cd de h1 h2 h3) x y z hx hy hz xy yz
  have hm6 : NoMono6 g := by
    intro a b c d e f ab bc cd de ef ⟨h1, h2, h3, h4⟩
    apply hno6; refine ⟨{a, b, c, d, e, f}, ?_, ?_⟩
    · rw [card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl|rfl|rfl|rfl); exact ab; exact ab.trans bc; exact ab.trans (bc.trans cd); exact ab.trans (bc.trans (cd.trans de)); exact ab.trans (bc.trans (cd.trans (de.trans ef)))),
          card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl|rfl|rfl); exact bc; exact bc.trans cd; exact bc.trans (cd.trans de); exact bc.trans (cd.trans (de.trans ef))),
          card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl|rfl); exact cd; exact cd.trans de; exact cd.trans (de.trans ef)),
          card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl); exact de; exact de.trans ef),
          card_cons (by simp only [Finset.mem_singleton]; rintro x rfl; exact ef), Finset.card_singleton]
    · exact fun x hx y hy z hz xy yz => chain_triple hp (chain6_of ab bc cd de ef h1 h2 h3 h4) x y z hx hy hz xy yz
  have hj44 : NoJoined44 g := by
    intro a b c d e f ac cd db ae ef fb ⟨t1, t2, f1, f2⟩
    apply hnj; left
    refine ⟨a, b, {a, e, f, b}, {a, c, d, b}, ac.trans (cd.trans db), by simp, by simp, by simp, by simp, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl) <;>
        exact ⟨by first | exact le_rfl | exact le_of_lt ae | exact le_of_lt (ae.trans ef) | exact le_of_lt (ae.trans (ef.trans fb)) | exact le_of_lt ac | exact le_of_lt (ac.trans cd),
               by first | exact le_rfl | exact le_of_lt fb | exact le_of_lt (ef.trans fb) | exact le_of_lt (ae.trans (ef.trans fb)) | exact le_of_lt db | exact le_of_lt (cd.trans db)⟩
    · exact chain4_of ae ef fb f1 f2
    · exact chain4_of ac cd db t1 t2
    · rw [card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl|rfl); exact ae; exact ae.trans ef; exact ae.trans (ef.trans fb)),
          card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl); exact ef; exact ef.trans fb),
          card_cons (by simp only [Finset.mem_singleton]; rintro x rfl; exact fb), Finset.card_singleton]
    · rw [card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl|rfl); exact ac; exact ac.trans cd; exact ac.trans (cd.trans db)),
          card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl); exact cd; exact cd.trans db),
          card_cons (by simp only [Finset.mem_singleton]; rintro x rfl; exact db), Finset.card_singleton]
  have hj53 : NoJoined53 g := by
    intro a b x d e f ax xb ad de ef fb ⟨t1, f1, f2, f3⟩
    apply hnj; right
    refine ⟨a, b, {a, d, e, f, b}, {a, x, b}, ax.trans xb, by simp, by simp, by simp, by simp, ?_, ?_, ?_, ?_, ?_⟩
    · intro u hu; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with (rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl) <;>
        exact ⟨by first | exact le_rfl | exact le_of_lt ad | exact le_of_lt (ad.trans de) | exact le_of_lt (ad.trans (de.trans ef)) | exact le_of_lt (ax.trans xb) | exact le_of_lt ax,
               by first | exact le_rfl | exact le_of_lt fb | exact le_of_lt (ef.trans fb) | exact le_of_lt (de.trans (ef.trans fb)) | exact le_of_lt (ax.trans xb) | exact le_of_lt xb⟩
    · exact chain5_of ad de ef fb f1 f2 f3
    · exact chain3_of ax xb t1
    · rw [card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl|rfl|rfl); exact ad; exact ad.trans de; exact ad.trans (de.trans ef); exact ad.trans (de.trans (ef.trans fb))),
          card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl|rfl); exact de; exact de.trans ef; exact de.trans (ef.trans fb)),
          card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl); exact ef; exact ef.trans fb),
          card_cons (by simp only [Finset.mem_singleton]; rintro x rfl; exact fb), Finset.card_singleton]
    · rw [card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro y (rfl|rfl); exact ax; exact ax.trans xb),
          card_cons (by simp only [Finset.mem_singleton]; rintro y rfl; exact xb), Finset.card_singleton]
  have hanc : Anchors g :=
    ⟨hcent.1, hcent.2.1, hcent.2.2.1, hcent.2.2.2.1, hcent.2.2.2.2, hsplit.1, hsplit.2⟩
  exact core_false hp hm5 hm6 hj44 hj53 hanc

