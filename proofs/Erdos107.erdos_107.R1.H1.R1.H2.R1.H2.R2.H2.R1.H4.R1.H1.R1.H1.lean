import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H4_R1_H1_R1

/-!
Erdős 107, case H1 with both flanks false.
Credit: @manolosake for the new branch certificate and replay.
This adapts the certified verifier and chain lemmas from the merged sibling
proof Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H2.R2.H1,
originally from commit 7414cd75797ba9e3ded0e6921083ce214e8ca907 by bajisci.
The reduction and branch split are by paulogeyer.

The SAT encoding uses one variable per increasing triple, the no-alternation
condition on every packet, and clauses forbidding monotone chains of lengths
five and six and the two prescribed pairs of chains. The fixed values
are propagated before the individual checks. The new CaDiCaL refutation is
trimmed backwards from the empty clause. Each retained implication is
replayed below by kernel reduction, without trusting the search procedure.
-/

namespace OMA.E107H4R1H1R1H1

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
  g 6 7 8 = true ∧ g 6 7 9 = true ∧ g 6 8 9 = false ∧ g 7 8 9 = false ∧ g 4 5 6 = false ∧ g 9 10 11 = false ∧ g 5 6 8 = false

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
(n (l 0x9fa62b53a4958825048e7d9abc56de5a9284735012f7be294357005277a4c978a26b37bc0124ef9fa62f60941259f662f27c98ab9325e2e194257126f37a7d98ac12737bd28473645cd09507341285d08d849bdef81d048d17243592e5e2a07412685d08d6074125 0x52734129def41c8c54478abc00526f00123790048d24014def04927780149ef571e5ac049def08d277801234e11ef37a7e9acd0d277be4d978b86508d64d978c41c508e9feacd05337bc04cdef82504a001234f86508e10724130067378149def11ef7bc249def 0x9fe6f793a485600677bc1249cd6bf7af23c457945cd099071235009277801249b052737a7d98ab092f7bc14bdef012f378349cde8650d5e4d97ab93a62f40123ef4a925627e9bcd02737be4c97ab8ed15e409acde8aa51e117253641c4c969febcd052f3780134ef 0x4a7bd5d796b0048e795c796a00d2779184726026f37819bcde0d337bc4bcdef0048d2e07413541c50964cb78aa7f2f7a9fbade092737801249c9fa6af64e978da7f6b393b596a93262ae9ebacd575e5b0049cde45cd49a4d98bc41c50d80123894e965a24d98ac 0x5337907123686a51e11837269365e291824358f515e40249bc86d095c049bcd8aa4de18fdebc004927a3b9478575e5aa1b425911737bc49adef9fe6b7809bdef9fe737a4c95ab11e2b340149bd0d2f7bc45bdef09337bc47cdef8ad15e412349b005273a1a9247 0x6befb3401349b0d26f7918472541c90d40129cd86a49222a93584e925e009adefa7f2b78019bcd0048e741249bc86d0d655c798b0126f782349cd9365ef20a912493a5ef52a3958049273907351287109663a9478116f37801249d82504d55b798a004933a2a9347 0x82d04953c596b4b0e62801349c420d048478bcd86a48d1072415004d3791724364a965a29fbcde126b378029cde57629ac19cdef8ad0d64249bcd8f9273518473693a6b3429acde41c50d6094127004d27c9bcdef004d2780249be004937907142600492f434bcde 0x66b37a0a9123571e628024def8b10d653a49578f91e74478bde8ee522a7e98ac066f7be1b924886e491d184735048d27401349d00493341249ef93fa734014bde0048e7c014cef0048e714c785b0526f341349ef82a51e23b978a52de16a4db78a004937d5d9b6c) (l 0x11e2b790814234e91d592a48360052f3412349f00927be0b41230048d300129de8f25e2e3e978d0e6b3780139ef048d2712a497881d04da2c457986a4de012349e9fe6339295738571edaa4dc78a0126b363c94788ad0d5c01239b0926f7a1a92784609cda1a9258 0x86e48d029bcde93b66f0029def93a62b50824130e737be2e458d63f36f81249cf0048d34124def87509661b42790d26f3507341582a49200139de4a924d93b576a575e6292b39688fd2778139def46924952a493504d27793b485a936e6b22b93489fe6378249acd 0x460dc94049ace4211c493a576886d0d5e4d95ab872492029cdef4a91cd8134def04926f401279d571ee283478ab41c905824bcde00927391a495808d27bd07132693b1e34129cde82a449e2a93480d1e2b10723164ad65aa0a934741cd0963b458a011e2ac478def 0x4ede5a93b59684f165aa4d95bc4e9e561afbcde004de7839bcde8ee51e92a396886e51e22c934893e73795d8a6c0d1e2b5afbdce004927e3c479b8ad0de41349bc93fa6f20941379365eb27e98cd6bf3af62e349d8b10de53c5b6a4ad65a20a914793e6b7a0a9134 0x51e77a2b948a0a6f7bd3c4b58575e1b01239bc93e6f780bcdef42090d55e9b8d8f1162e2c948a57229ae2c458b82448e2091234004e7340349ce00926fe4e97ad091e2ae3e459d00d26f12b398a8f516722c457b93a63353d785b9366af11a29589371e2e3c459b 0x4f126292a485693662ad18273542048d51a49260126f3a3d479b8f51e70239def93b5ef15d7b8a08d5e755d7c8a86d08d401259b82d049e4eb78d00926f40123ce8b916764ec9bd005273e3d978c8fa52363e9acd0049e793d796b82508d52c5a6b575e62c47adef 0x4a9255c01379f81d08d52c586b008d27a2b947800526f8478abd0048efa0b91240e6f7bc0134bd8f25e2a0b914782d055d3b49584ed26293b496a0526b353a79680066f798fabde93b26b4014bef4ad24e94b786a936de329fdbce86508dd2a397863f7aae2d458c 0x8ae4de00134df048f7be3f4bde8f6522e4ed78c0049e7d2c783b57a762d5c9b8a82d0d6401279b4f5e5b12c596b00933781234ef93fa6f423579c82a4d220a92344611c8e0a92470066b793b4a568ba52364e95bd531e96c2358ac004de70234cde87509e61a9348) (l 0x4b15dae3d457c00d27bc19adef86a4d1c1249be0048f7a0421238b916300124cf418d44919243582d0d5e3c948a53a31b518342593a6f360b914800933bd4c8a5b63af2b62c934753a2db67e98ab8ae4d1e1d924800492fa3e458d8b251e18ecdab9fe62f92b683a 0x8b4de722d459b8b515e60c4125091e2b5afcdbe08d26f02379bc051e2ac01379b87109e42349bf8b8de762c43578f915f62e457d8710de52d783c4f1216c02349c8f2522c2349df4a8e51d5d7a6c535e1722c978b051e7bc01279c04933792c796b8f515ed5d9c8b 0x8f251ea3d458c004d2f01234bf82d04dd3c4b5a82d052619423686e4d213b49784f561b13b486a86e4de21b43795362d6801bdef63f3af401cdef4ad1cea2d948b53a35ad2a385683251e13d586b8724de00149df049277d1a4726004de763d458a04d26f42349bd 0x4f521722c947b8b65e3012479e531e9ad3b4856091e2b0149bde5766da92b573a4ad5da8234def4b566295d9c8a8f65e2d5d7a8c4ace5e12c4b588ad16293c796a82e51e2093128824c490039def8ad15e80124bf0d1e2f23e947d048e77a0b9137460d09a3d478c 0x11eb37a2c947a87251e26d9abc4f161ac0129ce04d27351a49238f5166c0349cd8fb52700123df8f652323f4cde08de6f64ed78b004967429adef08de7362c459b08de2ac23579b8710d661c42574f565ad1b37288f926f40249cf4ad20d92d783b08e73792b4856 0x4615c980134cd8ed15e92a57680d26b360b413586d08dd3b586a4244c9a4d95ac4a8d5a00147ab4e965e12b496a8ae5e2a1b9278825055d4c7b5a006f37a0b12494a964d94c7b6a41c90d8124bcd63aaf363e478d9fa62f21c93484a91d592a47354f126ac478cde 0x8d2738124cdf04d33792d59684b165aa2d457b04d273d3c796b0e6b7be0a91374b1e0ea3e4579048d3783479de8b5162e3e479c00922f22c479b008e77a0b912300af7be2c978a0048efc0124ab536316e4febcd004d33d084713004d2f83478bd464dca15c9b6a 0x575e6320b42598ff92740349bd4a15cd92d796b93f9f355d7c8b4b0e62c0134ce4b5ece93b598a049e7bd2c785b4b5e16c0478ac93a6af62e947d4f5e9b21a92379365af23e98bd4f1295845acde04e73792d485c468e5616e8abd535e16e3c458a04de77a3c478a) (l 0x4a95ce10a241382484d12c3968051eaf21c948a87251ea0c914842924491a273587249ea1c92474691cda4f98de004f7bc1349df8b4de6c1234bd00d26fd3c785b4b1216d2d3c8a831048d5d9b8a4b1ece92b793a048d5e40249cd8b50d640234ef0048f340123bc 0x4ede16a0c42358f651ec49bcef4691c963b957804d273a4e95ad82d05651957284204c960912375362db15d8b6c42450980149bf4ed25e80147cd82d095d8fbdce5322d6a0b924863efb351957380052f7d2a59385362d721b948a86e51e94c8a6b5322daa4d96ac 0xaf3782478bc00d26f90734168acde291b273682e491d0923168fd26f22d934800492682349cf4b4e6ae09435741c944c0239cd011e2f23d94784f165a23e479b93f2f7a3d978a53629712d586c8b255ae3d947a53a35b23b946a82e44d00134ab93eeb794d7c6a 0x4b560f12b47564f5e170147ade4b0ea2d2b38564b0e9ac1239ef8b116280129df4f5e5a812579d87509ed1b25684f1eda92c5b6a8310d651b27384f125ae4e978b048de7d2c583b116b7bd3c5a6b8ed1e281234be04d26fa3ed49d8f5162c479bde0091f78039cde 0x4926fc2357bd8b50de52c496b009277d1a27388b516722c379b0495e6d3d596a4b0ede012379b008d26d1b49258b91eb63e45ad8b916b52d596b8ff926d29345757a7234034cde4b55db23d49bc8f115ed2b356887109ed3d576c08de7782378ac4ade1592b5836 0x526b794d7c5a9fe62f41248ab5326d6909243606f37be4e97ac4b0e6ae2c948b82484e23f479e87248dd1a483587249e12a5836575e1ac2478de4b5e8ee1c928a04a6f361d948b8b652291a273604de2b64fd9de8f51ef01234df810448c034def4b4ee2a3f9ade 0x4ad21691a48254f52d613d4c8a4f526ae4b578a4f566ac1359bd53631ae1b93475326de93c4b8a8f11e691a593611e2afa1b938a424508d3d4b8a0066f3a1b92384f5e1b12b4936051e2f4029bcd63ef37929573663af6b12b583a42448d92d783a00923792a5736 0x4af7a2d93ab8b652ae2d97ab46494d92b396a0af37bd0823158fd1e74012cde8b64e2c0349cf00d277e3fbade0048ead093512428d4492d7b58531e1ad4d8a5b57671ac3bcdef0126b793c48569fae2b60c913493ef3793d4c5893fa6b0478ace8f522b23d948a) (l 0x575eaf013479f00d1e7c479def0051e7d3c785a04de6f83479be4b161aa2d378b8f51e2e3e98cd08d1f793d485b00a6f78349ade8fd2f362e479c4b165a22b947a04a6f78024bde8b8de363e49ac0048d9c0124bc82e4d1e2b946a0048ef60b912741c945a2b938a 0x8f251ec12347982a44a012479c051e2b21c2479051e73813479c004b3be3fe4cd8710a6d3d5c8a4f571e61c42354b1e5a81479bc57a762812379d051e77c1479cd4acd5a95d9c7b4ad5da12d398b9765e2e2d457c97662f12d398a4f15dad3d598a575e6f1085712 0x4f569b045abcd4f55dad2c598a4f166293c598b8f7126e2c35794b1662e3c957b4b56daa1c425b4f56da93d7b6a4ad64e207423608de738014cdf4b5e1713c4a5808d33bd2b4a564b129ad2c4a5b4f12a2d3d476c86a4d6047abcd82a48dc347ade4b0e9ed072412 0x8d27d3d4a6b575ee312d5b8a4b1e4e92d5b684f56e2a1d429b4b26ce95e9d8c93f66f92b79384ade5aa1c449b4f571a01278ad09273bc1234cd004efbc13579b4b5e5b02358ab4b565a93c5b684b5e4e93c5b8a4b16de52c3b7904de2ae1b32498ff92f52d5a6c 0x832448d4d8c7b8724dea4e99cd0495e7a3d956b4f121aa1c947b04e2af21c938a872522e0c91244f166ad5c79ab4691cd51a493604d5e753d498b46d1cd53b475682a45211824360d26fbe3d45ac82508dc1257bd0d26f3802349d8fb52f14d7a6b5b62af13d4a5b 0x4b1a0e92d7a3c63f7ab0014bcf53671ec147bce051e2f21b928a00a6b792b59360092f361b457942050d54d8b6a575eda94d8a6cabef3795d9b7c8ad0d691a356804a737e2c938a4291c4d2a48354b561ad2c397a576b1ae0941384f1e6290a49138fe73792c3978 0x4a9e15a1c934a8710d254d9c6a04de6f10847238710e6d071523418548c1357ab8ea55e13b597a86a48d4019acd0526f3a1b435a4f531aa3c48ab4f125a93c4b6a4ad24e20cb24986d099e1b924a5ba2eb61b42495b62eb21db24953a31752b783a049e73a094257 0x93f27793c7b58832c4d20c413583104dd2d786c57669b23d97ab9fe63363d947c414488d1b4726004d5e56d7bac4ed25695c786b00ef7bd2c576a93b66b11a5726468dc993d7b58469649a7f98bc83248d013cdef535e1ad4d9a7c5362df01349bf8f11aad4c786a) (l 0x4a9e0d52b495893b5e28234bcd4649ce1062513011e3352d396b832449c0123cf4b5262a3f479c8b516291a25684b4e9e0047abd82504992d4b584a9e5a23c45ab004e73a3cb48a00f37be0c9137004e73c0139bc8f2d1e001579c4f1ed693c4b784f121693c4958 0x8ba5ef53d785a4b0ee2a3e9bcd8fad26e3e48ad576adb0124bdf08d2f780478ad8ff9270123bde8f6d2722c9378831049d2c49584f125e23c98ab8fe63790a34124f22d6a2c478b11e33be4fd8be8fe6f78349bcf8fed26d3b475a82c8d24238abd8fd1e6c0248ab 0x8b51ef12c8a6b83115e65d978a0d1e73c1479cf011e73e3f457942924d55d7a8b93a62f13d496b04de2bc478befa7fab78479bcf04de2f81479be11e737823479e08d5e780479de091e7790824154ace1a8029bdf0d22af24fe8bd4ad25e0348bde4ad26282378bc 0x4a8dd58049cdf468a51d4d7a5c468e51d3b4a584f1e95a1a923804d1e7a2e94cd4689d6027acde00d5e70124cef0496738179cef8fb12742478ae004f3bc012cdf87095e52d9b3a0d1e6f24ed5ac048d6752c7b6a8b50dee2d435b8f516f21d425b4b4e5e23d457a 0x8f91eb62e45794a924dd2d7a6c469249d2d576b93b2734024cdf86dc9255c7a8b8f91ef52b578a8b10d6e3e45bd8b10dee2e45bd8710d6e2b45788b91ef52b573808deb792a79584f1296c02579e4b560ec12379e4b5e1ad2c4a5693a5af60a91588f256293c476b 0x4b4e9ed2d3a8b8f652b00239bf8f651ad3d5b688b1126d2d5c8a4b571a20c42794f565a12d4a5b8b516b14d7a5b93a5e323cb79b4f565b24fe7bd575edb12d496c4b1eda12c5b684b16e2a3e4bcd004a6f8124bef08d2fbc2349be8b0d6296e8acd4b1262d1a4935 0x4a15cd52c59ab4f51dad2d8a3b04de7362c43ab468a4d21d938b4ad28d62d93788b652321d937a8f662ae2e978c4ad20d61d928a4b228ed2c7a3b4a9e0da2c97ab0922b361d327904962b41259df57a76ac023def4b4ede00129bd0055e762d35790d2737d2d3a6b 0x535edaa4d96ab9325aac12bcde0492f7a1cb24908e6f34238acd0092f7e2c435a832491e2c937a4f1e62e3c478b4f1262d1b4825008e7bd2d3c7a468a5e13d7c6b93e5e324e97cd4b121a93d475b051e37a1c937b87249290a14230522af20c91474695cd92c495a) (l 0x41c48920c4157976de701279df4615cda1b927a0522f361db47841c50d12d8a3542048d92d683a87109e92a793886d09e92d9a3c86d0da60c124900673bd2b483a0522f792d8b3a8724a2e1cb2780092fbd2d8a3c9361eb108143642c50961b425a8b2562c1248bc 0x86d0d2413579c82c48d001bcdf42c508c1379ce42c50d50a15238710d6909152346d1cd91b49384655cd81347de04de37a0942388ee55aa1c92344f52d5a3d98bc4f22daa1d92384f521a93a7856052737d3d8b6a4ad24d51a48230051ef13d67ac87649e0029acd 0x83048d20c41598304d254d9c7a8770de01379cf4f571e13c8a5b8764d221b934a04de3354e9d6a976e6b13d498a04d67353d4b6a41c54993c9b6a4f161a919572604de6f41347ac4acd16a1c934782c4d24139bde872cde21cb34982c45261b92575322de81378bc 0x468dc943478cd8f651a92c475b0d273bc139bcd4ad1d69051213469209a0b91570055e7d5d79ac8b51e2a1d425a8f11ead1a372882cc4e40139bf464d0a119352604966f55d79ab93f6f3a4fd9ce4ad61a95b786a0055e6d1a35268f516ae3d47ab4f529614d7c6b 0x4ef351b3479535e1692d8b6a46d24a11b4958469e0960b91784f12d592c3b6a93ae6b401579e86d08d14c9b780495e7e0c42594f5315812579c11b37be3e458b11eaf793d7c58831095d2d475c8fa5eb54dab5c004e6f91a48568ad1e292a34684a8dda11a3826 0x8324d1c34adef8ff67382347cd4b0e5a802cdef8b712280247ab00495e62d435a8b11ead2d3b9a424944d0a25134b566ac247abd4a9e4d92d3b7a4acd1652d4a588f251a92d485b0de2af00139df8f71e2e3e458c026b37e3c457a4f5f11a2b956a830c4e54d8c5a 0x8b0de2d2d397a0049f360b43490e6f3be0b93480049eac0129bf82e48d22d947b8b65ef02478bd0922af4278abd004973519243782c84d14d9a8c8648d5c0478bd82d08d62b43495faf62a4b778a8b50e6c2359bd4b4e5ed6ebd9b571e1a92d7c468b64e2823cdef 0x4b1e5a22e458b4b129624ebacd4b1e5623febcd8b8de6d3c79684acd1ea3ebacd575e1a8237abd08de3793d786b46490da2a436800496721c23494b5f1620c43574b4f1e12d4c588b2cde62cb3494b526ae3d94ab0d1eaf62d978b0049ef52d7b464b52e2a0b3124) (l 0x4ace9594c7b8a5326e292c386b4b1e91a3e98ad004a6f14e8a6d8fa5e294d8a6b93b22b52c4a3600922b23e48ac00e73bc347abc4b126292c4b8a0d22b792b495a08d22f0039bde8b115ea2c937b4f5ed6a0921578b2cde23c957882c84a62a435808d66f034bcef 0x26af34049abe0126af4049abc0115a2403568900d26ac03478900d1a24029abe00a6af002568900926ac0247890091a24023689008d224019abc0055a240149ab0051e24014689004e6ac013789004da24013589004d2240129ab0049e240126890049624012489 0x926af4249abc0915a24239abc08de6ac23578908d5a242349ab08d1e24234689066af34149abd0526af014568904e6af01379ab04d5a241349ab04d1e2413468904a6af4129abc0495a241249ab0491e24124689048e6ac123789048da24123589048d22409abde 0x115aaf4456abc115a7784569cd115a6fc4569be115a6f44569bc115a6ac4568de115a3384568cd115a2f84568bd115a2f04568af115a2b44568ac115a2ac45689f115a27845689d115a27045689b115a26839abde0e6af34349abd0d26af03456890a6af7829abcd 0x115eb78457ace115eb34457abd115eaf04579ef115e77c4579de115e73c4579ce115e7344579bf115e6f84579bd115e6f04579ab115e37c4578de115e3344578bd115e2f04578ad115e2b04578ab115b378456bde115af3c456bcd115ab78456ace115ab34456abf 0x11677bc459cef1167378459bde1166f34459ade1166b34459abd1166af0458def1163378458bdf1162f78458bcf1162f38458bcd1162b7c458ade1162b3c458ace1162b34458abf1162af8458abd1162af0457cef115f37c457cde115efbc457bde115ef38457bcd 0x8248d2209215882455a20913688244d62091348824496209124842491a109146842449a108235641c8d5907145641c4d59071256815048d053412414904d052412414508d05141226af7bc9abcef26af37c9abcde126afbc49abde126af3849abcd11e6af4479abc 0x864d5a2193478864c9a219325886495a21924788648da21923588648d21196728464dda1193568464d1a119276846495a11924684611d59183756460d159182756460915918235645cd15917245645c8d591534238250da209435882509a2094258824d1e2092478))
(n (l 0x8a5cd622945788a515a22943788a50da22943588a4d5e22935688a4d1e22934684a59ce12957684a4dda12937584a4d5a12934684a11d592837564a0d55928345649cd15a1b449a86d0e6a1b429a86515a21943788650da219435886509e21942688650962193578 0x92e559e4b756a92dd5a24b558a52e29594b7a5852de9594b785692a55e24a9568929d5a14a7856925d5a23d95688f126ae3b95688ed1e6a3b459a8ea55a23975688e515e23945684e55da13847568ad1e6a2b459a8ad126a2b439a8acde692b489a8a5d5a2297368 0x932962e4ca56b93266ae4c958b932562a4c957b93255ea4c957893255ae4c956a93255a24c79ab931de6e4c758a931d5ae4c756a931d5a14cab79532ad594c9b5653269594c8b5653229594c7b56531e9594c785692e5e6a4b958a92e55ea4b957892e55aa4b9568 0x936562a4d957c93655ee4d957a93655e24d956c93655ae4d956a93655a24d756c935d5ae4d756a935d5a14dbc79536f1594d9c7953671594d9b5653669594d8b5653629594d7c56535ed594d7a56535e15a4cb79a932d62a4cb57a932d5e64cb578932d5aa4cb568 0x93ad5f64e958d93a56324e958b93a56294ebd5653a755a4dc9ab9371e6e4dc79a937162e4dc58a93715ee4dc57993715e24dc56b93715aa4dc568936de724db79a936d6324db58a936d5e64db578936d5b24db56a936d5a24d979c9365e6e4d959b93656324d958b 0x56de5a15a796893fa6ae4fe79e93f9e764fe79c93f9e6e4fe58a93f66ae4fd79d93f5e724fd58a93f1e714fde5693b66ae4ed79d93b5e724ed79b93b5e6a4ed59c93b56324ed58b93b562a4ed56a93b1e764ec79c93b16364ec58a93ade764eb79c93ade6e4eb58d 0x63a72ad8e9bcd63a6eb58e9baca366af18d9cab6366eb16f79de5bde6f16e79cd5b9e6f56e79ad5b9e6b16e79ab5b5e6f16d79ac5b5e6ad6c79ab576ada15d9c685766da15d9a68575f1a15d7b68575e9a15d7968572ada15c9b6857269a15c7b68571e9a15c7968 0xa7b6af29ecabda772af28f9cdea3e6f7a8f9bcda3e6b7a8f9acea3e6afa8f9abc63e7b358f9ebd63e7af18f9eac63e7aad8f9dce63e76f98f9dbc63e73798f9cbe63e72f58f9bde63e6f368e9bcda3a6b368e9abda3a6af18e9dbc63a76b18e9dab63a72f58e9cad) (l 0x48d6712d79688b516f25d97bc4b565e04578bf8b50d321d424c4b5662d1a49284f56a2d2d5a8b429255c378bdf0d1e2bc478bcf011e2bd1b56354bd26f16f8abc116337c48adef049e2f82378be051e2f80279de8b51e2e9feabda7faaf29fdabea7f6af29fcabd 0xd1e7403479c00d1e6c02479f0091e7802479d0091e7002479b008d1e401479e0051e7401479c0051e6c01347900491e51c245b4b0d22e3e94cd8ba562802579c8bb1e351c347947091263c456b870d62a3c456a470d1663e979c8bb12763ec4cd870d5e50a4925 0x91e7bc2479df091e73c2479ce091e7342479bf091e6f82479bd091e6f02479ab08d1e7c23479d08d1e7023479b051e6fc1479bd051e6ac13479d04d1e6c12479f0491e7412479b011e7bc0479df011e7380479cd011e6fc0479be011e6f40479bc011e6ac03479e 0x8650d1e1933478648d1e0cb47983111e60b447982cd1e60b247982c51e60932478248d1e092247824851e091347824491c479cef11e737c479bef11e6f7c479bce11e6f34479ade11e6b34479abf11e6af83479ef0d1e77c3479ce0d1e7343479bf0d1e6f43479ab 0x55eb78137adf86a495d1a3957052af350a145893a5b351c247b4f1e9614fcd564a8dd623e958a46891620a93588fe51e63ec4798fad1e63e94798f651e63cb4798ee51e62e34798b6d1e62cb4798b0d1e62b34798a5cd1e2943478a4cd1e1cb47986d11e61b2479 0x4d62b10b159a00562b11d582b42c4a680258ac00d22b1073456428a5e10b789a00e6b795d78bc08de2b829abdf4ede9612b4a588fe6af52b3a5800d1eb00247ac091f37837acde4e91d623c94794b521b0139abd8ff9eb51a29570048dea2a73484ade9222e97ad 0x495f7a194234095eb792d576a095f37a1c3279004f37e2c349b57672ac034cdf095e7391b356893b66f61c437b576f1a93b57688ad0da13d8a6c4ad662a1c23790962f38256bcd091eb791a4937092737c1278ac009e7bd0912144f129ae4ca78b4ede9581378ac 0x4248da23eb57d86cd5e52d596c4b5e5a92c7b8a4f631a92c59384b16de20b42798f915ec2357be049e2ac1358ab93ad62a3b958a86c8de4012bef4acd1e64fe7ad8bad2763db78c004ef782379be8ff9e7a2e479d8f726ac023cde011e2ba5d78bc931d62d5e798d) (l 0x4b0d1ad3d7a564b4f1e40129cf08d5efdafbede4f56de17ecd8b004b7be2ed49c8748de52d5c7987109a24c558a93155e4147def935d6281279cd85c88d5152423048d5f22a9357116afbe9fcabe4f229ac27adef8ba5e2d2d4a564b66da80234ce8acd628034bde 0x4a6b7c2378ad04922b64fd78b93b55ae1d4359420d49a1d437b008d37e4fdbde8f52af13e4daba7eeb3a4fd79b8ff66b80239bd00496b63e49bc115f7be2d358a8b4d6314d7a8c8f69e324f97cd4a8d1614d7a6c4f52a2d2d4a6b4b120d23c778b4b0d16d3d4a56 0x4b531692d7a5b53631593dac6b47124e91a483693f96ad2d683b8650920247acd86495e01478ad9ff62f8148acd05273bd2d7a565762af13d7a6b4ade0d92b7a35066af3829abce026af392c375b8764df14d8a7c8b651f13c475b11e2afd1b483587649ea2d947a 0x8b252ae2c93ab83249213c597b87108ed2c597a4b0e56a3e4acd092b3be0a913853e795a0c93488724da93c476a04de2b81278ae4f125e93b78564fe32f61c923b4f1e1ae1c92384b531a80148cd052337a1c94ab428648e1c93ab536b15814acde04e2b38148ace 0x42c51a0019cdf536b16c49abdf11ab7be4d758b8b64d1c019bcf936deb14c9b6a86e55e22db57804af7be1b22490495eae5eb79a0496fbe2cb36a11e6b3d5d7c6b93a62b24e95ac066f3be7f98ae53a29b15dab8c8ad0dea4db57c092f37e5c978a576b22e5c98ab 0x46d5ca12b573687109ad2d6b3a4ad58e80257be049ef7d2d493a4b5a0f01279de4b524f21b426a4b5a8f0456abe63e72ad8fcead11ef3be1dc47b87115a21cb47893ade2a1cb5785baaf350914254b56ce22b43674b168e12c5b388b10da95d7c6a87115ed071536 0x49e3361db2784a958e21d427a4b1a0ed2c493b4a55de18fbdae86d09a52c673a4b1a4e92c493a63e7ab41278bc4b530ea1c927b5ba32f61c4249535ed680247bc8b1cdae1d927c8764a710c1479876562e1d947b051e3354d7b8c4b120ea1db5780491eb01257bc 0x52f3a1c42394f6722d3d5c7b048de724f96de832c5253e8d6c4fa2eb409bcdf4f12de93d496c85d48d81238ab86d08d846bcde4f16de93e49ad4b125a92dac3a4b59ce81236cd469588d1a462387709242578cd4ad1dea1d928b4b22ce92b473687649ec1278bd) (l 0x872ce293c7b8a82c48dc02379b4b0eda13d496a4f66da13d576a86e48d61b437a116f37e1c437a4695c8e1c45ab8710ead5dac68571ee6a1c459a82d08dd5eab8d86d15ea0b914a4f62d713b786a86e4de8139acd0526fbe3d49ac86d08e53d9b6c0051f7a4f98bc 0x4b4eda013bdef8750e6c1357bd8750d6e4b758a0526afe1d45ab8750eae1b459a5766e313d8a5b53ab1b54ebc6d8724d2c1348bc42050961c738b005f3bd4e7c8d53a32b63c958b066af7a7f9abd04d33be3c956a872d1ea3cb57804ef37a1b334986d11e95c7b69 0x8765e314e8dac535e1a81348bd04d1f354d9b7a876d1ea1d937b876cde01379bf535edb11b4935876d1e61d948a8764eae1d94ab04de2f4128acd4f52de93d588a4ed622a9fdbde008d3361d435c57b362d2c356b8750d6a3d578a8750de61d4235126af3e194578 0x464d099193726048d2ad08135604d1ef21dc48a8770e2a0c1479830526e1dc49b008de713b8a5687115e61dc47a4f531e14d9c8b4f531ee3dc578870d5e24dc57a0526f3d2d3c6887116290c142304d5ef21c4357872ce69091368872d2694e8dab469e0d21d938a 0x5bde73a1b92374f5ed191b49260d5e77d3d4b5a8fb526e1d349b42450593d59ac8750a2a1d423a86909a0014abc8f6de2a0b113946cd1a23db47c4b11daa3db47882cc5264db57a8f1166a4fd7ce4b15da18fcdae126f37c49acef93f63392c578a93f66f23b449a 0x83105253d7c68831059c0137bc048e6f54d9b5c8fad1f51a3426864c95c0148de115e2fa7f98ac0055e252b497a8f51eb23d46ab87251a91a3756048e77d1b345646cdd591b37258f65ef23ed78a0de2af61d34798f1d1a81237cd04e6af93d495b008e73d4e8d5c 0xef3793d7c568f711e23c449b8fade363e947b4f1ed5a3b447946cd19d5e8cad57631aa4fbace93ad6324ebbcda3e6af51b492393ad5e60b4136579eeb64f97be4ed1d612d586a872c9624fbacd63efab52b785a4f525613c47584f1e5613c7b68470d4a23e45cd 0x8b516ae2d43ab8b51ead2d5b7a00495ed1a293882d04a62d49ac115a2b92d475b8f251ad3c7a480d5e7395c78ab049aaf12d5a6b871096a0941364f129e13d4c5a4f12568478bdf9325e6d3d5c6a8fa57353c7b46460dc914d8c6a8324a6d1b37268fa5ef61b9268) (l 0x42050492d4a8b8b4e2b0348acd4ae29e22dc38a83084d20c24794b4ed655e9d688b0de2a3dc49c8f512712c347a4b571aa1d35794b5e62d0a49288f526ae2d457a8f91e2e2953684acd15d3d4a78092b7bd1a24684b529e12d4b784208d1d1a23264649cd92d5b9a 0x8ad11e64ba78a93ede698f9ade08d5eac2379df5766de54e9dbd4b52d695d7bac8ae4d5d3c576a4f15e297ebdac93f5e2a4fd9ac011eb352d3b798b2d26a3c95688b251a82348ad8b651ad6f79bd8a615a23fc9de8f711e63dc48a4b5322a0c3124830d1e63c4479 0x8f5126c349bdf4b4e9252b344a4b529e53d9a788b64dee3d957b08de3342378bd4b52daa2db3788b6d1e21b23494ad21a82478cd4b52d5a2d94784f5ee2801237b4f52de54d9b798b152680125ab8b6cde423bdef08d22ae4d99bc8b916f24fe9de8b6ce2a2db48a 0x4b522ac348def428e4492d38ab4b4eda94c785a82e4de27fbade8fe51ed2b478a8fee7793c8b568f6526e3db4798fb66f22d38ab0d22af63fd79c011eaf22d937a8b1d62d8fcdab41c94d8458cef4b1e1ac039bcd82e51e94d9b7c8ff6f3a3fd49d418d04a3db49b 0x8b711e12a5635870926e2dc49b536f1e8039bef4b571e11927354ed5e2a3dc79b8ff2f7a3fc49c8fef37a0cb349832c48d2d49584b5e5600127bc08d5ef24fb79c8b2d1e20cb1244f12de60c427b4249da04567bc8b651a92d386a81cc4940378bd4b4e1ac039abd 0x4f62db0149ace4a964d52c583593666b21923788ba56351b296a8b526f13d6a8c8ad0d610714128fad2751b24598b8d2f52b346a8f652712b397a8f91af52d3c6a0048d1e0c927b4209d5835cdef8f151e14dbc9b9fee3792d4c568b115e22dc3788308d262dc47b 0x12f3bd2c3a7900d2fbe3f47ad53269e52b79584f669b23ed79c8b2ce293c9b8a8fd1ef93d586a8b927352c4b5a8b91e6e4eb79a63a6b364eb9cd4b0ede92c3a784b0e5ed6dbc9b012f37d2c396b5726de24fe8bc468a0da2d48ac8ae4de93d7a5c8b65eb00478de 0x4ed29e22d349c4ff795a3d956c0922f78239bde04d5e2413579e08e2f78278bde00496792c4b6a4b12d592c9b564f51d70048bde428d51e2c439b4f66daa2b456a4b1ed60249ade4b1e96024acde4b5e5323ec49b048f37a3cb49b8f2d2692b349a4b0ee6a3fe49a) (l 0x575e9ae7ec8bd0d1f3bc347ace0d233792c48ab4b126ae3c94ab4291c48348ace0d1e37a4b856a0d22f392c486b8b0d66e3ec47d8ed11e00347de00ef37c348abe8f911f4347bce824c9220b924a53aadb62c938b4308e6e3e978b41c8c924fe78b8b116ad5b8a68 0x4b1ed192b7a4693a5e2a2d939c4b12a2c34acde8b8d5e62c48ab4b1e62a2c478a424d1a0034cef93b1e293d5a6b8aa55e23c95ab8b126ac024abc00d22f55c7a6b0de2b780148bc4b525a92d476a8f91e300239ce8e611e13d7a5b8b10d615d8c6b4691c8e4e97bc 0x9e33783478ae8b29e2e2e3acd8fa51ea3d9abc420d0542347ac08d22b22b357908ef3792b394782e44a23eb9cd0d1eaf94e9b798ffa7362c348a8ff26fa2c38ab82495a12b38464ace11e2b934a824849e0911274b0e2ad2b387a8b8d1f64e96ac0a6f3bc2348ce 0x4b0e1aa2b349a092337a2d956b935d6f27f9acd935e2ae3e98ac4a8e1194d6b5c864d1a14d6b5a535ae6907245608e2af0248abc8bb12353d485a09e2af22c348b8fa52723ec49c8b8d2722e379c8fb1e723e9abd8b655a22a9568464915a3fe9bc 0 0 0 0) z z)
z
z
z
z
z
z)

open T8 in
private def pktPacked : T8 := (n (l 0x9ade125679bc2358356b149b356c8abd8bcd135712392578235949de8acdacde79bd579bcdef68ad78ab249b256b249c358a578a349b49bd3578478a01354bcdbcde79cd9bde268a9bcd2347123401249acd1249256a01492349347823568abc6bcd01346acd123568ac356a6abd134949bc6abc368aabcd235749cd68ab0123 0x78ac478c357a1358234e012568bc5acd3479abcf2368368b238a56ab56bc47bc02357abcbcef247949ac47ab23489def049b9aef59cd58ad258b168a247801451236479a48ab79ac1347247a149c25790234579d047b23679cde236a478b35791247249d0139579c258aabde68bdbdef256c7bcd024968cd349d349c5bcd58ab 0xbcdf479d248b256d268b579a56bd279b34de347c126758ac79ad49ef9cef57bc13560136124b4abc03491237379e57bd14792345128a379d78bd48ac23468ade56cd56ac235a8cde1257379b049c23794bef236b347a349e69cd59bd29cd1578357b257a3abc39cd4bde578b235b235c7acd1478358b249a479c125878cd78ad 0x13786abf6abe9adf9bcf23784cde9ace139b257b34ce3bcd158b248a479b356725892567147c023656ad8bde349a04799abd9abc568a49ab458a456b356825689bef39bc39ef247b49cf49ad347b239d246a49bf57ad78bcabce47de356d346a68de6ade134838ad49df48cdabef157b49be0129acdf47cd247c24cd459a39bd 0x278a34cd4bce79be34ef79de149a236c578d135b029b056b059b1269146901471246146789de89be89ac67ab479f459b367a358934893457269a2468249e239e124514cd479e268c234d79ab679d679c679b5789568b456a368926892678127834ab234b49ce59ac5abc19bc358c358d346b45ab38ab3acd59bc57ab39de19ac 0x568c567a489b489a468c468b468a458c458b3679367829ab267919ab167909ab67bd024848ad24ab9bdf156a1279129b135912482369127a013735bc137b126837ab237a068a01460256135c19cd19bd46ac136a1369348b36ab368c8abe257c6acf036a3abd68ae036857ac36ac123a0179135a147a6bde7abd359a02679cdf 0x238b156b267b79bf456c346c047c03567cde578c147b0237124c123c4cef58bd48bc026b025b246b29ac256f46cd4acd89df89ce89cd89bd89bc89ad69ac67ac457c457b4578389a369a3467345b345a3459267a24892469245b24592457134503450245278c46bdadef459c367b679a9abe789d789c789b789a678a59ab589a 0x23939ce348c459d25bc389d289d268d28cd4abd1569046778ce28bc138a67ad019c48bd46ab19ad019b148b345c8bcf346d368d238936ad23ac38bc389c0279156769de569d569c6bce58cd567c569b6ace125b8acf369b237b1379179c234a36bc14890159159a47df6bcf24584def28ab39ab239a259a279a37cd39df349f) (l 0x69bd467b3aef23ae3bef156dabdf239b5abd234c9abf47ac9acf8bce579e0478678c34be158909bc47bf3789129c047a034747bd89ae024b34bd125902578ace246d 0 0 0 0 0 0 0) z z z z z z)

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

private def initPktList : List Nat := [0x4568, 0x4678, 0x4689, 0x5678, 0x5689, 0x4567, 0x4569]

private def buildInit (s : Clause) : List Nat → Option Clause
  | [] => some s
  | q :: qs => bindOpt (applyPktQuad s q) fun s' => buildInit s' qs

private def rawInit : Option Clause :=
  bindOpt (addLit (0, 0) (tri 6 7 8) true) fun s =>
  bindOpt (addLit s (tri 6 7 9) true) fun s =>
  bindOpt (addLit s (tri 6 8 9) false) fun s =>
  bindOpt (addLit s (tri 7 8 9) false) fun s =>
  bindOpt (addLit s (tri 4 5 6) false) fun s =>
  bindOpt (addLit s (tri 9 10 11) false) fun s =>
  bindOpt (addLit s (tri 5 6 8) false) fun s =>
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
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 6 7 9 (by decide) (by decide)).trans ha.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 6 8 9 (by decide) (by decide)).trans ha.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 7 8 9 (by decide) (by decide)).trans ha.2.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 4 5 6 (by decide) (by decide)).trans ha.2.2.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 9 10 11 (by decide) (by decide)).trans ha.2.2.2.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 5 6 8 (by decide) (by decide)).trans ha.2.2.2.2.2.2)) fun s hs => ?_
    exact buildInit_sound hp hm initPktList s hs
  unfold initState
  cases h : rawInit with
  | none => rw [h] at hraw; exact hraw.elim
  | some s' => rw [h] at hraw; exact hraw

open T8 in private def ml0 : T8 := (n
(n (l 0xca13b 0x65868 0xcb13d 0x45043 0x4a043 0x4a08b 0x4a86a 0x6686a) (l 0x73095 0x730cd 0xcc13f 0x46045 0x4b045 0x4b08d 0x51896 0x6786c) (l 0x74097 0x740cf 0x8c90e 0x8d90e 0xb9968 0xba968 0xba972 0x9990e) (l 0x9a90e 0x9a932 0xc6968 0xfd9d6 0x9b932 0xc6972 0xfd9e0 0xa1932) (l 0xce98c 0xce143 0xd7143 0xd719d 0x9391a 0x9a91a 0x9b91a 0x9b934) (l 0xc8974 0xfe9e2 0x6f0a7 0xa2934 0xcf145 0x9c137 0xd0183 0xd1183) (l 0x1071f1 0x1081f1 0x149275 0xa4938 0xd1992 0x108a00 0x14aa84 0xd1149) (l 0x11da26 0x11ea26 0x11ea3a 0x15faaa 0x160abe 0x1aeb5a 0x20c07803 0x22c0d803))
(n (l 0x25417803 0x28426803 0x4fc57803 0x21409805 0x2340f805 0x25c19805 0x28c28805 0x50459805) (l 0x1c80b 0x2942b80b 0x50c5c80b 0x20817 0x8f49e8ab 0x2140a807 0x25c1a807 0x1d80d) (l 0x2942c80d 0x50c5d80d 0x21819 0x8f49f8ad 0xd749f8ad 0x1e811 0x2942d811 0x50c5e811) (l 0x2281d 0x23 0x8f4a18b7 0xb04a18b7 0xd74a18b7 0xb651e93b 0xe356093b 0x2140a809) (l 0x23410809 0x25c1a809 0x28c29809 0x5045a809 0x1d80f 0x2942c80f 0x50c5d80f 0x2181b) (l 0x8f49f8af 0xb049f8af 0x1e813 0x2942d813 0x50c5e813 0x2281f 0x5246d851 0x8f4a08b3) (l 0x25 0x8f4a18b9 0xb04a18b9 0xb651e93d 0x1e815 0x2942d815 0x50c5e815 0x22821) (l 0x29c31821 0x5246d853 0x8f4a08b5 0x27 0x8f4a18bb 0xb04a18bb 0xb651e93f 0xe356093f))
(n (l 0x29 0x8f4a18bd 0xb04a18bd 0xb651e941 0xe3560941 0x14b 0x1a5 0x213) (l 0x297 0x333 0x3e9 0xdb937 0x112937 0x154937 0x1fd937 0x11c991) (l 0x15e991 0x1ac991 0x1699ff 0x1b79ff 0x1c3a83 0x147 0x129 0x11d9a1) (l 0x15f9a1 0x1ad9a1 0x2089a1 0x16aa0f 0x1c4a93 0x8f4d991b 0xb04d991b 0x104cd991b) (l 0xb5d1091b 0xdcd1091b 0xe2d5291b 0xb651a975 0x10ad1a975 0xe355c975 0xe3d679e3 0x6dc9c8a7) (l 0x8949c8a7 0xaa49c8a7 0x8e4c98a7 0xaf4c98a7 0xb4d008a7 0xe1d428a7 0x10f5428a7 0xa48df) (l 0x8ecd18df 0xafcd18df 0xd6cd18df 0x1044d18df 0xb55088df 0xdc5088df 0x109d088df 0xe254a8df) (l 0x10fd4a8df 0x1165988df 0x8f4da927 0xb04da927 0xb5d11927 0xdcd11927 0xe2d53927 0xb651b981))
(n (l 0xdd51b981 0xe355d981 0x1175ab981 0xe3d689ef 0x1115689ef 0x117db69ef 0x8f4db935 0xb04db935) (l 0xd74db935 0x104cdb935 0xb5d12935 0xdcd12935 0x10a512935 0xe2d54935 0x110554935 0xb651c98f) (l 0xdd51c98f 0x10ad1c98f 0xe355e98f 0x110d5e98f 0xe3d699fd 0x1185c3a81 0x11e945 0x160945) (l 0xb5d13945 0xe2d55945 0xb651d99f 0xe355f99f 0xe3d6aa0d 0x117db8a0d 0x1185c4a91 0x8f4a48dd) (l 0xb04a48dd 0xb651e943 0xdd51e943 0xe3560943 0x1175ae943 0xe3d6ca3d 0x11156ca3d 0x117dbaa3d) (l 0x1185c6ac1 0x6c0180a 0x840380a 0x6c0180c 0x7c0280c 0x6c01810 0x8404803 0xfc26002) (l 0xfc28004 0xfc2b00a 0xfc29006 0xfc3e006 0x24457002 0x2445c00a 0x2445d00c 0x20c068aa) (l 0x22c0c8aa 0x214088aa 0x2340e8aa 0x25c188aa 0x1f8aa 0x2240b8ac 0x214088ac 0x2942a8ac))
(n (l 0x2942a8b0 0x22c0c8b6 0x254168b6 0x2340e8b6 0x25c188b6 0x8404812 0x10429008 0x1042c00e) (l 0x1042d012 0x1043e008 0x1044100e 0x1045004c 0x10442012 0x10451050 0x10452056 0x24c5d00e) (l 0x24c6101a 0x24c6c04c 0x24c5e012 0x24c6201e 0x24c6d050 0x39c3b868 0x214098ae 0x2340f8ae) (l 0x25c198ae 0x2942b8ae 0x208ae 0x22c0d8b2 0x254178b2 0x2942b8b2 0x208b2 0x29c2f8b2) (l 0x22c0d8b8 0x254178b8 0x284268b8 0x2340f8b8 0x25c198b8 0x28c288b8 0x208b8 0x4fc5795a) (l 0x5045995a 0x50c5c95a 0x10c2d014 0x10c42014 0x10c46020 0x10c51052 0x10c52058 0x2545e014) (l 0x25462020 0x22c6d052 0x2546d052 0x2546f060 0x3a43e86a 0x1d8b4 0x2942c8b4 0x218b4) (l 0x29c308b4 0x234108ba 0x25c1a8ba 0x28c298ba 0x218ba 0x29c308ba 0x234108d8 0x25c1a8d8))
(n (l 0x218d8 0x4fcc6082 0x5246c956 0x5045a95c 0x50c5d95c 0x5146195c 0x5246c95c 0x1145205a) (l 0x25c6f062 0x228bc 0x29c318bc 0x228da 0x4dc22940 0x5146295e 0x5246d95e 0x6442299a) (l 0x8f4a09cc 0xa0c22a8c 0xdc 0x46c9c0a4 0x9b924 0x9b942 0x4e453942 0x5d4c90a4) (l 0x5d4da124 0x63cda124 0x5d4db132 0x6dc9a968 0xc897e 0x6cc8d97e 0xc199c 0xc899c) (l 0x6cc8d99c 0x64c5399c 0x6d49399c 0x6dc9a99c 0xa499c 0x78d000a4 0x78d11124 0x78d1b17e) (l 0x78d12132 0x78d1c18c 0x78d13142 0x78d1d19c 0x78d1e1ae 0x8451e1ae 0xff9ec 0x8848d9ec) (l 0x8d4ba9ec 0x8949a9ec 0x8ecd19ec 0x8f4a19ec 0xffa0a 0x8848da0a 0x8d4baa0a 0x80453a0a) (l 0x88c93a0a 0x8dcc0a0a 0x8949aa0a 0x8e4c7a0a 0x8f4a1a0a 0x8d4baa1c 0x8e4c7a1c 0xffa30))
(n (l 0x8848da30 0x80453a30 0x8446fa30 0x88c93a30 0x8949aa30 0x89ca4a30 0x99d420a4 0x99d53124) (l 0x99d5d17e 0x99d681ec 0x99d54132 0x99d5e18c 0x99d55142 0x99d5f19c 0x99d6a20a 0xa556a20a) (l 0x99d6c230 0xa556c230 0x141a70 0xa948da70 0xae4baa70 0xb3cf1a70 0x141a8e 0xa948da8e) (l 0xae4baa8e 0xb3cf1a8e 0xa1453a8e 0xa9c93a8e 0xaecc0a8e 0xb44f7a8e 0xaa49aa8e 0xaf4c7a8e) (l 0xb4cfea8e 0xafccfa8e 0xafcd1a8e 0xb5508a8e 0x141ab4 0xa948dab4 0xb3cf1ab4 0xa1453ab4) (l 0xa546fab4 0xaa49aab4 0xb4cfeab4 0xaaca4ab4 0xb5508ab4 0x141aca 0xa948daca 0xae4baaca) (l 0xa1453aca 0xa546faca 0xaecc0aca 0xaa49aaca 0xaf4c7aca 0xaaca4aca 0xafcd1aca 0xb04a1aca) (l 0xc0dc428e 0xc0dc62b4 0xd149ab2a 0xd64c7b2a 0xdbcfeb2a 0xe1d40b2a 0xe1539b50 0xe1d40b50))
(n (l 0xd6cd1b50 0xdc508b50 0xe254ab50 0xd149ab66 0xe1d40b66 0xdc508b66 0xe254ab66 0xd048db7e) (l 0xd149ab7e 0xd64c7b7e 0xdbcfeb7e 0xdc506b7e 0xd1ca4b7e 0xd6cd1b7e 0xdc508b7e 0xe254ab7e) (l 0xd74a1b7e 0xee63037e 0x109d08c1c 0xfec9ac34 0x109d08c34 0x10fd4ac34 0x104ca1c34 0xfec9ac4e) (l 0x1044d1c4e 0x109d08c4e 0x10fd4ac4e 0x116598c4e 0x104ca1c4e 0x4dca40de 0x644d10de 0x7fd080de) (l 0x7fd11126 0x7fd1b180 0x7fd13144 0x7fd1d19e 0x7fd1e1b0 0xa0d4a0de 0xa0d53126 0xa0d5d180) (l 0xa0d681ee 0xa0d55144 0xa0d5f19e 0xa0d6a20c 0xa0d601b0 0x8f4d9a10 0xb04d9a94 0xb5d10a94) (l 0xb651aa94 0xd74d9b30 0xdcd10b30 0xe2d52b30 0xe355cb30 0xe3d67b30 0x10ad1abe6 0x1185c1be6) (l 0xb5d12abe 0xb04dbad4 0xb651e9b7 0xdcd12b5a 0xe2d54b5a 0xe3d69b5a 0xd74dbb70 0xe2d54b70)))
open T8 in private def ml1 : T8 := (n
(n (l 0xe355eb70 0xd74dbb88 0xdcd12b88 0xdd51cb88 0xdd51e9b7 0xe35609b7 0xe3d6ba25 0xe3d6ca39) (l 0x111569c10 0x1185c3c10 0x110d5ec26 0x1175acc26 0x1185c3c26 0x10ad1cc3e 0x1175acc3e 0x117db7c3e) (l 0x104cdbc58 0x10a512c58 0x10ad1cc58 0x110d5ec58 0x111569c58 0x10ad1e9b7 0x1175ae9b7 0x117db9a25) (l 0x1185c5aa9 0x11156ca39 0x1185c6abd 0x1185c7ad3 0xb651ead4 0xe3560b70 0xdd51eb88 0x110d60c26) (l 0x10ad1ec3e 0x1175aec3e 0x10ad1ec58 0x110d60c58 0x1502b05812a1848d0a4 0x23019336e4e55e8a5 0x8c11086f2bc 0x6fe1515e86101e63c9a003) (l 0x37f0b064d5e8930180789c0bc 0x8c0dfe21295470520db8b8 0x8c0afcda949 0x1988031be1100a863 0x66229010008 0x44471e7f00113412a06c51050 0x6b6d462213936ee3cceabe3460080d820 0x1ad99d0b017c8d0bb) (l 0xcc4c99386b218c2f861330b4c5da8e23486d0f85a 0x230aa426c2e84100e 0x38f8c278d1c19c 0x4224d56b230 0x8c24d95e1b6 0x46126a8edc59b7 0xd0530560a806c10992 0x2e81a14246a87801821) (l 0x1185c586b57a4e89e14014c06417a8e17a050290a5 0x1609d13c0a416c28aa6 0x2308587164e805857 0x272af49d0a603600d470a5 0x23093626a2e91db8b 0x46126aaa5480b81be728e403436c06c10b8f 0x5085c02e3108d512002 0x2e86f8340347b91a821))
(n (l 0x8c2aa5c48b602a00c97809 0x39d480b657a06d1c003 0x2e01719e0686cc10802 0x46112ae245b01557e64401809 0x11844506d5202d86fa4e3942581986247863d058d90f6e315d81a 0x8c24d89a8ba476254a1389 0x4d89aa2752a15010834012b55ba0de 0xa541a0091448411a806) (l 0x46126c4d45d23b12a5080d80216c085c6034 0x138f2844d51dc6005eaa4d180b 0x11b8c0afc5c9b3 0xa4389014846228a6596a948b862 0x108b8f0beb2c318df 0x1c480a71f11449acb51e168309cd 0x1c489351e6fe2f80e 0x140d0ba021) (l 0x38901425508897148af4ba0ba 0x14226b1800521144ab05650580b40600e18e 0x5089ac603440284aad4 0x1671645eb2b 0xaf8b20805ab29 0x9993e0405d4c6008 0x9b2d81480b87e3306888695eb8d 0x9b1358c05a5c7ad727cb611b8b31480805e808) (l 0x71eb5c9e2d846e03cb9859 0x113c605948296bad80ae2915e975 0x113c602d2b5c2bad856a888da124 0xa11358c0608052cb5ae8e42b93e0060b90538f 0x1338c04e51ca3d0ae00857b8e 0x50a65a61584528e 0xb80a 0xc80c) (l 0xe810 0x5b055 0xd80e 0xf812 0x5c057 0x6b0b9 0x10814 0x30059) (l 0x610bb 0xb4165 0x4a03b 0x4a083 0x660bb 0x5d059 0x6c0bb 0x5d083) (l 0x30043 0x7308b 0x730c3 0x90914 0x8a8cc 0x3105b 0x620bd 0x8710d) (l 0xb4167 0x2d03d 0x5e05b 0x6d05b 0x6d0bd 0x5e085 0x740bd 0x31045))
(n (l 0x7408d 0x740c5 0x91916 0x8b8ce 0x988e8 0x538a4 0xbf968 0xf69d6) (l 0xa2942 0xce968 0xa1924 0xa4924 0xa4942 0xce97e 0xd197e 0xd199c) (l 0x1059ec 0x1089ec 0x108a0a 0x14aa8e 0x198b2a 0x1f3be0 0xda1b3 0x111221) (l 0x113221 0x113225 0x1552a9 0x11d239 0x15f2bd 0x1ad359 0x16a2d3 0x1b836f) (l 0x1c4387 0x1c4387 0x21f43d 0x7002 0x9004 0x8700a 0xb400a 0xeb00a) (l 0x12d00a 0xa006 0xb400c 0xa008 0x8700e 0xb400e 0xeb00e 0x6602e) (l 0x73076 0x87012 0xb4012 0xeb012 0x67032 0x1130ca 0x87014 0xb4014) (l 0x67034 0x7407c 0x1130cc 0x1550cc 0x11d0e6 0x15f0e6 0x16a0e6 0x1c40e6))
(n (l 0x1130ce 0x1550ce 0x11d0e8 0x15f0e8 0x16a0e8 0x1c40e8 0x11e1b4 0x1601b4) (l 0x1ae1b4 0x2091b4 0x16b222 0x1b9222 0x214222 0x1c52a6 0x1c52aa 0x16b226) (l 0x1c52aa 0x16c23a 0x1ba23a 0x1c62be 0x2212be 0x22e35a 0x1c72d4 0x2222d4) (l 0x22f370 0x230388 0x16407803 0x16c09805 0x15cd180b 0x8442b80b 0xa5405857 0x2c2bb31) (l 0x2c2bbe7 0x16c03815 0x68c2c80d 0x8442c80d 0x16406a95 0x16406b31 0x16406be7 0x68c0885b) (l 0x16d08811 0x16d4a811 0x16d98811 0x16c08be7 0xa4855 0x8ecd1855 0xafcd1855 0x68dad855) (l 0x1044d1855 0xb542aa11 0xdc508855 0x109d08855 0xe242aa95 0x10fd4a855 0x11642ab31 0x16c04815) (l 0x3cd1859 0x3d08859 0x3d4a859 0x3c2cb31 0x3c2cbe7 0x4cd185b 0x16d08813 0x16c09a95))
(n (l 0x16d98813 0x16c09be7 0xa4857 0x8ecd1857 0xafcd1857 0x68dad857 0x1044d1857 0xb5508857) (l 0xdc508857 0x109d08857 0xe254a857 0x10fd4a857 0x11642bb31 0x54d185b 0x16d08815 0x16c0aa95) (l 0x16d98815 0x16c0abe7 0xa4859 0x8ecd1859 0x68c2cabf 0xd6cd1859 0x68e08859 0xb5508859) (l 0xdc508859 0x109d08859 0xe254a859 0x10fd4a859 0x11642cb31 0xa485b 0x8ecd185b 0xafcd185b) (l 0x68dad85b 0x1044d185b 0xb550885b 0xdc50885b 0x109d0885b 0xe254a85b 0x10fd4a85b 0x11642db31) (l 0x11e949 0x160949 0x1ae949 0x209949 0x89d6b949 0xe2d55949 0x8ecd1ad9 0x8ecd1b75) (l 0x8ecd1c2b 0x68dc6abf 0x68d5fc43 0x68dadc5d 0xb55c7a11 0xb5622a11 0xdc508c5f 0x1185c4a95) (l 0x164068aa 0x16c088aa 0x2c2b8ac 0x164068ac 0x16c088ac 0x164068b0 0x68ca6055 0x68ca7055))
(n (l 0x68c2a952 0x68c2a958 0x8442a9c6 0x8442aa28 0x16c57013 0x16c098b2 0x2e00985b 0x68ca8057) (l 0x68c2b95a 0x84515057 0x16c0a8b4 0x16c0a8ba 0x16c0a8d8 0x68c2c956 0x8442c9c4 0x84516059) (l 0xa542cab0 0x16598ae4 0x68c2d99a 0x8451705b 0xa542da8c 0x16d98b28 0x16d98b4e 0x16d98b64) (l 0x16def3e7 0x712a3c0f004 0x14226b180d100a 0xb172a38c838758228852852 0xe1c530a50ac0244632a 0x5089ac603442e45202f 0x5089ac603442e452057 0x14226b180058b9582b60da975) (l 0x645d006044 0x62d42da11 0x2e80d001844 0xa11358c06885c8a4 0x23000b1726409ca3d582298529b40064e80a98f 0x9a99047a2940193a010639c693e654161050635ae5bcb2b8f 0x4d89ac600162e4c823d582298528032740f004443 0xa146051c2dc9ca3d5822942f93f) (l 0x13932417d9881e68a36c03017 0x14226b180d10b90064e81e008 0x9a80b172a38c82c114c2940193a2800245eb2b 0x2844d6301a217200c9d011 0x23028e47ab040d141 0xa11358c06885c803 0x5089ac600162e4cf23d5822940113b 0x2781086db8f01211511053) (l 0x14226ab4a2c2d7 0xa14602728f45285b 0x2844d63000b1726411eac114a0089d01b 0x46047ab5c22967068411952d8 0x14226b180d10b9 0x9b1358c02205d815272b045308d08a59c5ead6 0x89e3001547a114b3ad706801d9538f 0x5089ac601100551e81e08a59c6d8bd0241416b8a5) (l 0x89c200155aecc02db8f 0x5089ac6017010d1e820 0x1c4e45313e57a07dc68a5 0x2b2d771e4e806859 0x70a64728280f858 0x5085c032144b3d53004 0x50a300b847a6409c8320882f16c859 0xa446034402c5d80e320b045303204214d0588c14484622858))
(n (l 0x14226b180d1043 0x3042e11e36733c2d80786214c0b81a2d8 0x3851706785b00f0c42981744f068b3c8a9b3 0x1c28b81be2280781f89e0d167861 0x6dccf0b61ce8900d803 0x9ac603048ed5f8b85806dc6f88a01e07c53190 0xa11358c06896001f 0x26c1005b08a322024cd01a) (l 0x14226b180d12c0 0x1368c0afc5c2c133a82c31b8f4721840187625ebb022015022230930df 0x8c0b04ba8de31e845b9294 0x460582378c7a115a8dc940a0c 0x1181609901bc845b92bc 0x14226b180d119d0c6b600d2ec 0x389416a3dc7861006bb46f809 0x2844d6301a233a18d6c01a) (l 0x2844d6301a233ae3c0d88d 0x2844d6301a23da18dc7a390362306f002 0x2844d6301a233a18d6c0de 0x28518160a0b0c6e3c6f860012dd0b7a10 0x50a3000b170109609b63201880d802 0x46058237c069750a65c5c7a11 0x50a3000b170109609b632082c3101b 0x2844d6302c14161880d0032eab60da8ba) (l 0x14226b180d119d 0xa11358c06886f8622ea14c5dad8 0x5089ac6034437c31127 0xa11358c06886f862 0x9b0df0c600c97b8f41688c04815 0x8c0b046f8612ea03dc7a11 0xa11358c06886f81a 0x44f180c9ad85aeaf42da34) (l 0xb0840b94a0a071e8455c802 0xe245d19357a0442d0bd 0x14226b180d10df 0xa11358c06880105b 0x14226b180d1002 0x2300562728f46f0630aa0441a2d9 0x14226b180d101b 0xa11358c06896c045) (l 0x38934400d05c4552aa3d658bd 0x1c49a2006a540a809 0x2302c11bc5d508859 0x14226b180d12d8 0x2844d6301a2 0x33a081ad808 0x14780e5ca2561f809 0x9ac605b2af8aea25) (l 0x29068c0700c0421850835b 0xe24d19b727225d6980309807cef059 0xd1b8d12ab4cf1155004160228a4 0x14226b1816c8bb 0xa41a30066040ab5b 0x14200667cac20112a8b831020 0xa11358c0b65c7803 0x9b0e91748c8012252b42e010aa8) (l 0x14226b1816cb8f 0xe256989540202c2b02f 0x5209ab893466ddc684259eb4c4a8a606800826821 0x521c49a371a2e96781b09a314059dd 0x509c49a336ee342c2cf5a64e44a80204002817805 0x71268cdb842114b3d6993912a2980d82001401c02061 0x14226b1816c802 0x1220806c006))
(n (l 0x3893461096780309a2f409061 0x1c49a3084b3c5300309a015478bd 0xa11358c0b641004d 0xe24d1b8d01eb3c530031b257c049e3 0x2844d6302d9 0x8c08ec61821502af9b81ca 0x23038f00603d409cb 0x4d89ac60476845ba0c3042a04e52be) (l 0x2844d630003 0x23001501201d409cd 0x26c4d6302111bcdd16a37231ea05c3a0c 0x5089ac60 0x13626b18410a3b3dab60319b7 0x26b184109ed0c6b2d54b8f 0x2844d41080812edfdc43595aa8d40d0ba 0x1111d99d0b018c288bb) (l 0x14226a0851d9a3 0x2844d46f2956e85d56a855 0x5089a82147618c5dad4 0x2844d56ab8f 0x2904d6308210c62ed6aa25 0x2844d4109a20c62ed6aa0b 0x9ac610422edc72d34146411e81c 0x4ce308440c62989c808176e384ba0a57a0742c12651cca9c5b6f2744f007a33) (l 0xa11350882ec2c80d 0x5564d6308212722edc722412e8295eb8c0221640638b 0xa11350428ec31808 0x14226a0851d863 0x5089ac3e71c8f5ba234 0xa11350428ec5d009 0x230a3b5966751e0b9 0x14226a1111d9a20c42e804096) (l 0x14226a37cb8c3e47add06d38e 0x13626b0f9ac23d 0x14226a0851d8ba 0x9b1358c28ec5d9b7 0x25cc9a395aa00c26033 0x1762980fa95472b540700d 0x844b89552a290ba002 0xa11350428ed65a8f) (l 0x2844d410a3b 0x169c72ca 0x2884d630821474b00ff3735522280680f0c218dc4003 0x8c268d5a857 0xa21358c20851d2c03fcdcd5488a01a03c1a063 0x110ceabf0b018c288bb 0xa1135042e3954abf 0x13504268c74b8e552e195b15a17484001097) (l 0x284e195b1580c000c4a896 0x5089a821 0x408ecce808 0x14226a8ed47b8b 0x2844d5c7803 0x5089ab8f 0x6b8c2255c58a62744f0a02d301ea395e8bd08a0bd4601456e1080cbe6 0x6b8c24e44ab8b14ce249d13c280b4c01009068a395eb8c1b62f51ca3346a5d0229cc) (l 0x1ae3082071c4e44ab8b14ce249d13c280b4c01082068a395ea0a71836c5ead8 0x1c72944388e452175 0x266081c713e51c0211c975 0x2671841038e272e2c5313e274a516980305c2f5470bb57ae304205a 0x5089aaa8 0xa4003012730d1a3b 0x14226a00c318bc 0x14226a00c5ea3d012dc4baa49)))
open T8 in private def ml2 : T8 := (n
(n (l 0x14226a00d4a8de47add02105b 0x5089a80314c378d1014 0x4615aa00c530bd52a37c04a0b 0xa11350064e46fb74 0x14226a00c9f139 0x230ab533a37d6c8bd 0x2844d401938 0x5089a803) (l 0x46156a03cce8bb 0x2904d630aa934606c31b8d 0x14226a68d5fa51 0x13626b185c700234606e213883fa63d2820c33c2e0059ad 0x5089a9a3 0xa11354a06746102e 0xa11354a067461115 0x1ac100c55760bc5b02d4981496c862) (l 0x14226a940ce8c2 0x14226a940ce82f 0x204a063dc41906bb1110fa90 0x2844d52819d 0x5089aa50 0x5089ab89 0x5089a8bc 0x1356b62f62d9b7) (l 0x2d552a1606d8954720bc228a4 0xb544aa393260142802f 0x9b13571c8ec5ea3c 0x5089a82f 0x5089a85b 0xa1135 0x1420b48f56a80471c2f5ba43e 0x5091eb8e414af547461466ca8108bb03e074529b6) (l 0x2d23d0662955391751481850859 0x1691eac151d1851781f2e007419ad714a4e0992a722ea2903008 0x45e07419a242662344b8080b2a29442a9 0x2d4610b24f1c580f 0x2d23d41411493060 0x13a2661100f9670ac14c4118c 0x2d13a278dbc4692503e0862c8a4 0x38e274b054708b35c8c8ba966176e2c07803) (l 0xe39410a5144ca8eac60 0x5082d23d5aa011c70bd 0x278b240e93901018d42002 0x2841691ead5008e389e28e 0x47ab2e30a116e81503080f084021ae371 0xa105a47ab55c70bc03ea3e308a4 0x8f5c70447108406f1b7 0x508311b6) (l 0x14247ae2108062 0x2848f56ab8e5961100fa8f8c229410b88 0x1ac5b29036406d52803 0x5091ead5008e396584451f18452821 0x5082d23d5aa011c713c 0xa42d503e02803a11 0xa105a47ab540238e 0x1420b48f56ab8f04207c05461) (l 0x5082d2d571e1100fa208c04e56088d2660202cad6 0x2d38f0b2b5c9e00f 0x13447ab55c7821014828d846014a6dd11ace22ee2c4b80f 0x11e81f41449807058 0x5082d23d5aa0101080a 0xa123d5aae3c8784403e2942b00e 0x23d71e0845280f5af1809d0a6176185c3803 0x71e29511ad7))
(n (l 0x2688f56a81f01629512939 0x8f5062100424e05d10c16c00c7b2c0 0x14247ab540238f21e084058a5 0xa105a47ab5402021 0x16ab8f4ce15c05c61 0xb4b55c7a6758215d5c00b 0xa105a47ab54020a4 0x14271e2942b939) (l 0x2d23d5aae3c2b9b700eae07e205 0x6c8100af2641140a8aa 0xa105a47ab5402057 0x294b3a82718ca851460 0x14247ae3c5285608a59d0501527846d95009 0x2841691ead500811403204 0xa105a47ab540232b 0x5082d23d5aa01022806) (l 0x14247ae3c528566548282296700e0248d815 0x142008e3c52b2a51c828c901408428c9e139 0x22747ae3d950452ce0d0822d7 0x1420b48f56a804 0x9b05a47ab5402b8f0288295c2d6 0x2d00571e8dc0a3b93006496b93a280e3499b2a 0x5082d23d5aae3c22014 0x5080a9390a864804803) (l 0xa100571eb600aad72665a5c6c590a864821009 0x5082d23d5aae3c222d7 0x9a05a47a8400aa251701083d009326e362cabd 0x21016c1100280714c2891a938 0x5096aa3d71e82c04993 0xa123d4202e00a8420a8024c9139 0x5096aa3d71e82c0488b 0x9a23d4182f05b2230126480d803) (l 0x1425aa8f5c7a0b 0x284b551eb8f0106dd5c38c 0x5096aa3d71e0209c2c0 0x113815080e3d6b85b 0x284b551eb8f042015609b6 0x1c782103cb551e942 0x840f14847a2e8db2c0 0x1c78215ac0796aa3d) (l 0x21286b65122271be49c62b8f 0x6e3621869174e395a95d 0x1081e36a50d601b626eb6512210 0x16a9480a62ec02a11 0x36cb649b2390422891a050 0x156cc1f338936cd751e9732e90ad67b6b3c2a1407932 0x40b4508db9b4 0x780401899c2d0bb57e6c8dba3d) (l 0x780c2362ed1d9b736a881baac1 0x5b2e3567239 0x785a476b642cb8f 0xf0080845a90f01846d339e30b42ecce1b7 0x7a67176af9ad4105b288152138 0x1e010108b521e0308da672ea78c2d0bb 0x236240bf81b19c68d6b23156aa9430ad9 0x308d9751742580d9b7) (l 0x6a0604801b448b651d38b71e8d9102d6 0xc174259fd1fe 0x1f40c17f0367fd6c8e933f1856bb8d 0x350fa0280611b17406cdb2d9 0xaa673c62bc2da3b2726c9671b7 0x628e03ab5c93058 0x1e0305dc6103a185699a3 0x3c8780c0be2ed6c91a03a8950fa3a))
(n (l 0x780c0be6dd6c85a03a8ecce38f 0xf17678dc7460 0x78bb4788e5b7a8f 0x3c060bb36eb640e99c30482a30858 0x7a6757f1842cb8d 0x3c8780c0be2ed6c91a4420748623a 0x7919176885c7460 0xf0182ecdbad8366075c6858) (l 0x79191766cdc6460 0xf0080845dad88c22946fa8f 0x1e0100a82116a14c0500c0be2bc5d9b7 0x80541080a2848f49f2d9 0x100402a0200500c 0xa062b64cea3b 0x1f40da2522c46d6cac02fe8e82fc60 0x1f4050960366dc8dad9) (l 0xa0628ecceb8d 0x51b7062e3d05ac1 0x146dc18a2522c46d6c460 0xfd03646d6c46154a17cf6a3c 0x146dc1891623718547a3d 0x1425818a25172b663019d 0x509626d184d1ab4 0x7d0142589b019172b663099d) (l 0x28db831477181c799d 0x20210fa3f4050ba0b42580d9b7 0x1450dc5831 0x448b663086c 0xf06a1f40500d12c06cdb2d9 0x100402a020050ba 0xf06a0345db8b36e15c4b99d 0xf0420d4068bb5b2e2cdb89722e6711038f) (l 0x501d36e67053056 0x80201501002a302d9 0x289b4605b046c18896 0xf0420285d9348c0e3c8db8b47a15c4b9b722e88d67371 0x3c2200a1764d836ad83206c5c6896 0x1a8fd21e0363038f472a94d8b8d12e2ac3b8a4 0x780a1766711b81d36ee3622856 0x100821e0345dc6071e8e55281d362e344b8a4) (l 0x1e3f40500d176b600e9b771a6b452a3c 0xf0880363091b364afcdb859 0x3c5da3b440dd512a8f 0xf0882ee30ad9478640ff096 0x780a1771856c81d36e67105056 0x1e0100a84401a2ee30abf2366c91e9b7 0x78bb8c2105c7896 0x3c020211fa028068bb8c2b600e9b771e6b55d8a5) (l 0x7d0162580dad936d0ac98b8b2fe675ae38f 0x5c608871754095b 0x87ea3b062a7ce42be 0x21fa02e3011b12c06d6c23c 0x115703e02e3011b12ce3d1e936 0x40100a8080171808d8ba 0x691b176e2d1e096 0x783501a2edc5ad936e25dc799d) (l 0xd40691b71625d548a4 0x40d43e8fd38a02e3011a54a884d98ba 0x780d176e3c4b2d9 0x20880349b1b3176e3dc6896 0x3c7e8bb156e3d1c9ad09a29500ad5 0x1f47e80b8c206d6c84d33a6b45c1913166094a9a2 0x8c22596cb8f 0x40b4b656aa3d))
(n (l 0x350fa3f405c6112c06d6c91b4408f02699d 0x3517446d1e19c 0x1ac6112c06d1da3733a5fd1c38d 0xd6308960368ed1bb8d 0x3c2200d8c22ed6c896 0x3c2200d8c2e355f859 0x7c6117711569096 0x401003008) (l 0x25c48440163f56b91a 0x20090b402c1aa3d 0x12ce3d1dad9 0x48580160d5c699c 0x801804c6012e77c5c0c426aa5113b8e 0x1180621315acb615fa3c 0xf17406c0503512c1f56c9b6 0x120d56c1b6) (l 0x97120844ba95 0x120844b949 0x11889dc7ad7 0x2302ab1728f15e1b6 0x904225d1d9a3 0x241089771eb65191ff 0x200801a300ba 0x200801a30035) (l 0xf00801804c6017677c8cb8e 0x422ee3c22b2a32c4e0af2d9 0x80540491771e1149c2d9 0x401003460 0x26308350166d56c937 0x1318565835478b64cea3b 0x230a3c47215db7a95 0x3c02006013185c7035) (l 0x1184878b93626c9ba992 0x241087d36e67053056 0x28c2e384b8e92d2b651e0ba0424c49ab867143106f936 0x1091848b9df232115473e044ae293e2d7 0x912e084d1abf 0x2630b8e59625d6ca3c04246c5c99d 0x23099057e64c2b8a5 0x1185c7a2833a2f05c80b) (l 0x912e68c10c11 0x6013185c7ad9 0x6013185c7896 0x205a8c2e3d1ead5 0x802006 0x1181c708c05e16805857 0x16b86c 0xe8020078c0e3822096) (l 0xf8201704e4d11b7 0x20095b2b5d6981f12e8f1ba80b0402e09ca3b 0x3ad701489451056 0x3ad71d28f1ba80a1782e51223b 0x2301b54a068c292bf 0x801e3038e08a16855815 0xf00801e3038e 0x38f0b41116ba3d) (l 0xee3c0fad72668f0051a2 0xa3038f03e06d6ba3c014080d1a27 0x8024600b41100aad7 0x10049b7470670748b8 0x12e3d6ca3222e46c10a21 0x2013181c7ad60168956ca323463a45c08c12e45c8d821 0x802460088b5805a255b28c91d0b8 0x8025c7844016e349b1b75b06cc5c1a2))
(n (l 0x1202dc69b788a8dc5c99c0420cc4b856 0x97162e02b035 0x1003b8f03689c059375a4e2d6ca3a46c33c8b896 0x49377162e04b821 0x8c0e3c0fa2726eb651b2ce34625d408de 0x2013181c78425ac02d1e8b81141f11289722e5c4d9021 0x2009180222d60168f41a0b8 0x71e07c050200a45fcff85188ae2cdaad9) (l 0x123038f03eb58050200682e029096 0x142e0291cc71a4d91d9a3 0x38f03e080da9b75b214852a3b 0x3c6071e07d6b00a3c646c5c9b544a6dd6c856 0x1180baa115821446f0db 0x10048c016822015 0xe3c0f82021e8f0ffad7 0xe3c5280b17289cdbad7) (l 0x10048c01682200b 0x20091802d044 0x1004c6071e114528155ac4e0af2d9 0x12300a50848f56a2ca472dc0519b7 0x9b8f17a294dbad7 0x40123005a 0x1371e16cf1ad9 0x26050d91b65ac8109e11a) (l 0x802460 0x80256c897268afcd98b8 0x2630a3c5ae02c2b1381728288d044 0x8c202d128b9476881baa8f 0x100471c8f09b00b0ac25c7499d2d22556981f1704c49ab8d 0x80238e4784d82b0971d25a45c13126ae29c3021 0x4615ae4e5c6a25 0x10468b8) (l 0x2bf12e07c6d9a3 0x1185c72d9016e34fe95b 0x38e5748d8fe980 0x400f185c723c5ae6d80f80b 0x1185c72d703e0281038d5748d8d18b8 0x1e30b8e5b2b5cdb1432fe07c0538d 0x2630b8e5b288405b8d46423010917 0x461016e345c8a7) (l 0x128950506d14c08419856 0x8026309b55b2895109b736602dc60b8 0x11856c9825762e51c981 0x11851e00b1728e5b7a8f 0x8c21696c80b172af446057 0x801e30936552029c68b8 0x400f1856c93636e0295f8b8 0x100471c8f4a1a35320af4d900b) (l 0x2008e382d015 0x138c2295c693617aaacdb939 0x271840a38d31a2e512ad7 0x46124a10805a3c7182e512a20 0x23081b0168f05cad32708e46fa8f 0xe305c937 0x38e3c25f96caba 0x8c2e391eb8d) (l 0x80238e 0x1185c7a26 0x89c4ba2a2904980f937 0x8c2e3d6c857 0x400f185c7ad9 0x12158462d003eaa4e4063 0x20078c2e3c9b056080231680e903eafd549a3 0x801e30b8f478b300599d))
(n (l 0x20093664d8ce0b8 0x46171e02c5c8a7 0x24db99c14c08419856 0x4013185c79b336e02cce0bc 0x1003c6171e4d8052d01d207d640b8 0x801e30b8f478028e899d 0x4e30b8f17a18c2f8a7 0x3c020078c2e3c2d23c) (l 0x400f185c7a3d4220d00f937 0x7013185c7a3b3da1585d08c0f807c9b1b6 0x230b8f55682c0585626c4d00d9b6 0x230936570114981b6 0x1004 0xae3a30ad971a080b381f 0x146126eb5c0986b71a68c0f148 0x9c746133ab64db1375ae0d02b0b802a8408ab8d) (l 0x40d06f05419a5611b01f 0x436866aba2b059dc3094 0x50d6b85b 0x138e8c26751e1b6 0x146133a4d805b8d5ae2980d948 0x12b61ce8d9548de0a85603e01f 0x4e3a3099d47802c09b8d 0x11851e1365ae0c8620df3fc678c8094) (l 0xa3099d478b64dbb8c170b5d1381f 0x51851e2d926c2f1c606b03c88112894 0x533a6d56c8137182296b81e0408948a862 0x95ab1845c01b5ae88105a250c62980a8df 0x58c2b6409abf2bc229102d33f6894469a3 0x23099d478e308da2044a6c4d10de 0x4e3a3099d47802c09ad7 0x1461478b65c60b83660d04b821) (l 0x557e07ca41a3 0x146133a8f16c9367182e0d981f 0x203c080668c4 0x9c746133a8f005813 0x1257e06ca41a3 0x119d5b20495f948 0x138e8c26751e00b 0x271d184cea3c) (l 0x247a04ce61b62861815392f32007828094 0x9c746133a02c09937 0x8f4452d9 0x9c746133a02c099b6 0x256ac6147a2e02b09736e45152821 0x12b56308b80ac8d44b9b78545c4d9021 0xae394781336e7f446b5d 0x271c8f409137) (l 0x1140489b1b6 0x4e3a3099d 0x11da25440dd46fb88 0x138e8c28f0098b8 0x8c264005a3c1727f947894 0x2309900168f16c8b93fc108b9894 0x1630813084e34af045 0x46133802cdb8b9036881baa95) (l 0x1c7461304b644204521a5781a28e7c0895c538d 0x138e8c202d1e013 0x23b478dca1f1b2 0x138e8c28f0090b8 0x93012036a396b85a 0x11855f93436e0480d9e3236b5c2db8d 0x138e8c20351e10f02865821b8d 0x47810c85924528e30bf058))
(n (l 0xce1b7528e305211b 0x271d18405a3c 0x12b563099c47a2e05d1b7714110e61b3 0x2d529006c09211 0x47a42a1510f17adc4d935c 0x271d1851e8b8 0x9c746101604c0da95 0x138e8c202c0981b) (l 0x271d18405813 0x9a0120acaa40d9b6 0x51851d936268aac05a3d17282809295 0x271d1840581b 0xf71d1849b23d1560494a28e660215461b6148f98922d9 0x4e3a3080b 0xa3099c0148f16ca95 0x138e8c28f00d85a) (l 0x2ad101417dc4a8e5a606c2d856 0x271d1851e01b 0x271d1851e058 0x4e3a30a3c 0x156a94826843c090bd47aaf54a8587108e55481b 0x12d58c2640a413626843c090bd0288f55ea95 0xe380b01251c6000d85a 0x9c7461) (l 0x271ca5409937 0x4e391e295 0x271c8f0099b6 0x4e391e01b3384d1c38b8 0x14099b7236671c5845 0x4e391e013 0x96b86b4200480d943 0x271c8f00d80b) (l 0x271c0800d94236e36c052be 0x2b895aeb3d4a01b2682f42f9e3 0x4e391e01b 0xf0864909c11b 0x4e391e19d 0x9c723c 0x4e3805a95 0x9c7013) (l 0x9c705a 0x138e 0x38f479185089b6 0x247804e308e726c6751da372bc22940b8d 0x122770c39d08acc5a04d8531cc38cdb030094 0x146170c39d08acc26c2980c894 0x570cb30358971707183102f 0x2179185c30e7422b309b06b12e2e00c82f) (l 0x123c026a5421461 0x82b0de0a82e11b1582920bc6238b 0x8098560371806f0541705796ca361ceaf83e386 0x123c01606c6f3512bc2291b1a370e254101b6 0x485608837910a10 0x48f009a95 0x71f1856c8df 0x1013529184212d9) (l 0x20271840d9b71be298ce11a05e25533856 0x80986b0dae26308424766ccdb8df 0x202718533845 0x48f009c61 0x835ad91be68cb3894 0x1c781b5b21851b1ff 0x15e2a471668c9b094 0x71e06c4538704068cdbc452bc568a22d7))
(n (l 0x809a948c006d6c88a0c310dc382018a411c59a326c6dc0aad2 0x100b8c01096ca32172a386f821 0x10138c006d6c8b951c37c101a3 0x404e30042470e349a0203386596988a 0x38f0b402d6c857 0x202610969845 0x247804c212d9 0x6dc3119c05e8282b2d2) (l 0x20b402c36c60084b62229b336ee346f821 0x247804c210df 0x1216805ad871a37831821 0x91e013 0x38f02406d6cc61 0x1012084b645c0df 0x91e01b8c0379601b6 0x202406d6c8de1ce8d89b05a) (l 0x24781096c8b8 0x901b338298db85a 0x290f041180ca09570e29017a8e46cca0f1b8a 0x480d99a2686dd33aa8 0x24781096c8df 0x156c8580a066c2dc5d70e8044a82f 0x436ccd09536e29017b31 0x71f1842d894) (l 0x20241096c1b33626de308df 0x80904226d1846f094 0x28c22cc2d8a5 0x236e2541799a472290c9850 0x4048212d83666c4dbc61 0x36a6823006a 0x4048212d888ae3435894 0x91e042) (l 0x91e461 0x91e193334660cb194140cc11b11b 0x91e2d9 0x123c 0x82d01b0171845c9b6 0x71e02e308b957e6dcd920b 0x20b410809c61 0x20b410809939172b0452b8d) (l 0x105a08404cdb02f 0x11e81b36c2545c2c0 0x20b4108099b6 0x8f405c60228af45cac0 0x20b41080982f 0x120c04d89a1b6 0xe3df011a22e73154c61 0x105a) (l 0x410a309b6 0x821461 0x8211b6 0x1042 0x1461 0x11b6 0x2 0x8c2b5d0838d57c8c80202122e06c17094) (l 0x286b5d55ab4 0x4dcbfad756c06c4a958 0x8c26d82123c71c841c6aba01e4080201a 0x4612feb5d1021071aaf91900404206dc3094 0x1435ae1ac6682f 0x9b99f2b85101a021 0x8400d949 0x2309370dab5d0838d56c03c0281b)))
open T8 in private def ml3 : T8 := (n
(n (l 0x46126eb5c35b8d01e0140d148 0x19d4205241015e 0x8c24dc36ad7420e3407004 0x1372902e0930b608845c90004 0x9b92617437c1a021 0x118492a3c26edd436ac1 0xde2b86041a021 0x46124a6d55b2ba1bc150af15c2b02d91301b) (l 0x1375745606c0cf2ca49802062 0x4dd5d23671c570ac3861b02e0220cf03459493004 0x5748d9c70de0a8570ac0ba44c18402821 0xdb0420b518452a3c 0x2309b647a841c701b 0x23d5964dc9884c320188021b5 0x8c28f5c72cb58206817137 0x8c26d91ea1071c5d49b143) (l 0x8c26d852a3d5aae38ba93628401430821 0x118452a3d57a6405da38 0x9c942040150c90bc 0x4e4a00d93240246da95 0x8c26d82d0a547ae38ba8e726c508102d9 0x2309b608416852a10 0x1184db23d422e3954943 0xa42115aa508100bc) (l 0x2309b647a845c7937 0x2309b647a845c7943 0x46127229555a0b71eaf5129340c623430821 0x46136c52108b8f0a8508102cb 0x46136c1082d0a5 0x46136c1082d23c 0x2309b647ae3965937 0x46136c1685223d71c840ba821) (l 0x46157a39c048bc0f8e2546238 0x46136c8f5c7937 0x8c26d82d0150888f5c7ad5 0x46136c29009844266aadc793642222c46821 0x36d1842105a 0x8c26d82da3c 0x46127216c9a0a5 0x5b47a5d5c7015) (l 0x8c26d82138e 0x8c26d8212d5 0x1184db042 0x46136ce380aa3c 0x10c0a809 0x8c26d9c705a 0x1184db38e 0x1184db23c) (l 0x2309b6 0x230a3c14aaa40495e744940a1a24 0x11856aad94a01108d97f0a8ad43185270c884d98de 0x4615b2025d12502365a4ce93852a884ad210 0x46133a8954a28c1680b9602d7 0x8c2b44ce9385183145a0df56a188f7b8d 0x461552025d119d56a39d1238d 0x1184528091784e15fb8d) (l 0x8c2e391e015084295c5009 0x461552b015a8217108904523a0c6184618ba 0x11856caa90105a4532c02fead4a182152ab5d12148 0x4615525fd5a94304289031b8d 0x4615b229404139042a550822136614d5f8df 0x84150108de4425711b148 0x136084020748de5745606c062 0x8c2b64210082fe1515a8211d237910b8d))
(n (l 0x4615b21082c17f0a80846f221366afd5d948 0x26c020cea2157e8e80d19f12e019bf80f 0x1184daaa9010674532c056a0854a0ba16cdfc3b224 0x230ad9084020ce8a62fe1515ab86042841480ba16c25510b8d 0x8e1480b612a39dc601b 0x4d968ad90101511c06d17489510b8c0c41842624e 0x8c2e391e015084295c5139 0x21470670458ba) (l 0x118512b8d31ab5c5dab5 0x8c2295c5138042e351c2d7 0x8042ad91922112ae185d164 0x9b2d50101a43682171aae95b232442ad4ac15c4a037c4ab88 0x230a8242006c1a9a3 0x8f00422504206c4a8df6de8eccf388 0x23c0aadbd1cb88 0x8c28f16c84214a0209c021718b5d6981b) (l 0x22d47c5f118571bac34 0x11851e2d914a4e010b8c56ab5d6981a3c6c0c8db88 0x1380421846f8ba 0x11842d23c14a4e010ad70346bc87b8928449960854 0x8c2b556c8422900855fabb4426cc8d8de 0x8c2e2c2a01b 0x1185c59af042e18458ba 0x1184dab8b35e161532d303499c10b88) (l 0x8c2e2cd7ad30340854a0ba 0x1184da8a5716b4d33821 0x8c2055c599d0a808108009 0x26c8f05201b042e205e06b3fc67112854 0x11840db8b 0x26c3796b860 0x46171c8f02201b04018d28388 0x23086152ae34d18df) (l 0x2308a4042aa4bfb8d44868c31ab5 0x46114804c221390c20854aad7552150ceb8d 0x2d5478b645206152a6755f8df 0x2308a40346bc10a945a6674d1b8b 0x1185c49335522340701f 0x46171c1691e0a403499d8191b35e085c4ad7 0x1b7478b645211b12a025d12507103795f854 0x230b8e0b48f00a842) (l 0x8c2e396c84314a4e01099d 0x8c2e396c84314a4e010b8d 0x11e0a557ab4dc4059 0x168da845338e314711b 0x1718c2346cc2c220 0x230b8e0b48f00a8a5 0x230b8e0b48f00a99d 0x4610b4165c698d12e07c8b15c) (l 0x11846c84471a650ae84d 0x46171c1691e015 0x230b8e5b20505293971a8d822225 0x1185689ed33a2f5c5811 0x230b8e0b48f09cb8d 0x11842d23c0284e55fa24 0x8c2b542d2d9028674d02b54628848d810 0x46171c1691e139) (l 0x230b8e5b2050bf86b44a46cceb8d 0x5b26755f855 0x230b8e0b48f08d99d 0x4615a21680a13817aafd6bb8d 0x46171c1691e044 0x46171c1691e19d 0x8c2e382d23c 0x2d52908440a809))
(n (l 0x8c2e382d139 0x6ddc723d02a111c4009 0x168a392688d49c0a531aa562ec5f2de0856984d 0x11ac5f2deb4c5088a 0x2cb472afd1a99d8ba25c040215a62844580f 0xdbad147a8d5c5138364a405d0b686a84106021 0x46171c1680a99d 0x46171c1680ab88) (l 0x46171c1680a821 0x4610d6051c4a8f 0x1185c705a 0x8c2e391e388 0x461712cc00723857a46846844 0x60104684487c 0x1b78224e426041 0x8c2e391e015) (l 0x46171c8f05219d 0x46171c8f09c91b 0x8c2e391e139 0x8c2e391e19d 0x1185c723c 0x1185c711b 0x230b8e 0x461478295c6939) (l 0x23094834605508809 0x46129068d0881b 0x1185b714833a055c32114160200d2d9 0x46127068c0a809 0x8c24e0d181b 0xdb8cea3011701c1080f 0x8c22949c19d034054042d9 0x11842d0a5236e349c19d) (l 0x4614782948d99c 0x230ad02362982a2bf366845c31cc38c1100a809 0x9b2cc0a8afcd98e9552e18e30ba0100846d01b 0x8c27b474aa9596108108613003786c135 0x2309ed2366745305457e6cd088e9476aa565b861442e85b008 0x23094857e8ec049a3 0x230a3c59846cce93857e6cd1d809 0x9b2cc270afcd9a111d202010b8638c7205d01b) (l 0x23085a14a4689c38d 0x46114a4e00dad5 0x23085a14a4689c009 0x4615986cc9c2bf010085088e90362e84b386 0x461598468d993857e8ec0419d 0x46114a468d993857e020d101b 0x23085a14a4689c1b1344af45da0b 0x8c21691e0a5) (l 0x46102a02508abe 0x1185c68214166742108c01e8ed54b86 0x230a3c148a140ab8d0100850599d 0x46147878c8d99c 0x2308a602a1108dabf366b4108809 0x230acc57e6cd54a111d20201085370c2e80dacb 0x230a3c148a140a844144b30f191b 0x2308a4272b308d1b304207c8b2a90fa14d5fa0b) (l 0x11842d23c 0x8c216852809 0x11842d0a5 0x11842d009 0x23085a 0x2308a5 0x1185c6a11 0x23091b))
(n (l 0x11851e38d 0x11851e2d5 0x230a11 0x461 0x388 0x293 0x275 0x384) (l 0x4788416bacf3fcdcc048cd3464e554015 0x5a420e3804b8d4163340a143 0x11e38e6e62940497171a6c8d1015 0x1691e21071cdcc528092e2e35059b2 0x4788416bacf3fcdcc5280933a68d5f015 0x8905e81b 0x1691e11b420e3852809 0x8416bb7322ea3c1a81b) (l 0x10838e6e6020d1a243c667ca181b 0x11e21071ce34d19e304250c0d137 0x34b8e010e3621ab533e084a181a12e24e14a27 0x19f0428986195c 0x23c420b5db980833a890f1143 0x478841c737314a021c69a3 0x4788416bacf6e6020cf14451eae05d0b60a82548a81b 0x47846d0838e010e34d11e32868915e137) (l 0x8f08da1071c020d128f33ab005d01a44a4e00c00f 0x23c236841c70a5010e34f1943 0x23c420b656bacf4407f9b980871aafccf1443c606c5d19d 0x1678a501c0309113815ce1cef81f 0x8f1082d95aeb3d101fe6e6021c6abf44e678f1143 0x8f08d86b71c021c6abf33c788a10ba 0x83c44d08b81b 0x153c42ec4ba8f) (l 0x478b6452abf884dfc5c1a3 0x23c420b5db98a5010b055eab922f0ad478ba16c1504a81b 0x23c7180845d137 0x8f1082d95ae7f9b98a5010e308bc2b22633547943 0x856a14ce0a7 0x11e2105aeb3cff3731484e404ba25d8578f1943 0x12bb0a4295 0x5a47846d0838e) (l 0x8f1c780918a674a40bc05c48100937 0x8f08dad571e29404b8d33ab58a40bc16c0b86d815 0x9290bb0d1b5b 0x1691e11b42029404b8d 0x8f1c7b8c 0x420085130c370ed68fe95c 0x6d50838f286b0010ad75b310dc3937 0x16ab8f127174aea0b) (l 0x50c220580c61444980e 0x420e3ca18215ae68e21b8736e24c0788c 0x20c5ac4541a8c2 0x11e11b420e3c0a99d042b5905937 0x420e3c1093612ab651d1ff 0x8da1071e020ce8215ac82c9b2d9 0xe3c5c0ba5964d9129b30c48dc0d2a8 0x6d71ad9c2a05826cb6227862098af030896) (l 0x1a5c68216ce4da27a370348cc8b806322a94be80f 0x36a841c7b8d14a020108b816cd9c5d2cb26c6dd12ad836713c6f9ff 0x830040215b06ccb78c2 0x38f14a02111b67174894d986246e7f80d139 0x8f08da1071e29404143 0x8f10838f14a020a12d7 0x14247008505445657170458ba 0x5a47846d080a5))
(n (l 0x11e11b420e3c5201508864c9c809 0x1b8a252662340701f 0xb48f08da10 0xb4845c7009 0x108ad5088520298bb 0xb48f08db8e 0x5a47846c04ad7 0x845c78093465200a8df) (l 0x478845c78093465200a0df 0x71eb48d1a310c60509b2d9 0x236845c780934652112815 0xb48f08d809 0x845c78083465201093636eb65190df 0x46dc78215b28d831a21 0x8db8f57c0851d8580c651061aa5 0x108b8f01068ca413636eb65190df) (l 0x82c318446e2160288bb 0x6f02146c33cae060 0x11e1af71eb50ce9490880856ca3626ad6867ad7 0x1611d8cf034b2ccf833 0x10678d98ba042af04a8c2 0x1691e11b 0x2940d93871e6711dad9 0x1691e009) (l 0x4696b844 0x1691e38e 0x1c7835346520ff01b 0x5a478b64109a3 0xb48f16c821 0x1691e2d9 0x8d38d4760743e9a3 0x8d1b3010e3dc6ad888a1ac1099d) (l 0x38d5b01101a8df186828c701b 0x71a07c8b19312e3642cabd 0xb48f0108df 0x8d38d5b11141a99c1bc185080ba 0xe356c44508807cc80de4202ed05096 0x469c6835320185088ba 0x1691e021 0x234055c7b8d88a6c51b90d0c62f45297f2708e4cd0df) (l 0x2d23c 0x47ae3802821 0xb4e38528ba 0xb4e3852844 0x2d38e 0x16810a38 0x11e8a514ce344b862 0x47a294c82bc1bc84512939) (l 0x23d14a0856b2393262e8d938d 0xb429410993 0xcc08ca25234b64bf38f 0x1a8f02c938 0x132abc40cdb80a98c 0x351e059 0x1a8f0c9b8e 0xb6e3c52ad7) (l 0x23c028e3c8d943 0x1a8f1c780e 0x2d858470e3dc5938 0x16c2c38f54a8840d0a4 0x351e238 0x6a3c 0x89c2c0420b6b615ead7 0x11e94208416d608a5))
(n (l 0x11e8583188802105b 0x1a631100420b4b0452975 0x11e9420b46d42b2d6270b015c2d5 0x47a160d919c3fc2900a993272af41a2c0 0x685823663110042 0xd1764955e9b5 0x698c176295c5b70 0xd0b046cc6043) (l 0xd0b046cc60bb 0x9a04257ae2d47370 0x28482c5d1926e21682a2a8 0x2906c8ce04244282d6a0ba57a294c938b 0x68908abd24c05422020 0x1a1608d98c 0x364b509b114 0x10899c24c0815e8bc) (l 0x20b338e2cc985a0402802a138 0x11e91b14a845c799d44a1680a9a3 0x16aa11 0x348d98d14ab542d0bd 0x3452ad50b4b580aa24 0x1a1608d8a5 0x47a1605205b32006830b8c 0x11e8a65ac2e85b2cb394084c8224) (l 0x11e858364634522d5 0xa601e10908b8f33a37d5f81a 0x47a6c8c680f4228e4461fd26c068e52c0 0x342c11b 0x1a161c5a11 0x342c210 0x6858 0x691a) (l 0x6809 0x3499883 0xd 0x19 0x10e 0x168 0x1d6 0x1b) (l 0xf 0xcc1b918c23264d1e45e 0x38d2e616c992a808310d02225 0x2bf23415e21999 0x38d528aa512815420cc0523e616a8ed5fb2a3fc640db885 0x8941e3302fc4696cad6 0x71aa5041a25078841980a4320b004200440c5f93f11a 0x2a96602913811b) (l 0x1c685b264aa512815 0x2daa90122908db30 0x1c685b264aa5128a4 0x71a16d5480914a1314711b 0x5705cc2d932 0x2668ecdb841 0x266b5512841 0x71a16c04975446cc02cac1) (l 0x5288956c9b6 0xe342d9330125d417225 0x43f0122ec4aa8f 0x266024db843 0xae0b985b 0x71a8f40a137 0xae02d009 0x5200406117682d08b71))
(n (l 0xb4020db84c32625c8d044 0xa40080c22edb8a11 0x8f5c78085806dca1210 0x15c05a 0x2b8 0x2be 0x16c04b8d 0x23c) (l 0x226 0x23a 0x149 0x10b05c605b 0x2bd0b41049b133 0xc80ba 0x202d14227218c2f858 0x10b05c62d4) (l 0x8 0x15 0x7d 0x38d 0x2c0 0xba 0x143 0x94) (l 0x5a 0x295 0x28f 0x42 0xb4 0x329 0xa4 0x1b6) (l 0x38e 0 0 0 0 0 0 0) z z z)
z)
open T8 in private def multiLits : T8 := n ml0 ml1 ml2 ml3 z z z z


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
    else let (x, br) := br.read t 13; (1536 + x, br)

private def readDelta (t : T8) (br : BR) : Nat × BR :=
  let (d0, br) := br.read t 1
  if d0 == 0 then br.read t 6
  else
    let (d1, br) := br.read t 1
    if d1 == 0 then let (x, br) := br.read t 10; (64 + x, br)
    else let (x, br) := br.read t 12; (1088 + x, br)

private def readPktIdx (t : T8) (br : BR) : Nat × BR :=
  let (p0, br) := br.read t 1
  if p0 == 0 then br.read t 6
  else
    let (p1, br) := br.read t 1
    if p1 == 0 then let (x, br) := br.read t 7; (64 + x, br)
    else let (x, br) := br.read t 10; (192 + x, br)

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
(n (l 0x24b824982478245824382418c7d84fb09f6136c26d84db16b6636cc5d989b30f62cec58d8b1b15f62becc2d983b30362b6cbfd8abb097612ec25d97db0936126c24d97bb2f365decbad973b2e365bec23d847b08f6116c22d845b15362a6c53d8a7b2db65aec21d843b08765a6c52d8a5b2cf628ec20d841b0836596cb1d961b 0x2cb82c982c782c582c382c182bf82bd82bb82b982b782b582b382b182af82ad82ab82a982a782a582a382a1829f829d829b82998297829582938291828f828d828b82898287828582838281827f827d827b82798277827582738271826f826d826b82698267826582638261825f825d825b82598257825582538251824f824d8 0x98347834583438341833f833d833b83398337833583338331832f832d832b83298327832583238321831f831d831b83198317831583138311830f830d830b8309830783058303830182ff82fd82fb82f982f782f582f382f18c8d8042ef82ed82eb82e982e782e582e382e182df82dd82db82d982d782d582d382d182cf82cd8 0x83bd83bb83b983b783b583b383b183af83ad83ab83a983a783a583a383a1839f85450e760b1439b83050e660bd439783950e560e143938391838f838d838b83898387838583838381837f837d837b83798377837583738371836f836d836b83698367836583638361835f835d835b83598357835583538351834f834d834b834 0x610ee10e610de10d610ce10c610be10b610ae10a6109e1096108e1086107e1076106e1066105e1056104e1046103e1036102e1026101e1016100e10060ffe0ff60fee0fe60fde0fd60fce0fc60fbe0fb60fae0fa60f9e0f960f8e0f860f7e0f760f6e0f660f5e0f560f4e0f460f3e0f3611143cb83c983c783c583c383c183bf 0x73096f096b09670963095f095b09570953094f3e44a584a384a1849f849d9a224dc24cc24bc24ac249c248c247c246c245c891226121e1216120e120611fe11f611ee11e611de11d611ce11c611be11b611ae11a6119e1196118e1186117e1176116e1166115e1156114e1146113e1136112e1126111e1116110e110610fe10f 0xb6089452b85298527852585238521851f851d851b819514660614517851585138511850f850d850b85098105141e03d45058503850184ff84fd84fb84f984f784f584f384f184ef84ed84eb84e984e784e5be2271c270de1137e1376136e1366135e1356134e1346133e1336c889970993098f098b09870983097f097b097709 0x8f858d858b85898587858585838581857f857d857b8579848515de11d4575846515ce1154571856f856d842515ae1054569856783f51596158e15860f1455f83b515760e9455b83951566155e1556154e1546153e0cd454d8325152e1526151e0bd454582e5150e0b54541853f853d853b85398537853585338531852f823514) (l 0x78e51945e19465177e51545dd9445176e51145d99435175e50945d59425174e50545d193d5173e4f145cd93b5172e4e945c993a5171e4e545c59385170e4e145c1937516fe4d945bd936516ee4d545b9934516de4c545b5931516ce4c545b185af85ad85ab85a985a785a585a385a1859f859d859b8599859785958593859185 0x53215f201419050a864af532149bf319cae53654ac5d2967c3490b8e79afe5e92958508a62ab42ac0a4b2c2a9ae09035549e534530c000b1201d493557d5f0760000a996aa7a0609860786058603860185ff85fd85fb85f9950517de53d45f594e517ce53545f194c517be52d45ed94a517ae52945e99495179e52145e594751 0x52995825087c580c1f76817764ea9cead801a4c405676486519aa0159d50859917cba917367c1475d39232a072948ab2a0490c24ed74d4b32936b3185d57c4e0522e9889955ad4641a8b4b4b1242545ad92ea0ca198b2200c2c83204060d86e15c58b34d2c68b959280101202521545961540505bd972a4fa9ec040305cc30af 0x4b63515f9ad447089a84fb551c72098c4c158cb86ae6aac8a54a800170e511a436ac414ea6b206d2f0b612c031c2190d0b20b8530f95a1210b26000004031a8214bbd0962a5ca48a944a85a8260aa8daa3728e0ab6ab182194925185644b3854d54309c581260100097921a43d0e95ed90c0c5562843012040e308da7a143ca4 0xa218b625ad168ac701d46c201ffb3d51222b0da2d14f40c436a698e2d683c5ecee830fc643993b2ddcb2058e220da5ecc61d8c3049a926385a287800d0d500fe1d5f1a1cadda801fdc16a430dcb5630cc02aaaea30bc7efbe7fd65faaf6ab5ba35bc4ab168e294aa5998cef1ae61512f56cb5a53c6af5ac29f79c388961ae81c 0x449c131ac210801e8d356486aad0b446aea4e3e8ef8497b85e060b0da50f0340440bc51552c520145c5d085faad29e352954c6f12910218ae18a6d5d49c7d1df0627b565a00a350e1fd6952a50a2aecb972954680881782e2eaa933075078f0038287d0a74050c049df1ca2745301c0222701896ef0311d0f26eb5b150c731a9 0x62821224abd6bae259d402078365000049adad6928abaca05840a8540702222157c0223cea8d21d5440b45008c6a7b03c0850e5170010f40251155b5164bde21e48d0229c07141968f32d336eb5ed5805177c2318d4444a03694df5a0e8ac7c20eaba2800e2205b5939dc34416deb16e16b4a78d519f2cd315c0ca5546b719f4 0x19f5c4098783eb5b94da70ab6fe2853b18ce577cbb51d10bca4b065c5ed8c632a8afc070051b38d6566463404443892653215d655b545154d946654bd522c824b0f2cb255cd56e5afa89502c8706d264044000dca49502603a1a824b168317c1204e4a48910980e911a0c061ebc862da204250735112538fb35d4392058412e2) (l 0x6424001e0e0b402c18d614bd355d854509904a430b1301d0c384b031e25513a0581020906d27d999cb03508b28443001fe39805a7aa9f2942a398705a016112bb9d243803e81e5b021691121280e0380a430086265df0240e684e001eea2ad2af9aafaab7ab8ce39a138120629d28481686dabe887fa558e4221c51af3ad7d53 0x62e687640caa785381201c0040c1b8863d88a54e9402d3d54f94a158781805396889994a7d7461725b2a18ee5c55904e946398ae5d9102c369685c54a5868c7d8180129d2ae0b634572ec4816456b42c21515208c5294e0480716300cfbf0060734f94a15e0d0312a89d02c08104294e0eaa8a44e9502de8b402c1409aa8c6f0 0xa5228e047543c5f0801be918a10d3d51c1e13684112d10732a868ea804d6371e320ca9aae894f504d256e4405794137bd428da67996166d055d9d1aca48d47e916a8b14608020c7f767a30b2e2f4c82a8eec629b4e4d6b4f8a8a15ed22cb2f129e5844b5560157f58b91b08d60d47e9d9c5aa2c4013ba17aac72966aa2aecc81 0x19c4a092365e20dd4c62eda86458dd45a0643956562d5845db1005b3795945d5240bb5a54d63340b63d5b151e1152ab5a804c01b521dd2c494158d51cea9f02e003b2cd5e354ed622c6e0d4b1825614dd45936947962aa96cac6ab00b7f141524b55d634519a12873280447919232b0b76656c52435b667328a5ce25aaa02a82 0x90634736e463001d854e69997b1c9288a39aa86a2f2a05b2cadc2b14ac4aaa7e5daa96ad9ae6796098e5ec52f14bf53e8aa0df4324ca918c5cc8c2b11183399509540b6dd4b970f17b3c812c3cb86b64159552f95380e2bc64b88e1190a622807e33554d3558b3c5502d8f52f55b65ecd24565d4647a3747f2b24b660fd5260c 0xe56e08e142b0e33810ca302410804398692cf9b6adbd494321422327c7e342205b22adc2a92e79e85b7735d4d555dd0dc08d3074d6baaa8ca037e9035d6ca0dc08d0652758cf4229dad2b8aad2a05b70a37784600ef3ae1ad9656295895593ec35d90e58dc35d4f95188a65667c7d82b0234040e14719c0864d864b8432b052c 0xa29fc1836bc2891516e61925008cb36e6b020bab9156d7705673422ea805921ccceb51946e7a383ca419465782451ba8f11c6a9c0715e325c4708ca5bd8111354146e4a3c42fefe33cd68386b645420758b048c4a71ad0c76a3a51ca40b65958a56855b8562542af38ce2432ac210214707951d2db1005b194e0816e28e659c8 0x61d9fc8f50b59ca95444c4c55977a48696015cbdd5694dd10c0443e0304d48c1e5966b164507ac72d7658209f540bcf8c1aa0a62a990ac92b82ad5284aa666c2543da15005660af9431d425413054182a34a944a63297eab963da1808007c462a9c887b40562e2f942f9572c32a006019ead12d459655e517ca130e443d2a40c) (l 0x94d4d8c5b18b669edad534b6d629a3bccb6a973acd25ceb3454d0db64a2fedb150a3667299fb7194cedb8aa816e229cc1603e29e0ba723e47321cb48a722b68a9407c4622ae44e8111a850ad73e192ad02b26a87a8fa9d0148a2a0254412f9843d4cdd8cc33a0108cbf3f81c8190f0b822ac0ad187d3032ec01ec60d8cb76ec8 0x3876e129c1b70146adb7ea34ed025177680afe5a00b0d67fac359fcb0d67ea863b3f1431d9f6a18ecfa53cb3e54f2cf853cb3dd468d803b37f66f6cddd9b9b6f94dbdb5aa33edab519b6336c30d8cbb1976dd674ab759d0add673a9b5b3676dba9b1b6d94d7db6aa326db4518f6cf29adb67142fd85fb0bb66aed62cdb558b36 0xd60e583960d583160b582960a58255f857d95f557d15f357c95f157c15ef57f15fc57f15fb57ad5ea57d95f657d95f557955e457cd5e257d95f5577d5de57c95f157c15ea57655f257c55f057a95ee57a15f757d95f557d15e3579d4e7dbb2a36edd751b76eba9cdb75d4e5dbaca366dd653936eaa9c7b7514e2dba8a35edd35 0x96851a5e59d63c4b328d2b2cab1f2591469396351a4658974a4b0aeb296051a3e57d468d95e51a2e575468995c51a1e56d468595a51a0e56561d4ac28d032aea33fcab28cfb2aaa33dcaa28cf32a6a33bca928ceb2a2a339ca828ce329ea337ca72c3694d519b6531466b94b519a652946679495199652146639475841610583 0x8bb4a62d46c198a51afe62546bd9885d2530ea35dcc328d7330aa35bcc228d6b306a359cc128d63302a357cc028d5b2fea355cbf2e9897d51aa65f146a797b51a965e94254bcac5a9785cf8bbaeb497658e52eab1625d146a39735d392e4a350cb8ac6097051a7e5bd61e4b72eee96d51a765b16384b5a8d372d4a34ccb4a8f8 0xd46f59ae51bce6b546f19ac51bbe6ad46ed9aa51bae6a546e99a851b9e69d46e59a651b8e69561c4d228dc3346a36fcd12e9a9a151b7668146db99f558933cba8267546d999c51b5e66d46d599a51b4e66546d199851b3e65d6085659608565546cd99451b2e64d4d24c92eb699151b2664146c798f51b166396184c6a8d8731 0x8c36cacfac86b32846797752a0582774acfcb4f2b8eb54ad80ab23ad5e63a893e67ab88b7a2b9eb2507451c8e71547219c451c7e70d471d9c251c6e70547199c051c5e6fd47159be51c4e6f547119bc51c3e6ed470d9ba51c2e6e547099b851c1e6dd47059b651c0e6d547019b451bfe6cd46fd9b251bee6c546f99b051bde6b 0x316282d4a71a30d4d64bda1caed30394da56fe0740067d16c58f52a80cb6393d182b076cae00a007984a1e0725af62e0117d3a4829fc4809835e96f08c45d3075231549a2ac31956a56c8c1bdea74a8494b975510003c2e09cc541cc64874ec04d83c8fd0fca2851bb7802b86a7423a361539cea941cab0433cb1a2c4c650ff0) (l 0xb4cad3cb54a800f9f2c050abd033cba455c7546fdc352ce4f51016ea52ed413d29baa1f16e88607948394265490d2d00280247c143b4a652980b99715692a815f943055003d6b151381c0b21a401212de5366ae92980abd7000207180922807b01362a07c412a65fc254130540e5b442f0016a53ab749bd6a60a8dfb059eb558 0x1143ce18aa7f2a253dd5badc255506402252ca94a84e8be560d472d7658219e5229418f5c60ac1e00a75ee995aa55027b657775791d25bd9062994ad1ac8aa2a0254702c869d251cbe5eb8314ca568d4f35f104cb40301245c0d97746b801150143d6a5faae58c04003e20afce7472a80d3a33ca892c4c7f8460aa17ab12ae00 0x56d95ce3959d2873399636486089bdeb0003c2e0398c914c03c6796263fc2a84023ad1901b84b2001cc5c8da24a5a997005a7956bfac162551cb60162c60884948a494b4da8e636ec95618ca7f0541e6d1a878395608849576114078cf2a24b1319415471bd83b01400f1c371428ddb2f9594154088e12c00affaae81fd5201d 0x4f22a0508017c471a46e92858e1c13a67c3b51d8a2f57d039fc2b073d802050873b8e6564a17f9c6b71d0577d473981218cb25323177c6e178b001b26f4970324160bcae0c1b8f7a92c031db27a044def51cde1cd65c1000c679112988a142a75c9802d78b532d36b4b2b8eb4f2d80a003d87262ceea5b0f953dd63258d1633 0x5a6d491f7b158058a19198aa3a3d996632852b7d5556a037b43a2c3a07439ec51d068a07f0c5583d7042e0550e0aef89c05c01491709d0705306926eba6d696574ba6569e571d6c05aa542cf60dee5d391f239918aab81544007055c05831750300b2e0e05c8da331941b48037b4be26eba65491fed8fa15d51c145ea76a3b10 0xe0602b8cf8ca888ed12ac4a3f06c07ea1ea8e9b13ff59aae43d10028e5b1bf76e2e06b76ada8a38ec64722558656e547638ebe917e50b821a920aa1844021b05794f751b06c05c4a6ae195467d4387e498054874b8e3120010201421d265d95981cb60161252292328087721f55243f9160e334bdf55ceb3ead22a28bc88abc 0x58a1e702747f21351bd47a57c974e04ca3a7cb9043501bcc95a995e6580d4a257156c4580a96a870719da3558d47e0d8b2544050f9633822ddcb6aa914ac3ab74a3b1c85f48bfa85c111491550c32017c574e04aa642ae070d4381cc8c053911d9b309572cc451811bab8de800b357b95544006d96c424ea3008c386b622bf5 0xbf26a1635501766d0602caa472b28e0cb8f5af0301693081c3248bc7ab79afa42595438cb71bd98428a211491eae1ab18ac2285c1255bf51d8417356335ecc7557480928ea339ca81bc66bd98a81b0d42b48a452a0436880ab0cae4a924a17045510d47052d14c353910f6be37155b755cbb109428c08e148c0fea900e4a3a1f) (l 0xa460759bd4045db51dd5406a5b287d562a350a40a1f8097ad42cf1fd4c051eb0afcb971dd5d2028bc0a76d71750887ebbf26a1405d8c001944a5750810cada858d9780555a824a7b28eeba963abdbfa1d568eb0f556afd28afaa65dfaaf12c56ee96fa2bd6b682828d51468a998ea7070b1aab06a7faa4c1b11a2f66eda874b 0xaa1704a5729ea01446cb1a2f26edad101dd5400ebf3ac1d76550fe235500fc077b4143add2c00759558351b0802f0482253eb522d8aa1c18955ed3f86d9441f756c923af59a602b465a99ca40a3956085c01e154400098cb08e51b02a1ac569d5a8524150253cb51ad88a82ab14b86a8b0a46075ba883b6a018d5693050fa28b 0x42659202b18aac08044d25e067b6c1c12b6940aff3188a8004c55ab53bd1b02457521141b08328ecb13de812885b1eb72ab940493888f0c561d42e098aac24950ea99eab82484ac00845588ae4d01e32c8fd70b54c149054a83d3d81aca13de90ec7438a041580ec3314a0023e53bd1b05995a851b045102200b522a0cac22b1 0x4a783b20a19f318a2b5ca81134542d5c5f4cd5562fc9905c20952225e0d5a0a5cb8ed3270ac7a92aae33dc0b742928a6c1925651c8a024961daa2e022212716f9550dc9574958a5271118a70f57154763a6a170e227a8ecf5e41e909b601e531caca20c50aba9d6a85af96d3574549a5ab957d52524a8ac21f58794f36314032 0xdd2322ac92aa80006c16d500c00a3916e1e40a02476bbda6b5da8b6aa93cb88aa86e5ab28ae3a8ec7555d457283963142e2045153b958a55507d1065a8b1b0c5a8a86c95ae540885ab20a01ed81e2f62b402110aa0ca9969306c254c203d02c5e403c442a040dc35cacb12a0f4c21ec0e94b82215020ac384486be104a958ac4 0x4b077385451d763b8c03ba0432b1dbe00029a383ca3c1364a3a6c76d84d765145c31aa46073dd9cb67ae58a1908966b20ad30ab2475e05328ac9aaf09d23f80cc48b30010166aaa2fd52616133314e35bd4d8328ea60031fa825cd5271ca05c4d54362d59657254763aeaeb2b1ca1712229a9259357d16a75ac541e48aa4d012 0x628e3b6a5229662a26557694a354e57795c323b1434a61841b80edb0f03bfc3bec583a24120d81dee3bb69963bcdc2a2091e29695a58b52ba815560420432b8f968e366a3a6d95517046075d8e7b1dde29decf5b4172d5761597575d53a7a428558f50b82a280db50d2a6101e8162f201e00844aab42d2c370ea0eddc02a3bac 0x871196aa0900e70d36a0ab32a2e19252795c57771718566d5db54e8e52ca5801e90a5550cb85177c0210496d5a58ea1145165502195b6eab52885004e21235b24a2c19151500943d50e51b0ddab009b354f5596498bc3a5fd2a574527559471f8b993cb652ad5eee2b36a9d343801e90a5550ddb5115c02c9a85c16162655aaa) (l 0x98593151ac2d4db2e145ade4540109c44601fae4239568ff31ed1bb5c7541250c4f54ef46c17452757864b52868432214c501271091ad925160c8a8a804a1ea8728d82794b55653db756f5502228b25a165412d0236ea091b0c8aadaaba2ad4b874010cb5b114e949e2b2c27558a5802190d0236907819a3219111b836ea88f9 0xa78a4fd4d80f170d80c8b06051e4a041608ab6e141e0fc5cd6b790b44c3c3d4b8228f5920a9d38a459cd2a2eb940be90a7550eca51e265abe09504844523140bbaae82ba8ac92b2aacea8ec0b8ef28b4ac94f9478780afd0712b62d9613ca1e24c4d90fb5268c021e166cd596498a41a3bf78524c55fd434219600ec5e807839 0x44f201e0b00f1b1e28f0dadeb4b1d422ca2daa0432b6e5604488b26af41272a86b830026c218364b4964ad135c078a4fd4d81e686c064583028f25020b0455b70a0f0d805c86c4084454b02b4160c9aafca4e593554351eb24153a2d7f217e1e50b822f1487e2e659cd2a22b9b00b90d881088a9605682c19355f949cb26aa86 0xaa6d6330830f17b0c32b145f53516125a7046aea6b1bf8b00abc6af12ce4ae8aa80180ca1425388b8160cb28c51354cbed94d0d87b0b65706007b60f428b4a879d6b9803bec52a0b954a09d32b88abc2af02ce0ad028cc1757d80448c4a0a3d1825841705a58f6ac96826545d45c50b11be878f8e24dd280bb67959651982dac 0x8ba9c10ab578676428c61b57a54139e56a252cd71a51994cf558cb28efc06af52a42ba124f4c1a121ee02f5272d2181121547d6895a21687502129281de0405c33ea8fa9088ae00be32a8509f44a2a011e4e2d9ea02207022811a8c8a6cabceab72e05afd65853b50f2303c020303d40aaa0408a3e05015d287000a18a090c94 0xe2e901e6694d7dc1e2a7e1a757ca44a33a8b8a13a84aa011a14de304bc838aa0405833ea570b6502a1128850881094d4b671687043cbc241f401ce3cacf9cf16d3969644402b8265957c885c950c9e6e4abe45a515011a84c8afc52e2fb88a6f1941185add6e0787115704b4b602b4cad3a9b8aae0661062ef9673aaae66da92 0x6b54a8d8b0facfebaa09613c5104df972b902e2ca70aa266a59cd402ce45579b56ec243acc0c7895f053d10f3b0b41e360104ceea49846a459e941a0660a5f7911ae78b8fae24b5428d6b3f2ea89a5672500b818af1e152783cdc1204e3088304140c30704f0304c22090142535a287fa848c3199cb0351292a843f96064f0ae 0xb5e412e482804840d5865632245a603d2d29a9496e5a8c9056fc442a0cbf1e8931e8e4f80d2845a6d78e5296b72cf0ac92cf6b31847de034a114423d0c3cfdc6a5b96180681427b55b961e0a6c80c2d42094ff18383d530aa845091c629450344f93c2b24b3da8a728282d7330917e0197bf02d00e007e17bd6ca01880f7ae2) (l 0x4855f01da0602d14607a9b4672683a4aab924c3209061ca880cf9513d290ab915630803a8dc971c9f15f7865382e87561d50cbb56ec2432ffcbb5c614733996d4105ef5d70ab5be2ab55a8dcb10ad02a63f9ec9ae024960787f955e40c9d566c55e83d3daa144005bc8a5fabe4a999501d3e36151ea93c04894511014e504072 0xc0cd0de168629328a7ba0e8cd0300f5740c9d952b5717c5a7181cb247549e1ee99a0349f571007484b0c12ba1381207552b26698c2913f50a8340ccfaac4a719c1c502b9fac4ca18ac556ab51b940cfc385a01a4fab4eabe2a29790a8807bc6250380e8010c51000c16b1b2e5444caf8acfaac42068432011caae5145281c00 0x46c33deac0a043a3e51f0a7a500bec04864896284520740080f5f3ec50926188090039c0a3e4619432516142340aae63aa830ab00c058a164360b2fd4c4531bee30cbe80f101ad458e6a3980fb04eae57dd5f6530c25d3860d0aa210556ce25ca0a2d9c62d248a10257d4135b38962a46ba10fc0f5b1686514715330af03a374 0xa356356245e81a20f06f3dc060008668980206356241907ca0a07c276b0c91d0a07ff308f3ac07b19638cc5cf0d76cd2b10a14a868a1110d06ab98eea0d2ac03f01a2810819cba258046c33dd38b8cc678a95a2c1660a827582bf2a373e86a22b824c251d54e2fc2d0ea311ce439616b0281b7a6310c83f0192810819cba2580 0x85d5633bd5d3452925fc5d19412112018a0f94c723e129c22511093e02467167e50ad4522118d0aab98f2a0e2ac08816930083ba9d8a8104eb25cad62f58595633b95c344a905fb5311412054b4c29f487b587b387859896594503125b05e9b10f122a30d47651e77172bf4a39c87a1c5ead97e568851c8200a543347e0024c0 0x8f8bf12ca34aba41375a7d69d51ed43553baa7c6f07d26914f3a6945404c96d3789694eeb4f2a6cae2fd2aa5b39c41c0224dcab5fd65d27cda1282d34358c969c51e97438cd4fb40e0c757f55fe5a3d41f4ed0f1dfc0369cd2351062b205ad947955d5df47328a0642a7e15e0baa782800bc804c551e1582cc451cc13acd72c5 0xcb51f957209d72b992c02b19ad20a79809632ed0281b497573c8305922d74a3eaae8e3dbd11aa754da7159e68cbe4aa09a1961c525865298619c00b47a8275c2e62b00ad2ea5b0ed41c0224e0ade33309129ad38a2a0264b88f3f912ba1381234d52dbe795330015adf9d533ae64127da58d8307079ac00a6b2c66ffad3ca64a 0x49c97d498028f918f4ed6140b65aca214ce41ca063f3e86416c070382a216d40700c04164f2a051bbcf658754963e80f09625e5392b389881aa4f87d268d53a54e16a25a85442dd04e074a2959a1981ee61805a0314962c5c190fa0fc5352e4ab5dae9eba62801f43a9860e09e540a291ce871ba9056b7cfd4f358d9430f1cc))
(n (l 0x70b6380a11274500f7c0ce355031ccd594b2413aed73458116a252014da58ce035a495121303c515079bbaae17895de50bd6904f8d4acd8a3aaa76ac9a8d481537950a8fea827998a09d74b99ac68b01ac67012d22a8158e4201ef817ad209f1a859ad4de6b48182e7f7c0e0ce16bf04d40b19b2088016cb59d02a2166040100 0x2e904ebf5ce1608581d696554d4ca422905845ad508d27eb0e2a756e81d19a1981805a0d45170641f0a0958c3221a854540c07915e053395047e09b6b1028b8f3628c40070e0018ce62d104ebc5cd56055811693548d46a40a84ca814543bca79d36a5b0ed41127455aff9d4f1abbeb35aee4fb4b1864520e0f7570cdaa3ddc5 0xe424d0a96c4ed4284e22b95da7472adaa1c27859dd56bfef8180961fa898164a5b38b54728900a13e5f42dc0f10a29758cc8e5438008a4f009fb30571c459e1662842964a6d61335320ea45550b803c0a8651130f37895e7578d4de164a796fc421ead72b8aaa0290ab2c2aa14b420fe68ae88a4f1635adc522e7c259f2b4e29 0xace8a095115425ab16ab52d0302880eeb3a2a46a112300f3a14f32bcea500831489c3307179969157d01e07bdb595027cd55a704941de126193c58cff55adf4307120a86463552910a7ea82761ae78b05ac80b4d2b260c5b48b83d899a7c0d5360a7d2a4c2606ea2a0f304c28a50003cb278979f43a1dae1453d808191414392 0xd8a0acc087c5a5e53f28f872456b75f947c187adb2ee1e0830480100914a8f7f49c58cc05d2d7315b1d48a53fd63209d8ab9f2c84b4e2b660e5bc824d750c8d4580fd03f59f554553387e3121ea9aca44a9fcb4e013b1173d500875d2720ad36ad18356e311e6d738a745161440f600ff51a9065b1f40440e1822cf8b170023c 0x8ddea41e450778754da5235413b215e3a0ac22a2108806880c0230fd07b51f54121070e2806a37a84c150b006a3f472839ae0eaa429f8a7038a918a09d8eba02973e01ac3cac563e3c3dad7ebd125c1566f00c56ab1cf0a00192481aa02b8994d3cae98414d2193654120139387568819c7281c30759fd470522d7e0310ac822 0x7341969c0656af379413b3161459196a3588c2abb120886a2a629f814544f52415f20c80283a28668980208d90cc3d80962128668980208d90cc3d820ab64ae3ae845503e5c4ffea63e4c5da97ab89e8d12ca71082d3ebadaf673120f22227b469b55cc8f504b0c94d452694d11152ed7535502a19444c3cd600d47e9a6ad389 0xf5b7494ce50ca01148e49209d48b66ac66b34e3726fac2cba32924b59f20b1b04893544e30528b0086caa6aba4b4f0ae3600092c0a1ab0f9443a3e13ec0c91e7bac80ce095b81e0229f05056d95cb5081530ba10e250cbf2af1a7d49350d94c6f24569c032efd1f05098272e06e2b8353378b1aa82582a0f3580350365651131) (l 0x15aad738511161d5188fab2701f4e0d919aa3a2875c54b21ac4ca3ea8b1012585a1148e5c5839aa1aa040480fa30677c281ce2d2d7ab501ea55d94fd51f293064cca588d7a4460a8cc3014981001f3e6415495a715f2360121660ae024a0416397d498088783d80818f43e6c1419052d8a4ad38b18a92c9796a6a2328b8e28a8 0x2b7daba4b1daa20a073fd033d406776550458715dc5719c8a46728651f7ef9800b8fbb1a0275422f1cb4ab7229519863a8866143edc4c19314b92a4ea8fb357598ea330980f7b201137866c1a7c8240195a88041b051616bb5e6b527c72dc5833d5105b303ebc3965706e132a832a08b0e2ae6a3796619a8ce6538d6aa527944 0x88fd70fd3582a3e6ce45c114f2f4e9b02fc6200d21756c050fd5941a05f0090864c6a485a902c00282194513ac52b7da92ca7a28850eb0512228fcf1600b96b805945806e851fe4c7e5b05503bddc2658fc7343fd3227547a52b13120690b002009e4f0551e845a5f54d6bae05862ce95456a4eab2686551498eb0407e1a8445 0xd5964bd7ab0fe4441be0fdf550a76a936e3f6c12bb3ca1d4024710657cb3228c1af20a06db7e8373f509dac28575940a09f1014ec4e008a1129a75955d42ac00a20fbb80c63f62a6745be2b50a8005f8432d86a2129a02cd1173a549c528d4b95ab54445ab973b511d620525811188a50ef539d492caa5410f2c60fa92228c81 0x7322684073624acb33a1fde1adcd3aa94025aaa943c56a353d77d1da2ba72f45d80a07fd75944a472c5594d2025c6004107ddfd8a98f9a9dea4f294aa310e95447c1275ad5ea232d60b9ea892b1129663b510cccb620948f15755542c76a3fadd5ab0bd79f407f387f1a3b5aa16995999754ba9532a92b3d36df3601c0a1f58e 0x4b5201acb24b838cef50df72faf46762f5cbad44012e0241556c35c5010acd687f99624c8480ec1c03a8bd620eb3b14a6512563e5761321d359ad0758049d5a3d7e63288027229584b47afcc27546f56510040cc6e78ce6a42c02e1e895d402292abf1b75b1547251114d047ab34aaa97141948857e02c4b21b1092e3d54f1d5 0x8a09058538cce00597536a0914a851ff61fee9b1596ac4a0bdfac5f1964583c8a122cd8802090df730af460b7a20a8fa805f31a218be19441e2f60243db7520427a02250a9eaa027864f15d2d6e152916b65d0d44f544c82a4b227588121ad66a298a14a31aa99c0dd0e4a70a339b1c94a11a9cc1588fa854e3fa9b0acba24bc 0xe2992562d5ae54b2812bd4525af174951554fb53dd62e52a94f555ca0c33819aa5549810034c29823b8a5728a2a051f211aa7fa238320ea07800bd0a2c0f6134b4a28257c470a792843e01847e81eaa542aa645538c58a198ad6b7524d26a013d8be0f157994121ec2614ce0b4a08292501dcc2fe8466b6163ffc2cbc68a999a) (l 0x841021594021920492c2b961551614b050004d29feb4ca8b8e1c20cfc80e8b6baae629afa67dac64a07f9f0ad92d94336028a0a09d295c1576154204698b4fb19a5231050eb96aceb541400047ad98bf33af56d19e304700eeaf2719d2ab352c314581ec2716965009b0a99ca6f90ff447352c641d40f11d28bae0991d62001e 0x54b15503c760acc016e0128128b6b5faae720a878b600924e51b140f788b59073a844b351594875b697d32e54627dabc63553f96c3514d58b5f17115db520169b947ca1ca3715c35200e76974b50d763f6e595ac1014cc20418922e200adc76080a0d2a002d750104d29f6b192807e2400826059043ad5926a8503e53ecb014f 0xf3d49753504c321c2008198c2a462944a3e2dbeb0eaa00b1d2a06a21c614480104c0b21034de1995f71f84a6a4b02282a864b64214420192429b21d85420ab2d8aa403d1aa16564e4a0ad78aebad86a6325a4a0a010b25751b8a53961acd2a2cae286392049b251654b152dbc60700b8ca812c50d929b894e282b27267d6c377 0x8bac3eb8f289002046a1f546a2eca1a2a889f17662e83c54404de8b804741a08b1d50cc38d804931faa10a2400811a87c57e9b304017008d0450cae38a19c30a1501647aa8328e5760f0a4225a8eeabbca8515d5f21418a4ff54015b35ccbb58f15055189ac1a8fd09f526d63b541140002655500972a11fcc58570945c57656 0x524cc790a901f404669044fc87aa95aa4e28ffb468406dd92202e3f90128050e16225a48110f55401440d2c91fab162adf95228b80400c2a0e25b0472d457e790aa54a772c20bea11a2d87e5440340a58a966b212a16a61050ada868b102901343e99f5469611015b78ac21f5f8318762a238100a0b0000ebba880b195f555c1 0x80189542ff07e89c10282c0a401d57e06b21e51cb66d20cabdafe6e1b902b2e0d1542ad76700a15ba72a19ac556558d963a51cc42598a462394ad508210a61af669c238aa1d2204e2046849cb2e82b57eb42191560594a000824d7c0a92c931d9ad3fb20324ef25f55ed4625958f32b76aa20302baa198b8f222a1aa714cd722 0x6d080958fe2aa7ebb256024a0508e46a15fa74a212cc81d852311c9052c5c89481b8819b1f5019f3a5ce14336f15665ac945cfce554420a88178020064554394f2510992e880940a872b11ad503587b28fca45293eabda8800ed3f6a0104f68ac25bc560b1a90693a3948054c80446a54232f01d50712d88ab7e55fa57ed6320 0xa2043d0ce207882397cb592aaaa015b910246504d7e5b596ff5ddd5334d978c524dd0a8ef901bd9d165ad3e7d2ba7722dcaa6104d5ca61e76aa4fbfcb63aa45895e882bd2ab02a26475b454d60c7232a1ea495514c453df6a5a9043178bb2081f93775f15555579422448aa5ae844e8b028c6a0e25b1f9aa6b5829ac5f14bc56) (l 0xced1e0a0058c1ad92a91716a904b1d4f6bab8de38002016df80187596245b51402ed858ed4f8d8a7b82e0ea89292c7ad56254cc92a292724e705239c0b769c2c56b6b2c72a073b542d0442aeb5f2ce295458c9595a3c1482808238ea73195545bf166aa58b09402e3951c1e11d150894b6870784da1044b4449ce115b8f9ed44 0x3ef67539f5bcb553b5033cb2ee9574d5c57787d733a84442f72acaa4b1195931563952a24628aaafea09db4b81aef6a6c2bad43264aa0eadf55cd718baac240385695595b014884cc0f545e9c379454e8b0e58789ead9ea962c450f176ea7341aa209e1488431756ce62588b4f1002e2cb91a800e832ed9008207624b9108707 0x2728286442d99454b27a0c755596930513ba956a812850a8223014264ba202516a851ef5671dca5b56dc58fd6da592d4d420683d404ee7556c2c7ca017615d95708fc126f2313acade2ed514996a1cedf8306bdc2881078b5d48f0501358259d4c1aadc92d526720a60f123c14161763adfc3516d2db6a6d7e6647a4cc82dc98 0x55614455a4c144f2a713cd7eb16a857f18a8445b119aa845c047042c12a8a2807305593e339455735108a464d859e6194951b57088ca1104d50520018c14a2990790bad067a0c85a4d5750513c2c60a4822e0562cd040d482f882d882ba30518f67792d74a0908d50778007944d05429198e58a4e4fbb9588510197aa34a9c28 0x773596147652587f38009e14ee8703cab71a98c9cd658588b001c0248a6790040ccbf5bf16f32655255485736536d51f54794230228a622240086b4aa8091d16560040cc8a4018094a41aea31294ca1f240d3f09d93bea002e0176a3ba9aca213684146088dac00bd96026f785c354d25ecb0136418ca1bc556a3e6afa2dc56d 0x9b4a063ceca01138022c259ed4c8b9940e278049dca292917e29b4a003a0c7e10513acaaea3da0056cf25ac3214c1088610846ea846db548b81d4f45955553f4895215ba166a5bb2b8ce6fa9065b5491652df27a44425a548d63153228d5b9143adf74a794419c253624e8bd1a3eafc36a07c9cc57295f86d40f954cfb019b99 0x88bd4ee5b8028020c654914e253b117a9a1e01fc00b821b01073428a4222696fd5a0d7f50091c96a2eeabf2c063953894ec45eae278442a5052759794407e6bb2cbaa932ce66850e520cb1629d80a80027652598d1764fa8837802166daa8841f54aa5bf54c053f364d2e0629641ac702e65b213e292b6f9732df49695994942 0x48d041fd5965b7a26a9c17c5d40beaa0090d764883d91a37ca8629fcb3616a2f0b76ad149794ca1c42d17f2a9c221210b00112977477052214d90392805432962c2508486aa9fa22a0138d4ec460b1d285497d5285a49c48ee264510a810a441dc4925b944c4d413802012d09565638ad06b7a3b82810a0e492b53d56031ca9d) (l 0x52d842126b78ac2b35465c022c05c1149cd472013e119c8a64164590d42338d4224c2b1da815b9b9108f2168935b628c5a017505ef089aa702d97502feab5a3454132829b5561693081c09700c82a9c0845bbc76596aabf2ad68d0500aaeba7a908769ea79221066fd45858448566f56c91a0bf5027e50408a694fddcfcac236 0xdb0402a41554024f00a6264532011200019f0e2973f0011ad7a47fee8053f2212eb08d9234013f7c3a75a055aaa190f17b2d3586d55230ea415fd586526bd5d572744bad2ef081c539ad2ba35473d185001cb3c694845c0cd74b608e5f99c099566654bd7965c0944632229905fd45c51eb612805ec27f43d0fedd68a9510c4e 0x53a8e5f010454c47caad0851a915040163f7ebbe4d024037dea7583a1fc109f220bc5ae40a9fae76a59bc7a85ac097db0aa2ce508ce5501ded3561d57f5619554778ace544950d41a2b4b4b153f5343e1b5179d12f1ab90aef6a2efa1aa860782587fa67d610a4d2a58a8d084d8bf540146af7694c7b4db148ad20b422b15fec 0x1d4afd3706dc84b000050297db8051605859f577d5444d0a683a645e140411c5716560d0219668543929064e1f570fc4c4d4f0c3c4e8a98ae44c273a90614504814b7067aeb091a1fe8704261f40789c96815412f28872cc6a70ac75907b469440d0500fb4d996455980642b451704511a10ab154aa002cf60cbae903a072d48 0xe96a292a896586aff4eeb0fd120a52c100748965e0ae8d3f49196f65216604e3804122aac00fd0d7e42bc09c4cfdf0e3688b82400d12af01014b3003455517598b06b3a94b29a2b44aa226b517879889443a978946a5a4b1935949d52654e9528c4648540764aa2517f424835b40a2f220508e64321d4a3e299eb181a14193f8 0x6083c57895fe9e2266121ebc2d01530010122a2023f1148a782a1c94d34598b343d3753b54e20d63738bc14cdab372f05230d2c4aa399317f41b2ad125d15aaa0679ac92164e500d16ab31175f0d498b5dacc41e076a7b55212facc6a59aab84cc3443903bd9e0b872813f36aa6ca7629a41af0a5178219b15131228c773e12f 0xc96e3c5153d5bc144c46c68d482a816c337d042dce0f8efb48be5572a53bd4d0ff813e28071a5bd9706594be6d5ee500bbfd662598e7054e57a2a140c38b89a9e2a872624a78929e0a87285529cc0ad2a8052a21887a7e8af14d6076a4d59f1649593d672a40b451d12b80a92674221c8116955445c0bf15f958fd6445eeba0d 0x2d475508639fe54177dd64a22186f19236a8ea88090f56969bab600ed0558d49fd5345dcd6a2d4296eaae02a439052a20f0544d58bc228808cb50a1910042fc826d3e548b1bbcd073cd4a6035a94b5190503dc45f78a119c140338aa74bd954c3ab142946540080e8b228182176dc9cb2f8a950020b183ea069b328193f82c43) (l 0x68a86a7aaac62253ca50a21999f73e412eb54af1aa0990d7608b96acecae04cc79d7ec138b81aa3ae382e03cebf609c5c0d704580148699be7e9548679e85a99b50f7526d683002bfea432d03f817b1d1348a74550c56a9dad0caf30f020a0498c2a7ab46a8252658814d3f108954a9d2b052e11cda0870a408487d53a52987a 0xc61d6775c387b2ae4974a228849b2214a545311aa040c002a01c054db587086fa75532929a4058811438436c5210847c2a20159333ee0e07f94985ccf8e5f91333ee0e07f949852754597aa9413c1172d541b66678049853b2819bf0c965eca4ca928b79878c384ba16df700268251050242b171a580abdf47a8653c54fd4005 0xa38207521d6329572a64c4a88c254c65580c913222021ceab95b159e5507d827870f95369e1c570ddc3048467a550d547568d0ca0d718a8849e2394b1483132a640c008bd02864871a9828cc3d4ca18ca731602649dd7075738881885dd0e1a82b3c29eeac1869412212708a52a518c48a89009545500b5cb82adfab453e458 0xb34420e978ebee0acdb864aac04c93d2e14ae711055ea382666462f5042e14b3da892e432b50d2ad0149e04281380ad0eb0a51c00e082dc3958c5a888c8c68132b3daa90b43a835c64a414b56275031d0ab87ea2280aa7d2b661d510d48a21250be492012195a869513c0850073f5c01687584a8e030b20b958c52888c8c6813 0xf214cc04e88f91592c9c1f82b36e13ca662e08b2c2ac04c8daaa8eb870fd578a96b53a8848c33a2cfab1170de70500cfca042c6aab91cc14a3827c599859699144686095c48e0f214cc00e889383f0566dc2754cb55809930359f14136d170c5cd55465eb54fc5748e68efb1aa09089467d501d61f58a552f518d4ca21258c24 0xff1e4b78a0986532e8458496075423605ed4e503d7aa5cfd5e2478b172a4c32e163a08af13814529baa655e500884e329a156624ecb1531e270af162a270c7821a4cd4d85a416bb5027744ac35673502773aac316725d0817b83160d56910e883c500a052c6eac938c8492096910bc699012b1b2b04d31900b1ca2020a5c88e0 0xe154e15bd518e2aa09149e6634328054221a4d9413710136f17145cf57b554d9427736d5a7443090508af268459dd7c94882ff1560414592b0553940f518bc48f162e549218d3a780592b05241560b51ad265b79ac99166052e04825d164ca431a74f00b210f310ef173e0909943519c54996de373a35c402594f2b72b08a8b8 0xe3518d197ab0822835c9452943cdd10aa8a80567558566957c154b52654fca20a6cfa350016665441132bca488a08912a8005079922e50a091e02a0a08a8279faf6eba1f92a865c59401fa4eb2500825be508bc4188e502a98f9602832ce6b343aa228955e5299569342bab553750897e6e21b8a5ca96aa082a0aa43dcf9f094) (l 0x3eae0063879aa4556a1798b9e54f14881b7a502003a9145b1c9290ff5c8b63aefcb11a6c98e885a25552504ecea2c26a5fc1fa2704580d62900201603b554393b9145e33a1d5dc5b0b4cde207bbccd775eceb357896ba90c21f669d218bf41ac0b143abb8ae7a83c84e965dc17855087e67538d4342687894b2f96912506a6b1 0x15cc28581ff2827257e17b85d35779520df3467d555441147ba5d455b9700b451eb2bf6b3a2aacb44a932841549a9656f56cfae5360beaed1584bf964d59292b0b79d3aef0f495243f8a129a5a000d16728aca2d110b7a2a3a1205cd5f6554551a1cca803d05e7add883ad149a944e0883bce45d0b05d2b693a255d80414d50c 0x500ffd35bd136236a01e06e2528b4a9492ae422360712d874155c55b15c4fb85488b87c700b672a18888985842750aef6bc829a5a34a49f9145514ad818ef01f5738a5d07c068bb96d15e2141804048c9c00411173eacca9f5f0ea39a2b1f16828a726aa36ae82ef4221e2487db945451f9cd6c2fb34cf33dc5582557157255b 0x965f19df0f516505085f066865cff8088e52df850e1492ca4aaaac94791489789df225627bc89389cfc055ca57ce8d49d2f8518bd357b97755568111124056c2d5eb252bea96de267712974f515e0a4309c57cbc4a85abd5484ef6d5111e865debbe0bc5d8a5d23a702a480891bd44447ca1bef8be148604ee203f0ca018864d 0x2c34ff8bea36127ab68ae605c38cad5af6519056909fa0a8547a5462ded7905360172226e171802b68b17fc082c00902045136045cc38cb57af10bbc3d25490fe28aa8003411334786a97b08ba368b27ae4003ddc65b10111e44080b9160561c42fae8d849eada28b832019730e32ab45c946a0209d08a0b0869b18a3f68abc5 0x58ace8aca3913f10683358af14b2928a5fa53218311875c80408a2d82392744d959adca5155e51602e09bf94d451fa39604aa174aaadab45ac86d9f60a0168a3d855c54439d55fd591d62ff9d9423951557534d42a098101722c044ec762e1d6d3d42801f802b68a01c609b05839886950aee2bbdab8cb7c2d58b5f2b6421971 0x87564a4ac3ab5009b07700408a085c858ce94542b758af14afd2870c18f82f1abb62ca2b699746a96448f021c0d6c40440e1c6a91432347cd6927e451d58851cad820974bc178a5ab14342daa7455797780fa87c5a6ab5bbc85a941804027089a009d0ab36bc4a9268ac7c5a4a29c9eab6a9d151d57495f05de958ace8aee0b3 0xe6e114f002b243bc0012d34f59b8002d69400390a463a9aa017ad4b80042d56be5d755e32dd4d553ed738539555a540de85081bc02644d2aa0a4a826792bfeae729caa2203455caf22d55b25445f8f0452dbf08a38d61f01a8872d1e8e15080e729caa221e4592ab7ad46ab3a81eeb02d2ea7900d4007b4b4e500b6b57340b55) (l 0x4543975baa2408c22a7c0023a4b01aa9aa003ecc00cdcd79400567ad6ca000a354f535709c021c59b8f2ae487780025a1b0ea8a8fc10ec2ac91ef540eb75ad14b8004021dd0bb53654ff5cf155e5749507f4c854ff9d36ab22bc2ba2abdca100039baac6a09c04b4d2ba2b19d30a891a81eedec57cd6005709c010bd8d3b781 0x9cc6b729d504df9527172cbb0aeaeb69a34b4f2c5ee4159d562052d54a51009254bc033850902d3336f04daa414b4b417f068ca9e0024010384418e5229eb550c1482ecc6a2441b9dda57e142040aa956f1cd0ae571452ed4446463404002566554cd28040486417660440274a91530105201daadd4233822c1f83f464c9a06b 0xa11ca4a2228f43505201089040c570dd2850713e686ed43e097a9543363cec135629856d5a81569560fb6b63159a029dabedad8c560fccfd4ec558544642b0d63684e8b71120d4149f0a3d06413d5969e57555077111682804621425f11a4b63a2a110381d2af21b416c1591f2e4574a371920104e845375500b0b96828a3f1 0x825117d83e514d2502a301001faad62119bb2fd5f713440f86d0fc54755346502791a696ad44ad1a51702a2c4511f4a9a3280680811c0d256460c020100b04ea00d03c9fd451f48c474d02b005476d56a56482750ad02bbfac12a612ec73ea954c457c85d7d7bc5661543ca2d15ef4080298f8b6d6fb5a0165e569956d53fac1 0xb111d6752aadea4df83c180697a52922b0a11230ff033bc02654a034736b5eadc8a101235bd451710d0cb412a282a8ceabc49afcd5d917c1504ea65c597e9560978458394c75149200202330254551605d8d6ac60481dc470ab9cc2d7ead52d06a79be8af4ace6231154582ff56b56309855dc3d2afa2920ab8372c05e6549af 0xa102f56dc8ad82c4464dfd4eaf9eb1510f5c142bfa1d5141bc565717583d4c85a51e62b91516539becad7a6c93ca2c528b8549b52e5f835f75364ee4fb2c58a507f08ab85677ad6738addeafc95d7d43076b9007ba542b60d585048a761d06a69a62afaa9a47704d054106b264c6ab91831b80419218c2289d1943fcb0979b50 0x463037f8fda8545a953755d5583441f9c510f70b2126b04eac5c7178a58514cd5b0d424060f79524b4654e56dc51f8160784464fa7e17cc35ebe85921708bd75b170429b0658b4aab0000933185e195ca3eeafb2a64a81d08a6904810228ca1f654c949e54a1135722938a29d0ca79becafbabc2b48a2790069f759cee55ac0b 0x82f6eab780382d003f0c0350f3038458db6adc0b6eaf04a4fb364b2e5dc57001da053300b1755f457665c956de5b15504fe81115f081eb1906876c3ff57545b704844544641606c3f0104834dfe02810a83cd1c8a0d5b0d5c5f8105809a3b820d0a89a568b52e7c320f02e1545c9efab0d23642f42b6f2c4755aebea81f45966))
(n (l 0x45289288bb8fc7248f32909b56de8959a968c5033dfc52891204e955f71186901e22850c2e15472d68a512512479948b988b79fc58e045adf022851a4079462a280a1381da70412167ca1427070422ce121270ba3a9afe442c450c0350245209bc1b6b33181cf37f14028ba01149a2610b4968fe2f04d5165a278b7d482563aa 0x8ca09a1161451444901bfb6511946aa46a912d2850caa068e895e45d6b6fa84048c0231e2d576594fe0b0aa99ca6162548bfae6528ade7c0b7c364ab22309f2de95248f32a2a8b0117b630241e1abb87c54a35be2c550fb734ad12b352c5eed6ac60f32b62bc25f3536080222a86c120b6b7c55135f0a0fb7d9cd2b1c1cb5ac9 0xc3172014291b4a02c04ad004615468d5fe47693a2f4b498f08d2a593400a82329559123c48e88c5b7e644c802311949daad4e42ec261b40f9ec3a758bdcf958f0461c460c2a38ae2b7009e669d1eb482954d7d5e43c5dc4a102be548d79504e1853456b05c814f341611422bead88369d328052559e97e248b092246b6206011 0x83fdca69152a8d2ad80a017960af72c08bf2a275119b08cf911197408af72919313a8123ebe4046d142942581159af22340ef5440d93be463c86b9e749ab4ea436cc3e715ab5f015141546957f7564169741fec0ef4fd6035f8d044dae32ef055f57245f6d7725f3d61c53557d75db549ad32c42b02bfe28c6c219ea54bc00db 0xc40de38b8daf48b792801f8d2e32ac970fa9b0a463d6eac02de7275248c42309f68a5027652cd79f526b58a6761a930a1502c1a42f0d93ac5038bfadc7265c206c0ee43d67f3c850eb7d3afd0b083f2b022fce9ee5b8b8e88caf9913a846006864e2b8828259ac4a59032261aa232994467dd52c7446513aa98480bf76a01d2e 0xeb1036ca3a86a4823a11b77d8beb446cdf52235e43f7c026cd754a46ad0c23401c861649409658bc2ab04984602a60aa4502c43402b0b56147c548d3a945731f4524809b7982a80684754a0fff0377840d812446108e9f2f0553b979cbf42fa511a33e2ab47fb4bb8287fe7f06c40cafe2c0ebc1a066d7f98a4183c04c01f57a 0xca170210bff6b1029b2ab96514a2390cd2ca2a30550b1b72498fe2a65b9886124a56182ac30a09237622895196328230150a2c9a36eb4d2c15441dab06e1510dfb288a132aca08c05488f9d520c1970b14d27c5705510764f27cbf395b85a5052252bbd954252f1032c0ea6939d520d45526dfcc500af0a0f01387d4d85007d5 0xe382c11c35b5bfaaa22dc6ad1a6583ca51490430730502138e9daab02b81f7d7765f4d413ae1728500fa8564d947da82c3faaa2283c01b643ec9039828023111dc7400806c0ae0413ae1728500dc8cfb1148df8563981b0fea85850d4560d88682a1fe40eab57a88a48363a4552ea0f2945450552ea56057df5dd97d3504eb85) (l 0x9087c1e532a8a29c59188482613c800682712a9bca4d796ab86bd56657e45ded7d8527942a658b3c29340a8433c04340b111d74ac22e656c5f0d433902c6501b7f6a08b287f8160d25f0a292f04c390fbc49446025825c4964420f29c4012082710a9b4b5cae52ac1e85512dd86a41d8aa01119db3115b8d46a0a8a6d10cd0c8 0xaa5d6c32ffaa04fa96a483ad59e9763a452a5136cd7d8847506ae14fa911cf53288e582c005b278ca233c55c897165ba1592dfe0242c148a9e4d01f759e94e6534aa42c18b06a9a452d490136ea1cf4afba90ca7953aa9a5291290b062c1aa69013e3288c52d4900a9f742b461120ec95eb556f5233fc4500c33d2ab0ca00bba 0x23f3aefcbeda8271429c2b602e60ba63ef520ae10fe0107b404960156134658475d15bdd4b072d429d67dcaa040829f4474d4f2048fdace4248fc2fa0b0729a40b14daa92bf2aef8becadd2aa629208355a0058a75290a097f9062b0cab57b470d1fe5a49a7989784620c50a82b11854ea680491f756c941aa6902c290ab53f8 0x120951a219dbea0191400dc1e39440f43b09400f451f230218046d87bb2e07482b056508238a83cf267a8a021b0928546317b22904e2b53916c35ccd423c4afc1134f30cb06c5eea01a2d1c6d9193edd5fe11862d6115e8adc028390107085e1024075545b1415001afd6ad58984620f50a8093cc1e538b4fa940bad5af56254 0x209c5ca73ad8cb9b282c2a8663c40476fa9bc08da4a01905a1528035082ce850e9b95130da2a8d5f2a100263e0098da25ed0244e09823c62236050805449b75be16df5b715da1982a86f0a03486d936aa7448e88ef8d2ca541306013aa7e2868028da24894267e284c0e423b644fd6770a01faf04cd8038d1300f70a4d2324bc 0x58a9aeeebc9913ba89086305b5144a0066ad2b0f191528b46a0104b78a662e15378500aa1d2b7e28a4207e464334bed48f383a54aafb5f5d402d037080013cd464b4b2a1ee83a09cbed5aa566840392cc6704b746681d04e0c8bed4203e0081c33f34fc2abafc928e4f15be7eb4e2a9109400ad59d61e374ac7ab8bff92dc57e 0x4401da704869556556175c5d954ca7b6bf7af08a22fdaabf8af10bf2ac64a4c223de4f811cd5805555188a5e2d60908866e356ed4aa007f72ad44a1e185be5b595a553300b0de140b29593500973a5d0d4eb5d915505a8b8da91eb048001982b7abb1aaa0b4d5af4532861422ea64dba4713340e80511743231a5bf57c3018d0 0xa2b756512aab8e871eb16ce5240ad2a2800fdeb557658d14ed504890fd111f71200cea845122f0740d374049401a079061f2ea95b35592e72124ac102a82765ae76a8a003b7ac55d563350807629a400aacb0d2a0679c34ade1e2a3020498b99488dc34a798d4a490387a578557eaee4bba21a5e0889eefa11f352685a008aa7) (l 0xca100221987d40279d5ca21eb573f557fecf530cf05b2d4da28044d7a45df850ad4db548ea0ab4ceab4d2283012d6816ae58d94ef5023eb0058a697f548b0921b44f553e5b2d67413c834650aa90585657c3b255027009459755abcf3ab577afdf5b394065cf9432deaf58a892954ad208ffb2254795529a423a88fd8a146aff 0x6114830480e5d40c518ab155c890baad4cf003a336d5838484cacbff0bb1885b171c13a6aea2a30b860f2628046946e01987d92f2cb513195299fba608ddab3c241ea916e35755a6034006dfd9046aac58bad18bad77c52416d8c302c0240ee59743500920302c08eed5d19552f54be62827415d294e2cf2555d430490bb5aab 0xd51150dcec04e02b78bd4781c424e6c2a44d56355a815b3e42c68ad1599567512d00ca4217402765b091183e121f5608d641abfc244151150d0111b407fb10ff25f0c0e5d294482089135235330acf0055352e58c69422eaf453ae0d40356a9fd490d9c67bc17d85121d829eca19915b57d64a518b38b45d4fe53fd77a5fc960 0xd6839b0a913b5a9955d584dbea6d3d94b54282ebe72ff4aa556e53508dd63b5798f50be005365019162f38ba5a885484285bb87a9162bd05a15b8448bc48ad3b18c3d0244eb48b3ab70eca3aecb456c956ad2c6cfa936e090ade9951b8e992611fe50c61910f98b63ad4ab692bcc2507813658596295dcca85b8a9aaf94bc422 0x54576dd22a5396bc42ebca971201049516565ae15b45c4c88448cc29108418a82aa29be7d5655008f0e3d6815a2d5095ac550a5e814d9767159d56e9152853ead5d75d015c954b958a2902125454b831082470ae37ac4bce2f3aa83a9c0340e20e40068e5a3d6b45fed15093c5585563567d034aaa2c8a8c12b528558406f285 0xd66a03a6ad15008096aa58a95aa54bbfaa3e80c03897141a39c43165d5445789559d4027625a5248e6e9716abd2f65a6044921ba55689c91f9ba454a4b8b5641212123b732a87fff8916d8c4528ee2b28bcc2c5ef2babb6ae6af5ab5dab6ca8e3a06ba2eb2bd42827ac5d117005e2976154b92c2a400cb29021203ae9491b978 0x95248cb72a80c5d9f12ac8018debd57554810dc5b1649585554c514925b7c0a59ddebef2d76af30be3d451d6a65568018a16cb5b854062ec92163258f94454372a751b8b3a80c5d8495c693c11c2c82a01af54e448ca5425d9552a383d54656ed00d6bbea494dc50927a3455a957606aa492ccfaaa8a2ab5cb691761282f96a2 0x1651bd9a631a35bbebbcb020d46767b7887b590c568c6ccef58a84f0fcb8de27b01f1235397e4530dceab226324be54aec90d9f40d2a9d55156e94d0f45f669de5a84eb55928dc5c162f760d64f5233ef454cbc2c769556bff495a45f9542c5f8d5ea505557250e774bacd01cb1b9e8afc4bff21b8b72bb8559192d9eb66affa) (l 0x91a9cbf229870318c9373add2ab223322d49aabb01a4a8ab74a68781db0af6c1ac9ea3711eda3bb523c8cfcb8262485554a3e06e04414a9ebf228c43249ba9406f564367d92884b8535a39b41bf2e098aaa514dc0a3e06e04453d7e4518904925c2ea501bd590d9f64a51bcb3c3cb328cc065c7a15f28dc7a917aba774ab2564 0x915056dd40ed857bd8b45ba50b1ee95233eea5590bc2e5c24d631bde8126717c24c69e01944150d5250f4aa428aa5ffa6f165c9101f0094076cd3582e5c6f107c9115f28a532f00537a8a8010ae95bd96b25233c225e4a03aba946e3569644b2a9c2fa8a9caa74aa62a9aa319494325c092037ad9ac8ec944251e5c6f13d80f8 0x55ed157a540a87555c4570f57795ec5171da757b541f76a17d456995a55bc94384b4aa013b503962e5f4d6b354aaac9000704c118d238c220a86aa9cbf22aa0b970001ace52e0131235397e4554142c708825be48a26808b25c553555058b96d25ff54d88f56af50080c5d8dd2856e49bd17fbd2a51deca103d454ed406494aa 0x6e1705009d2a76a9e2a7aab15d8a92f042c700fc6a01609838a090b96f65f95502a1f697e3c4570f57b17255171f31547f6173d84a0524594a0da070bcd5407c6a79ac96b35b556eb51b85c1645f0a9d2faca9daa78a9eaa9ca172decab1f955635391521480b368524e6883d845e4569e5eed7bc507054a9b940777da548d77 0x9d5eb51e118c040d3188f2a98bdc29a1fcba928300575524fe290c15ed61476cbcfaa2439007fa630635aa5636563162ff6cd41378addcbd82ca8af828a7e1ac284b95a28484106259ab2aaa38ac5a98c7a151e5739612a2c02952836979ad66b6aa927b7ca893b8187069225d9de2a756b90001bff5cb9a8afcea06fdacaee0 0x17bcbcab5fe64bd4a98c1485bbba545208621aa96c159014624914c8cff357e157e971c5188e473e95614306a730a40d6a016517a324a9ea6324c5aa96b156ed54f53192bad9eb6aa9049714785e22b72bd18e5bb5110f7aca4a633b654ad48843b22516250e4202900937bb56056a4504de2a01b7164b56015ec53185525754 0x7ee140cf5d7540d955de940d77cf5f395ce503adc194ec25cb6aab34a097a631f554b15bf463012b5575661554797d41c58f978e5f2a06fa0e2fceac128a4aad5b8511121b0ab3922099bf2c2cbeaa82838b35a98ce397ca81beb92a018bdd8759a554e59554c64d5b18e397cab92a099a554e59454c64d5f1cbe55c950cafeb 0x859fd7eb5efd5345e1947362d402077b83a81b6867225445720540f40a0e0951a7d50315b273896ab67c0aa64b3f2ee7d52b10a003c4a7d09290861b55717e785f2551c725363b15aaadd7c75b7148bdd6ea382e0598c049c417f008348c9d08007894b89498947800586229408d104ab96775b717c9522f609ee55b656d562f) (l 0x9b655c014b229894e631b95b21670505fd9a554d6eac950ab10d5d45b2948cf6f57e958095bb5c2d403f5cd52b8c3a86542031925eeb34a928798bca8680192c2828018f32f759d84a238394af42325eaa420d395d56a73c1f3a882a01bae7a86e8142cab30ab104c0a727151480b37956557a25701156aaf5f317cd53180e1f 0x95aa63599158b52c958988260a8eca5337d3c18c751417f9654139c54b3233761946079a1f000d97b5ae12d00d1bb3665018c91234005cb42ae382b695010d8e186a98006088fbe41231dfcb802ba2af9340c923322d1c89914a84116215199be4a9d7baa4a822010826612b86abd05ed404363855c491246968600ae8a84400 0x50e1abb89455565dcb762aa4995704514b2400569c5401384604c5fd58157180a157593d66f545177addaaa92635318d16df2e1ea142840450ad2aa46f54f22995c8943cc5ed4145d4009e0bfd5bb4c90959895781412ab001f2d0a56a98d58b52b13104c15199be572250f317b5051750f0376b0157096b8050008c007cb42 0x4e2c91df50a9c4d403da9819d594d6c059854524d8256e38def959494e24d876967350655a30c80ded9eaad29328ade8b852965924e2b86acf4b692baeb419415a2f884cea22a1b9212a138ae2aac12b08a031a09dc1401b80198017a675a6157484d55ca8cb017d0abc0e77d05c2153032cb75aeec2e013012c0aa5cac1ab8c 0xbeba913f5bf978212c77d8b093cdcb3d2cdaa9e053f5954b52586257e02d7a0bd8a9ea8764c2a0709e036282a014f9622b88fefafc6bb9f40ae22d494760a78aae24bf3a886089bedab42b1aa70d6d4bda5ac56cc5e4093ae597c05499428480972bc5472d18b78294e81a0c47ad401dabb42726804aec4ea9896d459b129bdd 0xfb80579c3ac969832bfa259ef894424b2cd6ffa4a6c7f22bf22ea8a055a0a7aa9681e3eb902fcebf4abd8f1942e5a92a7826dc9e776bf0286c98d6bd4a1a8f0a7c5f516d399d4c84f13c2f7abe12f8ab5e24a15e8b316c97ee5851c1a4dcacdab8df8bae28beb28a64d3b5ca8ebad7f9d2a52b9c2ffabe2a90489e6a2a7c0207 0x57c8aea39156b57b75ed97ba547d354a0e39234c02ada5d71f5f9d7e8500a98a0903cd68d4215961793547d038ed96965af928ea012c010d3234d5343c02394a59181949d159ee1a4f0bfaf896975f0954a5037d1083471bdf1519f7ef286afdb2d7c91f4011c0e13c06c50d4021b4d5e6d5c34932481cdab66a932007e48067 0x25ced5d507417044d92e3348aa3aa9dedb28341898cae38bf3abe738aad7f3928009287d0b27a885a0c88dda8eb39ab8bf817f2292df6aea17096daa9525aea0154c5a255e05719dc3475e05554f3e5cf17dc567d4b304c14b43e324b9228283900a07acd04f4a54260b10a8f2157a9409758862ab3ca8a79028126a78009e6b) (l 0xa59f14a84c42a3c69672513d20c9425b054f0bf2aa8eaee2cfeaed2a88bf4aa064e2a2d497f8af54d2f70bb9149502d12fb76eb602a694f54af147525ee6150c53e596a4bcc014ca77fd2a002d5d7525f4d476025692ef71cf855a7510d2955faa5d4975a146aebe32f6451547cdcf8b42af82b0a2674972643b0a456d4500a6 0xa897c45f855565fd17b057117deae2af85453269db95d7d45b76b16a255517cc5e513b2fa0a012d0a26425c2914c2db6aa07fe8a085aa62d0eade288410b030f92b8be09e7542b5bf966253b13d3bd51c03b2f080e27454f2d849b140f04617099968d53cd50cb832e08b60a5493d2b45e36a981a9500a7875d60c57b940a76f 0xd781d680130057716b21318ef282ff5bac996ef50ab1a548cfc9d41635307deadaaca5f352b8d6abc2afd2c5ef98a81aed24bafa3142808e01faf1adb0a6f29e56839b188ad1aa002b3cb6facf4a3dae34c9158387a9706b5689524e5ca065a01c8d7265fcd6685a6949819c74e32f455515108063ea596990282fea20070e02 0x86ab2005b35891a5bb2b34ef281bf0b31151185c1ec07c260e6815a155395a350501facd2b772aa40b0c902a77eb15d511f46d55c6f958d5a2163343aaa424003018500be0a9cd36f1680540cdafb0d564858016cd624693d818190ae40b88a88c2e01f2915400d02b42ad1a8684e88daab8df2b1ab442c64d36f1743402a066 0x1d229b80bd9c4541f34b8318721367932beea092a6c05007eec44c72e0cb70adc4a2829f54e0366a5421f94ac58d1886b44c151bf4a66f855919ef0a8d2ab5fd72a03432b5eaa904a5450f1011d7c91db006ea6157484d406da8a15250cb75213cb002bb8b5318fba82ff11a6141328f20518148aa805d943355ccda65cb772d 0x1740894baa9cad12b8c0505d38f5263600661355687cd40338045725131746581b68a3e5f09899e6340a4c3c0a12a575051562a460f526c5717da2d9c494b83186cf275ca15f756489b0031814130b588b02c728a0a7d56cd47e52b1634d68980cdfa3166e504ec328c18b6fb57a0f526c58e0076cc0138bbd5c337280cab80a 0xc26666814143c5c5f60bc2a8ebcdca09d86518c8a062061882932f132b22c4697eadfea052c4549939000f81294b851ea5d00eb5a055395a2568d414360a19a87ea023a28f8f5c205a82926c13235769b050cd402f9fa50a9f9e564ddeb372e4453129f2657815631a5520d855c30a467beea0b1a983ef56d56b34d524ad131f 0x7119916b903306c568e5a0d8c9886b4337c5c5d7119916b903306c568e5a0d8c988478b932ac66c791fbe4c00501567231e4ca7971bd02e02de0a8ebd2caf9aad7fe92b7577aa8634ae62afd295c0ab035d44839e919ed6a80e6bc4b17bb06b9050c138946ab60b360b831aafa2d32adf245122c118d02a9cad1a8285c933717) (l 0x619460c1bbb1ac5ee26899729b4267e717e163d818190ae40b88ae24a230b8522a801a056855a35050582041049a252c75134ab5ca4ceca91f451116f05147e334a8c6a828080030daf7d1444554871a1d553f48e4ca981b555019728b6a1c3a15ae16ec003638bb89d571855c01806da28f806b160af92a4eb432457dd45c5d 0x4140a2e46eef05058dfbd54efb2172cc9d5f754c0daacaca420f3549ad8e8843b8360502355384844da9de5822c0030143478fad22a4a1e6342a15f9e09f001bc7da72bc9572757dd40118b0384b5c26cc3d5987f4b90354a56aa255b153cd8c8ac4c413019bf3fac30b782ad7e59a6169757cd5437e94ae05581ae9a410d827 0x553061d231c15b7eb56c1482b5fe98ba6aa76ba528b8e514f139291dba6549a7bfd587fe7457d15983b8548d3abe4b43ad26a21ab5eaee272555987ae1aaa92865c954b038489a5a9601aa8656b949a3ac1411944f54ab09a1a3208c9c95e855a3e185097c4d406db10f80c011d09800ad97a802708c0cb7492837eb42ad1abe 0x83801f649aa176a54aa3828653c27194eebd555614d0f00ee8513da4b54c8a7d432084430061fd5717c9afac94916d21dffea39bc6c80ee2f075fd17b7500157e9c45b2aecca3f09ad89ab89a9a6aff65a0d445da58bf655514004832357c039a775afd6cab422a20031fa2a9eb472e274baad5efca99bf4628c7bfc549ef84d 0x1b147624bdb58c452e028e74054f083a5cd78ea3807659183801f6490d8382bf59e138689b1a774aa2ab0a68782c6fdcad9a80774289ed25c99158a70d442218030e2ffeca12ff6ea26ae3829b88846d8c7357fd2eccb8d28871b2b55818fcbcbf997065f95711586541cf50ffa5d54f5a0d66af8e64ea83a5cd78ea38076591 0x4d5fa3549bb953061d231c16624b35a854f391373794a3811f55b2838247754aff2bfd2ff6a4f0a8244f6954f500950aa29934ff4acdcfd1685526de00129ebb2aaa2af1d32aa9830e918ff836456e553c2381f819aabca4dadfbaae6f9b60ae3382c6fdea09dadaad5c9200188d983aff6ad53ae54f1e5afaeb3964d9c37392 0x6c52cdc5fa654137c16c328c18b5f45c4948c72e0d82a8615611719d6bf1a573157e940d754e0a44990c5d9eb54ae62bfd2d1aa19fa555e5ec143549e1065eb2faea94214999b6166e514ffb5c615c25475ff759b1503f596744942ed9007b0a0a796d950ab621fd97f752076002d9576051d826ae390caa10c6175257094183 0x628b0007f6ec2726271e08997a81b6938b2b441d13875ceb7729741a14b2d2ea6aafd1c409c189bfac24da283501151bf1c1422828f0801cca7ab18af9ac30aa4f96793a84bee427dd416375a7dcad9a9608b01aa85800c050091a0e9ad0b1564ab93abeea4dec580d542c1365d8acc2c44d528a0a7d5a394ac58d35a260337e) (l 0x5d4ba51ea972a655402eaa023a6d6bbabe8a0ada067a19ae20a5c3eb56c15e2550c2adc677dd53036aad431a3e8afbad94b30318cb943852caa017750cd5c20309c028ab8e970151d78e0601e811580c1a00a1d374887362f3cae2fad0c995f757100a18e53814728fcb8d35a260337c041b115569752808a4e6d92ace593971 0x281c58142e6c2a902274e274603fda3d44256815e40280b0fa2828840c6a9bc96a507360b8209ec9c994b01440651ea212b40acc0140a2f4cae1eafa280871602e9612170031f350504e7d6b2b1aa2723794f4b46a803b507360b8209e09946a185583c051360127126c5717f275231c0335a854b4fd05e7add88d0185feac9c 0x73d4c2cf2831eff2b142833ec1815eb78a02781aee98a99eb2af629c7621049a162aba5a804f8d59056fd67abc18e8ad328b5009a42b1cbf0a804d1d5855f6140e454a03bab32e72a05ba092833ee27b153d1086b3ae18872309f3246782bd9a98594578946e5098d5a820e81ccad5fb5029dca941a504a21281f6b56a07fb12 0x9ad5d25038250047876410a8d7967fe54d8173d601c128dcaba6a8e3819b66b034d0f7ca221b6ea072a6501165abc89da49b24b14c44d93b3247b709a43df00ad88d9289d79d85d4ab42ba8a10da071b95068313365ce55f3a395b9503839c06ab4a8086a24e0704a25c87e40aa827a84d2496c00f49d59c673eb5afc0d347df 0x3409984ecd7cf5fe17bf520fcaae22f301494cc89dfb62485c057057e3559154a0347cc1d35cb55afda6124785f797e65123739e9aa0105a0948c54049a7613bb0d80391083c9472a28276e2c9204ec9482d1eb4b2d32b7eadf8b7f2c981e142e025e81b68b7e103a107bc9f6623eca30436109a166ff35008d070d14e73067d 0xd562e3381968944976cf2f26296f143df10946109a4f1dd92084f0c31008d00ad1e17165003d078d14e7324b64a6d895a856815c7d72152a9542b1ab4aad4eac5a98c72966cb032927bf48a7e100ad18b88a00289400ad74d472595afcc6316a022d532f840651c801e831eff2ae33b3cade287be069a06da0cfa00bdcacb48b 0xd412e228046417e35a654d3c554827461f189521175352026d643345b2d00971e0069142a947bd51cf0336011905f8d699534f115c55482746c4a87c2117526af52026dc73345cc96cb4025c7801a450aa51ef5473c02b47df279608f86bd82be74728656bffbd7e8572d250033dcd152f4e72f392d41853aa3c2f3441519c73 0xdc6f95b3542e85c353a80eae33818ad9061542826e9a58367d40e009e618a6115a4f3c51606ba7958d337b562a5d0560351b8deac14a061a017cd64b5024d309e7af7ea41e8145a0b6e097116625209b62809f740a01528f7aab5ad7fe0a864922d39a0a5bc5719c7859cc49d8adbd4fc0ac6ad2ca3c224e9c51094785024d92))
(n (l 0x49ed9cc5cb11464ab86ae74b97aaa46214aad36b4f290673c09703503ad0477c9f66518dc70547d5839421750d8358c223404f08821b0ce8aa069a217dd40c340ef5a354cbe2b3f00278218414a82350514d00a313d759880f548ab9cb492978301d2a81ae80c1bd618208d4149e9b9360822a0b281c6b40af72e84a063b80a8 0x93415103c008874a280c11d6085ced618444411a9aea2b753a21f33953cd108b6b3c149aa28c957385cbd73a5548c42955a6d69e50b148339e04b81a84aa6181d6823be4fb328e2c54cc6e382a3eac1ca111b1e2842e4d05440f01221d28b3f006095b11823ac10b9dac16b0c222208d4d7515012627be9d96fa81ca32108a05 0xf58fd74956881c6e0ca222ae5008066d08bb981c72967eb07a80ebbc281ea027a8190145c72cd40e006a09be9404b73f549b629b4587aef92d540df4c3092d03dd0880abae0281ccfd412b828581f9eb00e0947095dc5471c5308bb0aa92d540f7404f5afda757d55c85a3969a564956650391c2adca5f281c2d1000ba3a807e 0x1ed30f3556884eed1ca0f7a025aec2804026c0aafae4cad4003afaa088655b947618c545ff5009afab42bfa2b5027ce4c13d4ba8e4a21d6ac5e69922c06521d1500f466328226a675b5009f92b3ea4f8c892014ea2d6f2cbc180481164a5210c39cbf82f8eb7c29e8bed572d4067ac0095a04450ab4e2c74a0700b744b55d940 0x239756550c117563f4d4c200fe924020b42d1238061d8857d65239448dce60c018b5cd528e94a592c9220acd6cd52608e5d5947e030e8940f7da2097bb12a66f2a8b8e027d8413342cda4fb099d043612fa23ec10756bf09ad30cdc8c257556085719d02da2c86025cb94575058d0281ca756f35bf14521958947954539882c0 0x20b412923af10aa55a055d14180a40b5d294b231c982397565e71a6284568c4a316fda2097bb12a662e3b9cb324fc7350b8d3161c532003234208789b22ec4a097b39929b15119018c057882e6201565a05d29358714eb50c280c8d0821e26c8bb12831694418694b0c2964015d0174b544159ace79b2825ef2651970085c3df 0xbf35fbad9cb6351680104a48ebb1281d681568b0beaa80b74fccc8f505c00b3770af51cc42e00578c80a8863ebd4ba00ab178209804812d5e1efed8a4d49f5b4c58714eb50c280c8d0821e26c8bb1283086145200a9671e5d0174b5fce98b39e6ca3104bd0477c99465c08e5085f5654cc1177d3530803fa49f59448dce68e00 0x485b4c05facf402ed7a0585680946feb573334432ba62c684ce22208035dd91762527f61484fdd7a2ceebf2a91cb39905b3082d04a016ba52b44ba90e2018a456b2523940eb45bfc75403eaa93f346485213ef5f2b2c01620a80c0e61b34b5bf88f0243413341f740534a3363d72097a08ec26f421704ad04bb4a11a41786166) (l 0xe5be11e2da762ac42aada823ebb6a0a7a151a01edaba9d7d412376b5dc144aa489cd51e32273cd7579a5a281eb63554482b29816ab8b5b41085b004d279c32d35e600127fe61147360941e3407b5ea508fd24d78d5278a2002378c504f88ae6a81c44f0acfac28740301cd00b02af6a84f6bd853d6bd5062d735418f5d057396 0x61c829e8ad446739a6b86025bf982aa919184169c8afbaa2dbb7086c6a6a89aa9147855eaf265b2c7571c52616d341720e5a484a00c36440f7c02486c55054d0a9c28f6c659482ae81fef7a813e027ec408f4297462163841e80ce842f69828e825ec22a01bb8a29a2806f114544d965e0c039a88c501912ac6886082019f71 0xafbaab11c0308aec0097443f32fd4bc92f0ca1724a26602bb87ae38a1a2c9ebc6a96e9fb5f757855588503cec0a059c0730dc145aabdee0162308aec3855fb940ab4daf10fd4bc92f22a69a0b802bb722e1eb8e29f5c8c882501cdc2d4d46c226910548b5eaf273996cb1c526142e035e9668524022bc2b5d2bc0bb8000f7db5 0x8815699c23870ae0d403b56744d3c32a09158f7a854e110ce9eb70362a103a505ce71287ce9c940c1ab50ca50018e1590a1f9b36b54c97404bd6a6bf5a99ae4ba04e6b5f756ba5af540a761c57bd511fe0d5315b3abf6ac22ec1413312a897fd4a2b3c05e495cf528a8b6e69a43918787a80ae813f252e45c717cb5e354b74fd 0x447f8b500e40027c86434b5557aa430a0fb535e588815efb484e38b568c0369250c58009ef7aedcbb1283620c2c7b196c5526176058a56f8638b8fac44b1eaa53b035d3a9c12755c5054dda976c5048d0a9dc8164f501966f95840576b66afdaf346255fb561098a94545b7e1975f59b1734338d5ab66ac238350aedd9d5fa58 0xc38ac3abe621c78741248b62578b699293c0101b58a8862eaae6d301f77c0714a242ebaa1c2bb54d53a0b8a57310ae8a139334130a85668eb8369cd5692e215345dea8a8e9a25a0130a1182d54cd490b5da8aeb625300653830447c0638274df2b6aada29b58256b70a733430dd5aa968778a91aa1873353590f1353015eada4 0x82404f7cf596d4d076406fdb411433010abf022ed95f956d6541285e2096cae74a033d00a894e4fa63d402b62f59cf2cbcca8b6ef2a81c410c42bbab1528c0769485dbc82856019ec3645230d32727901a040ea39ef9886593a10516809ef9a846b350cc2ca618060d9a697452fc6cd5855a296f8594f2aa6817398d64b14a 0x243409f65a5e6d45254c003b78d5ad8b10a1b8a21049ebce56a67d800947ccaf442889b2ce1403b4023876ba03889b55894fcd2894e5d4037b940c760157ed5e1518917aa261a5ce163620ab6029a60100addd14020186bc0ab1c32a41362676b640069b9e09420e165e1d6d9504bdb596c6c205613e82cb5b758b9402b5ff5) (l 0xd712d6c64148267caccaef6b73281c6fd2a6105a625374e92b617d0b5a2012d01b62876e88ca280cf5c8a373f32a4aec5249f12014420901dc0b6f2e84a167ac9abfea2c2038035d65aaac006d1b155ae8cba42a04afd75e5019bbab300080bdac32e3d5304f9ccae16bc16029a712782d3867d8a1b0d45fc2e1147cd2fc6a07 0x5035d25b60d7a051a141a253f24279742950b89b22a10258044a2789f30e5f8940777ff52a1402051a51f42a8181ce82f6fdebd2a987d128940b4d835511f64c44afdab3aa922fd0ba1f46b2daf8540734955afd4f3a4d378fa1403f6c55fa16cb5be8499a6a8fb358b5ffcbefa9b5e0105a685eb598140e372c2c430811650f 0x1a3ae8aa413a3d7d4022b1fb58017e0514d6c60336753c00d2c254c572cb6e1975031d279752806eb3ea018017e4503ad03bd03cd037d0b9d98d7f35e917d25008dad8516c039d72a904188515d102e8ea5aaa6006ba037c514cea3e257f948ad8046805ef0c08f302bd00e3144f144b005ebfca511c037df12a7c2886439f18 0xca57af462caec817020b4e2f82c7aa4a3a43daad929d89c21b0420063c8cd575750b9d013d0f8423355b2051b300b1c2280428be06cd03ff6950b83f1b30a9d12072dad42f34f21e0068012a39ea502cb6c555afc1034bad11f10e06530dfd5475e025013d220ffa01be6ab180c52a7e2ae538500eb3e4b672c32b6334f4a539 0xf0a083a57a853ee27a8a998098f7abdaa107a6100565f504544a706cd28f6c5db5476287ce296ead959991294e3a840970852dd738b6cac009f0a33ae25c7d540f40d7822c28c1598504f6cdafa6039acea9a7a95eb145b709ed035d7ed6d05390f2335528c6661ae2d050080d9b87284d6818681ffa5ae9abc80a259eafbae6 0x6c01ce01dea99d422083114a44cab5ffc0bd541037fa5447c438195fd5d357f85475c4281a8acf5d7a9573d4d0a2dba27f128f0abd6cd57919a2e6aa51ac61b356d3506cd7d540ff409111ef58e947952bd77751d817016f462b9601a8496ac406d7f357dd6e301ad01dd20924a30a2964d3189d4a83402ad2d12a58416855ee 0x8951a661569f28e6ae947caf9851eb708556fd5a0af1669e98ba42e9aa412cf5410c22b8ebb0ac7849107c7015d04421e2c9318eea6d2b4129e0068d9d8aa8e7b94a099b960655afc2ef6145269c437f551d78157e95012d03cd27977ab08bb1be28036b48bf9aba69625d2a292080d010771395042a610197ed584012e946f5 0x80cec8682c85b4110410ce85a72dd2b57a9f87115c25159cda80407db6327563c7c6acd57116cd501d61e1cd28ac0a9f6370c93012da5d5a6a2f2eeeaf173729b5e3ca95ea0b7a05fba3a904e4f46bc1eeea083b6dae69763158c21c9501cd0c5da0940d75fb501e601ee28fe751075b28f6b69147731ca03ccc1aa34846478c) (l 0xac96d054e566eb9c2e82a59285c1e5417b492c1dbd4763fca722365a6a03fcb2ad91452b5f807385d9577a50b810bbfb281069a56256cbb16ee502dd068312bc4085a089b6ca2dd33ca071a817f95120d14a2d7e9f31c504c9a7ff5443801413a82ff6a99f40bd6290661c32b0c2c2ea2dbc12a8ebbecac968f0ac197669508 0xa0b6a2904865148706e8dadce5188a56bf82949a7fdd5d34b10dd576a924824060d010f411341176b6148317ee410623feace281468e4dd498a6118eacd8a4d3ea2bfe2f42a41f6d7ad520f0ac19b60a516dc438057a156100c9ae72eccab96084581d6868fb428449f56529870d28156ad5e8eb805a39a9432fbab464316a8f 0x33e865fb578d06315018b2a34166ac8ea0cfa4332450206028db4d6d251e16cad8e9c2d6c42d2dc81eaca5070d0c5d064d861b92a08e21478566b68aa72b385ce574259283eaef6a0bfa02db04afdaa4f2f35040de85584104839b170ac19b5a8516dd93a5a904e9d7d3c1ef6a08bac21cd5e8543276d850cbb8281cebfea69e 0x58046c0324550a6ddd147601eec06b9ea90c022eb6175d5022639056a2896ba810f0b2bb23aa86c4ec2119eac24021621829a15d6e6a030f0034473c08386259ab0528a56bf2710728356a3afd52b464d01e490088873f0060a44ad88c2056425dd5645586111104043e80604fa8641809e5baefeb242e7ca0d1abdaf1abc5a8 0x5aea410a479655d1948b19be041d66a906b5fc14a012710728356a3afd52b464d01e49008887672cfc018256c46102b212eeab22ac30c8111104043e80604fb442195bac34840059a09a58ea1fc5b75272a425dd54235cc760446902bf7a84d6b98b015566babadaa04b5153a4431cc580aab0475f321196e24096a28a6827fe 0x6cd7596dca780943aaaec2b443995bac208ed016682696149f3f8a9ca909775508d73b6040afdea135a7300ab6b956a2a72adc5eda802f08c8cb46550c399602b98559aea85ef2b28a8550e7441ad3e0337550a6ddd16d801eec06ae6276108cf54a4d8e60ae923473a3c0d9ee6a031d5456a023e292ea187333d5b614a498e4 0xba8876fa7b00425f968aad5eb5600a0250aebac52a95f59609d64093c04a1f3b416e255afdd651eb36bde16d83b4a8eb8356836b7f5294e277ca5182002426700b9faf08bbbabacb712ef0b6c1da5085dcc15439d174bc12ce2b2501af5e0575d59256455d9506cd97165d508c25fe58d141b7633500eb2757e02de5d5a92fb0 0xb40fd62a7f4c025683541b53fa8c07f8dd28546bb4ab579489d74232d07b6b692dc0b845b454d204040cdafba97f252996298e119a6281272688a61baa5eb141c36954232b25efa94bf040e52ec52dc9aa296652beb14a57ab2452215d083f6f20246e5823070da87a2a80cb052e81de809f0b097d84c0206053652ac52ae31b) (l 0xa60c2e55e517a20105a0078110ac71caac4760535d98af56bc9b494e0664020b4029403bcac71c281fe06033dc2f10b614464222ca5b597625de14464d12c8ca012ea544170affca6a3422d3b55e3d7b4520e345369bfae7ebd52fbea9a24d5758b4b229114d334475d14cf5bcbcaf7f53bd1b4b8d5c5f0f9a0280422f4463d8 0x31d27982a843e813eb72b07a8056819eac4ad97180412015a6101154dd5b09d255a200ad01b629b617ffa2013336ca067a51f803f774a2920c91b33e5d8d495d9f586a6c54a25380416807f865818109dfab8be131a5a2019403042d0bcd54be3961c50c1de3567d5802e6cbb0a9488d9b1f2ea04bc05dbcaaf76a41c74ad32b 0x8b09ba505d42c74d40076f88a06fa0705a004a114a3703ff9f52490722282e685d68286c2aa161980040380b7b9fa864b754594982e156cc510ec4026eb202b3b2578941db763d0140d74a4728eed4a73a08fe68010cb03021030f7fa500bd034d5895b0a467eb718076827c05fb940718a718a6f8af4383e144b6e7a3d5d700 0x44ac92b47a801e82aeb0803dd29fead803bc520a7db6800bee86a3b6c421a7f75a2150c48ca005ba62844110145b06adceb6da8881195cca2234d502ad29ee2dd0e0da9dc2d4c76114f3013b7d86e940e742c77ec3b09ba5511e964f2d64c3229de1c14c27a786a053ba1607ba083a06fa19f0aa033a183946fe2294eb17ce89 0x2a3e2a361c1e6ae3ca015a5aa2a2ea60383c95c95415d821ef0c279cc311526bc0a34a89aed52a1e2a165ab1c0023b91a9b0804340eb52acc23780082d3ca503fc0634a83a14f3cc42a8e218558f4aa0dba0728a507dd00c0257195315ddab7ea04bca23632792a188404fc540c17781e681f6860f56007b725515871fe15cf5 0xcbb140475d94089acd60105a4e7e62f4cab1128418b6fc1990171241e274ca105aa9e3d79054403f162afb81436648d05e3a656c916c8377402180b1501cb8e51194fcd0f20bb9952b2307a8062d55c4ed75717ef75025d26dc37b637503814da117b262802a28f8326809e6d7c52ab57ae428b51d72a4e00c03586550652a46 0xd8715337ba818d0ee76aab8be5986de827e88fb28fcb58d97d601cf3168b5085d0054c316dfa85710190e0438a2ca4c12200a5dab192a9c8adc2dc0bcdbd576101477e7bf548d0080b889452e1c54c88bb2a5ef3144a3b4bb0166618b6fd32a08448030bc602a6025c5789d32a7689c56850827ef1ea1b9a61aa660544010b8f 0xa9b8a4255bb482b0c05d49f82222257a8e9818b5d6f75b5549b7717c193451f005da454a8422bc7abc82cd43ce2cd4cc00e3c484565c5061302a23e8821c5e908c0be41eb09abc808fd44b8be6928fc0a5dab192a9c8adc2dc0bcdbd576101477e7bf54880d69533238028d3495034f1686ec5bb540b56e15620c0097511f0b4) (l 0xfbd5e994562084481ba0182a26a91742f1802f20a6025c5c80821e274ca5d32015473b68ba6442a8666bf910fbe436c445d8a07a812bc7af20ae71045bb1444153f138d8f8f5e35790573879158153953b425e6cbc1a974a61c94a179b37aa0421708ed0e2d025d26de1c5e2931a291b1f47fd2f4ca598ac4108903740301234 0xc06aedaaae2fc52a027897b18c18f573c0c9e624a0fba069ae329440174c3d3283ceaa5f34bcdaddabe1e20f11e456e165c52a1c7ab9c7ad61c58f0e824913d4d895ce56d201ee6c54504553cab3954b1748f19100a5844387e701e95291d181841066fa241935c5f78b349437b79a027ec6ea89bdab45af50b68a3cff4a09e 0xf41e340ffe4177a54403f062183a0afb0e28b4a7e406b4332376a7858d0823a65082de908c0be5f0b07ac26a3924847e83c681fe41de966351f8a1852e8a4a980206f7ea5caad8b11715b4032d0842100c796a71a351553226e9f444a108498562c5579c32370ba228206dae80e796a2992402792a07ff4ca8120e8b516dc0ad 0xf6be7cfa972a182b8ea6405c490789d42f4ca105bc7af20ae73bd53cb080e8de9940e0ac410f5ab82b30282be9a1e186c35744578d503ed8a5430704c38b01e641694689f9d328416bd4e3d6605dbd603291d32f46820cdf08b8be00ba6405c490789d42f4ca105a035d7faab497144229de141134720726350a5d0081928c23 0x480a781235625c75b162a9031e42b04834312028658b6f71a1096eab8be11ba8ebd22ad1f9aa0278e42c70c7d05cd885654594d40302d5f2218076be7c7286595570416f3ea0d3a08faba220888270b9e4962c598d51043ea600574221ea3a77cab8829070007fae24032ec014eb08fe95cf400ba01b85796a0710345a830683 0x19771a1096eab8bf18aa1cb48af9aa8eb82d6907ae5068d076d7ccc150e14860157064c2558c430ba01532b4519cd2430535cb2991fc128856800c9a17835e895100fc50c2b74e2057ae1a841af41b349af028df2158241c62a2db864e82fec48b772955f155b0a092bdad014d10ce0945231e8966b5408fc50c2b741af6980a 0xbd551042209c72ea87b932806730b342b080f0d7cd7c85105232a66f882bc8501888b844924f31a503cd73941b349af608b6e193a0bfb1229cc04540672ebcb2956b730a282023e2acea18733505bb96e25d72eeeae2203291d199be31c75e0629b910c422f7c85445fae548845ef44a0d7a0d9a4d79441af7034c818608b6e 0x12fcc502b6e5d4a816688beb0a8d083d97c04846ea3aeeb206d131b4b365d1f75769400d8a9fcc2ca0110399b4bd12f12b202e00a191a4ca08bd2ade8015b256c55f657e54dac2335f857e967c59f5584526be428346843683b6982a1c2b9ebff2ad000ce48d465d0c3997a2dd0a882110ad38050bdcd2733965725191fc12f1) (l 0xb83aa3afac2a7a9d65b7abd42f8e2fa68bfb52b1602be2b0ee914d2040e096020c3cc54d57802b0603101630456d22a88b933b369e422342afe82b8ebe1d5d07942297c05cabcc5010d62be7d70750e17ea846ead7e01c294abd921521022015b7ec02be2aeee3096ee23e917d849aa52bf314ab99215c1284406159937ef73 0x8d42695b89011301176c62b0e40a0f4eaef2ad40135008e10517306eea027f64a01ef4a01ebd4124d7ef0b18a959715930b0fbe2dc0bbb29d80f542a0445d79b15b94c625756a0d8abe8adca6304f0ac7ab8638bd22d5e9cd5063d5a9fca502aee1d5d073ea0dac1d42134382d7fffa840e9170a5e694a87febe528e282274 0xbd14526a432be256e55f6d79c01c20e9b596d6705f3953e4059d4c089417a1482834c5bc965802468c593c0d851dfcf6940e00452f68159f054b282bd108a8276b9ca213f2e2fc74a841f3ec2f6aa0b0047982c765b01ce7159694030d0d067d8b54430a829073d08a50803dad7429f6aa0114828347504dd00e2c504ec82b36 0xdaf95b991b28adbb8e5ba94565b6a0150d803edb195b3125fa7ac6eb1a2de82b5e49940373226b7202a10eed416305db01ce775981435b41b76335079d20d4ca035a04fd41656ac292b4e1895a3460a2916205dba828076c87dd5a7d4030a851a9540674be5c2d6255889403ce3b95e8941211077d018cc00201c076d9c97505 0x3086d3a9ea052b8eb9d22489225db2b864fd5cc9200f234444efd7bd5099de997a750480e6d50a9fa099d078cc04223ab3d15bf7c4ae74d009222c1016e64e2b3a2a671a222064523114b0a6defd41e716ba93bd501d48316dce25d8ae2ff4cbd3aceea390d8d06fd8d544307bd013d1e075e85ce80775a813f1e285434944ad 0x553e4598d10a4141a8ad98a75a8306a1047940af86150f36c202f60bd3a48b34610ae78894290506a0a71062c147415f41ab72a5ec941f3436b438763652c818ebbea05dc05cc272680572c8ca39943002986c1c35527019d32f48a09aa16fa502de02d613925fb68023a2182950c060c7a659dd47201dd6a0f7a027a3cf715a 0x390a43897fafc2a512bae02eeb751b2a2210747a80d3094d48712f15e7841c4941261f84b23a8bae772f6cbd628756cf8a060375c4941174220dda51fcea1912961f094765b059123acf4a21299bf1729c6027cf2a102bc6a219a142c70ddd074d8e94f320a85448a67320183ea143b33ade0a574d6b2c205a829352195af0fa 0x54448f057ac579c2727715b480bf8af1829f371d6a404a622e04158153bc5adcf0968e53b96d75175fb651486566d38756cf8a2b2db5042ec606014749d5c495dc4030c05fc577df989c84415db48737adaea2927246d384d68e6e640dda4d6c3289f84be7adb059123aa10479422cf4a66f810ed5aa0dda4300b7b12504e041) (l 0xa37b9564e6b52bee08875e9946a847120148ea171c8c035dcc1413e8a853ef70b352f1ab01ec4a190ba4191b79af70a100037a2e85c63ab5475e96457cc1e38183280b82502466808b3145ebd67e5edd614582960d50a0d2bde02563980dda3c11b4713e15149b2a220ac02d68094e20376a5ebc25175c14749d5c496102d436 0x895717de659614b215ff010ff1ac98a1d9b562b462ebc78beb28566812e01ef55039bd4625da7d169759eb16d652a57ec210266e88d57e3a9d084c322e25053ba80c3a405d917635ba90b6a7d4973c05290193a82b3fca32f578d417f40209ba526e9aac3218491806da0bfb098041686181fed9884430062855a057ee5f4942 0xff17622c0e9cb2f1030e838cd5415f42df5e958fd4326c3968bbe5072d0ecd41de3c5a2568550d964c500ff250c8df5942b3404f64f6654380c7a0902434b018ae72ed0536d589e8062d75ab500c3b9aa85be83a6bd2b1facb0a09f115e65a019aa864ea10560bdbb3286eeedcbd4394788af3a8850770e2d077d14884430062 0xf0fcd4f654297f35470193a507cf28ba41904a238918193a7b2867e8063903bc42d0c514b282c6eb8da81838e715ba9604b94973e052f1025c272f5186110cb02b290190422189617c457995e9576d73550e8dea0f1c42a0bdbb32ca68ba4700420bfa0c7a96a0c995aedca4dedc30c88443006394039e83a68193426063c57a 0x70db5f2a994238d712025c96b8d9018baa12180b95530f7152fd24e80cbae3d1e18a497b10a4774b715fd170c524b16dc2d5009792081ef09868e88581581de8981c6ce39528dd73c0e72500c39741eb63f5f314be4962c74a8628c596165255a9c32c42018a21422b422be0929b266be893ca2e91d084c82e20e024e9305d1a 0x6d97d40ff4a0f0d3d911434b40e052a01d66a119a59c1d713505ed77d7275350e1fccb994b9420a4750030ec3154140b6c5c54236b5db15597fd54e8065efc4a222c52b44a83368241bb5132cc0e04ea01a8483cb7cc58e5409fc754c14582c2da4b80f29eb848016b8253d950c92d71b032f42bf76a574d720b14ad12a0cdb8 0xb24abd2b79bdaa068cd22c615323c6a0c019b41c2c69ae38a80cfa7a49ca0d1a0bba0bda0b5a1d7a103b232827e844088d7855c558b2819b79ca651c3f3d7155039d765278863b557f6500df803dd085d168010335c4c9847d2e2aa073aeca4f10c76aafeca014c777e0f4407ba10ba19af9eb899d0519522ad951c41c0dcd10 0x864e200a11fb940209f4d433fe28845ac14f5e659593b207133075545097410a1c0d728402b6ff8a584d76a076d0efd085d47088be25ab587f6822e941e5983ee9862991d6575f5157c146e0702f500c24b4a21c5b5caf5090d13feafc2b5527a54412528e71a579540d593c41b12c42f258d7f8ce0583c069d0cbe32af22d00))
(n (l 0x481caf14a3700d42111b26a9d08c541bb70f5c6d419b5e75cb9410371b521d232e119bed7b9ffab6e2df8044d1680103a548c96b5d2b5c44940d7b5351337e82d0800ad2cee01d0a095e65a1142235b87f555eb57bd79adf158c55f4506ed0e6d088e601ff0b1ad2152c5872e36af32d04a097ad6f37bd436b4d0ff4d433fe28 0x4a8214d735b5219161b38624ba65b72b090d2c2e3fbd705b12d8d0e06b93d22b5a160c7a650307b504160e12c024686cab1b50975092865e96602071d7d14d0f0f2d087d93169550f4d07fd28dcc3048c621f996aa22008ad93d4c25f2f6553955f123acfeab1097d3cfe2a06cc2c2f614e83e4b1a2838e874ea8c4b008da010 0x84a041ac90c1e3af0307ed44e5aab57802e946ff4aac73428b6f24ac5aa06042c3d7422b64f509ad48b26e2f8468252c9faad54b31002c9fd0b5528150490228396eacb560974589c01035e3013e8a1d7b3d2ac30e81e43aabb9000e96234f4ff156024b4864d2a08899021493ba67b70fb35f6144979e95618740f28a5161f3 0xa6540c146f282975806e2f9c60109bd4cd06ad12c823dbf928247dd6085076d0eed00fd2b55023765252c76fed4b1b9532c663d059016fec17f7571089cb556af381c0addeb1c549d532bf12c5e4c10fce8c36f40dba53438e1ef2bf9282482141db71c58114b20026aa7d2ac07c0aa1c94c0db85ad1c5fd952052c56565cca5 0xfc2c12b12283be877efd4a09aa811db29aa1cde9653014d0484e6ffc54d360d7c12b1d283bea980c3dfe17fc5fbd4b238e05de80dd80dfabe005ea12b2300cfcb94031b1d514174c17d01bb164363c019d01ed008de996c855a9e03291d1a1ce054b1f89dda382736063a001a38ec1bfb2145b70d9512af9a885da5b47172884 0x23f654560bd8b107da7540378c04a19431412372f5d10072d4421c0d73585981415d837696a8bc4593c01b50a305a730308133b2da83847008fa19dba5afa6a137a139a13ba0a5bf62ac8a154b2587601c4b907c6846eb05882ed36a01c00a5f208c730eed04ca4ae1d8101c735c0386d5d491d994f6b6cbfeac2047f7f35048 0xf701c4cc07d7c807961cf0918a076d04cd8891d051964a81def9ae84f1d0389980fa95d03cb0e78408903b68266965b1d051964a81de8d6595daf2a210306e88039648b9510bdb08c735abd794594c073c2120336103a3826835c009dd69433b411b6ee5435415344a08ce84de80402b4767dcab203c36875cc8240e25c83eb4 0x849e850ebf2a811716dc5e60b5bf3aaf8d8b343c725f208c7312823fa0712e4201a12bac1621bb51a80631023c043476486027fe8ab21b382143db49346ac865a501dd0add4494b27feae10addf65428b606564e8b56b82f2c8c025962ad5e56a09fa09da9560f1ade3e4516801013772a565967ca0efa2d00201c80d5f35d09) (l 0x3d17944a54c0074b265eba1a8bca2541cb5b2859e010498593d4541c3f6a0fa9b80f21797f89d503b6cd0a11ca819b85770acb24b00fd1811aaa540024d71e3bc1646341f95f9972f53281d9a127a2170fe755f18c2850ef2449766bb39636a0d5a291b3614fafeae54cbd41ab6667c8c39f707035c00fdd8141336f6226a6d3 0xc6979c53ad012bed6882615715c0850700c00e99fb5cbd7e85e818c2fa2aeca0600a9afda8041c0b4008072ce5a8d7d3503fc632c9267d25c61774008e81cb396a35f4d416fbc549c012dfa57f6520c984b1d1ea01cc5155111df4166c504f10079dcbd5114599c598c4180f6857e965f26bb191ed2505ad16dc126138f2f509 0x717ef35098dde1b1a07f867a05111a4283abe1afb0a030045091df5d4bf5e1a84c021860700ff3d021fbd5e04b4b52aa93fea2f88a0b7868e86a6d2ab3928fc98940cf136d5a0a18a43d765d500ec3ed2fb2b54aa36bf1a88be8e40a18bc180bc90b4a032f9992a255e00301b59616a35a9d5195115d016ecf9732540ac73ec5 0x302a7cc8c70b35af14ef2c814c028689b7039230c795c5f2d9088048040efd061ebad4aa2c283ab69a0d8d03ffc35f61449b55305f65f3a44b0a7a00618003be18d11ff6142207250d230c797d852a1f8a877e8888055f0d7d851e9190170030f4054ee2bf482f88c34150316585008ad2f44062f38a5f00ed80eb8bf408aa30 0x19df657aa640b55a80d6a3aae2ff34bd12d6872b179a528242cde85172b5cdd40674b2401ce1406b51d5879c2a377374e035f596ab5b5d7d859d1549f939ff2ac74ba88cefb6b44a927880c7a529789207566405c007205a9540631c7801afbf8afdead927e095edd5a2601db7aa03c60efd4ed1502715a0be748961578034a0 0x6aa93e1b3a91afbcbe62819eb42ae550c7e0a593a3d4733d286e6807a19a97e25f856b15fad447f4f2c1950fb17df5d4140f38a35f52b905110086967b5e48b3b8ae403a86597cd195e64aea01fa9232350d9da697df5fa14473404f7340036e26ae530bdc0417a8a0f2fd2a923aa644b690121673164812248f9d41842e9530 0x5d015583092004b6465ab5549fbb85a1d9a0057405b402743df53b5f6a9502715a03221f2d7e0554c3acb418b3fa2ef019075faeb21022774bf4acc0a1efb7a2fd89ea2137dc297cd257a44c0a7a124230c995c5f94007ac30a2c8049b46a82dfd42964ba088d41493e5afc0aa982aa9220c63c03d63d0590093416f30cc4b5 0x8cd97fa5ca9dc173ba022b67c526dc93de86b06a930949f0897cbfb556d4839a5445342a740d5039702807c1ad57e55a8c08fcbd72c568c9c024d008d58ea159b97e0549d448f532b5607bc8a0120476c40aa92c90526dc280e5bab592fc4aa2ab80a22d45642256bd756f563584401938c77d6a4a0196943c3413fb13d411db) (l 0xb1b3a5af9ea013fc545572751193c08396675ac9403e4fe0a249bf0aa87d050dedd616b351f80110cdebba19c5d6a8462f343500eaea09a4d420366e03e85e4b1ca80e0231a8b9ee0ce2a4eb2ffa5328a301c0d0488cb2eb5774033682de2dec72c7c3c6543fc0bcb6f59b99b2e54ee107a8405cee89b82f283d7fc22cbb7a83 0xd35d5ad273cafa0a1fba5e32e5189a4e0f4c553d56c26cffd7fb5ff572631cb085a2d402fc11901709b1785f0b10265b45ab001c35650e9d5afc39b43974184c75bafe2a94a892efc4be9287fe9065f257566b5369cb65d7a8d8110a1601f45437f40303d7e755487d6a86269bacad68a3f0133828a438b6a35103de8a245e06 0x26fbae2d6ea1cbac9d4cb710122f0d0e63010e44902c6815b0b51e48bc1a4d3567e5e835754db6a7ad845b0b91364c7522fc6bf428806906285ad903ef7fc5102d0e6d13ad03c64a9449b67e131bae156203ba0829b4e5d2b45160c71e00006ffcb25689dea802af28826cd8a01f6543d696b55f4d47e0446338ab708444012 0x64a51e0f50555156c3c0a930312a2bf92d880e1ad2876ead7fa9acd4b896bc0934a62501c4b4789ff041017e83098c3fb543f596985045df8b2753a9b4fd9afaaa1c7a09afd6baead70a22002111f93a2fcca96afeaa253b5dab245249d2173b5b889233400de80fe8096a76890502ba428040cffcc465092cd6b27ad6cbe945 0x42d1e480302100007f4cca03daa60403444570a36142c3a74005369c9357b20636043a045a02ba09a2b2e83e022c9d34a21d7d7d85ae95431f8b18e41552cb061d1b54a88e6858ececbf6ad7abfbaa5ea257bf42b65e046f2a34eed504ae540c9ac57f9adf00e1ada873e828b4caa8ca5008880bb4e2e1f5eb49cfabea2880ee 0xd46040d2337f6ad7c2d3ed2d5329829b0e88a9094b4d9227d2973e530901fb44ea99095dfb5412022e858fa5a80c147c39b7f8512cdbbd443568a819fb9ba70b2ca6b552fdcb5f29759c601802b43a896a4201f766cb056e80c203299943f3547485a03e6cd1783d4944b45a5c1d20605a4c06201fd9080325c97bad41056a3a 0xfe2d5e2d5627f65a9c9ea27b601ad9b2ad0940356352819e8856b462c03af7f25b6b147c02090e9dab5448342d767a5b056ab52eb38c030117fb512fdfb968a5bc96f8088aa95caf60508867f157cde4a061a069b2e2f65772488242c95fa9c6012fd8b442f62a22002097488f6859ecf0a37addc30901fb66801fd023d016d2 0x21ddbfa2fe6b61affaa263b56a9759c60180cab18a61357aa7a92299fcd6ac506363e03377334516a04fa5d671885680d5ea6035a0100c055b09603aca998b2a2f90a0cecbe6b2a312ef05acc087bf82bd04953dc041075a64180c79b2bd4361dc875446099ad52b6a2937ffb12b528011340cb761540b8ae113f951c17f0503) (l 0xd08e7f5d197535d9d4c257123252d6e026d02ad01dd00fe79b2e45c3ab2d2d62a042db0a612d154206a4b1531e57c038db886d3c5aa133b39745a9e7525cf94a2090dac2c7d9950221ab5d5455701445b1ac844ad7d2adeac6b088032718efad917f62441c52f8a1798b41c5f95943b74025d06ac18de68d4c09f406f4123e04 0x7e05039d48c3c773e558f07ae2ac0ab63bc024ebc0b500189d06ccb49ae45757fc52e7f12ff6126842b54c4a01ab10fd04101de83098ec7506cdb697e15369c62010efdee97f85ee56f85033fe2508e8af6951103e1e30483ea1958cbace3ac16b1524a72a003bf92feea26bb290f2dacd403029449b42ef6805569efa82404d 0x62a58ad77a50cad21d4c35caa8076bc0b114e8007e81c9354031a54317428340b598d67e500896a4201f7680b056e816203296943c7547485a03e6cf9783d7144b45afc1d20600629080325c97ba82b51d2169d0145004b4a051aa622f550b10ad26766d397424d5ec86ac18dea61e7a057a059a03fb7c22d765194a0110da25 0x4a4cf988920458ae019d5899402f54401be822ee64b99abc4ab3d0c4bb5d8764a28f8089484402d60203095d488366f4aaf22757856c0b3189768a3ed40a4db859e986b965b4dc5fa495ae712a171a66f8040e3403f42e3c038c8853a0021a0724e500c6a50c6d0316645023c07346e050ec66b62ad6ab3fa82402b7537caa75 0xecd4565010d01dd5090b0a21fa1dba1e7aa965a2004d005d0ccdad94030c7d08d26a0138c0d5151d2c94f2c58a04ba09080008b7e5521696a94374740fe144df7f55a9d00880df4803876b12857aa123a5b0d97ae5ca216a420111000406b582561b37a589d5e15b02c58acea805ea40037d045d70113a8476a88d0c4bb5d876 0xc3d76965db1434740cf089c6233b40ad72a01820bb6a864533b0063142f0029a025b40288c6856e838be919c038d0eb0605b2dba00eb563add6945139dfe943cf76b504864005bde2049c03209204c08b54d5010584e34847760216c0c58bc4081c5b1c070c5ea17366500e3416f5196a20e040e867cc1ae0380aadea1c4299c 0x15a840e8626830d91548413ba3aa265c9edda894601d6df4804415fa403de2bc081d061b22baeb32031440010782d76bac24b425344ab430346ad8636981e4cf895826a42e19f3078d9b0ec4a0712d6ec3fb4673b659ad0758096994070a30361a857915a840e830d915c303bd05bc0e01e6df0a2db809eaf8337c2df7575717 0x2ef5415fa942fa4075a5b5c647ce581deb860e02e1f8f1143334a8050eedca2160106f5118d2da603ae2d9e14bef34231bbd6377806ec447ec3afc350b809117d14c9312bfe57fc5fe97fd5118df0d76454fd42e220112d082d7694315320803c6810782d760e0496a7ea255a181a15bb5ea011520a4002836d60096e34a25db) (l 0x3fa88aea928444f72ee021702168c29c324ffe5e4ba7520f4504bb32abce590125a616ab5dbd759505bc2e75c5f0f7ddb96d2550540274020978c4bb430f452392ed0176857696404805ab275d29608c8036e8a8968021318093516db59aa6c0062f8628017a35622fa3fa015d013d1151b6a31ad4c53f642d13020d025df0dd 0x9b86086d572927ae2e2ebb92b8be087a1d601ffd7c209c0d42372aa88a019b6aa8643eb69b578c4c7431b771520946fe505cd108060aa830041d2dbe045d9700d6673c75b901d6a529715f01135a350d94cebb3ad78a09ad0ca410f8d00ad5097fd54a019070170fc78ca543705e4895867ff5e4ecca07da173c550eb0f8017b 0xaaa357a9bdc039d717eee16ef16eb005b150fed03ad028d02dd08b2758a8e77552cd3ca201b60a8060c29a41118b73a6b59b551cb3120697c4175131d0c7da294c204fb23281ce8259318d80a1fba01fa51aa694b8043ebad44811bdd414051af202a687c7204dfa92b7c56427b9773bd40d7cb010ba5c0d58c28b718b257cae 0x1b0071d16b61ad1aa213a1e7a20daa4a842eed8a093c8060d2822e824fcbcf8692013d029d0b8372d25b0968c54d9402f4398d485ec882680868426ed6a01388060ca824a81b8a1338c24a83ff5e802231cc8645a723d5891a9a82712c2624aa7f57a006da032b3017c18590810db5f526fc4cb43234934027a31a44c17f5685 0xaa31ad4c0eb40f7513031d101d4e1a80d655568003ae5c00868e4137442f458f663081f7850e121abeea0164eb55048846a96a1eba10fbb728668f544d8aa01838a07ba0934398f6d5529421b7d21140b2601b1160403bec9a8d87a06298300574077445431a038d44c0ab40bf43ff7d079ab8302e02368916840e8037650e00 0x299c55f88ca0266804113829f4501dce117bf5b4c3354216da864b43a68c149f2bed4e28b7d8b7bb72e1e031e0adae18060fac52b6e0c1462a2de652d5d49dd42d7800ee210bb75267c0853a04b2de81614faa175b1d288403001826dd50d3d1d87183ca7623e5e316af5f3ae6ca8bba9297207c39916cd39120043405f5004d 0xa1116b9cd05fe81e682768643544420aad148280ee6c8ef16d3267c52e9c510e8625013f45d43b3d3f7969e51713cab383c88e82f0027d8b16fd4723ed5cf17301d82c56945b8b5afc3236aa510d085bca15036526fccdf0e4d14a3c154d26bac16cf58e1754500c62259b48a9c604daf02dc508d4022800937c1504826e844a 0x140771085bcab27aa6496506c034e28845ac13f45d43b3d3f7969e57950b89e459c0020206827e813e910b7eafb57f05cc0762e2d6bf4f901fec66b005fca28496090bfda794097451754e1d8148280ee092ecc6392cf17bc554942a06ca4cf81cbed02de822b5b81407708b5ee543606aa7342902ff7be51bbd532836d5609d) (l 0xb70c1c50e4d024d00c88ae27815c27d10b839364e18726807141703255d30ab2f900319011ed34a07db1eaa5c289c92f20bf92a407609bec22f875f356e2ce3095451f48210281b356ab21a8dea01848a280b7fbbe50080454c03f40e36770286cef97b95bed022b02dedb822d43602e6df8b00466a8a5fc53817fa3163778a4 0xfc143a74a20b6bf552e1629d0e6b252f2ebc19b4e60a7c8401365cd2da4a9c6c117aae5ba944970e0d0889490d6b25ae14620347cee75153d55d56bf14fda014c35d92933e0a9a7b20b9d7285eed36a212cd2ca71840e057af02e1500c2850087c32c5fc920172b9047ea081a53a024d9215aa72aa132924097410b45b460a9e 0xecd1cdd39d87668e4e256145ae13edab402986bb255afc43db9452745375aa5539c52e000494e8148a2c2751202827b90d7d3915684074e80586c0ddd10ea355f9a0af208d996120482abf173a98970ac7a75640548196390482abf1a63f4e5550770a0da10159a1d3a09027d044d29141075aae7ae1328762dae88046ca254c 0xcc003ba291775516147cb21afa722a86ee9a1f51a804e8172abe4042d2005ca319104bf9670b5969d59014b87929408cca629054806f0bcd2901b34cf820ee19da522b55829ecf5c2650ec5b5d1008d944e4d7f55b596405009829f2100e696d2570d3655c2892e252b251880d2e7516b337c38342321a8c4129cb280c6a75b0 0x78aadaa3c15dd135d0a8193ab1daaa4cf81c0700b1a41e28a01d25864684d68b6e71858baea9e43b7411fae63cc98e12402ed0476008030f400615a9c5e45b6abca816d8b8b387e4a0139950082b6823e91eabe2fd5f8afeeba22876b980ec6dea019c61503d5046e158dd6d44cf42a534b500c2dfcd4ec3185eb44c48b40206 0xfbeb5b98dc18e018685aa81e0569854d14123b815a00013d0a9854e009ba9030b76c54d169b50081fb54dc27018df894760880dd7365057dc01002682c0c2ddb14121a8a0a079112462cc555d2dfe8162102e2ec01171376a815f45a66ca07fd3aa8f057744d75c27a28515385a028f4520a03150e4922fc55bfd02c06b7ff2e 0x70a2300ff142f5df943275225c6cd8a08bd078d03835630037b742dcaa092cbe1b831c00819e818ea26bd6227a251a063a0118e534b72af06a9b2d3aa0100299780d68ec31565406f6e3adb94f35eadbca2eabce4a51cfea50d8035a063a01016b483c5943bf4533438f45b704d52a1938c52103ebea01a269f50b95e6449011 0xaad6ac5e8c0878594065c19da19fb78a9a1f0995ca82a120d00c345de5572b1ade8a26dbdfaaccb835ce1fdac988b918ce5171024f19ca01ce0065a573afc0b7dde556af531172b835bf954c009004b8065a632208c0117f38c335088c4bc552065892d57e34ca1016dab0aef0a5c7d252f02a1d9ae1a5c209cdaffaa650ba44) (l 0x85e9079094548b53ad628b9b80859e845ccd80ab41c6af8eb852ee5558c718a6f8a5cbdd005ad9353a89fe86ca047a043af3ad0fea5000d288071a17fbc22d58a2ca5f171b2e833f6f2560ac8a26fa7186aa4a00ed81298bf418fa1f0847d2a422aa649623fa44f80fe810e9e40685fa2e562e4effd40074cf52b5144e117835 0x40ff341c42dc61a7a2ced39f03cd0f1dc506e208d4ca1748895ba50566871e87c68afea6e9aae132c14c303fc805759a0ac152011c0d3de894b9d81a144026d006d7612d7d404ac22fe15b8b709f955343c1c06b6a9416bd038167a377832e90790a8b6ef9efca01b86aa5142d38c39540945e85c7ae14bc158a01deb6450743 0x78040ccd0f84209304b628b7a1ac85974707deabfe0c9a59aa77b5a140c37a00126b248ba1809b459342af41a07c2e7e65ffe05001d59921c98011c03bd9a5628201c4aa40aeb209e3a86f68026d60a18382ae82b68326924ca3545189008e72030d056682573d280c343e36b0526bc825c4c88554c92c1934b05125d174db35 0xff7a9e0024d068a1a039054e79032215282d7a377ad0a061b7ca85c13bd022de800d3a8514ed40975aa08cdbeaa52b7f5a1061a9497c5585d710a163a29056d064d1c880697530006c988ba79b6f35156642e2049ef19738244ae748974b30045fc15b4a752daf50a1f5a411897ba935fafa859ef40a596a12019d488079a68 0x151b042022fef55a1c0e4a1a9455cacf21e0068d9f4ea72178712a910a21a0e2140f36b151657645f179decbf7aa848ead3cda8fe68780404928e91532a70b015f728b96bbcb12de858506c720a3b2d36ab84bc34384b08e0681338131938431228f6030765af8bc05cb4babb38604812f80f44a06c066690808b011d2a8d9ad 0x1da2b3a1e1a153806697e83777045c3aa042a8827aa6051b9ea8ec0cede4d77356f0a6a0abd0d2de1d7dac19b6fc68aa0705a646a159a2dbc2682a30c49f4030ed43f3435f6b650187a003f404b7014ef29d89c2c2836084244172d44807131d9578047034099c098c5d6c31228f7d8a0183b2a44af8bc012fb3860489401eaf 0xe8a0f1b8314041d03fd029dcf947607ce84c2191a8b95440019f5da72887545a187407da05a955724837b6544401d47bc0b5d8ad019f070e8646863ef05994068d5181839ecad46a857839814681fe83820c56b43c7482c57342b745b70086c6d5aa28ba71878a99add443089a426550a27da023b7a2559c9a8d80ceddcd4020 0xca357756898926ac7a9af583068276829e891e89c68f489a72cb7b283c6e0c5010f410740ab40af476600538ea1c1562d78cb4238b505bd9514c22eac6bbcfd396d7fa503360d891010741ab4830ffd160de954b2c5b70082443ae5442a9081cf2718a3ed5eb73a8061f2c256004cead6aa5ab145036ad5008253a3d2269ca2d) (l 0xf41a366f3a012d2806997880334027402f402b439b5536002c7b29d84a0d7a0bba195a6838f5add5037186d686eea38e0e193ba554a5b4a10fa01880a010bad06cde155f38cb509a9638504800daa97a91d8630292934079242cc571b1d385ad885a407ae0d44a745fb56bf9f9cb04302bdbed47b55f0dc18a021e820e81aedf 0x9acc92030d16edbc130a834488a9f26a0dda017a91341c92b009bd4bb18ae79a9672500882682454f4624bcb80ada6b5b2a38e110bdd06fdcad5f35296eaf10a1910cc4baf81e75801c82c8e182de824948b26964186d05adb494124c0b382f60bc18466550f8420139970409bc16386506bd16b280b7a815e826b32480b745a 0x7da03fa065a069a2e5a550f21e0bc00d1b3e998f13803beaa6027a69f2ea01fba188468096808e980ac00d072cb7ba827b06c972cba0e1d0e2d52970a847680797287269a1e1ddbd1a86e688eaf9f18b5d28e6a38ba9061920bdc0410046a701894502ece04eefe94060249a143e10804e65c1026f248e2541bb45ac122e4a0 0x5a01896a219bbe2874682de1cfb7164ef45b1978a59c97e953b80b3b2c08b40a377b57209c2f2534b792892a5dbd82a9b5027f06fb4e00f1a17fbb32908bc936287c00b9024c1037495f8b54de74f40bb59e60156816682624128e7969b44a0625791383900cc2f706b970f701df4615782dc4a11da0182de92023c72895aeca 0x2ae4138302b7ba89ca5ddd84ae354143b0750604d5df970359a016d282c049dca8126937b04efaa8f2f372a8b76fcca7705e177348606faa98346f65b7cb084bf2924458091c08ed8422488b3bc78c4e0e40330bddc6624bc5ae0ea0c29c851f941f329dc4f760a0dbfad86a981be81c6ca783207bd1850071c5c754b25cca12 0x2d18809ed6961b29b56a65c416e257cf395471ca391290671b15523cba8a4ba95afed8564d337dacecbd4af12a04fa053a5027a5e757dac0fb57a4feb91a964d0d98bb928cae86c54e7d5049d22e108bbd89222cf19914cbfbc005c60243677ab3eae0c8b203fedd4a12da27a8caee3ea0d9ac9df0a0b78346844336528886d4 0x2de0dfa010484441f443b35432b77152117927750f8e40b2097a913e2d530f8f41e601ae81be986245daa133a01b88e4a3a9520835cb87b8105a30a05bfb959e552402460541277bf503fd17dd9a94f21e0bc13828346ccbbf80dfb0a4082083d014de895227c5aa64901ad341d0ad92bdcacfcb3cad02a79113d01fd40b0016 0x9c8d009222cea14645a9d6a351eba9941c7453c2289deec6ee5075d074d64efc544c26b542271ba9a7fb068d0080629a82406bda0143bb57a01f6aa615a4fb628a891e3026756a1920b8c028d2f162f0eea96244eebc52c7ea0c025e16b9e5158d4909189ce8b868a3e5e0daa2f2cc190d5d00a105a30a07dd2c8292ddab9128))
(n (l 0x6429a1fd5778285db0d1c677753c99642c4eb416fe6944f77820efa0edac9dfca0aba27da0d5a89844273562018aaa09025179b00286245e5cf40084e437c028b5be9ee03ae82a689ee834e84de8a8b52289e6df581cebcc072d4900edac9aa4137eaf56bb900828f1793366ab20396de877d454ba105681435c6028b178f668 0x5c89f6dfea018acbc90253d00052fce6d7b05beb0095480eb4b044a3ac57983d752ad4ca0e7a921ee1e43c13e2f060a813fba45073d989502b54ae24a0cba687a81b05f604a7a000a5f9cdaa88bb0500954bae570bbeb2f3e2b901d6c48251d62bcca954b20e7a582490f70f21e09f1780c3d22d98b27ad02a1b2aa541434635 0xee04a018b5e8606847c2718b2a713ab5d480b15f5b1957802e68b2a1613a4f6a2afaa1827685416ad147c57f4575e8b0ca265a01a9d544408aebd451402fb0b0a5413014db2ef591df415a1198f2a65aa55c603a6e16ba258fd01e724813dd078d174d10bd147c14f73408768a80422357a9a260efa0d7a277a1964c2776f15 0x12101e814961d90a0b9a656dc3135108dee15184077c4900c34d2626a010a82d9b8b28ec361c120a1a32289a684268c8bc1d8f32a1dfa0104235c3e9d437f446b6e945e8c05ed7e284cca168140773f85c0b18b470211be4288c6b10a301a19fa6d381cb2166f505cdb9d5b802c031d1a0d9f56d3478315a24bf14a2c5a0b78a 0xb6eeeae6554b40decc55950bd5bac5085d9c54761a2a5e9c0a7a823fa78b28b8e9a1fc6a8f015cd0a82d9bc528b168a3e1bfa818b8a7120fdd6a8a70b40a43b9f729c418b0efd0f5d2210a4d91f72f90a8e27d542037382c032d029d62144a042eac7a0a82433f42a0b669b4e2ea015d108d193d194d6abf8b54c17dde2a7d60 0x2d58a46eb0905bd05ddb4857a858b00810523789500fd20a3a26ba2b5aa1823e8ec16cd0c808685cb354e3169403119c40efd3454023bab99552d037b315654e2d445f5e1d62d90b38ae26a102e631c2f662f5e7792309e644900200be9a4450011915b3d003bf4e2018e2d7ac5dbd449580202ed02ad078490162d3e10ba418 0x3a55806580a5c1600cf422db83148882f6b4400a6c16ed011d147c51f458f58a5052d0b826da10db3970995e80c9aec58620edd211c02783135d408be88c6829307ea651465a8309cc03474bddaef5361430b446f4c773d95baa0e39234c0c5d14dd136d10adf29414b446b46077aae7f5125c03f8884e316d6ce50497b732c9 0x8eb18a0a9a1704e367557ad0d45380e18e5cd2c5018a200522880ef9aa401904ed0b54f5a168a70c235411cd11dd26bcbe18bdfaa5479a7cfc9431b40205bac62964a0c1a2502274830d3d177d10dd198dbc55aaeb2cda50c4d00c43355316de93f8b04800a3138c5d5b414320e0bc5e5a8776dc2b402ac4a01fb6529e8060d) (l 0x402418ca8f03d1672f58a8114b513ad413c93b914d871d82e3aafbe30a17022b40db4aa77abd928071850b8650187546198be806da0e372103be50cfd9dd7b258487b68876f7cbd5a8636abee0c5a07083d1d683516ddc3120d11cd125c03168d38c5f5b4945370af4aa8182482012e30a813bd5ea9406f5645408bc38c5088 0xc9a26efaf54501e9a49dcea2d6afb8b56952a25023b4830e8dea1503123dacb19ddbe94fac5b7111d19cda4d5305f61110daaa4138c52b408f0c9da194207c2d4031894055175d2cd9eb955b99a1cc64e002088858b4bc009e81b6819e9542a1deaef4e997b253a0a7a04ad1e00c5a7a1b8006ce5c654be3843b7be5162d111 0x17f88268f004826c8a82ce888e896eaa60ffa090b2327a5a8b2ea768201204518e28f0f5968af5ebcf102009f3701d82e9a827ff5dcebd4a80b680be85c01170420172abb40f4d0ebd064d07d0381a8071b53a3cc200bf6cf4a227bd4af6aa0a6c27ac4167859e94204f0a27aa49029b0382810f02f96147c80725f36b950f64 0x6b79450a82eda032b24a25db9aa804c278a8a0b1a805b15d4ae140bfd01760b14ca118bc2f0555c558971c5018dc695b20b2eb70638f018a0a6e8b4e8b16833e832e8d169c6c8a8d5c95a262c3ac98a46ea6bd6109a0e5a0efa28fa2b9ac5281b6ab0a503b552f9ef057f5f5ca4803d36e7557dee45ea17945ed541601bef26b 0x9e035a037a0d62cba0a8c356082096d90141300bc3945e343334085bfd6d6519541735945130dcdd4e3462db0a010882eec18081e1ace49f15427128c5edd432f6d551916925176d5a5c03caa80ea690498ea93ac80aba0921198f31d5053eaf984af195b2828702582ccd177b5a388278d5863e820825370c5bf56d4518d41 0x669a632a48c53740f7417f42078aa5027e505dda356d95ba17ac55a7d03008270f50cdd02568a5cdd6d751995955131dce1432792fa63590c0052eaf914012471a31d3d8a2477aa1f2d0330b792b65cd9597f74149c24a09205ad057d03bd2e7c15f572095abae15ac7807bb8fa829f57cf195c2f28b31785a2a80979b2848ea 0x51e6cd3ae821b6b2065ef4c059d05ede617bc50494e4088daf142a0bd6b2ca265b9ca9b4ea02451340459e32d6eb5d2842eb2453f710502950221d4c1f3402018cea4988aeaa7d9aa70af80a9c32aec9543e328f5ae57b95b6d45f57c2c780a8d75a096da4c0f34f3eb5410fa2404bef3ea07fc2d6482eb545180aabeee18b 0x29da110b0daf96da518a440c500c695151dc494c75682b23a0055602b045564859670124f61ed45f5de57ae282e6f98369e028a868c3688ee8bd6b2ea0bfb5c2a00168d5416c2ae2fe9c890232b95aed421b6435c45433f40b5133dce9513812844ed7aa29ba357a9831e8c6adb507dd44c1215fb6ca8a4031a1403cda830684) (l 0x9e085d6a800024155a758cbe831e8440336463a4a6841bdb256df041f5374193d75f31404b5d2eb202ab3aead0760b702055ed3912018b4462a0820790b5d2d78a10fbdaad24bde28c88beda2474abd8294685f5e42aa0a815183d119dbad569f1950a868336e6817bd0d0d147faf540c020c9a31ab71412357a9a26115a0fda 0x565fbc193d35016d4319a288410a82866575ae1c813af01cf432304567dee40acdca28e52fd62fce2fc6f0b61986a0c976aa35646018198d44bd41d893b3081c3a441060856ac482971ed592ea4c2818198d0cb00cfdf3081c3a441060856ac46084c2fb4be7a80ae8da6818198d125fe32fbe687d0326945bf583064d109d02 0x96ca76a2947f802bb0988c01128bb68207aa8a50b67f2056e41979283b6864438c12e34705da0e7d919f1281819ed06ad24aa0102dfa8092fe62ad5e2a701be11c10bd0c8871827bea035a0606775aa43c0101235d50e6d83801069d11ed198d20800b45443b4726119e06768c60e59eb87a010299551c00c883e885e8086f85 0xf29361ea2feeb0124cec818c46160b1c1cdaf7a4c8a9200818f380a72da241200006be89368cf6819f3d044f7e75169d147d0586c41084e8a16d36a1dba311b7f28d1e837e9c6b80600d5d34b20057e6a157027801fcaa6102157a8896b58087dd51442532e39001d3b233e45030341a01964a37078d155dc7541b340a03be83 0x46335a25faa1719c1d7569f29d60a1d0086d059e2976109a194b5105e12a1838486ebc0b7d7b97c2a532c1400952a01a44c03b5e06dbae0893006bd97403e081345ea0083ceb8c9be048000339b832a041f760a06be9e43636b80607495936b0fc2684a454d0980e8e9282cb17ff17fb125bd58043002449b467b41ef454b40f 0x73d040605ca0a199020173d09bd302613b656bdf8a91e2887092b029d0e51f5adbcb4fa88de947e32c800b79408f78a48c0c8890c8df203ea9025e9fde79e50257a002de511bd91819112994294c07829b7aacc058041f582de6c3a04ab500c4ab469340c0158c06b0600b990806f41dc6a750c688a1962105297aa06a97822c 0xb852e20a103b4f2a75f46109a10da0f9b29d00fb546834321482988720aed95116d01ed195d7c96228c94f8a154d0b8d5091823090303e179d30360bbdbf1523c5009b44fd94c2484468426ac0a7407af947d6b5c2d90b6f2d3ea237b6d0a2cd2a8a64d0611c3f902b7064298872e30f2d919f6a818da14a37209d409bd081d1 0xd61a2eb80896d48bafa8a8683beac4d84cea0ddd4c860bced61dbad12708140734245a60ac0cfff6a1cfbfaafdea2702735aa0e16e38a00004048da951c0b8e8a5689e6b5ca30a8c6686f6ed2a1ebb51afa6323aa90816f4556b05848a82d37f0be95f042601f77400268c13be85f914a85098d099d8c0050020919d064e2387) (l 0xa110f8d6098375d89a81d1db505b66195620beda30125bfea891ee0aa0aec44f54668cb515c0c27308795102fb5f84d03066ff5705500ad0816dbb34c331240a2ff54c260abb960aec44f488042685efb028a06b2030b005c3007befe0a2a3bb62e00a8e2a5503fc27b44fb43b345cf453346b341e34507464f5720b5ccd2778 0x88d6c880ec945c08008f6602cea08848530af1d70a46a1a80b3a281b53a87ce8ac6986373b368481ac58d7b151012f3d14240c85f0170a33a542288904b345cb454744388c65b46eb79b504d6bf0ce4c340a317a016d92f1caee2f1ea1ea899092e8d470827025342ff427f7f854701dba2e9a2a5a29ba35ba329b5328ceeeb8 0x19c66f492d02759dfae10083da1905689b0400075757f0390126b3b550a9080765422b466b40376d011d954d676aaf9a3d86413304fb4040da0c1fa9c59491421301d022b45e0b03076641b98d7e273b551a1daa8b816bd1b78802e3b94448261a2eda2a1a2aba21c464e28d2e89e68ccef3ea09b6cae9e10b3322ea83857a50 0xa046edcab01fb989a40d37809cd78d40a6dc665558708137a18da187a00ba1e3bffa87a68ace8aa68da68cded3caf182618bbfc2800121dab56e45bfd5f20ffa16016342a02c30864450bc255728a9926a09c1a09926a2faa2d7845e8baf819e09120479306a02f6804434160fdacf2b6ea29e81463b12fc6417ad49d50fed7 0xf1770850214138153a043a8e05fb4573455f46df467b6b05479a8ae8eb8d282cd1944c340215067f622492131f72309654023ba84a5bd2a28121888184715683c41200cfb2859a308fb03a761c01fe5a0502143b8041a020e2614bbb2890e893e8c5a3817dd13adfe9420b46c7467744076af538b19ed479a82e8cb09db9350 0x775920bc641fa30ae40502030a6309e2592b81087491264c1c965a556f94538e2e8000009d48b1d7ff2dd4af1893ed4cb82ac46716e33e92a31acd468b503295a8852c5112484c21280a09c091db2b04b1407731c5059a42b7ab212112d412108302214020c12a0cdc066141a2c5a3ca8c92490a4261094f32c16a13fa07fc38 0xe30786c44c84d1005fff505be78819ed50413613b03d3574dc6253a25bbbaa89e68db685eeb92815a0ee5161dda19607fe0cbaba84aea181c2d48c0221152f165030b9505503088d1bbd087d98b8cfc235304183a5513e88d74b5012c93083020056a4205510a4092d32b2f1403005cc3048ce6b58adf2844f04267bd3a8642a 0xd6b82ad429e402faa9e4042277c5129d183d000d088dad57075299673ffa9c584ca192946a0b4d862a87bd00617ca930b651dff658c09d752a864299011d5d0aad030dc8940a0476b66b05bc17ff5fe05ea238260ea2652233a54e38b9e2d60a9d6167a12db52affeaea28642905310e3c775a89468186d8aa742f0512dd7082) (l 0x5ce8e904869bce9a1e401deb510a5feb64ad066e3c30d0153ba82d877e1881c8bea832e9eca0b02a0d468e8e806b20b0193482117b1420e82706851ca933a2a35e5a359e02886ac4510c697458357251a9df2eccb0d6fa59e02626d54e89e08ea7d551c8c4ff501c0220c0e8346846201497f0c34052ea47d5282639dad7a8c 0x208a0593c4c45c310017194a2091d3d088556985c6534fe7562a90570f18206d98ba8a814bb95f746b1e14350f878aa992ac505de0e8340180479301b742206662e52292f3504c1881c8216d15c6550ae7af51dbd1d3d1a3d04d07714bf4b86ab8cf5da8c42735231cda674186b02e702eb3b88c44619c618c121a14f9baefb2 0x869414a1a12cc51962a823f45e0706e86b017b8944b33c95f09526b60ad84aa4f8b268a2692de61617ec6075afc24746efc6941308ddb157115711f3c500d94bd9a8efe849684868246a35ca5166d08edaa19c48476a800e02d1a0eda0bcd6ba8db68a5ee20a6bab88a62c850b94925007d08fd40ec75029782e2896a3b8aa15 0xd72d71e50a801b2d424f459f433b7288723fb0684db06a414a758d02561df230f67f061f82fb51008fd07edc181c02264cc4c5e560a6ba5b181f9ebf9e2a86943520a50d096628c823f45e07025102f718773746d861cc6b166792b49adfcb60ad84aa4f8b268d43e02f1e5508c1c754643420e186ad5029b6286c6a4196cc37 0x42bb4038a2e87164626c85289136c312e097d527cc498c478c45aba536a621c12fa14f8303612832770c41825f4e5704ac7eb533e5b156885b6d701500847e8d56b98a129a2d1a21b3176f514e6417f516014ad75469482bac75950a4292a7f4fa6e801fa2cbf55a4505fe30fe6d81d7830e82485f48d29c9581a012408ed1a9 0x5e56aa4725b1f983c6a541e8333a21aa11077e872ea901009b03b4143aa9f83c570147a2ebaae01db428f582e1df14c4f872700973ed988c6b34b555cc6cf425b7b8504ce301aec451f1a8d6d95cf5170d04861685868471650a2d44c7207eeea4e8505805bf944ef40fb513298143b20029b55542e9b2953d4257425b503c91 0xba740a2a55918a735287c071e869e883682a6830ff54f310d6bf176d180d0313528180f8ff5435b53403c6f6610bc8480bc816f65570001b4628bc07fd05e63146883dc4718db8b6f28bce8dee8a96813fa02e26a17fbdcaa9874142634b65173d16cd20da0bb92ee6a01c5d42db46b747a7433b9b554d28985f6852ebe2b480 0xbddaba4a2e7a167a1639c45d7402150b650485c68a79262dcfca099d0b2d1096aa01f013f8a0534096c3a0096d5296a01c5060698b31fde3a1d62cc541227a12e88bc3affabe523ae824a011a11c84b4ab2315eca03e09a41c7a1a7a0f1a1d20600c1d3c1f841e1a1c3b892830707268f8aa5613005cc5580b180c5862a22f7) (l 0x4263ca2b3a3d5a0aa01017fb61aedc0d87c059b413d98c0d0a0c9fc31d5dc0abac401d04e41c0a2d0bed0283d1ad96e22820b2e807a2060c0c2c522e2eaaa41c9a1cda0cda8b3f850295bca2f7ba228e80c2de986529c95809262aa183b472ee8aa6154414dab515285283840a9f85830a466944c2a345170c862eefeb63ab8 0x13a38fa2b9b90a8b668e401502835a159230031ee2800ad0a1391813ac327f0fcec2beb5540283bf52ae41900c7c5fa4006c0c0026ff6a283b8fa864dc8557c8ad9280442aa547deac421c4d141d15adc7d55018bb7d48c1496193f8218717c30b6bb52cb127d66645899e866990f80b3e8826ecaa37fb018396f84134015a19 0x8c24710f76808029316a303a72cb293b751a0233af181414e0ca287a218d90183be8c7f42bee8604050c5f855f713cb156affd5680580a383bb528e26a93eb9ed147bb6520184b00213211c148d148c74000a368448e2202e820a86d67952ed4a4df8c41adedaa3adb93a806750a0f3102a9a3c5a3cda15da89cd468d0981c82 0x6d2bfe0166bbcde15ffaad5f317290431b025f41df463fa17195812814fa15f743020a1c55f7135abff55b01549fed140c2e6520d0238990366e0c91412890f87607103738f76808028da136504150dacc061d426fe02ed2ed6bb7aaa00f4d062e126d5c8e4ef68a0c4ce9e48a11138d0add80c1878f803be865534302cab139 0x5bf9932b7c0f54f8b33b40a60841b9c32218717d9d589a8cdc209c0c0d0bfd103d0ead3186838243b2033a5b094b316ed24806a167b072b04102d0e9d2cc5b74820128e4e831703133a6271a1154015ba0c3c302c6123880407a6874e594740d020b08e03097d3e0105a0efa31808e594321d11740b3a58097d54d07445d0d07 0x6807c818db6a180b2d5b4561206c000cf2f4b025612000828198042e341219653032084173d38810b8dad798d20db696a8502985ae80eb0900041401967a4d005109e6b3a8d44b01b1060e87a88f4e12c618c73582cb129d9c090e8a56ecc0182a9b8b1b4566022820b86964737458f4055da0183b0502db4a608483545236cb 0x5edec18b0191a82368acc0f5283e8026c71101603338517ad549a56e42e9b0f032b75f4634c633c6d28990eb68b66e62b633c2509149798281aa6e2090191a8306c419b699fa94c03119864e818a6d2960632c06067483024060618c107352b03cb431f45db512247a191a05aab0818f809d83c343e418dac30ac0b46814a042 0x8c6d4c10c21eda199b0c2878e87aee64a46ab5d400144331ced0d2d0bdd2ca247692d5e2a3a000f81273254195b1be00f6cf4b7ac32f46c56d03074a414c0c8211d3430e2faceb1c4319c81b530430866687b6c30b9929446334330f5db5d4075156d1ced2ca245abfe3010ed241df405b39549f0bcd18fd1d5d16adcbd73551) (l 0xda22f8eae8b56e5ea2bdb8b01919b4566f428fe6eaca023795a0807a81fe6a04675ac0289f84d000b2030b04860148ebed258b6ee64a1118d120644e0fe6e4634040093e80878f9ac18f9f82b0aa214fb0f2d02021da90919e5dd02f743e4c331d4fda6b03eda253831b1808000696808204d1fedb5d473b453798b6ee64a311 0xbb4053ea30ce8061d313ed010d191d108457f72824bf56600405bc0454407299991d300fdc79066e94ccc941958404179a01640180c2c520c9d992b0c0484468080127d78c922a3a29064ecc94fb50aa8d89065b4151d1894c0c8e9a18d015c5fb395da4a4f8c78ea44919c30a48a6697325298042a3670a40330ccd8cfdf431 0xac73f73b5144d0617fe5c61402b434b4d4004ed8cccc8f4492ffaaa40b2c553779500adea941650018da8ac68016868e958df17a950555994c303eb43ef68c032f5b4b217d06c41a1a441be0059e546830c7381add331c6da965ac55b41450cfdb213d292b120952021d62a84637df5656b804c00800498db7fc000635c198d6 0x801cf95b45bcb7128ee6966ac1273101d0d7d06945c76701a7a2bfbb306efcf54cdf0cd12c5537455058d00ed185d1ddd199d146d170d1b9000681a7017bad015da3f7a03fa342d75008333057ea58c65640bd6a8576d684b0340163a8a6558481382d38fde80fe8986daea09134d15dd162d205dd7d400008183d1dbd0a5c5 0x99c896fc53e016da8f24593fc9fd4fe276d23aaa941f7a3e278289e385a51227020074764c63ea73bab035603a647922c9fe4fea7f13b691d554a066e1f13c144f1c2d1d1d2893d5e3eaeac9c568100011bbc66f7f85e18a46db6a0e28600d4d0202419b422a2498eb5eaa4f2806e92ca161a14bb11a922afc56709623457007 0xcc68740618fb62cd0111866820b8e8006d0422531ee0c5d19918f30c96bfae36a049fe85a351c3f4bf3286f6f50b61ffea319b390854480101c5d1b0d008e08c77840b433b4677459f422b7f3dd9462f467f43316fdff9662a0a19902b30da8c85f2286e6f4cb61ffaa315b2907d51c0b2ebeea1c3a0007577fc5189d9083ca 0x86068d2a3180768bc806f6005839942e62bde2800008beee263bdab57a64cfd77d5d1d44d3412325b6909d46bd8caede0a1d3a8e1fe5cbd462007a3b9a12af380505028b169a439f400008d0144b3468d99dea43b85018d0914e06428185028260ea01814be0c00769211a833b1c01c7dc81634120040580802b001b8541245a 0xb3f03a858a53233418452175d1bbc0c38bf5d39f5136d0a5ccdf2cc180cceebca9186ee950bb57421728f86a50866a68381862e20a560a216281a34f4708c33b451cd9c0b8687a85b742b5739033f1889e45b2a65a7fd5a0a1a01df4021b1a090308128caee079350a943418ff066e857f01294c9094c076d418052b3962838e) (l 0xf5c5f03fe0371711f505d81451f19bdd8860a047b880ab562106c599b8322df741e7a052ba05ea5f15959f2ce84d1a52c00b3c068f0d18674291425f43076740074252b01a03af4c838c818cb5e1c0ea09b957515918109b21a581a19c2f86b11c8c6808090c1af452f51502963112f8008802b01d7a0f7a093088010c87cbaa 0x5eb773b18c90ecd0106a3c55ccd2c0a6691e8b2c5d742f7337d33521c9af88ae1b8f3e8d7e819e318f9e8fc68c76ea6a87f8001ad062ea301cda251853683d6c06105a00031b431740c07669106f97d1c2cf00776a3b8c5cf506486af3a558a46b6404524aac744530324b58f9eab3e31ba40ac32d0c08420cd22bdcc03346b 0xf518b21b2ad910506180378bdee8c156d3505c25c50d8b2332160ecd167dd0ba8822fafc2682068d40766cf4167d2cbefd549f220a10edd4b0ce053345d745cb522118636858eb00821f4a308ed0c6d0c7d1a0962b64c7235199808091e2ad258b4f7981b68a46ddea2dda02fa00182047a329a1d9bb9f380c7d4b19c2f8aa00 0x73a3a6019a99b8be177a18da20202ed0b1d8e8ae03774c306dd5ca3c91643ada3cbaff228963eaeadfd4fe2ad13c068093ef8ab8824c86368626902e9a29c238a8b8422fbada8b568b5ec02888074e8603256730edd125d6993384b0644c2b9b79ddea3f1a31dba9a99bea9213d0bad5c8d7eab3f89875ed180686117d5c9190 0xf95d0322184215c5fccc8f45962dda0fda1e7a000046cebcea852e66f8ca6945e269c28685abd33521c9ab86facaec0a3cfba62f88a271a5103ff505033d230dfde854e0033b06886c35e841bba6178eef50f4d0d8d02875037746c3426b7f370dcd289d00645c59d0488c06627818076958a049a1521784e0bc18091020026f 0xbb4b05579aaf8aa29c280ded194ddcc14326c61a814cdccc0411e85d74b2c5df75351bbc1eb672d9010a26c3230407ed177d1bbcc8d8a2dc858347255ec0b8ef302b1088639d5717c33001b0a852fcca99be31b04147382b173152c8126861e863e8176c12b9c2c1c4b19d2f8aa0a0d4158ac9024da8952c0a668baeea6b3e26 0xe3148dbbd4833504c1d4050518636863ed9a9a21184868d04b1e2a8d090e23a9ab46fa1b8b33d8171818109ccab8bfbb28080015d02974ccac3c6956291a66f8c72113976a838649c0fba187b04a90f683473858302a0b579923005844e6bbbd58259194ddcc143a7ce031f79751b10766f0ca0cf991f04169968326a6b9c2a8 0x45e8b7c2e24a6878ae68126876eb3851036a8e9457f43875820280d17c2e24a68788b686f6a22e2106ddd4d45266f852e79d018a2f36bf9b89e598c36ec0a0ddab57ec2ae1b89c68fb68c5eea0a175a07f90eeeeebf1c477650115d00c78aa3408e04618da7c02c746388e060e03ee861ec12a43da0c079f79af59528ad5e111))
(n (l 0xed094e602be171450d89110de631dba9aa0c9c94c030e2f852f01864e863685368c73a34254d00d3ca41f2049b912023d2b1431b5d34b01a2d6532d0176ea6b73ae70a687f8704ac1ccc573a5f154c45bc00934ac5c2d6a8290ee15f39120696023df0dd30bbd0c6d32560d4d579c30f53c41b12c468ae00e1162c138b5d5143 0x68c709032c3cde62b9d2993701432660f4dc09c0325ec8506c68d9e842ad5e2135354b19c2f8aa0157bf995d417865337d32386e623a559a8d1a1307507207b681884a0c9a0c119078aa183b95c8c6808030b08e030c6d3e0163a14da31824223c777aea6a210c87c0aaf355da909252cf2ee81bdac3016b43e4a36c6875a277 0x601ed1d7dc4540800f68ba68406860f782887e951b7fd09dedaea3afa04083c3ab86e51853ec06107a531e201fae2ff18b51b382b01d7a3e9a361a19f6ea18aa10a31f3c299431b73653806173960553f0954181f0238060687c6b21ea6ae2bbc7a8299be03284494977a958a049b98a8079e0636e84b959aac6c80e7acf8053 0x7bd194dd654a656aa0345fc331b5d185d125d67007fd465631600c1a1df08fe68c8e937fab2ecca38ba1eba1e1a0028a43651edd124d328e0d549c0656c74026d01adc394ca181a98c9f80c7732726bd62de0100b3d08df218fa203b46e6e9a30ce801dba92876680868d8ef32a010c963a5c4d49142edbaa2887e89de8f8327 0xd320129ac0a090d1701181e6880bd54630ccd6cad5e04022053a03ba2e9a301a197a3f3a183a9051f7ccafe586d6a6efb9b86e190cad0cdd0ced108dae81fee20a61c0d656e441a21010db6871ea65b0405e34a00047b1fa88c6872692285ef75952989903f6e2022355972cdc2739015bb1fa88c68726d446b0457a43ba48a1 0xaa3d04974ca98ca7a600926e468ca58cb4ffa55fc21761a416fbc5008f50e01a6eb2ac9a0d14a62022b066f85c6ab80e3d30c1ad81ab87c2b484534503477340814616fa8f24593fc9fd4fe29e025bac91dcdaabad04e092c33340f747b348a351320bd5abc1ab87c2b4845345036580ee6d68568f56183f00a3ddad164021eb 0x680f74023d9a451a15b8f768efea95ab492192203ed04990170658c2036c5eaa3d0caf8603407740a747a195b065e991e21a84c05f8b25125d0a9508948732a1102ad0e1d70dcb4506be9fd0f4126d28bff90d20b7deb0655c24ba5e0c04840f747b356af9102c032f48ac405eabda1d34619d004b40535c5ffe5066e8676f3 0xe40e57485142d2f94520737f57aa2870a652269404115d141d2cca3249041805c68e36a47a9a905684269c0c6d40fd846200f8185985dcb7329969ff56ea9c4e0636aa4fa27dea919e113a5335a5024dc6574b5c5d7e8546ce068b7d21e3a1dba1cdb8b287fe80463aba86eb30044b44bb47c4f006b69e0659c1563d1b0092ee) (l 0xa06c6808231a043a05ba2538a26e2aba62d5070dca39d1bc01a780bb4b65c89034b62aba62d50c594b050d0d0cdd233c67b7732f8acad294513602004125196534678060177a393a19bb7ca9d5846201d3d6948cf2c5230ce802dae2f868ef42a11f0f56544c40b43a75230c878687a6916e9240050e9429f41cd97c038d8097 0x8124d4380d9c64232e634b32de0400bec3b9a14ec29f4cb5bf3e2810fae210e4a63fba40383deb46a97e6ab86e209a5982432c42042e351a407a331baea80c7c508bb6d159988222dded70afba500d4221ea9c0b9121a876f4154205a09a94c3221c849019c844834da03062b4015f2d43b51f0262119d4d0123a110405f2a58 0x9edd8d422030065d814433452202892687e95c5fd08d368347c230598929883699870201aad0157bc50fd7f4775ff456d21e848f6034082e01983197f64c8fc465ec20bad96598d4e80cec002287cb88a02ad7c964a8c94ada041c5002169ae2203439298756e2280ab5f2592a3252b68100045826c17864a56d3e48cbbb8a38 0x8b4445178caa331e02ad80d001bc8b037d70dc2e74cc5a8344a2fe887ad9d4104c43f14a6215a0200321ecca091aed206d08b464110d52c694beba808108d2ab94c3221c80c2df40ff40c0d6680ea20a8045274fc41dba022ff5107d6893071d5f1883e8c7eb86e4b200ef5fa0a3e3a01e15f7aa357b4102c042e72112026431 0x37468b5c5f0ded0dfdeb94021e9bdf28246201889e9840d5d9d7c4511d4257432019eed2a0dcc86a3614120a7ecc45f011112d00cb2413a290f3d0088ca37a0400dbcf9a30556601c681ce8358bc2700118c36f43434cc9812417a341bb2aeeabeaa9444222ae4e9d602bb0de810036b180b482f0cc571a74d18754020ddb540 0xd000ef3085111d570f184e6e9ca317b852e50bd6a87c68401e1b4acaca40bb8ba81dea062f3a0903d4495db80526a69aa2428fd6824320ad028745c0bc02ed03ad0c6d4e90d8af9a780054ce1b999b6b592c854346f40801b79f3461aacc03ad03bd06b17831a443777775233c3234000462f0ccb93a41174d18754023dddd48 0x43d1a8d826f199c24a12081740cf10bd156d1b9d17edc71442344e5709c032844da10ad109dca9554778447a26a8cb699a336dfa1f70ca1384e0192000652b19432ba3d601ec40f4ccf90ac1bbaa81006896b092a6404cd4152dda97185186dde140ff44a584943410f6b84e019429b81a087f4cdf00f40b84aad5e481a2d03e 0x2dac81b7e35033ccd78004dcd5146477105107d0890641bbaa804beed2c1eb37a90026da090cc81b42219c4d6af10902ead58a6896e18c5e87bbdf5411346eb4107489747370dc85746ab45ff412f778502dd1b6d40d0e5361c3f36430e54b8b8eab66417a39dbd45227a99ab0c06f0026d384ded44d7442b462b6014669d911) (l 0x819886ec2aa39fb2eae3ca301a3118cd03ff7e5ecd41174165841489740241dc144274727400428b872bc7aa28c8e8d4682c68c5eaa00fbdbc10c08024a9a06f6cab948285a05001743a0980089c23cd0103a2f9152ade3c8da64340400b3ee1cb882cdc85d73395277809136d76960f51c9d9bd0b9e19cdc181dca95dc822ef 0x482e6bc7892a85846135228d0c8c1e813e49df140c77831bad449413f72152c832bb9a8a6a023e75119d1a02f06f7418514960c5209d1f7d8e02b7b72a868eef40b0d0acd08c22d321a020146f1d0d217d1acd04ddde940bf46e35031cc22a44da094ab169d05ad78f10500ee2a882924515240f015c07ee8a42178615db5d9 0x9e008d680840519b712018fd599317c0ae45f6ca091a37da307bc9ab46e1b80623fa892014ef5931c206d1f0287a283a25fb3c0cd9852f47a4c0141d206d1fcd2f0f10aed233c80f50c42c034f4d206ae8548722b8100d0e7d5401ffb78218100495340dec1d117428da3a0681058472906a069ecd41303905cf4217204d23cd 0xa3e7d523bbae56b5201c3aba0383614a872ef491ddd6fd5cad653fcc6ff6034672c1f1aac38a2f313bd5338efe9880ce19b619bf071682469a0ae986fe875685ee99ae227ab339f515ddced6f65d8572450697d05cb54022a2824206d0d3d271bd02bb4230082e6bc789292883f466ec07da35247506fe111d1acd0405aa92c 0xb2515678144d8115c0bcb2cc70f476b51171f1e1654ec1c7b0256f5484c6b097c123afa110afd3396024287a0e2c18da8c280e8b145f118674057d1dad717c22150acc1e5c9d542f6d5d5d49bf0efd339ee89487f76c6e8ba0ae08b9eab463b3b8ba8bc0cfa8a211614b140d8c285a267a2babf0850f44c495a1f00b3a269a9a 0xd5c9c0162d118dcb97685821be2f26b29c87313c251c4d07d732517821f557a45008b2a269a2a3a3e278039328a80df60440bfaab2cad19d30989f543e3c2ca9d838f0ed6e04aa563afa11c9d542f6d5097e4263584471815fb7922b97fe832c0745f33a0ed6b8be0c1a06db1187debeaa78656854741734aad8072b40c1f54a 0xe0c7d751d1d32847d651c8b6a8d1a157c2e4e9d662029b6678c677ceb01c3b1036c43902a0676db365533b62f82115cfeb1bb280df9e1ee064e8746908e891e9989c85dc0608c3aa674341436f471778a5c65423de9633506b62f05399a8e8e95413eaaf82a01a903108145a5c094c94560cebb1551227810d09b60d483af0e7 0x598239a2cda201aa46c84f52419e7198918754039d0dfd08f7d503bdf115c5f0f4d008247473abd42f54a21063d1798e2907d95f614922ea8b2e88deb447f36086fea1194e43f15735517839f61483d3a864022e2b90820249a235a425a165a8da97c8156cca3f9a2c9a249ae4118754f095c5f00879682422548acc215c6945) (l 0x94e4eb166109e88e692768b368b81fdd8d941ade6ca623d55147c1976f84342dfd0a9ea93b0e7d073ecab1a50d48d01857f33fe33f6cb1039b29c86840e7c67dc34a15dc85749f71ff669623ba67cd96acb1039b29c9d62cc311eaa8b3e919ade495a0e5c2cdbefa8fee879e880685e6f1aa077a467832699ef19eb64eb503ac 0xa42ba4a3a28fef41f02036c09de81fe8048153477b44574467447b592c0207ba1001a351e505bd04e66bed296489746eb77f509545f5cb93a412908ee86f68462f011b72e5053d70dcc40b3ef52a6121fed1dfd101df597da5067d0819929477e505ad1c5d40c2454754022f288e699a8d078d058714e33ce5340ecb52f48059 0x965a58b87500f341230abdc8d1184774d0f824799140a037eed0124d001860ce56e2a3123d140850ee14ca01081c4405808e256f41a1b181f9328d36fa7c2a9d80300b0e400c0b14102a23aa011cbd09944211581e68c0a25a342e55905a8787642754bf90740fab50415faa9d0750bbdae5a8d099d6188ea954e43c1bebafb6 0xb72956982168e48ab46e4247a3322b0332800dad43935a802c0882068a48a34655029b52e5e9a802c088e403fd10913e8c8a242ca404052b4664f2a1b903ab09069a2b15818d406f074e0cc44341d1b0a50d5d0dad28d5f95980ec01f68540c8e76852a0036b51a8de1d40062aa512e6008ad7e312814c514d1383637301d8e1 0xc8497453f68f5077d0e14c668dc1988ae91a6cd8a1cad2d46bb7d30cdde35442310cfd26bef9729569a107cb043d2088422b70dc113409f088181d3d22bde45411b468512165202029da01074e0ccd19a027114d051d07460cf96a240086342b1982124d171f2f4229a1a26a00b06755a7cd178367437b4a757e56603b015074 0x4f8a814b4d2b8d29b164cc2401020ec1624e3541d781574d27b25464a6550203496348e7a9660043d20ad7e05cc082a0486a9c8d4010f482b4f897ec10b4bf8c4d35a305964808cd71d029682caff46723486347e4ffc497453f68f544b0e106622bb2b1224d8a1cad2d46bb7d3cb978d50086727533902c8d1d94b4f72c3940 0x5129dc691a8c6d1a6366288c40edc2c5b3991c6804ce41b21c61804d9412ad9c5476343354208f3dc5f4d0a0a034893e8dab8d2c6d662846b4d2f8113890dd2abb2075f4325420280c2362893ef6eafe0d8680885025bb1a290b0f10001ad41d981e3415425da696c1b0b412480a098172d1d5d0c14a2352b180ffd0496044d2 0x8ba8f152594d3793a58918c1a6b6b59645eb44f747208f68bce806487bcd2827e885807e09ba099a891c5752c2f4699c210f1648a38289b696ea5a012e8751407702d3436007c5570ade95009ae83af16ea84a14016ba0b3a3165a06bf4362202491462e34684c0bbe813f03a00c76b48cb643058399e46f53b933a85769c46e) (l 0x740cfe9d4a3058245a39cf2a20290d53e028eaa191482802f7477f542173a77098505dd04b6e0fa2aed0055d42f9a27fa3904834422f7a0191b6be69923bd1d1de5941239a800125078e92405809ba911c94081b812bd11ed55100007835aed07111867463020da211bec2b60160dd5146df530158e5944af49259030469a66f 0xa830b36bec81dda13005f2449fa0b109268fb690068aaea95b7d90c0e9a7f10ee81028c2170bdd23fd1d5d148643035c27c08852833700b1723ba8001b6dde54183412265a6e3da528fa8534f60c98640ba015a8f3e557cb051d588eca28fa69dc17dafb217fd429e5a9a736b4ee508012fd00036bbbc282fe8044c76aa1e402 0xc500244d140850ee635f00a37ba171a475a687cf8a41ea94160e6481a3adaf9f36a790766086d05509fe9a46034a224bb657418259c08502143b940210405f42bceaf54a297cda9d8058b9390162820e3ea101e149bf388f1e87ca467a3cf9d5f2c14f4430a89aab05b00b3690886df7545061d05d63516350e1e93005975b81 0xa6a4c0efb733d95a515bcbc94785085c0355809203c0f7df71402265a0910fdf7d42221e755f3e6d463650c2301a265a24bb418259c08502143b940210405f42bd528a5f36a0b172162820f1e87ca3c2937f4613e4059c2bda462b2817a3517f04d34880e5f61a8f506290502140bed062d18bf70371a1b0a2a5ec50fb2ba0ed 0xa26ba009a3cda20a884f917d45cf9442c5c70300b1b23da82c94b40ead8720bddcc50afe83b7044e9a70c19c850214421f02f58be982c68ac9f0321cc0009ee808242d1d9d109f1a8f2e880a381bc1a8181e949a34040ec6f3ca27ba7600a090e8756f06ab91e4d0fd5365649d41e54805b9d4fe87a0b46945e6493f424ba3ef 0x51c826061f416f403f05ad1fd5c5ffa14223d5a22a8861513c57cfe0a91cc96ca0a04283d3a222bc7d2548e78a283855bcc2f74361688b830bae91f558c083e8896b85f95d02e44baf295805964809fd71d032e8ce68040009f6808bd0487a383bc22e82a3b5bd02a99b352e50ae5821d9a1dba7602a270be92e76b69ad7e271 0xdd894d0fec941608cb01188d2014020efc3fac38a0d0a4b00c3d0c7d591c1a7462fdc0dfe86c44faab6576f33e5141733875bcf6150bfd1fd4d0f04f62a840163058e648fa6a6c3bba296f9f44a3720003320d1c2a82dbd7d4bf56a1d228e61f7bf1a8640c014c8570aa063f14716d4016682a061b314ad2e6209937bd544c49 0xef00fcd01d411754dd8e6042ec2a652138d05158092350103df9575e50507104637e851482c413c1775c5fb0c62767328c94b41208dc8f0967497344c3523208f6688ea0b9a1513e584902acc062b41ab7935d757995018d370193b41428122a0c0234000e06f06b9fa8356faca193a09709c4f344eb45c70010a052378851c5) (l 0x7e4a827805f2c78092a0bdb1904c48a390f3cbd000078205a8cf89480a65c849539092080efcca37a74808012df4420a9c4ea9f4ab2417b41ff4160edea09e623f75388c568063dba1513f505dd888d1683f6a063c002242904b49a8c5e830ff9391545949a8c5ee2ebf5401ecf5f138d050490117473103df95403d32be7d22 0x14c5170ea71063112889818cdd497f55133d421f4a840ee8aa1000211b4e42252908a45ab1c2f0261af328514e85d012511a6d60249132846688169a40fdd105df9d44f74b261fa94d3d32a24480102111b8c790a068b8e2b2130d5511c4001a9257929e84637ea56882fe8ee68d9e8a5830e906a467840682c23fd1ead40d1e 0xa46a8ce92720c7efa2b82a353e83152089b481f44c5061d98804865057dda177851cbde397df510d86299463bdb92016400034054e8e2ef10bb12e88a711d30a9d059037ee4828fbca1a0537748588ed0bf6283eee8aa687830e8dae8416e8cb6990aa6c38051e7d2a4c1a1004d3523048f66a07a9a920e8647c344b5060d948 0xea28e8e95454b4547490362a04c841344834736304a3baf28f2ece4ac0491a802c04832ed240134321100912a10ba01d714200f0e83034b0a5941b047b75f5ead4647403cb288f68e6c635d56a00b169f10c2a28ab41004dfe54885475c4af44e5088275f5eb14e23d4b595ca9672095888e68efe9c4d797585ead4517420f5e 0x1f835684ae84004d60008646361149452b46537205e654521122d71740c2c2eba132718a020f7df51516044ef4ca052dbd5a320cdf5551637c817fb955193d54c54f62a38cf294741aaf002ece400fc487473ac04901608433d7abe62960110c2a28eb5104914a0e2c6aaca02354e091ef407b6dd08be22c088d0296dca417b 0x6670938211ab72ae85036e0519026072786b6980ae92968d7e8cde8c4935148a36e688106668bb47b056748c51f6d08c925108a48e19c1e0d7c97600a074026d22d6bc4d4b042b9043289f69d41903906677f850c922a1900929e8047a3403d528054048b00a5b8a9076faeb50a35667594fa2480bbc485a55a854525672118a 0xb4ea0c817d4720ceef9ca127a39255736412854b44a349819a8100cee80cc9966a8d5f8f65864989ae822f024583402497b7226d5048b068463e126125a49dbaca8fc69a1e02dbe2280611928a311c94cb3609fe80cb0c49f44d377241c1cbd54027fb9b061b4a6437fa0c310095dd89506aed87a0e82707df4a0345a71d041 0xc942ab294d658d6394ed8bee4c2cc5cd509bece0a003a6b0c217001cfbef2fc6059a022bc0af6be888f51a0d033c58f41212bbae2846687896e84504f717e07433fa01f8ea3f7b698c63dba4ba94492319bd48d74937467f49657c86708e014cd90f16867dc5f8c3239af7140409c02adaf1372ec024cdc50367a067b8022945) (l 0xb4075ef3ea3b9b79f12bff292ce831e9a1e096fdd43a5a3dfa2179b20942aba4c0cd4080fd40d67b03d34f150f4d4454f60d06819f81655ec93249d018111a2c7a199c144e344b744af55ac73256d137db2955aecc0a5e930eb8ae204130a359e3d81cfa1e9a01163d0484aef72a39eb8bff29a1e42a190fd215ed0101d0145d 0x9303f5412820352842cb3600c155d06519a8100d0689c6ac881acf6105ee4c857b40462089c0b1ea502990ac80609c69366a508250de89803bb74532010767d2c615d80e802372028a66f8e835166cd207e2084aba143d144db91464098185472031e813f0b20651ad3024928b22163d20dd440437a69a064d745332a0502c35 0xdf2006e74e22ada49ac4ea442400dc6c4ea83240059e85fe297ac12f9404062f635df947874a3f8997ca51fed254def1426343ab5c06bea4d2901e902e9a5aa00802ed155daf036fb0728ec6fccb680000bb4ab459aaf036fb99b0422bf60122a05ba3fba1d3a28da3303db7e452654c25909055aaf036db2d148120a059a4c2 0x1c829670a3335aec58b704fb677513fd1200420a59c2048a368f2e8c26e2c0886442e00a0f14bdcdd0cc4c9077687debe0260df014f0f09cdd8d40177e954093ca896b1c0a8d3e9216c802b02afa932208d0915e06ef45674ac12aa063a067893be4c52b48777e8526ad275453759e3c6baf5ab02833c157d182d8a14d24dac4 0xab45374667d6b9ca1b3d029d00808204d07549d76bc4801f1d62b18c3f746fb497f46f36d31f6d281532911e8d72d03015adc454623bda2576a26a96328a6660002479ea299a333ea528cdf9940413ea9144a541e82c00418364c9a19832fb098a4e8a5e8c6e8102b02b1b4164abb19e2c13ed9dd44ff4023402241834670081 0x7a821b4d7185777cb51dbd8051101154360aaa7060585015ddb58299266c39adf30c1f7dc8c57b453b4667d8a417a39ba50aa8532c8a66905086741421e1106b06b6d7e01440f1c30fa143124c7a97d6e5a8c192d0786308440674d42645570249d747013d0c0173a457d5a8acd8fa6c5ab6b19061aa2c5209d20bdf4143c344 0xef57890044ba4f5a31fe0a387a52a8106b90f6eb968d75850f1aed0c80808155e08068fa6b158c651a9a844b6b00a2189d008cbea241ced20cd61106082806078d0c4e8af6a881f1d04be0acfd2544a22e110102bfa057a0fad7890036ba4efa40da37da381a4c3a19b4c7cf4631f8d14fd1981ffbf6a944aa1549ae70aa8fe5 0x189a42da0efa3cdbeda908ebc5280f9e83cb0fae8b2ef602bd3d5b5435ee00089090e96393a3cbbed28abe8ccfd55d2552b8430b41db5b40f76de64d7a0ebbecab846cb461b7938b02aba39657066150ad1e4db046bcc6192f693a694eb4500404808d55e4b476d793153d4cc58347f37f15299592291f6d0102bfa2a5a1129a) (l 0x86e9e1e399a4dfa89717d8228f8c6429a40db69fc0a582c6622051f2762a57ac25574d978808e030339761f20080295d03a021ed78821146a507a36da03fb012b95280fb68a16c05284e012105007bd193d168d1dbd44b14c0209b5811169d0a54a65af06bed200a07442c79f41e37dc5c8c5674667eeaf92b15e22cfa8193aa 0x70490a1da2545474a2591bad1200f3cd727c19b13242b9bd0057740e718ed14c4ae2c00c4bd0a368a268a3e8e595c67112ace00a02aae4b094d4a0f2a8bea28da34ba7157866fa2416ddc8c577428741c34d8187e75f03968d7f85af44aecb4f2aa5e851f4c339f864bba4cfa37ba39da2bba0678b8f44a8a8e9a48074663158 0x39302dbb2d2895171fb0225b86298a8e86457746664621ba216e983e68f5e9e1e065a411ae42361e1a8d1e930067b50a58310cfec168643613005cd85b18534095db484b3b1d0bc0aee917e91ce801701070512b68dd6f2610b9b07418a2c416863b5a84d6018f30039301be148134680de4cbb6fa20e058a64980c146d144d6 0x6b412620a577ee53a83204c0e481d0dc6810e807e403ae2f8afea471d043b49c0e453151d229d16ada254324110ed081cb2375a2401e79ae59b057340e70200fda0d4c114a0e13b3807a6bd943318ed8b0089a3965722550a0199b38026752819c3450a8bd9299c0000b7c1114ee40b54cdf033c1e585af4622420b8f56c318 0x24578d0b668301efd0c01b1440609c0c221550608280b66d876b05324c5b74d87e0cf2435a437a4d7808039d308e7685aae73723381ccd26fdce1728a99196d50aa562e002bb7d25dd54d0f1c3d285d021d7c941f9ba199918806886e9e1e1d1fa5b91574470ce00493ce973c6cb266dbf5775506015da88f850edc8a2545474 0x1fe4621da411a0f9b9e20b49a063f418718be6282814c51b6061247337e85eaa2d1a1a02bb7755343e895151d1cbd288576806ea44a174a0fe4c63f7a2c18718b162f143970322559c014055455ec3336267362e12b000742ba064686cec947bf4d8981830c16dd171cce11ce316330d015dbbaa810e9a1f9ca0a1da2545477 0x375a270a7f7f952c9652a83ea1441e9d126d363e068251a2f1ac00ea11c068195a18790d690e68dce962b210a0199b38026752809081ff4000280d1d928f7ef18a54053a25454767005000024236364a03afa0fba3dfa2d9a54053108b6e82c305aa756469a453a039a50ba50fa216507d5583d3150151d00824ea0c8130371a 0x446ad5e513bf228e76941e1900c6f360745a2ce40a774aa622cd5500d2e8f3e8eb68af6c5407ae365e950fd227ad07b66cacd9faeaa83ea0af69b27604aa043ba07ae0abd0acd5316eea0d16bf299045a3889ef65403db0684712247c6e8403a013dd3e07ebacea65ef2937e6c8c11668750640e6687402808fa405a407a2bfa))
(n (l 0x2c5040184df8b0e8e4027fe050405025757085f8322086eeaa62b4b068050063a29ca2e5966462261a09ad4430a4df9156af266da354557407b58003df04487f44af550d9fee2f7a090100501274cc14056b38bf6d4d99b5c056ea9fb07b6ced75c168d08b040409a4a7a2f7a301af8a3a827ec32f4ae52a54ac51fbdfc15a61 0x4366e1bd02006d6c613b06f4080fa03aaa2d94f141d331051e9083c97804ff452b5954145a0facc6a2600f9dd70103679da5752f4337c2bb4d30b026ba50060340a0d68564147a79052b41241602036024eabc0686601241626ba4d5a910d30add0aed009940491c3300f8c197a26da750fef108c8343c73b4cdf04998010050 0xab46da1337f128da80546d0c2bdad3b8ee69b3f115eb44effae60b6ad554c1da41219df557e70ca1a3a403a3a9ab438556964ad30ba51204bda040683467f7a646f0d9d81fb81f99fc50156d58045d34c84aaa60f7a502053a90d488b4a2f429f41a1466f06bcda8ff695ead307476a25ba83ef658166d6495ca21be741cf11f 0x8d34efa20c6782f5a290b7df7d6e3202d1d8d1bbc020d02b7411f45ef4de09c2abd005d0100a7a660be5c4a9a88820c679b02a041a8343435344d3475f4bd567861032a8a2207f2d8001b68516a6a4185aab3c2895004cf4feff756fe5b8c8434620340c18986ae912e9136913e812e9c5899bf8d475b4de008051d3305e2de4 0x2fda3efa3f1bc16440665c30a125802894d42fda09093d210dacc12f49bf0884864106a07fe1dcd17fd0100afa180a2b48877e75d4984ab92e414a6a8c726b91414142182bc6a5b96180a0a1089f61e35814ca23487f7e55301658618f8837fa323a41bb61a5281f781fd8da3b8150a0171a041da00034dfa1f0d812e220cd0b 0xc96ed043dfa6449bf528c48202060b416b423379cca3305515aff15fb1460b4a2aaa2c9a490b43308b095d0dcdea54833783215d0691f272d30430b5dc0c76356af172d245d29adfd5477f4f2021bc1315658618508301a357a502212d7eb3116b646a3e466621efe8517dda300d0c353a01949016883b479b4b85a314d40f8c 0xfb0c2d34c2c0a4e9241a01968c4337c91f4aaf42e740ff22b0b7de8ad7ffa2826a15169d08a67f851e2d48ae7b264285007f6e4b4a5054ee6086134c75c31588158183dc3d41a13ee80c166d3402185b6d3ea061a2cfa632866524359a05a211ddcf460f4e9a82e10c0e8fd68fdef059101a5402290900908860216d28dd0d8 0xc848109b4f0458a4280083cc300c2ebb408c17748676060e721e22a521aaf35406c074d64b15edf4c89f5b3fb5676178a69220844f8755748830b42c0a4e893eab81991d05d76764644a90900206d2d5424e14ec03d758498501a0378eea000840d6bfe7680ccf24f824c6315dd0182bda05fb872b102b001001852f16be7a8) (l 0x7f41a722add04e4103306d6dbf030f52211c54801eb251c716ad6e8f3a36ae4881c5bf52814238a91381d017b400f462198068065aad653dac9283cc401f68f1e887e15afce2ff05068a9e786805ab40cf4be569853da507886173a6200fb478f56af668750640981c83a3a9903ad32540b4001c6d4c5c2184d1fed2213806c5 0x4d1002831510be1868cf0ff27c548a2d9a2bba541a065bd6286834152281aea05321161a038b7af5212d21bdb4b4cc0ca177ed5e414a0f06866f85deff6a91ad5ff15afc122f5a079a11548f2eb44cb52696501a9d4d06529eea545740980aa0e80bda129aa925781b057f48d341edfa6d9fdca051b45e4a9080f8498c7cf05 0x58748db7d322ad6cff051e940024cf2d48237a5502dd0f8aca9d04a003d2afceb0020d1e1e7854dc841e49f0498c75228b668b0e95068196abeb2346d7dbf3c3ca0d227436a803efafcea1a09770c958001d62fa4b86af1ca05ba18ba1f153fa9145b34d356b14cd309c504fffd462034034d38bfc94cdf0bad48c43f716740c 0x19546c746037344ae2c0573344d7a327a63295de960e8046806ef2cbcca872e91ae935e331a63295de80468c86f2ca2e9a21aa1c845b409f230d216d28dd00ca0f030d1d4dfc9a1e0509ade311fd20edf457ec53317e230fa510992c39e5861901858481c8500590087680dec153418343010e68e60b6ca4f6062bcd501b192c 0xf74b0f7374015a01fbcbaf30a135bcda873e91be91cebaca4d7ffcaf188c6f5aa465a207a507814ef2ca1eda6878bdeab804fa6a421a4d6065a110054ce50014084b0a6e00c77ac520fd33541007e8f6032864f4db18040726e32a1fa065604a331a4aa92821a956a06da363a301b9a2029dc0573345da240d193d010176c347 0xe8c56a8800a25877b14c000661cfa1b0a3779350ccd09dd18bd0086753a81c68666b80c48c4680a8ac2846d346c345f35117e61426b722199ae0392510b09bd188de69200a372350000cc675181dfdd2b0aa214fb1b1d177dbe5010ee82f9ad6060755846d9ddd05f3462b5fb4369b89700311a02a2b0009a037800191d3214a 0xf5faad92b173ef5e4944c006a68283db75c36f6183d1b4d0404dda32da049cc00387451b4fef0006ddc5ea103d1d8d00542f7193d0dfd2f50bbe9b731d413004fbe289fd81427d2fc3254afb7d9503ade6d485b4db785cf4a0700bd0176b99d0843ffd4acb7ee5027de45402191d7d33d5281b6b4e08390aa8280dae8c5e875 0x9a8b9ea1391813aca23a8833760f5fc2a44b31632f908c5c3a83204c7e4a017a620017795503ad34d406504d02a839f466745ff653288c006201d681ce9a4a3ddaf923ad010331a5560f7d299b7f04037eabf7a90be90968a2e800e94968ece81ce81c6808a68a91ce8f6e8cb6fd4541322011180aaca25c65a0513476340e36) (l 0xd583d14418847ba47fa4d78cc68be68c0e9d41303900a013e28bbef290deff2a513dd5e254040a5e8cde8669221300406e0d082273d01945df0edd08c602899ea75109c0ced7a5076ea440cc1ebf95b35643018b87506409800cd31000da04f946e009a2bbbf9a8166ff6a079bcca941e077a071a2101d4d0f1dcd78f2ca2920 0x20406e4d893f9507d626132207ce041d715d59da0ced34c52b4e4300fcd6535afc12c022eba07da373a311aae2040802273d371e19bd2c9d01076a919eff2a097c10bee826838743a770f4082c01fa9d66e2c4f789fbe754a230018847ba47fa4d782683a74a20c4fe548cf4ed505500817dd0e1d7c102a8dc381351803a779 0x377a379b462da032f32c975564064748837c9950c8eaeabab56535e6a59b9f0d6e69d46020aad51f1389d6cf10618c8a254080ee3219d214d149dfd140b7403740f3573e5d46201ee9aaa04280ea441b2a0b410aa2e0c819bd010195a1d01a7485757a2bc0d82d5a47fad9ab6833b69608e688ee86bb37361fb7ac0dcb99848 0x6581b97c4ad7198d321158848dee8e0e92c68000cc67b4627422c54b72c1ba77c41b387074703422c3c74000ce802102c317a6e8d50362c02f49f408da8bfae6067b4d6445a08bbf2af7ea6da81ca062994ae321200429e1b836548e638822299a047a041420407118839d8ee847f4d75829502120a66b7cea51126867eeac0a 0xbab166698e4823114a01b68236ad7ea8a3f91106f932ad996bc057e1adeda1458083086ba955b3c4183f7a465a3114a144a817190ee850e87be923e924e956e8236820a4d78c5e92f6ae650788db167d2c1d28dfa35045d00ed042dff54115343c93d02d04f29137946674d458cccc8c4ef1fb4d60b0f4dc507ee112d07e6015 0xde9c854dc0001b692ee866047868391c2a86c6abebe55e55429fe7941741aba140000cde955d466322895000db517f44b2ccd31c8c4046d03fc52a517304156bfadd45ff4133577587a81a877b43577920c466f70550e173ca19800f4bf057e75e954893400f4174140c65cf28dc83576a641400002a073d19bd1c5d04ae7a51 0xa11013de9d7a15247d249d2add036da6bea97a9503d49af188a5046d8b3e960e823694c681c6ad7e317a4bdbe12fd0a091a44ba1aba337b82a8c4385cf28000cc9777c15f9d6e25e954893400f43634e454013dd065619831ba317b93a86ae9be8e40dc8054337a2193d778a227a1abaea2067e3110dee840f2beb855a8c340c 0xba924e8e7d2a91ee801ec14a9992af42a115f9d52ad5e337a56242381a4b7a319a198d0e809e81d6a2cbd3a919692ca6ecc31da427a512a00e6120a7e9a649ae7818086b88e6ebdaf1d051c3d0f3dcb0cf0707422c3cf40e7828323a0b3c66294bb18fd4b5109e8c6690580ce860e000674102c1918eda8cacd944a80143a00b) (l 0x174d1ad1e40ced37d466b4d41107d90e2a20e2e81a942033e9c9e120020203537fc5073d18b21fdb8975440c5781b05d3492747e75b3c3970d51b540c866f64382a8e068e268c6686ae8e0ed440210528190c7e8c47134dddb984ac2a880a79bb70cd6d4656bf7418cd0484070ee847f44a74b4f5c470e106600068779e50107 0x828a337a37008000f8d48837bd5044dead43a340ff413538545d7435b5055c70dc2dc46f0c527a6efca8ec120000c2d0752ac08260bdc57741e2c0823d6b5a7c02eaa177d178d155d28800ba1b3a0901b9b122ba97c19be9b12044e0f658607fa3d3aa98d668e418fd18dd27ed1e8d00c1774acb4ac34ac741209a824a702800 0x10100f3a662622cda7f79c5821e96683b80bef58bd4a825e95aedc412085a299464c7a569a290c9c8a0aa800fa9489f4373467f4ac03be82569c6baaa1b17fe1dcab053f94d031f4065a2a0b43a5a365a37da01a94c68756874e96a696c850b4117411b4de381874662b830c647463f498749af40369959e8641208a82aa712 0x3ff80b3a4df8bd68d0e9e49f00d2115009464c9a311086a6844e551c2d081e57d0f76f16bfba810155d15bda81519b8379619ed00fdca8ea800188099a067c282c915ea94054d04cd1bbe9ac0f37a65048d32900689a501070b437747bb7c55fe140819489a501070b47bb7f850b02c7a1bba452228d1bbfe8158378335a33da 0xf4980057e7c838375c1c815bde956388d006fe803eca6c9acbd7c2c1376c2c6474143451b4195343ca7346216c69158cc4cc99b4657464f430d86ae618043574ae34adf472290c9cca0c29bcf073681e811f526758021da0524a1595fb28f7ec042500e6f4a404825ffd947bf49451481cdfd5800e95ae0a0b14030adb467352 0x8d267d00dd3a146575761529300d0e9676800850035be52fe0a45bbd62827695be92369cea159a4201fdd3403d0b49434556c7575ac7580e9d048d70b4982d237a613b60ca95ae6d7ff016b7fe0c487a4263abbd604ed835f5989714457a2eee57753b400c17bd17dd7c9e43c13e01a7a7fe2082e2a363ada385aafa082ec8d0 0xdd0906620d42d5a40bab43951682ce52da531ae96c18601a7d7290d2e8b8e57ba567ab4f80c147caf343229946577a4d5a305a11411492b40437525130884eb50796020fa6e94fed4ded8261d4a2d3a1d7aa96d8046f5c541a74a912e87568656c860d4405a453a1bda51090000040d268d1683eec0c57854fa407a0114ca32b 0x3d866ef15914684c129d07748c1734603438748b377359fa3f8ad21c9d1f5d291d1f5d6b1191262ac5f9056ed162d7a1dba451a19ba541a2d5ba19be7061e3f2d9573f4547aad220115069346050c3b51d1fc5d01dba0cdc6f8d79a149c126f7c2cda0f05a34de03ce876e9146866e8b5ea34a660203404076e9146f700cdd20) (l 0x2b7d2bbd41dc51f0c8c368c472299464dda57fa581a8138f2508524ed014d2080fe9dea112fe4a1c9a0006ab46a34ee5d9d52678ea09fa1dfa35033f5a2cae744134ed50eedfb14a5f433b46a00074b1a8d7290d36881e9d8a01bd8221f5d14d7fe50910281a2d0e1d22cd6d92e84d0395a01166d007d3780a068b469f493b55 0x836aad34840bc34b69a2ac08260b9c1e4ac95c102969f4ccf05660011a10fa3f3a1cba005be6a8aea1223700efa01053d6d92e84d039da2100bd050093780efa1158083ba461cbbe6aabc8081b800829e8b7eab483c773f5e4a9fc0d1d1f90069740e6e8fce952694aea15ed2a2dfa41a0f1d2680a3a930a9f406f0483c37811 0x46920107cab09a5340f4d65dda4055b601e0d9204d14ad26154e80de15ba7e81e2b85a7c026fac2a3a03066266311a0b1b9221a0d19edbd5412573a4a1a02da51ec9c502585a9108d4f1509170443bfaaf24e907369b8231d054d9204d14ad2615468f40846299d083e920ab09a4640f3d083604a66c011a8efe80ce3f21ccd0 0x132710ca690468062a5728519a1dfa093cd42650914b64f8b1f0486d4a170e32b83309176675b9029fa9506bf433271d082d26ad04c9c55ca951e8c9e9526d96a40fa1dda12a848a11a8f4d010f06e7c95e54b24b41d1a1cfa01fa6e02c40966fa055d9803d3a39bb242ab4d20df787e48579921e81a7bdb29a029e8f429ad08 0x81c1d1c8019346956691404807e345a0188c9b7451f0896de8276728cb6f7ab162878e938882b4ac74321429eaa13a84ca6ba83ccd516ccf14983271f2cc4d2b72054740a4e499f6cd56014132710262b572851baaa6d1207868cae904e958e8441f340213a9e8a13284aa080f61aeada0b647cb902a1b1006b76cc52aad5fd4 0xab3a16b81196834e812ed0ca180827482b49c3493f7923d29bf421fb67a963e826700c4cbf0681ee7e22903e804424eba7b2852a5b022674ae4684a320c40d26a54b0d479758a5e2a6407a7b01e5d37fe4a961ad340c9d07851db41632baae3060a96991e1f7a2aba0b1a3329003c37f6e105b019466a1eb8f86fdc6fcd352dc 0x6f1e01806ef3cf0200486b482f480b46df4d871b4d53d0b8eaf2246d079e42bf2a4f3a4110930e8642c50b54fa55099204dd8786cc601580225a000300660924c78344adf078ea4c1a0f14f448ba36da7ca858bb12bc4878088ef8ca15ad70233d026d20adaf9478100681a81e394202cb1d2a701ded205ae391ec04e0224b7 0x7f40419b5808ed19bd3706f09d34000f004c94f75610e9f6050778229a36da3c3b69abd683df7bc51a800044f4c23581e1d0510db6b54077ed216521c0c58500c13b409045bb99c469bc4ba86db5914109ccd264014024131e932683ff1c0b43cf8b458136894e429a57fa5022c2d259d2b6d296db05429541ddde0088cc8e74) (l 0xc173464425493340101d008e823e8e84a91e402504e85b34e09a287de8e07811346ef42877050b06ac282b55afe1141338c7fca2319fd077d2a2dedd7b5500cd00dd090d018d2a3d2c3d00fd193d90cae042e80869f8a17a85ca5522501d7ac1a3f0241f0024087b8b054780900204dbf20a1e3a2b3a09021ee0222e29e15c01 0x8109c6f84c06747ab53401bb33d042f004e0d8675013d049d1d038fb0b06535a40bce94ab7300ed08c04751bf72010ad08a098542b3048caec876ba8d06849695c2a3d585007ef6ebdca82e3009680d6843e952e817683cef9ea613f943150c142d50455d0168d0c16e8023e82287442c167d8a867a295029b58134827bd1fd1 0x7d0573464457024f57a20c086682919c9d1739429fba1850bd1685638fa0c0a85484c963c869437dabd0215a081046a4830914fe87ee936fe82db0a341a037b46a095ad1804d27fa85ca18a864a06ee004033afc284c7ab534640a44009e824e8e81c7d4cd0afe83038462b76707d9020f83d5b7d6698c6e95495944a0f207fe 0x2aed8a70bc30ba91058f459f473341d77d5504fd68d0450d94335bc0597beca93069c2b115a480fdd02d2c08e138577f55421b83e745874ae006104347b712a403f6fb6a4df8be80bb412383a7d12319104b6826eb46194086aa1a2a04a18ade5221405e908256b2d6d07ddf497da53c8266816a1a2866aa62260786fb2a37da 0x643421d9b6040340a819dbd8251ea2908d0536c498023a0cfa3003d756afeb0f72ee1e4bc0339a39a39e2e3adb0e1983d74840cdee82867368540fed264308d0ff514047419f43ff40b41f0af77c7554fc61b4a0066b4f81ae8436fbca113a0638e6ed4804dbcae2787b68d36839e828681ea1a2870a50384452103ad18c5328 0xc2872a8328dfe9076865554549a711c055a3bad60c017a1c430bde8cde8b468e26c10387e4900120ed815124f20ce68e65005a34e1d8053404f40474a9b407f34c93c0c3e008e95e6907684332f40ef7eea843b5740706eed4e1bb22055a8e3a4587e69b8f5d7d85ea145b757305dd024d0492c09b60d4821f8d0158f6d40534 0x1c5d053d68c20f38ae4a0714c6c7920a46395e697be9c4f107ea4654da335a21bb312e2518da6712c056c42374e74eb060fa2a08af347174bdf4805a1220fdf655232a6d0ab61f9a303a5002600a6809695ee907e8e768ca8c8f19cd199d2bed5e81eba19041414f4147411b5a371bc9c37de540c18740239f5d420b54206da1 0xf3189d280425bee2954e880687de9502c0d24da2080687fefb8bec2f159b438b63cc627420140f2d569f2e7c9bf34c12583a6961c02218d9f024d00c15b5a3f694b1b46ab6e252ded2dfd0f150950ed4f3188d2801f3a20ba209a423a551bc6a8426876a842ebca30fa50030518ae61efa107a1d28dfe95ccd82c7b773bc451a) (l 0xf4a095c98f120411001d4932ab5aa14ee50abda7142c55ab502f15f94a5d7a201a503ae5252ed5568a93e6960ec5df2f069b4a8b43ef46af4b4b49a748ad0a5717ee352dfd2e0d21bd508643d538fe38f69091c772abb38e634cb03412112b398d0ac1eb402071b0602238e37869471ac719c111c718c3ffb96238be1ebc3eb4 0xe43101a020f4d3ace0c51bcd48c51703cd365c87b57219266d1883a6dcca598d769716971ea1aa1fa880a1ada1a00a136817468276b000143cc500cd127d249d0801fda1dfa13040b493f6941cf46b76e552e1d43143f52850e4390e2414fad5cb50a8d66aa50b58f869883e92d6d40ac56315ad10f3880930101c837b4a310 0xf807a15ab869aa58e16c18a456856379a919a080a7c01badc70395a0809b40ba8390500012d29e0956808ef9aa49da0e3a090f9d24c231d090742b51ab60842b4b134932e5c41343ff4d3acec4522b2bad60fdb55cb147c122cea317bd0ad46b1c0d3039da55442b4eac3f74b174b134287422207be6ab44a8d4225b3a5bf064 0xa6d28ee6b44acf42ac0ff40f741245651a074da781638045bf4ae0ec68e568e7e924b974b9b510510d4425089e88cdc039e8836871b2ccd208d869726972ea1ea209b4f09c1201c95c1054405d694e478fc1c8b12768856832ed46a209bf106375a20aa69e7e6ad46bbf0225864188d8952606806fd103d3681fda5e5a101ae2 0x88eb8e0101eea3a1b102ec544d4b2745c34427442351251154122e1a6e29e15c192d0c804445445443512965c8c41c9b02de82ee9c970e6fcaab463d3f44573a724c5e2a15b2d47ff463b7180b76964681e6c64df0201a1eda203a756114c223aac1960396d68ac52c04bc1bdd230583b482a250b1118f02cdd1b1d26fda4566 0x374347c4113d15ed24c1f7622c21f4485547c8aeef509dd145c435628cbe93669045236fa5d7a5d9a4dfa794594495028682019d10bd3f05a22e0c8d89515512144752cbd688217a215a050e4f9024383ba5ae381d1d04004dc0ba839050131d277627a100d111d8f800002031bea292aefcea0f7a36ba5abadbfddaa5d3a8a2 0x489ea272a38b29f757ef5c795f203296e696b6fd0a05056438db8e0100886a32a111c5d07fd2cdd114d45d4b33444f4f60203e9474f7364073cc3012d889e9a4e538e5189304915fc8b77a84ee890a22a913ed104374433487f7e95024d279d2489eaae7acaa9621ba227b59868008e2e83eecc610fa163ec6a16fa7e21c224b 0x8419a517f52850ed1025b45f353614dec36aadf886379bd828bd6c702f06904376b0510cd0b033ba88f95fe8558cc1c8a56999a4042698072dc339a798cd69a4af94123443349003ee160104400754642682a1a21cb31caf5a6b81cc65a7a0678f46b4688b804e55983025c1e19e813afd6f551bdd280523a5b3a4eba45bb315) (l 0x5039965180a23080f0c440e638307ecaac588d4ab2150e8122ec354283d230d7bd1cc3093eb6e99a0207074f8005152590ac4663038eacc967413355f71c3d397e27bc04788f88165aed0231d7d39762b9d197d297d2f1d2f2d136d1bed40f132d9d23ddfad5628ea8a0a339a2a03bf632134b1d447b58a5e436b4a9ce2f6c1e 0xbfb291e02153d686a3232a575e5a1a6598141590e5ee38041a1a8c925f02bbe045bf8a88ae926237a3c1f01f8041b62b1482324e04166d591c12c5329ddd4b57476f6204c637db4700f74da743fe9ac21744f5171c20733d5eea37fa36ba5e7a1f1a66b8416ae65b5bf6293be965eb06282a3ca26aad2eb91c8a2b89263d6e58 0xa06a20dd03cd2c1d17dd17ed1eada0cdc53c0ab2b9d9aef81d8d1ddd0f7d1e05908ae03501e68beed066e29e15c148edee3826d02005d41c800050d1112d68116fbca4bfbf8a92609ba22ba237a221a7b052590403b7a518f878288131d1c1e04dfb4404893ac7c11bdb750a4429f263d0d03333e0c084d5b19195191e1efa4 0x644a5aba3b7a5b1a4cb8ed6902e9e089b368e0263c23e137e3139a62d044fb31c6496b4137445343df72257d81d0c25d81c4d221e20240f2eb54284d15dd23ed010167a575ae2bc3803501e684d692fe8c5f24293d137d1bfd2edd26bc1db5c4f1d8d4c09507a592a1621cbd29dd17cd8c89961efb4169a0e6786fb47804571d 0x35e8baec3156dc0ee40bb713e2646096f8311bd188b368bee8c0e92650fa0ba13d0edec6722502868276b0a1ef0323cba672040bd31c0bbea1000102ea258116fbca4bfa26eff15115d11bd24ed70e52c37b6324102941498e2c0f73892ee98a4a10e6b80771e5d1cbd15dde48463a527b7baadc231d7c0bd208594eeead100a 0x14b6b4b9349e7422095a099446c643a3206e8737ccd1dace6d84e050f88619a271a40ba1195d694c6979e9276deea5b5a11288d267d04f33d20601277d2cbd60c8bf61d5027c72f412471b41fb151e50b1c3347e38652600818b549d6f7563562492951699949ec64b4438c4d4a58edec6400107d2f36437386557d8f2e8e5e9 0x4816067f466367005012170476840ba097a3b5a4b5a4a3b00a2206128d4213d090de0225ccc6073cc8c76d35cab39c69ced451dbdab5496b5900ee6985b5e8fc118e94cb2ac22dba1376d4c9b748e26681d36b51915aa814226d23edf4c50500fdba0f06681d064014fc9467c4191e270c2f404059e8ec6fc42f3d3306f023ad 0x1e212b5c02139900480c186a6a8273a481a099a0202d77ee54814d368ae42216c0f8739c4c0fd47e05f75a216e6fe0a0d5ad1df0a529a137a3cfa292a3ea28ae84953be065467ad15207d1a949ea46135af7ac317bc98a412089f55244b5a251a09ba463ac62284d137d010167a660231e5d0aed48826e887e9e633dbd92c703)))
open T8 in private def ad1 : T8 := (n
(n (l 0xb7d2b741381d0cc6fc66862064068097d0a6d265c345f4a390a5b45df88148ef47436b273bc73acdb013742b42fa581742869435215de885559b4280465bf8287a6a64821f8a03242207aea4c6d9f82816e934d0904c2dedfc94535577d5815ce824b634c3f402c13be9470b4a5b427747a742cf080292ddd092d14152151516 0xb4ae691806e3a7bf9281eeb061639b8088d08a158f6684ae8a4d24fba5c1ae949145750a00bad1109ebe35c90235a4a7a49a46a2b2ea85090e37b515543052ea0a0277a0a08d34240609713f428bd009446d45ef586212bd234d287d5495d813ad6e8dba6681d064114e808fbd471f7c4007f5d1de05b684657ba337a537a5ed 0x747174a374a3b4a3f400005420146932e8aae88de926243b7ea960680000a84265d155d11bd24c4876fd516cde48ef14210eb563ec0a0f5a13ed05046fa243a01244d1594e47000237bcaa9261fba0a348090eb8af65058f7543bc50872796de82430132e9356931e9766941e97ce8aca377941ea185ce8b4e1a01f349a728bd 0x8d1d3d2a5d310d12fd2e3d7c97b682526516545851dfd0014f00a7499b44736c3370429a3bfaa8b844efe6af12f5d00a4aadb3454237ba0a24c3f749d757a084131c5d22dd299dfdd40cb7fc50a0d028682028db3907ee88deb6ee27ba910fc168c754345f591706411668b1ea62a1904808508173bc909ab4b034aa74be744f 0xd4d830fa3e7b419b8a78980ae778a3dfa3c3a3cda2ca841e51da81e26203a0ffa08da092c845e804225c7bfaac045a549d6ca508a6b00ac1961182d7d3c17a2564a90a68f96e04e7b82c756b68ae64885b4f051f2d831853e9506a88be8916b063eda30da570daf39e62ded5d11612653c2dcd29bd215d202d1eed1e0d1e5d31 0x965efc6ae0a1695c57073d2f0d287d2e4d038d8c8163ac96ba00370cad214d204d1d3d2a7d1e7d2ced0bcd071d044d2cfd131d03bd8481ce8c66ac28022daa50a2ba934688eef0478f79c267f130c6f354c511dd6e18931c0ea6917e80601f892681ae9b804c8c342ef47a68082c59f21d4d1bcdb0b0421f69601a993216d045 0x2c1d368075a100733402079a395a547a165b11717c740526b2659fa17ba08ba5a1a31bab0a04a52a2e28b0a118c117d2f0b0344674e34331b1407c747459c7b10b12240a6c8e76a299a3ab979671ec42c4893da811556add0ac107cf2b97813052d5df12ad3bd160688ce96c0f825da249af6ab40b5b98e822dae85208490026 0xb552037630011b5f843da500081b480b3b613690263a42fa00fbf328baa167a6800845b0c6ee08aadf83b68243e04018ed1ced088e66952eac280f340ef40fb4b47411f42d3433212d2d17952b516948c161e844f4bc2e7d1cbd2a4d0b3d08c645d58a07d07cb47a36e54317a118d2f022f8fa10ae8f968f46f958e3efa812bd) (l 0x102b304542c39f6b386d15ffba1220ad7423381fb5ec0e84557e4d29f407f3487b4d3e98652060fd615da009a177a615b61986e9029494ba083f7c851f2d19fd4cd4723119943232aa428a54c1a62a2923bd4c1442555a1907ad08954682430f403671ec42c4893da88f34115742b052f17410be903ef958e4efa82c3d3683b5 0x7d00b6c82608a689f6897b719c60926438a068d4a273ae16572e89281a5482225a279a25edc6718859b908ae8b811d0b108ec08849744e3525428a910010989aa92468514991e27da3b1a741d2202b4740c28a050620504cb4159bf58300f8342937e56fa24da3940b2badfc148437465e224d14e7fa0244a0f240881150b002 0x6d0cbd088d086d049453b5249e46d507764c0644743c094e9469520827ce00e8fe2e88457d6a0a9bf9a8644ab413e700747f1a4087eb536b054dfcd426065c62b1b14b0601f0c4f4b24df80474346ef473a68118cee8cc84d0116fcaa03da575a03fa043a577a16ba015a9ca8d8a35a8d0a690f8337a3b7a35a8fe8b03415512 0x3a5a39846025a01fa26da267a337a6202d342e341af44b76e20dea591ad53c52103a3a379a1007308c75f7e45f8d47eb7ae6b03e9c1afb6bed2e95fc0a02ba010603bda66204b63c99e28a8752d1d095e89f684e813b84b36287b8a3c5befaa9487835d21f482066a204d1fad310167a16fa3a06e52c9a48c70b6d00cd2f1d0c 0x1a04218027da3a2927e4d2840da52ab905676259a49dbd3a02ed230681224397a4911846fa433a02da18ba5cb9028de7a4a3f9b19711a928add8d4ed8601da635a629a81348deaa9b979e864698be85c69e47051b14c29eaa24e8ba14560a949b19dd3a263a9094a0c046b0c89243a43e9042f05dc0886199d1fcd1fbd408b2e 0xaa23f0ea9d2368c871f48db474f4a55b0d42c28ab7b91174093a32690230e8f8e8d83175fac08b4aff5ec011e95c6a58e12f8e604da111a3a081b4d3e980c009400a08dea48bf0a550210c013edb416440116811e95fe84468e8206d7213e01ed8176886460d00e5e80b6a22ead6f830803b3a3b9a11bc04a0054882bfd5f811 0x1ded2b2d368a02e505d0457a437a9fa9a73c0467115690d6a7ca61145488098e423a5e155f8c0a5e06210f909a026d023d2bfd088d5291036acc1d03f9a01fc46397a5984734288620abc289abd23a56d1d1d271d4a0c7bcb771243a43e90407f3403c2ad98314d51bc1b344bb4bcb50aee2024c404468642d742e7403b4b237 0x544b2fe01015db6144eb4d20e1e9d3f047c52930f9d40575ba08def8ea6d38ec695db3a76201d07f7ac0fa008efc2ba5609f1d74543b1a403ae9012474dd883165eba9d33010820024763472576d4ac8375230610e8105c1bb5977317d5e8265a035a0cfa17da17ba8950947555adcab3404f5023a2ac443060557ae905f414a) (l 0xcdd0ea59b60e70a5f2aa00bae100efd6b0425398817da5d60199be0c208f6fab3ab1c545171b5d6000cec94098e83768e80bdd448eaaa12aa56a714d982614715cd800b202063dfad4063450357a4c4061119d470c60fec840ec69d430f36b58e11dc291a023a66b838e89a6899e85f68309f3eb9f12900e9f4d2b0bdd509475 0xaf34da422b3c11f6e90868b6d851880f6e3ca6d78d4ec268745445c77347308c79b6232c5d19805da58da057a05ba121a183ac900dc72181a3c2aa54551dd532a17b904083f480f4184a22b078b5b30891d578a5b30601e65488756c403a10dc755d7820861492451c48f3d449cf10c888374fa3dc3aa63311d4f5e03c811d 0xcb30294345afe078f7ca52ded2b8d0e04adb3e20c43aba037a300d05c800946b3a918f29b5e091e6d14cd7a5405b56af0613256bf65dc23f1860e80f683ee3a3484381a3b7a03a08f69f04a16bf3ace1c0d1dbdffd67c348cf194040f3486d0260f1e8f268a4eb19faceaf8c00f6895b4600febce1fc231d221d2c4d1e3da40a 0x9713c40760cd96286c9812b69d7f7dcbf528eb68d16e943af604866ee4c2cf1e51e6d150299af4a80b6f5cf95532c05348134fa695b256af5ed698143675dc7d2921d7304c0a51a59d6f152eb40eaf6c1ddabbb2600c2c79592b8f8f268eaebf80f80228c0231133031e6d1dcd31ad5e803ba798356806b8f298b688675ac11f 0x64622634c5ce465137d30fd2a6d303d5abc10131e45da41da09804932a0d571164213d2eb64c1840192c6822a02ba0aaa8ead9548f4ab1282d075d63112ce95de8afe8f3e80a6aa57944adba6023f8274fe22816ee914e98764d8f2ba43e85f7a763ca07c459d8b135e0120ed204d337d8b05f3a761c2e391a6fc6443b082c7 0x1fd6df5080090aed80876bc4a7a0729460baba64f41985ca3eba513a04da6fa093d1b2d12ad3b560777ac0981da71da31d9f120076d13ed138d1b3d1e3d171c2033671d2079b03de04b7890588f8573a271a241ba221ef60dfc4c3581d9b1d971a084fb6dd51e07564801db5a32bcd57df530eade117428a807838fa389b6eaa 0x7143d142d04804b1b48cf6a2152a40485654ba4984450f450b4244055ab1635b8fde8401e04df9dbf7873a07ef5340f027cd54dcedd8d276dd1ba3b6607761f9d2cbd08842f152e8a289309106a68356dc4af1143d142d04858680523054e54dcc8f498712b2b3d40ca2341ef54c557dc06b4977416580be49a7109846834ad1 0x3ba6748e9477c5437ee5216d3e86207404c6981e811b167e907686ce9dcf0b0f93285ae9dcb1dc72bfb2fbccb7431747204da191a193a0153548057c959e82abc1919eea0a4bfa58da643a3dba56fb4d0541340edd1ccd3b8607bc1e058229118fde8fcedbcb77adc4a091ecd04cb0f497f44f744974932a5d24db0044a6348c) (l 0x47c7454b43945a1a5a3a06da137a2523bb63e835da421a612a0e32b8609ec7c766203970ac6962688621601310101a191af95415e32100fc09f4087433341e520d42209209483b4fa7e0a541a2a3aa7abc412b06c7f500e8e8ea4775c920235912e4083a61795d31fc172e89f6a248281f07150c9b60c428823995f725ed1eed 0x8778ca00c23542461a073a0ffbd89b3092f39740fe2e8240d230d2d3d231cc75681d001596ae8fae8eb68463300f3682115adee84248c75e72d01fc5d0e808c34b4f40aceef85435ca52d5d0e501e6d04126d7e5aa36da371a2b9a593b09a03ad025d0d0d09fd94aa8b110c90eb1918906a432810e844c3b41261da017194563 0xd059536e3ea2abab98647e773152d2d0495f68c47245a838a2416e1026fe8a3306d7408360246dac912a4994d4423dd0dfda8844337908489530101c9beb5951481348a1d583ea489a613a417a77adf1898a2c118e920eaaab4910c64875908e6125483ce3d88fe07c2d3d240d230d2d8779c599a2b5ba42ca0d209376e75f2 0x3a4a5a2ab9c8a371b2e02d477bd7528068c3357415048d4a46d3bd883206bb0d2923e922e9246914e91ae815ab2b519ca8ae463a0ff8cc206d263d1d9d1cc58b6fc5379e900e64a5a7a113cdf308d44257fa45a8c4afd912a607b8ae149b692bf644aab8eaff8a4b36120918a1148c1c75980786fdcbd22fb8207db083ee3ca0 0xc72589a48a8255d731fc905009146984ab741359089c4c40255b50d0d27bd28931eab6a0903fc6171cdc185715694027114fd08895993e8b16955694ae926111a247a452eb504df8b4163f3a7108d7325c8140ff4b4349b3452b44cb4a3b456f452742176631d7d6c0d9a8fc88a1046857ed20bf3660128e8ebe978085dde829 0xa51569e28134a38fa19503dc270091868e834acea1c3a99984822eb8d8e147844507507cfa18566500912680732385ab100973ef9248444201879c0cf494500f5ea87a080d0655eeae95910f0e8d468dfe9e6f9916e856a49aac2a1d3a35ba441281088053381108c4d477339ca80499f111cef980301a14abea4928455872ab 0x1df71906ad4a49172d308e4d8f225ce214a84482011290a4e3e9a30acc40ad4a21517c124bf919e87bc28833061d22d4a8110a07e4108ad0e013efc9c5165d608056bf531f92936a515cee4424ff8c40271ae0934 0) z z z z)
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
private theorem check_0 : checkRange allData 582 0 (BR.at allData 0 0) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 320000000 in
private theorem check_1 : checkRange allData 286 582 (BR.at allData 18 33) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 320000000 in
private theorem check_2 : checkRange allData 55 868 (BR.at allData 41 981) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 320000000 in
private theorem check_3 : checkRange allData 67 923 (BR.at allData 65 311) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 320000000 in
private theorem check_4 : checkRange allData 65 990 (BR.at allData 88 566) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 320000000 in
private theorem check_5 : checkRange allData 49 1055 (BR.at allData 112 636) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 320000000 in
private theorem check_6 : checkRange allData 77 1104 (BR.at allData 136 524) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 320000000 in
private theorem check_7 : checkRange allData 43 1181 (BR.at allData 159 807) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 320000000 in
private theorem check_8 : checkRange allData 63 1224 (BR.at allData 185 908) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 320000000 in
private theorem check_9 : checkRange allData 42 1287 (BR.at allData 210 377) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 320000000 in
private theorem check_10 : checkRange allData 55 1329 (BR.at allData 236 174) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 320000000 in
private theorem check_11 : checkRange allData 53 1384 (BR.at allData 261 53) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 320000000 in
private theorem check_12 : checkRange allData 45 1437 (BR.at allData 285 829) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 320000000 in
private theorem check_13 : checkRange allData 46 1482 (BR.at allData 311 41) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 320000000 in
private theorem check_14 : checkRange allData 60 1528 (BR.at allData 336 875) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 320000000 in
private theorem check_15 : checkRange allData 52 1588 (BR.at allData 361 585) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 320000000 in
private theorem check_16 : checkRange allData 55 1640 (BR.at allData 386 515) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 320000000 in
private theorem check_17 : checkRange allData 57 1695 (BR.at allData 412 484) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 320000000 in
private theorem check_18 : checkRange allData 47 1752 (BR.at allData 437 605) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 320000000 in
private theorem check_19 : checkRange allData 45 1799 (BR.at allData 462 907) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 320000000 in
private theorem check_20 : checkRange allData 40 1844 (BR.at allData 489 186) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 320000000 in
private theorem check_21 : checkRange allData 67 1884 (BR.at allData 515 629) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 320000000 in
private theorem check_22 : checkRange allData 3 1951 (BR.at allData 542 33) = true := by decide +kernel

private theorem core_false {g : Table} (hp : Packet g) (hm : NoMono5 g)
    (hm6 : NoMono6 g) (hj44 : NoJoined44 g) (hj53 : NoJoined53 g)
    (ha : Anchors g) : False := by
  have step := fun k ci wi bit h ok => checkRange_sound hp hm hm6 hj44 hj53 ha allData k ci (BR.at allData wi bit) h ok
  have h : ∀ j < 0, Holds (val g) (unpackClause (multiLits.get 9 j)) := fun _ hj => by omega
  have h := step 582 0 0 0 h check_0
  have h := step 286 582 18 33 h check_1
  have h := step 55 868 41 981 h check_2
  have h := step 67 923 65 311 h check_3
  have h := step 65 990 88 566 h check_4
  have h := step 49 1055 112 636 h check_5
  have h := step 77 1104 136 524 h check_6
  have h := step 43 1181 159 807 h check_7
  have h := step 63 1224 185 908 h check_8
  have h := step 42 1287 210 377 h check_9
  have h := step 55 1329 236 174 h check_10
  have h := step 53 1384 261 53 h check_11
  have h := step 45 1437 285 829 h check_12
  have h := step 46 1482 311 41 h check_13
  have h := step 60 1528 336 875 h check_14
  have h := step 52 1588 361 585 h check_15
  have h := step 55 1640 386 515 h check_16
  have h := step 57 1695 412 484 h check_17
  have h := step 47 1752 437 605 h check_18
  have h := step 45 1799 462 907 h check_19
  have h := step 40 1844 489 186 h check_20
  have h := step 67 1884 515 629 h check_21
  have h := step 3 1951 542 33 h check_22
  have hlast := h 1953 (by omega)
  have hzero : multiLits.get 9 1953 = 0 := by decide +kernel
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

end OMA.E107H4R1H1R1H1

open OMA.E107H4R1H1R1H1 in
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H4_R1_H1_R1.H1 := by
  classical
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H4_R1_H1_R1.H1]
  intro g hp hno5 _ hno6 hcent hflank hsplit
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
  have hanc : Anchors g := ⟨hcent.1, hcent.2.1, hcent.2.2.1, hcent.2.2.2, hflank.1, hflank.2, hsplit⟩
  exact core_false hp hm5 hm6 hj44 hj53 hanc

