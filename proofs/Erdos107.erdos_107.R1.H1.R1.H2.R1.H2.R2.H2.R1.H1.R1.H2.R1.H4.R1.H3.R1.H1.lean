import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1
import Mathlib.Data.Finset.Card
import Mathlib.Order.Fin.Basic

/-!
Bitset-based SubRup and mono5 proof certificate for Erdős Problem 107
step h1h2_r1h4_r1h3_r1h1.
-/

namespace OMA.E107H1R1H2R1H4R1H3R1H1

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
  g 6 7 8 = false ∧ g 7 8 9 = false ∧ g 5 6 7 = true ∧ g 8 9 10 = true ∧ g 3 4 5 = false ∧ g 10 11 12 = false ∧ g 5 6 8 = true ∧ g 7 9 10 = true ∧ g 4 5 7 = true ∧ g 8 10 11 = true ∧ g 5 6 9 = false ∧ g 6 9 10 = false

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
(n (l 0x86948da2a534615a6f380259ae00497bc2569ae056b3794c5a7b6bf3af40125af006b7bd3b5a484ed69e24e569a004977805acde4e1591c05adef048d6bc015def15b37bd7c9a8b15a737815adef16b37bc01235a85948d29facde819448c569ace52d69e2065124 0x97f6b380125ad04eb7be5fa9de0d6b7bc0acdef048d7be4c578b5f66a2d17562441d58492b6938055a6b83569ae0056bbd3b694897fab354c6a7b015a6ba5ea9bd976a6f14c697b531a9e00125ce49d58d13b5a474a158d01235de005737801acde9315e298d9abc 0xa7eaf7a0a21350048ebc01239a82848d62c549a52d69a54b597863a6b354d6a8b4a158dd3b6a7815ab3794c6a8b5f66a3118562415a6b7a0a5123535a5f20a51249396b354b6a78048d73805cdef04ab7be0a512653169e14c5a8b049a6b94b69788a551e12b6948 0x4a518dd17562397f2b780125cd00496b001235c87289a413acde828c4953b594853569ee1a523400573bc2345ef4f1a52e3c578a00496b81235df97eb3781acdef00eb37a3da56b53165ec1235ac63a6af54c698b5f6722d2946784ad691c569bde004ebbc01235f 0x8714a6a0a5136048d734015ade535a62c123aef4eda51c012ade5f66a264e569d8a94d2423469a4ad651d4d6c8b0491ab81236ae8b15e292b5a78048d1793b594763eb37a3ca59b97eaf794d5a8b53569e002acde81484d002569a97aaf361a52465fa6b36065134 0x48dab40125df8b14d1a5ea9cd97ea7393b6a478b14e691735244f569e023adef8b295ae2ca56986e88d61a5249535a5ed3d697b8ee91e13c6a784ad69202345ce4f169e23c569b97f9a6d2c694b5f26a243469ae8a54d1c1235cf8754a6803adef048d6b43acdef 0x48d6ba5ea69a0048d797d9abc4eda920569acd00d77be3d569c8328494125cde8f152691b56274ada51e3e569d82e849425adef8ee95e23ca5784f1a5ed7e9a8d46491e23e546a9355a700126ae8b151ea2c548a9b71e2e5fe6cd8f151e92c69488f95a6a3d578a 0x48d765ea9bc8694d1812349a8fea77a3da5788f295ec02369aa7eaf394c598b4ed65e11826478ba95b5172634004ab350725134ed69a61ba2694f5a5f012abcd8b15a6d6fbecd531a5e056acdf8b95a697d9c8a16af3793c6a474f169213c5a69abfaf352c5a78) (l 0x536722d29347808da6b92c693b8b55a6e3c548b08d16b93c5a479729a6e5ec69a97f9ab53946784a4d91d2936784b1a4e24d58bc8b15e264f5ade8b54e698fadce63ab6f18e9dbc53269ed4c5a698fd6b7a3d569b535b1e035acde8b291a52b593741cd44a5fa6de 0x5ba76f23da56c4f1692c02adef8b695b012acde8f295ad3d694b4f16a2e1a23698f2962c01236a4148c522ca47b8b695ad4d597b06af3792d694c97a9a761c546a97b2b352b6a4708d1668012aef15a6bbd05123446498d26c978b8714da93c6a4b8b94da8015cdf 0x91a6b23ba5698ae95a43abcde53669f25dc69b535aa326feacd4f1a9212c5a474b16a2d0856129719a6d1b59278f15e261c52798f552692d694b049b7bd7e9d8b16737bd7facde00977be0c512653a76301569cd53165e22ca36982944e65ea6bd41c548e3da6bc 0x8f151a93b4a780566f791836278ae91a52b59780096b78135aef4b5a5f14d5a7c8f695ed4d598b97ea7356fcdbe4eda5e23da47b5baf2362ea56c5fa6af56e9b8d095ab353c5b4886e95a423569a0d5a7797e9c8d0d173bc56acef8a951a62c534997b1a762a5369 0x8b151aa2c536a461588e3c548a9395ef52b69788a54de24d578b8b55e2a2d547a9355a69afdebc97b5a6801234500973781246ad4b569e12d9a4b87689a57e9d8c4f5b1e21c52368b691a64d678a0056b354e9d8b535a9e21a323587288d52c597b4b169ee3c549b 0x8b2966e2ba578095a7782569ad8a8d5a52d69484f5a53001abcd8ee91a62ba3454b5a4e20a512953669ec025cef04d5a694e9a8d0aaf3780abcde8ba91b16c9b780d16bbd4c9a7863e7b358faecd465189e2e549c4f269212c6a4753671ec025cdf15aaf354d6a7b 0x4f6692e2c539b63a72f52b59488ae8da60a53460d6af363ea56d97ea6f94e9a8b4ed692459bdef4f56a2e0a21594f169ec023ade4f165e21a246908eb37a3da47c5bf7af2293478420d4492b39565bf3af56dbc788b295e22ca58b46158dd4d597c4f559302569ac 0x91a6f62d549b19e2f356ecd789b69e2e5da6bc8b5526a4d578987149192c9a3b4f269ed2d3a7b4b4ea2e3da4690d1a6b41246ac97e9b380125cf4ad28de0a52364ada8e20a514946d249e1a54694244c921a52394f1a9ec135cef05673792b564787289ac0126ac) (l 0x93963351926374ada9e056abce5366a323e549a46499e25c669a9315a6a5fe69a93966f66fe8cd9bf9f363c569a8b552281245de8f55a681269ad15a6f365dc69a9315e263c54798b14de4235cde04d177c3569cd4f5692c0569cd9bb5e301369bc4f2692e0c5136 0x4b66ce21c529b42448d02345ac424904e2c549b82949191b29374b129e128564753a6a30569adfabf6f392b5a492af37be2ea46b4ad68e21a5269096af7815abde004d7be3e578a5326a2d1923475fe7b362c578b8b952322e539a8b95e322e546a8b94d71193627 0x8ea55a56fce8d095a6bd0825135ba723401359a5bf7a316d9b7c4ed59226ca78b5ba72f62ea59d86895a412569a04eaf353c5b47535a5e14e6b8d86e891812369a868c914045ade97a9a6c12345a5316de12d693c87149aa5ecabdabf2f79091423829451a195234 0x15a6fbd4d6a7c00966bc2369af4f569ed6fbcde5bef73a3da9bc8f6962e3da59c8b28d2e0a13594f565e0259def4b4e5e02acdef8b695e23ea68c8e591e12836578ae8d1c02abcd096af363ca68b8688d654d567c8fea6f94b56788fea7397e9abc8fa9af56d9c8b 0x97a9a725ca78953a722e2ca46b4b129ed092314828c5654c5a6b8e959e23ea59c4b5ace12b563886e88dd7e9cbd4ada4dd2d5b474ace9e02469af4ad64e13d69488ba91b53d467c0096bbd3d497c8b952764d59bc97faaf23ea59d004eb792d467c8fa95b012346a 0x4b4e9e21c539a97f5a6d3d6a784b2692d4d9a8b5fa76f22da3695feb7397f9ace0096b362da46b8b54d254e6a8b8754e681349ad091b7bc1345cf9355ef01346ad8f6922d2c697b8f6966e3d549b0d66f350934120d1a6b21ca2468f291a508562304eb3be4e59cd 0x8b14e2d4d5c8b8f952723954789355a6e6fe8bc4b5b0ea2c569a5b6b22d4c568b5fe6a2c59bcde00d66b801245e08d1aba3d548a9355e2a3d547a0d17378146def8f691ad3d6a4746cd91c15cdef4f571e23d678a004db7c015acf4b1692e6ed78b4b571e23da678 0x15a73bc1569bc531aa6e2e59bd4b12a2c0569de00491705abdef5fa6a320ba56900491691b2a780496bbc235aef8f951717faecd8f95e723e548c8b94de62953488b95e24569cdf051b37d3c468a8f15e2d1856274b1a9e22e545c6bf7b352c69784ada9222e549a) (l 0x46c991e3ca67846c98de2ea6bd8b28de16fde8b8b299e11826348ba95ac259bef4f559ee2ca38b46098de2ea68d0055a6a2da59b0049a693b56788b295ee2ea59c82849a415abcd868c9a43569bc4f16de17d9b8c9769a6e5fa6be08d16b4569acf15aaf781269bc 0x82889a61953788b68d653c564b8b6962c23478946d64dd1b564700aaf78259bde868916619247800ab3bc25acde8aa55a423abcd8ee99e21a23455fa6a2d18563445d58d001259a8fa962e3ea68d53559ed2c398b00d5a694c56784acd91d2c397b4b0e5e23ea9cd 0x8f96af22d569c08d17790934279356af25edabd8fa91b53b49785396a323ea46c8fa95ae3a94695396a34045aef004e7794d9b7cabfaf3a3e549d4b525f056bdef0491abd4d5b8c116b7bd6fcd8ea7eaf362da57b8b69af12d3c56832848e3facde4b4e5ed2d398b 0x8f96af63e5acd8f291ed1b36274f129ee3c547b46d689d1b39278694da619524786e891c159cef4ace91c035cef048dab001abde87295ed2b56484f165ec67bdef8b95a763d5abc4b56de12d564c4f56de11b5a464b16de12c5b479baa3366ea7cd15af3793c78ab 0x5326de23d546b97ea6f63da46c08d6b780135cd04d17361c5346004926a1c5249004dab0035aef420548d3c4a8b0d6b3bc059cef0d5a7381569ce0d673794e6c8d53972365ea6cd9baa2f22c548b539aa365fc6ae4f5711a3ca46b97ea6f068bdef4b0e9ed2b9a47 0x1177bd4e5d8c8b28d1a1d529b871526a5ed9bc8b55a6a2d539b8f5522d6d9c7b8b551f21da26b4ee69200159ad4b5b11d7f9ade4b5711d2d5c46539b6322da46c539aa325fd6ae8b5522d0856374244c9e1d534953571ec2346ac8b6922c1346ac8f69a2e1a3246 0x4f529ec135def4f5691e0c51468768dee3d547901673792d4a7b4b5a4ed2c473b53571e24d578c8b68d15afcdde8b58de412379c4b5592e5d669a08db7bd3c594b4b571222d578b4b5a9212d6a788b552252d6c78004d77d19364719e2fbe0c52464f669ee065234 0x4b5aa2d08564797f9ab00126ce63e6af53c568b048db3a5fe6ab4b169200159ae091a6ba2d536a04d177834569a15a6af0235adf87288d81236af048db3e6fc8de4f569213b9a784f5b1211936284f165224d678987549261d539b875526d3d6c4787551a94e5d78) (l 0x9315a6d3c4a9b871526e0a5159a7aaf36aecbcd4f26d212b5a398a959e22e647a0049bbc2379ce8b95e286789ce8f9522a3e547a8f95e263e54798b18de4126cde9395e265e669a8b9522a4e578a15aaf3e6fe78b8b9516a1c53798f9522e5feabd9bfa2f52c483b 0x4f26d5c239bef4ace5e23ea9bd8fa9b352c368b8a4d9e23ea9bc4ed591d3d564b8b696ae2da68c8b699f22da3ab004aaf10923174648de22ca37b8b291e23ca478055a6f81269de048de242569bc82849194d698c9ba9e34123abc9b69e262963474284914045cef 0x55a6b013abde04d1a681269af049a6b012469a04917bc1245ce04917341245af04916b41245ac049166812359a048d1e412345f048d17412345c02af7bc05abde016af340569bd015a6bc0569ad015a6b00345de0056af001369a00491e401245f0049174012379 0x4ee691d2b9a384a518e12936484a4d5e1293547464d09d19264746490dd09124742448dd07562341d584d0513241a337bc67cdef15ab7bc569def0eaf7bc35abde0d5a6f43569af0d5a6b43569ac0aaf7bc2469ad08d16bc1abdef055a7781569bd055a6bc1569ad 0x8b551e62c54898b151e62a346987295a61ca245868d5a60ca569828d5a60a256982855a60a1345828496605312481448d1afcdbe63e6b798f9ace63a6af16ecd8b5baf6316ebd785ba76316e9d8b5ba75e16e9c7d5b6b1e16d9c785b66e316d9b7853159ed4b9a78 0x8d5e24259cde82484de092138095a73aafebde9bf633a6fa8de9be9f7a6ed8bc9b29e265fdabe97f5a6a5fc69a97e9a6a5edabc97b5ab25ed69c97b5a6e5da69c9769a6a5ca69a93d5a6a4e5abd8fd5a6a3e54898f695a63ca5698f152263a54698b695a62d6479 0x95a6f52b36488fea6f16fbdde8fea6f52b36789be6f7a3fa5698b69a2e2da38b421584d18564753565e21ca3598b691e119355604d16be2ca67b8b29a2e3ca67b095a7363fa9cd4b0e51a3da68c4a0d91d2b36578ae91e012abde46ca8de3da67c008ebbe396578 0x5ba6e323e549b9395a6c359bef53969b63ea46b0566fbc035ade5396a6d4e9b8d460d91e3d968c864d1e0156ade5fa6f340235af4f56d214d6b8c162f7bd4d9b8c0d1a6bc3459af5356de13c69784b56d222b536963e6af8259bcd4f159222da37b8ae8d222da678) (l 0x86889a61ca56b4b668e13d9b4857ab1a56eac9a08d73bc359bde00eaf34056def4f5ed325e669d86e95e13d5b4786e89220ba2598ae8d183abcdf8b951ac2345cf5396a2d2c5b489baa2f518243708eaf7801345a4688d166ea7bd8b56af12b4a78979aaf58e9bbd 0x86548e25ec69b8f95a725e669c4f1262e19524897fa7341234899bea2f22ca48b8b28d152d5b46872896c01238900566bc0569bc5bab1f62c535a4b164d52b5a378b151ee2ca39b8b96b36095124008d1712b46374ad58de3e59bd8714e6d19362404d67392d6b48 0x4d7792b467887688d40135af83284d52d3c9a8fd737a0c51238314d194d6c9a008d6b80235ac4b12a6c01246a8fd5b352c369b4b0e91a3f5ace464d9e01245cf008d73a1932484b0ea2e5feace8728e2e1ca58b460d49003acef4b1662e3e59cd82544a13c6a8b 0x4ace51e3d59bc0096b7d2c59474b5691d2b35478f696f23da49b8b691662da3465355a2e6fa7bc8b552322d57894b5b1223da7890d177be6d98bc04d26bc1245df8728d261da349876962e1da38b0d677be3da478460d8912d5a8b0d5ab792d697b4b4ea6e3d546a 0x9bea334056aef8f55e2d1926384b1592d0913474f5a9ec235def8fd52693c9a789beb3782346af49d58d52c9b484ae6920678cdf8b566f20c52360096af12934474b159225da78c4b569ed7eadbc9b69ef16ead784b1ad200259ad00966b13d6c9a97b1aac059bce 0x4b52a2d2d4a780491b7d6eac8b04916b92d9a3b4b1ace22c5389049737e2d53794b26ce11c5a3597ea37a3c556915f37bc2369ad049a73a6d978b4648c9c01279c63f37793c784b0da37be3e568b4a8d5e22d578c4648d210756144b165e12c3a788f591e52d5a48 0x87695a53d596c4b0d92d3d4a784f52a2e1da246004d1a93d568b8f55e313c6948048de761ca57886548dd6dac7b4f52a6d7dac8b87552694d5a6b53669e16eac784f5711e1d536a97f5ab21d546c46ce89c02345d87695ee1da57863e6b352c4978825449d8f9abc 0x492253c59479395e753c4a6982948d24e569c00d73793c49780d1a73a4e59bc8f19e293d5c488f192293d6a48048eb357eac89004dab41279cd04927361d526a876966e6ea78b5356a6c159def) z z)
z
z
z
z
z
z
z)

open T8 in
private def pktPacked : T8 := (n (l 0xbcdf345a378b1acd3acd2569246a347b256a2378abce8abc345c235c3467569b89bf23591267bcef015a469b135a5cef48bcacdf89de59bc124748bd345e69ae346a78cd2346013569bd8bcd7bcd234801232478adef478b78bd89cd2347bcde235a69ac5acd35673478acef123469bc25675ade0125cdef125aacde78bc1235 0x56bd0569269a013424691237025a35696bcd68de023659ae56ad056a789c23793bcd569c56de8bde35ad39ad03472acd356a469a79ac79cd278b5cdf235d69adabde89ce59cd236a5aef347c024556aebdef89bc79bc68ce89bd6abc56ac23492369245a234b4bcd5cde6acd59bd59ce012a47bd15ac34690235123a235e247b 0x348b8ade56cd15cd478e569d39ab01371345245c1348369a234a457825ac013a89ad5bcd59af235b38bc38bd79bd5def5abe045a1246247c345b69af235623673abd359a2abd129a029a3abc59ac3568234568be0145467b68bc89be1279abef145a56ef2479245e36ab346c69ce5abc245d456879ab248b69ab59ab9cde349d 0x12480124125c1359459b8cef67bc136a36ad389d7abc3ade5ace459a247a059a0246159a478d48cd8acd67de25ae35ae13569abe123634592abc1467abcd79ad78ab6abd68cd68bd5abd59ad56af4abd489b3479345d246824672459156a156915671479124523ae23ad47cd456a12499cef9ace79bf9acd1379378c8bce126a 0x237b2368256859de3468356d789d79de0234367879ce126926ad29ad568d015c57ac567c15ad89ae239a6ace489d38ab1349 0 0 0) z z z z z z z)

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

private def initPktList : List Nat := [0x4567, 0x5689, 0x569a, 0x579a, 0x589a, 0x678a, 0x89ab]

private def buildInit (s : Clause) : List Nat → Option Clause
  | [] => some s
  | q :: qs => bindOpt (applyPktQuad s q) fun s' => buildInit s' qs

private def rawInit : Option Clause :=
  bindOpt (addLit (0, 0) (tri 6 7 8) false) fun s =>
  bindOpt (addLit s (tri 7 8 9) false) fun s =>
  bindOpt (addLit s (tri 5 6 7) true) fun s =>
  bindOpt (addLit s (tri 8 9 10) true) fun s =>
  bindOpt (addLit s (tri 3 4 5) false) fun s =>
  bindOpt (addLit s (tri 10 11 12) false) fun s =>
  bindOpt (addLit s (tri 5 6 8) true) fun s =>
  bindOpt (addLit s (tri 7 9 10) true) fun s =>
  bindOpt (addLit s (tri 4 5 7) true) fun s =>
  bindOpt (addLit s (tri 8 10 11) true) fun s =>
  bindOpt (addLit s (tri 5 6 9) false) fun s =>
  bindOpt (addLit s (tri 6 9 10) false) fun s =>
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
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 5 6 7 (by decide) (by decide)).trans ha.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 8 9 10 (by decide) (by decide)).trans ha.2.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 3 4 5 (by decide) (by decide)).trans ha.2.2.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 10 11 12 (by decide) (by decide)).trans ha.2.2.2.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 5 6 8 (by decide) (by decide)).trans ha.2.2.2.2.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 7 9 10 (by decide) (by decide)).trans ha.2.2.2.2.2.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 4 5 7 (by decide) (by decide)).trans ha.2.2.2.2.2.2.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 8 10 11 (by decide) (by decide)).trans ha.2.2.2.2.2.2.2.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 5 6 9 (by decide) (by decide)).trans ha.2.2.2.2.2.2.2.2.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 6 9 10 (by decide) (by decide)).trans ha.2.2.2.2.2.2.2.2.2.2.2)) fun s hs => ?_
    exact buildInit_sound hp hm initPktList s hs
  unfold initState
  cases h : rawInit with
  | none => rw [h] at hraw; exact hraw.elim
  | some s' => rw [h] at hraw; exact hraw

open T8 in private def ml0 : T8 := (n
(n (l 0x1b9 0x47 0x2c0 0x35c 0xe8 0xea 0x1a3 0x1b5) (l 0xd6 0xd8 0xda 0xdc 0x8f 0x99 0x22 0x24) (l 0x26 0x182 0x1f0 0x190 0x1fe 0x282 0x46068f11166a27 0x46068e6ca222ab) (l 0x1a3c4455488052803340056150d0 0xd1c018d1 0x1181a3c4455510852002 0x68e00cd0009 0x230347888aa8d823614864c01009 0x46068f111552bc3608d91c0a4 0x68e02507015 0x68e00c50809) (l 0x10a4727ec0721e 0x45e3a80d02da27 0x68e02451815 0x11822f45088a8ecc99a1 0x22f3478a11156c2d05a400c042d7 0x4608bd16a29450 0x11822e34783e0257a444 0x347012bd16c2d05a40088b20e) (l 0x23045e080750010cc55416d1c993 0x1178ea38f22c4e5008a3 0x45e68e0257a2d414a4cdb8b72 0x22f1d61a08ec52993 0x25527416a0a0 0x22f34788a1f4661d60a264cc6a27 0x45e5b01f466238 0x1181a3c510111116a802) (l 0x4608bcd1c044445aa00d79238 0x68e022222d75aa00c8b0cc473182150a1 0x4608bd1722d452 0x23045e68f14404444 0x45e68e021c78033a87591c993 0x11822f0400131146823b00464c52015 0x22d45142402222b8f472bd852ad3 0x8c117a2e45a) (l 0x13971a008669b1 0x45b32662c010210fa5fcd833f 0x8bd1722d80888a64cd51ac3608e8019a0 0x83266b0cf0a5 0x80066c01f10e2183402c193 0x10d1801ad91ec8e8d0b8f 0x43460068e9c70d0214430d803e 0x86085470e39c6ad2))
(n (l 0xe3d1dad9 0xd138d1 0x223045f21400cd005a07c6490838c 0x35af1822f8082146802d192 0x880850ce326e341f1068a27480a97f144804be93f2068eccd003 0xa842004100680a3 0xe340a8420046862fad8 0x21a025c4a93) (l 0x234243e300cc 0x468466a3b 0x48425246c165ad14001b1ac006 0x234318066809 0x2d908718004002 0x21c60430ce0d621a0108056c0a5 0x43430110032d8326ae80917e 0x10648030b4) (l 0x87180018f7 0xb00b 0x8303f 0xd00f 0x5704d 0x87908 0x5c057 0x34840) (l 0x60041 0x84041 0x10015 0x5a053 0x638c2 0x8790a 0x12da56 0x2c83a) (l 0x4183a 0x5d059 0x61043 0x66043 0x85043 0x8790c 0xeb9d4 0x12da58) (l 0x5e05b 0x36844 0x4b844 0x62045 0x67045 0x86045 0xa10d1 0xce98c) (l 0x1501af 0xd099e 0x1069e2 0x1079e2 0x110a1e 0x152aa2 0x1a0b3e 0x1fbbf4) (l 0x113a1e 0x155aa2 0x1a3b3e 0x10f1b1 0x1511b1 0x11ca34 0x15eab8 0x169ace))
(n (l 0x1c3b82 0x110a0e 0x113a0e 0x113a20 0x155a92 0x155aa4 0x1101b3 0x1521b3) (l 0x109a10 0xc9938 0x113211 0x155295 0x11b211 0x11d237 0x11c213 0x11d239) (l 0x1ad359 0x16cad6 0x1c6b8a 0x22ec5a 0x92058 0xa10ba 0x9205a 0xa10bc) (l 0x11a174 0x11c18e 0xc0a809 0xc04853 0xc0790f 0xc079d7 0xc07a5b 0xc07af7) (l 0xc07bad 0xc2c80f 0x6c018c3 0x3340182f 0x1467833 0x20817 0x5c849b1 0xb64799a9) (l 0x21819 0xe0408a5b 0x2281d 0x11383f 0x15583f 0x1fe83f 0x6841fabf 0xe241fa93) (l 0xb64839b1 0xe34839b1 0xe36309a7 0x2487815 0x240a9d7 0x240aa5b 0x240aaf7 0x240abad) (l 0x240a85b 0x84048c5 0x33c04835 0x6380f 0x87c8780f 0x43d5180f 0x43dfa80f 0x3d669d7))
(n (l 0x3db49d7 0xe0407a5b 0x3e28af7 0xec078d1 0x2181b 0x33417a27 0x33417aab 0x33417bfd) (l 0x4c1e8d1 0x2281f 0x6b56c8fb 0x6b5c68fb 0x113841 0x155841 0x1a3841 0x1fe841) (l 0x104d0abf 0xe2420a93 0xb64849b1 0xe36309a9 0x63815 0x5487bf5 0xf40a8d1 0x22821) (l 0x3455583b 0x113843 0x155843 0x1fe843 0xe36309ab 0x113845 0x155845 0x1a3845) (l 0x1fe845 0x114d0abf 0x435c69b1 0xe36309ad 0x16ba27 0x1b9a27 0x214a27 0x1c5aab) (l 0x220aab 0x22db47 0xb64d0a3b 0xe34d0abf 0xe3d6aa0f 0x11156aa0f 0x83e2fb71 0x118549b89) (l 0x16c9b3 0x1c69b3 0xb5dc7a21 0xb5e22a21 0xe2e30aa5 0xe34d8c61 0xe3e30ad1 0xe3d69c61) (l 0xb65c7c61 0x100f00d 0x800300b 0xc1f04d 0x141f051 0x1c2983e 0xc1f077 0x8278ae))
(n (l 0x82a8ae 0x2420053 0x10007859 0x1002d813 0x242007d 0x10007883 0x100268a1 0x10009885) (l 0x10051851 0x202b8b4 0x144070ba 0x27c070ba 0x3302882e 0x3302b82e 0x1345e012 0x13467032) (l 0x34026838 0x542105b 0x5421085 0x14c210a3 0x10852859 0x2840a0bc 0x802c8c4 0x284100c4) (l 0x1641a0ce 0x20c1a0ce 0x2841a0ce 0x14c6803a 0x1f46803a 0x2846803a 0x1f49f18b 0x1105285b) (l 0x28c6803c 0x16ca017f 0x64c52974 0x64c52942 0x5fd1b9e2 0x8e4c69e2 0x804d023a 0x68142abe) (l 0xb44d02be 0xb4cd02be 0x83942ad4 0xaf5072d4 0x8816b285 0x8815ead6 0xb6142a34 0xe1cd035a) (l 0x839c2b70 0x839c3b70 0xc85c4292 0xd65c4292 0xdbdc4292 0xe3190ab8 0xdbdc62b8 0xe39acace) (l 0x118207b82 0x109a26 0x898c9a39 0x14baaa 0xaa8c9abd 0xaa969a01 0xaa96ca37 0xd18c9b59))
(n (l 0xd1900b6f 0xd19c3a85 0xd19baa37 0xd19c6abb 0xaa96ca39 0xd19baa39 0xd19c6abd 0xd19c7ad3) (l 0xff22fb6f 0xff230b87 0x1176222d6 0x118215b8a 0x540b007 0xc0781c 0x64618f2 0x43c79011) (l 0x1f8f2 0x1f8f4 0x1f8f8 0x698d083f 0x83c1fa14 0x3d80990f 0x3d8198cf 0x208f6) (l 0x43c078fa 0x334178fa 0x208fa 0x33417908 0x104d09a8 0x3d0b1d7 0x1050b20f 0x3f06883b) (l 0x218fc 0xd4850cf 0x3448503b 0x10cd09aa 0x7482ca11 0x74841a13 0x335139d2 0x9582ca95) (l 0x1654aa60 0x10d4e293 0xf4860d1 0x22940 0x6b0d0845 0x6b0c986d 0x7510885b 0x75109885) (l 0x89cea0cf 0x1150d20f 0x961558cf 0xa4c22a9e 0xbd042b33 0xff5d50cf 0x344eb227 0x75852a13) (l 0x3452d2ab 0xe357b1af 0x345d63fd 0x1139e2 0x113a1e 0x878d0a3b 0x155aa2 0x6855faa2))
(n (l 0xa896aa0f 0x155acc 0x6855facc 0xe259f293 0x1a3b68 0xe25b4293 0xe34d8b68 0x1a3b80) (l 0x685adb80 0x83db8b80 0xdcd10b80 0xdd4d8b80 0x1febf4 0x1fec1e 0x1fec36 0x6c62ec36) (l 0x838c9a39 0x109a20 0x880c9a39 0xdd51cb82 0xfda30b85 0xfda30b87 0x117db7c38 0xdd62fc40) (l 0xe362d461 0x10e30003 0x21c60 0x10cc9002 0x10cc938f 0x866491886a538110020a4 0x866491bb55142a71f80b4 0x10d69b8d) (l 0x21992 0x43 0x6b 0x18 0x1a 0x1b071cd180423a3420f80190a 0x12ff451815 0xb06c0049a107c0850000e) (l 0x71ab6452c61 0x14a050261ec 0x38901268149803 0x1c58a5712024682d102868050840 0x46071edd4d0ad1 0x8c0dd4d0b47 0x1c6ad914a024d80d0 0x240a8bc34116dada3a) (l 0xe2d1c0a536034486a925a205cf690e 0xb00246883d474b491a4456b60c99d36f 0xa501234409004 0x2387120248410c5a228cce0d1 0x71ab6452809 0x46067ec0e2f450 0xe356c8a5 0xa596ca3614864d5e38f) (l 0x38d14868230bfc 0xe356c802 0x8d8108593606340410a 0x1c6ad904216630809 0x38d5b3185428a1 0x1b25b200c109ad 0x71a2923083f 0xc68bfd))
(n (l 0x1c6ad9 0x1c6ad3 0x71a29230347 0x38d0048e0040cc 0x1c7aba0041656b98d0128691ba350286790610d 0x38f574b5c04a1e46e050fd90c 0xfb0c4434038f2 0x38d574b5cc68092188dc0a21e) (l 0xe362d84d2f65f4848a257e054b9009 0x71a29230002 0x1080286c0c6808 0x1c780301233d0d821 0x71a29230108 0x5b1181a32ba0065ecc6a1e4708600417e 0x71a2923021e010750bf814 0x1c68a48c0b5c0497f) (l 0xe34524602f6634e921e 0xe34524606d0020bfa1e 0x38d1491800497f 0x1c68a4 0x87bfd 0x43c10bf5 0x15e21e0128e410803 0x1c6c61) (l 0x71a2108721e 0x2a634c900344edc05db47 0x1c6808 0xe351cc5e6e2838633f4 0x161fa90f 0x11822f45a 0x2c0c7 0xe350f015) (l 0xb03e07d10f 0x38d8be10113815 0x1c6a39 0x160ebb69 0x1c69d7 0x71a00d6b90d 0x1c6803 0x38d07a01cea10c) (l 0x38d 0x2be 0xf452993 0x14a6482284000443866460 0x5299208a3f07d0d1 0x8a340bfc60 0xc904553c00d1b461 0x294c9045) (l 0x8c2e3d07841 0x3d57b1840980f41e78c0a38f 0x3d14b184bf80401ea791b814 0xf452c612fe04c0129e70c8dc0aa26 0x3d3251840980201e1011b227 0x1e8a58c25fc02002 0x296309d63c078d138a2 0x294c946100800c1f2cd710460071e041e78c7ea27) (l 0x324054422ab71003850a365b2b4c5da56 0x1e8a58c25fc022ab 0x30771850f3f4554a714f21831ae3907237 0x603a30aa27e8a714f18d71c8391b0a5 0x8c264c1daaa340345b732070c635fa291 0xe31a64ccf285716b6230802 0x1642d28554518401b8f 0x164d005a54600dc7c61)))
open T8 in private def ml1 : T8 := (n
(n (l 0xe31a67951802 0xc685933c05001aab 0x59006024ea227 0x59006025d53fd 0x430683fc5ae33e30b8f 0x164c999f04200c1e809 0x3268e0d0c60 0x18d32620cd0a39) (l 0x18d0122151c0178c278d55835 0x38c68a4 0x1c63630abd0d8169c58d007a8496b808 0x314208555809 0x718d324aadc40bb2307ed2d220 0x718d8c2649558bb14646167a21 0x1c634d0461 0x3b2fe00cd0c60324054a18bb) (l 0x6684d8a57 0x718d 0xc61a132616630c5c 0xe342b60ea193 0x1a13c6014518a4066cc9c7c61 0xe3420d40a0a5 0x342b601a8a3148891c0b322ba02457b8e 0x1c6856c005) (l 0x1c6856c009 0x1c6856c38f 0x1816 0x401e 0x7b10b 0x29834 0x1491a1 0x1c3abc) (l 0x16cb8f 0x23045d 0x102e 0x15d17a 0x15d17c 0x15e18a 0x15d17e 0x15e18c) (l 0x2302b4 0xc92bc 0x2302ba 0x2302bc 0x18c3 0x87c0190b 0xa8c0190b 0xcfc0190b) (l 0xfd40190b 0xb34019d3 0x107c019d3 0xe0401a57 0x1185c0a57 0x1f9a1 0x209a1 0x229a1) (l 0xa85b 0xa885 0x298a3 0x52859 0x575189e2 0x190ab8 0x618f2 0xc7c10b))
(n (l 0x9605e99d 0x6852c0cf 0x68468a5a 0x1511a1 0x1661a1 0xd014610001015 0x1c6856c226 0x71a1) (l 0x6800197f0123414a460 0x57a00c0490c754e2e30a38 0x1c00cc90a5 0x36b318450a8543cfd14e29e462b550715f 0x6d66308a1544a154f009 0x230b880b6dbc1aa01 0x7003 0x7460) (l 0x396caaa 0x1c148fd1b0880431a3238 0x38290097f88c0fd2d93609650f021 0xe41ce381aaaa 0x3907015 0x395aa0e 0x20f556025080cf 0x291168be8e500a26) (l 0x3907aab 0x8c283c04853 0x118507841 0x11855ab8b0b657c04a11 0x395aa27 0x1cad40ea1f 0x72b5 0x400e) (l 0x193880685b82d7 0x5e14c3ea0141c8e16baab 0x20010a4 0x3c29b8b8c24652d1a1 0x2029a0f7171848cad5 0x364b5e302ab 0x4002 0x21073fd) (l 0x420e 0x2029ad5 0x2029a27 0x8 0x28a30853 0x220470aadc40580b68dcd0258 0x83955815 0x5f1850099300e839b9aab) (l 0x25a3084d41ce2c0785b5b28d8682a3 0x5146109aaa85205b5b2a88cf10e 0x1185909313c6101558a444e3401c815 0x8c264d07aab47016c19b8e 0x1185c58580b689cd02a3 0x46124a16d13b85 0x8c264c268177161602da39 0x46150a1340bb8b0b016dc7aa3) (l 0x230a0f0b016dc7ad7 0x10a2 0x85a0a59 0x11855580f2302f5b79fb 0x518507192 0xa38c264dc58a5 0xa30a0e 0xa30aab))
(n (l 0x41e0841e8d1 0x1461 0x8c0e24bf883 0x4e240aa93 0x2 0xe 0x59 0x1d7) (l 0x15 0x45 0x20 0x10d 0x1d5 0xd1 0x38e 0x2d9) (l 0x20e 0x2d5 0xa5 0x5a 0x226 0 0 0) z z z z z)
z
z
z
z
z)
open T8 in private def multiLits : T8 := n ml0 ml1 z z z z z z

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
    else let (x, br) := br.read t 11; (1088 + x, br)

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
(n (l 0x79141c1436ccb8fa201807a42b0001106a205801ea614a6263400e596000044003c0a654050f9a198399e42c730c380a2e06a08c04d807281f581889e0b4c981a0640c5439221e54402d5400290128126441180423351c6da0660681906128965329144a04f2713498632cb3196512892482398ab18c558a4421908825f24f8a 0x38da26321839868608dd0060b4190a80120d81008d336230a906a2288360800d0cd0621b80dc050fb234d0c8323c860cc1cc3429c6d1319a48243ea8822e04000034510880c5a1040e01a0114252200000199832a01ea3ad0ac221a080a0908819933019eb2a0208a00cc2081c0007078c00481001b00a0ce4240fc01c8660e6 0x168513ccde378c8c504580d032182c990b8a82f26331017004314050c42a6074808488a08d00a0cc61913012402192a9220fba1cb609121ba00c16832024234028332220242882700243182374018a50c60000a1398242888e0f30c9bc1a82d1bc0c80e00078e61a14e36898c242340282606c3080485102637c3f0331bc0c85 0xe024a245e6aa15219fe1d0840e01b04023045c1780a032167a980b80201402a98a074548c4172c24105ba631468f1027f331eb323c92032ff1b7c3f001f90c1cc0070510269c20b48b110fbf0a03198de0640700d11144c86087528142ac028010000fe04c1b8e011e09fe19aa8aeb8003202500203caa039699147d02c380d4 0x6b2050340126aa059464c8f5611904a09c2a81211a0147204505e5601b00208068636186100028c502e31005d0087e90e00519992435502cb3a3a51bf049500b8021240bc62179c5ca98a91246700b80218811594cab852122298105d0f733de52c2250082008178ab0e00a2efca92ba88490c874805008238c55831220e205 0x91a28c225009f2100f0b267b844aa0007bfc88264c1ce2a3fa94228f8b430db44c71039a58a3105291a18e05cd4d92e9575c1840200000484124124f0d94fe28a80ca630250ac67c0000f0c83a55174792d6c433c1b08184020d740192b7ed0a61e0bc0115502e2bae6182c86a550378643e46591400205e114108c502e31001 0x801b9041c8806e115202500afccd44930a209c1811d000124c43701b80a0e247424824548a52f3100a70c872c9451a0d0090a60840dc10055238234100bd71c0aa234563c243245300505c4008405642b02912203c28033ba9c321cc82441b9a0005dde6620db4a91e267f8208860329903fe86e5e71b0c42a4608dd00615836 0x904e380cfc0cc0910990c1cc341b88b20309e0a81c846093f3288090620306a1240239404e262402a04a20345001b40d22091e038068321d94064a24067e0662d1ff1b7c6f0dc040000e71d08b5fa9c01b67944b16869a190c1024427590282443205014c0a42209804f8dbe5640001e0c845056859379990130091904a0b407) (l 0x91b86bbb70100b9d08092382d6e7f0241c88c8270aa10c80dbc0e61c034484680743286fa811688900342b41bc96570481735338c040cc0d021c46a3501cc4443a0e02106ea8f91e072383380840b9a9e664922c0c89c808298ae0e00d82006218605c0100a06e406524006c028720ae2ae148105ca01282081c092c51f65041 0x268860e6453b040515655473f0332f2003b842c84884f331c849003fa0cc3018b40d0618c878e8408d924f04e304e2441c88048530400685caa8e70a1280fa6400f00002601122370c8f048e52b61c088232c079320075150323c001902881c06a38cedc1820e21681a163317210c319101c0a9bc39c7ca44250410a23940088 0x72290810a608a00d97984801e0a2708218e739887d020a0621d122b1c900306a1bab46478078794790f052090e3d112002338d1f581889e05c310020140dc919200525686504d7140c870810748991212014865079ab9580040e40b431280410c40140b8020920a00a0747215806c0082001d3430b3d1b71b841145c12144380 0x4404c02c420c482070147ce64332f227f9fc09072158094138550862e7a623e32c6302102e0080487194c09514814887b8941883c928271901cab4a5600913058083816c73564108d23c58f1341145c224000c843cd215804e3200103003a686a523431c0b9a9d44ca0080480a248237e000fe012862410e11d01343504f7738 0x28620e947420b80201469c0e8b1a26050fc674c8d654a46863817353b0e24ca0080480a2480000251fc39d0e01681c05006868d25b2202075f982414045ce4840d835032a71c2897018b40d141986320020a0da409739210360d408a9c6ca2594c1480212208458d1ac420a2064647866b405cc880202640a03a6682980205c2 0x804e9d01da84e320000020b2540600740716871d24239c46dc1204eb481da84e1282a0300ec40f3523083891d68cc0280e08dfb20000ca092c8338e3a015c847388339c88214e91401b06a4c400f7082186473d0806f41c56f3962130e2c41486406816901de6c304a0001b3324e70423a903eb502462d0380481280f0640686 0xe801413c38b98049a99c60200a489784ea0e4092c90c1ceb26478703f033182000ee102420613ccc721248354188ca3140b8490100901449029829004244d482120b4410380a3e7f024104e42b0138550862e7a623e32c6302102e00829812a2902910f71280f34a00809105094a04691e070ac8a2fa902240021e1d68c80474 0x47400a0e243012d9278621cc1940481735338c040e7a144bcb39d333248120c8f708219de902c12131c87e066070a0c03f01f6a9050594001d172d9c90031731a8020c214a048793b93c661010093543a43ffc1a51e0d227b840a464801495a194135831f121205a48af280411201a626564517d4907a50d44720361201000e8) (l 0x6bcb904079a82135a5004048828411a478b438a00d83514a5645170e1092321dc20871d03308a07d008308528121e4ee4f198404024d50e90241ffeb439400692408f112173570a4082e50092d20115e1d1722e0523a0011a802a4700923280900f09bf209a802a4900d3132b2b43924145d430823c10d872090012c1b646007 0x154c80000081801d34308b9c08506c328490480a2481044a154218b98e6003964241de8f15099942482405124082ac04a4288aa10c0d815a02b1cd79f010530520844887f0aa0042406c390ac00ac360449220a4740020fe084d311f1963181081700402438ca604a8a40a443dc000a00d8ca1d38a1993422878044a1e282442 0xc04c2ab1cb1a969323cb2f626e7b9661118504702701e254d80192658000c8266015686304a058e592939eb0cc6a578ae87b268d93ae1af1ca6b82b881031459655769d88003f80102662652160578ea0305ad1281eaa500045787a228b20f5815c10e4e52653260f340104c05eb561e4a1741720b5058b52782859690740272 0x930b181ba2581e0e40a40802f0a63805abc9e39848d22c364c56b4b9542985a05c0000f151a5839162283d9161122f46024581c1b3464c1200a97be5d621d8030f62007b98d43e502eabe6048251d05c9c86d4348315e10a1399f0bc219a0d103683549515a06484a32c0000f0c80261a20cd14486509c8611ee982cc60251 0x72932c8c4a8928290fd449645b9887588003847e221067bd8c261b403609cdcf924c0fb5630961c80f01005e148aa867003540ce110580100fa4c969709e0460f795464b08001228670ae0a0e9576424e146da072c23600c3d880188625373c895c93851930b181ba2581e0e40a40802f1c01ffe71824d905a2c26cc588002a3 0x7508a8e77da8cc00a0041115848b04f0fadb3710d2048a6040109082a1e5a70e81903f88221d47ea6601fa0f96a8023620259066b87e83e41ea6601d260c364250067259270e41ccd91650a31792b00e5670e2209ce343dc0280a13881fe6d19359884010e67fa20cfe5f919dc3c5170035dc8148a05503b41d20791184a9c98 0xc2b92f3720988b66e0b483601e13430e25461625a59fdc2f97004ed054252019564f4116dc125345c4881a37c3ced060624203fc029709e6500356e40155afc474830ae08c9984b4db1b525a384eec2234d16cd71722251910341e22a910ae8c015f0f24037f8dbe4b4b3822288116487d1cc0fd5980284a25807caa069ca2b0 0xd8ef1aacb600692e2b461a0cabc216ab34290a29b3979b802e484a8a93b81cd2e13cca010382404500914a138242769b904c439c5090046810851725c096ab80a2abc5a813914013509e913dd0cc06c20e85040f02cf3f0b32d220c2b88125e6e0b4913a1b11324192041412cc4192f00adacee27add16a04e45004d4b32d220) (l 0x706b00ed00a48cad0801ca00a81ffd9819bae919202f7281e24629306ece01bc03421eba300d4005e8fe40d58c145e80658b93c04390ae96a21aaa2d080acad67001552188d22d498129013a6b44efc46de2d516232b420b40545d1a5cde005af27e3be01e14426859ae8ec1280a6ad049814d080a48406f44b9bc1d8025d74d 0x7089e5195ac1ec2877e236e8c2acb54d868ba4596067940e355b9ad7e6711548a2171307c41ec19c3c9089809410a003e86244d3cc9482da4495b06cb078f1ad015125c2b87fbbc07a9be05a4f33820b29e4002e0f10a70c34be1058252058e88ae10f42523cce082ca7900f02cfaab70c0a74414688a24668584200544971c6 0x9124686342b24890aaada5ac189235e30a48524086043715df2e85c2683e447d238ada0dc998f819c23c80377b82f2b796e38c375ad49882ea2e7ccad082758a2f699e5195ac0a22d017d01ca7ffb85d75a3aa6421404c6e9e4059e8e24393dc1795bcb71c61bad6a4c4175173f6d06e2369e022aa364f311a4671e471450cc8 0x2878cae2041993cce59ca04038cf3106e0cc9e672ce51c823d51e2161080b71c706351da499474b924d43c906322b70516ea2c31955bce408ba5a85cf8b6ad83c6571022d04954d04eb2e8e3799cb4e394e2f97032b4202fa0397c200a807f6f2385c63902d418d71c4890262aa191172f6d12149021810dc577cba170b70114 0xb06b76560cecc2d9ac8ad72d72f03063616a82fb0a5532d3adc2dc2ec2cc305b60ea82bbccfe3dcfa3e8e6ac1750536092827b8eb035472c0c504b605ab05822b5d604a823b043607ec0ed81ab3d602ad15816a06ec03564baab00963f4798f94d44a519cb80f40ae2047a1cc04038ce01998f81284892b60cf1f424e9e6365f 0x9090a4d437ac9886e592d1f4a4a524a92148e9255232421b8245488a91121e92a521a155642427a9a484e590509aa7ca1314f5425ac808505c902628aca2b289ca2a2898b41627a9f589ea10ee92cb2cb2caac4652ab115420da5583fb10558ac1ed888a496816816719c671b65854a0eec2a50736152d35852a0dec39590b68 0xc966f4e80a62028ae5d093723fd1d481218803549c0d113c4090086d136a28166c44facd6a6a432269534299d132a2eade1c02665681284caa524c889054294c6a62530a19930297d4bc88851456c49754b880e52da1494b4a59438a82087059610deb2ba1b9656436acaa86c59510d6b29a1a944c52929450d8b28246927a93 0x115068d451611aab412d606b238d6814712d008e251911c0b3fa38162803c9f91baa6427d46ba9fc3416244f88d35898662cf6a7a4652c780d91541282734e18ca1023156794622cf08c15079182acb27745fa8508bd5e18962399140ce895a1b07e27645a2cea8b45aa13a29cd0d4998552ce48a850c54e28a259c1146a7c22) (l 0x238b4fa46d4d854f247d69d48c2d74b1960376538a9b54d24316d205ca99484a12d20ea29a9b0972a611eca9754b2a55528a9354923f16915942904832d1ea8e4570ce51a8405b41893303dd25a9b81441b89701429c4691c8b46238d68b470ad14a8946fad108df5a1d0b68db5a191dca9cbdb036578c1ae8d95a150c08d75a 0x60e643825a10a7b29e8a3f286868bf836b10ff1fd79a260ad2f76700357eba4aaa866ab94a0ad7093f5add2a4a9cbd6c93f515956aa4856894b5acd564ab15582abd55caad5930444a1ad848b12d2b4018aac482aaad45caa9030aa955424d972a016817553aa9925cb52a03d548812551a4a540a4912a5eabc0beaa2550aa81 0x4ad7cb9e2d0430f011b5c510c2100a3d5657a8bc5b58f2f3826c002fce022da568ce4dcaf1178b6b4302e245171053150b760d3345e168576be33304412acc5f46d51855afcce2c44a08daa30a440ce2c0e193608a25892e485008f07884051f4c915c7693610a1344a0043f0c0782010838ce33ab4061f47b9a62b7a25c14d0 0x5d4860a352353d3645e1ea04c143f72004a00b80400d4555005408f19d0c3e40ab3c4bd1861af836a0a28d28d7f10cb05de8a4783aae3382aa0e2d849f07409984d39c008e9a2100b139c4cc338f826a0d0ac1494a9988b2e708c2880e8d354b5fdb04d13c6ce39a15c408a62a8aaa1ab8df5e2c055fa30f7a25cb8b4c528caa 0x84dd2aca3cfa72ac341800351555365710603640155adc025210412a18df85e1180980b3fa20b8a5e007543085283597ced946d432546156bf19d0c3f391384152abc4615f233c17943253f95f0005f612054ec5087cbc102a9ba559479f3d104c6787fba14023cb0500542d4ab29afe08af34007d32431ac8d4b7c00eaf005c 0x809f1b50ccf3219304d54d5575c6c5c40684a32895f63a4a1288a25793ea9a10d546576211ecd4f78d6bfe29cd0125408b3fce820164c00fe832804a29962ae37d8c86144faa681ad26456155b74352d40ad674232a19a838b62adf1b10596c44aba9a9e0ea900b26007f419402514cb15323c024aa8febc90d0d17a36a8c2f4 0x54127ca805b32f8ad2ab6eb503053795e2b4106f1c101018d480534da00248153dd482553978805ea04062528153a404f8da86679900b2982a9da2f83620c56c84a32895eb63a326007f41d773756ac29a9fc506f408ab8ceb4106f50b23801a8a659292ca3fa902a4028049f51b11daa37251544af4d001838a86a8864faa74 0x8bc87a09e20ed6761c0a7fbb86442a1ca01b974a4da83fea6b9a622babcad4bda6b52ce4a72869f66a531449f2f14fc542decc4a7286bed00fb50594845ececb48379aaa432ad6e1910ad81490abf9ec86aa41297c20d442fb0714152f28147c3959d9722ca564a09956674294995051432412824d352117429e29d812abc82e) (l 0xc88504b02167811cf0c2a226b83b4d1a41d5116a2028453d42d2007ed248538e887871cd0e49e00de82c508dc80a16e6114b3b0d20600ed457542800fda2b8343149b52f9c405147c24d8c5e7ea96ebb1185c8852e1a10497400c9b500fcb85e593ee09b410c2e5d003b91730d2050a45acecb3d3f3e9225794f07228202bd00 0x9e8a10fda882af2dd5354a828c5fd205ff6ab4fd02be7e28a3e072cf004b021542de23d01955f43e000bcb8684125d00326d403f7a032abe86ab4fd02be0973c08e29be1dacf80a155356adc8853cd66a585842e31aadc03967a17838804a802e2e2a1c4f90a1e052b340254277151a92f085008f007c75420296ebd205ff147 0x1702e863af2435161d0910a5aa8ee87257427e230a625ae849fd8a604402c2814a0428f4f6b260c5c49b13b5b19e1d30bc5aa83cf03947972254b75021c8b500c4053f549b56807da978a7e2842e70a8041331941b52f0b7088518d4e2012a00bbe817150e27c850f02959a012a13b8a8d4978428047803e2029a41954764442 0x43a15f59f03ca38543a51e1206152ad7eafaa64f6e2b6d1a8715e727207d8a0a0b952356d2a001128100d96d941f2abeaadb990a656a9280be5c2da6d84f8f972f69e0597009765d0c55d4807e5ea9fab99003d065bce848953d150d5ecc24538dac43fc875087c037d6af29abe0baad868031001485521949c53f15f6280a7e 0x22964c00fe29970a112800e7ea8a2e7f2e670aedf467fb8ae34286ca92aefc147d6820de3820207f29c6d621fe43aad6e01990b400d45bc82b52f80406f41ca86ca4715e14ca09689a60515012a8fa4e15d43214d4044a15a97c0201ca86ca332abc678f8002f0e94784342a8895f54c9d4343d25090e8b752d6e09511286942 0x502397224412bc49551d53014543920b96626e5395d205ff3a805a812b3c08e29be2b02b542800f874a4629663da1303229780294bc0c00a0122883e2ea81ea04acf02393b1484b33dc694741d2846a152856b310574f02e24a32b850d6913bab353c09f7917020d3c1ac245535ce450b3cb850894bd51ad28c9d81a9e470095 0x7b9d2240b0112c894aa92876340543ee64d105450514b55143c4150f94cf70195a00ac1f551cfb95357e5f01e52eb36d4295db059f916afeb8aaa49a890a7f293ca018e6a3f29e40371bd49451c942352014d5518bbc13140c00c8cc455ac8142b949654994b21e683a80611048e601495456074a1cafa41242297c4208526c2 0x9d504d5149413008ef102506975a19fdb243a930a5d2bfbe29a908a6da852a04be44c000c3b15914b431280dfe90483404ee32c03ea183eea4317b648752614ba5c4b7e9fa817c1f145351cd55ef31d6d202ad640f00006771f14223eaa39eaf3ab40b02a28260109251f10cded92e9512124b74a009392c865a8005295d0906) (l 0xa91ad9c087eb6134048c8a41a8acb51925a43740185d2d9c087c1b52f94495c8b15147291296402d43e504c0219aa5a298aa5628262b076082a8e387ca202fa76e224bc15de82804c068252a24135294aee58d659f9f9e3128044a4acace4023a404cfff598242a98814502d7b381972f76a3394b5544c6770794280c4b76201 0x8b19d458500892aa44a00389ca00a93428d49c504d41ff579cd2c2151f95e4951f321480494289aa2d280434d4b552e9409f1292beb69008e90133ffce150bd45950c94c2e33852a4329b6a294d554f51778fea2df20d426dad8ad63a68aa7a8bbc7f516f904b78a5955ac7408d138e48a913ba9c87e4a6a410b20029c2ec20a 0x359eb23aa758161468518826010626ac21bef009299e716562d706975c1a5e61025f63418a9257d59ef11d00413dc26500e35967eb309ad5df1a54015209411597869fa5ab5c0d5fbd55e884af32555143a2948b79a161c6d433389ca4d11c52714c85089082094c35139420526829abbc018392a4ca5f2a91fd512655415dcc 0x5eb8aba7517d21ad4ad52d5428daac806fbe53a82d556f5599c814aaa14c27d996a8c29a41ff28b6d1d5444fb80ca6c2ddc051422503546954e1792f8576002194a6930844a3101352d16f745dae261af96ca6a29840a09aa92aa44a06026004b50831534792bd9050ea842ba4aaee0006558d0a314cc13321c58514145951fd 0x1b8ce04a845aa889f7530d17956a312fb40c2904aee0daa67284eaed0b95009d33510888a79a8c0a99a58cd8121a2f2c17130d7cb20047e06ca97aa49976a60286aa82a813e2917d5129135dc2f52c870a4629c2a362ddc05d5584961f81b0a5e2810a822a32a812b947855cca8514945d540ba82052aa86545d00c1700454b2 0xa5419546d453e81cc014506d41ac6d5288640219ca433946f87301b9095eaf0834610a951f3ccf570cc951514d754ad5285001ef6096a2c0b858ccb0170a68a960bd0999e6a9a3b0028a060d75565184209160a0da800ee078daa27f99ce352353dcad524b2ab3df996b2a904e191992e4a993860a16a99ca163a58a05786ca2 0xaf5e39085513b8a8a8e3ab68d6f43150d51209d03651c944341951a55692e2adfbb9471bfb210be50a986a132992a0a2a6806969308844c20f9e67a826c317141a5f8bae170a32a2e85c0145019e2df1115e320c4d5db8162a66b5c0d5f21118470f84146f87301b9095e41a30867a8f4a5528a8a167960be825aedc2c14b852 0x50c52b1403049a4e450c548e538d543396a7a9b59040a290a01219112a36addcbf09429d036552c012aa6a5900305951b553c3f41914a812813dd4e5da15c403b92817945d76915b09a01414d482517d5215488cef802577eff467bf6857100ee4a05e5bf92a089ad5df22140a0a6a217e17ea090d17812a82a8cfe412b59f09) (l 0xf5ecf7a84a30a874a1c2a6627f10dc6711927ab8122603d2a46a0078c4aed12c1c85ebc0209a8d2aaf2230111047262d28aaa9508855b087435286c00031290aa2772501e01df211461548d51c519dd5b46b7870aaea4b3c4305155a4b9ab7ef80a5cd5807728e378d2884f28d4c55ceb5c959e73a543750e94d7f18d4a15159 0xc86250e17221d2a6400718d9e777096a9b2a4d2f600ce67289aa132bb0353c58295840a0f28f4e9d28045811abe312a667aaa74a45a160452135429d9b2a4faf6c0516ec13457d1abf81a353dda1a586c02b0d8bcf844d0b0c94630a1c9a250021f2235290e80011085854a8960c65ad8ed0d2c360c4a0a28042256ac21bce42 0xd6f5573c2252096422941453ccde0c4a0123210decf7ac2b032e5f6c167faf0d4fd70697a6aa0130b601c62534bbb00108b44523d5708499f704e945813ea26a9342697b0cff940ec0d4fc1d2e6a6af9b2b832007c205c152cca3eb8c2b822573cff53ed49a250021f221d29a6a437bb833944d5099458295a74a0116046af88 0x1276b872750182d6851641ba8d6986a28bb0171a54836618a83189426ba2c4feafa5e5d2d4020a3323ec3eb84fa88ca67b9b2a502858eb899288ca0005850894b219fea9a55d61680210cf2830a49c2867362c025033dc7a7688312bc623a58d2d1eb1259ff094aefa0c3ed4ff54a9b00324cb0001904cd5a18c2cb2ab5bd74a 0xa830de2c88c63440afc6552cef066428118a23107c3554186f16548e1a209fe3da85ebdb092512c9af0d4f23176c0d547b51955654b2258d2d1eb1259fd06664fc54014de1b4a8caa22baf0d4f688437812a01b846a05285eaaea8a0a67beb834bc00f7286bfcbc34fd365ae06af8fcaa95089cb0f48221556f60929acfacb0c 0x1ac043b519d4a4500cec540d6201b8243c50d14221d287aa48a9ccab91414be05ca9eaea5ed4968cf386aa32aacc8620ccb99d8c0a1663a2b061408c511883e260355778133743301b083a14120c4bd6f01442f559842f8caa1679644b94755585034b81972e01fbb824814a17a90c68bc50533dc5e57782600c00c3714000b6 0x4c1d9477507dc3950ed4b21daa72a1316741dac65842244057820d0761d8ab3085f60c765c4948512202a0d04c2cc0adc77503141c52554a5519d5664080685e0ac60531140e2a988a552c81da92662a966762e065cb858f17f9aee43a91ca32bac4cff888ee38229299ee31bf8ea09fa91ab5acbe0fa9fdfc4118ca30794aa4 0x9533965c34850147204c0cb7c30b601c583d42fd443b883ba81feb421d95620fb8b29c070ed4505f881430544c2cc29542cf1d95834e543b50980d07451dd6c24c2952a0120d62ff2955dc25aad225c0c0a1f07652a03903b51dd50b547d485513b906bd9085f29942616c1ed52e50a140c502d4d152b941c529d41e54c565c0))
(n (l 0x39e290a94d0532d5fe1c5ad492b74c10fbf2d689a94aa8902c2d291c0a43752514e952195a2192a115c80c0154cd5088c4a031de04ea67f818300210490aa6428d0a140c61e6c13457134142d041ed5ea17ebd816846117015ea10fa5cacf00b52b943950b12eca6bfdf429d41e52a94d3547d520507d4c24b870fb059c523c9 0x7ec5b447898be21335528536945370857e4b2ad895cf22967239291833d56b40ea4701b0a26f0845f0e2898073417720b0bd02baf6cb4dd81a9e6e29bc0cc7ac1e54a14da514c66f23d108a4e12d533d426018391403f1b9442510d1652a15e317b9e6a11239564f03fcdd51890443524882a1da888a4c29daad937940452390 0x43355e267f908b69a50a6d28a666ab8425f048cee51a914a72a8985055a0006e3b3f24aa8e40552c833f800049bea71a92282c5371484574bb4c327faa3821142c62ca007042a15e2e07e2a84253b1013f39da810946e520948450b1569448259d6e58e5126d5bfbe160ff50ab6e0f8a46e5e08482acc0044884285814950ae0 0xbe5e2a4a94676a8464ba857b2254395deb54fc9953b950300de8c6140415d59e026b8ba357d1c108a7702d51edc42504d4724e293eb17f93aa6aaa24a8a29c6a592f60e402295014425109e6162f4000ccf501cda810946e50c920b72ea35944884285868884e55130a0aa929a0006e3b3f2000de53cd406f25549659cec5b4 0xeaf0adc454002fe0d2a030e751994a80000995986d98e21c17c04a892816392cad32c4598cd111f7c180270c30b3c9e39833dfbc2e44994a87743a949247ca96838141d548141b525541219855e3690e780d96721942bfcf08c2816b650eaf00dc5a03de007926a7fa822b8d243df641ccc65146a529dcbe92894b3526149058 0xad08188051a803ef210a00942d503188a4bc52d9c16b7a11141034537d487520d7a238c5bd5041105b16d46528ae8ba5379570102ab72c790882094b62da8ec194b390b9f7c9114f14682a8a1184d982014a84463829c2bba6782491f2b2a06951fd41d50298ea5d12c24659824927c1c54725a8083fa5aab1934a77a816b650 0x7a85aaa828e67232f888f081d292a92650816030aa9ea9faaa0a2911d45a52510eea01ce4037d8a0aad314251dd4475dd013003500957240c28e0ab8a11d6236d85408a760cd0108a43a89aa50a9eca8a2956a01f90ca51986a5e2946a4b2ce50ff0afc9751154425408b3f8c4832198872ab82615478f81049a0ed6fa1c4a97 0xcb608805d4f20bcabc0421916030a859b709d3d506d4bd5a8b2e3c32d9e71dd5f2640bc208ea2d2bdc17945cf6f1b972054e433d5ea0341c957622890dfc19de2baa82e261133c849a5d50885c130ca69f8aeb03174430ac86fe058260a9303a5acd2951e1dbae841129344c8319e2173460aa7aa5eace8c7d0f4e5f79e00c81) (l 0x272b03210ea05a8746e7cfe40ffb4c3414121807050f8aa3ca10021d4865f2097acac0c887788ca91aa35e8da9d82d83a2187c44054a5faae0f18f9042782fa05cabb217dc8651dd6a3200d300b5820ed694ace485fbc0195c0ad0f3461096590a109d8068392aec45121bf833bc5853c82202267285018016ec4753b03a2187 0x4c4fd42d55416840146a0310e350f14914bca8c04c255805aa1aaa128746e7fd47a4f400df82a8cf7101014a18bc25dd031f9224c9e713c646b224aa09d533ffcc60019d574240a16788c3194721240bb62ffa5ea2f0d39581902012e835f43bc5239195d1a746d52351394a45215c5a59cad5fa9623aac638287c550ba3c82 0x74a4aa2355081604a2bc001afa8f0060a6aa8602611aaa012cd7c430a3914c211eb390bf533d5181e0be8172a60b390d613287b733d6a4230160311a803ee9902cf469c03f0c0bca4cd483718540b5820532af68e810ea4b17a4293197c805aa97a8bc9581903008cbe104412a90b43c3d080bf6a7ae4cb254012610c2a1904c 0x7d1e536b0154da52a573ad885679cd7f4d94bef0cc9a52c890a22a92423515f9034add0f4050a4c03948145d1232587ac1e54785115030a0929ccf20642804a0928145094d4513017a9c9aef49866092e4e8eaf029610677130130d010ebb525a07be730620559c4a26a942a7b2986a662818a41f94655a978a51a8b8a223c20 0x9b4a52fb41c1498000f012a24a3ac28154754001c23f119efb403a414a863bcad30098b5279d2a54b14a2c2291efde13050afcb31e972a54309a4f1794a1f95085230eb0a05f619e3004a84c8352ae824c0970a94a05ca1000c0091a842ab9a27078a861b17bc03f5fd312a6af824a057316bdaaf5f91920a1b050272a4ba0d 0x70a9402c0a1cd49c00c00fc9051409ca92e835f47940553694a9582057280581439a9380180988c4a5c08482a72a210a1499c2b013023e40806b05150e54e0506d47350183339e80a14995cb11840129702120a0f3905e8e0d771e954f55294e050804b09b4a52a9ea4829304e54ec5209c306588f151301329338543e53184b 0xc6c201bfa517546d4f2262892a693b5463593587711418c49820a9c8a91a818130713b14e85088a67a28a6a3591715760cca162437f02c28818c4609917a4499cea310b229820a8611550eb0cc1269b8ceb54914c4500e9351a202e28c05d81607b5c098204a50cb3a940f548d4c3500eb23f2918758716301b6094a13288cc5 0x5079eb3188a64913144f540c5ee81a47125a2818130113ad452299eea41b89e8a1812640816034a9663fa8bea332885af0a2196a4c81149d4c7500d0c230a1d619812e09aa04ee518821388a639bcda6c20f28bea6b1760183b8160838130409aa196013d54f350c0932040b01a14b31f941211c8c0318829824a8603ac330cd) (l 0x820284be10058539d51c1ec05945151616230c9d102250307a0ee7159ac08010a96aa10f8c4a21782032c02030f75559551531879a6aa7b03202533429cbd370e002802a8f29ec3cc28085902b82032cbe700c3ac3300dc50102a630061f0a01f844a140006479725454b553d8190227439e0a07a8c415d4ab54014c5f25d4ec 0x6832d40018c0b099003c9d550e6285ffc0a34e032964a61ab4415503812a8b0a562b0495df5b12b9e57a886990584dc12013b9c566b021503031296481510b14865e083d96640602fbcf054301d619a35e280227600c1648153d96640602fbd0c07586620bdc6742c047c8e96018108d38b03bd6d33c153b53b54626608cff35 0x69141b434d4d8536d4d83660378dea5f04d508a62a412a800654e352f863a922a69a804be2282d947f5500196c62f03dd365220010825065486700fc0e160ac12577ca1510d328b09ba06b10cea7233700c66499150f7c2c0342fd52f54dd7021601a17ca03a966a972a6cb790c05ea902a3007c4337f4406848a807f523a86 0xac4aac0eaf41941552c14535577c87531547a534140364f258a4e3108f076362101527516814082a828a57ae8560528d0452b945152200111c547d57221009100099a23e947a44e23e9519f20d58346028dead9a242f826a824223820654c25ccd6d82cfcba5360437908a3ba99aa01a281fd53a50307a2b0ab060f487f56113 0xf3930dd5821c2a60a1e02d4cba909e4a0a855607578a004d41cf27954753a1400f008882826aac1b3f0083809806ea7da1e5496136a1e0e42f5ea3a948178100a75d805a1884c3a568c3267fc135f70280e8f0091ca1e0000f2a3e2956a1719758b9d5853b951752d153344bcf610cbf9990e0946fc86750d1752ad7ba146112 0x27d20df0317a0d0ac625d9ef22ef140c5a9407eab148865cd93129b9f1d15ec238a998d0b441760e4b21bf816058070260a647e6a8eaf4308faa46a4f2423c1c548543372b8c8cf78843c4877a88b996c5a904eb0aac49613695851f97da5f8e6bcd81029303e95555ef09f291aba56c9aab9f41bac2b948c3d593ce3caadcb9 0x2e738ab4a1528144194ec5808c7f27704755097b231ce1332a20f9d6a213ed4e25505792b2aa12a160dd54f9773c71564c22308780d7510553412c83b520d40c1fca9aa801f413494e75b98c520c02a0d20ecbf99a6318aaa2a28aea6d658aac6b61e6ea14f48d50856890ca390c8051d50295185e0f275a71c2712b6e61a8a8 0xf99eaf28392c23133c4c03b1e821f27d33cec7207fc622951560806ea1805420ea4339fea6633b4416b203754cd49d519fca046fa8e42716c2616c03a68a232a90a19ee080645054de5ce967298d5e3169f22844092873c07f221629348313994007235506733dc8e51a14af519d4bc528ec317145b51794b8510c24a2390016) (l 0x35499138ba123301ba9d064912c84d7af1c89a2b22b4144e2d54220873f980cd34084a4b250548a5068bc0884dc188190130c019054235e472822a2f2c0483fe8b27df404f960f7e7e83df52545341b209744bb042d205417d955319c5b52e14a347d4b3540e12390c91aa002b6feaa08752481f032794cf9366e122a10821f0 0x872108aa7a86ea9a28400c8c8ad2115ea118cea5eaa1de04ba070927556af2c15a279b85120f7cb6044515209444060a21a8e0a998642850cea23a9aaaa42c24a20ff91aa3900155d79b85120f7cb60a2a221935a3ad19214fd56412b866c2e8aa6a14284753f149c5d114d413d792146a7bae868b27fa801e47abd8b2b43bca 0xd634050107c9c5289a009548252950cfe0101bcc453d951e53a0c920c84b02275a904a2218c45223b02c0a344e29e4f7850a069840b27428469728e0a998cea5ea944245fca14e5b194537002faa851a9dcd2900de44012a8a54b13d7b33c06b1c30c14f751994ba543d47054cc6752f54a210fe9289c146a52104138a037afc 0x12b5361446539d44b5e4b149cef501bd4654f940203aa012496004c645247aa04025389450765b24a743fc6ca054a0eaf7416d49d4cb243149c56a8462b04a011c0490e65943abca343941d53094b85d350e0655062a9da9e8018b99246a8c5ad80462a66381875f004f4c3267fc1c5d31322b0779c2a332974a87a9d5fa5a06 0x4c3b4174a7a0f452580103b54e15975a92419509500ea2a0a6a0b4f447a5fd346a6afe9cb681382e95ba1803d14842f4a0103b54e1540500826683e719922af564f3f2602280ce7a2fe190a912a25e85a96494168a41286652913588a0ee272aa3a804030612944b0046423124151201a9ac4509c2a56a770f601874888578cf 0x86a8a43217c8044429a0a07fac2a1d1b9ff51e93d0037e0aa33dd7b5b1df82994e829cab7a8400c99b09605ca0108278a9e8a8f2908aa183ae58092b57824324a343447c526940926aa19c8d8a602a2aa5b280ca4c2e002315643f4f60aa0bb50b1348a41f9eaa42002078aa0a906a012495f32502198a64b550154a65803534 0xd2f4d5916aa48016244a4a1a36a97f07008c0213583351d5e432a4ca8c29baae3784ea4208a52950cfe66298aa902a25e9bac86fd625643aa39e580b24aa824020428049200422574c626813e5f8018a856a6529b6a922984a39008780d618aa8a13a54f142155c92f8a010021eaa84a3b2aec2014a34fe0581e00a975540d30 0x796bc8e651d575d4cea1e01519c5f200c6b8b82d6c254b499e636a9a6a70a87ebf1154f20d44ad0333dc8a57cc94172a10b9ccac2a031ada8006d0d353854d2a229080089f2abc0b152e54516966af81c5003a1a366d07ebf1154f2109f297ea2b0a74b5f8deacd2665011ea1a884d69352a4f3eb2b5845323004da928acc2d5) (l 0x13153e54054cb53394cd514540950c91418d6080cca522ec496354f54cb500ce1533546f533142203292544184dc8040d3636a807dd6cd2811fd90d7f2a5190a652996a702a78a9f294cb614542838cfa2706009a549173011eb063604a1287cd7d2780f0fd3b403ca34a213cd753e5402288a81a008a13b21afe42f854a3ca6 0x155057634a8f8a8a037844835d00cd506b53bd0a540a60aa1aa84a00f807dd6cfa811e6729a0a68a9caa822934a310354ba3ecf98a02e493f07748a28d2a04103533d4cd50e9515535097a904a1e2f6668297000ce45109409514ac459553f500ce351c54ce510810a55202033a94ab080d3440870760c4a01149453517954b5 0xe12d55c35cf6757427e0d4a692f86cc802cbe702032a8ceb7c070500b089844d0422980091cd4bef33d68a45efb2a18548449a2607d0009a48cc73533d40671d9106a1eab4284af351d9876a710f55400101a976445828603b82e29a63b1415219d440243d550004030005950a698ec19546a50c8aab850ac655b4085652a546 0x50a412794541d4a472ba608aa4eb46169f395602c9c5c302106753357ea424449cc450e945c1e4a56254b0c152c50c54103f41e14ac19aa5ea846e27984a9b0a952a9513275410507dc022a0e9524942239235492d1220d4ac1b02f1453537905ea231984920a950580136028a9c6a352a2aa3ba020bea0f54ab5d98f4048a8b 0xc9a28903ce152e3b42e98627f55944ad1a2380805d543d55b52bd51b5103ca1525d4c051c14c30c3d54704d6bf58a34e35abfae7629854e7281495552d4525104d56e5f4c22912870a98a99ea75a86bb443c1252c948a0a1b0058a3018050a5f2fd8171851fa15ab0e296a1815acf550c94795719cb35028b6a8468c2d3e0ffa 0xd20a358058210f550cd4c05c28b7ab488e854c54d050484490536043aed69a251f0ac13eab7a95aa213015247dc118b7a95aa19a9ceaaa782c5094975f4d1ac087a6b7ac288810174709f55bd41d546dd4d50db6a57ab595aa62aaa586ca73aa60a662ed4a8e054b8bdc53d51006aa4fa8202012083154ac156936054da50c8a 0xf5220070bd52f15c6f0082676295aa7ba86ca61469cf552b1066a73aa5ea1c6c37d8f43015c4fbeb6c9558785062aedc9487f4d6f580ba380eaaa5998a0dadb513ea62ac404d804badea4400e17aa5e2b8de0104d7a4146b00b0d0504ca662ab4a962084f4d6f508920a5723abc27546bff0295fb6269152cf2b56021329caab 0x8bd0163584586729a0bf617ad4615a8186de92cf0a951272d54b3544c4205aa0c3ac34c9aa13eb860420d4a68298ead3a2c513ea0c0b04152fd4848893a740c958ab7a942a62aa60a56a87aa2a0ec5308a1e4828b80b541806a9a64582a384faadea62a83aa982998a14a2c12deb51994a92aa37f880af50b02152657d3141d6) (l 0x8a782932ab4aba6b98654f5249c4145a38d4a0816186e681150a2202b2a8df9669205fc9b9252bccf504cf3b8a94e3e520dc1295e6caa40a7782c82b2400ca059c2205ea59aeb0592689f0c0d8ac60c953495c67b108fa9682ad7c2da841378045055ccaf54454533e01fab328eaf25d472092826a718280b1160843454cf582 0xa15197575517550554250a154550554121eaf95b70a6afae44d959851c147e0e6ad5a56816a842a8dbb5499ff0a943155f01100256af85b50826fc4057a85812afa628384658aa26a299a2a6828f80e94bd504c155449fea15cb0d3f25240b9612027cadb85357fbc0b8251454256a0aaa35ebd0f80002b1192a1baa18a99aa6 0xc595af8897a441750615ac49da8f28b44432928a3c31233a856095fe8409602615ad4f73765890e459f8a438185556000f02d1136ad1a441baa6e55327ba09e298413dab7f7d22643abca8c2876a3b2a82a890595ac5723de1c6b618182194781b882cf289d5dcc1d92a8b891432515ec1103303fa938b744d42c29e3da873b6 0x8e558f701603050c55b04febb5c1d0d7a2454da292a160f66f6937f31d527506549253c8043c30a84128dca7aa9eebdc080296a0ca834a9eade91d8de50ac1f543bdbdc021bc20eb64aa922aa9afb5a24e553cd402096b935c3683a1c6f29d7130b3c1a5075e006ee862ff4b4c9c8e4fef9f0b7908155b02e296aa0628591c0c 0x5df90ac00c1c2214b84181497a2c9f72b1406192a09079dc24528445a5300ff0f401871007008154a0304d54554a9501828aa2ca54289ca031fe1d80f36d9217fce2545145307577d47caab4200a72c259afe0e283aa7d03d5f71910905206bd362a940b0ac71285058a62ef891c53614e87039560c851f00d2836a6bad2834d 0x932f88498d3013039493584b35fd6e524c265469d132cd32555d42c709d4ce750e0212abe78258a0161cce05388ad9b8389b9f35d5b62fc6cd38ea4fba84a1f2830f8b1f143dde88c88712b1088c51114f650894235748f4a6da9bcad1912ae9158382b881d069b8dec82071c0290c88545951855c95f2c5e7fa04e37f40e086 0x355d42655afcb752dd7109b55962ac0fc2d936be432874a20aaf8088957b267029c2a722ff446fc8a54dd6046580882d3262a670a918a496387229f02397eaff82ccee33b35a64eb5b8f84994821b28a5ff0599ca259e1d2d7fc32711ff62bbea9aaa0e043f413cbc2a3c8da2f0c2a5e422d48c51e947d4feff08954fe0d225e 0xac5fec577d4f554d482003cf85212ccfc5a51d144bc5224949353503d10f5fd8aef8dea80a9d853d55355b910060c82a22ea0ecb010cd57d85d0965fa02aafa5a8eea47a88238770335057128bcfb8d1e500c7b496a81860cec5c607fc1cfa0600cd556d49c2eca3b01c7c5380a6a87914a4628e7dad26770499612cd7f003d0) (l 0x71b745422394e454adc600ceab57f1a884f5354c24b2928a3c0b8498162c607ec577c49553d55351f0160333cfe2140d776cd390a4fb8678c4dea8bae49aceaafa9e2a04bbf5e065cb84ea00789584ca07f80c2c14745710db2419c0801c148e8239462600f40183b1718aeadb2419d400102394e853ad421f2315260e52652c 0x63ccf72394e452892550f231446511d5b1548294120059250ca262ac706251914b41f059d4e251354dc5519565f6387c3eaff82ccee33a6eab5396699296ea49f1cb161200584d268e34390a2db97eab6ae465a1721f011946026ea33a9159e0e1ca880abe022215b70a861349e2cbb58d94908c07abec0e2db61bca8c29b0a0 0x4b5929fe2360442301eaa30b2a00e54ed4de536156751f024aad7e116c5553e41443e70ab464628fc53540e56e95581f85b26d7c8650e9441546bd7c0442dd36a8b94c9b4c2450f597bedca197f2c0c2a702a54e6caa88a1c2da08038f5a01804e4293cebb284435141c0c6452aa8e1e06651f02b0a24971bdd38bfca2586b3 0x83c00250681414c5040b164628dea36aa04a872900181c9a0c3d5f53c5427533dd833c84f29b0a582b010118a4728daa812a06b219002897924de20f56301857fc030a481fab080c55025381488518c4156fdcde536543d498aa7c6ed08c038232896ab5b8453a5049f0ad9892bc8a72149e733fcb652dd4275027d7250fb607 0x8b8148520e352e54031996ea562b8422152c64b051614063fc4794e22a0495e552486f511c7883e02c066b639441e0e2cb5500be6560d550a154022829d0d2bd008c523941aca9473a9d4a75aa3ca59287aa241544182c14021f0b056d90614151206a28c6912b89e456783a9aa140229d142024f85119449530928a4b2e340a 0xac0cc483c2003c44c0fd63e02c1ec0cd6c0958d6a3729eab5f112f2c055ac66f2647c665ca8842c50a5652a1fa9cb2868d628fc0d54f2c4355f01112af08822a966bac1649a27c30412b1837d4e854d54b4225e0b08acf0752d4e4537554851f0272c3c423cf8096a5ca974a416098ccb852b55d2190ad42856f90444c868ad1 0x28190ff7dc20e360331f315ad4e7248b0a4e0c019ea1f17b50f00801c33687c02c490dea1355e21980cc0c2f0ab428ac440adac86a1aaa0e677878aa529e86915fc43fdf3a8d2299020512c0c238f107c0583d819ad81ad46e52393fbf5f112f19fcac1b2a5d24ad528514d645551cae578a4532d726b86d07438df89859e4d 0xd2b19aa9e58ac24c8708d04cf72f1473390bd440511d57c0440ad4c252b948c078e4c5c1b8a101931454e452d1fe3fe1f01316360441194bad2a0f813d42a59886a92a08ca1b2b7e9bf56ffc12290a4005242f40f05da844d15400a1a8cf80f83794f5513144f548554953955b0198f98ad64e01c125102d0bcba8393400c180) (l 0x62f7ecb3abd7353e03e3fe09ca28a9f0a4a29084d833284ca062a322117aac99c8a6608c546ff4c31aa43a0d85a05958a913b8a0560757e8012d43c26c4a85d2173c6e55e0f608c52291168bd5e58c9a36e52ac0c3e96503c44d851a96884d555955c54c06f0f606642792791027c955dc9c4ac6a998ccd463e1532154527c29 0xc654e5422cb05075da94b929c2ad9d052a72f9452742960a3101862296ca51a9188311b33e727cc20885601c0c66e2aceb41713e334894b153bd4595321cdd55c8c0a94870538083c160a5ea9c8a6608c55a7cc653154125d23a577262a9c4a5190799cb8a990aae2380c2d960c66042b5c9422090a5d719a44a58a9dea2cad0 0x285cae379dca4c28e014141241ad8b511a96925301254e256cc2e5a08769d05161cc655c85a00e1cca1da3197fc045b708028e387292053815c244801638de02faeaaaea926aaa960a3800215ab316c147e072a79623a906762856a432882a8962428b5892abe02206442416206dd05161e1a302a920d45400e025e81e173f90 0x1395465719d800c4ae2a0ad17aa1a754913bb889cb5061ef381dc58f50c12622a002d96a2211e61a864bd55506d2b348529428a8bff0f554194831656a61e0f710d56d270a97894607c2ed4a7870f15060732b6682a8b0b610185aa980a79aa4ca19ad6716000a532400b0e456cc515a88c6a72a910ae1a6afc023729946b073 0xd230888c3a94026b2ae69e39940e0e25f289e0e45080e37ae486866a8440187c0575003d800c4ae2a0ad09ca5ea869d5244eeeb293eee2272d41875196f381dce027cc7071aab835943e00c0814317277c33540373bd42215691b58118752a8c3894bb45e235943e00c0714321a0028cd500de53c38792830a4873a8aead99c0 0x4ad9d4c3c1cec520d12f14bac02135815945b50090256f53dd472010dd7021a2de71602cfcb3c15c145f239155c07cc501569188c3ad412c002a431a9b81c827a97aa1a754913b99ea6baf349cc5161d475bce077380a18d0a2108a7435957324c55541d4831696a61e0e5f2804802b729eca31bcdc53e1c6b8e15c1dea1f02a 0xde094a3e04953d8242a92a23a804a00a800bf9f8fa7c3d9e887ea5d7c140f72b17b16cf438161d28661ba8061b28a61b29c5c8823065a98ea49848193115695147d9318b038732840849d2a20ecd5fd19fd76217a18ca193114f15ef8e32a408b09002c47917f9baab91cc196a67a98ea3a29e4a28b845a82b9f0b42aaab4aa5 0x1c222b299f0b0d1c74a57c6c071465f005214a891f54fc534aeaa81145cb54312909e65ab2ca1104910a012b8b38a71d0da5165b0ce5bf518d481506948350654db40c2c1805d4a840b29dc1694af51694c7505179b42d29cca2ca9cca2c29cca2ba9cca2b2a2aa06aa4aa062a8ca05ad2414142209cbee04d53e026285812d4))
(n (l 0xa550c0057cb2ab319cd975ff80ea8cfec10c991e85a8eea6e02673a8c6547546f55cd51e5d0994a002a844154b2f90ca0673001cd2bbaa38ae1ad09a4e39947991aa50b508a44a01003d8c2a4d3892c844025796755225008a3f69b8ad6e893cea48c39281c222bf9112216d3e71f579c40b3bac4a9fd6a184861c09448c3908 0x2aa7b130320a3e0331a142151954665213e2ff4096aa3a0080b810f6f9f3c99ff57155e59a00305436001557f5251499519bcc55008257e527d7e26000c3dcaff0f412601f9d4a0d2ac67188b34bc108b5aae94295b65271f320e187e0e3a6208ab1adc45d5588e914bfc3b171273ab94b6230a98ca8eaae6a37a802ba14794c 0x114865150b11335077cd2327b30c554894115f814af58aba92cf5ab49d410a9939a2af9400082abaa2e1e9503889298aa8d38a5b92bc022c28d5235630b9e81180a7d07c5839d6a745543c2a8e53ae243594540f02254eacda3969ae0e844959151d1592571bcd21b472d35c1d1cfa5a3d9151d1592531551a75914530b03c2b 0x806e64a9a4b0994aa8e6aac5eea90cad0b99321e63e186b363c63d0a8055cd58c0034e039b0afb09851c51700317964fbadcd8cba20eab32e24bf46babec25d47145c0ba0181e07566bab988b857180633281ee01b9c40054f478b24a6020d7cbf46f2c0c5e13a1a36929d6be225e8b28b82d049287814032a9d1e132b451d52 0xd4f75670060d62ac38c059c404358b1a976a8929e6ab1c0744842544949c376ad02840820877cd05708da908e7a00b54c1512f3195f2543156b41b06955e3c8c1ca85e040469572150a918a01a54e8f449521522155e53893827a158a79d109d0712ce0381578114accabc60389213da45ef8e62b8d4454114031a540f7c88c5 0xfce54334944ff3254e2108ae00c551f83fac5de94a990a2d6432af81a561af68b8ca9022c2400b0695249663e99430d2800a08d295cb8b57c28868dca197dc75042a95e932a4aa8f2b12bd2a8214597e91009e953958a012a3c2a15c2f9691512523148f54bd5615553f2e3456ad125739264eb0aa4cbd1a6351c4b0109c558 0x92354d3c78a83ad8ea1095e226c0ac3600634aaf3e822bd593ce6a2a52a11b8ce3b31e74e8e26014441c0704e0125fa539c03fd0b0891aad70c143a05adc6f049c0aa209e4847b32a980e2e980e271e0c6dfbb9091950891aad706953050e816b71bc12702a88279211eccaa6038ba60389c786228fea31af81a561af68a55ea 0x75a96d31ad4167020577972a3a0e255a5d635808fa0d35106228382ed56055895bb54497ac483ff569e34817aa471132b007c4337f5284af300052a5aa01fb800388b2b8de93aa2c478542b65d28f2900a40aca6622b64fa14eb8f203e009153814da1829d2d706953a3dc00e8038f1a2eab57abc8e21182b141c3e530045d38) (l 0x49d4cf53496d2647b9e86d54c9e6339f4d8532014815f651f55533094a55a694c0c24e03986a53aa52a9029a6a3eab749a37a1ca40133548f44e15d50980617253fddf25141403f2cc7659cffa237f0949551255855a354bd53555afd1e5eb9290f17f9942a55c2462a4ca68aa86b700c218a063ad401bcf41eb38802241bc66 0xe0c4b3810f916b4e02acf2166a32f9cca0c44566791cac6b5209e9c1868895958d9bc8846d44302be74112a7329c27c525542544bee2f1c21cb177ef5a95ff9622eda1f41bcc7518b341527554cc9549d71c3004f8240e614686a862a452a5eaa02a4aa872ad5b45e356b13595432a94ca35848946a51f94430c54c3549548d5 0x556198bfd0c8f00914a241422c43294a926a093414260f2bf954844cb534d683f150824c27605155555e78bc089435ab3dece0c35893c01915452d54b353854e22a038d58d53d95a407c1c94e0dac6275e89f4cf3b1e821f63903ff2211c5355529528c485a20ce0684fda895ee22700883c01913d52c14b456d55a41eca3903 0x259547563d52c5048f038547358d01a2b6a1504e59f0c13755f4342a01512bc0543d010084d852ed54e54d9422622289547510a84ac21500cae65aa70015144a0d0dc10ca442a68aa2abfbe356e9ee6d20cbb2483f540a6a8c5810d09d2b6971bd92500d4d391188a483568b64025608a5585388356d1089acb5900557221325 0xf8116654865439c8d5370240a2531918aa180fcacd0c64e6a85840ab73e862ab81c8fab710845323d7e166ac964d419f44d40349a6cac7aa58a96a885255610a829c34c2e54331c1484f6ed4d556cb84c6462a8603f2b3443155c19ebfd0c8f0ca8444d57e6158e6a07bcc6c9ada403f2354182dcac215034c11b7d8219bd4e5 0x8077399aa952d3032981323e53525d335009e5900a94ad3038066aa66b39944dd52ed28c45d6163002a10d66c7a05305143d1272c15b20308c91ca21c5cebf0fe504950a54aa7444c47d9eced22a5eac9292ca9ca850e942a94ac9a80cba97092482ae2c821fe6e2918a3f0dc09071051a94aaa109754e84a2a6ea192254cf51 0xe05108e75205ac24e263a5207d253015258a68090093ba7011a7c55949f54f95375e49c0b8e11b51ab08c66026937d433a1029412313080a8fa1a05209ea891b439cac564152ad10763d4295a30b4fa0eea6a850b46169f74141ca83fa2eb4d0af5309380f4c1e2f94594d8538048299ab194a97b14582a4588c3818a01662c3 0x62ff88811ab4a9cab34acfa910a9aa9caa732cc69da9c4a3128cc633b94081aaa00ac50192d3e153c3acf06768802b9a864c746d3b344ea834bc83d2aa1f3d0c3401ec9043e256d3f773d0f8a9938c59a44274b81be09088d5ca4e151490762062c44f2716c0822b640f831e1c34c0e04594504c8814b00a50a6918b308d5c84) (l 0xcea9eac5fe11ad5ee6aac68faab6a502aa8a9d2854f0eb33c86328d04dd7b54071a656f1070a65f85e8185e41f9484f18de267f9cea9eaba6400d04f8ae2ba490355a9dcd558d1f51cf87627229caaaa3a0df21a492611fcbd2a21aa7f9a68e8a85952f700d380f8c089500d112b4d04cda6ca25efd60d04094c4f4c55385671 0xbf87627229caa013d549153dd5a057d544626ab4d1d150baa5ee612701e981aebdc28757440fca747a68b10f932a6ba830edd0fab10fa8c37d0d040d4c4f058992b5caceab14599da39009f0d752614995060a3068206be14e555d78bfd9057a944354c005ed95a718130a452eb5930a0c012a3068206a627a64a9cab3aacba9 0x1af6fd42eadff95aa84ae404d54235055a052b95aa5008b4294eab57b64a2122ff1c0b32abea522a7caaa7a0de2561e2a8ee5803b56f155c5029493a8991e19ac806ab528c60d554ce349eab2400bf45894100c651a9262141083a82080be6321508d4da2159dca3ed7f43c41001031955a54c960ac0351a1110657251100a5c 0x8bfdce4993a7caaa7a95da493499506f3c54b843c0ff512545621c040040ca5579468045d3496791c00367dafac0014065e89d2a00ec9a5008be2ad0a212b54a7568d554f67d4955691560574920ea6c19b550556af6487904dd8d008ba692cf238006fd633ca98a964005e89d2a340da507d7ee214a6420bd4af51f84e280ea 0x8126f2a46016dd546d0dc5125451522864281c360cdaa15e091482967ff9d8aa0ad453c554d6af4c562ff3854ea55f156accf476afdc4294c8417a95ebf621428cfc0a5783059149c54dd4f2c1828c26d7ec0a4c80d1a14aea22b547e138a03a86bd7c54b3c8a340ab4294ea119ffea0aab0a572a6cad0aad5ed928845994a45 0xf1c2222d0b31abea53aa7aa9f2f78a1256e1d54fa8a95da4938bfcf8567d4fa56914a31214e6140aeba4f8b02ab2aa029aca450440643c8652bae92c212ab1aa081798708a776a15521bca25551548f148762a66aa0aad5e91a72bdd20f555872bd4ae4757a12a7d3e021cc285721084c2a2c3715c2f5a54a954fd4f857590fc 0xceabca8e402bc35633df4508a0643794ca5218d17c705eb3854021eaab0f8d0f250a83c0d6512550e0203714ca557962252c3ab3a168a6343c942a0f03594495bb008384194aeb28e06f2805b4f15533fdce153754e0525d49e501d435ebe295ab880af50b0925ef562023d61845de0e79caa3f09e501d435ebe2ba888a1ff 0xa01a9d490838761006bed12c5260eaab6ea4139d2a040fd525d4b3261cd60e1ab5bf0013e3dfa4a54983aaa0e1101c6a040fc5b8abbe5aa2114c650c0cd1a55e0d1afb49d2a381d8401af7cbda258a4c1d550700410e1faac529bca283b6ea28fc38ecb0ea018bfd9c500057aaf6ac4aaa9edf2abca062de49362d5885049040) (l 0x47401c0294f150082428fc4b1aa118bfcef542950f574c00164abf2b18aaa7b16ac728872249965c1558540f54394003d0abf29443286a80064802207bd8a508924020012c2f0ab00c65e49d4e0ed307ac1cbe1a887ce05f09782825f65d3b2b545145b15a552811f8a7ff907e02853ce356615a65009d6be1141fd22b204202 0x7a936a153c446dad044b94e21ceb99619578544d0e60451f3894c8704004352ae2abcae92ae2a914a940e500a1aa0012c2f6ab00c95f09d4e0dd2f021ba4bd4983b0a1008a12c48c02092cd58d5141cee50017f2072103d2a852b40a6b28e841dd7f5005400080ae983bee9a14a0019200881ef631569f2cd4b30006b2c202b5 0x3983aa9628fc28d4dc0902f15b355f8261744602d936be3f0ec52814a753702401241b42a8d7b50ad6ab52aa10b0554143215b807c645b2888ae9051f4fd56156a954652794b555e140a2c0a117205ba5f85ca339174aed2527d44569d5985049d45e1732153c546dad044b9586500bc0756116d249a8105ef8c015876a808a7 0x4d518b18a9ba992a8078823d42bf6614d42ceabbaa64460052bb69c30a8b806a5ba83da3a8ae78f477d4d6562d5441a82650f6ed42a401aabba9d446097283ef9907d40953d1442792da452bc2a183c21e9715dd031fe3a03143e2d48d5fd00ba10e56c896ab84a821d650703b0100c6d4ab5ca9da8869a18ca01a701f1812eb 0x9d6943609fd753955752499483e52861861aa903e80813f567d54d5559482ba3ca40c1a552a55485489729da4a4f9b8b21177f92a1a713b654a890720295f887ba6470988a9d15452c547267ba84aa72a94ad6aa86ad72a60ad160e8688fbb6aee26ed1201180b0a9506073af908e94742fe0b33b8cecd288080a160ad9217fd 0x10e1f4ac1ab02ac2ad2c1395d2514f352faa28f84ea08a9f8a49f31370e862950a872b6ebd9419f633082ca698bffcb451a9b470141a60c31963028036007141530c8c118652c8a4ea110498ca852a90039181c953e83b142568954052cc8c49944668712ef2048c6652775004d00465caab0aa8a946a7daa82ad0a9454830c2 0x6814d42deabfaa64460092bb69c30a8b80725ba97015cf79d5935350d401555fd6e02304d941f71e8702ba6a39159a92089fb12bc6773e956bffd0d40155f391d4f480aafa877d1d0f400df8380410e150f3e94864892810d897ca99650381464d5133b158356055855511409ff480aafa877d10c8e87a006fd125070083630e 0x849e2ddc448016290af0af3d0304a14394c42a90ae122400b1c6f073de046028a1b60d4020e045544e56cd451f4e89b2af2abdaa92ab92c04b752e955a56d15515715554f78c600689b2958aac2ad2a07008284abe265168027ea0aaadeb700cb43d17f53815180e456224ba91d8eca84599cabaab28a9fa992a8078825d42bf) (l 0xc0a1c3aa88a21c60d5815611585513970a288a28fb48a9b284ea08a9f8a5f28e149f7f383d6002c50f1268d5aa0a3b48b24023016046a128a529588994ae82bc2818290a57ab042318a50a60281460d55056cd409f001468789022a48016528f4130c4d546294aa50a642984aa92aa8a7f2b48a8df962803dc60a2c3c70a4fb8 0xc6032087cb853e95b155115aa508b8ce07210184a862cb0038230bb5d0a50a0c28ceef1a13d5e2553944140c128507031b242e15aa5719cc85a1960942846612aa8a5329fca8dfbf04cb281c0a306ac22b0aaa22813e942cb030950c503821278d09ea2dfb3e8414a72a50ac907038cf50107ff4509ea667fc59d00600e0103 0x2b60a296d4af36968c2d3eb5aad8aefaafcae828b9507ff5545caa4fa6ea0da820a690a3c447a88e85a089da800b450f15f193816755a959355f94f45f4d0bee9ba836a7e29faa99f4944eab53b64a86ab6ea08281cabead24d283381aaeea340192f155b500825e4427a807b161d4e54f09912956c1e61de40c17422ea0e010 0xa98adbaa0011958f546fd265c40662858542a35a6aa12f8a8c809b2a38ae900056d97e20cfe69147d42046baa97aaaeaadcaa9aaa8a0cab72aaa7a20a092802a1140bca81834aadf2a78e9a8068e35694b56d956d55715aa45929b81207183154c539821968a2daaa6b5aaa2a7e2ec645185500153b59c074286459d4442467e 0xf692faa55a0a8883823d312dfdfacd3834094b4820677f6508cadeafb0ae80baa561475077d3654dd41f704d1b747144c50015b95147cdc0fcf5d2ac37056ab003cd61836dec00130b1894cfbb73ea8184272aa1960a2402836e802522b8c3cd47e15aa6e0c9514f662a34114ab0c3d64333bcc8cc50a0a856e7e22c83330d62 0x4740e050654837870040f2561158852557e4210a3d07861006875668a9a4150f3aa58a22b8dfef19c561dc84217e419687a0f0b998401a1a2abc2a2caf60cc5d06f54f65549553317d825025d36517541f73dd510310a2a6e2e5107c46570c1032caf129d0f6d02087088184562167e7c832d0f41e18401a1a2abc2b5aa003dc 0x55668c0a804eb71f4180835f41147a0103c94101c2ab62bc4af1a8f49f0712fe550208a0415b5e794b14454214786340681527a5666223817de4a83dd4822d05b95719d82574806a5981fe9ca832a0fb9eea0aaa87c18601d51deac42892a04ba859a63d08e01070c101c2a722ad8acb2bc4a9aa805a1c0c09c0c449aafb88aa 0x34d4d23b313075d50f3fd5e754b146571bdea3a6ac22acca07f800ab1a70a9da9660fba26a010b1416507950150077f126afcb250c89038996a29a84c508e9aafc3c97eaafab70a0dab76a541b756f1554f2b541221489d0bf0081cc5f850a6aa83c3856130aac4abf0465452544fe5704f85c958251cd7c09085f7d291e1507) (l 0xe8a12625ea980ab02aaea2972d642014cb2cbf95d524c05d6ea2e0a0064a6955995350a22800a15b952854533bd7457497e342a28547a85b184503fcff560d4c041afadcb883d0083d8a08007538d56e56615e457954e551e8a209943dbb50a900d29d4219cd43500696e029ce53a3fd51750203b00655755d057495175159d1 0xdcaa062b2b73e62f8602d145c2fab900ad4ad2d5c3cbb2087faa0af323314282ad5b9f88b5f54b45880520c5f7cd7e505b4556951a75515ad56e55af50ca52bc9a42bf220d94182faa92296ab4162b41fca7504c1c55595b9546dd6bf400c92b02ae3388aa8fa82aaa7ab74b51108ff8833f990e632f25895027daa54e553c54 0x7ee97ad04365618682bacab196673a098f528f949f7151714248af4a8289212f54854005f7252ceff33965348c9008c05811a8ea3f0b553702429e42456973839eaf9fce8b24f42061e8221a790915a5f9946aa83fa60a7011ada9579553cc300c1b216ab6193abe54d4a9e8ad515a5b20dc7aa0aa8ac5de2e320242a94a89fe 0x54262a91aa787cc6674e80e010787d26c11352917c0073d2415808140262f82c5254fc52b02e131548d53c2087cc8bf6c06b2b640703b0100c6602a0ea296ae2846e33896ae6ab72aa62a76a04ba42a28aa7ca03782ea64382662111caa7e94799468d55295225ea10a97ce352bf42663cb154f023060d90b2aa2966a2d62aab 0x83a8a5ab8a11a98ae3380ab8124e2207192194a64ac20ecb16ac62b1aaa40d052cd4f7534deb4682a903e8a87bd08667655226a071c67d8b0678655aa26a150da392ae6296c06868085f7a53debc344d4ab50a8b8a7b916c4eb229d167d695a57b53d8a0f734dc63d68857569516670039f52520e303e1f41d808150f067e22d 0xaa62bb0ad92b8ce5158d3e50bd4b306542150ca08aa00cf558d56e1eea7d0b35520680d053114c7455a9b472541a60c7106c00e2d5e93aadcfb53da9163d8a0f770bcd0188aad2956b8b1ee4f7aa49b057140655abd162b4a702925e25201f0fa02001954c5543c43525419f058e6a81fe93ab600f8d90100c6032087cc05910 0x5768c4a804e9b025500be08ea3f063559050895da504813e24055dcc0d989228a8a82a9fea83aa10af16e550a5199553557d4430254a20c2832ac42e85c6708b07d296171524b18ab9588b82afca9e2bc2a0bae44d0188ab1aadc24905e442baf9c4f0ab2a62b7100056c1e601836407008063019043e602bd4a40527dca8372 0xabb28e145f750574228b8468b2966a8c2b84a10a812a5168c18564c23506550675909c159526168c03fe61a806bf7a590418c42614c055c9560045806aaca3084123ad54c345f7c39633eabdab00a9b1fc5e98881a426c1c86ca9b5be0863543c08576559e4e2a8afb15b6512893e1efb12a3378250674b949054e1f723dd494) (l 0x19555d4097580c4a8faaab19c23c835f0c8220f02e4a72a9d2abbabd4aa0aa4683aa10a6aab98fc5184ab2aab8a59aa9e04a944185065742aba8a2e9c0ea1d0a0165524f57f04fc1d55f8b3ca7ba9f8a502668c4a804f10ab1aac82bb4aca25e06caa9868bcd20a84915885025c54502157a562957073c670780fc5f1874aaea 0xb58004a832ad1846a0c2998a7e2c42a51199c03f814afc4c35f63558e563d590502d5a40e47e89a2a4ca9e1043e600f8b8080a8a8cce2f10034e80174d552e52f935465149208c695105ac8d98897a703314ea06060d5de52f95fc55c95085a78d72a5cacb285d44808c16b30957655717462a9eb10329228a8a2cae859308d4 0x81aac31e554c1552500002207bc045015509570941856854000a809152e5300ea7c442221419c63535946228f80492417f849888652bf6e54917048e4527128841d7049e8808e41206062f9008059e53ed44219035dad570865a9504845a45008276201fd17e689604084066aba6c4afb0b0840841f9233553d5f8b3ca7ba8b1 0xa92281c72955d50a15c611048cda518b6aa437fee840f00944228738a43317fb8caab288cad2aaa9e9928cea21349866249209241d759142201fd900ea041d9481167f6895f2c5e7fd5293f1a280082b20c722d25cc0171881ce30fc84b21124825b052caf5e5100a38e17280563576b0002610f56755a157ed4220f7a26ab4a 0x76b1c8003ca05a950083de0e7b7ead5082f628245d700941e2e3b640219348a42853281134824c873954720141fd5df8bdca2014d155650000e2812a002fe34c 0 0 0) z)
z
z
z
z
z)
open T8 in private def allData : T8 := n ad0 z z z z z z z
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c0_ok : checkRange allData 53 0 (BR.at allData 0 0) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c1_ok : checkRange allData 27 53 (BR.at allData 12 854) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c2_ok : checkRange allData 64 80 (BR.at allData 24 672) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c3_ok : checkRange allData 64 144 (BR.at allData 29 398) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c4_ok : checkRange allData 64 208 (BR.at allData 30 493) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c5_ok : checkRange allData 64 272 (BR.at allData 31 505) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c6_ok : checkRange allData 64 336 (BR.at allData 32 639) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c7_ok : checkRange allData 24 400 (BR.at allData 33 587) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c8_ok : checkRange allData 15 424 (BR.at allData 46 347) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c9_ok : checkRange allData 18 439 (BR.at allData 60 111) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c10_ok : checkRange allData 17 457 (BR.at allData 70 127) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c11_ok : checkRange allData 21 474 (BR.at allData 83 777) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c12_ok : checkRange allData 26 495 (BR.at allData 97 638) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c13_ok : checkRange allData 14 521 (BR.at allData 109 730) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c14_ok : checkRange allData 56 535 (BR.at allData 123 485) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c15_ok : checkRange allData 25 591 (BR.at allData 136 864) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c16_ok : checkRange allData 20 616 (BR.at allData 151 6) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c17_ok : checkRange allData 8 636 (BR.at allData 163 495) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c18_ok : checkRange allData 18 644 (BR.at allData 174 506) = true := by decide +kernel

private theorem core_false {g : Table} (hp : Packet g) (hm : NoMono5 g)
    (hm6 : NoMono6 g) (hj44 : NoJoined44 g) (hj53 : NoJoined53 g)
    (ha : Anchors g) : False := by
  have step := fun k ci wi bit h ok => checkRange_sound hp hm hm6 hj44 hj53 ha allData k ci (BR.at allData wi bit) h ok
  have h : ∀ j < 0, Holds (val g) (unpackClause (multiLits.get 9 j)) := fun _ hj => by omega
  have h := step 53 0 0 0 h c0_ok
  have h := step 27 53 12 854 h c1_ok
  have h := step 64 80 24 672 h c2_ok
  have h := step 64 144 29 398 h c3_ok
  have h := step 64 208 30 493 h c4_ok
  have h := step 64 272 31 505 h c5_ok
  have h := step 64 336 32 639 h c6_ok
  have h := step 24 400 33 587 h c7_ok
  have h := step 15 424 46 347 h c8_ok
  have h := step 18 439 60 111 h c9_ok
  have h := step 17 457 70 127 h c10_ok
  have h := step 21 474 83 777 h c11_ok
  have h := step 26 495 97 638 h c12_ok
  have h := step 14 521 109 730 h c13_ok
  have h := step 56 535 123 485 h c14_ok
  have h := step 25 591 136 864 h c15_ok
  have h := step 20 616 151 6 h c16_ok
  have h := step 8 636 163 495 h c17_ok
  have h := step 18 644 174 506 h c18_ok
  have hlast := h 661 (by omega)
  have hzero : multiLits.get 9 661 = 0 := by decide +kernel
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

end OMA.E107H1R1H2R1H4R1H3R1H1

open OMA.E107H1R1H2R1H4R1H3R1H1 in
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1.H1 := by
  classical
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1.H1]
  intro g hp hno5 _ hno6 hcent hflank hsp1 hsp2 hsp3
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
  have hanc : Anchors g := ⟨hcent.1, hcent.2, hflank.1, hflank.2.1, hflank.2.2.1, hflank.2.2.2, hsp1.1, hsp1.2, hsp2.1, hsp2.2, hsp3.1, hsp3.2⟩
  exact core_false hp hm5 hm6 hj44 hj53 hanc

