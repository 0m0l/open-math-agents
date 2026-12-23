import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1
import Mathlib.Data.Finset.Card
import Mathlib.Order.Fin.Basic

/-!
Bitset-based SubRup and mono5 proof certificate for Erdős Problem 107
step h1h2_r1h4_r1h3_r1h3.
-/

namespace OMA.E107H1R1H2R1H4R1H3R1H3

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
  g 6 7 8 = false ∧ g 7 8 9 = false ∧ g 5 6 7 = true ∧ g 8 9 10 = true ∧ g 3 4 5 = false ∧ g 10 11 12 = false ∧ g 5 6 8 = true ∧ g 7 9 10 = true ∧ g 4 5 7 = true ∧ g 8 10 11 = true ∧ g 5 6 9 = true ∧ g 6 9 10 = true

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
(n (l 0x82584969fdace9ba6af65f69de8a58d1d3a6948531662d18362500da77801369c0da77be0a91268588d140169ce6bf3af53b6a475f6722d5c698a4148c526c978b9b662f2063125818c49105132426af7bc369cde26af3795a6978571a62c0169dea7b6af26e98bd 0x531e62e5e67ad67b36ac12345681884d65d68ac8e59162196247005a7bd5c697b6bf36f93a695800491581369de4a0d9141269cea7f2f7a6e97bd9ba6b365d68bc576722e9ecabd5f62af26f9cde0049a74016cde979a736163245825848c0123699be6b78269def 0x4204c911857244f1a92d4d697b86589225f6cde575b2294c697b00492242369ef5fa76ad2857344e9a51423456f9b65ef00126cd4184c925d67ac049a7be0a912367f3af63c968b1a737bd5d698b0da73be5e68bd0048fbe3ec69da7f2b7a2a934767f7aac069cde 0x9a737a2a93570049bbdafdebc01a77bd5d697b468991e06123586589161932584a9a521062314529a5e2196235004da780139ef82a44e20a91365f672ac01236f0d1a7340369cd0049a7c09cdef46099161a92584f1a12d2a6947a7f6af00139de19e2f342369de 0x49b7a5d6abc0048e755c697a9bb5e2c39abcd19eaf352a39575fa2af40129ef575b1e819cdef00677be1a9357005b7bd1b682482a45a013cdef97da7395e9d8b53169ed5d6c8b979a2b009abde535a5f29feacd26b37be0a9236004a77918264708db7bc0129cd 0x82a4da209312808d16253c594b571a6ad3d7a4c4a9a4de6c97ab08d15b4012cde9799f3423456e0048d5867acde4588d152a394704da7340169cd8184d141269cf86a48d81269cd5fa72b4019cde86a4d617fcebd19ef7bc069cef0048f393b68474a9a5603456ef 0x8aa4d617e9d8ba7faaf25e679d8a58d157fcdbe4a9a55d3b6947a7f6afa2c357b871891e3c6479049a7793a69784e9a51e6f97de00737bd185723004f3be3e98bd04915b00123cf0da737c36cdef97da7363dc48a8f2522a5e6abd979ab359fceab82584a00369ef 0x4a0d91c139def04da7380139ce005a6f001369f529a5629fcabe0d15b3e6fe7bd579b62e3d948a0e737bc039def8f6522c09abcd8a591614d5a7c8b0d1580136ef53165ec01236e8f2522c3469de57671ee3d98bc575a6f002369f4ed69212c583b004da76192478) (l 0x26b7bc9abcef8b64e293b8a4783244995d698a571a5e0348acd4ad68e22a93458a58d5d3c794b009a7342357bc97d9f3908571200495be5f6ace0048f7d3b6a489759e701369bc04915b80123cd048e7783456de468a51c02369e8ba5a341239cd5fa2b357f8ade 0x82449214c79ab870c9652d597b04e73794e69bd005b3bc169cef469a4d012456d005a77c169def01b37bc0126ce53166ad7e9cbd53a762e29637800f37be5f6ade00da73c3469df0d167bc01236c8fda7395d69ab8ff9a754d597b0e6af783469ce08da73e2d968c 0x48db63fd69c048f7bc2369cd08da6f0126cde004f37a2c63478b191e52a693819e2b363fe9ab0d162b63fe69c4a0d95c0269ce8b24da823cdef08e73bc239def4ada9221a9247048da7812369f4ace95e3e9acd4a8d91c01239f4f5b15c0269cf0049a70016cdf 0x979a2b4069cdf8f9a7354d5a7b4b0e6283459de575b1ec01256c4b0e62e3e659da7faaf43456ce00e737a3a946800da7383459ce4f1612e2a93680a6b7be6d98ac9ba62b52d6c57004962619245841448d02347895ff7aad18253409a73bd0a69575316a2d2a6934 0x5a73780139df469a4966fe9cd87189e55b697887589e40169cf87189152c497b87589252c457b86589e012456f46ce0963d968b04d16241369cf004f7bc3459cd004e7363fc6de049b37d4d598b9bf1f794d5a8b19eb7be3ed69c0d15b343469cf0d277bd2a6945 0x8f726ad2c684ba7b6af61c9236048da7019adef066b378126cef049a77d3b6a454ada11e3d9abc8f25aad3dab484ada91d5f698a8fe6b7a0931265fb36ad3b694853572ae3d968a8f715ea0c116904da77c136cdf04da7bd2d7a4c97d9e794e79bd8f195ec12356e 0x8b18d263c657900db3783579de9b25e299fcdab9bf9eae2934788a4d9e00269de8a4d160013456008f7be063145009a6f0269cdf82a44d401239c0048e7829cdef0a6af78268cde08e73793d684b004b3bc02369c8708da40239cd82a48e01239ce8fa6af51a3947 0xa6af355e6d8c531a62c23469d08d5e240269ef08da77d3c59488b595f0678bde9ba5e2d2c594a19eaf3d5e6dab0049b7e6fd7be8b191ed4c578b4f1e92d1a29379b65e30678bcf4e9a55e5f679d9b66af00269df8fb66ae6ed7ab8f7115a2d34560d15b7c136cde) (l 0x8b18d140126cf9719ead2d4c8a830c49034cdef8b4d6722d345957a722e3f69de00da77e3c645926af37e5e68bc8f996715e69bc53565f15d697c8a58d200126894b5a95d3b8a454f5b22a0c92368b65a2a09214800a77bd1823454208c502368ad46899162a9348 0x4f5e52e1c6579539f2b63c647b4b5e52c13456e08db37c368bde0d1737a3a945886589612a6978469a49e3c945b4b5a4e26d978b4b1e8ee6dc78b8658d163d649c048db7d29347883244da3c968a004e73c3458ac8b711595e9dac19eaf7867abce536722d4d5c8a 0x4b0e95d3b57484b4e95c01269e4b0e6ad0a69124b1662e2e657c9b65e2801257983184963fcbde8b195ee2d65798f595f0129def4b1e92c678cdf4f5722a1c62354b1e52e1d938a8770da69dcabc0da2f34357abc0d5eb7a5d9abc4ada51d09137804d5ef013579c 0x19e33792a3958008e77a3a96788b0d5e8235ade009b37c26cdef4ed691e2c96ab008e7382369ce00b37be2dc3698b65a2d2b3845048e73d2b3a47008e7bd0a19234acd91e1c926a04daaf20c1239870c9a436abcd87709a55b697a9ba5eb412369d4eda95e2c938a 0x8d5e74012def0a6af3d3d574b8b995f53c574b865895d7ecd8b8b58de401256e8b591e62d647c4b5662dafdebe004a77d4d798c5fe72f826abcd08dab356fde7800495b423479c048db341269bc8b0d5e4236cde009b37a5c679b8b0d1e40123de5bf35e14c698a 0x8d15b15e6c8b4b0e5ee3f659c4b4e6292d498b535a62d2d398b8b8d6b52c397a8e591e23e65ad0049e255e6c8d579b22809acde00db3be3fe6cd8b8d6762e34560d1a7be2c34594b5a92d2b68344f2292d5d697a04962b54c8a7b04a6af21c925a0066af002369d 0x9ba5e354c598a97d9e70169cdf579b2ac13456f9bf67395e9cab4f5a52d4d69bc4f5b1155f69de8f71a2a1d32594b165ee1932788f596723dc4598fda7363d64590048e266ec7ad9b71e2a4d6abc57dba762e649d4f525ed5f6ecd535662a6dc7ab9bf2f794a5978 0x48d5b23e657d048db39183524825855d081524469a56039acde4b5e8f0127abc05b37bc1236cf04d16711a394546ce114345ade4b569f23e649d4b525ec1236ef87189255fdeab4b515ed5fcdab9b65eae296478575a630678ace066af7819abcd86a4da15e69bd) (l 0xda6f00123bc420d44a0963574f5652d3d598b4b15d2d2b7a484f166292a693597d9f361d6579048de7412356d048daf16dbc784f5712a1c33698a595e13d9c698724e2a1d938b04e2b352b6948864d1601236de535e6294d7cab8658d5c1579de4ad69214d7c8b 0x86a49150a1245575a6b12d583b0496b3a2b93474ad5ce21a9257049b7bd2d583c048d6253d584c5febaf66f98ae579a5ea0a91255fab6f26f98ac5feb37868adef8fe5a292b6a458b64dad4d578b8b18de4236cef469a4a12c694b4ada4d17f9cbd4b571292d3b57 0xa737a2ec36908da2b108361404b37bd3d684c4ace15e1a92384b4e96e0931240da337a3e968d8f65a323e96bd4b5ad221c926b8fa5ab63ec9ad9bb1e352a3648468d9153d6c474f5a91e2d936a86a48d508124582451617eacbd4288d16091236048eaf12dab48 0x115b3426789c8b4d5f14c578a531a6ae3fe9ac9bf9eb0368acd818c9151a69378b0e6ae2c36ab8b8da722d369c4648de2293578870915a2dc36a468d91e0c21398188514026cef08daaf11a294546c991c235ace09aaf78235adf095e77a2a96784b0e96e3c947b 0x9a2b34068acd42449e0235acd00673be2ed68c00d1e261d237982584d4026def08d5f34678cef0a6afbd4e8a56026afbc67abef19e2fbd2d594b535e6f12b6a3700515b63d9456095e7359fcdbe8b192262c638987095e62c34898718da61c62690d1aaf036789c 0x8fdb3790836128b991f22e64ad4f529f14d5c7a08d1b793c497b8b592722d63494b5ad1c0126bc8a58d1a3fd6ce535b22801246c4b5a62a5e98ac5356a314d8a7c57671e94d597a008f3be9fcabd9719e252c698b0d22b3a3d969c82a49a13d6a5708e2b36086345 0x4e6af013678904d5e24124789049162412356f00e6af12d793b4b5e8ed2c693b5fa76b26ed7ac4b1e4ecabcdef83185a413459d8718d265f6abe04d673413456c04d15b55e6d9c8fb51715fceab8f591715ecdab9bb6af23d945b870c958358acd4b4f22a0c6123 0x57672283458ae04d6b7a3e64ad4b529f01246de8f991754d5c8b048f3be3ec45d9b71e265e679c8fa5a2a3d65798f2515a2c657986a49a20612455bb35e15e698d579a6295d697856e29e14c57ab469a55d1a69244188d15061345418491439adef08e6af023579c) (l 0xd1a2b435abcd571aa2c136cef0d9eaf0157abc468e49c369bcd870d5e61c938b04e2b381357ce8658d1c12379c004d5ba3e647c8f192ad3c594a4b55d2c013579004db793c598b57e76ac03456f420d8901359de8724daa1a934586588e26fc9de04916703459cf 0x4ad68d25e6abc8f195ea3e657c8b192ae5e67ac19f37bd2c594883195e52d5c8a00db37e6cb7ab4b0e51c678bce53566f24d9abc8b6515a3d647c8f591e41357cd055e7352b69384f5ad1c126789874c9e43579df0d5e7361c93698f255e8013cdf864c921183624 0x4a6f353d574c579a5f52b6a344b1a92d2c6a5b4b1a91d3d8a4b4a8d9162c93ab4688d160c936a4ad691d2d6c47026f7bd18234700516262d948a4b5a91d2d6a5b42cda680368ac008d6254d5abc4eda1140456ce0d9e2fa6ec78b429a4a15d9c89535e62d2c594b 0x8724a2a6e98ac8724aac1236ac4f1a91d3c6a5b4b56ce21c925b52d69e12b683753561ec1258ac0496af12d5a38579a6b61d925a52da5e023469c08d1a7a6ec7ab066af38129bcea7b2af0125acd4ad68de1d925b4b16ce22b93454ad60dd3d6a4b4f5a96c034589 0x4b5a12d2d684c4b1a11e6d97ac87649ad2c6b488f65af10a1925049ab3a3d96ab870caad7ebc8d0daaf3a3ec6ab4b5a920126abc87726ae1dc26a8f71aac12469d8fb5a301268ad004db34126acd579a6315e6d8a83051592c8a4b8764a293d6b579be6f792d8a4b 0x4a6f02357ce4a8d95e3ca58b575a9f21622358ae59e0129bde8f25a6c1239ef008e73e3dc68b8b24e2e2e968a8b25a2e2c968a460d9160c23690d162740239df048e77c268ade42449622d938b4f22d1e09245882a45212c498b0d2737919345804da2b23ec68a 0xa6af12d3c57832448e3f9cde4f1ad222d96bc8ee515829acde4f5612e3c946953161ee19647808d16702359de8e595e21c2379099e2b023459d08d6734258cde4588cd63c95798708ead0a134582484da2ec9ad9ba6af11a29360a6af3a2e96bd4f5ad222c936b 0x22d357a8fb66b20c31294b4edaa2d35795f6722a2d358a4b4f1a4023cde4248de039acef8b8e6b63fe9cd0e6b37d5b6a7809a6f365d67ab095e738257abc8bb1ab53d6a488f7116a2e369d4a0d99c123cdf4f1a5222dc6ab) z z z)
z
z
z
z
z
z
z)

open T8 in
private def pktPacked : T8 := (n (l 0x345969ce45899ade69ef69bd569d9cdf7bcf234b39cd7bcd45ab36de9adf36cd169c236c268969cf7abc269a369e59cd678b24574bcd38ab23453458457b9ace01239acd27890134269d34788bcd458b236a47892347cdef69de9cefbcef2368016913690136126948ab246945789cde47ab69cd269c78ab12362369369d369c 0x45bc34571256457cbcdfabce48ac9bcd69df356d26cd0156469a9acf145719ac239d6abd89bd23483678457a24ab013923582356126c156c356824786abc6cde459a357812399bdf9def7bde6acd0146368a2346abde569e78ad36ef03697ade78ac13562359bdef8abcabcd0126579c239c0124bcde79cd8abd0348139c3469 0x678d3bcdacde136d56ab069c67ad356f5abc356c456924581368129d26de57cd57adacdf8abe34ab37ab123c389a489a57ac7acf0356369f29ac39bc67ab0269129c12469bef45bd09ac569b29ad123447bc6cdf345c019c234c59ac134569bc245678bc3467036c3589568b039c346c58ab7acd7abd569c9aef6cef356e39ef 0x356936cf36ce39ceabcf0246349c39ac369a58ad578a1468567b124519cd36ac478a7abf47bd239e09ab479b79bc78bd25899abd6bcd03452459236d79bd679d36bc678c357a38bd569f37895acd 0 0 0 0) z z z z z z z)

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

private def initPktList : List Nat := [0x3456, 0x4567, 0x569a, 0x5789, 0x678a, 0x89ab, 0x9abc]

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
  bindOpt (addLit s (tri 5 6 9) true) fun s =>
  bindOpt (addLit s (tri 6 9 10) true) fun s =>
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
(n (l 0x29385083ca02d571234093ad7 0x389072a341a0b5 0x500190301686382c027 0x149b892661a807002 0x8c08e5698a6 0x2937121680f8cd 0x42a8a5132202931a033dc4c29 0x1182154528991122043e1a033dbeb89) (l 0xe3d1c98d04eb546500f 0x2222d4 0x5aa00c53211 0x1845a2d9 0x88800c53267 0x1c3f03e21066a93 0x314c3382993a7186816ca92 0xc530533690fd6081f1080556ca93) (l 0x11116780314c0206745d 0x16a9930b2841ae924198054c6a39 0x22200314c0206735d03ea4c66133 0x629a2e2933188e00dc61 0xb540190341e06d0eb8f 0x22200314c0206745c03e189498cc 0x11105300352717004132 0x19e3340429300c29e30896462dbcc0003) (l 0x3519e02107293 0x810223c0307c 0xe2401c611023ac47a8b 0xd46780841c00e309325529cd4538f 0x1a8cf01083801c5f8c2a30992a9 0x41ca491cb8c12ce382d981 0x3340420e52400e30a3971809d5409671c9cd4508f 0x3519e02001c6114ae2d699fc4e6a289a825462600bf15f) (l 0x13a0b46400f82e 0x358c28d89f135006e2c9c18e4725a0070cf 0x1d620c0a8cc 0x60242c181583181c48c719e2d0c720f 0x4e042b714444ce22c58 0x330019813de4e23008541c8884103a 0xcc1d600cf69813de4e2300cf10a8391100f 0x660eb0060245297f0b07b4928a724e604f7c60) (l 0xc946157a8386798f 0x74a491cad9 0xcc1d600c049273024e230a0e 0xcc1d600c101388c283dc4a92 0xcc1d600c0497f27118507b89 0xc04c138c283cc7c266b2a4467ad5 0x468ce 0x341e33c07ad5) (l 0x758036ba39e30a0f5522146780f 0x18092ff04e30a0f7108e46782771cb54c7b59 0x5e3302d003 0x27033d07c44526dd09ac5d 0x6c0051840793803633d07ad5 0x23080f27006dc7ace26a239acb88 0x46101e4e00d8cf41ee3d12935 0x2d0028c205067a0f) (l 0x46103633d6aa2211609802a25 0xcf0680156c833 0xdb8c57a2cc130055b21e84ba92 0x23082b46cdcc65a93 0x2d0028c20246738e 0xeb8c20500793819ce3c1382b 0xbe308152604ccc9b8f 0x4612ae999dc10e18c21098133272135c7120))
(n (l 0x980cb056a49c38a6 0xcc0b400a3013019603cab82b 0x1991809802b09a480c9933604020ababd 0x6606c262050c080f036e2415abd71ee349d13c6e22616b8cb 0xa00f1944cc4718e 0x15017 0x1901f 0x1a015) (l 0x1a021 0x1d027 0x30858 0x66095 0x46884 0x638c4 0x3685a 0x688ce) (l 0x98097 0x5308f 0x530a5 0xc017f 0xf71ed 0x7508f 0x750a5 0x750dd) (l 0xc6932 0xc9982 0x142a74 0x1071a1 0xc9938 0xda938 0x11b1b5 0x11b223) (l 0x15e2a9 0x16bad4 0x1c5b88 0x22dc58 0x16bac0 0x16cac0 0x16cad6 0xc10809) (l 0xc1380f 0xcf181b 0xc0db03 0xddc81b 0x9e8ab 0xa08b1 0x16c93b 0xb05c693b) (l 0xe3d6b93b 0x11849db8b 0xa809 0x2410bb9 0x3c13b03 0x3c13bb9 0x3c47827 0x3c52859) (l 0xbc669a1 0x9f8af 0x47813 0x29c3181f 0x36833 0xa08b3 0x16c93d 0xb05c693d))
(n (l 0xf1815 0x133815 0x1dc815 0x47815 0x2940a85b 0x84410863 0xa08b5 0x16c93f) (l 0x1c1a67 0xdc5068c7 0xe2463a91 0xe2468a93 0x16c941 0xb04a0b8d 0x1184a0b8b 0x4e512b73) (l 0x64d1cad9 0x64dc6abd 0x16c9b5 0xb04dab8d 0x1c7ad9 0x222ad9 0x118560b8d 0x11856bb8f) (l 0x80881a 0x81182e 0x8c02032 0xd011806 0x2012834 0x3c65103 0x13465121 0x49c6505f) (l 0x3300a905 0x3303e931 0x3301390f 0x33092859 0x33041933 0x33093861 0x3309a88b 0x3309c8a1) (l 0x878ce 0x4942d8ce 0x4cc428ce 0x49c318ce 0x3389c8a3 0x29468139 0x6351c9ee 0xd79ee) (l 0x9c8a7 0x29cd0193 0x29cc9934 0x29d07201 0x49d07223 0x60507237 0x8949aa0e 0x8e50718f) (l 0xd8a0e 0x29d49285 0x49d492a7 0x605492bb 0x7bd492d1 0xa489aaa9 0xaf54918f 0xa48fead3))
(n (l 0xa496ca33 0x4d597345 0xe1d40b2e 0xe35972b7 0xc85c72ce 0x1181ebb82 0xd756a38e 0x104e2f370) (l 0x118209b88 0x118215b8a 0x1c1082a 0x9c1500d 0x882a 0x7c16005 0xc1801b 0x4e818897) (l 0x3c19027 0x6c5908b 0x284268b2 0x6c65061 0x6c6508b 0x284268ca 0xbc9e095 0x4f019897) (l 0x2d01388f 0x2945a059 0x33047827 0x33052859 0x4f80a90f 0x4f81a897 0x185089c4 0x77030a11) (l 0x478ce 0x2946705b 0x4d4a008f 0x4c940 0x4e4a006d 0x844ef063 0xf1a08 0x89504097) (l 0x18d31295 0x25d642a9 0x25da2b28 0xd19e2 0x49cf11b5 0x998d8ad9 0xdc581211 0xee213a11) (l 0x64d07239 0xdaa0e 0x64d492bd 0xa4900ad3 0xb04daa92 0xa496c9b3 0x14bace 0x4e554ace) (l 0x64d5eace 0xb04daace 0xa15c3b2e 0xe2db52a7 0xd74dab82 0xb05b838d 0x1bab88 0x11861338b))
(n (l 0xdce1f45f 0x215c58 0xb062c443 0xb5e22c58 0x3302d4602620240781b0565ed5eb8f 0xb51800a00f0360acf4b8e 0x660eb77003c9c02b71eaf1c6827 0x4e1c7abc6e2c086788a) (l 0x1981689898127006c1502057ab61c688b 0xaf5c7a396e223867826 0x6c8c07b4079927120a81038e 0x46000a4e00d8c771e33c192bc 0x298127006d6c0cf064dc447c58 0xbc6605a 0xcc0051809c809056e3c1080e 0x19c2980a38f01e8e4652d5) (l 0x6605b00518067005 0x23013219683db92bc 0x4602722880f93201257c1538f 0x8c0438921393c40acda8cb 0xcc0b600a300ce 0x33c1a07c24e06c0213810ae3c1338d 0x19800a300cf05401413b8f 0xb633001460) (l 0x2308cf066b60c0ad7 0x28c233c3613801e06c9aa25 0x6646119e0cc9e19314809c31ad7 0x46119e0d03e0332702155e80d3028d8c8ad7 0x2308cf2628380d93810a09845ad6 0x33c9c1816e825e1f208 0x28c233c1913810a03c0da93 0x11841909d57a035c4804) (l 0x19816c010cf 0x124326dd21f20e 0x461196e2167b8f 0x19800a308ca59e025c535d20a08498ad4 0x350cc005184532c1526329678143bce24932d4 0x111a0e 0x2f19800865015 0xbc66002) (l 0x19800c5300819ca4d67c44 0xbc66461 0x5e330530cf 0x3302d8038c02986720e 0x330018a619c83c0db8d5ac890421b0 0xcc0b6039dc38b58117cee015 0x178cc14c06d5e0ca57e8dd1cac0 0x5e3305301b71ee3465239) (l 0x5e3305301b71a8e0421b1 0x5e3305301b 0x178cc 0x18b165cb5407992508ae968460 0xbc0180f 0x3524a2a30abd46c5fc1a88e 0x29204ea301a2a9 0x5e00e30abd) (l 0x11855e138 0x5e00e30b8d 0x17803 0xbc1aad9 0x25b0a489e20e2705fa2c015 0x16c32e24864d5e20e 0xbc1aa92 0x17835))
(n (l 0x17a93 0x3406601560b8d 0x178a6 0x1780e 0x582ae9c593d 0x1780c 0x2f 0x1b) (l 0xcc 0x13 0xe6 0x9a026 0x4d230803716594c5009 0x4d23080371609430834 0x4d149b89 0x9a38e) (l 0x9a035 0x9a461 0x9a008 0x9a20e5aeaf43e38d 0x134 0x8e41c68149022 0x6c1032c0 0x16a821c6809) (l 0xa641cb61978ce 0x3c4022300a606ae2493ad9 0x38d8c0299078ce043178161b5 0x1c68088c04e1070ce 0x16a821c6c60 0x20f19ce39c4138 0x1078ce59e2980fad5 0xf138c41e33868461) (l 0x41e33a302bd56ad740facf 0x1078ce8c0aec0f0a7 0xf120e8c0aed5e8ce 0x16a33dc4a93 0x11ce3107461270b4d1c835 0x5aa08 0x1078a619e0189380b 0x2d630a92) (l 0x2d6308ce 0x16a33d07ad5 0x16b18622809 0xc708a 0x15c92914 0x500458b4 0xe2549ae4 0xb5) (l 0x2 0xce 0x35 0x7130a404a93 0x20e 0x208 0x1de 0xa7) (l 0x192 0xa5 0x24 0x60 0x6 0x8 0x2d9 0x157))
(n (l 0x1c5b64 0xe2dc6926 0x460 0x1b5 0x140 0 0 0) z z z z z z z)
z)
open T8 in private def multiLits : T8 := n ml0 z z z z z z z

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
(n (l 0xb655426ffb4550ec84c3807ae6558a42e1801900996611050240180104c1530ec1880484f263113c33d80060864dbaf6aa42f49794c963202e75c1098004c260ec699d607f4610ea34c0503f2121d51621d08383ea048310305441d0bc25803ea5dd1cc1f101026fd5e05c04cc02ec95c750568d20e60e868839066727106133 0x10a8260a6c12ef8332b03e7570067ea004790aaac1d466b6052d45a032baccef1dd0340ccec023b1f83003c42f4af42dc6f2112fe8814498105f97680c8250ee4240600600a2fa88344128400a03381f70120b108147300801818900bb455010c9b74c8b233af32d7c47b381818d4c3b06201213c98c44f10f6001821a0ce063 0x30ed8b8023ae0b118b4498044ccc6006e0908b14bc6788231116866f6eb4d8b71b2fc2418e4d302684c845a858c4aad81a162420c0da811482614020d55c19844a6a10a078090ab0750884003b1087a0983c0d5034350ef001f805a8242120f061d30cab42d86ab615366d162562601410e9845a96242b210cbba606c1a00c76 0xc3818d13b080c3d4237e521c2dae3228417271e92aa0a58d4641348dab6b7d8f5398cc148c43253068126c720f8070f60706351208366c5eb5d805c8d90c81d4048cc24fd0148028130283606311e8f38510939cc260ec139e61ae1661a2be260f29e408f4d60035e134260060b810678695d13a4202394303c846a0f09c04e0 0xc22d0290db3e2128be0368f78500360ec0991304e0cbeda22432a830f8883f3dc14818d762780d089ba5830b1901b642a0b93da58c0606120368804bb28913f511009356203e1ec0e00707c2e824945ef0f0a82e46c9ec1740f824904c2450ec100271b3f30c9a6b832f80446dc7f5eb1cad9245986803809f59d18040a19008 0xc308837fd876bf503e1741f004950500d93b3028dd3e67d446dcb308ae41a049b48320d106612648f87cfa04004a12c89351003e5883d81c062c027cc878011b80780d84e0229905ac021c0aa094a0c3612a8320fc4f9f213c1486d86bfad03a81a06612639208a4a6348320d106612648f9542550706597901294186c0c83f0 0x9c6cd40004f2fb3fc87e1be004028dd0c613a8182e0fa88339840ff4d859926b101813889b564197401fc04004a2c8b2881b004d2b21f70994356bc03e5067b03815425d4508785402f778b25113094328a7c4d917f9f4501d93e807ca0f82cf60702610077adbc6e592e89c450f690f0a8364289053e26c24bd5c165420958c 0xc136ffc2235d8630417263c02707899802817e404c234e0b83f60e5b84068e193c99a5c96821c0055e652cc33282609c6cc084264110218004c680062a0804c85509f5e90763309bc13c8404503083e1741f0500203b3f60011ba13abe6236ff538adb309827001740029c4c3f85969032fd705d1ec07c1f01d8130914203f40) (l 0x17389cb3852a710522ff01e1cac1c5985e8b700070208100244101818c323cb300114699d4011b01e002441232010068ce23c800a23943013846a001078ff8e301803031862b926bb05278c1170a256719b4270f3568130e31cb211160fc078ff80c0e6010330e20a15670f313871ab4098397fe1027f40181e0820f5886b701 0xe2da0168420503486724019414801b49d16bd23e0108c80c0162881b07a06c398011474b60e50a74052445c977008257a105dac8d09c0a64195c05612358c080302ce3c0128500109c80263a4703d16a05046c348670bf73401181cb48bd234044074032b4002a41801a011735b429c20069c3338d0267d33c81c078008d88c9 0x4601c8f43a010dd3208361a548612304931c05340286911ac350060aa4091461100b8e81ce1e815101918091ce488b89701b7f5a5c2c3e606a3a854a2a10840a0062348016f8fd6f96e50160650a038908150440476e3c38f84300e0ec68d04c7ab0a0b98344108402801682ff689084068821c81a408df1f900df0ca5bc8f96 0x6038419c0a48cccd0e1e89300195c91400c419df389dd46e9252a84059259142b522478c22018018460ac40508a49403d49051dc146474985c19009a66a47846f99f58cdf173b4eae8086e9f55a846d3fd3189c822cc02000180025d22fcb980511021c3d045617012146012b82190408c6c5cc5f0e9000156802d32b90052 0x7e3004410d7790b140a2f018ce816a1c7810e2ef08df3508337800600bf014160b4348cb000c07056a920450141258a82bd52647003f8d06f08eee08c60927148118151240065d8360ec0683e6a0066704d2870971e00a02480f4eb2ec022a0add40d0088890ac4451143c721450d4290d48895c630317102c30004121805058 0xb51567c0465f80180924585aa1e02cbbb5b0c78c0a224770110b443308c310bd8231821006197d13c2eceeb2d15f0158e9b8afa1a2c618462f65dc118c114849c74cd80269430191e22ef1582a0836dddc4f1a10560a27512807214c2cd087c9de8199c9adaa4592bb1d96ea2500d088bf8d843529da1104504805411c018001 0xc00002185f80511021c3d01701403850851f54008d84e01988dae41125211cba82a0aa4091461100b8e8056120577de32dd3b8229802a41f064b049311609e134028358319a8030b4fb5ab0016e8ea1140480a1ac52502e3a0bf807228b948050f83743180317620cf1d621f277a0c6f08e32cb64c304622cbe8403430182c1a 0x6bd15c21851e0874c67f88c6324007043628f310a004ba4be1e43c446dc2a6048c01e254106011c3788cae024a300b0f00101541501617294875f8090ae046ef0721708463040591ec008030901b01a01e00202a82a02c5f80a01211a8419bc467780850ae3bc201038447c6771b09c3f3598e981c10ee402c4d00102a00c240) (l 0xbc4434af0194600a0d403897c036a4ae5a03487a0058c15c90b00c121ac350340723086c96108695d01955d308030817482b8242f960c0506b0633500197ab532482b2f81788584b02185c22ed0d00597859b0830231820e4298999ec0a801598e981c10e5610c0503423428477857086362a56360812068101cb94f217c3d0 0x24f92f1ea0e8870351138b7d8e0f4b081905816808100407d07028061a2c92e04330119084b1c0c9012486d2ae140398040c24b813208611866daa30561c0797bcacdb44856730aad4a01cf2b717c917038219808c803ab0c4b0c28e27adc3eb8b151c5ff39ca5b06331b35601b61e57a1485a05fa8cc0377cb58dd60b006503 0xa6b30781948c95320a037a94c1f4468f62601b45a8253dc0649888d260046993089236fef2ae566990ed70751903987d0c74de203d3768c84050f818cc488a0fa18c8c7462aef989dfc31918a8fa77c31137481f4e239043b5f100428222342302a1c5f44941128c32c20641607d68dfcb844b10e2c546dca5b84dbb709b74db 0x128d857c9400e26f9036a62e5a19cb143d465012a768097ad84ab48b4500d26403d04321609806337a307c0350742300910309d622c16180192032bc40f486809014320af12b0032d908c3355f81a83a1180488cc4eb1161241582c0bc4d966c2be14c2cd0cce591ee608b0e12f46b32d4b581c115c02786291c945d310c082 0xf861531c10c1211a09001c521c26421b2000d1819c91c386996164f0cd2468ac698408e02e918005f26303b0682c58010480545786b063648218063a3c2406dd64706a35c44e0370911c1a889804143243503d3143d465012a768b61f0255d8778122dee164640e37a847780904c030cc46e0a608e02f4b998dfa1e867a331 0x586200e00111b73b85b002480d74900d640b0025b034306017d411e3c0319c746489b0097d668d39a615203800f8f458e1354c43020498f0298691c81e0024d49a1911cc388b20188729e70dc3847806aa0a50a03406a2b60fa1c20600a162c3b069a2181802741611c015e3c3b0011e8f1844039ab98d5302049d86f71f0164 0xd2189d160d84808f0d740b0f01ac8904d000878002e50064e08f101c5df373331d09e1e056607002d1a772d6580b16544888125e3d41a83a21c658ca816297891102394913611173870639880320248ee648849361c94e42c686caf8b0ad38e8d84e32c6194012760c3416cc98ae1160d89cb36538abc24183612785d9ed78c0 0xe58614713d5a02581c90c0842c1e86ea2180f09204081803eab41687491480b901c90c3416cc319825810c08116ccb8e8a131330b232c2d0a9f81c10ca6038428393240d44603a0f004895c1b8a683a082d431e54cb12f1cf491272658ca816297891102226c222e77397c836d16799cdcc98ae0f00040e0e6aa0dd60549cc46) (l 0x8251b67e66f2415c680e40d0b208003c0bd030cd9f962600a04681da617271bdd84ebafb121b702085d1200b40013a06e218018eb20701211e0141508810e1701e12e334010008628043ec2eb208519658e408d03b4eea0dc37d060a43cc8911bc26c1a8c70de5553322447553a89b8f74d05e8c20040e061a30817a271863ea 0xf277563c28d1109dc4edac91091da43c23e1609103c0765142a1e12caf00cc5982962962970d7e1bc60d759d6621887417fd739966b1ac7e9bc5c26499265d6017357f9c4769cc73d6996596396d161a0e3120c1e446601923813b0ec3e4378240e14b99749d051a40168000e043710c0d8240120045460511e3c67c07c1844c 0x2651a08ec0905f80a0762b47b91e03e0411840f42313da8e04f627ad3943951208d00723d05327a92ec0180e06c2708c8f4acd0041e85ee0e6348f481a1a214c0d12846c8750c8600ab1601e7419a7992c47953c89e356710a01c04d01408d264fb0610e44f129189a1d05e8b81063fe3c29e056617a1485b85fa38d1c49df4e 0x700dd2800036460bb5c30c1868298061e341bc3645b0354402886880e35722462d5e2a1c5f0bd47551b1470519d42a42ebf641351c54515431751ba078218010547903291be8c241723253eabce1cebd60609700303753e893c03a8844f9a34d3e48284f8aef03e2b901b22d50e47c110eadc4583993bcec1d50e14f7ac981aa 0xf0ff8cee476a3b11d6a12c4c17caf232c7dd3ecae33a90288e9409384285620aec20836ddc19506d59a4f46113c2e05e81582400c11038c66f1fd5f208de5b2f20728080e1743021462ce20000c014208e7663c2554ec0380901ba3a16502999c00c0acb81091401181fd41c04c8b606a86479eb28ce30d0243fa0cee033286 0x8d4a8906450888d0436e1cbd50c8770b60480394515ac862a34a90742ec1fc478221bfb3ec864584dc023c8057c82379908d6f5cbf68ef4fd20f14b604eb9d084fc0a6602039502146d51c14685f0828a392bb0ce0fca5f9ce842b0ea41ba597c2d4047874b940e947723b11da8c4475a7e10428ba5cb85da89ea097898bc974 0x17f934a4105964201bf00c1d17f9133e342945ca4657c943f00c1c90c86cac03904d2372bfa80057702c0d326d42153c9188e482632066f70985882a9987ca06a87aa3aa81815808a87ea78a0114c2d98526700a310870a02180001c4c0831e092806fc0de047691354995d8842a2c2890a5190874a890220caa4700c01ea192 0x8ab006a6d8552c58290b71141eaaf33c047ab2c80912ea481f01e8839500a801028b3010c390ffa15882b8ac3cd1e034c147fcd4324831783842848293ca3909351214561b25389a0e248501c078cf0010130a849286024d4de3c04284a2bbcc7876103b4c99729146c270255532c2384c66f0382181098c9354c78007f51ac7) (l 0x4e01211e0141508810e1701e045ae682314c80628e74021f60c9e5d1200b40013a06e2180185801c048478050542204385c33401023147806288b5010fb0c80668f6447fac721c669d64f284be06a04b3c0ad1634eb27941471c851846596411032ebb4c9771f95db73180c26a2b80cd11aa3d08e50c12b40d101003809721cb 0xb3c114847022023c245620516c07ca4657c62513c89aa2ea9043851c8eaa12b8f2a3c2829e0228e0a0e2904a3d2aa62d2856a5d1200b40013a06e2180185801c048478050542204385c0044068781cca5c003b10c3447220888d1e331140a1ee87c0a808d035914a5528f00b50749a3398043261744802d0004e81b886006160 0x1311e104c880c89210323cd0c5e6993ca333b9ccf80bae8608a87488c1a64f2a9ca2b039c8c000389a9007c585f08642319bea2210fd4f226ab8be3caabbe1c28440250e8710238150a4a4f28609482ca44a874370118dc0c1611494a24a0155575d504ec0901c29e45d5a4820a08a8c0a27a8083cfa3b9370180940747e0373 0x5948274950b7e06204f50c1d9e08fca8184640a889e190e1412dbfbe800b6f8b8cdfb9010390414223f2b8ce212808a3828aea0e2904a2ca8f4aa9894a6d2023e08403fa80ecc53f184ca0aac75932f03a250e91f87672240298ce6982aa292bf4005d120441ad67067c0e9301e0aa9a761199ca2796693d00559e021a884bd 0xf01229666b79003195e218a9f2843fb887ca11186234a4b439e0a4ce0e405ca1203c540874a2517803c3919b04c0080ed4a6a96cec62dab70527dc577480aa3aa852a0ea84ca1ca8b4ba0180f948516cab94588107733520952614874eb34c9e50916787467a1886680991073808a9e405520cf84132447ea22122545c504546 0xb0948878aa561929ace7205c5908c8e37a87ca13a8eca7fa3c3dc5f04e80603e0d47f2f0bb0011653b2450ed90f142b507863ad4593f0002162d90f16620229d81dc0c95ec048549a12a27ea50835aa7eafb84aa7e2285476583101de38abc406f9c848b05a03dc3b571bc5d534df30994295bc850a23a814a0fadc4fb47d22 0x424570c443f50f5500412ab542f0b51a807c82ef10b3d9c1e006f37cf80130c9ae46e0b830834af906d4242443c59c8a1259798488c82eaafbb607d867fb540f54e48884b1a82a47b0381d84f81b5e104a60704f81b5d1a2fcf0998882b9dc6dfe0f440f8788fd4a18c8e2ac416a0e799840ba30c3a220e4bc04a18ea5e07006 0x82a29d00c0786aa81a0c3c2c5191c14fa6bd8c6151ed403f02d4b335bc2f50b57320338640e509d4235c894ab391724b0244c5f619fec96c898bce1220280eb092101061e1fa0782028044251c173e4243d51e55024a4f918a10a812b3802226478501947c69040504aa4822f038006f6e0a4f860a18ae74213e114c0780801d) (l 0xfa8480fd56301848089b8323816a398f4a6cb8bcb41658787812e14a85eb190901faac603090101a287c8700844c00868be4415367df33502e50014a806c027d024a4f816a8965e07b5261c2b50a942d5cc858a0a78beaf901003a85ca0029500cd5722e81f004ae80603c0a50a144351054121428a5f3010100528f8d2021a8 0x38214530022cda67c1054444151d5440483fd642850c3d06409614a9664c3864a19a8c2a04f80ea1aa8082456127ba0fd43551b83f1932944ac403dabae3e09151014f6447f9b3e82a6e0a4f816b21989e19286c1855aa098411345aa4e40f53062212c06b54fd5f794ad49f083b848b09a9b840f8067220a8dc170810796320 0x23592174703e060f1d221119474500c0c4a42551f54315f080aa2328e8a21031298c84aa3ea862be10154335eca90e20a8464829a64f1fa48819fe164a80be4fc2781c2f4800d28253abbe5f2154582a25238adf22e927603aa0fa840a3f2e245751090b0e2028f0a2aaa0ceb902947c2e810d44151ed572121e090a54095531 0x72b8ce3d284ca69824e4f064096a0d2816a2d2984065015c9e0c812d41b504a674a00008142153cbf4fcb245752e041a860a320a318940b50197c246a884a097a0645ab8de072f65a31e94265d282e13210acc42257e8212b263321190072ac0165443471c2833fc0b50f147d52114527005c315365c91524bc14723948f508c 0x132c3482ef1e574843284546200d504e3269281ca17a84ca8420cd7d203293ab0c233fc4a500870830094f9928e859224a830a0da896a519859e28135661499c03785141d0b0ec919d418506d67a4f066807a8ac20d057649a5074237808a62013220262a91e08f9650322d40e51094f246166201312d41a51111afe252898a0 0x889810944750886564721d487b83eac91095e242aaccee37f70527c0e51f943250cd42f5019c04d868a42284ca13288c830f367c9bf0c543b59b3b8293e2600e536821aba43250195b3741b4f7c8674c1c6a96437aa5923e0199aa0c78180bd6522228f2a493c38896365d2f9d30fd21419fe66a804030312986d06be2228f2a 0xa5cc8b2a31294646a860a0738c2be11a94f338c12f1900c7a0645aad6e072f6480568c7a50401603350795e2c9d3066a84800c0c4c43a1b83880803351703702154c8e648b844afd19233ab268db8faaaff8c80396330f235fc4255afd240d4a799c6032e90115070a06a8088c88cb9b03b40f02211c6488aae2f88ea3aa8189 0xc4f7c82379de8b6674213c02500544446bff2699780812d44c5069412710959a4f403d67809aa4f1ce002a0600411012d421506d7430c964466009a9c01b813a015402548ca3a134964de0259233a892ae2f898a0328743707101233a836a8106141b55382da8b437071010126a5c08352fbc6653c840a5c0103242c04841bc5) (l 0x7ef91ed42a102a06ab84275d480651a97c42d3144a0f3001709d6a28524985f27e3c47f00b1a2e1d3815148f2f918109488f942a1138c8450794a2325b3a702a291e21a0d9410140a12aa48a4d055e086a2128f0a3aac2833fe73301c02508c1252894a4508942255782028eca0805b54380d293aa320a301948d50354581e09 0x5883782ea8e00ac9408e84242c393c29d41751f171a1a4b081a291802e8474552ab5894ec90a95c6082f90729663bad3e5aad4c11bc0c502d5d2142b1400f16015c4490c46a2ad2f9e2540cff0f78262c788ea00fb18ac80ba815e2c0093c0a14d620de0baa3802b25023a071c9e67895033fc3dfa1885440887504c40f87d09 0x7c498c60494cf11c404195d40872c7055a97c42d3144a0f302b5419c0171c904a09397c4293c4498fe016148a5f230212911f0a94b0148a0801629c1d051cd84cbc055259412f2dd55e14ca2425a5c795021449520d56bf43505fe022b4631a936e39a9e671829f0a0cff25d418f40c23251483903b2fe06151090b0e4f02853 0x4a9460a280aa4b2825e5ba892a022b4617285ea30a8a44850f14145bc91aa15a8a4e1d2dc462538d067e0fb6223e0dab3ca006b2ea0bcd5e20dfa704941e2820095524566022f31c05814014a7d00803c5340922235a9de6e23caa0cefe14871491aa17a9b8108372b400895f4384040322918a391880aa53a852a15a8581291 0xd722df89d44ca1ef527c4b4c9225483f832ac8003bc89eb0904c2a4e6d224a90ea1da81ea22a870a17a92ea4df878ba911c028a0da91aa17a89292633c12954597c9f802ab1818a3806540452255a318d42c44887e50e949b798e98808bc35950e58e15e0060428c2a211c867d2152be613a702a184a0428c2a2428e4b0118a1 0x50f9404514b04305cc88ca0138175609aaaaceaf2d02621c159c7c43e4177d00368419b4b851c4f11543e543d09a84c45a280038a6ca8deb799ea88380858b81bc8a2be9a98a9f81ca242864bd40194aa13a379011b97542a7e183d39e06250914022c7842a0903d449543505fe022b4641ac0755111f238351136f09b323c68 0xc289b99c856a38a8e00b147342174791191f4246aa90fb91793e10771c024a8bccc0fb0cff193c4140e29a60a3c52b0e1828f441e20adfb2cb0f0f1c551143a2910a172878a21288aa882465c81552828287ca5c291aa462b8be1b280aa1ea8c4f31420d3d9253a94ca2229506d83178c6a3228e6a710f5435504943f5015447 0xb0997c06dc7884a2a2ce023945ad11f46dc1c5d601daec75245aa0cf15a41fcdd507143c5101061e1029b8b6228ac43e2104b0f14b3261c4551194745027cd30694a15a006eade6ae05335014f658212a54bcda5667a0908b340b850e9464f0fd51af13d4325d8944cc13907142b51d142c50ed473d61152e8f2227a864a318f) (l 0x812d22882efcc90b107f4882f2954a8c5ca2236844caa45abe05442b48324c3c700fc85883f870b36132f1c543c510948d5263cdd51516217367e82422b86e1e2225335941e4baacde0112162c4da01c5105038a5ff870a1e2a26a28038bf1408552a2d6f8d4270de3da22688e55c8487c500f141c5449265e1da9b2e2b29389 0x156bfa4b439c707a0527d62c06798b8ce48aca5e03c513d0645adc9c22e8995415ff00646382725a3c515265621f85883f906193908924cbd16442f8e6ace04750ed4736a0d50b431c4556ac98882b86eb970ee092a38a884a24aa1e8425d5826a2d0102f07556757fa087bc4c439ab3845105dff1488552a2d6f856a8056597 0xc619178132a30b85ce39a870a0ccf482f9240891ca71a8e02f003783cdcce4324e0bc078a27a0c8883a2ebf00641392d1f10fd064909955a7c381c81cd59c0e623af443b58bd265e282a8c9ef24bf6209a880a7ca10fc0653d88113346ff061e1eb5be04cc8911bc26c701c6a13813d09691841e28fc1c05e006f8704e056520 0x6442ce772950701fe8f0f1cd51841dadc6d231a95892a71aa3688e58c523489950e072073567023a876b18235bc565151773391c019e8876a1124809d585a32e092a38a9c6a47289813d64325dc3c53e90649886b79dc12545147235a2f04656c671a80ce7da02bf5a0a2919471a878a190ee1f88b8501bd0340779c82f01e2e 0xd1232fb922948e5249d1d45da47101be2301647b0aa07ca1d28a2846466afc19a9b46b459dc921b4d0a94d09851c4fdc8aca452800a01a9b0af92803d52e94965199c81523d403f025c425201405d9eee4bad464f7b64527245c126929aeb15030f2e5449538d54ac8e546d2348381c81cd59c08ea019a119246fe835d61da8e 0xe2565804a06076315030f14949052e943e5199c3328816a8e6a20aa0a8a478a2a1a2f07524b4a4844b3172b0d40068378a4a0d28e6232367c43548161c15103c9940a69ac034a2f25623e8cff05fd4a034a04ac6a8df50e97ee7c41115b47c014927c2a9616b7dac034a6a1922d3f71b20280152f3a108c56557fd1e4036c038 0x6f2844ae339b4bd19aca3d28a6ab5f8e62929b2e4907e012a502f22b2ee44350bff922f27c20eeafb98cb6405640679666b7950001083fe908e2a061ea9890a1b06651a1476528563303dc23fb84d2d68490da70409510d45350f91c2bf0c702258811ba0b7e36549e483c155168249331c6fe08a6a6aaa36e3ea89c968f033f 0xce5181ca150bd52194b852f948052815d31c9c06f1454be52e548052dd4b55a8834a5e2b2418cd4084a5f292aa07280ce112b8ced1918aa96493922a198461fab649b711540d522d43850e95154822a4f252146a28645545a2660a2a407c729c6fac05000379d08acbc9a49a8a194a949e4a428d450c8aa8b44cc59bc5151f8))
(n (l 0x880458a4949f06d732173ba02fe4b0af57111f467f836a2c25307d08e3d89800528a682ff9917108bd4ee4574a9f80fb527d4870302ba916bb9b085cb8810a836a232367c445285492f00d3e048a1984683780490511d44652054224ba900a4b2870b8a1ea3280953b45b0f812aec3bc0916f70b232004c8652f140310941c2 0x25a87c468a408458e9080b711617331254805205448520d499549168848d06c719a3197f64e722aa8446349168848d06cd18cbfce5c60acbb9e0a90e8b2217c8351fd43f5115453d1e4864a47a88ea412930a2e1804c4345155763b90b80da888a10a886843c9e0862a47283cac31612983e8471ec4c03b5d2246d00b56b0a3 0xab1016f87c468a40220beb8916d44a520d4c5723d484500de200b2ac405be1f08009459088791aa422ad5e25a90ca4e2864422984806a42a8e45d5fc92c1f8010d81f1480b294c02295268402163c4ea086500fee3991910fd401510d4495495075e25290aa4da8443301211482520d46246a8843d51123b440787ab5804c5fa 0x47a8baa210088ca4c28b5a23e09ce84278085ab52bc5f513948552195c5f309409da7c0ad56b7a0b465d48f12b1354885279452311c926322da1182d21ebe4e2905480529b0221422932991a100d63e4dcfb101314875275442298890ca42290aa4123d45e51880408d8b6ba123d528087523d7120028047e06c11149658802c 0x68e2037c4607cbe8402ec03c02d408575044ad604012d410b3d9c465131642482b906142b7070fc8007c07835693a078251274bc06170fd19cb20a2a01b009f15905fea4b888a432806e541780d5912a26288aa1f2c2100128c3164221e47a89ca2b20bfc8655abf0328129b27c19016888fd06c22543e08aba3197f200252d2 0xe8f615224a83af0494534f1991740f0fd888ea26a922a2f28c0a2564c289ea272912a4fa926a1126e7dc5f590b578bea26281db1c9c02311c8a4e4128c8412c4043ac05ad11f21d4855219490546dc24747990376af3804465048baae91394875367dc2d6bf23d463f4fc4455225482066c5e516d6f608cb8811d405ec07f02b 0x510552847f23a833246522a91126c315eca5dcbd82da353efa08c75045286c41508ea4176509b5640b335bc51513549c4942317ea327bc89512d4a054e1cfa6708a8187924c35149293e9f02c500de4341cfb041690f5e4001e024a50193e0fa44237a8b6a4e08c36001f8b487af5217724e08c360a414c06c1610fc10d51bf3 0x303fe33027c8b5b4c7271ed45c42703b5a08432eb804846a092474253800748532dcc17942f520d430503d48558cc0ff1094ae7a63a3914a090cc530942e124a1161aad75885a0fe6528d0ba103f61aa85c04865a998a61048a308805c7402b09019ca612a0deaef95c2254ca527549e5019c3308c295041416526d5a3251495) (l 0xc30c3c501568209c1084462070baa04af0dd47604ca114101c2142a50842a11a40a0062351416490a3e4b0290b5f9a4ab31a20d029869a8cc60ecac860e759ac608ec10d81c713c3651114025091412194a0b05c52095e2236ef418a022a53a86aba98bab811e40044415c12d7f3175fd31d1c3750f943850e9442510d6c2e3 0x1085500bd036d442002ab985092d139e94a1106960cf850a100442e63102750a02214404ea0b11bf0054885a197188818925212bc4058d8280d00beae37990b19813e6960bf8405cd72c280842154dd58e8f4153f8e04bbc92802f1cd623115c1247a95ca07f9a4d4de46b8b4b2e7c7e5107c4150ed43851814bff119404544a 0x8beb660d7560cd8508c065b8b6872a8c8e33da4113c4402aa05a2e86562205f51cd4c854b9223fb0099f4b5400707c104dcfae726a0a02904210aa96254fcd20b8a22cf0f1816132cfe72dc4f175050a4c027580042aebc4ad3f9f441fe00433791ae01d5065d12ca354cb04c46237954a3100f510145f50d964c49525cb0a02 0x52571da88d96d64e7900a20a80419f1406806250f9762050288022916b39980e015afda013ea04a94ea24a824226914317f8a43f54180428b8a8209c30c736a2360a034098204b64e7928b28a1894805101533411a013ca242804126906230a936b1d2d839429d014911725dcdb594108893d009e39a990b2720e5482d2f4202 0xbe222c2659f9a440098a683ccb5110492807e15a8be82a5260222d1822560201ea0929287f819818849f04f6102a58065c4252f9c4950256575b308af9596c89550880754515067f620500e8452abfe222fe45c090b39980ec9900a20aa0046dc2bfb9832a902bae1c6fb58a9f856b2a2b51452360bc84452496534421305432 0x357c1851d543e55eb0814526c41254a550a003287aa022916a1017311031076532d412510d45a196a2209255100002a59715a4113c2b596d4b490f7b8b4a90500e845286ca21287ca242892a53294ea1f2ec40a01d08a5717ca655ce02070a3aa8eca5d259445385016844acb086040221d94435447e534cd264a2cf4b81b2b8 0x2ac54c775059b503c5088c8a1f2aac0803bacc0807f059b503c5088c8a3129984d90eca3ba910a9aa185268956535812e1c2c5ee4d393b994ca41a9ece122857e20a894a5428a3e1fa874a02a902a4aa8f8b2fa32fcc3521c4552094023328caaaa0484b4b97fe3429065e430a110b9856b4702a55cdfe032f2ea4e3c14ded0 0x8062426a8c4b3421116675fc067f0794840eea442902a61928a212813e39f45433190a7f876e34c49879ccc86250b966553222cfc84110a10156012e398c8a03a894a10156110a9b20e14cc134e4908bb994ca1f299898d0eea442a3c480182cc4a6142101607ab4808452f95fac206d82cfd56118a04b878a1119162ff2c142) (l 0xb6e1cc32cb73ecb786433088b811d46551cc0c55c816a51a878ae238266063511547751e148951eb588a4b58a9f894a4d39297a2854a2080a1d2b88ff1d111d44a51a95394661384312894ac92103b2859e2228eea3ca910a252b24515065462404ba6e8325f0b67b71a6102a618047c55502425a5ca750576a47c2659f97cad 0x4fa23981aa19aeb014940d5051d82062948a833816a26a8a8a0e2859e572d24025cdaeeac9a526842a908a61964545a489da19562e10808548b5211409f4ed0cab1713a410a916ad829210aa04b908a5f7f440d52ad44d51216920f4a67a88ebd1887c1c5a48092a96132cfe6b44ef97ee4db9346088aa3026a465fcd29b7774 0xf180aa1587269978faa2028f4a837812a21a8bcf8822a0028c6952f8bdc602b000816a26a9081e547d510147a50b3c21522d48552114c32c813e26a81aa3caa4648a824f313543150354b0246163ee036d12c00140b5135770162836526dc600a6837cda867f08547a51f5448548c60000a5c0aa51417704d89b472580028c01 0x1500d40d59dd098a6606557101f2a2cdd04ef8cca242cec80025c1954cc4ea93c4e2b84ea1daee4277c3c58bdd3d487788ca252888a26a880a23a8f4a643e6606288ab3a219553c44d6950b248169ff970f8800a26a8866cfce6a724002ce2950f8b9260d7f9c124c179f18bfcf3195431500d66f405a898a647938bf1cdc867 0x802d4a4513543c580843a90cbb197494d3349928b3d2e074ae2fd2007176c167f3da26dc48508098a683d562159b1e7f37213be2d164221e4e29656af4789003352e93d216823a80021d4465b8bdb059fa101801d2874239400510944c51354aa52ad5532154b2163c5ef3ca0e9466510953953c2289270950122a79c5c19543 0x1355580558bc19d48552cb8bf4029fd2a021d5464a2a151c42512142028883a305c5fb58a9f88ebbb04359f9371e0e2940a26aa82b6428694243f2922a2a2a869424a0a1f7d506c89f5202eb16a024fd27c83a040361c54512145c148a4eb8044551514005dd830106f1911b3e31a54bc03502d4574a9f956a42a9645279f10b 0xeaa325150a8e20288432b1694337826a80ff1409412d497284fc475b60b57a23e21172c09423aef00811c097714094252702884a50a97fea4a109003603f9e20290ea432ec65d252332a1ee4dbd209306bf8cdec1419c4350254205211774290956115e28230cb2167d049a0502a9028e855560b277ca354a088a11550ad197 0xdae45be0ea944a6183ca4db95ea31223146540029c590ca01fa6e843b71b327162ff698010c9843353014c1533d455521d4d54967ef011d45025035137fec194d20dd833787ea291354aa52ad4a6554e4c1afe2a2fc7762b003546651354545071562dc652851d294a866f060b277c502506800128d40d502d44d5a115069261) (l 0x4f502543758bdce2c9d51956dc6986190ea692dd40229d6820c0852950ccae207a5a1d1fbff11214b0096aaa03852688164da9643d57122a814c0e5210950325d4002ab3c20dc242a98632a38b2195c6f14544e526fe865fc067f1ed47d51f952a50a8f0f67802a874b890f5555029ba50671555b00a2a272992ae12d14c2554 0x94895a3116ca073825e142902ab5fc24b5522168b5be3f35d01855eb810ff026504c015019d03a29093e59a898a27a9aea6328200bd68a2988664457820a255280bd417dd2c361e884923f240a82db2b55e207a89ca51a802bc181ca647b44f65c48aa05341bc53bd1c5f59bdc67008a5a3083324f0a18a75a08371bc7750e94 0x2556001c5fe33a180298ae953f41bcc32e540f571bc6650394a852bd6d2cb9f2254f2111c824dc0742454e22c01a16a40d146452b5427532546853f2a23fc56b0d7d8c02cad189ea342d45831b0254c852e1452297efc27fd1c0ceb50218806567841ba44f50e54630ed410108a562ce5c24844a553844afe40152c024a82031 0xf4b06a5b30d8f7989406a58bfd014a622a54115103c9a7c442e104549171b540570414495bab381c014f549253913ff48a66833a862a34a063e8a0658204901609550c54f30cb0d9405f1911b3e032a9a9c2fdc1482227c96008a920955040798580d94315a514b28f44efd1c99e51a8685451606fc27fc2bf11d40d54702f00 0x9550c54f30cb0d948254a0c1680b8d28d8fa5018ad145412a05450d895243721ad098bc105c00ea36a269f1e094706d4918d8a984a225414ba1a93850ff20956052c21146946c79c633a8d69524262aa285c00ea7009a7c46a4a82a58a82964a17073802c00cb1d154054aa353eb252884c5d4d3e5b31037a4d373f156afb803 0x512549d73ab30e2f755153cb6a6401b14a317f9c00054685dcc465a752a684751eb0ad42c5a71221e2908451b949c51254eacc35aff542a7f071fe052a810c904222928052653686c54d21b9532b681abf0706b4b0294190a18a8200cb4905ca80be3988ca35a9441d54835275411570820aaa0830a50a0340017d00813f4920 0xa80449511d4b1522148e50d1419d94452212354122a2844845dd117faa6b7c0d6a0da89ea1628de9586e8277c0351a14475a85031ea1641aee45abc9656681da8ce8607e41b581027aa0cf5026c5c9f5380aaa5516f8a7d4a6aaadf1f93800da89ea0c2f08180970055717c685da84a04d5e1030005511d45152294bff0ad42c 0x854fdfc11ea1a296aa4cb894a257868a65a846a6f2621aa85ca65a8600d14235379310d54165449f52880d6cc0740c2f531fcbac977041479521d49751bd56bf2bd4b9511d4d25ff93436b2f94bd500c5fe5da91ca1112d4a851554322918965320b2c2232d64c200a93400027a89cbe918003a8e0a9124144852c14cc45ee16) (l 0x5e11a8a8a46a8f0a4cfa063002f5259408504894a6e05a12ab0104f511142c1c4331410114a47a86aa59297ca5ea804bf73704a288432b16887fbe83316c224282022548a523d43552c944a4930be4fc7a003285856149b4bf81881803450d54235b48eeb6112155ac35f267d030d542e508d4123ba890a372d24505560032ea 0xe400156996f3996a342aaca42759108378faa06a8eca2c28a2a27a89caa43884a05a9b4b82212f798c507358bfdc6f2b97973185ff512175cbe53714b55169402210c826d30484c08825eac02192c88cc04253804d3a26f39221c0cec1c5449523d7d3189cb950d147151394495f888ca4614e02010922a1aa97aa011494cc02 0x5afeda13def40c2516d498f2e5400fa60b118e2ff151455522d4b151794bd50d943239521c4853814828629802094355088266fac001752569fcfd784c2880e0a3105c52ed434504936aabad78382261440cb52d639b866a011d549a52e92f85593c878891c082729c2a3fac600f12a002386e2aaca4db511147f5a912f85592 0xa840330c55cc0e0b866403a03100a44bb832fb608a71394195149459508b981394595048e4a290ca1e2a19862a0cfc801c519c16d411f27552c4a9f8f0a0dec2b52216cac9ef713cf4532819862a0990002a339532155c5953a1c3072508862a5f2b98110a203f505fc160a6a2904e50ad48851e14ce0e28f45a95236e4eabc4 0x25ab1556a540cff4d3122caa35e743881ac00d06f1c94755c4a7481001f8bca5ea820a011890f386ca1904c197569062b0307254b04c00d5a39b9ed0357c522f5d54953f418672d00ace3aa8a4a43a940aaca5613982414be51c50b2a198a0aa942b38eaa0ca840165453550d484792866820ce30407424f905d50aa747aa9e0 0xa8aca2e2823fc92067204b0082abcb8e00e953fbeb418672d00ace7aa9ecb1d14476314e0105a611c097715158ac2af2e978c5c601822eaea12bc4850496036e3e420e8853159506f571318a7189fe4263eaf401212bee3ab971400c734ada2b54f751c9026ad4a57a91e19986a70a918a2fa97ca1ba88402493d96b80667407 0x8a44239000d1e6aa4a181314a794c3980f0aa19a59ecb59a420100000741811eca062c106002d2ab8996f57d00c8ac0003ad6a2e905a50fdd441bc0c94a05e584f7974a3da8baae18c5c5f8e04bb8a8ac56157f28328062a58ac9324e9700c54b1ca206194e4129ab3e2d28f0aa22b15582447c3254004b299cb402b38f6a2e 0xbcd02851e552e2c28980e0959427ab30a3149d6c80f517547e5289432592ffc62530543a5188111c804c236a0395982c0894054bc307547439212891083785ca45a836e512828a2b2b15855e3aa91ca30a872a3ea8445f53014c15048c43224a804e80e8b5aa1bd022a13ad68a9c075852a3cab046052fd42d52294385048c40) (l 0x86e4028beb5ca323d6244df8faa4ea800f5c21796b7467f80675619868a4828450200a1d9113e32a9e4805708aca2ea8b0a31a8c8a01250162807c201655611e45851e145851e94165e703aa17d404a3014a930e683d28b0a01e1851a9280b140330a06e6900bc122ca8a44b508986a310323fa8843b52096ca30a8c6a6129ca 0x46e50983b3ac082e812a10a36a980095483521147f548fe812941451b146e51b54c55c884ca5fa84ea793897aa3328b84b84c06e5c10a752097661b1f5ea3314235199583585578a8c104b5da59fd4f54705452601d38214ea4d65d2d7480ff14d49b718145c509546153c97fe402804555a4c13401cd13a0262d2c1c20977a3 0xa0cafd197e15af2c27bcac557fd000ade110a94635309482554a0ceb56a57976a452992a1ba8d6a1aaa45324df872a4aa88472003f402ea31a90ca8704d53e951552195dc0c6ab2218940e7bf858168301e1ca9d8a392996a5f2ef470dcaacab51915423144a988915f2131422c6f53f843290ea5daac6949f5ab52bc88540a4 0x448420a040788cca1428744cf9613de562abfe2e021548ec34dcf95859903471905084030a91c102b1b15a113ce190ad596f149f8e780d1c359d5849085828202580e810aacc81a0028f22ca82053c0615238205636239b60301596f1dd27486653c80d16547e2180bc88453c0616081580c8b8181762ae7d8091048cb850ad9 0xc54881de012e95121fc088ee08c2c8afe310139568301e1d29daa39ad40b180183ca9948a0de562955ef470df9613de0e6cbf5088462986a38a974a2729fc1c142209a816316a4272d94830f2292a408142f51c541e50c15b771c94ed500c53b256c8b2171cb1d58c9b0757d296968562a6e7d6944578cca3928a4fc0343556c 0xb48c007caa9067c2ad04728328b020680c2c102b0332a884b80005a5659c3e51fd464521d4685195552e3793588aa33027dbe10ea2fa9801914f2d1ac4af115d3442ca95825d41a5dccc7517d452055d98ade030ba50665510970000b4acb392ea000e21f6aa90b1c64521d4685195444550b8de3128bca3214e596819735549 0xfaa280f566228ad081d141f5319475509947151b9473526fd2a1640954f0528acce29aa56283a8e6a86a8ec099130417e80198c6422ae51859c947f1d10e06a2265217a45beeb1160b0b3509ea4dac4ce802b2876a6028e8a7728660f2a65628d28264828bea3fac0c4b0821c00ace0d108034a30adccc751482fa84ca2f2a 0x9a4a34a860ad91e90aea22235fc581fc73969a417e485f027d6d242c287ea622da2830f1c147850ccf255cb443e51bd452504c4c0fd5a09634a4f83c5b039a8deb67a0d3c5750f9475514947948b297cad56c164ad2e29ac5723a28a2a3ca161515500a1ca553a00e6a4fa527c9953c14332155821878dca09100318f08515a1) (l 0xfa866a238209b9f2b0212daa86e5b684f79b5a06a7aaa0ca8128a40597965960e396aa232938ab5f8c8a9ea43bc66508d7cc0aca5221e544253d5425542d440066a47918a36ab064528d8ad174a42a4ba98004d930c548238a880a5c11c560858f7c07a42c2da882af0103628e0a38a8d4a31a9a66328eca79a81ce2ca8663ca 0x438443e58bdc6e532549253f80f079527d4322110d474534542c5bc8d9599c62c52199ecb6b219fc030f9506f179423a219fe2bac4831547a51ed4f6500ce3cc06c5419d4a1a4b8566038e8a1565fa980a472904d2d9717c4252795d28178ad6b02c064e01062c61ff80aa006c07f3c1a20872011be3e822c80328232b7cb784 0xcd5b2293a40a3a2a86418b8a132826020be83a5a304c39a54422145a1748208401a042a9639440c329c8104380159c2af11d4332816d844f7b6419f2d1653fd807f8a434548b51a546b53c8cea38a8e8a192842a5606551896de5ae94e6e4277ca0594cbd53714521a2a45a8d2a35a9e46751c54a951d14325323cde56c81dea 0x94a418b3a828157a100804202f52754b655290a00213900687e39e38679076444f840a796d64e7e3593de6839811aae378ee87334b1a56863401400427200d0f20ec889f3f10c05e44229e63593de6839811ab39288560dacbf70cc6c50c54325067e98218a9d013523ed945cfe25999e202996a6528cde45a868a69287cbf90 0x55224db98aba9d3004ba6027e2df44f79beb8161601a2d6815770dd2e11bd46451752ae898400d7859aec07f3f22ee209d104e84428048b560c6d510033284ca8db91aa39a8e2a3a2806a8ba84ca3d288043951654514b6523d48d50cc7b51e14795a384c3681abe5b2944b795baadc4681c6f681917440fc73c068e1db6ada4 0x984a61a8fea7cabc55f70ccd8531544000612f9179423a219fe2cac480e954a120a3929947c52414ce5261cc751f54f8535d56c4305b95c09627e28462adc8734b6a5b1058007cf2700008d8a19284ea2f242718ad867f940a41914a337f3823543453354d451d96420e48a57b87878deac3c1033f84ea342920b711114a051a 0x542c5fe49b914a47e4c13c9298c880b71a129d6244df960b7124e875619875884c7510009824231984c083a0b138857035801806e19119430529d7062cde411dd433c90375b8508aa50a844cf50a55328338fab4d3fa104a7508852af1105c91538be8867fa34a2d2c484a86428f087e57cca7514d4a0deb8566038f4a3ea855 0x894a92af005b12545bd1e1fc508239a5b035286aa1ca1c9140895537144a51f944292a998a2007201d0662affd3811546854e951272253fc85bd023f72a21bfc6265e5915b54e0394342a4aa8107240eeda20cf875998a2000304c733126dc52832ec493545947d51f978840845949254e80992ab41149cd35131472d1419c62) (l 0xa906a33a8f2aa024aa2982be42a9b8b39365ca651a562e7e89500962bdea12a54615548b52a6819ac5df74224bc84506b54fc532154dc59cabee802dceae65c738a0585b51e4208c88d9f535385e19aa4c969445792c0c543650dd48643a2e315b0cff00cdc51294a8519bf9c12aa3f2937e66a875ca682b4b8bc9095b0cff10 0xc0c3c2c03470d5e49638e40cbeb410e005670abf90718575095e492f382a9495536d47350c546753a04928e8a440cfe3aae10dbf8eaa5923030a844a814d0315349704a540ef37d55cf448b4180f0cc4d54014d25688cce332952a710781b28c5862b4d0e254aa261aa9b426d6ea41126e7c2213ea6b2908a0f0615ba520fe33 0xa51f95121828f48aaddc252b3103bcd294acc6520779beaae7ca4f57135441529947e54cd5264aa00a31b87ea1a0de432964665648cca08724d4f2d1ac4af6f9cf01a3863ba7001578a44003f292ab762323cda554872a3928e2a8b2875980a53ad0419f1d9452262950bc42eb467fd85ca662d119bf061e1e4e2c08e48742fe 0x54fc03613d9d71401b8f581cae1fae082ff2094835400e9828532dde89efe90027914799196457772bb52d5e63283fb40dd934a1534442e98097510d6c217b9c2a3da81ca212864122938faaf9447cd8510a58a63214fc4e1ff24b9284532310a6653a826090884611008675107b64ff82693d70021a7985323f2aa46651d952 0x7840d241550358b7fca13fe1c2f4c7c91111bc405c5c3f350b92b8a46fd02e310f9ac19fc6341d470517542c3e7f114b8ce106c02c522eb9cae29dc4ed731bef14013c5ff792fdd70417fae2803736946209088e49b700c420900c320118906f044ff8f8a3f286ab612fdec2311d14a55208f8a313e113fe4fab8de3ba8ecaf9 0xd735715c5c3450e547851ed4b215c92f5c4e1ff768787925c9408b70a7914087791a8c0c907ac5c415f4cc88156a098dca0114a91e59249047b52295422572a546e527fef4511e98542f946f5c92590712f8b0875e0da92b968ed012fbcd5c56377a98a3c6265eca2f2409be08b7ec37b907f8a4e1f3514405c5c3f4503c2fc4 0x304d52ba2227fa4009e4565a29a8a3da4c0015180913d4845b4aa7e7029fce4ad3e411ca4492690ca90e3e28c5122140945ea7a90912228b9ae0ae2ed615215aa7128c4aa3002613ca043229a4c634cb3849b11153029c89ff40884e28f238e2592516704a64a7108940a5108940a4910820f990c844e650480486522901611e 0x24804b3d20a24569935d4022bf82fe027854ee23a605090402493a408545870495097781b2884047a1196bc6470d3a62e4ba291b8266d04e5528d6064539151271189d2a51301ce171c864027429654174e5cc29114dec8023da0797aa82831aaea89ef519d2004f4184402e1c0a7f392b4fb67c9511c92411c9a432e1f904b2))
(n (l 0x5b284403d32fa57ca6f5e0a4b4be120019977e2c6ec15d1113e0957dd4229f85028138ade3da5d513df7ba1513077e2bffa9194420148d5aa426da6461734860ea11c9c3e4108824927 0 0 0 0 0 0 0) z z z z z z z)
z
z
z
z
z)
open T8 in private def allData : T8 := n ad0 z z z z z z z
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c0_ok : checkRange allData 39 0 (BR.at allData 0 0) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c1_ok : checkRange allData 26 39 (BR.at allData 11 317) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c2_ok : checkRange allData 64 65 (BR.at allData 24 338) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c3_ok : checkRange allData 64 129 (BR.at allData 26 57) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c4_ok : checkRange allData 64 193 (BR.at allData 26 799) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c5_ok : checkRange allData 19 257 (BR.at allData 27 547) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c6_ok : checkRange allData 18 276 (BR.at allData 39 669) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c7_ok : checkRange allData 11 294 (BR.at allData 53 974) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c8_ok : checkRange allData 13 305 (BR.at allData 67 577) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c9_ok : checkRange allData 8 318 (BR.at allData 80 931) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c10_ok : checkRange allData 22 326 (BR.at allData 95 249) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c11_ok : checkRange allData 19 348 (BR.at allData 106 617) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c12_ok : checkRange allData 23 367 (BR.at allData 118 988) = true := by decide +kernel

private theorem core_false {g : Table} (hp : Packet g) (hm : NoMono5 g)
    (hm6 : NoMono6 g) (hj44 : NoJoined44 g) (hj53 : NoJoined53 g)
    (ha : Anchors g) : False := by
  have step := fun k ci wi bit h ok => checkRange_sound hp hm hm6 hj44 hj53 ha allData k ci (BR.at allData wi bit) h ok
  have h : ∀ j < 0, Holds (val g) (unpackClause (multiLits.get 9 j)) := fun _ hj => by omega
  have h := step 39 0 0 0 h c0_ok
  have h := step 26 39 11 317 h c1_ok
  have h := step 64 65 24 338 h c2_ok
  have h := step 64 129 26 57 h c3_ok
  have h := step 64 193 26 799 h c4_ok
  have h := step 19 257 27 547 h c5_ok
  have h := step 18 276 39 669 h c6_ok
  have h := step 11 294 53 974 h c7_ok
  have h := step 13 305 67 577 h c8_ok
  have h := step 8 318 80 931 h c9_ok
  have h := step 22 326 95 249 h c10_ok
  have h := step 19 348 106 617 h c11_ok
  have h := step 23 367 118 988 h c12_ok
  have hlast := h 389 (by omega)
  have hzero : multiLits.get 9 389 = 0 := by decide +kernel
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

end OMA.E107H1R1H2R1H4R1H3R1H3

open OMA.E107H1R1H2R1H4R1H3R1H3 in
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1.H3 := by
  classical
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1.H3]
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

