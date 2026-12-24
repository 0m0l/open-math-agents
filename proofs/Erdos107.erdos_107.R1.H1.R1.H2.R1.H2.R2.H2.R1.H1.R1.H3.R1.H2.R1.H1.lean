import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H1_R1_H3_R1_H2_R1
import Mathlib.Data.Finset.Card
import Mathlib.Order.Fin.Basic

/-!
Bitset-based SubRup and mono5 proof certificate for Erdős Problem 107
step h1h3_r1h2_r1h1.
-/

namespace OMA.E107H1R1H3R1H2R1H1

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
  g 6 7 8 = false ∧ g 7 8 9 = false ∧ g 5 6 7 = true ∧ g 8 9 10 = true ∧ g 3 4 5 = false ∧ g 10 11 12 = true ∧ g 9 10 11 = false ∧ g 7 8 10 = true ∧ g 4 5 6 = false ∧ g 2 3 4 = false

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
(n (l 0x8ad8d154c5b7a52d66282346de009a7bd5b697a52d65e8269bef0499e255b698a8a595e026bcde63a6f365e68bc6366eb28e9bcd8a58d1c1269ef09a6f782357898a591e0269bce56da5e229634508d162616234508d1e26296378004915a29634881884d6276345 0x4d159172534571ae2a8e9acd08d66fa1962589799ef25e6bcd8ae59e01269be049a77a19627852d61e905123409af7bd0712345316e295d69ac009a77a5f69be9799e355c6b780049bbc29bcde979a6f11926784ad60e8269cef464d5e25e69bd08d15e54b5978 0x579a6ad5e69bc099ef3a5e678c08d62ae5e679b8188d154c587a08d62f95d79ac08d16ae5d678909b37bd8e9dbc82584962b63494b5e0f21923780099e252b693a4ada4d2061345049af391924789759e2dafbecd4b160e82345be63e7ab18e9daca3e7378269def 0x979a2ac34578986e496026789d935a2f25e679d8a18d158f9cde0049afc0126bd63a72b42359bc63a72f507134504af3795e6b8d049afbe2b634a4f5e1315c9b8a08d15ec0126be08d162c2679de1a6f3798e9bad82484da5c6789a7aeb34126bde8a58d61061245 0x9799e262ed6bc63ef7398f9dce0049a7d0926789719e6e8f9bce009af7917364586c8de60b21368b2d9e00126899b662b001269b579ae300269bf575a5e12b673a4f521f20962584a95cd14d587c4ad60d25e678b9799f34069bce4f5e2b14c5b78571a5e12c6b48 0x4b7bd4c9b7a5356e280269bc8ae4d14029bde4f5e5298e9bac53a6e361b926882e44992b684a4a9a0d15e69ad0495e254d597c9359e25193478979a2f41269df8b99234169bcd535e2b22b934a579a62e5d68ac5726dea9febcd009a6f82358ce63e7af14d79ac 0x579a6365f679e005a77a2b935a4a9a4d15d697c099e3782358de9b65eb0029bcd8248da12b573a4ad5cd13b574a099e7bd3c694a08d62f54d9b7c975a2ac269cde52da5ea6febcd63e7b3419bcde0049a782678be099e2795d69bc975a2f0069defa3e6f7829bdef 0x464d51d8ebcad97d9e242679bc8b2cd292a673400af3793c6b58009a77c069bde86d89e423459b009afbd4d5b7a579a6f409bcde9ba63366e98bd5f62eb0129bde5ff7ab15e697d4b55cf22b649a049a6ac2349be979a3362b93488ad8d2219235841c944d4e79bc) (l 0x9799e722e648c935a2b22b648a08d1bbc2679bf531ae295c6b7a08d1afa5d67ac049a73d8fbcde46490de2d649b009b7bc016def42448dc126def8748e6c269bdf6bef7380bcdefabef37809bdef1a6f3bc1269bc8b1926c026cef579b23509231797da739093417 0x8aa4d152d693c575a5e92d5a3c86e49695e6b8a571a62a2e649d4f525f15d6b7c08d1a6d8fbecd63f7ab15e697853562b25d67ab005a7bc2345cd539e2ad3b587a4ed612a6e98bc004a7bd4e78bc97d9e392c573a82589214d79bc571a5e94d5b8c08da6f86789ce 0x575adea2c639b4f66de8026cde424985d4d9b7a979a2b423459c57a72365c678b099e27026789f4ad9cd26e97bd97da33a19236841cd8522cb35804a6f393b695a4e9e1166d98bc4b1e4e82359de82e49a22b935857a6e315e698c4a960d25f68be9ba6f362a6345 0x49b3bc0126bc4f5ad60016cef09a6f360c612501b37bd2d5c481a737bc269bcf1a6f7bc01258908d16755e9d8c4244d1c0269bd049a6fc1269bd82d84952d6c489bef37a0cb1264a9a0dd2d583a0049a766f9bde0a6f3be5f6bce579b2f54e9c8d8b18d254d5b78 0x4eda12a5f6bcd4ad20e97d9bac57dbaf62d648b0049b795f6ebc099e33a2b6347939a3362e648b979a7355c9b789759e301258ce979a2b023469e575a6313b694a4ad64e80259de4ed21ea6fe9bc4ada5215f6e8b19e77bc2678cd099e6f42678bd0049a720c2136 0x575ade01269ce04962ad2d583c579ae764c678908d1b3a5f69ae63efab15e698a5766de0679bce424d1e023458d05a6f794e79ab52d62294d5978535e6ae4d67ab63f7af14e89ab08d233a6e97bc579a5ed7fbeac04a6f352b694a19e27792b587a9799eac2369ef 0x5766dea6e98ad4eda5602678bc4eda114268bde4f1a56d5e79bd8ae59e95c697b8ae4d1d8f9bce009a6adaebccd41848d62d934c004a7793a68458ae4de22db6784ede1162b66784b164e816bcde08d66ad4c6b7a579a6b12c6b3a5fa2f352a68470066f795d6bac 0xa7ef3782bcdef4f26d202349bd4b16d2006bdef005a7340169bf009af352c6a489baeb365f68ab9bf6f380126df1af37bc19bdef4b5ad1c9bcdef8708e6c012cdf4f66d2a2dc34a4ede1294e89bd97dab3a2c635b575b2292b59345366de02358bc08d26f14c697a) (l 0x97d9e740269cf9759ef029cdef4b56d214d59bc63af6b12c7b3a87589ed4d59ab4f26dea2d639b579b6f22d634953a76321d629b4b26ce95e6d8c4ada11d2b68344b16ce92d684b9be637a6d97bc004af353c6b4a8bb4dae9fbade05af7bd3c584a4f26d2a2cb345 0x8d15b823456d08d15b023456b08d15a4123456008d1583456894f5a56d5d79ab575e6f002bdef8724960019cef53571e22c6345575b22d3d6c5800b37be2c659b46495e00126cf08da6f12d9b3a8718a6d2c684b42498dd3b794a539e6f52c594b4b5e0e92b5938 0x4e9a5153b694509a6b350736454e99d14267abe93962ae2e63454ed9d155e79bc08d16ba4d67ac8b591e15f6e8a57dba300169be9bfa7362e649b935a2ad5d9b8c53165e03459be099e6f869bcdf4eda5e80369de53566b25b6789099e26c23456a08d9e2423456f 0x4b16520069cde5766df26e98ac4a960de2e659d5356df0019bce4b1a11d5e6bac4b1a0e94d6b7a8ae4d18129acd53a6e294e9b8c53a6a314d697c4f161e8678cde4eda5202369de08d23354e89bc53a25ea4e67bc57626f15d78bc4a9a4de19637853626b15e79ab 0x9bb26f54d9bac4ada4d4235bde535a5e14e8bad08d15e91b384582484e13b894508e2f78029cef8b24d6d5e9a8d09a6bbd5d78ac004de253d5a4ca3a6af4268ace08de27023789d579a734012bde9ba5eb00269ce63e7af52b594a01a6b38169acd4a964d25d69ac 0x97db37a5f6bde97da77a5f69bd97da6f25f68de97d9e725f679b975a6f25d679b6bef3798f9bde575b1e15d6b8c575ae295d69ab575a62d5d697b571a62c2359bd08d16f42345bc0049aac012cef8708ded3d7b4a8bb26f4267bde4ed9d2a2b65788a98d1c345bde 0x4a6f61cb258006f3be0b126953571ea1cb26906f37bd5e6bcd832c9a42369bf08d63362d648c4b5e4e806bcde005af7a5d679c57dae6e5f678b5396a355f6bae97da2f53d697a4b1ad292c6b475fa2eb69fdbce9be5f797f8bde57da62e8f9ade4b5ad294d5bac 0x4b1a4e812bdef4b5a9226fbade52da6292d694b4a9a5152d594b4ad652107253415e77be2d69bc9bb66f15e6dac8ad8d695e6d9c04966f41258bd08d1a757e8dbc876496c019def5faf6b29fdbde08d66fd4c9b78006f7be1db25882c45a41269cd86d89a62ed58c) (l 0x2737be6f9cde53572295d6c9b464d9e22dc69b8b19a6e5e67ad4b564e81259bc00496f26fcbde4b5ad222c648b57db26c0136bc464d9155d6b9a575b1e94e78bd01a73bd2c694b87189ed2d7b3a9799ef55e6c7887189e52b793a05b37bd5d6c7b049af362cb347 0x8b259e0029def8b64d6c267abd099e77c268bcd8748dee2ed9bc4f1ed213c7948099e7353c784a08d2b34267bcd5fa32f61c825b4b56ce8018cef08d1a257ebcad87249a12b683aa7f2f78019cde877096001cdef04963340169df5fe33792d6c4757da6320c9126 0x4f5b1e21c237904b37be2dc678099e73e2c6678 0 0 0 0 0) z z z z)
z
z
z
z
z
z
z)

open T8 in
private def pktPacked : T8 := (n (l 0x69be48ab69ab457c45ac378b358978bc269c78ad69bc7abc129b458d8ace89bd8bdeabcd578b479b59bd69bf7acd012369de9bce268959bc9cef01698bcd478b378a348a6bcdbcef489b78ac23479def678b59be458bbcde126989bc357a69ef34578bce2679bdef69bd457a58ab9bef578a347a269b4789cdef478a458a5789 0x8bef9abc48bc89ef68bc58ae58be0356abcf29bc2bcd9bcd569d5bcd389a045789ce58cd58bd379a134778cd457829ab8ade135712560256789b246b9aef9abe78ab57ac589b257a35ac68ef68be8def2469236926bc589a8acd268b45bd13679bde26ab8abe8cde247a269e45bc378c57ab26780269034712456bef458c78bd 0x68ab568b01681268016c126c245801376cde137889be459b125b69ad9abd269d358a359a489a8abd8abf69df45ad678d89de56bd345b179a579a23584abd3578345c1457178a25892457357c347c134589cd78ae5abc34ac8cef 0 0 0 0 0) z z z z z z z)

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

private def initPktList : List Nat := [0x2345, 0x2456, 0x3456, 0x6789, 0x789a, 0x2346]

private def buildInit (s : Clause) : List Nat → Option Clause
  | [] => some s
  | q :: qs => bindOpt (applyPktQuad s q) fun s' => buildInit s' qs

private def rawInit : Option Clause :=
  bindOpt (addLit (0, 0) (tri 6 7 8) false) fun s =>
  bindOpt (addLit s (tri 7 8 9) false) fun s =>
  bindOpt (addLit s (tri 5 6 7) true) fun s =>
  bindOpt (addLit s (tri 8 9 10) true) fun s =>
  bindOpt (addLit s (tri 3 4 5) false) fun s =>
  bindOpt (addLit s (tri 10 11 12) true) fun s =>
  bindOpt (addLit s (tri 9 10 11) false) fun s =>
  bindOpt (addLit s (tri 7 8 10) true) fun s =>
  bindOpt (addLit s (tri 4 5 6) false) fun s =>
  bindOpt (addLit s (tri 2 3 4) false) fun s =>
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
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 9 10 11 (by decide) (by decide)).trans ha.2.2.2.2.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 7 8 10 (by decide) (by decide)).trans ha.2.2.2.2.2.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 4 5 6 (by decide) (by decide)).trans ha.2.2.2.2.2.2.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 2 3 4 (by decide) (by decide)).trans ha.2.2.2.2.2.2.2.2.2)) fun s hs => ?_
    exact buildInit_sound hp hm initPktList s hs
  unfold initState
  cases h : rawInit with
  | none => rw [h] at hraw; exact hraw.elim
  | some s' => rw [h] at hraw; exact hraw

open T8 in private def ml0 : T8 := (n
(n (l 0x9b 0x7 0x9 0xd3 0x175 0x1e3 0x267 0x303) (l 0x3b9 0x6d 0x1b2 0x1a5 0xc40b028126 0x2304588a4b64cf0cc 0x11816c8cd340639acc2a 0x11822e4585b2334d018e) (l 0x4608b9162220cd340c75190a7 0x117a2e4588a511453a00 0xd6d1d065 0x23035b5aa29d1d201 0x1180d0ad319a078cf135 0x2303758b91616c8a6 0x66084264680c9238 0x8b914d1c0cc31a00c41992) (l 0x4608b914e220a7470b4c6608433e160b4003 0x35b34207c2d0cd 0x22f35b8b114c75ad21ba8c8990cc 0x1ba9a23628ed6c135 0x6ea29c75ad233cb60990cc 0x333 0x45e8b9181a2c58 0x6eb1656c065) (l 0x4100f86b 0x3758b315dacad8 0x8b9165acc45464dd51c453 0xd651c0a6 0x11822e4598888e2298a7324b4d9782f 0x16ca3b320414189af 0x22e2d9476b5cd032e52464082924 0x1c1b758b91654b3875b28e568ad759675919012) (l 0x22e18e0c0230da905 0xb5c098601903289208b 0x1170c72d759204d9028419832065124 0xdd62e3875b28ecc71325a2b5d648136410ac661a1 0x45c8b2e1c992d105e330d0125 0x70eb65198a6 0x4608bd1722cc57 0x2303758b9164c7013) (l 0x1bac5c31c048da8cc 0x2303758b3158c701270e6d4668a7 0x2303758b91662b18e 0x8e0c9b59 0x1231a8951916e 0x11700918d71e80512ad9 0x1bac5c8b263dc7b59 0x8b8d7169224) (l 0x1ba9b171e4d4d123b 0x23045e8b8d14da812 0x11822f45c8b20bd12935 0x8bc0bc990cc8a6b48fda00 0xdd5c799318c804b40a5 0x2300a757e29463193 0x11822f45c 0x22f45d14e0bcfe96f))
(n (l 0x4608bc29417993 0x23005a524b24129b18526599700f 0x23045e14a0bd6996f 0x71a169c499219816164802 0x8c0e34c9386 0x8c11785282f 0x22e80519acbc461a0 0x8bd174028cd5a4e3cfea00) (l 0x6ea29cc9201 0x45d11c0b80292719a7f1b9b8f 0x11822f0a5 0xa214ee3d1dad9 0x148288768605aeb2565a1c18632864284 0x11822f0cc 0x23045e24429c302d7 0x1ba9b519ae3d11927) (l 0x6ea0cc5308d71e66402993 0x375886299c7992 0x23045e 0x8c001466ad7 0x1180028cd 0x1c7805198e34af924 0x23038c 0x230005) (l 0x308cc 0x46020aaa4668a704614459b74 0x118093012 0xd00f 0x750a5 0x998a4 0x6f0a7 0x760a7) (l 0xd818f 0x112201 0x1c4387 0x29002 0x7e002 0x91052 0x1ad0ea 0x15f1a0) (l 0x16a20e 0x1ba234 0x1c62b8 0x1ba23a 0x1c62be 0x7803 0xbc01895 0xbc01915) (l 0x7688f 0xd890f 0x119969 0x15b969 0x5285b 0x53863 0x9a88d 0x314cfabf) (l 0x53865 0x440d002 0xb811802 0x19412832 0x384f8ba 0x3301709f 0x784f8c4 0x318cf133))
(n (l 0x29cd0193 0x49cda9a0 0x9a9a0 0x29d07201 0x60507237 0x838c7a39 0x29d00a34 0x49d11a34) (l 0x4d512a34 0xa48c0abb 0xa48c7abd 0xa49699fd 0x6c5492c1 0xa496ca33 0x29d5c285 0xaa49aab8) (l 0xb4cfeab8 0x29d42ace 0xaf912ad7 0x895ad373 0xaa5c5b5a 0xe3dad2d3 0x117db7c10 0x104230b87) (l 0x1185c5c2a 0x882a 0x141601f 0x882c 0x982e 0x638cc 0x16c660dd 0x3ac428cc) (l 0x14c660a3 0x29466059 0xb496e 0x5b899883 0xb4998 0x1098a7 0x29cc9a39 0x37d1d9a3) (l 0x14b8a7 0x29cc9abd 0x29d69a01 0x37d5f9a3 0x160935 0x4d512ad7 0x63d6ca39 0xb651d99f) (l 0x63dbaa39 0xe355f99f 0x1f48a7 0x37e089a3 0x37e13a11 0x1185c3a81 0x10ad1d99f 0x110d5f99f) (l 0x117db8a0d 0x1185c4a91 0x117dbaa33 0x1185c6ab7 0x1185c7acd 0x19119a894b405a03f185c5003524e34ca2d7 0x29d1923819a6821f96803f18569803 0x14edd62fb5b))
(n (l 0x117dad20001c2ec99c125aee354216e 0x29dbac5f198b591a2d2 0x29dbac5f 0x648c28e8172bf1ba875bd804 0xa76ea8e8cc96f05cafc1635a 0x53c5e4740495fb88020d6da281e 0xa78bc334d001e 0x29dba8cd) (l 0xa76eae314985a 0x3b56c8cc476008c71ad 0x53b75 0x538a4 0xa771a31842012 0x53b8d19867c1582d54ea7c5a925 0x539a1 0xa7) (l 0x127 0x135 0x64 0xcc 0xdf 0x6a 0xa5 0x94) (l 0x2d 0x2f 0x213 0x3e9 0x13 0x460 0x2d9 0x38e) (l 0x2d5 0x210 0x8f 0x2cf 0x387 0x284 0x32 0x2c6) (l 0x1bd 0x51 0 0 0 0 0 0) z z)
z
z
z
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
(n (l 0x29380472560201a0630c50f80001098c00c0041190d4168c41c2d530380c0a80061a0a23914bcaa37580cc580b31403c8b022a500193120403d8a101e280100673100100180930e124cf7c30c30c6f218f18083d01513e1500e87900002094cd30e051188a40222600044421a1888484142020fd07c83d41e20ed07483941c2 0x21388e7a9011d1a4cf735003063130040040202cbc802506431c03012196290048460fe63c009180a3650060b20d8050a30cffc707e1441a465f0291700e006c913e12452713c984641f4228c80b06341703518e0181702d002078021c8801472b2b9c190c0489f0a830c2a8499a400858309a482495080713e006a118c31400 0x2006163078020102e4020185183604e42919c1201302232a4741351a88e026022088238014c881e3803c2d4e0303846c40985122904c6500180430e264501581b80984803868052430143143e069844000841ccd2491310342d8cd0d20f04b4cc326094b24204c885a0032c9e4c31a049503b800108460fe46404d003280c824 0xb42e51c703801c8098da22978a830965941c7971736485d0001ac38f832e0090c2d114bc142901002701e32813d1c62a1021708f861000080d398da232ba39ec9887d62918a1dd31538040027c628a9cb0390405a6719700204900c0c6f186401008142d15c83cb0c400201c80a02407585824c73138995cc78148030082082 0x141f034cb2000420e6120121c4d39818615424ce2161730a78284089c008d0246330ce00d08e10c08c0a33c068110861254a0ec14908ce4c617008519f80b1c0c28c1b1223364701106a006334020260220880f19a33200c0882208a0a288e0e80201500071410182502f111f0584416307802103861b2c9195ca3213302460c 0x58c1e0080a8080b43646579085148f280a40180433a494018330241ec5088df8800580f14019c42029a41999006010079240980ccc48100241ec508390484b1c267b90c030f1874010080020140305706a0b4090c40121c4d2160140cbe270f41506ca39e07018006410e12026348b4562b9885c501581b809848038680e2430 0x431c030050b804838d960240500904c22a404e0645e0a6440282c63d0d80840a288150140530c8264cbe7864aa51c71553a5b240385a003c70d958b45222978f00387f082a408c5c6b148ad5e198ec2488c6780d02229821888f804151014068470220a2e011a048c660b538185183624c214ce02208e10c10b7cc080a48802c 0x10360980304605e0b283e0b08a26a05200c0100401c086f97482de5714e0140388600378b456229781007006063029d1c06390164a0018d31a8054070061a60540d9280020146900c00877897ee5e1531981200e21893801825f2c974b040c0040b84d05742b22e8d10001ac108a978b38f2e3b5ae6c90ba00035841c802506) (l 0x2344028000421e66d09c0046886808db022000807781410c51f0382b018006297ca43002fa1790a58380d9a0196f1750287cb7ab8c8cbe871233d81c024095be5b2012f8d70a3171004aa0b685a45f1adf00018f868170e188b586a8a833e0742c87c309a8018020160100400e04384be58c000630000d80282303b02c1fc118 0x4c0e0060002e175fa749a8d0612ab05200c458040624f980810c3204601c40aa10809c1f82b00005c03008283191a04f00602c9682534400412830084b00a8610030001700c4e6831607c0e8450018000b806223a125622480e849586102a0e808d540c28433c80009600894cd3f0cf302811807b36d02e2544e78c0604a91b 0x5e4b42f84c10601016b18c13a409436c259e9844560cae09aa60724e03000c0005c0303112b461e5c7c6100241ec48c763242c08c0081b04c0182495c5380500e17043001944d2ccaed34946dcb26966561033c06769a4c43e6130b80b7eb0e1a3183aca06c3518ccc653119cb640003225582900622c40cbe0c6804086cb023 0xe6d359a8a2663191a04f1ba00c2500b0044b4d504c10601038b0d031b6c04fa619032115508404e02033fc2a0d403029308150144a43684e0024243403000c5673002962d01c12c33de502a408db02200d80200201de05043147f5201c021c5649c008ca8bc310d41a711869836b0d0dc34a0b82f899ab00700a06813c0180b2 0xc0a881a10051f982c078031c01302580e0bc0ccd408c34e69882b208681993105c17c950df2731a04f0064bc0584a01e008d81aa09820c0207161a0636d8110a80e3d390b2de1003803004c93a0ad7e67b8acd7891acfe03316628059ae02a0200783535a6b09808d3565e61c0f4505c2754c0e378430018000b8061833abb0c 0x9b4ca69284114384258870080d0872c9808308150320743c8000104a6699d5a46420b01e380018d31a80e4e8c0805418c1c1b82f0490660405582900622c010040674f98d02780301603cd8025106010d102918cb0198610d9f86b0c8210c82063dd540400580f006380199094439d18e80207970972c10a6c450f03308b5bc6 0x7291b043029995a3d0308a44ae29c38c245c722281c8446320a80a0011c11730369a48bc7181f10c1e6b31905009d5891ec818b6c08803600800807781410cbe04008c0209367f520260700328cb810840489c74630759149c93b8a85c2f089c7310812b0da13871129002484c00a586c07132034014050918cc0382b0180069 0x7c6ac2317093d0b8dee104c1a02474ed4da02719219c4c62d432210158c165061d02340c040209cf663986701101a0142c80d0220a2e2d08e024197d1a15834133000084149c3360f72e33b6629d600515a005870321c2415424dc273483128b4713a9c8da5c26702c6848c346991c05c1e20300401007006036008008043e54) (l 0x100a086292b8a706b43520502e004367b71ab700b7c8142b886123d8b57e2b01a206023f398e851c71a50445311d038306120aa12688f884280e000c640496800dca0e6056098042d8051ca06cdb046004346011a048c66134222df2051442d0e0c11c484988f414014032090143256b7010e41c648098c831e088fb66d910 0x12958c32010058020102064606321db0160fe01410da3445c0005c0311562134901367c24126593cbe5a1fecf4763a9c8f2444080239a9d88e013882040607431e05200c021c19a0216041040c61e01e0e04287961f012192483631e0f45301607324c72592d00002e7072371d4e676208032034110ce1cc0586680515c06c01 0x28197d03fcc121a409005043dc085635681601036098030c90cd03028392b85f0fe1f58201b001048c940d4e190e6e14018807859edc1ab0700908e146641e860f7228b8661107819ccb00f0121f0920a808c98429290582164400803c58c6d4671ca0d8a68426153c2b47808308081031c8363f3b4c12366392d0b538261922 0xe0478631a3445c9000c16020008008040632726f873836065fde8323781c01b91bc468130534803506c4e09b8290a0025988dd93616033824013006475c658b008810041f1195d5e0709a9c95a3c43dd1b93d3d1685c1218609038019e605373a1ecf845423c2486f3a32923044062b1864400100100b04c020189b0a48ec908 0xaf03801c00cf302809f4fe643f1005763d99e8eb1d42c87493c2762c40180d679fa7e2080300b0098110b39d0620de4e02413705200c28009638a9d00402204c16011040e30535781c203f4fc7925b38a6481d000c280630080e0812d1e0845e0e0139c1447c322c0400080402187cf48cae015a1c3e064920f4c4dd00de8de6 0x33cfb20028ec87543c16c2d404d903c07781601c06020c2004cde1bd064240088b41dc2cc769c21240e89d62c87513c1d24ec58832000700a4407039a20c2c7047600d27e0e49ce70088c94266af7cc4441361c671a8598449f00400622c581592cc3a0b008013392e37808058080430014657c8ce06fcdd8490c41bc30c32 0xd24ec588321243b8768b43842cc125c323c288c9424417131110714e300338a50c3e9c4000790b1dd70ca10b62823bc1e0c8020225978f0808ae37bc46f80e0830b08d0531a89987ca0039611e88cbeaf0387a672012806bf15a3c022130c63ba37201c00cf302800afe402ef31a04f1ba0b58ac250332f3568116f9cf802007 0x4e3c124523a004b2408f3831c81d603113020020100868d61f2800e59c65c0507f4f27c2002804a01af44657148e46a0103a30481001831c958b00e8b70a02ac9b88b270120020121160f69560ccd784998cfe1111c7a4293360f296007c0400301371338100320741601301078792e378440408648f82c0a8f21d62c87513c1) (l 0x23d07994512314c300280ca88479440127ef8a4a3321cc32cabcf0c065197c0c0840e0067981410c38004bf10154035a380107c411a30f00500400d01603004c0216b202afa4e3e0cb8000a6338e0f4118011e8050799450530c00a002a211e5100097b201a8040d84185800941c51020d020a7be0c60bc2803816e0b0308740 0xbcf40542a0f99e40000401e4a6699867164c2205280aa00a80ca3406013ca18512223e11450c7080439b408d4c012a02a824338100075b487c0f03802809c1e91d03a0272960204c020150110a01329008c580011e80b40883ea6d0e338042d82d1b42e0098580fd714c3003405009002360168881b4004b0044262c0a402300 0x8b158c1a24249061a0120f58340883c2e330cf211864027e00b50294065009702341ba13c9f0300066907b03409e0c001842200c4631b928009068824db0814402207c564cc8b0892137110a002234c1c809700de083b0f683d4a48300a200c1fd724181f900fc8542041f01317016801011e4c8f8042812a8e3990011407571 0x140260a618014018071012f181091cb0d2418c41219ee06ab8de0d6b13960c4bc0240d818083098810864916110cbe66400c50bdd32e5ac181f8029452f141c42c98463930d3203281cb89215040cca507c8f812604c039e9140140ba7285ccd60000114280a60a23006800d40a502d568248018e91d43aca501b1ee2a44ab4 0x2806e504080651745306e00d0ac0442254c59b4593dbe105e84085c8ce74b07302d5967039df0250c4ae44a8f91260a00a04423003165d06e7285cf64158998b57a759a798364a5841639810aa0f9a00307c02e1340006b042248190b41f405c0304d1f4004021c8752a0020180d80e196f368a90561a4830d00907ac1a04415 0x113562a02801c14c0d503bc264c60601c404bc60420048009a79a2ec06002a855938c8ae8a68280cbf0c041814ad678e6111e045a021742e3791492a1c45c8fb0cc2e0fc8a02e837173009b400989d014c083068560220dc4a8711723ec330b83f2280124165d1730214cbf00b8df4b0737c0941722547c87112604c330073f2 0xcba02a023568408706b58819548898ac061d039e180030172420014ac31f60c833912106002ab5cecc5c0001684d015f0304e133159d76014a00bb7034cfce68a174c0ca004391ce2a053c6a8960085061c8c4560d00658001080c00550ab270ba29a197e1a01a0449707209c250ccd2c3e43894e1f00300a00705338999d387 0x32960000840618181ce050a304c0e0a60d00f50214cff1cc33048fcb8c02052820a49381aa492e3848a11801313e99510926312006054b0b05b10a786070fc006051a370c787480cc03418fc02940f502d75208abe86b9d98b80002d09a364000482060010055055c8f43f1240c85a0fa1ae5285601700c038591d139e4e591) (l 0x315c3f1cd2c194ee8693b853c26135425d76c2591944b1d90b37ec0d1233121da095473042065d542a8042abbe2817419425176424d76068919890398983ae0dc5d8212aa55032dc000149eb3cc18004a995208ade27580d9198904c0733aa014048fd0c82ec28d740000ab26805a81ca0af8a874fa80004b8bc11c134008fc 0x480f49c85b0cc08c68c26358f49f7c7f0743c416ce4eb4784ac9000461d0ac15704574c824043e0343c0d10f008590c82b582ae2981c03d410570bc0a1d07f9df0022f04c8fe04356023c0c5170693528e2cc009de0d24d2a11461c8386f0050040a4f4304c3405803801816a09aec410533dc995416198247e5c6010394085 0x3d40b505540e7045412524bcf200094cd3088fc0cc4201e4dc7d21430cc32ad114144f21561c23d8110496cc0800864c0a047418fc3c9298540006992c03540f502541352a1000467844c94835c0042c8217a02d2933ebda84daf19b1a143cf863d0cc0509e8a31780b42d8230e8560ab822b9d4121a9b861828ace8560ab814 0x3261193c8a01b8889a8f30ae04c41038103044564c8c3a7c609808d8c430f8971e457c54bc2303d491f275165f4182002d40e505555a70081407a07c178590b374d0501e62b85b8700cc6c61f12e3c8af8a9782be4e2160e18e0af15d2b87948115b0ea404119219d04c86411cf1101d004086c98104cb019418200606100e50 0x81aa09a8000a869fa00100904ca31cfd0008048475d2bc1d4811623c6584828ae09000ca0c4ef80921a64b202f3ce766220dc074f8c0800856b10ca141182032140072c15503940b503d40c5247e0825cb18502a6b70e431610116e588281610d4410570260e040cc8d7a0740116004308c12457497e620813e9532cb6604004 0x4e8c01c82991a47f1dc3b467ca8052a7605227e051a540a19c44a8b91261c83301300e00eb650ba0dc5cd30067540d01f00655b9f0b8196000d608452b15014026060838512048e1a6000ac5a260c1fa066094480aa82ca08a862e0507219088e608281cbed3d87acf5075048180d4e0c7a4270091d8034540af7866113200aa 0x90ab8047508823296684b52c9096a58a12977e092ac404952c1090b8d04752bd08ca57211547a086b18042515020a95a8415eb0202a040fd42c07ca1a03d50481e2874118260902580c54c00c83f05622d80c00a1568aa45500e152824549003020507d4255091424508d41a508d42150816a2c04568c9300c0308c4306b2a11 0x1a39015a860ab309b166103e4965b398092201ea092fd0e6a5f21c96c80e2a5ea1c16020dea5e21b94bb436a97486c52e50d6a5c21a95fa0d2a22069509034296e868561833aa9819959a0caa5b21917220c6a4706252a030aa641856ac0c0a6405f55d91c03e02c0200201e020030590021282d516884b5ea025284c1254cc0) (l 0x403000ca211f94c77a103b2b57e07283eb3190632f8b01d94cef4c06170c1358407616a4261000713e17b81e0a38c810e911ee0788cc24b07bc00d9884062ac8e653659c0416aad3973117bc30d0f4b037d984d85800308172d6ac801041b50415c2f05bc92cb6701547d531dc1d505940953097640d50794b3ee07a5471fd31 0x42fc60e7e61202a9f42c0453d3691da2445abd6c7c0cce8558744059c1a506d403ee0c94b5011506d6b2d66103f691640f6aa87f789e83daaa5fe93212d40454fa5a001541a5001cc7451924edf07b54ffe820381a8b6222c81e00f018556afe181d286613a850ab103541e58bdc0a5a3022fb44c65653b3f1f082ea3daa38e2 0xc904142152cb19bc923e7a21e110f44c0c518c1c503549870154145079612022872a3988836a643c846571d956b78383f299ee1170d301e41150896d8526d6546771005a885149f243c221e09aa263183aa0dac040c538816a311d556b7839d1b0c8413e0820a10ac241a5049405b8630339102184917fb85d0141ee97c844a3 0xc66b3c441b55a9ec2e08f3390f2b037b04923e7922f0cd5f63ea424c499887d567beb351ce81f55a1f3b8760de02402ccb43caabbf0b142082842a092aa7e80f2b047ad5e09a004e1f32bafe46683b081e003eaab6f79b6151b59519dc4016a3e242820949ad4f6c2a36b2a33b8802d4428208e98b81f956af329166a43da6e2 0x28a132c063271acd441e54fdf6dbe120e28c61e3f21a087b541fdc341719f5374ce3194e95980c241c505151307578c7478858403d9031512cb8f465ed22f0dc103e26abe53a424a20f282aa760621140754741dcfc067a1f56047ace27a2adbd84034194827c9ec82ab598c403945e1644d059b850fb8e9a33e5b7b247214af 0x4a202a808a9a0157858102a8413263c14588836b656affe47f60e00faa9fffd4798090154125051612022a68055d52c205b08f0191511f8491106d5c6f003ff65b40515ea1a68600fea0038f88ca080580407d5147c1c518c3c5267a07a5527cd25c82c3f13f65b40515ea5241800ea800ffa0d140aaac47c465041140754740 0x577ee04305cde49ad428e27359c48c40556124300a9616016bf40795823d5206a840a88bca520624c6188ac8fca89382ab6f1ce145f0c0075858a9f383caa1de10280eb6e2f2a1447c00704142155abc534e8515cde49ae120f2fc8f986a24007613a0faaadb946f24d729acd47893b862013b1a83e315e819be52e64553f055 0xdbbe27a23100c5719c087b4f27b2310283a68cf82ab0d3fa5c49cae5fe01aabf00750f02f17ac6456dbc0e54f02400a5acf933907e5419cd84349cafcb6bfe89e00a5ece485c81aabe3f819be9d0075b4b283c0d59cb059e08beaef82651650fc30265e52a1856b6e2e02c41a046a3957be7206a9aa845f4e806ace582cf045f) (l 0x228f0a39b88be05a82672c109557e4340216e230580280e598da03791c03750c84686e2480350a82260c00005cb205900a0463ea8fea3f28eca3ca900a3da9b6abe0faa497832a6d2ff86ca8bfc0047579c43610faab2fe26b3999883796f13394832bff0d748e2734e045f851fe02a50356c3396806b219bd1c090acaf58c8a 0xc0655f006a9b05cdcc1d8677dc8019713445c91f03954a0ec33bc84145943ee1051425503d49970cc3256484ca02ad240c5a2807a844abe3f819be07ac007f802ad2402062a78361d9c0862b41447fd29e0e04bf21a00298ac9ffa4812b81b8b04d43154ab033c997c080480f5a49faee214a1be8095c0818bc981aa072826a1 0xc430ef2e2f81cb03bd44e5472238d01ab69229e0332092ee4475e080887b58b5c0340d2844b791b07123855b84816f133738517c266a0cfe0b78f6a39b8a60a011533fde20b284ea19868a216e0c005c104a877f2480108d0d10f0115d208286619a83ca09806a0aa84caff00d5360082dcc1d8677dc8019713445e00398177 0x4457d8800ae986018861834b722e628fe7321d8677b98337c085d982eb820a095283b0cef21051650f932e03201516fe9e032420125b081ca992095a970c0077900089675957bd1c00c80545bfa780c9080496c20942b2095a9720c30205b44e11ac900b80d92cc1a50714835e98517808ac3b904173258362092800bc174c30 0x15f8793d946841aa83fd120d5c37039411504c0311691e9e894880c12550822a09d86a215699b58a6841aa38e0132fd4870354fa07822802ada47689116af5b0062844a11af641252090064b88c2643298ee7421ebf8059600c114207283ea01717c3e5019404501d3ec455f3371161528062e64e74677f26082e64024092d8 0xea142c441d570852ae1bd066215a8661aa8a6a20106d4ee44500e44029fbe06a844b0e2ce545966866cb824a420a4100bab3b50cfe04a3b101480d40622bbc1854d80ca9d680b406a844a0039d4a234ced35102901281854d80ca844a8c2a615de042f4f542fbc1250b3fd20423a523021547d7431c665a50256a8081f015466 0x40a208960410ca2cbce40b58991212f7069620020ae30f022e72122800ebe00f4c104d102ae038641f7c3c6866cb824a244440451e48815701cdae4278a217c0b53b00d2b04245021672052a68055c843467ffa20e0a2d66867c400411e08815701e1e72403d1de9822002359c90806942c50896e2318464c7922e13a9487c82 0xb8ae18a8463e104a83f8661ba8e42b5908e855025098048a1829ecce811ace64a034a1128c6190164f1880021438263f59b089cce20928911100e440ab80e08a02b90816a7601a560848a042ce40a54d00ab84ca422b6014b1121c02a8144112c0821945979c816b1322425eebe01a560846a09a2055c070c95b00a58890e015) (l 0x89443dd3663f28e8e8400958089c2094cef0b14c8f07141751001843030239082546bed3a89082908935a4c020d492f00b2602e40c5f065404184c91c8412a35e251a802c81748a2200c03d9605e3105d841ea9027a2870e1f858b6184aa003812a520f3539b80f4908c91facb2614382aa0984bc548fbcb551c1d507d42a5b0 0x6a23f28e8e207ce7f40c458e46b3412c1b93f5644fc5519dc98f441a5445ed2057c900d7b2e9832a152d447e51d1d5b768b071400fba9510b547353ed131e04a9758cff09b045c99eec96710714027d2fcfa49615de04a9f2886f0691677d6cd6432a8ffe91c24c020d55ff4503e0f84870aef2897400cf06930840948648f8a 0x97856a9cc6b306942b55a7d5a733dc2050297c2312280a7762c37524267fb0460b8bf17fb05ca41250856320fa8042c500d4d821555b77a94906016ae8023d7eb2162d809ca844a55cb2283a3f260422c1550a94c33fd0008eaf147daacfe581605a931b9a4d442550995a2c7e51d1d044880b17220da58db41f159a0878dccc 0x83e8825527d3840613f4b86f45e4bc1c93c00eaac4265ac930b0864bc93c05322a6e632f9e0e483c8a660773b882cf770075389046085aae379b8207f0371079454b0ac4f05dc69003aa0488552fff9253082605a45c7ee03a88452ffd014b5f955b06032dbc0950296220aa82eb79f2612532032ab54e820d2814a0e2b4c06d 0xebbe64bfbd8d880479675164c28733fec2192a8632b86619a868bc90a14a6100dcd054822180132de0bd00ea801e81abc9c93c03e16359b0864a16a9c6ee0cae9c01f4412c3df01438512e83084483ab24012192856aa4bc261d76983a88452ffec3b0dec88ad7e59ea781b8bdc560870a25d061089075648026c2192856a32b 0x1208d378209597f8cd220ea9cc09949615de4c009502952e04a8dc16ce12208d378209597f08946691399210817902bbca203aa340600429c6083efe242ad0835577c4a04ca16a8ac20d541f42521086004cb7c020589b0eb2d98fea3a3a0e8835573d06442ab68f69c86f34eb1194c2c2d5709c0071d06207c5c42b564912a1 0xf001f00da430504de41a590db329085422172af406573321aa5021903450814120ba807d87b4f50b13facb88750105b88908300d353099038a0ea84ca8c2a615df521de218a6410eac7f80ca03a838121198d4b7139818aa247e8070031cd62d130b80608651fd4875209481f0c160302540a5055423247d4333dd0b45110a41 0x6bd2c0036ba9c4b2095abf90d722c08556b3d22c10c3ba8d91f800fe2413718bfec3814415f443d4503a0677f8846fd0e444a943ff1189a9cc86cb89c0c825577d7841806829dd807542e509142943378cbe0cab8be112864315088508274142c3c07d626584275ae9052bc5f0ae16308756d1d0d443aaccf5a1e41460a2a863))
(n (l 0xf836b31711ca304c23245e1e04eaf8050b22ed214af842850815ba335914aa438d0191d17410a0a55164102864a2d6a0b8c601231459762b27ff23a13a8f1d04875701e5331261d52e190c15507542e509171209b899df142721620ad0c0e15245522881b489a0a92249114442c1ef14362e17df808142a5c6bb4848a287bc 0x1f33e50885267fc215a85a8a6627524011a48ca5e1062ec5ec07542e5065429433796611a8cbe1ba842aad0865129690a5732c44f0a1420592831bd80c8202c2414bf90308856d1ec4647510456fc040a152da763507eb210caa9fa30886554bf2ae26022a102e840211612ab4916a2cb854a003c14bf96308856d1eb42f41f8 0x65f8b398102157084aa007e662ff4cc2150a94985a4657c894606a81ca13a8041a50c8841e505942f50a96d3782f4040a00785680c747506282c41823abc2b544de4298a1d4a388885599eb35cbc43141823abd12c1298b5617a22156677c894b4852a3a3f0050a102864ba118c320800396c3810b94195339ee2172c008da06 0xf0431bd185242e1340d3c19588f523efd45d828619870a94a8a817a22555df02544a4543c0132a50927419aa4c460aaa4cb42f3af52411c2227d705609c001549509454e1380cc41555afc01549127020819a128192b0812a45ab6ee557b9cc5c212ac47a90554ed70a95234912485116b08fa4091f48f220800ad840b509953 0x846a80a6aa0842e0649a04432c1210a9e6310c1c2c700011108090e943217b84473048e601a88432a629de04c80a503115de06a770456f108b556bc09502d58e60408142150a9530497a4b925a9b67d4b05552c495ad2b08140a54a93b878845aab5f5225e064848466732d01f481844aa7fe0aadfc3a98137312004a818a252 0x17b1285f40d10c401943158d103fe0c57bcd0f00d42256ab288a401fccc0757d12806887d5e60abb81aafb081f188032862a03ac6881ff062bde052916a930fff6cb08951571b865be08577c2354c9125ae6603de4d208dfad64ea98ee930827f808b8de6b0bff00880a3900945203f882e4904884e2611898de411094c201fc 0x167f5004af0b169e128a027b5405fd3c4112928a49b8e42a7061dac694d8b24d49af32fca461470fc3549c13b50f7e103ffc35509c5de8c7a74b04191ec106e300575c020924944f8295e69365c6271089a0e9ca5f8c013849ba4a984168fc209b24d520fe191b1d34499a5abeca03298060c343c0b5435c9c0a1e720ca7746b 0x4912090a9532a10c822ea9009e0248c54147108c25e53032295011a53241052390cad1e7fb9dae18a8e4123ab984029fa07110428a042221008042d52494757c10aefbf0473d1ac925321cca27c83749ea511c7d51e143644030a293e520945061c94505de7e10dfd7392a164f786e8ca0faa3c286c880614527ca473821bfb6) (l 0x300064127218239041d7201005d45431108045073b9d4443950d164920937bc244fc1324ea9451c7343ca26b385cb00110a29188853f70084572614c902e36385a8a24100a8 0 0 0 0 0 0 0) z z z z z z)
z
z
z
z
z
z)
open T8 in private def allData : T8 := n ad0 z z z z z z z
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c0_ok : checkRange allData 47 0 (BR.at allData 0 0) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c1_ok : checkRange allData 27 47 (BR.at allData 11 964) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c2_ok : checkRange allData 16 74 (BR.at allData 24 644) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c3_ok : checkRange allData 64 90 (BR.at allData 37 221) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c4_ok : checkRange allData 45 154 (BR.at allData 39 115) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c5_ok : checkRange allData 7 199 (BR.at allData 50 412) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c6_ok : checkRange allData 29 206 (BR.at allData 63 295) = true := by decide +kernel

private theorem core_false {g : Table} (hp : Packet g) (hm : NoMono5 g)
    (hm6 : NoMono6 g) (hj44 : NoJoined44 g) (hj53 : NoJoined53 g)
    (ha : Anchors g) : False := by
  have step := fun k ci wi bit h ok => checkRange_sound hp hm hm6 hj44 hj53 ha allData k ci (BR.at allData wi bit) h ok
  have h : ∀ j < 0, Holds (val g) (unpackClause (multiLits.get 9 j)) := fun _ hj => by omega
  have h := step 47 0 0 0 h c0_ok
  have h := step 27 47 11 964 h c1_ok
  have h := step 16 74 24 644 h c2_ok
  have h := step 64 90 37 221 h c3_ok
  have h := step 45 154 39 115 h c4_ok
  have h := step 7 199 50 412 h c5_ok
  have h := step 29 206 63 295 h c6_ok
  have hlast := h 234 (by omega)
  have hzero : multiLits.get 9 234 = 0 := by decide +kernel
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

end OMA.E107H1R1H3R1H2R1H1

open OMA.E107H1R1H3R1H2R1H1 in
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
  classical
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H1_R1_H3_R1_H2_R1.H1]
  intro g hp hno5 _ hno6 hcent hflank hsp1 hsp2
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
  have hanc : Anchors g := ⟨hcent.1, hcent.2, hflank.1, hflank.2.1, hflank.2.2.1, hflank.2.2.2, hsp1.1, hsp1.2, hsp2.1, hsp2.2⟩
  exact core_false hp hm5 hm6 hj44 hj53 hanc

