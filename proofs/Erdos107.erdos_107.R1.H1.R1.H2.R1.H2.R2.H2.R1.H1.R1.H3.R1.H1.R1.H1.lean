import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H1_R1_H3_R1_H1_R1
import Mathlib.Data.Finset.Card
import Mathlib.Order.Fin.Basic

/-!
Bitset-based SubRup and mono5 proof certificate for Erdős Problem 107
step h1h3_r1h1_r1h1.
-/

namespace OMA.E107H1R1H3R1H1R1H1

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
  g 6 7 8 = false ∧ g 7 8 9 = false ∧ g 5 6 7 = true ∧ g 8 9 10 = true ∧ g 3 4 5 = false ∧ g 10 11 12 = true ∧ g 9 10 11 = false ∧ g 7 8 10 = false ∧ g 4 5 6 = false ∧ g 2 3 4 = false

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
(n (l 0x979a6f52a5938979a6b4026bde4a55ce00126ef979af362b64794e9a521051234049af7a2b634519e2b354b598a8ad95e65b679a8ad8e265e67bd049b7be2963484a9a4e25b678a81884d426bcde004915a296347099e2ae2963458ad8e2a16234552d5e2a276345 0x571ade067acde9b6e6b0678bde8ad8de61b62578ad8d2a0761259b6de2a1962578184d142357ab5316e28678ade8b191ee0b213609af7be9ebacd4a15cd0678abe1a6f37a2b657a8ad91e82348ab08d66ac0126be9799e6e6cb78a8188d162b63479ae5e29172635 0x67af2b66dc78a8ad96694a59788a18d1402bcde08da7792a573808d1af8269bde01af7bc26cdefa7eeb7a1b6279005af794d7b8a0049b3823469d569a5e25e679d9b6de266cb79a19e6b79afbecd5f66e3139574819e6b355c6b9a08d1e6d7dbc8a52de62806bcde 0x9b6de312c6b5767efb3423579ba7f6f380126df67af6b2afbcde4b168e108251301a6f342357bc8ad8d262b6489825849c67bcde975a6b22e647d63a6f358eabcd004af7d7d9b8a531ee28679cde41c984e0621455f6f26a5e67bc8a58d5c1269de009af362c657b 0x9af3bc016cde5355e322b678a009b3bc0134564a55d214b5789a7faf365e69ab19e6af94d798c09a6af8126bdf009af7e5e69bc08d226c2345ab1af37bd9fbcde63eaf7a0b61255fa6e362b65898ad92682357de464d5211825348ad962a2e647b96d9e25061245 0x6bef73a1b23691a6f3bd4e7bad52d5e682346de4ad5ce92c793a8a58d620961254a55cd20962579b6de691b374919e6f79192538019e2ac269ade08d1e240126ab5f66eb25e679c4b1ad1d2a694719e6b3812bdef0af37bc026defa7ef37a1b925a009afbd7e9bad 0x4f51e30069cde5f6722a5e67ab009a6f99fdebc4e9a5166eb79d8a58de22964789badeb42357be08d15e99fdeac86c8de40169de531ee241259be4b164e06789be67efab62b63488ed9e280269de0049b7a4b678a19e2af402bdef09a77bd7ebd9a831849469cdef 0x575adea6cb7899bfaf366fe9ad9bf9e317c9b8a09a6f34126bce05af7be2d65ab8b595ec69bdef19f37bd4d5c89049afbe1b62598ad9e6a0b62575316de17e9bcd5f66a325d678a5316e2416bcde42448d0678cde049af366dc79a8ad8d666ec78a5f6ae312c5b47) (l 0x4b1ace12a59479759e322b639a464d5e21c625787189ed2d7b3a0049a782378ab979a6b25f67ce4609cd17e9c8a08d1e70269cef535ee30269acd19e26f22c65798b9966d3b478a8ad8d5e2cb678099e6ad3a6957575adf22cb35786c8e6a6eb78d4e9a51d4d5b8a 0x579aeb53c6b578b2cd213d794a08d5f3a6fe7cd5356e325e67ad4a964dd2a693704966ac269bce5fefab023579d08def782358ab8a98d141269df006f7be2cb69a08def3426bcdf67f36b97ebdac5ff36b94d59ab9bb66f14c578a01b37bc0269bc8b6e6b01269bc 0x19e6b7e2b648a5355e286789ce4689ce12a79388b59eb12b69475fefb357fde9a0049a751b27385fefa297fdeac4f51e280126cd575b2693b695708d66fa2a634808d1e74269abd04966f423458a08d162423457986c8da93c6a489baeb355e6b8d575ade15e6b9d 0xa6f3780269ef5356de21b629a92d9e6a6eb9ad45c94d11a293782d84a60b61275316e692a59344e965e00126bc97da6f95d6b8c09a6fbc23459b8b6cd317ebc9d4ed5d252a69340049a6c126cde4b5e4f11926354ad65220b6259571ade57fcead8b18d1e2c658b 0x19e2b7e6fe7bd9bfa6f62c6389009b37a5e69cd9bb1eb55e6c9a9bf9eb0236bde9bf9e2a2d647b0066f361b62698b6cd5c2357cd4f1ed28016def5fef7394d5b9c9bf5f3a2d657c26f37bd7fbcde05b37bd2d5c4967ef73a6ed9ac9bb5e680126bf1a6b7bd192637 0x4af7a1c237b004b3793d7b4a08d1ef26ec78d5ff7af17ebcad5fefab54c598b4ad5d222e67bd4e965214a69789759e6e5d69ab19e6af46789bd464d9e13c6b5a08d5e255e6b9a4244d162db3484f1ad226eb7cd464d9165f69ac9b6deb02347ab571ade94d5a8c 0x4b5e8f21b627a4b5acf01269ef9ba6f3419bcde4649ce22a65788b995f5192734004966d072513424944e4d678a5366e302349ab53669f24d678c4f5e5319fcead099e26c279ade42048d17d9b8905a6f3412579b975a6f13b594a00496722c659b4ed5d294d7bac 0x5feaf7a2d64ab5fa76f14d5b9a8b5966e2d658b4ada55d2d5b474b571221c62794ade4e94d5c8a00495f001cdef06f37bc0bcdef0049af66ed79c53566b12a6957049af3e0b2139468e51e0b236941cd85002678908d15ed1936478aa4d202369be46494d13b578a) (l 0x8a595e13d9a4886c8de94d5b89049673a2b637a19e2f395f6ebd9bfa2f55d6b9c575b2295e6cad9bf9e699fbdac9bfa6f26fe7bc4ed5d20026bce08da6f41269bd876c9a41269bf08d1a6c029acd009a6fd3d6b5709a6f3c026bcf19e6bbc016bcd00496f52a5734 0x49b3bd2d9b3a8718a6d4c579b0495eac678bcd05a6afa6db79c539f2753d8a4c9b25e2823589b19e6b3e5c679b8b18d262d638c97da7355b697857db9e12c6b598a98d1c23489d535e62c2357bd8b2cd613c6b58579ade52c6a474b564f00259ab53569f12c6a48 0x495f793d578c4b1acd14e7bcd539ee7549577853a6e3519253757669f1193547099e2b50913474f669313a57485366a30267bde464d1e029acde099eb7a2a96789759ef21c628b4b62cea2c637997da738678ace539e6ae5f679e939a6ac2346ef05a737812579c 0x46499e069abef049a6f95e69ab8ae4d5c3469ab019e6ad4d598c8ad9a6a6e97cd9be6f3a6e97ada7eeb357eabcd4b668f26e978d979ab354c598a5316de60612454b5e4e90712344b5ace0016bef4a965212c5b484b1ad2119247846495e22e69ad5316dea5f67be 0x8b5922e6fd9bc9bf5eba6fdbce5fb36680126cf9bf1f7a5f6ace00496f22d64794b5711e2c6589535726a0c6127831895e0c116b08d1af66eb78c04966fe6fb7de9beeb7a5f6ade26b37bd3a697882e44992d5a38004af36092136535ea315d698c00a6b7a2b967a 0x4f5ad682679bf08da6fc269bdf19e2afd1b268a4f1e528012def5faf2297e9d8c4b1ecea1d627b05a6b357ebd8c01a6b365f679d97d9ef55e6dbc46894de2d63478b591f12d5b484b5ad1d7e9dac428944e2d63ab46894d22d69ac8b595e54d5bac5faf6722d638b 0x9bf9eb55e6c9b575b2255e6c8a9bf9e6c2347be57dbaf11b374808d22b026abde979aaf423678908d15bc23456e08d15b423456c08d15ac23456a08d15a4123456008d15801269f009a6f40269df0a6f7bc2346bc876c96a2db3588b6cda61cb269832c9a62cb67a 0x8d1f394e7cad01a6f3a2c638b19e2b3c2359bc01a6af8069ade00496f93847458658d166fe9cd1a6b37a2b6358099e2f66fe8bc4b9a91d3d584c4f5e132192378004a6ad5d9a7809166ae6ea78d9bade2a6feabe579ade12d5938099eafa5e67ac57dbab15f6ead) (l 0x46490dd2c5b4a4b1ad2801257b535e6294d7b9a532ade11a3478979a3353d9a7c4248c5c236bef08de2b55e9b8d424d05c136bef08de26c6789bf5b6f1e02679de08d62764d67899759e2426789d19e277e5d678b049677a2e659d535662c0136be005b3bd2b6948 0x9759e725c678a8b18d162a93478aa4d162a63786bef3797ebd8a579b6b15e6b9c575b26d5d6c79575aeb15d6b9a575ade55d69ac575a6ad5b697a45cd91467bdef19ef3bc67adef19e77bc679bcd19e37bc269abf08da6ac1269ab0499e240269ab5f6ae2867acdf 0x46c9a257dbc899b71e266ec79d42494e00257bc86d89610912374b668e21b625a9bb5ef26ed7ac9bb5e326ed78a9b65ef26d97ac9b65e326d978a97db37a5f6bde97daf3a5f6bcd97daafa5f69de97da6f65f69bc97da6ae5f67de97d9ef25f679b975a2f25d67ab 0x99e6f023478a575a5e109261719e6fbc23469e049aaf81269ce9bb26b55d697a009aaf82346ab4b5a4e17e9cad9b662f26d978b575a62c679bce08da7be6e97ac9799f3434568957dba6e6ec7bc575b1e15e6c8d579b2f55e6cab4ada52a6ec7bd5fef22a2e647c 0x8b596f22c634a4b5ad5e6fcbdeaff737a2b547a5719e6a1dc26b87709641259bc872c9652d6c47832c49a6fbcde04967355e6d9c9badeb02345bf57dae6d2d6a484b5a91c09bcde006f37a1cb25a04a6b78239ade19e27793d7a4c41c4d155d7b8c04af3782679bd 0x8758aad2cab385fab6322d637a8758a2d2c8b3a0495ef54d79ab579b5e12b59470049674069abd539f6694e7b9c539f6b14d57ac9759eb15e6d7c4ad64e24c678a5f2ae282346cd4b56d2a6fdbde4b5ad217f9bce57db66c01257919eb3bd2d7b488b59ef17ecd8a 0x4f1a5213d6a5808e77be2db6794f5ad6026adef4f269200269cd82c49a62db678099eafe2cb36908e6b342359bd464dd202347bd08daf365f68de4ed66294c798a8bb5af21d237b4b120e94d598a4b268e12c49388b58de54d579b8758a6e1d62574b26ce90a1234 0x26f9bde9be5f794d6b7c4b1acde0c213600b37bd3d6c578b70d5d5d6c7b9b65eae1d23ab4f2ad210a13458748da51a36478bb66f0026abd00a6af4126abd08daaf409bdef099eaf42678ac87709a60c126b08daf3c2379ab08da6f0236def08da77c129acd) z z z z)
z
z
z
z
z
z
z)

open T8 in
private def pktPacked : T8 := (n (l 0x89bc016b478a124538ac479a6bde89cd6aefcdef236901234abd7ade79bd38ad48ad7abe235769ab789b48ac034826bc678c126989bd8abc58ab79de79bc579b89ab6cde69ad23475789268926bd45792348abcd59ab8acd9bcd79abbcef348a8abdabef345789adbcde257978abbdef26793478489a6bcd69bd69bc269b4578 0xadef59ac69ac357969ef6bef6ace47ac7ace79ad35789bdfabdf129b378aacef67acabdeacde67ad9abc578c38cd2578257b23492589134557ab78cd25693acd569a589a67bc1356045769be69de267b579a89ac57ad6cef0169369b02697acd9bef259b4789389a9bde459a48ab7bcd26cd7abc125626ab478c269a458d48cd 0x59bf679b478d789c469a68bc6abd569d47ad45ac24696bce489d9abe0347569b67bd679d679a678d29ab268b246b49ab12358bcd59bc348c57bc1456abce578a3589357c67ef679e78ad6abeabcf68ab67ab269d6acd124613487abd9abd5bcd247a234a89ae257c59ad5abd126b3458236b169b24571234134749bd3abd1358 0x7bce3679369d39ad69cd2bcd458c89de379b23894abc389c378959bd2478127a3abc48bc5abc57bd9acd578d79ac69bf02569ace 0 0 0 0) z z z z z z z)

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

private def initPktList : List Nat := [0x2345, 0x2456, 0x3456, 0x6789, 0x678a, 0x2346]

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
  bindOpt (addLit s (tri 7 8 10) false) fun s =>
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
(n (l 0x7 0x9 0xd3 0x11b 0x175 0x1e3 0x267 0x303) (l 0x3b9 0x6d 0x1b2 0x182 0x190 0x37546a2100f96f 0x4602e5108b71812664c4a41b7 0x1c1abb1485fc17803) (l 0x2931083340fb89 0x1c6ac1 0x71a6851d2bf 0x4608a4e362e442 0x4605271722d1b757c4d48736a 0x1a16ea2156c0eb 0x8b8afa208ea 0x1170dbabe6ea18875885) (l 0xa41984c492946 0x35536e49417803 0x22e1b757c8e1530cc71f110fc9a4 0xe35aa9b754ce3e221f934a3a4a285a 0x2302368810a0b7932 0x2301a114c191baa365565bc42225 0x2302938a4e362e1b7 0x1149121315b2dccb705a1487c5c7a23) (l 0x1ae865 0x4cdaeb890b6a4cc08cd 0x460526d50668645b231d550a6 0x2900229f4a2802 0x8c1149aa35c198168871b6 0x118149c52 0x8c1171c68030b42102c80405ebf155945 0x23045c71a00c2d0845f8318a21b75521ecee17e) (l 0x5a0b214d7e0c6288d75adabe 0x3422e0a5 0x2302938b8e340185a 0x38d36e5f954933 0x8c1171c680336e5146616e3b8370bf130 0x46071a14cdb9452de4c9c5005 0x46071a16cdb9452de4cc02b8a 0x45c36e60620863) (l 0x1b596f10807c16a35 0x11822e38d01c16cdbaab44e4cd5f16e 0x46071a14cdb8c6284aad1393203c314b7949 0x1181c68031444c80faba2deb5882c40 0x11822e38d00616cdb8a255689c9901f1beaf95d16f 0x46058000cdbabc264dac0f8df476370b7085 0x118149c5c71a00cdb8c6 0x45c36e33475a1057caa0c0932) (l 0x23029300616c99ad9856d75c48cd 0x4600064c56c9485283306e08447663511b8e 0x1180011315b2d7475942344a502d8cc 0x23045c71a1f4db82f10806c662d9348d6c30131 0x8b8e35ae2015b26889819f 0x2301b71083196c99e 0x4608b8e343e9b705e1684201b198b64d1931 0x8c1171c680236e2101581b71268c982d7))
(n (l 0x8c1171c680236e044420c65b04c0b71a3 0x23045c71a008db8cc2de68db5930 0x5e5bdb5a35 0x36e330b71303464c809a24 0x236e370b720f1be8ec992a8 0x685078df476aa43081b 0x2300023422981798f2dc83c6fa3b264aa482085 0x8c0a4e2e38d) (l 0x460527171c48cd 0x118149c5c 0x23038d57c5bc17388 0x8c0a4c6696f05ce246f1b55b23adc5949 0x8c0a4d5f0cd2de0b86f1b6 0x1181498cd2de0b9c48de36aae8db81e 0x460474af9ad16f05ca50020ea 0x11822eb5a2de0b83203310a290d22d9886aa8d138f) (l 0x8c0041550d714a7b44f38e 0x8c08e866b5a02037c0f1a3 0x8c0d68b78ce11c078d22d914a01453b8f 0x4606b45bc090ce0202380f1a45b2aa86b85a 0x8c0a4d1d0cd 0x11806635a348b64528505542786b96e 0x8c0e355f0cc03c5bc5138e 0x8c08e95f0cc0245b8a2980) (l 0x4608ba8e86601e 0x2302be198d68b72d9574048a2948 0x8c0b015f0cc2dcb64c0aba024228a4aab 0x460580af86635a2dc1896c981574d5809145 0x4605808e95f0cc6b45b8312d9302ae9ab012 0x4602dcb64098eb2f6804a4a114466948238f 0x1181498cc2dc188c080405e210309494463a5c2b8e 0x8c0a4d1d16e0c4b64c0861) (l 0x8c0330cfb5a2dcb64098840c000d7e01a 0x2300cc6b45b96cb5600606dc5a27208a50fd85b 0x23023a57c331ad16e5b2d5842060006bf00db8b 0x1180b42d90c052499930 0x118149a3a2dcb655d35602621030003 0x2802 0x1701b 0x4187c) (l 0x30852 0x30858 0xb996e 0x6606b 0xb706b 0x66095 0xb7095 0xb7115) (l 0xcc13f 0x750dd 0x998ea 0xa18ea 0x1009f0 0x142a74 0xa4946 0x14aa92) (l 0x11ba34 0x15dab8 0xd0147 0xd29a2 0xdb992 0xdb9b4 0xda1a3 0xdb1a5))
(n (l 0x112213 0x154297 0x1129b6 0x29002 0x3e002 0x7e002 0xe2002 0x51052) (l 0x9807c 0x113146 0x155146 0x11d1a0 0x2081a0 0x16a20e 0x16c234 0x1c62b8) (l 0x22e354 0x1c72ce 0x230382 0x7803 0xc17915 0x9805 0x33416947 0x3582f) (l 0x33417947 0x6f865 0x9a88f 0x5285b 0x68c6e85b 0x6d42d925 0x214db933 0x68c6f863) (l 0x6d493863 0x18d5d981 0xa38cf 0xdb86b 0x334a3c13 0x11d9a5 0x15f9a5 0x1609b7) (l 0x1ae9b7 0x16ba25 0x1c5aa9 0xb64c9a39 0xa1630b87 0x160949 0x5256ba27 0xe2ca4aab) (l 0xb64d1a3b 0xe34d1abf 0xa5630b89 0xa9e30b8b 0xb651bb8f 0xdd51bc5f 0x1185c6abb 0x440d002) (l 0x8c17002 0x19412832 0x214300a6 0x1805e8de 0x31852944 0x34052946 0x53946 0x64c539a0))
(n (l 0x49cd01b5 0x80453a34 0x37d1a211 0x88c93a34 0x51513a34 0x6c560a92 0xb5d0fa92 0xa1453ab8) (l 0x37d4aab8 0x49d53ab8 0x7f569ab8 0xaaca2ab8 0xb5d0fab8 0x37d4aace 0xafd6719f 0x835b8b54) (l 0xdcd0fb82 0x8e8d1225 0xaf8d12a9 0xb6154a36 0xd15c62ba 0x1185c5c2a 0x882a 0x7c16005) (l 0x941600b 0x882c 0x982e 0x3286a 0x47894 0x638cc 0x3306e85b 0x33075885) (l 0x3306f863 0x330298a3 0x33052859 0x33053861 0x87914 0x4502d925 0x45042933 0x450298a3) (l 0x8793e 0x4f82d925 0xb496e 0x5b82d97f 0x5b84298d 0x5b8ce8bd 0x5b8d7905 0x5b8c0863) (l 0x5b8a28c3 0x5b8db8a1 0xeb9dc 0x5c8db8a5 0xd28a7 0xdb8a7 0xa48df 0x1128a7) (l 0x68c6fa3b 0x1548a7 0xafcd18df 0x37d6aa11 0xb04da927 0xb64c0a37 0xb64c7a39 0x160945))
(n (l 0x5156ba27 0xb651d99f 0xd6cd18df 0x37dc4a95 0xd74939b5 0xe2c93aa7 0xdd4c0a37 0xe34c0abb) (l 0xe2ca2aab 0xe34cfabf 0xe3d6aa0d 0xb65c7a33 0x68c6fc11 0x60615a37 0x1174c0b57 0x1185c2a73) (l 0x209945 0x10ad1d99f 0x110ccfabf 0x1174cfb5b 0x118548b89 0x1174d8b5d 0xb6622a33 0xdd519c5f) (l 0x1185c6ab7 0x1185c7acd 0xdb9a0 0x109a34 0x112a34 0x52513a34 0x154a92 0x80569a92) (l 0x88d6ba92 0xb651ba92 0x154ab8 0x8055c2d3 0x8456aab8 0xb5d11ab8 0x154ace 0xa15aa387) (l 0x1a2b82 0x805b7b82 0x88db9b82 0xdd51bb82 0x4608ba190b707d716aac1596d 0x11822e86433e5b96cb5646c210300020b6370d1aa8 0x8c05b80138a 0x4602dc0086ead8) (l 0x46036c318a3c5c 0x4602dc0086eb8f 0x23016e004374d119f 0x1180b702f326b4e158cd 0x8c05b8010dd 0x4602dc009699b7 0x1180b7002 0x188403e7762fb6b) (l 0x11814ab6a 0x1180b71b71bcb6042297 0x8c05b8db8de 0x1180b71b7 0x2dc00d6cb8f46cb40d005a 0x680818cc 0x4602dce346fc5f 0x1180b738b6e6331492be05e1686e944))
(n (l 0x23016e 0x23038c 0x8b8aa1c59b741f17d5f1816b63ac6e812 0x2df1715438b36e8d507b741beaf8c0946 0x11822e239 0x23045c 0x8c019017aaa28a1691a201 0x8c051c6602f) (l 0x118017388 0x1180a38cc0b6298d7a94 0x1601214c4cc93ad8 0x28e3786e292 0x230147 0x460 0x198e2d1a38f 0x824ae0510a7) (l 0x3301796f 0x331660c25a86dcf7904140770ec3882848dc6f003 0xcc2dcb30612d85a87bdc51dc3b0769c405b 0xe3c99aa9 0x6616e71e7bc30802 0x6616e71e7bc3087d 0x33017b8f 0x3202f2dce380186124c7bd1d347) (l 0x1980bcee061034e291d085 0x1981855fb8d 0x1980bc01861 0x1980bc01b8d 0xcc05e00c42225 0x190d1ac1 0x1980bc018844c0164bf45e 0x18c5c9c60a5) (l 0xc88916bad5884370d1b72 0x33017803 0x6602f 0x59e5bdc638f 0x65bdc623546c144beb45 0x66130 0xcc5b2184d89b65ae21016a3b 0x3303096e36c5016b9a3) (l 0x198b643096e 0x198b6430a3568e2e4ce81e 0x662d9 0xcc 0xb4 0x9923a71016e2f1a2 0xb7932 0xaf8c08a61086d5b9b8c) (l 0x320a61086d55c226 0x1a1468e203238d5702980282c 0x1333428d042ad6 0x4cd5f2d9448e355c065 0x4ccd0a340c8048522d6 0xd0ab80c816d6b82d 0x999a1468191162d6 0x5bd5f234) (l 0xd0ab85b02105202519c37539ab1 0x11237552688d1d8cf 0x16f 0x115 0x1a1 0x65 0x23a 0x1b7))
(n (l 0xa7 0x1b0 0x225 0xa5 0x200 0x85 0x38f 0x2d6) (l 0x5b 0x10 0x2e 0x197 0x292 0x3 0x383 0x45f) z z z z z z)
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
(n (l 0x1210650c8004105c280200c8b5f84c2b0630f80a4420105029cb2b445d9265898091851c4215c2c8e62e7470018001e00a00a126cd7950126938984081580f8519786b235512462020121886419418e01c0c01f0440480380401c0260318c0846283130808048f800e561609aeb008c4d4469a3491a28d0467a33919a8cc465a 0x4cb00806468028b320a00551bab301b89e324c030500000a1c4f2690550289e328b040450884cc32809a1a1320123459b681009009809247888b90814020fb06430026d20102302a0700700705203ccb82104929c44bc3e0cc020220136501401c224b670450208d94670d842026201e8c8108330150381ae9941583187c0522 0xa0000502100a12795373b4b06102e8a2b164ba512999a0630f81940407912013010090098420164cd0384d4ce00f02c02736008118c60ae2c592a9670cd02c004040181299a0d07e6c60ae0000280418291548a4130070936305700e2a0058b124151be8238251f202418118478280580840500000a1e522cc1964d00608f0de 0x141224e07f849788c18cae058e7d01b4ce07a058108709b00400408c120fe0d3371022803a6880690d06cb2abb6b2b8a93820110cf1fc1a008006022cb198064e140705203c110817e8441fa684661361963f0553d2038613724110f810d0069188e46818670237d67c160571f60328c867848c3fe51649470d5719cc000f3 0xf351381fe3858240107c124244559a30fa094030699d93a38350e735a9d54375a9c2cb008a0048268220301687d1540941f04927233c349000500a64c7818110098507d85b3e5c3219e122887e880a09101c44b06c1600b04a04809840aa47e93a1f40600383e09200c9c9000284e6fb0b67480041a01a4d31a80232e385c3f8 0x874009601000039b549f83739364be5d3350e4416212300b44f882089d48302061683593d01e5a834e083fa6002d001fc9cf4a4082c8020c412c10f936cba526350b8d030102e1342c8f1289ce34001a601c2c0a90fc3f49d03e0e24000c2dd2b94c8b48002a028175930d20d22780c5a203a8d600804823193490910682a4b6 0x30602e13488944f5990c095062e0215a059e621901a59643a1000dcc14014bcce744c38cbf756ed77173f1aa36032ba00198dc259c99cc9d2da30178c5be4e0244ac00e00686110d30fc0041fc9ce041640308d01c089042a0a1b00812b0038d70042d0ee57b9815ea8221421ac3f01f80faa0872a2680c0532d8d1c46122978 0x301678101ccb40c0d6813a0991b41f94204382947282028408d982400cd3010233580c01705a21025006b5085c6c8fc0432190700a000699461423405002824cee4090d85081f94128a510358017a8142716800fe408149dcaf7378bbebd504404e1da8ec4092f2ceb5051001b59b01f8752d581104b3a50c5e21ab8369d4) (l 0x17116896ce9612a52094e437cc620bacf00c244ba582c980b142c81729405481808ca58db1b42849a6c8a51b115206016052ac326008a6d14903c058548080308e3970021b1232d1d80e9195c285af222f1105cf14000030c7e900a6c535c0208f04c164c29ee2b9deb7356007013aa1f8187030110200305001470a98000950 0xc2bcea10b94e2c3ce8a1d994d00c2bce1560603331015016f2c8d1149c4a44462710ab40ccf54ce03c0581301c1a0008118350032e00412605a89a44452f34e321639700209302d44d02c47a27e9370f34f56616e0299c804142fb2736ab00f0ae422938f84b93900c3ec50e05b700ad3b5995859e252125300007920a01166 0x411372166262512a1a701aa07136c3780bd37428e182c4858700706d409898002047b401c1d581c34d5e0841e049bc5b2f91c0b01322600080e0320cc3784226654c188821f25f78cc0c8a19bc211520621b8851511037c92fe100301a8578292a007c2e94f03a25854c0e1a61404c4bc560f184c05b2190219d02e4a1d994d0 0x8094a879be6e02ae1ee83242c7d0ab1be0604806e370646492ac0603706a2a22a7e3109e2a6a607c4101221400c40c320cc0984226654c18882023500bc6064bb9c6811607b2978ac0283e4daf0cedc4110a052258c0cc3551c0831c131550340084d0c178a7be319a6210093803911a4ca632040b824c4b0c636415c84c86e3 0x5d1061e5ca43cf0f8a9c663c09300c140000295990ce41c1400080000a464c3008190700101c044a170c84206604cdb9332a60c44105f780c40d6c0c15640cb158e10565c6820bef5c9c4ad161824f949612a02c7cd82f9369c9e050021ba18e098aa81a0042683887c2ad80b2b437cac86e3721c00cb7082b2e3ac0820bef0f 0x8d40681260000a1bc8713950eac5482eb40a181a059908049bb038574088dc24c42028000050fac5056692b22621c03a0818686f3482143380904e07c54e331e049806fd6299980e0370140000290998c868329060010789a113ae018a3999a1080e07cb3782d01e1c8868380362c012868b8a6010e81b070040580aa381c578 0x4c58c120701b8018911122009478830658e987fc100900d52d4e200040981080a00001438c58586f3be37a024de01d61c0bc0dc190b13ed506240ce2c80d14c43e91d0330081521c16212822819aaf8b312324c03000050145a4fa2a8348cf0c82265f05c06484a124878290315e0440262105307001000014a4d653650711db 0x6802007487861838288045cc06126c20880304f04c5540380b7e602c9c62c312c1400002981287ee3893f55803884f10844c010b40ec378b007e28619b0bc024bcc721d80d90c8ccc7220ca8c262d03a82b16bf08c06010e518e06502d15e08400c14000028b981c4e1819e0d137e024190c98702387f0983a5a4386a32cc900) (l 0xf12302010a1986400c0c30e83204e389ee1938039300f2c3e2a63c003261c7202480bcd80f29e074378490180c1734d9622c21fea2863599044cd2234f153801fcad27ab8740490901c0e4288a00082564c7818150220139081c109300f2c3e2a63c003bc96ce0202ac9033c8a8899a46e1cc821c0dd4505a860042cb3b4b72e 0x80ca1282287c29a1d03e8252c60901e8290310994acc1b84b0380240102611c0f000c5001de210f812002131e812cabc1080a22c38661270070e31600000a120220fe0521c2080060384a4120c4c30e832072280023c488080a0de2599bc58f7c3277a690b4ad4fbc01c7041001d65e1fae431604e5e4edf20c4888111023080 0xd9c0c1300ccac07c16b3902d04a044030098241c406af3ef0071be3826f40eb04802192c98701310b0340081c099018100b20760e62101c02d01e2203910d173347c720265b39cc420701101c8e110921613c1301a070080b4ea2187ac4250450334e42be124080b31239080629651fb8c58819a68560f818c1bbc52c0e77100 0xa007383914e8860e06e49c85c268021629322e2e4cacb25875211c407c8e62408438c5802800005323c40125980101c04c550389b61bc05e856430da04f03414613004268da9650020e07220c899c00262d0388750560244d80209e1903003916b728c5a3785b1c30c00ac27813004594105c034e0ae380c111211e0b9847692 0xa11fe1601f0a703b5c602ff1f04403b41e022ce198005acf3f8241fc05472803062c580280000500822659f24260ac09021090766fa08e7140f9a9d0c04901100f07f19c07c7f8151ca0482c0031031600a0000140201d224f63990b0361281606e02b039561f460b0180184a8c9c8de7835b0e25643a95a18e200804268c8b4 0x7c024012810b02306a5260c2a2b7003050003431b8198842581500a000be10f907a9ce0c80f10048d06010149b0364269004a03c8c91813c1082f03201c32c4c0cc07374cc762c40000506a08c0b0e20e31609c383f15381b09859c2903a1381440a8e60fe004ecc9004c1600a000014dcf47d3111704801b41e0fa454d8ad4f 0x533ce437ce7c55c041499a0ab3702e4e83501a0812d88a03ce942c80208e6266a2b32b169013888432960d581060d0200014084028499b5ee1109427e3e1003f53f90094055b016805604ca8c2c005940b42f1a180aa20ae38dd06c0808415c706c08085a20c10801828000053f2a738c2100602d1060060a000014f887ea83 0xa0040240464190e00e482591b051acc581a0ed006a22659f65c3f0f8490b0319385afc2c70204b02a02662065f00c000f00502100a126e10563702c0ce06c0580e55866105804100134310930045197c980940f061886a629612a0a679be621284ba49c784da711508892e5a8b0c7c0ac34b70e8c180183893012861886a6295) (l 0x250940f444bcb2d1171082c14e44333f83702a1c62c11c4665b78188c91813c1082f03202407c89024211d26c481957f1579c1c2e41b0d0253acc629c0282c5c41c62c06334c6a08c0b04e3223703e2c42a048018819c62c11c0c66988c2704bfac6e93830c8e6026348078140821539012c94c361a0550b80a43a41d09c0283 0x25a34831009498d41cd2661ad5e0c302830362a83403a17033c290899c07405985818a2618a398700740948a2278e4835007fae0681104340880c1940b4107ed020584c0c8e4ccc49429b64bc0dc191a1f6406554fd6200c0014d0f08c947180602d1b23507349830c0986a9ba0cd084624006232e9c044090340100901f4b18 0x808030040075469c657ec8460998c060016d029a0ca434150780b0df0dc078dc88220d1c9038020085003d034060080042944c1b4714a6011719ccb58e4301d7e25b3a39e25283b018a6bcd70097c93801940150094f202100134499390154007310f1270b1b14008388c0b92320253c0581a849008e4cce0acbc0c80887c208 0x1a08508c7444001de270cc446c1800e5107073640d980ca670402c8b593101c0a6b1048742d2d208a054b3e324cb0ae38a043156012366ba0c811820b84c588a0048d201c1f080c2067c6499600551bbd0b4c1da6660860061c0005180c7cf3e4085242512c42120e8c384b5d1c10ab010012806b4b046005b64274903c058e4 0xf0480b871bcbe3443593c1931b832153f68b43d72c4390a6356e180804cecb109f042d0d4b5bf28ae81d1f2851a227061f015453261ed81d0430340830c8e769946856c1c46660000146cd90014bac06009c8101688409401acaafb226a43109882e364000d315c00486007480f37cfa2020b20248308b66919100403e13a218 0x960543100b78276f001520ca208a81ebd004f5cf0220134cb40c009d04c91256e0b809c8d9ad112c7e02036806a8fc0406d0031b04e10c5704d1d4204b707c20304c20018a072814a88ae81cf39c2e8025686110a20882a29a73520c08185a27a03cb4e0c5e6b002f502004483f0101b402940456886b39a5b4ae099f300409 0x5e64c3aa6e6b2062001511b58a6ada11c1090c568aa3a3c14b8609003538b26006281df4728c0406ce035f08a0a023020074f04801a8c40045802839100292428270515ca0101e6f9914040462d60800e9314290913830f81ce010daf46b54ceaccc2ec60c000a081c004ad9810a062ab9f69a4651a158e637388c6405909202 0x380731760001cc10502d53a030431119143191d0b26702a070b800007348b5b85b1a303d411545947045535ce70ed0321b40355c6f0a0ba014503960c1345718945109c9f0f163f1d80203682ba139ab0564eb1c6756801acd5475006a022d10d64f064c6e0c844d1a815505c570240100b86886b39a5b4593c862248b00a00a) (l 0xa11b018c1a1699a6e40282503e0c60d01f8081174096b8e1ab41181c0737023607413810052810b8358e9069ae8d4fc30b1d6bf00039e86b70b63469182ea5b7dc014a440888c768190da0501c8840778d81d04e1706b10d66300c1a848eb3d4c000e6b70b6347e19a0e9179d602a90771008020a09a822a07a82aa0c3a21bc 0x252acba0001ccb63471160b2bb83b04001e128e000c1731c8b53332808d22491162205a4100000e60aa8742802200c0b400d12d1942ca1450e4399d0118427a0cc358180e80c1d4204049414514bca3000399740454224305841d0203a8409090025d23638c9d96213e085994b607401c074a8a149489c187c02306bb0bf733 0x4080001ccb63460ba92450c6675840eec100079750943a41f0681cc0640a0ef01b507141554082d0180fc201643aa750d0e1e082f741780b446d3a8055553f2601108c14044049012100b634651f8ec84b3982200c0a5dcc2e00100039b8c0200ba828a0da9007702eae98b505c51c132f42e1e0e416d1185e061804440b4820 0x7c06400c4729f5c0d02f20795208a02472095be60ea83ca68fbbc150111234eb1e0e8074090098841b2031100d5d30060b996c68c1a5107cd0f6b0d73b0455da7c9000398458504d002022302071710081440c50354835482ea0e282ca0a28d44e85105f43a0304b018e238800feb81a05e40e283aa1eba55974229a338241a8 0x1cc0e7540200d2a282008f24750b80c8bc12808803007019518ca22c218d174bb9780800fc8e829072ee617018907471807154f9c0101d4204bc8040b63469a018506d4195bc0312bb81a02c1001b07e05c3401850d4760191400e597428c0c11c351c82ba12440fac764eb9760341243cebc1740b1e1800e3a1d0100ba84a0 0x180031e0980ceae81700e84910e2d40802da11006114100700a91d8060ba89025a8290d004048c6d7748191be1b888c360400c0eb08e042ab478500b1c03308c891f48739e2282003321950b28e621c44b1913b4368ed0da09ce1902838ded61c0228760190800fc8e81801b5145c0c040408d996c68c52f075554730c6400 0x585aa756162ee5ed5ec5ce6298a6357ad6116122ea5842ad1985840a39e95c55da6b9855e861228cc9141003681904804c390500440cc0c8a19bca90310dc544ab06e2a23fbe014c8100280603500fa858e292a0242ba41783cc12190d0071747c4125045483b88040f2d10100e2836a10a83aa330321140d81001b508941e55 0x7d51f83e2a5c87d50b90f8a4d07b5d905c16a0b44b50dea8002c25886a54ad0d2a7006854a9252962250892114d7893a0e90c80982c18a6b886893202892a0a10d03e02834410c5694828c24892349124d0ac049503825a896a25a894a24a894a24a890a23a88ca23a88ca222886a212882b21986596f9a464992759d8617aef) (l 0xb2a808b554fd168bb10b357505928648b254f9162a100b15050582a042bd58c27a938174848390e63281101413c49da4e95300ad4bc07d3586b8630180180205b000008118660120d44e52708841a87d09ba2255364452a6a88854d110ea99a21d5324432dc02155fe108a98a20d682104a98220d52f44129101fd7420fcb630 0x1a114420d5546faaa89534a928105e3460708fe0dc5451aaaa8253d29c8940907f02114d4682a988cf552d19caa523355494662a908cb5b88652a8e8c95519190aa2a31d54446328c08c5550d188aa1230d432186b9a0c250f860a87430141c17ea640be59c05eab702f1498176a250ba5e285d29bc2e5760170aa0a2dd44b45 0x10a402ea35a50b525ca033c00942cfb0c84b05c0806af95afe304c43355c817b822a3fa80c1a57f399910a0828dae09f8533056799b8a3c15df20ca45e9028fe8472593cae84c7c5b520d412520546850f54360b8b381e0a43c0008d481658f8e81e05d0181d2852603bc8693b1648cca3779a45e035a8d0a00a8842d5bd034a 0xf94ea58290408ec21ea91cbf12a1506154a2228461ca8eaa010bf70f14a7512140051291444f1c906a1c4a03fd8003940150f539c0f9078a1e28d0542a780d941754c020b8045d850798008ed0034a24a5adca00c405d46c402fa788c96801a52414445f4c91f0d8452ee436544d02d3fc1ae0730b4794840b28822282eaa165 0x538db312048423a4d8901c41cca73ab43e893982e5541ceadbf97cd88ec343e43291b904805569303d4115c0c13019c95088cab1ad5eb1abfe022826a4128d6a352888a011f56f6147e422c644f00d28da97044502c445691511ad1481d80dac84b0500d46a501834a820a0728f8ab5fc6098ae41b119651036505d40f5bd851 0x7b2cee6168f6d009988270a478060b03151914765ed02b1ce5f015beea2aea8237a3a556af0f0771e02ac8a20d294ac3950695123b4360e96c80416024a09a82632a9668e38dca031d25a2826a89056027d958890b819664bbe463305148250314d071b54a40651b140951b548151194237b0a3f2194155211412960e8574ca6 0x444381bd851f904a44a830a43a8dea36a8e4a24a8a53219ab683104e148f04c1752196f80d087140dad25585c561aa91ca0906542826a1982781b70317f059dea67b814a372904a19e4fba0046b517d6b2580614372988b818edc0c5e0d215147604480ee2392816a1caa88b09dc1bd1d2a877a052e0f5f7052b8f9db0704e1 0x4b9871bc13019f96889aa42a832a44291ea3828054312946252072090754b65758552828a0aa82ca19826002804bf16482ca712907df3bc5c4b02858d85653400f15c24743b5452f50abee390754321baaa650f824a20d881477801e0375cc8ec08818203e49a1e0aa82c189c02033531982ea42a81ea0628e0a42292ff673ba) (l 0x3c7416ae9d07142fa88cba058f0c0c71194360e8a31639b81ea722907dd0d8404520b023b950e330654875039472504540237a8dceb47b060912d47238a90ca0d2912a11960a58a81cb4983ca510821480e96ce0d8c480aa4b2922a0105652c5445548cd07029723bc947fdf3bc4658dca39a8eea01aa0c06148652d5c364895 0xe0f85abfb8295c7ced838270bd9670581aa86ca3da8ac1cd493321cda7e8cd070297f2377e07be160ef0360921f28d481f54a1c732237a8e8a07a8f6a6c2022905811dca8719832a43a81ca392822a01e8c833984e03089d1e0c74503d4520b023b98cc19521d411503947250088aab1ad6ea19a1ff92880fab9cbe02b7aec28 0x23d46650c8f8a3101250312502e45301c814d55e48d3ca63ba826f101548e519542223a8a2a57a902a0107548c55752b89c3f78c65507d41c54d84f15b4ad284c0200c1d0e804155afd823e16af15002a82ca1b01e02588ca3fa890a919b2e419c81ea3303b5018002816a6d7d46f22e392dadf2f811203ccfa4232c54823652 0x1f50893c580383842641915300041294a006c4c8603225ff8c43b5ed84456e08be03003177882e05a83aa45aabc0cbc045648287c7596fe242838a09be4b050487be28288aa01095527549a5ace440a598960bc112141c504df25ff934a05288aa25a87ea0d2808bc112141c504df220fad7e6a2904a07a83ca46a8a4a290065 0xd5105c1a5008f0577c130156023f28a6a45a83ea472885605620342be80e588c26652d8094a8703751416a1803c54f25551ec21ebe6728c408e6412052808a8d7885e4402005031c5573107c0b50489b09e190300792944a840a153988401e142e8805451c007290ca1fa8c60d2ae6203994cc83c4c0900f25473cce5039602c 0x8f194050aa7e142e240256f0b638618009965023339c6207e8e43886d1c205f4930fa125949b5b0d24bd52c556150a384eae12656c3b9089c132547950714cf5ab8820342a436d4430cd132c542959ca403cd51cf501b815611c0a142050c007a8a4a43297df89af012098f03144ad1a7cc8d0a29007524147d50114bff19d41 0xd6447c2b5bfd1609a844a48a842a47a832a3528e41752394f33b1422da380eab1ab5040f904bdb22e2a4ac010a8061ea902a10291ea342ee8e6b3156531fd422112a202828a0dad50389b61bc605ba2d2fb421813c0d051ed4ca9143840a32a847650bd5209562477ab68f01804f0001297c2080e2e640c8c4dd816797de1918 0x1eaaf00614125048f587ea38a906a35299ee799d8bb1bcacef399eeeb523f9c0e53614128b121513d8c22524541951c82ea1123941851c907aa39a06141f55a51ecb03fce80d04dad44eb508157a027795a11e4a8d7874b399eee3923f02a02ff59d1f0a297bc635a99fea92fa2cc8f8570bc0ac6546c363cc8a97aca8f8556b) (l 0x42352454d650d15937d5403e48a50c07328eeae9dcc143c4251ad4823e2865c60c3e10a84ca11adf81d50f58e2b170135e001ac04da86808811abb02856a275aaf4d8840a67f9e6762de40354b08548f51a946571d92d68f653dbc3310c9e53f04da93aa17b86808d4a15a89d6a102af404c754132846b7e1f1f8b8011d132ce 0xabc5487c8d78385f75d60ecb39d4ff53edc4250581121541b51b149267b844bd5633f834a190fd47643a254bde2618b877a84aa916073be4b654b83d625aa744309c7d380a16fc2da866f8aff235b132ce1fa834a3a28e6a01810e45a882a3ba28bc13248cbe09f0812a3ea832b29900a3779e6772920a122926ae2fc868df88 0x7191d640d0c705204aa352b8410d62a1f0a50f9d4158ad6893936a51a940b89e0d86033b541f52d951c728d49b5b0940a76aad8bc833a1510f0c653a82b014506951cfc4f04c6584c4b50cb441d1afdc842aaa0f8541fc7f507d4b650b3cda51b546c524a91e10ab7c31944b5371890d05b29b4a22a1111eeacbfa5c0857121c 0x8507936b89281782082832a44297fe491e5065e07a811f6104b5b9239e2728a0a44aa546b7d83b094ca6b2807d389171042a0a2859e3c22797124c2de40596a081f089e974c21536d5d2c3413aabebd87125181ea960f856b7cfacfd5289c020daa661638d8a49023c5d472f886432bc433f0b3f5547f3895b2b41fea1ebb7c3 0x6704169230290ebe967baa32f21a22f219b4e192b85c78e6a462ca4ba5058e21a1f1f9640180a26028500814a2ea97c1e14725a09c62d28c2a152ae48635880db0ca508d62220fe422ce40c50394ae171e38a84ca2f2884ab8a3d151bf5c1191ee9ac6b5b96ebe567b2aa2e41ade8fd52d9483291713c10414a851c0222f845d 0x8252154da711947a51ed427549832fa842d51b942653b54645039429503d461521d4db51e90cfe6d796616a8cca37299aa132c4441fc645039429503d461536d47a433fad6e45aac5aa5e19ba6452945e210c95c2e3c7452356625da810e33a8242955cd6e870bc7f51ad4c1513007282dee98040d52294330a14194dcf86a90 0x956a7ab9219d87b78c8ad41aaf0c3dbae82898865980467538c5c594ad7f16050f70c28722d4330a54115a88c2abaa3e942d54b97e02d590800b718f89025659c1f50814897f1820f928b7f07950b542e36cf1033799ff013c40cde3cadc77f1a8355e3da32dc30f130652fb5ae88fa522fca0f195e52012806722c646a52494 0x43f5512f099427558b54bc6c574c74503945c528bd13a0d250056e5c2751b15775980ff5287c12612be008ce3171519f9486607ad4662012354bb522d42a0644214a8daa6d7854a3329a0a7ba966a012cd00ad5f001c8121185aa171b678819bcea5a8d764812aa5ecc0d1f170481f27d2c61284014fd51a15b60980b549f519))
(n (l 0xd0cd30f100dd6088a48ad00405547f03d5b0293e4b14af0a8217882900882a13aa846c507d44d50015441dc0f95f2973b44a7b80fa81608ca5da8540c852a36a900a26074510904a42a9b6abd219fc7c4812b2ce102af28fa5227ca273e83ba8b85e10fa8c8530d41604ea4028981d145c51d94ff56d1c6571ed4ea53a549045 0xa93aa090a9427570c2872f545ac723138d6e4005f201822a40284687350890c1e10a8288129ede102560071ae1f8a82ad0c360e37815d0840953ff09143f508d402212886152932b3f1025543c275369c28504151c10dea99aef7a1b0293f40102551fc339092c52bde2054188a48c51f935be090a542b526d424438a8e4a712 0xbb18dce611c6705950c4469423a20aa297a743f942c50404caca6462c863c0c8f577cda70a95c30a1d19f0b5410094a0b2f3800d74263e3ca8a3e7d2864fff1fd09de18a94aa210c142e528147e4d6f8c46572454b25183817aba649a864a35a8d2b7a262a1038062a082974ba9fce000a578805ca00bd980a14125208e43216 0x835af8838058b05107556dc9950554d8286142824a0b2fc5a0fe16297aa1a2a84bd19984408505543450b15423606a5ee2373af69acf2cd4f951294233a0012130e86f2a1436544e0c3e8228a64c3966b5f0d8501146d50b1782068a2000ef0cd542010ad81a9708ac6b57820c01cd034502142b53f942c52d545a55388978c4 0xb02417c80deacd68906f5bccc354fc987758d961ca826a5baab874d54f0cd4032f14574273560ac9d638ce382974a5c2868a6b2062001511b58a6ada11c2f14862b4005d7e45c2fd5868a20bafa9095507cb75570f9012505941750c968e08ded98eae2978e4a0aa9f4a34adbc188dde190c54ac0eaa39aa15a12a303816a27a 0xe2aa54fc6951d54a151bd4315f285ff9a616397592ca4129f5a14a50f8dce272906a011c964c24604021436544e0c3e8228a60738cca19a96eac18043051bd4685f4c51f008dea5fa9a61638daa46002008a18297cabfa0d3cbf52dd40237a868a01c8588de46a882e4ca931e51a946d98a5e5a060410455e7c068a080bc504b 0x9403197c7350753089834422df829a8a8a17182441a9097f0ac6b01802722d108115720d03586aa171b210de5a21022afe80824852ad1ea97e7103505dc5355f1bf2420a8aa1b02a1022ae412429568f54b3f7ca7f19bc430ccc051c15804af7fe599ee38af98057caacd0f1352a5e40a1c94325201196e28240555cf13113c 0x34522b20540408d449500b0408905456196a62cb9059a0ea93934a4c797c08de6a0112488051533473c33b89f8b0602e1644296f35008903a50514b8510a91e2e0b854ced3c1b0a94af10ad1e562de2184e87e2e46170b20cde262da5c235450826286aa11af8c107c7b4187938b7f05852055c6f3cf227da884cf70c941672) (l 0x19bd4410c8555221487411af68629098b912054d2d894c42f8c5550d9423512547e57c04322f8442c80b482e10a533de4adac709158753f1085543daa2a5f29a4d4663788150f7510eb8267cc01027c14c747c086aa2921b554228001d5aa352e7ba9fea21892a37a8daa47286ab3d041f820187a06bea17c168215125a2bfe9 0x183c58522d4007b0934a0182c90b5417c5270c54195ac8bcfc860ab97a1551d6ac132968e086f54cd7708f33eb08a483aaa1e2e2874a192868a52282611713d1608ea0ca824f0092be99b04329128884287e0401575319bd54f0c144a51694325289403720885125416606d5152f171360d2e5349a890aaf102a110850f04f53 0x7fee01955f825a820b85015513570860c28fca1706892193d08455bf28bc2304c6d722d45170b948c5001f32e503250d14a45719d42107a019a11c9b6f1015a9722d48d58218e459f8aaa006fda31a90b5811ffafd85a8207c51596b299810075631116b040f6a3e2918ba002e54580113941a562d11888b58207b51f159a4d4 0x8888bef07c500838a9208f45c7ab7ff9041453500f0a1e4490150160f4b4ab6ec8aa49350a1fd0846098b0acd190484aa0bf31068c9900a89906f10445007605fa481114465ecc3c4dc285d2431e910f057d7e33410162e723936de1e01051a155ff0f025ab70ed4ba16b0a3e8422303862a7902a02ab6956dc16132a3d16614 0x20b06147ef1902bf201a166cc264c2a23005d431565d230f90cb22410b0a1ca80ffeb1ca0b0a18ab2abe209aa40aa32e202b007ab11d43c02c78841acc28fc33b4900a09916a18ab28993426aa8cf80c92231005b205566147f822e40f8a09ac5a72e862aa2e007ab6e29a864a1a2948b256b1abfe11285d6ad5008ca3d0535a 0x1fb8c107e5fb1f508c5001c19507844aa07861820fca12291aa030195209f4098f7902ba946377866a132846a1028caa0e286ca53292681f510e186082aa9800087633844c0c55600f6af204172494c5922be626415942f72215034ab0d14a3507949871f5435529541b578ccd5a78852acce25a8b5882a18a8481094395a49 0x673956a15a862a532ec650f870a1d2954a2920f641fd5e41d82516708981aa870a53a883e312bbc1afc92448a08961848c2a0096e883bdc40604ca11a8c2a2a03952a5580047d14687e262fe6007b2390d149442e2c68c38540036901847a86ea5328c0a2a03852a1580047c94687e062102950fa161e48a5e406c15d63411aa 0x2543dc894cd20a94974412922a04283c46b15002281aa312880a213291a0a315014280c0757e812c85a588f0c7dc2553042097ec7d424141d56e883b86c078030915001de405ee3186493411a83400570e48c2a0f1cb5d3c4415667f084aa05abe5bcc6651eee13a848ac9050f8eb2dfc695711fe2112840a8d05153c002aaa6) (l 0xf599c2850c03b09a44cac40312141dae1bafe0f483aa23ab9028fc1d518d482064375c4031214058e4aa60987246150e18c0023ecacde0228e0a50292e8240451cf008c12467dcbc930e1200452f82028d6ae278d2a2dafc420509d452dc30a1d6b720945958a086ab6be007856be126121aadc7862a532ec617bbcc5eb3ddd1 0x817b00a5e532a39e1200215ca01f984128251a1f82b14ad50755180c6af201d50d80f073f08d7ec7d4341c085c38541ba20ee212de424008a5f04051ad5c4f6002dafc423018122840bd95c8a308d41620f1c9181f122345afc905245546012a29a86ea01af0552336b122340a9408546031ae18609230085460152890ae40a3 0xc9c5a8044294aa6d78dcbd8052f0f143e52b94aa50bd492192194c3f91e80c4a1ea95aa593b0ee0aa0c2acf2207c2a51a5508044d483c44038a948a532862a1c2ae61eb878a562876a552950a39049449c422a844b0e0c28fcf4034c5022a84420b26d2cee7e092600a8194720b338600883b19d4ce226508ea4d22a1c207052 0x42908b89391b940c6d5261c2b512b049d8fd05023d04f289816ad5068513e9ea0342114455c4882e81964a7102b528d680487a07501851a55330f54ac51c97f2142a39f8a01a3409677c4e283d04f2b087af8c616a883e110e966ada1f689c82c6662867d1e8275436e1106153ac24004263c3752c17f27b78cca380542bc0cb 0xe9ec054108aab03b5fd83961c2962a5220a551c728d1f8699138b087b0c59790894aa493b4a913581fe4a7e4b89e806814aa5fed220885186aa1ba960a377866bf992ea4d2e2cbc9e8069fb15604428fac5d8fe05122a800a9429ea03468d45df791ad5de0d7e9d7a11b9c995920011a25760aa0c6bd91de0d7ffb1600440682 0x50e141f8c09a5449c3d5438362e3074899040f17d5b314bc6e7105d337a0e9289222f41601287ea57a860a511090ea0134f4cf091c09ff4cb165ff83b8c60332852a31a802a550700a8d48d6a3ca0cbc6c548cd97ff052a9eb0ed4a8402a94e8a6452a9cb1f5e4c7b451dd682f43a802aff4931f91c267bbd800a67770aa5e01 0xb50394a6078a28aaa01e9a92a9d42c85e46a55d0207d14754033ca601ca3b03c52915e03d1771a843963d052478540ab08550c0163848a49adcc143dc60c3e5a38bca0d280bbbe831a13bfc22282a9d1059569d086adbbb4e89f80aa458b816a026d1604aa55114152bf07fc148018a4e16a878a152814a01ec3e52b5424507d 0xcab51411356d7e4e305b0843141a1568f449c275436ed724555b5fc18d17b80e1803051294d200aa0d283cb24066048008b61ad47501a512949f410a834cc9c84c8373968a00a848a38293ea4c38a46b10a3ed5a365c464dc7932a1f2880a582862a596a91dfe4528a488504804e255245037295418144319811afc426518143) (l 0x5105c6258aa070a04aa1228e2a0fa856a312b668ac49bf9c607ab6490e0b9e3128dea13a9e408d4a37039406d840a010755008ec0395b14d82ff0002207c2152085624dfc3850fd64c012a002207c021509af48ba925e4b2081432d10710142c748ca3f2b94d071094b25229432110cd4d24ea8e412e1850e8108946f5a2b579 0x7a3160e4bb10d54bef70000a2b1423514812002056a3cab86143940a6d7b80e1aa86008d472529540203ea120d171414ae48d2b73e11a804025422b60ad51e1b4431fbd80854522a094004a83ea121b9729543013091851c94a1436b916a88a86aa1e2940a3197de0d132e0780fb439d18f1088aa5aa944365048a4b6510d48d 0xe1110943551ad42288ad2595a96c162a3c0a454048f916a31842af603c50b1c323ca8e6a0d132afff26dba46956c162a3c076aa81b64072e34ca07a31619de21296091853d836bb6a80c5930e00014002207c245d48647355eb3ddc245c21b16e3d3248b842bee02a53c8132946ebf0023b082084a57a461620f03971a6500c0 0x92f8875920aae3834e0bdc6e50e8440bd06c5109436518c4052797e31778dca2a008d8cea3b2858a03a94abe9923e1da86aa22a968a592883e4e293aa012c86ea8911144652d954215a874a33286003971a0e4b28111500afc2bd230b10790408884a1aa940a0d02cf70000a08d50750900102b56e14646e55e85824614f6386 0x954b00d87b00d17a4942cd14ea0b09f527948a48cab89f2961ea964aad68938e2a6d3bd81b00d0b35b10585809f50276b90dc51e146a508c0200ea6d7a35848a1ea964aad68938e2a8d7840a8e7844b75715cdc51c55bb58e392096add20d147851ed4de584cae5109406066a3d2978a8e384654afe87a835a92474266f70825 0xecc7850996520068a3f07857246d5b9f02d4662e0291c900939c7113869c24b9130048a5aa2d104cb29184016a0f06662626aab8eb80a46380090d4ae0a703c4b50914d20040d9407714140550c156a70181628f4a4f281aa066cdaf2d5168b1c0f0a25a89abc9090182cf5817bff0056dc04dfa6f91a8f8e04b56f5078ade20 0xc142c5780111ee0f41cd43c3dc1d1e90d815a842a18a8d6a50f8ec7397c056f71d042a1e1e021c283c024e328f84706a512d4435c608b0115be832a8a3e2029a0e0b09f5369c9e51cfd337a00b007529d4cf77480e2a0b02546a510d692078089460710944a15a84ea51b86c7153d40685b22c97057e01ea3da83c3c8af3804 0xd9c025343fe222ad35e0454dc46500c2f52a147d527144952e54be5129422b92e13969ca45ba6e5c4f558928b41966541523c2b928784e420354e402aa530725713c0ed8c592fe06ec6cf7b83a3d21b02b508543151ad56ad7004ca1b07851d0521ee400fc82aa530725713c6b5553c76766470505341ebc0d4be180de06380c) (l 0x3092a18ac90f0088cfd35cac59041a99c6102004450a56520068a3f00972b0063c09d44d5b592a03071314c2010a3da9e41f94b1521944555b822f96ea4eab158a1e20f8e8a09178c99e5e63b83b05506e50788807e50d940fd9ace3a296ea3b28440dd4b15719c455e8a901354d23d409d4355280011121ca8a862b243c4172 0x52d1e981b2bb81e14aa0e0a1109224a896a5da880a5ba898a2164822a53a2994e58faf263da28ee51a7b0a41681864a1d41d553312144a52e96a2c06f2fd447510d4bc512d432c1520502929fa1481d8928b40ea16ea1e78f2a79798e3789aa1b2870a26af1030811a824b6fb305908c4452080428a0b24083521169313544b5 0x59024299c1354bd55b822f898a5da980a22a98417821805b3e9520282bd43485002a50e1402174932e380b3ffc07950081ea52a87aa510886d38a0a0958d6a711d4821c47754cc435473d73107cc0514141223a8044158e04ff94aa086c060c58e6e1110d43df1d145423410943c52e144c52f16a2c06f11144951154be51354 0x167f22542e5920e6214944171214c151454c22d3e2f25408606a900a91052524866bee107fc20bf1482441495936e3c02110b2807b522544950c3c5e066a02a8f456dcf20bc20d47a116a252883e54aa22e55ab8ce5da823cdaf308fca25a88ea602a38e0911944e52f944217f898a26a978a61a89ea3fa13bc72e121d5844ac 0x2dd43350c94345d98e6a1496cc092aa9943e61028508c7950cd40551e8c01660cead95a5c43179f994ea552818a33a8203c0c0320490938252cd5b43e4c3aec22158400451530824ab45e44aca414e3c22d44a50b17c00a4a2004853054c201de41afe601a0b94525cac798002c5f0029288000906a8196ca45a894b2709b590 0x1f010896caa3a58a4f8b6a1ba8a2a44aea601c0825ac040443ba8aaae4154f01123014d432517544a52082628064628dde27a97ea28286aa4c7808a542835c8eea8197483c515027a97ea290d54c452d9c9c500ba48214aa34b21d4076096a5128c77d03f52a82f1e8022bd1896a16a9448f45c7b8ae312b9c921570bc0ac4a5 0x30546bd3e23c347cce0805916b256060a49c782b2918a2caa34ec16192ca4610e82573cb74d0f99c100b200f52b030546bd3e44008e54104a5e2c5de4229e40d108be43a80629941e3a394cac9050f1554535618e7a2dfcc23e47282f03310ca823c2f802a16153e234d8c0752715667a0fd3147d19f149438504d48a52ed41 0x864455dc06511920b32149f24540b5031608294798e378b2a2c2944a0aa828a118065e2886322c291ea2aa932a4ba814a5328865011aa4728aea2a2930a4b294aa793ca063e194787908c523189866a015f85e221d486518fd3147d5ef178c300a50394f054611822a5aa918a463130cd402e92338201d1446183047701c272b) (l 0x61ff017acf7704a86982a1ee52a82eb312098094a17e8600b6a171b210df0e06651cad5e3caf9c4a5404f5f1e8098519bd4c3107592aee531160b0a4aa92ca5f281fdd55047c1c28fc8f526d7cc02be4ba8aead3092f2654d30b1d30533de52522a8c75120de5ea81fc2e4b052851a82ab2118fa474d7a829d492c8e5f203018 0x33ac70a440e4ba832a392cca75968eba02d0baa2e2934a372832a311789a2a90ee2f8065caa3c107c4252ed5f3369cc4506d4d1ff2818f97fe5f2b86e0d2950a414d14cf7a4944b2a30c2405216d4123c2fc496004a19fca750656825129835a896a04203d5c472a94ab501d11593cb392494caa30c1403a1714725820a51e60 0x115c8402105c1e14ad5f184f3944e2127145052616581e0528362827b171492527947551e14c24a33e2022a36ac041814c34337fc6a60a64b464b2b140b405298c9e5c902e2952a60a519f006d5135408408aad5e530ac52b540744565028a408700c134d15487149e42c46f105c12d8bc94c5f51715222481755d844d2a68a8 0xd42e36421be1c0d4ab578fabe712d5013d7c7a0271493519bc5e2986205305c52655dc4abb934a5f281fe0e147fcb0d1f27d7cc02be2dab4c24bc9d534c2c7180c41db462255dc5f5d680c3936a3628dea3aa8d6aed2aabd49442060b1f4512c522bc8553d11577650fca09a8a45273c02e2c382494a0527949454b557c0a54c 0x7850295a42797245bc20c6a51b5411505bc020a6e581e0528362bbc9160beae9924a5028eaa20a8f2a01936a2fac180b83c2c381bd4175459440985aab0197fc188bea3027231882e781d3249512704822a11145c5c598e8a258a457b25a9862009aafe04a19fc1b5199e8e08ded98eae190cc5addd4c308453012942fd0c017 0xb8a96afa85f1e914c3109082f289aa0924b1b541150b3c7343528f2a04a19fca617aa07f04d47855abc16d958a4a28d8a622117cf022c17d49252814755105479500c9b545837a882b913fe0bea3177d026a29382bb3c12c092517d60c05c1e14a2704822a28b8b8b2d0c55f18fea3029dc13541359082e0a6164ad9086f1e54 0xa7986a51faf85307160c398695774dd54872695183caa14f791147ef1a473c92c18da60a3638cde5928c6232936a2228869ba99ee6322e3d5b7a2b57fc2218babce59b09c40e5789381e7b017dbc2a1efac8c001979018145f59104da8bab31b25a9862009950a212986a2a500262a3b8272cb41fd4b257817c769263c903028 0x30a7411af6a0d5793aa2fabce86c5f90f1986a84a98428d5e64362bc661a9eeae50a1517d49d51894605055d8606623298c8b8f03bc02136a222ae58bc461eb2400bea312a30910022057f220271000a89a53a08d7980a1878c6bf193ab2d00b5203240beb2206252754087c8818782623618a478e2a432de45f528d4a15720a) (l 0xf51d14ae5141451504cc9532dcb37ad25ea4578063dad2828bc91f64caa551077326104a5aa93590ea6318d45f5141479505146d50594031457120f6a64a95ca5fabd48c742f1e838be5ba9b4eb5f98e880465bbd295ff25945e5698497863e49a8c45e3d0911f2597961a3e2f2833b4f8c1651c807b7c9c950c20ca132a4d29 0xfd264293f4e030f0b8012b958619eee123147b5a50517d25810efaa521c3d57d13e68d577c9034a3a29089f14f822e13de86152b95ee40afbda855f03519fe2a28a0b01081517d4ee0d2aa23261ec26b9704128c6a3a2820a2a28aaa57296aa0d1ec444f818bde4c60b79dc1a554464c0414f6104a5aa935834971ef26318d45 0xa110d3c1340824cb500bf49f94fc27dd2c4f8834a6ec46bc62509035abec9345573c5f52a00180a80d4337958911202830084da888a0fa956b9031a105ca01a1713265498518949c517d4b35cb00df21928bc40622b00109b511141f52f149253d807a95cb2e01a01885f5261462584c2e3e432501a866f03d4f62903210c4b 0x3238e8a09051c5471bd46209021c5201179412dc26127bc8752c944f603ab2e01a0daa38283aa7b148190815ffe932149fa70187b0cacb38944a2ef0731adcd251f8dce591c847a2e120b72e491484ea01443c927245c4201c49c11c8c56b717949229261c621900c52112fd4222e28a48151dd28452517848a112c941230a9a 0x20e22126146211031c84f1fd4126900b70e87784ca5904804fb73d8796e5d032e0431908c3de0d00050cd65c441297bd548484402a20ee128a63a9949fe454a7f51948b857f118eb1f1fb421865126b29c4b2a0ba72e70aa24b8f311463208c450f0a1d5b70b14855219402510882603f1149847221c98595adcc24d731be402 0x770cb50887aea 0 0) z)
z
z
z
z
z
z)
open T8 in private def allData : T8 := n ad0 z z z z z z z
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c0_ok : checkRange allData 44 0 (BR.at allData 0 0) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c1_ok : checkRange allData 27 44 (BR.at allData 12 846) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c2_ok : checkRange allData 24 71 (BR.at allData 22 464) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c3_ok : checkRange allData 64 95 (BR.at allData 35 267) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c4_ok : checkRange allData 64 159 (BR.at allData 39 489) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c5_ok : checkRange allData 64 223 (BR.at allData 40 539) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c6_ok : checkRange allData 31 287 (BR.at allData 41 803) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c7_ok : checkRange allData 14 318 (BR.at allData 54 773) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c8_ok : checkRange allData 10 332 (BR.at allData 66 332) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c9_ok : checkRange allData 12 342 (BR.at allData 78 871) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c10_ok : checkRange allData 21 354 (BR.at allData 91 449) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c11_ok : checkRange allData 26 375 (BR.at allData 105 449) = true := by decide +kernel

private theorem core_false {g : Table} (hp : Packet g) (hm : NoMono5 g)
    (hm6 : NoMono6 g) (hj44 : NoJoined44 g) (hj53 : NoJoined53 g)
    (ha : Anchors g) : False := by
  have step := fun k ci wi bit h ok => checkRange_sound hp hm hm6 hj44 hj53 ha allData k ci (BR.at allData wi bit) h ok
  have h : ∀ j < 0, Holds (val g) (unpackClause (multiLits.get 9 j)) := fun _ hj => by omega
  have h := step 44 0 0 0 h c0_ok
  have h := step 27 44 12 846 h c1_ok
  have h := step 24 71 22 464 h c2_ok
  have h := step 64 95 35 267 h c3_ok
  have h := step 64 159 39 489 h c4_ok
  have h := step 64 223 40 539 h c5_ok
  have h := step 31 287 41 803 h c6_ok
  have h := step 14 318 54 773 h c7_ok
  have h := step 10 332 66 332 h c8_ok
  have h := step 12 342 78 871 h c9_ok
  have h := step 21 354 91 449 h c10_ok
  have h := step 26 375 105 449 h c11_ok
  have hlast := h 400 (by omega)
  have hzero : multiLits.get 9 400 = 0 := by decide +kernel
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

end OMA.E107H1R1H3R1H1R1H1

open OMA.E107H1R1H3R1H1R1H1 in
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
  classical
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H1_R1_H3_R1_H1_R1.H1]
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

