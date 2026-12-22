import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H1_R1_H3_R1_H2_R1
import Mathlib.Data.Finset.Card
import Mathlib.Order.Fin.Basic

/-!
Bitset-based SubRup and mono5 proof certificate for Erdős Problem 107
step h1h3_r1h2_r1h3.
-/

namespace OMA.E107H1R1H3R1H2R1H3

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
  g 6 7 8 = false ∧ g 7 8 9 = false ∧ g 5 6 7 = true ∧ g 8 9 10 = true ∧ g 3 4 5 = false ∧ g 10 11 12 = true ∧ g 9 10 11 = false ∧ g 7 8 10 = true ∧ g 4 5 6 = true ∧ g 2 3 4 = false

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
(n (l 0x95a7798f9dcea3e6b78129def8ae51a98f9cde04af7be0951248ae4de11725348ae55a0129bcd5ba762a9fdbce5316dea8f9bdea7eeb794b697a63e6f796d9b8a63a6eb606512463a76b18e9dbc5b26e296d9c8a15a77bd28563752d65e18d9bac9b662b14b597a 0x5316e298e9cad52559e28e9bcd52d65a0159bde41c94d24e59bd04a6f7856bdef04966f412569b5b66e314c597a5baf62801bdef09677bc569cde009677815bdef26f37bd8f9ecd8ae4dea9fbcdea3e73798e9bcd53165e24e569d166f7bd4c5b7800497bc569bde 0x8ad51a94c697a49d58d25d96bc00737bd8ebdac9ba62b52b563a9ba62f54d5b8a8ad4da40129be05677bdafbdce00677bc0bcdef04b37bd4b687aa3a6b35afbecd00af3780125de026f7bd2b593a63af2b54d5b78a7faf3629537800567792a58379b662f16e9c8d 0x4ed25ea1b526904967780125be0166f7a5db69c066f7bc1256bd8648d218e9cbd97f9a7619524609673793b597a97a5af41256de92d5e242569be01677bd4c598a4ada4e96dbc8a8ad51a401259b004afbd0712344ad18e869bdef9725a2d1856279765a2d4c6b78 0x9396f365febcd08d16f82345ef52da5e22b956a00577be5d98bca7f2f7aafbcde06737bd4d59ab8ae51a012469ba7aeb354c5b6953565f14c597b63e7af00125bf15a6fbd8fbecd095a77d0715349ba6f3401bcde82c49640256de4b16d2012bcde9396734159cde 0x93d5a6d6e9dac0af37bc12569d8ae51ea5d98ac63f7af10716340096f79294638531ade93956484b1a4e8569bcd82484d65fb9de02737bc12469d15b37bc1269bd9be6b798fbcde63ef73829bdef4a958dc019bde095a6fe1952384a9a0dd4d697815af3794d5978 0x8b651ac234689004a779072513016f7be5f9bde00566f429cdef05737bc12569f4b1a0e92b683a46098de5d968c15a6f3e4d578c63f7ab26db8ac0095a6e4e569b9395a3415bcde166f37812369b00496ac25bcde5b26dea5fe9bc5bf7a2a29536800af7be4f59de 0x49673c256def9be737869cdef97b66f012569c9315a6e2cb5694a118dc2569cf9ba6b3459bcef535a5e8569acd535a5f14b596a015a77d4c697800a73794d597a0095bbc05bcde97ae7356d9a8c93562b25b678997ada752b483a9355a2d0512349765eac12345e) (l 0x491af62d95681a2f7bc1259df04977bc029def04966fe6f9bde9bee77a1b92688b255ad5c9b685baf2354c59684f5a1f0129bcf979a6f62c5469004a7bd5c9b8a5ba6e354d5b7a095a37823459b5356da2295348015a77a4d578b095a2f4259bde85948d025bdef 0x4a6f00259ef00966f22cb56846094d14c598b63f3ab54d6b7a82c49594d5c78026f3794d598a095af3e4e578d531ae294d5b69048d16e5eb68d8a54d1a5e98ad97a5a361b23690095af8269cde4a964de4d59bc8a551e02345de00491798f9dac055a77a195236 0x45c98d0129cde5bf3ab52d683c0055a793c697a4ed59ea5fe9bd81d84920b5124972da6a1b524608d1a6c69bcde86d89e64d569c095af7939467841d584a2b53460048d156fcdae4b56d214d597b005677e4f5bde16737bc019bcd5baf6b068adef4f5a5f0129cef 0x966f60951285356df0258bde4b1e4e816bcde9bae7341269de095a6f62d548b8654922295468004916e0521348b655ad8f9dbc97a62f423459e00a6f352d594816f37bd4d59685ba76314d687c04967341269bf0495afc129bdf9bb62b128564797e6f3a5e98bc 0x4b26d192c8a3797a5af209125646158dc2569ef8ae55ea1b9256095a7362b94788b255a22c546b9ba63356e9a8d00497381269df93d5a72095126015a6fa4e57cd4b5ace802569e9799e359fbecd0966fbc125bef97ada70012bce5316da002345b46498e25fe9cd 0x57a6e366d97ac00495ba29634897b5a6d9fdebc9355eb02469de8ae4d146789de004916423459d5bf7ab16f9d7a26b37be5ed6bc055a6f65fbcde86e49192a58479be637a5db68a9bf277802569d095af34269acd4f519f00159bc00496f0012bcf004a73a0b2135 0x4ed592a1b256982484e001269b4f159294c697b535a6280159be4f12de92b59484f119e92b563793d5a7801256f4b5e0f12a4637055a77c01256b5bf7a68015cef4b5a4ea2b93680095a7c0259df9bfa6f0015bde4f165e98f9bcd9badf34125bcf93d66f01256ab 0x8648da16f9eac0496f7a05123404962f66d98ab048d1662d958b015a6fe4f569d15a2f341269cf9771a6e5d96ab4b1ace81bcdef8304a6c1268bd876c9a01256cf0495b7e5d69bc9bb66f21c2359576722c2569bc09673bd8e9bac97e62fa5f98ce87249ac019cde) (l 0x49a7bc01569f055a7be5fb69d9395ef52b497a4b5e4e92c9b3a0566f3c059bcf055a6fa5f96bc004a6f54d6b780095afc029bcf5b6f1e14b56788b2d66a0b234593962ae6febcd9395a311756235326dea1952349bae3352d5a4685d88d26cb78993562ad294678 0x95a3366fdbce535a1ec56bcef57671ac02569c87189e4569bce5ba6e300125cf464d9225f96be97a5ab401259e872495a2c93785baf2b41256bc09a6f7a0b25694ede128256cde0566fbc0159ef9395a722cb4694ad64dc59bcdf4b164e92c783a8b9523468acde 0x8d1e253c784a01737bd6d8bac005673d4d69ab9355a300159bf97e737a5f9bcd0055a765f98bd63f36b94d6c7800567354d596b86e51a21db2699355e6c12469c97e5b78269def0491aae5db68c4b2291d5d9b8a005b7bd2a68474a9591d4d6b7c8648958169bcd 0x8ad4de22e946d9759e6e09625882e4958256bef0056fbd4e5b8d8ad526a29534797f9a6e2eb46d576f1e0015bcd5726de829bcde095a6ae5d679c08d16f40125bd9355a6c25689d97b1a762b534981948d24d57ab9b65eae2d54688648d14029bde5be76b02356de 0x420944d3c594a8b2d62a1923464b2695939567886e55a16e8bad9725a294c596b4ad1cea0b9568049a2780124699bae2b54e6c8d82e4558159cef8b951a61cb26946958dc059cef05a6b34569bdf9bfa7351b26384ad25e12c497887149a52c4b789395af65e9bcd 0x8b6d1aa1d627b05a77bc16cdef1af37bd2b584a004977d3b594a00673bd3b794a9bb26f41569ce63efab64c578b97f26f80569bc9719e6c012bcd095a73a1b2356095b3bd6dbc9a4ad5ce92d583797e5b390812340096f3a092136004b3bd3b594886589613b584a 0x93963354d6b8c9355af024689b0495a24012bde86549a25e968b97662ac0256895be6f7a5f96bd09737bc0129bf4b571220cb12953566324f59bd53571a56e9bad67af6b21d526953571ac029bdf162f7bd6fbdae53571e81246bc049226d2b783a87649ae9fdbde 0x8d226c2568ce08d5af81256ef93962b62e548c82d44990756138a559e12b498a4ed25e22d546a92d5a292c583700963795d9b8c5b66de12d9b565766de02469be8bad67425689b09a6f3a5e679d8a58d1c169cde00491740259be8ad4d28569abd00d17bc23489d) (l 0x492241269be4ada5e93d487c4b5a1f13d597c4ed21ea6e97bc46d58dd2b593497f9af21cb5784ad64e13b468a091af3e6fe7cd016737824789d4f12de14d59ac01af37868bcde872c9e40259ab005b37a0961250095e262b9347424d51e2cb57857a723426bcde 0x82495a26e978c08d1afc29bcef42449e12c9b470495a793c59788b2da2a1b23598b256280129cd5ba2f34129bef82e44962b537a4ed19e8579bde9ba62ae4e568b4b165214c698a97edb3a2cb34697ee73a2cb46a0055a724e58bd53a7234569cef97b26f64e578c 0x4b378029cef8248d156e9cad091e2712b793a0056739091237055a6f25ebacd93d67381256ce00495b10612358708d582359bc82c895a09234808d22720b213663e6f395c9b6a539ae361b92584b5a0ea1b923a5baf1f62c93688b251ac0125894ed591d6f9ead 0x63e76b814789f051e2766e98ac45d5892091346049227e1b92488b656ae2dc5698b6d5a14d6c7a049a7361dc268877096067bdef86e49aa5d96ac5ba31ea5ed68c876495816bdef5766daa5d68bc09af7be2db68a00495b62d546b04962f12c9a46095a2f001259c 0x8d1af4569abf5356e325fbade97edb792d9a588b6d6720b21598b6d5a64f5cde4f526ad4d598b832c5654d5c684eda5e81569bf97f673a5fdbce97f5a6e6ed7ac97ee7348acdef41448518f9caea3e6f396ebc7a051af361b946a051a26e5f98bc1a337be1b9478 0x96f354b598a97a62ac25789b5b66de82568ab975a6b14d56ac8a595e023789d9355e265db78908d677823469d9b6de264c578908d173a2b548a46491e00256bd8ad4da22b936a008d1662db56a5be762a0c92568aa4d1c2347ab97e6b78069bcd00b37bc012bdf 0x8b95af52c69384b11cea4e578b004926e1cb5699799e6e6e97bd9ba5f340269ab19e277d4d56784b5ece8169bcf82c8d5a2cb69a8ad8d212d9b465726de22b63789bade364e5acd53a6e34569abe972de260b52345fe76262cb3695b671ea4e578915af37d4b567a 0x8bad1b001569b0166f7e4e56bc08d1af8056bcf4b121ec678bcf19e2f791a4627535a6b06789ef4b125ee8f9bcd015a7bd3c497b46d189d2b567a15e6f3d2b594a8a54d5a2e546d82549218fbdac97fa2f22d56bc091af7a2e59bd82d84965e6bcd19e6f3d2d9b3a) (l 0x95af001269e08d5a791b26378b255ee2c937b8648d59091235095af3a5e68bd82e449a2c948b004d66c2568be8bad6696fbc8a055a6ad4e598b82e456019bcde4ad20de1c526b63ef2b65ed9bd8b951b067bcde5befb341246be048da7a4f59be97ee6ba2cb48a 0x9725e2423569c055a2f11925378b551a64e59bc0566f391924389bb1eb56fbead8b1526c125cef8b14da4259bce004a73e2b669a67af2b41259bc4b169225eb8cd00966fc019bef5ba6df54e6bad4b16d192a58364b628de2e946c004967d2b564700495a52b5847 0x4967be1dc2694b66d1d5d9c689bf673a2c934a09a6f3426cdef0966f342359bd099e6f42679bc8b71a2a2c968a9759eac0126de46098d0267abd4ed66292b59364f5a1ee5d68ac8ad4daa6e978b04a6f386789ce97a5e301469de57671a61c25698b719e801269c 0x4144890069def46158914d567a576f1a412489d8764aac128abd63a76ac248abd8b6d62a2d957b095e3362db57863672ac019bdf5766da21dc29b57a76320b92585bab5f26f97de19f37bd2c5847872c9620cb2598b2d1ea2cb47857672292a58468b6522d8f9eac 0x87148d20b5236008d17d3c6978048d6741235de97f277a5b969a97e637a2db34586d09a65db69a5bb362a5fc69b97eda70159bcd87651ac146bde63e6eb81469bf87249198fbdae8b24d14146def009a334126def83049a52d6a3c82c49a61db59c051e27014789b 0x8d5af56fbdce08d5b355e9dbc0a6f37e2ed9bc8748d640256cf8b551b14d5c8a83084d62d549b8748da4012def9bee37a5f679b97da77a5db78c8b6562a2c569b8654d18259bcf9be62ae2c546a00497360cb56900977be1953484b671580129df4b671192d9a46 0x49a6ad6d9b7c08d16ad6d9bac5be76252a59349b6deb25d678b095e779395647048d17402345d8b54da61952784ad65e81249de19e26f65d6789095e2765ed69d52da62a4d58bc5bef1ea4b568957e79ad6f9dbc57e76f21b2789a3a6af42356ab08d5a24258def 0x8d167d2a583401a6b360b615986d95e26f97bc9bee7361c627b9799ef65e67bc08d16722b634a4f16de825689e5b26de21b234508de26c6789be5396eb64b569a46495e17f9a89a7f6b366eb79d57efab65eb8ac9bf5f3402345e8ad5a6801245f8f562b0015bdf) (l 0x41d588c156bcf63e6eb53d7845162f3792b563497f9e246789cf93d62f01569cf0055bbe6fe8ac67efab12d697c4a964d93d46784a920dc568bde9bae6b54d568a4ed19e20b526900973794d9b789badeb62cb34585d48d20b13455b671e25fe6cd86d48d25b968a 0x5a6f7a2b938a08d5af22b935642094d22c958b82c8d662db67a4b26d613c598a8b2cd2a2e958b4b26d5a9feacd00a6fbd3d784a0495af94e5b8c4696098568bce5be71e93b687a1a2af792c594b01a7378059bef8a94d1a5eb69a4b1651a9fbacd8b9522e5d968a 0x49afbd6e9bcd4b1691a5e9acd8ba51ad4e8bad4b16d294c596a86e48d14d59bc5ba2df41568ce5ba32b65e96cd97a63362c93464f5ade20912454ad60e80256ab468a0da0b912841c984c0126894ada0de09215646cd9220923568bb26f62e95bc5bef2b62c9348 0x97ada3012369c8714a6c1269bc4248c5e2c539b9315e6d4d9b7a97b1e2e5fc6be97b1a6c2346bc97b1af54e5c9b67ef2b40568ab095a27109134781884d5193547095e6f219234782c85590b124541d58d19fbead86c8d1a9fcace872c9653d487a872c9221cb28a 0x8e2b340269de5bf7af05789df4f6252d1925384ed5a291a59374f5adf0059bcd099e26e2db59a8b562ac259bdf08da77d6fbeac5b669f13d684c539ae30029bce5766e24069bde004d67012689c04922702578bc8244de21c956b049a7380256ce08da6f80569ce 0x8764a2d2c8b3a4b628f209134883049652b684a876ca294d79ab005a6f4167abd87659e12d794a9bf2f792c7b3a83049581279bd055e6f415789b876c9e66db79c015b7bc016bcd091e27c1256cd8724a6e6db7ab8b715e21c229b8ae59e8269cef09a2b34257abd 0x87711ec147bcd0491b796fde7c976deb209126819e77bc2368ab576f1e909243787549254e9d8a531a1e812489e5baf5f0258abd9b61ef22d957808de6f65ed79b9771e2c2578bd870966e2dc56b8714918568ade86589221c926804963342478cd051e334128abf 0x97f66f25fd9be8b58d161d529b9bb62f25ed69c9359e265d97ac08de3341249bd049a2765fcbde832c51a0b514687549ae1c946b4b2acdd6eab7c87711ae1c546b82449201468bd8b64da12d563c86d51a65f98ab5ba35f209524642450de1d549b83249a20c1268) (l 0x4a965229fbace1ab37bc06bdef8b6da693d894c42494496d9c7b46d649d3d4c7882544da0c559b4f525ee4c568b4f525e2095138535726d4e5d9b86d4da50412234f5ae293b698a4f2ade81568bd048d66d3d4b8a97f26f55d9c7a87249142345cd535a5ee6d978c 0x8308d5a2c669a9771e265fd9dea7f6b3a5fd6be8b552302469bd015a6f62ed59b5baf6326ed78c095af7d4d5bac8b6d5b19fbcde46499e13d5b68004d6f14e6d8c4b52e2a2db46c8b6d1a54d6c8a832c494578def0966afd3d5b8a4f1a5293d5b78576f1a14e5d8a 0x428944d1a25348b64dee2d96bc46898de2d96ac8b64d322a93465362df22d946c8b655b16f9dae091b7bd6f9dce08d5ab20c25690049a74258bcd4ed65e12d49ab4b525ed6e9c8a83144920c512683184965f6cde01b37bc0256df8308d193d5c78830855a0c2136 0x9759af024689d97b66b18f9bac091aaf56f9bac08da2765ed8bc57f7a6e5e669d4a924dd9fdeac0966af53d497c8b952765fe6bd5366e322d946a01166ac23578908d16254d56bc4b56d196e8dac5be7af14d568c832449a2c94784ed61e94d6bac4f566ad3d597b 0x97a5a302349de08d6fbe5eb78d095e378045bce08da738259abe08d5bbe1b524a4b129a12d4a365396db40124ab091aaf98f9acd5fe6b3458bcdf19eb37e6eb8ac57af2353c4b684f125e95fdebc4ad24e22a536900496b95f9dad5766de96f9d7c63e76ac258ade 0x48da24123489048d1a412345f048d1700569ab0091e24024689008da24023489008d1700159ab0055e240156890051a24013789004a6ac01245c049af3d5fde6b8b54da16d8b784f519ea5e978d009a77e2c9347009673c68acdf0095ab4069bcf15e2f3e092347 0x19e26fc6789bc095e27c25789e095e27025689f091e27824789b091a2ac23789f08de27823789c08da6ac23569d08d5a6c234abd08d1aac23469f08d1a7823469c08d177c2345cf08d16fc2345bc055a2ac12689b04966ac1258ab0495e241247890491a24123789 0x5baf5e96e9d7c5ba75e96e9c7d5ba71e96e8d7a5ba31f56dbc7a5b6adf16d8c7a5b62df16d8b7a5b629f16c8b7a53562ad4d587b5355aad4d567c53161e94c568a53159e94c567852d61e94b568a4ed262928563449d18d1175634424491507351419eb3786789cd) (l 0x9719e2e5c678993d62ae4f578992d9e262d93458b255e22b968a8ae562a2b95788ae522a2b934a8ae4d222b93468aa4d162964788a58de229556886e4a2a19657886589e21954788654de219536886495e21925688648de21923588244d160912586bef3796f9e7a 0x9bf9e6c168bcf53d5af0016bcf1a6b3794d78ac86d49e13d69785b6ade28edabd8b562f22d59bc8b54da96fbdac9bfa6f607523482495e26fe79d0d16f3d4e569d4ada5e25fe78c4f1a62a2e569d9be5e266e97ad9b71e266d97bc9b65e2e6c978b9765e2e5c978b 0x4f5a5152c498a4f5a5ea0b212500d6f7e0b515993d5af13c49785326de12b46384ad21e92d483700973bc2369cf8b15a6a5fe8cd9395eb4156cde11e2f3e2eb3454ad5a6a0951274ad59226fe7bc9799e252c697a9be62f12b564a96d9a68159cdf015a73c16789b 0x962afa2b956915e27bc2369ef095aafa6b9789162b3790925785396e693c498a4f165aa6e98bc9395a26075124979a7354e56bd82595e01468ab8b94da65fb69e539a6b52c594a97ae2b58e9acd539aa365fb6ae091a6ae2eb46a5bebb365eb9ad9baeb365eb789 0x4b62cea1c928b86148d21c958b5315a2e1b967a4f5adea2c936b4ad60dc0258bc46c951c246cde9bb2f362e98ad08d2f7801359e099ef38268bce8ba5af62c947b4ed5920236bde4f5ad2a1c236b0055af019bcef08d1b393c597b9bee2f42356ce04966fa6e9789 0x49673a2b63474b521ea5cb68a872d5a21cb26887249600258be5be7b352c9b4a00962ad8f9ebda3eeb365f968b53966ad4e59cd4b16cd16eab7d04a2af92c5b47049a2f8568cde9ba5ead085624015af381268ce4ba71a62c946a5be7a2a6f98ad97a5eb61c927b 0x539723401249c4b12da52c4b8a4f12e292c5a69049e6f26ec9ad9bb1e741679bc15e26f21c23698bb166c2379bc8708e6d3d9b4a8bb1a68269ade86c95e13d687a5f22a262eb59c82c84a60923465b26e253c5b684f16e293d694a4f16de02348ab9bb1e3401bcef 0x46ca5e15d9c788b65a282378bc004b37e2dc34a97a5e2e2c53689bb1e302578ce9b25e265ec68d049a2f21b956a5bf39ea4f56ce8ad5a2a09567886559e0059bce15a6b3a5fb6cd055a26d4e5b9c42455e25ec6bc048d2713d9b8a4f66dea2e546b8bb11ae2c5349))
(n (l 0x832c55a1db25909a6af62dc56808d2b352a57348b2d9ea2d967a09a2b3a2b657a01a6af65d68ab9bb5ef02347bd4ad66692b699a4f521ed4e598d015af793d8b7c97ae6f129567808deaf50a78244b670dc1258ce9799e713b594708d6738679cef63e7ab66ec789 0x4baf66d2d697a8ae0d2a5e9abd9bb5ef61db69a86d9a692d8a470496f7d6e9d7d4b5a9301268cd4b1a1295d9b69049a2ad2d9b3c8658d1e0922564ade12a5d678c9759ef21dc2799b71e6e6ed79c19e6f341279cd87589e61db2566366ef21b6579876d5e26fbcde 0x86e51e91a7847051e27a2cb378872d1e14d568b9bb66b209627805a2b390756249771a294e6d8a87655ae1d92465362de95ebd8a86d49225db8ac5322dea09634742891a52cab475ba2df18f9dbe0496378025abd091eaf4257acd0962afc257bde87089a21c226b 0x51b3e0951460055b352c563a0051b7812789b86e49e00169bf051a2720c13455baf22a195468051a6f66f98aea3e6b3a2d936a0522af60c12450522f351c9b4686591e2192478051a27e1cb469051a6f26fb8ae872cd156ebd899359e2e1c94780066f3c568abd 0x8f55e261c936b8b70d161c226953159ac0156bd53159a25d97899bf62b98fbcae9365a321b52684ad24d98fbeac97b5e2c12789d82445154d586b976da6d4d587a87649aa4d56ac92e5a2a1b93788a50de0125bcd87249e058cdef53161ae5f9789465189e6fc8de 0x82e48d11a482682e45213d4b684f52de21c536946d64e105122383245596d9c8b46960da1b9368876cda14d596c82c45641368ab0055aae1c559b8f562ae1db68a469e48d1a7823048da74159bdf05a2f3415789d8771a2a1d968a048d1e5194678055af7e3d57ac 0x9beeb7a095346091a6fe2db3785bb35e82356bf8b6ce291856344b5ad214d6b8a4b52da14d5a8c4b569214d6a8c8b6d22a2db3468b6cda52d4b788b55a725f6bde5396630246abf8b2cd5a1b258a4b6f11a1cb59a0566af62db68ca3e6af53d4c684f531a63d57ab 0x53a76302369bd9bf63382346df97b5a6801259d832449401269f4f26e293c9b7a8b54e6c346def57af634256abd5ba6eb19fbdae095e6f61d23568748e6d3c9b4a874966e2ed69a009a6f59fbdce8b1522d2d694897eda694d698c63e6b792d584a97ee37856adef) (l 0x4f1a5222ed37a004d6762d6789825849d2d49788b15e252b49374b531a22dc46b8b711a60c556b091af356fbcae091a7352d4c788b14d192d6c489bb5e6e0c23454f571a11935784eda52a1c2469830966e2dc59b8b1566e2c959b4b525a22ed46b97b62ae2d5349 0x962b353c6b4a8748dac236bcd4eda5222d634c8b64eae2d967c535e6b22e95bd004d1662d98ac4b671621c2345a7b6f360c21598b155a61c25788b71a682369bc5726e24268abd08e2af42348cd099e2766ed7895ba76f18ecdac08d1e742359df87495a4257bcd 0x83255a12d5c474a920d16e8dbc8b651a12a48365beaf794e6dac4b56d292d5b478b64d193c487a57e7af62d94788b651ee2e958d53559ee2e956d83144a53d59784f562ad0a291346ca4dd3d784c9b61eb229656853626b13b588a08d22f609235846960de092158 0x97d9e710a59124ad6514058bcd015a2f40569cd97f5a794e69ac97b5e262d57894b5652d2d5c465bef3796f9cde 0 0 0 0) z z z z z z)
z
z
z
z
z
z)

open T8 in
private def pktPacked : T8 := (n (l 0x5bde489b59cd237a0159568b9bcf259d569fabde9ade129b12689acd7abd56be9def159b125b478a247a012578cd78ad59de378b59bc347c78bd5bcd56bc0259124669bc1269348abdef468a89bd89cd259b69cd569e056989de7acd29bd25688bcd69bdcdef59bd89bc9cde569c1569bcde347a569d12599bde9bcd569b2569 0x469b9bce8bce5bce69be247c478c8ade029b69ad69df456948ab469d478901248acd37ac378c68bc69ac156b9bef689b68ac6bcd124778bcbcef9cdf245b7abc68bd89df2567269d37ad012303478bde2459346878ac68ab69de59be2469bcdfabcd024629bc2bcd9adf0134125656bd269b68de9cef056b378a256b68ad9bdf 0x23589adacdf59ab9abd34674689235669ab3459589e123659bf014b1468479a6bdeabce356b9ace35695bef46ab237c478b067b167b56ef456b0245489d1235025b589d2579246b689d2456167989ac258b456878ab49bdacef56bf568d269a59df259c468b59ef124956de8abd234a789d25bdabefabdf589b58ab6cdeacde 0x79ad234b8bcf0267045babcf2348023467cd578b4abd2359789c2367235d178a467849ab67ab457a5abd256c489c8cde6ade4bcd238a159d9abf127969bf367819bd126a689f79bd156729cd129c278914671579059b6acd68cd69ce47ad568c469c278b3acd248a134756ab6abc5cde689c589c458a3abc23472346123467ad 0x5689378929ab279a278a2589246723491678145b1357124506790145025648bd79ac25ab145978af356729de067c356c5abf138a24683478268a02477bcf7acf456d78ae1bcd126b58ad479b12bc256d4abc078a159c5cef56ce125c49ac269c58bc689e25784acd8ace678b145645be123759ce48bc367a2369678d289b2689 0x249a019c56df368b58de679b67bd23780146169b1248147889be19bc47ac457b29ac25cd458b28bd034a19cd035767bc47ab489a289a1289178968ce389a245c348d345b468d9abe348926bc2368468c45bc0269245759ac8abc49bc67ac235b459e456e8bdf267946bc0156789b02496bcf459d249b9abc89af89ae689a589f 0x5686abd58bd5bdf2358256a2478579d89ce678c579b47ae1367128a8abe056c246c56cd029c125dadef259a69ae9aef01351568459b156c1578167c015c 0) z z z z z z z)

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

private def initPktList : List Nat := [0x2345, 0x4567, 0x5789, 0x6789, 0x789a]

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
  bindOpt (addLit s (tri 4 5 6) true) fun s =>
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
(n (l 0x8f 0x63 0x6d 0x923fa 0x2d81803441028860 0x87c4900ca92 0x2302675aea48d9845 0x23045c8848e063a9281406c579b4) (l 0x1c4a380d4a4461190 0xd371283804a93 0x8b90f9c4aa500668614843 0x1180c899f57e34d49043 0x8c11092d1a12d0308c98d3 0x267712180420d2 0x16863abf18a07cccb8d 0x4608b9162224428810fa1e42b31ee256b85a24a8380f8c733c5194938d) (l 0x71226cba811026ae44b843 0x8c08e1c48992eaa452d38c 0x11d09933f109c6803 0x2302d97123ac69c2a0b451948b8c 0x427021001f0c2470682210d0 0x46088806dc483e184968421a42eb10d5f0032c834092ad7 0x1182220427120f86125a348b54bac4357c00cb20d0 0x460888a4c213892eb10d5f003) (l 0x460086e211d0d3 0x8c10ac21b88 0x4608570fa22293 0x1181c4a382ea10e21190 0x46052410cc8b8c 0x71210d6babe034a2c0c136 0x8c10f9490435aeb4d5f291 0xc2006a0d5b099) (l 0x8c10ae1f444 0x21f06a2c8684b1292 0x8c10ae1f0c271e494b2223 0x1c4a9307c51807803 0x1162228c2522295c4b87878264ff2f6 0x14807af7 0x1a606dc48a30a45955b293 0x18ce3c92ab619e8b1682a7) (l 0x8c10adc6b88 0x309c4a932440f8078a3 0x8c10ae1f0c2 0x222a3a1d606021860342c0daab5b 0xd08c7 0x118215c3e 0x460856065548c326416dc7b8d476b54c98d2 0x23001950aa496b843) (l 0x460856065428c3 0x193180100ce009 0x8561a9c68581a23011a9ad5eca7c04002 0x50ae3d6c8a52ea5a0f6809 0x2303890d4a146138f342b642d2345785a0b20e988ab4804002 0x38f5b2294ba96888a00c17a01 0x38f88a78cf6ad1 0xb00b) (l 0x800d 0xc007 0xc00d 0x64067 0x7009 0xd009 0xd00f 0x2881e))
(n (l 0xb4962 0x49069 0x65069 0x1d834 0x1e834 0x1e83a 0x2c852 0x2d852) (l 0x4187c 0x5e8ba 0x82902 0x628c2 0x29834 0x2183a 0x2183a 0x638c2) (l 0x2c83a 0x35860 0x61061 0x6c0c3 0x6108b 0x908a0 0x9f920 0xcc13f) (l 0x638c4 0x2d83c 0x740a3 0x918a2 0x988a2 0x10d9ac 0x680c7 0x690c7) (l 0xba173 0x93125 0x9a133 0x52099 0x750a5 0x928a4 0x998a4 0x6909b) (l 0xcf98e 0xd299e 0x109a0c 0x14ba90 0x199b2c 0x1f4be2 0xcf145 0xd819f) (l 0xa3936 0xd29a0 0x109a0e 0x14ba92 0xc8137 0xd9137 0xd9191 0xd0147) (l 0x14aa84 0x111201 0x112201 0x112223 0x153285 0x1542a7 0x1119b4 0x113225))
(n (l 0x1552a9 0x1a3345 0x1fe3fb 0x160abc 0x11da26 0x15faaa 0x160abe 0x16b2c1) (l 0x16c2c1 0x16c2d7 0x215429 0xf004 0x19004 0x1a006 0x1a008 0x112134) (l 0x154134 0x11c18e 0x15e18e 0x1691fc 0x1c3280 0x4803 0x31c07803 0x5a40180f) (l 0xc079d7 0xc07af7 0x3c01bad 0xc9f8af 0x28c02851 0x26405839 0x5c4d841 0x2f817) (l 0x5ca28c1 0x63807 0xeb807 0x12d807 0x17b807 0x3ac42807 0xd403897 0x344c83b) (l 0x29406859 0x644d843 0x30819 0x34c1f947 0x63809 0xb4809 0xeb809 0x12d809) (l 0x17b809 0x1d6809 0x241e8d1 0x21475809 0x241a897 0x24298a3 0x3c4c83b 0x2942c80f) (l 0x10c4d81b 0x3081b 0x6c9a88b 0x30c0d945 0x69417895 0xbca38cd 0x4dc4d841 0xcf8c7))
(n (l 0x1068c7 0x1488c7 0x1968c7 0x1f18c7 0x119969 0x15b969 0x1a9969 0x204969) (l 0x1b49d7 0x20f9d7 0x1c0a5b 0x21ba5b 0x228af7 0x4c83d 0x6841e8d1 0x83c6883d) (l 0x3441ea93 0xcbc6883d 0xf946883d 0x6cc1e919 0x5285b 0x69475885 0xb04d7905 0x4d845) (l 0x68469845 0xa4c69845 0x6cc8d845 0xd467947 0x694298a3 0x14c51a13 0xa5c298a3 0x14c51b33) (l 0x14df48a3 0x4dc1d899 0x294d2859 0xa5c52859 0x2942cb33 0x6942189b 0x10c4db33 0x10df489b) (l 0x10c4d937 0x34c21947 0xd2861 0x109861 0x14b861 0x199861 0x1f4861 0x11d9a5) (l 0x15f9a5 0x1ad9a5 0x2089a5 0x16aa13 0x1c4a97 0x21fa97 0xe3d11ad7 0x80881a) (l 0x15c0581c 0xf80184d 0xf828805 0x31c57002 0x2429840 0x16c09840 0x384f8ba 0x2d83a))
(n (l 0x2d842 0x1084d085 0x2841d0d0 0x2289a105 0x308a2105 0xf0518d0 0x670988bc 0x528d2) (l 0x294c9974 0x6d492974 0x99974 0x6d49298e 0x318cf133 0x680998d0 0x295009e2 0x88c929e2) (l 0x894f1133 0x88c929fc 0x999689ed 0x999609af 0xb5d3321d 0xaecbfa80 0xb04d7a80 0x804cf23a) (l 0xa14cf2be 0x88d1c190 0x804d023a 0x88cd023a 0x4d9542d1 0xa9d5e190 0xb455e190 0xa9d691fe) (l 0xa155f1a0 0xa9cd02be 0xb455f1a0 0xa156a20e 0xa9d072d4 0xb45601b2 0xa151a2d8 0xa9d1a2d8) (l 0xe15b71fe 0xd0dc3282 0x839a1b70 0x839c2b70 0xd0dc4292 0xdb5c4292 0xd0dc62b8 0xcb9fcc58) (l 0x1185c5c2a 0x3816 0x6009805 0x64458aa 0x31c088aa 0x5a40894c 0x241e840 0x1782d809) (l 0x1a02d809 0x31c098ae 0x7c5708d 0x2b84b833 0x2b851851 0x2b84d841 0x2f8ae 0x300048bd))
(n (l 0x30017895 0x300268a1 0x3004b833 0x30051851 0x29460057 0x284268ca 0x2f8ca 0x5a409950) (l 0x694a809f 0x5880495f 0x65897877 0x3086883d 0x3086e85b 0x30875885 0x3081a897 0x308298a3) (l 0x3081d899 0x30852859 0x3082189b 0x358c2 0x16c6e8cc 0x33075885 0x330298a3 0x29466059) (l 0x308cc 0x8793e 0x5901e973 0x59099883 0xcc169 0x6601e973 0x6602d97f 0x660c6885) (l 0x660d7905 0x66099883 0x64ccc061 0x6609a88b 0x6609b895 0x80430a06 0xeba2c 0x12da8a) (l 0x5a09b899 0x5a068947 0x294b41a5 0x294d2972 0x294eb213 0xa5c52a5a 0xb052d133 0x2957b333) (l 0x295f4bac 0xeb209933 0xd2974 0x6784d937 0x1099e2 0x7891c993 0x8311c993 0x109a32) (l 0x14ba66 0x998c9abd 0xa40c9abd 0xa4160935 0x14bab6 0xc08d1b5b 0xcb09ab5d 0x8391c993))
(n (l 0x109a34 0xa48c9abd 0xa48daac1 0xa496ba23 0xb6549237 0xa489bac1 0x14bab8 0xb5d11ab8) (l 0x14bace 0xa9d9738b 0xe35972bb 0xe3d972d1 0xa9daa38b 0x1f4be4 0xcc9c6ac1 0x23043f032a14612d6474c0d6c842) (l 0x10fc0c8c25ace3d1d3035b210d33444 0x46085606542ad6 0x71a592211b30785ce1483b 0x11821586a54a3096b8d35226815f99f71a59066999 0x161c081b57a4c8c680e 0x87ee246980f5ec28c29293 0x8c10ac0ca85 0x230284184291332d7) (l 0x184370d0b8f71ac087e9a2 0x19184291c78163268e9ad1a4 0x8c10ac0c8c214806c04175 0x460856064610a4 0x18434c2c19e34109dc7a0f 0x10ac610d30b4210ba19271ee356a8096643441d2d8 0x699a001f16401b2f 0x1c48a10a4009489ea) (l 0x46085606461174 0x1180610d30b46d512ad757ebd801a92 0x318529a4244289c7ad7 0x8c0e24610a52ea6905143d4b4b4d6ab8f65ed4d11b8d28c03d7b003 0x8c10ac0c8c234848829b8e 0x4608561a8630a52ea690910a271eb48ffaf7 0x8c10ac350c214a6d45138f71a8057b20e35ab605f0c08a20203db8a 0x11821581918469091053) (l 0x318528a3012e3d6aa01 0x10adc48c614a5d4d20a301201d11aa709ae3dc6a0e 0x23042b032308d2122 0x8c10ac0c8c2348e3d6ca23 0x70e34c4238f41c684b20d088a039ae2a8 0x23042b70e308698842ea69091b8f444b54019ed342af8c6a0d 0x118215b8718434c42175348149c7a225aa00cf69a157c63506164 0x46071eb54610d333e5d4b280e) (l 0x23a1088022e2be5ec6801d098 0xc26b667cff2d2 0xc2474261129a0 0x35b47517460009 0x71e3091d38d46806cb203b0060d4d99a0 0x1181c7ad5184d6c0ca3a 0x8c0e3d6a8c20328ec041a1 0x23038f1846900ca3b01068007ad9) (l 0x88a8e44caa75ed09d99458 0x38f5aa3095f80834003e229b571a6451c803 0x18cafcd00a501ee341d993 0x8c0e3d6a8c26b6064b2008 0x1c7ad518c0251c8d30b4211c68d10780e829122 0x3115f8093386d5c6923 0x71eb5404a0f 0x1181c7b8c))
(n (l 0x46071eb5461009 0x8c0e3d6a8c2 0x46071eb540c1a5 0x460186060d2445006891419a1 0x460712a0cd035a 0x1181c5b86 0x18610d1d4454486cdad91b 0x8c0e3d6a81847511401a24) (l 0x71f11512ad7 0x61a0c0308e91c4456b64d857013 0x1c7b8d1868300c23a4710ae228035ad165ad936 0x4188e852a01 0x5aa3ac0d00344a04c992a8 0x8c0e3d6a81847406801a255acd682d004 0x230389474d68ff8c7 0x23038f5aa0611d01a0c08956b35a) (l 0x303ac2d8cc 0x38f0868e80d8c7 0x46071eb540c23a 0xc2065782956c174 0x5a15c07c560c7 0x418060cf1b514ab48570c6 0x23023b5b05d4f1845 0x23023b5b0cb852234) (l 0x1181c684341c6bd970a415c231ba2a6 0x1c6a0c086b619701f1482b8562bd 0x71e10d12ad7 0x1c78180346602242b8b0dae2205b 0xc01a3304c82d224 0xe340c01a330650b7a3265c8e02d223 0x8c0e3d6a818 0x46071eb546981a) (l 0x71a831970422446491c991 0x46071eb540da3b5b0cb82d17501026c29924 0x46040c660dab2e0102109b8c75708d5b5123 0x23038f5aa34d1dad8 0x4603306591132e5a063c4502f0a6cb1f1095 0x19e08414c4b224 0x6580102f2464d91c03d 0x46071eb5469a3b) (l 0x1181c78190362bcc7936400678d00c7444e1d972d7 0x1181c7ad5 0x46071e67c6181b 0x8c0e340d23a10a2911a9a5 0x8c0e3d5f01a474214520d2 0x23019f18610d1d38988a68197137 0x23038f33e30d1d085 0x38f2ca8e852a33) (l 0x23038f33259421a3a1085d4f1a925a4061ad03d1a0dc116a2500629541813 0x23038f33e30d1d0d3 0x21b701a2e2dc383d 0x8c0e3ccf8c3 0x46071e3095f01a 0x2302d4184af80d843 0x2d441b17c04b71 0x326e26007a82) (l 0x23038f33eafa2fa3a 0x69a3b00603d491a1 0x10068009 0x47668420009 0x46071e67d5f45f 0x2300c20328e8911a4 0x14a5d5baa13 0x1b880314283c1f00f)))
open T8 in private def ml1 : T8 := (n
(n (l 0x8c0e3ccfabe 0x38f71ab50612bf0bc1a0010d2 0x1181c799f 0x2126d283460817 0x1181c7abf004295093690a630c0f841 0xe34cf2bf36a0082d01a 0x38d57e68017999 0x8c0e3d5f80214a849b4053) (l 0x38d57e00821a13 0x8c0e3d5f802 0x19e36a00c52a13 0x1181c6ad83fa00c2d0c741ccb9c39e324ee2c92ab857807ccc192 0x4605a8aa5b820e 0x1c7b8d33cafd6c0031488362f8d341ea9d5081f 0x1181c7abf 0x46071e8e9120ae) (l 0x1181c7c5e 0x46071e14c45370 0x46071eb61b88ae 0x1181c7ad8 0x23038f 0x8c02b91d19e 0x23019f0068915f042 0x2d744ae34d2843) (l 0x46033e00d12abe 0x46047067d13abf1d70fc21b8c 0x11805723a 0x11811d81903630869858108e240199f 0x1180350190361686114671ae24019442e04c8c51b4 0x1180d2019036168610c028ce300199e 0x4604760640d85a184301c6003 0x118057042) (l 0x8c02b960802 0x8c02b9c601b 0x8c02b9c60c2 0x2300ae71806215a3505c110981ae 0x11805738c 0x10dc6ac1 0x520cd08ab00cc82f 0x16b460) (l 0x20082900d01c 0x5b08218560460 0x10c209a48c2ac4d08d3 0x16c208618c234c5786b 0x29030c6115eafd1d999 0xb606c0c460 0x10508689554b45037184579a0 0x8284344a6d40dac1) (l 0x20a10d12bfb26eb000cc60 0x308a48c268057999 0x1e843348fa092c613402bd12999 0xd8431a48edb8a67 0x20606c1785b10ab02308d2 0xd8438c2f915fb8d 0x10302006c1785b 0xd8c38c226d5b137) (l 0x4c02f24acc94b0af5811844d91b340afccf199 0x2c83d0360bc529ed2fe9c492ac0 0x3634d60843 0x6c0cc6133ee35488c3 0x6c218418c205dc7ad9 0x1fa0440d85b09a10630abe3466916ca95 0x3f40881b0b613420947526372309a5 0x1fa0440d85b09a3486e461348afcd6a95))
(n (l 0x3f5c61814cc5e96b2d9 0x10082060440985b 0x38a06c178a534830c66c605204944dabe 0xdc61086f916ab8f 0x3634c61c61032af9c6a93 0x3630e3081971a1dc9799f 0xfd05e26ccb2905ac8e10038e 0x20606c178d31863354b4611366bd0621d4468ecc92bd686b4d00293) (l 0x2f1a630c66c61032e3d67293 0x6c6181933c6d549291 0x10080140ece590310616408ac0 0xd82f0b621630abe 0x438c206d5fb8d 0x7e81b05e16c268af10aa9cd6c61 0x1fa0300d82f0b613457810 0x3c1785b10606630abe) (l 0x1b1a64941e9a47d02be30843 0xd8c38c226dc6937 0x2983b01e34c929a4186335993e88c21084dabe 0x14c1d80f24a3354b1a026cb0507388 0x14c0d8d38c099d41843 0xa60ec52ad7084af9c689a 0x2983b01e294929ed0231815fb8d 0xa60ec07925084b04d009a) (l 0xec078d324b1855f043 0x5307603c92c6157c1094909a 0xa60ec078a524b1855f38d244aa55c09a 0x1d80f24b185c6922552ae04d937 0x3b01e34c928118c2afdc6043 0x2983b01e49630abf7181086189b52c84999123 0x7603c92c6154eb34f1b8f 0x20080200500c) (l 0xafa300a4 0x299c503206c17abe8c026c929a4 0x1fa0340781b05eafa308a4 0xfd8c21616b1ec 0x1a668460a3b 0x100803203c0d8130762615f46114ae34929a1 0x10080220640781b026afe300a4 0xa5ae295c4924) (l 0x6a14ce2819036afe300d371a49426b8333c1dc5089a 0x1518052924 0x53037181488a3 0xfd0220640d82f57f1842da25096134821af15ea9d1a8d2 0x14c178988c2e34cb17224a26c9b3e8 0x43f406c6114ae3092043 0xfd05e0b6308a55725c84db895aca40bab8e 0x10350100280683b) (l 0xa60640d82f075185c692557c28c3bb8e 0xc81b05e34e309a4186335c79a1 0x230b8f474679f1135 0x14c0c81b8c2af8d20c371e7f4d02d9 0x1102629630925244aadc79a5 0xd4298fd0fa0e40881903604c1783a8c2e3492abe 0xa606dc62bf246b5d69a2031ea4055a25 0x2981103634e30b8c34830c9191b400b5d69a3a) (l 0xfd0720441d4617186d5a18c7 0x33e8edb91ac 0x20080d40400a 0x103501002c09b8d 0x2981b032e32300eb1a616948b89 0x201003c0d813032045c6460 0x100406a02051b8e 0x1185128a5446e201cb73))
(n (l 0x7e87d05e28869ad9074afda19a1 0xfd0160bdc646114434dc703a446ae457b89 0x10351fa1f405b8c8c228869b8e 0x40101a808 0x300971b1801c8a3 0x1b5ae89469843 0x6012e363000a 0x6012e344fc60) (l 0xb446114a49442041130af95b38e 0xd404c6114a105c79a1 0x35012e36308a524a1041dabe 0x98c22115f03a71e680ffad9 0xd404c61348101c79a1 0x1804b8d8c228c202be 0x4b8d0b46d55f923 0x905ee32308a4) (l 0x1234d5f9a1 0x2d1109c42005ae0f149137 0xd404c61348a595f9a071c1046099f 0xd404b8c8c2495c7041 0xd404b8c8c249460b8e 0x802006 0x18c05c6988471ab5d5f841 0xb8d3366af8cf841) (l 0x2007012e341ac6157c685548c0 0x171a6af8cf841 0x2d0690421468c2af8ffc1056c8011138e 0x80238d 0x18c05c52884718afe30841 0x12d29634067c5e137246b65c4225 0x64631d64b405c04b8c0a43463099e44a26460b88 0x1004) (l 0x9c6c60 0x4e34cf835 0x4e34cf8c1 0x271a67c91b8e 0x2 0x9 0x34 0x1181c6b88) (l 0xcfc60 0x1d62900d0cc 0x435604d5522a9 0x38d57c10d12ad7 0x19f71ae211d0c1 0x1185c685e1d64c82b85b19aaacba8d2 0x230b8d57ce211d0c00346655b0a4 0x5704370cac00989b) (l 0x19f71ae211d0c3 0x1185c6abe086330522b7 0x230b8d57ce2061043 0x230b8d57c8e8611b3032294bab861d2e3912ab7 0x46171a1095b2b1 0x57028451ad32c82081f0d0 0x8e8610d35a85a0b203e46426041225 0x1185c423a18406c850a52ea99d3fb8f59cad84c225) (l 0x33ee35c423a 0x8c2e347581a556178990d2 0x8c2e35419604ac0f017136 0x67dc6b88 0x33ee351d0c31d21f5120d0 0xcfb891863ac69a815a6890689a1 0x33ee351d0c3 0x11855f389184e182181b))
(n (l 0x8c2e24212254647ec1da91 0x344d0c11 0x67dc6a3a 0x8c2e251d8c24fe34cb21a1 0x33ee3407c2b 0xcfb8d 0x33e0682dab90a689dc42be 0x11d043031108571a0470e2169a25) (l 0x67d1d0c3 0x67d1d2be 0x4743095f8d2 0x118452b8844a4dc1eb73 0x4614743095fa2507c0f5b945e 0xb5457a07 0x6380f 0x34c2181b) (l 0xe2457a8b 0x10fd458af 0x5793f 0x1044cc8af 0x8ec57999 0xafccc8af 0x109d038af 0x81d140af) (l 0x9b897 0x116457b27 0x8340d8c3 0x83c6682f 0x3345f02f 0x335f282f 0x3440783b 0x6ce9a02) (l 0x2ec078be 0x1f04d 0xf81d80f 0x1643300f 0x10c0dbb9 0x6e1ba57 0x1185bda43 0x79d7) (l 0x7a5b 0x7bad 0x3ac07883 0xf8c0d8c3 0x33c294daa13 0x29122 0x291ea 0x61097) (l 0x6d19965 0xa440d8c3 0x6dc0a57 0x10d3381b 0x4a82f 0xe0c17a61 0x6cb2994 0xadc0d965) (l 0x57e6841f00f 0x67d1d388 0xcfa3a 0x67dc40c3 0x67dc40d2 0x67dc41a1 0x33ee201f03d 0x1184611e3036681c79b570c03d07acd))
(n (l 0xcfb88 0x67cd003d 0x19f 0x1a5 0x145 0x186e216c9a1 0x340b4d41abe 0x3885b26811d81a1a0291b9296) (l 0x3016828124 0x2bf26e0b851851 0x3d5b28edc609b52c22db928b524d08688a4 0x186e201eb8e 0x710a589298e 0x61b88 0x218af066a29c72d71366255e225 0xe2421a3a) (l 0x21b8d1a7184ca019 0xcc01a4704100c05b 0x2515e1b5030168170c6 0x18610d6c81b 0x21a3b5b2068cc28a2e4a409bb8c 0xc30860f5c70af 0x389086068508185aeb2c9ba25 0x71210c0d01871918548293) (l 0x21ad915c2b1210d33406bc99057572874c6812 0x2183d71cafc57444158061c6290484a4817137 0x18610c1eb8e 0x8c26d55f05b 0x4307ae3d6c2907180696a0181a60b96605b 0x860f6309b557eaa56a0185240b82d137 0x10dc7ad3 0x4371eaec0c8d3) (l 0x860f14938e8c2cb80c19871a65017137 0x434760f16ca90330a29c6137 0x61843 0x30dc7460 0x186e39c6937 0x186e3912999 0xc313463482124 0x6604c991) (l 0x61b8e 0x30cff999 0x30c1eb8d 0x186e2807124 0xc3 0xc5 0xc7 0x6b) (l 0x97 0x1a 0x15f 0x171 0x105 0x133 0x16 0x1ae) (l 0x103 0x18b 0x1c703d 0x38e 0x460 0x1b4 0x125 0xa3))
(n (l 0x1679d9 0xe 0xa4 0x1a1 0x200 0x20e 0x387 0) z z z z z z z)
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
(n (l 0x436ef68059bdb861389d5dc0db0103806de01b7765db858831a1890dc380160ba5864d63d0404103785d003819fa2040066d26a15888331851b80f83d2446d88092104838036510ca59fc1840a5be3786e9b50d84423f61aebf4586aaaff26d0eabb7031d98010605612b051ac8ba34eb64025b805817d0d9b1af6010366035e 0x4044d965a830c565d3bae02028721231c0194121b8067fba9250dd42d086594ac941f20a4848203321954909ce045d03710601c07b2c85232e600de2d08275601719596de3fe374b90e22e23588db4691850044d0150a2e440a40b8013fc0c880dd894374da8007d306ad7e7fd0e23549c205bb1cd8e82258c84354ec55f91a9 0xb6c1d5b87fb40531e85d020734e9e398b3d1c082c1c0619618f4008d4ace566a6c56e803a6038073d7729e02601b62b680d4a466e0120013e10505a0a7242cc46f13a3946c135e86943d0ba0b82f0010500021e90624a174a68072c071c6fa1089c0684070c06fc6f2a6033a6b9110a70d6a2ab011b9014000a9a5d82500a088 0x1439c00100291171eb3491018dce6e42ab1bf6b579c699aebac6eda21e2006b569aa684a06c54b202110808440b1f3890e7e566910035abc0003f8581db414831096b964c40e0981d75a480610cb451c86cd1b3f682918c40e1481dc0c96241b2550106f1485db00b930b20238288e79bc6c12746bd490b802d2423941a5598 0xeaf41cca502d4e372471cb3730392526f06dd5e49416ca00953c03fe2e7e445b0a44220f61dae8c2b42d6430226b4cbda2c7a5c00f9b600272a03f693807dc0700f9ac2ce5407bcdb203d6445ce44516d9203ce629bb2d556a25cb67f981e301df1bc86b92036a6d5368b744042214e0040b8a800216611040a0cf7802201776 0x7702dadaaf641e5db69f2107804ac642974dcc8397425419cb90e22a603000b7681018ec4021033a93884cd4c0600560109afb4b74c5afff1ba5c8710de1ba4e805ad53716875ae0cfa00637a6cffc6e9721c437801075268c0cfd051be0de10368b709c3de1520e95022da4021b94dc2bd9510cc6f43a105800d5959ceb7836 0xd024ee40166da6f02150b2a031a710de380424df8332dc476a04e1002402d5205601030db9c84de481b89bc5530fa4e6a18408158c6f4030fad034f0d358c6f48e786592673c45b677982075a5c40e30a0089a02a196e51663f955ef81c10e2b6e4200883218c1cc5a9c5f43820a8c52a66f869d7a5c88b0d1070bf628b82580 0x70625a5be84b73d15cc02bbe830a16b0153a000801c0cf84659544e879a970020ef433142ccf7610086cc709452c9680079f49cc044085db501099bc4559e494ae5837a8f152b37e5bc866008041e3b51e081386bfc96e21028eed57b22dd4557be15e7bccf2edb5097702dad63f0b2e8082cf95abda27565437e0c6a103883b) (l 0xba170a00888f863b1b1128220012440359106104d3ef8001cf540321c03a1c61c4760358049107f00643807437c8014441117701be003f92051661ce72d173060bac6076cb16b52b00bf6b0cff810c6106ca01079a3792f0880049100d644184134f2d0037fe17022b0c825e11016b2212f0de1c71039f87400106628599ee59 0xc02d920468e7ec8120810bc2701718007a2d3edaa920088c001c0411064205824bacf75250de215d874b0aa1f878d2c3f0550724dfa088c50834e8c91003a4000320bac22215d8a870438adb90802231839858f8b4d90307a05b0465563ab7081bf8218b43d90e00c1232fc17c3d8df20050c2810fb82060b891a4f638c388ec 0xbf831b60123d7756b53c359ee912c8a7268e7926f39cd3812033a0c91037836a64cba36883338b889c34e93042741910a12390c04a71300f8274908e524638036510ca59fc1840a8658e123dd4244848c0507caaa1716b63020108f840d771aa70240034c16a2a5845a707053287509e18a726896089c196c684550074c5082 0x7d6e32750c20115b060a59627c10dd096807016330b910fc650550822420238018a0c1f9553882783e90558f805021262404a60002a702a048384938067b89fe0a484523ccff7050059059bc42b48caac73220b172205d7797f16098063d21d771547584786394c0d3a20808839a5b969f081ca4741975806098f4b0d41f247c 0x86c33cb03173a3380221d14b80cbb98c71846147492f304274110250803889846081f83e1c74dbb818b9d19c0110e8a5c065dcc638c21d26149798213a044e2808cd81dd03e0217009d07e5cc9a7429025097e7da54fe92bd3855a20e401c44c23040fc1f0e3a6ddc34dec83fdc2372a9798409622bf2d1aac3208bcb72d3e11 0x3830090c08fd752fcb6cec2caac5ac11d882ee9408ddf563d6392c31e8019e5b8aa3ac8c0053a4147292507a0149cc1f8a521d0ae841607645d02cf0291f88e84e6012c2c0ec8ba0905b09c2a827830022054267c40440ea93c1c2a64385e796e2a8eb505c08401e30e0a64e0a484100099bc9283d06d428fadc56bc6370d8a4 0x1a2c0a4097c7ea5a0392c31e86e2ee5fc0794550830b012d994025760c149e684bf1e17e739b50e8563c2978094c093d76a0496b994b000fc31c20b1f52b26005a72908474467032c985a6091c5f2e800cf2d1b2daac684e4a1dd35a8144046b953800161852bbb11304e8e42829211ca3658f4523ca2d9ae13250885d68f2e8 0x9881ac704ce46b859531bc42c951ff1ba19cb90e201d7c3916f804a6607c04c7a70675ac0ba8a82ec9ae7023fac5a1f4da0a3fd861d770bf6c0847ae5419cb90e22a642cc38dd21bd1303c82630b43ad7067d098295b7ab7e5b88403178f43cba0eea5f96016d9d858b5905dd2beac7aea3615abc2289645393473cc37982708) (l 0xf2dce45436a1083c515071077236d041e31a6f009fc0162a02ac0e31420b6abeab40539ab7e43004d92c13dbf25b8bd542068becba0de89cc4802bcd01c835d82770f498c02c1c9619fe8de1a3e094e891b96b1202731dea3304dea0ffe150b90e21bc0a83f95e480e5e28dc0b581a80c6102588afde080c409ad77a3a91bca9 0x8010d640a3c006e8374d5f08cc20e9064b802c11cbdd5ec8034e7a759656b1875828b71c749548415174411020a03050e0db62d10357427451fa8962009d04e7a3fd6f05a1618f40f95301419bac965ae9024de21c84b0520621b504463172a03d6c86ab9981f00e42fa1e828fae603fb6680b700b1448c54467418e1b30b4cc 0xf10868802c6f0bed3ac90b57a012e63144a475d70c05367688521cd05534112cd371bf122e4759c70123da439352fa5c93140d1e822052e041727291cb4e630af785f2811484abd0862a20e68cc708340161055756b9a14105ce74eb26680711c71eb05269a110fa1061838ecd645d1403b0a0d084313c07c81d5411420ea2d9 0xc6444a36a5300490fea33388b73f376138be0d6ba19e18582ab72835d222fd18fca1a6ccff03226e915b82a75303d10248946d4388e02020b73f3c4ff4004c01145801ba0c9af231b71a95be0ba5a4cb710c03f9053bcad5eb901519533b55feadc42068bc48eb19e71cbf90fa87c4022fd4e60e742160a7c8919c0045d0862b 0x3e5c5d344e07ca08b4f0ea0c0088509cb0482d84e07e1c2ea82786509e0e153207a1bc70bcc008832b22141c94435010b014a96ca0445278c13e380205194c5874015b8f5403202101e81444020390881ed21c9a97d2e488222e8167b9aa33db949bb08624eba1eb211fb0d7432a1b809a2500acc0abc42283fb0654610c7f6c 0x2ab2ab8ebeeb28b28b28bb6b01f6a1640efe2fe2c80df55de580db86b86b1ff761d86c5617ec05d842a166f1ada2da2c04d8358358fdbf4b0597b2c7dd8f9b1ef63d6eeaeeaceac79d975da5da5865b025434dc858f1b0e7601ec03d805b00b6016ecac77d8edb1d77e91d3781600ec73de25ff5871b1cb69c30258c037d9049 0xc8d7fab71b42f5508018fadf40c6c0c5c0c4c0c3c6da0616060e060605fe05f605ee05e67016aa05de979f9017590546b205ce05c605be05b6b915a8816b9a940b4c0b3c0b2c0b1c0b0c0afd7129180aed7336a52c14d4525145450513d44e512d44a512544950eb63d63d63d7ed7ed6426e4ac83d905bfcbb0b40ba0e832ab 0xe9c65283a338080e43d01cfa9c5b4afe400207362e80e5cd6a0726021038f1f0a9a038b16cae201c39d55b601c181bfaee567a06f606ee06e6b35036f37886f4dd206d6bc91d481b390e40d8c0d7c0d6c0d5cdb206a6bbd034f58481a581a3ac140d0c7fa17d033f033b03373648199aa63784e00cbd2401959af40c9c9d06d4) (l 0x441844181d94b4086ec05588af0410cc10bc10ac109c108d69236500c820f820d820bbfe04130c6803582a809822081e0816b91fc0203820181ff81fd81fb81f981f781f581f381f180f40f7ce1ac0d5bc9bb477a07b607ae07a6079e62978a07963b539a81e38d5507863515b840efc0eec0edc68283b303af03ab5969be40 0x4753a944e51654fd52914ff531d433548cd25b0d049f60e9d74ec20936092eb65362bf404936f8195048f00482459bd4eca6d11ae8243ad8567271d0483047f047b6009cc047704733848014daa6c1046f1bcbb11e68235b064119c118c117c116c115c114c113c8220896db8d72a60111cdba0886087ede073a3dd043b494ba 0xb959a4c0087a770251a0284c0d1fff19c43e7c2c080d6128d4e21c55820927ca6821138045d304f0ea11953002229346151a546d5cad8344b24c5c28441bf09511adc90918e5841ae61731da58521c21870d612808de089d24d81298329694992c51183ae197d6e53039781ded3a50601250859f908b84264e7310009802aa00 0x3254ff52995205bd9510cc6f40b0012de87482eb2910d5bc87321b920fe89652a9d2a01a890a01a7c20916ab5603cd9f8c293bc82538aa180a8dab959a4650ea1dc088680b30fc16aa691441d427948255155385510eea6618c3d349e345e9ee040aa1307fba2c450261caf183b8938645a20a932113b6a9a234a8111b54e0a1 0xc2a9a0109e04412435385a7c9901f6d7a7a6060152c22d423287512d642eda26109bb4432c707c277d616912488a0c012bc42aa682111e547d5c2c704c820d434e007a9680ba0593106489b18a0809280315ef039245a7099012acb903dda37e220fff94b920b727300e0c1bc230a01d443d18add5491a975a4741edc147ccb7 0x3c2a9603591000f68e792000d43cb2b758e92e39521e15891d63858149e040c200d655de81f55068e3a10e68003b9804b0eb00c7645d2c35984414754e95442286608b31a0800eb6282e1920983cd8303900c8cdcacc2d72630990c418a00034923188030890009b1f7d442208ea645b804e189c945ebe930cf60c24f1231c01 0xe03d0e696b77313300f582a4515260ca425218e197cabc92800254f22179b92901157a019401aa899565ab998419571e359962610b4e639c001ef1270b7652d7e3407645d02c6189d4506252f0ac86de2409663a1175b1448e83601c5b548d43fdaa8e6a2a38e261063b29e25bd2ae058ccb42d4185cd134b921e624759c72a4 0xc13103639384cb3ca8be084620f2274d730c143ad6e34400c8c092a89a5c90f312385eeb02638f4500c015098600bc04514150957851a1e12fc16f820882c2cf23147348c3c401c103290946637a032a161144177a18c35006b37252526814412cfe43a02900404542075293584bb293e24abac00c125d01146f1cc10fb096) (l 0x8418e832dd6e1861aab8be099daa45a99de822956a67bce601810aa000451394f150036a8ba0ca312e461fed54736542c710a4aa302a50a0a01e543d44f5120ef39e5d8250380b952236015014f638cba170a0085d724111f01d54a5ac075026b82699e64133c18ed2bf3114421282f55d31076f221b83120eb3256731755255 0xa52aaf5e032912b321e74b911bf821396cc221d6f52c416cc108010e806c015430034b0f4cf1ce060019485488bbd281c74889002952454d98984df1b0f1984db2bfe61638264112a191c01813050194064380014441c0007e0378a47a11a4aa1a80c8705909c04bc00ff0e401111f37d40a5535522f3aac08aa6207522773d 0x650115110040a38c106787d28a0f3225c11eacf2b2ce0041f4a9138c0653a8982912abd7a08a55a885b501c8b504c06f2cda2260bd000557800000a5c4500448a883214ea162a44acc85c8052a0544282a241de73c523db306d260a0328273adc629aa45ac668db80c1254e755054483bce78a22814a814ca88521c137609426 0x958a2a20ab7280f542044a26b00d4030254555205402014a3a2339b33134ad6012d3c411d88d2014ad96287a8804b9c8cc40002911752554052210271079a759c608c08e52257700388ea3bc48deb410f916aa479e889400aa642848ac831247e0273b8c008231592a152302bd6e15423063a97ca602801f19b26138c718040 0x6a19421cd00336145a53d14b0510998425018a0ca4306a1937930d5ce26e4cc94870a9e6a06a9b2a03a8450873400cd751654333710c5e8451228f7da2d5d10016a260f2516149043ca91d101154abab8f628798aac5122010d404095c841e5149442d1b504151456e533809debf511282758d7500c04515971262a99e628910 0x800844b410a060cfd14411aa1800cdc02971028a5aa13fd03ff1c0395d6025d213ece9246541452ed422508d40557b5239e11058e9065544cab53bc2266007f01550655c78d66589842d3c49d220bbda91cf45943ca9068384f722ffd2000f09e600915b04ba5ed48e7913b321c2351814e712895806e072810ac039a2e0679a 0xa8d4a992a1ca5aa92510522d40e50494fb500deb410f8b0a212180ea85aba160a1f15d30c3507542859f048e1ef45fa8a5a2e8605471d400d50ad50017ca4183fe57123d331748d2b23dc90d500deb410f9f8a29298ea55aa042b171e04aa552e3c305414001e000900478b20a0e170862bac879c7282d1bc933252173e02a85 0x91afc8bc653e7e632926b810a3e601d98f001273a8020b8c2423c28f10f668ad6c310172851b754228082f47d308bd99ca8713e0f008915828a145c872b6182a0f20b941d44510e568ac8487a385483a878234ea0082851e8008310f614aa38a33be04ae52bd4ca500fc33c98cae6c28aeab539e2a144ce1b8de143c5178262a) (l 0x4667281ea110a551c2a7a8020a172a0030548307fc3b52b80011940fac5d2341e0572a37e57a994af9a0a560c087a470a9409d4012632876b590001204683c08a1c2a09ac9d610e020a8db806f8d22bbc33c9919b1add9870a4e1e0097d1331e4510e568ac8f9a1994302864524708c26e7d52094086329201e08d1f24b30291 0x4a7398b469270ce5e8c00004709d445174acff53c540ad813b361e277c0828a07abc44e964e74600002384ea15ea49a9e2abd7828afaa03d53a593875000126bd1e046952681027c91c2a000c657c9009b433cb04400a5e27bc00722870a826b2758438082a36f8ca7cfcaf524d7035b0c405caf72eb870a91407d27c438082f 0x10c4f1463514dde73c70a6caef1c20828a1f591ee40002148e210891a94402042842145e2238a4330542950b94f47051622022a68a994a8da07941f52181729a4a08ac4400a3c02f645a3094c157d905cae97219eae852800ecb04bfe8f4acff502b604ecd87133e4e208a78a9b2e612817b7d911682953054ca50b9742d1e23 0x66112819be89750860ceb90053e787faa91e0038dca092bc839157a70109b2a24a5caa28a2e291ea41261f1c4967828a690509faf4c7c50a853159863410023ab242376032080f044d62173214f800626332fba7a1636ab00aca000955c88e635a9340106c291aa1801a40828ceaa182aa7b070038000f1008e938d1150797a2 0x3770a1f2c23119c60a1824bc0c2f507549e51109e112c5c196a8f23b13bcb52f003a41015dc20cf8ea1d5092ac40062c5a2a8ea053334ae5a2980a4c291db601d37517541ac97f32b02f64828444a39c7dd3d09e7558058500109809d425d4400cc81c280a241de046b832c19d423520c1851d00e00042402404e31003324755 0x3444d14828d029fb72982934a7987eac4192096a67bf181a9429d90042815d4640442f000037dacce91923ead6502e062e04c36786352e0aab0638aa72b49acfe6fa884238e24b3c18505d51a54554bc540a2ea018bea5918889b22bc1ac97f0a6e2193be8ae6389c04e08d445688a05543010886c510881133510543e505140 0xd401be631176fc2323c6a550cf320c16412205d31024b12d4cef150ee245059a2c68867f9beb7281282aa2617a7e20ad6b562e1a030638aa72a492ad1e25a82a9920d4a031dd43c0060488781ac7712282cd1634433fc6a507d03a854443e19c61b940012a8468224882887f22ccd52d949a55ebeb35987e0cd54f04d29d8998 0x10c062a5ca88888dca7e6d43980508003a7c05898ad50c08b62e3432fb28e102206c5c7d005efda077ca056618d1dac92cc02846b3da20e2a8969ca99fe2e015532b24952048378244a07ea4504b5155662c754150c8aa23f64d2b85f94411b551f4352920c793f483f51e012a000030ae11a89c0842f00b2b846d50cbf29c85) (l 0x8adbbb44e4d0252494155481036a8e7bb856bc78662a68b0e1361d81f0153c9124d813a7cb7ab6e7d2140ba1a942a58a38c2423f1e4fd208f9378c4c579813233d462c44465c46e53f38715602a388258106d51b1422dd4018b911315111861e2ca05300a11a8f250243962d81a971f4017d503f0a96116ca1d408828148c5cb 0xde148fc0cbeea0794690440d4b860a0520d023a440006ec425058cc02af84b50ab62350842c8740165073dfc4010fd46c51a967228641bd005932405d310018f56e9208daae402ab9e9446a108590e802ca0e7a489f8464791c008d4a362906a1cc591c88a41563988db6e5c2a99234f4a4080b210940002ca1da8f80f14801e 0x5e29a8a96af86111d153c5469462538925a41881d8033b0098c8144831024a9d6ab43864b3504d523d3fc81ff13d47805091a1c419d03be0302b39fa4fea08c41520becd6b7218801e2f82e988d07801db3d57041355980980c942750a5425520c5f700a041114b750dd7925c2850a8002b184a2042dd5315598ef22113b683c 0x4132ea8932247687b83ae6701a5258496a22da615cc69a946a522856f121b2c5c225e68ef516d51871d57fac0d75083ab515a8a10a2200734f556973714215eb8ca13e0442e94bd500fc4f56487238a1d8a8fa80631a8c64b29e41b543d40286a0a15c64577856b3a84f9c9a40c7819ab0692a170019ccc56af50870a5c2972a 0x1e004d94142aca15ec0b1220577330408eda5ca8eafd66900352a86f28cfe512df850cf814cb39a1e9d27a6498eea019e6a2e047d9aea0eaa22a9fa8d09c94911161301dd141e082a5486d52a87c2b43a4171d713e07db2bbc9e587032ae44ab055010578b751c20adf4f100224125287c6147989423bfc1f5ae893a030401ff 0x14a372da601b90b22409ec86c12b5c41575c686902bf92cfd4b1d51d41236a42942a6c12202c6600228283609101663430941ef1d5084e208a32148d68b178755d52b451ae34dd87da0586fa048169adf0495537348033a478c0f455e9caa215967e3c2a3ca018b837d4d8550140b4013e9228c85235a2c3ed02c54fc42140a9 0x846a5f202419a982a13281c0c17b01b6a1fa9c4a71a844a0ea81689801c19816cc16bc2a02d592b411a9341ad50c524505a725682d1968f0b3e0b36c95117e34a85970cfe9f7e4882c98ce058f620805648015046a513858b058724436191a54dd23a4f862cfe3204a606e9092c2c1998f4607c18e03ca8faa34a7fa83aa10aa 0xa9ea50280de8a00940200c54b1084e8068bd809825a9adf039931140088909620b7626bc4bf81500ab23502209141cf80d04ca73a886bd810010624ec1b749541ff66014a82a83e519dd1ad4f530f0c1f014adc0854ae524b3ed45c163e12a8068caa8408d46d509d4a2a164bc4923996640a906a212b005b75b89ea42428504) (l 0x36941214ac9933005507cb01a811262a0e7bb58440b44c1117249084723133fc301ec1c0af7801f498c472330301ec1c0af7c861aa8e81c0216600aa0f960350224c541cf00ff2600a81407cb8d015414a9fceb47868bd80df510d4e6539d42654504d12c4253a28268962125c3206281282152b9492c4bf46b3ed45c45ae02a 0x42954494c7f4c55f145908a6264d09440da01d4142a2a7202752c9850a46109528c545493424f80ea3c102531ddf34ad4739a903246bc060d4a93a852a892839ec902350a14e851d94030b96ca122ca1e22eee90b8e0b86567dd6052a3aaa5c8d0f21d05bf05be3729dab93a171521e308c7231100013f942453995385809060 0xf4a2e00310858a762a56a44a846293a03a13600c150d10a54ae1c89d0250f621e9a22a0ae052a4223f897a8fea18143179c702040254df54b552950ad51451e1403e48b80253d58b0a2a02acdd50b9e5e9c78184254a3151524d093e03a8f040960648d782dec12c845313390102ca52bfe13a964c23b10a495a8e60306a549d 0x49ce15000480ce798c2b540985e5484ad991e43a94681a9e2a63ba6aa0e39e4a197d51d40bd4ae522805abe8a2bf4290f07b129abd60fc51d94000dca862b24ae8f4207513132cd40a8af2aca097a0ad5df4432ca1d9350402a3ca28395c235084c898e143c0090a3d92991585ea4e0000382f8792ad6e15285aa033852a8b28 0x8198c9012a930415a800e010a9485440a860c59052e60471fc429ac128814813289820ad4275001c7015caa19078012147b0744a6030ae52056003eb94cca1200ad413d946fc84440a86072181205572fca7206fa5a3d244cb10215caa1dd42c17000267b074410892e532055f34a1860229238461373f817084502016b95a8 0x7654080933d4d253a940251858a7b28e622aa76a3b29cc85c07aa3a0fe1c814b3795174f7a3888e09641424006eabe080ed878a1d28bee4720e967405d315c31fc4c5c4988cb106454055d6ce98652b2df95a849c5151294545f0ce65409e11703c00c532d53381708a8ed015ac1690335795277005a8249248fa3857b41d01d 0xa880a1fa9069a299ca2fbe25305041432546d41d5a91508e04a20020e6320d43050caa422272d6c3101828a807d15c39168a9d02509743a1001d022b0bd493da22e0e7868a572b61c2a272ea41d5da05404a8305770147ce81d080152418c624a83819dcf751e0192820a172a36a002a68a982a37ef1925b08d1cf05547f500d 0x80bbe4890b32402ca176c0ba892aa404050fd4833056163200c54f2583d145e2729bea910d82004c1432517fc162474989850d24a25901d44ca2c8a9892a14223d015e3b02ebb2d44c29610720a141a84e53c943154d14ee531dc8a246a17ccd483113401839a8e8401d308a164269899c81d8a4142a964892a8f2aa72892a41))
(n (l 0x4cd8129bc0dd2262a19aa38a91112f3a551285658b974a0b2900a0196468f5080729d2a0c2860a1aac2cc900ba9aaa0a124039f00a12f6910d8448cb90f09d21d2a8c0f8262a402806c61e3170894ca44b1733fc16062a91b95a4aa3cad26a958c0653510cd44c064a79296646a86659345c23471ca300817e962a5ca091e51f 0x1023f5043e3d2cbd5e424c7a51a1d55527140f525d42f58cf72414e6005475ed98817c53f5043e3d2cbd01ca47aaf8a15a3f1016a43a879f1b2424551cf0ad43151c89d285491a5bc8b18f2a179c0185e309be98a24cd4ca105ebe9a2c8aef30c8055b885656b806290cca211922b082948f2a8caa02a18ae840dd8c808d49ce 0x89922609a0ab50bde2c568370b18d6160672a0f65338282c22b24168b41a83f912c751b8528ab2fd5932a3daa4436108a3399209141cae20a4d2301570c59fc646065da958a2509f505d51d5cc11229cb4a0f8f4b1076c0a9442f856bea958a07ecb3529542043912854ed51b52354a32a55ec0a2e4c28d05f57b6134850fc40 0xd55e51c144a1fc914235ac4cc561c8b7e1245e28053359a20a999a86854056f2d552451b946f5be06e1032c951953e14fc54511230e42489c427a89aa6e1185063c5650beecc9134421410d9368f35488260a81d6a25a9f4a2a2846a5caa0617cd9927a8ad601088649e54454a3149f2aa6a93aa3fa935e7ba8844c558998ac3 0x9aa455d38509a6e000f96ca266e50072a3ba8e8a0b12850b0390ba50b3c4c146730d26124c505854ce53354d8430009f8a0b06b56989ba18e783b01b546af834d137414178a2460b0033b09d47e282c6989ba18e783b01b5552f4109b26cd28fe80a8c3e6c3b805fb026b0280642a8244c19fe730b2510cca34d5268a761dc3e 0x56b3d124a00e544dd888e540839ba3f94c451507f240cab50383ba87aa0a2ca059948a576b37067f85587aa0a2ca059948a576b3700707315f84492513985993ca17bac8b10fa440c728d02797a8071394b22a62bc011b5361472074a1baa52a5dabb44d577427d66ca1345b281c3f94162463200260a8b8a0921d53648209e5 0xf70023cc3517d4429c283ae7309209972a0078a53b40039b0af0692988a9aa86080a82c0383829cc0cccf72a54d2622986a4d2a4428950a88b8982609920bfe6b7c2e54ed0ace51409514654849264abc104c4534b2694c453f9104540559501c801e9d22f552c548c0e124e62a8a3ba8eca88f9b8257615b948b7c10052cc9e 0xc062686028eca6e2500252c52f553850b3d11f25149754e113c82c59ca2580b0132e54087ef08225020491570e54224da8c477545d5185130731ac77980b0bd540549d48123ffd0477830d6a32695da7744d5202a0b3364f321345ea92ea9c2279058b394266c96204915705828b9b4bbc67095772516be02c108a45f5360b2a) (l 0x88e1e6b16183d1173569ea813c3951bd50e54cd53154f553c55d2261a81bd73d48cf860b369f9e232dcbb52f94625161463000250c055882d2a76b9dace94288895229488556150052f94126a2914a340d2181c0136544ac5654154a80bea4d2988a172a0654a99eaa9c08c98330fef370452a04a8ba956a4d00e0eca6e08a50 0xc6198465199ff29965b2f1398e16981c2c2a86a529572c0542b831906a11162510167613e838543173e44bfaa6ab0ab2ca1c285c468cb2976a56ab31fdb02a440f80430b8eff54d4c655054b350811340c265884f294089b5be09fa07bc5b540f3acae3ee8c8f03945e5281134b7c05a540c18523859011da64b3913e4db7a78 0x322a0c8a2028eca8cbbb463d492a2a8c5e2b3992a28f8e532e9e65c2e7c135659c3308ca35adf415c20d402585c8a39810e41896bfcc087030d83e5d011f9e9f26dbc1e51c89ba9c8b930517e00942882a5706e5784e51caa218479700cf00e1647e2285089f51b32a15a0a17e311d4d2aba90e84552594937ce7eaa405a8dc3 0xa948b4443120b80f295cd6b319512557940e7cb849a862b220ab22aaeab1a8a2e4a2e8683e50c4e0c464454a34b121845126c3d10061f1dc28145f5023fe30794420a28a5da45485d0c463510162a0dcaf02b7a88a9ba8eca492c542c81514056021a1b6ba1200017acc83b2a6810562a0dc04b31bebc0c2a35acc6318004700 0x2ff409c31f834f505063b34cca95e21e43f29046b5299454172a250955325451fac9df157558d4b970ab0006dae6876b54e1d410fcc68e061519174850e2d1d15c0c6e0c6628c34af0abaac6a3728ade35a94ca3192aa64ab32b0da86907ea1ea8dcaf1a32281510062f03ca21768ccac36a1a4813a82bbe43285f5159f45452 0xc42e2226a218a3f16a70d76191cacf87aa5919951c81503b50b8682aaca64aa88a1678f013b6cc7b4c0e561e435a94ca1506321151a172a11032090181124548a1b6a096f342a6b1abe5e78821f65bc97db1804b1054b9f1c140c91aff4b7ed03be3b2c2e85417ca9c20c86d2557c25b6e9bb4af02a0be50c1332a2a03852c14 0x35a972a318c8ed8152207c32195c4aa8249350ca64cb58d4db554c2c7630d303958790d6a53285418c8451e05ca8440c92aa0908ac6a20a926a8c3914cd10ea087d0e064f24ea81a680e950e57a84d134130b4b59a20c96868312a22ba521ad4a653416bac2a2065927613e83a543573e44bfaaaab1aaa6e918048a054c98422 0x8852a38d35065f4408c67f098b3c00daaa12003c44f3893e07151e54175398a7a9ecb3d06adda406117c82cb093cd6740102794c615c89852a1e1412e1f53b032da1444b287ea0fa85832942cf25549453d156054314b971ed21c9a8b5f884a356071ea6988ae252b8a19a1eaaf976901805d22e022a0ae8f36218b5b0782cca) (l 0x3418cc3a69cf420f846a5906a51114ce50cfe0cf62990677007e19cc19bc62f832a4d2a20a4ca858fe109250cd60cff300628ae298f0110a12bce07ca8b808c185083e328ca88cacb3884a7315153e14030ccf41ab7690188612482d411dfe202a868b2216ba7a0cce148a328663226b8b3c278042974e42a380ccb0630835b7 0xe713fc4674505519ff00d186c1b974e402f8a8fa8ab78710df5381464122a4ba8249070bd44cf105daa48a2a08a3628e2a710ed59f04b208cc639a8f6a3180c470000f65061403f84cec5988d8a8228e2bd411c1eca77aa38ea111a4314037958119f039ac664d2d642654b0444b1a45778a62d0a3f0b087c1854f94b972894 0x784f008628dca030e20109f03da832a1a3c31b3eb1228695d14041b10c5b080422608aa6a07c5c59e110c550d4e0f003729640d1632b0200129d6743888cfee7a9237d4e0500021923e572c411cce93804554990a268c361c44314e050008ca14831a7ca7205cb01611454dcb9b58f6b8b3c2218aa1a9c0470c628887a536b0d 0x5960420d971657338b09186a3069f3902c038ad6c31076a8a80cd4f2500feb3b11aa21b14545443353c95a818c133c8351501a6c49a663c49f9d03da8c61560304a0000c94f83814a250d2e54f14218a1a4c2907a536b241f535e2098d90ab602de6a48d5537d4e0513f64e00012eaa0a82463245cc605eba023f3c435285716 0xdd75745779ecb59c85901e46aa340d5e24d331e040355962daa350125ec950a3a842c0a3252547df1dd48a29580c129ab20c94f839145a160acaf8c62e0b750cc2328e6a122e532e604398a020f8310644a51ab9e939398aaa9f8aed20320ca47237a9329464583614315021e33554d5b93036b5cb1481a9cd6feaabc644a825 0xdc1d7e7826896a26bc8a2958009f0722b2be1984651806e003d2691a9091551e08701b513b6cc78873512d5659ce452010c8088887a84a0a0944f70080ec01888286b326291150212b32628e9aa28cbd278a80c3e96b390b203c7d78b0a4a81bb2c1400704148d51100eaa1c06d4781009534e94c47475b3d23aa9e2a8aaa340 0xa23610ec89d266bc623e82859604c2f18f00363a26451a932e6ca934a63b86c300c0001afc72f8c4e8c2a22a4d39c4201262a234192cb541a8755d61232a6ca9e4a4c21c149943b0c7f8394b09f04509a1642694f353e94335020a314b52680926761138d435da254f005c5cccd950cd4334142cb0020a708400c000313e661a 0x110a79a86d313406145c524d331f998ec00a36e52a840833526bd4b52280009a50c94f839155312554941a20d84c1ea220a22a8fc26972614aa5912d4d6f866a98a86c0a15ea134d6d434815114887fc62668d9545023a868b5a5142d6520c28d44959604d1a3498d5a36118ff13a441759514228d434424a8289601b3c1b2c4) (l 0xaa09a7eb29a84339dd2542f467829cc168842287d57500c23269e12cd7745d4b30488649a496aa518d1e7f29455559cf8c4cd06ce505435e5aea44558e1e4b5144c22a45428a5383fbf1ac70ce86653800e39a9b4a14a86d7089e19a46149a6b89ea2aca7eac259aee7229f6a9da9caa8d2a0ca91838ac0a98ea1ba984a3c33c 0x201c51c954741bbc1bad120895711e5c618d7d62051156874888603ad401a042915a3912e674aa2aa8a0373a2a5e014843aa86e3108869ada0dbe81578c36d49848a04950d16b4a2848304b568d263568d8463f9f0bb5294836db3e098b1322954a8224aa12113ce554f151b541d400f0588c2c3000a460eaaa67e29cca09291 0x53954e6504940e3c61aa922a09fe76241bdc3c20f949147dae18d7d6c2b100103897030f9405426168fb10e92a14a756681bcc6c13ac0e024a913934301d6680134287225cce95421143eaba8062e02394ce619de99a92ea0e2a8c51d6071629707da9c4a76287ca260fb533143e52016254a5ad811eab99c48059e40d81a2e3 0x1a8b91a03c16a275280573340160cc54414d6f4066a24ac2c82c20caf8483a330b81d3424a91c0cd61657babd969a8a95515994e641bec5f7935b1436003bac21d5481aba4bb480c933983e2113f2748e786cb29054500d425bc928149528544b552506c8b50688a8224ac7098054a0435c4f51a3930662d1ea9a32a53aae4fc 0x2a9056b1824010aca01467cd0508a3aab72870b131e962a56b9820e0e507cab5856d32c5e824585d43ea13a786729aaa1c2980ab22a54a1720dd42951514ec51a047a952a1bac3e8aa48610a0d01c847a952aa1a9dca20b81c1a078aa1443117a0e0620950a4261929caa3403f55adc93289762cee5147d830b55585fe81bfdb 0x72d0dbad0412c36549bd87c6306c2a2bec1926a6a423ce04a5794caa4a8454d43a785aa1c4d2a12150e1ed0059a803e773430b1208258c60d851f06aaa10e09ec3e0549f032aa4995a81203ecfe737d49254c965a90aa528a2f022e2b9ce59dca210ce1ca09304b535be62281c2cd4354e8a531240a5624104b36add04b40565 0x908f23d49659cb0a93270231267bb061f0bc56614c7524c133c5472b98c423b1205839aa9287e08811547a5b2a1a174346bc21132130e1402a207d511158c1d4b3c0026e29c0a6fa93ab6448ea936816224ba12314540ee4ec2d94d85075c8957c1a0038d8d65009b8a5220e2e059a01223cc3706aa9bea62299ffdd0e053b8a 0xf0223f3c1204a8031167e8209622bec61033711a3f596263897e9228fca5caaaeab92939b6b7c1d73706c2b34eeb361c9d4902ec889b43e1155d0918a1d552451f967820ea81d65898e0a6ea3610389d2896e4b014dd46c207306274a3aaa48a3f287270188b3f53d14ce5ca8723375b464b0333c0328ab9bea71a83bec6038f) (l 0xae43e07e532d4c85277634292c03114cfd907e0070844c51109a81e1ca824960588c65d9d03ce3902cf2e54b2ce3501fd223e02b51baa712c22b2419cac8d0a4c323b4872f211e0607e240630232a08258132350060ce6cc839588001a9f061089848aacb89f81c2634a9d4a762967e98aa23e4da4557231d5416240a46293a9 0x1575902be0079eaa1ceca62c453251a1d595145fca326a82187e3253d0c35441b4a0e6e0bbc9615c90051822d9dd057c05a532144dd888e5daa66a5aa8585314ab5048854a5471c8302173cc9e6a4932547c1004fd4e2539150418cbb4229dc966801a1708004dc5003c9ed964f17a1f8642827b2346a528e8a2203998695d0c 0xa8f8aaa254d075b067e57a3c1cc5553946850f14e030c473cad51894030eae1c8cca1614d52b140358547c6de908f3294a341d4c1d3c402e2a078eea932cfc2014bb500924a48af982ad47c280a71a922be6152481a5a1b5a343cbb55cd55141d2c57a3c1c3a383a1b6e5b6adb10dbe771686d6b6a439041728d4fc5b1439f93 0xf15003eaa6e292d5d10ab28b540089049423bfd157085614f22b48158e0d0a3e1e6115a40bcb1c475214665b4d7758b100db3f5c6a57281da9e4a78a8cae93a4a5426202a14a7829e6a32292659f9f0a09960a5ba8443221389a60a37040f78ecaaaa239208b2106561041a285c842506564268b87670328cc0763075f293e33 0x5f704808a4720583e0b354fc22541d464519946a51a1400748e93571421546b03140d5629542306c989aa8608c4482926a4128f832b1a150404c8d4018c204b0265130800d0b9154dc6c5dc5688801120928477fa2ae10ac29f5507c2ac83b59e60cee33aa40ac714851996fac3bd95ef69aeeb16201b67eb8d4ae503b53c94 0xd422c15da78750dfa147691a1dd141e5ca96aa9010c50509201cf201990080dee523ad5066a59f05b09010c50509201cf2019900c5a89fdaac8784d43e463f118713d47c3e5966352a7cac714856ddd4151a552954894f951a5724254b07a28bc86545d762f231f8ca2e30ede1b95946c5a40c904004e513d48151dd5481069f 0x90ab6fe27aa46a03788fb1b146d54b5762287926e27e8c49946a508c00fdcb6b7cf7564de84a6662864fc51a14b452ed4623920a45f20050c52d148352f54141609f2240aaaa0c08ea806a551181149274912c8c4e52d543bb83b9880028ab0017294c414770e0b25c885505d578b2e3d2343ba283c0352e545c5019d3e5f83a 0x352c911c058b02c6c83c58b142103653179402ac46d830dcc4c2003829c6f1ac71b22c5030dc87870e0a302a92b7640b3755ba22e3cb6534867f946852dee68a0d9d0e7929e6a1e0d1aac881dfc91a1814bd51f027a9d4ef1a4486e504d06f2f835a8282e54b04f903bd80fdc68b72519adc99be67b900108a6a3e0302aa88a4) (l 0x32694e33cd4b25baa2380b06c500aae8cffd8be404a1abcb0694ac2df53c086c504be4de57303cd5b3fdf12ae89a5711f7b5bd219d005e1e4c892075c6c50f1ede9182a50ec9ff25dcbd58d56f0b280282e55f26f2a355bc28e10282e55f2079f910f351a53cc34811521cc252c1128a4d2966a374a97962b774d5f8a7b3c94f 0x9296883cf85f723940a7155511544959a51c158350950051c946e51b15537001d9332d4a304864132e14bf52896562612f142740a12553d543cd85150f5412522979825ca07ec295d803cb904f1f17724d9befc8835b920029a914ba412e51ed46d5269c7c09ea2943546c52cd162b774d5f9e4a79a96488e02c58145071c156 0x59c819aefeb033e5455508a8c05144bd81285553ed112a892b34a392850e8e3e58827429669470559141551554f95c281c20300c09af1fd483565200a3728d8a057b07a9b89f91a7ea7e07941ba03d51e4062b59ea328ecbd719427c088887c7483d185753a013a14900a3fa906aca0a506e80b44c22d703852ab201c563949 0x16a9f945b1c15465591429505154204472560d1c71556364672ba3fe9a574995cc870555925ebaea0303a28deb8409b52716d30f56c2981a50abfa9f0a7ca926802b1c5414b3f52547154c552a505145553e543858509e526d5235194145d5107a71a3e38a8188e5264a5a220c8e58e931cacd2a8c82502aa48393ca1c208cd 0x911e2c1cf1d156338ca541ecc1c294dff43a299cc28496b19f06657fa5a68b1c944c068466fb909adfc8e620caa5d29a41dd141e05a8844f07d2418207962e60a80780418326501203d7b24922a8932a4aa833904f80aeb97201bd26502501aa05af02a623f68b8f3480176be013c68378844f07d24182079f00f5e24b058bd7 0xe128c88b70c15100019870424e547153b0112754854392990aa19fc0690aaabc28e00c0942d5c0f760cbd2c501bcf60d1eb7aa5c8d0f8780079f2a1edc19f82db0bbd2143a0230cc123729c50250095821ca41d1985c039aab484c5551112a3a2980aad296a8b954b91a1e11adcb1d20c093288481d310ae9a0a0605f3280deb 0x4b258b20a5cc08e3f889a582510281753289824e551b7071d244bd3b903583929a2a082b0666aff45bd4c304eea0e0a01b8e4481ac3d56f060496359bc55530548310049806011357824dea8e8a5b28f1058de8392982abdaab6a5aa2e95e85740bd40eb280844bd56088b6981efc24f81827571c2c70e08ae3b43b28381c14b 0xc00066ab0cbc222dd05e80c0fe8995600a54dcfe600f9653047a930a6565c2974b990dac9f514833a926daaa02a81aad6b1a22d1198a4face5800189c04504e469f2846d12f14ef5e60aca157676155440287c745cfe19ea8fe0e009d13aa1f0c7f070116ada7904a62aa20a88a875b275783511758054dc10e0e29eaa98201d) (l 0xfa60f9e0211ba713ca953b0a000600056520ca82fa66ac19a4a29ec86766218bee0423d454a80c3b083296889328949b52dd70889324954548cba0ca656000dad5272c02183fe4816f55e94b75c2a151c800182894a350c53e8439420f148b18d28331f7de2c6a500aeaa86a824f25108802fd407508dd2e98758dc1b864aae 0x4aa83387df36de522ce42b507db36de55a551369eb187c0e520e9755330b8073c122095865e08e8a39a96ab3f416a1a1c02642adeab12ac6ab2ab066a286628b812a3108df25aa7d0aa214d4dc50fae419cec11c88301888a994a8d2cc48e3988505323fc22888b754009e5515232e4daf9c2ed4dafc42a6512a06a822926a3a 0x548cbf88e61612345177f9c2f54dad53291505541949353029ecd35560cd450cc5ff14825701d46214f54901a5a26a760b444ba8a4ec04e8e243a9062fb948b598c603000222a8e2b18a01fb67e36284577543d432200c15421d6455e9cf4528943086e70c91bf1994d153b11f2087df4025b22d6805479511059c8b10305229 0xfeac017aa832948bc1a2950a454d884138160739ac10c5f724029352c48d8d8a1110060a9f8a843960108244ac03816073920083d77543d51850ca488eb5721c3a0188d2a10a2e2ab682bf8fd20ae2aa98824952543b09752ad4a453b1598c6910180011c5609412f1621a40a720feac014aa82471cc4292991e1f8c502c1494 0x90557c57d7a0e250c3e1fbde803f596272e1103eb32c42bca074a40401998a3e0a75565762af2d09413254c65449078a8813ac5a8895e5a9a5750aae7ea98ee630fd5200ae26ddfc414eac0278a9aaa14a842a0ea5fa86c4d1400262a84a8baaada0afe3f482b9f5ee68063504015085e21093e75a8b8b1fa415cb341f9cd5f8 0x5324c3fd941f90d26ea852a16a86aaeaa9127ab3b09021f956049a2b1ea1fdcdd161448ab4c2c14ec136a56a0e948096043b28f8aa82857e54a8c6030000c4e193e54c65c8d4854e95833654334e1451f10846072c84b27638646479c2adc0ec07f31deac328a1e51233d642451ad0d1d83bd42e390a7606a538542ff6194cb7 0xe5003659d8751a3e2efd4926b613426543d96720f884c0c152bb158e454db79fca7e2c8890a542d56f558d56855a958336543305f60dba0ae66aae8ab3ac4cac92e82e11cb0853a891434ae8a02030382e740d9173928a382e84ce84028012e83ff88e5848bbd02f1b95260aea256cc77088e2adfaf9c0ed6e4c253114a9558d 0xae568d4d2090215585001501510c95564d65560f8b4a57ac8a872ca5ea2a6862adea0130ef40b0205cc038f0a3ca8eaa16a2b51f8a8c2659c4098407861f919211ef96202c3caac082c7581e14ec0b2b570ab4c928eaa5aae2936ee16a00c6e9c4f100e1006663cab59a0935a14fc587531ca0738076f45907c389f1f2087c13) (l 0xa04b3958913693450086889864638a8605c2847c62eca4c891434ae8a021c9436096e54056f7cbe49279d0fb55adc5154fd78c5d949839286c12dca80ade11ac5c5008f9467c2a04b2a04aa12a5ca7f39f0a0c0161279d0fb59c922a6dbd6a5145d53f4e54b7543155359550f538d6314cc3003ec03073143552354f55935994 0xe95790864ba92688aaa687a960a09ec9c6d2aac629986b9286682b429e4a8452aa028b8524d715441422719154e40b829247411bd402540e2b2a04228002a422181308a9150a294e0fefc6b1eb3a1994e2228a2a4d16355abd7e510364594d8526d50252dd50c54f147147f3970aa9acaa87aa38e6a28e4bc6a2a000a99ca2e2 0x1087a8b8b60007f3f951bf4614db52a1284a7fa94ea3131882a900571116e80aa001823f945c54154db546145f52a1284a400a7540511ca0123a0c105c1d96c226488e1668162eea283c909abf43d51b73ffcd75499422003f84ba55015935a553f560f8b4a57926892aa68829c658ab4cab18a661ae6a2140d243c5c9e89fab 0x4024cae8c9f8b98e4fe517144fd932b3f12620aa2fa90018c4cc092e88e58449839a8ecb3f342004a741143d54950b83b2d8423859a058bba8a0f3f00287a846484d5f851e932b6fe9e2a36f0136d51855094124728048e86ac2e0d5d00148631055200ae26ddcff532b511154a6d6af2e445206286acb7540012b1a36d49e5f 0x86a0b00551c940e1208d25cf999a8a05433e15041954654c94fe74f55acf7a806a81c5754084502ad6294d63881f2a688af885014bc50a3e803065daa4ea53a58c5330d10515bc2ad195089b8ab124e153d5003f234194430c005550d5f2c72c1a4ea49ac629986dbbe3682300864b255a5541569d513564c52b52a26a20a2c0 0xfe9c7a551d0759cf814550fa50cb7888d2a091124321948756294d007eadf29a6a3aa80a80a8266729c0a59a82402da8552d5ce53095c6540161233ce39132ab7aa90a802ac40014fd500888f8c49b8557950752e54b2514c9b56a151355d54432cce150082c025543580c0e430e4abc842219b0b91ac493854f55127860832a 0xc34fe4937ca01b9ca09841fc8a52d544533de7330d5ef3914a4db58a82a9a4a4ea947b1c5d4f546951172cce6510801e2972d45f520d4805d3068ab9aadeaa2404c68f6cc4271a918af11ca1b884bf6702162daa80a88aa24a36a9a0a4329a035d40232a8080cb383c569e0c8a7a202be416cc8ce0e893e5c0efa6942507c2d3 0xcf76094368abd7b90a232880717c0ae22114a692afca462872a45a910a3620bd6fe1b2a7561a7a96aa22af5883b00b738872cf59861039c8ad629d2a095697135ca23386d23ad4a8479412435354a7578885a810fc7a551d12006cd0dc1e0a192dd49472692a7bb820222eb00841195e4524a58d7934affba2a3622517f0ea))
(n (l 0x82baa21f7e018d8e4f260e154415437d9cb20e11a6f2156518918aa62a8ab416f21d310561a1c23caa0d3c0405eb7f041380246a910a972343e0438beceacb5b05882300be066ca6d941ee710e59eb6b14c33a54b339944252ec96715b646fabdec22ab4ac1aa7684df929398bbd08c500d85561d61e408009c622284eb76094 0x3a8dc280422d542524146c57888d0ea4c582808532c10887ac4ff872107663149a7106e1066e5d23491c5112430ed44556b964e0e5905235546523957750080a045508532c471444108872916a222b106b557f573801370114a47a8600700d2367dea4197a504206023d44456207b2171c72533548b55415145105e445db75dc 0xbc85695c5f0e11aea219bca7561a79a651108e0a89a845f6004d33b948c524157957906b2ab2a492455e21d44550845910428b9420fd3d6b903c56bd79848168d7f58000492658f100248725a11d502d1af939cc2390c0a864a232b5eae4a8dea72a4b3d43564548e5539547501bd281b0a682adca4163548b523d5785085084 0x401209a6713b55b55e71368bcdae69216adc39944bf934850f0b0302087d0869cf48f19b4bea00363d4d3348e40220299aa78165421d460900fa8108e339ce0087e903ac87574e4e41a78adb237d3b426f9a65914805d31086195c02ddac1416d400045134692c9a897f9312e0a19541549560800e19846c9ab1ea46a922abd2 0x6ba609a42879b8a890b1555d4a8545964b41ea84853aae429f6c42ac5b8ea2f28c2a2faa90e86a8079944bf8c0821f94173a8b97dd0db2b670a786632409163605b9a6997b4aa1192b54dcf2afa924428aa87a8ee42443957e55c8beaac5b8ca2ea8c0a2f2a24c09cda6e127a229440d893e4d2143ce94098afb45fccff70e32 0xabf2e983714687d402f28857145e3e218dd3a502ff9f4db2b36aaa28858853133e682e18898fd402f2fa44209d2f3c88b53dd7494dc03e36c89a4287d7c181043f282109e701c4258bef67550e400312f6807c14c7a0a3f2720d3c6154355d3545964b41ea84887a94eab917e56215c8571d45e51854a8da35e8934e026efa91 0xcef1b5cac4191674699552bdf2a2473cd0f2ad619476293c4c8500c92b257bd040e291c740d13c1b81406d70c8822554af7ca891cf343c19de862b7f42966529a94926e842f812216d993a04882bcca493953b799426f57158253f548f54887044c6e04c060862a1aa942ba68729fcb94a26bc5654314022f2ba689003945116 0x3052b6aa30a9a2f4a89e2661c3a44141133fd49e050167667a886722ae090021c343ce12aee218ca23c829627e8d196e752a00a7f28743f158554594325dcef037332156a32a8040f9a6004024e8560d56954514fe53f14905f404f3a252ca3a526c8324ac95ef41053fa38e0140d7a0279d120b54b28e94a8a96113c0b54ae8) (l 0x7809c5485a2c82a00fd0088186ba9aca59850719d2250300e12a182bd3a8801400e135fa1a48a090381aaa8988504533d43a204ac5a8f88ec5e294948046a0420c1008c30821f2b19eb0e01e010de437e5148c2f4c95b759d443589274d5536515846acb490df44c1ad870030010263e85e00701826aa50a2254949781c0008c 0xee197d7820aa39a8c57255bd56d50c53f44a84107b50092ca898bc0e068a84c060d61f42f01a020a00c13420e15420296184138c5ee9eaabeec7ab20a7aaa42b980f24601b562e1e0b2840aad087a5009748a1422788091f5321f1bf01fd7520d6bec3a847879a2e4f2a6ca79acb6bd27ac380aa16151009c087313c5e82cee 0xac0137314cff10d588a1894a818070953a751002801c447cf02ec3bd4320c15670060d5ac0d0501420f8891c0389bd621226d46e1acae62a6ca8f0fa1ccb218bdd2b53c551652857a94f9fa28a8aa8869ea94ea518509712949375000091330e18944da321141e4644dd4835d509daad087c5089749025285089e118808a051 0xd57b060758907f9b87806e57b3ab55137afaa45cb966223c015c08801bd867f3716a43004458b57110e559c2ef6114fc5d9d03ce391435010942888359410fe2805da18021ec8507455e0a0ac583c8101760048551111f0a24b8d4f683001a2148c8b4a0e822204a4abfd18255ce5d4c9abce222f69aa0600b00680f10a1f8b3 0x8af0e7d8a2f116c0e508ab2b495a15e8f07114e599cd0f7e01f2b19eb1fc07c84519b7ff58fe2f676090b5433c44f91cf1f5264e59115089b08972b48d075c00dec33f10175e8d0f2e142ef08d2a55194f01c6b5f9fca3914551b95eceb50893024603381885521f562e4dc3c0172b288808b5eb905de3914454a554553f57a 0x980c33808bb3587d0bc0680728bc4fc0027629682f910ea22a116e5c1ec0bb56f945adbe6a4d7a90bd40e6fb44092a51905a9594a89173b4419ecd7b00b915e8f072a92d6eaf3845c3a10611a943ddad0ba217484598fff2ed4a142279c02252079a5862f72b1543566946871c8afba90acdaa06a6610054b15af551d5095ec9 0x18b62119ef70120ed546de3670790053028d222c1d8ad50fe7ee50c00788523228aaa4a9044658530c53f44a8231c72ad700592e30c3b0500b9a3c9d55118637d6d21f268d412c32c6770bd61c0117e3b57b74b80f0220a8918f6c833fe992b6ebd2804be4fd0454b80314512952bb5419fad68aada26512346ac2cb240c0040 0xd61f42f01a0a8ab4aa107ade846b94c0668d6597d6b09812e84f17130d8bb09651b835072b7210d5882fd7bd4a62587788a652fac4ffc150abb17a51b8010e75e009ca1a0a8a841e4329f4bc0722ea5a5549552658bddb85541502549d4b25ea53e7e21970a4114b44960350011c1475eed4868b62c72f25b507811a6ee90203) (l 0x1d2f4a23252944718846c0976513133a113e665f00a014732a01019a23f32218b98d4c49714a4a96c3655695ef2204f408d6b7ccc4449111be0c8b9e868110d4ba8dc5375446d9c1f5d55334955704ae78a5c3753955e780ec4144efd7788a65df220930a21972c2ec44c3801c0a0bb0dd5473d7c386e3150818060ab380328a 0xaa7aa75af4b3221411914a5861ac0505983954e8554bc8c533a9992ecbf00a009cf687028c0068851aa59804c484772ccaa644e3384602111f18b550b1a5d57584c497145b1695ef13ff98d204d959a9383f1037310d2ec51954953a167a6f8a694b3f846bbab26b82573d6b748a2661870178715294f04962685e02823d4f51 0x4511301828f05f88610b80bc375423e0a36d4f35d9960281dca9328e6b53d9c08d586c6b5f96011d17ea75ae66933582e8219511f4e90ac9a52cfe1948b3cf2c2d4e76298c5d99616b79b1720c80ff17753c84906e18092e0402595c5f1a87824b021f01411f34211d1cea23aee54d69b5f1800f10a59804ddd533fcbf599a78 0x1826caa92a14a5b3de4dc9762e48e052d81a3bb4ff03b4953c45dd2309961130e06ea9b6a752ab6908f245c0209568086d7651393429b51b8a299480e0a42d9044e8ac002ec16f6a7aaf4ac72c12aa93f67868126b05d0223a94838290a142c8226001760868fe52194223180c000a4282414c0a291e932a23fe125eb3594ba 0x2864182ace00cd2aa5ac0d055d66e0c05a908eb08e716afe2a30d0d00c83063953a555950e57414e01f2ac326201047655edc355cb50ad3aa72aaaaa1aa45a9042b5492899d0a1c1ac3e809863a984840449ab25f8130bf1ea42117d87508f0f2dd54f55e0a478051c504a70aaa2a18ad60c82c48458b8782ca130a5aaa9aa34 0xf28801b819ec4136815f540d40154395d754955e5454ab38010042330b83718606588ef2b9e78a9c0648d01052b6bf9f7008146120a120bc038c80ae148f048f9ab8ac7afb41800d10a4645a528c538782fb45183001a214761660137954cff178b154966f499b86e1d00224a66d5937cd5b516171b249d510dd2592d0c3c083 0xac6aeeaa56b542700b0d51e323156b82cd552518b3d10a0321a82654580b9b311550b8b9c05e15c50800885f304a24af3124508060dea81055824a1cb44a0eedf3f060d32b581a020a57d5d95070ae1bb52454080e2b31b74a6329f416d51e29c43140ad9c41096b43c154c08f31c2aa9a8c5e8168d7ee452d7f3be85e2972ad 0xe0dc0a036b8644112aa57be5448e79a1fa1833be852cca5352924dd2a481670e89828adf1d0be52f14cb76a949afd4a68aafbec4c654c940c76e554a507fd1e5021d51501dc0675d178e95a35c248bc5cd7c89c52d2e29242afba9c10d58006f9b4654a8d45994c6538218873a9e0cc024a0008929641ddbe7e35212d6041401) (l 0xb89cab0a8d0c08ade2574231205bde5665041783ca4647c9c834f271548566d57540d343663220903822681aa38e7ea8744c14cf70805f2978a982996f993855ae5279e4a95d17095001c061a120c4a4b406875994a695250c274c1a2949c9283e7ea8645404f3a44143c84073be2b0188e2bf074358540e050bb96b20c84f09 0x49e050f352b08aedf96965712068d9e626fdcb64363c65856af445b397ca71a2c5caddc3ca59f99078fe33254c85329561512b345d9a082b0267bdc49858b8782ca158b1b3cc4dfbc6596c8e3458b88ff190345d58464289ca23ec8ea7215d326162e1e0b2856288f7159b321f1b5cf2d2cafbea0a015a2f94c87c6642aafe68 0x120e9cd2d1e1e1765900101e4ae1b8403014bc5cc96940c1ad8182e55ec068139e72507c820700284f019d9e65cace6968f0f0bb2c8008026386e5e2e440e354a4d7e6456f3f541a4e4941f529a133fd524b0a894968042e3438744cd62ff67d762dc2b72aa5298ca167a60a98aa64a9a2d46063d462564c2c5c3c16514952b1 0x450a80111204015860268153a52eacc961447c56f0102818f59d54ca9f00c583c529e63437715054d54cff8480104258ccbd52f146e1f8a4e25415e2090b07cb40052c5ee586cbf757ddbd545d5ba50f84e2e98d4ee48213aa051b02a0f8cafd9dc3854b95a00270f457b08c26e7fcf4b5f8688f13a2f39283f9a0385e64f0f3 0xa8baba5cd5595527514b0402d3dc7c82ad444562049710d485a31a8245d3b2263d9b56616529da99aa8bad05cd55954995448150240200489d20e1615c909202526543e5a01ce2f75dd1dc63d405dc3ca437ddc1226f41133fd029d9131e482b30acbaa22a7709c5690a4070b20898cc53952c0504d94487a08f2ed595563d5a 0x168aeaa8ff3c225bf3388928c5384da934a4e288e812092736be248c1227844b7fb8ccc642ec1112e40602468d463245c282bab3ba6b7f200a6050c75b3938a5a5d5b4847f8497ae4ad537523c48f9095221758146a4d2938a7d2f018eb17b891b156b62005dc3ca4378d490920b3b2263d9b5661596565d54221a76a9d299a 0xaa2eadd287cac67ac38085ab82a4117840fedb2510fa5ce0d61f404c26d5f224cc24bc5ea5e0972a91fe2a44963b04766af9e0188913c9c04295866e62f71c8e940cb5f05941eb32a55b70adcaa3caa52803b021df35955e050b3d6851256f4536bf3ca6f85103802063572540ef83dbfd875aeb02e1f20a3504823a09078ac7 0x10c534c0a578162f7539f209c51782522cae6a714b4b9e4aa70384c5130b8a7298457541c138000afb870a24dc630bf57f8100f20dc4b8e2fb4655aab01a86102071678d1adca56156aa7008182a2121b9bd670242862841e7e2ab8aafaa48478f109b53e9782d0014b17b886a02a7ca9fa990a67aa84aa0a995bc0af980eeb3) (l 0xadfd1d2aac2ab4af33d350a05807401024fcbca30d1a6ad186442360c74e1a826db29a2a67a9868c2bcaf493466914b4403188c1ee2fabceaa2bec1990000855c3533d5cf5539f21c20b49e934655a8e51e472200df36f5460f6cc82972b78a24ecaca9868b450855c3533d5f15e4e38464b38307a3c04df2508cfc5579ca368 0x1843e955d55e9098800038270090e8bcaf4970ea7a4d1956b3ea12a6129e129628825a098752ab6aae27c49938000708aa8c4d8dc351c810131d580d400df3183c22ae28c8aa9ce01b08b296470d59670211d0ab56a9546458128e0e8101784bca68df3269f5a08c3c864122f02b8bede289432b2a61a2d15425d850bbb1813d 0x2af1e406529a2b00280834c2303140204280847d782d935e5d407069ab47eb2f5509a9322a8bb03d44051644c47980e0e85d46c8018f849ac0a3104abbc644ba4b95155298130e82b8071eb2f5509a9322a8bb01640066221cbea20293eaf9871ebc4b94cff8f83128422aa2639864d780070d4cf573d52a165ba20bc240d4b4 0xb82f955d518b3d10a0321faa5228b0d95188aa84e02f049059e41c9548a88a6729aaa61143cb3d9a2e517254081844c727946c22c04d243f0a8eab66e1ae9055d02734a7750dcaf6756aa26f5f54a528817059436d5df58b85ea2ce4279f66bd805c8af478395496b7010c9c64cd55914680305a5521512b6079d7b40fba55bd 0x36957d4090054b277a8dd59f12a5ea60e06704e5084a012427b084af31009a800a1990c908299c4a51aa3eaa929c0bdbae88b808f5c50f22b36abe212be76d56d538088ab0c5b550df90a4aa95608aeb83d062a2f05f2c8806b611112a20e3160e2a4fae9e63b0078190ad524b48bb4229dd5d557d56057254ba552153253156 0xe42a4aad7a8bdb685cfe556167028c1b1163a366543a0400e5178a8a4a7ea3d82b4a1d5d480e6eb2481d21f212cef58fe11757354d570e51789f85450c45a0be458a88a8c2454a5c1ec1e8514c4b184ffee1135ea42f50b49f97b2949f94b45d7d246ce0eb2351c3716b7d8275d5cb5183cd655b558054e95ab578a54a7d14b5 0xb4ee3010098d0490752d008d1f6cd50d55694917717d27530b3c971eda5a15695ae0e9a988ab92aa4a697354045008d1f6cd55a5245d9234127538a18a0d2c5eefa28a5be6396af3b0eafb2b05cfe80c76a9ed2127da4144305180f885c04b5bbf4532ef9104315d6b4922944a48182a54261e0ce0d61f42f05d15f259fd018e 0x334f941a501d55a5717d86549d482fa28a5be639717bafe81c4802964b1f16755a55d3549061a988aa92866ae2942a1d132e9ab854e537d54f5143d5286a9c6dea92562d21aa0a071bfda11885dd8341811910a6644b98081b0a6fa896f7c013830283541259811a3d02c1c67068a223254460fa05211ebf27cfc50718b28864) (l 0xd5c158a0e1d3510a9cf90e11477229546007ee1642b050b31dd3e50694cff68c4c189af0c540374d5642b0020b94f941a5131dcd514e864e114b3e0334a7284589ade84bf94c7b48547ae12b1095655e6045dab0aa31e884c28c3b18368168d7ee417f6967b80beea2d763a0a05f71380e5a6c4bd84e73a944bb998f74b608e4 0x5b15538e93806c24ca591d358e8cb3810131e822b122cc63fc0206fa94c080c023a957e4f9fa26a395694917d68230f2066970c8445f3717d2752f908aae2b80d05ed5067eb5aac95283822665f944d58852804098073383587d0bc343af0327806250896b791622bb2da52e55ed03ee956316f82ca0f725452d8457d15f3145 0xe381b0a6fa8a6287a6c57099a04abea52bdc370d0a23e809880c254131660509872f498049b0b81045afcd61602a54a60142d942af7d768f791ac25502098d362b84cc262fa94af70dc08098e89ab6404f5e19fe09c6b2cfe3e1d4abf27cfe814847a00a2f6da176c55f457cc72d5a56194917070e9aab8aa72942a112ed4745 0xb19f1af8909a9322c8bb00074b5110f2cd3e562b1b5d1c7f99af0cff8f892a8c4a10e9a810131d225101fdaf498049b0c23500d0ff03b4b925785b3e15f02127c4e004b0120c8118656294c1c8142d942af7d768f791ac25502098e0ae637003c50e810350357c240485b1354f70867fd431ffc14798246cd56bfa1946c38be0 0xb54120004954bb5448d454154f537d450f70de5ac2ed941efd65c3a76a11be6396e33c26815916086ec2d1e43e35f1213526459176000e96a221ff516427cac5636ba8598efaf16bf8f9a9ba6a050d8504fe61c6ac1f36a54cff4098a8b85128eaf5a88fa835b0e06d0430081300c7c88e82b813103840c26f1ac8131ea21168 0x13605d1214a5daa246a29ea6fab78a287ec6d32acceddaab81310382c0399a2a642a290c474d4c65b1b20891a8170df52a144c9998f143dab580c433eb4017e447426ae3e3f5956a5a00256a94c3a1f501c1384955d352706105a2242e1bea9d2be8998fbcc50f44c380142e1291a8b50e35048131bb55700e125574d56a1705 0xc4cb8c548635c7ae8fe55b156f507864aa82ae92808210015bd4504645cd4cef99d4cc9175f8050056258f99411f0c363486050214b306104e04510cf04792a8aeab9e1a050108a2a1aa8f33c008f9536be0d2a3a1b51a17b8a078c8b3009c06a982a50a6ca99fe322d9c08ddf554955353816134cb56945a4a8ba24295d35d4 0x5bd41e338a39192ab57994ac1a12fd425139210a301602cc3fd56d53d10a05851a9d87cea8c4b601600845868bc10a96a86ca39a56a67f846e33b68aecaf286094400e8822b40aaa1714b1a2102324114b6440f7829090f5c562e40944d432d0a89c10e66d12f15c660310d937b80415453794e555615e754b5450f7bd5e456c) (l 0x528be73fa031d82dff58055a2f41db5a3d19428885a96aa29a06abb2a60af3aa12a7929b5212a5203859044c522f8a5dab4ea0114d0255d55a55529166218d45493822d11aab6cea42fd9e1a210ba04d383a03044d4507c0134644144cf8162d2f46245896aad833fc0202119570d50855802721336598ec0605259e83fd56d5 0xfe2dea000664ef29e57853c5248a51a9082d54be570829a8eea4a89e94c20aa980006046a12aad7aa5ca011de50836257a36a27ab78a61775e150a8e0012e5e8082aa98780c2222fd1452ad46a3dc5694ea5143cb659110800cd8202008098eaf3b38a3919cac1a12fd5d5347dc5f7617e848134c2557b153a58bdd3257a55f4 0x752bd8a60224879050f0e06ea88c5402003310e645624598c7f8040ea5298c0247952227a3c89704006611aa090c0d70822ae4bf19b0461405a8f8bdc3a9450f34d462d1050c82c01a687f3aa3116db5482706aad84614042bce8e2840135e191cf551356159d7e4f9fd02908fa011a3edf2bd8a9d2922ef42b1eae2f878afb2 0x73040511864dcbfd6985547a72065122081dc5355c4db9205fa905c0a0eaaab6bc56f71c6742d51e54e94917561018d410ce353a9450f10b188ba299eac1a12fd5d531d4d1f8501d1b4398abb280077943a0158a4611117e2b04d9813d89c210ba172d205cf079a36ae33fd28ef59b1238b99b4ea27ae2ba08408e0f70082b2a 0x8695970e29a0aabc28004b9444d915ff7a9ad36bf3ca13862881c01030e9a850c848049c805e28fff720913ba6b7f900bc2f973c354a88b83db027687fb08a887d6b0f41d04df898f9e112df256a9b8a40b814022e028501488f2b76a887a9ce80eaae67c56487ab2aada98ca041ec57615c67137632516c6b9f6afb11944494 0x2b01a801bd8a9728c1e91040ee2920328081864dcb8bc6150a08b8f488207714d57183c060269048f2b6404f5e19fe7aaafa94af42d53a5245c20d895ee33bbcbf824a8892f9c148170b67bc9b9197ebca8004b94ca6c6d8a8e686294828938207f6c224ebf4551e8a209c7024447d72c4f5441205479510f4c0e115ff4c14b 0x4d582c1cfa8e0357a55815625018e277cc4218885a89db16c3257da95bffa06b1155f98951ae7e0bec4892994d8db151cfe27e29854990ca4e60102616eafb04eb93230a8ca4650d6006c6510992d48f188274c25f9074822d1f5221d51e52cd1c75b0b204e78cff30c003d4a27aa208f29682fd44e5b734c00941557655e140 0x3c6a0d0d08e05baa32b1aa90648bacca37ab04e308f62396af39e6100334a71915c4c9c458ae12b25f530231d530529966000891020263948a306c61dfb89c0774b90d08992559956f4a1530351920404c71a0b32a30ad1579cb752d9453455503012971b2b155b58bdc514aeaf6621b8cebeaab4a7229d6aaf28a1e5bec1bf6) (l 0x242010b752594d61f4e790a6a4788064956654cd54219a94acf0b3597147294ae8b5c0cf508d4d055f94043455e7809472e2f7719ddf5158632280100b8ff2e22315025c02111a0c455b5133d66546558271ec55e70804913813296ea71d0d2522c08274bad02e0b4029713c8a803302111a0c455b5133fda3546900d0600101 0x2f599582af3ae095cf62904cab4295aa0e0e2010b755ab3002124cb1b0581dd55cad4ec928144e975a5c4f21900cc0423eae4aaa460506a824b302347a0585c60d144464d88c1e7ca89eb1a3e1126d87a3f24ee0c01ffe59aa65878a360134908cad6639639a66ab32b24a48b846c1579c4f3ba22982915d2d7a5f51b050704e 0x5dd554100a630206ac0776f9fad0b31f684d833b8249fe7d01b0480d61601589d2eb447d6e2230f225c320b4295ab4203a2a57152c952495403468809233d43c462244d4344d8a456b85cd4501a0aa4283408762924f5409ead0c0258a260d17fcd1a8b5503c5280bd2d6176873458d9ad7e3623a02692142cc774654d34cd55 0xab308c180a6025d5027ed4a26e944fb84f9a934b30f4078a39abcf11ae59c38cedb3f243613258e8c9627bc011e430c04d5bb58bddee33aa0dfa66a9dabd4af6a8d833d53254900c3244790795ad2a83665c7c7404d55c004790ddaad5edca815b74a8c2a48bf813298eb495f54081c8a75a895893b07fc50f4cd417d855e0a2 0xafca6429a3ef21bb577d57850cd3c0539d03138b08e2d70b792b178500097a9b3f19973b573d78538828276955bfa112de82e2981b83519298af402e1a565c396ea8aaf6629958a21a04082b6a75aabca0da8a1e132c5eebb29181cd230e500501bf3427fcad12c56052d5888be86f2aa0369e9a1ca37a89c8224300c4725d2a 0x5a65550b8a58d108119214a5b2207bc148487c5c8728ca975b343da752489c28a22a0d2d4598839638232b1aa922fb157944380d5e718f799874ed42d24200107b8ad29c8a75a8a1ea622c238b5c2de4ac5e140025ea653f663504325959e360a0104c72dd49653587d053bc0a478800cc0433c97059ab3810b5d15755ae0682 0x120feb92cd43c51b009c1caf22a32b598e648b846e33c04ad9b74aaf3bbea852b0491d55dd45a50002918a442082bbaaf0a4020888878ac5afc5618c47d51d5245e14166ada03a6857755189163b22c7283cc842e85cb48573c1e68e298ee363a3719c1f4782cd882e1bcaff05a5e6230f2124540970c80661718251010a55dd 0x428e4b1604d7d2a8fc2cc5b0052a02c6837d2c92cf0c82e6daa7c43e9602c515e9966a32132c3c51cd1f5760b01735078682a90a09004220ef5abb0079f98c9072a30ab5637ad9c0f1473183cb451b098a8880892e6a7caac01457a611a5ab1bd51e59cfc8c1e87289c8607258e4a9547e166540a59259e190503b43bd80c2eb))
(n (l 0x59c280e8da1cd55dd400123e6f2814118a80c04970c8066f408e23eafc246fd775458282cf8382c64c3a214a318eb52bdbe52300d3f454925c55f22d8341576584d1350d148a45966c0a0d71cd6b9a898110682966e6a2878abd2d60e6b5fa2c04d19554bd8a469a1ca29a580c5a1392e6a3004850a392c5804c5802725cd460 0xc1ebfaa127ccf5bcc02915ed4ba53c524ea5329082e14c157084978a6a3bfd080255a15355761577558a98a69850af5ab06a4bac50a7d027552d4e24517bc0a895505da9183090289b40a172eea9509648b28a133fcfa0283d1d29fae480d61942c089a8ac5ab1117d2236d0bbaad5894478313bfc8e0481dd55cb8ce8fa96eb 0x3b801e2874081a81abe120242d89aa7b8433fea18ff1b0127062d238384aa3ffee8f30b91f02801043d5225408e5922ecb2abca0e7d9c58155f580c6a7ec850f85c7ecf023187403d481f00d464d9984f556950b3d80556073aac2af62b08a219dcaaea806a381942229702ab05b1280c70c9c4a3b050da105b01f63502c0b92 0x4dc37711772916171305100a0992ff092256fd510f090093900bcfb90489dd35bfc805e6786b95117d613c0e8079ad10000be2a8feee2fc42e060a2c05111152e94bb514c1007849156d4db38ec8902d2382f8aa3fa1ea48b8c7bccc3a7144e26bc083dc7c15225a20288c5a0c22f8a4e000194b01021092c0f029e51152e945 0x6e590ac21357bd54f508ff95442048c62701fe54523e942a2a5d2f4a980519a3d54fddc20004c9572fef4c3a9ad36bf3ca6b1451781ed8e5ae5f906c7984a28ac293a0121e1d0c2495aa6e171133594a20702902a2708992ae5a90884358a61282014848785ca20143940a88c84520123845cb18a9c243dac52cd1c75e951051 0x22881402601c0085eae705e020abb8c4aae0330a0a859e89ac7c5b54d657cabcf51c12a0dec33f689472c91766941cf829582df056215894063bccae12a80147e18be732ef651132182bf15f10dd428ed202a7ee650d952f54be50e00520957955f05128c7a52d2cc639240fe936fea62a0dfe418d5bb17455d546b4b617a514 0xfe24c81e2d808cfc05ad4e598142212c838d51533fd0053a0d901333bdf25f885c0c14580a222aa5f297ea29848720d53f5424fcf496c57003c50e810350357fea18fe2d14a7721fda9f5098ec626e3e744a58aaa36094019c1e0e380a6c02bbaaa3fa4cbd9ab0b383504300c23183deb58f959a26aa166544545f25ad1c6bd9 0xfd9364ecc821159d05700e1775821bb0b47905a8ac20617f8932078856f04826a3515775d808cfc7c2cc0a2c838ddc5e0b1b5d51533fcf4194a5e17c55f55241aea65a77155e72709c284808a98a0815c0142fd5e450184829845178140897ea4130926c729576563541052d2a408844b602eea601a01ffef217acc00448185) (l 0xc833fd365ff51a8b432048c62701f9c4120103c8a0811c0a43295f670c244809546afcc603176537531e98648cbbec4c88ba9949734650d61065333bd80514d1556e1c029328251357ad6b308c917545453424262d3541905d28c444d442cca55e957c55f5615535d585533d4cb4af3a84af8aeb4a20b500745c0b4300a60280 0x9232efb13222ea6525cd19435929a91ed07b906a1751015208489b23baa1199dedc3cf89327d4d7e50002b20910a6852b9aa0a535a08724293c5e6e4c04418889a9b4a72a8043805074cd617ca5fa8140836257bf8ae1fa60ae0aa21fff21496148e6afd8055d9577531d608168f2059a4ca8e3aecac6a821452a35166092212 0x60c2a8d480c435894ec53cd5665595450f148e5f156256a314b625018ec1705a905b654055a814c208980c052fd40a0247d80017756014d4514c651dd4af2d1b96dcbffaa865b918c4e03c058ac8534220001968f39551550a136a14d4655f95805000f57652680bb2fd414be14b62f77ffa869de85358a691555d94dd4c7a61 0x1031202eeaa76aeda8d0ef3aa32aec034304ab92fa04996c4794beda54f11350309c9e8ab414ce3c1c083dc7d54c6304a0409c00098f24c2745a82b40d0ff03b4b925785b3e15f02127c10d960020a96bd4917311336a3968da839e91a8a40b85b3de4dc8cbfd8dba5138398875231874051481f021464d99850956e50b3fb35 0x87aa484647eac30b5c1452545a98fb426c19dd2a3f05a7c1f4052f32d942a97923ca8b2946e1bab484cb02a4954cd28e5b36a6b09174cc5245d2f8e95a35c84c0a7cc04c681c667f9b0aaf3e35967e622629039eb72fe51e507924a94255ed03ee28ba36bb1ee5b5bedd28e6015c97fb7e1453580155ed03ee956316f82ca0fa 0x93e6b2800278c426094539be8001323ca130a370df202fea2ad795a651928504d7182520d07691e515d19297f5001e3abc9649528a2d3e606cb6106a5e48f2a2ca51b86e8a2b41e6b16c3e400163abc0a7cc38ccff08cd85579cba55f955a42629bc783960328faabfaa9528b48f2ae884c4ad01c266b31800726c13123cb31 0x4124449f2bfca24ac84570197eea8cf4a112a90ab22ac81e2504888c7aa90f03a839e018368fa536861f2d551e205a35e6a2a78b218a833f8afea8a7f295ec72b6cb032b2eac9a85ea0e2d3492bf65157952c51aca001884c12fd00026479453d857464a5fd40078eaf25951456fd2a2d3e19d149c600173505e5453b92cfe21 0x941537959b564103c198e80ac312a0204404488cdd583d145ea02804155350a0952964010ca088f0484862a2c33b8459156e559a565943253655975143d3f543d5a7583d4020fac12a3a00400036d5c2a2a804834394ff522527ca343b8caa4abd4a09821599566141e5008bc18c5150e28d79752622194740e0485486320901) (l 0xa3071ad4038159e56754cff08dc673310300a52483a024a65941cf8415a056cce2567d59957a15d650806e2c0cacbab36acc2b7ea8b28a4a902d60a05f8282b2067959a514552c1b2a0701860cb582b19d56654cc40c197500824585c614a67559c56cd96579548350959351253a6a100d9566159558355da5f00503209902ae 0xb3807044ccbf2885300b56b0fa17876287e52d85e22f508096bf645454d94af4214687ebd1a1e2a5c2a4c60ecec78355105eb91a3e0b6c5f765959c5665454786df45951755395f558215e856556115003e0004828c6d0a8e0675748480048044e41c1600d0665c62c2900992a900036b8d0351605601e1c8a022b453897e320 0x71d424024a3853128386001475190d905140169d4e756954e656915a057bd4e9510f45b4ca66af3c090008c0901014c4a0ea2b860014650180120da656794e5568d59f57b9422742b4aaa5a867a2d52024165002300455399f54dd53652cc82ca652085518c36915a256754a45a400865a9d0a2aa8d6b5e340a77a9a8a39054f 0x5b55152adee566d45175615f950082b0013910f1d8a42a8c80a08c3c8198e51e55510723d40c124505d124b2270040443b162330b8ce2c20f5b8ca2010560027221ea429329784a32028230f2066af790675283fe101a1539154d57c146383560e567d450f348aaf0d4e2aac273c30b0bab4ea3efb40ae2ff45b46ad32b50a89 0x83288e4637e5490f04cea569d55e7709420342a722b00aa6abe0b370720c05a90ab3012b9565abc26a042b38a8e2aa8af72b36b0ba8a2e010080aa9b65561462020f2752a9aa343baaa8ea861b23bcc2d85df0ea9a4e216ac2ead3ac5ef21640f8346411184cd4580e854b018a62874080419c8a752a9aa39005501972204284 0xa8a5a2533d45a4cb0bf58885f2c68b20ab052838671228bc1a56854e7560154d57c17b648e2bdea28b8ab712ff4d24afcd3101618585d5a556915a058bdc6e50082b1303aca53062a419f57e95c31d8a4280c028230f2066c8206899a9180e82c152d9f556155441c8f50304914174492c89c010110ec588cc2e338b083d552c 0x331760157e6e15fe4418045254740aa9b7520c3462ca6c260ad728a187b128a3289ca40530d054a143c020e7805148f68079cc603022096014e75695442752b4ea41b8ce1d15857e5592499818298d728a344bbf230c55da53070c8a001b1b98a39804015a4029017dc6367d5fa5681580539d5a55109d4ad3a8a1e7229d0aa6 0x54914f2569563a57f932020b4e140436ca00cc0339e0a76ab6ea6988caaf3866b17bb68a0cfb9cadcae082cfd5353a969d4eafb6aafb2a46addaa52a696292b00f1d0008789412dd2d3c9b6002f1580115a148228ad928d804d5b5641500b276ae082cfceb56d55b45175402db2bc2a100e75a753abed8aaa0a902b70a932830) (l 0x5c6dd2c8008cc0161472e317fed41e4b5a00466c691342600b0a3971a8fe1107878af10a715403b95b856dd55e5389fde0d17e3201814cff491432782bc8aaf384057948b4b722ed62232c008f014e5a085dac8030c7419df02ac675566479853553314eb54914d7506d1aca2406053b55b751195b650a1c439b1a4176b410c5 0x93c161753c5555585955e772142011696e521a3c7804307400455151b55208c2c00a2fb884703483105da8ac3095f21ba5a7cb7d0ac718006e0c8084e15a353c14f15579cd751209aa88ca76ab6ea6629d6adb2c2eaaaac2cb17bc1ca2b1dc530e6c00873aa48b1808f40f207fc7629ca0300a08c248198308380f01a0b0161 0xd02b14159d02da2982b4c8c28ac7714c39b0021cea0509af53963011e81e40ffc1a8461e4248970334b03f00c0a013801088900440e4858047b823c01b97e0bea79501782254a3301819ee31a36a8baa30ac9a28028022262a2b3dd50565a934533360a0099aa00c135e020ac240981118c00780d058690158e1615c6dd28bfe 0x67ce2196e54f153d155757e952756fd457180c70066019cd2d2d5a753abedd2b76b820b3f6f5492e92cb0a000cd4046c730f00816d4db3a88a1238a1c8243c59428a3cdc638ce99024dd1ca6d0c3e090f153c140624cadf2bd07794fe49804807056f9fa2bc208ca229813056d94f5018d912542aa07937aa41aa8a2b5c2e25 0x686b82da15771204e67445d6ac85046d28508a6014bcc3c51c040e1beae8aef1655103cfb35afc7636ea75ae6c4c14631cc0014491f3c952850182ffb86a92989b048c01e832a9e0564504bb005625fd4848047d51b56c8677c08ab1284682192b2011b58f9486496b114a0e19e0a69894b17bb70a1c6c0578955bc53b95e75 0x1400f6712a9e4ade29dca031c386945ff090093ec0143655e0500031e6c3ad49af5495ae0aeb003f0183f851803b06e9321948a41a51d46725614f054755e4504f45c34aa416bfd4cfe1b2b51605180387e8faa36a8e2b646f15d9579d4cef0890c4715281b2ae18903c162f784961b5600caa04012ecfe0ae729047d51b5649 0xa89829682180b200c31d027f9b8ab2a89050c65558d4f6124c4348d0b3016820904907ba8caab1ab20188084f54f556c95b95579c19f33bd3a512d5b3514b0076043c1cad32c44aac2b50b11a9e4ad82b74afda9a2a782a50ae02a5cad7a9a58051c545d17036944e4484fd56871282da0d02824d55305f0d1956a1944940da0 0x56c9466559147223002acaa52ae0aa5ea696092188faa3c46d3a5b2c7d9466e1283680000436d4dc512032aa52a49780a9a80c6588da0088f2c14aacac66010c902a3eb172a24f60e8248e03f1c631257d2434794c05218d20c41eeba16a1aa34a6828ee310109ea9eaad92801f0c3f0e2abce0da36d4dc5120ad2c0ab09ac36) (l 0xa01008e47d58069ea9e4db11f5980360137115c37f0eb41f0a00bd4f26d831078dda8d804cf75a712903fbc04254a902c1ead3ac46a883d40068bf143201215acc22188508080337aa0180cbb2b1072232300f01a0b0d202c2b8dc056d15bb53310300a5248125354a0e7bd4add28403c152a56ce24517fdb156bd4f656cd4f4 0x9a58851950036e3041078bf1d00cc06067b9f4a021e951c9232a113ae0c688784db6f568c362a7ca8d0a4956d61f504a44b08ab52b12aa903e152b570d53156d55235009a586446045934280a0044d506220e270b59b54a460917010562230780d0586901615c6e0ab6aa7bab68ade2bfaa411180956952a5709530534b08c3c 0x3dc11ebf30624060dac550012ce326d82bcd0728c281e99a83026bf823e44b55245473c4e03448957e290be18460171d402398000457791a5e30912cc04dd7c3a30e3a920e999ecada2b86eb3aa48ae33a46a0988142234a94446424ad52c4ca6778400cab8ae2fb7ca79a9eea7cab58affaa58ae22a64ad92b6aadb2b6eb13a 0x339523520cb9533564353e84325059ca5070e9a495f9eaa6989ead9ac54b092b54b1329ecada2bd8a9957162f74fd68a4e8548ac4894a619ebc3310782f863b14a53f1fae21a8f309b746057f8aef6b94760041712d5ef0057d857b852e1256a962654b540a066abab8cf8f069571d63011e81e40ff9244b80307e2580302802 0x4013c336d5d58c940218df5a8b36805180078680798208c95225fb12613755217c33f8f424c2a47186722cd1c70482ca00760dd26432914848a3a8ce4aea9eaa9128c4fb55204d7bd4b260fe290af2aa21e96aa46b092b54b132921e7b2b68a9970dd5c58254c34915c676c8e3a99de34aacea3946d244acb20e537952d51606 0x124548d424024a382da299c9d36861f4a02ff8b0f441ef2a80018e1256a962653d952d58255c355d5a01e6031b45243d5c5719dae53e8e779b0016c1a1225c789caf860608342c2c015c2c1c99805353e8e5f6002ea6b951600fcc8a3f87b2b68a9957152358495aa58995245d8ddb5243c6d5a2929b2c873f0cfe244a076d95 0x93a58916a0f053102da0d02514009ee53008da64335049b4dd5c374b5544517feb3000271964399bea013c05180078fb00813753d95c7568079b68a91280c70dc02f92457195ef4412900a099446fa9b40281e28e0203107828a62a53d9557568079b68ae1bf6629696a80c4d55c7517ffc348fd81d812010024600caa0976a4 0xc5f30c4300c4d5581451508c4f5579ea35cc58b8a1f6c809a5fd458994b56980b185590d1e3b04d5783788cca810edd3b8452a1f24e500d9a0d07754dc326ab028a2af62a8aa27a8e8369350ba1dc6e2f89ab1ca34c5ff14d4327e2b42a032b26752866eba805cf500b5ca7d1cef36002d83463c00c6419cbb500be4894340b6) (l 0xbb90e455b94026e045d51c50c00e01a55991fef21431008b2ac0bcd200d66e08439a058595006b3ac2aa167fa8930019c35289aa8e3bcaaf42c16b062a30a5aad601086aabd4a13f4981807039ca037865e947c551c53455e32cc134262adc1214031008d2ac0b01ac44885574545151950882428767560847b2042e6a015dd5 0x32e868f67554b55ad612511828ba6677a8b0093771865ac51c8a453501081815cea82c226a882c04a2628068d2a2cab02c06a4d6840e5559d6025145fd4488a71bc8fb930a7a14b55581402dc6198b23aa34b2fa96669ae8abbaa28a8e39f2aceab749cf9a21000de5559d4fa56755f6474a77ade669aeeae1b806708621ac88 0x8c5450105fa04af87715117078972ba0b502740aa38c8128cca1b547360943238cfde14a33aafe234533fc33bcb4fdc53e0e2d5029d3f566177860819197471a91eb99a0118cba8c1e360135914039afc5ce2a308936af02a988ac5b56b4035488234566125aac10322ce9d0500de8c116cf41702abd6ac828cbecc2ef0c1032 0x5f0ee280599436a8c81cd6a76194d414064d4263e2946e378b5b04a38cc272d459592c007713880e3eca636d2e5164e087cd0551a5e85035e45197e812be05ad9a4cf2864a893a0a2c8c53ba06972b5aa62eddc5198021fa5719d5155414d4276ba2183425f8b1f0180789729a0858d9da4503e025808f7047ad7f09d4287c52 0xe2a1aa5313c2aba2958b6add14b416f5da53c2aa622b16d5ad00d52208d540a76081900379915189a8010e84da754054a03268a39995d459804611c575178a440a3119dd1a5523c6409083c33804888385085978c7dba8a020c56003f803d91171287a051436a8e68f2b8cf4b24b3c5ac32264a382c272d6d3a8d1d510da8409 0x52c518c221184a153d52f0d0a810e887b75b040c80f14a32e9965d40d9671c46a479e81c547310d333cd59b504d8655a1413001730c88c34059719db051ca66af12a78abaa7155f02f428cf4008f4a87855067719d4d4847808b6805cd401f66142c4c10322e0acba65548300ace99f50eb5355ed508c28a2181d416d85de999 0xed2c6a47c15bf814e1304c8055a1413001730c88c34059447d3d578d53456895875421017ee835314b5093d578d53456895875198c3aa5aa561e3554a7aaa72031167ed0aa9433fd4f4dd693ab040c8abfaf87815f6510fb694f41108c250a9eab42a043816eaa2b040c8cca190abbc46b53a86a561285a910093774d0000f88 0xa28e671349869255c78d665865e01cdce0829229eaa01013670bdf9549560b55a9403348e4fe5e900962ccd000c2025c96362250a06ad11a9a7ea53f8fc030130035225d501c6855a25077d3d578d5345689678018d4c0d4bd127553154f4c1032306abfbe0a21a6679a9466a18a54fd7442f44a15a0548053bbe041bd7a3e09) (l 0x5552d319dd9b509a30d1953200940b58862d2442b2cfcb175bd5f7541bcc454a5612528d22814800a0aa55430d47e3eca893c9bc91a5050b7aae4a81beb8cb608791676a31561d853488c28249235ad0ad6bc2c2cb8116d53e5230b716b50142e0a2cdd50106f2a8abaaf2a02022e49552a6a150856d9003f36b552154cb1b03 0xa50a5e2b409083c338441ddc24ca91879d2a4f0280a74c019fc59f948f0ccb0a7a22310824447c7951cedd4437b8ce999e2a3605304d2a55c16135638bba8a60154a547304288c31d41ea796e15328977d40443f19c40619b48c346256a550d433897a0088264efaa404ad4141a28051aa64027c9423bfc5aca0038b5c15ca7b 0x4692158460d82ba7704267b98a86a82878145a785a599c413ec03d8059a9442d1cfbaaa7e033b36b9ae03716864c7da4519dc332c29e8015ea31561dd5d4cd23a0198962a1ca11bf01160aed1c543d5b64006c955af7f15fd5a5002ad5424a53169e056c169ad68519011026004a9d258a88aa96a317490142307780e2230f02 0xae75529e868150430f8c1e99b6cac9ca611b16a111189158a845aba8c55877d4644a959d1643acf2b8a97c7755a55460646d065aa53e2ecf228bc67dec5e46960032c2986a551dd541959e4517a58d8809419830bb56b022d0d56d9001b2560d5af568499460565fa6713c0ad82b3a85a9ad22f87814053a60291e962b98ba98 0x1609a22f0a33b918a492daf040c0f02d508cc4a5281800c66b1c3e44bd4f9402fc0b38b5f02485adb28294a0a2ac4f1b445e1581519dc364d8a84582bba957e89b67e619c92b237d946c026ad7ae6ba317a54b54829629489bac05d98200b72eaaab4d6aa70af72c1c52141d7d209eab4cbad60c15a5f30092b09e2cfc800a52 0x2a0ab28af0a993b7400f26803c66955a9e158d07714e59da107df055295ae5528cd1bd5178a164d4d03daac127d49ea754b3216ce0126ee9a005b1a340a2ac111368d557f69966803c64d7b8294669e5625fb78a2305e006002e69985d5a7500d9255d14d03d8ab9e08181e052f8d960b2d4d4a52b013260222a97a958529414 0xaaf8d0ab30ac9af2a834f0b113c98050116d00c1a803e9b214d43203cec12795ed93920bfc5b98063957716de599e8d468bfa6d2af7000d41f7c0bd05038deab29faa0f2662946680993cbd37e1ad67eacf2a2dac10fccc045216a93aa852558b82521a1daf55895fd548c48b1bac30a2305e400145d73c38681b3018608aa59 0xb12fd94519dc8e533fdfe57a5511f078cd23493c4a716c16ad489cc0a81b2aaea28cc00825ee58f1292a892689a6282aaa2a96a31f7066832162548e5c447e35533d094f4c465e71fac32ad4a806f4ac46aa005e38cedf2b84e7eaccc04d7659e545e55723ffda1564d428d8340c87a0047a543e2a83394efdb006395776e149) (l 0x400f198516f60d002a519457b94cff04c46a9166d41a294190b12a21f1aa99ebd30a36df288c1791fac32ae33bd80d0025c963625468501a08d24a12be2aa5ab60b3c28add455e85004c01c8314a01a08e2cc281807806ad10192543e2b396a5a8a06bd54a334d10bd13656b952014eef8106f010e350f817a0a05afc1e294f2 0x2b3310f56084532558c76a818b8bd280717a841f092b84f05aa66a19018611863a8655923174b65e6516ee5f8e14183f0142306e15435806d17855fd5b36c0335abd095f48ab921acfca1855dd40368a96af8aa84ad82cf05e90b04c1a4a2b4a518b5201e51985068281be534e07752d5f155095b056554d2515a0690b20c57 0xf3aba03488c2a6ca61bf01169329b46d9000c356bdc250283601366b359e06533fd17533d5b0580f52b74ae12967ede2a32b312897f03a9b0f4ed82c07a95ba545d5ba558046140264ab01ba5f4c2271418c90fcd5103e317119a4e202236504dc268bb84b232423ca3447dc674d157a587558151794fab5723ffc11414edf82 0x770a997dc7cc1400df6c012052aa404a33b809f140b585da13069a2c6cd36516fe0789324eb9a0d1e88b6169ac0a4b9896aa3d4b20ab74ade2b7aa8bab1ea09c04a68f99fee12a23e9b28cc9cafc4615365079f71d6505033bbcea67a9a16c272bf118579d45bd8c3490e3440fb3a8065918286b00da28fe0f005797e518ab0 0x40ac53254d558158ed62e006bd2c5eb232423ca31a1ccff447c28db8ce5f1e756bd5180b83220b54a7c5d9e45178cfb4b101601ddb10738e2361b46d9f9da8989536503867a8a0030bf1200fc79d5ea557124e9184d03610e2a846900674ebb516c0502fc2cbcea833062306e954304ac0368a3fa6ca0f021da7aa04fec93105 0x4ca0f3ee3aca0a006f32b7d905c98677171e7f5ccff02809a68abd2c3ab75a031c042ccb082a62b58aa4b7a95ba545d41a0053654311781716170e580f52b74a0f117563d414178fb80d0041a2ee1a549c258b560155eb58c0a306c6aa60a9a2c3aa33b826c0a8060d2b0503fa1ebd239c0bca7d5ab91ffe08a43d429db040c7 0x813fb24c4fb8f982801bed8026aa404a9f7804a00980288b0cff6ced6223e8c1ba5e6b2ed0344d9691498ad62834525a14af52b74adea8a045d58f5347d345875581500c134055833339c21ebd22b04edbb041a1a2e9aab02afc0035e946876e95195e6b4d941a0cc8415315ac5525bd4add2a2ea0d0029b28b97402918007f2 0x155a6dd54257e160e2a4a0ebe9051d5b05d6b060b22f982ccd051967e40055145e2e75529e868150430f8c1ee2ab80ae13bd034e5308d95508924c742321c570c05e21838202c84636412f4abe43654caab15b01736ec86915252255a201400de266a805e7544159e4517a58d8888a89c79d70619aa67afdc7cc1420c08769ea))
(n (l 0x7c1b255149204916ad101a01433ff460d800c134e17a45609db76c8346114d0f00d7d51a1d3754d955257e154956dd56150b3cc1654652b13f2002a855170e2e75529e8681b3701460f28e388d86d1b67e76a20e03055140288a0bd2a8a0c0be268a0e7a72a09d183600304c52c22b64035f546874dd536529100bb468016e8f 0x826afe0472b2187d975048bc30f1acb3f67d171f032c10b172c82a31221560162051a1d73340f908c655240c52d5fa55515b955490304b70481fa1a9295e0716b501a61790ba3053b41574e4159fab40abf86c15ac4033c216391ac5618be84176a5513566d4cb401060012caa154500bd8a88a0bd2a8a0c0be268a0e7a72a2e 0x6aad8a398bc7094b3bb809ae495fc08cc365d41320aa02b11ab40b944520cb506a8bc3340999406a361042a23e5724fd47301ae1886a042e134415c2570d5b251c9619fe8de166ee42b3abb1c02ad128e9ecd03304d5e7177eda905892145dd87d4993f9a85db85d9b6e5b6adb10dbeb42a4420f8baf56485d5b4c0ba716ea39 0x8c93d562d25292a46c1785a6b4990c44eb04886295c89af3d088ab88a9bab8cec719b4e0a8a6d9ac48a9c2a23e05769885d2885e79f1570d51e562140308f3818904ab10b212b02b10a8d0f7969fba2cbb1867012b92a194e9403218894817960dd0bc700db564ab35b147d61155315fb55556d214867d50256dd5ba5077c02b 0x4135819f9793495c5f65b4d44ac2dd2b310aa8beeb494d15059154f145ef85ed85ebb7b51c26356b4426a8d8e0aff480745e19b5501467401782891953a562d40304cc672cc28462f4dfca4c5ec60241f52ca989580a6aa01b04accaca5a04520bf4035c9eaea8a1865a8395130562420f00910c50713b82f09ea80ab340a941 0x5b85447d6b59094b37214920982403b8e04c3bcb6aa35a549e562362049531408aca08105d2101eab2a03949401aa2fac062e8c02d5605021408501d4a1501d6234032a3e80558394045395006b072804b5920054b94002f48fcd5cf8828f4b4ebe10c1d917cee8924b922f8dc1c71b99016c5605a9869a1f61624d05918c562 0x416538c52d4f2815a1506567959d54cdd86352a452d31c8b948300738fcf3001e2b0a48bbb0b47906e3da32e55d89eb5481e18e45ca418039c7e7a96a8305fb98e42fcd0dfbdaa2fed3174b3cc04c40f1586d29d64d7b3e8b8f5a163855a26f96364b8a2fbc03a8dd5e4366a038c0eb804884037c71820ab3ac72a67f8e611e6 0x8e24115d0b05fd4672290a529e5025f391409280ef2f856b43ff904302c5f102020d15691180e6b7ffe465ec6299b4d024a95386ead2020b14abc6a82be6adb7adab20acf580ef3daaa529c48a2f291bb0075862991806ad1254e2ffdc6a6dbd9f45c7b66a038cdd2804884037c718bfb024a33799feaeac7cac17f519c95202) (l 0x3ec08aca8aefa828a337b66b1b28d0e998c1f199bf252f8a03dca57b4289e4c4d34d8060d973182e182695d4f43400b2819e092aa0861f30f538d55cb500ea6862c88be4e0b516c005d764a04da2d4acf2b72a0378c0f30064a04c2dc62d2a011ee567947308dd26d111f5b95e3509c603cc050021100ef321a96661b92b812 0xdb4504d412016492fea1322e533556c98855390c331d5f5aa185e1856039c02b80c32eaf5ad569775149310a043c31a2407033bbdaaf3283be309d59a8b94085ab54e02803ea101b662129a908f7b19ea087c61199756515bd505f60dbca8b2aa82641a8628b99bb14fcc01072206f556806a80819c2554500ff0d1b087e584 0x4900a31dee99a68a2ea56851e50ab13e45416a740c29d1e002c757885647cc2c13c60a2ea71bab9abb924e5308adeb2c2b78a018041268a60811f02ea7478d3b0cbc08d808b96e5f50a1aae55340ba9e1e4196d390a044c11d6ea5b282b186e343fd23f850d53358f1024ae62ec66955b16755031c04d9c2f90d5bb559d65550 0x440e7826fc036a1d7831b1c9de2a1f2c9c6708ae4b2dab7ea4980619408875305d6538e95d0514f4462196f544ba5914049c0d29c9e67ee3340c28cde2eaa9d034a747b2c952a828247cd5f63d08fd41c360ad95c967850cad8ab82cb2adea8061100b84b810091818505bd1244bfb6ea676c61f81df0246061405f816718761 0x2dadf073e6c2e0ac1488ba86318a607009595574504c8261adca0efa669baab428c730401e1705fb091098d0022564d7ec03483c02016538c12fcf33d912de42a9d964c2a4af958ae57c476baa56e9ce3e8a88fb4462786258075bff50d3c559a1b6b7d22b82d287d8c7a34b463b404ac131a1f2f924a8c472dea09904c308c2 0x2b4596949ad641c737afa833fe4c3eca03cce33d328da0bc0498729ba4a39f0832a2d2070e1bc5b355d567b5028a19b45bd57359715c0500c5e004c3745463d9061632317c049c0da9c9e014c0117532482619aab64010304d7b2c962c118b6dd918ca2ac260c5700172be81b558bc3640dac1de296e1c0182f8b7a8264130f7 0xca527e6f5523f638e568a0e67f0099942318c68ecf644b7812f4f0ac0212c150f54add39c243d725a50312862c88865041c755c9542f324bd224897f7056524564113c52e1c864e3abccb0b4b221880112d570d705949159045d165d570549872f925aae2a122a954e6dfa00c02033df807543af0636393c053d550c0a380afe 0x52ad4b6bd23f874cf2502f348bdc63992f7531412dbccbf1cfca0da8c6f04beb62ba2a996894b2840411866dea8274c2ce2a090084655504cb2a010d18f01d584bd9d55c95427f2a2c635a7856010960c38030b8a8041cf18ce423c3640ea9d1f0150c0338eb855eaa9aa5b28f1030ae95c95c159ed5ba5d4825202957a0737e) (l 0xf5916c251790200f07986db31be734b478c83584bdf1415a702422062145544aaac8ae4ad84ae1c06ba559a59d463f841f1176080d2dd88a0c380d336defe22e7cb8fd67ffc06ba55ca0b804dc0803c0c7b406b9431dc04dcc52f24f30c17ee8fffa0157f530a8a1edcaa247b57500a734286611884664de833602856808994f 0xc15bc2a442af9a81c3d94c85641f054d0be2d21487895455881d1179515f65048323ca4fccaa28b9a9b343c20f0cc4299cbeafd2c0eb04abc6d7a966d9abfaa411ca38e018a5eada40a6809d8645947f4f15768a045c25a549c4c7af069ad7f4a3a9a7b9915fc57c9472b22e65a6318acaa8c65127256b94321d01ae979495d 0x2e5c19dc0ae555d4e45520935efea86611d18a5c1c15690a90d45ca024512bcc2180192e040dcf844af145ce090a44c4351170192600065a3e505a6b8b9dc15b48e4a84c515557520935eb6aadcacf2ea45397d5ca510df2c9ecbfaa19846067aa4049140c2148b48a2a81c55d49af3512daba910cc847b2806aa90b45900fd4 0x4a123f25e0001c0841f79d43c020048442413ea4f5e82113e3b504832ac24f8ca712fe5e22e700048fa94eee1363ecb332a7c85e41234e77c6e5f340ca31f9e7021d3ec653cebe3d8ac9bbca327c1a7866c6508afd6f8a8c9b331efe07228bbd8b632ba4634396258a3e001f4577977445ef412ea0027e099416f44829b7ab36 0xfcf28a904fff3d96da7a42a654001e9a9314101062e77d9402a32b3ca1e01007ea063b8018198255fa544829e5c20a91f1e133048818d494af7cd4f65b69b1af5043eb6ab76ab5174027b3d94c85641f054d0be2d21487896207445e9457a966f7c14f65b695dad8adaa601bc53fff4e412ae0a8007d96ca5265c2628aacf2bf 0xe7aad00d50103482aea2aa2807f868d843e32ec177cb09a144f007d865b823501ee52bcd34c0a9cb6c80fb3f9dc557014659826519bc13a81648520944cff08c0e4508f545a535b704a8e4657908f28a38e51970a097fd41df040e02c74a0809c054b687b282081800006104627e48780fd5b43d942a7a400654931522cd5d9 0x1c77156735030ce28289c359712dead02a67c124c5398544384e45b2e629f0a082e0a68028e087d56338a0625c50628007e15a856a55fd57e95339654085ab54e92b9eac4a8a499a5021e18d120387e1451f19862e101434848d35056197e81a144f065f9fc2ecb504869fc558c537cd6dad407523df95d8924294420f020e44 0x6a5fa14028c366e4331192a2a9d71eab7caf9764544052c9333e6e433048021e314db15447da3402212d51586cdcaf81881cd0caea29935ec70285213f72b4a88ca3d5ecfe002964999f3721982401088fea6cd240d346e57c0c40e68657526bc53e8b62a107b6ab0966bbc76a59c70a99cc2a49719f7364d7e304ac16a09945) (l 0xd657528935ed02cb2a091b35040dc39e0a0016d4d0787809117785064543c020129e0607e86a4a578489394003d2a210c8001281e3ca048108640049ca0822e7529ec6012b165bd6a4d79e720280c70140a799a54396258007d95e05dd117bc16ac97a8009f828505bd120a601827970a2a47d1ca06386611b8ce6aae4e7ca85 0xf937cecc4e82457885445c126746056d4a3aa764564054c1100806c00813159595d4a24d7844af145ce09130005a05985511f54ae0bf10a029887096cfa41247aad9ab70eb4a848ecfe08bbc28322a04ec01e0b26a15076144c7f90159a540e235a50055c2b26f147e7640a997c06c5c16da326aaea155e0950005961314757a 0xf530e96b4a414a875e4913435ea2e20a9c119a60105173906625a4994560615679c0086c8e15a05f8a67c1dcc9314e61510e13916ca5c3b96c42a5158ccf01898d2acdcfce126c9ac12b06286c0000019354f1704cbf00c70a99b40b2ca99a86658eaf34d13c870bb258d48ff4cfca099a651083c6638a32e14362a2abe23d5a 0x63d52cdb35909466b801ff0dc478cb2e33fc59558a00723f51382e2974ad223e94b446854089c96a022063eeb432bf4adfbe8a7d2c6854089bf4a3300e2b6af1935e5a2a260202a015f1245bd6760f68f255b54de4b5aae2bc97e946647ea0715b50014fac9afb89f178c56f6dd5b359614b32cb8cf00a83bf30afe6a2582d66 0xab4abeaca2a8d5f8e6e5689054abdab98a71629a0548fa5565f57254b9768920c82e518dc0350c8a5a61240000c3cd98ab7285ca255fc58c1c907b551a3550a0ece6ea3b5dc89c1714a0174b5020786aa6c97b356a5ad63f500fe0aeb40f52336dfe28633a9342e4ab6af2466165bdaa0715b5965400554e0c504b26be8056dd 0xd12d2207e56531d124bce43500c021046e05228a402ce397ff84337d472b158dbe1626f532015aaf8ae6a9c58a66bed49f2bd548fa251d5fa1030540bca35c1473447c03302847c1935e9a177502c622fd7b5011428004a291cc0eb4b2826e24ecfc130a72d57450b0acac52a117fd42cf729573590948229ca3e25a159eab9a 0x55d1674405dca92aecad2a247e8d50b3c0b9ae2580820016f344ae4ab70149992be34a891f0b3e8e590ed00ce3069e059c72f816b2a2b17bfe0f3d235f010f81523c3daa81c56b32288492015f15c5d56766283e14de5711735729498f5c5600573564559694f7588e3036880961159d942209718215418296dfb905bc3221c 0x9604566955216790454d66359914e358e9c19f6ef833dd0ca92d64c5d150cf3062a5bfbbeba22afd173e52258800f944867795369285695d56015c2520bf1ce2a16aafcae7a8a62520f89980e0400d619d64bddb873e97f50b146ad1eabea9b1bd30e7293587c008f0aca2a3102fe19ce02f690b1f5dbe55dd392a6187107aad) (l 0x78d03087eab28cff07c67150380966950cb9aa771a0558926a185ed3571d7ba4feb02a810e1f1d259d551176d1550168ae2f8d5b80d13b695da79542328845ba1957265f884626183168657e95bf7f9402208b4a06257a966f7f959f4adfad441174e392a88780073d4062ba862f3ca04917441a323b8eda807e35794620049c 0xb10ee386941ce51a2625fd129819d59fd663819480064eaa82aaaca5a0f2fd6d5a82602ce355d56a71a1e577c0c19623bea5024c0ac2e75aaea62bce8aee2c0aace2a7e81ef0b3c685845f80950368c02e99c5aaaa11cc8bc2d55a7590ed04249754683b1300082af1c99e584926ab3c390efaac44fd03de00fce8aee2c0aa16 0xa051b0bcab9aae7ab359ace7ea80408911b6868161651ccb6a8878afb008bca9060550b3dd30f801924f32491d0c8018b340b4f17957355cf566b359dc759d8840fd581557659294987d980103e0d170582a5432182b02ba61d2579546872d162f75d5665508c22dd0cabeaae49afa6d5c5f4d0058c45faf8b4128cdb030eee8 0x492a88f02a859ecfaaaab3561f02a338b182c04ad1cd2a416033c017414062ba862f40a257248bba6bca9060550b3c821c5aa8a11ccc06356e340a665508c9af1785aa9169a7527121b3aa348cdc33257c395c0c7ba341a7b4a891f0b3e935b40347c887885b507e12040be0616cfaba61519c57c95031a36195e30580940c59 0x506ea30fabe8375f217a0ef85c264903fba22e3dec47c821f24db456dd5a4448fd28b03aec729a874691123f032cdab0bab72b572b05c34a0771a051a5eb01017f2eea3c468030e1a565882abb00a81803e4e290340a349c89245e7554fd01832c477d4a04981585ceb55d6745079e343b8b6aaaf2b3a202ee55d57b5695123f 0xb2c36185ff59ad66c5a49411576568756115e201261534ba6b0e28044094ac44718156368dcc10560d4823e0e5961b23a2f6aff2cd4b35ad22b432ba5a64af003196977e81d2e48652beca27181464aa65421a01c2887b106a81838f02d17795e15007c0a1a424d0a279d2a589c343e0b6ba8681a667f9450f90557c57d7a0e2 0x52e016eab20f5060af3826ed2dbab0da8692240b5248970c812aa3160d69a55c12b9e1678adf1d17d5080151fa5133d34302ac2282095421aab0a9bd414a0600a390d50412ac6c55c4f18c24b07ad06ac9b6054035606ac1cbb125d578997f0a2b8bf2ca8bc15866a8e5f20efa45434a0564055d0ea8fc7414060c43eba18df0 0x60197edd55f14304813946a30f540cfd08c6c0a816ec1ac1ab452859eec2dc40454330a28adec228687b0dbab4aac9f280014021ab052887522934d055b1436e99c5946038d0d804344c6ac0d534ccbfd8db00188a8ec2aac83d5a85a0d4f2897b04912e3a609806ed2dbaa895fd42e1243214d2c1aa16788689248872c5402d) (l 0x56d5ae1070ba91f8505847d314926e9b7aa01b60b7557c50c1204e5160569a50cb48891f02dd83583568a510c2cf6992bc6f55fa074b9200ca216f542adbf4032e0f54edf011582064caf1b02d3ec9a8d412502dc34016b9523c099e1f003d4bb4a8320f567e4b6ad708385d48fc282c0c7088062901945d4dea8d3707aa733b 0xbd89bacb282df01715a42a3f6a818045d00428d3b7f803364c9d5387d580575576620aa88b816b06c6f14bc5717f835e941150a0aea8adf2aab5eb3eabe40b75794d30f951a824b17b84601b8ceed2d10ad32578061fa074b92470a1a1403d86955a856f55924e02a085d856a162a218ad828a06569f85175205bba61f003769 0x2928405f942a3f4a8182412e3042a83d52dbc04505bc9238bec42822a1400f5a8d412515be5556bd67d557543e668bcdf205b8bc0336601508165865af8ab2c4bfb698a2b258e1603889091a55995686500989978a001d556994bd53b8d42810a350c067ca9c3eb2971e1036f8e62d201a7e4c9dc258aa3f2d2813ec08546805 0x2e2acdce1e506009abcf1d26d526bc3630aa042822a06ad26b79b8bf2ca8ade019a619179a97c816e2b0cd52488900c68b691c2c06c96954004c61002a3f4a09248a81c5f4a0e1d20018eaab4cae99dc6a16c04e5a81a3017b1b3b5dd30ea63575940b9a1c4df1b351a8e64922f282fe0b4c780a8fd2a06014cb90b5d679c9eb 0xe491c28687b0d2ab6eac9f280010c5500d42816a1a32a370ae12bacbf823c05440c2ad819707aa76fabc7e80600450194343d86f546a580c995e3605a7da63b0a97ab88df0fac0c36024e2a442aeca9e55d7a8d41256bd4167350bea935e08a81abb18659dc83425c02d73a527a8408f0151fa540c2f5a123500971510e502d5 0x55f12dea052af6a4d7b7aaaa2cecac32a26e0282701717e562e40f5138309fa0c7fb4121cacd09088ceaacc8f1091c40115d950706cfeb00afd740848e2486ec2e85e153f557c4b7a814a4d7ab0ac2aa26e0282701717e155077d5f534c5a28483e5113d530c907cacafabca716092886a900de2500818578d32558fd34c41d2 0xa49691aa6249b16750cc0202208c30ea331cc503940f532ff563c4ab829c5826a21ac40304f737715e3588db47041201848fc8095e75019f37cd29a105148452059d5c204fb0d83f202541451a9e4797d34a487a12112c313498e22828b6f0003aea6cfb8ca04aff81911288adc7e41b032c145ac974a302aeb2cb0ba17854fd 0x26357cf22ae8019608802a8d5b128b12491cc501011c855e762d4221d03311b6808009cfaa06acd49c1fdcdc5f1aae4c7ea2586967a5f08841df58d45a1b5b117d42421a889f41abcea7160ba886d100c53290615260ec90c1c80601005d782318648415657ec43caa198c80872540f504144304ddd57914230988baea0aa804) (l 0x195355044145049413505541310997e358c5d261d26012d012a611d45169555991ea90b41843511387794d9f7915a42e859157acb82d47794c268e865dd20019e90657a231922f2d2207e605d0821aa05e519844c1102cb015fad4e02ccc3294800825a5a860009510b351170070ef28258757994822c4aba2ce6a09935ec52a 0xb4682bdb16ac7282aab22bb8b1024c0e72cc0ab539b3e35bde11080ce01a502b2ea95ba738012c38ab378fc36f7d13190fea860c43eb0d8df01952e0001de504b0eaf3290458957459c96735f0e058b526bc6b58415780edafa4195c4924034e7390d677cca08f0d93126d00e78b89ce5009e6190813d2f8442e2f83ca8108c8 0x12c3d0b54a823d76504c9af6d01023001ebb9bc4af4ab1aac628061c51393e2fc4726aa826720625851411407650554145f488649bc2af4281ca3135140331031ee8a504c105a1aee207d945481db5f4832a35cd4ba6f8e8a9bbb791626420a915eb62d7c80ad9be01a3029ba5d0a88dcd9700d8d5210548af7715de50b766c3 0xea81034556ca6c018b44a3abf562bc6c0f528158185e1493dcc574c5a8e6d1a0af6c7a84412c92935f532c3ca0ef89c35d43341743a832b3f2886002822a01bd6a49a4816aaf06bd9c6524c10515d4d49c1f359423b9bc6bf97a948349154036a0a2e480c62945618c8a0d19586e5692016a0a2e48380c8ac62540e3359acfab 0x5443e700c2bc03146c584b4216f12bc0a01558a1a05546c386c180d39824212b1491566ac7a9578504f622c489af9655b40408c1d9717c360accf8c7ad4281452806aa1400c282ea09997e498ae9fa6e6033abc1afe02541d5345018ac62abc30b0ed18478949c0045a3c4574c728e6d1a0af6c7a84412c92b460338c6003e20 0xe6e29baae2f90cdd00e2984517826d42be4afca80caf2aa18b6231d4884a209019c32598bddae5ad162c5dc984226900a26b626114d64d5b12c92fe1ebbd8b525900846a3145442f42e4462f7ade473262131702314595e4537110800a1966d4234f2826a1500c487b8e62fc5194002740741581cec41f128031df5035401507 0x1ab22fec0a82aa032bf2a28b9787d52c6d428147e54c815aa19846e2ff581c8244203390c6314db515545f77e540657995283f2aac28aaa163c149416895bb160a3f0abaa8b1b03564c9c04509530c53d40c5bd94e40006196a750bfc73b126be82504cdd51554a2756546318ea44251149b2e292b8be0babe608acc0a2aaaf5 0x8ad52878040ef00a10401859141df8561968551b4608c522126bda0318afca8060b2d7cad127c946873cc027140314944d52fa6101ac5368c4a80ca55543778fca9808c81242b543308c10524884b2e2f82ea08a8d9f2341b361b2e663c0750514240d93254f0228200282d29ed41c255826d62b50af92d2ab57a040363cc028) (l 0x2fbd9aa6f28acae2fab2a2b29b3e242984517b5ab4b2826f9acc2a2b2af5ec6a824b50a804423914824b317b822a053dba192f707f6882000eb0d52b52ad6ad2ca09be6b50a80452033ec4c219e09a4e305a0314e400070b49755028d52818a1e063779690402970dc6d5a6ac6d38ded81eb4aa8480b95de0141691783903181 0xaf368940e401aa12a06540979430694da5205d940a3e6b50a8055cf600081320002639cbf60244f8a7200d56ad43c020018d00f3048a0e0921e76b54137cd58d50496a1500ae601a9446d78b3f14b86fd700d56ad4760041712d5e136c0a040a3019be6a031ad5a5958a5a854024114bc0c450a8a6c3917ee2fd1c4a06e28aca 0xc0057ed4023438255342eaa04f0f1a7675bc02a0f280434084d1436dd097b66aa1107c08f85c53c9d1e017e02910ad3e046c2114acbec62838a7976fd5342e29e4f0f00d42347b68aa11b7e0056bd54228f8442b72c880e045c1910b5ea910454e4227c209243c287001d93c80456745028e38041273a80409981a51b6615947 0x4d807d45275788407528b4552592482432297e1442113c1c02b2f8e402a0b86824832a01a90432847ad2a5164806a116d1592190afc03097bc0a318c1422167aa4f4509241128b1088050575a7c42270724164d41a508babe097cfd68f04 0 0 0 0))
z
z
z)
open T8 in private def allData : T8 := n ad0 z z z z z z z
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c0_ok : checkRange allData 42 0 (BR.at allData 0 0) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c1_ok : checkRange allData 64 42 (BR.at allData 10 843) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c2_ok : checkRange allData 64 106 (BR.at allData 21 808) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c3_ok : checkRange allData 64 170 (BR.at allData 22 641) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c4_ok : checkRange allData 64 234 (BR.at allData 23 526) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c5_ok : checkRange allData 64 298 (BR.at allData 24 486) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c6_ok : checkRange allData 54 362 (BR.at allData 25 364) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c7_ok : checkRange allData 14 416 (BR.at allData 38 824) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c8_ok : checkRange allData 28 430 (BR.at allData 53 150) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c9_ok : checkRange allData 25 458 (BR.at allData 67 642) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c10_ok : checkRange allData 14 483 (BR.at allData 80 305) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c11_ok : checkRange allData 17 497 (BR.at allData 94 777) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c12_ok : checkRange allData 18 514 (BR.at allData 109 381) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c13_ok : checkRange allData 37 532 (BR.at allData 124 7) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c14_ok : checkRange allData 38 569 (BR.at allData 138 353) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c15_ok : checkRange allData 14 607 (BR.at allData 151 456) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c16_ok : checkRange allData 13 621 (BR.at allData 165 926) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c17_ok : checkRange allData 1 634 (BR.at allData 176 925) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c18_ok : checkRange allData 6 635 (BR.at allData 182 909) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c19_ok : checkRange allData 20 641 (BR.at allData 197 236) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c20_ok : checkRange allData 14 661 (BR.at allData 210 1010) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c21_ok : checkRange allData 16 675 (BR.at allData 225 442) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c22_ok : checkRange allData 15 691 (BR.at allData 239 978) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c23_ok : checkRange allData 56 706 (BR.at allData 249 706) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c24_ok : checkRange allData 19 762 (BR.at allData 263 987) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c25_ok : checkRange allData 13 781 (BR.at allData 277 308) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c26_ok : checkRange allData 10 794 (BR.at allData 288 438) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c27_ok : checkRange allData 36 804 (BR.at allData 302 631) = true := by decide +kernel

private theorem core_false {g : Table} (hp : Packet g) (hm : NoMono5 g)
    (hm6 : NoMono6 g) (hj44 : NoJoined44 g) (hj53 : NoJoined53 g)
    (ha : Anchors g) : False := by
  have step := fun k ci wi bit h ok => checkRange_sound hp hm hm6 hj44 hj53 ha allData k ci (BR.at allData wi bit) h ok
  have h : ∀ j < 0, Holds (val g) (unpackClause (multiLits.get 9 j)) := fun _ hj => by omega
  have h := step 42 0 0 0 h c0_ok
  have h := step 64 42 10 843 h c1_ok
  have h := step 64 106 21 808 h c2_ok
  have h := step 64 170 22 641 h c3_ok
  have h := step 64 234 23 526 h c4_ok
  have h := step 64 298 24 486 h c5_ok
  have h := step 54 362 25 364 h c6_ok
  have h := step 14 416 38 824 h c7_ok
  have h := step 28 430 53 150 h c8_ok
  have h := step 25 458 67 642 h c9_ok
  have h := step 14 483 80 305 h c10_ok
  have h := step 17 497 94 777 h c11_ok
  have h := step 18 514 109 381 h c12_ok
  have h := step 37 532 124 7 h c13_ok
  have h := step 38 569 138 353 h c14_ok
  have h := step 14 607 151 456 h c15_ok
  have h := step 13 621 165 926 h c16_ok
  have h := step 1 634 176 925 h c17_ok
  have h := step 6 635 182 909 h c18_ok
  have h := step 20 641 197 236 h c19_ok
  have h := step 14 661 210 1010 h c20_ok
  have h := step 16 675 225 442 h c21_ok
  have h := step 15 691 239 978 h c22_ok
  have h := step 56 706 249 706 h c23_ok
  have h := step 19 762 263 987 h c24_ok
  have h := step 13 781 277 308 h c25_ok
  have h := step 10 794 288 438 h c26_ok
  have h := step 36 804 302 631 h c27_ok
  have hlast := h 839 (by omega)
  have hzero : multiLits.get 9 839 = 0 := by decide +kernel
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

end OMA.E107H1R1H3R1H2R1H3

open OMA.E107H1R1H3R1H2R1H3 in
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
  classical
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H1_R1_H3_R1_H2_R1.H3]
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

