import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H1_R1_H3_R1_H2_R1
import Mathlib.Data.Finset.Card
import Mathlib.Order.Fin.Basic

/-!
Bitset-based SubRup and mono5 proof certificate for Erdős Problem 107
step h1h3_r1h2_r1h4.
-/

namespace OMA.E107H1R1H3R1H2R1H4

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
  g 6 7 8 = false ∧ g 7 8 9 = false ∧ g 5 6 7 = true ∧ g 8 9 10 = true ∧ g 3 4 5 = false ∧ g 10 11 12 = true ∧ g 9 10 11 = false ∧ g 7 8 10 = true ∧ g 4 5 6 = true ∧ g 2 3 4 = true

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
(n (l 0x8ee51e93b59485baf6293c5b4a6befb353b584a63e6f796e9d8a4a4d9203569de63a76b16d9b8a0491a6c12359b41cd44938564715a77bd8ebcad41c548e9ebacd86549218e9bcd4ed652a3b956a865491a3b956845cd4926d98ac5b672298d9bac5b26e298e9bad 0xa7ef3793c594a15af37a1932464a4d520356def8f655ac239def0d5a7be1932488f255ac09bcde004966c39bcde004a6f28e9acd0d5a6f18e9dbca3e6b793b564a82448d53a58475b6f22a3b9478048d7be3cb569a7eeb7a6e98ad824c494569bde63e7b354b597a 0xd5a77e6db8ac63efb356fde8a9b662f18fbcde46495212836475ba6e358e9cad63e77398ebdaca3e6f7a1b9246048d67c01239b04e6f366e98cd066f37859bcde4a559200123598ee55ea9fdbce63e737a065123048d6fd18562497ada7401235b52da5ea8f9cde 0xa7faf366e98bd63a6eb001235e00566f01569bc048efbc1235be8f2d5a16d9b8c5726e294b59785ba72343569bd048d7796ebdac9bb62b26ed9bc00737bc13cdefabef3780125ef4f1ad2a5ed9bc8f566f0123bde00e6f34239bde04e77be6f9bde41c8c50159bde 0x166f3bc059bcd4ed65e94b687a00f37bc01259f048d6798fdeac4ad59292835478ae55a96fdeac5316de8015bef00d5a6c13569b535a5f10713240d5af7905132404ef7bc12359d9725a2d3b694a63ef73856bdef004a7be6e9acd86e55a09bcdef4f1a52a2b9568 0x48d6f23cb58a0d5a6fa19624867f7af25e69bd004a6f40159bd05677be8f9bce04a77bdafbdce52da5e069bdef048e7bc56cdef0ef37be2b356908ef37801235f048e7781569be055a7793d694a9bae2b401569b63a72f401bcde04e6f783568bd52d61e92b397a 0xd66f352b36480d677bd2b364a15a6f365f9bde4ede5298fcdae0d737be6e9bcd4ed65e059bdef0166f7868acde0d5a6fc1235ce531a5e80569de004efbd8fdebc0d66f7a1962474ace5e25e98bd02737bc069bcd0048e256ebcad15a6fbe5fe9bd63e6f359fbecd 0x8d5a6e5fe9cd97fa6f16e9c8a535a1f035bcde8f255a12b394600677be6fd9ce67ef379192348008e6f26f9cde08e737a1b92480048e781bcdef00496fa0b91250a6f3798fcead4f5e1323e59bd97f9a6c569cde531adea0b1235048da6d6fcead0d5a37a053124) (l 0x5b66eb118362786cc9a412469c048d5ba6eb9cd004e6f26ec9bd0491a2419cdef0066f365e96bd97662b22d956b5bb36296fcdae026f7bd6e9d8c0e737bc0125bc5726da08acdef97a6f353c9b5646960901569ef4b159290735140d5af340129be0049675182647 0x4ef37812489b45cd8926fe9cd975a6f0169bde048e6f001bdef048d77c019bde4eda12869cdef8f6562e3d98ac4f26d1c0129bf4e9591e0951231a6f378259bde46499221952364ada5283569cd4ad65223cb56a015a6f00123be048d6f65ec9bd00566f9081523 0x4b7bc015def15a6f3c15cdef0a737bd183524004e7be5e968d00567bd3d5c484f571e068cdef00496fc0bcdef00af3793d6b4a5bf7a681569bd004a77812469d97faf340569be97b5a6e1953484f16de14d9b7a97ae73415bcde53a6e3412459b5b66de8039bde 0x4b0ede001259c08e6f34012bef15a6f380135ef97b1a6c1239be97b1a765cb69a53165e99ebcad055af780139de004e6ac359cde0da6b3412356b864c9a016cdef4ace5212b394a8f6d5a415bdef0566f3459cdef8f2562d3b587a4f5a1323d96bc975a2f002bdef 0xef37a6eb8cd01af37917562404d5a741356de8f255a435bdef066f7be5d968b0d5a3342569bd00ef7bc0135694f1592823cdef9771a6c012cef08ef7bc39bdef5b62eb20b912397a62b53b5968095a6fd2d5c7882e55a28e9bcd4f66d282569de464951c1569bf 0x5bf3629091247814448d8fbdac4b5a1313d564c975a2b039bcef0d5a2f10835120048dae0951280048d740123bf048d73d3d5b78872d5a54c6b8a86d49181235ab4a519e21b52498ed51a54d697a0491a780139be5316e294c598a864c9e03568ab0491e25071524 0x8d5af4026def0a6f7bc029def8f6d6292b69488f7166e3dc5694eda5e23dc56882448da3e956d86e48d4019cde4b26d58029cde82e44a13c8a574b2291c23569e0566fbc2bcdef09673792c594a8b0d5a52b584a048f37801256b41c94523dc69a8acd224356cde 0x53565f25e968b04d5af63eb56d8fad670124589870c9a56e9cad04e73bd0735244f16d201356bc0da6f7a061235004d5ba196237004e6f43569cf004f7bd2b684a08d77be3d956c048d5a65e98bc9765af0569bdf97ee778125def8b255ae6fc9de97662f25d67ab) (l 0x15a7be2b53694f26d213d594a08d5bbe2cb569048d5bc01236e4ad65e0369cde4b5592a3c578b63e6eb58f9ead4b1a52a0b3125048e6f40123690048d70256bde0048fbe3ed9bc86cc8d41568bd82448e13c5b478ed52253c59784b519f00159de8f2d1e16ebc8d 0x979a2f63c948b97da7796ebc8a5bef7399fbdce095b7bc01356d096f7bc0129df00a6f3436bdef0db37bd1923478f715ac25cdef095a6f0239bcf97f2f7a1b93565326de93c9b8a82e455a9fecde97e5afa3e9bcd0048e7e5f98be004967a0b915897ef3786bcdef 0x4a4d1e13c5a48972da28135bef97ada363cb68a004ef3d9fbead8fad674359bef0d5a2f96d9b7c5ba6a343569ce04d5a716d9b780daf37816bcde9b6e6b001356b4acd520169bcd5baf630156def5356e2a3f59de97f277a5fd9ce97b5a7005bdef63e76f25fe69d 0x46494dc0126ef86c8d5a6febcd048dbbe3c659b4b16de012569c0d5b3bc12569b4f1e5292d784c81d848c0123568b0d1a40123bc8fae7363cb47a82d448e3c569b8acd5a80123de86c8d6401269b535ade96dbc9a8f95a756fbdac8f5522e8ebacd016f378156bce 0x8b64e2e6ed9ac97daf796fce8a46c952006bdef9bee7796d9a8c095a2f23d95ab08e6f7d2d3c784f571a53b6948004973e09512683048d42359bc97e737a2b93564e9a11e1952384f6291d2a38474a8d91d3c9b578fa55b13c8a47872c8d66fbcde4f26d29193548 0x4f2691801369b0d5a6ac3468ab5b671ea1932450da2f7a3cb69a4f1ade21932470495e259fdeac008e6f40125de0566f3d1b58244b119e801239d8ee55a41569df0566f3a6ed8bc015a6f65f9bce004973a2e578d015af365f6cde63e72b82356bc82484d53b5648 0x4b0e5e21b356963ef2b41269de4f16da12d694a048db7a3d578b8f5a6f00356de08e6fbe3e568d8b4d5ae093128008e778123bcd464d8a25fc9be8f966f23c579b5befab0159cde461588e5fb9ce8f2d1a63d94688ed522a39547853565e96d8a7c0d66f7c139bef 0x4e6fe0cb12986e48da0b93564f26da09acdef468a118019bef8fa62b61b92684f1611c568bde04d5a7812369e825848c069cde00566fc2356bf16f37bebfecde095a7bc02356b04af3793d564a09af37a5e69bc46c9920039cde04e73792b594a41cd8492c5978) (l 0x8d5a53b784a1a6f3bd3b794800e77bc269acd67af6b18f9bae81884d4256bcd09af7bd6e9dac08d5a763db5684b1ad28256bce8b14da56f9dae8ad52253d6c788b14e6d2d5b7808da6f13d5b4801737be0c31259771a2812cdef4f22d1c0129ce4a9611c23569f 0x87255ae0c92359759ef22b947a066f3bd2b46785bef6ba5fd6be0491af52c9b4a8f6d5b20761244b4e5e001569d00d5a765f98de97f6f380125df4b566ae5fb9cd976da312956388fa5af66f9ade01b37bc68adefa7f2f782569cf63e76ba9fdace9765e2e2d956c 0x535a5e23db59c5befa2834789b9badf34135689004f3bc03569c04e6f3a1935780da6f360b123604d66f65e679b979af361b62359b2de24356bcf049167435789b005a6ad0923474a4d51c1359bc5355aac6789bc9b662ad4956780d5af381256cf87189641256bc 0x4b565e12c3b8a004d66c236bef8f6d5aa2b3469008da6d4e6b8d9bb22b40135de8f1522c123cef8f1526c569cef5366e301568be00573bd6fbecd4f16e2a4d57ac5befab66eb7ad0491af8156bef8ed5e265eb69c539b2365eb69a5396e365ebacd86549e14d9b7c 0x460951d5d9c688b2ce2a3c947a5bab1f54c9b8a4f22d5d6e8bad00d5a7802369e535722a2cb35682c8d5a0b2135095a6f801256e1a6b37a0932564b5652a3f569b015a6fe1b52694b5ad281236be8f95e2d2d564c055a3780136de4ad65ea2d37890495b780123ce 0x4f625302356de08d5a722c659b8708d665d96ab5ba31e829bcef04a6f34259bcd8f655ec68bdef095a2f42569cd8b5967119364808d66f42568cd04af7be5fb69c095af3d8fbcae8b6d5b0012bde830d5a402cdef576f1a15dbc695be7a2a3e9569a3e6b381239bf 0x4ace118356bdf8f55a6e3d56bc5bef2ba3d549b46964912d3b8a04d5a7e6f98de8fe6f7803569f05af7be3d9568048da74169acd460d49e3d578c97e633a5fd9bc825849401256d97e5af009bcef976da726e98bc01a6f796ebc7d0962f7a2e956d63e7ab0029bde 0x8f65a316e9bcd00491663cb57886cc914013bcd00d66f26d97ac864d5a0359cef0d66f38139bcf04d66fa1cb37882d84d61b669a04d5afa5b67894184c9509254704966f2396578004d5b012356c0d5e2756fbcde049a73c156bcf877166e5d97ab4ad59212b784a) (l 0x8f951ad09132781944d24d58ab9ba5e2c1246ab9baeb361b534682c55a60b51364f5e5280156be531a62a1cb2468fad1b63954680056f363b549a00566ac0235bf81944912d497c0d5a3396c9b7a004ef781245be92d5e254d698a864c958356bef4244de0035689 0x97a5e2467acde872c9a52d9b4a049a26c12356d5766de23d659b0048db65d67ac464d89e3ec9bd0d66f3e0931268fad5a52d8a4763e6f3a3fb9ce8f96f363e569b8f562ac0239ab4f2691c056bde0d1a7780569ab9395f34056bef15a6afa9fbacd93963356fbcad 0x5baadf60b9138468e09a3e958b15a337a1b924a0166fbe1cb568095afbe2cb3698b95e325f9bcd8ad8de002356f004d5be2cb5685766e2a3e659d86d8964578bde0d62f792b354a8f9966d2b367882cd5a412569e4b1e5281236bc4f6252a5fc69b8f15a2e1b5236 0x8f71a28239cef4648d1a1dc2698f711a4239bce86c92254d6b8a831448e3f5cde87148da1c339b8bb0e6d1b29355ba71f56f9bde97e62ae2cb35919f37be0b21294a8e11a3e5469008e6fe2b958a86e48e13c8b565726da91a5624008e7be3e98cd8fa62ae3e956b 0x4ed59e82369de00495a62e568d8f255ed3d5b4a82584d65e69cd19e2f3c26cdef08d5b3e6fcbde0d1af34259def0d22f356e9d7c4208c5229635809a6f3402356d8bb55b00126df9bf6f380129cd095a37a2d93ab8b662b16e9b8c4b6695a2db38a0da2f343579bd 0x8fe55a63db69c4b1a12a1db5694f565ed4d687b8fa51b56fdebc8f65ab14d6b7c00492251a57245395af60915688f662f23b97894ace1ea09612704966f65fc9bd5b671ec0569df15e2f365fd9be00496f4056def8b55e2c58bdef82544da0921254ad61e93c684a 0x5bef2296d9c8b576722d3c597b0055a701269ab872495a1dc25987149a4019cef57671e20c123904922ac12459f00d5af51b57240d62f340139df4ace51d2d397b01677be3f569d4f566ad3c9b78864c8d4139bdf15a2f341245df4f669596fabde97eeb7812569f 0x4f1662a3cb48a461589d6e9bad008d6f80235bc8f65628356abe5b26de00359be19e26f94d5a8c004ef381245bc0d5a26c12459e8fad66a3eb68d4b5a1f14c5978824cd5a6d97ab872cd660b13560d1e27529564704da7783579bc9759e6e5d67899b6de2435689d) (l 0x4af7e3d947c86cde241246bc5be7ab43469bc92d9e265fc6be86548dd4d5b8c42455e23e54894f5666e3ec46b8f9522d8fbeac8714e6e5eb6bd539aa365fb6ae872d62a5fb69e4f165214c568a52d59e81569ab048de6c0156bc055e26e1b556997edb3a5eb6cd 0x8f6da692c394a099e26c0356bc19e73798fbead055a2f01269ce8f152253d5c4a9ba5e313c597a049a6f80136ef0495bbc15689d97b5e34069acd0495a762d356c8b0d5ad4d8b7c015af3e3e568b8fd67380239be8ed5a693c9a568b6d5aa3d956a0d1a2763d967c 0x832c5660cb1250049af92c5b7a464991c2356be008d5b91b26358e559e21b23698bad5b401256f82d84961932580d9e6f21c325604da6ac1259ce00d5bbe0b635900495b20631258b0d66e3e69bd8ffa7362b367a86cc95a0b32568fb15b66eb9ad46559223eb56b 0x872c8e62cb58a4b6715a0b912682e48da6f9ace97a5a302359ef86e55aa5e9acd00d67bd3c9b468fd62ac6acdef87255a012469f091e27c013589539aeb62e98ad8ba4e2d2c3b565ba2f353c584a97a63354c687a008d67a2964780055a793b567853a2eb63f569e 0x46495e16ead7c0049b782356df5bb35e93c784a8b6da6835789f82c84da2b63595beb7393c8a465766e30367bde0d9e27c3678bd4f5726c256cef9bade254d5c698f715a8035cde9719a6e1dc568870c9161c2459008d66c34589b091e27a3cb4588b2cda13d9c56 0x15a2b362b93684eda1ea3d947863e7af40359de09a6f78129cef09a73793b894a46498d402369c0049a713b685a095a270679def8708d5a2c63598f195e0269def095a73a1d2359468991c2569df0049a760921488f6522c0145898648d58349bcd82588d51b3548 0x4204c92091248468e49d8f9ebc5be7ab21b93468f951b51a3627048e77e3e98bd04a6f7a5d97ac8f251a25f98bd8f251e25f69bd166f37c09bcdf08da7362d536997f5a6c0569cd97b5a763d54ab4f5592e2c936b4ada5ea2c578b04967792b59384f62d323d58ac 0x97e5af63d579b055a334159bdf0d1a734123def01177be6fd8ce15af3be1d524953976314e6b8c53a763012369f4b229194d59ac8f6d1b25db68a4f569225fb6de4f56e2a1b92568fee778369def0048f3401236f8ed95e21b93780055a7e1b95784b4ede24d5789) (l 0x83048d8019bce8f95af4019bcf0d1af3e0c1569872566e3ed69a04db7bc1259cd424588c1256bd8ff673a3f98de8f656f21d32698fb55b0023bdf8f6d5ac0359bd4b4e6ac19bcdf0055b7e5d968c53566ad2b467a5ba36b14d69ab8f551b13b584797a5af25f96de 0xd1e2723ec59b9ba5ef54c597b0d1e27a2934689b25e2e09315682cc55a1b357886d8d661b63789759e2c13789b8658de25c679b04d5bbe5c678904d5b38359abd86491a10523140055b791756234e559225e67bd8f25a2d3c594b4b0e5ed3d6c5b830c49a3f9cde 0x86e49156e9b7d41d588c1568ab04d1a266ec79d055b3be6b978996e5e2415689b04916fe3cb46a4f15a294e9a8d15ab3783469ab8ed51aa5b968a5b631ea3db4789ba5ead6c9a788f2d66836789b4b5a5e81245ab0d62afa6e98ab53559f11836240d1a2f54b598a 0x8f952765fe6bd535ae315fde9b93962ad3c599b97f9a694e9c8d87149254d9b8a464d09c134abe5366eb01346be055a33813469e5b669f18e9acd0116f7a1b534946158d0015bde872d5e15dbc7a006f3bc123bce9b6deb23db46a8f551a62935788a4d5a2293478 0x4d5b7c367acd8ed9e265d69ac4ade5292d894c0048f3c039bce5b671e26e98ac4b0e55a3eb56c872ca2a0b14584b0e62a3d568b08d677a3f59be00e6fbe3fe9bd8fb55b62b346a8b8d5b52b598a8ffa6f22d956a86c91a42356ab4f1691a5ec6bd86cc9193d5978 0xda6ac01236c8f9af361c326b4244c962e37898b0de262b369a57671ea3db4890048ef60b3126004f37a1c356b9bb1e261cb259464d9e00356be04ef37e1b34894b5e52a3cb56b019e26c12389b8fd66f25ec68b005737a1cb268049a6f13c587a0e2f37a1c529b 0x82e48e12c8a568ba62ae3f98bea3e6af92d684a4b161e801369e0049a7a3e968b8fd52260b212582d449a2e578b97ada6e2e659b82d88d62eb59d0055bbe2cb69a832d5a60b61238ad95e0016cde8718a6e2e35699bb1eb65e678c9bb26b41236ce00d6f785789ce 0x4f5a12a2cb56a82e44d62e956c832c4e61cb2584f571193c9b69864d1a13d9c570d62afd3d8a578ba6f353c5b7a82e44d92b394553559e93c5b4615a6afc346abf8e551602568be5326de00568be15a2afc1359ef0d1a27e2c956a4b22d5a3e96ad4f1611a5f9789) (l 0x8249160012cde8acd5e10915474188c5436789c9bade322c339b8f2d9e8056bce8ad4e261c235b9badeb0059cde87549a60c3245004d6f16dbc784f5ade13d5c6853571a22dc56887091a54d6c8a5726de29febde8244d613d5c4708da2ae3cb57a5be7b362c968a 0x95a27c236def8b5966c25689d08de6f51935474244d1e2d639b8748da66ed78c5baf6696fbe9a424991e2db3568bada6a5d679c976de302356cd0d5e2f61b23799b6de70126def8748d5a2ed59c8b6cd640239df8bb4e6e1d24690d62af53d9a570d9f7bd3c9b67 0x8b24d58069def8b70d666fc8de008d5b00126bc8b715ae6e97aca3e6f361d938b4f22d18256acd9b65e3029bcdf4f2ad1d1b2647008da743468cd8f651ee2d958b5ba76f002369f4608d1c01269f0d5e33609235646ca52209213646cd9222e65bc8b596f02359cd 0x162f37a6e97890166f3a5eb68c1a2f3785789be4b56dea2db3694ad60ea2d578c4eda5e823689b015a3793d8b4a8f996f25e67bc19e273a2ec59d0966f3a2c635b0049b3a2ec56d0095b7a6fe9ac8708dae2c968b8b24da067adef22f37be2c95688ee52262c5569 0x4ed61194d568c86588d53d7a4c53626b0358bce8a551e23e548d4b521f23e578d86588e25f98bc97da6f18fbdae9b71e2d2d6c7857671ae5d978c08da77e2d56bc9be62ba5ed78b8b54e6e5db69b4295c4a096578015af7e0c956b8b15a6e2e56bd8b94da62c536b 0x97eda753a5948539b6321db235976da694d6a8c4f569180235cd82d44a23f69de8f596722c369a8ed55a4169def0d1a6fd3d5b7a8f55a723f5bde055a7354d597b0da2af424789d055e2756fde7a04de2754d697b15a6af61b938a8fa5635183427162af796f9ebc 0x8fb51ad6e9bac004ef7e6ed79c0055af4156bcd8f5523001369f4b4ed5a3fb9cd8f255aa3c968a048e7363f98ab4f66d592d5b8a8764a2a1db28a86cc8e60b31595356de26f97de535aeb13b59464f56d194d69ac53566298f9ade97eda695d9b684f6691a3c546a 0x4695c8d2936478f95af21d529b049a6f41269cd87549ad3d587a0166f7e3f59bd87655ed3b5947055e3365ed8bc04922761d95ab428548c0159df5be77393d58ab0d1a77d2d398b46cd8a10734124ad1a2a095346876491a1d956b0066f7c158abd97f6778568abd))
(n (l 0x4f671a21c92458f711ad4b566a428e44a6db8ab8fb566e6ed8ab5355a2e1d329b8b4d66e3fd69a00db7be3d65bc005b7bc0356df4b16d292d597b8b4de312d387b4ace11e3d968b00e6f7c1238bd0d62b363d95690d5ab363fd9bc0e6f37e3f98bd8244d591b3627 0x4a1591e1c958b04de2721dc5784b56d2a0c61238fdb37a3fc9de4b4f158039bcf8ff26f61c32598f95e30059cef87248d81356cf870d5e20c31568718de21dc3788fa56f25e978c872491a5f96ce82e48d65e978b97a5eae3e546c4f66de13d9b484f56da0568def 0x5316de12d697c864d1e01356ab0d9e2f0367bcf0d62f3c369abd005a779071624059e6f21933785be75e96fbc9a4ace12a5f679c8f19e266ec8bd0e337bd3d9c8b004da712c387b46ce49e3f98bc8324d58156cde19e2f3a1c957b87255e20c9156004e73e1c9268 0x48da24123589015a26c035789008da24015689004da240129ab0049e2401268900496256dbc7c006f37c13469b04926ae3eb46c97ee6b96faecd8fad1a96e9acd97eda300568ab67efab23db59a57efab55ebc8a5befa312d567a4b5a1e8346abe4f269617cab89 0xd9e2743578bc0d5e27835789c0d5a27c35689e0d5a27034789f0d1af783469ef0d1a6f83469bd0d1a26c25789b095a2ac25689e095a26c24789b08da6ac23678908d5e24235689055e27015689f04d5e2412568904917bc1245de04916f412459c048e6ac123789 0x5355af14d56ac53159e94b698a52d5a294b56784ed66293a58464e559e12b398a4a559e12936784a4d5e12836574648de11923454608d1508124541d589107561441d584867abde19e6f34678bde19e2f346789ef19e277c6789de19e27346789bf19e26f4579bde 0x8658d62196278865896219534686549a219247886491621923688648d6209635882585620935688248d620914586bef3798e9dab5f22e256ebd7c5baf5e96ebc7a5baadf16e9d7a5ba71e96e8d7c5ba35e96e8c7d5ba2df56dbc7a5b6adf16d8b7c5b62de96c8b7a 0x8f651ae3d57898f551ae3c95788f251ae3c57898f151ae3c54698ee5a6a3b968a8ee59ea3b958a8ee55e23b948a8ee51aa3b94688ee51623b568a8e591e22b968a8ae4e2a2b57898acde262965788a58de22953788a54da22936788a4d1621b958a86e4a2a196578) (l 0x86d4e6a0b12394b4e5e8345bef82c44e60b6139539a6b68f9abda3a6af66ed7ac9ba5f366e97ad9b71e266d97bc9b65e2e5eb78997a62ae5e678d9799e2e5db78997662ae5d678c972de265c978b9719e2e3f57898f962ae3e57898f719ea3dc5788f6d5e23d98ab 0x8b6da323db47c4a4d51a5eb68a4248de0015bcf4f9666a3eb4690d1afbc05bcdf8fad27456bcdf15e6fbc679bde9bfa2ad4c6b780d1af3a1933468f952324d58ac04d26f813469d04d1a7012789b97ade2e6ba78996e9e255e9bad4f5691c1349ab5356dea1cb39a 0x4b2252a1955688b4d5a62e356c8ff26fa3ec56b00e73bd2d9b784b16da001289b051e26e3d947a4b16e293c6b8a8f967363e568c8b8d5ad4d6a7c8b4e6f23fb9ae8fad5a8023bef4f2699c356ade8bace693c9a574f5a11d2c9a560116fbc2359ab8a551a2396468 0x8fb1674023cef464d89509352700db378129bce9bade352d784a4b0ed201256be8fada691956274b4d9280136be86cc9e53c596b82548dc0235ce8f15a24126bef97ee3360b12698f559f14d78695ba6e28267acd0d5e3782578de9bf62b26fe8ac97b5af4068acd 0x4a2afa3e946b82e4d622b967a19e33781578be5be79e8568bef4f16da62cb67a8b95a753c69488b95a712c6b7808da6fa5f969e8ad966a2cb3788b996765e679d470ade22cb5788b9af35193557096f37a2c378b8b8daf52c587b0d6337a5f69be870ca6c369ade 0x55aac3459ef93d62ad4e59ad0166bbc059adf4fa6e2a4e98ab0566afc0258be004d6791a3824004e27802489e04d22794d8bac5ff36265fe7899be5e24259bef01167be2b946897a5ab62b93585baaf340238ab4b0e11d1823468ba55ad2a58464b0e1193c8a56 0x57e7b34568abe4f26d614c566863e76ac039abf824d1611a28368ba562d3d9c588fe55ad3c9b598b2cd620cb2394f671691c29588f6d228356abf0962afd2d9c584f6691d5d9c8a4f1691d2c3b478fa62b12c3a478fa6b352a386786e48e93cab56008d6ae1b935a 0x8770dad6e9b7a63e7b7a0c256983084ae2dc569095b37a3cb678972da6e1c236983084d62dc3699771a692d3c684f5b1221c524683144da1c5346535b1e92d5c688b70e6e0c2459a7f2b7a3cb468aff3378345bcf9771e263cb46b8f2d16d3dbc468f2de25192335) (l 0x4ff799c367bdf870966e2dc39a465591c3679bd008e735062314874966e2ed39a8f25a68367abd8b0da6e2c3578830c958125cef97ae3352c597a8ad4de62e5bcd9bade74012bcf04d66fe2ec36908d73bc236bce004d6fa3b648900973be2c56788f159e11a4837 0x82a45162b93788b656f22d935b8b59e2e2d635b82584de0924688b5922e1d239b4f56e693d699a8748d6c256bdf09af3be5db79c82d88e4258abd86c9e24012bcd8b6d5a02368bd8f6d1a02569ab0d9e2791a23454f2ad9d3d8b6786c91623db68c8f6d9f13c8a67 0x4f5b16a3b945a8f716299fbcae8b70de22dc59b83084da0c23569b71e6e0c62358b19a6a6db79b46498dd4e7a6b0962f363d946a0962b353c56479765e261d236b8bb66f10a23454f2ad5e2d96bc4eda15d8f9dbe5ba2df23c957a4f22d297fbdac9be62f53d6b5a 0x46cd91c2359ce08d5b382379bc09a6f38126cef04d6738026cdf8708e6c679bce8b996f53b574a08de26c269cef8bb26f62cb56b82c95a53d784a9bb1e36192378011af796fbc7a46498e10725138b996353d584c8b715aa0c21298f715ea2c9569832449a0c9236 0x8f19224236cef15e2f3869adef015a27d2d597a8b55a712b567a8b566f13d594c4a158de0921264f6ad322e96bd8b2562e2c938b08d62f22d968a8ba5ab63d957a4f629322d947a0d1ef792c9b6a82485153d9b4c8b24de22c935b46ce5222e95bd8724d6d1b3547 0x8ad4da13d5c9a97da37a0c61258b18e6c0126cd01a6af65f678d5ba762c58cdef831449a0c9125015a3362d536b8b64dac05689d015a2f52a78365ba722e2d578908da6f52d56ab46558dc2369cf4b5ade209512746c98e0268bde8b95e2405689e015a2f25cb68b 0x8f55aae3d547b53559ed1a34278f55eac02359d0d1aaf53d56499bb5eae3d54898fb55a4067abd53561f12a3657536adf25e97bd97a62b038abde9395ef65e67ad979a2f21b957a0562f7a5e978d4f5a5325e969d97b66f4359acd8f95ef63e658d4b561312c9b67 0x15ab7bd8d9bbc8ae55e23d957886cc9665f679b04d5afc1256bf9bee37a3fb56b00d5afe3f659b876cde21db69a86cda6a1db25986d88e63f6bde8ed9a6a1b92479b6de313b5647876d5e00156bf9bedf353d597a82e59e81269bf876c9a65fdbde53561ee3d96ab) (l 0x8754e6c569acd97b5ab00159cd976deb0045bcd055af7e5fd69d4f1ad192c567a4b0e5192d398a8fa55a23db68a4b1a5e93d9a5886cc9213d5b47005627d3d9b460491afe5fb69b876562a5d968a4f566293d59465b66e261b3346876d6725fb9aca7eeb3a1db246 0x48db7c1239cf048da7012359c832448c0123df048e73801239c86488d401237987655a14e6dac8f652ad4e69ac97f5a7a5ed7899be6f391a56239765ab068bcef9359e24346def8f651b21b527804926f53b568a87548e52b367a82548d93b698a82548e25ed6bc 0x8fe6f34136bcd460d91e3ed68a004da761d356904962f4135bcd0d1e3354d598b874d5ad9fbdae0095e252c397a87649ad5e9dbc4f55aae5fd6de81d448e5b969a8b651a10a59124f5a6ae3d568c5322dea1d937b0562f34169acf04de3341578bd87188d41236bd 0x4a4d96038bcef5baf2691936474b26d221d629b8fada700136bd8fb56721d32568b4de6e6ed78904de6f507361457a72292c357a4f5652e1d625b57a722c1359cd874c9ae1d925b8b4de2e2d36bc8f595a63d978b4f26da90912458b4d1662c356a8f726f12c3b7a 0x5be77790a56124b4e2ad0a35128f652b14d58ab0d637bd1a35244ad622a0932588764aad0a12454b2ad1d2b3956824c920356abd8ff66fa3ed56b8b4d1a41256ad8b4e2ae2b348a5fef73a6ed7bc8ed96294d568a5bef7792a3856824c5163db9bc019e2f40356ab 0x8db3792c36788fe5b793d9b490048e2e4b978987149ae1c926b82e59e20c52690d1a73e0c34694f571ac059bcf4f571e4136bde8ee59e21dc69a8719a6a0c135604da6f20c61358724d593c9b7a97a5f363e946c0d1a738159cef9beeb7a1dc56b576f1e15dbc6b 0x4f56daa5dc68b87155a41569cf0162f7e3f59cd4b0e62e3f569c015a73e0c967a9be62f23f5469049a27801589e00d627815689e0d1a27826789ea7b6f34169ade8f996f61c625b005b37d3d6c4a872496e3e95bd5ba72f61c32398fe6f3a1cb236048dafe1c323b 0x4f6711e3c978b8f711e14d5c788f155a53d9b588ae55e8129cde8724e2c1258bc8f251ee09324583244da3f946b4ad611a3e98bc0055b3e5ec78b97f1b3a5ec8bd055e2f01569ce8724dec1578ce04de27815789e5362de94e5c8d87249e21c937815e2f3d6f9cde) (l 0x25789c8b0d22424789c5b26e24016cef97da73a5e679c0e2f7be5dc78b52559621c369b5315a2e3c669a00d5b3e0c63598fd96723e69cd0d5e3392c597b8ff95a66f98cd8fb15a62c367a830d5a20c33698ff15a62c9578870d5a58f9cad 0 0 0 0 0 0 0) z z z)
z
z
z
z
z
z)

open T8 in
private def pktPacked : T8 := (n (l 0x68de5bcd68cd247a9def235856be9bce9cef349b69cd9befabde468a8bdeacde7acd78cd013423676bcd156939bd89cd89de68bc59bd68ad0135489b13594acd39bc56bd235b478bcdef356b25698acd69bdbcde569e59bc235756bc68ac9bde89bd1235239b569c23698bcd3568369b69bc9bcd569d359b2359356989bc569b 0x789b2467256735781245239d256b2389019b248a359a247c689c379b58bc9ade9bcf35bc03591239359d7abdabcf239c4abd356d1256235cbdef2356236813570123159babef1369139b8bce125956de69be78bc78bd59cd47ac359c125769de1234acef0569569f126747ad468b9cde124747cd478a68bdbcef78ad2568568b 0x59b69acabdf5cef59be015b01598abc69ab48ab456b378a345878ac9abe689d34594789679b56894569169c347824786bde29bc2379369a468c238b35796cef59ef5bef34682347156b234958ab8abd278a36783567abcd12376ade6abc012919bc356c39cd458a0137259b056b123601251356389b68ae59de469b59ab68ab 0x256c457c369c489c3bcd6bce178a148a234624680139578c78de9abf13466acd358b23bc0157269a89be356e1459245b39be239a459b129b5bce369d345dabce89af3589569a349d345b468d7abc78ab278b479b169b589b89ac235d238a48ac156858bd48bd347a6ace7ace246956bf59bf236b568c03699acd456d47af039b 0x128a579b78ae56df468959ad37ac9bdf79cd0467069c236a147a012668ce134879bd156c056cadef9aef23be69ce69ad12680235239e345c6bef269b236c123b679d678d457839ce67ac67adacdf489a478d689b4abc4568379a3789346b34692789245989ad67ab9abd39de13492689019c456a345a479a0259368a368b8bcf 0x9ab6def26de136748bc89ce35be235e012b5cde135c059c039c678c0149bcdf567c467c34673457345f349e359e125836bc79bc67bc38be48cd789d458d568d578d067803576bcf38bc23bd3bce79ad56ce56ef469d13479abc89ae689a678b589f589e467a4678457a39ab345e2458234c234a14670679078a389c8abe578b 0x9bc589c59ce237a056836bd378b0267357c2489356a56ad234812480234367936df6abd0145045905795def289a268a579c589d469a568a268b246b9adf69bf035b469c56cd067b8cde47bc478c7bcd389e1345257a346d2579069b357a8bdf26784bcd5bde269d126948ad135846ad67bd12bc489d256d29cd256a29de0239 0x458b679c369e139c6bdf) z z z z z z z)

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

private def initPktList : List Nat := [0x4567, 0x5789, 0x6789, 0x789a]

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
  bindOpt (addLit s (tri 2 3 4) true) fun s =>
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
(n (l 0x8c0dd6151757fafed49845 0x429640db81 0x3ac220d2 0x13385e70601c04853 0x11821f1b508a66869863 0x8c00815fa3852466c018b5 0x795fa383360bc07990 0x2300455268e8630d3) (l 0x8c066c078455266bc6923b 0x19b01f18022a93 0x18a8edb899f 0x46033603c22a3b 0xf08a34d6c8c616655541b873431755438f 0x46001e115491675b26906308200aa0dc5b8705e7a4f6b5a 0x3c228d318cb6402aa771e8c9008a5 0x78d30bc208d08a4) (l 0x8c05555f35a348b64318a4 0x8c066c07845 0xf03e0855f45d1a6e240baa870ea384dad1 0x78216b48e8d200702eaa1c39b3136e3d1a137 0x46001e07c10b5a474af8d20d300e05ca028c5506ccba89b 0x8403b4e142685c7c453c05151003a 0x69c8b95420d230b3a0403a 0x3c109a14c8131688d1) (l 0x1e1115f45d1a6e240bb4e550e1d472d1 0xf088d691d1a457801c0b94029ad39172a870ee3d1a098 0xf008684620d1 0x486c0428496c8d33421054938f54ea850e905 0x46001e111ad23a71a695c785b 0x64067 0x7808 0x9808) (l 0x980e 0xd00f 0x2b838 0x2c053 0x2d053 0x2d059 0x5e0b5 0x82103) (l 0xe61cb 0x4788a 0x638c2 0x2c83a 0x35858 0x35860 0x730a1 0x908a0) (l 0x978a0 0x4788c 0x638c4 0xb4966 0x17baf4 0x4c896 0x688ce 0xb9970) (l 0x36844 0x36862 0x740c5 0x740a3 0x988a2 0xa0922 0xcd141 0x4c08f))
(n (l 0x4d08f 0x680c7 0x690c7 0xba169 0x93125 0x52099 0x92119 0x750a5) (l 0x928a4 0x998a4 0x99924 0xd718d 0x10e9ae 0x6909b 0x199b2c 0x1f4be2) (l 0xc7135 0xd818f 0xc9990 0xda9b2 0xa3936 0xd0990 0xd29a0 0xc8137) (l 0xd9137 0xd9191 0xd0147 0xd2992 0xd29a2 0xda193 0xda193 0x111201) (l 0x112201 0x153285 0x154285 0x1119b4 0x113225 0x1552a9 0x1a3345 0x1fe3fb) (l 0x11ca24 0x160abc 0x11da26 0x16b2c1 0x16c2c1 0x16c2d7 0x1ba35d 0x1ba373) (l 0x6c0188b 0x25417803 0x28426803 0x2bc0193f 0xcc02897 0x2cca0805 0x26c0b841 0x5c60945) (l 0x1c4b835 0x1144d81d 0x3181d 0x6944d83f 0x241088d 0x244b835 0x2451853 0x245a941))
(n (l 0x4780f 0x3ccf8c7 0x3d068c7 0x3c63a91 0x3c63b2d 0x3d19969 0x3d5b969 0x3e04969) (l 0x3dc0a5b 0x3e28af7 0x3c1d899 0x3c2c8a5 0x6c4d843 0x3081b 0x4c813 0x1144d81f) (l 0x3181f 0x6944d841 0x1044dbe9 0x26c20937 0x34c20947 0xd285f 0x10985f 0x1144d821) (l 0x31821 0x36835 0x51c67835 0x69452859 0x6944d843 0x10c4db33 0x4dc4d843 0xd2861) (l 0xd2899 0x9b899 0xa38d1 0x6855f8d1 0x685ad8d1 0x3462cb2f 0xe355c973 0x6945285b) (l 0x2942da13 0xa5c5285b 0x2942db33 0x2942dbe9 0x114d289b 0x1144da13 0x1144da97 0x1144db33) (l 0x115f489b 0x1149b89b 0x11469947 0xd2863 0x109863 0x14b863 0x199863 0x18d1c993) (l 0xd286d 0x14b86d 0xe355f9a3 0x11d9a5 0x15f9a5 0x1ad9a5 0x2089a5 0x16aa13))
(n (l 0x1c4a97 0x21fa97 0x22cb33 0x64d6ca39 0xe34c9abd 0x8ed6c9a3 0x6d560b8d 0x780200d) (l 0x800300b 0xf826803 0x15c1f00b 0x14c0383e 0x1641f00d 0x847876 0x2420053 0x3c2c840) (l 0x204787c 0x2d0040c7 0x2d04f808 0xd04b061 0x508bc 0x310100a1 0x28467034 0x3405083a) (l 0x348210a1 0x6685a12f 0x110690a3 0x2309a119 0x4c46219e 0x528d2 0x294ba193 0x494da974) (l 0x99974 0x318cf133 0x4ccd00d0 0x495119e2 0x7b568a66 0xb5d3321d 0xb6533231 0x8e111990) (l 0x8e8d0201 0x8e8d0223 0xaf153990 0xaf168990 0xb49539fe 0xaf8d0285 0xaf8d02a7 0xaf8d02d1) (l 0xa9d072d4 0xb01689b2 0x8d153ad8 0xd60c8385 0x7f9b7385 0xd0dc3282 0xdb5c3282 0xd68d0385) (l 0xd0d07370 0xd0d49388 0xd71b69b2 0x8d1ba343 0xd0dc62b8 0xdb5c62b8 0x8e109992 0xa59aeb88))
(n (l 0x1185c5c2a 0x3c0e003 0x478aa 0x745608d 0x26c5803f 0x5c64089 0x746408d 0x7c5708d) (l 0x25c57033 0x478ae 0xe44c8ae 0x2942b8ae 0x3c638b2 0x2c817895 0x2c85084d 0x2c82089b) (l 0xbc60095 0x2846004d 0x34460013 0x6c6508b 0x284268ca 0x7c6508d 0x28c65051 0x2f8ca) (l 0x3caa169 0x3ccb169 0x65897877 0x4d4cb089 0x478b4 0x2d04c83b 0x2d052859 0x2d04d843) (l 0x308b4 0x358b4 0x3084b835 0x30851853 0x33051853 0x308cc 0x69450956 0x694b20a1) (l 0x6609887d 0x4dccc095 0x4c8c4 0x3105285b 0x16c528ce 0x318ce 0x68468966 0x6cc8c966) (l 0x59842933 0x5989b897 0x69451966 0x668c788f 0x668c8899 0x668d9919 0x66842933 0x18ccd193) (l 0x66846935 0x668da86d 0x6689b897 0x66867947 0x344ea20f 0x5cd1a9d4 0x28cea213 0x5cd1aa08))
(n (l 0x18d00a08 0x8b910919 0x961498d1 0x9615c973 0x28d4ba58 0x5cd462b9 0xb0546131 0xac952919) (l 0xac831a85 0x18d42ac8 0x1b553ac8 0x28d99af4 0x4c5aeaf4 0x28df4baa 0x69452968 0xd2974) (l 0x26c9b99e 0xd299e 0x1099e2 0x64cf1239 0x8ecf11a3 0x64d06239 0x109a32 0x14ba66) (l 0x64d332bd 0xb4d33201 0x9995f9a3 0xa409aac1 0x14bab6 0x64d81359 0xe1d81285 0x4d59635d) (l 0x199b52 0xd29a0 0x64d07239 0x109a34 0x64d492bd 0xa48daac1 0xa496ba23 0xb6549237) (l 0xa489bac1 0x14bab8 0xae16ba23 0x14bace 0xe2d972a7 0xe35972bb 0xe3d972d1 0x4dd9735d) (l 0xe0911b73 0xcc960b8d 0xfa221ac1 0x23000f4746946238f24a34c414086a455ca6a12468b58a338b 0x84aa9a118ce3c92807464b41492a7 0x46033603c59b5a 0x986e0d15c5a0e 0x8c066c078b3) (l 0x486c8bc 0x11704118d10adbe22af4 0x8c066c07b5b 0x4606b4af9419a0 0x1180048216b4894ba8825ac5c8d22a6 0x1181ad2bf 0x118007844164d6a1493702e2f4260d33da684abb52564d51c4ad1 0x1180cd80f))
(n (l 0x19b0768e868809006afc0db8d 0x5285b08646c10937 0x1180cda24 0x24698035e8285c4a93 0x8c0894049250061f17a1663a82844c19f348d6949034 0x23019b01234c1085a 0x46033602452821 0x46033602452924) (l 0x46033602452b5a3426905a222 0x46033602452b5a 0x460506dc16a20e 0x8c066c048a5 0x8c0895fdb8e1688ec590b06fa08069937 0x2302255ae1055cabe 0x230225012fed6b8a247464cc899f 0x2591a606dad9a1) (l 0x8c04d949845 0x8c089441ad98bcb2d6ba1200440ce5ab908a108190d2 0x113ad752688c10266 0x8c066c04b8e 0x8c0aa4699a471a40c6636902e2bd092d8 0x19b01229041b8f04234cd22d62060bdadad9 0x698033420257a35b 0x46033602422136) (l 0x118004aa910ae3c221375ac414691a5 0x118004aa971e4dd6b1051a6695090a2 0x8c066c04844 0x49a500a365a7c5d 0x908a69401a35 0x8c066c049a5 0x46001c291c79752ac1809bad91983ac21ad2 0x38f2ac34d6ca3234207100803) (l 0x8c066c04a34 0x23000e012291c784546a1a869ad84124dcc88b26ca2c0cf01b 0x19b01229041b8f3488d4ab147342319c681a 0x3360245208371e114d22352ac349c6803 0x19b01220dc7845348685078c671a06c81abf 0x2300090aa20d55b8f28e06c0110357c3accf8437123141023b 0x8c0291c79a45ac414cfbb8604599ac23a 0x1180cd809) (l 0x4600108e9c78211063acd22d6036290cfa35 0x4603368e95f021348aa4cc9a0 0x23019b474e3d5f021348aa4218d3 0x3100d009 0x38f0060d630a283421a86984d 0xd20c471eb656b008 0x188e3c04c614543acba8d2 0xd206c71eb5804c614751751523233e34c108a4) (l 0x44a8c8fd966 0x1c7a250131851422a45c8c8758d328c0842c41070cb4906a0f 0xd20c471eb656b461 0x6906200910ad6c10858822341aca3a 0x4aa90423adc5c591062581f003 0x3598b26446089b 0xaa469b8b8b220c0789a 0xe3d6cb5b4466442089b) (l 0xd20c471eb656b2325a60851c459 0x23801e34ccf1b58b1170d78c4 0x1a62944d32f01c2584a124 0x1a6d6c629a1 0x18a0840db2d 0x11c0d371e64969a23 0x11c38f469114c79e07c4ca007990 0x23871e6480138b334aa62c84511a6400f00f))
(n (l 0x5a6d6d992d02ea26c048028c08908d845 0x470e3cc92d3444cc99700971666801845 0xb4dadb325a05d40185b7d11800f8210fa8908d88d 0x71eb64f78088c023431a24 0x470e3d6c9ef136021c5845552b5a2c998 0x11c0d371e64969b2c 0xd36b63101d8580126691d45d 0x2381a6e3cc92d3) (l 0x1c79a45b231060c61 0x1a6e3c50a8488b1646205a3668e8fdc60 0x69b8f1d6b4a228c40b00251d03b0061f00b88370e669942d7 0x11c0d371e64a2c8c4 0xb48628093341611d1fe 0x8e069b8f325164048580d46584b844 0x47034dc79928b31800485a 0x8b2024cd09912a0780e329) (l 0x8e069b8f32516630009 0x184412e59ccc94e 0x8e1c79928c00205a84565c668d0096 0xe3cd22d95a51663000816a114cd897 0x16d54b8a418838462d4 0x1c79a414aa1230a3a4508b00185b16a30cccaa8042831072d4 0x38f8c2114d9ad7 0x1a6e3e30a3a45c114472a8) (l 0x1a6e3e30abe08a83954937 0xd371e69052b8d5a4a104f8c58c28ea2ea284588b8ba803 0xd371eb4862c614748a801021 0xe3d694614748a11522e004115129a0 0x4570cb5046a08 0x69b8f348295c6ad28c28e91422a45c008101a1 0x2381a6e3cc9459 0x1a6e3cd20a55b2b494b28413f1611d461) (l 0xd314ab4a22c5847518022809 0x69b8f3482956cad288b1623038708aa485a820 0x2381a6e3cc9045 0x1a6e3cd22d95a48ea3004400616c5a83518a26d1919b 0x699a414a3a5c6ad2475180108aa118668ce225 0x47034dc7992 0x69b8f3362951d2d25b216e30044 0xd344a8e822821) (l 0x1a6e3ccda258b0294baa3a 0x11c0d33368ec040c58c0e356a19f 0x1a6e3cc999b14a8ec044615a8e195499e 0x1a6e3cc999b14a8ee308b470caa44d8c5 0x38f476026308e7714b382d00201e6853facd 0x69a3b01200cea1a1 0xd371e64ccd8a54760256a0e770c7f5c509b 0x34dc78a52ea8ec04c611cee19c509a46a008079a1) (l 0x38f19e7540446152634d53a0f 0x8e0cd8a4476681c68b5 0x47034dc799b1488ecd0c61 0x69b8f3368945223a343180759a4 0x71efec82ad608810c9bc44 0xd371e4c82ba3a3431856b29341e3ad42808 0x69b8f3368e112c58 0x11c0d371e66c041a08c0e351d8a5) (l 0x8e069b8f336894041a0 0xd371e00c2d9758c22962ea3a 0x6980834318452020 0x2381a6e3c0419f8c2491a2a3a5560840f8c5 0x11c0d371eb58041a18c22911d043 0xe3d6b0083431845223a18834c3501b 0x8e069b8f33689404461 0x8e069b8f8b2b58041a18c02900da3a)))
open T8 in private def ml1 : T8 := (n
(n (l 0x47034dc799b44a0205201b 0x10c171df14868564a3b71e80475c61 0x1010c1a0a4 0x8068b651da24 0x10294cf0b4 0x41a414b185c7a3a 0x1010c1a461 0x1010c1a23a) (l 0x610c100a58c08ecd038f3368e5c38b5 0x2021834 0x2021c6171c8e8cd8a5 0x401a8c2b6513821332114a3a9318c67d6a8eb71a875b8881 0x8087185c722508869567b8d 0x10e30ad157efa04db8d 0xb6669110a5116e31120ae 0x8035185c723a) (l 0x8035185c719b 0x8c28ec229a17188e0c998c 0x482b8cc19036c0300b 0x8c28ec229b5342e30939ae 0x871855eb8d 0x11856c8b51a6aec31b89 0x401a8c2e38228a4 0x8035185c7045) (l 0x1006a30b8e 0x201ac6171e29022a3a 0x8c2e3dc40ea 0x41421c6171e49154b4503e34d482123406bcbaa0f 0x1010e30b8f5561116c0d2 0x88c2e3c52a38 0x200d461 0x200d0a45ae1151d0d2) (l 0x2255ae11469821 0x871815c9a5 0x8034e3c0fad82eab5462b8a 0x40a471e1151dad9 0x200d0a4 0x1cd8c0691c72be 0x5b14a8edc7ad9 0x200d044) (l 0x3408e89a09a 0x524b5c9a09a 0x200d38e 0x200d23a 0x200d19b 0x100682b021 0x200d0ae 0x401a) (l 0x4227088e35c70d2 0x871a5d4d2ab9 0x8148e36302d7596258ba9a5 0x106d5c6acb136308baabd 0x40a4088e35c7460 0x205238d8c2684baa1d5aa5bc75ab7 0x8148111c6b8e 0x10e3630388) (l 0x8148111c68d2 0x44ae3d5f2d7 0x40a471e34e302be3225d4d0ad9 0x291c78d38c0021c4abe 0x205238d71eafcd02d7 0x205238d71e34e30175 0x102902238d 0x1029022460))
(n (l 0x10290220d2 0x10290222be 0x8148111c71a1 0x8148110d023a 0x8148111c72bd 0xd5c646115aa48b8b43 0x40a4088e39ba83f 0x102902238e) (l 0x40a40882855c8c3 0x40a4 0x8 0xb64cd2d76eae35129b557e00d1d9a1 0x5961b141006 0x118165b8d148afc0123a 0x596a58220ca7064c0299cd 0xb2cdab89004084179a0472e1c07293) (l 0xb66302d78bcb2d091240b289401045526338690ca572e0c0d820 0x334b4452abe 0x669c68030f8af4909b5 0x2d714a0842c124 0x2302d171a2940102101e8ec92a93 0x66968b8d14a11112059 0x334b5d68b8d14a11512059 0x2d98c0b5e2f2cb5a2b4d6ab8d) (l 0x46058200cda844 0x1c7460 0xcb31a5 0x230b8d136b44cb041 0x8c2e35c40ea 0x1b10e9a11a6b5482853 0x230b8d1481110eb883428d16aa93 0x46171a290223891a66855c003) (l 0x8c22903601f042875c4ad51a6684011a5 0x46171a2903602143ae256a8d33420bcd2103 0x230b8d1480855f803 0x1c738d0428755f905 0x71ce3452044 0x38d44a1155f2d7 0x5b21151d213 0x38e71a2915f388) (l 0x115c499a59e87421103 0xe39c68a4 0x1a600cb3147 0x2157c681122a9 0x71ce34222be 0x1185c68a5088650cb19e01e26099224 0x8c2e344719432c2604d889 0x4267912003) (l 0x14a678da8c4 0xe39c6844 0x71ce355f00f 0x38e71a0391219b82063dc4002 0x1c738d01c890cdc1033e0d1c4802 0xe39c6abe 0x19a03c03c99224 0x1c738d) (l 0x71c084078d357e5d4b3224262e204d1a1 0x16c82133667dbaa3b 0x212ea99cb32255a67fe213751045c8c6c5f 0x38e08803c758d3146afc4c19f24a99d6b89b44a0ec429a1 0xe3810b4510a10513abe 0x71c26092225082afccf8d3 0x71c1100799b 0x38e042dce149a023067d1a03a))
(n (l 0x38e08803c52a24 0x2d933434c1a1a1 0x16c88c320a40bfa23 0x71c110078a5 0x51853 0x20053 0xcdc60 0x14c33003) (l 0x14c6d803 0x11401821 0x34c22821 0x84cb167 0x1088d 0x114109e3 0x84cf8c5 0x8401967) (l 0x84b3c09 0x84018c5 0x8401816 0x8401bab 0x8401af5 0xd17957 0x65001957 0xd59957) (l 0x84b3a33 0x855b967 0xf81a 0x8628af5 0x33c01835 0x30067835 0x84628ae 0x2d5c4a8d) (l 0x2d61fa8d 0x2d401a8d 0xd41f003 0x85968c5 0x1a82e 0x11645ab29 0x2d401b29 0x5a8b2) (l 0xc5aa09 0xdc45aa09 0xe3d649c5 0x8d41a971 0x2f85a803 0x11410b03 0x11410bb9 0xd401aff) (l 0xd4019df 0x85b49d5 0x84eac1f 0x8401a59 0x861ba59 0x1185bea49 0xe19a49 0xce2a02) (l 0x66d1d8b5 0x11410a67 0x66d5f8b5 0x85068c5 0x8462be3 0x85488c5 0x84650c5 0xb55048b5))
(n (l 0x14c6d8ca 0x33d07835 0x2003 0x3a40187d 0x84019d5 0xd401a63 0xd401bb5 0x66c5a803) (l 0x109d048b5 0x3205a803 0x2d401bdf 0x1a897 0xd531c39 0xae4b8835 0x84ea9da 0xce2c1b) (l 0x1a11a68ecea003 0x71c07c5204133c4dc620d3 0x1c70980b66d44284133c26c698c4 0xe382200f 0xe38220a5 0x6e467d1d9ae 0x71c110b32be 0x71c3115d8d3006ea829389) (l 0x1c704418867869803 0x71c11062372 0x1c7044 0xe39128d333e2622fabf 0x71cdc86999f 0x71c34ccf00f26ed14da925 0xb64cf00f14a8ec2d993 0x1c70d326e8ee2f9b4) (l 0x1c70d301e2911da93 0x71cdc86980f 0xe391283b24a26d6bc5f24200c3e19a 0x71c33c5285911a6695e937 0x38e6e44914b0b32060d11cc5e 0x71cdc8698a5 0xe38698830066695c993 0x71c8946999e14888c41803) (l 0x71cdc86999a 0x38e6e434d5cb75 0xe39b90d3 0x1a46681023a 0x71c684670034768e55db75 0x1c70a40c4604d10ca6e83ac2800f 0xe38692d50c48e5ba00f 0xe39b919a) (l 0xe39b9238 0x1c7372 0x71c8e00e882 0x38e47069007803 0x71c8e00788270434ccf19a 0x71c03cc78833343acbaabd 0x71c03cc7883334dbc75975 0x71c8e1330a4) (l 0x71c8ec07082 0x38e4700eccd0e97045d55e803 0x71c8e0cd2222eaaf42ca9626c2cc9745e 0x71c669c1ab8 0x71c260c8936 0xe391c23b 0x71866c52859 0x1c7238))
(n (l 0x38e2ea6c560a8c 0x1c70e944464148175 0x1c7222136a40ba00f 0x1c71270690fd4812346a03852859 0xe387489b5205d007058 0x38e 0x84c98d314a8ed07803 0x5d5c62cf) (l 0x23801e5d42238c 0x23801e5d422461 0x11811d99f26eb51070c1 0x7975042e36300d31d649451a3b42467cb31a1 0x8e00797508834c52a3b 0x1e8e0ba844 0x5d422c615b0aa507137 0x1e5d422c615b0af05238c) (l 0x17508b1856c0d3340aa5c6937 0x450408ea308d344a03c52aa9 0x4704547518469aa8 0x8e007975 0x9b8451a6aa63081f 0x458c20800f805 0x793208a8eca39a10b2aac75a018c2a141001f 0x793208a684520eb71a188102bf) (l 0x11c00f 0x3268ec52859 0x1123097559ca151a8c5 0xd304203a30a3a 0x11c044 0x11851dabc31a51d498a418c8344184304028c0db8c 0x8e230a3b 0x238) (l 0x224 0x11dad9 0xd302ee355e841 0x47611069803 0x6d4220a541881020991 0xb60220d3005184520c452cafd079a0 0x47611069c61 0xb60220028c02950632c7c4820cc2ba408e1d199d4) (l 0x36a1100146071a46052a0c658820cc20470eda1ba125 0x476110698a5 0x11d844 0x47683a30a08328aa447125 0x23b334e341d9250061303e2bd 0xb62302a507600cc5a34 0x47634c52ad5 0x8a5d4c7a08) (l 0x11d8d38c25d5c6991 0x47634c52c61 0x8ec698a5 0x8ec69c61 0x11d8d332400c4da08 0x11d8d3 0x11d803 0x11dad5) (l 0x11dc61 0x23b 0x212 0x1a4 0x234 0x192 0x174 0x2d9))
(n (l 0x460 0x389 0xea 0x44 0x3 0xa5 0x82 0) z z z z z z z)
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
(n (l 0xec4cde94f42018612ae2d50559a1ea421b08e2787c4017e12a65d13b005d843f8002dd09b25ce88c0a32e34156af7a8eae259a0b86c5a8ca720f581deed7ad6a222d100401663908d2e0570a00c2c0468c3de5b48b8a200579454b900558d32cd190129e0b0491e74029c0d005182ac04f9444592388096c2c5c084a5adf4a1a 0x7a78edc29c9ee468fdcaa7a66814d32f0295563d65aa76bcd005053b89295e183829bd6b0abce009ed1c72e0a22d8b04a9a9760a616068f6f951620103b9d1e6a320280979d29a8530b19b023fa0051ee4a6200dbe9445b16343c28ef6a8c8f622d95cc9eb5f304b1ae557227a93ce80a296be429499429284af806384ad91c0 0x37c36006d8dac4f53f33e170ade106259cf525313c5fd80b9742551290ba54687bd16e84e40a13301012006b9534f9a520f92ba1238fb19e0762662627bd5b85453e2be223801a64cc147d45492a295051b00ff5e00aef3a09c919f1393e0adc3285250dbe020b64a32e34af780cf02630bcf84711a006584d499a9e84c4f 0x33f02a6ecd68c05151c106ffb8282a08a32322ae9f39c82c7d45ef5a8c85e2d6fb960e0073a385043cd462aea231b025bda00b94038d5974027a3ee8e2cb64ab2ce02c38c87e12958c802025ad3d016dbee8e2cb64fa2ce10a7dd482af423e5a8cb6ac5e057e3d6f565aa76b08c12fb27d528621cec84f340147a92aa802fa2d 0x8012b6040c7406c174aeb549b7c1904f0ca0c67434632c52941007fbc32f115c00003ecacafc8282a08cb0780802096d091f701c1ab08525a22da1cc700017e5080100012b0cd6a9f82580f700f30dc1080bef4600ef786e02ec4740405d6ae032ca005daa08a97a0ce3c082230b4c01712ee84c49d9748ac00eb230d1025cc7 0xb54ed66cb8a44308f82c73fa1fc53f014008531a03380558987e91769fb57004bfaec411830d28fda8e9a40187ec39977a130cd1fa4118a68a9f7d0cd3f8474021e12f659fc0015c2f57e7a4018010b7ecbb9355b34b885f20601317c230005ce60989f85ea08d7a240fd0041c556cc07838447976a68bd195d6202da0107e13 0xcee02004ad247813118345c78ff8ffa56bb905f2007c42e0000244480bd008b9f34602d30570ec00433dc12cc14a96a2ad105960cecdac9af163e841808ae01136888b9fe118180b4c5c42fd230061170ea3fc800358ead2269c544282a08a20a2a2afe8a30737f52bdea9974af040199cfa10130abaeb20f6fd6260c0c6deac 0xa38b00c08da0adac76585d27ab2d53b58b0f75213361968b700910ae47c13161e0010564bd202dacf04b3052a5a8a8000ac952ec2c554a22da380801688133f4640286c28828a8c30100015545c460be0180006abd3171001f9f82a2a08799260c04c3ae22f80601317c230005c144fc30900054b12f6bd1732f512667f9b5ab) (l 0x342ba66916fc0eb9348dfb5032bc94f857140ab72e7a5e28091a0443c118402ae308ab69f4008d18cd05751d0c34047de191ffa11c0025220a0812c32d17a3000044143e8021a319a7f08e8264c047c47fc06952fd0809700910ae7e6e11c2fd1811131e050fa000008b699c1c03eea005a21407559003f0121b1099a2fc565e 0xf0ec17881c7009a20ba00815545c46104a569134e0d7042bdd2f4301698bd5359e79a8c36b15517401104a6adef841b23e1d80085e226beda0f006b701042bdd0277b21592f4bd5690134e57900c13460d804ac049d7a2161099f43fe262f34266c265caea3abfd873063131a40187ec39977a13029a5afef34002538097ff0c 0xf0c0998015a1051f68b8f1ff1ff421000097a10c34156ad772091f16533481d17c9c0244007ff61cc18c4c690061fb0e65de84c0a68bd4b5fde68004a7012ffe1868574cd123bc94f857140ab72c0a298a02468fd0848001a9c16172661a8192b5b55ab8a055722e25080289014c516bae667fe8826bc36012f1d8d397c20d91 0x5ab3546a44902e25850b68024fb1605ff0c441228409ab1788033090a887ad7c0306abb8861205002009baf9400153f3b82cab900035004c8b9a10028c0017a1001a308b8be018355dc4007e84000b885fa4600c22e1d47f9000339e7e50415119eead224ef142822b8210008f3502beb4200426230acb1694f40511e2ee4fc2 0xc0270c63ad5826fc26ed062136e1366d48050dab01817e8ea7a6120c65172104010503d0123d679fe804b07362fa83501c0617e200906a0580c0c542ea58d41e9246a8a180c0c55ae0166b43cb8390be8b07d59a901bd99fe04fc0b20d42f258903006b626bc2da175418afb57d22cbe84013b178b58595827fa07ac14416a0a 0x4248260440ab9635802d59a935c6b43cb8390be924039e2e26a3c0a980a7aff57f244c0a585e4b225896a8a1862ad687969205c4d4784c0c89c701475a583bb2fd030e4ba1088ba900501200322064a53057053016b1d6165609fe81eb8296a849105a218ce11e6ac00ac0a115f9dfa820298148a8884006b5204c1eb321388f 0x5390aa06982a02d659d01672fcc110c0923011034a28019f0a914c18634009f0d0e0d0382ce9240b89a8fcf0aea0681c1674782145c9b53f4405229eaaac0b1824015f232f01bf5e069c47b85030b996d6056c26ec13de700ab5710f5bdc84e7b5e3902ed1949c60f85401c02400751d10c091889f2c2609cb6029664b2a84d 0x647ec8edec58abbecb0ab0ab0abdcb2376466c8bdf55eb5eb58a9b1536456c53df458a5b07b755755628ec50ddd5913b06f7bd7cd75d75d627edeadf2df2c4ed911b21f6436ed2ee2ee2ee2c85dbb58f58f58f5909b6000d0382cea14581a437c0554414f47804e98605c9ad098000ca8800a94f4780604b4ae4d684f96b3bdd) (l 0x1785158513b03583202e6144602b6143e569016f16a850db4245c142e142602ae141ebc95e094d4282d423f40a070a0309ff09fb09f709f340084f7a0d427ad7104f384f184ef84ed84eb820d841ba8ba8ba8b24f7617e160fec92d89bb04f60cec12c12f92f92c18d831b7eb7ebeeb80b80b80b15b62b6c91d899b243765765 0x2b8c2b7c2b6c2b5dab0569856785f42b2c2b1c2b0c2afd9c0051855d855b80bb8559855780559180aab0aa70aa30a9f0a9b0a970a930a8f0a8b5ea854394642a0c29fc048c29ec29dcf3a14e653117ab440a6f0a6b5c08533af14298c03bd73a01fe5710a5f0a5b0a570a5301431788527852585238521851f851d851b851985 0xe030601d6171e1716170e02fe7ed0b8300c70b7f0b7b0b770b732c285b79f75a32da17485b5805785b385b185af85ad85ab85a985a785a59c00b470b430b3f0b3b0b370b330b2f0b2b0b27017b0b230b1f0b1b0b170b130b0f176854541050404dc2c2c2c1d042bdd0b030aff0afb010f0af70af301030aef60e857594442b9c 0x61886187e1876186e1866185eb8d0c2b00cf5c4861386118061860f805d80af809d9ee502a1836182e1826181e1816180e0326180617fe17f617ee031e02a617e617de17d617ce17c617be17b617ae17a6179e1796178e1786177e59d0bbb18a809fb523d485db8c450821766175e1756174e1746173e1736172e17260316030 0xbde8b2a46b452fb45dad4863a9f97500d1af3d4077a84c0015d0c290c670841f184aa28cf0262cc8ac29c6cbbf91e45ad238b092595019f602966509a0980e7e27004a7113c211e0fa43232c544170336451522dcf9a2ab5254bd12492f26318c317c316c044c315c03dc314c313c065d70a5150c4b3f0aea4311ca7a01ce02c 0x50988f086248d5169631dcb0a5b100818524c8591c58c73045b219a828a5f68bb5a90c7433f8a3b729752f3ce981b8de012a3061a311043b56bce01228429800e8201930000605fa3a9e984831945c841236b9d014238a0e6c5f4096a9b8b299a40e8637ae45c418d68ccfad325007f585959e609fe8345cdad1c746b5183c2a 0x4b1aa1006bc0034a6c0190e06f659390c83d2480356a41ae0f2e1845838c832d4fdd70820503d01f75200c35c0c7f430a907a5f95ada800030d4144152604b0640ff80e863d9c83758f4295e7e38df71605dd472174e41480347c901a7228e4a6d19580c1451054981253000004670311059e8d284800eaad32533fd2842291d 0x2b5f3e2622ba9daa8c2a6464d8d872cd424467580c971aeee37ca46498240c8f188921502e680b02de0b1cae00015f6282a0805ec2a21cc0d985f4920862a4010b024792030b57fa000652061a835e2a4531832a8c0a5964406bc322dab35450c31502cd687970724900e78b89a8f48545f40960c18346d4001e474d5f5a805d) (l 0x328c12f810073772233037e551d1a5098286c5d724951e3ec2354a3502032a8a2e431324a28488cf26591a3f0e4d43dd8048bcb0d586203765a3d644b128650305abe1a47911f55b9012b1ffe5fa3bff3c43286240c0bf504a34a130925251464f9abf365467f34d4024315b4b3ff2691bc5c83a6c1819351e56a95ea80a81b7 0x44f1f303151cf10c33301698bc03ca8251854954ac3f066b423d634afaa40112812a430f601b350c57d12bba40112812b7716f4920f6351e32a942a5700008ea2329e807fcaf550c0a54c94333cc638c987a55d4e41e54bc5cc28d46650094f009a9325039611479128196ad28e29e416129c16d1a6ab5254bdc4f330557a3aa 0xe7971432bc3129aca88ba8c8712bfe072c5c7d203ad40b50592106752b9554175d243b0a30360e4a35388085185d0084b82038e0080d688fc84038665bc2451956523c0b586d69cc41216a7728a2e26a89ca492818a33f8069a282605aa16b1c0653808f00890aaa024502d6f22de8f60cea0fba68aa30eafee190a652e1e957 0xc077c6ba81db2e6812b925bd198af643eaf46b8a583d16bfecb407305d779213433be94c8c0a538146b5105ccc43d35c43c80e58b8f875003ed00bae945e4195690093b197619fc6b5023c0e51a96a300c6c26ea020f3579d015447e06459fc5ae783dac7c546d40f510e1308a50a5d065bb114075c31a8f41966d70074c1b00 0xee09a38f7a29817054d2430b5d962286340999a9b3180672ba0c510a789a5e5e90012a0728d4b51883fc98069ba880e0119867290fa2e3ef47d46094b1ca2d29ce01e71a4a05ac4ee3d01ae8c0385cd5ec473d754d00baef20f00a067b8b1b283c0955d1245f8465f9b9f8813f4bd18926c5e1f4bcbad68282e60109551e0078 0x6a8bea670e2ea33893d06a503e63c946c4388b15111493036ccce5ccc0f79adf3353a02c16f4606672b66bba25f722023dbf85d91a0338b5f80cf4fc5b406cffeac663a08f6104b6e27738b0088e38aea41e47a402d5c211e0e67be94681e9910031fc19aa670e21859701e0413e2ef65e433fdfa01eb0c68e2088a483c00219 0x96672199e343d1acb0573807bcbd3c46a22503b86c82944280ff8b05bd1aa00fd80d580fb97158b25a3d69505a18940b52eba503c23e19ee818f04a14900f98c2cb15871258e32224d5840f0bd039ba0110e2f8a789a5d91a03388e7994a662abde04a814a360033854f2517d42b51957154053c028017365592c6658d0ff806 0x159aee21828b09ac58e52d5481643d88b08cb479066ba11479128196b6292a9e416129c16d1b8ab5254bdc4f519c0df95471e04daa4ca8f1f623ea09ac26012188d681900bb13184b9a5e150c02d57e0cd36b8d2833a8b3b0006d2f55967e5704d5335004471d887863e2d5e3c00a55cc4b53815860bea79ba0c5d09cd88c977) (l 0x3c0e9944094bf2274a47aa5f8d2473c10519b68590cc8cf400a800b0c2023e343404903aa9b2a32abb8432ec44c81ef439467541d4677cf10fa6a7cd178951785496aa27227f26161d4075d0f23312e6a8c0f4001b122458c201033ae328d1f84b2e1c3289864ae1681a8d83dd41c7369470504d46f5a8c031a3d11f04887584 0xfcb243393bb091d05c81140251e05f8e9818a41adf58ce76369255f480019c665bc99da4629a668e40094bf0a204a5f8a97e3491cf49141052714a204a5f80829c486b2636aa3dc6080c6eaa0eaa0fab6967f218337cd4fde58459a2e5e152512c90cbb091d05c81140251e05f8e9818a41ae009285029ebfd7a4001e4341114 0x84896e65e48351bd53c51854f15219113c12311e018a0201843ca1d400f8c46a55cd1989a00f404168a139419d518bcc238ca347e124b2a033ec052cca1358423c1c8a5fc96d4000a2afa2193f0675924144b2432ec1143c0bf1d30314d1f1cdb2ada59ffd2d52081d8e25a56b42614b8f0c95c2d0351b07baad4e3c0a2ada59 0x566a4d51430c55ad20e49201cf171351e194ad40a381dddc60007a028c0c18064a7328c668ab8de79e784a545e586ac3101bb2d1eb228690f0073cf267819e60d875716b820f1dfeb12865030b8c03c9c46074450f048c06171d454b818ae90c978adadf3994d1f1b001826a7ba8c8a1828d4a33bc013e2a80a7805002e6f297 0x3070e435a8ca88c1f06708f0f3471413503d4f00481710860b2934a167b51eff00ff26bc03149442e33973fc19a4ad638c8a11080084c5129d0a7c067b9d008c65940061f82d41499c01ff23c19d44e6a80416f2d241e00099874c105478433936a1d60427aa52acd30d5862591434878039e13296eab1a179020f1dfeb12e4f 0x5f91255812003f0001228d070c0e340c33382eb90a52bca153092a6e898b5b5ed1c0a943f3fe0662482f491e0baa11a9607fd2ac2802cfb8cc7d0cff049b8001b28f2b9025e51a2802f042ec7d0f2a4d6cd1433ed8f24787af8d08b334c9a51bd40370b0c124151a046330a350cc2002ca37a90804d51e238a0b284800fc86 0xaa5e348df9647ae0610fdf01a3e042e14d0c4a350dd479533962a401784db1a3680911ea71872a66299cb0984db8a5154a345c1965704a51a263394395f4ca3516d2fa86879a8f08012ec663fc00c6858a1f33fd7c4842952a1982ca07fdc64182805549a51bd4e1510806e0c1fe0f2a34a0dd71f54d3234086c333204bca345 0x542351bd4245043e0295f4328670641a8a692a95c28e89aa39e67b8e6018d6a463254337c4c81ef04d484238a0b284800d1c58a5184a50010521059846a1228b2e1963114944a51099ee122984a482e488ae3fc8699a22c53434bdb2248120a11a848b772f4c6958141602997244349c1af984a501c60462cfaf48cff38145ad) (l 0x762f844828d8b1f00f70496641b85a0ca067ac771a74a8baecc80915a4add9331048c88d34061c08cc35202d44e948f045e044e2d1250fcb0cc6b4c99cea2ea8d3b022b041e29284aae16832acff240e9508d4245bc013ec7318551353e94832e5c03ff0b46fce154a0089c9504602230c0edf069b86c517540b43523496cc3a 0xe5b406d5fd630a5b545a8000d8b5000819dc623629181953388b10d6a7c08c238a0b2deca94006bd0a353b01ba86c022e6b7c795d3109872a5528050852a540ff8f931047e4f14c82bde6561c2c4e948f810199a7932355130a0b28dea05a1a7e046686547c19101886b476036023b6a4d44ac0105210a039f011808dc2b20d8 0x40660d293ca013254323428d4b000ca56a0928872918da85980412410085388a8b93a1a8e3353e683399c2e8021d00d43650812181ac5b5171413471df8010a75793a2086b299a8ce3e60109af0391063729188b152833fc11d9acf00c12510c00509d40d4ac0841f0251b30a031442543ad1f54814521104940010455505557 0xf859efa01400810c5e1a2e161f28d00308c6b50499fe59248c423b222e4bf2048edb07317c0981a9e0411a4800dab8cf8ad116f2594005c7799d0a910fa0287d0020a22910c231783528242b50a94295208b4a000ee4862d22c0e30144981754d04020fa1a73900f578028527d50051c88423008d2a2a05c53e8750039c97802 0x82261d656a8d57055e4e2c5c9c47e001837a04ae198733f65d45fd23ca30382530aea4c1dc131b22481a0b3e09804133c5e92b82a9c28d962e93065516f687b8042b52801d691aab804167c568146cb171b924c00854b182049e5202a28f6a092c52b9dc8bd0001692f82c09606e4354c682558500d3688e3002cf353e82c 0x4ee056aa2055430a80426f6f9c55a20a46a85aa8b3c900eb0b157a5e009f6090c846211b54b24104be398a401279bac7b51196304be0dad5a2c594034e72056a4992ea000d22d28b2a28a9e4a091d172fc0242f38b9388fc00306f4095c3301298e67ecba8bfa4794607195510f04b615d462a4c098d91240704356c112a34a5 0xddf80e28ead804a5704780fb0ac94058cd0802083138d6a0402c2ec1906cb8043c94de5658df1982887099527d83204049cc8c9954814ce71186f2d003282bf88c04c650141c158db8318b8a7993ab91932aaf39741abe159464846020800de7c7d0020a2a20554098c2a21932a8e3856a46a85aa267be623011b85645d00414 0x66c52d72c42306a44e6cba4276e06080c1d123e15ba95ad5818b12cabb06e0582f8299058102e0722b66df0231a91a680a45e1b319035cc05a710087db82204c42b3148b5be5698042e6c282d686b7a34435ac099cc021c5004df510b690d9f06411b771ad1cc1ace1ac630cde5a006515ef04c61897e046195819e902853b17) (l 0x7926a99429472122dbc8d90a609bcbb08b524d51a002a996b1c90504d61afe33d46a9205b784b07853b142c142a7daa9aabd2922e8d4c6c009ac94b5a7048a80402042e5e0b81800100421af617dcbc5133c9dda66f161878febe9b980206a435dd96a4b8a5a803b0ab6090441a925c605000e05336296afdffd80306b8bb9d 0xc82f00103354a1602296a29808118cb2802bde532da408290e11819e39ca0dc82629ac8220088e102771a3f1bada83e28faa27f84ab4f32e56f11053b946874cc72475a864a50021f04c13996acd6411232d8443e284ab4f2de306ac22302c112a272866a5228c5be046347c6eb660148ca1ae8ce13c3b94eb56cca0239e7d60 0xad59c599427834a90667b845e3a0827b06bf616ccfe5443e3ac695a709809e008615086a60a9fca0ff941b17b6a0393fb4fdc9a7507c5dd88de95f9a8b98220bb097030b4c0016d327cbd385e7129356b8e52bce2104cce21aa95b908a99ba478b0c3c5074a946c189ed88ee6e28e688457400202053610a1e420f86cc8cd1a1 0x1a006367ca918994009a6033781acf04b0890956cd32d81400fe6804f60d7c11780204002dc748e201fe07a14864a9560638d9b069e67a4896de66487a50ab616013f986409ad98a5454925d0e5e9bf71b2e0c3c6c982ff2d12601b1e1b163b9408427e5e021f2e0a8ab84cbd37ee9811ac2051b0e0c807230e2086bb2340677 0xf08140448c110f18042f04d78f0bba2362e81d8ad688ad2601a820a29468040bc5e03e819a94ca267a55b0c86d54cb4255b3087cd8409d8607299c1b4e0d7c4550c554601e8046ecb494cae10231c2149ae92acd952163e2dbc1e951150b0368c040bc1dca516d49f06b686a8faa3a226bce2143b15f6616713745ca82552755 0xb93c94da54a54c9538cd1f40950e52c8648c5a503fa9188b152813fe8e304a594b1cc07004502799a437dce09c8b105c62109c61d39c2e8c10b74690b772195862a82eb1ad47a02870c88ab43152d500cf07b588619de08f102831585bd2e48440e77b2526f061034a89c56b110e8293010982c22da219bb0f0476849f0814d1 0x5521c02e3c5019e60a02bd80064a5ead63a22a86aae52953254e3001ceb5611bc04324944e2647411fa655c1439630111f2443c601d2b156b57e6a9d461486d78c859a205160490b3b2b11ea1995485141b561f06d280c6455a9389e97aaa5e4323b424ff4523001793d8914918bf0f010809148850900c0c550154075d4932a 0xd5e7086651b6e423dfc7c5b40139221d016729068520c239ba0b36d03334aa2f22e667f844185680442859bbb8a90dc515697aa06019e0f6b523d4354bc12218677807a1a4901028302970cab36427124340bcb0b37770862a4371029347a8665a283e015f5207807a39036d5101b66629028f38c6251b49502e68f284800c68) (l 0x15181a468d0c28b044057dc6e6010a612934a4e29d8aaaaa36b61a3ea44a8faa4606c5252fe11aa36a92b18551c8b52d7e0a00234291863131686d5053e375026a1ff0511e6442806e80e0510c0d4ac0841f0de84a36248481452a0885ce9029b19c86ddb6248291e5065e4267284e3f43351ba81c236e7989c610e815ef04d7 0x2c90f10c7f508d5751a1d3251cd02a7065e3faaaea1708c0d8a4a5fc24146d525630aa3916a5afc1404ea45a806195303478507402181a8841f0de84a000f3b95a4226114b14cc538d2154415a27a29c462c016843aa5399da41fe4340a8d790697314c60a88a54714ed526d4fc5dc986a04ab00d09a418131096857414e4868 0x92440dc30a410c83138210cc443a07081eb7c0a4cc59ba68199a10de4df0662148f43492020b832acdd09c680922f2eee10c36900c8f5514520923d2d8a40a3c32f808a0305000024006d63a7cb01826000134a90f42a8c000ff9e6141115579d502a4000aa1c61e61414642751916b61851e68b8dbf325b4c27d40f4094717a 0x79ea0d3c1813ea0fb8a4e4db8465cf753d94a152f54b86651a140a407b4658281aa54af64f8544d512e924844355088382cf102ab150a0628dc7068acd0f21fcaa423d5e960318a54513e5369008a032199e14e7a793918780275008a4d8dd0a80302b9922222d6c309d57e2464f2a33e1200850297839c206d4067c5b407f12 0xbf1802d0a314a7048389e6f24800c09f51a3cc755a7e482b84ab829c008658d548a81659da41fd06fdf8c034140adc0acc260060d1eb4bc100576d0140494e67e8cc05ce08432c6aa4540b2ced20feb4fc90570957053806fc600092809579f20550debf834ce0adc0acc260062d2e0abd0405fda93e9102c0d1f01a9ff21719 0xa6d0502bf708059e0b760b2d82231d41ff27d468761102af0dcf016b293e0b1ccc78eea085d09110e7f433c49182ab28698d42ba05863c8a415d5a12551310b6a05ccfd234a2615a1981d9c100602bf0dcb05bb7bd428a3402ca0a700571bf076505380490df8aea2abd803342803b2cf902a86f5fc1a6780e482b8919414e01 0x380a34a8baa84c22908820b3e0f2afe67c7f122cf23a0884aa84beae06f386f18a3ddfc1bbe5393f06edb455c425670c05a6d1167cbf8456e56063a28a6fa1bd00c0882612205c8d05c21a1f3c680a482b48d00aec910227040d94aa7149c900ed42803825703c20557040bb7a1ae8813a1afe04faa65e375c7903652197431b 0xc0e0b2c765df037ad0601ec76518c04526663a216042d69f29b639ed59a1e5c07659f20550debf8381e37a9dc80c4c266cd15a29ea0a0000304807217a0bc183667f94bb46bfc2698d1e6fa08837a48837a8eca2614f50b91a0b84343828000312a4f40413eca4dbe60b5d240705b50a0455f8460d801e7daa2ca7d2db82abda))
(n (l 0xa116257598daa2923a1b4a7e1dc00828000bd07651805829ccacd14f5fe11d01546d200828000ae120244390bd00217026bc2c6c51a3e858c6468c834f5afc2e31081659e2830492c1cc171865f199224a8b29f4be11a1c3f534d8d40b0c2ba05be3c8a423429c5752a898849985c0c9416d8761708cc2b458c73199224a37a 0x20c3cb260446146070b80bec3d23f140d7bf80a017ba4940c292109e96bf3cc8b50617ccd212bde4629159c620a9a6c4a4680bccbba5650ee817792350d1c492e172ab2c4a72a54e141104202eb331e05a38168eae000c1b82923f0a501740b9c84789ff27180423004dad5846007c0691753d17354ea06e6e028c1240e36e16 0x5199df543d27ad69cb839e18179921bee3890c884d9603070df3494813786411ca3b2362e894c432a546170d97e6460519a420606e0e78605e9a9740c85ab088170355061118a0c213ffe6460a01a42089a62bf80a017ba4940c292109e84ffce83d21bde0d5417f866fd2d6948960ec3cd5e71c90052057e5714d2570882172 0xa92113c1151dd7dc7d90382b0e278059a5a869b9f82500bb1776237a42a6baad0e23a96ea49972a2678bc7ccfa529f627a20c23d19069e8f288ca3479a6812954e3124985328eab66732106262e80d6382c00203fa81c15148e2ea29ec4f6a059edf00828e076a08e078f10e03708d3d031ec6a1bfe1bf6061e18760c2c17037 0x20c4e427a04c1219a02a4b061f3cc229fa864427dab1e92451c363951f81c2e063602d68e806656b8e70c8c930098e4c99158a5965008d128c0a04ea8e137278c386312ea4844f1b925a931191e72238d0841c1e28e835280ba7d91c0905727544631291a02f325c001d595198c4a2bab2ca011a25183c2f1892d0a583172a5f 0xc9c17f906660c7433fe7456827239d09e9631cc132e54ac0501e145e0249624aa5a2988a3b0a2f0646063ef91be14a4092bd080ff3ce3442e6d7447d288ca176c704066c322723e680a9a68e78323031f7c88f16f85290380494e640104d409574de851b01943b3905c01f10f6a4940007c43dab81272e40c6a80d4ff0b926a 0xa50434a0801f28a3e1c1501d0a031f54140006453fc00c02387d296698678219308a60a68a8089c9e62a061593d4087cd07aa00120534547a51fd402024044c40a504ea89904e992cd4d0079d07a0263f2a3ea0102555051b01943b3905c01f10f6a4940007c43dab81272e40c6a80d4ff187e4d49fa8080b80b6d49a4aa0cac 0xb779d0e7438bc3ea8cb22b1c560bfca773cc1998386b095143f206d40631ec62d9ce87d4389c74a457d6a54a940ef08e0c05015ec00358ea6282641aabce8e3818e212ac680ac5ee91aa48a20aa9cb856187eae835f1f859832f31686845128b591592aa388c1779c60d2a883cab24b920f8d590d28b86aaa5057c0e9453f9d2) (l 0x49300e38fc307a05900b920f887e40d0dadac0836f8f881b5c907c442e592d3f88a92601c7c7241f10fc81a1b5b58106df03bc62d9ceb5a4b52975b229935510e7438ed29a3080cfd9d063292d651d4802f8208164027c567418ca284c5f12d32c80cec0e2be03fa1c6e96b1f93e2b5841c2154a8a1c66527c19b81c5018c7b0 0x1e5304a58e70d4174955034b2f0e394c8107278d44aca59aea1e50e4b506e6106f06b7685128e4730c068ea505d6560ccf000a7b92ce2079950a2120d41300175c4390d2a24d00bac205529fc4eb4815d80241a04c25a239e12ba7ea6faa00121840eb45529fce483e22174eb64cad504831bac2612d3024b02c94c26b284955 0xc259c435e40678e5b069e41a9dab945480811d89046141218401f45529fc4eb4814120d02612d0002a0a50ce0967103ccb32a146842120d413471ca3516b9590f8aa828a10ca88ed01a9872b8d44aca58512834f39867030a408a803803c9d32c5c06d9a41f1018a58f298252c7386a0ba4aa81a5978706b76840a07530c068e 0xeae835f58c4356195410a228011cbe23042016081e2535f40cbc63a19ff5e0c9b3abc835a53ea278a3f35e600718502d8755032042807d914a3828782861842aa4ca41a131238028f921d899d50b70922ad6a482a40b8561879c0a112093288ee4b5280c1f80d2c38347ca08805050000bae57586032042807dd4c1e50041430 0x442ae2e0bfc090d8105c230ac0161deb114e1139801ce0264aa81c561cb18603570282015418c44615802c3bd60062d1dea544b0802086a9da8cfe6da5a1c1306201f66da2112a00e6bea584010062b6a130f2114210e9886a67f80560060a61a263f1820644fd5b381dd4c5119423760230cb503b52bc77152020476241023a 0x11058192718501f40f7e202d543c0d026021608d5f835b3bc950070ef4b8200809d5c950b82ff18809c1a4a5aa930473cba41cc4957038044a5401cb61483310078268340984b80392cae588e38e631383494b558b7c4955055820cff79a4c13149a54c141ed88be26aa88a3910d02292882860c2b723549a2a841894ac18120 0xe4e009554158745d18216e8d2103f0920d860f450f624d504e5f5952aa9c1834942365bd50544834a0ca8d878a5d54f052d06875492e81393e0adc3281b7e362eab2d20c13800950ab180df41842a0a006421a0452514bd44d5131552583989022557106024160700cec289c61407d03df8803c1341a04c1866865d20c090220 0x990f1508c332d24c14fe686af28e6f1ffe31a9348adc986c67c2804a54280dea9926be9d502701019e2f43614cff131c9558f92d5e8caac60a1215731418fca99023419be697a0070001af8b156591e4b98160d910cae26a840069b1a6a854a8e6b05de399ccb389aa1e001d88025d41228cad509811ca54ab0c0097486d357) (l 0x253d14f353f956e41221cf66a7f69479a836b1ec81052507f2820b01ed090a500dcad506ce05163d501cb583674a980473b8a8d8449000e73069e0609a0d075832093504900345451519049a890a6c2ecc99e123e5562996d1e8802f655c014a526544007c088a6a212bac260320200dc1011e01b187b52d5442565d1e6bc310 0x6810aa104c292a210180882adca5c40dcdb4a59bc743a62413298140877812a58b18d47f5121507524c0c0284955ac138628a2a884589cd08443a0cb7206de8b7e21f98512ff30264dc73f896fe6819632a9f0a5f4e0fa58ad6bab4a5928c6a7fa8faa23a82033d49360cbca5d434210020da53308f752e2ac838a96ea17ed5 0x141c19f072008222ff84801f868bed6677de64e1ac02caa9a6ca0a12951c976b31a3dd0e934983e53308265b62dad0cbb4283ca976bcf01bfb12c3df1a043240069b32864538cec51694b2575843212979c000a0decb7206ee25bc1b7a2df1d1e97d35ae8504206590892a0b2b0211151e97a30403a2c882b3081b9b6a40d78a 0x22188658e97122a3109107af3125881b042144887d07514145a52a143370b165c255c480e1c77fa10aa62885080c026933a841332221061b3dd038b2c421d0cea2941d4f5503034265411299141cda120cdb514809d0a0aa7f9f0bfc357e31158b115f5288198a82a541c38eff30a10a07fe24108c1ad4ea4aece80077494435 0xaa12224547559344d0844f8101b0795095432cf541144f9e1f28687440726071edb1061bb4d0a408e808a28ea76dc801f1f54815e8c424bc1518906030688fa15a9ea3126543ea8ea34bc15189060646a2a896e19a98b4190cbb3a595566516542172006ca8c0308b4aa929280c8e9f09ea7d2abea7aa2252bea48a8e9b12fe1 0xfe3bc40951c72c079265d1e686e138131546510c4c77ca2672a82051d49551394320228eb30aa9d60f8a114285f2938197731a1b83abc317968a212f3180c1b2671a23e0aa9b8a01bac654ec2327077af3003fe2f7087c124905095aa7eb2e00e4b2b9630c1e97fc18fe5e2cd28d54432980eb002211820c060c1232a9c6499d 0xe0b144a9289c561b2ac6bdbd057e1ca9e8a6da8397097e3aed13b8eb73e2ef9fcc72da58d4e5133c1cf8d642838839b0397097e142201540ed541910b17f9aca402a812aa08062898c0108b11de0d0a39148dc1084e28c092d3bc1a9506511bcf7503027292615b82ab319aea6aacb69a415abb61de14ab5a102501bc4e5445c 0x2420ed30ecf0ecb0ec71181803b0c552878c401b29fc260a5a9e891cf141443d8c1d1970400aac2b8d62da8b8a5928c2fa1a470a6200d946813006b6951590028e3d5cde9815997430389944c0fe01ab80b1060782684c11cf01bef38952a4a28289c0055615c6b16d45c50736beb8afd8613003543c02cab821075fa2178956) (l 0x8d0d6a441a40783f84d0a552a95545339caa50204c0424d4867fc0876a01a9f0628a5aa060078edb686b1b98a0c88551945154b9466dec6592c56fb2a00556152701009325552a0866844cfa27020600f8a85621015502b0756371431d836e1b2945320ed75ecb284460f8008608e72965e803541d381ad6a71100701600df48 0x67f1dde1dd64494773818064364c29adf60d5753ed0beb2e1081c6a58a844360ee335bf4319a4556d6203a8535d8c0352d14b3558d476f8d61f4952aaaa45021e0aa526099d0c028e3de710a8952a4a57a99284e1c2a0fa8317d6c1132712b48008cd21911c0ba71840883f5571510a1415117220600ec546aa01ff1cc98480d 0xde4c02250710662450844a0e6e2b1228429444240074a37aaa6fd200741ef8241de61bd64055c50d5c41826782c657f0a2c448314003dac2c416114aae03ea0c2a6cb787854b4104d0680c7880a95100572a42a51ab0a0ebc23783db117cce74c556552d545f518152f553d54352d96e30c9659180b913207bc8395029a39d4 0x850c18bfcd630477ba08f04957b757c40755977a1f0560c516a50380edc51783b3117e6b3724113e9304132014c61680242581ea0c39606c5abd4837580eb6384b03d41872c0d8152d8c97f0154220da9ecb060882eebcb0d6039f411e7baaa45d4267aa79628400518d8c05560b06a9fd103cb3000b163075e11bc7a0062078 0x1dfe0407c2421bb20d85701e50089e28b0a017e56057a68b0b0fb531824e851df6657c7310d1c7b0d6852b761af959b0c3ca3b8c6259687a9073108c227b2389b681dd8eff6b0b12122a7d30a2220a4a033dd50a4b2c124a1015841e9ee88eff0746965090000b158d5c07d41854d96f0a9006f39715902b47dad8c055dcd1ac 0x554ddf41f882c4d1a10fcdac0200303717842f209d06c2205201e50f55086ec9838381c37a5893614c1de507aaf00883a56a70a5044a402da87254202437748300a7bcd26358569462e122a709f4c1e0e2884a3784718862c2a78a07fa68aa72ab0a2539341a02b0f85bba0408403615c0794020bc97845208804e8a21281e06 0xcc672298eefa1a36b037126528c8308c21f048874144544371904b2cc752354815ac800f8e2a36aac423165d535a0412619847ba1894b885a528d76a58a11d54354c67099118a4028e0b592634c9fcbca675332f4c5557088a29fca49818008a6b31a0786165fa824c077e4c9ef3120132588bf22d17146d8d283a2d6801bc55 0x588fc44d0680044202aaaa0a0800c0b6a9b2984b8a07551e468c1065b369c1f9300e2c3c7c7ba21d110a5f419608078da6153026b7c78bb16306b57ed4b1423ea87a856e312409f5cbc88e59754d6810498661078e4421e260d3cf74b53cb885c515d49331bc2640199d0f0f1341a13321e16355e10224be9a2ca80294aa542) (l 0x3568dac110ac929b12b0a4e2848836065860a3c9dbb260c9c58c10488755089340c14ea6241501f0a8519f652a946b53846a0dac0f2c8229168db40323d974c2690b0625fe05b50fd61218ffac13e55796b02a6511135251baab0c202aea0f1d1e0c852397c30f8a96240264b117e45b2e28db1a50765ad00378aeaa9b9603f5 0x6633e8ea0f330f2f067b35825032065b823c26d9fca60242a2b7ac6bf9efa8321fca60248a46af4622fb3c820328b5315051a8f2b03d333a81e799b4e0fa14930612912b218003e8442994b023264d6794ca770fb55f0498b4810556869de62419c42cac0032577c5bda2310d0af10683ac18c02210040036d38554949357142 0xcac8f560c56730e6e468291ca3d2c3d1c7700656c07be3b87fa34140246734ac383f07a1902798b23d41ed833da858fc0c87f29802b7af813071b0607b8f3f0b40cd53fc686aa34ced53194037c6066784736a59fc7e34401814068d894930d1113008014f94933580f5d047af8117ce451e76359b923583cdd047efc80accac 0xe4328900410f91ab8d2621282090f5704aa1010c80f72bd47a981f188310c7b525d4ee23ea01048981f14a01283580f5d047af823d41ed833da858fc0c87f29802b79fea1324159440babfcafc58708d532b9803f03261abeb37240143304b54bc0ffdf57e6942b3cba31080c1f8190fe53037e42a00acaf50098707e0847a78 0x3f07d51e5459707de34d48d51f54795dfd207f083d33b885a8049c121eb34a34c2c4050a80090a0d64dea08f3a84cf83eb160a0f9c98f80646a5a14834120a223aa7186737a4d06b0ea2dea942f449809429d4e88193583f032dc11efea01be0779954863f3f3df50643f9746b4bcc0e889428a84051d460d53ff4c485858101 0xacc42111ebe55294caeb075598844a0cb4dfc1b5c58c1ad5e85639966a5b2a90b09fa663bb58ac109153dd504059552b50cc2172cccb5349466da84717ba4542558ee358965a36a960024960fbc6aa91ea3da9dc09821148fca402efe920207f397a98fc0c8d1003590260c64ae2fe63d6dc029abe014e087e3408ff469a91aa 0x2532b2514567ff04aae9881053291299d5510c3a134cc80863236c444a1ec62a952a6d690a3b01d579e03f74e49d31a0eb312c0653110341f284890149a12d56853369b87072607e6083d024552ce29b7742849286595db3bfcf570f8792998f2f01bba5f4d6b837b2544b542441b13407cacfa1ebe1a94c6f8108509257583a 0x26b429444c2b4180698c806d4aa5dad0eaa44a0cb4dfd0a19aa4a2b25d60c066510c9a259aa0ca06065524c6352c9066638dcd71062aec01ff88b4340604a0b8150b04d51a54430000ffcb428cc07f600d9b487b94ca44a90c00162aceae052159f412bc5d46aa06d4ccf079e429510c3bf2cc99006d6623ac0191fea0568009) (l 0x3d9df35857738c53c401763dcc25f8d3b080ed4fd330c233c1ce3009fc7788da9603c93449533ed04077a708043e0846190488453613583dbd047f66af3943b8a901023b12c7922f4c7b589ff98c7b38577511462393e91ac60c22010c8855e728771520204762410100c8128004928dcaf3120be0d555e50d09fe1cc008af29 0x1020784af44b7f8852f300099ea090b0113f819a0ca355196e368965b3a81e9aa24d8a714e0f9a0a4baee6000fa040b12ca6c2c08c99359e5a292aa37209366c2df01ab6cb23e918adcd7a3468e60b4802704846f3b802ec233fbd7c09856869ba7a24202bf67b392aa37209366c2df06591f45e82d2008e91ab6698f77069b 0x50ee941007853e94795349586500dd1475b1422293f831b8e8374ac6682ad2a596532a92a2a0ea0ac10faa1f687851e546170085d2aa8001e5748007546077520c4419fecd20a93061aec9a5811a606603fb006cda43dcab5225486000b6567570290acfa358f51112333830b16d5129c5d46999010c20558d6a50ce1307d4f2 0x8a48561ef8f7b099e1aac468a2f0d9a1c25852a88aa20a96a82c1b941850c09d78adadf6b1c6f5052652d47a55c94b0db0761a4ca30b86db688dcb433430d82c28f2a3d2bbc3e1bd18a128003c2b720d222e0facab1735d8d28538fd222a86c4051d418088faf6a9a2d07a2408d0cad5269432fd32ed6164c4dd11dfe4188609 0x28c828002300b2944846b3e584b3280626785c20c444840012a2584010cf7bcc2b47da52d47951e940242c20d8212023187cbb54051d4441c830903c28f2bc1a663d7f50afc1d4cd20a930656ae861b020984551efe20d320f0a3caafea573430d90b045520d8212132047a723e39c88969cfcb449d8409c1615541803c91928 0x7d0218f4bf17d00910c206e4d2560fd211289c7382c2c46a22503b86cd0d1054b54160dca0c28604ebc56d6fb58e3b2852a0c39606c0d54c001c332de4928e6bd514a533dd7f51e547a55c94fac074e4056505a4ea4ca8a8a21cc40803ca804e012c761aef63082e117ccc76eb5213d646016528908aa35e192b730007d1ac76 0x50d56055a1c7a0a402d4a751f36853d22516514eb8ea2a5c5206048da448c39f6a900a751650a46355a5491b48afa442385404a03fe731f2e52bdae2e5908408a4098d2a20b69111c1f26467c7c7918f1f164c7c7c3908fe1108de8b3ee7d9b66002b06aba2a18b8ca2e1d00516550753d156b7008ff10f5088f830405b54fe5 0x542620ce10a3c8450843a7470bf520d2c030f854793b826103c1211bc34d9fae10f8cca3e8c25f8b7b43dc20f8ce72cb67f3a90a7ffaf5ce776373ecc20d828476a578ee07cf9b3a90762001582560d55a010a00a2fd4626aadc67fbab402140145f2c42e96a8042c02400520dc600a57917fbe810d0051f15830b3e83111563) (l 0xa762fb899e311e61a66c29d000d8a51f971c04274e681e52b87ba93ca702bcc35946203894b64cbb52e945e1c64726795f54a426585f2d84140c01088029faa3e2800a142a0c4453c9dc13081018c8a84c3c8421d32096c408dc18b854332a2607f8eaa83af08846f159446520dc7560211816424b5f43e9c63a19ff5e00c64 0xc86b291838d46c525021187e387e1a7541bec1c71f7e1f76023ccf43edcbdaaf8a6aa832e3626b95c107471ac6427548d51e010bd3a2e1d1d5e6c3ac281e3ecd192419167b4d9d6009d91aa54a916a98a801eb311b517882a6b819925be644a918bc324111863ebc0302834c87d58dd7085667913eb09a24b190e15b4c04f32b 0x90fd30cabd816370b56c44215589e1218c7163c1f9e08afc220100f4634867f17879aac048c7e589053ba2d3683a086601838a966b33ae00676406a56016ad88842ab191e3c415024161ec3d038ab5c01882a36847ae2104335703d987a0383c09a72cd6675c33dd6653c96fa4412a8621800e11906a1158002ec06562948f59 0xb908c055010221635a540302d6b84eaaaa2188e350b563c24506090a485a860742bd000dc2d48522454303a1421b8e35911007e8631e245f148033a7c2e05ab6063c5f9b138a5618d89094bcabd5869e337968581118c83d947efaba1e81cf8942f02f473a9cab2516853094dd46402e4b429c7c70b5de403603f6c3f5c82269 0x11e64f48d33914e819ce10eca0f986a8cb9d03915963c418d69f7cd96510e2f742d48a500de8328c640266935d562556150228f9d4b3ca1fe61fdee50d320690feb004a86ac30042ebcaa40429a455321830ea93a963ebda8669228cc38c03033d9651fcec89bf24759f0e851fc6459de8166042bf8830f198ad03334c59f051 0x5eb9cf7325d49452657b30a13673900e52ad4ed5799d609650a1d93200c4d254a5b262f0e32392908b25aaaf5ee63fdc1426cd1e5087e3b56d32ad4655e1963830e73415a95c503c1c6e6310c758e5283ef327a4699903914e80066148cab53b54623cc4008ba92ca0e00047191c9f54a4284d1e58c876ada655a8caa0e00043 0xca978b39ee659928ad711ac6cdf66d9ce4039483d0c7fd9ac700fce9f2490d7b53d5f333de23a0ca3190099f4ab62a39ec9aadabc62fc8110c7579b04d9d90230c08729ed291fc5086548b5f807fb5c8e03ca850598313a099a81a8822f10e41d38b5d80315c507145a2e7880d4818f2a1416648667b801e61a46030520e4b55 0x817a1784a29d94ee9580b58447768af074aa1e8805834f1bb636ecb6d860ab820e89345ea978b39ee7d9b66598840e58bdcc308c92c803835f38d8e59217d5e194025ac80197852cde84fa8e35255442292f54bc5dcc6cdf66d9c5fe6d08f53d2520fff4f896170350d6bd830c20c85aff27683a55a75c70d826ce28b1f97aa5) (l 0xa042b0a81664431da034906f199c525a883d0b7db50a794b5faf8b8d4d4b8b081250ffcac9505440182914e044b726918f86703569d2b24880b821f97d475ada61c6c3f716541839fe03043500a880990253f54f853e5422caa86ca3a781caa8aaa0b17b806b628d7b53d4cffbb8403ca810b484a7a0072864eb5070beac94bd 0x20d48e574dda71c910431a8a4ac00132ba465420f7f80c0555058e6d1f8d4d4ba04b9ea0d3cf853e55a34408ca81195bb98e080fae804534305cb203648cc353a12d49c4f2e1aaabe0997af8980352b226fc885d19519819964769c928a0f8089e6e3cb27241f0307bb4601c9af89a9f185cc55dccbd59592f882279a97601b9 0x3955963c418d69f22d597504c643e73ea320072808850b1998aafaf140bb7d804c55439d4835af1dc3488214bf08a01ffc11a65101c05490280ca263824237869b3f5c21f08be0d7ced4af1dc1a2e019cc4a5581540c366b3f9cbd540cbc518f73851d98509b360088a149422d81c48685842628457448a285aea3b145ad795 0x9a4599520d1cf9b52cfed9b1ca8070c38c330c93d025d757430b8c4b31886aeb72806231906aa2e80a113215a1ce5586d357e1cec4e75bd48b489280433951c73cd522a62ed59a1e41c5eeb0a8c03d5412562c268fac643b96d3013d185e1963830e73416295c503cac4fc8cacc953214621907993d234ce550a762fb9d0349d 0xa21c6f9b8c014af39454858e6d4b3f91aa88a9004354803c50c50e76273adeaaf39454802956306bb8c733394cf51c56400193fa9f5134a599cabd60ad50a077af642392908d3900b752d03102319e605c8d3231459f598392f978f41826a921682e43813634e86d53b54b37a02cbd2663a992a0e16e55bd770446320517868f 0x6290294fe5239861ac410aa9886ad79020a2cad4803d47a6528f357a84aaa1aa18246652ad6e28aac03314c31283f0035d15735679557560d524581dc62181ea1686ad23ea64af2814141a4b00cb530c4a0fcc38b92805fe0255655cd4033055aa4f50a240ac4960d230cca51283f0694409c3303308c715c68ae03220ca721 0xe750642207ea98ed01b3881d89753d55435120292958231481b8b9dbb495919caa828a350e40cc5c6e1546a0817949fbeb86b3483e01c501ac4ba1b88e2da8f45d954e55afc82cbac9753d56a603eb0a4cb7822a68bf66baab40a198cc00d8554b94e300bd5869e0908bfc0cab0a595d548e42f043a1804a4928a3e300fb51c8 0xd6f1c6768d4b84aeaa38ebfae45a36fc2174590b08d6423d085571468720a657fc8855e5509544b62565670c209e20960bfc823b2026c0cd2eea410c85abb8f41501eaa0e24a5ec425208a0161952f538fb3110095514601faa491caeca0e03ad8d3b16d55003c90d4642750560cc548c685a990c17652c7c2339b6f28c6308c))
(n (l 0x5cfde04aa9f51a6a6c28e45a7229f3f67d7904aefc5fe09a10a8e3806832e502c90a5a0502641dc11cc11ec11bc41ccf3032441bdf300311947a8a343d55411a82e30cbe11dc17fd06ad15e09e8165a22c981a220d657bf860648a1520ce20c608e6a011a1e417d5f0237b1a105b454802f34de868295b50ffd78567d73f4415 0x39d91de78a9e4a52ab4aa4d286a8f2508fe155c8a50b91e0aa570a3908312ee49b14a51292a8b9479b86852924a2544d43556f84f2fa194719f924ae7907f37afc70d15c810d390511907b441ef428140b6f86144a19228558e57d0ca2f0ba8a343d6bfc603ba9a6a2d3914f9fbe717f8bc389b0a020324de28dfb57bf047249 0xb11eaa5e2f6c54ff1a1a6532a4ebce0041d835942439c1f579cdc53754bb53f555258a9005f41a0916128d6aa09108f14ee7aaf6c54fff344914ca93af38010422c117c8878028843967f0ef78d032005e1cca0ae1705090e707ccff1cc2418cc704e50046b211e8e3a18ae33a1aa896c6ab26742864b27329d89f2099cea200 0xaba88f42a5a87ca2ed4fd5e780dfd8960826462c2126311c7043c29881f229f3f717c0c2c4a45a91ea462df404845be0c687144176a150fd55c838095459a34dae4532804af8125c124d4228708a2ad0091e57fcbb52f14fd55c838095459a34cf35445e932ed4fd554962a4017d06824584a4e08fd52ed669530207fb014129 0x9e93e6ada8c83d17322cf8028142b46452b838a04a757054040105abc4450906331c13439512d8e5c10014354e9510e409fd6928125329e6a4ba4e13fa2ed47b518862ae403f54d30b904633cc167c724629f49042b6a0124015024d87012c8fd598b1c04b21713165da837e5e29200a81b2ee14162b7909b12ca864e96425c6 0xa3145eaf381eeb4aa60a88b9a65993aa4f29d8a01c213123d49150a12c04254a9eca012abe492b9e88aa055c5119464225b261117809333d9850e9f617ca5ea91ea802d340317d0d14e9621c8128ae04052df112f040450f504b8ce75a8c484f998f63d5905c70109d39a0f54ae12e93817aa5e2cfc8d951887fa99034de23cc 0x2aca5fa9ea8d35e4d064db908bebea3fd34ea18ec18f84c1b7c8d580214e503f8285689a64a05695a8878d1225133d5e7af8125c124d4228708c2ad0091e57fcbf530150151c0b9095459aa4f2876c1298709847618951296028253623e57b62a7f41ae70ab297ebf99a6a1910154054bf598103faa2a8924ad44cfc6891290 0x1c00c0143723814885c881def03c68021225080af3c4485590e17ea49b5c82a202a380021c0a70aae4255166a93ca0100d4428005f2a248d454054320d0979587020586e4702877bc6802193579d20504d22503dd14489a1214207bc84cc154c952b5133c702e4a4dfe1d8081caa6a5108b94477f826a824252835f99a6a1926) (l 0xfcc253114e15400533ba4b5b248259885b84efb00d426a50eab22070f8cbc04af20fe1ba430b7ab95a5ea342a2c87c51f510b322a8199b5852b02558253abe04a336287c100b9743eab00d42093e2651dc9a345572c9325187c387c61ba94b6c11644c14122a0c252f94ea1c0ab91af5942201a8ad4a215ec8d35a9820641a56 0x8482169b5ea027977b097e0dd175b94b0c9640e10eaa817cd264d580455732a5345528a1e612085a6d7a809eb479348ea442fc017857b3552358084d14d1704c7c50976888c62ce53755a156754d9421f34d3555a9459f5a555e7de04aa3814e555084b72bbe9a29662d0132857984f9fa36a07bb0aac328845266787c217657 0x1f08ba0e12fa902d93560399529a2a9450f309042d36bd404f095e41fc4d4135c32a9328269bbe1dc8ea5ad21fd7bc04cf04cb04c735aaf80fa8e55452218ea25233e430c83fb6288041bae5d0faac0350824f899477268d155cb2187c9b4196c11641fd3628755de0261907f1f08ba0e12fa902d935601155cca94d154a2879 0x590d173d172afa2c50764c869991522b0ccb32b94bcd938a137c433d5f28b48132213883a4fc1b24136dcd20e9079b3d15cc51a1c394f190cb0600e881a328231106b5459264a3fab24b565601a84d4ae6d2cce1c3e346106eb0e4a59caa81322326d9273140402668bf78099e6c504cb04c735aaf80667945907f4d8a1d5778 0x531374477fbe613cc15070004395433ca0c9b98a6128c413bc3a28a7b1b1de80648277902c275bbc22e8384077984b4c7c04a3512b9c44f22f775f02739175de0745094e21b6481cb21008130ffcb34138cd7aa6ca2cfb5ebbe0746316729baad4b8c021fa4d1257a032a9328c277c3b91d487f5067e21ae26913aa524752308 0x8b82016861254dd134b558f52594865dd022c8c5df137503fc720e034542a14c02b671a8182190049c9caa88f8e7941b2428125548d4f1521be2a1de11741c24bfc38d8e1ba2513ca8a5cea09ee9585903ff84c4346977c590c629789c81825d42a4b52b12a4c2b60a28b843e892b46111fd404144a419beaaf382687a90281d 0x1eec8328d4a2564948ac27d8b32bd4d757d1f318a20a31804aa0e3b3514cf54a9d10364b5172006240b8a1da4a9d1172186a68aab6e8990e3112bdc0704480a868a815b02f732a979d11723428c356d5d11f6cd025ae40569828861005024aa91a946a543ba3669000046195895145ce551cf283649cc546d19eb91235179e4a 0xd847545de396d0df95812efa2445711867a14140c1e3a04610384592cb59b8a3107287f5cfa13be7636c84333bd1c4216d951a544158c236e12ed472117cb052a1753a352c8269593545949f51a1d8d518c62296d50daa3801e04ff3688a60e8f006e0ad521ce309698e81e14dc3d07b06139c54623d572acdc30cbd16283b26) (l 0x241848216987021ee21e65a8145c144dd1a0d536e82332fc28789b41ffd886497be074231188ee8e2f8e00c004071547d20091344f28186d949f564151b76c936c8b20240a067b06e0c2738a8c41ca2c56c223c83404482521deef0540dc0507136a8a4f611d51778e5b0a1626d07021d61f547e5de07417db370141c4daa293 0x31662581899004111f40d07db3d9d9c47ca041cf312f1650a9995ce0ef5248182b54ae55a90002938cb5310e56148dbe205bc2afee80f0a329802393ca462311dd100407fcd597fb273c7043c40d2b52a95c5f64c501f2a01348c639281462550be1b8a2e00249028f8fff4814b622693e503fc12e194639a90fb06a902c28db 0xa0b513c2a223e4920074e8ad537540c11131dea8879aea5728c470dd42e884149c65aa5aa15793ca443c4faee0442c14ddd32a3d0e7b0a665a8cfa32d42afe950e00f814bc441c372b2ca116462ef85cfa3e900489a4fd58f52cb03fcaa546dca322063102d37b414ac43fc437a1cbd2211bcae541979c1f2a8540816a198bcf 0x1b96c44d27ea07f86046d127330c0dabca14fc872f48846f5a866a93ea66120a380ae541979c198a4fa02b61b2a0b513c56f42b03045a1b97a844802a223e15082dc26dd197e96aae6ae1ba0683ed9ece1f00471c86cacc614ec7f7b32997527d2d40a665a86378e02f8446d482521c88b9ab72895975e70cca27d015b2401b2 0xa343a36e1c3e39c906e96a395a4085864462d6220104000f032b23ba206e2fb1eac928c628b804724138f70a19047f0aae44ac3ebcc592c82a38d570f83a6e865d4a248449c6ab9b4a6ca8e422465a8150c65a855e872acaaaf2815911f16c048e007856a8c480065ae546e51fce872954e9d053f17c37549207c17096a954ae 0x2c03c4483aa55f012516b22316a4e28b9cde072ba84d9a1fd5214a3b8e6a153c696d81b84152c80072c3a1b6a44cd5f0a1460efb844856fcd20e2a0f1b035c8dc534b379426f872ebe37088979b9f28506a82a5900644a2d138abe120ea97508530c01e226bdc374590782811248a827cb9415d76d93261ca1fd4dc446eaaa38 0xd836e9516a73c97939207ee071e26b019113b1088f05f8caf54001ba28c3cee881a7cae2fb95cc6d722cb18c50215a36e0569ca8404b952c5ee1120d451601a3c20e4b4920786f3aa55f012516b22316a4e26e1c39448027984cf226e51dc80545945c386e8b2160dcbb6c9930e5780370592a3ca8d47ea8d0e25748a4515164 0x432a3ef736e400f84170a8edd21512f03e44836956a198a4d648bb4282ab92044fa0d9017b34142a98900a8978dc3cc8227e169616a9b8e0a493267d2a23e1da8909020d9244865537552a226422e511dfe490a8155c90227d06c80bd9a0a154c480544bc6e1caf59a1133e15092dc26dd197e6c2adaae1b9e0ad9a3e550a831) (l 0x9e4dafd0c810dbb80e9b3514c2d8a89781f0db5890397dc02b19b8f3516241b4ab50cc526b441c340b01c941e1d6bb33e94917170b6036490248d44088b0eb69508a583546e29a0a6a2d26919f0f81a11642c0b876e5c5a30ea1960c8a382af8a35bd43b49021954da52117288eff890950af55a83111324a06b9e4daf855b11 0xc3b2757ad4773a86a2d080160bcc27cfd2950c3d7856555985145c52a22a84503c4ff54107d25c95729aa91533c6d912050e5114f3d420beb1056b3568123324055d9572b1608220ace6ed1bca091255299d8a51a2b092230fab4b006e521d442de2ff0a2444a8cc88247726517280812d7e55aa7ca5179deab9ac2864142a3b 0xf60949f30845bc5907f445ac0902bb9b04459d043af4458c8226994e5ac5ed902b988af8d0f1c9695415bcb0336452222b694916438d9646f1024eb911570ebb6c94b249d112a45ab7cabca8859e0e79e046f152c8895a555288a2475ace681a94e49717d43566d5945489504085c371a1d264a32843e4712444a29dab9021a0 0x60a4f18162c8138b028c2f409a08849e8b0a11c7a49326d5a2395ea0263d2cd076d468724d5a4e4544051a0bd026182e50161c160c0d24913e5db50c9daac16216e1ba36e15fd5b1e41daa8026f51665245903d4de294c1275ca964d908b51bf74aa0af6f11d629a1811bc54b22256955e2164286ae2fb36adf2b28a912a0810 0xfe9a2a6aa84a087c02820b360a6ca58a964a159c8220e8dda049d8a133d25529845244619dea76a9baad5a98e8312bf181f2ad90d169f0bd52e98257a88e3d2491d528d762908f391430126ad2a47a200bd1c8b4122e6471e731c94304b01ab4160c92230ceb53b5582c42d945850bbab86ec982458058f04ff0b401876a846b 0x2d148c9862118f4003494dd545548e2f5f68bb34462c92264d06f245e6ae0022aa461c460c1fec8bf9e4400455429182959f1f0b36ec905971e2a164ce2787c22f621bc925275b18e0c6c99004c9569f1c1d60301a6a45dc6a2a2aa6ea8c479817234c921c8bd8320285802b39885b86f5b006057f2509e42009bd4084ca3281 0x694859600208f5f0009cddf1be45ca962a26a46953c51159c5548059655e9577535546246434c3e254188692c862d02c9952f88b08857711972089bb4619daacbab88e9aaa1293f562075aa54f19996f9d6c868b4f8b05b0992b6648bcd425d4261009749c0d350a08aa9baa3129379817234c3e05c8dd524876a842b1d0ad32 0x3ea97c77d492066fa166c997ea9d1d276a88551f903688cf82d1930119b4ecdc91b2a3908bedf22f94b6546953c52557f55f14a2f32002025b95df2b153052cfc2c98841349151c7087db352959e5719d9b5688a5ac7302316102ad52c50c3dd60c8968167c11ec50a30f7d03c65403bd54856081897550c818891549140822) (l 0x36e90018fee901add8c17b6a0fb82a874a32815a600203ea8fcb82176220858366adf446bc065c00ed4ad5b71037318958edb2356465e1476d95f42851b6b6325838097250eb134000eac980021f4a09a48b9400417808a8ea68fa38e19b26bb3b641148d5bf4469c468c5f2f3a82d39a75135234a9e212abfaaf8a626c687dd 0x3c08467d286ca30146551d67948ca86ca46fc34aa8874a06900c1a50f82e1aaabe074a29fe033a129c95d724601795a7c8051e8c8a00da4004669593131d6bf2376236e507f8e574110448a900b2ba6011a1a97421cc5d8f4a112515265bcb1e909578559651a1d7e5471d7f5085ec811b304fe6e2b8690a3848a15880db50d5 0x8574003d4c30b3e6ed6380b56a807425dd71c812220a5878c409c520502e049a94b5981884c7160bbae10400a32ce490a07070940674284824378475a3f81b2970bcb484a149af758cf2ad7e17a64c0c42c1735e165a31e9e154a1468709662c54c6d84536380b568551d085fda93f7430411c32468821485c07a508a8ea2c08 0xbe34100a752d691449a36694b9f2d9549510b42ab5fe04fa52b146002696aa60be11a3d7e5471dc341a0dc52057b84472c0e0ac11c7200c707cab7694a02430fab52c0f353d5552f6401a37846e2902bb9d1081c024124b0edd0858c6b4ff8c44166a9d43708a3711372e75a4004ba0490958a59e2acf2a8ca8cb815f62908f2 0x828588eb89b416cc3f20b5eb4c8e5ed553281207ea984ba034036a8e422fc609e0782edd0c6e22ad3e077b40a51223a62d94664a4ab42acd2afca343aeea014a14a244a296ca33252579641b29ce89456c1410e5d326aa24dc8c211cf051e4020d9461740b06760711649b95f03a55a63ea131388a462b7ca9e04d32f8ba1203 0x3e13ac30ba0591eb76aa30772b83eb911e711c81c416ed8e0187baf43ba2414f3960ba08f5f88f4a2255b21641fd4b5da6e22f3e84ef005f020c0eba08f5f88f4ab4cb260409ce45d11e311ebd7a23bec718302dd9bc52c060f07103888dc4546de5afe20feb9f4277b6439905b711db1a1edcf8242315be54f17c5185c1c534 0x19416240fc346ad31457468f3592154571159a508c0ef2cc5e32616bc16cd2b3a0511920a1fa06d60585c7664890188ff82e181b53c08fdb836e7cc2107d0a23ee2fd68e422f990715460ee511c83306d605ae88c06102b788f52c8af3980a6108f99e6100a58067098c1e590c24f0d650368bf50b7e423ce6416dc47bdc1b7 0x2a9daa7ca9e284400514184064210a9da8c4a486c0206e0841d94a35a6d3c43cd7ab4a51c3248562990aca58a490f33d555e74b552f5e80485c146c612080513050f7404a51213564e81120f07fe068c4729448c8724148140481f868d00c40b47d7306f5138e60b47a98aa5ab34a1181ff4d22416240e26d340a40af4804a14) (l 0x22ed6fa1665d2ba4805c109eab8cf1229a515a33e6fab748544bc22d4815c11dd24f54bb5715c3c560c0053203228a058c01537d45453422d4815890e12428941c1489cbc4a8b90a14e023794567b1943a2ab140640c7dab9e7aa81887555354805dd009717c73d4f0477493d52ed5c6704d3f52ccba574a38e056a4284020a1 0xad8710c401f9bc62144090248ac486950621b6aa9392e83e0a0379441d8c425d46420cd3b8a9aa59974ae984cbb50bd2f2a667d6606216001400310fb536d5c341a0540a81cf66dae2ceed2004a8851720adee1232369d6094fd774162a6b3964a7dab86a2632ca4cfb8490a2507052272f12a06a8df538d77408be7aa8eabdd 0xcbd1a3815a251402b38203e1478572d53f510a84a59ab8bf7d0de54856625343453c8a040675333e240e4ef890af5297155e149302b04962a49091188c4b9090f9c046f28acf310101f0a642580f0a9fab2794042e2f8e609a84ba9a38e41a904a5997ab01c10a029650c51484408350a011a7537d4342049c34a53c61f8a7a2 0x2ccbe518c243201660fb1c2385e6fab64de5a68e96daa4855715030a9281591688152115215ea512372e2abc2e2ceed200428c97926056012c54919892122f09030568f448accfa9a1089ed4a9251f5cc152503ff1e4e974d06206a8c15e9951e90556f923e8c9d962afb0df5485571570845a02049447e92caad52c91383e1b 0xc9e21f82014fc547d7306f52aaad2a966602c65805388a014a1ea1f00231048449398c0cd923f144a327029c4a79ae67f29faa31342640d35114b32fd6222f042872afea290082472692476a69000df56715e6f104800c6ad4936d541754894142f81303e28d09794c8a56875ac8806a69e8468514002a826a1ab2686aa82a61 0x50f65ecd38c8fc4000d14c55081e12bdae5741593188263a8caa22804fc50abc9212472048e61f867d35ca09e60dea55d7bc4e974d002a2a81fe1f0500458252086442392ccc254454a28194d943f1357d923f54d14baab2cbb4492a804e2539154452ccc1590b02a790f83908816a280123144149219e80490dd32a3d05cb07 0x1865da0b6822b930085b6fd10ea5e088500845a95b1864aa4eaed228587204a5482d39bf5ba12f540d64675940a3bec755d82527c8c513510ca52a8a124ca296c6cf4a922ebc40b9f6cd51557b563ac03650fc3c4ec91fcabb2b2cbb44932f48846fa6d0543124b102a850eb42110250b16f18a16812528822afaa0600ae7e56 0x6ed69e43378106a969d4263a66b4e2350482610d3023558378260b19df2008852b80a82cd4308a716f04c0494c0110a5701026c600668a9958ace97a826dd2ac6ad72a68a8e3a0622012174c2578060210456e95635579c927983510a5aad5aac61963d4a64e90d419ea07ec94af7aa6a05cf1e8822f134b16c61a0adcaac4a7) (l 0x9846bc34307d8cef97828a34215ba558d7bf4aebcc874ba6831162ca646a1d208088d53414414952926377aa6a05cf004f4589c988c8f2cccbdf5c7494e22991a861006ec28b92a54a546ad3c784bc14d52abafe0224be7c94b250d763092d8d150cccadba558d69d5dfa159cd414c8404e90cad8f1b24ae4eb4a951005d7338 0x19801b78ab2ac4433fc9af048a462d6ab22b2b093392a54080d3d257e401e421233761ba6ed564538c52d5a94c9d21a833d52a5101199b67046a8f3b10505df0b0a7d0058f3b0bbeb2046af8414fc3401e8cb9fc4e4c4647d3c88d524901bb4c059920bae3a4a7114c9c2f350fd040d85db254a5921ab3409e3c249808d5ac02 0x9fb08a9628b5b06934258b8502f390a52982d1b434caf8393591eaec01e43c40da8008f295309358ce50a8962916a4628cc128bd2884a4529953756414d1f72156855abd34066da0127c6d4a87074c083b00790f1036a01401e4812a66a7e501e58006a60bc674d0207071d7c6010c046280db348e1b9458f82494bc56619a18 0xa94d1f4dd40211b1e9bb547562f77d5482d7ab5caecab24a091494ea7991aa81fc6da03826874c337600921e35041d4a2c7c7940cea60cc079006de2acaa8135307867f9f8ad802f192c4d6aa9895ad593a75021f0810381a6a19b8ebe3198018e519ce83aa0739918a036cd2378ab2ab86e492d6686058352b8194cc2849bcf 0x31980185070556a538db1526bcb279a74adaa825b252e7cd254c15da4488995e35352e161dd14f179231898a17bc010cc66006719442f58040306517294972bd43416182461022a153c529549454dd5d2b20939a6876c92a4062160b9b18a107894ac011144a2c48b5d4116da12ba09728b5c8692a48faf102a153a54f15ca55 0x72e17cc91bb47610c0b1facca3000318a5a22ab9a18ad2294ebc457901c0004c54a7485abb98315029ff2510957b2181a6a4a0dd14c557f54fd4d1fc8b10b66c28663300201b82ab529c6d3299fe49fc49ec56177453a42d5dcc18a814ff7a0b924c164a5ec5417419c1277373e98af44d354fd5955347c1e50c1231cc520043 0xf55afda556cd49af70d56c538cd2dbaa80aa12a26a016d1444024524a4dbc18405ff035f1a8a85306bc544a3cbc3a64a11a251607be3f4cab85fb32ce301a447c910f63958b530b6cad9aae601e748ce40a6c48a29d788a5546a1d43f44f86ea0708dba62a0e02fb894386ac1ef2a13a8071bca44811a4d17e060f7213a87113 0xd410b63e0121b4a19d40f19450e8014298611aa895f8e8d8c5183e034295c47cab2cdb22202415335c2901870d7161074e122a6d72bb010146809eab5f9ca830589a5a807e04806071a87f003132543d060312086aca74a1b4c91009033a81e32e802400645054cc308d544afc0c1e59a2014901870120e9c2454dd8080a3404) (l 0x1048885054223114c5ee39e8d8d571156d538b6aa6a1fc0607218a482caa8d43a87e89f0dd40e21ff26950f451929b14e8f44a1b4c911350121b4a19b909d43889b970be648dda3b02a13a8071bca4489a2fc231e29651d66482b208a0a9846834746c628c1e6a1fc060b218b50094b90f4180c172c48229d1e8aa34d32444 0x46d0d72a68bf04da8664a8d522048880340b0410ec114587892a6a0b213e2680700e0cf83d2e91bf1687eaa1ea48af114848b40640c1e95848a0ad60b5129f214873507d3454cd618494ae8a12a8600286633003741570518ccffa912180d02c043001403fca28a163c31ba0ab82ad7eda2bbea296cd5e7850a9882ad6050516 0xa5665412013502022990829983a4a951b6a9aa96482eb99c7929c65a790cde9f2aec340fea824f211adedb0b454f24556a545924d56921528cff04dc555b959a520551c75d89f2b7e9b225489539395014e70969e248afe2c75b9486870ce0236629ac6676fc744cab24aa129e5b6565d4028524d14b4061339298e216a14a8b 0x3554e9e3505496500f6e3aae0adbabc4a58ab70ab578663314554653a6ab9aa259c50882402952ed94675441ea25564b5061f7802a1536549d6a64e524cbcdc0b04d952752957102e7dcb4186c16fb18408e6b5fa86a4e284db73483a41e6d08729554c830b936549d5e3e21292c1519481a055e770d426b92557f55b7566d59 0x869bf78b9ca80f292f517a40821a8b9fcb47d12e5e40b25491acfa952bbef42a7409a70a9ba86237986d854a255e721571548b70a190882545550946300806a95a6c09620e8822bc6552d4eaa64303655375079204a9d7949e30e84ea94a98552c541efa810f86e142e984af71d570514d03719c3a481030bbca49ba83c8d954 0x26ac1a30b341e409012b3254ea12c041700f0532795b756454d67f35216a880444d5250dcc4680174972f21012a5490a51dea948df991fd1b26a318041227fb94ab9aa85bb51488433882aa1062b357e972f21e628084f2e582a07d002232a09b92ab92a65bd56e9442195194120ea0bb60c4e4b925e8794870313bc81029020 0xc4f021eca543571d6e62aeaab16f15e7508864a837aa502048e4963bb8210a85acc652a9a82c09618aa42e2a640f0532794d67240810de167da2a65552e9d12bf156a4fad5291bf6c55ba57954022d6eb2aecbe5218f22c95d88af6a5412647a74a85667ec49f1111a04b9790f3112b716c50e6a024385433809e6af08880341 0x783812fe8174ec2545e726c085a863b2d1fe7134404183cd2c381508a0574d3406373b0938481c849f0d2063312cb1cabc81208d027805d1a404f9c14ea2501060f429472e2e74f1402541b9f3cd4a5ed0deabd0b89f9a8924e6aaeca3189fe50228c221910bb2abcaae5c156f9483851c8418bc396013484fa8c58a69a20249))
(n (l 0xd49d533fd602468b28b0ccc63671563048e4824928bb6abdab9eabc2b80a10bb46bd1b30a71b270c12d331c4c111a831f9345f803b6146cb3f86091a2ab99b36adfa8b00d0b180493d1b2eac16c1e72259edf11a5a16a1e20094a93d516bf210d618cc86aa16ad802a7968f439444491a4b90637798948f395278a4821abf3d2 0x5ad51394b8853a979544b6388c2861376693f516b43d4325845556224d030aa47922830487a4616cc2fe8e040baf197400d14c300d44afc0c1f8986472bbe4b7c22a24d030aa47922830487aaad20cf29d989a8090e047328660112b70dc35321c96d98ac3409fe59a2025ae0c86958183d3986090749faa7ca0f31e1529736f 0x924e3189d857aa1c0751028a804e3160a192f41026e32f3a92acae5471c33630e5aab538ca307ba43954aa566068edcb5e014746b792e70c7e582af0ac828bdc383a7a9a011f193496413a9d21caa4b8ca0f9a1bf05274f0906671272d78097465c923581d632d22b20802da59ea12c5eee2fb80adfabd4a58ab8cee2a972ba 0x89619d3a96255794de54b1402e82f46bcab32a71b46ae595786097d897b922c0ed92f30ebb6c81a12745222b950a45a2ae4193c5aaea68d2d968a4d25904ead08b6a8e3e0c25de0c90383992e89385aa87e834168b2918151c76fd5ea564112eb255c5ee19b8a9cb433060f7195c5f6755a407a92d42e030f8b05d4861b05be 0x1c089ad209c375a04d6912a60bd25e100ed8680f9960501a6179c45a25fe16851aa3ca61254dc3800c997574dd80a0878643e36d053101550a6e559023cbdf2b18cbad60d0bc797788d3574b32051ad347ad44d58bdcb95198e2fae43d5234bc9a00c667a2942e884b0aabce9a053808e338a82b94a4514e022bfe6184032bbf 0x6b2411422532a4e40c2f51268aa02ae478a40c0e74d544fd8d6e7d627f8e493051cd3daa6ea9b8630223e60051d50b2ead93503e06aa890d3201615c999a12a1f03298d347d5120c48c94cb0808be9a9f922ab38a6dddcd42968fafa062b6401a03e1a63111261004548751401228063311b758555f513562f778153438be632 0x110fcac0acd09969979307356a0339c4a7e289c0cb61010e884147ea8049405949e2a5486e214d4e5829432bb7437e8f650ca7abbb1061eca6c0ac00d604c86a2dd8270fc59500718418033bc0c6f04c00112358d83b17432c651052b96b3a0442d2aa9299fe4c0c1a7faa948558b04dc757854d35711465554158e5b1809dc8 0xab203115324b008074a86670c0ef7a867c2d1bf6614a220a0f02027e8270aac331898797970cbe058812bc8a01206768d79044c5566023f2a489d0cfe29b98a22136554d503088d8af82b10a29a282b14e754d5483eb277957a500395816c6722bd4a41a42bb93341f4a051300e88b154e547b44c2ce17e6282d187d56196e46) (l 0x13fc9401fe5969963aeaf558a089eba6754f7524820a02058295ea1624e40c2f51280aa02ae478a3a558c7cc33fcd3d8d6ec509899dc538c6b56c95565031c1370cc87003d032216b0428798aaddab82a0206349d55e73757237355ce574545171bd557530a26b22820b0a48a6ea948a963834cc7fa40b09c2a06212c9c0a94 0xd93e03b4a19bc7faa78b0a29b86313a0442b8aab299fef4ab12acd29c649085c080180b0a42b40a9d008160ad319c0d5a9ab2e13c2804e8582d35926ad229f013fc944667d610b9640c5c4941d471534c3c54b8471dc45a850440cd6675493248040b050b0a42b40a9d008160ad319c0d5a9ab2e13c2804e8582d35926ad229f 0x58295ea6e20cb61383a27e882aca4f150cafbb148551d5065a8cab4677e26e1a8ebbb1061eca6c0ac28d604c1692c1626131b2284c8a5ad6481ef28c5461520c020562521478d81bb6a81e06173512600205828ca84e3f410372a1ce5d7376290aa3aa0cb51c2aa55a262e33bea948dfaa4ae22991f07372222b09a8347b9482 0xb4d60900ddb540f1b91315acd2b3e6478677474a360c48556110146056684cb10e7619de81a9fea78a9d2a6e18c4e8ee5088f98b9aa0a4933fc10454ac90a8e4caca5a834b2051264e61501fb681408160aa914756615d25902646507d902642a94f2561a7586730244e830b931f160a397b95ef5541406735109cef53f42d8 0x81ab53565c2785009d0b05a6b24d5a4513fcd9f7d8762a23ed325c238e45276d4025ff099b9f257894eb57914f81288ccfac21773d400f40c529cad64ea084ab0cb76314b61814705266c3aaceae1128260248040b050b1e901a0673222a4ccd1b28395a21d1204a9d65c2d428126264cbc9d372262a88ac1c0683a274881297 0x2111f6694217ad51c0a992867b1f9e9eabbcdb1d40d649979bca582d26e2acaa9411304092a933b2bfefb0f853e55325221750990ef1560b3f496a9621691742c10384495713381515529552b5bab105d9d559d40c0102c1511f62807277142c0469eaed09709e13a57a140e4f02a3c0206a224d5e752ab6e153a0102c15a633 0x1509daaac2686267e54c334c8c2a2ab6a854a8048c069c039ff1f623c3ad4ec5791461702058295ea110ccd82902b2b642a0e254ad6283203a89902401c3007628c2e010734b5413471df3562d4f6495acd86402b2c86ec28d60150582c4cef1330a990dc5e1a5581034aceb5d910cae199c3039f0af8abbcaf4ab12a7180ce2 0x5e45185c2201aae5263e1a2cb10e65f6d250f69011ef00a474c9b02b2b659520806329c4a95ac50640a9a64610270645eca5e5d7054a001a03882a98033bc731108e38641270aa4aa1a1cafff85a37e01aae5263eb13d841a0d5c2b2019fc5c7d6e990344a95ab18a712b10af0abecac0556522b65140e254e15c45323e6c0ac) (l 0x290e89a5ab74ab0f856654067040e11255c4e4b452aa56aceab0ea49acea060083b0a582858447c4308eb9401a589eda4a01a2ded2023ca456ca281cca9b2bc0e993605665482018ca712a56ac81530cd32048043609135500d7b2931fae109c03882a89c1917b297975c152800680e20aa8cbbf42ad295c28e677934723c3ad 0xd5c546b04ab2ad99c48c0ca99c1a6a1a5c5179f0d989ea964a39a26a60cbcd2852d64ff9eda86b54d355ad0c92b2bfd4334264a1a4d363df5ef2c90e7a38174ada2dcf5e8fd21eae9401024aa1a1caff9bcacb2807dd55914f5bb508eac62868f3ec269eadd5c8f617ba9a2553d5a2cf57f7128462d5965ea0b11864941c14c5 0x272af817615c82c110aa479108b35990116cae47d2857e88fa2ead72960a98a67d40df1c85721cd1c7628ef284656a6606a2ca101c9e250d362c14955ae97c094af7a5421da59e76a9dcadd29f0d984a00210ba76ac1208835285149ab8be26282c1baaa128448dd1ac932fc01d6a392199c82cb8110a012cd5d05145c715003 0x15b151a1e98292a6801225ea4d7cd6f9688c2fc9444a9c424b6c660099b094a55484d6cbb1c37f2139ea95baec5615b2147e02a6aee2ba0a9e27cb0b2b62a343a2814f743e0af8ab68a033966af6aba0a28bbd6ac5ab38a718e2a10b9f6a58295c82c1a4a5a2ae10e44d17a84c8778e0795c8fb5708cc1f601812dcb052cd606 0x67efcc2c8956414d45f81258f90a12fc5370dc52faa8a82cd4bd53712283b5435594afd910caef9a857e9daba2a1a9d0aa86a3003b0d3e143c122745d9672334505624c92a8549518a7e3a855455da2fe510cde5615b242aa4d8cbb214f73d444d941e71002da59e6a6d31f365586f02b86ff015354055dc574153c4f961656d 0x83419a4526fe26f63554e21859377264ee07b1cac52bc6acc2b057484b754d3d50cd326582f56bb4cc0084c2a00901cae91dca8a147f0d362c14b352c54331832f84e0809981373082bc844dbd480634d960b16c50e2263c024c829c4f252a414d585523c9b583e2d5ef5880c1d2959a05d8940021367117edfad3004d1c70d4 0xf45e08d7dc7e998f8210e609c203908e396035b6047f661abc257ba2853cd81608857794431c5548f08d3b54b8c0a86140a28aabb214574500414cbe66c0b01195a87445d2a08acc2b446aecc05f00a3a35be3a51b08279aa02a8d2741645bb4ada28d0e5c035784af2214b356c55d051c5451734d6b84ab00355ca4c7d627b0 0xe557c1590538e732d150c0070da8253281035b9c629cb61a450c164a662a0697a94c418c428e68e75054e0cbcf21a3d5910c5f7106b32b5ccc7495da9c2330f755c8b916d1f2c49f76940c0e2aa2faa2ac72b846615d203038a896e4e1ccc2d1593830e455843a3e942bf66d589524d6952c14b352c544029a862f5d8b7aa9ab) (l 0x9335b0032166c620c8c5a086e231b5019f1a12668321406311062d72160b3aa0a23253021561bd0843e2ac8a9c60f00350b8c408e43602a4a010a3e175682705b5d78835b94e5d80e42705a0745138f314902022835fa6e05c901138b5a071d20de01348fb280cff0a55146d5256212d80a7aa648f30d760cab0de842103003d 0xe5579c083249acbd50786a2a1859026a88546870a85ca974a860d4501081b86edfaad5e5176d5b47c6510380247595a874ccb8496094c3515aa0e69581286a04e5c197c3c765573b008a794b40190a2d8a44e4c191f008a7e5753078120035880cb0348cd4c2a0a066df8522876af9428b088f809001903ec52baeaaaac95884 0x38c1e3255e70683aa2746f80aaa9a8a8629328365964292b10ab246871df6217d82527fb34ad360af5139f443f1da127c08da3088a6602101b1d03f84c3d552a50c0293016b343001c42a394d15037e15f656594e364b86eb1acff8186c30b46d0ea29444e8aaa907a6350cb9e508a139b1e2aaaa894090c92acaa018084d15b 0x4a0911ca339d3557695eb57d9596538e2150f36c9579cdbd980a4ebcb47d668609d58dad9b3b363719852be45b1271941820aa8a066dfc500988f8d05281a0c08d20b075d481ff8905dee32830413f52aab61bd6a1478272e43c9c04e9cab3c2e81a2b0a0f382030388322dcc00a62a3551422191084800d734d15eb57d95965 0x119ea0cac6e6c32f276e19bfe541878e8269068b3ac724adfbbaa513eb70bc8a8520412bab23a571930cc5a44b5518569030198e08bd29a3f39994b9812556881b3c911dd528b8468f6d13a2a007bbca9ea8240231844d6581809984a5e11a2f0a6aa8087f149d980209cb8aa2846a30cadc10a589b01143d552a514b86e5178 0x57913c322c9c1a2a5512667cab8c067c765b868f6013a95040ca1d81b5dc832ae4d522a9ccd94130c83f99ea4efcdc019382ff1d0e9a0d122ab3adda556fc814ffa92c019ddd57055b44e8a945e451a1dac549540a70c959a2205a6c995f272b0b84b040f0da6f9d4d5a0ca5036a10626268fe144eec113e65a620b83b2734d 0x60331c117a5347da200cf39994b9803679204a0d00037c036c177e4c4586f293cf4e04717421317d802899b32b02a860eaa20b86f2d7ca7022c2796278e2a5d78081f6e1a39ccbd52753e2a5148e006993342113a95040ca03fe735e0050cf50577f2a0c3c741349d341a2ceb665605556fd575d15047705fe8b0cc57c82e72 0xbfa4cd09fe1913344f7df4a27b6d908128445f15755347dba14000da224408cad4a92844da84f5cd1a6683206db13d3044f9969882e0ec36549a4861e653c5268a0b50af656fcfb52657d08724343bc400f048453f50c8c6efab86aaf3884f2b1fa8559052d43b6ae94586f29bc80a2aeb1d34641a7a2c3316912d5461022ad2) (l 0x947462573d41a79bdb1ef633f822a500e8e68ff207817d2145b7408c0676889025148e03d48928f5b4cc3213eb40fe8422752a093ef06501febc006b9d346ca93e73280280ca1d81ea0dae28be406ca93537074d0688d9527c6828ee29bbb1d0417a9a06bd62019cfb526506cb7d09e651a1f261c0b23a088afaab8d90333e94 0x903de6202c4eba02801311f52b01041e041d65f0aafd3aa8254c90221f88224909d441a231007208d5bfc50f1003e220183c549fb82ff7595785298e32321c6e058cb90f318041b77440d641c0a191162eaa6f2028aca93f32ac4cd0854d522c8284fbc3b200c0cfe6d2cce8c20c9051355110764663822f8ac4aa6aa0a22c1d 0x18c4c5a129b43fac424ec20dbe1b50848c3ffad2a7e0219e6a60f24041afcfa2c1e99e394498023687f58849d841b7c36a109187ff5a445d82df85acd0c006e1b9f4a76004286aa1281c8fd57d5467f04b1404c9fd835d912802a02aac37a6cc2104a000f18d22a728461280284893d0506b9602b02aa6a463254337be44ff89 0x40b578837b8a038a018fcf4511d2a13067f0de69c1f6201f7f720dde720453300a65979c8b21ab0ec160b1b453ed59750dd63f14fd5af1368a0b0267daaf4422ec86f4fbc373931f9c160afb1390229ac20acd779cc532cbc9ff81ddf759b0eaa3a22ee62982a80aad5e1b8c517032990a802bf2b59984a1210c00667fb86e46 0xfda010957cb53f8d9e24c3f55f852bd7de8eff58511ef100301d2a130a07837999e4e04b138e9c8114cc080add42cbd5877d15ca0703117e1bfc550262569a45036e56bcdd52f0150046b4b413c211d2a8a360fd544d4dadd3458662939c0dd75e201d110fb97d6ad01e582bb058bc35a5a09e108e898f5514fd57e1437d8881 0x6d57914d1f81950054055f9509001eb07694f35ad5fa533fdcc53055af55cd6afd4c1e085b58b14a43560656d1424330a1c2c071a1501bdac50cc38389f740541c700f6c16013b00227320b50d54254f14a0b94af5cdd5533d42cb254337bf6aaa29faa6feca09808f040e74f2622c33067a85957592de57a861011fad3ef477 0xfaac4a9143ed43898387bed422ec86f4fbec1501b82c6d1437599751a36250fb505877a03ee22850bc50ad800e0dc0fe509d201ee29801d1102846283e5b80b204503aaa7f0d2eeb361c6770101bec19ec7e78f5b021f6226104c6255b2e0441c4c1c3df6abd108bb21bd3efb05094713c6770717e08a0d931ff28d22cf83755 0x49870dc808ccc47c682940579100806e2a22aa7ab60b11229e50fd528b6797510057e5424006a12f268241ea90058195ac50cc38389f74055b45090cc2870b01c68541cf128192704d02b091eca50cc98f998f37a823ca206680a9de998536d5a150380e7c0fe0101bc041d88f89e2baaa1c5c250985e5036d9140981b1d03f9) (l 0x88723171e8328c2ec1810b091f6a89b4cac7a864fa5c59071f263f37a823db41440ca9ea832bfca30ba22f4d2168da1e15288092262dc838eca203c2204032a72871b0f7b12fc6777fd60aca1f01bdd153295b455918c21e03c40d6af7f57a6350cb8215caa6a39988804115fd554958a1287cd64250dccda94c418112575c3 0x405955148231805a552876499f1872b383eda062ca212800c12ae6a9a43619b25151a562d20b56d0f0ac4c2888a094418a4631061429871aab082d450f4155065185d83021f1b680191444155b305a825117c587e2b4cb4d20e4e838eca203ca40444b73102d0a62aaada062de15898511140240e4e3111316e41c765101fb82 0xe2b5593084a5f28c65681b01c5ca9fad4a132f94632b40d881109419ddba05860bb0d378bdb124524d82c98521b20a4d79d4a8b23a2288e1d88e8a1fa3a232a8b2d217c523d6a512b0990963604748ca9b5a2c60bb4833b8a6ee2b86e982b444809117f533fdb0510ccef7454c2f52b62b02aad5ed32847981a360990a8d0739 0x64f152050e660e5e8e86f246572622c815558f2f90645a958a5f0eea145b74ba89c2abcad2240a1ccc511c1cbd1d0de48cae4c45902aab1f39b86ed82a60a01b44480911485c0ca2184a0646f14ff4b52b4ea7cab44a49b00a76125593d0060a6cd1f129db1aad161fe9bc536b5a9524569d53056e15a2524d8053b0922b00ad 0xa508d6af08ca0388c6d955d4b219a8f2abd4734fc5073f3dc5995315ed809a129912547ec349eaa27f9a249825289e458191621607fd1fdeab039b9b454b0cc2a2abe902308aacae9af66d1e5526ab9a7e2839da70024b14aeb2af6c04d094b0d2f6a904daf905a28ad222c0e6e6cd52c32ea8a2b27d202555528968f0892026 0x70073b375acea992f340489436b68158683a3882cf332d4735cd4556d5562dc37001d17560d4ec47cd91f4a76114536d8ed81d0c082349001b571930cc40caac7894261306a8baa30a500028a25ed5a40e860411a4800dab8c98662065563e431284c260d51752800900b77d5c3771801b4448856a6097303463999feea29e5f 0xd057f142c2d5f9721e63040c12118a559534ba6c35a0fd56d5620075b44428ae3b9261354382d906617a4cf3664a8aa2ea8b294046127eb1168920eae0ea66711980c81d3c69960665516583d5364d11c604600395a94b5b09074b411e1d1c0802545018a073f3dc59d532593d09400807b681452a6273483d54556dd4936d56 0xc30ca042c240803af83a5a08f75504a91371951a561540d53f95284ec2afd3aa82540815d577976c12622be28628b4aa38bcd0fe54b101f480039883f13a880df445e5e52ea5bd4104c80bf6d62a30b91172da28bf8b1355298061bd561962601000e2cb30346802aaca4c7c14a8eab56adb2fa46e86202c4eba03bc06f75d4) (l 0x1fe48fd40cf98868c3b181e3a3c2dea283c3499f1e600bf7980474d1945f16ef112b3f50e7a3a0a012a51c063145f73d0a028b654d4f07ad0d40c47d4ac04107c2aa22bb688c40589d74077b6cad5aa3aa9aa9883f13a880df9693d4a0379f8a51a9ea5300c30ca267ba6b81c22a81a99d3149ad4c855808119528f16296a530 0x71e61b632eab9bcab0938d7e55ed46300e464a6c1e04895fe125e87cdcdc4381d9c31a4adf5c7eeaf2710d019cb89463244a6e45692b70d2e28bd687ec9da55e3d6270ac450d7feaa9237effa2fcd2f6adb7a0ea9ba220b02d38f30db19455cde2ebaac6b69761444e78eaaf5071ec254ab0e2dbe072903157554d714160310d 0x3f2af19ceae9b6eadb2a4aa51ac8c7b78a1210b56594ef56754ee5579e1a56c9560518c0aa28fe64a80108022a6a09d9ca71518a58051d5034c15077320fe1d242540552304841dbc519cf187436143b59aa53b15a654650871317af2d4dc00a1c0ece18d256e21afe537fecf16c517382c5c055a9eca7d02a371e9ba07962aa 0x4c01cf1cc52263bbaae1b885ce5445d0e57955c2e0259184d7c85f656054535abc3719b7528b00e53c4d086892a26b09a86607a18fef457a0eee210b0a23dd3951003a14734661322354b133cba87e286ff1540981512b47b287772d009911a8928e0232a43fb9178097e3ffc9af28de60d033854377b3312f6affad5ee3a341 0x46e3d37444013a71e61b6334a71afcac1947b3b2a67f83c02089f7e8bc1c03e940e0e737173d4c3c396e03cf587d294771c05a16328703c298039e39fec9da55e3d6270ac450d7feaa9237effa2fcd26e9682ccab9f98669569533ff1ad0d5058b81aa539361e0caff877f196bfa554204b7370fa50ef6380b42c650e0d551e1 0xdb9f20833bcdc4bd1f4ae50434520d0ea87918aab4a947f7fc9da55e3d637fe15a678b9d382a536c66958155f94cff49975038188bfccdd250a8b710e010bfd4099aebc16a57ae0b39fe2a600704241067708b0791d269384eda3ab7e0073fb48379041113989cf59b821b3807ac67002086bf94dffb3c5b1064ae53e54fa05 0x92e09180f10b500e9c062336c5cdea57e1604577d4cff33bd0a579d662b12ba0bc96887c38ada2935e4170d413a90efe32d7f4aa84096e6e1f6a1dec7025239d0fc064b1292f0ab1ac76a0110c3303d302a0976556e57d15f557e140e59ca4d2709db4756fc0444e621e13709e19c26bffb4837aec8d019c5ab38b3284f15452 0x230ba648d759001e2c21f910a7d149b12feafa972e100ef5b10525c012926500070a4795d52916199e2b4affd78f598aa029d2e5058521c682ce2786b156843835d7fc54c1df53fbd6e2e0038011ce53471d1456bd3f0b022fec9da55e3d6270ac450d7feaa9237effa2fcd306a9ba5a0b42f9867156b50f0657fd0951c82c22) (l 0xb510c5394ccff87d513073d17500daf431a1aaf5299def5ad2611526bc22dbaacaae32b0ca212cf0542000b7845695de58414b320db6214a722a286d5515544cc61f4a8a238029800758e914264425437b8880797079300033dc78e1c092968148ffd078f441eefa9c8a298ac2888a01cf0ede90064a0f1610fd6350e462e3cf 0xfe1d22216c687caf4003c77fa62b1014950c0e1b81040169349c276d1d5bf01113988d04dc388a1a57e106dadf4017d601034181ba6adc7d4693050f3601fffb4837d9cf3d278008f4282437d833e7f2854079eb0da53409f1df5208072ce00420856816149f2e0b4b171cb353f94fa0546e3d37564204c1e538f30db17338df 0xa8103695487378481df530b100711bf540143d7a1ef14d0e418024d87015e8a538eff880528c1d022d4653f5545783d4672a2499ed2023d2958a9e70561440cd142456350206d2a1aaf52a90e0e384000879280657a001e3bfd3158803eeda0f9701eac232da0ac13a498ac28a1e9c6f287a309eeee20f3e25bcaf47fa800f1d 0x5151130026da8c58a6f829440cd1421ca8c2b68b0fa838e01a1c0217fa82a705a95eb71707f8a9801c1c856ac84099fca1501e7ac00263409f1df5208d960701659c6d88e7ec672ef2314d1754616536bd525fb587d5ee533bc8815889014b314af14ab263e150de371e1e1df5208b02a28a602983c290e522a79c1588a122b1 0xc374bf04a3bb02a9da240dc38786a8b32a451758415fb581d61f582b287c617a4bc6a8e7c542902b1ca0a0f3996002c026da8a68a122acabbea88788db21bf236e17d741daf491faaa2b87b703bb1dfe542918076fc2067f18ce52fc006c5c3d3e83d9bce260800b8fd5319281eab02a1c0a4e4294af6e3ca5d9cc5296e8cd67 0x1ee18ccb0150a86585b0f22a1cffd65858d5381b3ef9ac5de5222a0ac150008d130e6da95f63a2888a0a658a638347b883e58a61998f6cbb11435ffca6ffc3e3be04963854a600f03e19ee07bf00e9cc50477322b25374800f96e054002676501c17df82d4af521c5c03c002676501c521c1620c1701eecb705ff6c156c4c8b2 0x7204544e020a7181eb2300e55f806a82d7018b8a00b51c1014a7c0095560042ef401d49400ca45005521002284800d5e84012b9ea00af4c0017d27e4725f129b6f48e6bc24f2f65765e8b8abc9438523ff41e3d1078ac2a19605414445039c2c3a80987b326083df8a6b9cc599114d3000314cf28e932735bc3e19ba41e5c9c 0x53eb0dd4a7b8365f801aa874f068a19dc19aa280c94a2062a53cc18281e82f58e905cb3902d529de0b14a7582b5fe9054b370295d98142ec409d5a004ca0bec12a8308245065046b1b022597010ac888205e280fa94e703ca538c0eaac5838aef01b55880d2c85832a9901852300ba95c8165f5d02aaab014529be04d654024a))
(n (l 0x697304a57c36affa9bc1211540f9e3ffc35394af068550a87834f94af143c12120068542c177b54049222954a2e78ccac49920c02425b89d2485a8db8714cb62428c8f14d4770dd639528c3c48ea0ca944a22a8267088a541c21a9503084a53fc20ac1aa20284a83f53c507ca53ec1ea9400f17e641dac6e83a5035072ac5038 0x80c596c485191eaef8a7a15884619aa65a58ed43a0c3e1cac5ca3f6cd0f26bc1a00270b07b06e17b5121076b094a760e6dc2d20a0aa872aeb2ba6a31828a677b86b24ac94b26a81ea0da80ca093f04962adc079818b87b9592151c3eb9c650695da4a94122dc07922a8b86e1d2a52b11545b1177ffa8084518780fa697d43850 0x781fba700a2c670e2887b0ce065e0a56a887a5aa29aa4031f2f806c8242489bc2a2626b6c95a28d935aa242c0cdc160ac278e98d50689d2b58a2421811a4161232903e6e083630dc3960ac2358ac6a8027034048f611d4c622ef48af6a2526e169050f0e9a8c60a2a21e094e826a9a415821edee079379c8905025a818bc1800 0xa1eac232da014bce50b60108f15487648f82729e0ce00499549af5c0ed26fd4cef519712eea2a519fedc3a9ea1ca852a81001602022cb0b19875cdcb37aad0ab4ace6a30bb6ca1d2838a03a807c206802115026b6c0008d50213547269056002b454f3883002c1a07d7151b3dc1582e0345902a2e0414c774b15a959697304a5 0x4e53c19c473d625c4bba8a9467fc68ab620876967935eb825399570333bf62549c95ae26aa5652523c3ddb105928902d80477182b6ea11ace43ef83ed90e15232809ca7c4f06711cf8d1672f813c19c72815a443ddc5242d8f5c0486d8826a02729f13c19c473cb6018f270208547d182a21e31ac8d5df2089f082460a887aa2 0x8fa58adc38b4cb1616a9b81ea28020695a866e59b16445648a6a99cfb41ff52b90cd6381015402560802f152b4e6cb564a119023b0a8dba846a122c15943e00bc3fed4025ab4d68829f0367f684e693047739a4d1c7b2d08cbc04152721f7c1f6cb421c4e693b2d08c9c3f8ad2bffb154540203c0211e2a90e151923e06e9768 0x17392a6ad5012514954171a9aa9594a1ef0785b1ce4a9ab5404946320287ca4d7808b2194953a49ea1f4c518789394321029533145f6627356a235765aaed25ea2320781ea820ab1a832a0f2c98b18a8253e490a54bcb519d5a41386eb41305e92f081f8d6412e526b4e145407c247c2b1910f0d1e81ac504552e58982a19c44 0x8abb89114dc03f3bb35e2428821ac3c396e036a1813254cd5730fd671594d487473ff2f187444c21526becc423267d53152a82e2ca40f148f739146c92d6280b356c5cf55516c23569e0ce026ad7a836bb17751528cff0f942e501565204a87ea10a801e01cd6b05afc6535941468f93d4426778a4aa6a6aa565287bc5c33ca0) (l 0xd783ab6880d036c9c564c5473ce9d93de746d8855c0eca836a31847f2f1b38a3961fa842b173d1cfe125e843408a8b9c7cdc84e237fe870d845ba2cfee82e6f80fe6ff957840821a6fdc3f598167154d945ceeeaf3095b826a0987ef036aee284402484444fc1dc41fac1e23415e1b80447766522200c836adb2ce2863187eb3 0xfadec2520889cc4196d8a1a39ec42ae090826bf92dd21c2c9b0bf741feceeaf30b9826d7ab6073933aaee234b6e162aecfb04409f032db3cf538aa39fff2621570026a95b836b298c6ee2b604ad258abd59a24b959c578d425fc800a042826b1da127c220e2842aaf3d7810d0229bf70fe60fde4d935ea88a0fee6e01f9de9ec 0x514c1c59b160c5fcca8b1529f40536633ca6eeaa328cef1a3ca8606011016355185e515148c40d59854225475498a09271504567b5630df2b5417009a83c2b13aea99a9209314124e2a010fd4215941442347ce2ad90a9b84e5003f1742728d9e75ec2df0cd9c4f0e9abb8a0e2826adf2d2cb4722f497af2d35ead526816c541 0x1b054cd4a824295dff39e10580684d1672520df22984619b840b502143ff8a9fbc023ca7255054484092828b3e2b04b97274113c9bf51c9041452a7694a52aaaa850e150530789a28249c94132a2ca0a9d310418acd5fa52b5420f9630b949c46fffd816c4d141e0543612aaa95bb12a110a8e1aaaa31a019663282801eb8014 0x601f5d55ef540c02182d21dc40c0450194e42f49b25679b321cb8b9c3ad7e566942b7508033244037c00f9401aa80621b7c109424508c128732a2886c94021828e40261a2b7c08c02008cd8001583a33ab5023f5194e61388ac6c018ecb47b3ca542735154733aaf70aa1872e6c58317f288a8b9e5441c00e58a8e9da10a9e69 0x364ae62ca6b0980157d5579003b6905d553941d24c226f1bf4a15560d67c3deaa6aa1c0a763fbc08395df1e00104b762d5b356c97de2e030552aa7201357be1a53eb009e54501bc51f9b952acaa782ff8eb8ce32c1f7011401b97550e8111ef57a14e4364b29aafab1013541d6cdc2954b0100c0d12da493089808a032ec8145 0x5440086a110e812a803f4142717b40e915573bc9f80741d92407bd5f457a15fc594d57d56c96127215ef9d94085a8c5579003b6905d54aa983a3c70aacf85356545147c5a4049cfd22f91bc9c6033e901ef57a1606578d5d458457de0058c56c94022a68e42bdf0d280dfed0021801f81150509c41d27793f00c01d1ef540ce4 0x3eebe18663d51cb8b9e338cb7bd41f700811cb2a4d7955b3740c05b0e837ea98a89d5fd4317d6a99f508e595003e1559cd61359fd451f11d429518806212b11540f9e3ffc5c146e19245a17400d855905de6509e199fcc27cfdea50289920799b046514cacb2baba0a5f136524013a88591527874050060318298e486559056f) (l 0xc05b01658816495521c7ddb42e11f0e5652ac64980f0c59fd9c800561d4015926440008ef50deaa8ae872248082260a64f1a3875594570544006412198f5472e2e79716205921491f2a85f0b6155f1477ea08beebe1d9c802390e4931875041152260a7193cada387559453b362f3b82a20033102c90a48f8242c16c17011bf5 0x2920998a000c13cb3d328aa10401b3e061b9527967a6515420808f5510f030dca93c0cd66515420808f562e78815f05247e165438a21d95b19534bef00050f6e9990800c198e29c3aaca2b6ea09c2c78546388151c78454937c94abb8ab98ab7bda1dbb013dd952ad64c966c0ab67b9efaf7964873d74aa6618ce8d9252ace0 0x44201c8e3ec00be55edfd3240149e8b4aaceba0007186c2ac82ef3284f0ccf88d214aefb742d81813384d67f50596575e896f58bae11c92a1d09af4e5402dbaba2b2c29542f82e1a7505f61accc92b28a630401ac405370e4515d3956e8161c3f6e536cedcae5451051c58ad22bb2a11f0dd95b39326b0b2ccc510b6090484a0 0x89c06a4d7a39f352806f2a923e25a834a11944632085aa19b10391a756e0632575170396252858a49998630b60607450b0aa4796098d568580564b51257b2c22ad4a776e6b439264000ac22cc6b63d4076830d880b0e45c800a0814055e9c259394d9f030152be2a39318daa69d5c3248b4a93c028c8ac22bd522a378781153e 0x801ee52064f4ae2a880905510f7d144099405c40354b0207ceda0f140c240563c91bb8aa20040d8be0a629102e021510f8c32cfeb71cb1081344076d078b70658a225e40a4397173958b7ce85a5387c461587080f1942b060394abfbce5102227369a0ff50d100d5f00209314cc70eb0addca40c9e95c55100e0ac82a887ccaa 0x408584cd4a00782014129a8fa742d2c30cafdabf2b2d2cbca05ecacba1030cb51333c87487041394408c61d5855a884612007b2493ca83e2b76a099d4083e3ffe664208c627876888439264008b31a64a4816c07c0315161967f5118c1a615770194b084612007b6e93c4564c2b388c6154ca586b1401ab7aaf800c198eefa84 0x81b17c4c516c28c02fc03a22727a935eb6acc2b199b14cc71354239403185ea619795bd500dbc5882b361c8022a6294150896b1922dca2cb85ca04a83ab85636384659f511003adcc09a95b11f90117b36e515448d43cedc16c0042af9bd564be403049c458240259af51066abd082f5629d24deaa7aa20ac116cb03440358c9 0xe18c7234d46484676893862fa46efc03a30ca4d7b7eb2eaa36e026df33297110660096088e922455c202a8446d559891b420ec70a118026c5776e8c3a8b2e9fa8581705f13f52a891a879db97ca851b872a28188b55f852a820dcc1252bf02013d81609246e77ecaa7f08df481b8442a8147c7ffbe2a18795487400aa29959f0) (l 0x5521cb32405f143596d6d45ac0c145979e95335c140c380a27283aa11b7ca01a36eb729a4032f2cbea112c8c441d93f56e81605c08c2f89fab728aa246a1e76e5ddd5ca8d12b0eafc2954106e609295f81009e2a90e83850a65f2b2c35f2d940a7e127a935ee1bc6a5188c938c3aa88009e0296071270a2b4ee4106be72a2b46 0x9ea7161d6034c42e04132fa8e49e005bf5981432019859a5af50656c5865f14056e515448d43cedcbb872a126fbabf2a9732d45527514743a2819f14e0616c98d6d594144e508c9af70de4528e0625c0f1120007e8284e28b9fda004365a8be66cea8f71bc15ab588107e99140238029a4a404287eaa1a86050554258881d030 0xe127a91c02db5e0051942466350db694d989d55088d2a8b8b089ea5514741b8149422544afcb11630a4a10e685735592d335f5483f6162a6c1951ae534b8180167946ddad51cb00ee00c95b9f8189703c4010e81929e6034c4a935ece2b10a203c4f3120908b80b302cc2a2120806692b5e4457b48180bbc970e252e2814b700 0xa12ef631136507cd8a8db88433d8088171d85a4a65a7a82366a4d14a6915b589a294d22a4ea8aaa8dbb180c84ab32a801ef7ab02a319061baa866657454436824f538ea09fcf617815b715b33d8004ed0960ac238ea993a66cbae84033b07ed97ee677b50ba026457eb343d8c3bcacc2880e05132cb28948137b95c37a95d050 0x2aab1870d9756e7d9b562544a546a04deb588bd8109612d005b6064e078d48ec9d8df0cef6f0096616e28e288d895107e2b761096108e365261e015cde2d609697853291c014101d985c0878b8cec4714463a18954751b8630dcf93aa252a353d2aa5a651f2287520521c5595545f412aaba90014320ea471c80d97ee2aacca 0xe00ccb02ff4fb00503a4c4b1129e3b009c307017e8e501bcae59b04213c017d119e1b0d7cdc1ae89e5555744844d941f33aa39e2b2b73e406cbf70e155336acccb24aba4a290095c73d824b8895c36a532ec259e99a5bcf18781370b5001068d4aa7a8b05682aed15bf07ab0200286866540a718171312d8472155751d08ea37 0x248ac1fd8853430ee520b84b1f3557bc42bb938101fd8853430ee520ff6b991a0f51003d332ba6663f629963a04954cbc3a4c4b33a860ef6a7b17bc258362804687d5ab4f40c7b04afe28145292aabf2362a5a053c762f054d6a5605fe81d262503bcb65402343fde3d0afe2c3eaa5af90ca1494aaa95cf2385252661c2d8a65 0xa1c2bde4d915eb08477a0be4002aa52d481ffbe0b204f769482558427a086b6a38400cc1b4c3b3e7470f84cb35749892a007aaaaf0a5815e355d4af3a3548a2b4df22ad0c3b9907f0e915e312c75d40299de5fd013b8b775815f152bbee4144a8c85c00c6f68a9a00a62bb61d84b2ad4f9aabdec4a830a11001bad14b0295d77) (l 0x98d62adc374d5b9f60d590535d0949555b118c139555facd0f7b5402099b94621caac402d9ec466a32702e6c4764ec6f8677845995bcb04ac96c7a9ae84a4aaa7a975231c46b02c0c2bee10b64d97b4df0f6ad293d8b020857744965008d0fb78018c0bfc0bfe9e818f6095fc500c6f6857cc216c017c9b28e12a687623aaab2 0xb7d9854031122c0abd2a3785405a50f14124c3b2654550d422581c9a288e6b5ad5005b150ed474085f264e6f0a80b0ae8ada28e016034b2b1c28043a55c9c4802d9be3b6af637321b08ed2f1878133aa210cf602227a82e3b4b5909d5f1570e67574d400f08f182bfe113e7a584991427d802f874084aa457ec2bad6586bf40a 0xdd5895ec0aed41b5419f68ccc7a355d65ab54237695d759b94f2d8bca202ba783921462af29500fd45224afe81fa8182a0010f95b221b4d131e6302a4cc0f96b4045ff489540ef16d5a219b4d131e1f1c360104b4bbd21076317756257da49f0f68c7218c125438c6b14eeac4bf8c15a7516943c56dbd7d57495d35391469512 0x80b0b8e0086b0124910a6408230dea1eff3440d135b78a390c637ea0839a226dd285470dc6051095f34a2ae4a584c080e00e405d648567166602ea49be008bdb0c029bc030cdabbea0ba8e4b452b7ec2a98dfa91055e23938069a1ad4beb91804a10288c07be2c1e55d097e0522c163286f1de51d00b2bc6390e0020979441d 0x83250c1c82c9e0a6361df59d54523a09e3c04ed0e462eeac62aaa2e6c1194de005972f69a263e5d55314cc71b0ac2b86239d560151d1c9e4e03961b666541474aff885f2bbe3a144150378edab5ead8293c20d64a1193c89300ad1eb17ad36ae03ce2a203c78a037f072928c6a22ac464d5c0cb254144088b0928c14aa42cc4a 0x2685244822d128cfb8a81aeec3a0d62d503bc0c060e1501d5998c4ab08a63782aac94b1b7a7cfc35594af6794334129623235e1c2e95abbe5cf8183793ba8a2f2eaa98ae03864ac329e7b105ccc708c740a49e4efa8d0e21998c2abc588ae631dd54b0aa2961f08be49ad8800b4ed346a3178d6350436ebada6898f2e7cc67a8 0x69267968e53792eaa98ae03c16a012c56263c0753410e4a557b3ea052dc0f99940116b2577552c308aaa2926b9526378c12086c5314baea3a1e3506d76c2ecaaa2a6280df7757a34b0c229bc9f572a095cc7d565c7ac4e052ea080504a6bce0b1397656d5038ad0a489294a1168962a1247bd5ba552943b4083d40e444ff1567 0x5238ec0c42c83947215c92c1c0619496504106accca4d78e6219c80cde150154106f4a55518b24906d24f8794473ab51c80cde1597d405553969d58f9406f0306f2795145c73390f0abc6390c8e8703e0258406638b0a091954475909a403588959f578ddd51252a8acf2821b14c52eba8e82c5e7754461a681118607125173e) (l 0xd1f7500868710e1565a600701cf6e8219d2999df4226dbce42e0adeac70aef2fe8392d14f1d22b18aab7f21e66218cd6fc1ab4ea80ab2faa9ca11973f281e15378e03fbc6c55f752a11a2a8808d70a598bd6125a456315a7549a7023621be6d58f9406f5314100768e0382a39010388a89b7ea150aa03ea0f2c20aa2fcc4a654 0x43846d0a623202019e58dd0e00956e8219d2999df4221c867b84ea00dcdb7bbc9e356fe43cccde086335bf06acccb2faa9ca11935fb91ce50005e15089bc9e54517701cf4d9c078f3355947314e503c2a391d039b64a60ab19330a00ec336d682f68b19843595ff1251c0489476a5f163555940598a1f5a10e0533191dab64be 0x86d14c60054246ab3ca8a3f31720282732abfab18a881f4b0bd964c7d22b9ac41701bc67512545c424b28a9e6cf449cc4127aece012c872090b2938e75d26f1b42a81ee482c7314e50005e151c8e808b42a230c14209c35a66142755a0bda10d657fc494703f2d2245f0b2195655a10629c86614cb458fc58ec042812a35a34d 0x4d0af181c0630723c489ac4ae7859ed52d43fecb2f896f1186922cb6113d42348a116854765083cca010af70b2b9be52ca61e9e62c02593c6a3820f4bbe8e0386a392b1496a10de1189c1a356894b258b23870236a825517d6c420bd964c7d22b9ac417331cf6dcf2b2c2904139955fd5147c9e1246c540a3e2b3c2b65801f0d 0xc45f93ee262cb6a09cd0b00288440ba8ad0f7c0d234978937021d56eac4166f044a066da45a7544b5c0d1345687b93c248d928147c967956cb003e1b0daa98c2cd62cce2cc6002e2593a4a415515de258d967a51a144a517109aca4a81ecb263e915cd620b92745687b88db21bc43988bfa2b361c51f04e6657f9423192ce752 0xe477d6c20e80916c434aadc12e3c489ae7c50480422191015ba767c978b141c5c1270b29549545701e8a508c3a51a3c139a5660580565c514e072aaa66a226a8d6a96a11859ecdfade03e8d228f2a107994a155e45e4804b002f16771673001712c9d242312d4d22886f0e046d28bef22800a352c94a2e2155951446d90de21c 0x1b30a17a99de09af2b212a4629020098e28fd1eb99e26518d1e0196d56308a465a0cb02b396956304acc62575200ad9283d403282ca1ffc3ef962bc62b4458a8686bd40a00ded8a8b860bbeb6116d567d5ad565d4743873e2a349d056f09e4f3a848b621a556e0971e253e28240211e4880a1924de2c5072cfe2d8af2936a29e 0x6daacc058c5aae06b80310551a2935e070062e00486aa0079b2a66782766179550e4256950aeace2b3ab23ad00b522c78a30bd58780caa9eb10f63abd3e51618e00c2351876927c3e4553a021dc9d24e5060ab103aa1ebca4782aa9161810e53da523f8a245c3cf1c18b55986c299fe0962d56602aab988a81e387e032cc4a6a) (l 0x40e232b56c5523d12680652495389f0e7295aab71fb594c03583c1b40314b459d75b5520af5c22c354b1c52128ddb4fd3c8aa30876465cb4391877e169c59f967f57815627ad3e51618e33cb2364d450324a46a035577502d4330314395ea823ec43f8da1b4b5128075d503f78d0067470039d716602c5c06daa7df8f0f419fe 0xac7aa51cb6b59a18185c804f2a772818a1ba80cac94261e4210e99049ac447187501959284c3c8421d320922eb761875709d130237419ac0e147e065b823d96559d60a50380edc51783b3117fb923e91ac4015165345d9d56796815a9563d53b52bca90b2a8f4185ddc2085afdc346b9d967559ad4e35147c3c51a3c02190bd6 0xb0b1407106707191bcaaba2f5b90a6e2888320aa430a0e2382c3d8070b15496e4280c419e92c0e00c3d811003e355a6d63b5a9d599526bde555d17adc850a06ca99fee238e6070b15496e4280c419e92c0e00c3d8110d9400ffce9b58ed6a7566544c70c15434f809d02aceaa39fac07e5217e485701c6344da80b0acf2b6752 0x620cf1aad36b1dad4eacca935ef2aae8bd6e42d742d0140281b2a67fb84ee238447362001bc8cf81c2c5390a031067a6d63b5a9d5995131c30550d3e02740ac90aceaa39ed62238131a542902606e7263f60a128e27dd848d725321060a1c2b2cb05282c11163d86d2999e5a0f45748e1d5047d9b4110ee215a02d0019c7967 0x1945140c9a91a9b40c5820a6180606286606a874ad62238131a5429187516504cab94b4784a389ef32bb091ae4a6420236182870a04a1f94a9765960a5058222c7b0da5333cb41e8ae91c01c75411f66d0443b885680b400671e59ec2c501c419f237955745eb7214dc51106415486141c470587b022c40037919f03858a7214 0x205a3beb3ca98601818a06a874aed29e81699711658d950646ea572cf87a87a1084ed29680c15a83c89230f0290060fcd79801df57708216bf4994feb682dac9af9d94617850fcad00a5200399c945a19e45a1c95560a43c04f965c63831ad3f91bacaac08e93e4f01af563997006050709e4326bca400733929284e42b89e2b 0x41800a029153feb8a1935eb30024c04316d684504c61792d432cbacf2acb2cf0b372b87542c80b43a8a01154227328c40f199a503be5bd158bc8a72900ad63d18059b19ec5c9548b6962e3d26a223c7a2f610639888ac11a3e222cbaa4c0529fa969346ca55a3d8a1bc89ea2cab06abf2a572cd0591632bd6a9fa8b0eb29e8a8 0x5601ea19850a082ad5c261ea8387754ab46000e2d68ce58926a7cae2e89b1f4e9032a9171c18f52d2e6dfc4498305710fd13e4408004112b18a7313a48cf81c04ea6c91067710224cda7a7c001566c72c4aa9d20c178a4071fc145994969f9a543d3803b83d183057f01e7c4b7a7480654698e563d43cd807f0695b95038d324) (l 0x397957845202741b108236ab539fcfa814a900b6a421bba029e8e360af0044f89a0d08484e16bf398bdacd2a52003d800381c1489b033a775552fdb504e8ba07019d7d4290f025a4227c05fc93221726834212500ab5f8c4b2376561224c3a0b5fb18ad928ceaf39b1819c88280900184d7806226cd5faa7e316225d1415330c 0x890d571510a659596f60c02096a1b6c37d833e0e3b2eb3ca935ea9f8872628f40b54f382146170ad6c7532d90803582347c3ed9ecf442d02b54a8a070e4159bd5985119451f9e94e75a5144051a3c32211c94800f6000e6555654f00453a7aed64228d1779509c4080a5a6cda7807304ca0028816368225631519f071c12dab 0x159a92f2ec210847c43fc024e4b472b2eb3cafd5c0ca67bcd4a18afd46094b1694e700f3a655679627754d416528908207835aa86185d6000935a3025a888038e2e80d72110658b7c00126aef2c369abf300af7e9c03867be46021827d47394b2f42a6a0d6b5381c059482422a86180000eda8c0883000702819ee840645132b 0x800c54fc022f8acbacf2a01935f79dc6226cd5f88974502d3e54e7e507c6158082852a1187ca0c154470a0c2555908057c80c2d29852064a07ddbace85175054983447e881e5de8738c02c46a22503b86c03a60d8073c047b0ca18b8a65959a44520f7c160beecf2888ae1642472aa8a830e581b09c098e04bcd6f980d380703 0x94859081a3e480d3914705158ac060980004d2a4c00412903f19d60aa615416a33c6a49a9804594fe5400e05e01a7c482ef41814a3f5104a5bfd10268342c30f0d51de5070600ab46779e88216835b6b10d1cf1196a358d4617b98fead08a40adb51489691f082745d0000c085841ad0ecb2af08a43c03e104e8362102b84e04 0xcad7fee1254090a0c2a9b00280b2df41dc5c4f3398968657fd46a434148032b0583d61155cee63fab652bdeaea13b4b028380856a03b4ae238ac3e141c74800f69eb153c4559b6f28c9a20c0856a00ace909fa1480d03851cf8905de20a852a881341a16d6b5fc064e04800c44c9af78d4602a73f298601852a08a87cb00ac2e 0xc084c39414e806065571886c70e8eaf9d11ceadd0d8034b29f6410ccef6b939789e665999956638af11c2eaa9f84628f8bc1a3ca341158ac5fe8e7db822140ff68c5269165240c75152f0f2abc7454fa530a46290c392d582589164f518cf358916831f8e7a9f0ad11220883d55cf52012bac40a010cf7130352bb8a90af1632 0xb091260a02cdc9a3c0b798d438d090018e32aa7e8d1083c495330e4f593965053a12928860827f59d5451f030cdad00a76a906262dc8ae64051405f41a80647300df557917180b403111284433452a508100c5be8ad24f87b8ca742334e929680694e75709df440604261ca0ae329d00694e752d0140438cd32c33bc1a539d40))
(n (l 0xd7471420010102a60627f593968059d54ed510c839c898a053e843eaf02dd29245185c0a3f8830f1b15dc2bc9a1482d505afd265452beab42aabc1310fa8141f89030004c7a56035a9d68a504804fc59fd67553b565251a3e2ff1484d3e805880a10a9c45669da269a51b95ad0162329c4579880d40a542d5669592636bf0372 0x6d5ad951cfb554031ce8b56908f29fcd0d1b5d894f4b061533c97832612d2b656b0440a040172baa39e10bb10afba88523f1174238a65238187dc055e0e2a9d0051339256b55431007f5b00b86d0b5d8b5b97816b35b036822dc22cc8e3ec00be012d5e8cb91566b54ce485ad15025aac93a2914a29e94792d4e8b0031e40a29 0x6a0e2852a25281ff89c10b392b8af3422ff88ca39b165a31ea9557e95bc7d8ea8201d3611c7c89e0194ed60f35920b6180a4f46814b5f835f145713c60097d8610642d7f93b4416ad3ae386c136714235506f6395ae1efb9b52cfea0fc3465d5a050281928ea8208aa962ff9b15a42e6fcaa662f0f2508c4d5929402e5751a3e 0x1e5a855421028a06e96b35050a926b3c2a5650bc2c20ea7c10c9e28abf4a27208100639866f5a00e0cf90a5a053c1c3283990780655744e857bd8350a944a503fda0514558351186650051f04327fca830f5914a274d068b400d8117e0bbe74422ec6c13606698e5eb51dced028140496c73280f5012ba9729a38ad807829130 0x2aab588215af04a57a940542507e438a41a2414e9f5dd52857703d16bf1314037c5675585148ad24a23aee68d64284a15d4722907be892900a25ad3eb5aad6cad7a898a01900a2d5005079449511d77346b214250aea391483dfad551256bd461777142299ee28faa53e4231c47a833f5510c42a2a7ea2c31c2355aa96970754 0xa861e012f4ae2799a86a35ab964e510566f51db60d3924bb438ae0994749a9408cf7a4940b52080ba85eac90b65814f833564821fc76a922a66780cb30a1b62a1faaa6a551236393813b2d0eda94755289eb0a38d6a242894a1d633f84451f4108e7c5ff44a9eca34786562f221555ea180ad4280a842548de851290e2d54238 0x111e6f02b2ac02d0419e8e255743a54b4392812f4a8b4a3141f50f00e1ed54f8d41b333beb34313e236822a23d052a0baf1e89453b29dd1c3e2429f1bb5d16db57041d2cbef1288aa7b4a47852a51a4d8cfa96d7425e5b4c33fbd6a59dacb3022a0a55e252d9e9f157077d4da5aead4451a6f019a826a0d287bb7ad6cc0b3f29 0x1aa1c2894b060481fc4eb1f0091a4568a652a8d060a8a2b2b5418c9842aa5b7c1978d0185c505e0c9a2c6b5fd24b49aacaa756232d2ca7b555752455ac70bee6981fab32b37285ea40edadfeb8b31432600c2b2461d016a35ad40aa911d428505d44c512948350ebae14233f2b4eb1028a3e8e78aaa01ae13aa2454e77c78862) (l 0xa285ea152b4c910f4abdab572c9ca20ab88ede03e5c5d122a147d46a1bdaa0e0c015685ff04ed6146492ed08e2dab343ccf70f0282a768a84ea16f5071d205616e33129e950c16a03d2a0cfa0eb51a89eb572c9ca20ad68ae2388ab36df1415330c1f50e142051294a04518c3f37a8aca922adea2401e5a030e0302b45848a9d 0x5aa50a91b68ba22ab16f944a140000e0aa9f87ea40edadf33dc615463fad874d315ef0bd4b7783df1c5447513144a53e7615aad96b75074e2dd6347c504fcad3aec628fc2eb5aaac75a2e0c0e55bc03811041c94bd820288cf3f47506ea1015fc07f73d6af4aaa5e1eec3254f85601c080a01dcfe1894f5a96e75ae814bb3655 0x5f582143c4e30e9ce1746085ba34848ab0c15940000004d2a455180091507fea35a4d483345f065fc84946d525630aa3916a050d4ac1aaa2aa9811d41758ceb45aed6925205d7852894b798431e822003610202a3eb8a2271fe153655f780c0189144af9abe4b42a882b49ad24a67b8548180005155acf20c3622ab16f9d8581 0x1588719a50c2368c48d8e4e04ed660bc33bc3ac42ffab6628f826347c4651a088894520960db08da78800fe50905c431326bc22d81b050508d349cd411b00cd7641e919df89ceea3b2238855735a2902aa1a922a40fcb488f6310c555791318af50135e14c159a02b2c02b17fb4816365078476cabfcb472c94a2b2a84a48a93 0x846007a676b00c34caf5a998ef7a8bc12d0a6aa97d28b4aa8d6846310121446db703e75fa4a1026ac9010198ea7277544608db1686f94ef524d5c2734a7283a08d7062b8b4072866a38a3cc86792899f89846e2bc347055f30957321e4355648060cc71236393813b5982f1c4705d066bd90714140f277a926a2679687756e03 0x15b00f052262542250bd450503fc962874a2cd01ce9b580162d54990b403978e0f09e14238c18a7915e15ec051ac3083216bfc9da211569d71c3609b38a126ab1ffb87b55ae6270d172dbc56f5693c60f984ab6ca8b0f21ed5b010f09e1418a0cd43a2859a46a173e237c5bdc1329f5b638f0a7b5404186a6646f009a86aa20a 0x6a88eb126a75b85c251708010e0c8637143345bec0baa6c11ce58fc8aefc49c0ff6021c6e2a6c0cd7641e919df4d2866b95a0c5173e1d31355905de9d2926ae2fc6412141b5a4167855cb003d336f54255f116c25091b4b515b05050661aa801edc2db4865f0e542e5ac6895a6524b5cb331c76096aaa03aa5a00f5d4b0c9e47 0x5abd8aaf09c09866b3f9dee51283f1a21c848001beab3ca8dca5569653a1452284a4a2a33e618c96435e1108de19102590d52c0fc68140ffbfa40fc1752007722e54194c2e0ab84b8c163130af05977702a2ad7e28f80403056a331d085a2d68c5a054f9508c68f00c5fe1118b24b7f87a4de14241a2a512c800a80804592741) (l 0x643417055afd0834486a028a1c286cac9017d8758a6005147d3369d51cf0400628b5a31681510cad47ca8462a28d1e2c292c3115404f514e4a12928a007b1eb1fabd8b3964122e162514eef2e0e251604f0b8d19708785770af0204b5fcf4a932a5569659a100ad22a6c3b0170370401544ca4a29c0e180c452f93d4539464b1 0xca2e26381c1c7d05010d450d173e94a1a8de03850d94425003c4b56b052358fa948c8765df87f06e0903f81caefcea03b282aa0353fd030a16a06e0903f89d74929ace103dfc270132689070ac9022090ad60fc4cba037c00f2683416bf9cd4b8348a5544852e1e721388215310acc523d8a0efdd43f312171afcafe73c12142 0xef2828b958b93802b83312d078081574062a07f9723030b1ddf1827460c6c56735add54ff3c12e59258968365155505f055400f6e56da432f874ade2d64b404e955eab2cfea75473d8f5690d19074e2c02b48abbc6892a69610834ca5b2804447ed645c7dd504779bc08af171b252839568d0902e2e9190f09e154dae868154a 0xb068101082a0e69c9f54705e0d057e17eccb3d20a28f974f093e26288aacaa974b087e922974708be2da974303ff21acb6a3153f9102973f097f1fa655cb9d834f87942ff8a32605cdd2d02f7b08364133ba806b754e158150c14315155443cccf01ed451fa720b8e0cc4b41e0e64102862a5ccd3ca81fe5601c0f6a78172f08 0x6aeaad2b9ec02b35a11e2029763175f11c251432b3ba2614e1f1b7683aaa8a0fb48a2eadb6a764837986400044caa8b6a5d6c197b1cb30b4fb86baaa6569a5018f12975708ca5d4cf8fb4cb562c82882270b30a1b6ea392b70a28fceab17f824a3c289ca27a8a0a0f28a6a28aceca090cba4fc6c6a6b58f957aac8422b4c2871 0xef70cad90aad2b9e031f25109b025d54df4cba808f432a20286ca356112c6522ed65a7c40507d0845d54044cba83de213604baa8089975065edc482b920a0fad4ea2ea8058051596b55955448570d7554caa0ce5d9db403651196c9d1ccad14aacfc38c846505134cb35265beac59051044e15f2a86dba8e4adc28a3e2e294c0 0x91104a4af548e08f3283f27283423823dc84788b30a1e9d1e346d08f423cc6d08e006b49cb0ca834239551a65143c12432a882aa1268035a73368b71e3529c70ae54cefae05ddc74bc665dcd6daa8e15501bc235440013d58b5bacaea252d38b0228404fd22498c42696b92119e52941b48a0a28895031756db4d32b982ede3 0x3f561954326ceaf235665a847e5447db71407ec120ffdb293e55b22c31cae1658512d66a22406942055aa013ad3f99cf2ac82b8af59289aac56f2080360a3174b285aa61852b63a161c330a96b45187e9e58a9451f108b2a11808c43258bbdbd83d6a181d459f13c68da08aaac447a0c948e5546994e97b0eb84a611adae9e54) (l 0xab602d82a9f14300dbb56cccf76e9475569944839e645e0d2dacaea892c0501888ab4caf3296d48740d2bf6a8908808ff098e23edb8a03f60907fed941f28b10d04b55a7cbbf8474f2a84e8329838f931f310531b4235a844456dd4fca89037b04f100034b6af1a708194209a16507ce4c7c06f220eb211fe08b44863f872b38 0x1c5863966169f8a94617a756a0542108e83205aa42419acf09754d429d2e860f33e571e4e60f1735e956071295ef0587b2b2579544d53d15d073b0154300de5500de853c2801c0a19ca7954f616285ff430d4043bb1849ca3ab0c0071e353da523cda08aaac41da91e833548bb790289a953a5e53715e636d94822709dd6cc09 0xbc1ff241e2c31c44544ade40b4200e18c5d2cac8298614a854bb003205aa42419a82886056d11e8a41402faabeeabd2ac030ccf7a910682f0e323de5514b549d0c53aa3bbc2e4e6362078d72b80c0b0caae78f0f449400beab99cf2b4e2af4ab00c3715c4d550e5352015401a090f05de0223ffde47c6848580af8596be5048a 0xa09e2509042d6ca2da905cd4f9289037a062bf601a1124b6a10052c22baa220891654229c0fbcb8ad3ab10071c4519907a08a091a7894240eb5aa923f2dad7ea002c1a1903f8a8902045019d40ea48fb52afa2aa5e2d2d72b2ca898b3d2b62a3028e5304590fc6a7d178f3c08fcdc2ca3028342f1616119a7e848580af121e0b 0x583418ce8902000423d86ea091754aafa44d85ed4567aa9e22a73511203aa102b05009c4a50b143311542d58f151a3f0006cd5acd4996f03920a98dd65ac944d54e04103757f161ac88698601436f547856f9461761944439818e7c56cd46255a7c735ba8b8a290892488065124baad42b10071cbcb83e45e4c21ec757b208 0x1e162d8e858711542d50587b16c5101e12ef21e85ad19c8286249a9fbf14707881c5c955e5419db3533de8c6c7612ae89b1f041691011ecfdd86ea1b2a45e728f63c400d9d750382fbdbc9ac5208e96ad5aa50514c674ba70b0d6c4500c436f547856f962d59ed46259f16a15208c2efa2fa68fef14b7f95cd4c818ae5d5b054 0x3ab9818d78b2e289ea195a7ea15008baa511a3e2e59f5483217d15cd5e9a3fbfee4e29b77f416ea4481a0c670802969c25e5449f815e500e65dacbee770a7c51294565aa941ff40a1037504e65dacbb84891384bcad4ab10071c92c4a51596aa507d8ac31fa095f40a10e976dfec350f8d9a8c4a48fd5695cf7e168330cfeda1 0xabbf519e88696be501bcc3ac54635e2cb8a27a8646172f4e0691989130e7a4434a2b2c25b201a17c5640a988cbd20489ab242a3c3ca0d0fc2f8b0601a17a305de022109b9e12aa058adc1a179f0a1e5e6c177b31f198e61a5b094125b8b3453e28858c2ea1b7000ee131422d107b0b0961a51395d95a8dfc1948440c682fb86c) (l 0x5095e2383d423b9d60c50d16ea14b7e5594530c2e54401429e8b0c6450516748ce400018b952fc185eecd5fc882f6e0e1437518d448b9b9f3a7d875ce15bc94a7b06ad5d959481c29801108f22f663ce4c4647868577c12584ad50c0034b6d4700a1510004e5ebc177b0ea0d047b850f94d54a17ab3f2a2969d0124666007279 0x8d62ff10b308c6b59a8461938d04be18465620f81fa51994d221a8d47395f954e01164caa348314a20924f7b5651c2d1a840f905a92402f99641a23c8bdf83238c8ff111800b397e51236e0d97594d42df9b7f01262c1530ab34acf87e9e45066e068f02160eaaba4a312b2cb73274598a246d3c0f05a9cd05cd69f19169ac9f 0x1d4d552be41a900abf6a4024a5b7a7cfd3c4f2272c3b18be7a2658f0c91056318f91df58054807a2a425f0c23312cdaac5a80def920156cd48016090960e511be40373ea880b17cb409e020c5f1c11ad947c0efa24c6a3e58b52e7dec50d942a51455e4091f3a880df003f33a054d2e2b820ccb9eb3ff6f9d6c8b0c721a398b 0x76506a1c69e155082020e5247e6259b56cc5a996e3562d5cc502a03782019d45a406b218097366a530b0484a1d7d3eabccac45124675504423590df03bea96515d42a598c6a278a0e5247eca5682981f29096a35621e826951a8115082020e5247e6d501bcc4347f923f5146a0cf9880b13ae80ef0116790231c777fe49f1f2c 0x519d3e0500f106a00412152875d90a8d03e41cb40a923fefa2fbec91d21cf5d1fbcaca17db252ab20803092717d7300a370424f2b00ac4caf925e524e3c036344ca210f34370b947e0c7ff450d490d5fb5577c3e4c028dc10803cd76277d44938be9862f38d1c8ae0486a81f87c8fc1c8aeb4cba9d16b54f62801fe1d46a49cc 0x242b100490d4f4e03508b90cc64a07b72b262d5ca51b885b042a620352b34a54c2a2428248bf384854a508480546a3f6aa97b700895f24d44cd42cd8b947e36e18ff616a9b97e37aa962c567a05463b194495a62500a882f7ac89b57c8c028097366ad122c13da88ea1528a2b40ae85d46a007abbf6504e5788e7aa5890d642 0x255190483a29578d666598549390d40209100fca7f50c5ef7a801f522b75336b3728801e010bc1838c4caa78d46c4e7c3a3abe744dd0d83deb29f6410df951aae6742299ded7172da3615780246c5689715d4210484545e552b382d88a48fccaa1180de79199462117bd5f2a7298f6e1c45e0a50331926352ca3467971042a5b 0xd96a1f0385298e9ac80a9c0021f32365aa72846b9f0074e2d062821511947140336e270045674d45b51215f377d09330d42ff640dc2d51a170ac6c78d5733a11400f715c82422a2f2b6508d1248fcfea3c7582fee7894bf9901d84431d5e6c1362c7efda892f35c238f7ac52b990bf7bdc2b08515002825aa6f242f865fac471) (l 0xcc54681f2125247db758f1b70497a0757c162a5528ac21450a4a01514124af87f73f07a005be30c2336acdeaf2aa84101092d5aa21ce2a48fccca9101bc100d6a010cd0aa8119d6b7508c7327ad62b218b48015fb528d75888b6d944652c0a164702f5cc9ee023921506f6e1410070ae92a589155e64248c353804132890a16a 0x581d5ff54896ff00a98034a0b592c86a9ba940a54485710b60854e226e5c4c51a80924b921ccab282d62b592b8896c0d471097085532a898bddab797d5abbe999248054bffaca6649196475d4c2c490a9140dc6a08422c9f5805404bb3216012567f50b94555d0ba9d522007b72ae9aa589254674f8140092a35042290b943ae 0x644a2afd0083050a6fa088d92938790247cea2037c3b56380079007c9212899e3504ac3e4372b6458868142aa5532b4ffdc2b03c202566b423c8e352b1f29b0028601dee051511aa0de942dc1404a1d5d991037200f924256c940a138788dc0a1098f0d169fb1d5b301bc5e106ad5ab16aa500d0aa89b4b700c15b752c1b7046 0xc881bd70a11a649af94914ae18302e41971c1214e8f4d9d608e7b880945a484b22ab4e936452ad42a6c6a54c098221c2835711c608d430128bb020cb8e26c121563fc3099a13fc1738235088603d1f2bac88e385fee1584031264252898ed7092c49b882d80c200f92425133f32206f5c2846007bc8b015b28c0582ff4b84e1d 0x7846ddaad3e372826af508d10a9928aa44d5011e12569897ac8a1564dc2253698651b8211f255ca36a80687570c12910c16b9508e4459e9493f90c0d834f360242f58239ee2025169212c8aa3c287d52e370a18a12143a285c44b9f0e943146c12e7e41e13a2ae928744957b80a02cb862a03263126e20b6030803e490944cfc 0x512e48c8d2e215dcd1a1e68f240cf8dc08b3f0dd2885b24ae604c740dd8751b8210c158461c08461ffe70a7c1404dbaaa72278801915418d80b4b8faa6a067e8e8e34722108da2c7ca1100b4609c0bacb8b982308437d09fe81b89ca607ccba40b6370fc0862560527a5c90f9a864a037d86362e158d8e263dc070d92573000 0x5565686bf202aa520148f5577424ec3ba1e1587c1c42a19a98628a149374a030b80462f1bb5131c52e045b5029212d54a006a25db923a8446491ea893b0ee84c5e0f32186ac214900c131c0a4f4b921f350c9406fab1400f9e87176a0e34f112e4d0a05133a6d30ea370423e41a8352895b86c92b98915665510860bc7ffc7ca 0x27e423e72cc1b847384550bd61f588153313fdc8575544d584c92d037199e7b5028fa280df01aa1542d58b482866b48aa24f17f983308ca023d0fa855b119404da1f52f1c2207eb4d4f7a81bf66a68946f50b15c85e01342781e08165a9ad3e362d12aa12cc30b59a805625b2fb96a103da0fe69625a8a4a094f914a507b7247) (l 0x596a631d14aa930c32a0900e25723ba122e6e7da250606e0c96320b02c3f5a6a8a3d3456c2d58a45699bdea111f64a502e1849f908f0ab622a88cac921f5881533b3509fee42b74ae2a577e3009aa19925a06e37a80871e8a1fec961b6a9b0335f42e10610c60fcd1af8836d527460eda5a1d84b074f08845623ac4a249d11c1 0x97af06516a2ac71e8f30a5752ed81489a4569544951a940ff75d63c5588e7572c34ac1165cd20900d6aa11c88347c5404d8b056820126b71070a1a1e15029c6298559a567c3f598a44b2cc1a3e2a026c582b415b88049ba154c2acd2b3e1fa017e78540a5a81c1459777d5e3570e74346a611c62fba2ae4af009a13c0f05dba0 0x462330a6577ed846d3c4007f284a2157294045b845b0360a0a11a63896a08d8066bb20f48cef87d62254136f0270cc27846fa494c876b8b9725250dc57128eb50bc34008bf05de612c22ec6c136066b8475a8ee772964350288e17808b76a5db06954461a126ea857378883de22077c50b492d50aa9406f70baf1533238250d0 0x29182745a838d5eb0dab2459772d5bd51c94020908d6ca19a31573e214256c23696c2d44a0a24b40dc330bd48e554849c49991e4251d68291c128684bd78328ab157280de195c1ef852ba976c0a44d22b4aa24a8d4ab186958207fba4b6d2197d12e42c1672cdca538bc8b141678527fe944a12501348a4b0c2b953557bc963 0xf59c844920338d4ad629051872cbf005008d0e73a827c201a5d54aaf5012398480479518804cc7aa53e412d72846a1504b30a0904db20904da20130c600ae8c13a383d392829eb419985f29434b06266dbda5569944a512d46b5a0da154cb365261f4f291538c36ac903fdd35b690cbe2a2966616c25aa9484b4aad3280b7328 0x1d80300a659530934e09685d4870c92c10a808a24130e6308440c7083c023438b8a00a986f1844201385d63faf14020525152c861ff4092390881de010adc06fcc96443218116975291cc29e2154dcc358a215fc4ea011dd5b25289e0e07f8256752e54724100de6b5cacd8a410bbcc338924133ddb451c8a3f3e00239103ec 0 0) z)
z
z)
open T8 in private def allData : T8 := n ad0 z z z z z z z
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c0_ok : checkRange allData 27 0 (BR.at allData 0 0) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c1_ok : checkRange allData 64 27 (BR.at allData 14 103) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c2_ok : checkRange allData 64 91 (BR.at allData 16 144) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c3_ok : checkRange allData 64 155 (BR.at allData 17 38) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c4_ok : checkRange allData 64 219 (BR.at allData 17 1009) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c5_ok : checkRange allData 64 283 (BR.at allData 18 956) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c6_ok : checkRange allData 36 347 (BR.at allData 19 924) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c7_ok : checkRange allData 12 383 (BR.at allData 31 918) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c8_ok : checkRange allData 18 395 (BR.at allData 45 712) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c9_ok : checkRange allData 16 413 (BR.at allData 59 670) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c10_ok : checkRange allData 26 429 (BR.at allData 71 340) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c11_ok : checkRange allData 18 455 (BR.at allData 85 273) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c12_ok : checkRange allData 16 473 (BR.at allData 98 346) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c13_ok : checkRange allData 22 489 (BR.at allData 112 597) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c14_ok : checkRange allData 16 511 (BR.at allData 126 232) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c15_ok : checkRange allData 9 527 (BR.at allData 137 35) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c16_ok : checkRange allData 12 536 (BR.at allData 148 687) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c17_ok : checkRange allData 11 548 (BR.at allData 159 346) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c18_ok : checkRange allData 18 559 (BR.at allData 173 415) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c19_ok : checkRange allData 22 577 (BR.at allData 187 725) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c20_ok : checkRange allData 2 599 (BR.at allData 200 211) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c21_ok : checkRange allData 16 601 (BR.at allData 209 954) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c22_ok : checkRange allData 12 617 (BR.at allData 223 251) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c23_ok : checkRange allData 14 629 (BR.at allData 236 903) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c24_ok : checkRange allData 64 643 (BR.at allData 248 702) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c25_ok : checkRange allData 25 707 (BR.at allData 255 1020) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c26_ok : checkRange allData 18 732 (BR.at allData 268 581) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c27_ok : checkRange allData 17 750 (BR.at allData 283 4) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c28_ok : checkRange allData 10 767 (BR.at allData 295 278) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c29_ok : checkRange allData 10 777 (BR.at allData 305 16) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c30_ok : checkRange allData 11 787 (BR.at allData 318 484) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c31_ok : checkRange allData 8 798 (BR.at allData 331 727) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c32_ok : checkRange allData 10 806 (BR.at allData 343 294) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c33_ok : checkRange allData 19 816 (BR.at allData 358 93) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c34_ok : checkRange allData 5 835 (BR.at allData 372 873) = true := by decide +kernel

private theorem core_false {g : Table} (hp : Packet g) (hm : NoMono5 g)
    (hm6 : NoMono6 g) (hj44 : NoJoined44 g) (hj53 : NoJoined53 g)
    (ha : Anchors g) : False := by
  have step := fun k ci wi bit h ok => checkRange_sound hp hm hm6 hj44 hj53 ha allData k ci (BR.at allData wi bit) h ok
  have h : ∀ j < 0, Holds (val g) (unpackClause (multiLits.get 9 j)) := fun _ hj => by omega
  have h := step 27 0 0 0 h c0_ok
  have h := step 64 27 14 103 h c1_ok
  have h := step 64 91 16 144 h c2_ok
  have h := step 64 155 17 38 h c3_ok
  have h := step 64 219 17 1009 h c4_ok
  have h := step 64 283 18 956 h c5_ok
  have h := step 36 347 19 924 h c6_ok
  have h := step 12 383 31 918 h c7_ok
  have h := step 18 395 45 712 h c8_ok
  have h := step 16 413 59 670 h c9_ok
  have h := step 26 429 71 340 h c10_ok
  have h := step 18 455 85 273 h c11_ok
  have h := step 16 473 98 346 h c12_ok
  have h := step 22 489 112 597 h c13_ok
  have h := step 16 511 126 232 h c14_ok
  have h := step 9 527 137 35 h c15_ok
  have h := step 12 536 148 687 h c16_ok
  have h := step 11 548 159 346 h c17_ok
  have h := step 18 559 173 415 h c18_ok
  have h := step 22 577 187 725 h c19_ok
  have h := step 2 599 200 211 h c20_ok
  have h := step 16 601 209 954 h c21_ok
  have h := step 12 617 223 251 h c22_ok
  have h := step 14 629 236 903 h c23_ok
  have h := step 64 643 248 702 h c24_ok
  have h := step 25 707 255 1020 h c25_ok
  have h := step 18 732 268 581 h c26_ok
  have h := step 17 750 283 4 h c27_ok
  have h := step 10 767 295 278 h c28_ok
  have h := step 10 777 305 16 h c29_ok
  have h := step 11 787 318 484 h c30_ok
  have h := step 8 798 331 727 h c31_ok
  have h := step 10 806 343 294 h c32_ok
  have h := step 19 816 358 93 h c33_ok
  have h := step 5 835 372 873 h c34_ok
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

end OMA.E107H1R1H3R1H2R1H4

open OMA.E107H1R1H3R1H2R1H4 in
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H1_R1_H3_R1_H2_R1.H4 := by
  classical
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H1_R1_H3_R1_H2_R1.H4]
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

