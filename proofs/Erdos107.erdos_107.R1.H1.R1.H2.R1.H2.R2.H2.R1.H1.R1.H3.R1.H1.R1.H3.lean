import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H1_R1_H3_R1_H1_R1
import Mathlib.Data.Finset.Card
import Mathlib.Order.Fin.Basic

/-!
Bitset-based SubRup and mono5 proof certificate for Erdős Problem 107
step h1h3_r1h1_r1h3.
-/

namespace OMA.E107H1R1H3R1H1R1H3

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
  g 6 7 8 = false ∧ g 7 8 9 = false ∧ g 5 6 7 = true ∧ g 8 9 10 = true ∧ g 3 4 5 = false ∧ g 10 11 12 = true ∧ g 9 10 11 = false ∧ g 7 8 10 = false ∧ g 4 5 6 = true ∧ g 2 3 4 = false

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
(n (l 0x15a6b792956474a9a4e056bcde82544900125bd00497bc012345016f3796e9b8d5b66e300125ab8ad4de606213585948d107251300496f98eabcd9395af58fabde45c98d24b578a8ad51e9295638095b7bd295637095af7aafbcde49d58d056bdef46498de065124 0x9af7be2b65791a6f379195637a7f6f3859bdef6bef73a9fbcde04af7bc12bcde1a6f7bc0125df8ad4e2a6dc78a19e2af45bcdef0a6f7be9fbade9ae5e280125bf0055a6d2946374ed1a2805bdef67efb369ebacd8ad51e5172534465589c02bcde096f7be4f56de 0x4966c569bde8ad4e24256bcd15b37bd072613099e2ad2a5637056f7bc56acde5baae3402bdef1a6b37a4e59bd42448d025bcde055b7bd3956479b2de2815bcde8ad51aa6ebacd0af37bc2569de67af6b21b236901af7bc126def9355af00125de5316e6812569b 0x41448d22d547b0495af609512693566b0015bef4b26d194c5b7a9bb66b26db9ac5b6ae322cb59a095a6fd7e9bad004af7a6ed9bc976da682345bc4ed1e25195628049af7a19625781484d02569be095a6f4056bde5316da14c5b789bae6b65d96ab02f37bc256bef 0x52d5a2609213581448d25eb9ad52965e12c5b4652d65e8569befa7faf341256ab9beeb7a2b53699355aad6d9a8c4a958e17d9a8c0a6f37a5db69c46898dd2c5b476befb3426bcde015b7bc6bcdef15af3be1b526919e26f4025def45d588c256cde825895d172635 0x4ed1e290756128a58d1d0716344ed59225b678a8a58d206789bc0095af64d57ab166f37a4e579d5356e692a5938026f37a6e9bcd97ada74129acd975a6b0259ade05af7bc015def4e55920129bde15a77be5cb69a00b37be2b638a4ed1a2519273809a6f79072634 0x41c98500126de9355a6e2b5469166b3791a462793966b64f56bd166b7bc0129be97a5ab66f9bde97aeb34125def004afbd1a56370095a6d6ebd8c06f37bd1a2937095a7360b625701af37919253467ef738256bcf4a9651c025bde67af2b61b53790495af22d56bc 0x4a964dd4c5b6a46964de1b25698648d211924374a924de2db69c5f66e30125bef93d5af8156bde9355e6d192638465189c01245c9b71e680125bc0095af24d579c976e6b02345bd8ad5e280126ef81d8490679bde420944dafbcde46094d0026bcd009b7be3b578a) (l 0x4ede628569bdf9bb1e362b63799395af015cdef53571e61952384ad1a2508561208d17bd7d9b8a5f6f228678ade52d5a28269bcd4ad58e0269acd015a6f42345de004a7780156de5316da60b5124004926d4d5b684b169180129bd8b551ac0156ab26b37bc01256b 0x41c98d509253481948d24e5bcd52d65aa4f569b4b1a4e17d9bac86d89652d9a3897eeb7809bdef4b1a8e001bcde5befb361b235604a6b7a0b21358b6d5a14c6a78095aaf62cb56a4e9652119354797f9af61b625705af37a6febcd464d520012def015af3c259acd 0x495b78016def055af3e5fe6bc97f5b78269ade5b669e25fe9bd095af7d3b498a4b56d1e4c569b0055af25dc69a871496e1c256b5faf66a4d57bc08d226e1b52798b151e517562446c9ce20961250095bbc01256f4a51ce1395748424d450256cef1a737be176234 0x86548da4d578b97faf362db59a5ba6a365f9abe8ae55a80256be9bf6f3a2b957a095a7be0b514682d44994c6b7897b66f0569acd82e44965ed9ac97f6f3801269b5356dea2cb5695316de429acde8b2da696fbdce872ca693a564815a73797dab8c095e77a0b6125 0x49af02356bc67ef378569cef46c98e00125cd055af3507561381944d24c579b5bef1e2096127979a6f6096157865891e5e67bd00491792957385fa72360761258ad8d262b6589059e2ac678bde08d6f354b569a055a6f52956344a918dd2a69378ae51aa4f5bde 0x95aad6eac8d26f37be0cb1254a9591c01256997adab61cb26909ab37801bdef04a6fbe2cb5680966fbe0b615915a6b399fdeac01a6b365e69ad8648d1c156bef4f51e300256de08d66f53b568a0495bbc025bcf46498d209612400973bc12345c9bb1e7401245f 0x41d58912d7b3a055b378069bde4ade4ea1962384a158d067cdef67ef2b54b567846cdd262b634808d16f8678acd53566ac0129df8b651ad2c9a384f5e6314d798c53a6e354e6b8d97a5aae2d65ab9765ab019bcde066f7bd3a5647535ade21b52464b169214c5a78 0x9355a7001256d82d89654d9b8c5ff7ab22e547d0095b7e2b6389424904c56bcdf099e2b02479ab4255848156bdf0056f792d6938049b3bc23479b048de6d6dbc7808d22ad7ebc9d01737bc12cdef8b715e4569bce9bb5e697fbcae048d17401245d41c94d023459b) (l 0x52d65e01256be97a6f362a9378004a7bc2469de535a9f25eb69a97e5af8015abd9759ead5d9b6897e5aad5c9b6a82c95a412569d4ed59e802569e53569e14d6a8c5366de25fd9be4b26d5a6fbcde0049af52b5947004967e5fbcde049afbe2cb47a0966f7829adef 0x4e965e0256abe4e559e02356bd095e6f52956785bef5e067abde97ae6b11a492782e55aa4f569d535a6ae4e569b049a6fa4e569d015a77a0b915686a48de0b51490166b794e5b9a9395ab4159ade86d4da65f9bde9395e6d2c6b4842848d00156bd0055afd4d5b78 0x55bbd1b57284ad5ce118562397f9b364e56cd4ad59214c567b4ede5282579bc08de6f02379ab420984e29635701b37bd3b5649009af78016cde019e2ac23589b67ef2b97ebd8a095ef365d67bc19e6f366ed78a19e2f34026cdf09b37bd285734049a778259abd 0x95a2ac1269ab015af7e5dc69b93566f12b798a048d17d2d6b479bf1f780125ce92d5a6a5ec69d53571a64f56ce00573bc256bce8308d162dc4798b70de60c256b8ad4d262b537a0496f364b579a8b191ee2c547b8b95b34015cde009737a07613441c48d12b5938 0x4ed1a692b469a4b56d225f6bde82d849e5e6bcd82d855c0156df0496f7c26bcef9759e319fbdae4a518e19fcdae08d5e6e5ed9ab08d26f57c9b8a5fb36692b468a08d177e5fd6bc19e2f7e6fe9bc009af3c67adef049af3e5b67891a26f3d3c478a5f2ae2a4f56bc 0x495afc59bcef8b55aad2d5c4701a6af65d69ab976dab26eb78d82c49660b21598badab40126df5fa76322d69ac8ad9628029bef08d5b396dab785baaf362cb35600a6afe0b235682484d8029acd0a6af7d6eab7c095ab798fabce8b6e6b13a69485395a6c01256e 0x49aae0b215686c966a2e946b86c95a801259e82e495a2b937a5356e321b9256095eaf6091256095a77c23569e0495a7a2b657a63e6b7a5fb69a535ae320b52460049afa2cb49a5bef9e17e9b8d531ae696ebd7c5ba76318facde97ee6b22cb4790095afc0129bf 0x976de2802345e5326de00569be015a6fe1a52340055a764f569e86549a11a562705677bc1269bf86e49a92d6a3c93966ae4f59be0166afe19536886d56696f9dce531adea4e579c93966b21b526a97b5a721b549a46518dd2cab3808d1a68059acd53269e25fb9ae) (l 0x8b1526c056cde42498d00269ab8b99ef52c468b5315a2e6fe78a9719e6e0762344ed59282359bc464dd222b634a831895d4d567b095ef782357bc004b37c126cde08de2ad2b568a15a6af64d59ab04a6af619234500a6afa2a934608d16762d956b049a6f62a9345 0x8ad5a6801cdef87709a56e9d78049af354b798a15a6f362d537997f2f7a6ec7ad8b18de54956789b71e24156bce45d58d20c21354f571e425cdef01177bd7e9cad53976697fbc9a0d16f342578ab86d51e4679ade4ad1cea2e57bd5fef2b57dbc9a8ad52264e57bd 0x86d89e52c793a86d5a690756148ed5e6a5d679b0056f7e5d679c19e2b3d4d569a87589ed2c7b3a4f51a2d2d468b4ad18e82357bd095e7359fdebc8748ded3c7b4a5ff36ba2d547c4ade4e0169bcf01a6f3c012bcf4ad1ce0678bcf8b951f0025bcd004973e5cb78a 0x872c9615e9b8d08d5af8029abd5766e3023458a0495a24129abf095aafe09235600a6f798fbdce8648d598fbecd8a98d214d9a7c9355e30125bde4f5e5312a59484b16d294e56ad5faaf352c5a478a58d150925138ad8e690756234b668f01679ab19e73792c5b48 0x531a5e12d5a4804926ae1962374b1a91e1b2345469649e1cb59a82c49594e6a8d97edab92d693c535a5f16e9d7c0495e265fb9ab8b6cda65fb9ad8658d1e2cb5799be5f792c6b478b566ae2a94789bf5f394d5b6a4b5a8e0012bdf8b6dab26ba78a832ca692d5837 0x4a924e00156be8b58de4678abf42894d00169ab1a6b7bc025bdf4f51aae4e56ab4b5e4f11a47284689ce001345e42454d02479be8b6d26a1b93459396b354d6a784a95cd13c5b798b2d5e8019bde8b6d5ea09215641c54d21925789bb5eac1259df049ab34026acd 0x677be1d92ab8b552ac01569e97ee7392a4638865491a1b5569a7fab353c4b7a048d1a412469b048d1ac1259de0566b356faecd8a94da22e59ab091a2ae295368048da6c12368946494da2a93680096af56fabce04d16762a534657a76ac129def8b64da8156abd 0x5b26de02479bd5bf79e16c9a7819e6af62a95780966af93a567808d1e242379bd15aaf796cab7808d167a2a93478aa4d2059abde0a6af793c4b784b5e6324e57ad97a6b3401246b09677bc0569df015aaf4246abd82d49262cb469832d66a0b5129825451a5ed6ac) (l 0x52d59e40156cf4f11a2c1256cf464991d2d5c4897db37a0c612587189e51957288b195e54c56795f67228678def09a6f3a2953488a58d60269adf4f15a2c169bde871895c16cdef8b196250812348ad4d214d56bc19ef3797fbc8a4ed5d20237bde4f5ed2a1c237b 0x4d17c045cef008d1712956488ad9e252a69785b6f268056cef08de26c2579ab015af3a4f5cde19e26fa5ed78a8b14de4056bcd46c90e22d54bc4ad1ce62d637b091ef34679acd87149ed1b2739420904e2b647a4f11a6e2c579b08d17365eb6cd4a55cd14c569b 0x9a77bc2569bc97b26b4012cef8bb1a742569ab004916c23469b576f26a2dc69a8b715a60c115b049a6f012345b048d17a2e59bd46558d023458b5bab5e12a694708d17380159bc015a6f01569ab015a6ac2479bc87151ac1569bc9b2de68015bce055b3be051134 0x86548d16fdebc4e925e12a497808d5b78159abd048d164059abd00491663b678a08daf3e5b679a4f1e62a5fc6bc08d5a6c1678ac8ad9e280678ac09a6f3c569bcf19e6f3e2b579a096f3bc125bcf08d6f3d9fcead19e2738127bcf93d5ef0247bcf0116f3e6db78a 0x4244d1c269cde08d23354d9a8c19e6b3d4dab8c4649cd20b669a9355e6a3b679a0d9e6ad2d793a5355a253b56898b591ed2b463897b5af21d539b8b5526e6fd78a9759e2a2d57bc8b58e2d091625975a6f13d568b4615cd22d658b4f1e52a1b257909af37e295378 0x41848d42678cd08d1a293d5b68095ab356d9bac08d6af66da78b08d1ab61b236a4f5a9302357898b6cd326e978b42448d42359be63a6f351a59344248c5d3d9a7c4a519e12b46794e9e5213b56790966b3a2b635982d84a57e9bcd53159ea5e69ab86c8e693d9a4c 0x9be737a1cb2561ab37bd7fbdce4b5691e2db34519ef3bc01259d876c9a8126bdf04966f41259be04966fe2db56a8b6d1e82569ce9bf66b0169acd08d1e762ed6ac4a11cd26fb9ac09a6b3c01359b00a6b796e9b7d5baadf66eb8cd08d5b352c5837876c9622cb348 0x86d89e92d7a3c5ba76f002569d0095a7e5d97ab0495a7c237abd8ad9a6a5ba69a4b5ad211926784e51de21b539a424508e1b546a5fab2352d9a48004d16e0b1345972de682346bd0926af54b599a86c89a65fb9de4b571196facde8b2d1a86789bf5be6f780126bf) (l 0x8bada7519253708d1f361923685be7b365d978a8654d1a1923468ae55a60b91268ae51e801269e055a7791a2537091a6f42479de08de77a6e9acd095e6f90a251308d1a7d4d6b7a004d6f8267ade4f16dea2cb37a4f56de93a5947055a6fa6e97ab08d1eae5d67ac 0x4f5e62d1a562386d4dea19523787549ad2c49384a518d0125abd5feaf792d5b4a97a5af40134594b51aad0916340495b7c1345bf15ab7bd8faecd97ade2a5fe9ab08da6f90912374ed19e81279ab9bfa6b14e56ab825851d2a57385faae3469abef8b59eb0069ade 0x9395a726d97bc048d26d6e9c7d8b2cda459cdef049a7be6e978d0055a7c1569bf86d51a51a49378244d152c4a6800492ad4cab688bad1aa1b536a976e6ac059abe4b52da05acdef0566afe2b934567f7aad6eab8c97e6b796ead7c04d167e5f9abd9765e2e2e546b 0x82d852401469b0051afa2d54690166b3a0b91464b12da12c9b6a0166f780124698b951ee5fe69b5fefb357f9bcd015a7be2e569d9be5f365f9bcd9bf9ef52b69478b656ac059bcd01677bc01269d8b551e60cb5694b52dea2d547a8b566b01569df87551a54c6b79 0x8b19e294c568908d1e70259cef08d5eac2348bc08d26f22c658b8b18e2e6ec9bd01a6f7c679bdf19e2f3a2c63898b19a690825344ed5d261c628b4b62ce90b354808d1ef51b25344ad5cd22d65bc05a6f357fbd8a46d58a02678bd97a6af4045bde82d48d20b5569 0x4d1725ec69a87089ae2b57894ad18e4025bce4b531e60c51248b155ad0857120056f340256cd9b2de251847234f119ee1b52494ed1e693d7b8a8b18dee1c629b4b66ce91925388b1966e2c657b87189ed2b563a015b37e6fc78a46d1ce20c61578b19e6a0c6127 0x9759af16fcd788b15a6d6fbc8d091a26d5ebc7d5baf2356fbc7d830496ebfccde83084ae1b23794b5b11e0c5126535b1e62c53469b71e2d1b293a4ad24e21b524a9b71e6c679bce8b151ac0126cf5fef3780345cf011737802345f0496f380146bc83148d13d4c79 0x8d1aac23469e08d1a7423468908d16fc2345ab08d167c169abd04a6af81259ab048d2280459ab00966ac02345b008d164016bcf0056f3c0159ab004a6ad3b578a46cd524035bcf46558e14f56bc095ef3d2b573a5315a282356cf9719e2857adef5ff3ab5afbccd) (l 0x4a964d12a5634468a5e119247826af7bc69abde19ef7bc67acde19e6b38679abf19e6af8678cde19e2af859abef15a6afc569abe0d16f3c29abef09a6af42679ab0966f3c259abf091a6ac237bcf08d9e242359ab08d5b7c2356ab08d5a7423568908d26ac2348ad 0x8a54d1e29534686d8a6a1b529a86d48d219623482c8d160b129a8248d158e9acd5baf5e16e9c785ba6df16dac785b6adf16d9c785b66df16d9b785b669f14d56ac5355aad4d569b5355a314d568b5355a294b567a529a5e14a56785255de13a69784e919e1394678 0x9b6de726db79a9b6de326db7899b65eb26d97ab9b65e326d978b9b65e2a6c978a97f66ae5f96bc96e5e2a5b669a93d66ae4d578a92d5e262cb6788ae4d1a2b679a8ad966a2b549a8ad4e6a2b53468aa59e22a95688aa51a22a63478a951a22956788a551e2295468 0x41d58d21d629b4b26cea2d635b8b5966d7ebd8c091b7be2d548b8758a2d2c8b3a08d62f53b574a87551f12c473a8b59ef22d657b464995c235bdf4f16e2a1d637b8b18e2a6fd9bc9bedf7a6ed7ac9bb5e726ed78c9badf366eb7ad9bade766e97cd9ba5eb66db7ac 0x8a58de22e69ad4b26d1e2e659b979ab362a634552d5e6a2e56bc8ad8d5d1b56494655d22096234008d1756fde79019e6ad3d7a8c015afbe6fe7ac9bf9eb52957489799e760b61474f62d291b46388ad92266b878a8b54e6d1b37284f519ed4c9b8a5316e29194728 0x8b58d3118273408d62ac2356bf82c496a2a534808d5ab109124709ab7bd09124508d227509354708da6ac1346ab4f16da023578a41cd4511a364808dab351a3547428d450234abd9ba9e2c2346ae42449193d694c8a951e0025acd97f5ab13d479c8ad91e6296578 0x5beb73a2db46c8b6d1a92d5a46576f1a92d9c56832c4a425acef42495e20cb12642449e21cb69a8a591e20cb2569bade2abfecde4b269222cb37900491ed2d5b45a7aeaf65ed69b9be5f3a2d569b048deac1259cd872d5a94c597a872c9661cb26a091e2ad2d9b34 0x8de6fa2a53478b58ead3d56ab004d6f66eb7ac5baf1e16e9b788ad566a2db37a099eaf4267abe5be6ef00259de86e59e0019bcd5be76f023569f52d59aa6e97ac535adf12c9a4782c85166ea78d9bade694a567908d1e6a5ba79a9ae9e694b699a8b54da58fadce) (l 0x4a95d20169ade8b6d9e22eb59a095a26e2e946c93962f51a2534410484c1345ef004d26d5c9b788ba5ab56f9e7804a6f3d7dab899ba6af425abde9bb66ac69abdf9b69e314d698c4b96d162eb3458ad4d2a4e57cd5b671ea1b235908d2af8249abe095e7382379ce 0x5366eb219225686c9a6a5eb7cd420d19d195623465591e0cb156091e734269abf4f5e1164e578b63eaf342378ad46490e067acdf9799eb65c679a4a9e5213d4b8c4ad64d14e56bd8b2d5e21b229a09a6afa2b5678099e2b426789d099e26c1267890099e251a5738 0x8654de02346be42499e21b527a97b5af52b569a5faf6b12c793842490dd4d6b9c4f56d152d5b3541848d22ed69c87495ac69bcef8758aad7ead8c53559ea1b249a876ca6a1db69c876c95a5f69ab82d966a17523445d18d16ebdac9b6e6ad3d9a784648de2195478 0x4aa24e00159ef46d64de1b947a055a7bd4c9b680566b3a2b947804a6f7d2c6837865491c1259ef4a9a5221cb569876e6b22b946857269a25eb9ab5396da94c5a680566fbc159abe0166fbd6fabcd08d26fe0a9345026b7bc59abdf97b5aae1d536a8ad52292c6a48 0x87496ae2ed9bc5be75e21d2569091eaf57e9dbc0049a7e2d96ac87649581569cd5bab1e01269cd52da5e8019abd428508d3d49ab93d677a1d54ab8244d181269df049aaf4136abd166b3be1d52ab87549a62a53788a959e01238ab00af3bd6ebc7d049a7399fbdac 0x4d1756e9c8d091af791a49784b12daa2b536a82d566a2b936a4b26da22c546a97a5ab14eac8d46891e11a26388b55ab13d478b8b55eb17fdebc9bf9ef22e59ad4a958d52c4b7a8b991f55f9dbc8b651b22d546a5bab6325f9cde86a4da21a93454a925a10a1534 0x4f52da00257890051af50512140051a753d4b7a8b54e692b5647428904e2d53ab82549194cab784ad59e13c4b79048d2f80146ab86549224d57ac015aafa0b529a004daac059bcf4f12da012469e86e491a1a92388b566f23a5678004d6ac01345a 0))
z
z
z
z
z
z
z)

open T8 in
private def pktPacked : T8 := (n (l 0x269a569a89bd169b8abccdef389a79ab456b4578059b59ac24795bde238aabcf0569259b0125abdf23791237348a0256478d125b26bc6acdbcdf78ab15699acd12598abdabde9bde247856ab569d6bdebdef56be78cd237856de378c69ac69bdbcde34798acd469b478c012369bc9bcd6bcd56bc269b2569256b56bd3478569b 0x2356256e024649ab9abd127856cd1256256759bc68ab2348acef489b469d156b256a7abd025959ab59bd013479bc289b2689568b147845691246569e468d479a569f127979ac89cd89ad69de26bd123569ad38ad789b6bcf25bc12349bcf5bcd478e56bf1269129b1479349aacde8ade56ce234615bc389b79ad256d2347056b 0x348c59ad589b259d5bce5ade279a06797acd567937890146024738aeabce69ab478a8bde378d679d568912458adf0245159b13791378bcef26cd01241249569c68cd48ac26ab257b6bdf56df69cd6abc489a34592349023426de679a79de2579347b689b46bd34696abd59be2469459a68ce3468029b347a259a56ef8bcd0156 0x5abd013768bd246b25bd7abc59bf457c129a8acf167b269d67ab679b59de67bc5bef134747ac469a9bef347c46ab579a145b012b345802693567345635799ade56ac49ac01355bdf15bd78ac248a01261356abcd9abc89ab4579456a346726795cde249a56cf056c023567cd789c89ac1268579b0267346a5abf38cd2456126b 0x234a137a157a345b3569012912391367256c67de245d12bd13572bcd36898bef0467069a06ab567b89bc4abd48bc479b248948ae3589378b04562789357b9abf9abe57894abc4789468a45683abc378a29ab289a245b19ab067b01455678578a9bdf189a156c125c379a05676cde478f257c169c48ad268b12477ace79bd2367 0x4bcd237a247a46be234b7bde58ac67bd69be679c56ad45ad459d345d58ab01470347239a78ad16796bef267a1348248c8ace78bc38ac13456def6ade245925ab 0 0) z z z z z z z)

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

private def initPktList : List Nat := [0x2345, 0x4567, 0x6789, 0x678a]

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
(n (l 0x8c0b64baa25 0x23471aae41f007 0x37336e319138a5 0x2302ab71a6dca28a5 0x4422ea8d1c69b6 0x99c513831b236c210d2 0xafc9886a34251804002 0xafca405b030068421a3) (l 0x4602eaae560b5d14629453843 0x4457e0600d23a1a0210a405b 0x8c099d1b1755aee04632b9576af55fac16b6d74521931448e82c85a 0x5261001f13101e341c4946 0x36e5d0c498b260e0e30a67 0x1a15b263442a3b 0x1b72e9115c78850b667446057714b3d1b98d 0x215174) (l 0x200dc1d22e804002 0x2152be59ee3cf19a3 0x2151e2 0x2152cf88869613234 0x10a96c9a53470991aa24 0x42a59ab64d281b0b45905221101096dc10e9 0x16c9a546a10051009 0x42a4ceb651d2358c2e30040e8) (l 0x42a5b26951a8bc8c2e310897f00674873a5a 0x8543315f2cf 0x8543315f2d9 0xba8cc71f185c41481088d452043 0xdbb8f3471849894846606c6e8513ac0f820295 0x2152a847468ccdb8b46a52029aab 0x1751988d4510db2ca5bc09803 0xba8cc59c8d54a149) (l 0x694520a3 0x78d671a57128cc522951d205c04374 0x8543315f1a5 0xdaa331482886d8d024a0f80d803 0x5d51a8a21b636469042 0x36eaa1c7a3b1d2289558d31800086c809 0x23b148374019a3 0x10a8662be) (l 0x10a95f949 0x10a95f9a3 0x854afd67ad8 0x10a95fad9 0x854afc3e8d3 0x85433004002 0x854330040d2 0x2150cc) (l 0x215009 0x346e2052292 0x10a9c79a38c2521c408446a28820165 0x8548cc0d947 0x42a 0x1128a5 0x11a9a507c00c7380f 0x894d29752c800d54460) (l 0x44ab60d29272ea78cb2003 0x580b60f1af6004134bfaa9 0x44a6956a1752c8aa1c587d 0x23534a1000107c 0x112ad8 0x895c72a8 0x44ae38988d3 0x44ae389887c))
(n (l 0x44b185c613147459805149 0xb00b 0x8007 0xc007 0xc00d 0xb5067 0x7009 0x9009) (l 0x900f 0xd00f 0xcb13d 0x1e83a 0x2c852 0x2d852 0x2d858 0x4187c) (l 0x5e8ba 0x22842 0xb4964 0x35842 0x35860 0x6606b 0x978e6 0xcc13f) (l 0x638bc 0x2d83c 0x3685a 0x980a3 0x988e8 0x10d9ac 0x4c08f 0x680c7) (l 0x690c7 0x8c10f 0xba169 0x5208f 0x530a5 0x6f0dd 0x99099 0x6e0a5) (l 0x920a5 0x990a5 0x998ea 0x10e9ae 0x6909b 0x6f0a7 0xcf145 0xa4946) (l 0xd0147 0xd9147 0xd91a1 0x1109b2 0x11a9b2 0x11aa20 0xd29a2 0xdb992) (l 0xda149 0xdb1a5 0x154297 0x1129b6 0x11da26 0x15faaa 0x160aaa 0x160abe))
(n (l 0x1aeb5a 0x209c10 0x16b2c1 0x16c2d7 0x1ba373 0x222c42 0x22fc5c 0x4803) (l 0xc6380f 0xcb480f 0xc07a5b 0xc07af7 0x3c01bad 0xc9f8af 0xd16951 0x5ca28c1) (l 0x8cc0b963 0x8d41596d 0x63807 0xb4807 0x6461945 0x59519819 0x51c6682d 0x8d41696f) (l 0xa28c7 0x119969 0x34ca383f 0x8d4ba83f 0xb045f945 0x112867 0x63809 0xb4809) (l 0x12d809 0x17b809 0x1d6809 0x2499885 0x6c61945 0x5951981b 0x51c6682f 0x8d41796f) (l 0xb049f8af 0xd749f8af 0x34ca3841 0x8d4ba841 0xb04a28c1 0x112869 0x51d608cb 0x68465a3b) (l 0xcf8c7 0x1488c7 0x1968c7 0x1f18c7 0xd890f 0x15b969 0x1a9969 0x204969) (l 0x1c0a5b 0x21ba5b 0x228af7 0x4c83d 0x6846883d 0xa4c6883d 0xcbc6883d 0x6cc1e919))
(n (l 0x5285b 0x16cd18dd 0x6dc42933 0xaa499885 0xa18bd 0x4d845 0x684228d3 0xa4c69845) (l 0x6cc2291b 0xae4ba845 0x115c1a67 0x1161ca67 0xa28c5 0x119967 0x36835 0x8d41a971) (l 0x6dc298a3 0x14ca48db 0x14d1b97d 0xeca38d1 0x164bfa37 0x34c21947 0x8d4ba843 0x6dc308a7) (l 0x1846f949 0xb0461945 0xd7461945 0x30e09945 0x67d1d8c3 0xdb86b 0x11286b 0xa486b) (l 0x51d608cd 0xb05c693f 0x1175ae93f 0x119969 0xb04a38d3 0xd74a38d3 0x104ca38d3 0x68469a3b) (l 0xb05c6945 0x1175ae945 0x15f9a5 0x1609b7 0x1ae9b7 0x16ba25 0xc9a39 0x64dc6abd) (l 0x805c7ad3 0x160949 0x1ae949 0x209949 0x89d6b949 0x89db9949 0xe2ca4aab 0x11d9a3) (l 0xe34d1abf 0xb5dc7a23 0xb65c7a37 0x11855db8d 0x51d60b8d 0x1185c6ac1 0x440101a 0xf80184d))
(n (l 0xf828805 0x10004853 0x1002c80f 0x4c2d840 0x384f8ba 0x4f84f8ae 0x2d842 0x18053085) (l 0x348210bd 0x348210a1 0x1806f0bd 0x508508ba 0x1088d105 0x41461144 0x3405183c 0x348220a3) (l 0xf051918 0x28c5e142 0x1108d0a3 0x518518ce 0x528d2 0x528de 0x5291a 0x29463144) (l 0x294a30d0 0x5d0d18dd 0x6d4ba125 0x5d0759a5 0x6dcba133 0xa1974 0xaa499a66 0x998c6abd) (l 0x999699fb 0x675332bf 0x6bd332c1 0x875332d7 0x804a3226 0x8051d1a0 0x1009b2 0xa14a32aa) (l 0x51968aaa 0xa155f1a0 0xaf9689a0 0xa156a20e 0xb45601b2 0xa156b220 0xa151a2d8 0xdb5ad1a0) (l 0xc85b820e 0xc85c4292 0xc85c52a4 0xc85c62b8 0xf5e30382 0x8d630382 0x8951d1a2 0xaa4d12be) (l 0xe31a2aba 0xe3d69b46 0x8ee30388 0x3816 0x6009805 0x31c088ac 0x4fc5694c 0x5a40894e))
(n (l 0x1000483d 0x1a02d809 0x2b8098c7 0x300048bd 0x328048bd 0x5880495f 0x5885793f 0x5b09f8af) (l 0x3086883d 0x16c610dd 0x214610eb 0x30851853 0x3081d899 0x30852859 0x358c2 0x16c660dd) (l 0x214660eb 0x37c66063 0xec85099 0x4502d925 0x8793e 0x4f81e919 0x16c9f125 0x4cc4293e) (l 0x4f81d899 0x10c9f09b 0x29c9f061 0x3593e 0x590b983d 0x590ce8bd 0x5905a941 0x5905d943) (l 0x51cb20cd 0x5906c949 0x6344296e 0x6bcb7105 0x5b861945 0x6dcb70a1 0x5b8a48d9 0xf4b9998) (l 0x80435a2c 0x5a0a38d1 0x694b40a5 0x6dcb40a5 0x5a06e949 0x29554a5a 0x96960943 0x8d5d6173) (l 0xeb209943 0x34cba147 0x6dcba0a7 0x5d06f949 0x6dc5399e 0xd74a2b80 0x8d4babe2 0x8d4bac36) (l 0x10da09945 0x8d628175 0xdb9a0 0x112a0e 0x112a34 0x89d1a149 0x154a92 0x64d5ea92))
(n (l 0x805492d3 0x6d560a92 0xb5d11a92 0x14bab8 0x154ab8 0x8055c2d3 0x52555ab8 0xae16aa11) (l 0xb5d11ab8 0xe2d53b2e 0xe3d68b2e 0xe254ab54 0xe2d53b54 0xe3d68b54 0x1a2b82 0x805b7b82) (l 0x845c1371 0xdcd11b82 0x118605385 0x6861c23b 0x44b185c6131 0x894d10a6004999302bd 0x471184d69303443485004007c5c807abd 0x44b185c61a2) (l 0x2258c2e0d68a6709a03d5d8fd 0x46170695c01a67 0x112a1d144230172424cc0495d804 0x2258c2e31c1abd 0x2258c2e31c1a66 0x2254cee30b72bf 0x112a67 0x11296f) (l 0x1129a5 0x1128ea 0x44a3a43e87a 0x225 0x239 0x213 0x2302d91bc8d45e38f 0x1c68de46aae4030e970ab4d13175) (l 0x46071a8e91a22657228953c50 0x2348bad5407803 0x46071a8e86f234 0x2302be29251dc1a35592b4c7594517a10c2d802 0x46071ab655f0de 0x1181c6abe00683d6985b2e8318a4226 0x15f1a15a61686e974 0x1be168d1974) (l 0x5b2af86f80346ae3dc585a 0x23038d5b2af801a35 0x9133290060300da 0x16b8a410ae3ca335a 0x16b85b10a110cfb8f 0x7a34c198850864cd6b9a1 0x3d1486809fb8f 0x34c429335ae8380f91a) (l 0x4869804 0x6c4828a403ca480e2c1 0xf5c713f28ce34520ad 0x3d1a6015c708527e10cd99b6 0x429b61a607c56005 0x10a4cc6984306604d161a1 0x2d927e2bdc7c61 0x214db0d30860cc09b8f))
(n (l 0x4293371c2bd5f460 0x10a4cc09a262ea8b0699a1 0x214db38e 0x214db045 0x214db35d 0x429b6 0x10a73513b8e5723680d460 0x10a016058c81be1880d045) (l 0x4293f 0x85 0x8f 0x18c 0x132 0xec 0x113975086af9b8ab9 0x5d421c106b4b5953ad5) (l 0x34cba99908616801c106b43749f01150a1456b14e 0x699b7086168019155acaac28859 0x1a6011139a12ea6642185a0060b955ad7 0x34c020cd36e10c2d0031baaad6b0a4 0xd319a6840d8c305eb6428ad6 0x34cd08421441449191a 0x1a6010350cd44e6dc0d8c3 0x2272ea168610a471400d6bab6) (l 0x2d00318489d5babf19add42c9a1 0xb400cdb0592c8adc0da57 0x61640d8a5 0x2d0598c2b64b238f 0x2d0030b206db94612eadd469924 0x1185c7a2c086685428d3 0x8b0a40181483316a012 0x230843458e3d69226) (l 0x4345889c630a5 0x4610868b1c7ad4 0x8c2e3d009a0 0x46171e68421c11 0x46171e89c52043 0x8c317c210e72626dcd2a35 0x8c317c2123a1ce89c98ad8 0x461036b6452945465020612840068b01dad6) (l 0x8c2b00529458103095c15106a00c1d89871c89851946 0x230c0828c33467a002ea06c1a8a528ae388c8a2 0x2265822f80180f 0x50d5f9a0 0x50cdb38c 0x2ea6cd5c2341b810e30aaa 0x1180a386a2d21615c38e 0x11806e949) (l 0x71ed486916801e065c69755549f513ad9 0x11806eb8f6a4348b4058 0x8c0375c7b896a43496c802 0x71e8d02d1256b85b8b2059 0xc2d0d346851d6cb8f6aa590070a4 0xd328eb65c7c61 0x1ae03e0b4e3cb20d0198af91a1601baaa86d8d924aa1500803 0x1a651e22c5c) (l 0x34ca3b8f5b2008079685545885c07c 0xb923471e289ae0a5 0x51dc78e8 0x1472e48d1c70a3 0xa3b8e01c59630852 0x28e318298a3 0x51c071658c2288018d3 0x16c85b71e5b8d10d2)))
open T8 in private def ml1 : T8 := (n
(n (l 0x865d16b0d3 0x1a2e8e342dad6 0xb6b5cb738f 0x21ad71a65d197223 0x5b5ae34cba060 0x431a68edc1a93 0xb634cba32f 0x2d8d336ab5d49235) (l 0x16c699ec71aae020c6071629c9fb8e 0xb634c308138c2e355c0a6 0xb634c308138c2e355c38e 0xb634cba9b60c204e30ac0 0x2d8d3026b5dc613f 0x2d8d303e89d49174 0x2d8d3026e355c13e 0x71a6856905b1a689c0913f) (l 0x34d538a51ba514a3c60 0x1a11a6049c72a7 0xd08d3024e3a30b8d 0x1ec6128ce3c630a5 0x4a30946 0x25185c70a5 0x25185c738c 0x1185c7974) (l 0x9461 0x15c79471a43182da272eab64a42aa 0x24e3c21947 0x49c7843 0x3d71e06c5297528eaa8cea27 0x12 0x1e 0x86b04630a5) (l 0x29010e3038c 0x10dc6ac1 0x148087180520d30300688d13e 0x2300431a6169139a1 0x8d974 0xb00521b2 0x218d3236aa1c58a43664fdc785b 0x1c6a9214a67919201) (l 0x520a3 0xfd1f9 0x981f9 0x100992 0x169297 0x169ad4 0x154ad2 0x154ad6) (l 0x16b2d3 0x1b936f 0x1692bd 0x81fa 0x827e 0x3b12e 0x3e130 0x16a0e6) (l 0x1b912e 0x1691fa 0x51192 0x16b130 0x1b9130 0x1c72d4 0x2222d4 0x22f370))
(n (l 0x1c72d6 0x2222d6 0x1b945e 0x2f4ce805 0x228af7 0x807005 0x682d860 0xb83505b) (l 0x685e8c2 0x330170bd 0x6885105 0xba1a5 0xdb974 0x133297 0x1332a9 0x1332bd) (l 0xc005 0xf41f005 0x1982d805 0x570c7 0x2b86883d 0x2b82d8dd 0x3441e8c0 0xb4950) (l 0xe357b2bd 0xd15828d15cc606ba29c5291b14228c0dc40 0xd371ce302d861 0x1180218d3 0x4600868040185971a3756c82e556664a8b8f 0x10d42ad8 0x8c010c2d01a 0x8c010c2d149) (l 0x4601a41696c81b712e2ca41740051758138f 0x1180a385a40206d332c02905d00138e 0x230043 0x4605ae898ba949 0x8c0b65131754443646da35 0x1180748dd1b60200b96807634d5e0a271c51c02200 0x8c0b64298a3 0x34cc9b8f14eb4cf50c7) (l 0x6a64dc68cf468295699ea28a67c8cb5d 0x1181130351a6289c7946 0xa25a6515ae2d0 0x28a8006e8a4 0x2896c9458c2e2dc69b328e89942a00 0x289699456b86da30b8b 0x16b94536d1855c949 0x16999f8c28046eb8d) (l 0x16994536d18500a26 0x6eb18513a6746a51c0d843 0x2278c25d42100f57200db8abe 0x44f184ba947 0x2278c251802810 0x2029463146 0x17528f049c7c61 0x27f14a51c8c1ef71e80001965) (l 0x2d9b35aa51dc6975 0x5b28ee315cac0 0x5b71c34d13b8d 0x5b402c85c7146 0x402db8d 0x2010 0x10ca3b8f 0xb651dc6175))
(n (l 0x16ca338d 0x885b 0x8c61086e38520c671a5d065226 0x89478c210c28b8d 0x463084371c318512012e8b0465226 0x44a3c610868d4a1375582afd1381b 0x851e30843 0x43671842138d2ea8986e8d2) (l 0x2251e30b8d44cae0a2b8e1a628942942 0x28e10051809 0xb51840dad91846dc1aa84 0x851e30b8d 0x34210913174 0x211751a41455c8db 0x2d461718dcd339b52fe00cb2059 0x16a3081b7188981f2c056e99ca4803) (l 0x10a3c61 0x851d130d2 0x214744c020b40a55780ecb90a2 0x1696b975214e3c2cb52 0xa38db07c00c2980f 0x10a3a26 0xb451e302271a4e355c808 0xb451e302271a4145c6ab9) (l 0x168a3c6044e3495c008 0x168a3c6044e34828ab8 0x28f181139756b88cdc68c271eaf8fdb5a554d54040a3 0x2147 0x44c29c529b6326dbe2145f 0xce30ac1232a940bb81 0x444d1856083515e465aeaa5 0x29560c43) (l 0x2229630b8c556289b6aa4 0x8ac117a02051802 0x3445291b58200c0d83d 0x34d130d114a8d08dab971828c01c5f 0x898688a546846d5cc6114600db781b 0x11132b9 0x519130a5550e36308a206a6d80d8c6 0x1a629c5291b2eae36308a25a67a8db0c7) (l 0x400b65c6c611466d8cf0af15a6800d853 0x2d740046dc6c611466d8638ad43c6801a81b 0x8899c6c61 0x226036514cf8c20785cc8c80370f114d003b 0x11d19f00603e2eb5b 0x22628a00c07b5d 0x22899000d1570e30a29b6 0x2226) (l 0x4004e3498c6128a8e8d0ad7 0x4004e3498c61288aad42a016426cdc707d 0x80086338d263184a238e 0x34e30b8f4546840483d 0x6994571658e2eaab 0x14628ae2c0483d 0x5196c945716e3d6b00934317428a85 0xa30022620bdc4a93) (l 0x806cdb46005e51142a010a2e2d6907d 0x28c024d0b5b 0x201b348b642102f28828942b8b71e024079a1 0x4004319c69b6 0x8008dbc618bb17d6b008 0x80086338d 0x28cafc049a1 0x28c0089882f8c0b4cd0201))
(n (l 0x8008631b6 0x2002 0x4342aad6b843 0x2461342291c6ad7 0x2461342b645238f 0x12309a1 0x12308a4 0x1230b8d) (l 0x314ab04a100f 0x2461 0x11c685934110d388cc 0x8e2407a93 0x868407b5b 0x40a668407ad62848d16caa6 0x20a4 0x14ae34db2c1) (l 0x52b8d340a49c7a01 0x11c69a0 0x4 0x18 0x2f7 0x16 0xa 0x3ad) (l 0x169 0xc7 0x25b 0x1b0 0x6d 0x3400edc4a93 0x2301a0 0x8c0021c6a3b) (l 0x8c0021c6974 0x1181009750a6ae01fad7 0x11816984009ae24fba3b 0x460 0x10094671aa14299a0 0x518d0abf 0x100803 0x1d13b8d0a41355c19d070e2952ad7) (l 0x100946 0x201 0x38d 0xa4 0x1b7 0x144 0x2c0 0x1a) z z)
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
(n (l 0x103bfe9fe4feac20b710953e1fc4842860202449dfb5c2204938338683bf4a1620e906482a411278021d0341fa4d8fca10c3e47d1024fc20f50789f74100480769f640561d1014232140604e80603a4112c06600a3ea8394fa204d363e6b834f927c52008384f827bd2703fd74ce09028d8c375d31360280693d0fe41c09a748 0xe0c157e1d08ea054232e1940893e52620b88aa3388f73e9181c42e917110032c82d0b4200ea901a80921ea015002090872571d0d40b1be218844421ac6b94fa82ec1885930c08497421680ad72325c405c01838548528784f00e074105235844000007804870de0fe1a43407d16e0259f8000420321121a61442508462374860 0xac13d4a7c72e35410b1809c9c62f0c598a04d54031216cf8800313224255898a2f7191d713e115e18471d0b405621204c626e6ba363eb111883f19a7c12d02722d9ac4a4b9940880b913e718a7e4068494e238b4212ea009f585d18715cf81d1a8e29712848503208f109c25462321e1249e01c9eb44140c93270176a01c061c 0x1cca50027ac3000f82c35906a14d048058862111394719cc2e5d3459dae29235142102418b965caae517269727504490a6226fb2265b55ae0c405b3b94719c928252e44494169115c8a94e0a428a10d0c8a09d81c8606d1717ff20b16222a095298a28435d80b4200ea9c7a6f901243d402a0041210e4ae38a090d40b1406359 0x1ae88bfc644484f94980415d2847318d39d422ef9c514056508a6cba210825c8b815e7400a1114507a039e282848390a481af83a188a244d3981552e0343f9b53f02422a91354311442aa8a13f1422e4090c96bb1134e60544a10524036c6ef43d21c95c709106ae69237e86ac6b41113064527d9132daad7062094f2ac8172d 0x48996d56ba3a4417ba1885a48d2c788d70f0594e17d1a4650b08d2208408dd617fc3683000fb058ba13ac167831770731882234614088657188af7c34a195461ce430bb642e800745d020a298e3b422ea165d120c08b24e98987aea23a15d023f869047dc1691150aa0bfe144236f9f5cf284d414851421a2d9413b042484d58 0x8851c68ba88109ab121e0f10238d0428047108632fc3ea28284a488daca0e811947f0d2208ea15059a8408dd7de3a7430aa419006042eac98272a38bc28022c8066401610bea1e42f23619213a62791092c3064016151c4102ea8781efaf41b7c22d42e1d41105c48d200116000f16974c8595153ba74aa1c42da465237e26ac 0x9832a74b0c8be030001e90a20c000cc832d7e0a45109025f9d72eb50ca94406454fd7c0062555984441801fe65c4ab3065c007d1f471c48b2c295ae0473d1e511a0ab1917747484d631a72b04c1a0e65b0620b4a2a0b6838654051d32224031040268a5280c06c010214bba208eb17568a2630ea975284e42221892f0a008ea) (l 0x9152023781c660306945c3b55990142529c061c18c42eb1d426c051e13b4403048d8a2f4d12844d3b3595303f00018b4009458c611ef114a8991206628cec904400ffae24e868411002a31224932ef001ec504441801fc5291af1b5d204831434951b42f9fb054a298450a274922ebd1b419d24692248d3f7ca5913200117253 0x1474c18d00c47977488916c410310031276e37b9592462840fc256a9e254bc852c0480022e53821918201834a2e00a1294319062f54a22e516aa713d71622219b18021086099894846425ae4c45511e640185c1c061c18c72a1a8c218113c60e7e833ca790a5915a049e2334174368431460442e1fc63b0f1013003749d09419 0x8813bf29e4296456812267e212d4840fc256a9e790048952001171d810ca70e96be1d2258f9a02628c218113c6007e5d0da210e02182211ad380050256c695871294030738c10c7990b80a48ac838cc52460088001481ac2cb0080931a25885446286a401be70f30998a05563930c1a45416d0e649870cebca8156099358c88 0x4c50905289821b525e94a0d8bce66008013fe78007d7a059fa1605ed2e4c11da76e83304f3a17589890e3344d2c320c738cf0302b6014cc3296a00f6cb34174368094207e12b54f12a5e42960240019a032e9c28c2e86d22f54a22e516aa713d71622219b180210129464846425ae4c45439b90c12d726198c926696a4b3c52f 0xe0003488c8208e4724003401741991b4a88266c060e2a385423d4075e8402b04e374b9020090608ed05440300adde0d0a3646e063348ed00267c77031c6ceed63c00025ec4a04c199dd24180323549921c130ceb80a0dc0c669ee5468bb85a017c20c128331845440ab8d1e9232028370a506f43728c80133e1a43f9e82a079c 0xa8d3a47a82878d0156c214979e95207343228e0157dea610010780a6a00d886f5e814a2c5fd184fe03062a506f43728c80133e1a43f9e82a079c4c50905289821b525e94a0d8bce66008013fe78007d7a059ec11da478aa425c89ae3a51daef1366a189fe0982837031c74a395ec1197f58ef042f3a3904cd2e02ab8bff03189 0x287f023a0e8bde68c041e1a6087f03329935fb88e0133da084b2051e5579e0a370482837031ae04cd233eee026147e12788a302206000fc7351a03004ca615102ace77099513c151a3d2780a32293f532345dfa9012a5c7e85226ec0cdc68f49193be40803a0da9e06888f547c8eaf1b9074a90ee00c7b40995202208ca9839a 0x8d0f12a407c148a1d5008918344127222168232a60604e81d203000054024770181e2a60dc26c4d1028eb9a56bd012b8051790d7b08b91b00063c48d0cc812057e3b22e86d2630192128d50e080283241499207fe360e4946044a989d3c447f20a1c3af42045de0e887143aa1194c2a20559ceec323628c08953030185a743f9) (l 0x8000f0f0080687018c10832320802aa15902c5e85902cfcf8bd05647f000776819ea5985e78031cfe1058206611f801123a0e8bde68c94c9ac331c50e8a4542927a2869aaf798d23a1658cc418147bc474858b86738490a47421f982c83aa1a3d7a39006b551c64026b90a370506e1b2c93109853346900d72a1781232cb122a 0x80ddbc0f191d5e021e05500cc9893641d69620cc62aa868c92d367f9c3cc389f9f1dc2fc289c0396135525af781d78d23a3902cb198330de07c28bf387987701ef8607205971d03a075d48d111f2f156580ebd191d09ad355ef31a4742c858bb902cb0e8331881bc0f851782738494a444683f98001e49411cb1a200c6587801 0x15ac03688b40496cf2d39811d0c458a142d8e60474ef383188a976b428392088830ef71e52c47240034024686640902bf5f8a217c0c88e1001e8fa89154438f460e280650890503fe1d7a11c8794872ef0685c1e7c1e1004a2bcb89c2538840bac0479280064631a9350a83795203e0ea8675e42f1d0ee8784002a85541dd26e 0x199c2f03e28f1818c46cb42801b845a0c804804306275607b5e23c6259e1e0101b008b50b019843321704e508aa2324d0a028750ad601b645a047cd48d20011611bfd2018142e1d46c0220b887a5db15008c00800e076fcc5561e2e4f5ad61e1d21481697c4ee05e3103108a80305b48f2ee85b1044463124e4996d56b9050ea 0xc810864520a0937501e256b40ddad0a0e623189890037c8b44e92f474cf2050330311f2505e720c9f33300faaae56074f2aec32cb25dc3d43103c481926850143a856b00de22119019088c4022303a5f22ae58689f58696441d332b3580814872649a14050ea15ac031092fe01ed8310b23a5031681919011048a6a20cc8d16 0x403444a48306242c901748a60116925224e1428c7c1e9045ba609948609402514180c2c006662a11f51f0131d95505f00300fdc468230d0ce0f88020918806fe9aa2bf49000f45694f410a4ab1e914e0ec8063a607ec230d0ce1781f100412290225878523c7c8171587563086b5c9c932daad821858d0f81807e618c4cd7f3d 0x45a2a6f097703f24fd1640ca94f554aabd443c14a0de86e519149f348a5130436a4bd2941b179ccc010027fcf00b3dc059eed352d2e4ee09ae5314c222d0129f295127a90c0b40882de010506e06388964f709e2d8b8c91a33a7b46189924e89e2ce839a618112424322a980578c878a76ab2525855e541f92184054a6813051 0x9a654465d332ca8dd6d5fb6bda5ecac8b9617b0ab2280863c0a983709b3129a2051b18a3ee41d395d1b84d80a3d87a4033719172f004a00c098198253e52a24f521805bcba7ae93e49ea2c7ed39554acbd054ca800ff845320a0dc0c6ef22251ce9c9a33e276fd67ac842dc4713119a0c9b5a38e59042f18c471bf03f0001c8) (l 0x3ba4dd3c03abde055040b1497526c8be0261d724a713cd23e2037759292ddc282803a30634033dd4103864dae114a0f8283719e2534d9649ae058d64a4b00d401e12e296d7d0969684ac9420fe1a4d0b618c11da0e08161681f923885454d342564a10c30705ee02cf083e9a784eb8ed34ac06250a73505c63f717b01fd46603 0x6009da18c395ef2ca8992c8298648ae200844fd904dad7e00c08e742eb90121815b8093410cb81048ae2008420fb0c5178cd524bc94202c019b97398401202b21551a4d20f02711f13a4683d40971165cb6b422a4720690781388f89d204d4097d7acf412b27795a20e419a08553e3a07aa844bc9823b446baa95407749baaa8 0x7c3a4ece42024aac063182686d6118b8402001a001330a501028d8fb300c5088925e2d909835aad86d3342849c2340062e6e008ad802768b86670e44020c665913ac53108b40cb9582875011cc0a424d1f30122b880418cfe04698b410a22eb5f8c8758a027506e136028d8de2d9c8eb604c1ad668cc9081a034a08dcadf3efa 0x5c3e34422143641906852f189a3f33adcc63461c9a0c4168a2288c72a308041107943143933299530c1985d3b326841a14f784810f2a64531a2d91306444810d244911b419d0caa260c800fc49de16c8bfc4a02404ba58645f031022a222abae121006318268e9033f0a50d21c2097a89891743689320c95c01210284a005d2d 0x28b9a01eac2b72ab4eb21d28c8855f525314c65fd8e24172f130644cca69532a61903a4f9f2a18d764447782508645b052210ce988b0032423182e7fe4451678790641a54dc12115150cca50018a831d74ae090a4f9342ea11dac5042afa9b190641a001c51d8246600422831434951b42f9e94065214e9013d300322a574631 0x13e65322d386a217483f9fc8914004e4bc270537a21d000ea4a11102c1892805e88b2019372fa844a8cd744500b3e260c8a4e22145a859109484a3a5c8c9736a2e5e6c535a08b7014912446d0674291950642d8be22c00c18e42318ae16904d2ad3e466c9707ab48269569f22200719b258988060862526a571a7e810d962e40 0x73a200c3c00c0007878579c060c5c5f04031b188790bc8d86484e989e4424b0c10f03df6eb4105b3200be85e46c324274c4f22125e40a382ea8781ef9a83f88da741491e41a44099428c292a1e060003e827d0a1350a29eb5d02c23c1e1550d28655187390c20c0067d041456e5fcea900c091b5931c5fa48f97941d0778c814 0x14000260440cb14833086104b4c38022d00cfa911cbec4e488a521063ae8c6139401ce289a10285a766412491c93942503c11a94b4a52048340000442310a4198430825a608b4033ec114a420c75d18c44426840a169d98e44afa4105723d28f8320b63a66c32462791092c3044cab0520a2d42c884a4251d454ae1843e955d1) (l 0x4429aa9ad4c54f3ca092bec49f024200fad11eba41958e7a828321d2e89d94ea9fac52ccdf9d17d4215290a4d22f0c4442e00800209441c98649a7665952d11a94a4092964e686828280004c0881964721483da219560825a608b5840067d89c9114a420c75d18c444a4c1368becc9a1028920128a9688d4a520494b27343414 0x12ca9dd060c8b04563304178ac16d82db18362feddaddaddac15df666d60a6f8388caaec2ec2ec2f82f82f82e92d62c5edeb58bbbaebdebdeb17362dec13dec7b1ee6096d22d22c5ad8b3be4c58d823b04775962bec56d821b6eb6eb1576fd7556d160560560561962a6f52c92c92c92c53de85817ba8b14b68028848cd48852 0xc2801b00174f683c4004c003d38a0016000e0006f59ee1f75ffaff97faa585fe28a845a861fdae98ea3fa5fca7cd206bc029083a5fe14e0a7a55d03659217ee907442a0c947e53420c17f65faa1e54a2bc64a4a7953729e1484099647530a0917f4443a08951c5a60205fcd7e4bf15f820717ef40dafdc94640cafdab4063cf1 0xc01fc01ed3e2885074b0808480600770073262a9420ccc0be0fe006f006b006740a80319cc4d68825499005f454802d802b9fb4014d8814443caf48009e1888500259f053621c940238021909400fc372803b3de801b8019bea164005e19d40159f942028d925098c0c2b2d29890bea009c008c2ea8a890b53aa169400fa6742 0x20226021e1492e45e8042c041c040d40284100ff00fb00f700f300ef00eb4fe90654002200e700e300df1a44e8a72315406d84a51408e53f23015fd4035d26a4f100d300cf7b00196018e0186017e0176016eac8fa27fd3f880598057805580538051804fb0c4444f8026d0fa012e4d8024c023c9a201167e14fa804383d4020 0x22eab9035647940d380d180cf80cd8464065c064c063c062c061c060c05fc05ec05dd30202e602de02d602ce02c602be90d13402b61695c104502ae229204a054c80a92080a7a744ba00a580a388047d2a1080a186840a009f875404ec04dc04cd37a025e4497509a927e8095809386b4048c047cfd20236022e7c53e4904480 0x9958e7516017bd5926922c67f337c0dda20f036e0366af00da8a4924a7aa0d30880b53104805f624a01b648a0c3cc3544d682489aa8ca53035e47d40a72194665a05231edf08f54d0d1f16b4ab0a9c3a511d239e3aaa3ca79ad0678a8a5d261ba86ca687cec850fd41092114b83f5832e562978a08148228a8aa9eeac9361510 0xb5e0ca3f1bd415751d244a31f840ae11a14df53ad510234ad11a542220072a9a17102aa59af6c11839e4b100a92545192a0022c19ca0079d2a6a04d5a1106aa78aa3ea33294aa0f2b44d950900128048811f01d5401442466a4187c3b434af542054b42a08bff400a6a09030ec3079114d60da8a49441c2898845f23d2bde782) (l 0x110381d902073502c2d062ca5254a75317d4541baa208bef2780da83ca4180b18f60f7b66f57cd602f88cc4831b2bd54a5a191c05d80d2d06080534201524652bd58b280e06ea4108ba153c8005d1541bad0a822c574f200204822d4055087ccf501f606fc7028653ac49f8800b3c843a53a94b9718b639380bb1e152153e54f 0x5550750f5f240bc81b5121033b51536690a856e6a05852a54a7508b38151045f7800f43a5295c203ca4152543a5575e43b9971e67ae26080d8045a858043c10c27545057c976a55a900a90a9f2a7028dea5cfe6712e2083c96201524a8a3295eaf363001a00c6c3c0aca2aa90c2754461b013545054c95f25da956a4028240e 0xca6a4003daa3aa7728d0ad8072bc2aaba2d544073d4e11ac0e59254a8a4894fa5440352aa84cc8613cb5b1b28da8aaa4f012e51c6630a2519ea5cad088f35485400f40827a86ea1e05050081c2788912153e546f54cbdc22ec22d4e0104321d2b80f4900e381a50386409483280c0949467aaaa95455e04854421750c0bb4644 0x26e89444153165543001d5342001a52e143d730c0f1886210285433151533ad80709e2240ed40ef80eda0858c2bc38c5e18b05df14d6838a07050cebaca0f065454502969304cbd52b5453dc9dea20fea603c993fe5b381d708bf0560d6cff71f14f7549546c538d6cac737c8958daa8eaa204795e27fa8c46350c89094c4074 0x40161e16de6a297ca393ed593b2b80801e7ca87aa1195ca3ea8e6372a3ca8811f57c8c8a2100910bd52466a442866baa08bff9f81228659565a00207acdf01625592c8133e943a50ed43c52552ac8a0f64c13220d35a6b60065659a986a7e28a54f2284382c4e94465c54d078fa1ef802f89403ce24d000491406f74b16d4223 0x880b0900bec49448a0c3cb07638a003b5412a0b35aec19b6ac224953c1014964cd683f846aa8222548a5ea848a1bbe7e0482d009058df176026956202c8cd48850914377cfc0905a176025be02c5002d671874afb257bf520988d1f197622f9f0a932ab9f220cd5a6ba0e81465729968a622aaea13f559141e25745a14bc425 0x4b571009f4505ac5a50c0080d4515c5df019dd262db8cfba356c4e3798aa10801ff059e51aa660709e224b4b38d18a1b7aeb283c987031472555d427e53a84639a40b01e4c9ff208caa291c5453889c2a07ec07dd5e178034a510e356d0d9e1d2ab4840503e62cbf92440b4503de220c834a630c701d2ab48405e48a6acaa0d3 0x33ad80709e22408b81e01e096ca118c4f3409416f248fea392b8ae382835b3fdc10d8c771bd4e653894fa54a1473485613f714477c017c5d5042ea28a628b8b4720426041eacf131000e28b6bda0ba5355403f5750c9e09d89daa122f94701e8d4f30cc55508419aca3515968f48725260a962a432820b0207080b472acc5b55) (l 0x94439a945a52b0238cca311cdd9ad57509f846d0b9aca002982bc84a3b0565124947515d433fb0612964a43a884b482219d929141cd91295df25179428fff07259e492412abb05552bc95454c2bc745800a7093a128346c5348aa295240002f2801e46aa78840a3f0446043ea417d806f6430ba2a2bd95505228662baa8ea441 0x90e8021517d5f2ff269c0406c09841129acb8987ae8c28a1e8c50db81aa298f44506b29b0429000e080830384f06a45ff49200e3220aea01cfeb29960215d52e7d3324d5831b97f066c00b0010844f25c04250d14922e0492db592e894439a945a52b023b45e5d09640119946268baec1054b80d06019b092507376d644a577c 0x328846a0f41cd66272aa48a1100fe04415ca38cf0b289318a0f45228ab06450ca201ab7e11a55ca38c930ca07c628928c906551d14e958bdc7253f152a51616d2722879e222846091cd2358c8047e045140e2a39a44b1100822766c19d5d03947192407c62845036abe5ea8af807069d8acbd902075d82129cea3507a464d177 0x53241a149944506758bfc4158595e4e309d421536d7131d54b55a4c12514c33411194e75125423108e7310f5c6b51a8311e815a858a3aa824a0914c3341119423108e6932cc4e75341c2371c70242b280ad5920cea3d2e2242e3804560a95940d42283328a552e2ff09546243a2988a08a804539c88aa1186473495652a40227 0xf04da511717e10466008dcee70c55040c9d95ce6124e17e048a514125400fed1e18d455833a8c510288f09368645b8b9303e2944afab00b02a512be9ce00de08bd8e09a4ca28e18aa8c28a1c1032765739890e27d2694af1c97b478745049502fe4a3241a1702018bdc755f48d7b1d14eb50494530cd0446508c4239cc4e7526 0x83012174620b32b9833011bd052b2f01300c52e96656210c0cc04699a0ef11ac8be0003168b1a823b221e08dd0ffc9c84b58d8318540a000279038ffa3e6064d580d0655040302958a65a976a482da7b2c68f1457aac50fa590d9e4bad2a835f1bd448534c380eaa7c284408d827b300ab0b1c2bca4c2be8645275138ac05181 0xac682351d14d95288bc04c5af9fc01a501971619be622986a45a852ab120cfc72f5029531d402091ec02018d563d60601e28b0e2c7055852d3e3ca824001fb01a000fd00d032383e57a824685d58090c0528d49882d0a08061518d45a5330f400a046502c45045719ec3d963478a8a7e29e2a3ba885ea1b8a00011f81a000c78 0xc41aaadf04b58506aab7c06d7f8025b0d0a0fb936ad3b8b6502d6718c2a272884775a2bf4c7c5719c12b89947f290472057d2c86cf27169541af9a2e4faacc0a59e80efac8828f3594d0518c4e51dd45243012985df049e4b3d28500be98431f8aca79a8e65a39d8a7fa918a5ff8241259c07048e0cbd06504f6317f658d1e41) (l 0x54b150e06828c660292ab9114169b454ad341d3c14d9b4e41107d0018ab4401b59188aa28569a425a9f9e03ab889f0a0007f650718c2a4fa83db1dd59000ea0eec7559300da8c2a097c1878a6698a64a2281ed4fe520b8de272e644a9566403ad3289b5698eab716ca16544ff8c2b5562cb812a02a9a6294503dad32805506d5 0x8fcfec8103b209306ba9b4a03ab889f0a000b75e14e21d54e31855e313d44e527d5660528349e80efac8828f3594b15109a0a3192ab912e7e8afd3fd91321082632c8802f0c80022e0345554100caa58a9a0a60292ab911414f33cd4d1f04c565589067e3e29fca3990441727d477564809000260bfb0ba45c108eea0d0d6519 0x4d621beead141f6a611557b2f70595151403a85540a9f41235a4a0560710df57c06b2d3ca1adee06aa50283aa4e023514d4ac56583329c58e450450aff012d6462006f862a9aab4401b535d59000eae227c28002dc41723149f53f1f180045ace318546351dd471504ce283c6cd973f4324620013967e18aa6aa970a200dad3a 0xcd40b5a990c3ebebff4d70c80607a950aaa09dc722a4409cce819069428519bed6780474019abe5d1c603d2651554e41429acf7c9a41ce546a22fbad6b48c00675a929fe4d2b005024a940cf920531694b42a8935be09bc140a04c8055502d7481d5a24e8200c026013a14731497c22da8ddb1b76c90030e0b3a18bc5324c830 0x3d23507d42ff1414a65d816116d554a0585a0c9536547c7f00814504422347c480a6a17bd5091b5085cbe0d2bf15b10a0b5f282c6070814201088d1f121542a0bff1aa0a65a9d2b4287dce785865e10af47af21c14c0cfa51156585c0b451a9522545d43b50b3ce2cd33cce953ed4b2b479267e29062134a3474019ab3004f60 0x4a8342d97ee024bab0145bf47ec049df005f0004f2071c1153cb5100529c6c00260641a038a996bc93554632694132e1f72097b9620f151cc51744c0055481439ee6c416145c5147d807fc8d8340b751c54b65439c935549a5dc8447c544bc2052111a3e243605845b520ca01020505812140192a6ca8f8050614bd1b504fe14 0x13944c040aa50c6bae16a4a7fff4a381016b5572d70b5253fc9a5b22c0140ad3120e712b5023d71420fc902983e238042a352a46a0159d0c5fe900eeac536481c1141a6092d5aaac53d002f18942557d0362822ab820001f2ab40e38297057e01aade804501d4dc505262dd47155b9176a0fec1478d65470cb3e3b182d28b8a8 0x29109aa598a4a242845c67d985122d549b5949582187c9d522d4f756b7c43263c032894cef1c54b752a5432c19750a455c2e6913b200faae48935acd649abf0705ba966282a3ceca3ca89ac51c494851a5712008c15ca670b8510c1d528913eb4d0d1f4294995949c9341b32b0430f8049e510ca62a41a1cb351b56af54d0d1f))
(n (l 0xf82a333ff5ba547eb555b22951c4ac514685e2a02bd6b655aa38852aacd2aee0a7c2f1500cff2b0d8f0089aa37ec1a7ad1061e59944a5a2ca44255327fbb2c04a40a102fa40334021f49183880a6d59a55dc90140a106c5c647320508e100338730bb51fd099fe9bcb719e540d8b20460b152e1452514541c08652138ba9061f 0x415d976454aae91508b352d1415b9130cd90191693231ca245fa865832e52ab2cb8c4348d51952ed552b913d4b32f545552a12ea92255882b302af572885fdc82ab1ade2f2b94affee4b0500d90c8814178d1cac233d16520cb85149451500108aa4b2896ab9a1c3667292aa27aae88a7510794c9b5f12d5ad7054e6afeb84ae 0xa50299ee0e0a04b82a15e29680c0420541454555425402502b8cfb3001450a944a86a980b290a949e03f52e16e3491424528914cab5618aa22b2d0a80300a8282c55aeaa5c150af14b40602102a0a0a00a43165215293c0aae5f2cb018945052ccbe5159401553a431652278008a2e592cac5dd5768161815fba34ea3f3c5e02 0x2d3166b5fa54835aa40a552986b5f23ffca054b1632c71d895e6ca82cf0cde2bacbc1554bc50bd55c1e4a1429b8ae1af5100bb41794067858008aaa091b00e0f1518b5406b2ed43555f6228a93a84eb6519a0105e1411e0b2c399503f2d902005b2a14a77abec4494255248ac0e817ea160086d03a00b1c1625c0882488af8a4 0x1529d441e152be61bab8ae356f806e02492a80a318b3d14d9537952a50a9456faf5106b2d1794067d84ac14bdadb068a886ab5676a840e15058515d4036023f3df00e5b1b80c156025502b80e9462cf455e1411e6cabec37957a423786ea952854a04797ca18a82d7295e8babc5c27629a0a1900c3652c94a33cd5f6052a6ea8 0x3ad61c2a448546d518925f30dd455528142a51a3e5a0302a055a823e2ac525e29d416d46249a185eaca038fb20b7c5529805aa9503885cabe0870882aa448546d55c5112e3f0531a1ca054a942a53195f30dd66016aa3f06e3e087050aaa4249460b6c3179bca003c5ff662c34787b38beb2e14bc516d50d5148c492be2157ca 0xa185f29c7280b65ad0912978a6104c22d83ae5fa9548444c01b028bda001551e225e492ce178a61250362974a56a2816621588f0fb011f9e116c1d7455ec44bea6a7cbd55c5112e50a9e68a00229864a8c2a56a15ad428e253e81719201c4980072944a51fd408244a02c1495439ec0e70876ac22d553452dd552696f8142568 0xa2930947b50627ba858da004044156a08f8ab2c1104c9530be6fb1125159ec54e0f95c941f28d4f35e908de6c3895a5ab6401c00512754811ec35f048443a50b54e154694b2397d882a157cda50b15520051952bd475cc43f14a052a8572507c5c52e976e1f8b1d650295e9b4f2a92195c941f175417390ff2e94bc51b146e5) (l 0x52414c3500c456ac5223298664147650f752a862a8aebb4254184110c0a8ab20992a617cdf625ab6401c006d00ace16368190a220080bab63a8ab2c12ee8af520992a617cdf630097e4bfa35166402ef1e0b632707c5b514864c2360a3da8a80623167ba82eb108e79af4846f68d140a61a28adec025fd2fca641a8a232ad59e 0x8c09078a976aa90375deb247ebaca0f4a14cb58cb485512728c9c5205446504d1e5c4819f803e0b06acf2ae0b407e850f009424d81490069b2111cbcb33800fa64b2510c033054cb58cb48540d5205413479468f2a94c5508c85ca16294838840812014505e62e7da2c3d740d52854814c4504c64135b080516d5b009a504d1c 0x1025c2c021ac08948837805bcf2c385f2b3b9019d8b251648925b4040aa60a5baa76b65a0adc2253580bec796443cacee1d82c9124a0b1f6011e897938ac12361ef2c13479417b845f4a5528532d632d215159c0e01408f500a69ca2042c56a005544f4051c2252a90a82be0170b0d953ac49f6f07735e1d8b295928b24492c 0x93aa760ee173e1baa75893faf2ce5652fcd0554a9522500926a517fe61c2998b1969128051272e148254f1413b2d056f7968fa98ca072866521ba9c2aae0fa5980d19800a2947e71142166acd4a4f92c81550516600e9b97d48840d42350f562ffb31306b6e5104005fa9c2bf9aa40dd55a42ba2383e05e0fc717e8b429781c0 0x4f0330b4831628284db34ca00c2a5ca867610094c009c1c069d658e11cab8052a212ec334108cc41212ec0281080240b1500d40a11c5099c200cf0033094b14e21ca0a6b500243b42ba2380c0c3e07e197e3503950894c717c0202c1a812a82ff2c9e5a27183e0b1470a94cb3d072a0b793aa55a802e810d4102a0b281c02811 0x691a5a4ad142fa950170537818a04a8bca4f386461504c7a56582624040670a806219cc3406703353559e3f43c05b24d92a5eac1f80a2b4206c0882496a2d0581632abf42d91e07e028a8d8110fc1a23402d5004a5422aeac012270701cc34031aad3e500625060e147c030594432e94331d14d3acda4424912c56a2d0432280 0xa00a59f83131709c2f01d5ec00684e0e0061e0616dc132066534c532f96a2b4d16e8ee5b8c131f14ef538d4032354806043233a804ad408808a34fcc12322826299cc3405e28ecb6c14e56780c2de462fd0b656b0420009f80a4ac2228d0bcac1a469692b450bea5405c0bca537818a04a872a2076616b062c420b8149426db0 0xbac08d0f504cb95331221ecb3305a51580c7c2aac466cb807e5ca00b0cad6166f6badb04ba18941050354395103822a4718e1acb596455bf18d45c1ac04162f706361310182467504c631f94f052dd5a6ad556a23c54be5c65528a672a80647a90006d4922ca8ac2c0d00585158581a00a6ac2adc80c5c467bf8dc8c2a2c07a2) (l 0xf0230d03962c0b1f0796005b291af6fdc6d543809e0a30ec0b3f8c07cd0c513158844f3a3061d36bf6d07256210a3e620f05b613e63a2db862825a8c0fbb0b4501d43c267fe0a756e3ed2cbb54808b5dd05d2287c12c7654c9f231a042352c52dc00ca8c1874dafdb48bbed2d331a042023064600c34087a14356d63147f8072 0xe5d8a8d8702558b4f8b8460cddc56d6fa64f55019992cfc8c19795ff2d152298750dbdb898a403ab80198f0798d0ae2b832b0eca5f20192e597a8fc0d0a3aaba6c4a27bf8adadf1d769678d0c8eda7b5a30064e6d7c2153eb00c055718c1e2514952f16f00111841097cf4b00edb4392cd00256da4967850388d18d0a3aacc76 0x55f17145672b1043e04ab7d1f59d6a61a886aaa8108bf56f2033c7854b557ad7748eab34440042dd48daa44aa9ac833b31884e504d5a5508e01c54e65a82f16f001118402541351cb08c58068b713148075700331e0215f8b64c04032a09a8044a292a0f2ae59f8b65235e58b9084cc76db80e2112bec0e37a303eb0a1ed6d18 0x254035f0c0e452918a7fbb0291355715724f78efb021035b5c0816f06aeb281c288aa3aa8f6b39b10851f888d5ee03e958d40d4c0d3c28f874195d8c451985807eaba944a0422fd5bc80cf5c82decd000708d602747bd03302118281a580bf3080d1cd0f9804400d0cb5f824d338b50fa7b27404322148b5067e8098093c1568 0x40fe49846a3929e0a65280642284ca0dad70a06ce3010064da9e0a44a812b7c03630eaa7401fdca85ebb5021914a462866ce4e611b3801032612058322826ae2811e3daae451711d44551314c24010160c8a098448c510f433a06120080b064508d9c0c8858008132254a173c14031ed43854f0562087c5e50fd0c2e44ac8674 0x30d222a83284fb2c1cee523943a5457c775009eabf564fa804ac15b94bd51281e0f32c1522451f90c9c4f048682afc0a940150afd6951981caa40a7fa982a8710953e54632794885608b810b38942651d54cd521d49204470115adea8e78041269c0468800a66292643292404d04399712347d63bd07c509d45c0859bea01b89 0xa4603d50b94dafb9931cbf2c8051e3691847b0d7eb44187aa8ac8a0bfd3a5641411e0dfc0dec0ddcc221c83718f4ce0c54db7dcc98e5f977d692097517d4835b915c68965b950bcbbc08e53110088c229830d124a01adc8ae340dcc1411c516945d59a862206de53061a95d222a8329dca86291ca1d291ea48a8b4a8ba988a63 0x5291580a44918f6a2fa81488554814325b881aaa14a78a9e4b2561e2dd285cf345642cf6558b35dc1c5867757fc30578b335ee84673aa4a732876a1b11f5319046370341184a03ca8148685ce87e51b83a00a477a8f2a93101497ab8ae0b794c8d870cd5a431e81c39924a4394886e31e8c64e2bb24948707063fd2a7e119e6) (l 0xb876a212838f1b0e67aa7eaa4ab28907549159346d280ceaf09950a14f7543942a54a85fa4b0240201a8a12a9b6a0416950bd4b954a9bf0c1405f826a2ac64075ba918e9525cccc7524d497592b0adcc75040d2a9f4485562553d50b501be8f479a8baa8187ab74a173cd252e9402472c859eeab166bbdd08ce754d4e754c94f 0xaad8ad4b9a7056602acead9ac4a0954141327140d50316733606c5b28cc2990cba80053ae15904f6b3cd66553d565526952c1b2acb23bd553579c009a536d78205049541d1b807c05788428c6a08000746950f53e9652103842ad3075500b2a81cf9a2f0ad56308eeb47ba9f0a7caa2aa146c1cd88c7072e0b3fe8057e0e4c6b 0x857f320b84e17dd88a579413006c03a7009e220e86dcfcce951894685270782b6580672a859e060c605aa118c6b1a24a8f29f8a8c2a9ea11545540504c9d5a0967e3aaec86653fc4e0362cd8551c6953cb25940053211c8c99297373c36492507a002a4a2926ab188c8103aaa52a0612c12800904ac629b4a8cf98c2e1385e9f 0x10b3560b1e1ad0a31e7609d66b2ad04567ccc24514ec44a2a84aa6302d560d63089400cc6a5289361382d8a6e1908b35c88312b38b264a5f8629926b251140f43cd3358c9852554945531565594972e696a8a93aa1e0024a2ca4d83cb4b0b42b676526c1443a065225059aa5866d21ee222ed400fb348a7732545ae392848b99 0xa53a8b2a2c2dc802d0a3e972d854c0c0020672e9400d0045454b573306bd881b280432d276b97002090ac174ab5787c609a661a826672fc68ca8a6a4b14250416a2b4a629024bbd0267c33a8a0fbb9505c270dd1e007561a161ad9753e2645942084a10d54b059a8c4a85a892a36062d40527bc9419492c336940543dc6c4c65 0xd651396e4146a27a94cb79a1b5c13eab1cdf732cfd5b530d4a5565429da92b8905d4a62baa0b2838b9026aee659fe65de4858f54bbc55d00b8a60945e09e2096a162bd400a8763384152a3ba96ca8aaa8ca86a962a71287011944e536b52bc22092ec44589829a2a09ae94b982b2847330002a013fb8fa0cc4000575151598ac 0xe659e40629a867a70bd2a33e8ce43968e0de0501601a0e651296f646bb9f8a53a95aab7aa94abaa9d0b9105966a1bc1604bab98281e413a85a52c5d9e57aa061973fac1d78cd4c1806af557a2059ccd5c3018008ab516ca2e28b6b5625c107c8bdc5a57b0b19aaaf1b53e00028055b1bd52659e80178f4b7012054414e553514 0xd340eccdc7880a5329260183ebb108007a120692087cd1407213941553254a85298113cedd4a628d0e68232156027ca372dd5a9aa19976bc11f00a281ea642824028a110148a0eae852e1277500358051a838a37a8f4bdd0cbe06ab6d4d433d385e15a99c872cde0501601a0b754254e851316f646bb9cea94294aa5428e2a09) (l 0x350e97f2350b6bbe9104a0f2c0f1c19f8e0b7ea11541e19a057e23515f6a836a17d26890e0a21a83bf43ced0abe50208160901f8052aec84350905423f15a0575636af101c1622da8086a0eecf8f9f8b7c203d1b3e10176544cee558941db88bf007cb3f08b7a816e0158081a8860fab2ceb5297aa53a92601b46a7af47723b0 0x402552dfa8733c1506530154351155425111701448ffa7a20b11e52d0e20d5400f9a0843500b469c0707a60d3c0f415ef882ccb750d2410fa0eab62952a4983cf322b03b806091497ead1aa2be1e4914a0709032607a22540e12068d380e20ae0082bd840ba8483f10120b229a4821f34501c9055bfd5fc8614992ee85e0240a 0x5bb40bd685994aa65aab81eb60028ade20a81eab82a12aad29e8a632b2280cf1bd402132eb4570816392b4e85c0dc398fc09e51797602dd922e202859b90a12a50a948a512adea8429e6a61298aa12ab4a9a441779672f1a6421293ea06aadca83a9e4a60afc5a6461ab4a9a44177966232ed45d50bcbb18126b7d603868184 0x503508d446b2f082407352ccff740c4951ab10c384aff854aaf78a6a098e8a02299ee006c160eea392ae8a7c2994a199eea63aab85cd0ecbc41a314ab0a6131948e34290c5c2887a82c1454ee507ae40b059ad06ad23510d5c557fff35c94f653154c8543941459880470504d5c5c550a53d54c4569d0b81b8731f813ea2f2ec 0x8c21069ea97cb8110a02e0eb064487849bc1158e95814013151c1519cb2e011454304421000451a119640014719cd3605443340cf0e62bea7caa24a1994661601f900b21210a502ce68729f0a01990a02a856bf16a55a81b02609f512144239a89039840303488a950a150834b97504453516ec044481acb8c71432bc4d52a15 0x32d4eb53f14a2f01090a8068aa8040850118521d146550d08da9bc219389e013b14b852e54ca59705430540f6c540114d3a34142004fe21048512d49d500947acb304d8d52e1596066cf0ce1f6a85285aa15a841e9028068a2946c4a80eaf187c73141ace0580c46643ae59d6a220114d4a339420354b094b1a1aa5a0425fc9c 0x507559550ad18522d4a1f2f54bb5147c12c62b8bf792bd4cd52cc023f2b028080fca55a27bc135047a78049158821f2f5492184de859dbeb122cae169f1f45d520548d6b2c6175d1462f71bc3050294e81240202c29eea452a2ca5da974a3da8b8089cc1314cb52ccb95060b1e1839b84e3328eaabfaa8532a96254a36294b1f 0x25e212b0ae51654ce01c07ce6e5c0555b88528467ea940a5cfae4a51aa28acb0af52b54cd51eb2cc1363142e5145c201b28d85760c23ea8a2abe29209a02f1c32a941f19ac73356731eb04d14596056a8540510bc1b14cd48568c2b50c2d3e3eb47f1c48952352f14a84b89683e6cb2735d05410857a8f7b1d00f7c58bc804bd) (l 0xa2cab2282402062864a34ab04ab958b04a363540b52c7c22782980ab22aeaa80a8058c5b3161a3c3efad9c214a872a785f10abe53a883c7e52b54c42bcbc705f54895235acb185cbd55bd4fa516548b545d4bb52f1462706957641210c52a1340b880faa402c459aa902d19e4d25ba84035503eb221e600761a6af84d1a6b7c5 0x82c81dd842ee72da7770ee7e40f1412dab40aa2c9532740867a976863f5b8862c003fd4cf52e7ca251eb40940bf40b21148653d54e4557142356a929e807573145859a50e40807eaa08a22a9dc8b9c1f789c078a09649adc4316ae04619c003fd4b953a9502504d00533d7732cfeea45c7944a3d61829b5ec6a946c72acaaba2 0x5402408444d5f0438505480d9c644293807f6211f83343d7654615025365d66439aaca89ffaab165cba542d47e0141414e3541946e7b4ca35e1504563d4136414831a80903943450c940b7345422b32b8ceb3a86510174a052e18b9003f73840903fec7d7055164a8529c01095c27202d18621fb63eec1f98154070e0204ac02 0xc081e0b113c54c353457a30c94345081ea228a8e666ab281914ba5228050dc504ab7e652ab42d17fa01c228c19d81a8095e1504563d434544bc88550568309547c4701f871a9d814140420ca100ff50bfd077191428da2ca893a16b280244385054885271381025341f01448fd0c94055242d6f743f08a1b8abaa976ad1972e 0xe285ea55a92681a06a051836982653034502dc20202a84293828dd115250272ac282022c405508539d49c146e6017d410fb53e4a2f06fc02fc2f5450b955955d55a141338b0d1512734e0ace959ccb331557a541150656454a36494121b286aa082d0c2a94a0110121145b38a129c644a9384314c45021995594c35d0a04b892 0xa855f3e142058a0f4014aa1f2aa990aa5a2a782c16cc0b08f1ac57903e4892a36a52a17151d53114d8f3cc50518151c54794c250bb68568fa903b171c4300858e822a84c45c39346b2aaccad100972e110dd4115385428568a84a5ea804c60b8a55ade040d4b9fa0c4e040761a8275138100c0ffc367aa6a452980ad0630022 0x11008ab5141841720ced52c252c68ca9681394e4610834f055c0b511008a6a51b4a101527970104c2214c5c1d60c890f280260d033c398b5a8668a294661601f90000c9172c96ca79ab02cd4430099fe69958a752ce659b1aa8d2c7595e9b4f34d3c4876803f430bacea57a9891d74d25f5353e8aa840f1ade9e01eda24eaa2a 0x3098aabeac5be7ba988a8eaa40ab528eabca0b040ba0b1c91ac443aa9ead51602d5be66d20150bca8f2928a8fa988a312ad8a85690a99ee632990a6b282439571bc4251b2aa09a98e8380fca3fa8e0a9b29f0aa60c75081760d842729b28c02c44784228400395d838552e5d436160499674784228c0a011eb8b5cb550914845) (l 0x2a38a6329665129202dd45c5240106c2158c452ca40a5a299fe7ff872a107c248050789002b5b4ee40f85e00c46e29aca8ea967e33e1542541d56b55b14a2f1a3cbc528d41852c12652b038aca663084e2c5da205fb0846695d22506132a99640f058041f162ea9cb06b515808365e9c02f166b3f2c02d1783e14cd74c00187c 0xa05058627b53f268ec2da858a1c8d574d4935b889aa0ca5cf8433441e7e29d6aaea980a051e32fd40a5388e65b08152ea8c3d730270892905b085e545d625890a9f946ee27abeffe05753594b304d22c67f5f14c8521d4194a7ab547ccda42f2928a8fa988a6329acaea2ba67da960a43aa3aa0ca2950bcab3aa3ea176ebb462 0xc2a7faff5f34008f21bc1c2a4e398584e68011e46209bc0900bdcff56594fcf6894aade0021c2a7fa860aeb280661927b9971e8e38c0a51a99aa64ad7cd508aacac2a956b582b04b60d4225cb980a7a2abaa7aaae600ec1c705943b5051505510cc75329484d8042a5b0987a2895d354457f2107be60eaab9822129c91cf429a 0x443295f119b5f7503e5365d2f544b00886cea94aa09975830acb78251343143221291712407234502610fc652af5843b118a7fa8708d9f3914320baa66eaa8437380eeb2e228ce59a8ba50cb668799ee098052e52954605240eba996abdabacaeaa92618ed2e506912064c60504c51770fd9650c368d7a2cab70fa212ade1e41 0x317d403848aaa6000242200e50455615398680bc51856e318d52e12016545e52cd40a216b7503e52e7d10fc511c6a05132d90b3c105688d00b540128b7d1a0985855535b60680e352f146152411169917545e518b088e6b551cf028cc0d8407a6794d2410f921ed11f81a02f152e16ab6e234c511c6a30ae2688b5680b42ae58 0x52d14bb51754e4555148c1d0003d265560652996a28f8bca532ac4a9928140cd0c514f174cf0801a000d7054515fac19710c22b9aa1aa2934b50b0605132220a250091e0089e06d234660487ac42f171656c016f2801981cb09c390b0a30a8c6a696112d15b95aa71a886cea94aa09975830a163d74801407aa64c5518ea481c 0x6232ff583ea0983cbc638a106d72329c2298665320392b04a4942147d51b000aad7e0b06acd3978260d01b692950bd4e25631510510c8221285ca472b16a59970a5f2ae4a19ecd9f5bd5a3680781f83348b3f6885025e16a8d054717f300bf42d91e036d146a3604414056009832a1faca82d548cf1594c001ea082db005bce4 0x6862fec8467098acd2e4e32b83ad3738c2d89a0ba91896872e664d35c89dea21a9dea20ad2684351d1cef50fd4ef5105474708c6b0e94acb20a882ca4890a0845f4e422da62115d2917945d517145951614575161457515542f5151451514945150a9429582b135487d89aa69898a69896a69894a71623a9c588ca436c465217) (l 0x9ecba171bc9efbc9a9e4a88a480975f48a2e4b2814d8919fd16ad44351548852206fa8ec3d1434d92034d19c2614d54d02896b850fd527d44d536bce653a54f550585fa986a5f281aaa228868b2b2c44d47651d17c3030361089fd4f8a7d4842861402c6512084053d29e126c8193ba211e9682207120090758d23108329e520 0x63fa070920f25560a02a06a6c2ad1e3bafa456770d5505e40a87503e40e0ea1e44b98da06d4c408d6371324f1d6ca2de83154aa5e46b00e20a3c01d838ea2298cab4385854f3248283a8a6571bd12c0336157c559d56855a9503586b305792480975f493ce812b6ca7aaa3cdc9d8a4d29eca062a2ea0929664d29eaa8f372762 0x28b9f70d51e2c4e306579e2a7aa934a481a0578ca05e499ee163975a26822a15abea8e2af280cf0b1b515e550d51c54b055140f1454f35978b8ab1aa8b0f658615945230161a26cc8b7c239af6058328460db5d985006c088da03fa36bc2378d1f4f944cfc71095e79a9bca8e2ab050158656b15035c611b0af9a98afd60cb86 0x51e256addae6507500b5e8e26666126354125c751ebe4aa8c8ae1ab82a78a964a3615e500c775f4f302ce728e29c47e067f9d8a11dcabba6452092e3a8f5f255464570d4560c5a55314cb82ad220bbe73505c6adf3d8b527e5e1200317d24f392ca4ba814511415524ce55035403f0972e8bafa41f7dcf040e468a581c13591b 0x3d163e5a253cb1f4a1a804c791a4945e0df805fa84ca567112f1b0411524a2f06fc5abd89534b628de42208259cdb86dafcc780043750bfe13f8c4a006653b8d8a900dad4af6815bd56b15547d482ce74af87d399ba8a51ba3ea01425422a32a04ee50086fabe5d1cc992406a540944e360802164c05e02e7da253122632b45a 0x49418c003665a2dbc7a37aabd66fa6b15c6f3c825b78b485004e3608021a4c05e041dc33708c4a60d8a09008d92007ca424aaa157bc6ac7a5a070804138d8200860221fb4869281780331b1402364801f29092aa855ef4783104b5e8e214fee3293de632b45e79a0043492a9026a802fde46209c15ee0a11c31bd5120509855a 0x905536d66c27be0d6812aa8e6c29e5b66b02b8fc37b1312693249283d02d54bd5bf5dca16a832a67224d6f83c901524d4e34a142f544a06be004ea542943260116124af925949a50285028d8a38aa4aa172a56a962f06683b668d390a25520402ff282274390240d4333f55205883584c296dea93f14014362866a93a065263d 0x309380b3c21daaaa3c142568c7d1a5a2401570ba0e6d48e7849f35be126c58b98caa1284972a7ea228493295e123c68f848b02de121c0af915b225dcc57355c151f54c87e4a1aa1a7b60a312276120d92ac90da2395488de48823f840fc011a8dc847b640906540152058848a850556656c83907229429acf6711b6ab235c646))
(n (l 0x8294099a54516a2450fe4c8d6fd392439c2f0a6ea94429901885f4e0248bda862df9b9e1c941e898a80400508a08a003aa5ec05ea64a8b5cd6138ae3383ca00066e16a10014225cfa45335f032213b550d570542c7209b71b146f236d1ba85ff28888280382b4448d6be4b47972a36025390152cee35fa48d42518a776515575 0xeb2507a044abd2c388a2e0f748b8de99af810283ea79d8470c015e61fc12d5719f1619be5eadc52355e940c7c853668d05941b212dc35bd20e0ad8a82c7e5181d015568e70f3e16197844a95af704a55a451c15229904b6f0e9aaf4a007a059d8aa94115c152e5cd255ed5a212cc3d02578aef5914835c64cee0d2284ab2b3e3 0xa92a4f28eea05130502800a9d8291512f32d03c95818c2917221989c63161a9b26001e4360c64049d502800ac728a45705400d86650bad4e49a96b7f2097ebfd64899055e07029a8d38466c33fc9d59c92d54a54765579e874ad1b3548943e30a0db63f2c26f71161611740575c2c8d3924025d8e059b83aac0435d867e94a83 0x1a000fd00d03226fee0fad0b618f4b271a651a944eeb0a71be420907950986443d16443ea21235849521530d4c155b9442a119987a0c1bd43895805849479504861abd8d60b1a2c25d6424da934a4faab6ed52a60addade6850f465d2a538c3354c5783341d1c500b3eb9426d50c2a00730381562419f8b0a4a09650792586c 0xaf1634ca25f972a400387cf4cd752e94b9505152374551e54fd58a56417e3089baab1aca907c7b876284c0996c4652915538d522500fc7252f0c9ac6c2e953f55c156955f9540544c937fd41343d45a51a1c3815aabc2954a31b5ca0969d59f527d566712a42b09283430d4c155a157d51c54735dd4a9518c12000fd80d113ab 0x89463713cda558cd606d91faa7dac64269b2c513bae4826793e5887f2b49dab4ea9fade85c91a4abead649abf27141c225964a995cd57455d95804bfa16d4fd75f958c9c1f9900e36a006baa9fca7eaaf8bf19ceb2f1ce500556adf364541c44f3a26aaaa84cb2a7e6d2fa5d450cbd831555e2e09934a8aa90e131c000f41bca 0x9608415010230957456b14d4cbd01a915500946e04ed07f5dd562cd776b8962b3aac32c35ee55270a966918306b80e12a6fc3057841cea52359cce059723c172d4d0fae4ab9aa465f284d7259e28faa4ae96091b0e6d788591bb54fd53eebe4e5c8e0596a687d0055c557258954bd507001381594507d024ef548db354115134 0x442817325fe0fa66280e1d6b3949d4e65385296a5d24c9d815559443500a16ae0a824aa54555ee0081d054ac9848d65264a974a882aac1f80213254e553c54894d045caa1ea3f00414ea902c4004181baa8c2a4009b6197d4654e5608f80d0454015ae3a643254bff3e10887ca92a807304072cd42fd40d4e228a3e398082e14) (l 0x53a46a94aa54a8f2bc2a262bb8a1c3a381dce453b52d553d54f952c51b5c68753d58407401134509be38d5e951b7c64500803a4d15fe514a8d2a167bd2aaf7c456e1f45a561c1d8c8ea44e50294b5524d1e557d43357155d500760e3841ee128006c03ea1315db5639a9e4de48e364a021a55b8ddc3b998a039ce0e85bb8cf29 0x97b63cc118bca93cb4b238772cf4a3aec48f584ddd6504001b880ccd1c00df6462f4fcc00116197530c931ed3cc0081db0307b1d834cad42e906ad5c650f1af000f08c041d880daf56a55935b4806008410a09c6119690f7564d5ab50a1cc20c041160e51e947c4ed7d22629b00e0c3af468cff64105040e17739144d2c50f0b 0x4742450f537514eeac2ab6ad02974af13b1578547150ad7950015c654754e25994714205bce131109de1a9432fcd102ca317bb8a262f47023037391d88a62e0296ac71b060546170e471e60806dd1c0ab03da473c8ed88c09d63c9427382247baf84100a5818eab1cdcf63b0638f330277093279f23323b04c553e51b1d90564 0x365d0c0507500a2ca9a2f44d2c2c506d54870cd58301013ecae33215a838a4f385ea0e285ffc956dd7299aac0a542f27220709c0e43e811adeb570536158d53252c544a53a15f00dc57d58d40d28dbf8909ee193e6329dcb05010210cd61554ac4a98ab2c9954a9830827985803c585402a82a44a092a40a040221525a0dc085 0xc0851cd58c702555a25ca642a62a13fc76281c651fd31619bed2ab064507e5068f28d4568642cdc930c816646baa8ea44a8901f051baca89ffaab165df251c940c78e076281ca990c3e29b06ab07e23ca351ee502dc32a02b25155f8f65cb57714e3433f8045c5248a5a8aeac971bde33980ea9aa8f58e4ac63966bda810a7d0 0xc0ac2aeabeab96a7e2f35871b3d9cef5449c3e1780b1462702882adc235d586c32a40dc81f1827560ca0b144d53814415e1839970e21004030345587503165e99f46f11c7e55a738d0cff17fdc0f0afaae5af359deae33921b0a060abdad56a15585559592559d5cc51ca4aa942830a313a4caec291fba8b017d0ad8150b1d52 0xb3e73aafaa1501442f0d5533566a8c44b00614c85e39e122dce750314bc6a88a2c5ee04013409239d77a0fca0bae49ca0d5539d5ac35ea161620c2c5eea982aa0ea3ccb253215c6fc692a7ebfaafcac02ad2b49679589562958b56315dd5e5898045502d764205b81cb1301bea142ce90daf3754de514a70b896141c2cb9e2b2 0xaaa9aadfaadc3e8baa8a7829616750a2642d428795ff73555b724cb2b42b84e3433fbcaab4aa70ade28e45a50995b2e6ab5681548ca964d464790232a4400e1c01f1b176d57d54595cc5655752f3a818e4940b3b558e5571551552d43284a80413e1175492298a2c2b8def968ce63d659a6cabe28288ea0bc6515e55459433d9) (l 0xf282a8f26a3628f2f200385a238056a8f85097a2efab02accaf25eb5031d02cf15649560553d74209715c00500d422f0a9c6867f73d5d0579d5f357c9428b823506dd3d508d41f728bde29d2b00a0ca895862a11293ce5daa260205b50a17921a2844a17fa58315583524d1370d5960a40257995c6706954255fd5d29cac6aa3 0xf17a21a2846a4f7cc400579d5c6700e6c89c56028c39c591373a23e2ae411a903edca568a62c0691449e3831a82351b7d1d50a3600fdfb56e90c9e4c226528aa177ec8228ab07e745bfeb6d7a1cd9138ac0518c4b4cd5644dce88f86e52b453160348a24f1c11d53fd4f150381aec33f14d83228ab07e6840471a8b9905ab48 0xfe2d619855f8f21e1f40a3f7e579c052f1443f95564507852b05276d85993e2ec459fb2e8a574a89619e58005fa10819819e5ea976a020f2e8a80aa5cf90635012f12804a2106952e55b56aa06ccdd0523411e4e2b014639c1f4a51000749d4eaf927ea851f0bde99449baa014917523f1561146f54f317165acc653e8400eb5 0x514b6ed445a44a5d2287f384994c1433216f22adeacb2976863f6e538cbce0fc5289fe1b25ece648ff55a94ba4993a6552b47a4cbb95116a55372e37f883aec87e8cc0b24942910009380935568a728040e78629b06451560fcbe0950a80428de502201586d2545ebb811beaf8288a0b7be06c51bc82998a0f3750bfe5406e2a 0x303678784dd41027ca992beab2202a582a38020f03654b550194722b4a0116555c8d8e6d380e947564140e1f408eae244332d15dc00801a9dc380096071c272047576452d2354c9d4750082496565d5655551642fa3c94a14b974494220ea80aaf2aa62a395c1442413910543053f046abc053b5aaa90200b4420a6e54bd37 0x658394aa3fa98ce007b78a08f4d5532566540333d52d56495aa53fd2a7eca29bca5328faa9d29bea842b52a6f0421d6ad9e1870a141732aa0f0b375f104873a892a000ae202a8e39c4e468542a79067288003984a5fa8c40a56b55615145d045ce5038f316166dd656e159d56f55a7536956615c69d582d2a042a04216ae278f 0x3b21fa21eaad00c48aa997ce026d556520d4257a940a54e158322801866a132fc52d57e546a172e4934bb4aeca8852302092aa42a67230d31c8cf4feb988b4ad79548c61549552153390b833d3fae2160626792549a8c52b3e8de2eca30ab048d871cb470402948ae13bac0203129eea141bb570155e52476d828461cee6309f 0x5470aa14ad5a807e62a8a2e367cc6622acc2a03702ab8b270aa62c5fd2c31de464a6c93ddb49577649492da56f59630fd606414a43c599aeaf7ba0af1ac4ac3294ea967847224d6fae6cb2b460c1645369dc1538557754f144e5000772bfea0ef8244f53fd450f6ed5a056c143261a81aaf82beea3980869959a500dc6771d57) (l 0xd2e8de5fa015fa92a70a8a87054001d6afa04c5019d9d42a0cc470a8a06554de055f3a5b2d22f08ce915c1082a11c7fc9c832b9f7e2e3800f78abc913fe73216fee815c14072a0811c2aa4ab56b99601f9fabc30e15150e0a8003ad5f4098a033b48a156dc233a475a95c1082a11c7fc9c832b800e2d673216fee815c1408e0e 0x8a8448780184f55fb550d4034b955750ca845551315c157e14df57054de5fa015fb80a75abe81314067385454382a000eb57d026280ce62aa58e3678a2ed2288447033272040a62abc4663103781f154f3194657001c220116b3990b7f740ae0a047072a38550a537d549541d5ab500fc2b1b28435fb82ad9e60a6a01a851f74 0xc85fafc82780ffb5aa08297ea390403609ab279170e003e6386a090d0007820a390bf51f522407bce3508b34abf164508c635471419550141028ea9da8d0ecdab3ead1806197795fc5449c42ff2924e29177d40f52f94720806c13564f22e1c00384a015f855a92eea20f2ced553d434236a71a9c4acca968a7e0bc50ace0488 0x4aa6029100954b34a43f037a8cad2f76a554e2060038e4098dc28f11078a800dc12000342a8ced1ce9484e4419c2553015c204aa59a521f81bd465697ba3a9a9553881cc5800e390f256e1478883d0c5ce5038e2ef875b46bceace6528dd1c509d4e45669495d9bc7015d35ad5a556d57e30414bf51c8201b04d58a443d41051 0x742033e487ab5aa01fa242782309848a2b90b7700c01aa770e028cae0387828152d5579522286a9eaa72a15ac4f780615a806ae10414bf51c8201b04d58a406550f58c0d6ac7ea010414e74391a412e83bd9e0ad7a173c96da0ce719c6a73a5503901bdb60cf50a406550f58c19e26b54001e0afa0515019d546768e74a42720 0x15001cf453ad59c5f88c419f50ade08d0360d5852f0adfa6572d02b46d82806ef1ae04eaf12e8afc6dd2adeae2ab54ad2280641c8bc8ae2f864427528a87294002d08c55698b1d8458540a856c569d403722d27577114de5e157394124a1be5020cb54554780640c282a9e29e532efabfeb6910dc40399a1001bec00386bf31b 0xb8b5cb00a87bb9cb31dcd15001c3e1a0bcb0f750911eaa27a54142bb815754c1b50702ca846e40346694ab54c1271e33a54605000f70543080b1451700b68b13019082603587cf2bcf505731a791a6cc5b55494b154f5e66158091036a2daa26b22d8c098f71205e429db8ce13ac06ab4791295df06943cddc4ba1268e846b20 0x4c3d57801c28fff16d5205e466580543ddce598eee33b02afa002283a0ea30292fb078cda37d54880204c3d141e358e0900958480162850145d555e008dab4c0610ccacf29d2bc202249a3ad4f433cbc01a60386512bc6a1cda741d67258c1754e847a2662bc00b7f00c84133e01709c2f57801a7b019963e9822df2b0900517) (l 0x28a59cf136aa75ad56867772d400236a0da830b8234c749f9ecf2ba42c5ce95e58160c7ba9beaf440b39eaa7a2f04698e907858faa60daa60070a829b4ecaaa8cac0a850019ceb551959e56555a64b0e007ff95898cf42bc3e15934a329d2a75a8b2a332c02a68ab8ce1c6cf670ab61f6c2bf827f42542bd8c75b195109d41e3 0xcc2baa5228f40254b97741429506941455954a67345a0dfa70c8c55520814004585594cc7345a0911c329d43150254b973a90343a569072943c02ca09aebc5857a3719d6836a99b5119096b1bd0d814da28ff27404a964b09b8b6afca820531583001c0c3d2aa32c08b9950557053d08b2f04af2c61583454cf594d4e5475aa 0xea9d8d48701488b2bd0c996c45f48da8f003053ac901e8b028a5814a9caa9caa3ac0aba10a956655094b9706d42750554a62aaaf40928dac2855579a236b0a07801851d60551b3d68386910a85d4864a052a44aa12ab4a5cbac4ba1719c1a36aae7a8050e026bea160560543c0005f84620e01e0001b0a8cb83408159b58b127 0x1772873d402ca6daac6a34a9d48195138e92eb055d4c604a9b7528dcc94df23d08ea8ceac161e07801838d49581d762a228d9f31a89151af6d95b950082ea819d83514d552636ae7c6ca870730e03182aa6d2ac4a3429d48185138e8a95ca00236378a8cf84a9cc56186303c146eb02da6061435521606540cd4534d41650402 0xc6af52bc0ac1806e0d1a0593874aaeca0fa830bb11d5506555bf0f8302b94abba856ae5aa98b81f1b60a0b2ad084b48173f44428a1cb65311de60206895fe547d6140f0030367a6605aadeab4a86412932a96aa32b25d2f4ac12bc11a1c525109172cb9808285c2c1406f2a140b41eaa96ae00daf43943156314f055d94f956d 0xd43256354f153e95b55143d92e970157555cd702d136d97820c2ec42f0bb2842a152a6018d41957a95e0500dd0e0a4469586589157e7a892950e0707cd4fb537546b538d1459b04f3e158c8b77a19d4c7475a18543805c358c20021e2a7d2aba864f06b56d147ec6a8d9e0164ba5c055d557356d95b55e097808542a50895300 0x58516395438398707cd4dd51ad6e4079bb91a022c54b552dd406f6a7c645b98193840c2a86a98e91459b04f3e15b3a8a0f173f845dc914528801a3ed4244161c48a91ca033e34507c007be81707352b79145430800878a9f4adaaaba864fce00d6ada28fd8d51b3c24573394022bc302e0002a543e53f960f500a98ae00daf43 0x8bf46548470355b8507113ce51345406a6b142cd886f52142cb9ae6e5e889c47ae12bbe12aa14ba1a1055475d090593143e6bf94e89ef7093869c14d62858f1d0a0170d358ae12705362b09b8081ff80d539570c051308a12adaa858b24c550d229c6ad52b44ba0abf0ba2291258a3129d6a73216fe30234aacaa251756e15d3) (l 0x73c43d5bb576d41056c96063481e54ee571d4a1f42d7464dda98876d41056c974644b11751e55c756fd4a1f6b5d535048680107c2b5ca118128ec504193e8007ab62a81210d4ec5d039e1e464ee376940f56c553438cada1d4a3409640c1e15c65287d52500868033de653dd4f856b5423435428372ae2a1114c4294adeab888 0x17e8e283bf69819e21498d5a81491c5b61366a6225614c8d876b5d35520e86b454d73444e238c5b35029356a9aaa4c33bcc414c8d876b5c82e2a310e02b8888bf47141df71d07fb44161056f14fa32282ff288b32800e91854af42bcca6191e8cdf3e9452283c14a01b8f0a0222ff3e55af508de15501633397bd51324b86a16 0x8e8ecaf8ae0abd2af82a26b9a82adc2a42ae32f3c858ee2822b030840f4a77ab90a50f84400fd1d386f61fc40b50a94c0513ddc557e2181208404313e828c8f1e157303941a1da85ff6a95595271b259815e866a9c5f0095b854855c6542d4c54de2b270b01156cd502422a804121918822a1f211541153bd46239e486d2add1 0x1054179a4232dc144152685bc2751ae89f54f9cb37060040ad4751135077c135047c140a17a1105721095e8a2bb6af028056b55cdb85729415509936ab612b0513aa9fba7aabdadb00c05e252abc2823ca9584141c44f384081835c84952cfc135c513a54f1426401fe5b356d956950b14204211ae54a03e2885a76a0e3828ea 0x4e9240540207caa4ca77212bdda54b960c054060040ae692a08f3b5160f7f1cb4e5212bc19f71d5ca500fd1e54855c5558b35dc0cf1d0f6a8c4efa2a266d3b92af8282a4028dc6c95b95230d6a8103f94f553bd5bc50478dc2317c13f55055c943a3f2c0286422f6a9caa6d3881b48df4544c5075b157383d545538d06c22105 0x3dbc0a092b64ba5a3e1083530a82820c19449025bacc20b7c155a7060040f047cae00775565550153f54295284184900c008007b5982c042163fa986c14077a0601b20c2b4e8ba8542b54142581b0581de85ef641406fa52020e37902a8ea8107a145841c0b3e81fc8c25030ccff86558050a02efb9884af0fb751966e571660 0xef3102d19ce4191ac5f43c89a1ee53bfd8152a84b01e4a585847946e5f049040ab9a84bf7815ca57595b256e563c1186b5408332a7f29eaa77ab78a08f2294920bcbc8150ea2d1e882bb8ab5a80403d0d2c50595d756e55d1504946e418968372f8118490150fefc71095e0aabb8a0c00808486b6394335ad5c9440aa3aa0400 0x584efe05fb0a127050954650194055103691868b0da8a0e003b0ca6d3a4caed2ac59aeef5a8c4e062885f9544cea5717c92a52be4b0a2da712996250d08216d0f2268b30ce121520d4341851291866a283a54a12a82eaca2b82ae8ae9a95a738902afa2be2b6131936be1b34c42f79e28a0f7854361e082d39df50c9a02cb144) (l 0xc14838e820a905b7166e702bd816ccd31a20b00789432b4460c36e94cff7d55cf42578505a1d530d841aa88a4b12803c0ad270509546559fde75d391e82a81523c535bf7b12b53b9095eefaa66a6502c096e16bc0e098692a08f0b566b7ced4583dfc72d39484af067d47551952b56c8142553dcd573d40853a11e48f40529b4 0x9949453cd3508f24a22a84a02a810b0da800e799a95aa2259f4a01e87a9a151c1b57415dc56ed5bc56f95d65d3d34474122c3815ec491051cd425fbcaa14008569802aa8eaa32b9eaedab6eadc29189ad50353d158253a891292c078090b766a1c1c058089f0d4f5241735146535046b3a80ef2a825ad4f1a865d050534f4f2a 0x8a0ee329e65acfa5fab347c1b57415dc56f96165be0c22219472338735097ef2aa46a42ab94ab82bf2ae7aa26003bb6adba9186c95d340d4f4560d40279bd6a50f98c9b5f06d4c4371324f8dabd0550ea6046b0161ac20ea1639405bf7040d541740e39238888bf077d53541810194a22a84ab3fc140a08b2b9084af4695e157 0x555a56a06b2be5244e39330f053cd3a494e71470d475b5d6d89989f29728b742e0ae2440054f448608000700ade43a19fe8aaab87cd642a412b92e643050b16aab544962a5eab728745714f621809d36ea57050647099ceaeb1d150aadc4020200350a42ae5aae2b916716602e18f24107994ca531dcd28cab9084af48a461a2 0x4d16133d01424e03802e5b564eaa19fd325e3898a9ec9a86ae82e40ffa6ca7aa0b53329321deb13aa9c9d93438a3863a148562171dacb5857182d705181cb94c322b99d6fd09c5243d3f51713a1d45b602e38b7416a7f82e1365c296ac8563a68b8f4c541df3a540410000dd2573d4cffa8e22500862ab15cd703a1131574512 0x7c1f0bc4a2ed2baea9c2e068324ebab0a9aa6b09c2f0ba6d6525c0d97595ac2659dd74016e661585abcf35c6152513018a28d56a733fd222c80e8e12082aaa8a860a6b575542e78aa5103c3a626841417a7f0171b4058b544eb25d17554982c26d901214252154e57596783a8a619d2af50021c00381d5d35a8c28509baa867f 0xab12b8cea7ac24320175cedac68a0c14f57e57701e883a25ea01b874dc09d2b7ca0efc26cc2d693341801d294555582d74320c74418a9629ffec8abacab9943e598bfe015e4be57c5f4ee47f07a098675bf42915785c18781fc1304f95d842b01ff3b55ea3a88a55c10ff0eb476aa7cbac0563a68b8f4e541df53144c0043800 0xb12b80a178d5802ef8fa554144148603a1e48145fcc0373a17c43d8e12c276e14e5758e8a12b719e00578d92583162052c943f13a830aa7a8e08493a072ec2bb6a532ac80e81efc4ea4c2b34181010965208a4ab1aad2a41137576d52f5661038668302fe3b6a176c1515053dd093e77212bca2e8a0e9620520c74418a962a64) (l 0x72905eb27ebbe04957ad42f3b5d466fa6eab4abf8208edaa30e14a5a955355549810409d2d2ab3a93009d19059d45257611305e54c80845073fff5d42ef8648c376d4cff14bb2a1c2bb68375ae26dddc357b06435b49436ad535188d826173a43018a55543a028ba1806e252ad46d87d286096954e957954dd5d957693b28294 0x4aa17fc3938748857a2cf2b28a40101580afabf11015a03543c542fd8f8417dc9d2af2a16a0be63c553f58e542f79603b882e405783fe9703952b07b24e95603b882e40ffa7ea16a4c8c0ad46b57c60b3b38c2c45a8aaa805d858ad4227d2ebc91af0cfa6f1aa8ac5a8a4ab1a954d391e29adf5a56fe26ea77212bced42ff930 0x16806036c036561370e8daa5ed584530f888ba8a6f40237b86b0b6f3dd45459e943a5e8e0d56454bc38ce499d0cd07010649848cd06012caa8a88aa20aad2e88abb4aeea8060274606acf4a292880a5130878a4bfc1aae33ae64022ff655430540959f504f6612695f97f2aa28e5505dc03819a1a66c2b88f895904aa9e890c1 0xaa9ebafa54543d5138fb28c50d51483976d5da50ed4a1f15156bf0c2610544d513088a865dd52995640741055164e40c5260b18262035abd8c559575c5ada0c1e76d060b372e1d2a7aae2acf2b3d2990dab0c0e54543d5138fb2905555507de7543018a755466074520262882a26a876adb343287dac5889590520001b870b27 0xa01bc46afeac5fe185c1a7e70a42cf324d6065f8c85815009422395114fe556553d5c28dd1dd59055d155394a75dc87829e87a8271515848fe098282ac204e6b03c16d2130c18781fc130505456123eec2f68bda851eea2f68a0a89cd810ac2a17043fc3ad1e0aa0aeb015916fba68b8f4f141df8194221c20d52011b2bb4a1d 0xfde041eab481d9f16d12310911df4ef23510469bb419a041041e33bccc3911a8e7829101d81a6c3198ff53edc317831595a55655642d0af988db80c4e13952388dc496b56955953ffdda4eca4c956757653ba833411a0c463911a8e7fabb4830fa22d21545c453555a56b828bc26e9abb6b08aa06015287c3a061b0a1f3cac4a 0x581735351064b0a9edda0b50668fe5041041e147b8093f519dd26546ad2ab2a2baad0a191cf0a6d0190c18fc7f2a9cab60ee56d0203614c56a47863b2a80f56e217ca237125ad59522fd5a550d6e514b4fd57e58c09e2c26e9abc6b08ac4aa50f825dd577d5e041eaa446903b0105f16d125395df4ef20c6e08d009be88e9270 0x609462700d652b72a78a22aba6b7e168500825df551555a5105200a4828609b2fc0a3e22a87406567955cc0377e87aa3f554e5781340550b61b46c292973b943d51d8200f941a262b523d4453b956c07aa3b0b06c48104a729ea89e426e025f9428fe88aea809b75503be7d20cd02c8f94a2287aa7728ecd8913c0c9e0cd2baa))
(n (l 0x53cc9a58a954d511144850f948e22aa117795e057855e637a9c752215b0b3478a8e48f0470565111432b98e5ac8dd554143299a14262035557700e0668699baab53aa4aeca9e883148605353950ff2a948e0749e95d36c1497f53811a06a6ac22ad1a885d63f4ae5a87ca8aaad2b3f28a3e01b9006654345419595500867f289 0x832f9de4722351d223be90053edcc429eaadaab4ac128a2fa1240552554b144657615f301a9e6c948d822caad4b0e29e49e556545b57a15835145c82da804c982550d4fadc5f8a1567432b85abf5659a9a3ef72c4cbf98bfd02541959300f5342a3bc4ae6ab9cae7aba0ac715056c1ff05231cf90196ce5a501432c197077c43 0xa0b86b8f1214d98608d95600840fb2ec8952f60d7634016d205064655ada6991695fb5711cbe004fa504ab6a00a80aa020039c95eb6c317421800a022a440201cc4f34d423c92acaaa2832a9183a8595049fff0987148209fcbd0a28bcf8a852a02a2e2b5411952245aa0d283cae127053249c3780ae89235694c42d4aaf2846 0xcf6156f33a0522bc6b5a4490c20c080861e86b6ab8deb62b74000fd2ae59f8c10a56562956a2521552f81a15ac2bf8680908888a0157545c5145e0b5369dd45675403a4aa5fd50cc54a01a80eaac28e08493a0000e05614fb5b3207bdf757e94bc478a808872f780b02a142bf3083009f55084403a0804a032ce87d94001f698 0xd04ab628006e90d026024aaf3bb07e9762542a9582412811857e1a0ad52f8a8aba60908c0626a9064f2807a3281449511156a757545c58555995145dfa540f114dd231508c07b2ac00f92103f0af2a3d8b8ab98adc12830aa2832362179b5c3f15d61c482301adaa61808717c44511d57952086420e3f6a4ea8b05655b83c881 0x65ba00677f940cf1e135062d383f8b20cce468198d0b19862aaf20871e28000d560c2c0992763fab5518b4e0f84c8fac05403262942bfb79ba1fe51d0067a06b172a9c9a02f1c3571445528d5c5f58155f517540450216a22142d402acaf444d520c9e55adde44740a451c0222beca1cedd63f6a16ab9aae7a890a212a32ab6a 0xafc5cacc3a06d6b124d01e94822867743ceaa2c88b31067323468019bc7a2886a3b368469a20163c5523c12d90df2b04310d4f451d8200344c56b61045c180004353d14762247a12c6a991045da92f2a582f379d6e87f541ef498fcabf6aaa2ed28f86d08c42342c18203358fc29c5cb41176750b29b3e5ea2b143407fb8915e 0x18410e9a05f520bbd01325255d354b9434784af0d1621bd6f5b7917ab5c8b3f8f161859a02f38a0e862557340d48f010312abdf011ff58b1405502556e5acad5e06786c5ed5e34410c20c015944650d0e0a87c0361c48f64047f156af5854831d10c2adeafeabfca037ae45286282570500f440d060c9433fa4434c833d97c42) (l 0x18954b55f9517d433575956f590101103523c040875920b108198c4ab57980ae14791315b95486fca8693024833574d5d654d02c0b613eb816f12e8639aadeb59180491531594a45189f78184de8232933b38d5d2bda5255d657ca46f1525433575946250a3c2a274a9f2c805bd46275854833a898a83be09a2751ae8bd54f9c 0x87416e217c8f241060d6cc338818c4a27bdc64f325e15345b415d44654416dc0d0690c90d1a6a569d2af58d493471d3c53e0d71af57b161a588160a592b287cf3a4cc5705033c024e28246455c9422872865b343c33691caecaf923750d8f5aad85c15fd57fd600587d40946021c121866a52aca82994926f411945e5e40a875 0xf7924ba00d4edb5450e4d6f6c4042818b71208128ec43b3a042c3153386dbf6b497aa68a99ac107ed593589435575d5b255eb95834a86a37404d01a7dd039e1d8acc369f0b39e18a99c36de1a2faf48459fa60ab12c107ed5125310c986aaeaabaeab8aa342f52f0a1a6c1a5c8d17852f55665ac8bf58962e501d6d33ffd6c34 0x1abd6912cda4c51b621aa85abc5487461b7a59ff6e47d602a0195bc64d56a2c413156a70a01abcd19aee15fb86f1ad0ab22a26ab3ab3ca67baccae2fab2a32ac3cb9103141058194c215a88435598d5840016170f03e483861e08b6075a46b7a9039e05a81ea01e260359e100a9644c50001923f16060052885e83058f00003c 0xbaadd16e6b724b3f885b12d60754c07204c59c0ab2894078af041dece884266c9a91e48bc1ca5f1e215f97800da65001b8a3e125c13159454115320000d560c2c0487cec5a8b110d508c02b02ab1469543846cf864939b8240c69564d7560643a6d88657db500ca12eb0064dc106756225b28a822a44dd8463c41ee9264d6848 0xd41e1c8ab1a259c8405504500abea002363e4a8cfa06116c8c3213517944c5421400034330adf9b8a2620a578ad5e0980943599980647895f40b88c3bac4c56d96201203c4e1b2221099b27f9629b14931064be8a1a460216c4b50c9baadd16e6b724b3fc0ea980e4094078b1a02a262883b42d50f5d8b527c325f450d2300c9 0x2c26ae1acff2c302158478882ad6ab529ffe362ad5e0d2f4e72cd1f57bd7a5019de304a2cb098254f31b281ea09a85ca395e1423a90753baa34283e96a2d4a322a2ab452c34b797d50d4abc2a7095350d86fd0191b350961afc1aece0b86b7450e1d6d1073f0c7285e82305aa1cad12b87ef30843aaa9987ca75213942609c81 0x89d3b590c36b83699604b5a4d00ea77957958896395b78b511e2c415d51cf0d9e201d53008c0bca382252a2ba82e81c604e480da9886e2649dd757a0aa1d44ed5385361e0a4106a8f5a0a01eabbaaef2af2a9e28706d968153541810194d503d577957950d9648c3639805258420f803c5216dc0569383d8b25625650fac8a5b) (l 0x5e05739316a191ac5f43c89a2432a90ea92c07929616180552154457b157951814627e09ca057505d252a0e39260406d4c4371324eebabd0550ea276a9c29b0f051ac3547ad0500f55dd577957954f15b65a0130b57ad6a6faaccab3a9069da9e490e08406a0920f55e0590cf206db4a098050c83b25216b04ba9ec55e561351 0x125e106a657bc3aa1bbd7321006eb05c7ad4ca05890b6c8d8f14cca1540b9a626b7c3738af7df074a6154f806c179c371b533e0171fc6f090ff0dbe32dc294c028c0adb2782d6ab32acea41a20ab518556454365e7bba29052a8a7d39cb347e22557bdcc4257bd8b22aaf2bbb281560758215ac0583c89daa70b21c06a0920f5 0x2c0aaf628a56065199d236015bf47b10c506866206556fce051307ffc14a5e24155abe11549952458382982160750df65a95db49c04f579106ea03543545803c98d4550dee6e0eaa97cd0c1cf5e95e1530c0300c6ea082828ae2f8daa5baaf2abdac5aa190bd4828188ec5ac058c2b0de616dcca1040b9bcadf074a6154f806c 0x5e81a4510e160e0e1f549201217c38187d52086ff0f8a39cd10f6a31bb50f4a298fd0f2a2154b1e14332021dd422d921d94122128043850db6772c23f61927b03475047aaeabd287ca8e2c2c211cf20643aaf32605457544941a57970fc1a4abaa22ab628bea7ffb7010f64929543434ca11ae6411d24c0274216c8bf2c14a91 0x85554d186de967fdb91f580a80656f1622d434af0baf246bcfff1b545c5c8a06922032eb5d96205c8b6c3a8572507d7158a549631aacea83cbcd38056954f5555f958bd4e2c32b0aa26286a8ac6ec58869475702070f2f0abbaa36a7ffbc6b57807d3115672cd1f52d4280849211717c840b0b16a864b2033a46acba876a25a8 0xd22a28a993064ec1d556a1a51d50c125c1717714d22a28a990b006a9626d487554756f36154020037640e7c2ca007bc622ac94abba906211c8c4b2e2fac6abc28e4b16a924827ff92c635629518d6fc76585561d402b1aa3aabc28d6a7ff877b818e720c8cc2df46b09a0f24865522a52580f252c2c31aaaaaad47e562f56195 0xe2fab0a4c038f8ca0580713c0f04b9aae8b7f0f14d6f964af1666bb14ac629ee849f56959c528e4a55555f9561562d584e0e561945249189648221001e9250c105e8f948f2b684c9bd24515601f092e0b8a990f645611b55abd60071b0717039ea1abaa1c4cb01dc417207fe760eab29aac45a869e30657cc5e251a5c1714f84 0x7c05cded6a7bca841be02e1d2882324a7c0364f0179e2a5661439589ef7896a67c378465b85c32854a0e4e0b1896d9164d8f0a531aa36a9f0d4f5241735146535046b3858c4838c0b5a9b62d5ea986c29015a5cd575559fd9256794365e659287230bde41a39ee7a12bc2842cb17aa60aaaabf2ac32b0ab16a8a492090888432) (l 0xa8501cad5e6402e005bcca28a83be1c23052f8191d15b2529078acc58a2a6637c40d1225475432e33ad7e119714b2e2f90817540671dd4fff10b38b27a880a51349c5024124bda96808c6e95aa566d43f50c9a40c07ab0329d81307e25f14a270f94228da812a09a806cca87aa0901940856dd415da24ecc2878a0154962a653 0xadbb53f01e02557e1b156e157314545240ea99aae8a9ba8ceb0fa958aa12b7aa1f1a25649402db812c10f6171fd54d94c85320c72c74b1daa86afeaa980f8c511654e0b183c6e0bda944f998784954ac12cdd80f00f56a54280e56af17d45172906183c128b19c845958a0568fc579c10a1e12555a5072f230049bb01e01ead4 0x1d3953e55165138bba9e084817002da25078131633908b284eef91b206497b5838618c2a513a4aa07287eabf2b6c7f8d128251a55abdea4052c10b1c04e1968f953908b29e03f1608b6030a944fb02bad0242e005a35bd4851595d4f65077d1d5479400034330adf9e2a1b37745215ef2f83d2ad7e28b844330da801e61717d4 0x66f6aa61380a4005b442906c5f4c3999436cd5c4157d18b94a441da156817e21987a01193e89ff98b2e7ec434ca20ab4cad7282cb0a0561985894515077cc30688ea894ae338f4ab72ad7e59145ca36c8bdabe40395ee44decaef689610005cf07b141c0b89b29fa8c82de93554dd63a58ed66c581d46b55d14830f82a00a51a 0x5c2608c7a2caf535f4bba8c6a2721c58b5db36855a056c9bf2159495ed5755289d6824aa30a928df5073b3c46cc39b840f84d43f53b09ca898a4afca513c60ab57948068619042506319a50b8df28102b002d6251456305077c384f01d94b9f1d147a364af6a6d153aab4325420aebc6b940b5f4d88505940315d45656b95685 0x35158dda9905bd26aac5aa70a9bab1cb1d2ac4a291f754cd456519d574587d4e41429acf17d546891f118e561b2a75532f921bfa29079a8c2a7e294c6695920e61d1c0b2806c2a9e832545aec17bea118f103a1839f8aef1384e6dea18c0950d6e04a960accabc4ba0d985c68143e298158347a72ada0f03f80d93ac82c4aea8 0xa2ad12c10a9ca945f09a8ac4d558b54e15375639402b429b0a7551c76f964251ad0cfd2d0a0629d5471c1037cb0d1384a72a5d5ba0cfe0f3a069a2a4c8c14a272110dac8ca007b66d02c285b964c50950f4b7e05351c15b756c55b855cc364eb26c826292bf2ad5ebda954a1f0a2f50dee41625756783d8a30342a7ea0b84c21 0x54581a85f68d9481083de94ff132242aa727646ab341c31d031aaf4a60aafaa11285eabfaa240251bd81523287a098038430bdaaf4ad919153dd093ed0a9477b02a46501e3faa9401c41cab47af6abd2b6448dbf4c8a940f0702a57b2e210207931adc9b82a0a0e7b9e84af86d4280e462007c44a2fa8648c37995ba314aca28) (l 0xd60e26cb3a0c31515a551c0bd2ecc8c20caa672aeea2e050414a7dae0117c6780f78e05e946558486728b08014420b86e13a05452f1226a0221cbde02c0ca530832a99cabba8b81410529f6b8040f7b7ca5f19e00ce0200304afca3ea848a18a9c4517605492e2fafea3d2c3ca9948844b261289cd229ac346e891288a4bc703 0x40f793bb775246bbe20136d328a8a0ba992a186d1afdd9052bce81ef33143400ce11a4c2e7de95d1174516d6fc5ba04371d14420f195580530d52b53899eeb928faa122862ac0ac6ca28bbe44754f63ca99254a0dc1a553f5300a016418a019547400820b180a1263541f5d60b973209d2af4b090700c01955f223aa7b16af5d 0xf6d8056555ba3a56c412a9315d58454b9563541f41d2c6b3b1ca9daa74b1ea8c01a146e52fd56b7b48ec069518d426066a83b91c00c3415144a370019c34006df2b3c18d51451d8200344c562a28c6a8a28ec7a122407bd8355b0922b32a58081518d51451d8200344c56922e0c0002a2b4aa31aa28a3b1e84b612452c0891e7 0x5228ab18323962d50480411e518db2540143442eb31c20a1e23c419963e0619f5108b3190110a503c22aad38669537e1829c4f800107a3aa0203252e7daa53080cf99822aa32b1047951c0d0a0ea85ea2a2b4aa02032567d5bf582d5345f8dd051a3c7d5145c6a2fea3d2c3cb1aaa78a9948845c5f0eae0ea6775210b881d3c4 0xf703af8cc5598a85197ee3e833100051d454566a32a90a05a551d0832ea70a141918e60c0545010192905a849bf582d5395eb05cb9904e959158f96701ecac5ab62af9348530863f19548a11cac42a3ca34285ea9caa6aa0619d580002032538973e122d4580ef8972e2ce03d95fe2b46c540e046a112875b0a6bfd2605f0c65 0x9694e219309e5c154e9591518d6ee1dcfc8891c272016d452d8354c9e830815c5548944215448d2a9c060d40c332a1039eca29af85865e5da18fdf756d14032394815169459562146651c88aa8fa91202ca9caa6ea0624f42ef9d58d49a5505960b57054340d1eb70224b92846132864a5948a04b9f1f561e58d54c2114c8a2f 0x5538c6ab8633a9ecb57401920a41ab50010be2c241c030067500aeaabca8b84e16746fc8c359d456368de926459d42e40ffcec4956680e819d503523d7e53154cf760165b556dd4315819699428f1fd42659954517c003e2e25b06a2140b8bec0a94609449a522a1389e552da2d630c850076306cb8145778588af74794f6600 0x46956391128caad808e18611da52ecaf0a0ece6d0b606554594760800d1315a4aa887f443e9103e93016433ab04a62aa5aa67ba86d2aacead328c4ac1a8feaba2a041f709966553088451700aeaace2b5c7b95d07951ec80cfd4b128a019d46a527f641b4caafa8e80110ba9058c084d60431ea0faeb05cb99064153c5645525) (l 0x2151ad43254e1565586540406aac12a7ea99449e4b9f09d66651a91c2a445212fcb8ada28d0a0e29f2a48aa44a9502140203552e7d9c412ab74864f80b81151b4eac1284eb3328d48e1452990a3ca308ac5c5f00a05b4286cbabc2a302d849925aabeb05ac30b09ab1eac82a78b1fa9f4ba202c8f54bb2a5ab099f28567fc5dd 0xe28d2a391e20806c01dbd3562913a52f1662d68508906aa9faaeaad9cb8a392a861125d556456e90c9f01702056546d3ab04a147a24e25cf900a1dac06384eb332946118e15322934ac52228bbfca0fab28aa1b673818e53e54364da2efe9645f0c685228ab091562d5662542b810a60b810230505d0470b42bfca347bc44f15 0x35abd805c0bd0ccf7a8d5e565977b5798f0ad4a8a0e897b9884af28d3c5585591510e15538ae4d2b13c806f098e886963b564953e50a54629195543b996217f869ea140944e0144b88a9eab28b0a1b742033e4b42c0ca0fb88c2615dc0303329dc380cfab80e11ab0ca7caac8a7d2207dfa505936ea01908a2ea8b8ac5aa30a9 0x30f4b47c02a420d4c500100600c2af5060ca0100b09204b7598417182ab4e9ca9e0a4af530d8280ef40c036418569d5750a856a8284b0360b03bd0bdec8280df4a4041c6f7014282262e7afeac02ae7802a35794cf700d482330b0228cca940c31609a0c250d8cf2bc688216c248610600d2a1b19e5389054575602039e7b08 0xa290c941ee984d4222f7c36ae1088c1e2158944ecda8846870491eaa90c804320965553209501532011dd42952cc1214285aacaac1eacda8b0ad4aae41e75014ae2cc4309202a0a0e0515ef0603bbb002c2b0aa9477f0181ee849f5cac4fe70203006952087b0f2897a72acc2b50ab32c44b0612403002001ed660b0108332a5 0x396a05a818a6100802a79208354b660be4ce2066c693438cada0daa9badb81a0d2034004c2b9569d2af5754364beaa2aae55e7041620f9054ce78b556a771d38542427a25f1da81cab62a4c67959f56bd6f359d43a565d45219088c6205688445ff54986 0 0) z z)
z
z
z
z)
open T8 in private def allData : T8 := n ad0 z z z z z z z
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c0_ok : checkRange allData 34 0 (BR.at allData 0 0) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c1_ok : checkRange allData 18 34 (BR.at allData 12 966) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c2_ok : checkRange allData 64 52 (BR.at allData 22 988) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c3_ok : checkRange allData 64 116 (BR.at allData 33 718) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c4_ok : checkRange allData 64 180 (BR.at allData 34 681) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c5_ok : checkRange allData 64 244 (BR.at allData 35 658) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c6_ok : checkRange allData 64 308 (BR.at allData 36 545) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c7_ok : checkRange allData 47 372 (BR.at allData 37 462) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c8_ok : checkRange allData 24 419 (BR.at allData 51 429) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c9_ok : checkRange allData 29 443 (BR.at allData 65 684) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c10_ok : checkRange allData 36 472 (BR.at allData 80 60) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c11_ok : checkRange allData 31 508 (BR.at allData 94 670) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c12_ok : checkRange allData 64 539 (BR.at allData 109 348) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c13_ok : checkRange allData 18 603 (BR.at allData 120 786) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c14_ok : checkRange allData 29 621 (BR.at allData 135 167) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c15_ok : checkRange allData 17 650 (BR.at allData 149 733) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c16_ok : checkRange allData 20 667 (BR.at allData 164 260) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c17_ok : checkRange allData 17 687 (BR.at allData 175 560) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c18_ok : checkRange allData 14 704 (BR.at allData 188 817) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c19_ok : checkRange allData 21 718 (BR.at allData 203 418) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c20_ok : checkRange allData 5 739 (BR.at allData 216 467) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c21_ok : checkRange allData 9 744 (BR.at allData 230 165) = true := by decide +kernel

private theorem core_false {g : Table} (hp : Packet g) (hm : NoMono5 g)
    (hm6 : NoMono6 g) (hj44 : NoJoined44 g) (hj53 : NoJoined53 g)
    (ha : Anchors g) : False := by
  have step := fun k ci wi bit h ok => checkRange_sound hp hm hm6 hj44 hj53 ha allData k ci (BR.at allData wi bit) h ok
  have h : ∀ j < 0, Holds (val g) (unpackClause (multiLits.get 9 j)) := fun _ hj => by omega
  have h := step 34 0 0 0 h c0_ok
  have h := step 18 34 12 966 h c1_ok
  have h := step 64 52 22 988 h c2_ok
  have h := step 64 116 33 718 h c3_ok
  have h := step 64 180 34 681 h c4_ok
  have h := step 64 244 35 658 h c5_ok
  have h := step 64 308 36 545 h c6_ok
  have h := step 47 372 37 462 h c7_ok
  have h := step 24 419 51 429 h c8_ok
  have h := step 29 443 65 684 h c9_ok
  have h := step 36 472 80 60 h c10_ok
  have h := step 31 508 94 670 h c11_ok
  have h := step 64 539 109 348 h c12_ok
  have h := step 18 603 120 786 h c13_ok
  have h := step 29 621 135 167 h c14_ok
  have h := step 17 650 149 733 h c15_ok
  have h := step 20 667 164 260 h c16_ok
  have h := step 17 687 175 560 h c17_ok
  have h := step 14 704 188 817 h c18_ok
  have h := step 21 718 203 418 h c19_ok
  have h := step 5 739 216 467 h c20_ok
  have h := step 9 744 230 165 h c21_ok
  have hlast := h 752 (by omega)
  have hzero : multiLits.get 9 752 = 0 := by decide +kernel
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

end OMA.E107H1R1H3R1H1R1H3

open OMA.E107H1R1H3R1H1R1H3 in
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
  classical
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H1_R1_H3_R1_H1_R1.H3]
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

