import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H1_R1_H3_R1_H1_R1
import Mathlib.Data.Finset.Card
import Mathlib.Order.Fin.Basic

/-!
Bitset-based SubRup and mono5 proof certificate for Erdős Problem 107
step h1h3_r1h1_r1h4.
-/

namespace OMA.E107H1R1H3R1H1R1H4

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
  g 6 7 8 = false ∧ g 7 8 9 = false ∧ g 5 6 7 = true ∧ g 8 9 10 = true ∧ g 3 4 5 = false ∧ g 10 11 12 = true ∧ g 9 10 11 = false ∧ g 7 8 10 = false ∧ g 4 5 6 = true ∧ g 2 3 4 = true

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
(n (l 0x48daac19bdef0048dae6db9ac8ed95e51936270d5afbc12369b1a6f7bc12359b8ed522aafbcde41cd4491926474e95920369acd67af2b63b956a4a8e5210715234a4d91e9ebacd15af37929364815af7bd3a694863aaf369fbade4e55920356bde819448d3a5948 0x48daf19fbecd6befb352a564867af6b0356def0d5aaf436bdef63eaf78156bde0048ef5afbdce4a559212a3648972da68056bde048d6f8359acd0e6f7be3b54799bb66b013bdef824c49401239b8f2d5a9173524048d6fc56cdef8f6d5aa2b34690048d7c1235bd 0x48d778039acd0d66b7a3d95ab05af7be076123048d6ad6ead8c4e9651d3c6b4715a6f7806bdef5f66e3012569b5b6ae3069bcde048daf66eb9ad5ba6e340123de4a5591d6ebd8c4a965219fdebc5b66e30139acd4e55d221a92360048ef9293548048ef781235ef 0x496f8569ade9be6f7809bdef4f1ad2006bcde01a6b342469bf0d5a6f62b356a4a4d51c1256ab004af780125ef63efb369fdbce166f7bc02369ba7eeb380126bd0daf3780123bc8ed51ea3cb59a86548d8056bcd45d5890169acd8acd5a416bcde52de62801235b 0x16f7be6ebacd15ab37a5e96ab055a6f6196247975a6b012356b04d5a6c013def04ef378123bef0048d79192547048d5bc12469b1a6b37801259b86a491a6e98cd63ef7380236bd0055aac1569bc008daf21b956a8f655ae3d96ac9beeb783569bf5b66a325ebacd 0x8ed91e606123508db7be1b34690d5ab363ed9bc8f6da723db59a9bf6f381236de0da6b7835bdef15a77bc1236cf67f7ab22b5369048dafa5db69a4e9a51e1b923697e5aae09123615a6b353c5b484ed59289bcdef0d5a6fa3eb6ad8acd22801256f0048d640123bf 0x5bef73a1b2469095aaf40125bd86d48d856adef0048da4569bcd67ef37a6b978a015a6f41569be0048e7403bcde8b4d5ac1356ab00ef7be3db9ac86a48d63b657a45cd8923cb69a055af3d092314976e6b25eb9ad00496f00bcdef8ed5225293748008daae5d96ab 0x864c9591a36278ed96256eab8c4649d219fbeac004b7bc01259e4f16d1c01569b006f378019acd86a4920156bef06f37be9fbacd0066f3401256b048d5a41235df86588d412356e4a8d520013bef048ef352a56470048d5a5f6bde1a6b7bc12359f465589e195246) (l 0x8f7be3db6ac8f596ad1a2647048e7be0912358f551ed193728048db7c1236ef4ad1e28569bef0495af4012bcd97ada75192348008ef7a6ec9ad4f1a920159acd4f5ad219fbdac08daf3401356b0d6f37a5e6bcd9759e321962370e6b7bc1356bd0d5ab78356bcd 0x8ed962a6febcd0d5a778356bce865892026bdef4acda2a3c547b048dafd3b794a5fa6e34012bef8ad4da859adef5ba6a353d6a4c0066f7819bcde97e6f7802369d8654920056bdf8ed91e80156bc67ef2b4056bce82d8494269acd464d4921b62354ed65297ebd9a 0x5bef6316fde8c464992059acde00496fe1b2359095a6fc256cde5ba7630012bdf04e77be0951265bab2341235bc016f37a9febcd026f3785bcdef41c588d9fcdae015a6f0569bcf86e48d401bdef055b378156bce00737bd0756230048d760961234244c926ed9bc 0x15a6f3917562382e55a80126ef82cc49606312508d5b794d798c86cd5a65e69ad4f16d2a1b65794f1ed28016def0d5e6f4136def86cc9a41239de0d5af7e2d35ab048f7be3d69ac82a448d2a39475baae352936578f71a692b794a0d5a6f069cdef814448c256bde 0x4acda241256bc0048eae3cb5698f2d5e4156def015af3d1b274908ef7bc01369b4f1691e5fbade8b6d5a82569bc08e77be2b956a048d67412369d0056f793c5b7963eb378156abd82c48d415bdef67ef2b93c6b79a7ef3793a564797ada693c6a478ed922801235c 0x8b2d5a80236de0056f3d9fcead63a6f357e9bad015b7bd3b597a0166b355c9b6a82d48d8019bef4f5b1e4056cde8f15e6e6dc78a4a9a5210925140048db65ed9ac97f9af57e9d8c0d5e778013bcd08daf78126bde008ef7c126bcd8f9a6b426bcde048d67801236f 0x4d5b78357abd0d5a77d3d794c979a6f52b374a5f66a30126def45cd8963db56804e6f78023bce5f6ae311a39270048e7a3b957a8f195ee5c679b8f2d5a20951234b0ede43bcdef15af3be6eb8cd5befa313c9a484f169220b512600496ac29bdef5baf6b001259d 0x97f9b340125cf08ef37a5fb9ac004977c19adef048da793d9a4c468a51c1569de056f37a5db69c055a6fc01259f4f56de13d6b78008d67c0236be0056fbc056ade05737bc156bcd9b2de2402368997a5ab53c6b7a8ad95e403569b82584940156bd864c919193527) (l 0x15af37e3e56bd8ad8de412356d85d88d4016cde8658d5c169bde8fb5af23d659b8fae6b4136acd0da73781239be86d88e436acde4a8d91c3569ef08d5a6d07361200f37bc0356bc0d5af3d1857234ad5d2a3cb56b4ed5d29081523004daf15c9b781af37bd3d7b4a 0x55af7d0923474f16de0059ade97eda693d6a48872d5a802359e531ade0569cde4f1a9e23b578a015afbc0235bc872d668159ade4ed5a2a0b92364f1ade26cb78a00495b90856128fd5b780356bd46495200123ef824c49a0963574648d1e3e547d9759ead1a5627 0x4f3be2b347a004ef792d6a4c4b55930356abe048e77e1b3256870d5ac12356c8f715e62b657a04922ac01239f5beb3791956474b0ed5a6fbcde0d5aafd7dbc9a46558a26eb9cd4a558de0b513697ee6ba5eb9ac0af37bd6fce8d095a6fa5fe9bd004977a5e9abd 0x4f5b11c678acd4f571e62b54898ad5228678bce872d5a49acdef0066f7d8fabcd9b6deb0026bcd45c98d42356bd08d5aad2b367900d5b7a0932560049b780123df01a6f352d478c004daf80135698f55af25d69bc9759e6e3eb9ac0d5b378169bcd4e9e520135abd 0x8fd5af23c569b048da7d3c9b564b4f1e63e67bd055b3bd7e9c8d4a9651e1a9256464d91e5fb9ce004b3bc259acd468a5180129de095ab78256abe0a6f37a5f9abe82a44953d694c015a77a3d547c4f5ad30019ade4f5a9e0056abd97e6af65d96ac008d67405bcdf 0x5356de8359def864c91e3d56ab4f1e5280356ab0d66f7a3d657b4a55d20016bde9bfa6b0136bde4acd9280139de0d6af7a3db56c4ace520129acd8fb5a721b326a048e6f57d9bac048db3439bcde5befb34123cde8b0d5ad08351297db3790857124615c901579bc 0x539ae365fb6ae008d6fd5c9b6892d9e2a6db78c6bef37a6fc78a4e5591d5d9b6886e55e80569be81884d42356ef8a58d5c026def8ad8d6507261482d448c0356be0048dba0b3256825849c01256d08e6b34069bde82d855e3e56bc4ed59e607613586a4d581356be 0x15a6f7c01256967efab40126ab97ee6b5072514095af398fadce86c8daa2db56c4b16de25f9ade8ae4da98fabce4689920012cde8b2d5a13c5b7a8f55e701578ab055ab780235cf67ef6b93d5b7a82c48da3a9478008e6ac02359b9be6378019abd82548d802369c) (l 0x4a8d9603569cd8fad5b23ed56b0e6b37a3ec69d8fada763d67ac008e77812569e9ba6f362b34798f715a413cdef04d5af11835248f6d5a63dc56b0049af023cdef0d5e6f036cdef81d849016cdef9bee7786acdef015a6febfecde015b3be3c679a015aaf8569cef 0x464d5222b33568b95e753c9b4a82d848c036def00daf360961289765af001569d825855e3db49a41c58916fabce86d8d5e3db57a53566ac025def08d6f363d59ac8f95e74016bcd979a6f0126cde4b5ed296e9dbc8f59ef12d794c82cd5a61b62374ad5928249acd 0x55b340156be9badeb14c6a78976dab0029def9b65e2c059abf0166af402369f008d6f61b5246008d6f8019abe04de6ae3c54799b71e6a3b579a52d5a280569ab005737a3b64899bf26ba5e96bd048d73a1b9246535ae320b91565b26de12c69489b25e29192635 0xd5afc2356bf1a337be3f569b46cdca63e57bd832d5aa2c63798b95ef62c537b0495af96fad8c86c8da4256bef8ad51a42369bf8708d6c256acd095af353d7a4c095a2ac2569bd8b54da459bcde9765e2e2dc56a97a6f340235de04e6f3402369e872ce6a0b9235 0x4af7be3d678c424991c369bcd8f6d5e23e95ab82e448d2b397a8fa5ab61a924786e495a0651248ad96263c65798b195ee1c256b08d5af13b568901b37bd19362419e6f3e3f5cde831448c05cdef4f56d1d3c5b9a8fef37a0cb12397ef37a1cb2350055afe3cb479 0x4f629325f69de4acdd2436bcef0d5e7352c7b4a5ff7ab00136ef865895c36adef4eda5683469de04e6b78039def0495afe3c659b04db378369bde4a4d960136bcd004e77e1d356b8fb66b039acef4244d190913458fa55b50912478f2d5e10a2648049ab363eb56d 0x469591d3b59485ba72341579bd8f55a6d4d5b8c4f56d2209513686cc9e8359bef8f2d2694c5b9a8f2d5e907132482584dd1936280d1e6f54d798b469649e0b31599799ef65f69be8ad8d5d3d5a7897b66f23d57bc8f55e6e2b648a424548e5fe9ac86588e13b598a 0x66afd6e9d7c52559e25dc69a4ed59ea6fc7ad9bade741569ab9bf1f7a6ec78d8f1526e6ed78a008e6fd4d6a7c4a8dd213d6b7c4e9a5e14a697881d88d60b657946cdd2507261308d5b7e2d537b8b55ef12d3b7a00daf7a0b635708ef37d0a25148b4d2ae2d356c) (l 0x48da253c9a4797adab52d69484b5a53009abef00d6f7a5ed6bd535ade0159bcd83055ae6fc9de87715a61dc56a19e27353b694782c55a53b5648872c8da0cb5699b6de2a8f9cde8ee51e8059bce82a44d89abdef5b6ade13d6a7c00677be1b959a5b2ade20cb19a 0x46cdca10856140495a256fae8c5ba6a30013bdf004a7bd3d564c4f159202369be08e6af93d594c4b169e13c69488b2d66a2eb56c004af393d784c0966b3c25689b0966b782568be004a6f62e56ad00a6f792d5b7882e44965e978b5ba6df16fad8e004af3d6fcd8e 0x4a8e5192c3b7a8ee55e22b9356008ef3e1b32798b0de28013cde4f572261c623587189e62c63578ad9e6a3c656b095af3d4c568a0e6afbc359abf8fee6b21a93464f571191923788b2ce6a3fb56b0049afc0236bf04d5afd3c5a785faf2766fb7de0491a7a6fe7ad 0x87589ed2c794a4acd52a3d658b8b596f22b658a015ab35061325424951c123abd0d1ab34346bde86a48de2d659b0d5e3362d346a874c9a8139abd0d1a734129bcd4b159220b325904daaf63ed6ac9bf66f03578ad004daad4d9a780566af93c9b685beaf353c9b48 0x4d5a24124689864cd581246ab86d8de619326882d84d401356f424d491091524004d5b60b6139468dca069abde004db783579be4284c913cab48468d4914d56ab04d5a765db78a97daf3a5f69ce979ab34015def97da6f65d67bc86d89e50736255fb36697fcdae 0x8db37a19246808e6b791b27484b4da2d0836128fda77a3d65798f5a6f0359bcd4ace6291a2547468d91e3db56b8fe6af63fdbce8f1962d3c7b48420588d4d569b5bebb365d67ac5beb73a5d66bc4ed59256fdebc8f552ae5fdbce8f55eac1245bd004d5b8139abe 0x5b66df26ed78c4f1a51c2356ce8b58d6d0823148f5926e0761258b595f0026bde8fd5af82356be08d5a263f5bde8fd5af40678cd424d45119354786c8d5a2d539b8faeb355c9a788b6da70039abd4b16de92d36ab82d8d660961244b56dea2b669a82d88e60b6129 0x9badeb63964785b6adf0039bcd82a48d409abdf4726d593a5978876d5a14a59785b669e02369ab539aa34569abe9bb5e70679abd4e559e26cb79a9ae9e6801236c4f5ad1c025bce9bb1e2a6fc9ad5bab5f009adef83048d61cb579832c55a6d97ac9ba5e366d978c) (l 0x4f165215dbc6a00af3796fac8d8bb15a96fae8d095aafe1b246a86c922829abdf8bb55b0259bdf97f66f02568bd97f66fa5fd9ab0056f7d8f9acd97b5a694d697c535a9e13d5b4c0095a6d7eab8d04d1e6d4d698c872d5e801bcef055e73a6fc9ab055a77c1569cd 0x5fef378156abf4b11e2a3e647c5ff3ab52b479a5faf2b4056abf08dafbe6dc79b8b15e6e2c639b4f66d2a5f96be095b3bc259bcd0966af63db46c8bb66ae2d956b468a5200129df4f1a11e1b239a4e1591d2c6b789b69e322b547986c95a65fb9de4e9651a5eb9cd 0x4ade6283479bc460dc921c63578f196261c657b09b37be0c615787196265c678a04de6f0679cef8f1922a3c679b4f15a241235cd4f269592d3c565baaf353c9a4604e6afc0139bf5be6f793d5c485316de23cb47853159e13c5b69004dafe2cb69a00966fc59cdef 0x4244c961d32398acd5e8369ace8f6d9e10a36455bb366a5ba69a4f26de14e9b8d8f951a56f9ecd8ee55a60b913686e4d5a0b93569ba6b360b912608d5a793b56478fa51ae2b34894ed5d262b3579830c96c35cdef8f155ac356cef0491e6d2d5b798b0de6c0256bc 0x97daf34016bcf9799e757ebc8d9bfa73423bcef04e6fbc3578bd86d895e2d359b1a6b3bd2d5a4c4b669322a36789bae6b01469bd0d1af3a2c359b42495210926584a8e55d2b39564a9e5216d9bac8fb55a835adef00966f52a35780d5a2f62a96785be7a323db78a 0x9799eb60b135686ccd594c5b7a0491a7609613586d8d643479de4b5e6314d568b8ed55a6091356004daf52a3547824c55a1932488f551aa3d548a4f16e281569ce87149ec1235cf4f669212b36494f569325f69ab97f5af25fd6de86d49e53d894c008d7be5d679c 0x5faf6b14d9a8c8f6d1a97fabde4f56da119572404916f919342786d4d1a3e59ad97faf353b569a976daf21db57a00e6f3e6fd7ce19ef3bc01569f8654d197fdebc82d85661b624a46964913d5b4a8f592ac35acde8fad66a1b356a004ef396fbd78004e6f40139be 0x9a6f7a2e659b82d849c259bde8fdaf792c368b0048f3a3ec6bd8bb1a762b339a09a6b7a3febcd0049a6e2d348c8b4dab209623709a6f352d398b41cd8512b56494ad66291923568748dac39bcef8a8d5a001248a8bb5ab26ec9bd4ede5222d637b82d84de1b6389) (l 0x8d66f50a3514008d5a63f56ce8fd6f35072314096f7bc236acd8248d5a1923568f566ad2d369b015a77e0b2356008d5ad0a23145faf6722b53798b55e6c039abe4b0e9e4039ade46495e23fd9ab4acda692c3b9a424d4492b367a00d5a7c03569d8ff95b62d379b 0x5396e358e9acd9b6de683479ab19e6afa6ed79a19e6b366ec79d055e6ae6dc78919e2afa3b678a9771a6e6ec7ad872cde53d9b485be6e326e97ad19e2af52c5b8a0049b391b25498ad8e251b26498b58e6c2357ab08d626d07263546498de2e657d42498d62d63ab 0x535aa32296478055ab340256ab876d5a869bcef0095b380235ab9b6de726d978a5bb35e16ebd7819e26f83478ab4f5ade96dbc78008efbd6d9a7c5baf5f00236cd19eaf7e0922369b65ead6c9b7a5b66de0059def00566ad2f6c5952959e18f9ade19e7378678cde 0x95a2b6092135166f3be2e53695beae319fdeab08da77a2d56ab87091a41236ad4ed59e21a92388ed9e265fb6ad86548e13d9a7c8e991e23d578a53669f00129be0096f796fbe7897a5b361a93489ba6af56fcd7819eaf793c597a0567378156abe87715e6195247 0x8ae55a22db9ab8bb55ac2369bd9baa3362eb9ad095af7e2db39a864916219236815a6b392d6b788f552300159de4b5a9e18f9bde4f5aa725eb7cd9bf26fa5eb69b8b6cda66da78963ebb3401469b8b2cda401359b8308d6c02cdef5beb2396eac7886c8de829adef 0x86d5224039abf8fd66ac159abf9be737a0cb1390049a7e6f978908e6afe2cb356832cd5a1cb3560055b3e2cb6780d5e6fe3cb46a8f192266fe7cd9bedf360b156a4b1a9e26ea78d9bede2a3c578a8b95b362e568b4a965181256cd4f1591c259def8f6d1a4259abe 0xd1e26e0c336b8acde260c314553571e61b3479830d5ac6789bf8f711e61c65799719e6a0c6137871895e3fc56b0048f3e5f69bc97d9ef12d5c8983184961c63894ee25292d5b8983195ed3d7b488f191ee2c637b8b71a6a2db69a86c95e4236bcf8b0cdac0256cf 0x468e5215d9b78091a77802bdef82c91642579ab0d5e2b0369abe425588c367acd8f59e2a6fd9ce8ee5164159bef0166fbd2a365704d5a7a3e95698fe6afa3e956b86e4dea2a94788fd5a780569ef055a7bd3dbc56048ef3c359acf4ad1a2a3c546b048e2ad5dbc9a) (l 0x1a6f37e6fd9ae8b595ee3e657d86d896509162386e496a3e95ad9759e281256de0da77bd6fde9a099e3350a29454a4d5182469df4ace55e2db46986cce692b395a4b159293c7b5a8b4d6690936488f596f23c659a4ad5a2a2b358a049a6f41278ab4b5e1323ec56a 0x86548dc19acde5ba71f4169cde8a559e22b648987549ec125bcd15aaf78015bcd8b591e41269de86d49a61b526a8f95ab61b926a4f1592a3d679c048def40169de8f996f0679adf5ff7a68359cef53159e4357bde870c9ec0369ab4a4dd617ecd8a8f595f12c574a 0x5a6b781356ad04d5b355f9dab8f652ac346abd531a5e03479be8f9966e1b669a0091afa1b369a82cc55a1b359a8f9af361a93788758eae3d648c004da7e1d93ab428d490349acd004db7c1356df468d49e1d35ab42854921d3569004da74246ade0d1ab7d092346 0x82d44e606513486e49166f97de5fa76b00156898f551e64d578c049177a0951568f651ae0911359bf9ef25ed69d97f9af10a152387596ad1a57245355ab25db79a8f5966a1a63579b6e6ad6fdeac876ce694d5b9a5baf2341257ab0d1e7354b578a5be773a4b579a 0x4204c921b62498fad1a94c5a7804916253d5a485356a3129467886d4da94c9a7886d4e680156ef5395ab41579be04de6f81245bf5fa72b61b52494f16da21cb37a8f95a6e6fd7ae4f55aac1579de5366e312c479a04de6f56d9bbc86d4da4157abd9bb5eae3d546c 0x1a6b7a2d69ac4ad5a24236bce4b0e62e3f69cd0049afa2d96ac8ee59e22db6ac8fb66b60931458fa6af52b79585fa76292b594a4acd5243678bd008db7e2d35698f655b0367abd08daaf62d35684f2ad5801269d4f15a2e1c658b46158926fe78a86d96253d568b 0xd166ae5db9ab4b4ee6a1b259a424551d0623154f5a96026adef8acd1aa3fbade8f6d6303478ad4b56da00356ef82ccd5a2e379b8f995ae3eb56b4b0e5ea3fb9cd0d5a738348bde8b8de74069abd00d6af52d39ab428d4480356df8b99ef40236ef8b9a6b60b6237 0x15a73a3e5bcd8a58de02679ab97eda725fb78a8b55e291a364882484d90735144a964e109341282d4d1a3e59bd8f566f1095612019eaf62d549b97b5af25ed6ab8f591e62e356b8ffa6ae3fb9ae4b0e91a3eb56a8a8d1a0269cde8f295a15c9a680048e26295468))
(n (l 0x82e49580269bd9bf5eb19fbdce8ad8d6826bcef8718dec257bde4f55d2a0b6235009b3791b263582d84a21d237b46c98dd2d5b8a4f15d2908351408d5e6e2d65ab4e95d20235abd82588d51a254800a6b356f9ebc8b64ead1a23478f96b363e579b82d4e6a3e56cd 0x8e6f40256cd008e7360932369bf1e260a927882a449e6f97ab82e46690c9b2682c56691c9a2663e6b393c69789beeb3415bcdf9b69e726fc7ae008d7366ec79a87148d96fbc7a19e2b38678aef8b64daa5f96bd8770de55d9b8ca7eef7a3db48c19e2f7e6e97ab 0x8d66ac235789066afbc19abdf066af781678ab0566af41369ab04d66ac13469b049a6ac1259ab04916f01245ab049167c12459e049167412459b048e6ac09abde019e6ac0678ab0166af80359ab00d5e240269ab005a6ac0139ab004a6ac01245b00491663eb459 0x19e26f059abef166af7c59abde15a6afc569abd0e6af7c39abde0da6af43679ab0d9e3343678ac0d9e2ac359abe0d66af43579ab0d5e2ac3569ab0d5a2ac346bcd0d1a6fc3469be0d1a6f43469bc0d1a6ac3468ab0a6afbc29abde099e2ac2578ab095a6ac239abd 0x4a8e5e12a36784a559e12936784a4d5e12934784648d1517563441d585107561341d58490523144144c9067cdef19ef7bc67bcde19eb7bc67acde19e77bc679bde19e6f34679ade19e6afc678def19e337c678bde19e2f34678ade19e2afc6789de19e27386789bd 0x5faf6297dbc8a5f672297d9b8a5f26e296fde785baf1e16ead785baadf16e9d785ba71e16e9a7d5b6b1e16d9c785b269e14d568c5355a294d56795315a6d4b569a52d5a254b567a52d59e54b56694f26d193c5b464f169193a56784a9a5e12a59784a959e12a4678 0x8ea55a23a94688e995e23a54788e595e23954788e551a22b678a8ad966a2b639a8ad5e6a2b578a8ad5a6a2b539a8acde6a2b378a8acd66a2b349a8acd1662a95788aa55a22936788a4d5e22935688a4d1a21b659a86d8e6a1b324586a55a21a9245864c916053124 0x9ba5f366e978b9b6de266ba78a97fa6ae5ed9ab979a6ae5d978a975a6ae5b978a96d9e6a5b678a96d9a6a4b578a8fb66ae3e59ab8f651aa3d546b8f551a63cb6788f2d1a63c678a8ee51aa3b679a8ed9a6a3b659a8ed5a6a3b549a8ed51aa3b54698ea59e23a9578) (l 0x5bef1e10b564857a6e356f9c8c47269591f9abc82c45a50b19569bf1eae1a9578872d5a0167acd872d9e016789b0059e2415bcef471ad5a6fc7ac4fda9225fc69a9bf1ef13a69454e9a5191b568aa7faaf69fdabe9bf9e6a6fc79a9bb5eb26eb7cd9bade366eb78a 0x9bf2334256adf87491a69edabd8b655b0029bdf8b54dac025bdf0166f7e2d546a9b69e2d6f9c8e048de253d6b8c86a51e18f9bcd5766df13d6a8c4248de13d5b8c5bef66a6eb78b97edab26eb9ab015a73402569d8f591ea3b649a026b3792c9b3600a6af8345bde 0x87491aa2db56b8ba55ae0a92568b655aa2db5688bad5aa2eb56d00d6fbe1b939a86495a21924788b54db11a59378b6cdb22b546a00d6f351a2356055a2ae6eb78c4b569e16eac7d46c8da51a69485beb5e0259aef5ba69e22dc3699b71e2c2569cd9bf1e3025789b 0x9bade7107563497edaad2a593719e2b7c015cdf00566f00159be8aa51a26ea78b9ba9f341236ae0066bbc019acf572ada22ed56a57ef5b00135bd824851e0b229a19e2fbe6f98ce00a6af4029bef004d67c01359e004d6762eb46c4f2ad1e1d23698ba55b43469ef 0xd1aafc5acdef97e6b393d9c4697e737a193235832d6694d6c788a4d1e23cb46809aafbc25689f832c49a0cb236832c4da5fb79c4f5711e1cb269055e6fd3c594708d66fd7dbc895fa6f34015bce8f991ed7fbecd8f95ef0679ace016b3be6ea79d055abbe6fb7ce 0x8718de53d5c8a8b196262c678a4b4ede63fcbde8fdb3792d3c894b0da260c6357831848e0c612783188dd1957488f191a63dc5780d1e2b21dc57a4e559a12b498a15eb7bc0269bc048d6713d5c6997f2f7835689f4b0e95a3f956b0eb37bd3d9c56468e5e20cb39a 0x95a7bc26acde4f1ad6001269e8ea516001569e4ed651e5f9bcd4f56918345bcf091e26c356acf0d1af3d2b348a0096f3e2dc47904b37bd3dbc9a5b6f26a1b24795315a6a0c123b0495e6c1578ac00916f23dc56a870c9e60c31254b571e52b358a4f5f1221c6237 0x576adf0368cde8f716261c326b8f2de266eb79a8f65aae3ed678008f3bc3678ad0d5f7bd0a364708d6fbc135bcd8654d213e9b8c8fa51a80459ef9365e296f9e7892e5e2a3b949a97a5f340139ef004da7803569e82a4d5a3e956c4b0ed1a3f9bcd8fa6f362e96ad) (l 0x8fad6752d594c4f5aeb12c3a4886e48ea2b95788ae55ea6e978c4b1e118129def8b651aa1935688fb51a63c658a4f1e9626f978c424d8a12d894c8acda6a1b226a86a49e2195278864c9e01278ac049e2723b978a099e2b11a39260d5a2fa2d346942449162db578 0x4b0d9292d364a82cd5aa2db46a824d5a20b146904dab780256bd874c9590923489bee6b21d625b4b16d2a1d327b86cd5e4357bcd8acd62436bcdf4b0ed292b37488b5962a2d678a5faf6312d574c42c4d58126bdf4f66de21b625a8f996b65d678b86cca692d3b4c 0x495e253b59788b551a63e578b091a6f8169bdf4f1ee2a1c627b4ed5e253d6b4a97f9a693c5b6a46558dd3d5a6986d4a680259ef86d8a6a3b94794f56e691b362786d4de4679aef4f56e281678cd8edd66a1c625b4b56d2a3e65bd8b195e52d574a0da6f396ebc9d 0x4e6b39091378824491a3b64698658de26fdbde8658d1e1a93475316da01356ef0d26f7d3c6b5a4144c501247ab872da6a3cb47a824491d07352441c549219357842458923d648b8f6d1e813569f0d1eaf412458a97ade296ebc7d63e6f3a5fd6ad00d77bd091546 0x166b3bd1a34288f55ab26d97bc57a76f29fdace8f651b209115604da7791a36288f95ab11a36788f95eb25fe9bc46964a25e669d4b51e2a1b627a85948d412356a05ab3794c5a6804de2adafbdde059e6ac1357895356da14d5a680d1e7383469ce531ade6091245 0x4f66d1c015abd0055ab65e67cd468dc9003bcef972de292b478997f9eb65ec6ad531ae68346ade05673bc159ace8714e681369be4f55ab15d9b7a0055b7c1379de0055b7a5fd7ae04de7341579cd5fef7391a562804d1a761d53ab04da6f4126abd04deaf61db37a 0x86d962a1d657b05af37c157bcd8758e2e1d658b8758e6c1357bd04d66f413579b464d4a25ec6bd048deae3d549b5faaf365feacd4f169a0124789056b37a6fe7ac57af6b25ed6ac976de265fe7ac46558921d527997f6b3909132704926ad3d6a474f5691e1b5239 0xd66b38039ace8b8e6ad1a29784b26d5a3d956a4f26daa2d67bc4b55a2d7e9dbc4ad5d262d37bc8b4d5ee2d349b4fef5e4679bdf0d5e26c36789b5baf62a6cb79b87495a42369df0049b7c157bde8718e2d4c567b8718e6d4c568b04def78169def05af3bd3d5b89) (l 0x8b4de726fb9ce8ff55ae3d656b824c49d1823674b4e5ea3fb9de4f1ed612c7b584f6f1211a27488b592322d67ac4b4ee262d39ac4b15a2c036cde8f9a6f5195648464d92035bcef8b8def62c357b8ff9b352c3b898708dad1b235608e6b3a2eb6ad08dab792c5b68 0x57669a21b34594b0ed200357bc0d166f107341200d1a6e0b53568b8de703579ce00d5ead1b23458fad2363d657a4ad59ea3f65694b55aad0a5712424d95e3fd5784acd95e6ed7bc8b8d5b401245a9be6b7a3f9bde8fe55a52b597a82e4d5c2579bd4a8e558039bdf 0xd5a26e2eb39a08e6fbe3eb79d8bada761b256a4f1a95c03acde4b169a0039bef82d9a695ebd780d26af52d3a798fee6b63db9ab8f6daf0023bcd8bb5a723db4780d9e3394956588b4d1b13fde478f695a23fb9ab8f6d1f23ed48c8a4d1623db69a8b4e6ae0b359a 0x429584a4d59ac8f55eb20b5369468d8914cab78428d04a3f59de8254d18059bcf82e59e23d569c8fd5a763e569d4e959e468bdef8b6d6723c548a8b54eac235def8f55e30569aef9799af65eb6bd095b7be2d548c08daf7e3db79b8b95af51a5623004d5ee2a5468 0xaf3bd6ebcad08d9e252c367b4b0eda23f59ce8f966b23c5469016f3be3f5bce9315e2a0931248f95eb4235bde00d66f80359bc8a4cd592c369b8bad6762db59a1a6b37c239bde8aa4d5a2d569b97f66b25e969d095a7792d3b6882559e00123794f55af13d6bbc 0x8d5ef026bcdf4f15d213c594a8ad4e24269abd0095eae6fd78a86c8de57e9b8c8b996751926384f55d313cab784e95de22d95ab8ba56b62b935a8aa4de11a354708d5a7c23569d939633639567897f9aae2e56ab825449e3e56ab4b0e9a23f59be4f669e1093547 0x4244d1e2e65ad0096b7a296578008d5ba1d24798bb5af002356f008d5b60621258ad8dea2e65bc9bfa6b4259cef0966f3a1c237b8bb1b365e67bc096f3792c5b894b16de53c79484b22d225e678d08d66f22b759a19e6f3a6ec7bd8b996f62c635b0049b3c237bde 0x4f625291a5723) z z z z)
z
z
z
z
z
z)

open T8 in
private def pktPacked : T8 := (n (l 0x56cf369a56ac59ac69bf69cf56be69bd6cef237802362357acde68cd2348356a9bde478d347989bc2569125635798ade469a69ad6bdfabde78cd02352356235b236b48ad6cdf569dcdef6bcd236701259bcd01232478369b2359bcde23699acd8acd013569ac56ab48ac123556bc69bc8abd56bd356b569a6bcf3569478c569b 0x59ad59bdacef069b5bcd35ab8ace23bd0356bcef246913561247569c356c239a01598abc67cf257956de359a246879ac478e357a3578469b468c569e48cd5abd1236489b6def235a356d478f156b156c4acd169b579a479a89cd6bde025689bd256b6abd247905691359459a6bef36ab6acd8acf6acf36bd0124359b36bc1569 0x257b136b39be3bde4789235c46ac8cef378c13699abe016cabcd8bde468d2347789c478aabcf89ac489a346936be3abd247a357b8cde127979bd6ace8aef056b347839abbdef6cde78ab34682379239b1237123b248a569f125979ad46ab58ab468a9abf346b346a69ab6bce9ade4abd013948bc13bc56ef56bf1478256a0134 0x679d56ad56cd235d5bde5acd134689cf379a37898adf67ab67bc36cd019b89ab456b456a25672467123409ab9bce78ac9def679a789b56ce1278259b35bd56df139b248936de12672578479b579b26bc056c68ab59bf125b12bd025968bdabdf79ab6abc45699bcf9abd59ab689c7abd9abc345919ab89adabef9acf23464568 0x357c2678679c69de14595cef346c6aef69be136723ab145647cd146868ce2389378a3bcd69ef78cf69cd78ad67ac56894679457945783567245902341bcd39bc467c19bd345b467abcdf135814791357257a039b3689567b168915790359246a289a367939de59be167b015612696ade03697acd26ab59bc02455bcf01457bcd 0x3568abce68ad67cd67ad678c589a568a56794abc4678345729ab234c234a14671245046702379adf79af48af458c689b26de35890679059b39ac127a59cd3abe38ab1239269a36ef036b2789236d157b289b23581349156a579c035b0459278c7abc7ade57ab356e248c249a01363678239d139d126b69ae79bc2349457c369e 0x79de589d236a134a16ab1345579d347a3458013b5ade0456678d567a9bdf789d57ad578949ab349d79cd349b159a589b16bc12571238237c236868ac589f256c6abe056a367a245a15bc159b49ac135b259a129b129d29bd58be5bdf1248012b8abf78ae347c367c015b8cdfadef489d145b458d69af016b47ac479c69df345a 0x49bd067b26be267926bd237b28bc237a456c345e345c9ace89ce3abc345d245b78bc369d0567039a58bd256d578a36df48ae67bd) z z z z z z z)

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

private def initPktList : List Nat := [0x4567, 0x6789, 0x678a]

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
(n (l 0x44444e5d5ad38f 0x8c1110baad6 0x1a8d30b26844235b 0xd42c97557220804b8d 0x113a24884dc5c62be 0x3584001d13c278843389223a 0x1121000744e892218a436c7b0559a0524cb89e124824650b8002 0x7b48db2c230aa1c7460) (l 0xd403c433da46cd00b51566799611855003c4141271aae1592d3 0x110f18072910985105b41e8a115041 0x4406b080dbaab1442f61504001cdd62d2350845916b009 0x55616e153742e0aa14a23a 0x4201dc78518c2a55660db 0x357c4a419611b2ea6d95e13b6daaad452b9 0x89080428d2 0x1101ac200326dc049750848d56b0a217a16555b45) (l 0x2203584001cd09b7012214ba842424aac5113250a2f42ca35 0x1101ac2000eff4671a136e0244297508414909146 0xd610007290684048d30b649215058 0x880d610007290684049751a636c07aab14416c92235 0xa2a275568916c8c1 0x841a9e3290024411750b6165559a346b0a8b8040 0x220071d651c20053 0x2203584001dfe235) (l 0x4406b08003bfc0a40241f949 0x1106e8d2 0x13068055a3a70ee3ccf13d 0x8403b8f28e28c69ad3 0x420d4038eb469029c791628e300518d3237115c380f 0x44840ff11a05208400a3038f6b86cc8b0d2 0x2106b080038eb46814801147342b0069ab9 0x2106a01d1a0a31a651c5238f) (l 0x2309467f8a49000a4 0x841ac2000f184a305a 0x2106b08003c6128c33c0491b 0x461340a4912223 0x2106b08003c6128c33d5f924 0x1a8078c216c67abf71c46cda0087c4a41961b3 0x420d6100078c216c6794455646df1290658014d9386 0x1101ac2000f184a30cf) (l 0x461556aa1f2132 0x2104611a6aad54132 0x2203584001e309462eae34201a1 0x841ac2000e5206985b19caad139242eae30201a1012ae441059 0x6806 0x8806 0x2a836 0x7808) (l 0xd00f 0x2b838 0xcb13d 0x1d035 0x2c053 0x2d059 0x42083 0x82103) (l 0xe61cb 0x638c2 0x2c83a 0x30842 0x35842 0x35860 0xcc13f 0x3185a))
(n (l 0x638c4 0xb4966 0x4c896 0x688ce 0x8c916 0xb9970 0x36844 0x36862) (l 0xcd141 0x4c08f 0x680c7 0x690c7 0x690d1 0x8c10f 0x8d10f 0xba169) (l 0xba173 0x5208f 0x530a5 0x6f0dd 0x52099 0x6e0d1 0xf61e1 0x99099) (l 0x990a5 0x99125 0x998ea 0xa1932 0x10e9ae 0x6f0d3 0x6909b 0x8d09b) (l 0x9a8ec 0xcf145 0xd8145 0xd819f 0x1009fe 0xa4946 0x153aa4 0x168ace) (l 0x211c20 0x154aa4 0xd0147 0xd9147 0xd91a1 0x11a9b2 0x11aa20 0x108a00) (l 0x109a00 0xda992 0xdb992 0xdb9b4 0x111a00 0x112a00 0xda149 0xdb1a5) (l 0x112213 0x113213 0x113225 0x154297 0x1129b6 0x11c9b6 0x11ca24 0x11da26))
(n (l 0x15faaa 0x160aaa 0x160abe 0x16b2c1 0x16c2d7 0x1ba373 0x215429 0x31c0180f) (l 0xc07969 0xc5793f 0x2cc02941 0x5c60945 0x51c158cb 0x2ae0993d 0x1ca08b5 0xb4a38cd) (l 0x7453863 0x74a28c5 0xfc69947 0x2fca2b5d 0xdb867 0xa4867 0xe349dac1 0xb049dc43) (l 0x24a08b5 0x3ccf8c7 0x3c63a91 0x3c63b2d 0x3df18c7 0x6c40790f 0x3d19969 0x6ca28c3) (l 0xbca38cd 0x344d0813 0x7ca28c5 0xcca38cf 0x10469947 0x5246f85f 0xb0460945 0xdb869) (l 0xe356093d 0xb062193d 0x1175ae93d 0x18c108a7 0x84a28c5 0xd4a38cf 0xb04a08b5 0x34ca3843) (l 0x6dc308a7 0xdb86b 0xe356093f 0x1175ae93f 0xdb899 0xa38d1 0x344d0a3b 0x344d0abf) (l 0x344d0b5b 0x344d0c11 0xb651a973 0x16cdb8a5 0x16c6e949 0x6dc2289b 0x34c22947 0x6dc318a7))
(n (l 0x37c31949 0x515608c5 0x515ae8c5 0xdb86d 0x11286d 0xb4c36a01 0xa486d 0x51d608cf) (l 0xe34a0ac1 0x50621ac1 0x34ca3ac1 0x34ca3b5d 0x104ca38d3 0xe34a2ac1 0xb04a2c43 0x1174a2b5d) (l 0x11d9a5 0x15f9a5 0x1ad9a5 0x1b8a13 0x1c4a97 0x1609b7 0x1ae9b7 0x2099b7) (l 0x16ba25 0x1c5aa9 0x64d6ca39 0x64dc6abd 0x805c7ad3 0x80569c45 0x118542b87 0x160949) (l 0x1ae949 0x209949 0xb5ca4a27 0x525c5aab 0xb64d1a3b 0xe34d1abf 0x845c7ad5 0x11854ab89) (l 0x88dc7ad7 0x1185c5aa7 0xb65c7a37 0x1185c6abb 0x1185c7ad1 0x1185c6ac1 0x780200d 0x800300b) (l 0xc1f04d 0x141f051 0xf82b80b 0x1c1f053 0x10004853 0x1002c80f 0x16c20013 0x20638b4) (l 0x508bc 0x80620a1 0xd0670a1 0x348210a1 0xd08b0a1 0x500508b4 0x2848c03a 0x468210a1))
(n (l 0x308a20a1 0x518508cc 0x110690a3 0x1108d0a3 0x510518c4 0x518518ce 0x4310f1e1 0x599191e1) (l 0x8e8cd1e1 0x528d2 0x5291a 0x29463144 0x518528d0 0x344d0974 0x374ba1a3 0x494da974) (l 0x3acba1a5 0x4ccdb974 0xa1974 0x7891d99d 0x3754aa66 0x4cd332a9 0x7ed69a66 0x51913201) (l 0x804d023a 0x1009b2 0x51942aaa 0x51968aaa 0x68142abe 0x6815f2d1 0xa15072d4 0xb44d92c0) (l 0xa156b220 0xa151a2d8 0x519c2b46 0xc8507370 0xe2190a92 0xe214936d 0x6c9ae36d 0xc85c52a4) (l 0xe29b6aa4 0xc851a374 0xe3190ab8 0xe31b6ab8 0xc85c72ce 0x1181ebb82 0x8e9129a2 0xaa4d12be) (l 0xaa5082d4 0xaa51b2d8 0xe315d345 0xb4dc7b46 0x1185fe387 0x1185c5c2a 0x7007803 0x3c638b2) (l 0x4f00790f 0x1049e09b 0x3cb4954 0x2cca096c 0x304a296c 0xec4c8b4 0x2d02189b 0x29c308b4))
(n (l 0x358b4 0x4f82189b 0x4f853861 0x67c63956 0x2eca1956 0x51461956 0x6dc50956 0x5246c956) (l 0x590a08b5 0x590a38cd 0x6dcb20a1 0x364b2149 0x5b8a08b5 0x514b70c3 0x6dc5096e 0x4c8c4) (l 0x16c528c4 0x16c670a5 0x338318a7 0x16c5290c 0x458318a7 0x4c940 0x16ca00a5 0x114a009b) (l 0x18c53940 0x36940 0x344b31a1 0x598d9919 0x2f4b3143 0x598a38cf 0x28cb31b7 0x36ca4966) (l 0x5c0a28c5 0x5c0a38cf 0x28cb81b7 0x36ca4970 0x668d9919 0x894ef0a3 0x3451720f 0x1b500a2e) (l 0x3452c293 0xae52c173 0x465462a5 0x5057a35d 0x505aeb7c 0x294b41b7 0x51c69974 0x29cdb974) (l 0x5246f974 0x6dc5399e 0xb04a2a66 0xaa453a90 0x5158135d 0x515aeb80 0x104ca2c50 0xdb9a0) (l 0xdb9b2 0x112a0e 0x109a34 0x112a34 0x8d113949 0x154a92 0x64d492bd 0x805492d3))
(n (l 0x6d5492c1 0x88d492d7 0x14bab8 0x154ab8 0x8055c2d3 0xaaca4ab8 0xae108ad5 0xae111ad7) (l 0x14bace 0x154ace 0x52555ace 0x64d97359 0xcb9c5aa7 0xcb968b8f 0x1a2b54 0xd5142b87) (l 0xd51c4a95 0xd51c5aa7 0xd5168b8f 0x1a2b6a 0xa15b5387 0xe25b5295 0xe2db52a7 0x1a2b82) (l 0xe0900b6f 0x525c1347 0xe0908b71 0x88dc1373 0x1fdc20 0x1081fe949 0xff629149 0x10fa2eb5d) (l 0xb0621c58 0x2ea1056b38e 0x4406b080039481a616c511242890a020235 0x2203584001e30946 0x2309471a68916ca27 0x3584001c51a35 0x11860917558029051970 0x2203584401e309470801088d8521803ad1a2b871ae180138e) (l 0x494db970 0x3584011003c61 0x988c0104a31a0156e2ccb93d 0x1101ac2000e104a31404746d9c58cf 0x2203500f180209751a689d151b7 0x2242000f18020a3428c89d071b6476679490ce 0x1101ac2000e1051a2272806d91d9a0524cb85585b 0x1a8078c01051a0d344e8acd09b6) (l 0x841a8070828d0a40d344e8acd08047161a16cb8f 0x4406b08003841 0x880d40384071649042167 0x1101ac2000e8d15414636c68067809 0xd403817012f5da9971 0x4406b080038d3 0x880d610007 0xaf9009a0) (l 0x2106a0186980902e1488da122c6ff06eaaa 0x841a8d301228d559b7 0x6a16c048174705c4db0cf 0x4400c34c0484057058dfe8ce 0x104db3583bc7b169ace 0x6a024db2bc5707b1b7ac1 0x104db11b340ae0cba01 0x880d610009))
(n (l 0x14682010d6ba2c59cc80f68a4 0xa4506b59b9220 0xc1c946236290a8a3a82010d41b1f5ace3e12320 0x336c06cf636f106ae15e442 0x193303620e21ac1 0x7348daa8658e388b460 0x3267b1b7c42556515c62a4 0x3b1a600cd019319a06cfd1ec6de15e21145) (l 0x3532264c6784384a6c9c6460 0x220358402908d9a0 0x357cac5bd951 0x10a5d421a3a820d6861a2759c31155b8b 0x1101ac2014846c21839 0x3a78c4291b08620152b8f 0x220358402908d843 0xd4018cf2a28d1b8321) (l 0x6a214018a43425d40daa410051513946 0x5238f28c51608408689115382d7 0x1c7957468b5068a85 0x1a885010290d09750363115238f5a0204a3133 0x108069803342281c3a3b 0x1a88539a34c018a4214a915c38e810d4907147 0x148311522d7810ad8a338a 0x357f42146980314846cba99f03631152965) (l 0x840214e68d3006685529641a0339c7146 0x4202eae3e3038a 0x16471ed70262d3 0x4406b0805211b 0x1101ac20 0x220ed08600c2d8fd36c5185a8a5 0x880d48d81a36c780a8ad2 0x8d84336c5d569a01) (l 0x1100d425698e38ffc60 0x880d48d81a36c7b0a8c5d 0x880d48d81a36c0e4f6151 0xd42180319e64cc88393d9095b793f578b45559b2 0x1100d0393feb4cbac25232b0468b8d 0x4406a46c0d1b6 0x865d56b38e 0x1121091b086214db8a43c6804fd950) (l 0x22421236068db8d3 0x880d48d81a 0xd8433644f4f038e 0x1083584246c0d843 0x4406a06dc79b2 0x1083523606dc79b3006215008c1 0x2d9b71a64c8ea42a6e0a14d1441 0x4484206c2138f2ea020dba3b) (l 0x5d51d1325568d5b82a8 0x1101a91b71eb48041b7 0x22035236e3d69008 0x8846dc797523016d0083f2e03396035c32b048291b6 0x1c79755a40fcb835c8241486e226 0x4406a46dc7ad226616c1f9700806dc410d2 0x236e3cba9de2184602da0107e5c067052342491428d3 0x880d48db8f5a44cc52003) (l 0x1c79750825254aa35 0x38f2eab4829041824d7028949 0x880d48db8f5a44cc520d2 0xd48db8f2ea024ef10c14834c20c12556a146dc61 0x8d975402105601a0 0x4406ae3cba80926616c010d30806846ec6057caac03b8b 0x35236e3c0491621816c010d30806d63038928e01c51171 0x4cc2d8020806dd53170)))
open T8 in private def ml1 : T8 := (n
(n (l 0x880d5c7975012430998a44020086984036caa0a400f 0x1101a91b71eb48998a4 0x1c78d34491856c947 0x22e4548e88d80f14a34450a21 0x1c7c6145ca14d08d1 0x1c7c615b216c6820e 0x1c7c615b26cd00a26 0x1c7c615b283e088a4) (l 0x1c7ad20d84cc22008 0x71f1856ca0f 0x71f1856c808 0x38f8c2b641080723629451a01 0x2452859 0x38f8c2b6569044 0xe3e30ad9 0xe3e30ad3) (l 0x71f1851a82101234cf1b7029051955834 0x1c7c6146a110048d3550290a2835 0x8c23711daaa 0x112ad4088348749e2 0x1c7c6146a06c6e05b234aadc51702cc77801175 0x71f18512844 0x36e10c998df0c615c2023b 0x71f18512808) (l 0x38f8c2894ef003 0x8c28d422809526520ba8dc0bce3430043 0x71f18512a3b 0x71f184228df422164baa3303cb314ab21036280410d9 0x1c7a3508ac7c049a355637620388266181640a4 0xdb8450128cd178a5 0xe3e30a25 0x71f18555845) (l 0xe3e30aab 0x71f184d28dc 0x71f18410944 0x1c7c61 0x38f5b2668cb1b60428d0048585a11162c8c5 0x678bf8c4 0x38f4488ed6c844 0x1c7a24476b65c5808) (l 0x71eb64cd04571602401956068cb80e0a4 0x71e8ed6c84571602401c45 0x1c7a24476b65c5803 0xcd05b03c888079b5 0x38f4488ed6c8090042908d32f 0x1c7a24476b65c58a4 0x71f0ad1223b 0x38f474294cd045) (l 0x23009800e024a30cf340e2ca2835 0x38f474b645299a 0x71e8e96c8a5012340db19c 0x5718c51c218dd19e5c5122b35a4e34ab38e 0x807020060130630d20300b142806 0x4a930866cc8b8cf6b8e3d6a2d7 0x90ae10cb8b8f45e5146ead9 0x242b8c628ea4c21a8500e33cb894871eb496b224) (l 0x431be06d13949 0x869a2736210c36b8e 0x4917449185baa3b442a34028b5 0x12114680d300e45c2186c082b5e309552a2dd4db0b5 0x8a89d123712eac855f38c 0x680d3083181c41b6 0x1a6e3820ad6 0x39629022a27366e3817842236014db460))
(n (l 0xe58a408a31913aab230e3817842236014619b6 0x290680d344ee3c20ad7 0x48a144ee3ccdad7 0x100e0400f8260d0 0x14834d1204144e6da30388 0x8418a11a601c8bad95ae10c162273621b0178af36d184d0201 0x807045142434628d100e0d1c72d708606016227 0x1208053861) (l 0x24e58a408a01dc70422365d555ac02aed68ffc60 0x5204500e8811395757cc7e22372 0x1d8451a264cc891b84a6da3038c 0x483b3962901c8451423146880771c64cc884205e5d5131b6 0x4528c01caba3a5ace2c8da85 0x115699ec2366456035d 0x100e0400f826007 0x48a41ba01831a00) (l 0x1233c031b7 0x208a434518d319e018318430826cd13b8e 0x201c0801f04c 0x8228d044e0d0dba215ae4d4218d3 0x72c22b8e44e280d0aab264dce148d3 0x40381003e1a0e3913807 0x4238228d071c89c0308d21a18c2184136c6c48d0d3 0x100e0400f86838e) (l 0x91062902b8451a0e3d139b658010c20834 0x918c89d6c8c57160d4a3971 0x4290228d071e89cdb84308201c1a146 0x4038228c671e89cdb82f086060a38cf 0x8308a341c7a2736e10803946 0x8a8d5b5975 0x201c0801f0d0 0xa43fee3160ab8) (l 0x420c100d371c89cdb04308201c8bc617186815c9b1 0x4038100d15aeaac178430300b1418a022f185c6a34 0x907620ce58a408a345c722736c0bc21460 0x488308a3456ca27266dd56b99321a508179758c26c8cf4256de7b1b983751a079239ff 0x4544eb5c2089b 0x120ec4180a14811468ad944e6d96b90d28430c1781923601e30b8c 0x3b1480e4228d144e6d96b91b00f185c69ff 0x38e2367800d843) (l 0x241d8451a22bd134256de7b0c8aab00e6da30b8c 0x120ec419cb1480e4228d118a2bdc722605e108039b6 0x120ec520d171e6d88d117 0x8100d171e10d1d38b23689c03a01 0x29022b8f36c46d60200 0x8314811469b8f00e6d88da00 0x241d8831480e4228d171e108039b6 0x91062902294671e108039b7474d6a081552e655c0f227) (l 0x40381003e 0x21060801fb8e1a010cdb22736201d00c60 0x2106081c70d00866d9139b136601e30ac1 0x1220dc71335ae434d8a21403185c69a0 0x488307e4cd6ba218c2e34d0946 0x80702071c10c75ad544c51ca2aa871b17552a00 0x80702071c340219b6 0x40381038e36e89d00c60) (l 0x2441a271d65c56b947 0x100e040e3817a27403184991477186bd54a24 0x8070205b2318dbc617185b8b403557e3286f861 0x493228e0d5a3a63 0x1fb8e580804bac60 0x100e040e3868043 0x8070201a210cdb1ff2ea6c43638c 0x40381038e))
(n (l 0x201c080681b6 0x80738f36eb591aab926418c67034 0x807020 0x2904282103610c99844 0x12214108eb2e8aa969a01 0x100e71c10cdba27 0x10672c1086a05e1b099ad723689cd9acb57e801c5b8d85310c5a834 0x122141082f0d869099ad71a689c669a1) (l 0x1220c10b8e05e6dd13933 0x24109b744eb5c620a3 0x80738e0846dd13c60 0x265185a397547499d1ac36 0x80738e05e6dd13c6129034da3b8c 0x9106084179b71a718149933 0x40386838e 0x4038681b6) (l 0x91060846846036e0bd13933 0x12085c7a272645d4cf967 0x242d82171e6dc990d341e36d42a3b 0x40386813229034d5596641e8d622852 0x201c34113946 0x201c341138d3 0x4c91a9755b03a95423a 0x416300535b0ae8ee38a) (l 0x8070d0 0x12214108d344edcc99aa9 0x242d8850421b09991b6de7b05aa92578b05c5144 0x242d8a410a08469a0023664d559338c2e3160944 0x48a410a0e4108d171e4cd139b6 0x241d8850423446db8f2668e9002d33d864d601b6 0x100e 0x44cc1022736ce3868083) (l 0x11615b8e40234d1dc60 0x104544e6d9c70d036234d1dc6158246831859 0x114db04d1a68ee30ac123418c06a93 0x822a2736ce38680a409a6c469a3b8c2b048d063 0x3c101b11a6b0431059 0x8a6d82d84d1a68ee30ac12341882c293 0x9a6c469c6158218806b892421048181e 0x228d38c2e34cb01f) (l 0xf5ae16c268d3342e3630b8a56c4941911a 0x3c1022736c37cd8947342ae4654610b20ccdab8c 0xf08a89cdb0c609a508a39a157233a3080d582afcd101e 0x113304089cdb38e1a0804428a4 0x11500c6119e0cdc6805 0x102275ae3200281f 0xf08a89d6b8d0104800518d3 0x229b671c34500c60) (l 0x1e165c6ac1 0x226608113b8e5ae345000a4 0x4544ee3cd0ad7 0x3d6c85b46449402a23 0x4114d22d971e340d099f5ace2c520d3 0x89d6cb8f71651c6e0cf 0x16cb8f88a01419a2f 0x45348b65c7b8b28e18cd1aab) (l 0x1e89d6cb8f18ce2c2d8d201a014268cf 0x89d6cb8f03eaa86214117a11406804 0x4081139a45b2e3d1d0d088b10dc58a4 0x114680a5 0x3d139b671e34462ad614a0bcd0005 0x2266081139b6 0x784544e6dcbab8e1a0e282c8d3 0x204089cdb97571e29069059))
(n (l 0x4081139b72ea209c78a4 0x3c22a2636c314a32d305ee2e30805 0x102044ce38db0d3 0x4536caacba949 0x1b628ae295c8c5 0x1e8996a8d228207969ab8 0x7a2603c37c59059 0x10eb08a8996a8d2282e2cb881e420e3630805) (l 0x3d1338e36c348a0b8b46aae45d81e 0x81130a428a505c597403e998412d3 0x457126d8ba8de 0x12115134607166dca28d3 0x899820 0x226689dc7045 0x899a271a66d8bac606e605c522a9 0x113344e110699b62eb18169ad16e605ca20a4) (l 0x44cd13b8e1a66d8bac60 0x7a271a66d96b9758c205c52059 0x120842d8dd4cee2111b73 0x482108834cdb1758c25102d8581bac84d9b8c 0x7191090003a3fe5cd67a8c 0x102144ee38db11b520f885aa924684f04c38c 0x44cd13b8e1a66d8ba805 0x124cc10b8e1a6b5ca31758c20102d94471a8040b167) (l 0x113344ee38699b6 0x20425d569b8d290af82da01 0x4084699b53425d51d4610b6b5d6a948144e31c5040 0x3d13ad903a51d078dc14401cbaad7 0x44cd13b8e 0x1208513b8f1a6b656b38b2ea16cd0858068a1426805 0x120851d2d2336681c38c5 0x113344e34cdb175) (l 0x3d13b8f1a6684622d7 0x102171e6dcbaabe88a16c2c2d83c659802b8a 0x44cd138d3 0x899a27 0x2d333c68141abe 0x1b68c22ad5f93d 0x899b8e36c34cba841 0x44cd6a8d32ea05c2c11b219184d994771aaf86da01) (l 0x113371c6d869975 0xe8a200e52508016 0x9042898692c1 0x44cdc71b6 0x781f44c6dc69841 0x44cdc70d3 0x899b8e 0x44cc699a414e66d5f144) (l 0x8e869974 0x9042b5dc797536a4302c05b 0x1133 0x10d3 0x25b211513975 0x22e85c00f1a5 0x9c7020 0x138e) (l 0x12250c6034fd9a40ee5c0b62d9 0x418d5480d31a1de298331946255d9a2 0x2 0x227448dd4049412ac10d10249 0x228837184cc04a00582ae1b5940 0x113ad728816c040a5 0x89c41ad73364ccab809 0x113a3536c51d3082f))
(n (l 0x40e38ba2246eb0ad60a8d4c630c31a3b16a0d5008d3 0x2d90c65f55da62 0x2044e20dc738c 0x8371a02499ac1 0xb5c99a0005c0292411a 0x229175808e96999a 0x2280922ee2cd98b5 0x2275ae34c0406314810c75a00) (l 0x2044e20dc7175 0x1038d5726cc521b1010b5d5fc61 0x1c7b8c 0x131151d2d93362d04f91b70e78cd0043 0x44e8e8a09ff236e1c0d8c3 0x44e20dc793318a02622a3a448b651a23219a504ff89f236e1cf19a0 0x44e3141db8b012518d0945 0x2044ee3c629750108e96c8a6) (l 0x4089dc78bb18a5d40423a 0x1008371e4c912809 0x8113883 0x452ea37d1d0340c66d8532b9 0x89dc7224012510db1410767fd5c38c 0x71c510581fb2ac7fd60200 0x4544e5d5122d5342c85c60d3 0x8203c189000a4) (l 0x12285c6ac1 0x8a89dc7175012ae0d0b8d3f6c6c908a4 0x22a27104e396ba3b36c34c048340c649dc680e 0x2044e5c5122d747634dba8088c26c55cb8c51a0b960a22 0x2044ee3899975 0x2044ee3899809 0x8113b8e 0x71e5d5c58635b28c91d2d688a0241a2011a61655311a) (l 0x44e209c79752e2e25c5a245b25216b0091483486e80e 0xe3d6ca322425580da23 0x8113975 0xe3d1d9b6 0x10227 0x6ea024a0a003647fd17a49 0x202ea024db11b18a505002d359e55841b8c 0x1670122946699b5a6aae30b86506accd038d) (l 0x406d86294121a518668b45a6261c5c61 0x205aa18cba80f 0x16a8632e251555ab2 0x22b8e2eab0100c60 0x44c18cba8a60b2348610df 0x2071c18cba809 0x40e383197536c55d55a01 0x1038e2e86d804957) (l 0x2260c65d06138b5a7178070c5 0x81c7063 0x4002559404570aa1002d307645d5238a 0x81c701e266d395c20028c45dc58a4 0x1038e2eaaca022c01f8e2c52201 0x2071c5d4db157 0x100092ea6d8ab0c5186800072d3236b05c62b9 0x8004a00582e315c140) (l 0x80ba8dd28a51c5eac1 0x2071c5d4db38a 0x2071c5d4db144 0x44c1881a1567166cca38d21491850801c 0x2014e5d5604611a41302c95618449190b8c 0x1038e 0x405d5ae0de 0x40800629b62828788d8cd2ac6804c35c))
(n (l 0x20 0x1c720144e33c1a932 0xbab8e402111138c5 0x5d56ca270b6ae4048522e0684a20d3 0x55cb8034 0x17571c55c22227234ae433009 0x8051385b4ce4c869a3a062e31c4224 0x17571c8051385b5a64141a85326420da38b51a652018b8c) (l 0x17571c89c4d4444ce4142993268e3487538c 0x17571c80422227234b4c04144 0x23449230809444ad8d08d3 0x1755b2469691fb8c2020299322e006c8b0d3 0xb6500a2718846c2d88506a06d49a672c8e3069ad7 0x2eae390084444e46c042d3 0xbab8e40289c6211b0100d40dad23a834d33b8c 0xbaa0144c16c428bd06a34c0dad3) (l 0x2eae3900957 0x5b296067a25 0x71c80404a273260d067c60 0x10080944e6d4290cf8c2e39c62b9 0xbaad92ac025138d31445102d97019c0fe30b8c 0x28c0f82c0d0 0xbab8e402025138d3 0x12370291b54711806db8c) (l 0x2eae390080944e0d0dac60 0x6e1b4 0x6ccab3aa4b0898670340a51841f38c 0x2eae3900809 0x5d5c7201 0x200012500698be 0x400024a4144 0x400b5c04a27) (l 0x10000928a34dc5aab 0x40002469947 0xe3900009 0x175400e34a22b9 0xbab8e8c0110a21ec106af15c11b 0x2eae31b7845 0x1000851a6afc2211a 0x175401185c68a45a246c0d8c3) (l 0x2eae3869a27 0xbab8e 0x2ea1102601b842414990534751145cb8a 0xba8090a488d6caa6 0x2ea89c699a128c520512ab0b64915c034 0xba9a157c1b01a2b9 0x1751a68002d845 0x5d5138d3) (l 0xbaa27 0x4034 0x175 0x234 0x2b8 0x143 0x169 0x1b2) (l 0x220 0x119 0x11b 0xa5 0x1b0 0xec 0x69834 0xd3))
(n (l 0x146 0x1a0 0xc7 0x349184cf8c5 0x8a89cdb267 0x4540289dc7052 0x21500a275a633064062288298419b6 0x4540289dc7460) (l 0x8a4c9a3a67 0xb663086a44a31531063 0x2275b23140f8cd 0x11513ad98c21a8990a65a28950e8c5 0x8a4c9a1a67 0x118431b8d 0x22213257cae908b8c 0x4540289dc72d3) (l 0x31ac1 0x31866118694ce964 0x42ad93f6adcb2a60 0x8a80513b8e 0xe3c31ad9 0x11500a27 0x44c18cfd16f 0x28a6da308c3) (l 0x8006616f 0x1000060345b89190a 0x45 0x141 0xdd 0x1b4 0x123 0xe3804460) (l 0x201 0 0 0 0 0 0 0) z z z)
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
(n (l 0xac4ee1465288218be8467bbc0b5286ae054407757d1f056fa088050764099fee3988872e5ca6b562e6c441843fa230cceaede402dca12d780128819436855043d9aa26c85021dc010ca3544d80104e263aa03041a82a13774fb316f6b9ea6f7ab753dcb52cd3e8d6ac4398760043283006c0043286a26a1898240b1058814024 0xda8a5ca844b87d4d717e03c209d5ba7b024e3ea8f2efe0f88660e9efa21ed00493017ad8d4757e0d84d607a56d6126e52c1800c75c88d74718f2ae343ba519089328a8a9d9f00b900c342c7cd1ac8447805f8a8dc0ee222c20f8dc008140076006ed2fd03584e0f92f380c0d5402eca61445e62e246502ac780f0bcc1ec858f8 0xb43fa7dd6c00196b8bdcdb0220bf812ed7e21c115600cda529965e0005b2cfb320c2c41980553dcb03139bdc9ef46c2d4b98b6092d66ca78f603ecae2f737ab6c00152908a70fcba3dab438418660932821ba9518dcee94228c19926613ab74d4e3e8b600663f25255d08aadfa4d8bd6be8d0870186c2113eb9d5cc980290844 0x137301c6610363bf68ca3f48d94026e522a8fb18041800df3f29e41b2803da9e806d8459a8e6e7283d451853929a8d74031f84035c0ff9b836d35801a69ab0c921c24c3336100c5315f8a2049d99b0364498331b12ec401300194bf0f10f30c5060a187ac188e76051c38c1e4a0f514611018599400a1c0cc06794b4070457ae 0xa8a5393f283341407a08bf7b0013778a3ab1a0e9ca8180a7a01eebc12a9f820079b13e8c2ac065de9fd4c114c5772bb504db01de5ab9cbf480153d6c835d198531004117601d63ab328a974d8429e94e4039c31debc08a82c4c45b9fc419b4cd7455eea328ca37dab94800385e9e37d9604dcf13bf80114c42c0d74a729300 0x21b68345356aaa74e5345031b46b56198589f8471aa29121947e5095e081e8231c4d6041d7720206e8c66066ef4fea5ab0cfd27b455100ff1be9501be8f62a8b6a08c3100918f12b0d10bbbbcd434379274c183115341923754c5965f2b001dde49f840154d60c0d100fb014bc91343716d0028a920176d60d74fea448650e33 0x1584ffa3eb823d127579f53471c28d9fee71a559ef0880005613fe86e715da5fa0501cfa066c00814036c885ec8e24aba57fd414d61b219c5591c29541c08dc6a5bdc8087b72f82c01d959bb9d04fb021396ff2119ebd5026042c1a2201064862278da9ee03641aa0b508cb7a40cde89824b59d5954b7930c3d9899941a05615 0x501d6ad541c295647020cd594732395226015cb6b06e25819c6c8a327781ba50d42c5153cc9ab98b209110023656002eef3530ef029d8505590b1454f326ae62dc67220044db6046f846d82e46f0f86d8391110be14008314c41e21ac8e44472f85b70784b57deea90011708d711c3910500a0470d65b60ce7558044c234c44) (l 0x381510f817d02e4093e07d06e055812708e30b9b5593583991ca91300a828e052c0dc298b8901233587f94069160bdb1dd4b4f88c00815ef2fc000221492f950120176653fc03e97e10c300205110000ac1e81a5de00fb473cf304cca6267b0ac218560a61de5c0943500a3ffc08faf5471a559ef0880005613fe86e715da5fa 0xe084ae412b080440bd815b5317e25ce08423ccaca5cb9608e79cc8e5404edac1c29133811b811de88c52c156940e809b9fe404cc8b3238191068ae5f68097afa5107c0aad2fd0012b066aca5cb6b06e25802700a3991ca9130b94089f0456ec4758764239c156cda47c0fa011bc110d1802ac608ab26b06e0e6472a44c824a0a 0x5a7eeb5e90b77ecc0a182c419beeafe48cbbde95a10713bf00600305a0381109b6066e947466ca020d6003d98106b009f90240c046c04fd799bcbab205000600aba57fc021c22057bce4b00103255d5fa9594b972c0d878252c61111fe11f6108c1b0276b7d04411ee17f705226b04d435032bf572580413805025630e1102bd 0xf65aec66d8cbb197617ec2fd85db0bb606ec0dd81bb0037796326c64dcd5cc5ea5da58bbb01b65a6cb3d85bb0b7616ec2cd8c7b2cb658ef13e0be0b007602ecb0d95fb0af6576c62d8c5b54867860584a654354a58010ca5f8450aaa18e9600450ac50e066e98fe875506a32830ee9007439d418802194e8d8801470ea808614 0xa584a384a1849f849d849bafa424cc24bc24ac249ca621246123e12363953fe848b808b8489848784858483b6acbedf35f35817b02f605ec07dae5ae5ae5809bd8bd8bd8b0c3607ec28d851bb6bb6bb6bdebdeb03b6076e5ae5ae5acbddad5979b2ef6136cbad815b02b6056cb9d971b1a365becb6deb5eb5ee5ee5cf58bfb19 0x1850f8081850d850b850987e4283c035c02dc282c281c053c280c27fc27ec27dc27cc27bd79213d613ce13c613be13b613ae13a6139e1396138e1386137e1376136e01e602961366135e1356134e1346133e1336132e1326131e1316130e1306bd1097f097b09770973096f096b096700df3f084b184af84ad84ab84a984a784 0x50c2b3d7ea1596b7d011f013b5eaa014a1a158e1586157e1576156e15665350aaf0aab0aa70aa33dcaf64043cfea153e1536152e7bd5f08549aef42a3c2a2c2a1c2a0c29fc29ec29dc29cc29bc29ac299c298c652fc51014be14b614ae14a6149e8190a4b0a470a430a3f0a3b0a3701070a330a2f0a2b00e70a2700ef5e0851 0x601a6173e173653906885cb85c985c785c585c385c185bf8e642dec2ddc2dcc2dbd7f216d616ce16c616be16b616ae16a6169e1696168e1686167e1676166e1666165e1656164e1646163e1636162e1626161e1616160e1606365010b00fb0aff0afb0af70af30aef0aeb0157013701530ae75ce8571856f9fe42b6c2b5c2b4c) (l 0x20377a966e02bf20ea219ca7d40c1f0c1b0c170c131b08607af1403ad6f27d100cb00e33ecae94302d7fa7e50c070c030bff00bb0bfb29eb6000db0ea80af807b8da505a17eeb8901275c09594056d7720b17a45050bf335817de17d617ce17c617be17b617ae17a6179e1796178e1786177e1776176e1766175e1756174e174 0x1e260ffdc606139582d01c08dc5f30c615886f184e22fc8cf04555a0baa9daa82a7eaa9ea96a9b29e37d96c0b8ba214b1b061c52552c5597666c0b8b3317620097e313000a6a263d0e4a5816b373f74adce4c5108392aea3f20092607b40006119117ba901671272963d27ab88edac52cc0d816350597fbf406c28b9cca0477b 0x2ed643c50616fa23a56e4950e1c1680ad9aa272b4400c2a6b4c07e4e9fa48456c5ec054540c6269baa9ea5616ac2b77e936898f83450054d7e0a2c0b9a2300fcca004c4c84430bc062104d60cf707df7027ea6f3835cb6b09c2df87881ca1a763aac28b4f858bd229eb440e8507a39d624a4005bc043e607860f102184486571 0xad1426ea1c2a70a9628dca67f872a9d6060339c806b201f45d34a2909a55955756b8c9441eb048564bb538e50518f508711f530b2e7c33380aea8e7015299d5e009b30974c365c29f30794a61e238de1caa75882a063164e6828cb83fe15621aaea3ea43819882b4d2e55d16c9a29eb1231200902ee1d8356d4178492204d959 0x49e510c9171d54d6540170250478d1e0fba3ca59a8a4db52912253d14854da0da4ae21a0ccc4cca5fc83a405fcda2562b810d5c5c16a6ae0830b73167afde89824b5ab693e6d451506ea16158958650da5f00f662605ec033cd596ef0135d753b0d67e001c1b801a804a87033a70311520e4eace03a660ec6bdf669fa9065616 0xc28586e21a2aa2a56296604442a6d0ae13e2b8555068a43715f6a228088c370183187b0ab50b10f66a4a867690cdf5aa09495bd683bab0b8113255655521d4873518665594335389551543819fd04f8a12da87b3139ab2dde421f28183294a14142c4223ada6e2452a32e010b95b4c5073754a37dcb147cfe53657536087eaf4 0xf950e228008500481c0cc42762f44b952794dd510c8a5369c0200ca0711400404fc44f86eada81da08ed4f809f0344aaa570da0854c125adfd705d4bb500dcb953754430a005286484231112fb48655c2aa834521b8aeadb9ba80a50ed0dc0d15c2fe893ca287a1ca87aa84ba390c454a5009196d08a085411143c7351876443 0x2f4609da461f88311d6e30fd5fdf0cee34500c3a1540c07555717d61c7283d40aea5954543330b19961448cfa75a9eaad28bea622aa6a2ba9842c866aa8aa1c0cc020e6aa82964ac6181fd41a9d31cd461dd208887ca1d0e748a1f74e0f96fe23adc5005e8d525b8d3ad1974c954f556945f50a0210488eb692e54dd510c8a50) (l 0x8a4aaa0dc204b11a50be804af04df2862b9ea014269b404e513d4864a926b7f2218eef14340eae5374c0af80ab8284e5f46156463d86f04affbc418a61d55c5b8ce313c8a38c4b1a3e311c0a7abe83c5060c42e44afae088c4dd340cdd882beb11c11228c49863180c431958d9fb9830c3181a5797b857545ce516016cb233 0x940cda217dc0317d047d3c9714700cb95ffb752b434bc195c460550c0c0cea11a52b119dcb89e8c83bc8f8790b5a81935fe80c7814352f39060d1c153c81f00a16b59c9d8852f0bbd5a0beb411994234a146c3d86a06e3424b298ea0163ca34b0883029342156d0060062c890eb4467910c8d5f40a2b0601b862a316c1778d9b 0x319cf53ea0285bd742656016d415a0c6a962996a6e07b5f3107a39d3d405183274bc8031d56d6fb50568312a56a6529b8acfd8b08d84d8068c7190e9582be95f4c1806e09a30a4ed5855aceb841837b8067c8614441725810a8b4f3ea195ad0e362f20bac4677ae45de068a432c0884ed55cc79518c659960236ed83a80a224e 0x4f95713d1c710ac287942d60168a3ea512f331468f4c9100e5034a31cc016c37518de18d618df285850336712e6792aa11396070237062eccc555d60265a8668180faa3d153560ea28900b9ba3b8855aaea36182198ba1bb51b0e85a920a48ac47b128fe72e07f4b97d0095efeba32e391f183a791ba1e38c29a79803073ac48 0x4181d882ef3fdcc9504da46c0c8a718d6a96abd84d8d40dc0a4e25cca272c39267ba18220332845de10c9542c483399fb09429e0a4816350b25cf92418b5805a39e860880cca11778432550b120ce67ec1e0b0b2240b99069b0ee596039e670540c0143e40c9aff4063c0a0287790ad3064f61a80c8a060234b5453f60f5525d 0x850a53d17727da8a2e73ab6433894aa60be804af2482433960b1255070a3915131f1603ee0c00a69dada41e0d8a308800333161c6e769a30b6a8bea9d2aaeab128d0e0b2f249b54c864959524c339cd1c68b67b9830c3181a5797b85757a40b145cf74200b6517d1aaea33a9b8149c4b9944e58724cf73c56e303027a8041458 0x7f471d3f5107e530e17bc391264ac00814036c881c495ff4f546750714685da0713760aab2f15827022005158521d42c2ddc0a27021d110560f41de00fb449d1cf4e947d53cc135b14ac4a4a78ac1405c2105a8f642c5606cbbbc4e0ab00cfb322d28b6a2ca8fca7ffa908385ef0e4400022158560ef07d51694134f144179ce 0xdcfca6e9d6712c127d7a320d53ff4ae4c27957550e0668cf96433ed00d5a2d76d9ee138110da0ac28c770aaa2b2cbc7782566fa4e10ba220a3250153f5329cc6d8144e0b5a9ec468f30882b05015de5158a6ab5aad4aab06eda3479844032dab0a069ce37c2c3d805696aad4aab21a23479844158515545659790f1583e7b60b) (l 0x63428180594324af28c428bd3153708d2fa463f9eaf3b961470cf930178f73c089f2dfc0083faafc205692ce253f1b9c0778142af1ac6a0613e51fd4022c4a40ad1000dc62c3c40d286489337001e12a23489dca513a47b207e431eca6a3b52c8a880b00a90ca8610c63000a59745029e6c1ad6818fc97352e7c32f6ac7a56d6 0x7a99ff303647b02014815c0a1ab29bc004c2ac10d966b929580add7456d83fa8042b015be05b6c20127ca29ac43fbd07c0958b08cee83b9630050ba2ae4af7118708e04ac2e2a3e2035e190694d140c6adf900a0981846962343d4aa2b4263c6851bd5315609d99b8f0fa49f536bfd0095e7b2944e7ca936aa0aa18ba9b89e69 0x563049cca70a025644d6252c2a00dbb0336885e83b23706a608444a18b0e82f38041fd6104ad080534b04d3e51a140c04698a867b46bd0f5ecc6671f02562c233ba0ee58c0142e4af707f50085602b7c0b6d8402de89f2a31ed9ae4a4628285c55495c09109c6736b74d3e5885f7c0444755684029a58263428181bd53153708 0x87e0432a54aa53894c75395509581d1bca04cc2aac0e864791838de798b6a40a87aafa2c0a52256b2aa781d24e0052602705a3d8279c363c38400113582100fb449c5950281e238540007080a4c04e0c13ce32ae71055586945be6f2c0e864580d9bee0c8713dfd56d63b660504e56b5c34d9b3e6c38262e2a38f49d8844079 0x967eac2ab2a42ac3143aa2202cbed1534d4786a95b43131a6f42fd4b0f00a5eb0ea85d61685079580100bd82bf08d7040fea9d21c431222544948076a7b81e92904af085298587b13e51fd7cc1582ddc020a6aaaae070a58d1534db22210ea1b49e28043997f044000dd5551fd482504cff7145e530436fd254bd3053a548156 0x42955c559d4022130adea4815a1128e25193e2054894480022e4a4628285c55495719cdaccff4f95635f4818e88c9b44620fa1eaab28045485529c4a852945e3fa8c97158df023a86e88054314cad86bb60a5ea8a003f59161a80dd92b71bd450f40e5396079e277264ec0db95951926283cf6191b37d095fc001d5544db0c7d 0xf961ca21fc101aa037e147c8a756d042a2faac2bb2c303d426b188819f5ae67baa25e6d3e3490cf6532f60caef4a908c7ae62f2fe582ac293819466b7c3a7b8008aeab04805c305610d51b153f52ddd60560abca870331b153f5e0d19fbce456051914c23055e50cc9655c970c158465d1421aa362a7eaadfd4651abeac13a3 0xca3aa852a1186db1cdc1c5de952118f21951609ca3ba9782e2ed0389bb167704c6559abf1855de046abd670a99c0c089abc56008ec9e43e84af40955c0e6a20030034a00a8c4194e038637d43e5872887f0406a80df851f43dc4a07c0c00cafe40056cc0a0a2aabaaa49adf08561e4bd66fa99c44e6317950c50f84400e18df5) (l 0xc089e38c40ae0fc389e5a2945e066c52319cb81ffb2feb8cbb06a80e5865b84df1c36ada100250e650f9c907d437d804b09bb51b0e51fb6c5604f00452dfd0050cc03545946fd92ee3daa32e45283eeb829043c4b8c5032a8c7923229a6a28a9a8a8b220722039668a884a7100a6468a28cb307a80e3b0f4250ef5195e0ed0e 0xf325bb81d7000a80aa04a1429cca00a86044ff26381e54667828f1ed450f369cda507147e066332c331c28f81d3298a330dd985abb40e26eccc850abd673299c44ff20cdf2e0caf7c14a6c008863c38913be0017acf353383ca968aaff85a80e78d1f0714ac00ea210c019197e9781630e510fabca09850abd679a8cca73299c 0x3dd6056560ff73d9300eb41f03c0bea30ad1c74c12110099bb333677787897075a81107c0f0b3fe2819947232af759e9e4f0b7fccfe4001501500571c06003019995e1100bb83552e03e0cca32a88aa6a29c4460050eb50220f81e05f5185567f04827993fdd5813c1597f401db110c508b03f43606357c13a6110b515802b0c 0x4845a2d54ec51013e024845a2d54ec515d5162cca224782938077c33acc419a6c38066e215bf0026d3c2f0accedb43f5306058813c03bd0d0a8da82619c9c00d7520a28e114bec2aabd9f087ea1414cae9719c0c2204d8d40030c003a910430a62cb8fc8cca2b2fe803b64586b29aab8a08741e03f4afb8c2a31a81d351c74c2 0xac4e8985be91328951f01b92d03279a55834a8d6a069c65bba6b37c48812dbe0f909928c1e2114823b01555b704d133fdd5c543142070cc0c216a08aa3ca9124a68a07bc07ad04781e7624809519b603c688d6228f25882823c115fd820a49552af009e28945aa03165caaae85ef41540f517566422c19ae577e6079c20d7c82 0x434719c4ac09502d4f349c1c38a53e0e014d6998b58c3e382a246f540b3d111686055ed41e556955418d5162909802ce9c304b6f83e470016b2480001283aca730228478aecccc03e625946718e455018b378f9621219be1a546b574c0f9bd2720e2024a5ca8ec80a242a992acce93a9248691168e20142311c40286bfa42a35 0xef154f9067d867ba63523c0248a2411aca33cce1bb8be33bc34a8daa89a64b39b8ce7ba03f69800008f493ad58c510ceb7083d90d6a39814c80dd08e4a12a64a6c7aaea09808b29f082356406e8382a246f53ffeb3e08339c6f21a1ec0255695333f6370c4d01f72d09f2d275001e703a47aa26179312abe94f16549f3a98209 0x15438ec924001bc568ab0b5a36be2c468f899e7b2ac0382a48b16219fedd8b3bf67d19e61961c6cd2c131b368b2a36a91a9fee6147d403c256485a956410d046b337157d55481ea0a0001f2a2b40f0083e404f6730e21aab15211d72348540a560458302820362ca20f07949159109058b211d51655c18d5c3702940ff8f8438) (l 0xa083c082cc7fc281d9560e67862e443abc6b1a810a25729be88500031855a0a77e8c00378ad15616b46d7c588d1f133c924b7240c68583304141155b51ecab03a6b378e8a341d08fa4ebe18b910eaf1ac6b5a008512b94e2d4fa21462e9bc024fa4340c17f861b369d6c4081dd158d4ae10ea0022d4de2b4010a25756253345f 0x1a368c52cc800506016f18c2ad0082966242da85f5c751dea2c468fcd08c13e81116388da1446b5df917a18971b449ac6901df0e2a0f30e1067ca0cd19f191468b9a2724828131cd0db8df930f04344cb7a19d493248d4a0a1238810b7b17d5c670a80616b4267f25de721d583989baaafedd12451a1e577ccfde32af253f804 0xc63aa9f6868fa1f734b04461b54474af2e1580494400a828a232e4c93fe07f18a029bad8b000c24cbe1821f45e86b5195466508806b0000249024ae9ada8615719c7351d941304361cb6ae2873b063c126f2d6621aac9921475495539500c42bfaae410b82a63c8454084dbf03ac035ac047a5990217054c7908a810985f5c2b 0x605ca11108a517b820a522c6483b531a04a73a822b295ff9dcca35a597f3165c6011c144758561925108cbf864087b5c7d0278b07051e14474c630afcac338b06959c1f1c950f725108cbf87860942b1cf69e28267e3808a0baf26499fc6280a6eb62e09600d270181a46001fd02b51c1473511d02270dca3ca850781397047d 0xbd574d97503d73329d41352254a6b121417ea45274caa0d331b42cca7512becc1c56a8199d2b0e007b0016533ab74c0e505156e530562ff1354c25030d801178e60e2a35a9f08131fd58e6141e17224087cfd6060002b88900da826a1aee1d58f224c63039605767f18a37005375b0f84098fca7da63990a285c6d54b146978 0x34fcc5118f33d516528bd3a710090f99ec07940b512b0cea23461d20a828accc80d8a0c498ccf5289e75c000225e98a87ee99aadcab33a64ae378e5822b295e9a2ad6ac1e28f9888136350c8d3d81d360db9eca34ecc1a204d8d43234f6069b84cf3154f65261c1ff38be1861aa2e99a3830806972a27e2b6ab18b216c89ea05 0xc11b86c59a992a5a3c622828f68daf70bf2455d03a427a8a2b330cf57d931962e552a10b812823c1378059f660fa86727062b8a8a0ab8a3f94b0aa5c383c2816a282b141954930ceb6125600260a3b32cc3307d51970314119b93b8da8778c7298a944e68ec111969504c835e2833aa00c187f203028a802a164e0521a054998 0xc862114fd03f8dc014dd6c3f1574048e0594aa5048614550851f171840c52502008fc1d29813306a1971458bf661983ea102b4667ad7014149a512b2f940858c95ba9601fcca880011d9a870d9066102954ad1875ec874c0b542b8cd7140a0800675c19c98c43f8c529c0f2a31033195428710a899323d54d4046e68c0a0f42c) (l 0x41ec2b012202f880909f32dfc6a7bf627c34b635ef62c301f5081415568f8306153258512b80d7774256ddb40a4bf82201f82a1417594c884093c19879b6188a288283bdaa4c291544c962f72a96631454d05421422d81714b3ab8cf33160406191a9625972c024b3188d12d887f51a8e888452199ce66540eb63fae5002117f 0xa988a282b89e063265c400b50910b0ac04880be202427ccb7f14959076592a8187079652f732013460911e50cc620fabc628285436bc12b862075ba70d13a332b10b805861f83054121529c0c40454480506d1812823e2ff2a9451533d50854c943e528bc681660fa866c31494012806a28285494ceadd3038d1825371005942 0x262e4e8465559525547d729477a04b612be240d53055f4d688ae508a7744945ad82d1338144b5c9d08aa252804125ac12716d59218a196b27072f18a2a68bae4a092ba609032b0171501ad0a58b92619806102986a122cc61561104363548c770ca533555541151200907d43ac3374e4e4344e8ccac42e3100954af1fb06d060 0xa71705651a80a358d1c2af051826737406948558dd1ec8144608da3843ad6a75c146ca63930d4dd589a1901ba11c88652114ef406149500a27599dca03143538b82b4f577e44828f686ec205729469ec12d84af04c63bd1cc890097c2378d5f2f58d5b194e892e508a7744d412c5ad82cee58d535beaa2a26a355c2b3b0583fe 0xb962c804828a56568fa435cc2f2dcc8135aae16098f2a5f700153b55f8069b367dba1cc1adec98a8f91cac87332616004e602002fd03b80529504c13787a56e88b2ac1cc1ad6a0c1358ed5c490bea91a824ab92133c6b3a68298a76ac5485f540805086521566348154c548d55470300908a94a992efc8901944eb33c540628c 0x50d8332de01a922abe5783c56c016ca51be41afecb5378e3d28f8a080c8b31651079e0a41a904af9013db2413d95773bd55ff38996a6f1e2a4302be404f6c91af6b015f00158e51229f2027b64827b2aee77a93de09dc35dc5138e1fde472008443299aefc8900614d510a27599e4a03147538b82b28d41549154b52cd494102 0x8e3e40154d5de54856fcb12464a1c2019cca23f023d4c0e10398143dd6406e8472363c529b2adc88e2043cd50549d48f5303840143dd3742390248752254f15388051677c49454813f863503fe54fd40554152753f9d68f5cd04439d836e7abae2a06018f579461f1ca7ea899eab5980c52952855114a338b82b8e10d872308e 0x4eb20374b4916a7ff832b516896e1806367c07ec366c365c086ca82a4ea3b6cda088a324228d931deb7e4d018c48050b9a5c146c88c52350fab2121172665c966fdf95606312008114ab9a5c15a46e708cb83aec6c78d57c653748bfc539008e46191aa45aa80a09f082356406e96923148b51b160995f20272d4de3922813bb))
(n (l 0x8a58ad0db30abe22ac75442a31449223148d504dbc4569735115024b18a249118a46ab7821d62d4b9a81459dc32f14436bcd5fa4ea7fb8657240a0cd6f8067ab8e7982cbd2bfe6bed4350003cae5880248228836ad57091539827f64059948553c54e201459dc6d395ff24544686d18f258ca2391b1e6b6ccbf0881d72e6a09c 0xf80c98cf756ce48ac959944e3bed72401ec8f409ae6281d5ac07ca00856a6729b3b2cd4b5c5d00024919ca016cb26b038de21ac91590f75acc0607eede31840a2d15a7eb2094000287291f1d208d46df8631b763636262918a47a886b245643dd6b3018396d7550e760c7ac0a0dbd683414f2500cc30b942f50a956d436dcde0 0x5590f855854ec528d6b42678066185ea182ce47b53d9558850482ad4ab21f0aa6a855966b7233d6240256f449a0a98da1e378708d5889100ab323c103c938b7a553d864c4689c145dcf3144986717a8856fc8c1088a681b47d13121d42ad0f705021ac915909053e14a2f0796b02d684cf71bc0209828f060a7629466185ea7a 0xcdcf31446ac4488055991e081e49c5bd2a9ec3262344e4986717a8856fc8c1088a681b47d13121d42ad0f7c5d386b3713dbc006b403ca53bbc02415765c8d405ac0b62040e059408046a122966b9204ce28d4003e88504925d95bc120a893d681a18aa850e9ab053ff958559ec96e4462825515acdc673495345c9078788696a 0xc4c4f14235816e5e99a60fa91ea6353955370180130c3050c946619800408f47ba1db6122846b600a350003b3c3050f017656f0482a24f5a1725c80fd5340fd439020e33ae88b064c8f10dc31d29d356157f8ed2042414080e47f5c9811acd0399601037d03b0da02878089794fe1d6157897e9c6e96f449a0a98da1e360a2e1 0x5544d4ce3644fd5138ce5c2f2a25b91087d095fc30e2c6e38d77161727401b924a156076d0ff3cad0ff1a80a919fdebc2c00988050db03ba47559055502a2c66812cb8e409180479d9dfe16164642861744950b544d7547f2acfe35e149154f553e54fd416d9b5e006c4bf2591d08f5099e4a1be202a80294405268f5099e482 0xd5fe52855555080aaa4854f1bae59fc880dd343e84af3900a6c1aa9c41d95502314dc54614de525d11688c50d2273ce203cb12244b7c1f2060f04c5555f149250d366cfa468d62b2806f1aa27fc0a25ca0b6cdaf44fe3501568f7c00a5c897f90de546051169544952051b9e6455eac0150a199bf054935be8f28dcb2a85d945 0x191603ff0c53f324ca01066f29b2a1ba93095043c29fe9e3043637bca9f9b0a1b2846a1eec6f5a4e1b7bde849862be9b58a0a0dad8de70de30061aa8004cc3a5e70f545e283ab12abe94f16549f39e6b324a608d417a928a1aaa7070c037c1f2380238183c95510d21560ce2f86186912d358b5c3e803f1bbe279c5c5388376c) (l 0xc0240d97e61aa86ebe98f48689d22178a0140141b4a6caad5e6eec8af1be652d4b052b14000a5886c0a8f7b18bd1c142e01872a6da8a5426e6c86f16b0c8baa717c30c3108e7926f0078240c95cd92ccf360494031f666a8aa00643880c8334599a2a80a7c240255355553f3908021eb65da97cb4b2945fc7d50d1e282854f4b 0x3a3b02a4c3e605dd0008e447c8c055d97fc0383007f509d42d535d40213a89090dc57375573049fe0355fcdb05f4cde5ae1e1eb5941eab280c2b955251a1c12bc2053e201427508cd8cd51c84010f5b301696528bf86ea8f8b785d4b921260f3302ee8004720be55d97fc30147f5d90243244dc06309d42d535d553f471fd2ff 0x9cfe783cb0d7c9d6c3f8c52030a83e2628090930d546553f8bf3375c9cd40855001fc8cd0cca27fbec30162823ca3d0995ae0140b33694d95445de31f10246e01aa8c67985aaa9fe605dd0008e417ca602aecbfe01c1803fa84ea16a9aea013754151850ff4b0481b2ff01aa86ea13a89090dc57fcdb05f4cde5ae1e1c25aaaa 0x6657d83115007ee7aa395518730553e78a037ec03f8d0a8fa9cca060555998b020308950ae335c510005030546223eb0978934a513b441539fcf07d46fba1af93ad87f18a163e4caad09505018090002aea79a6aa0116b108bca717c30c3149078a20042b05563792008cd09fe140c05c188f29b2a9f38c480ba4995289d920a 0x30d643050159c2209640c51494c05088f40cd046a16a8c048c50526b0a097aa74a1402250d970c09499954814215620bcaf300a15a144e3bec3349bad3c048398d2ac83b2c95412202f880909f3063cfc06abb52a25384e8a821a1ec42be219320913505806ab3505802af1f88665ae8fb21a07ee9d11273f15129c4d4160140 0xa4aa8a1b3c825089499416a85eb4719251824c12c028040e515142a07ea19309512670afa2028844601b2074b0801164344b2186b9287c10944d3e624c29ea0f3d8354b99252d034c41b38bff66058bb21795e98285414d454b123567d42a51fd73231040d03eb261025e62635397d845ee15a858bb21795e99a68f0026119b5 0x15a38f53d30e523c10822a29188464224055f42ddf044892872a9a108b092cc9450985e8b620616bcaf4c14f6cc280f40f543f526549824d19f0cd048a14a866a8a2cc7ec03650dd46045ee0c11218aa422405051f9c237b60acc591755b8c1ef198031a052dd4e26187c34a058ad643a55f508850af207a05026b0f143e5009 0x20bd62a096a70672b92234e6b2b89e40222f7336961ac338bbe522740483f09352d66e02b7408f293041a2a9d03d50fd519734d54353214c4530d41f7319470783d5ca86228e0b0e0700c70507ab38c3948901ff1c066d7c6ff9b7f7a825226143f50dd55e0fc279372124422d1440d048b26102531aa6bec22f7cc90aa0c143) (l 0x56b22021806c218f4944aadb888ad7ab241f9297b3031526549954730a7cc1e53c45affd34401810c784a150fd1e69baa7ca21a99eed98501f379a366060b470eb41f6fd398cd3009c6062d9f24499eacf145812d676a405143c7e870ba2a1009c1ff04c417aaa9e3d246fc7099b8f3a557b425a5e91a8b9d227be2a4e012026 0x15a654de817285aa05a80aadb15e1e8a118a0552105f92414389c1929585f8c62a466aa96eea12c5eec9a994ab2232090c956217024a452d7041aaa9d0c85ca88022178710c4888388c172856a4a2812adb15e0fc4754facc958b0387c0aed1438e1b1580497f33951415e376b38374056a6a2e3598ea2c00a561955a0183f0c 0x4ca51254eb536bd195045410564829c1d5a7092cc9453a2cc2d7954d01e1464c0fc46549f57a80acc73a7a9e609f5a30ad283c3ad0d81499aa0f39458dae1bad1c0e57a771828030881a8060109c654aab6b8a33e48911c5591215f141ff189243e16438986a15caccb2129b83fa40005a8900c1950ac028f14eaa60d3518880 0xaa9aa207a5ca822ab6a2503b41500c314a65ad280499fa2b13822a196a6bab14a095f98118a503065a838a4fa88ab212707c7e4dc2dfc0756d9bd0123108b5a4b551c7f41ba890f4cd450a004280aad0a8447e005edb09e02692c3203aafc27848a87aaa9faa9e5514d58bdc9af7ad08f541198abea9d2a36f86028dd8ad6448 0x1155b537d54a53314a3f26b04879d86a1aa88aa4a86ca6ba8901c568b19e2901450f9dae48206e4342628c8e1fce02692f6a2c1e0a112c60ce913df150be72a82eac5ee6d7170cf574c13810120fc70e6e02b7408f293041b0a9d044511954a5465d92c3fda90e6d28fbb419ccb50886a82827426b409604057e610c52998a74 0x30a14aa8528baa9bab802dd4c454a543940b0c45fed80a00ea9eaa1401c53d140c0602a154c0500714f450300328e593c2dfd644864448003151880603a50eaf69bd0dfd80cadb15e4d45f82c1504c56b22429029f59a1f1430847e0f5555940c7e4b8532ce8567b02d45bb998b17bb14a0132d5844a41754221aa0a06c2a741 0x434c0236142b7099cb0163816280921120a0aec03003c10198ac9cdc0906bac8eb3648c9f300df424ca04a5008beb22a5fd20814d7e5ca18808aa9c2fa809d9fcead2d881317b320c01410fb58a26a391432141064572894a00a5f108400867a8001c6624838bda0a051f31054822b2787853405140226c2a0884950052f4aa6 0x626e2bc4a700b2c1a79b404b6626a8d1e26284461518978a5fa89aa28fab8abeab1031290604ecfe7e50c4045400a088a9088a16414d15831004c60007818d113dc0f51a4a25003f1e50858140c0d25c606ea1c6e018d6a8d0e6d2bc46214e04c517d794094a818055a5b1025af660aec0320c014bea02767f382c702c1301a3) (l 0xc6816998ad07427278902383fe272b2800fc5313902cf302ac20c0d4564f1809435147d4dfaa0e84e4390cc1a86b319582501bdc880635ea017894e04e505960d3cda025b31354217d091a6baf071f871d9834250c00046494d35031a227b8593c849c1f6494d350098c000f031a227b81ea35144a435c09ec1200c1887959c0 0x203fe1326d04c61130ab361a6bcb14004ccd869ac03e492b84058c0233946df05ae41d09c89250d0c02097c1672c500133361a6a36bafea484672c09e080fada2f962800982633602c66b0d1a1a6011b4a12f856e20ec04f04122a5fd4909815370da51c8e25502c61528026d09e826306c221319b016b8100dae20ec04f8355 0x91cae748148082e71e4ada01719f170a199a0ca0a479a089aad9a51080568f60d4729a0a5c8062592909de8985092502df411e2cf8a4b151c547355304fbf28115355b34a2100ad0e5189c816d97e422a03fc32208821f139401412041d809e393d71a3654504392cd160fb9c1bcd82720906cac8eb3648c9f3813c4e40b6cbf 0x3c20a08325abe025184419f61979429828864515005266a3aa8e5f0b2ecb2e90a4b428a1c958b851315445747420be2c801295ff01c8a2b16496931ffe0562e80bc30c5314a2a3a4060d18ca250c0058051141955120396c25f87a8024212c97465a2a3c1cb15599794310411538530c1200bc45e14be5208244f500520c9720 0xc784d9b106093c45d141228afe125a4c7c92900283068c859cb823c4a1800b089a8e4a01b049e219fe897a08b630089fe602ff03217160940b03929040318968a59a8e451720968a393254c25231d9320dc65a28e422184a18a338642b12a1607318c053614486d82c872bd31e7677fc1a9e207c2c861919ea0a99c7119f2558 0x3519ca0e398ca5915842f782f30bfe7eaad4a8d0177b4c477fa7eaab2a2f4b44ffa848d0e205aca171cf60a153073bb4848d0739b0a692b4a40bac62a988b262023d1a5f5d38121e9882e4a2bcc1dd6005b6161439bca12340581cd671064298ab25ad25306815d894340597b8033d5865cc0c0001e24192c7338315e1d38287 0x97824515a7293530a8d055002811c30888a54d14c2504818a66a9b43403c241001838e68392d54b455a55b3620a62a662ca0caf5369851047341c96aa5a28fdb127db353025281c48c4f7139ca0fffa0c08228a492d548331986bca14c094a07123231c2300ad0e192c8d1b1d5c42292a0880144104968a0bddcc0423801cfed 0x74d5a5a163c17d857f93d35bf7966aba62a292a8b1d2605de13969e89f7939143e26a1d1e0a03a2da4ac280bada5281fc74385871d54515a7293530a94009e85230889655850e8319aa6129a027fc9c40b4c1d63c2788c414c09ce5028ad3949a9854682a801408e1844452a68a61299aa6802809a94300d6156202739419fe8) (l 0x3e99235c26d31498946fa884369417d985b10bd60ea3386ecca854160f927935c44109a36959950a8d32d1410b7f9dcab001d48e9f61d0e9f3ee9c1f019efcf5047522790b00add434314031194480eaa2c28c4ac72d4824c12716d7d479a94a017107f28142750e9b043e7b29c3b05c67c5c7841420a4bea3cc74b852674259 0xc7d4c2bf44121381753401804e3fa62b591c1108865563a9c3b2942e69067564d6a4096a49890401325aeea2ea8b6a347807ed9a22a31148b2a061ce42d1428142a8181c0ae42ea4b660d9ec92501bca3c0c205412544a5121c9093cf0d98a4064a0898fd4531689c554554a40574a264136ab20f3a1048062ca844431086d29 0xf537969422026d3148e45108c4a62102037d5662f4afe21dd5305509663908844a51086fab3ca4fa4c158667c1d5e27d5547160018f4a8e3b26192ab9c19fa8a94a0eb5160492b30084fa9bea3aad4b294220e8ba69452135b303fda90ee4ab2430b37d5c95cc881ad990620085a1405003c782668307896a94828f920063f11 0x421f5314b00084003dae08437d49f4c9214f9c8252cc81086fa93e99267c3ad49f5551c102f4a032424c385e8d21bebaaa38ca052814d4a4a07fff3c00752d88080c22f4b41cc81294228e7d4812d4931200938f6c98eb7095e65aea89b7fb100cb943edda9a4a1182c6311841d66d88faa00d6a09fc43ba945ce40a82112949 0x6463933ca0309f508aa8e2529d6a2401284a54b243ad49f512968a0ebb42a8181c2ae4aea4b66096a367b249406facc82abe4851b89030861a82406000f8987be022d6114294e6aeb564297ea289342131a848096b320060a699e53a158b5481440f5016c44a432d45301bd640fce0b90beb0034616cb0df526d1c8ac4a05f6c 0x24c0ac7e0a6b23833904b542937eb99016787b4610c35009c112944b512009d8d8a5842d0022d616aeb51450a42131a848096a0319d530d4655538013a158b5481443001d405b1051996a299dce5bbb8cf8d52c48096a49a9cd4d33aacf2e647257525b3214730861aca5894a25aa06848027630085a1405b1065a801f320026 0x70c55c08262d062a29d033a83034a28333b54a1590dc4f135475f851f599e13e6b57fd13517d4822dad8817541261050485ac902f282ff03cde92994532427d44b5121c9093e0a9c30b90a01a6590a2fcf505800ea46166fafac1f51368e4562502fb6210fa98a421000f6b9b10e971086fa93e992429e320c2094a25aa14993 0xd711c70656720a218a144b5a40c9cc8a06460b875ab0ea7c2b8be0c7c0c6d0a3cd85e114aa5329d4ac6aa44aa9fb18a0c6f564297b25ea680ac763867f1c565248426356b2848214850487a2c95ae00424031718442d220062609087a398592830f35c471cf04c829400ffe5c2b1476185548724352188e7563d3e60c2c0c1c8) (l 0x1d6aa9aa86ac72a46b6205e5008158d0a632ca485c524b1a98ac220d0ca20c6515105c71876a942b21a88067e64500aa544fd18b48e7833b146819b9441448193991402a9513f431954a7067628d033728864500aa54472ec199b5b4fb0e751da61d9e39372a21ff645074f94d0d7e0cbdce1065473cef5c6b1d96e7083298ca 0x165543a3831f6a89b7f2a15b355542872a552203433300b8782948b21b1ea91ab89e092cb39f63bcc27f9f6a8426356b28c851a940ad8ae52476ab20a92ad883b9cd05b1884af35abfe3129645e5108450743bbc0d2c3bac0d1c6a0e6de7829500c8773b400ee30edf148b5b4c20f054093248a753b94a151db66603b5ce50b4 0xc89ea8ea947e3913d58651b9c931590a0a8520116b080840cbd2ba3c96c8142b9c035b0ddfabab21ce08a4ec1d3ca3491078387fd8f034aa81a9a301d6b556c21024c92d716ba877fb485640a35ce01aba5649108a0e8b2aa0c1c15fac8635eba8f2506a695d0efb146a564910074882e79ae20c3c1a782e03330ef76b6b631d 0xd7c15b80c87e0a666a8f170f1322480b4c53624b404c160a2aa4390a6b1b8f0f20e81a581a3b625b0a098c506600568098d0ca0485acd92bde61016594299087b017ca55b0296159415d06870801a3ad4a352586f2840fafad790fc1b7d1142981487858c855fd5c6194a4b00942a29d035283034a283390c20f291692d5471 0xf8562528a8bb22121871ae31e8930250cfb19ffdac51fd5136fed9973f6206450676746c08036340fe36ba58a8d2a40a51b8128cd52a155470c8c4823129e2aacab28a94a9e4d408834153e51e3e017d1e51bd50269a8cab1121e361e05bae7844d1a8b29b1a45102cb282ba0d0e1003476a94aa702a26b3c16ead5a8149114 0xab2e59427fc55a1880a412ba24b665b2a58fc022a28fc120d724e053b0190a649812a7819ea66ab5c95d033f146a5649100840d6dcf10848522b1454533146e5108f2305dfa1966a2aa43914c8a5476a8447b52ca13fc1b3b67486202d22680b40d9c2aa3b5426044661c4a0521554687d996ca91242ba1551d0a26006f44504 0xd9502406417b8fc00fdae01291c715144831e911405224d1b5611519f04b14cf300ccd500ab4a33aa0657404228d6b4a56491369403a44173cd71061e0d3c7b2b269fa19aa0c6c1ab87978a0fd590a5e2902b949210b5942410a426214d613551972b452ca0f2b1a8b3096aed087938132d206e602d036f293e0dad15653aa28 0x48623bd51f57cc18390e037f0a3f6511345d294c8a556612e568d432293b105de130b4515521c832062295037b21880b4b1fa75a28844037709ffb523505428169135b3a1983da4490ae855474a89801be2ac1b591241106e602d036f035f009e90ac9c1b7c3fda90f2d225162af67489202d045215938a4be78001ec4107b32) (l 0x23ea3cdc5ea8189466c281bd88221880b4376f364af7fe70a2ff19aad8931409829041661687076510e43f0a04b1b89842d184059650a6421ec05f2956c0a5856505741a1c20068f052a14961c6a103ebeb5e46aa8fc1b7cf04c82062e14104830886a3bd50b4f9a1c3554037b188729cc06261e6609089a2d14ba515521c90d 0x3f5380584541e862cba8a3cfc552a206413243a9792057e3fa62b590f11f801a9e5004218d1e97294650bb667990aba021137b1902a0e1c00397cb71b52a3928aaa1519e512152093b8c001a8a5f28383126cfaa30e161720152d51c5408066728255b51a15120e0c69aa80aa2a9c2a3cec280d4130a0078e2a91a0c0801a904 0x8ef562502fb6210fa98a4211ae428e2c01632880252c7194c26c4279239e0e3c0e2c5c7e002d001a0d04129d2a799c9afa440802388b07194186aa8a0471ca03a94c20dae59590f11f801ab26e9afac6b871985b249407528b04b94a39908e3965640fc00d59374d5ae030d5514091cff5871985b2494075298471821b8cb4a3 0xa46a28b982a2c04a1b6851f68885b1e9e2e3c09449a3ea9904a33e3d2c573a38e56a844d15108d6aaf2a840d4c965942c23ca9100cd050cabaa352a64120133200c389e4eb510875a93eb3e032e3da3483d1c25182216d924a28094498c8a336c62ff6b147d1d53cccf508ab8a912ad4f75008049c9990421d4a4fa6485bf936 0xc4266a1002d12d24668d8ab92a04aa508120c51526a1380e6ca00504b689f552541bb81cbb161a00726287c2314502c321fe722a401ebe4c7f164b6b287f080cc01ba80b180207f8c41eb6463c75549d47ab82bf3614d95ad8251247f08b5006631ea670d97508541cd81cb81c992553a807be4891458b0581b406c681fdb304 0xd48d549195451b346cd65c057e7da807e3dac0c0f153551fab5001d38020843c141d181cfa2bfdc01c2c21b626bd4221b6a89661a2a8122f0a7dacb80d92e68cfaceac22ad086e5280462b3aa54236547b39a4560d4e551fd5465670df5992e2b23959b55400508c453adad353e8d13845af19e8e8d957b86e2bcc1ec68d9a11 0x221fd1d1b6af705856cd49056916924b8508b2a659f42005930f54848c47100a2d1f70a507d0ac73daa07b82d28b0ab2a44bd08e20000f06bd6a003a70041080e8d15f9faa2caee02b8a10f053c54181aa8595073ea807ea830355220e0ebc110e254308d1965610e351153c6ad41ff0d92e62038e685283ab0a3ed828452369 0xad0123fb7a070672a3024159f516d4b158e50f837dc8e1d005a51efea81d02380f7b1fcab579eebb720b90f58f777408e07f29eeb50045d8f732c480e5a21154898468cfe403cd214a66acbaa13241432b42d3c6a148d51ede11bd9e52a10dea8aadb54b880ff009402352707c1c94cc0a000a110003a512d1a2704600501350) (l 0xf85100401c812682af8a3e5c0e12324948cf20368c3a24be8d0558941c1bca6fa924a28fa02a016c8cca6215684d0a95082ad939f4f0230c940088f9314e9b2c1db87c7ace03b30f8b7441494672fa33d41c1bca012c977048aa16d40e55005291922ad029509994d90232816902ad939f4f07c3ba24bc9984133a032eba201e 0x98a072af85111800834d57f5070cba8d83201a098e8104a65d3f81f46dc91fcae63a41b2ea9b2a9e6378add280deac2a06e2853dbd0c0a8aa00cb8a783aa8448c748ca012aa316914a84e60fd51f3e7f00145903c31dea32010481ad40fc80efc0722a10e8a118a4a0098e8104a098cc2e8168091f2cd7a20f9b03bb6de8495a 0x383b70a4ad216cb0d2273d44529d33481d991846c039457fa6a20c12f4547ffe060e0975dcd0464e23954e456e5498569959a51b2ce5403c16334603e9c896a9296aa40ecf673517030700eac15f9c4a4ba9c6a010c8c470525967a0e5bb56bd5a5563165c11a8a84b42280ea2812a94106610dc51d9569562d1a1eb5b920288 0x5b58e7f7abaa92a92ab670f259593025957764a62c5039164140e78045794f65391480deea867fe8893000f8cc0a35ae742936a0967fb82448d4033955b05d088969182596f20f61b6c73706b63ebc6d7da6756c7d58a0f6ed482d8bae4d2b50a69f6b1b5fdac74739d44553a77012329d645550673a22a6a0eec897ba2460cb 0x9de7629cab3122680f2c052634d6fb1ea01287d6553b16c2284003f982baa72ab80e600f1ce009a6e8966f9890146b5cce0f7b18bc5f7dd1230071c46dc66048c887eee922d3b51f667abce653a149b5e0b0a3c1315b9d9b45d1d7b4550c6ad5aa861ba3616415cc0e45255661479291c1e9442520a201baa5e5d385e60722f5 0xa4da8cfe071c9173122680f2c052634d6fb1ea0126d4cf7531664418259545ff04de1f7e67fd1a14eb6b4d4fa34887c8c49c09a6d0309b880a35aecd1d658cc024a12347bc48b1f76657c1e78cef6c14e453954436794e653a149b504942f1b07db953fda0a3237d6648ca72693023710144e0f311a3347596342a8aaaa83cf1 0x9274c183115341923754c5965ff19cea4539ece292b00a0fc72ccaa6a942ab02b4ea037eeca64476eca0f94b0aaafa82400cb2266bbc235de2824ca7e07349d4e27429cab3029583f0dbb2eab6b3c0a004991109b49555e53f0a19c8a53adad353e8c1c07305755215701cc0f25078e23149a59c989014338d6bc666c2a459d0 0x3f1caeea1b09152ddd6c18ca811580f4cb622e5a864911ca54ade538ce99a8ddf8187cda13389ce118a96aa60aa328cde1f2165c5842a070168a962924aada87c96a2b6a99ab89f33254fca1566d136a9a29ddb1b9c52f0a7e735d6c42a4816115aa2a0700400404a2804300800620fcf0fcb128ac629955441212a063143437))
(n (l 0x90ac5b8b622e261e77ee67455a8b8552461221e1b09152781c047d93efbd221bc8e52a518eae23b8cf81942a1f030033e99a8dae0d63779381c149e2bc1caeea1b09152ddd02472952b794e33c5c4614ce99806c24549e0705abd9d4a9a8fd3606c986fb54bf8c9a556d506436a8e2a31a8eea3ca93c5783f0905270af01eb95 0x5471518d47751e543e13c5783f09054b54ae51612d44a86b10201208962918a972ef695871fb654fd2f54c14d039c4f04e0d257cd5e0fcd191627c022b7748f0c40e577524d49152ddc1eb953f5b0632a049359b8831c633c96c091b5c1f161c0c954a006ad16b93c7cd5e0ac5b8b622e5a824d49152ddc1145b02e0fd747467 0xd855b68fba9a2a041f359301c47867d0a800a6c1fce9a50e460d5c579cd3c54896684960e06fc85942d0415b61bea3196b1ce0fe337ae48aa66a5cabfc07b6443c8c268a9aab60ab0293eb9e07b521d4a5472a9aaa011fbe4692d426b3cd7e54cef8994248161160a951ce1ac4a08ca1e876004da95ebe2a060824715128321b 0x4aa419d474162507c66b7d6a186a612a10a83283df6a61f25a8b52960aa12954a013d06356d53f3c36a4fa82ec1915b2ea83a835b75ec75d6343b70bb1425412482282846d3504c828ccd2855f144633c021352d050b4008381c95e0a756813387402ea2b10b8a020b687a520d6000e62d2b68390c3219581500c5c54d848082 0xca59650694994134f92f15ce30caca05e4413a615aad60d070bd28a307e53c8e0d286d3c5fed4aae450b629420254a9daad5ee33a84ad8aabea187852e05290cba60d209a7c8d0a3a0680c7a50820f8ab91940fef211fa41ce38ce5daca68b674ed46e758941f19adf10b309508541941efb5338807b1fd668bc09f97545da92 0x87408244c5c85da924a0fac17fb12a5e2b0cae719404044bdc6767567824d48756194b25104124cbc1082478219626038b000bb52494bc5738c32b28179104e9856ab58341c2f4a28c1f94f23834a1b4f17fb52ab9142d8a5080952a76ab57946ee339d0d0d1a42fa1fee1fe6ea09565322d14bc507ce14be59470b90ea9f2b0 0x56114aa78785e2a5aa299e811641a8fcb17b885a54b80240cfff2b908449db26c19248adb55083c30faeb4197536eb719d2a136b6f07fd942493114c255a94a954f953f5561f003c1f420d542b99706194ae5b7045a87c44f1c13a830033f11d75846daa804f39a02aa229441f582ff2994b28e17b285928dd26564d4d209ae0 0xa37f852020f64f436ed6020b885a2e6562b78e837f44905c7c5b3823133254fcaa550d41f3911f1690e40700ded0357195c757f8460c052a94464781503102077104116a11ab429a25196ba1365ac70b878ce0af482a8e58b5317d845369cd9568d6902176e71f3acbb611f1fe0b45d0460af482a905a24841a140a23b0630bc) (l 0x11fd4041863901c206ae32a505203e04e670ea00f3804a9fc04b0f14a58c00cbc522d54809c4a0e70c6294508e6c32b16a6d3afea0960c8af63aeb4197536eb083df2d02af02da1f94084d6846160b4c3a01750ec7d16f0ee2085285a2a8aa45a847cad0255d82e0875800d00c340d4524145d20aa84014446186510916a742 0x1c7f8520c352c5188a6bf95c9a4443290eb3d012c3aa5ab17bb1ca6f281011840ac7801041092712aaaa520f029ca0197ea472cda906f63552d536bd03e4835b72ad82a12ac1db08f8ff05a2e823057a41d4a2d12420d0a0516409b109aa7629d6ac32a58a9b0eb520b0cb5884818c5079d42c6178a45adbc4a8a96194da7138 0xffb2eabb23e100b4d0aae395986aff0b253d1c3f00985080289b754b578241a7988a46399ee572200e159d9330e4c37963c10030a867d0100486290bc1bc1e05394b2840144741f8334812e361569085231c0a7f88b223861a8052d53114cf73095c849db5582de2962e062757549643ffcdba986a840e8144165210a78ec8c1 0xbde5621690383ad6360d4ad2aaf95e0b3550955ff1714042e8398084bd4022da8bdd0b573d4ef504cf3555540f780f5a08f07eee0d116a3934a4282c1020f440b12c10598ff4a0d023f55785d108c20d61e00816d2dca57298eba1e4c37963c186a2a01f980803ef14ce521781e053940306d4964741af530d4136e804a9d8a7 0x4457536e540156ebd8ebad58528c9e8e216aa403c76a9441697501380f0eb53c54461c4a2a0082f03c076a9e485a09a81c1d6a8eac7c9c113ca7129c8a8b141581859af06a6f4960b034c80172796064dc858fe388e21ad52c0b2b7e459293ee852041287e07f7a92a391c572cd4154940222215253b55d034c8017fabea979a 0xa8271023994b04041e04d6b4140fec233ac112a2d0545b41b826a1c85620700abc7a29fff1b1a5436ad78af888296caa2a9dca5aa91869d1c5a03bea6c780823d67a2c40cb38b409c51e8a7ff8b6a2f706f6e92a1aa6d38b840d12f67d57621cae8a846a4b23a0316dd41334cf651c915841ec7aa6aa0d7c22215d1455abdc67 0xa8a8020bc0f01e0a79216826a070772a40a8e2e389606e5df935690a1c64a1f8345f1c4710dca960594d52429020943f02d541ff20264414b6539566f4961a6400bb5288c245ed428184ffb508e5507fe9bd10dbe388e21b95f8258165220a5b2cba9c554b0d3a5d0b1a333d22fe1917040b1810a58c4fc2a1c8cb2b95b8aeef 0xe689412a0885e07815553d54f31b540e55f1181444280e1175bba67d4b652c82091b4416b578e6992be52364159156594da706ba8a25fa40bf5249480b834f64578751e2b5874a70bd28230b00108ed0a4f02acaaaa98eaa8292ca9c2844f2504cf65f0b2c073288c8786d076084080a5e01e0559555531d5505259538511872) (l 0x612996cb1b06d569557caf05b2a65ea2ad455ff0110112320c13b0f336254d33d9594563951d4940444fa0da63884c5138100d8d217d61c8ab96d75045be6229ca090eb80877ae7057547c7504a00f0a429098d0e5231d0f5c0254fe0c5878594b8bc0f02aaa01aaea63aaa0a406c66392ca9c28888da23a84c53b544e075a90 0x41dc410a5003208b18f08fa5894a418c3b801a3c89b54e95032a952a0605e07cac6595500824fa53e1422c1c461973955c56f15c5538ec7c22215ebac05506b5c87c30f03561f003c1f42e1550ec52454bc5e2176587cc704ea0c0b9709563231d22010c04c2a98abb287c8b653f50645d1204e40aaaaa0a4b28140081c86d54 0x2100510f065d75e118e216e965729cc92645840170297c4a04042120481a64a321d2374acc29b4e3f6c34f0201164aa920b17b88c2f161e585be69a003810b0514d2a738eb5eb45d4bb5080517bd02308d2a30a40bc4eb902b0bee409c2c3840b1b5e408c88f901f211e27fea6042b75845ca5080e2114083c64828080c83b1f 0xca5548500659a68f484006e1499570d55155a9d57527149d54fd66b4582878482d858342f148c6fe942c9e2d12aace10f40dee1e10331589b3519d83a1056796c927083c04795986d001c0e45d82d38a443ee3e18c1c1f16412d847c7f8ba08c15e81a040f345360b3eceab8ae692bfc2554b253d17317bb449b351915b42a3c 0xc4b2db82514821a11f44f1c13a830255885c211b32a693a192a3ffcc20404643c518011d8771042949ccd330d7606c0b838081f881d93b550156245ef21652aa42820b8040c63a1214e2b8ac0e0100960047814ab132cc35a83804004915841e992a78ae1a918e81f609c90faace264d041335abae718881b865f22b6b10e07c 0x315059d4abb2839b4f155751893eaa9aadead22ba43e187398878182282e16ccab8e8cf2158b716c45c4c3e67455a8b8552461221e2b16e2d88b96a09ff0d84f208188a23ec38190080016893429bc51850a5a4088c7e09069e572c8be250b84d159a5369d83d4e2304bc0aefab8aa2144bc1ac0a56eb7315e350f139a2e0411 0x1cc64822e454159d5065c5845328babae2a0acea17974c518492c64701b4f17fb7aaa1614b946e68a9045cd572020d4d9d500bdc5f5d94d6522b5f946616caaaaaa5ab0ad5a9086715975489032316c4ad421181650426c0c498b4687a39e107cb607f57e83f1c756e9482593850c14b15143e7e13c0e09f2ad5e106ce9654ae 0x4304a418c529630037214a25511762681ce1387cd5e4256a3289cd4809c4a0e70c629468150ff58ab2a347936a6b143190081cd56f5692cda8e69e2b34ba1e084f03e5b41a056a24559d456a1a0e17a514637aaa1614b946e083536754174c8a805f6b38d4a302139c2d2375c0a9ac868309255c0410c459b8f9e9c0f8181515) (l 0xab40ad0a822bd1369d12f18ba6add7b2224e7809cea03c146140b3c01e130a0a004294b1801ce6522a8cbc1e3519aba6109517d0ae8f945cf93eb1575962fa51888ba3499f55a8a0ab26b8e5d70d6156ba600414c8f325d6ca286e23aeeaca37c4d7272540e555d5455dcd468f15c51f094148670ea0690788fa5a5496586540 0x7a4437afaa8f03e2bca6958e42d3a52cd168acc75c2b973c144ae1ab5a8100451e06753a8c02f22b7995cc504555a52955485e8839b5d94b210794ca272de25445bc146bc9cd4a2bea330783c2a912311a322c4f804523c3105ea8a1e2132570308c3e6a618052c1915835b62a58a6e95d26658259084cd420f1cd425bca46e1 0xc44c6a94d290756e8467a0ca293973e2165c262e96d1aba4415472c94504135f18205780803e5044a49e1a971985eaab6aafab64a420361ac280572a428029d2c38085e18d175928bd1711ca2570d4960cc478afa826238213601849c2b60922410ac6213355afe42daf44a2a88afd27e176a3f0a253f14423f27e1e688bf18b 0x84ac6c2055a555f2bc03432955954094c95230d3a88b407cd4d8f275404210a39172d22b9aae2b8b69b355d83c1a553e5726037b8f02a0081485e078104538d078ecd954d8a64e44087e4202d0fc51a542454cd5355149ccf7087667d10bb05141add45a8dfe04370b1e0d2d86a094c7c02b05d3588836c55831302199744a52 0x4a8dc16826a070e8aa06bb0d8f4e167047e2c7c818d4a6a119ab030b003ff4de886d8250a0a5f6568b04b54a0421414805f6507fcfef72b04d0b5e150e46b55a8569d5036d957611820a6161ccc547171cb5841a90fb1650344b0d32005da94461a850310327fc827b814962360349753b4acd24b0d3a5d0b1a333c52c6277e0 0xc0aaffb4a9a055f2bc1fde2e22e9010733cf6a03808535420385b4f18bddd361b5eaea2bf4a419a6d4aa1aa09a22ab9ac7c9c1176a7faa02a8b2062bca682f069b25032ae16098c885e38110c8e2ab96b082da704415ca8fa147e04a0836a14fef1c869ae4a1e292c8e81444317c2cda384fe52c0233ac0a8020f00442f03c08 0x8c5af80724288c1174dfa8343554722c8a0120b5455236bd5b550255e2050136b95d7578c64142e4a740ec224a88aaeaa940442e2a88a9e6a40104d92f65ad51cd4e548dac5019446200a2a0082f03c085a9e485a09a81c212a9da8045d456269d212ad9a5817ac1a2a470443a0699002fd52f357bd2815881c212ad98d8442a 0x813a46cd4da744bc223b22c6adda574b8cebd2bc6a896eb08d41ad1d4940444fa0da63886d5138100d8d217d61c8ab96d75045be622dea1d711119c7a2cd41e4c63c08c7050b8ac3c2ad6744adfab2a05a8888da23a86c5139cd03ae129412a028110bc0f02eaa2d245551457257f2d8ac041cd52548db050295165008f05e14) (l 0xd17020ce9b15b8de910de58295ca418cdb7a2ea85aa26a1f31c7e40c1656956446c35f78a2cb011c0216d1b84a71899417055ba22ca7ffcea90ff0896155de157894f281e41370ae2b88aa4b20708411740d3aa118238ff0a450482f8b052c55b44a47d65b258bdc645275340cee500bea322b7796d3083c92704834f1705724 0x5c94b85569463119051457c95d95a0906099a68c2b60be168429601183c0ac5150070761b41e0bb262dc38106c8f09cb6717b956a020e39943151f4bfa94822b0736c42860ce0e71de5083de02065a296aabaa888489522d781e05e157757c840b09feb92970aad28884494820b4670f3a9b0a09b96a49289a6231e0fea8789c 0x504c463e1280baaa438f48cf83c8bd4428aaa30a8fa5fd4ac59d12b7e52030088489522d7755e55f25c2ab4a214614c857387611650c906b44e8225855745949643918752c52faad6aabfe291910145d7530c0ed2833e39aa8a00aa46e91b256cd48acda7779420f03178751e2b5874a70bd28230b00108ed4e4441e05e15775 0xa74b5b82b0538b8b609e02008077322638068323e344b6a9c7533dea3e49069f3b28e85c072d4456bd5b5575d5d2dd2330e990511851d0dad5e3e2b915be01041008a60806433244a1a3ea32c54227834f6cdd20c294e57e945c368a421d657994fd4ba20c82339020434d18500c3c4b822122548b5e07817755e557252e155a 0xa6affa918e2962e12042944bc843b6b61b70adcab7caf5aae04182a1b142c21c13c27413ba5d145d40200b71616a09e11087152f3ba691015988a5cbb22a0808419f34a1c9a20fe2e841ecc92b72acaac5ef697154285351484478190cf03024680c3faa41dc7d15813a8641073210c8859a83420de08ae7a943c5e62d3884da 0x44f0e35820100381907cb071196c08de0e0090b84ea3e83210832aaaa078bcdfe36a8cf70c96c8235884981a728b46108f4580405aa0801c0c8148978119caa394432023199751b01a1184593fc6d519ee422c117ca9f845b57875962f70cbb8da8068bd011408092cb60400e00904b0b8110c884fff248017bc8a14aba41852 0x8b916f5065c84f9631c0b810643c9b8f9960adb22c54025d28b906df1900801971c0017f5c2dd18aa742f6421362d10082e8b82962a7aab3aaa9717b8041ac295149aaaa8f8e6b9aae8abbab94bd110834b88c89834a15961f0c3009ce81d84054e7e19e508781822884b8b605cb511d16e0ac8b8b6130f5b0cf208a68bdc2d 0x94c2562155f571d5e850b55645031cb8403ab80dba0d1640857885584ff08be14bc8538655d80740ec159caa0806415652cde750b141013c0801c02399b94dc26613f0b441a1244428da90194dba5885aa0806427a4742a4aa63a807a60042a8aaf2964af2a854ab0ab86a5fab0aab90101040f876303418b826e0a85c140252) (l 0x85b91c708b6b11669f3065cee53355ed5d202b2982ab22864b959f5486b3ab2aabcab8af02a945e2300833c1d8821aa2468305240c21ff39885035914565c0895abc4b032931e29a8d8b53ffcc5544bd7f518bd6a182985f251805ba847b146b1716c36e885992550426c3168d0f0a3e7c53da08ee9c92f4ec083a944b3d280 0x4d2019341b002f2e100e8220d6d7356146248e790cf041f1b5827dac6dfa01048b343e121c09090608847f2b0a31228d56c06c05921ca8e3841b258a420a9459ab301d3c9e5900d0ac2b3892c10cb03bb90051acfeae4214a52a895ba60dda218e1bbdba4430c03aeb842fdd739645ba8f97101749628e9f3f296921ca42eda8 0x8c4ad4c45263d6755e558b56dd4dc55f95a4554b2107ffb84ae1ab7aa435cd8a29019666aea5c751805ca8eccc81078161a4ac8a1810fff898c410d500308c2418243b97540a091e6106ca86c5e89122cd16c24b1c066adcc7815a315950e530556450d866a94c1c0020382b4a59a22eb9881b0b8a8abf4ed092aa69720b8443 0xb83c41adc657014315748298e78e1282e5575513152f3299aba904d285d50437dd739645ba8f97112c5343d2c4f49bc40bad2066adac2b50d0b68debb442e7c22b87016e8cc5eb8972841314c2085ca00c5eecca8202781165c290db166833039b81f0102e05c8410e86a782224a56a0403409e5b456fed6385ae090dc5700a 0xdc3d658f05184c781078117f986a6612e20835135400e7331d5815289d695118040826c6c2df340d1a3cca231bfa38fe20e0ba43910144936e4e6e828c5b00b3ca1983c1e457095f45369e238094e28978246770c941ac9024aa0fdc5faf30b6210ccba00354b0d529a524aadd08cf4915c15149e2ffd0d83191c82898438c4f 0x533dc2258a0080aa61bb4a5cfa4aa7ffcda906f74961b82ae12b8ea6d3bdaa7a6c1a77ed420f38a25e111cc4abd2af92b00a330631d00205607033d5ca559943619ea530702b8a5985c445de254850a4c35010660bb57185cf8e4fff7955e45198c02dbc86d3a09e8d027d15e032d7f52f14600b6872300bb51d82a07608c5d8 0x1c3c464547c920d3e764e960cb970715c233a5e72895404630c842039a2e9635241756cd28bdc8321ce190aa23ac3c176b2f0031319545cfc6c39941a1cabc0a23090abe0a8b27f85223d4267ae5e85dc8265921d6dc24c913c70f119002ad47c920d3e764e960cb970715db445fa9208bddf0520cc300d82510c00e05a16487 0xb3e80827eb511e027bec62f73683b0782ecd4b70ef010330d4c45611444262a916de0f030eac32b02a63aad2a5e0877857739d582c92482e12043c1d2385c25369e2380940b791758f1480080a800951b51ca3e98e536150330d5ce0b0ac22d46180a410eb0884c5522d781e061d4c7563549d47d064210aa81e2f3b7093244f) (l 0x8f06b60ea307dd12f14c20f9f11634623c0680801146faa86620d60065cb962812ddc574d473591484022a91ba47955c2570d43353c838a017d578751e2b5874a70b8e908c2c00423b5b14b8221781e061d58655fd581531d569554c4691aae60156913d0bb920c1334d2756fd7c2d1752c043cc300bb5150232b2c78131e45b 0xee0f2845121aa8359404494b341b3782daade2078b9a1695b5b201a0b446b0b7f575567549d049b049700ea58487af5c358d7a2cd10ff065b90b21f62eb2dd57d5711dad4081ef50d14f25d30c7aad6a0ea89c05139b48351302a43dc991983c03e020c0c249866f0401f00a512902ee9e0334beab02b319cce5830c184a08c6 0x4974b09274882d94711c24d807541235809a98b3ca702849302fe11afca79a8cdfa613053495f256b50fccf0632f348d0110318ca4e39143f15e020210a31e75263cc658abacb17d28c445f6048d265131df133cabf28cde5f297ea300532e7d1e4e7121802360d6a307dc68f7c15ce56694ca55b1590544bdf753254121078c 0xf27a4f1b8cab429086c12e2a0d2a68446cdea222e269111345828d5934fd13159f5238e0cee2c73689a488af68221e821360184ae2c14aaf780eb9e220a11cc442d16397451a84a7048f3083794362449135b98620a02aeb052ad7e54a4a1485975970ae23b302780126104a3049f20fe441c059c68a95aa5ba4c55e35a8b428 0xd66548dc4544bd1847a84cf459744ff788d321039b4eff2b18afaab06a33002692c84c65870b51e75085e18d175970ae238cc478c1aca41309c46897a78c0d5e07c04009a0317e35ad466f3855835210447c420255954f6dd04b3534ed04d201d73ce7104af4fa82558b741b397489a988280abaad7eb222c3f4a0f7901450f3 0xea13003699d5087e0e583560c584ea35bd4e8198a520cd528c224501b469a9123067fd905751d14224267ea5d1064f60813901a6952a446f51f1c7a467d2803c52131a3e99159055629529484608b2e89fee181f05083cbe59d12b7e97044268a916bc0f0312ac5ae2584532956c54a9562b93694642540c0bc129504d5c551c 0x75051e9b2912b147fcfaba89a288044971ad7c5c8096e9fd2b9ee2ba2cb211d60cc86248e7dcc6e95088054f42810ae8112722ab221c805c2d9aa13056f92529f2c6552107638afcaa7585999058956c55abfb02f8e79506a0822aa922ee1db39d52116237caeb242cc82c4ab62c5ee911f55711cf655b0957a4133535541c4 0xc01860030a905c4132c131d87ae853869c24c7218282a2e20986f392f03851a061f190c9dd00b85b036d8d9e042705470822d8d5553817a159130c807058956c5097e0526de50440185b2a0d2f8299db2083809245dc1bf5cea759256e30b332081ac4ab62c8799ad6b751dae443902d94c025da7e541ab909525f14c3a045da) (l 0x5557567d821d11495e060e8503cb5618aaa1b260cbe1485e7265d2ec717200838737e9e3491256ba344031a290aaaaeac18c269bec234a632998aa9fc280b0550033494a27e892eaab12384b3aae2ad9c22b01ac26ba28260d51cb1c100a229d4ac7000198a1634808000dc441513658454d05c3d005b1c860000e44103c133 0x775b913fa22768ca968a44ccdd2a6033a7191da9d80067e5d1a225eed07ea84db2aeba401f44981aa8ea9a0ab9ab8a9644135dd815af54166a3415753fd3544d83b0b359888b9daa2006370cc853396435d94324900db01a8b870b35e9574892b4922708aaa8d80bd10088b56b70529ca5aa158640382a4e8d2488a6256b1a10 0x8124dd5228a83e20369dae44165897b0cfdc816c1b9cf25f044fc5ab87c9a446eabbca496d57935f821558bdeec14c82044ec08a37548a2a0f8844dc0da76b91059625ec33f7205b283711fb674ca08f36d5ce5758000c826444bd3854880e2750ed130145f357454da728c20f85d5fc51054b301a994b1134c0bc7110548595 0x7886417c338e3a860f62800c78c015ffe9d124228622161807c339f90720d12c45f032c26f8f5d99ca67a9a0a134c48150f85562f7189865935e0189cc52d522409d1544bc660f07cd6c37415d6581d4da784e115d50df21a142aed8fd6530929caa7ea599baa9e29bca9101c4ea13000c228e9ab9ca412900da3595a655e160 0x29aca897964a0b5cd5db58c9192bf431010a9b607c040672914b3909425943e8094100782964de11aee337b68058db0f05c410ca32155c2a9e6d2f807b0b7768c0e0dc691764228e15bcee5f682f3935110fc4369d258bdd840e6acab5aac1a9beac12b02ad4abc4a64afc4540371dad564b4710aca800431491ec50381e0de1 0x7d6dd2ea138c8674ec17c508ad2b6427e5da1c22b2a0fa2b14d255d56c82d2ae13342f8a2b076371e31a9c52d5c573295c62a4a4b06637482739c654322f986a900c20ee504946e0705834681af687c551f5349427192d4aca8c46a555236000c68f5654ce5f98b30425981092b3495a332940e0242c006f42944e1914c2cabc 0x154f12820302054751498f32940e76009ae2d57540d03fd166772b0c0a877a880598ae26390d785715c5e1deb110c9532d57e14ce8503cb5616fe7729dea13ad0cad3031ab7e5521b4bc2c5eec215956a54036b54663a6ae72dd05ad4084f8ab1c8de55385b00e05ca192b584e7168b2027f57211b52d9489dd303b5114f0d9e 0xf505e04cf318d7939944e0806409aa3307842735283504363ea502ca1ea61938288a394a44165b928c46883696ec418488ea130165645083cf3ae039a25e13bc1a7b5ea000b20587ad5e2520b5cd420548df457455d2575d44258614a330c08a15a805c848cae500ed0943bd4c952cdc8592a3fff28232a8314241da86bfa0ae))
(n (l 0xbb13aa4912fe63c2b88e802bf94a0032a8be285ca6d2b2582835544cd9262f2a4318000310cc50b00334c0bca9001a607110544f95f558654d855e94bf5871488a22200e4c5e1e2a0804d556940a354ac1a986030224d40f539490ae08280b220b2c0a7143106d2c18a1d1bca911d4260228996b32843ed72a5a8f15188454d 0x412360a01c3ea6ea9a66caa3c00885a3514862a31489a0a31aa201b1d6257d4032929b0a6d2af6abba8f48a0afa8280494b3445cf5508806f7288eabea9b8abf2865a2510860a2944a4e97a5d5a200a5aff81eec6c242a64a99eabca8c4abfab0c00f68d8e1d540afaa17a9e8a1b264b048019b6a2118d76228e824d97aaf1af 0xfc58d5931b0e1383b21b1187504ae8a93a5e9756880296bfe07bb1b093299ca6a2afcaa9ff68048143f54bf3571649501849e789595301466e2844b9f4786986473102b04a8978368e056995b0520868a4983544b58855520c6c002495582519557308b0861893a5e975688009894b4455c093f0fe25fd7b46c63a39ecab0286 0xad7fdb2423a8758a70184501875de144a078bf2916324e9265711d8455ce0c2fca5d7753ad48c3c8806916c9cb4be1223a8159115f31c91c72615109e34a16554226fb6252b9c590e7035bc84830bf2975dd4eb5230f221d60348b6412ccbe1223a815910580c09d6228be284474fd8d2ad095d301439d0b0e0994456c3628c0 0x428778cb391102ab283e6f258d61c4922b66a51c18800060441282f1300545194b2505af8ac12bcab032b6ea4c7afca4533374d5dd576148a2e4bce26c252a8844c222d609e65e14101b3d875de144a078c22a8eab9c10a8e3821b78d7e500a509cb4911d40ac8054a71745ba00427052fca5d6459d73122459694a988280b6a 0x805674e1a678f1c40008515da026441b05f7841abed012f5f4802f45877adb84c553456d7d8063c0000035863c2f8e1f5c8db5820596620e754c0031b3558d5ca43d26a292abdaa447ed1cea742c501e93517e146abda8203e14fa53e545e4889245321706200e4da876cd4062602c9416be2b04af2ac0cac20b9f6055e455bd 0xcca710764400425baa5e5d3f533d567f09fe63566342ff800668d929188d7f38867ac48912f42388187c8b7b7601479561052311c4028672c48912f4238866800027dab81e609a86a13dd719289415630232f0c001eaa1612a09417801af04055a651cd80548c38533fc3557795df576907ab9099a1e8bf4725ce6bf41b4a147 0x2f0abccaa98854223462758695aae1757684c7a6582f829861f1729f2df68404e3a940aaffa908985d08001726713e5925590540ca1f8954b9fd60b224b11240a06068998b2f17a8658266f29beada2523de2510a80ab179953310a84468c4eb0d2b55c2eaed1b377d5855263e2f744bc1aca3719da85845452d914548011731) (l 0xbfe532a8aa5cfa88a8603c27cb39afd01937555ff86013fcb4a8dcf88ab25a388a4845ec9f2878378b82b9099a1e8bf43880c8002f10c8ebd050b050743fe6c397c3384baeb092558f5287f92dc57143cdf5001ac31e25c9c322ee523f582c892c449028181a2662cba80b17ab9582769c10af02a06e56110c21381553f3fdd6 0x5461f85d5da2bde9f2880b423346d5590557fcdf56d1291ef129d0b7578f0be304a752f5c87354fcda78bde2f5263d42588148bf82ff20c13b0cd35195e4577972a075b5097280103694e2518da35128200b22a0a91678103539961059eb22fcc376b968a81c4000a486cabf8a1e00e1bc2f10c82f8671c750c1fc50018f1802 0x6f170588d6228f84742918b17c7605e24dd4e85230e3e175e92b70a160a0e87fcd873384bab6eac7abf8a11768e2ba80a67bc46b114792c41411e742f20b1e17c760eda9d4bd721cd53f7994da7630160e05178762a042a3180b02f00340d540517104c704cb6342006708c18424f961820f84c28b88261bce4bc8d0017e8489 0xe5ee3251286ac60465e19c4a000930b07028941795200340a8c0a8a6281aa7328261a50e9512f8855a313a835946ed2d3821498f63145254fc5e0800b081a9d8a73282871044e153253e16448fb4fd745254fc630b0250401d8aa302a6449fad38508760b0cfa231e12801b783c0d32a06a373e22ac968b4ab884314913e50f0 0x2bc500e0c33a0bb1a0010aaa064028878119b08dee900c450a2960f6e14541548c706939af5c75918320f43b052b2763cc8b9403022bc4a23a4a94cf55197930b0611282f00354150353994113847465a9197343fc98581282f0ec50a801101684668daab20aaffa54a9190609d86eca9a6a32bc8aef29eebd4027b906723266 0x3c70074774a2d386f42847d9238d460545a130146c145c963b1426edb24ba2970181040932d2f45f23894e1500825e658614234b13420a267f0102ef0632850f1c05cd474774a2d386f2a847550bd45c0a2d32ce0537d596028827503d398ef062a9c01d1dd31c38611a91e115f95e459e870292036966b45821b0411065b0bf 0xa56b4d53b0df357b562052c8c298857b96e047463151a88add188d6f1d14016e0ac0a4eb802982cbb35e00343daa8e3af6a296b7056052377c08540806551aa3a5188d6fb803a2805c4130073be2af62a687f11e08d38540408bf57712d52a5cfa6e288d1828d828b92c76284ddb648b8051f2589a105133f8081119f192a14 0x1003839a9cc45fabb8982b3c150230239617c57309821182a2ee0985d54a4474a15fad00207329c6a021041dced525c00cfa42c0a6edc93f85f15085546597480fd43395675a9d2a0e22258e15660b43e01e2f380d0533768a8f414bc342181084205472355d2f45f23a94eb5148c4723915ff2899ef398b86b142340c68f14b) (l 0x7005c04945b2c4d06404ed86be15fc14ef80ca5f1693445ed18414ed48a745003fdba741068061fb848c2a4d5229d14be2917bbc0cc352032bbe4141301839689962680afd5b5e9841749257fc0431ebdc2edd120741068a452f8ae7a241a91ce54824d02602bfef9db24c9c8d5aeadc57158d989fb1c9cc81e413b61afc5ee 0x37d86fbabe2a150cf41d25da21a111bb09845548dbbb1446cc1779782304ffaf0a09ac2ad7aa64a55774853dc91f03e85a28537658a517485f16d477295b5b801a1321548742b8a030cb99259502d80202e5c80a7e235ea3d115bee95188d6f4c8b7056052377c4cbce2e040c0802e7a320791c576317b942613206c1d04965b 0x396185554dcc09c74d254bb82617e529121a857e7128642e907273529daa4b801b6aa11aa750270a470dde25288f014390a4a1515810d020254216e1543d0190453834798150cf41d2446fc02f8d084c55c46148c018bdda2f52f6b1b28269189161b58b57430a55964e3a81971b3e021b755594833a95b4477a920473e6d48 0xe580fd9b2e9a0f6dbd40aa62a5c8e3864f8fd60e665b1ea00f89877161650afdb20738a62f51cd044f54c42ccaf51615df2a094ba755254ef5173f4b20a9e708ea20a9617fd3d56ed5a46a08386b022ca16a234a8b28643594820d84e193502b9f1f96dc2d40151c7c29ac5a889ab98aee348d40271d05dc520102231dfc39a8 0x25972923285f507e58683408caca4dd1d202afb46370a9453e0f40a634a0d011270097996c7a972923553e930c3dbd51b7c12c5aaa66b0fd54654226208e982ad8b5708153402c1b7c96086a21650b5118519bc8e7804f9188cab2caea20d817ecb3f1a505571d0a6824632cab3a86c14c69474280aee9a0cb2c13b61af8848 0xb955c146275c560e025894b19ac6a26a9e6ffa8b0ade2adcab8a8069947a39f54c284000f9d4b4c37da629095310090fd563d4a3f4cdd75bb0476ddca9f0620c044e154f59d41232ca7ea8d5864d0068f00158c1906946b17e11d77809184e0ba5a6aa7ca4efd7482337a31b854a20d13e0f42fc14c2b18320681a51ac2dfc9c 0x5765815fce62e1be508d0358d468f73d105920ee176e9d04a4b8680804167727a384fd51a3d96522bbe1b5accaa7a89fb1c9e2f734b22361afdf5da5895e7bec45f44aa68f20ace5cd451f9316c37fd59a58c94fff748ceee33c00b02abc51a1349855265f01475be2bb6144578948ef89a534849ff08a0abac9f15d40a96681 0xbba4261325368360e824b2d83802e264a2d3432c8bd675445f9a615f852b5a7a1b6e8f21900801c03c2a52e39a9cc45fabb8a12b3c150231427aa8105a00210476a803aa8843a43f81454fb50711a2acc16979abde81039de811e3768829786843025884092f45f23f14fb55cb24ee0e414b715c3c2a52e205b27718239052dc) (l 0x95c550ad622fc7238aec7281cea9aa43c2658c0982aff9700f16e24a55616d032c932d24514544c01ceb1a3ed4c5559162f5231dda4814e22f5484b13a857e819a451758d4fff17011c60a7974909823de09fd2a504cf2190080b9a9c7430d57a45a8a512daa149c1a1332a9046f2dcab991eb1502d80202e245cf4e2b9e48f3 0x854c06829988fba8f4286ce2c2b78604342aa94ea57fcf8d85db22fe2e55614fb53155a051692e39a9cc45fabb8a12b3c15023142aaa9eaa040702d000dc3523e62ddd2253156aa210e90fe05153ed41c468ab305a5e6af7a054554bd5542e0b10a3e08117c8fc5561572286d2f5e11455aa85c132cbe4ac29f6ad10c3d6458b 0xdc758c142279825f95288cee2728b2a60a75149c499238015cd571ab45922e0a22bd08eb007ca2038ea8df0b07e874d604057b18282bb89c499238015cd571ab45922e0a22bd08ebf05003e5924290222f71c8819f3b66960e55d8e2b91cc8d24549548c38601a8aaf12bc6b81ae2ab929656340125155e35070b8aae4b15287 0x1a806902a67341389529e425f91ff03fb49148fd858763940319ac8b15299ee0738e5859b0d3e02096a382ae4ae62bb8d235009c7417714804088c77f0e6a24974cb0ae2ac4a75ab1caa986490960e25c00d6f5480e22a44ab228a2e79bf2be025154c1425aae2ab9298084c720145d24520d6454954a213ec8da0515c16af08 0x83a836f884a04009f54c2b5ff84a2076fd64e53f163256257f2d96376a29861ef2a807013ed404352a2dab984c108c15177188529126a9eca7d28081055be51308f23b897106540d50258014e290d505597d54089ff04959c268480c02fae2a692c0a941f003625fee29da5305340a7525c68ba7d099f6f3501a02e8b8ab1caf 0x1902ab8ee5ef14b49d74a2a952e12ecd07cb1070b2c8aabca3e0321dcb9c12a398138e9a4a85224f524bd5e57016ee09862942bf9e00f2738694677528972c6046e0ac18a29cfca347aa6f32806694214fd53f1404354a2e29d4771502527088a3010987654961d2b0e33c4a008555d51f0193361386b150254a86812a057f26 0x628fde153a961c12601a0896782bca493401a3c0138241e1f0d961a0320d29a9f6b5503541547229281001239f963355afd91514c0e7f09440f25a80490596151f0d96190ee5ef13ae945530bf8520772ba00c83e16151388caf8695f52a7e0e2bca82acf00799616556456455480617f0a40ee57401907c09cce1e1a1f0481c 0x6cd4958388151b0fd51120cad0716ad86822f769c4788d645480b32834a5ea91d62b504e1c5127628bc88a1d290669ad4a8f270d4238cc04b04292130dc78d64e5047c3cb4d2127fc2292afb2a52a810a2170071a526ad290a94a84fbfd103008495aa9fc32c0cd318a6769bbaaaf29dea4e11146028402fa4690ae8343840b0) (l 0x1c151d526e4aff83fbf094f212fe3954a559350b0eab8d5a6c91705254e244ef944071e0a239a7a4a963adf7570d4a579d490b88e28eb4d2127fc22d02e50a87dd5702a5b80a313e0600fd0667bb7c76142bb8a264658204057b1829a053e84cf03be0a514de7570150e51cd53f711dd85af8510c148501c098b7055a4a552a5 0x6ae128083f55a355994025d19357a1520007a5af08371295eb0470547549b92bfe0fefc253c84bf8e55295709d93500a92a2022192c4b1d60e0b24851c572ad252a95ab669e655294ba2c8ab32d25c36b0121c58bdcfad811e67bc08fd0ecaa04288486c1879829a053aa9f4267d25c36b0121c503bd700a87a16de1dc00fac1 0x74a936694d5a086124615f353a9d90a37bb150a007d725811576579967844b2774fea824587ec8356cb1cb57054a3f1c0d622e893ab8cb2317e57a163c595d5720681754cabc4581868d0d7c6831b64a8fb84729402a9f609fc5a0c36abeab8aa5ea1313c27e94964ee8bd4f0ab88a9928984014fe55ed5e558e565451c039a4 0xa2a2a04646568208a84280813d72c33aa8f23b897023591468f0b1e13d6e23769cc51309a0044083201c0d215f90687ab88e33baa629a0688a8a2e882c00719df257b94032376e728a682c58bf75e951458615b6538a25f2dada52878a94459883d1022e0ab9a9747314236d15cd50c87cab52a35699a731490f833f3a9d90a3 0x5825249b4f092b8cf03a85972e2be1a24cba1a05455ed5f4d2e39aa11b98ac02a3cac0ab04b1ca965085010c91a145c046c02b04a5fa75d2a2a2a0462c8b19020b4107541140409eb96168567565154b8d19b520dee92a4075164858fd5d2862e860402c9a7a20841143800892b90c4f573d068ecd33aa022040400e05fa75d2 0xdad044c52a0a5b1a053a94126e42c7b58aaffd329c815046569854aa007fbe2eca168d17bc8c1cc3aabcad200b3eef9504a5d2688541d4e08842bd2b023bd5081a07806496964153ce102cd82a585ff54556800867829b3aac82a6816105530c9e2a170394a30ff806415ca589839a10aa9f81cf69904b9f711d337b16205901 0x9aa11b9ca347b6caed281ce99bd8af92806298a697a544d51458615c8532a985410ea236a16aca829f7b2a05b1a2508a32a423be3d2a19123661af2aa8a7491d4d0cfb541d575558bef883048d9084155e9581122a301420680831b1474096396acea8846282a85a72bffe01ca56b159058980215bf14c0e78415b252e7cbd48 0xb8831b1474096396acea885055b69219223396a78a92c1a1132da2c2a2a2e07e5b98ab802d799d52fd3ae95158e96205857c25103995ae0709e0052832a0aa822a586a915a9c206873d4f156583a068766863b68adfc02a00fb90ae2380818c5eea9b04a4a0631a151256be3a42ea0fb68f2ae07eb6755024a2b6f1202e8a21b) (l 0x42456a69093fe11d64b8ac02a051ee52e8a96e4ac52a4d16f54d17aa780a01500d5457c9462f08fc6581803e2d2b641f5145e4e51114d35d15cd58315231a3cda784961056c97331a140e768d69077c82cfa975410ea26882d98542d041883aba48913827f04cff7b4f430b26e0882aaba910f6095e95811dea915180a103404 0x94cb05215fc02a29803ea9b04a014cdec57c940314d2f4a89aa28ae42b6aa7413c12c0c8e5ab92aceaaa67da86473d5ab546506874132af116084f07ca8647255c27801afc5212ff60a015007c132312b5358bca972e99bd8b102c80ac12f34269cca028b8aa54a8135bed9a086e2a5fc2240a79097e99ab3aae83c556f26213 0xc9199da2601595c632500c18a65542a821d45414f418846d579530105ab278245e4cde957b15a0440b202b04b50204959c2682d2b408cd181fca69ae8b4ea077e4b8e6ac18a342d3e84cf1a3c7a0643ed5a5572d4962785d51d0083d9d51e8190fb56955cf51e8e8119409a0d132af116061a0695f1a7804121fee106bf3ed46 0x224171de620cf68cbc642f8ad6b02923f330ad92a6cb42bc28e6882de413082d368185d00b8170c16fc14fcaff9f9b38fcb45402e04282dd9354057a68f29675f929c8790bc74403c8871848ed7239e4be2235d94ae5f5bac0b6e437d32206d52aa6cd612bbac00099041f3c86416c261f1f2b06abdaca0911f4880e2246e84 0x8176c31620043d610c36e31c8b942eb8404b82a344ad6885f053344e557257a05922309ba4714030ba67d155857d55f6593d584561563d500942e71947092803ed9e2649508b5aaa921358c8046c2e791afd5911640022435223b6491c570be024b63c24860b9670d0f54295120445bd5e209a1ebe21364cca857f09a8070240 0x31a102c2e0a110003e41344551054497ec096a018494517285c92d890d9257322a4013451092e0ae128858cea22524a6229d2654455c575c95d8493aa6aae024c50bc660d46a4112a4d11db249e200690925ba604df1541a904488052682e3aa35e620cf68cb91fb365e3238ae93a94c441576516009145d9a567942ef92cf2f 0x41b761193cf48d780566011b4494ae6109bd58038601e3c0b030f88018d02d6858594c32f8179cad617bc7b29f044157456591c69e879c893194449b27b017ac267b36be6a4fd5835030497c882b32a179c28bb34a5f002f58430170f424c44ebc687c979c4e548c238afa2ab0afaac9eac22b0ab1ea87c3296344bc5c94034 0x314057a15164608249ba70c030ba6147699bf2aaf2bf6afe2923b179e55598558a522558b561d2c08f805f3383e6f2cb4a8b00dc40582b887281c08af8a216cd4e3145ca320ac650bee63b524aa4865452c6ae25926f126b55c165371f6e00391a345ed44030020d205ec48250c2b346f84a02eb95bf24ce3bfdee7a09b5fa91) (l 0x1b76d464760beabdcf4136bf52208370d381f779e91af7f0ec284122abc19273235e5e25985f1fc3b08bc46915a17c0cb86fac1b8f5ad61e55f15c5754d32340a176c71946d9a8a2e17ec047cac18b100a32c30db8c705c468a8d1561c686e3b49d9417dc59fac0a5e1f035911c579dc27f45262a0125712f8b21a9fff2d002f 0x295c0001632a075b5ed728010713c03eccdf586b0f02529221ea070b2186bea91c3794de3b0a910603256ec72e25a58a4a0be6b024fe6e3e2759d521fe5f2a55ac093d9cac90db2ea286c8b7c8d1557f096a92773b065d71349d2afaabe29ffee2bbb093b5701292b12bd202ff943348ad12c45f0de543953e077b3780715a01 0x20702936a01d20f4941e818348a742021f30e052b8f96160cef541f1002ed7880cac62d12a0795689a857e88281c3ffdaa5f084404c420c030595d4887bc838180a0c0e6b7d175250e5fd708328a1133426cc5031689620518c3858cd42bf5f94fff40e1a5715ca17145c1239e4ca2aa90b9f6d561b5288302506f49520c48c9 0x99bf6afeabfca48ec5e795d58c5860fb29297291fe6a17dd41550948c765ca8b31ab16a45ab1aa183c702e2037947a2526a9550c9d838eb134bfa9fbb251e25168814fad7e5715cce0186855a2500b860c723655e94030f01610c2f0a11000344a09b0ea923bc0be6707d7f596951601c68710160ae4d6a0ebc0c0d54483878c 0xcd180a70d17557ffec230a4822f7f391f468d51754597cf4296895a355989b270f92a479000894458d4bcc4173d143929b344a9b256b6055185a997262f702bdfb409e10db10446354c30c2620e2a500c6e3b49d9417dc59fac0a5e1f035911c579dc275592d02326222fde67a293350092b897e59154fff7a04124dd4681476 0x145c1256e542c45ee167c04a01a48a191a3ce3e99054f20c09538951a96538dc950fd0d8f100c030b9dc471906363c47a8345da550e0dc2a06e12929f110a323b07b9e826d7ea44106e1a71c88db3fd1a4160b3040107be0c630b1e5bd5a456957b2e0a8b068d4400d818ca6228bd1459566030355220f79878060182c7e29c0 0x5175443483d2507a060d429d08087cc7cb2c9c181d882ef3fdc001c7882183d832b00b69958e0802b869091f45140e52ea1fa4517074570000ec38c7dda0ff0c1363d8c010058264370d5b95715c12554881b8ca1616af8f962856c0c72a24ad7b20a9728304481117c504fc426c9a6502bcec4177f75847130f7c534551c65 0xaadcb53a8bdc1806173b88e320c6c788f505cfb4cb272945cea88bf3201c1036e561f58914d3369cd2d995a09406324ac71205a892b5ef0ab20a9729b68b87c3512ab17c760bda719061b464221480a0567a8885182804d13a56f152323b08c1d2ac6b72955ef4f14aae3656a94581a40a82000e19807d7a69a36955a655b552) (l 0x95635b94aaf79a44f15aa5100072a846601f5e9a68da5569952053e9402dba98462962850614daba05b02e046b5c860b0b860b7e4b9c313895fb34500060ee230d1a1fea227fdc5738fc95e5a25762a017021416ec9aa17fd4e05b721be9916e0ac256ecd09979e402bdc60300c4625662400c1dc461a343ce3255e0c3ebc0c2 0xdb28a2e0a2b80f0aed122b57c44a3da844dc44d148504940aa99858f5974820017fdeaaa88f70d20bc63057046dbdc057659ffd55116400317b740b0179c9a16aa97b04a1a04849fad444b51f8188517d36a3ca85800d20550c12204a18ad167f48820dbb05ed38c830da32110a40502b3d44428c1402689d2b78a9191d8460e 0x3079845289dd54950007e5826d354c9e56a15a956a9712288af509d50c5514a21bd4c4818cc772c151dea0c1930a3cae334a000a174355e41c7f51ec195b5000b7e941ff98942c16429001986c32b0ab372cb0b13a8a2e9128240014785768913cd339954124c9a8daa160032b8c32b52a09b0ca012b50175474d836e0ff800a 0x673d54a1ab2ead0a8bc049099b0eb2684b4ca8fb40ae0213566954f500c66c3299eea728587f5403775063712cf6247a837292cb062bc366954e553d402c12b0cbd51234e152a03fb16b33df2151184d51265838d94596d401ffa8c92995805bf4ad1651859b0d3c1ff9a946d52494963a8229691376b7f94fc0c4f68c609618 0x8bf77b552a58b948300c223dac4aa6d3bb400d5523f28a5d058c0bda50557a59d227be2a1006bd4584e0ff8303aa4b8aadea8baa3abf998eae5a8faa571aa56a0ca2828ae0dbac0ca01fb0bd74047b4ca4b5ca12863b7d44b51f8188362b24aeea251300a9c2e408464e704a0bc80d445481e18cfea7ab26a16205500d335201 0x85cf34994122a629a5afe7557155ab56b17634c3a8609805b8e8c03c00050ba8eb891ea140a1820c508678a9eaac98f8eb13c80c7e441718050e77264c3198f554415ea7278905e165f00295c000ceabf4af82b5038dec024fa865650bcb6a79ad7e8f2c78a36110005bfaa0ffc88a551cc5a814517048588214b200646ec2c5 0x1acc0be9b2ca9a2b2eb27ac60509692e2a1f89c19ca2795fc74564346229c04033e12e312df37ca2c11c76c15475132fb025b6721402502955887f9ee685a9d49725fccc85711c9e57f058148a742afc278b92a3caa9f833e55621b5aa50bc76a6902a54824d80561d58c0c41795202a084a0510c425229d0ad6a833e0012552 0x9b5741347968977b3afc95750ee4193ca7fc18601dbf52b80002c4aea7a0a1728039cf89113b0b2cc41e713283fe0c032583238e3790af2270d6aa4cad02d12a030122608ad4a00e65cfb70a519b4f0faa3c6654023fa8c40459215629da92eb3ba82cb8cf54804a265572042321884b9c88f926496e03f0c321a03ff65351f0))
(n (l 0x9360547c064b6068180f80c8ec60367b659c7f505e3c8579195f26d6a9383cd26549d528504891ad7ebaab8cadea9a5dc609984681689501950aa6064562f572d5cc5db135aad160c052db7ea61a70d7a889ffa2540606533a84d04bcc49ed325f6918a9c34c32540f72ec4186414f4786c03acca0c2e8186a8950ca67500c2 0x30caafbb10a9026b504ec38b1626534c517a0dda3feb05abc8a9928c3e39aa7e03ab88ec72fa832b00b805592110f071257fe72535911c311486a724e08b19e2ced724103721a8c938019f8a8400be445a8e95ac4b52028a1c24df2713aa18a88ab7eae4a825ac56b54183faa54aa1ab0e099471a3ea902ca0a303601ff34952 0xb062cbeaed0d382d53251cd53f01d4a17f6d2a8c4818ee905ee88e408a6f3101c6aaaaacb012329e1a57fd5f9591164c47192fb628968ed238de61606f83ba2c191abe8f0f32bc97b82f584cff1005781a3718107d9a0066455b5502ce244ef878101490b2f04c6853d55058354034ce095831494d9a650b814affab70a8603c 0x1b809a046295565809194e18205e6823dff57e561851b8b628250c14440b17b701a5b159a49580625557be34014adc2a180f0c32abeec42b14a09c3c94f5b0e2c589942cf3d1224834202468b62b3421946853d752b3a145f1407c3816340ee90c30caafbdb862158a5b0e2c589962a5d311dff17baa0b06a80699c12b052c16 0x902562e510c60b30abb46caa894b5c68203e8056706eb1a065f30e8985bdc41a0d2292a250983a424e0fe5086b80dd537a9553547d42cf6d1ec26b97d74047a94a1ba0cb60caea084c0c24225febad068f71294aa99a4b4d53547d42cf52553e634100ae1215553da2f8abb4ad1c44a1948140e7b69546240c77482f74aaae20 0x2ab0a67bb6717bcac8294b2438a21bf6b22ac8ca8d21a555871a1b8eca7694b40b0eab82caaa89946841a600dd2abff332bcc668b7aa05878101490b2f08865c274c9068404c42a86a8d19a15688656e18a56316a058bdd515d311dfea92a54b07ad45a6e8fedb86019a6c82af5a6705ac18ab82c1ab07288650bb26d92b66a0 0x13137b0832b858f6bd482d8b3e178c160c51fa96a4c3c2e785df259fed3d9459f8bc036e0b968887e22c51cf0c50aabb8aeeabe4ac607317912aa9aaf82b18a513b6cb1814b51a904486adb94a428b02007129869356154101d30638555dd548d59056c555450b3d3e52f8992bb4afc0a2298a201f2dc01a6c52906c7ac7ab14 0x6256d90b1ad551542e8b87a19294a9f03bde34100ae12257c9554f55d40290a9bc038371db57756a945832e477ffba951f3ed318409918a81282f2de29aaf82b8034d9055614a278ed5be1604f97af4a8f86031dfed0aa64898b9f8264b882823cbe3b04afdd950ad6363e641bc4084732370069906c7ac7ab142ab0a67b85fb) (l 0xe15cb557fea6517b931f330a83181489012daaa4aa92281c1a90448800969b553ff7ab06c5e04994138bde2f51cdcb56a169150189823158fd4b9f97d5a1520c0308c56a347818a51bc473482838937572965e554503038e0356d98d1ad5858ecac2d017f298aa52894ca019ac199ca83b680d04c6c2420cc613ffd74047aa8a 0x29a2c90183d682ec38cd62d50cde11be13500d9b54d5412072925f059c560a548071b28af620754d17dc4c3a66d5c874ca08f4889a2915aa9274a557ed23152dea4aedc344513a54d14b238c0a706d6685b9644165897b0cfca837ea4965b003092fe00f92f8879534274a0323b50994ffff79522aea2ec38eaaa78e748ade44 0x5122cfd5c434adba945f10a837f6c6a0b538d95591d5363d882141ff90dd75715df75c31322b1118c1327295f45254fc5e0807c554e51a904488046026466e5376aa6a9a46d95338987be550a370a8a729b6851f1013a22e3c634a143058e5530155c9ea7ffb6eadc2805860929564546c410b10a8bfeebac5ee21946eaabf0a 0x5ad28a030029819c54d542207ac2634528866b06676500ed2f0ae17ab8aa51603ed4c8cb91dffeea547d02646e00a27208ada129018807c554e514b2aa9a295449940e1fff10ab6eadc2807dd5a52a943409434ca7da18c99784a4062005c55495c01a6caac648a85f0995a307be869da1eeddaa9aa91348db285453953f5101 0x251ca6575a0541351786932a23ca803936a1dc8520c0340eec04903fb00699c2aa082c462f52c916a01418891814dc288528549d40e17c8c8ad7151125f7d0969b8544d4680843f59a3c403fe690400c6c1abb0b1d2a75b48ae2b90088b0891333450edca1a91a412d370a2006c0c6ad6cbaa52ac02bb0b1d2826696d22c5eed 0x99511f5401c9b50e582aa6e4a964145d3a428af3288661baaacd2b30a7ffb78adeae58841481526867b933f732a33028b0aac4a590304cb28d8899567f98d35bf02ac9ea11ea8402828a09802a4cec28fceeb262857e4cdc4a6c5acd3669402e0d568b48e3a507fc123b4369c1361c64a19bc237c6caec2e664728d1e198e14e 0x6465a596ab4d5a867733fe23a400e804a0bcb78aba9346ad66144d0c9da9005196ce2aca2f04cd8249acf988e03cd4047ac4a59226581564f52a89908a4650bc66470424403c228cb502163de955895330493f2a05376246b47c74ac9cd6a402a74289e1954cd5b558542cf6b945e2aca8015c419cc1a23b50cbe348aa2fb417 0xb2bf8ae8033b9a671e955a11d720989082a40289e336ad4339811da2272640ecf67400bba8643407feca6a3e7055114029d0438615bc56f561452c8018a682c534feaa72a9d2c7caeda80ff7b40c76a5566e3043d820fb6eaaaaaa8b382de68de5c53062001282f0b26f08d772cbe9c52b033181c76e562651fd63310de657f1) (l 0x2c147a3265c2b96a4138c0a77555bc504c031f2bb4aedab5eb4c280c2e159338cb054489e1e4378a017555d0574563b504daf5a614061b4e9809a3b2a344a9ead0e9d4268a615415f6918a97652576e1a228a0aa68a591c6053aeaa5967a0c433eae3ac5aa996e4a972e13bc1a796484964f591966656a16f346f2e298329c54 0x3dc62b62485408134f0303b105de017a5eac9790361f40ec2cc2957415da54d8f63e635083951154813c285844bdbd526961ab160c31d8080039d22aa17a691b54bd58454dd5da554e5750add3359e9256f9ae844c240408a9a959669bac007d152e3eab2da843ed81c6700c14596965954ed66559eb22fc029e1122bc93c3c8 0xd3577566c597956af6b132c68c2bf5194132e2a25e0bacbaaf928666a508a209fa348a0b2cd6b2ea844740c6020560704e16003bca0900b7aa0918bea86ad4742c09a998354bd5862a6dea984a97af5886c22083941ff0489baa72aac2842a9195d4aa11eaeea85844bcb21462b2a4052b4bd4043e8b11cb6a52282523d5dd50 0xc19edf024a937aa9a266814749512db26c6b80fd1e459008e2935f108695474f96966c5979440f26b661d60e5309442a8e3a4aa3f45c2ed92bbee8ab819a1c754796aae93b813e24794f2e7e4ec441081e0d6d343a2a35a18955593571085556e0238a0b2285c3630ea8e3805db59b165e570140e7715e595ccd1053f0194641 0x71d55254c506c6194a8394a5b07005c49547e8b84e8ab80e3a8329d04e8a8d68624ce21ab69d5875471c4b44beeac466fb06bdb2577ddb5715c7423caeeab4ab556a9e75d02ae3afc2a304ec00a04b32d314196eaac365c0f29165b0ca541ca524b2d8170194e8a8c489b3a82267562337ee470abbe266843d816e8f2b4aa19f 0x1c2c9354296cf2e763ac14f6247ba4a35a189114771310a8e3cdab2fa9a2e50a96d74840aa956207c847583327957344ec1d82b0b3320ef2ad5ee2ba8eb592bcaa1fa1b01c0834ed53c50188aafa808973ee0a857f432cbcaee2c88a8978368020c2bc2b07a8866b50c82084949e32cc0aaab09aaa6a96420b38ed63c5f85460 0x2ecd074a9137f55a8045d12705380a16417082ddb59b565f57593b0d174d50a5b2850a7b123cf21907515de5d2102aa55ad5e33277926875832a8a941c499a69948a00c096eb98be2e4137b480a61d022ed308a0eaf895cc5f04ddc952ba0377f6026e60716d2aa74d32bcaa1a0d56a5f17200444dbc4dac973e68701484a007 0x53d0e6a940501452014f149c58185aa0a6344ad42938728eaa32af4a0e24c13b08a4ac01859c62b1e28cc9885779350aeb22a51f957c038a134c045006514aa9b90488eca0180222706f2139ea1a1d88098ddd03154ec2854dab2fa965b96a207b0ebe529112d29500b85b1d85ccc2f4be2ad40eaee001386232c42d8952ba01) (l 0x345d31421310e7a9405afca94982b6082bf8c403082ad8b575654104ec6a548442ca3a7eba95752d132c54e5e58955f659c16625103d4a554f93d12e7e6154f940f77756445479092bbca4b2bc8b23aa25e119b94633d645f8e689506d63f44d27453709ca5319032be34c4aa82a4aa825e3518c60f852a8ae4aa6283655c989 0xb4356ea2b56a017410309ae4c529a0e4beda6527362fbd88504988358b5fd04272e30948c4cdb04ea2805a65e78c428241a45b28b55af45a24cd32c8955f650afc9c991bf18d068b450e982b52b55619fdf020cf62d937aa9a2668147271ee78d7a4bd44c461225b61b042fd1e956bd55e9105b220650f49b9ff913a8a0c23cb 0x871843e4ca4d50f49b9f14f6247fc89d453190308f2d29544226104f32f09e34a12f8629553f06145aa502488ea05653b08a00c1d3e7059894347a5b5345c045753e045d61a1dd6a7597ea1c73b098ddd03154882cb62d4f418873d4a04e0b312ad7e50a97960854ab529440f8704ca4d946c5180d1e0189809396d53e52e7c1 0x6656c56d2562a2456f84a05240d16450489eab05896d4a1b1130009884f0baa3a05cfafaa3325646ab1fa914e70c52c18ed8a81de5221d616ca2d55f0ea056546ab52a0302255f00d2d69310bbc28940f1e656a55739a95e05713d2844e8c910565b4aa9d3d2a1a4c0d201155a834b94e00889cf834981a4be1c05213b63a875 0x6fd7636ea8506256980d16a5148d4a260e56d1062560d6295083cbc13fe28bb52aa529dc125403f471c920b8211f3299d503263cd17515546551d732c538002a6cbf72e7e8b51c9709254f909d7be54efa8e1de12457414e04b00d3627564996445e80fad6611b6aa61ca4a29158b706d44e9d2128859c0341a82803263a7155 0x243dd0a2b7e01fd04a4ecc687861ea52906e92a28090102481b03b8cbab52b37ac04ae226a55b653b811a7294c74fd2ad2ab7aba4a8a0240409206c0ee32ead4acdea2938f5946affdc42710a0148342f0293237810c41a7ce84cf1a855a9d9685938834f8d57250c1ab50a29514e25b69e1078c5a20a42f00d06a34cac92145 0xb6cbaa01b573ca2c23463aef0b4ac9aaefa0d56367dd258f889fd497418ea7957c9f2afa5470acd7784994e077474959d54501a9d9116955a149f71d03902156a154318d0a3443603d6519ffeadf884351894130a0c52308aba3e85030bc452b3caad2ad428e5b2ea9f29305d0d127951e00d17634c18b441485e01a0d469959 0xe8ae5459c5648048ce0e92b3cbcd24506c085566159756ed13bf0a5e210c8b8210a31c4533a8ec27760d7df050c366d38e815831f067714a57b14351894130a0c52308aba3e85030bc452b3ca86af646d30520d16a527dda851cb276e687c982e86893ca8f0068bb1a60c5a20a42f00d06a34cac921ee8515bf31d046969506) (l 0x35d95df44c6e5f5208c68f880ba3e845e0c753cab9c8246a4240e92af4df15d2800464802499dad2ab4293eeb705606b76f8749424046724102484eca89471ee25689e24a0adb078506b31301b902e852286fd29789e5410034d68d3003f2491d0b8400af12d55c88b22ab62a42078360ae92675263d539e15b759d167ac4bf3 0x130a0901897a505d27286a2bca4f1c5ba6104f0d107dc4345d9359c95af52d08e3807e0c2d3f2cc0a45e9f5abf156eab64b60164081f05471eb5542003f4e1135b1c9ec85c4a4e3b51583b0b33c8101df57a556af9d94034253ceaa92a94aff2c5ab27abd8ae7208d6a4240e92af4df02b0203c4ad83c2a3e3a4aefa0d56367c 0x797f72ae515e83639c37add570b4008ca9c20400f6c74f1d0952a03b0d86f195ca27b6fb9043f15eab755c24e168011949ad8e4f66162c2ff9816b6549d080910abb12bc6b4ce27755f159005c24e906c4e5190af413d713d3660279efb501889827481dd805285901b420bfc6a043b84b6f57d8835f9b157c175c13cb72c9f6 0xa0a64c7a88a81a9aa1c0d201fa98b000040a4fa437261d62017831d2dca09b2e81c74414059288b6a83827ce363e7c53c5027f8a6e54367ba2034b48fd2c58a4127c61b5578aba3a4a64afc106cb7c68f2c6b5f7a7754215a7c4010592f463d52a59f8fd15f584851e80ae5576bee45220d8e70de7c55c24e913df574af402ee 0xb50a5ca8bdc8e7ce84cf1485e01a6741417966ab845af5471c434029f48f15f8a6f54ec0dc9a85fc91300950a4168495d0ffa9789fd56f520141c0b41514c309d5ae55414fff5ccf141b4c027fe28b947608e1446257f244c0254293e2c92ffa97867117acfeab7ab5ea8e3a4618798c24a38dcd00667f8c8249af1d20b808c3 0x9f9a318822b333ff2ad4356b940336a8a681a9aaa029445c0461c24951eb28c98f670411ca5605426270b042864140041f4290b3d3c86e690429492b5414b378c1c210288d301a2e0b3fa8b4fb5065bd53b04c025423ec5212436b8bc4fea0d012d42c5ee0e05a0a8a6184ead72aa0a7ffae62d0ec0649806d706d3009e12a24 0x309fdb6c1b88522384484c89fb9717fd159c13d1d827e6279c8601b37d593427de631503cd69194cb1c1983b2a0b9ca3aaac91370c45db6a8744e83e817070125a86b0429679520dc6fb91c1d850b904fba2541c7400dbe0d7f6e579f081687c110539991a0db677d47027d6c88ec2b40ad1a9b866d260b7b41afb3843d010cb 0xd55314040a4ac51eb28d6a312af9bc687c5208243bebee03738327ea89c66c340b3a8a68b3d06b340a0597351c2b34e9a4f54323bea3e0dc1407360b9c04e2cebfd3f34632b352811b5ca347d9aa0e2ac5b6cb3e2a96a0204255a8f5946a928241106a0ba1a04c940304a9dd57b056d84a33483404ffde192400824838d15235) (l 0xabeab2f28c50951e2aa73c2aaaab124d7ee8a0b82412aa0f588961156d55e054e941e21a90e0e4b3c1ae5851610583175c314a28206956a316a504c652a115c6578d34878d18c6dd468f68d1b881f78cefaf9097f5304e1a0c753c0bfd2465925482a503dfb22a9d82ebd5252165dc558ccff73cece546d2eeabea8056bf14d4 0x2866285ee0d4d500d00814cb9f20bb185020052856de00f09a5cf0cb55faea1142766028460997f2bed4062bd0507dfc279501596fecfaa8eaa9fc25bfaadeafb106bf380ab999682a3b3e141b1489fa3087a956d57912768361e8358f32ad7eb0ad02bb523501d2a9aa032048020b9f68960d5a1d67959d551c72d0b195aaac 0xdde0dd6291340b57a649680afd143f5e8ae9143b148aaf5fd23b9ecc0abb12bc19709150831935c9eb53cb0dde2bd270a8406eb143718c9a0568559241b0cb5a02bf40816d550df66b8e396c29a15a0935c8107f280c57a34e7f09e5506ad0cb0d296fe3318403db1d3dbd518d28eb43acf2aa9fac2b40a8be85747ca4690cc 0xd6af2d0b12ab4b1ea9f48d237209531ea5e0a2181a062a4c1a60e005d21010b190d9213af00c5a8069172840203c810277528be539554781c5c0548dc7530c98f00fe8859eb12fe8ae645a0549279719e9b55cd985a8f6ade879571c8275fcabd0d72fe13ca81050cb0d28e9e59ae79ce2095e269196aec40cfcfabb42429e3 0xaa41b212045b04bff12fea1024850cb0924b7bd45c238f2aab80b3bab8ea61d08a4c7947fdad00511d9f0a44fd1843d4ab7286c7912769a255cca83cca170706676635a78cadd7d6ab553f1394522ae9075f5b2bd01bdd5d2b302cabca837983614c5b00b2041002abde4968e3d274202442aec4af2ccf20407bd5f9548e8650 0xf53954f50102983db2e7c843a49dd498f1c95cafb1e2594d0d7ffea0e06febccb0d8d12ce82a0f3285c7e55fa4fc5bd6122c4aad2c1ca1017f528b3cb7c7e09e25bc0122ba244a298a278a2592f7011d984243257ea837fa0c5e9818a9258e658a40f89430ad4979bdea7ff905730df648fdc090f12d82ad458097a150660530 0xca16a0cca195c85a98322139cd0867f4110210eb8080b2b8eb199242e9352110631a41a868d0049b953ffd9458e557953184311c02a8920342e801965b756e55b85149f5e426bf323ce0e0d1e53aaaca091b756500aa3504301a424aa30b2b5b8200c3ed052894645140dca8345694a7504123681f57e564d558d6af1901d003 0x355a41a826d41c50abd53650b506650cae42d4c19109ce68433fa08810b28a0d03ac504040594a2571d633a9842a8c884e38ea433fa09c4415480c88867f4145d9353188e0920641a164024dcab70ab19fffaf2135f992aca347c1c048080f32a16a609c28ae5203223504301a28c8514b2b5beb8329318ac6a936ad20d4038a) (l 0x8859e974658283859e25661f737407077fcaf80480abc36580a2c68c06808a50cc4007f3e1ee508b6097e32c2432f8e7071e2c1f5a194920c82c53a5c2571510b71d4a353d1a20d6508a61caab457322b80b40afee89341219045dac22af12a78b0e10d48707459e19208385955a583955652a94122d7e091eb28f5c19498c56 0x82d4161dcb88ce28508044b6b402b74ac10e1ebe15e2ae8f12992bf041b2df1a3cbffd18c9ec5abd360b9e57e8345a28768154859f8b7ae9c78d3d553947450105cfd0eb0da9408055e257d81c0dfea28be94d0d7e516c7a3443cea1b27e3f45bd74e346a0942547aaa9cf2b3b2beaa8e3c24a5180556507d5f6556960e597d6 0xc522a2d0395701413145d1ad4ad7317011d34acf2f63ccac344ba470630a338a319b45b4087a670a0082155e041682a8a9d609a06af28b808c034102814314da25f201c15d5800f10d9ee88ed2da483d64157489804c9956c94ee23c852536a761c957294a2026d1781305be64629014b9ba503b687fc14a3964a0bc0d4670c9 0xdc35a2545279914da717149d38a1d030f00fd5f540d615471e5d55816000a64984bc4ad83c2a3e3d6aefa0d76577d131b97d49741787c9f2afa5470acd3d6a7003539147746d95815c891628b3f9d7de25c54ebaad41cd946b067f8987be391c154cba45c046519042a5108d416908a97867148ab06a0f2b4c4216800f5d001 0x2c080296954284021bb4adf8a050c0387162055916185b0d12e9eb59a95ec48d040acf2062d0110630024e1ace286309a8e554580b44148bb1db574541328de70d4ee5c4010adfa358d46794bc33890d5a55080c1ac96ac4ad869eb5bd891a67898225d238671c5a208631dc041e041a555a0823c82aeaaa28706c5482281430 0xe580f4d58240b70c382c15810052d92840a3a04432aab22c0cbcb2b0451ec2b0a3b81dd8d8898000302c85142053b822202d10521785d8edabbcae8a8b804c2370d5a621433de645369c2634aa35028559228e618c0407456fec34062bd84ded9e26089748e00834aab4104790671c5a208631dc041ed8aaaeaaa287027d6e20 0x42c1088d151e0e10284452d7ab381a8ef2b2aa27f84c69545079050d645290e6708e082544a221d050815d150884c695450790e0d4300ca41962310cda4d0b915563f5643082155f79bbea472d2562a4456f84e21490a07794724a1c5746b52b66b9515d0533d442e1a99ef322874840b18b808cda755143813ea000c51fc362 0x56d7bc3981d03903b5709413145d74130e29344083da5569814242831808a7155bf15365fb8740c3e102c601f8b808d64520d733981b6cb9a8e159a7b163c1b8118982ded06beda2e5cfcd010318822b3030d8aaaeaaa287027d4a45824312b240203d8a8a05210052142065cd80086ed0f5ab7ee1adc69d609bc45c14756290) (l 0x88adf03579a60a49de5c8c724a11ad4ad9ae5457414cf510b84a396d8ab8aeaa297897d0a4a894723a0ae8aaba8a498321c0e01dd1c30c0e6b7d5b57303a072076ae128275b2145d74130e29344083c2634aad3028485063010adf876a7c0a47a4b56954128d63952b695583592d5b15715d5451485e2a256155d05380a02f74 0x384a467b6ead8af06aa29c0ee8a02d70a011d06c10a0c6020c370955bf0ed47ad3ad42f128eac517d502cf83a0b0cadc1375898294621be5456954860c7eaefc40e0a20645a0380ed5c253ffd9accf574559856800f4f32293e420526c525cd305242cf84cdc133281c526a7c05a076ae128261d051746b52b0a76033da4ac54 0xca81600031300581301dd8de8dae0a54ca2f77e9420057fad13202c8dad30757bc53682d445c6600b0aa41b0705e073975214c8bde5320b059ad01657129357bda65091314afd2840a1018785ea792915b0b98a8e3ac6519815cb5a3d68ae8c57494c39bd4031124106e37dc8e0f6285ca9d5db97400dbe0d7f841f01682d01c 0x57ba2b8bde1cc040e3a1b20469978a4e34782cd69780201b5ea4719490078b17b9a5826033abfefd2861eb9950b154144c837a6996d03ccad47f6b5a6801c102c065c2658aaaa49913b43a0a80e0718529c132fb10007061f4145a3dca57e950308142253019c92d6e0ac0e261bd5589327b1134ca1303898704b71bc42b0740 0xceae2800b2658723145e1c7c1226996b941c6c17bc1c5c9975c28e9ad340071758ca3a2748a5f8a5daf414b702efde0a2c1659862941971d0122a1005ad400f204078956886e47f2785398cebb603622f1de0a59984540f6493db015f64c04dd9fc8b83984cb57155b51f36e18afbb60a0a93005d3788a578fe452ac8d79c050 0x5e00e4e058132099ad000386f46d70509045ef33aa0010026282a002c700747740852b8a3727893648b8568bb24ae2a4c83599e156c09802e80f4004c2165bb9fc8a639cc040f9d6d902323fc3c51a3c137e9406757fcfa000f078a790245262b4ca1156d740386530c5f23e8170166b4bc0100daf5238ca1e2c5ee09d277980 0x62d1aa09263cb319e9858a8a42f50b87903c53e829001e1a10d1fe8a14775524c837a6996f0072702c09904cd68001c37a36b8284802e040098003c07a002610b23fcfa0e056d5b2078b3d023bcc68f04dfa5019e5324ba3151a86f417ad003c897a2f9078a932a350a4005868411caaa347871f34cbad01647428bec9042874 0x39c8246a4240f72bc57a6f826771d2605715e802e61becf1fb8121ee5b055808a65ad41505e8e30aa45322f720b2e5125872b2dc1581addbe1ee5090f19c9474715c22dcc09cd598150317009d24a1b212238f240203a5130883db221e7d60cbc742e0a10c260f56d2118062e0131a3ca3ab9402fdaba6b48298730ad15ce0ae))
(n (l 0x8083c97cab90cce5a45ec97958ea63ae19a5329336ad20862d46508ca2a146ac1612cb8cf358c3a528a0f0cf1a68d0a5ea408618c77163a7b96f62469a43a69cc040ee32c8424435a7e546adcf56bd51c7ab119bef227c94a838bee6aadca37a029212946556956258155a755996495090f72bc77c209bbc014ece3aea4bcc2e 0x430a67a331106a1c95d191fffc56a561d6d5a8a080928adf5b16a132964aebad1ea4e25053312386ad6b1504854a36bd8e89757b0523e2a2b6d234761a412aa27022e0aaa0b71a6432356aa53c8446ab18747215431a3c0372566a588545173cc03f6255c9546d05eab5780db175e932dd60e02eb32a9b4f5128a6afa861eaf2 0x5994a6d87c36586427148204acaa91cd2a88b82488551446a14c5078032211678380ab5bd8e80c57b09bdb48df50bc84e12aa11541432072f386a3e1b2e2d7838e02aceb3c01e38eaa52235b815c1558c3a0d1e17aa38ed5aaa0a535c662037c03f88962655a961e59b95e34534c553baa9d4489ac961f57593c2aa9268b1110 0xcdc1ccce1a81eb3829035043140155e463aa0a190262654a79088d4230e934a8a050dc151a3ee357d66a59955655048e42dc0a17a80ce0127254a30816383828b9b4e29a38ffba24d048641196b10abe4b0e14c543521c21167858c20d4c558b211463d8c1ee02a25228e3be65192c77110aefa8d443852d54c5019108b63083 0x81430bd62455a966e575965059695ab51913c8b5304e12aa6a0860880bd61f57593c2aa9268b18cc3acf3b815e4527d5c9533df8ad1ad4ad9ae020a0019e23508c2652c94d5575d5d859186809c3487517900e8e3314b2b2d2b56bcb39b5fa227361320e8621813039f839d83219889c024974019a93483b0270955730013181 0x350a6284c07803221140a53c1c051f0537c1d0c132e59cdafd1139b895c8636584c0e7e0e760c866227009595566559d412247702ad7f71abea033d2ca0117918c2555cc004c607370733386a07ace0a40d410c500557918ea828648381cbce1a8f86cb8b5dc0559d67803c71d426356aa53c8446a1d2e051a3d53840b18a2e2 0xd512187bb2a61cecae8a825926028a6925a2ccca5baccaab52d8c7615dc12c490ce2b34a2f23510e14b5531426356a03221140a453bc317d8c20d7055a966e52d16655369d5f5145c644f22d4c1384aa9a821822259529d629ce01fe2355d162650995d757616461a07515446904e1c0529c60e8e33101484c4b2ad5ab34a8a2 0x8d584865f28eb453d0d1e883594c29f585aa007c0cb801b0017306b6834619699802c0b146d732d055f02ca4f74058aa97c00aaa78e7282447dd258215ad5a10c7abc893b4f1631a50c42cf43466b1f95a6156300fc3155abf32356ff2d20a632091033b1bbdd0529e618d364aad2a129ad5a6562d5280e92ad8b27a8051cf74) (l 0x4c9ab597e15825e146c44c2a37603a5ac556226b56ec1d40e96b155a097968c002e340aa3f7e800d88cd85aa65a3eb1c102c065c262c606bae6aa19ac4ed5080afe7c0e618ad30af17042e64f400666599d5745d1960a0e167d15987dcdd01c1dff2be012036055e1628daf3e2c05002845b1ce50488fba4b07012d8350e561 0x395d56250a14c2ad92886e229017d857f939143e3703a7aa85ec2a0617bd9e14ff758503da9540b409332ccebc32818199c16d21d3d7b001380c709504273b6a2b6c9814fb0c5e47002572959e7c58ba9680b458ec2df0947e49e04d1002df0943444c93f00046823d7951b113048fc4f453dc8b3b4ea2921c5b210aff1228e4 0xaa061747457984ca282669baab172847618d1f38ac26bae0ca49219e34ead42bb81a83992ca894a85a2558b963756015c65260541c91ba2c88d472108a2d1cf51103519b541cbab984ca2ccc953f04cd3755563a616c3289c160d5852ae23ceaa28bcdaa6d3874ab54530cce6a41c8bb8258b1715ae24042ccb49ac6ab8022e9 0xaff15a8e4188a4440d42c02303abbac2b0f91d06543c237b88ed7aca8ad56220d43a8ba323ffe2e54ab6656fad96567143a9953f0c54e057895e35a694ec0d46d92e4f8c9602c8b15665011362b8c64844b38a5a162f704d247648b15b64b32b4ea760040d4770b90ba456a330100c821150a881f40a9d873569229086002b02 0x2b906a02c69d403162acca022435494740d018eda2cea0169d46a04554f04d44b172c6eaeaac62b16ac2ead122358914522e51aca9383af80158ba1307c93a2ae6ad243af862f92103ca919b310951f075b0dc4080aa2a36823ca8b8862801a8557c041c89e9e04df0943444c90023411e544c36226091fb69e2911ae235b210 0x330b33254fc2216ab88e5578e4517369c7aca30c8a73bad62a5cfce2b3b298762bfaa48a01682538a2a5e0d7cfffd7013abd0333de49ca2e8c7acd6aeeabccb522fe6705d484caed20954841501cc5031ca31a0bb04b08b08769da1a901d3eaee2bcab51a952b08dff1b0e7559bd4a3a1cb8110cc58b51ac70aeb2ce8a4914c0 0xe7532933cd70296b15ab58bd4234356fcac54b616306df30ee60ede3981dad64a14154cb21ac64b1dabaab312a275ea9094235182b30acf282740a9ccb251ee82412aa0153f130482b0ece80542448ca4744eed0607632a3f1828dc5c8b52c9ca08fcb802053532cdeb382c64b1da845d9575d6795a7d4fffcb8cda90968308d 0x960151a08a0d85b471957a65c0b5e18be6aa7d4cb21ac64b1dac24a297656a758d563158f157858b561b57e55ab5fd90b3f5f21b900accea0b7d047cc4bd61af56c972e2047555f95af5174553ebe4580460757758503c12f846f8056675989582e4a42cb953365ca0de650ea654fdc4776563257e564258bd55ff2abeb36695) (l 0xc29364160751c106afbca93210010a14c24c02cb6a753b2146f762a1527281ded9bbcab1a66d5ac5effdad001ddc007c0cb80170e079140aa5400df1ce930b15c4704807ef3ad2717ac22aaff9b4f52a800a732c947ba0904aa8054fc4c120ac3b3a01509123291d13bb4181d8ca8fc60ab5280890df215377d282412aa30555 0x68d5482ee2bb4a1d0232425b5422c539e94f3c9bcda4940a066d4154eba826d99cd4e209e0d528b0160b23eb0551cda28a0b0b7c2c12d2da4669434f8f0f2a8627ff42d5ffa0e72534ee4274d5ade81a89ca2a7e848c828cc210efac5aa1dcc1dbd1203b58a9d818d8a09ab568d40315ac54a381bc50900ac2c56416c1503f6c 0x35c0e36508dea57ad636504ae4190081d2010e828ba68a465a6f5a9d408d70062aaa7e74140e960961decaffd24b49abb2a0aa30b6ea282f2e1b49732d0b9cd5c5766b3a14121111869c7eb59b25cdab54ad54b652f0e7550e945254fca175b9422c21d90c5003527b540e8629c2058c33d12a96058131bd52e920e97220c0eb 0xea40413db48920a572c5ef522d873fab8aeedad44a09c2451734c0364b6d56715ab56ca5e1cf2a1d0a170d554229c2058c7219f8d2e8ea0508aa78a0f8d942d395b74c878b212da4ac54beadf0940a4b4f4cfaa47c29927e027a0046823d895408d889834446b14964215fcf2dc2b4c428d1c00448e4ecb6ea616f95d9577566 0xf644c9240a2ecf1680783097f418e6131c258dd6675f00ffa8c2fae1b4532918aa3564b016384a496d745678020d201b4c3d58e9643578567e50e81dfc3179ffe096d9aa68a465a6f7a9d408d702b0f4ba828adda8b414141e64734c89e9e04df094374b918a46ed62f5b210aff302826835d542239202affb359d8a2d332baa 0x3ffcda7840b1973e599f5582012bb84904b1b4558556051a03a2da0c6e8a9553504ab90055b64763e32580b1b35098e22800a290ec002b3b4aef2a25bc5141a1818110cc259aced527b6992454af58bdea55b0e805a8d76209c445179e155ff34e445acd92e725ab96af5b297873d2aa6102c61d0532088403f9448886ab0f56 0xeb803bf862f098e32aa9f35ae7427f61e1d412d94861f10563e591d512f2ad06a1d05389d68956114fff62d5f359484642142f0ab55c7ca20abe6b1f28cc7855dc24804e52daad1aa28bf0888570f0612fc2638ca5d26b50ca66dba8447230fa0c2e92fe812bb280844886d387555ff10563e591d5e5578d68350e8298e43211 0xb92835f8c104a43a0a2e431400d48fd450286c2a8a62c6caaf4185d25fd0242cda464e8a0b1775553d7655a00238217482840117904c71940d7715e4602c4d15a616ccbb290422c21da801a9a1e7427f61e1d412955e11c06a99905400d404aeca0224332549602c5dd57855d54040045e4dbaaa6350274dbaa8c1a8ee066081) (l 0x2f19814689b6a09ad940451e81916d585d6845a096245ccd926d28053957a19c54904b0ea150828555c5a387232bff4aab1148c3a9d90125d2124d6a1c2b38b47aa858c3eb1bd4a7ffb6ea69ac55f3563158d50315f35948464226b5098dcab6ca30f94415481274511981c7cac7abe4af9af00953f08b0551604082323e58f0 0xb2ace4f019093d8f409108286e77b80f261293e6b4fb00ab34cc7eb9b0162dea25246569590c0e801fb469985fe8187d260972566e58f56b55187c42c539054aaf11164a57a15e65a1968458994dc53ffcb9f85573385d4233dad00ad9015506d84a8ab183c78aafb86134004e031dd64dcad38b4ea8a43b0556d6709a078b14 0xd4ea04c72553c1748cc406f8f40c8b7ac32adc2994bf182681612c1b7c26392b372c7ab20ad6aaf9d85a86298c3f498208ec356a4b1331fab92b372c7ab20ab74b5aa8c3f0fa8246e70c3cea002f392a130ba549adea2524f0506ecb5a564333a002f02c1291573232acb5a564333a074099340ab78ab58240a0a1053f130482 0x858ebb82163542cfc7ab341bc157b134989cd2be425fc20b3b295774e2ac17252165c0a35aef2ac10b5ea2e8aa7a3aaab4f561e8d3139a0140f3e0f36283765a66d0797097e431400d4ce801fff49055f652abdaac44524d6375bcb355eb75041392be3269d5ab59bd6405a4d32cdc5d4c3ea091b9c30f1e81916f58655b8587 0xa1d053840b18a2f032b84a1e3ce4acc49b97c5430fa3aaab4f561e8d3103c583cf9c259e14a17ce8282f2cd579054d057d94abfb765a4d0b9a57a3f56411acfe41a95a3c3cda334f0b6ad96b4ac8628037143a0a6557c10a1320f560f4e895ca7530ad0807e513e742678a4815283e00cc2bfc7ab27a8b7c5a4010f2e12fc445 0x89e2eb457d94f41ac03d5ed5008882b0612ff86392a009c063cdcadd2c7ab4ea8a409907ab07a744ae53a98568420f006615fe4f516f8b4802e12806de2cf0b199b8a50bb72a0523d50d15c15148510019857f1690146395bc58dd75250b9b8ab47f8c85060720a8462229a0afaabeca492b10aa50d3dd809a041b5226ba0d0c 0x2558a5950300cc00400b1aaf9958f0043912a3561466d3e85958b045f881a9610b43f4a052be6bf2fe5c30c3ab54950300cc0042ab10ea5550c0853cd104a1a114f36260958657a55c34dd0074d7c011c230a110022d6a113308de85aed4075d38be28ec2cd85584809cca1b12acc18f5a2558f5bb150a2b0e03bd633a8cfad8 0x632503561154c001f9d457a15cc79d66005fe2ed428b6622b360076fd90b284db04e327897e0f6a66093481565576158b58b94023416e52cd7a316a565c117090b7f59914ab0ea31b04b55ac62ad818f5031401b92e41ebcad69d2d50b6abec8554683545a91fea3451d859b1cb182816a0910eeb5c014ac986d7097620d8856) (l 0xf5249c888b4f516a96277089963058614494569c302c001c0080c391ab13d4b121477000768c14a61fc8614aa15a30c0b000701255621d56aff28e59151a3d52c6354ac56a31b08b612c0aa112d95845530007e7555e85731e75983f646ca3e2c46a5da9b11f285d449466121563162f59b111a8928acfa3651583b1b8fab1 0xe2bb1aac42bb848d6c6514ac06c015194571d3e6a972580b4aaa940c000369d6608296941ecc062365bab8bdd52466af92b07019641157615e854c2ae4f3a26bcc0c32185b317ec5f89e21fd5dc5f8c84d955acc6c021d5ab002d5ea0faaa101ce0da364d52d449c34a6618f52cca2011054be20207428555ec4c621d8410860 0x180c4f51c8ee1ab001da1414c2a8b11955030a91b80c634795af2d283cdc54b1a2882a1c58610c003821ac9406414b572dcc79d3d0b303b4bfb21a52b56205612d863207d81eed662006e4b907b7476aaf78a7e3a9d4a2786553c4ef2c38ab01b0364a6602a35cacaab22b44a805bc560e663e6ad82c06dc2dd51a3ca317a8c6 0x4c1e75fb09ac825af130c640fb03ddacc400dc9720f6e8f155ef5989e277d632e1a587552d5c1b608cd6b253300fa24da365969c50546143cadd9925a294021a3854a8adb80f18ad992e4c6ab8e9f550a8b001301d5038537044f6e31c77901800119659d1eaa923557d15bd5a391aaeb57dbcac19c84f5384962770ac944942 0x3f31cc55fd3458facb931af04e301c2c45035708e21330a67bb14a83072d8b565560554a55dc2fc87252e2008e63d0e29ca42610fbeca0aa9e43d79c354e96a85d95f604230d02ccff4151663ec8715c351676093cbf03cd94c10515486169c717db2561901b7018d8f56296945a3d661591161e59f15f7538828aedabd0aae5 0x89199466a300212c259ea01f8e40608442c0e424aa103e9a34a559458dd4b30881c052f9a9f04f9c118856515a39501efcaffcf6a83ec1e728ab7ecca33561000ff2ace427a9c24b13b845ab1bac3ea24a1816000e0e406086310885118ed04197c64ac5aad1f062c0ab582918e6944bec956409201318adfacf56720096b350 0x20701f4c62b28a1f6cb3990fd75aa8860320d5ac55602b0adc0de31c77901800119659ad6b1aab28ad195c301c04b860b6cc776fd468f2877e97fe3f3c7d46e822932a66a011054be20205720455614e84c70f827c6c55e55715c38310a81b28acaa8e5b16ad1b5485069cf2998565148452a0601980085910b08b1a8adfc36a 0x207cf6a42c6d09f00e023f4400a8d9ab8eae32ccc80db87d08c9167c632ac02932c8aa21cc4a031bf55d57720d024d6540042c8458c6c4ab60b7b284aa9f1e5562d422fe816615587d4024faa66a6c9468f86d5122eabb9068126b2a00216422c636254b415c74f4b7b284aa21918e350c058400fe635b1565a57e16955a5947) (l 0x54b28a0850695785380013d51a64d59c540c3ebb93c40c6c18f5c07430ae2846614cc032a9966d5925e0f0e5b453b694366d4e02eeaedaa8d47ab482abfe574d4d28528ae79aa5423621013431220c2a91e4179f23650791207e563c576d38ae27ec7278e55623674318d52b9664952622417550c674ccab2ab4a2848e20c52b 0xeaf5a8e5ab6e337884715c3284ee9755491eac5ef67aa7c94250c065e2154485a0aeb832fdc07c20845963953e01c049206a844a0d36a4d596526562f7669462ccc6058043eb6c81d2255799605a7c020595f12bca6f37031cb692038117ad5c570c88593b3d44250c065ea452b821c24b05aa7c942118efe2b063d7018a41b5 0x78570f05ad14ce703115f327c7991d08d2123e0420955f1376aaf29bcdc16921086cfb1ca96240d71566959b568c0e005305297e5c8b1c167c9c833a08f6cd2c4aaf3aae2b25ad06ad821b52bde2bd6147ea54579c1c6c578cf8a95df00fed6a805d85cc0aed8f057f5625503d432aeda21117888fda35e07ecd0f58c22dc2b6 0x517512de04ad5e6f8a5ccafba720e091c700260a944ea0f2180010f163558fd593558e8624cae5423bf9615504b2768aa7c8731ead4ca0eaae52b4e72240f8a715546a415a18931620e2a0a80a387540420773e007013b715a132a16a66959b50dd506a316422be8662d25b414023640e8317b7002572d00a08255436ed55e53 0xba858b2b8a8295632a013902a457fc33a33041a39e76a0fd4afda385a8956342f6967a22e212bc5861593b516405aa5422e2be1084548c704832f132f8867d438346adbe02a2160c7ae86225f01a7c8a2102b45d255fd4160d00a5328ad141160e3d391ac56c15ef556dd0ad967f01d40a015caffa2611ee29587d69f507d592 0x780d6a15c595c5476a20d9e567d5a05950300cc0043080323653cb00a6aed0529835cf93902a41f0c33a330cfad3cb8b2da29c543822ddc295632a00516eb54cc20f8e473ced41528a967951c2d44a89a22f202d52a212bc508cd364ed45038118bdc22070c200c8d94f2c029abb414a60d73e4e40a907c30ce8cc33eb4f2da2 0x4f9406596cb00a343724a818d9452d0ddad0aa4f2e02a182d10a0118051a1b92540040e0c6ca2b76b80ab7cac62b4c3bb83e99b407cf00fedf2e168374196cdfa8a3e0b1bb5121328ad1a7cb4901c00c54bf4288510e2051a3f22c70453000f89ef0f96079454acb293ca9329b58bdc02b95ff44d938056d4558c4250c6f5419 0x50babd5ca50c0915e230aa254b058b4027092c32b6eaa8408d5d3162c3ea317cc02250a807220187f642cfca2a030a3dc08b50aa66c150190cad7aa6938a052221844861666118e99f004dd7a5ff8fcc934fd468f0389ea391dc162384849421a4422430b1cac86a718ad4cc45ee581c0fa02b44bcb019f34336863806d551eb) (l 0x247214ac44af82325b003014841428260321852c26aa066a29369f3db4370420bdc4ffab085ef823c8e1bcb49026065037654fe8645eee3a99c008855742f7805713ff4315ff70d62d500b108601d25a89696550961068f08b94ab5427584c4ca012305a395c35300132c04221e2f5924c7c84ab0e296804960f065fb7002962 0xe72c46a5432dd1577d5b82269f28180892928c6392aa55c576ceb258bdd522075bad66a29b8167c52cce636589944aafa1f01b904aaac968daa807f211c40eb1ca858b132c6aab526a8d728440ad4940e4ad34267c843ebbbaf8043eb1a28114f34afac52960581955e56c9403a6b7c08e05ad336cc61f4e96dc59e15bf4d028 0x650fce54fddd57094cc0cb1051fc8d5637504e0854f9462dd75969758086232db82e1f007d7161b1617114bbaf374fa19858d9360af1c5c8220cdf122865bf443a691442b124c50cb04c2a5aa56f85285c714a22806365683f183ef83edaf6500be00b604e27514a0a960a56c167b5047606a08c7252e284ed34267d52a10f81 0x52df0a50bb48a07160558d4b11bf644caeea8ec2c3e72b0cb6e11ba8269f28c5baea11887b718e0b858d516360bc1bf8a08ee3756a8eeab60a06102cf4445a7fd71a56f555a5912025458c01674e1825bf90f83802c6a491b0558089b06337b7018d5bf4f9412111d8e5609da6a152942f54ad64b7c2b8ae78a8a15503913022 0xb3d2ba4a38a0c843e69a66218a9b2fdf8008296941ecd29a9b1eb3a6a978c3a4b0f29e95138d927ea1195d65e51c95d5b6717b942f5a2d54b59ab8ae01ae16e159f5468fbe546261a085cb05aac00314180673aea6f26431c171632a0a808360b1ba92489d4029f2c6eb142a0aab20108294121108c782978401aa5c410f8261 0xa84c21f83564d5bdd413b516aa5acd45228b9a69988650baa4aa9ac86a8a877b2bfe3187ef07eb3f9edc2b61fc8e15aa3bcad8aac058565a597955ff1f1162e1c6f860269fabb0a118873e2d8cb63aa059e888b5002e36adf2ab4b22406a8b16555915aa5e30e92c3c980550ac174fab6ea0cedc304b74d7f21f0238e00c1a7e 0x7b70ad8b020b59906f0e4084a28505aac2b301604ccaa07f03c4c622f78354d3ad16c75aa96b35289da556996a81a71420f11f8391f83563c0b101de50fce54fc4151b2c70a06bc3970c20383006360d5bf825438df0c04d3f576142396d4439f16c6523806ab4d099ea1ad35d3ea58acc17702cdaae92824429faa8aa589c38 0xc954cad70a32f809fc71a6577038a0cafcad443929f146600c8b56385b003020367280c8994631c921db2c5e0e0d1ab6f5a2a1bbae1512f04ebd5b7561f5b2941238fc4372ba3bcaefaaa6a1fbd5b0fe163eda388025357477d6834f8019ce315c2a9ef02fe03f87e2221149a878bde2046cb1c2d2cb2e2cf6aa8aaa4a1facfe) (l 0x576aadd0cd28043fda0a56c54c440a32b507818bc4f23018012608464ee55035350a842844315accbca3a5335605d443b91800ff6498090c16a20025dd2ecb301c8ff0fc2ffcfcc1204bf35ca5d6d02e6683283ea010bd4b1ba344830b19a681ccb3504e93f42c6c3fb850f84001ad0173eadf6a011c1fcc672b3927eacd4732 0x36cd5ab5045ed38a2a9cc050a1a4ca8e2b416471643046a113300ee85187ca17035016b0b2b6ea67bca4a85a848a1a29ffe29b8d9c8d535be38a75d62358cf90336a58fd6a2b4d099e852886d391658ec38210067f55a35cf939023d8248c95cf58f141e40f250ca27180112865261800c96c31da87ff72c8354860f86cb161a 0xcea863f0670c49805197283c8e94d454b1ec3640e8012c2007ea92845ab5529130a091b358a03d0142d5f2aa8863e4bba0011c85d97fccc0feab4ab2aa930b1e2a94bfc0b0fcc12400b2b2c6e8f61667e7a7eb2c2d9ea9e2a4cba715250080f250d26032f1f2964b580180318a5ab7e5722358a94aac43b456e85bb941e1f2a6 0x32e99bbca28fa4c0b3c23dc68b1f29f8745462538a095c593c37ec9070c8460d5b40c98f94c4431718a83c0f17ac89e5112d92a931d45289c50286d5ab58a09bb550fd9d5e6030008464caa5d0b96ad70065c43529130a1bcc091b352ce280f405110fcacb2c2ad5e0f13f5770d9ab460a1635ac9920434063a4ca3e03341ffc 0x620130c8b338a3d8a02cc641bc0378e316a9fab112816b19ba0b66a9e6efaa04d27930180126084508c9a16b5d2a85d7ea1a2832f73ad06b5ca8789ab518b1814e2b640089e287d3001b07cf00fe66a2cbe2cb674966450ba7054b2b911f73d416332aca200e607162e3cc44056090b298403857f75502cb4ea2006f41aad92a 0xb5e22ce68f57fa4ff2984049252854a3f56d14401822300733cda656b16d15951562a9f9804982111364e2d5c59423ba56f3584e265cb950c5bc86aa0cb84aab43a3c008c55453f91f282330868d44dbacb0a9c1f0284aa2a844248050da704c3150517fad704994f35a9c0314a9e6d90d2790d1403f2cdeaa0eea335149b2cd 0x622de421f40d334b260932d0e82b66b4d2e189303e01e080b6c42d019a29761979380dfe6a972e5499801ac5e0d54f6b546062ca1d00218072886286ab7900fcb3b835f00e66694c44056e82b66a8cbb0ca3f5c0be5840200dec6107298887c03c1016d88432d55a564e24c5c00aa7f075aa0481f2c1520883c8605a2aadfd68 0x41c4dd4b09e06ba53ce5351255809b1c1c94b2fa932b2b28a54058f947eb60060358b68aa18aa9ada8ae238246d140624ea93a9e688bc5abd4a925340b6569224945a1cc81240a1f18a2d068394025ace567ab35004b4485afcb3f915fa0d5d544e39a430a2cf6e45358ad9ab68aee07149f2b510e4802398f509a18b132dc8b))
(n (l 0x7ff8040253ead0adaa801787a02c0d9328a415ce8ae275169f52d2610b7596185ae16b65961733439442180101e498092ad54e821a84065e1a5100ea8812a0c6e2d1e40544a72699d0b458505e59aae80281450b8cb4f2b5beebaba6b0baa2502872d64b56ae66b1884300f12880f24c8f5402ea65b08a10ff700fc3751a3c12 0x7d666510d60568d6b666e9704b01431e8dd2cb6a0a6c722a81c46ed69e59894764050da7b8d0242eb0b28eca1452d3e1091c85a95e752d365c52aea7f0b4baa83180f1667812d98b61d70b592da0aaa7b80a8e1383e00286d3e04a50b826ef29c5f0c30c16d98eea2aa90a9fa9a65138653f510c0d50d281cb0cab74a67bcaaa 0xc9642229bcd67ac3225fddca118c1402618e42345609ba14625c7d92a21b2543373286622508824029e07156a20189ea9682d4ea716505945510daf5e0331850e8011263941e96aa68564b57495c6530093042630a89b2709d70a092ad5ad96585ccd0e52d460d7c23a156e65065c37500fec653f98315757f9641552153f5a 0x72ba0a01dc7ffa4c8fe45abc5aad098443e81efcafff9c8b4494ad1a9c0dc8013ce1b7ab61280400a21ed1aee4380480b4004f112a285b41065edfabe4d37416c2500801088b47ee0c216114239406d44e500fdc7500c22222867e22130b78ab32f3dc15164eb2f150984301530c2669b9eb60a834b602ae6e3280626afa4435 0x6da81b51395c158bdc3ef840fb2b4016c06037534dd05b9143f18031ac2506d44e5159c4118b5b840f858d805f0d083eda02f11500ee0dd4d37416c2506d44e5b914035803b840db6d4197612836a272850e027826ad200be102e00f60086241005b081716b3081337ca157d1c8d572e015bd910fa37ea4f2fc6018d612836a2 0x112400020bc4914a444b5449a080438041803d802184550106090204c157d67c7410a10560b8209c0990157a26400de48295324ab8bdcf2490b2140e78d1f7894b658d572d8e249f4372909213249040450c844428912956e0ac7a55e4b1d5021900d67419e803f8e2012deca1104804b618fa120ba745afc5aed1ca9b1081b 0x32272964085588c423d9b057a55e41c80ebdb3eb4530b6b81d57c0d803a86656b27011a682416d3008f07f70a1f09659059e344dca151008b5f0361e31404998c3e9c21c37657dc39d5d123494e4a5aa5891aada6b38a806305828992f216cf0ac3451e4921322cdcad9e2eae501226280ca3150883374c15f62a21194d878c5 0xd586d401f9b2e4a985674018ac10c560cbd280b5f1835ab5d19e86d46c140401107e04af408a674f2c26e50505249040a558d68891f7ad090e44f520925eb4f5211d441da4000870e6a740e88d80097470a67a00fe14cc8a68a7ad3d4841d8475900025d1c2807f0a441ba1a501261cd4e8fbd572b542d848b671c90465fa715) (l 0xfe45b6ca22985362420cab54474adf24a53e58caa423b6e3b0d24c1715c05411ddefa0b82a233d0da8d878c50126661187d325e42d572a8561a29c616679248207362cecb3ca9a4e2b57c66f62bbeb1eadb6a413451e4921362c70b05132146d25c7d4e26d3da0832f089e0d3e71572909213248e5c2d915140e5a6108a5a7e3 0x5ef1b54058e68c256d20156014e8f967b56da7250da8d80e880538ce56d21d13d480519eb42df89ab20212e3e54c82ce6820126880c8004fad953eaa5ef67a4fd5b2a7d5035d5ef16b6536d120738257a470a114f14d4b6c2a4ded5a1809b057b023d92c10c3e42066f25ccc4219c84945105127b179487d42e4e82a17c0047b 0xada501602ad6c2d0f2357b5480ad978820a2b29a28b75865f9c140f53ce60b8d45b9d1f2adc2dc67f3deac22313213d29b752ed16df006244e80636212c211cf90d3453ecd056baa8eea406ed7251c815000a882ed7c4ad740ea1b51b005bc8a0caa7d557bee6440b4221995e4107e015381f3da0156ba96da880027d6ca9f55 0xdb55cac5126d3a23b3abedc57917a5c5c24a391aaee078c5ea4028cf5a3390e68d05d800209145640425c84b67a4fd00930e68d05d8004fa20320165ed9540abda95ef4f10cca93908536c937917a465cf0b53ad7cb50a966e95caa5c2e07809b482a1114861e192c9a6137290140be4585049522a827b56da04545ad96ef184 0xc4278a8288e7d7f5aa000db6842e1715cbb5f120750da8d816f7465dcca1102de45065540aabdf1228cc8a1dc842de615178ca010d6823f8cf46c02459a1f5011047299a2461f0155eca89ecb39e15f0578d6415a856df5b81424007b0087724d05d80215e3a1056010644b6170c9479b2b00030aaa92643c9242705105eb596 0x2228837686f964ae5e28e3bdaa435a8d6c0500c2698aa4430f478252825ca445420a28b4ae4ad1134a826b01cc12c591490956e755b59ef565178d6415389909e942b1bb5540ed6214c019d3a0425bec212c211c4d6f90d357994fb341484b402806e65089c2e2bff5d460cace41be525144502bca5ae82ff9097a04452c3345 0x995afc42b8ce59a21676c805979057335581cb59ed7015a4d3f45c7c68affd4dea9957bc7345c6c13a9c567b5ccd6688387a20320165ef86e720a80af5b8a6f52e2e6e7cb899b47345392ab453616c2d0c16fa116da4029c028d6b27ad3d48ce40ab8b5b1cd7908b878b85af8170702de5c0c5bfcdbac25b6cb38a898832025d 0x5372884f229b2e562e4eab903a8fcf3d0c905be4459ed4baeea00b34070624a056bca1144e13c59e8345e2659e95f257956435b8966a1ea9ca52514404e90ad50752a0856405c8c9224a085b406c97c965e64a9196ec3c0b06162cd24f22c0eb3e08a0001ced85b756924affbc59e833d244da7281a226a5c9553159e174e426) (l 0x8867034800511ab96ae23895b10c6061e34d1cca8ed648aecd8502ab996def22c86ad16377c88a98abe4ba7213471de55015175ce2b750b9bbca7f58853547252030116ba8217c5d738acf6a5d7750059a039285127b17941bbe0c5f03495c73e10ae4a1733008b41810bebe0692094e6d967152e5e8312502b5e51e451bbffd 0x9a6824fadc44c27014ba59e32e8e8957ff41e4c023ca9419c27fb591b02dbd62c2ff9b10e1cb5b710c6b9c6bc9e45343f2554c564357c974e4269948bc46efa114ba18d3449a10ae2e7e00117aa5cece5a34936cb38ab94a26210ce069000a23572d77851281e502ab9e0ab3dab89ee5a12b6a202b4c1f940756f010d60793da 0x7eabd0a8b6c34f175652e19d104ae5e95ff88a7e8ce439a1d11b0b4543f9834f1677812d2754ac445b584c041554ccdea453c618c8361a88494a1136677930978402bce02bc6193ca7fcf6a94272d4bd5711dcb4a22a30ad5748957fc52114045d4dce2be0c8a2e9e015e78e1c4f6a94272d4bd5711c431bfac16f81d6c2432f 0x956b16293d6611510b1742ac51414bc9791e7557fca605a34262f7689b4f25aa85955bd2a4520c50c84e8b3921620320835433f8276590d4c239925ed521369ef237cb6c20136b116e35a4f43ab5430fb7d6d45848e33daab6d2885ca305d27ffc262faae672f10654bab8035ab44208c09bd2b317499caba0e88d802679dc4b 0x4a91478b10de149e8d113eaa6cbaa1be434285522af6c5106420ad6a82ed605167c821ac5d9dfe2151248031dfaca67642cdb157a96485b996845e310520d53211b0490120235f11c8085b1763320b2b8354a871879d60a41aa2d6c829545d7d56ac05857b023d32f1d1115eb890854e532855c620d579d4744a20c845d6d656 0x5aac9183c13ca95ca305c671694419a38004214172ba5f03e9177b17770056c5dfae9d5fea8f0bb982ff9114d245aa0cb10de8bdccf422ec13e304138920004c8a93c9242e5504f2a5728c974b0622897bd2af529e7722dd4ae521e93510af8a1ea9e5583143a928a202b45dbcc8287506af14e3013a491062c840c7325496af 0x3802ca44cf1954b4595bf8b65280c195453b496fe298088432893d0aadfa0bd485d12a1114e086c3217ed564320100d403a12b8413ea2a08042b4921e5583140a688899192a4a3c59501b8e42ec7e00ad41aa09acc235222b462f7e99411ef3aa88321248ca17e02efefd51a6a680247448bec7308c18a0a0cd6fe5e95ffb395 0x272d96b452852ac64516d9841f1c212860049bd772178304283139327a00170c345a1355420a5d865e7927d508971a8641329369ef02568225e617a0214c35b19684993ead0eb6820cbc0219948262f760fca14c9d0170033eabe0b452e06b196a720e4110a394818f42ab8cf01a9d5445d7337ed3772844c8778cbab01143c5) (l 0xa9e2b07e527c58c54a068890b53851a78b49257fc0c77c156bf83900c9396cb59f168416830d3c5a31b0cbcf42aea79806e39878b71aa78b49257fc4219c65435f369e8454782aab90510210c1bdc5127b14fab43ae06aa7008462a6394942993a29500b95da0a9004dc81a0c14ad8e80168109472a9c715dc6465c1c8063e0b 0x220c662f8adc402293930e09ca40220bff482a40136406976c6eb280737c88b408478c7a4dcfd1eaa7020b82b4512830f62016680e4a1449ec5e511879f168652f0ea2d40848ced8e53d298aa3152807a3444ea 0 0 0 0 0 0) z z z z)
z)
open T8 in private def allData : T8 := n ad0 z z z z z z z
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c0_ok : checkRange allData 64 0 (BR.at allData 0 0) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c1_ok : checkRange allData 64 64 (BR.at allData 11 717) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c2_ok : checkRange allData 64 128 (BR.at allData 12 578) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c3_ok : checkRange allData 64 192 (BR.at allData 13 544) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c4_ok : checkRange allData 64 256 (BR.at allData 14 517) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c5_ok : checkRange allData 64 320 (BR.at allData 15 472) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c6_ok : checkRange allData 51 384 (BR.at allData 16 435) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c7_ok : checkRange allData 20 435 (BR.at allData 29 764) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c8_ok : checkRange allData 21 455 (BR.at allData 44 116) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c9_ok : checkRange allData 21 476 (BR.at allData 58 214) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c10_ok : checkRange allData 22 497 (BR.at allData 72 466) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c11_ok : checkRange allData 14 519 (BR.at allData 86 419) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c12_ok : checkRange allData 10 533 (BR.at allData 97 565) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c13_ok : checkRange allData 18 543 (BR.at allData 110 694) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c14_ok : checkRange allData 21 561 (BR.at allData 123 178) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c15_ok : checkRange allData 20 582 (BR.at allData 137 463) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c16_ok : checkRange allData 28 602 (BR.at allData 151 905) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c17_ok : checkRange allData 12 630 (BR.at allData 164 835) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c18_ok : checkRange allData 14 642 (BR.at allData 177 959) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c19_ok : checkRange allData 27 656 (BR.at allData 192 542) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c20_ok : checkRange allData 21 683 (BR.at allData 206 886) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c21_ok : checkRange allData 15 704 (BR.at allData 221 315) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c22_ok : checkRange allData 16 719 (BR.at allData 236 9) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c23_ok : checkRange allData 12 735 (BR.at allData 249 890) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c24_ok : checkRange allData 12 747 (BR.at allData 264 425) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c25_ok : checkRange allData 17 759 (BR.at allData 277 179) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c26_ok : checkRange allData 17 776 (BR.at allData 291 878) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c27_ok : checkRange allData 8 793 (BR.at allData 306 448) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c28_ok : checkRange allData 16 801 (BR.at allData 320 905) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c29_ok : checkRange allData 15 817 (BR.at allData 333 765) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c30_ok : checkRange allData 16 832 (BR.at allData 345 266) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c31_ok : checkRange allData 24 848 (BR.at allData 356 566) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c32_ok : checkRange allData 10 872 (BR.at allData 369 686) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c33_ok : checkRange allData 35 882 (BR.at allData 383 1007) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c34_ok : checkRange allData 13 917 (BR.at allData 397 733) = true := by decide +kernel

private theorem core_false {g : Table} (hp : Packet g) (hm : NoMono5 g)
    (hm6 : NoMono6 g) (hj44 : NoJoined44 g) (hj53 : NoJoined53 g)
    (ha : Anchors g) : False := by
  have step := fun k ci wi bit h ok => checkRange_sound hp hm hm6 hj44 hj53 ha allData k ci (BR.at allData wi bit) h ok
  have h : ∀ j < 0, Holds (val g) (unpackClause (multiLits.get 9 j)) := fun _ hj => by omega
  have h := step 64 0 0 0 h c0_ok
  have h := step 64 64 11 717 h c1_ok
  have h := step 64 128 12 578 h c2_ok
  have h := step 64 192 13 544 h c3_ok
  have h := step 64 256 14 517 h c4_ok
  have h := step 64 320 15 472 h c5_ok
  have h := step 51 384 16 435 h c6_ok
  have h := step 20 435 29 764 h c7_ok
  have h := step 21 455 44 116 h c8_ok
  have h := step 21 476 58 214 h c9_ok
  have h := step 22 497 72 466 h c10_ok
  have h := step 14 519 86 419 h c11_ok
  have h := step 10 533 97 565 h c12_ok
  have h := step 18 543 110 694 h c13_ok
  have h := step 21 561 123 178 h c14_ok
  have h := step 20 582 137 463 h c15_ok
  have h := step 28 602 151 905 h c16_ok
  have h := step 12 630 164 835 h c17_ok
  have h := step 14 642 177 959 h c18_ok
  have h := step 27 656 192 542 h c19_ok
  have h := step 21 683 206 886 h c20_ok
  have h := step 15 704 221 315 h c21_ok
  have h := step 16 719 236 9 h c22_ok
  have h := step 12 735 249 890 h c23_ok
  have h := step 12 747 264 425 h c24_ok
  have h := step 17 759 277 179 h c25_ok
  have h := step 17 776 291 878 h c26_ok
  have h := step 8 793 306 448 h c27_ok
  have h := step 16 801 320 905 h c28_ok
  have h := step 15 817 333 765 h c29_ok
  have h := step 16 832 345 266 h c30_ok
  have h := step 24 848 356 566 h c31_ok
  have h := step 10 872 369 686 h c32_ok
  have h := step 35 882 383 1007 h c33_ok
  have h := step 13 917 397 733 h c34_ok
  have hlast := h 929 (by omega)
  have hzero : multiLits.get 9 929 = 0 := by decide +kernel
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

end OMA.E107H1R1H3R1H1R1H4

open OMA.E107H1R1H3R1H1R1H4 in
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H1_R1_H3_R1_H1_R1.H4 := by
  classical
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H1_R1_H3_R1_H1_R1.H4]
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

