import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R2_H3_R1
import Mathlib.Data.Finset.Card
import Mathlib.Order.Fin.Basic

/-!
Bitset-based SubRup and mono5 proof certificate for Erdős Problem 107
step h3h2r2h3_r1h1.
-/

namespace OMA.E107H3H2R2H3R1H1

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
  g 6 7 8 = true ∧ g 7 8 9 = false ∧ g 6 7 9 = true ∧ g 6 8 9 = true ∧ g 3 4 5 = true ∧ g 3 5 6 = true ∧ g 8 10 11 = false ∧ g 7 8 10 = false ∧ g 8 9 10 = false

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
(n (l 0x1e337be7fbade115f7bd182736414508d064512821c4911847369faeb340124ef861c8d2074125861c8d99fabde67aaf3518472592dd6691645234611c8c4569ab571eda617423592dd5aa054123861c8d53a57694611c9a5b769a4a11cd53a4769929d5a5284736 0x5f7bc147def116f3795c8b69571e9a401234b0051fbd182734571ee264c756b115f37847bdef821c49a3b469a971da6a4b75694a95da401247b4a91ce417bdef115ef7a074123575eda41247ef821c4951847354e921a53a5869414904d084712971da6d182735 0x115ef3804bdef0051ef52948360491f7812347b012f37801bcde4ed1da60712340048d3847cdef575edb047bcde00491f8457befabef37801bdef57629a64c756a0051efa2a7369051ef78147cde4ed1e6807bcde00492f845bdef0048d3d2845366befb355d7a6c 0x4a95ce64c758b85d08d81247be93aeb355c7a8981c84d0047bde8ad0d5e0b1247048d3bd2a453905ef37a2b745a01ef7bc14bdef57629b00147bc4a920e67febcd531ed5a7fbcde048d1fd3b476a00492ac012347115eb795d7a690049fbe087123932d5a41247bd 0x49f3a4d756b049ef7801257b092f37a7fdbce091f7bd5d7c699fee77a7fb8de00491fc0127be93adeb64e758b86dc9624e78bd0d2f7bc14bcde0491efc7bcdef82dc5212a47690052f7a5d769c9fae3350824134211c4c017bde4a514d8127def932d6295c8a69 0x420508d5cab690049f78012bde9f2e26a4d759a0051efc2457ef935d66d294835461149a0b71245722da92a46394ed5e692a5839091ef7834bcde12f37bc2457bf932d5ea4c759a049f3793a4768576adb22a7459975da6e2b745800492fc24bdef01f37be087145 0x115ef812347e08da6ac458bde004afbd2a3769011f7bc12347d02f37bc017bcd936d62a1b7458861c91518253693f9ef64e7bcd048d2fa2b739a4ed626801347b531ed655d7a890491f340347ef4a8e1a67fe8ad0515efa1b72348adcd600134bf0491f7d081724 0x93eeb7a4db56c939e2b64d75ab86d095c457cef4f5a2713c586b0049ef4047cde821c4d65d76ac4f11e6c01247c4a961a40124ce421144928573609ef37a4f7bde048da6802bdef935e2f0147bef9ff2f7a4d758c005f3793c4b69971daad5d8b6c4ed5da8047bce) (l 0x86dc9218fdebc00492f508123500515ed3b489a931d6ae7fe8bd4a921a60871340d1ef7a08724500af37a4db57a009f7be7eb9cd0915ef11945234a9a0e64c759b8a9d1a5182436939e3342459ab5762da55d8c69048d2ae7fe8ab92dd5a109451200915ee0b4123 0x936deb24e758d0491ef0247bef5322d593c589a0051f7c012bce82dd1613b586a63efb358fcebd0049f7e1b73585b62e711a2869975da68458cde115f37d2c89365fefa241257be8f915f52b4739011ef362b7369004af360b21340052fbc457bcd82c48d1081723 0x115ef7c2bcdef051ef36bfecde15ef7bdafbdce09ef7bc1bcdef048d1f01257ef4ed21a847bcdf5322d64347cde5b6ae704569ac004d3bc1247ce8b11a2c147bce46090d50847160051f781235ab86c8d1e7db89a4a11d5a287456004937d06241346114d95d7b89 0x979e2b42457bd57a2e74127bcd04af7bc0134df005efbd0914234a51cd506142392dda69194826975e2b119253663f3ab64d756c4f1a26e5d76ab4ad1cea5e76ab4211c8e4e758c932d62478abce93f9f364febcd9ffa334247bce42048d00134ab8adcd667fe89b 0x4ad1e6a4c7569116337d5d8c6b8f91f340247ef8adcda94c7b898f916322c739a049ef38247cde8b1d16d2c4b688ad0e692b476a1162af8789abe0515f78247ade1e26af05789ab009ef7a0b7128011efbd3c4b89935d62c0147cd0492fbe2a436967eaf385bcdef 0x82dc92007bcdf4a958e55d7a8c8a9d5a44569cd8b1d1695dbc6a0048d5e3e47bc0d1ef394c895693ad6b50827344ad5e6a5b789a8f91ef40127bc81d04d58fcdbe9ff6f798ebdac576ada5184523865c8d51948254205d155d8b6a93df3781457bc11ef3bd5c9b6a 0x49efe2cb47a82d04963e4bcd0115efc034bef410484d2a356982d451d3d4b8a4f569b27ebbcd11eb7bc124bde86dd2695c8b9a42050d62b749a535ed591a38294a51cd9194526931daad3b689a051eb791948235766db12a4736419148e3e458d4ed1da0456ade 0x495ef18fdeac4ed1d624fe57e5b6b26c247cdf57669b13c479a0115fbe074126939d5ad4c8a5911eb3793c589b1e2af7a065123636f2695d7c89115aaf93c4b68939e2f15d7b8c051eafa0874564f12a267db89c86dc8d67fe8bc9ffa2b27fe89a8b1d161092413) (l 0x4ed21a53b57694211c942457be115a2ac2789ab09f37bd0947124209d151827458b2d1680457bc419144e4fbcde976de321b423586d0d5c1234bd93ad5f64db57c935d5aa2cb45786dca682457cd831d1613d479a93de37a4e75ad048d5ed9facde57631a9afbcde 0x515fbc1457bd576b1ae5e76cd4a560d84569ad939d5b13d689b420d0493c4b6a8a9cd652b5869536315a4eb7ac4ad5da92b47690915f393c47ab9f722ae3e457c9ffa2713c4a69091eafa7eb8ab115eaf8578abe8b5d16c078abe9fb62ac2457de115e6ad8fbeac 0x5ba2eb53d7a6c57625b20b41574615c8c05bdef4f52e264db58982dc5164f78bd0495ef4458bcd935daf16ebd9a8b6d2281458bd5beaf7a4db569935e2b25e7bcd86c915c12bcde8b6d2240147cf4b628e62c749a4ad20e61c7258871d160458ade4211c552c586a 0x4acde696d8c9a1162f3a2b469a0495f38789bce11626ac0247be8f915ec278abe0091f793a45690052b780134be821c8d24d76ac9fae2b51956231162b380124de4ad5da41789ab5b22e680127cd4a920d80124bc8fd2f792c4a890048eae0b41274a8d1a64f78be 0x5766da845cdef05f37bd8fbcde115ef3c12457b4ad61a98ebcad5baaf351a4523465188d4c8a56051f37d2c689b46d1ca53c476a67ebb35084735115aaf04569bc46d1ce51a56399b9e7356d7b9c4b158e4456cde4b1ed141257de4b228e53d479b0115f78017bce 0x4f169a64fb7de63ef73a5db7ac46520d55d7b9c00516ae4db5ac0492f356d8a9c005ef7c1457bf531e9656ead9b0515a6927453642090d61b745a975e2701459ab5362d58347def0495f353d586b4b624d95e7b6d049efbe1cb47a011f3bc1234bf048d2f15d8c9a 0x115f381234ce0051f3a4e78ab8f922ac178abe4b129a42569ab8b6d16a1b72390922f7a0872354ed5a680789ab1e26af4789acd0048d3401247d8add1640247bc82c851e1b23578b2d22a4fd7de4b5e9b0047ade82c44d20b413711e33793c4b8a57aae754c7b8a 0x93de2f23c457b4205cd53c4769051f3be07423546ce0a58ebc9d418548e2c759a4ad60e92b589a04922fa2b746963efab42458be4ad60e62e457d08d5fbd5d8b9c8adcd6a2b746a00d2f792b47688b91a2e4e75ab5b62e684568ce5b6326c457ace8b1cd613c4758) (l 0x4f51eae1b739a9fb2f367eabcd0052f364d769b9ff63397ebdac091ef359fadce63f36ba5da78c531e95a1b724993ade356e8bcd051eb355dac69936de30458acd8b2d225082735876ca247acdef460dc9a7fc8de469209a1a7239091f3bd5e9c6d872c95d183725 0x4933d1a25384689da42458de468a0e51724354208c592c4b6908d2fbe2e48ad0048e680123bf0092fbd2c3a8982d0d5e4fdbce821c8da0b41354f16e253a5768832c51d1745235ff7a70137bde051ef7c1359ab86dcd693d586c46918e67fbacd869cd65194536 0x4f15e6a4c7568015a6ad3c4b588f11a2e7ec8ab67eaf367dc89a5f6f2244568be932d5a04568bc0091f3a3b489a9fae26a4eb57b15a2af878abcd08d5ef82347de0915eac2368ab04d1ef81347ab96dda2a2d745c009f3bd08271481d44902347ef8fd15ed2d3b8a 0x8b1cd6417bcdf8f91a2e4e76ac4b561b12d689c8b9d16d3c586a4f121ad3c576b4f121aa2b43588fd15fa2e7458414d0493c5b6a4b160e8456ace00497bc4569bd4ad22693c576a091ef7e2c73698b9163012457e821c4d878acde0922afa3e48ac115af392c579a 0x97def781245ab4b668da0b134809162f52c89468b5d2ae4a85694651c992c476b4b561ac12457c939d5b64eb57c5ff3a764fb7ce57a32764f78ce93edeb24cb57b871c9224e75bd42448d62c749b048d33d3b5869464e09801bcef4691ca66e7bcd4f162ad6d8cab 0x4d5ec05bcde979dab53d896c116b7bd3d4a8982c51e92a47354f129a13d589c00515f53c7b6967ef73a4d75ac5bef73a4db568575e1b02457df0915a695ead894b5e0f21cb48a005eb794c7b69875d26a1a7459535e9654d7b590516af55c7b8a86d491c15bdef 0x46898e51a283646ca0e5095612832c49e4ec7bd4f115a62eb45d418944e2e458d0092b7a2b435a45c90da2e78ad46895a404569a8a90d663cb47a4b12e250835124a95ce15e7d8c575e6312a45698f91eb53d4b6c004ef7a3e45ad0d1eb7a0cb47a8e9162403bcde 0xd1efa2b489a0048efa3b468a0495ead2c57394211c9a7db8ac011eaf8127abe011eaf62d468b08d5eae7eb89d935d6f13b456992dd628024bde4acdd681234de831c4a20c71240115ef62d458c8fd1f780127cf8add669192835424d048245abc009efbd2c4b56) (l 0x4acdda62e458b939d6b13c689a09233793a57898b91a364e758a8b922f64fe57b4b12da918352693f95f64ed57d08d5f782358be0de2afa5d78ab8b91a323e468c4ad5ce012357e4a960d8047cdf576b2267eb8ac5fefa741457ce08d5f38347abe1159ef9183425 0x5fab2355e7c8d93eeb3a4f7bce93f2f793b459a4ad20e92b463a4f1226e1c7358831c5224e76bd4ed9e693c57698f922f52b683a5ba6b364e76ad4b11ce92b563a46958a61b7269636f2ad1a36298f91a351a2536939d6f25e79cd979e26a5e76ac979daf24f7bcd 0x535f16415bcde979eb362b548a0922af4127bdf049eb7a2cb459049eafe2db458872c9e8235abd5bef3793c476b975e268047acd8f515f13d586a81c48d61c749a04d5f790a1423429148d1a45268b1d2ac238abc4f19eae7fc8be4b11e695d9a6b049f3be7fb8ac 0x46520d812348b0515f7d4d7b895762a724da56c9369e304567de976da724a7589875c96a4b757a86909662a456986d092a4c769b04a2af52c5a39936d6312c683a0916b7825bdef04922695eac9d0522f354d8a5957269ac1457cd05e2b34017abd57ab5b21cb45a 0x8edd2693d57ab115aaf51734254b569b0013bef4f12960347bef4615c9a4cb68a872ce2a1744568690da53d576c41c50984567cd420548e1a435957ab67001479a5fab6724db5794f56e2a1b468a82c515d08452382dcd220b41475faf6711a483611637bd1b4639 0x4b0deac01234c0916f78245bef9feeb381347bf41c90590724138a90e262e45ad4f12d5d1a47694a91da22cb35781c84d51a24694b0eda52c5b894215c4a0b457a82c91ea0b31248fd1ef90837124b0ee2801269a4f52da64fb7ad0d626ae3d457b5ff367a4fbacd 0x8b6d1642358ab4f12e693c5b694b12d620b71258f516324ed7bd115af78789bde1e2f3780247bd0115f352d579a8b1d22e2e745d46490d52b47894209c4d5fbecd8b5dab10a45124291c4919283686c9a6a2db47a4b52e252d4a898fd22ad2d5b89091eafc0347bc 0x8ad16291b28690492f3a2c756b009ef38789ade0916f392b48691e26b3a3c458b8b1162a4fe5ad93f95a57fce895b62eb24b789a09226ac1489ab5fefa722b468a5fefab57fbeac5ff36251a3869004d3780347de935e2ae3d468b861d1593b475904d5eae4eb6cd) (l 0x93de3353a588911626b22e748b5322d6a6e7acd8f91aae3d469b4b15e6e4e76ab939d5f52b486a82dc4a62e438b4acdda8014cde5b66eb15d8bac81c44922b73480048d622e457b93b15f13b576846894e401257e4b1626e5e78ab8b90d2e7ec89a04962ae2e48bc 0x533bd2d57395faf2261cb25857a31b67fb8ce8710d60234bde46d60a51a46294b158e96fbecd8b1d5a51b56294ada26a3c489b051eb392c586b00d2f3a4e759b4b562701458be8b1d66e4c789b57671ae1b23584b16da64e76bc979da6a5e768b4f631ae2e438c 0x575ee281457cf8f516695d9c6a5ba32b53d589b579ee34148abc57ab1b55e8b6d04962f01257cf04a2af21c729a091ef3c78bcef8ed5a28017cef0d1ef3e4dc57b048d6f01239ab051ef3e2d73694ad58e4148bde871d22d193526831c8d17dac9a05337bc04cdef 0x516b355c7a68872c91e7fd8bc42050d92d8a3c42048d857bcde86d51e825bcde0922afe2d749b63ef6b82458bc8b5d2692d8946872ca255e9d6c876c9ea2cb469535ee281248bc42448d0789adf67ef37a4c856b831cd214b9a5657a75ae1d72589f262ac357def 0x86dcd660cb24700537be5d768b876c9695ead699fee2796ebdac876ca2a2db58a11633bd4d7a568ad5e265eb78d8b6d62507123509e26b14d8a6c1e26f7d2c9a3657a69b04567bd86dd164145ade0522b7a5db89c42450d64d759c04922f55ecd89876de24178abf 0x522f412359a935da714c7b6886dce2a1b4789876ce281458cd5326d58468abe86d0960124ade15b37be7e8bcd939db34569cde9ff626e2d7358876c95e1b725a93b56b01257df579f5b0478acd4a921652c8a5901e26b01257bf972d9ea7fb8ae4b568e61cb25a 0x979e2753d5b6a869c8d41789de575ea713d456c4f529b13d796c4f59e713d8a6c86d0d6907142311e26b41237ab4b51e692b478a4ad1d663b789a46d1ce11a5839575eda21b435882d05293d5a8942851a4378abd5feb67a4fb5ad876d1ea4d758a82c451c01457f 0x5fab6313d4a688f6d5e837bdef5ba36693d579b004d1f4347bcd8f5162d3d579a821c55a3e48ad004d22e1b425a0052f38034bcd11627354d8956004dead5e7a8d93edeb93c4789004ef353c5b688f2d5ea3a457904d5efe1cb23497ae7353d5a6957ab2364b767a) (l 0x4b4ee24258abc08d5ef15fde9c57f3a762eb45c8faeb361b23488bad6b53d8a690048fbd2b573908d1efa2b738a9faa2762e47bd8ad5a2a2cb38a4b1ed663f47ad8feeb340123bc0091efc01257c01e2afe075126832d15d5e8d9c82dd16a3d468c93f5efa4fb57a 0x4b62d155fabde8b5d1612d4b9a46c94e51b276a4249059094513464a0d13d9a6c46c98e50a24134b1226d1a48394b22d160b7245004915e1a23590115f7e2c438b42090583479ab4a91ce15fcd9e8b6d1722db5ac4b5f1151847348b6ce2827adef00ef7bd3c7a69 0x8ace2680127ab8f522ac2479ab93ae2740138ab57eb6713a45685fef6253c58691e2737a08724604d1f7918475611e2af84789ab4b631160c724809237be2d745a8b5d6ae2d73ab009eaf52d489a011ef7e2d468c4b4deac0124cd4b0de697dbcab00d1f3c46bdef 0x8e2af802457e15ab378258abe93b5eae2e48ab4ed1e2878bcdf115a334245abe8ad0e2a7eb89c004d1fa2b75695f6b2265e78bc115a37a4d75685ff7a264eb5ac4b532240128ab0491eac2458ab931e2ac1258ce971e2ae3c458a092f37c1289ab0d226ac2389ab 0x8f122693c68ab11626b91a47394f121a52c37698b95a352c563b5bf36ad2c57ab4b160e62e46ab53f39f96f8e9b4b122ad6f8ebc5be3ab13d5b6c4ad9e680458be08df3796f8ebd575eeb14f7ebc8add5aa4ec7ab4ed5e28358abe04962fa2d48ab8b5d6b22e4357 0x6ff7b362b7368008dfbd2c58694a914da4ed57b935d5ed2d689b8b1d1a62c746a8f11aae2c7459092337c2458ce93f95f22e568b4ad1d6207412457e3aac2489ae0922f395f8eac8b9d1700123ce5bf3af55d8c9b4b12cd96f8ecd5be3a691a3769939deae3e458b 0x4f15e6d3d4c9a871c8d21c447b8ad4e682469ab005337c567cdf4f19e6d4c78565bf3ab64e75694ad18e51b462993dd6381249ab939e2b12c68395bf3aad1a57294f19e696dbc9a46960a52c583b939d668127cdf4b26ce92b45398f922f11b38268f916f056acdf 0x93f1efa1a7469005eaf0235abc8b1cd696ebc9d42848d52d563b4b668ed5e9a6d04966ad4dbc7a63ef2b4347cef93f9ef0789bcf049ef3c017bcf93f15ec34cdef4f56da13d4b6887108d53d5c68871c96d2b453a4b66ce93d4c69831c4e20c7235871d1a61c729b) (l 0x57a35a42358bf86c91602467ab049e2ae172456048d5f00348bc05162f02357cf0491f3c0247cf04d22ad284734536295a2c734815f37bd1934250df37bd5e8d9b875c8d21d748c048d3341357cd9f2a2ae4d769a4f122681458de5baae740347ce871ceae1c74ab 0x8ad15a4145bde53629a45789ac532696c1459ad875d1715ead6b41c50d92cab390515a2d2c8a36875d168589def0516afe4d76ab41c50d62a548981c49150824360516f361b724504915f459cdef049166a2b74894b1ed1a2cb4588b5cd662c736b5ff7af21b227a 0x5bab2764c758a4b51cf12d893c535f1592c593657af5a8789aef57a35b27fb8ad82c891e2b769a5be6b7a7fb89a41c48d95d7c8a049eb34125bcf0915f3c2789ad8b2cd68124bcf08d66ad4d7b5c535ea314d8a5c5326d694c79568adcd241459bd876d16a1cb457 0x4f52e713d589a048df361752365362d661b5789875d2ae1d74690522afe1db78c935da2d3c8a695762e6a1d749b93ade254c7a895b9eb352c7a3986d091c124def08d62f55e8b6c8ad0d9c4789ac4b1a0ed6fcdbe5362eb21b724a532ad656ecdab57a29b61cb28a 0x4f5edb21b445a4204c98137ade0516f7c017acd04de2693d9b6c4b51db27db8bc93b5ef00149ad86d522a1db489579f5a61b7348579f6713d4a8c4ad1cd81347bd869cda65d869c939da364d789c86dc9653d476c005e6f11a45365ba36b15ebd9c63af6700179ab 0x4f531a20cb1348f115e80135ab4ed15a11b3457458d48d05121393adf34234bcd4f1ee253a56694f532261cb35786908d53d5a6804d6378478cef11e273a4ecbcd535eef15d7a6882c48d53c5b8a052b37a1cb48986108d51c7b3657aaf361b745645d149a1b4237 0x5faf6327fa9de869c9a64fd57c0055f355e7b8c4f51e252c576997ee3792c9b6a8f522f27fd89a00d37bc347bdf004d2f4456cdf4f15aad3d459c4651c8e4fe5bd4b55db24eb79d8a91e241268ab86908e55e7bad0def37a1a7259004d1fc3bcdef4f531613d4a58 0x8def7a4da56908d2f7e07445600496ae2cb58908deb7d19267882d491d1a47384f55da60b2457421144e4fe7be0115a2c269cde4acd1a12b34698b2ce260b347a82d0dea2b4368004d62d08251382d095d3d7a6911e2fbe3f4bcd4acd22807adef0049a2c01258b))
(n (l 0x579ee742347bf93f15f12d4b68936dab22db3574b52da401245f93d6f792d4c584b531a20cb12404ef7bd1a27560d1eafd2d7b598feeb7a3db47a8b10d5c347abc531e9a63ba47a86c9628045bde93adef65eb78c41d14590745128b91eb62a437986c8dea4fb7bc 0x46890d52a48359fa22b55ebc9d4689ce6072145009ef3d1a28350922b7a7ed8ad004a2fa0b778a579ef362b74564f51e713d8b6a4b0de6e3f47cd8b115ed5dbc694b56da00125bc011ef3d2d7a458fed1ee4e77bd4b1e9140348ab8ff91fa2e347b936d6f2064123 0x8f5d268037def4b55eae1c489b8b5d1662c78ab57ef37a3f457c0115f3c0458bc0048dfd2d7b4557def7a0971234b52d652d4b564249c4c027cdf8b1ce6d1b483946c9ce62c735b01ef3bd3d456a82dc48d2b37484b12e6a3b748a81cc4911b56399f222692b469a 0x4d2f7a3d458a4ad20d93c456b09166b479cdef57ab66c0247cd579f5a93d489b4f115aa2d75bc57af66a2d76bc57ef73908173408d1f7c245abd935d5a52d4c9a8b5ce2d2d489b4f15a6d6e8dab8b5e2f0012bdf004926d2d5c68831049401257d4b11da25d789b 0x53dfa292a47585fefb342347ce008d2f80234ce93b1ef0024bce93f96312a48568fae2692c7a368a9d15c027abe93f9eb24ed8ab42d1ce57fbd9c5fef6300367be00da2ad7fae9c869095e4eb57a93ae2b41569ab5fef62802347e08e2f794f7e568b5162a2b4369 0x1e2b78078abd01e2af00789cd015e268047abc011e2680458ab0115eac0347ab009eaf002789a0091eac01789a00522ac0147ab005159c0124678b1cda0134bce04d23394dbc5693f95ac4568cf5beaf362c439a00933798dacab091eb394fbecd8ad19e80357be 0x91e2682468ab091626823789a08d22ac2347ab05e2fbc178ade05e2af4178abc05e273415789a0522af4147abf051eaf4147abc051e6ac14789a051a2ac1458ab05162681457ab04e26ac1368ab04d62ac127abd049eaf01279ab049e2681248ab049159c1238ab 0x15a2f38568abd15a2af0478ade11e2afc478abd11e2af04789de11e2734458abf1162af4458abc115eafc457abd115eaf045789a115a2f44567ef1159f384567bc1159eac3789ab0d62af034789a09e2b78278abf09e2af4278abc09626ac248abc091eaf4247abc) (l 0x5fb36257ebd895fab6257dbc9a571eda13b458a4ed15a93a47894e916251827564211d590635121e2f7bc78adef1e2b3bc78acdf1e2afbc78abdf1e2af3c789def1e273bc789cdf1e26fbc789bcd1e26afc578ade15e2b34578abf15e2af4578abc15e27345789ae 0x8b122ae2b789a8add22a2b47898ad15ea2b437a8acd1ea1cb78986dd22a1b728a86d162a1b457a86d0e2a1b437a86d0a2a1b427a86cd1ea1b248a86c91ea1b238a861c95a18724685d091a0b127a821c5198fdeab63f3aad8fcdab63efa698ecdab63b36698ebd9a 0x9f7226e7db8ab9f6a2727cb8ab9f222ae5db789976da2a5cb789972da2a5c789b971e26a5c768b93de2ae4e756893715a24db789936da2a4cb789931da2e4b768a92dd6264b578992d5a2a4a57898f122ae3b47898ed162a3b457a8e91e262db7898b2de262c789a 0x1eb3781259cd5b2ae6a3e4acd576ae725da69b08d6b795f7e9c09eb3780234de00d5f78128abe4b121593c569a42914e50a45294311e6a7fd8be9ff62ba7fd8ab9ff22ae7fb8ab9fb62f27ed8ac9fb62727ed89b9fb626a7ec8ad9fb22767ea8ad9faa2ae7e88ab 0x8b10ead8fcd9b53f79f92d473b5be3aae2e76ab4b121a64e757c939d5ed3d68ac8b90d6e2e45bd46c95a93d8b6c46ca1aa1c4369939da2d7fbe8c5fefaf55f7eac5362db12d8a6c115ab357fcdbd08d637a4ec68c9ffab3401457e0522af801357e04e2afa0a7239 0x11a337a2e43698b90daa2e43590049a7a4e759c939e2691b483600523392c48364b160da2e75688f91eac0137be0d62f380125ae4ad1ce12e47588fd23352c386a095ab3a3eb59a0de26b8256abe4f11668045cde0048d7001239e57225ad5c8a6b8b90db22e434d 0x8f9d6352c4769468d4a63e45ab42895a4125abe0916b392c486a8f1e26a2c736a8b9d6b22e46ac57efab62e735b8b9d6f11b25368b91af15dbc9a4acdd622e458a4f91e692e478b5322da95f8e6a57e3a712c5b688b959ec0125be4b16da929583496e1a695f8ecd 0x4f91ead3e58ab4f9a2ac4568ef8ae0e696fbeac04a2f797fde8e5ff36397fce8e5fefa397fae8e92e95a16f8ead4ad5a680157ef4f95da13e67ac4ed5a280137ef46cdc98034cdf93715ac4589bd115af7c145bce53f39ed1b35298f91ab0568ace15e2b393b475a) (l 0x52337d3b485986dc9a93d5c698b64d1d1b36298b1d1ee3c769b0d1f37e0c425b93715ea4ec57d871096c157cef57a25b60b136708d9ef82367bf08d1ef13c576887109a63c758b93b1f361b423a5be7ab4127ace5be7b356fbead4ada0e53e47ac4f962b12c4739 0x8b20e68128cde4b5a0ee2c769a08d66b01367bf5baf2b4357bce42050957ebc8d004def01347bc05ef3bc458adf1162f3d2b386993f1ef17ead8d93155ee1dc47a00737be0c127b871c8e21c749b865c8d00179ac4f66da81239bc4b56ce95e9c6a931e2693d4c59 0x4a518d56fdeab4f15eac125abc8b1e26d2d589b8f5226d4fde5693f96341239ac4f669ad2d9a6b425148c148cef57a32ae1c745a871c9a90914264205c995e7c6d8b1da6d2d5a3b871c968567abc8f11a68138abc00515f12dab39871caad1a56234b91df02569ac 0xd62f4027abf5362da42348bc115afbe4d856a4ae68d94d8c9a8b5cd213d5c9a871c8d53d5c6a414488d3d4c6a468e09a1c73488f1d26a097234875ce6a1d72598b5e26c134def4b1a0d0347acd00d1f340134cd004df34378abc9ff2b795d7c6a871c9653d486a 0x8b5cda96ead9c875caae2cb5698b2cda62cb3594b1ece61db48c4b120e55c8a680056b361a548941c54d8125acd04915fc12458b8b1d228128bef4b22d195e7a6d009ebbd2c7a46579edb15c7b6a4b269195e8a6c571e1a61b22574a15d142469ad04d62f60b1358 0x42490d41249bd5362da92c463a57a6db15c9a6a5366d715ecd9a4b114ea5da78982c4d1c178bde005eaf9081736872d164148acd872c918157bef0516afa5ca78911626f01489bd051e6f12c453b876d1712c45390515aac128abf876d164145abc16337be1cb458 0x4b16cea1db35846d1ce96fcdae1162bbe1d726b4b1acea1d729b41c48d17fbc894a15d18125bef091ab7a2b54898a9d2242489ad055f7bd1857464b5ed24278acd82c4d5c145ace57aadb55c9a699fee3364b859a4b118d61d746c5bb366a4c769a875d2712c493a 0x8b6cda21b22474b11ced6ecd9b4b128e54cab5600922f61d726a4b129652cab594a915652a4659875ca692c9a3b05e26b0457aef57a6db52d583a63f7a6a4cb56a0491e692d683c5bf7ab12d563c4b668f12d9b3c57a25b17eac89115eb361d427b6bef77a1d725b) (l 0x56fbe4eb6ad46914e52d5a3c08da6b42368bc8728a2401acde4b118e64e769b67efb34239cde049737a5eb6cd5b9e3352c573b8768a2401adef876c9f25db6ac4b168ee7dc8ac8aa0da61d42570496af61d73590492afc124abd9ff67381258bd976e2b27febde 0x56f3a1db2474f52e30145adf4f562ae19723693dd6f61d735b4f165aa1d78ab86a08e61d74588f1e2ad4d7a69979e2b21d73ab4a914e21d748b048def61d739b05e37bc14568d05eb7bc1789ce876d22a5cb89a4f26da53c9a69048e7355e8abc4b5e8e60b424a 0x48db341389de420509a5eb78900516f91d473a159f7bd3d67ab4f56e24135abf876cd6a1db3598750d5c135abd04d5ef61942354f169a014adef15eb7bd071445876ce24138abd055a3355e7a9c53af5ea1db35746d60e517452401e2b356e7aac5b9e2b21b7469 0x93ad6364ca56905eb37a1a478905e337a1cb389055a2f96d7bbc008d1ed3d5b699ba27353c5b9a531ed62071236159ef781368bc471ed164eb78c048de6a5eb79d0516fbd3d679b04d5f7c134ade11e26f64d86ac005237d1a48294f56a711a45294b51e712e47ad 0x46d1ca11847248fae2b20b11354b5e9a60b438a464e08e3eb57c4f1ed6518573647528e20cb14a04de6ac145cef97b1a2e4c568b4f96a34014aef93ed6b93e4a8d97aeb353c5a89872cd6a1cb359048def93c4b5a86d4e281589ab86d515e1cb47993ddb3a1cb456 0x86cd5ea3eb4ad468d1a50714160d1e2ad1734264b5e1b0034ace4f1a6282789cd41c48519eaccd464e0960b71384b565aa4e759d4f12d660711348f2de254e7abc539eef14e78bc832c8d23cb69a579f6253d4c5793ee37a0cb348832c4e217423493ae2692d8b6a 0x86608d51a5689469648e0b71594f55e2d6e8d9b4a9a0d51a47235fb362a0b7158469609a3db5898f6de3105141341c504d3d7b694f5e9660742364f5ed640145de4b56a712b475a4651c960872565b5ea724db89a4b5e5b21a42798f91ab51a35698edd62a1b4234 0x8d22e1cb46900499ed2a6739159eb78012368418d0480578ab011e2ad3d4b9a15af7bc123bde8acda693d4b594f52d693d476a4f52da91a47264ed1e264ed5bc048d6f64fd8ab93b5eb25fd8ce0052af41235bf9fea3791847450052f7e3db57c4b169a53a4758) (l 0x9faa3356e7ccd15e277a4cb57904d2fbe4ebbcd08deb7a2e75ab11e2f7a3b467a4b129a20b21384f15e2824568b8ad15a22b358a0d5eaf80278ab4b0eda12c7b698f2d2252c3b894b1ed5801235a4b62918078def0049a380167ab832de24045bcd4b19ead6e7b9d 0xd1eb7c01237b4f515f21b234a4f5e1b15fde8c00916ac045adf8b50d2c01245a0116b7a1b758a08deb34237bcd9369ef108271646c91a62e37ad8b8d2f507341641cd04a3fe4ad00d2b7a2744568bad63425789a45c94da2d469c008d2ae2a45890122af8578cde 0x8f6d22434adef4b4eda52d7b698ad1e2a4dc5694b4e91d4e7d568fedf793dab894b4de260421234b56da52d7b5611e37bc2468bc8b11aad5e7a694a959a52c58ab8badeb62db58c8bade354d785c86091592d8a694f515a55fde698b91ab423489a8acd5ea3eb47d 0x86d22693d458c53625712c794557a6b367ec9cd9faa7362b459a4acd15e4fb7be97adab67fb89d011a6ae1a2459004aaf15ead8c93ad6311824450916afe2b547a4f52d5c247acd15a2afe0b51244ad16295e7c89832d1692c4b8a93faf792d4a688b6ce2423bdef 0x8f2e26a2c469b93edef62e439d4f62da63f47ce8b1162c2568bc4a91e257ebc9d004af3d7fbc9d57af2364cb69a536f1a22c468a1159efd2d794557e6b794d7a89420504a7fb9ce535e55915342382c8d1e0b31474b4ea252b384700a26ac0347bf08d2f382357bf 0x5ba6f34037bef00def362e76bd4b121662e75ad8b1cead4dab594b11aac02457c8b1d1ae7ec8bd015efbe1b235a86c91680789de82c9e265eb89d93dd6fa2e78ab09e27792c4b594b2ad156e7bad4f55a722e758b5b62af12c47ab979e2f62b4589011637a3f47bc 0x15a77bd4d7c8a8fdef792d3b9a53269594d9b5600915fe0b212a535ee314d7b588b5e2b11a273682dd2292d4b6a009e6ad1a36898b9d6f54d9b5a01166f027bcef57f3ab55ebcad08d67795fdeac5366da95dab6a4b229167e889d53669712c3b9a8f9ef354d9a56 0x53af6752d479b83115ed5d7c689771a2d2d579b8fd15f60b756993f62f82357cd08d5f7e2d43574a91d652d47ab0d1eaf63d47ab42958492d379a4a922252c47594b122693d569b5bf7af22d434c8b51a6d4fde7b5362d696e9bad97deb781357cf00922f20a7126) (l 0x48ef63db89a57df7395e7dbc0916b355fabce57a2e70358abd4b531a52d4c594b531594d7c8b93dd5ad4e7dbc4b531aa2d756c4b562692d48ab5ba36f22d47bc8b522f00347bd93f5ef62d458b8f51ef23f47bd4b4de6d4ebc9d4e925a64db57b936e2b24db69a 0x95a3354d8c5b9321a6c0248cd93615b108271553631662d78ab8b1daae4c856a8b5d1a42458cd09ef37d7fbd9e429144c238abd00915f4258abd0091f7d4c7b5a5ff7a28027bcd009ef7d5e8d6a8ae0da55fcdae8ae166a2d759a57af6b11924365ba76b24d789a 0x14d8c5a8fdf3792d3c9a831c48d2c3748536716e2c73499f262682459ac009f3793d456b4f5166e2c849a8b9e3367da8ab57f36f95fdeab4f11d693a485908d66f22d739a4f1166c2359ad4709da95ecdab57eb3795d8cab09337be2c447b 0 0 0 0 0) z z)
z
z
z
z
z
z)

open T8 in
private def pktPacked : T8 := (n (l 0x7cef124547cd23486abc589d358a25697ade47bf1478234e04573478abcd01452358234b569a68cd369c147b9acd268abdef368a457d8bcd456969ad3589abde47be0123245647ef68ad7bef245768ac01479abdcdef69ab47bc47bd1457238969ac134724587bde123469cd247b01349abc0124234723697bcdbcde1247457b 0x8abe123658ac247a0234457857cd458b7def58ad247c68bd247d0247135847ad5bcd369d258923688bde47ac457c124869ae369b6acd2357457e12567bce238a69af2459369a69bc47ce57bd3489134b78de57bcacde12890135abef24788ade35788ace7cde236a9bcd12356abd45ab589cbcdf8acd047bbcef4bcd1458457a 0x348a239a456b268b239b579c8abd58ab68ab168a689d689c47ab89ac2345248b1246128a24693abc39ac24ab27bd27cd347badef458c57be389a579d689f23564568124b69bd12581259145968de27bc234c23594bef8bce8abc568935692479127b014b24896bcd368b269a59ac47de789c47df9ade78cd359a68bc25783689 0x348b01574abf357b59ab45bd5acd468b24677acd89cd2bcd47cf136a345a67ac7aef289a01375abd589b68ae247e6abe58cd7bdf589a356857ab679c1345045b248a01261467017b1359578a59cd9cdeacef78ef89bc5abc127857ef7cdf36ac569c789d3459345827ab568b268978ac456aabdf569d34ab4bde367914ab236b 0x48bd5ade239c3789147a45be127a24bd36cd17bd589e568a8abf68be258a6ade257c69de78ce3acd48bc358c39ad8def8bef6ace67bc359b3bcd137b346a57ce269b0245269c6bce257b39bc89bd29bc234aabce48ce48be58bc7abc78ad679d479b356a34572568acdf589f4567567936781356034759ad45bc2468126867ad 0x4acd49ab2349178a017a79bc9ace468959bc1bcd57ad479c17bc569b56ab69ce47ae256b1237568e38ce258b58ae358b68ce39bf89be58be1689347c89ad7abe7abd78be78bd78bc789e689e567b48ab489a478b478a467b356b34692346689a6bdf8bdf03567ace458a9acf235b38ab034539ae138959de248c27be58de678b 0x389e267c123a3abf126a7abf679e578b5789567a467a356c27892679267817ab179b178b1678078b4cef367b8bcf4ace5abf369f39af68cf38acabcf356f9bdf259a5abe279c135a126949ad123958bd079b138a12ab7bcf468a024b245a23be4bdf1348078a016705679bde4abd4789236c256c4abc48ac347a389b034b1238 0x148b48ad246c9bef9abf568c145a015b135728ad01360146279a479a349a89ae389c689b67cd27ce25ce257e56cd245b147d158a256a459a1257469a15896adf079c48cd357c48de78ae3abd259b8adf36ad0236578d9bcf9cef025729bd24bc489c8aef8cef357e36ab347e59be168b04782567469b59ce358e569e1569267b) (l 0x124979ac9bce35ab368c1346579e3abe37bd49bd45ad57de0467457f07ab249b579b289b348c278c467e39bd0238679a237b346c9abe124a4ade24be9def89df89af1267023902790789236779bd45df45bf134a37ab268c023534bd469c 0 0 0 0 0 0 0) z z z z z z)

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

private def initPktList : List Nat := [0x3456, 0x789a, 0x78ab, 0x79ab, 0x89ab]

private def buildInit (s : Clause) : List Nat → Option Clause
  | [] => some s
  | q :: qs => bindOpt (applyPktQuad s q) fun s' => buildInit s' qs

private def rawInit : Option Clause :=
  bindOpt (addLit (0, 0) (tri 6 7 8) true) fun s =>
  bindOpt (addLit s (tri 7 8 9) false) fun s =>
  bindOpt (addLit s (tri 6 7 9) true) fun s =>
  bindOpt (addLit s (tri 6 8 9) true) fun s =>
  bindOpt (addLit s (tri 3 4 5) true) fun s =>
  bindOpt (addLit s (tri 3 5 6) true) fun s =>
  bindOpt (addLit s (tri 8 10 11) false) fun s =>
  bindOpt (addLit s (tri 7 8 10) false) fun s =>
  bindOpt (addLit s (tri 8 9 10) false) fun s =>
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
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 3 5 6 (by decide) (by decide)).trans ha.2.2.2.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 8 10 11 (by decide) (by decide)).trans ha.2.2.2.2.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 7 8 10 (by decide) (by decide)).trans ha.2.2.2.2.2.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 8 9 10 (by decide) (by decide)).trans ha.2.2.2.2.2.2.2.2)) fun s hs => ?_
    exact buildInit_sound hp hm initPktList s hs
  unfold initState
  cases h : rawInit with
  | none => rw [h] at hraw; exact hraw.elim
  | some s' => rw [h] at hraw; exact hraw

open T8 in private def ml0 : T8 := (n
(n (l 0x22e0a5 0x4605b2640a3a27 0x11822a442372b6423bb40421542c97e 0xca054bf98108c0d0afb57 0x460888b64bfad6 0xa48a8e34d88155763b15497f5ae18ca3009 0x4608bc2922a4443726c4d081302aaed5497f 0x8c117a2e45a8a9112211b9) (l 0xe1432abf2fc6842c8d3 0xa46ba5f8670581989c51c0d2 0x2915e8151982d1bfa3808c0902b002 0x2905338557a054670226fe160660b408c9cc2b238 0x29050385572234ba8d2 0x14851daeac156e054b488d19e32c66846 0x35702a18c01981 0xa489d112218d36ba51c0a925) (l 0x35d28a51c2300319a33c63932 0x11116023c1a678c671b0 0x11116c8d33c6600672ba 0x1ae94702a490010cf 0x8c1172220d314c33823181084ae912002 0x1170530ce30205401834 0x1481942318144800c1ab57 0x4608b8ff2222d971a34cdc8ce) (l 0x1b9006d1cbfa1211a20041059 0x524543726cc018156ae45509058 0x6508cd5c2c981 0x46088834cdc9af19e009132d4 0x8c11722d0d337233c0138b4250a56997f 0x8c11722d4445b234cdc9b335e33c012ba 0x8c11116cabc28e11cd997e 0x2700191b6ba1642180f) (l 0xce03ed5c500260061644b97f 0x8bd1522284719c07ca2b57140271b6ad25786cc01859 0x22f45c8a913a228d204910c01058 0x22e4451a611d131b9 0x8bd172094451a611c8d859 0x290210ec44a159b38340c605554002 0x117a2e45489d11469847 0x45e8a911469815370d7401820) (l 0x1040699471188f51d9ee 0x11785245471e34c231b86da194930580060840423d 0x34ca3b5d5a860045236 0x11785245471e34c231b86da1949336700406c4623d 0x2922a44e88a34c0a9b86ba1680101b068730af08d 0x22f0a48a913a228d308c6e1ae858 0x2336d0ca164019ef 0x8bd1506984628e2705036d24800cf723d) (l 0x156ea00d6935711e33467ad801e635b797e 0x1172229b9302515b6827 0x23045e8b916a2a44e88a34cdc803 0x8b81196b0651bc008c0b730364dc45034 0x22e09d 0x22e0a1 0x22e09f 0x4608bc292094451a4b48dc442) (l 0x11822f45c8b5152228d2 0x1172090d308e0080d9b8 0x22f45c8a911469847 0x290232d60cadcca08020b009030035 0x45c8b5114231b928e6051b3735a40080d858 0x11822f45c8b5152229b9 0xd74018d3042b5467034 0x1ae80308c6c42c90f))
(n (l 0x6ba1182ca73 0xe810 0xbb09d 0xf812 0x1981e 0x49868 0xbc09f 0xbc0d7) (l 0xbc11f 0x10814 0x13820 0x1a814 0x1d834 0x1a820 0x21820 0x21834) (l 0x4a043 0x4a86a 0x6c8cc 0x66894 0x738cc 0x6c0a1 0xbd121 0x3105b) (l 0x3205b 0x46085 0x47085 0x4708d 0x620bd 0x680cf 0x4b08d 0x670c5) (l 0x690c5 0x690cf 0x8d10d 0x8d117 0xba171 0xf11df 0x4b86c 0x67896) (l 0x748ce 0xa00e9 0xd618b 0x32047 0x47047 0x94924 0xbf972 0xc197e) (l 0x920a5 0xbf0a5 0xc617f 0xbf0dd 0xbf125 0xd7125 0xd717f 0x990eb) (l 0xd718d 0x94926 0xc1980 0x768d2 0x768d2 0xc898e 0x760a7 0xc7181))
(n (l 0xc0127 0xd8181 0x9a0ed 0xa20ed 0xd8135 0xd818f 0x10820f 0x14a293) (l 0x19832f 0xa3137 0x1071ff 0x1091ff 0x10920f 0x149283 0x14b283 0x14b293) (l 0x19932f 0x1f43e5 0xd9191 0x108a00 0x109a00 0x14aa84 0x198b20 0x111a00) (l 0x112a22 0x154aa6 0x11ca36 0x15da84 0x15eaba 0x1abb20 0x1acb56 0x11ba22) (l 0x11ea36 0x15daa6 0x160aba 0x1abb42 0x1aeb56 0x209c0c 0x112a12 0x113a12) (l 0x154a96 0x155a96 0x11ca24 0x11ea24 0x11ea38 0x160aa8 0x160abc 0x1aeb58) (l 0xc0783b 0xc26921 0xc3b92f 0x11c05825 0x2c2b925 0x2c99881 0x4f849 0x342c925) (l 0x5084b 0x8f425921 0x442d925 0x19411927 0x8c9a88f 0x52855 0x8f492855 0xd742a925))
(n (l 0x5385d 0xdc89d 0x84d6a89d 0x11e89d 0x16089d 0x1ae89d 0xe2d5489d 0x249887d) (l 0x11c07827 0x3c2c925 0x3c99883 0x6c30927 0x6c45935 0x5084d 0x6e4268d9 0x8f426921) (l 0xb0426921 0xd7426921 0x6e43b8e7 0x18c0f927 0x7c9a88d 0x4dc4b833 0x6e47487b 0x19412927) (l 0x94478ed 0x949a88f 0x9b839 0x52857 0x6e42b8dd 0x8f492857 0xb0492857 0xd742b925) (l 0x104c2b925 0x6e475881 0xb0499881 0x5385f 0xdc89f 0x84d6a89f 0x11e89f 0x16089f) (l 0x1ae89f 0x27dc5aa9 0x1175ac89f 0x542d925 0x5442933 0x8431927 0x849a88d 0x25c1a937) (l 0x51853 0x6e43e8e9 0x19413927 0x9c478ed 0x4d41388f 0x9b83b 0x52859 0x6e42c8dd) (l 0x8f42c925 0xb0492859 0xd742c925 0x6e4418eb 0x8f499883 0xd7499883 0x6e47688b 0xdc8a1))
(n (l 0x11e8a1 0x1608a1 0x1ae8a1 0x2098a1 0x285c5aa9 0x5285b 0xd742d925 0x6e475885) (l 0x8f446935 0xdc8a3 0x94847 0x11d1b983 0xd5c23983 0xdb4239f1 0x11e2ab11 0x9b847) (l 0x11d1c991 0x11d5e991 0xd6423991 0x11d699ff 0x11db79ff 0x11dc3a83 0x53865 0x6e4328df) (l 0x1951e927 0x19560927 0xd7432927 0x104c93865 0x6e4478ed 0x8f447935 0xb0447935 0xd7447935) (l 0x104c9a88f 0xdc8a5 0x84d6a8a5 0xa5dc48a5 0x11e8a5 0x1608a5 0x1ae8a5 0x2098a5) (l 0x29554b8b 0x11e937 0x160937 0x1ae937 0xdd51c991 0xdc8a7 0x1a38a7 0x84c53ad5) (l 0x11e8a7 0x1608a7 0x1ae8a7 0x2098a7 0x29d6ba25 0x29dc5aa9 0x11e9b9 0x1609b9) (l 0x1ae9b9 0x2099b9 0x16ba27 0x1b9a27 0x1c5aab 0x16ca3b 0x1baa3b 0x1c6abf))
(n (l 0x22eb5b 0x84d6ab8f 0x111509ad5 0x84e2fb71 0xa5e30b89 0x16ca3d 0x1baa3d 0x215a3d) (l 0x1c6ac1 0x221ac1 0x22eb5d 0xb5d12b8f 0x111512ad7 0x8962fb73 0xaa630b8b 0xe3d6ca39) (l 0x11156ca39 0xe3630abd 0xc0e02f 0x2901f854 0x28026041 0x29020856 0x29021858 0x51c6790e) (l 0x7490e 0x168920e9 0x68467968 0x45cd9968 0x98968 0x168bf131 0x6011b1ff 0xa5d6b222) (l 0xa5d6c236 0xb6155a36 0xccdc52a6 0xccdc62ba 0xccdc72d0 0x1171f4b56 0x1181f4b84 0xb611c2ab) (l 0xd1dc62bc 0xd1dc72d2 0xd75c72d2 0x1171feb58 0x104e222d2 0x117a09b6e 0x118209b86 0x27005839) (l 0x2700683b 0x27023823 0x12c9094c 0x1580783b 0x2780783b 0x2780d843 0x27823825 0x1eca8131) (l 0x4942b950 0x4cca8081 0x4942b954 0x134ad121 0x5683b92f 0x144ad123 0x1ecad131 0x17c9395a))
(n (l 0x5689a889 0x5e03b92f 0x5e099881 0x84c4fa2a 0x28023827 0x16492956 0x6e473956 0x57029923) (l 0x5703e931 0x57030927 0x5709a88b 0x254ae137 0x5095c 0x6e4ae0e7 0x5e841933 0x6e4bd0e7) (l 0x8f4e512f 0x89c739e8 0x84c50a2c 0xa5c50ab0 0xd757512f 0x51904 0x57831927 0x5789a88d) (l 0x25caf137 0x5195e 0x6e4af0e9 0x7311e931 0x94160931 0xd7498aec 0x5290e 0x9b968) (l 0x52968 0x11cbf191 0x23cbf0ed 0x23cbf135 0x9b97e 0x6e4bf0eb 0x11cf61ff 0x8e4f6191) (l 0x8f4999ec 0x11d181ff 0x84c52a30 0x11d41a70 0xb0499a70 0xad154937 0xa5c52ab4 0x11d41aca) (l 0x11d8fb0c 0xd7499b0c 0x104c99bc2 0x9b980 0x6e476980 0x8e4f7191 0x89c769ee 0x7b91d8ed) (l 0x7b91e935 0x8c912937 0x84c53a32 0x9c89aac1 0xad954937 0xa5c53ab6 0xd749ab0e 0x11ea00))
(n (l 0x113a36 0x11ea36 0x84d6aaa6 0x155aba 0x84d6aaba 0x160aba 0xb5d12aba 0x155ad0) (l 0x15fad0 0x160ad0 0x1aeb20 0x1aeb42 0xe2d54b42 0x1a3b56 0x84db8b56 0xd594bb89) (l 0x1aeb56 0xdcdab225 0xe2dab2a9 0xa5dc4b6c 0x1aeb6c 0xe2d54b6c 0x1a3b84 0x1adb84) (l 0x84dc2371 0x1aeb84 0xdcd12b84 0xdd51cb84 0x209c0c 0x209c22 0x209c3a 0xd162dc3a) (l 0x1175acc3a 0x1fec54 0x209c54 0x115112c29 0x460149152221b86ba11c670155a289d109ec 0x4f4446ba0080e8214264d16bb8f 0x1180524548886e1ae8021a606cf181504231107134 0x524548886e1ae8021a60541020e) (l 0x23045e8b9152221b8 0x291c69b300425d5db573003b00781b0228811217f 0x1b928e165ab846 0x2304443726cd5e00328e03dab859 0x23045e8b9152222bc00651c2c047 0x23045e8b916a2b454 0x2300a46af03401c4401e6e423147 0x460888208dc9b30b433c1a17e) (l 0x52357006208dc8582fe158ae212 0x4566bac32219b3 0x23009c8ac00e22082370d75862c0 0x1180520038886e02c08f0444d01a021 0x52455888b44059b86ba160d90d30b40840438f 0x4608bd1722d3338ac00e2200f 0x46c13b8f11e8851bad9 0x2220d323609dc794630023c75084) (l 0x4600b211cc10c728eb55131b9 0x23045c8ad15401c445a203823947 0x4608b8d5c0185908e519a3b8e 0x8bd1722a80388a11c07146 0x45e8b915401c4508ed14071b8 0x4608bc29001c4547a024ba87c3da454fe146 0x22f04728a884a38d3 0x8bd11447a3d010258451fe)))
open T8 in private def ml1 : T8 := (n
(n (l 0x88a23d1e37511802045239 0x611cc13750fa06d1c2d8 0x8bd1722b45500711423b4501e1611e2d6 0x8c117a2e45a8ac00e22847 0x45e8b916a2b4550071142335d28e5151c027 0x1155ae94724803c410cd 0x8aa00c088156ba51d1c12404c03c4a935 0x22f046372b591c18e) (l 0xd5e068030ca18407981 0x22f45c8b515401c4508cdd40d9b9 0x45e8aa00c231365ac194a3894 0x11822f45c8b4cce2b003 0x8c117a2e45a8aa0082300e 0x4608b916801046085110a39b9 0x2300a48aa0082301b28ed751e23a8564fca0b8c 0x8c117a2e45500411807c4428e6e16ba25) (l 0x2822a80228ed7512060 0x23045c8aa0082300f88851cdc224 0x8c11722a80202a03c0dc445a2518329b8 0x8aa008079b92fc66405b0d 0x27801015366880c6034 0x8c117a2e45a8aa00823444 0x8b916a2a80208c06e22b733668f1baa24 0x523570041180d86528e4984a981) (l 0x2900101b12a51c9a056 0x22f45c8b515401046037114d938d 0x8c117a2e45a8aa00823220 0x2300d388a194d0b8c 0x8c117a2e45a8aa00823147 0x45502a0242d2ed 0x11822f45c8b515401046 0x11700104788a161602d7) (l 0x22f0a48aa0082382461a1616b220 0x22f45c8aa00823c4561ae35139b8 0x23045e8b91540104768b11586975 0x45e1491542382488ac342c170042af51bad80b43116b057 0x45e14800807c45268254fe056 0x23019046889d55947 0x23045e8b915a2ab4300411da2c45 0x118023b10888b64c8227) (l 0x22e047478898bf146 0x8c11722b45500411e222d944c5f8a3b5c 0x1480089213f5aa0bd41056 0x23045c8aa00823c44478640bf9b8 0x8c11722d45500411e2223c320b4db997f 0x8f41ee44e15810941 0x45e8b800823c445a26e09a38f44e885048d2 0x11816ba3d) (l 0x22f45c6b3155ab80208f114fe0d25ac8f05aa26 0x23045e8b916a2c002 0x308e088410d33726cd1d17e 0x1b6b216af1822d454 0x71f17423a00 0x1b92fe0096c2378c07c0f70560a8570ad08a06a258ff940 0x71e6e4bf8025b08dcfead1 0x6e4bf8025b0b401ac60) (l 0x372e3c1aa372fe00a30981 0x16c002478e2955941 0x5567b1690d2 0x16c002478e29558b4 0x970128e60e991 0x5b00091e38a 0x2d84780240dc2b550af11b8ec44a45c31815 0xb611e38b0680240dc61))
(n (l 0x16c0024780d04a980 0x65036a0542a1d3dae1dbaa3080ca98a6c5f 0x6e4a3814 0x5b00091e034 0xb600123c46f1802b97f 0xb600123c 0x4278521b809a1963038f5acaa81a946 0x21486e032c6071e084a3a273d0e1cf6b8c) (l 0x16c0028c0e2c1aa27 0x5b000a3003528e899b6ac0 0x247a0d4a388f08c344cd0b4 0x48f63038f7160d023147 0x123d03611c102c0 0xb6001460 0x48e45206524c080f694708caf0f7c23 0xb6001020) (l 0x123d8c2085c7ad1 0x123d8c208560047 0x91ec61042b4007990 0x9c12847 0x2107640c699e309a51cdc23c8c21dc2598e 0x4a026ad98c304890b8f 0x101f01009c1d8832060942688f0ca51cdc23c 0x8040bb2ea134a31b8) (l 0x103508c4d0a31b91d5185132ba 0x146824b6630b8f 0x407c0405904e0ec418bb2060942688f 0x8309a6e2308eb 0x20c422d971ee2d098a7 0x2c8271064d81284d1da4d4422d944ce3dc58ea 0x2511d1816a8ea 0xae094698a12f616832c61) (l 0x1e6e01388f 0xf37009e30b8f 0xf37009e30865 0x5a80f37009c2bc61 0xd4079b804f1816cb8f 0x8e280f37009e30444592b5441065 0x100801403cdc027 0x1c72d726834d09aba) (l 0xdc46121e0955d9b1 0x23094708e84dc6ad5 0x100801403c26c6171c2996c94128eb5c2388f18e05909b8d 0x201f1851e37585643d609340b2074d5a39 0xf8c2899baad70b28dc99a25 0x1a84d8c28f109ac10ae46507b71 0x80400a01e134dc461 0x3537009a302d921ee3c1285f1a623d6a0c6) (l 0x3509ab64a3b8f148035118cf 0x7ad971ee2c9b20f526074c68595ad1149a00c 0x14e2c92aa9 0x2d41a80f1406e0134604788e9c7025 0x100801403c269b8 0x6e630b8f4548d867025 0xd40500f372b6630b8f 0x3cdc827) (l 0x16a0d4dc8268c20942c88e 0x3f41a9b95b215c1346171c094478c6 0x2116a1344f2d98c2e381280d11e31ca22d6 0x3501e6e6308470b233c8dabb 0xa80a01e134dcc6071c0902cabb 0x8426b8d59e898f1944 0x3537209906a12 0x1a80f5b3181c78472fc7b075227))
(n (l 0x841a80f372b642bc6071e11c63abb 0x1ae38f08e8d88d97e 0xdc8dc71e11dab2d5 0xdcad971e094c7a37 0xd6300d3522d596b21e 0x10130100280784d 0x40100400a 0x23084724903155146) (l 0x7c61280165a2a71 0x802008373185c7047 0x1f16a0d4079b98c2e38699e3036b5c9215d29aaea060ce21e309c538d 0x2c044d109b8140 0x10040106e630b8e 0xd4dc82644c34ca297e 0x4010041b9 0x7c610b2669aca71) (l 0x6a6e02c146 0x8479470362542b2c1 0x81080f8c2e3cc823d 0x81080f8c211dc7a3d 0x10211fa2d4ab8350166e230847 0x85a83501f1842338e2fcb5c2c826478504a3ad55765e06738d 0xb506a03cdc4611a678cbf2260b21240da3c42233960a0e 0xd4079b88c26bc2c0cf) (l 0x200802230b8e 0x1a9b88c234dc7ace09a4a0c023c 0xb01f1811e14771c1648c847 0x23045e6aed0d90c54 0x8079b88c0e382345c 0x201002d64858716e1c18897 0x230321686db5abc54 0x7c6071e43d600590c278c0dacf) (l 0x80a8b501e6e23038f0b234d672d5 0x101516a0d405811371181c7859 0x802008 0x140901a1e2 0x1e16630ad908e518f1aba 0x1ee3a309b95b246c1299d57623c5cb8d 0x1203dc7461372b64a007d236094cea135763b0d00c7 0x118412abb11eaaca2b8d) (l 0x901ee3a3080a372b645a91b04a6741a2135763b1559a0 0x25c709e04a0d0a308f3f86cdc6006 0x481b01ee382cc610146e56c8b5 0x509e00e5f8d9847 0x4923080a5748909985a29a1edc5034 0xa5ae11c10807 0x901ee382cc610146e11e047 0x1c70d35788e10698e) (l 0x8e3a3080a370b64698250682115db8d 0x4b8e249184dc1475ae34c0a8250682115d08f 0x25c70155748d8fe85b 0x2309b8478b5c8d82506a0255d936 0x100471c1663080a 0x1c72d932051d10abc 0x126e44797e02a2315e941 0x1004b8e8c202cdcad902a2115d97e3d851867b8d) (l 0xe38dc8d3108ae91b17e 0x2cdc825 0x100471c166309b9 0x131851e2266ea11c1208c362b055ea70 0x851d6b8804e045c46134 0x249214702a211608cf 0x901e1663089e28e891c6847 0x25c7461370b5d5d2361a60544217e))
(n (l 0x898dc8152fc39803848 0x24521248c0b3d6a9471a678c0a82571ae2c422bb26c9c186034 0x4011c7059 0x4f00a08e0d0d997e 0x24dc80a08e3a0f1a12 0x2c0884899b8146 0x4012e382c461372b64ce80a 0x242c46137202c23aaa2fe891c6857) (l 0x2008e3a309b9 0x263080a576e34d0847 0x140901a0d2 0x2008e3a3080a 0x200971c162309b801615d1bac104851c5a047 0x100971d184dc0565a2194b8946 0xb051d120a4248ad1c5047 0x25c7461016ae9c69475ae1583e0cf36211d4b821) (l 0x4b8e8c26e0058975741590087c19e24cd8821 0x4011c7461 0x8c0b3cdc97e06802869847 0x12161131b91b85f812021 0x12898dcb8d0a2158462bb 0x4011c71b9 0x4011c7057 0x428e1584b924) (l 0x4011c72bb 0x80238e 0x71e00a30946 0x5757651c238d3 0x1c7abb8c234d07ad9 0xf80901ee3c054605b25f8a3047 0x12e3c2babb014b64a3847 0x2008aee3017e2f851cdc1e302a094108cf) (l 0x71eb64bf064 0x4b8f5765fa309471a6054422d9 0x40102babb 0x12e3c2bc6128e02d6c847 0x971e15c26aba8c251c05ad9 0x71e15d1b1466b846c05847 0x1f01203dc78575751816c946 0x71e15e302d971611cbf896) (l 0x1314851c23814 0x981f012e3c2baba8c0b6405047 0x8c034dab29124cb4909a22 0x26025c78a428e4904f17f6ac8c154047 0x802057 0x117d180a5 0x1180238d3118b51ab230 0x485646c11dc5896) (l 0x7c04b8f0ad1816ca3608c3383d8a5 0x4012e3c2b14735f1816ca361a6144678a5 0x7c04b8f0ac51e300d319e49500a850161f0461b171684c531812b68c11545d 0x1004 0x90ac83d1b180 0x9c78565b26e1c5a1319c11c0ba36 0x271f181098cf46c8c80f8a5 0x4e3e301b842634c0d97f26c078318a5) (l 0x4e3c2b46037033cbf8a60c6290c0a31 0x1c7c606ea8986781b0ca168821250c6a15183566a1018a6a2e54cd3940a0f 0x271e15a301b8 0x230375373115ab45c 0x4e3c2b460 0x9c78562fe84c672d9 0x97460b589895e 0x71f184dc212))
(n (l 0x9c7856 0x15c78575b284cbf864 0x138f8c051cbf231 0x4e3e3038b2fc7b067047 0x4e3e301b8 0x4e3cdc97f460899c58ce 0x138f8c05fe22847 0x138f) (l 0x9678a60ac51c4ab8b19e578ad02f 0x5180bf847 0x156784603651e2eb8d71633cee8cb09a15032ab5 0xa3017f 0x4c608bcb3d6a97e08c02ca3b8d71615db6a13 0x1460 0x10a60ac805c698112ab4c1a0ce 0x411cdc0565a2251acaa55720d0672ce) (l 0x8238a47149c44a1414761889835d 0x528e8480daba0a8a5cac15a2bca4466863 0x411cdc17f 0x82397e28e23017b8d 0x71cb6512aba 0x38e5b284ca32ba 0x38e28d111a2ad2 0x46e44521328c5fc46915) (l 0x1047 0x105a2feb5dc682050a2289a8ec 0x4158821475b2b5dc6aba04029076a13 0x8dc0562fe51d6cb8d 0x8dc056 0x138d2bc9c08baa5 0x271a5d832825 0x11b8) (l 0x1056 0x2 0xbc2b095 0x38b0121591b096 0x38d2fe6e017c60 0x17f3700be30ad946c250c8b8b 0xbe30ad946c25149b8f 0x1b88c2b644eb8f) (l 0x2fee34dc02f 0x17f28f1816c85671e11d49a0f7ca7f954009 0x16cb8f46c281099900c6348308a5 0x17f5b2159c793641e280132d4320aa004180 0x51dc5ad971e19549897550020c0a31 0xbf85646c83c5002612e291ab980 0x28ee2c23aa7148d5cc0820 0xbf9478c0e2d6c85671e11d49a0f7ca2816a190) (l 0x5fdc5ad90ace3c23a0f1406462e980 0x14719a15109958144a5917009 0xbf9b828eb65c7aba19a29004b8942632e22a31 0x5b2e3c521254263ac08077 0x35eb65c7847304498520090f899c92b8942711518356 0x5fcdc1475b2e3c23aba19a608930a40128383e0cf26299dc4ad4 0x11816c85671e11c5202110834c92b89026b5118356 0x1540a404301c45858) (l 0xbf9b828f1816cb750ace3c23980550290108841a6e2409ad4 0xa3c605b2298668a504510509c452b05780a809 0x51d1b0a64643344b95c2b0a483120f 0x6bcdc1478c0e2d6cb8f46c11d190cd3fc25cc08a5 0xb65c784719a02469a0f 0x17f37051d6cb8f08e6045202142633dc4a31 0xbf9b828e504a282e8c0e2d6cb750ace3c23aba 0x5fd6cb8f1480244b95e45caa098ad6))
(n (l 0x17f370b65c78d341e290048970f8bb0af2a8 0x5fcdc38b5b2159c78d302a83c52009 0x17f28f181c5ad90ace3c2329341ee14520085504ccc8065 0x1478c0e2d6cb750ace3c2329341e605c28a4010aa0999910cad5a2e897 0xd794712b181c5ad96ea159c784652683cc0be91480215413332219519356 0x5fcdc14712b181c5ad96ea159c7846526685078807d2c84522a8 0x5fca3b7544ce3c668a404283dc386546033c929ed52cd409400f 0xb642b38f08c290109254263b118296) (l 0x35e51dbaa85042e1d098cf24a1954b45f4603b4ae80f 0x5fca3ad96ea159c78461480850738970e60509b56 0xe34bf9b88c0b642b38f 0xd785812e06876833 0x1477168481081a00ca4cd8c0789e33c9880f 0x1af28eb3c2c0971a60694b033 0x16017f370e2d67a1208e020c001a00ca586780f 0x28ee2c2c2a1244038028cb) (l 0x38d35e51dc5acf0b083834847882084c0863 0x1af28eb3c040cf0a6ad55300f 0x1c697f370e2d678cd0a81615420e12625c23180 0xd7947716b4c6685402a6c49a820 0x716b3c9285808c60410863 0x5fe21947282e2d67ad519a2903288f41c495c3a13 0x1c697f5aa3345220f 0x2b8a00483482c925) (l 0x2fe51e3038b5b215c4f20f140a5d6a047 0xbfad90ae83dc78463021646709755022899926 0x38b08c6042caa9 0x28e15c66858 0x17f8c0e2d6cb750ae165c784641e3381a897 0x1b82f6e3d070ce 0xdd42b85908c84c93125 0xbf94728b181ba8575741651804641c33d19213) (l 0x3711806680e41c25cc09b1550238758ce 0x38d2fe6e2302d9 0x110d1eb8f0ac11c2c0546da6ac670d2 0x47a054c0809 0xa38957168f4f6a931a60542c2ba 0x38d2fe6e230321526119a1858 0xe34bf94747a15866847 0xa3a3d0ac3340a809) (l 0xa389c01449020047 0x71a5fcdc460 0xe3630aba08e2814ba1350ab64690a5 0x230aba08e8056c896 0x71b1842398124a088ac15e44823169809 0x53097302570ac2240a8228040ce 0x881a0d2 0x1c69478c2ae866ad914aa5c0a809) (l 0x51d5d0a656c334698cf2b856010a93 0xe34bfc6108e1582c82619c07c45ad9 0x71a5fe308470ac1656c8d2 0x2308595b24954bb8f 0x1601418c211c2c84c402495592971cedbd81809 0x38d2fe6e023856 0x71a5fcdc047 0x1471a61696ba0f042ad0f70cf) (l 0x17f28e256308d30b41616ba2441eccd42ad11480215a065 0x1c697f3701596c858 0x8c2ae86982771e194f7293 0x71a51e308d30261582c827568b5d1229341e60568865 0x2ba0ac2906720e 0x46114816067292 0x71a5fcdc056 0x71a5fcdc058))
(n (l 0x38d2fe6e16cb8f 0x38d0ae16553925 0xe34bf9b8 0x2feb6630227 0x38d2feb66300ce 0xcf28e0542b858 0xdc8560b03b00aa96 0x5fcdcb8b7128902b0581d81862e815) (l 0x5fcdcad98c034d6ba0e712e3c2b1330b23b023815 0x17f372b65bac601a6ae8a338f 0x38d2feb66302ba 0x71a5fd6cc60 0x6e56cc615748042c0d2 0x2a4d476009 0x37251dc72d701e1686990219ead11820f 0x71a5fd6c856) (l 0xe34bfad9 0x6e56c1470b0e2d1b87d12c64512c0d 0x17f372b60a38560b0ae9c58ec 0xdcad802a158c0809 0x2fe6e56c1470b0af1c588e3021180440d 0xbf89c5b051c2b858 0x2fe2704f0a05b051c2b8d2 0x71a5fca3c60) (l 0xe34bf947 0x5fd1e0a446e1614b8ec882e2603aea04263cfe861 0x5fd1e0a40cab60a34600b0a5c762ba 0xe34bf8221d8aec57009 0x71a5fc2c29711e6003b02171301d752aa 0x1c697f 0x12428e27004847 0x38d8c051cdc058) (l 0x5f8dc38b0b28f0238355525d4c680f 0x2fce2d1e04719c07d54c552ec6340708d 0x5042c8d270a0205009c04ca0a1dad55ae4691285a 0x1c6c6028e6e16c847 0xe3630147370b65c78211391558729211a334878ce 0xbf1b828ab6409b8f138e2413b56 0x8c0dd62a357 0x38d8c051cdc2d9) (l 0xb28f55400f 0x1601470b28f46981522e23c1700f 0x38d372054d08d233e02222ad635ae3d1c858 0xe3630147 0x71b1816c847 0xbf1b902a39955009 0xe36302d9 0xe36302aa) (l 0x71b18041047 0x71b180078ce 0xe363000f 0x71b180f4047 0x1c6c60 0x38d01e11c691b2 0x38d5b203ca3847 0xbf01531e4d011009) (l 0x38d5b203cdc0cf 0x38d01e118d988f2ece3910116 0xe356c80f 0x71ab64dc047 0x38d5b26e0ff2ba 0xe356c9b8 0x71ab651338f 0x1c6ad9))
(n (l 0x1c69b8 0x38d 0x4600b0b64238d2 0x1608424767b96b1340a83a09f8d2 0x290a38580ac8f49a05402a504591a0 0x3e30147 0x3e3017f 0x7c60) (l 0x2309b84e23480d940 0x11840aaab70a1509f809 0x1184520a65a28046985a28e3386629347a02528034 0x2d60825 0x3c2c1b8 0x8c26e46901b0109c51d385 0x372054c0809 0x3c2c147) (l 0x2308a428caed388e60122351d385 0x372518bf856012b65c2015 0x3665187617f2b8084462d90a860127117 0x1e1607617f042b648bc43 0x461478aacbfad8 0x230a3c138290122010ca5195dad108c168bf0e62803b152809 0x7858 0x7947) (l 0x79b8 0x3c04846 0xf 0x51d60809 0x11a51d60b7544c9b5c2047 0x8d28e6e5a3047 0x1473723b032846 0xb6446947) (l 0x5b2235c2047 0x6c55da6d8b609c9a04d 0x16c88d 0x16c947 0x16c847 0xb6467833 0x2d9 0x375) (l 0x2758287c85a6c 0x1c282737087ca08b3 0xce 0xd2 0x96 0x139b9 0x9d55a351b07f0620324e49c02604a 0x13b8a) (l 0x27 0x46 0x227 0x1b9 0x2c0 0x23c 0x58 0x147) (l 0x2d6 0x460 0x384 0x2aa 0 0 0 0)))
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
(n (l 0x4006007c60d6850186403cb605b09ee43379a0812052c27fc4915e1e048fc462c1598a0d14f6ad782a0aa0400753d5f8cb650559a08f051457827ecf62b61028248521761146780e27cee348027dc5103201c3515ae99c33434d00712325f8c078c1b70a2b048302067883490d4ad6468abeb06d5100695aa8694682028e0286 0xc1a4893be29f04053c6181fef7a021b000334917ce2988bb2880705059643343876054c211c178c14c45d83c60f8ac87d8a5b8014f5159860906040c1bd5185251242fbe88036afacd24352069045e01671a90808f0b3ed658a0d158b063e2006dc103837601620281b9050d88b006d5e300028eb6003aa8a006e04050386c41 0x9015f2ecb793e4a8c08be37aa30a9f968a38a4a249271a05ba8d04102490910d64c410824007d1982b0284c38ac0bb71340b6d1445a16d2f2844ecb2f02b6520c316649802aeb551cc230ed1767259a08401e44e989186584c480f192d201440c8830627d906aac48699c804bce3d911b141e7abbccd440706a4aeff90f18716 0x70a02e61476f318c14b4450ce1b294b451dc08f6016f24c69ddf2c1838de10a393628dcdd2e300dc640081d10de85198517847d82fe7b3ce7981456144e1d005ac288cf9a143e49839a1c90c801162046d843b0850a1b1b081801cf856bb28c0a17015f06791ab8f4622a0c006010ec2e1e8f30059d6fa35d2f0170058ca527c 0x4a6a0952f40c81522e094b952988940087d97a41002610a5d09f5405dc022e757321486b950948b000f8488da43b208d2f466b2d803040278a21290aa020000fa21b106800e34b910147b103802949036020001032e35e802446d208d0eaa530892941802194028fc736c081cbb238572e240151d0acb85520499b319e24c229 0x3f8902c5256615886402b3bad0ecba90dea543f694a4ee1fa40e06a4a862974a959e604a7a300cfa64033710946f0150940083693ec87655982c29819d66be14e29814960c9b222e0940910ec8db45510a00c1318f3d40071e7a89501000cf1d8291cfcaa50c1bf0a8a3440a57a47dd735a9e828413a0990e78e14e419655077 0x227069013ed90a91ec828cf1ba0c8060798f081c401b7c779b007940301a2a4ae37f9114258f98c7903143faaf314ae030643005fd4b142c7842e15144005298527aea575a02f617037a11f70fb870529000c2b9580104845f8491a30018ac361010060b1069628bb10002283c20d0df15040e200c1037c1dd4ac2a985605096 0x8dc4296c510325e29c3030124b003160a9630a6024bc1006c18048adf45f9804bf09765180cc6a58a149500254501876d01e5030c0be2b5f8a92258cf0205dc806000a29919f05253e6a8a2cc7940c2885f5ec002b6284b01a2a499e0003e177abb9646ffa7cd5144010e24c7ed168679752bb5305ba0c8361010085145f8a0) (l 0xb6e410186383f06ea0286c2062ae8be598f60aa20280a0963442fbc3633c0007d322530a30298d661fada22aa9565031544c601b500a129c52f9f3e0c0651484d15891ba4beabe2b959792c2bb291d6116e30018f1276415550315441c13e08c6ab54d0d8ecfd61440c80f11d73606b2c368b81801a20257c02838250118498f 0xa188b0012209905095a415a56541036d5d08aa21401826020090788001f954a263a0fb2e025e91f758f3da0047b56d8150550065ea9e005000de898c2b0ace0d681e4001c00a675304cf6a17c3610160907a4bb392c223ca0618e316093b01f66dfd14049f5de681b57d729f110400c98141bc820590048bb0038e3160528021 0x48803f018292280079b5be629d1454c284ad209d04caca2b2a08307d2040839182f654d616ab39660e04ae260fa4081060fd7b28aca820ada0706f2029180dd47f05e05a87b502252b1a811b414d76020863c78837016534001180340180b51bea034350036829aec04107806d603048084032eb406c0160846386da0b1304a 0x8ae0f4b2627c0c83822e09439f6067d1905398040e88425a0b01041e429585e85e2d4950c52d2046f3f61660d80240229bc29ad817ec01c33c0284b0fe0bc950c52cc1b00481810da03601103361cb188a6a80d5807eb0c3c0601ff8f1e20dc058f1c901a00037c030183db6acc1b00c85cace1b040b6f86fa36d6dc040550c4 0x90be501a302533a8bb39ef1584c60e1429fc9f0a202666012f7a0c115c7b56d8150550065e898c0a7b2b0ace0504cdc00b82fbc8bd931f7c2f0c3200def820c51b0198bb2f7404ecfad0ac086c00690f48bf7b28046c02c917c4f882c9a4b16104c718a3dc40a84ade258a774ac84017a071042b1430cb51eb12814404ccc060 0xa59f5a15810d80a3a08f62a3ca5a8153e680d783242a2c4507401ab5d89fc503295992000018b3071255d7558a870201f1068229196f8a826abde01d1b338069c10a01bd7617c2ffeca005a90b9ac8a6480d0df0ad75415981506958aba2376003e0384040a62e002aea2336bb0be006790405f693e1c8dc8d96c62fa4573705 0xbc8e356702d5f115ff899e015652f252b23af8aee340dac2b08b7456246f721104f880a00a054d9604afa152ea29e9e502410421cb5791c88e352d054982d5f104bd80db12366d21a90ec81a412234940a9fb503a0c901b34ac540cf2f25a00b19fc401bdab6c0a82a8032f54142f44c61e00629584e02c80ccb38bb009d9b5a 0xc0c23b7ef0e9dd458aa31c88fefc582b006d8658701189f15357e21b1680d81ac138b9825000041680d80d83594e0f82a4007c782a7c256a1f7581c1f5338ca86c3b3358c606c36761b459ca80dd81240ca705b0f82a4283802f9462cc3f5b445552aca062a898c000a28b1041d560079b1f18292fd0441f4403304021d81b72) (l 0x41e803344213a4b003c8263834562c0e02313e2a6afc4362d01b0358b9f8ed01b0358360f853801bc001b03587e0961ba80a06c10c0e020099e803201fd86d1718002ab27eb821497440db770e0653003866680a20a4073221447b92400790315e00000de340ab30aaf0aab06688fd8aa72c434d0fc800028037e24964162105 0x436de08057f55699beb1277c9f10051e2506103d27b4c78012d3e0df58369760e597c3912c40500509611c0d8de043670c632a3666b0125863f23e14e055b95e5e80327f780058b09944019f3e9910eadfbca60b0a3610300adaecbf55458e5b185551c8a88094e1420b4e028a17c818b15d8ad7516396722078511720004af0 0x3f80001c00c6302a07f5ef36c600aff5a1945dfc844050da8e006b4090be1b01e92ec3eb7f90f29620c31c62c120080062460258f002410f4029001ed2d398e02e0803684a736dc8a0580600180b000090fafde0fa98c068942101c26d4a605f0d80f49767259f58f29638b0ebd97de0c31c0041978214500073eb060a90a500 0x3fabfd600b6c145dfcb430a02202c1446b4e01fe57ea4cc00fa606d6182001453c2486e02c1e415bbe0b6017c360bb2f758121cf881e9144e10a2098a31c1a2b160444241c050008194aca79661575ec00a1fc17871202371338146390625892eae32072c1a060e0904024b20ae5431418806bb1aafec904c7010ac50712038e 0xca564440306a0d0396df25601d700007139190a92c0d46c2281606323365952d01d30b88880615fd55947c2007d948eba4d765182f82b0d840413e6e4100d96c62fa5b82f945100e79c328b78930e1e542b04020389118c7bcf58de01f41501e4072d2632a28e86a5133f840077bd15cb203eaf781a2080c61720318c0a8f78 0x26767b6c98d92fbe6be6be6b13f64b6c96d92bb25364a6cf5ddf5893b22378d701701623ecf4d927b13b6276e8ae8ae8ac24d925b0376066c0cd819b137626ec0bd9e7b027604ecf2d9e3b133781781781648ec91df15f159e1b3bf6776cedd88db0876766c87d96c94c22411a09914439901db10291002008d04c89380a5294 0xaf31a485779f742bac2b9c2b8c2b7c2b6c2b5c2b4c2b3c2b2c2b1c2b0c2afc06ac05ec2aecfd7e57e574d74d74d650eca1df25f259f5b2836506c9fd93fb14b6296c9ed93db27764eec9cd8a3b0236046c9bd81db8eb8ebeebc2b26b7d57d57d57d17d17d16486cf9d8a1b08b7e17e1612ec25d847b08f67c6cf7d815ba4ba4b 0x90ba30b9f0b9b0ec85cb85c981a42e3cb1a1716bbd05285c385c180b985bf85bd80d185bb94b4060c2dcca52b793e685b785b585b385b18da42d7c2d6c2d5c35216a6169ebb90b4b7a4168e1686167e1676166e1666165e1656164e1646163eb85018b3ec858d858b85898587b014fda1616034e160e160615fe0910afb0af70) (l 0x910c3f0c3b7c4186eb40a721866185e185602ae184eb590f48611afa57ba3410c1f63834562c1836182e18260990c0f0c0b0c070c0362817fe53d0bfb0bf70bf30bef01470beb0be70be30bdf01430bdb63c17ae17a61e50bcf04e85e585e382142f0c06fc72203be5590bbf2a881b42eec2edd00a1766175e1756174e030e80 0xcf73fc8679aec57fa19de03ae19d602fe19cea20338c337c336c335c334c333c332c331c330c32fc32ec32dc32cd71a195e1956194e1946f40054c327c326c325c324c323c322c321c320def00dba560c7f0c7b0c770c732ae80e3863780f3863586339f04318c317c3a2a28052c316c315c314c313c078d6aa1896188e18865 0x86c786f50320a13e480e99514362c361c360c16a1afe5613f086bdbcc5181aee1ae65d835bd8221ad61ace8390d630d5f01970d5b0d570d536c051d0d4f1b886a586a386a1869fae5406ec34ecaaa033e1a6e5795e086999ef434bd030695869386918db405dc347ca921a367f10d170d130d0f01eb0d0b0d070d030cff0cfb0 0x6328406495e2424e91a864f6583d0a1e6120d0dd312df1c00e0c6a2cabcc2094858b40c10a6373d0903209c288073e460aa5c0dcb1d01b8e1b86579464591535d10f41496cda857e1223690ec8234132e6bb00a0aa664c06df85b50cb68941248a9e8be32087881b761b6e1b661b5e1b561b4e1b4608d0d9f0d9b0d970d932b4 0xbfcc1bbe76852052d81f7460133607cc8d7e088dc4b1af88b2208c0cdb8dfe17e40735390d45fd42d4b3b865ad6e22bd807eb83d01feb9aab48234113da6a7a09d0d1e0078eaad3aae4a290ad31cc6b1cfd9753a8052812a4bf8ddb5ac03de6f9ce7564d442acab24b183e238852959d80199cab51bae84100c1eb0eb0ad211e 0x2b1d12d0ac9858040666140441cb04508a120061695000d13cac2c3e88e8473a0d040a7a1e33cc4c636290b129c530adc16324a160101998503002066f000298e880eda1402c288c6a85082bf69159a1803f6210d231e01ff2c5a0de21a1803fe03f62cda414446b80b195d12f0643a264ca21c821bcc4000067c0f38040a615 0x959850b0082c07ad303e60ecdd0837d28ecb1b108803de8093eebda54000814a00815fa201be60ad78c188816c731ac2c46da948550c414434cdc4b1a65d46f786f599a5f88aff8de72d0a3a28c1f11c4294acc6671e029efc80cc5e165e2c5852a11501a8415e60307ac24d8568103b074bd3064b2a0e0378d59895e8816759 0x74a59dd1655a9c885255431508d51b551952c55c54f855c9c46873594280a2af6328065604352302c6be84286215ea09ca8837dcaebfc4f6811b074d6b2284b03be0e0bd04633596c1d52782e7d875f89e423029ca6238cea72f20b220000302b753d0508235441564fd78f292c107a05cd42b5d17456b57dd29677579516551) (l 0x561354905e1d4acb2114a484963494c6fda328800fda36a010ad1082500620a40cbacca92442826166108564c456b070ce2d243f82f00c2cea422845102a1258d2538ca2046d4f8541bc35407ff9046fc6253891aae33adcbbb0960140d8cf2f060005152d89e212c5f5f208dfc60883c625988110504832c2be832a906a2bcb 0x14022ae10201d280012448cf806585aa2071a946a0e6312724216640620a40cbd24885858095f8085c4bf8e133145a905210c842cc870783ff2a954e5651692442c20be62001e03b0f855c9faa83786a8705a144381c1e7a7ea21de6ca28e03524109845f041ef9837fc800780ec009f0a7ea81ee2e28f8a46aad5e7ca84db67 0x58bfab24ac5003447e54304a6c18156015bc1d4b519700cd88be6f26782aec54d819b0546657d20408307ebaecaa7ab291d60cb8e5ab29fac284dc7eec7d9358abbac1e8274003ab48264b7aae4aba2aa760208443e595e1652d2a800040b12ad0ad3aa94ac6a8300e949c56ad57751d5473550c32c628045c0e8a0418f51f14 0xe1f29284800803e660941605299250afc0f18d805082756523ad594396416556c1a8205f94df431056d84e9b876b15fad6bf61542c47507ad7f53f8c0ad381ed61294ac2f431056db02a260d8021b7a4059680420f68d802c245e541fc6054d80e1b02c628070260385d96ca475807e2964a302c70b80a31c8312c481a1d42 0xc2580000a222fc18aca7c1a8511d56355a558e50d9428527551b552d45631ea0419551a3d435d94a2f6b157751bd7c8237e19600392ab1815df69547f51d147551d9442c229beb0b40817d55f94294c1ab58abba84e8037b40ee0e74cba8180d185253537c6095674160062fea6e28b8510320e012894163442a1d900ce13ef3 0x5775289c1119bc06c98815c38b5a12a41ad4e6350b61415472571091010de641c5e0a98623bfd083003895082442b0e20d001c1ad4b8080e03a812a19249e6c8aa8aad33822b1765449c7159a750c15c20d6a891915028100000e270e4a491238a87c1a85048acaa8abc1158117821f03aa7524e8388cf963d4fada659885586 0x44e6495935f3079aec0cc2271500307f5af022524e865160fa8580a02223a0e4ad10f0246b4a8a8d42bb4b08e4a49100790d0070c48f730e4b30e42902f1e641d8871989279ad0855118b08e4a897ad83ad1980ad425e84011191ad2861a8a202619006fc800900750257c8237ea2a97ce18ae08ac0cb573c663e55953eb6b1 0xd03e2190caa8cc00a36a2e1a8511d4c319171b2aa01228f9825aaf639422af071b82e504f45da84adfa5c202e9418236a23abe58e563154b506014293aa116abe63610cd775571dac5019d9452c54cb5da0201281261ba7fd14aa0fab26a450a20647cc06fa09e6482d8412280a199c84a0190705e0aef469e462e1ff5b00bef) (l 0x401000c19941d44008cca362c5c6c1432c8651c7e31fd0250014115bea000b6c028da358fcaffab8c3740aa950adf1de7649350180d08251cdc2251b570f4716680ae012a38a8f0a37a8eea32197504181a9c8586a559f56f8a828590ac00c080eea3b2900af9ade176ae8bf301523d8b4ba4c1c7615f603114114338d62d181 0xb121ee309d42c1e6451c31e94963e6d828a40029aa1a011980050c10caa030be360ab3ae847a51254775199c6229844e15b90ea3e28faa3f2b46190dbf18db456015bac11dfe639970056c23a8c41c946854c575276a0300010851a1472187255a90c443556a70c1f104516c11786a110a4ca902a0320f4287cb87c036a88ca2 0x303cc69504761cae1ca61c9ea50000a4da9aa51ec487081054a0c0063d03b9050fb02a36202370feb5e145e86220f04541582f2930aa4284ea39ae0569f10858228e18f4a4b1f36c14a552a14bef10d42058921c960190ba0a94723854050c4552811018a00175e1e015839ae05be3bc00149850180d10871980d2e86b0a947 0x1ae2a87318b653804f340640afc9a52094895047e5ad0240115200c492903144e20660245854f3289d2430c3301022b809a92449556b2976d67a5004dab71e9713424aca5918490b421544607a5227c160f03cc922c6d203401cd46551dd40f571be184002820a397c2e3340caa396c0009f556b040a8a826b6d01202054d400 0xa7000c8128513808173554556c4512fb410d422f1676aeb8e774a58253286af7bc00b0093c391c329b6092c4121ce6040022886a298d8b6c31641190b46b50d8570c882a8bca6c7c24048e1bd4fbd82430cc1cdefa8072808a39ad6e028d93018834aa78529d98eea37aad7f170d871cce84839a8dea242944e3628453d53180 0x947561a3195f7343b60094c1138e637a865ab58d8a1c2000099d1e1a955d956d47f034630812d9dca5210285ac7751bd4741b43b60a506a0845adc864098c097c37aef4c5d0501a8f61e6053e37ac7827d7dac384667825b0501a8f61e6053e7eec6f51cfe3f371e046527d4384095c39acb81cf65a1c77529b62d6ccc75214a 0xe1c858debba2e01d405d5c32b94220106951b14231bd7b3cd809ad4f0620a8fb0e1bd836ba9039a8d2a36074787459325467cfed90c86a14ea621c6f78c1243a2190e6b6f07438a0529f61606f511d5c3011663040001675179419f2554435521432045e001f2020c696f454549f52997da086af90000203f8772948f400fba1 0x61a2b06a0f15e1109575060402c36813784a52014020b0f31d54d3520b31da0cca76ad8818120002631bd4023a7c34a8e9b0cca0d8e0dea881c6740c175205434873f1d2e2a80836e18800fc060a804d67b1f80620e6a34ae6c19941b1c1bd51038ce3a4d8d639f9ffb94816205d4aa18803dc539814a044040a7aa858ecb008) (l 0x228ea70a1e09dc3afa9aa1c204e628d472478c0c380c8b330463358eaa42d6e0e0af908a41c064531823029de6828d4751872ad75115f755d558500853297ca84a8047b51cd47e505d5b756d1598507925636a8fcab579129575060412976b4b3e80daaaa0894ac28042654be536df28152ae37b75b70a23ab08a562b46552fc 0x594eb3421c41c04627cc8aa69aaff42a844bc894ad2ab6a010a9530550c5fcd532b55bb5f8c3756194023fa930fd0372e250f550c3818c1198e2df98dadf0352aa6a27a8c00554faec82aea3e2f447f5659597520548450d9585536fdba57f5356a3aadf90a6066a2007ac13d875a50d4ec4935780908152094f31d147f5dd0c 0xd55651ad5c1508d530a0e020b45f01f55554ef4cd07d437a902a41aac05bd67404f6b7850a8e4a89a8f0ab72a81698eb710c1d66ce1520815cc8e8a4328e0a88a814b8e20a766333408c4901c04004af5306b5b784520e033a98c11814ef3443a95951d5ef684678701189f1534d570c263fd8562a1ee37a8eaa882a3be53a8e 0x81e51b5144be1663390cab82120000af52a360026a090c490580055c3290f98ebf189e3d002e16091380025ae6c0e2b0f2c494d459d05870d6143aec9fa818f8f21cfcad5265ebade00abbb880403750a105a1695c0427540be040b7ea1cf1d43af802a0c2d458e5b6ce080062f0aaaa8a0a5aa86463540ff1fd51b568cb252a 0x3862a0a4028730ae5daa04aa6a804db14f21f42a1c3da8e00a43e6090015060cf2912a41a9b7e897f60f0201b0d102449545bd8102ab6a128e2a3b1d4f1c36400a0c73244946b41405a5701540be02400541833ca44a9b7e03ed71403ba36e3b0c54ec4e31aa41aac28a25295445755540cf78c0354013f873f0054a551f55ea 0xc14981c54f810a824a9529c0262e0f95141f98a2a31857e1926a032a582b57e063c942b44a49d9007845a11839334382a092960b640147857500961ae4ac845285f034076372828f03c1da663bc9331894025f2252c2ab1283023146239f8d5314543e56354b6568cb45019cb355595c256395520a2c0b0767890f1d966cd69e 0x6f2351188c4642b2043d28aab9d1f0090c790e7e0800601fe0006631ce161c30400015e51b00929b5b0ae5928eca52a918a3e2a2ca8bafe6a98a2a8ef8d8a3e2912a3619e55b04028eeb0ee70e9f9e0024660a7c462df88771bd60b9b6e7c7a57a80a6c3b7d8fa1391021db61dae052e040092cb0aac4a3439140e55a84902a6 0x5a3c32270423bec3bdc000779b2159021e94555ce8f804863c873f0180cb8201dde14d7584ea5e2b1c05462af6382f00239206a1d200846228bd902e280773a8b3acb87efd40155472db6740f63608d46200f740b6156cacdb1ae566d80726b6cb3d40155472ebac2752f158e00414b205c500ee751675970fdf05462af6361b) (l 0x865021521523553f5138ca29042414a2726d5c8568c2354c2c614a16445a8f072cc5cd10c040420e740202c320fb9fc11ac075299516524d450026a8a22e0f0302a72e4904d98c1c0d9a8941e06328cc3c11a647ac8d6448c7f01557031eac72a28a48a88840d40205ca1604e38608a946a4529041d9402c5acd01554ae51dfe 0x89f70df41a283fce6a1ce878d87a0006cd478b8642dab0341a012d8584b147899be2a0a1642b0be645806041e2083fa1a06409205d50ed1f5e4a878787a06870bb694dc09577c5501e14283801ad15c1856215f73e2c340cc0d10fa89c546fd900cc0d17c58fa89c53c524818551b7861648905d8f0b30ae452ad6e69828a5f0 0xfae06c149c55054a27100790205890f04a40bc77106aa055e3415507007005565c91c831894025f34cd6557853163588d0ebeb81b053ce024ea924a49a8f1f2e494c18c46543804a88255e8a7014d8e062d44a0e6a33799ab319a76c00c55c08818a526149f56eb36dc8552415c67089d5208eda3885dca56595955fcdd31121 0x1b61a3930b137888117614b8f4a8da9b6ed1918a0638468eb8e5536c94cf53a57680804a04982424958347d524522573c6504082770ebe892ed55e5891374b598bbb3355001a63fa818a1e2188b81cad8a52616d3808fea0aac72213f1e4e24947b5dc80adc3fa928a8faa3be3c8cb92c3118c4a09f070264159874f34e2343a 0xee1615ecce70c91ea8db814a04016505d422896e986418c565651406f2084ea924a3c1c30b09221e463788452896191d318a16a7821e00628085c0682930a47a05761e5e1e5670d73443010018a5721e55407802c001300e741b2e1482c02bb1e0878018a021701a0a033910a922818a698bdb5c01603653355117ccd07dfd84 0xca05291eb10a059570405b05a517f24236221c0600879f830416334387eb05fddf089e51e95a05b6968113bdf03cec78ab08c317046624c15c2012503ebc350273505f52976d6782bf44aa184921f370c061e28540c6ae00a40f0ae22e899a518d5a0198141c10e84b1a97cf0aa3eb1e6e9a82faed81e668796864502c555c4d 0x21559449f10890bcdf2c100233087827f433001faaca0cbd506d540c02c32da80006804b6972b60adf322c56033ede2e4688f58326814bf768cb05469c623d2930a8da8244e64ca701e42b878ab0bbed1e09480c6a3d3c472ee41e963189f3700e0be503e8705dc03d1c6308e51e860e0333cb582af13cac02a37ea1b20699a 0x9a824b93a0012d05d523d5635005482550d115d904a04a07a87ab8c6116b1320e0333cc666ac448d35c03d4c1626370c00028730ae6828a43200de271e2088e2106238c04966841aa9a058000f0222c015058e671709417a1a87b78cc00816a517910a922833e5828fca4a2934a50a908a8fafdcc8930ce1a0e84003342486e))
(n (l 0x9c1687ce00b3c0b2c69825e0adcb92dc86313e0e00c8bba1ec63f1c7af873f045e48bdb86924165c2a8660c401eeb5217548f50054825b600b5c30ec8b7363ed8114e5138cc00aeea24b884031460dae6886002a351764060ed4083ee01fec3782d365293e5c80e0381522ea87ad88af059ece00b2c190b809cca10e9e1dafd0 0x16d952120a0128feae309554814f24a9ca805a920a41093523551d788d0ebeb802f44ea8f6a3c0855ca908403557005ea161f4a4caa38b0928bd53887c6372d5a3fcd9655e5059b31884ec8251c0251ba50f519aa3d9c69b16b3003a5a50221e0216a2aec5219006fecb8890e58e6a312d30182817850933a05870f2056a3215 0x3f939084509a8494a6a511956e94203c452807a908aac0bc197ca252cd41176eb26d40656e15c856bd403158a181027d494525549652015002200354622e072b858c5a9f4a4cac24ea49d1e814c2296581f2b63016f83c4a1548bfab8de49a928a0b7ca908a5495486548151df88d0ebeb80224d8a82b30e9e4eab75944e08ec 0x81999dea87a923f59e5687bbb840f73098080751bf53bd5bb512126066f07521eaf107b79bb533dd105cc5c0082b4c04bc7b593875389d15ac86500b88a7f05e4e44d165402eb02e707c85617c2ffc915225408520d5ce568dbad99574c5a566151f528d4b452715ba53b954a2278d0171a2841822758ca8f07501c506e1a814 0x5405e6970b42069490521946a2a44ad4655231526550dd1566d59c5140732000dfab7aa78a840400f56092d5800910a1105768e7a4aa932ba0acdaba62e2b34a52a87e96a022a5828bc82b2d549d52916284e117a41825244ea833a80e00a0e43f82f084509ac55634140732e200bbd6c2ac41587ead80388252c0111d6070c0 0x22b140c81c3cb149841801480e212471425558571b534c08158155b54205fe13a0ac3cc0e522549a5620e424c0d2ad0124025a80b1b38b0794e665459842a926a35014574149755a9d2e5447c9c527549e50894caa5a8d4188290c944a3928bc11dba8ad1fe6cfaba63029059e5aa81509159f0720a01ef6140482120405d50 0xc90576154652815e2014080050960bc00d8a4a86654be5642250ab2a14820a6ac5b02755adf6815a32694465420910ac388340070935101d2005400e58a4c20c480e2124714255410de6405f6067c060f830a0640c2fbd585ea18ab4cac840a9d056372adbab07c968978f7f02f72f6b1140a00a0407e56bc248781c21d49480 0x8db8b5822a0bfc0129d7bac9afb6156031404023419c488d51f1626bc7c3852f505433d9b466c793caecaba632a9a5a351091eb234492910a3c04238aa7ca8040a0e4789952041e490637834a3dafcc995a0fbac9af5a5eac0e40fd235910a4928e4ca924831bc42034a306ff3619c0a0bc82b68d4be52994995a0fbac9af0bd) (l 0x4152f8c525442cb12040ae529549244aac18a68116b1420c18ca5f51d40707f0935008141c82f2ac7f00fd235db050c7c78ea340a7f050558fe01fa5f14448624b404d4226c3982a51a952a962b5beedab46e98cea796954181812311092d05ac12505fe8750a005de000e329f4a09a0e630f534c23542154bd42251092d2294 0x2de6802c7e308b18847c6a01c2ac77c2fcaa811aab5fc42aac35058dd0458570385df154004f5f911aa262982458f9315c07903070b7b5adc0229915862b6232617b85468c1970a572a17c27d4a7550c1d52894d8f26d53652bd55450483030655320ba634aa25dd569d5a8570cea215b10afa8e247526a286acfa8a5a0506d5 0x3562152d61fa0980e07244a87cd82003133a403706268950a003803045fdc058a8eca50ac98698c82ad6e011d941878185a2a43b2dc40386cb81a21011fae0b385bb2010c5b2eff6c2eae8504c65a90208ca4cf8286e1420380a603e5c570ac10092230c3c52481d9553ff590c264016783e81e4392dba924340640317740ae0 0x804124c28a01715ab51a95aa57814362fca0107265e8720028398c6d4b9a9aaa682912a5228043fd4060c4bf5299482124ab9299ea442bbcb972cb80501404024d1208ea32070f38424b50c2baea96a415026031f0a00008317f401bb4c09d418da5a0e0ac52aeca0aae4e8a55ecc42514900c5c3928380ed350488b15f95502 0xb6fce80c9d3a0414eaac658e540c0a034c15080819188c53f5c63dcb45d960859821cfc7d5aa40fa70b5ad58401f461d7caa543fc9344aa8d84dd4c35065662e2948db865dae87cf8d2522d55bf7855bad7551ad5ab570c500baad62cd03314000b40d9c707210668198a24be7451d67400c5fd4ce588c0660aa62a39ae8a452 0x299aade2e108005c4050ce1624661f75ab0803d2ed4290202d45916a5f17656d9f2a1a4a093c153ac28a35eccab500e3a875f0854915cc53028cf5ce93509239036217b00048af2033d49b59a96f04a701866aef45f94f31b50e5adc8a6522d4d256e3c1211289499524d06532b54b50072c68f1d141465c5a91d4000c023355 0xd7e55fd41e0241016980e4060ea79b836a148295464d8980483d2830f030b454b2e06884047eb82ce16ec804316cbbf43368507d9a1f43ebc56ec27713196a408252933f19db0751c06d4290090a1f05048afc581433d476518b40b708b1010b897f0c1d030699d16f40000376f176a3840f9400366a9bad584022d4be2eca29 0xff0b267c521019256e5c0a120a112656136409da80c691582509632eda2c2bd8ebe576d81502b663f815b31bc3247a8a079546f53654d7554d85f6bd5a3fcd7951855b05065678d49752a14404f116a708046a81404c902a806545a4d00654ce524d5bc798667a0aa562ca02394c0a452715b9f0001b0722a648a8009401b21a) (l 0x2c819b866d930fd84ea822b0d827d4da1e680e4ec25551d70084c0aa550ca270d14ad51c56d407ead6f868a4a22084caad5e6b039492014984450d54dadf32bf79921f8e29d49f507546a2be8424923454199872d1271f861f7e3e83eec0cbc1aba058280683c29a2b31000b006e4218b3e2427257a9b0a3edc4bfacaa4cecbf 0x8b996abf29b6a1937149453e0332b6aad1bd4abd260d014e31a991cb68391900a00a8ce234023f2400e158574e8a62b94a0901e086a58abd0a392b64a322b66ac42b4eacfa8045d141215ea799c58c060914aaf12bcaa9fa958a4aa951b0393b0f344aa97018001670202806f12afab1f9619b62e6f2a14ea090af50393a1646 0xc18034248001ce56114a2740bfcbc6b25fc1418141e8962040388ac249151ce5060cd1b800c988343800e404ffe6289ef6014df533d57f52cd55acb45719c024aa9f07ad5a337147556d546756d94426eaaf4a2b46aafb48f04fad069125550b50d8390002463c1aaaf900006c1c801501c05557958951688a0020e8ada2be64 0x89d023a81c24001cb0480982a419d812f8d95219100a43a27dc7853d931aaf6ab6eaa91b851a8c12828cb0afa0d84b000014e0d8a5060552ba0ae7aaeaa513940a557c217b40a0e2b100a0401584922a206cc2b9ca0d09200073958450f7c181ea81a04040db812484e6211099a3700193109ff62d46870bb6397814248442e0 0x8aa6dabe40001b0720c54071688a3200a0fa8146cd8f02d4b851cac8ac7a8041355bacb9f20af8a21249b8b51671298ee552b463d2b74a6d2b73e08eca23629c2ac22b0aa91fcc2fd806af82b76b153ab4a6d0f340727613eaa18244ab067e5f12483e02805a65e8b30d1643dea3da8d6add2b72a72abd59c0a51a952aa1acb 0x2955521a6a5d2966a0aed0875194075159150204e9ab12a79830050b119c1244e81020a943612c0000511170d84b1dc0140a96540ac2fff8363d468735149a52d948555054f83d8a6f28fcf1ace27a9beaaf2be40001b0720c45a2281402029b6a090d1e18250965c2b1ea390083903630788134a5b242d3c150b41d4479d63c 0x47f388156e07960926ac1a181e5d412d4b852e55bc51e959456414dbf9886da8d1b5f1569f135442092d947f196455abca552ad5455008415f14428eb96ca100179890666b3c174b2e0af554950092a52ad4ef828d1e3f7c7129bcb10b8f8a6e28d8ac22a45bb56e950ed8cfb43760b6c7ed87eb87e99e35233359e2a0044af5 0x379418da22d6a51a1f3a3e0a70aab2a732ad1f9a20fd4944410a453c3fea1c7b3c69024e2554d6af08974af5644a9704904805ae3493c150b513b3c592f88b60a05902d1f20000d8390501cc89643907ff8361a4068e0983fec3fdc3fccc77b4ea6af8c79303821be0a3d2b1ea2cb81c1fde668283ea5b48b112a87f589f71ed) (l 0x512fe4c0e34ea2cb964ac80d22809b55f1456b364b722057f606cf6bf90f800e7ec2a156e4257c906c12030c345902cf87285066aa2d50e1546241a04000049afd07af961b260480c2280801839448019b8c243acb06c7833b207e21a073a00e0b2e3da9ec8b5544be432e94aa52ad54456f147a563d61364157556bd51df7ab 0xc45929c5965b38ad83cd6809d8502e588b55202e43f63000203534247ccafdc662d6572a94ac2ba38f116f56404df50b39221412809853024061069e201ecb079bdea182804e30ea2c7603ed8d5187645bb048d346df9c48058d2034710070c584c281790094e712914e3932444da834b664881558506c2cfe5ce87bd5bc51e9 0x5c81ab951f2a140e1c687e5952761e68a052e03019c09ea25a978e2e6cb25203e0385d2930260a19b6e0d4cf9860b5018288a804dd8e6a901b0da8b557c14e653855b8f1a3c3956a0dafc2caed934a050c209be0a4cb815b31bc36318a000720a07c147a50abce2c2fd8688a80430d065aab3aa61a8049a260b7243fd432e948 0xa817ca6a2990a7b297ea998828f759ba3bd1e89b807ea46a884d0971098446a9c8b1826e19ba0fd48d506befcb1b910231f400fc0a0828e051f10c41057132f94a2f27d4d350ed080a5965aa97ab3c01204ca4ba8bd035b030349422061b5b555c55814a953a54055fcda305b6080b831ca2628241805528046c1e64c04ad644 0xb4985eb89980a7d19c4668020007e440cd1925887d210840bc7ca8c51328f457b2d09710984472a36e0410a3a0b9733943d789884a5b288bfa10f8440ad970143842650c581428d6b5419f362067501a168a409c0d9de9832f9d0200b6a893384332a21baeb10549f548ec2daacb2c65dc10aa4126ace7e80cd520d406c63dfc 0x41cea10a904b1b844c2af000502cf487815fe882f8596c22cf5372f9e2208e369484676b3a4410c12a903f103b20eac82830269036b1b0972dba2cea4b286ca8d3846a290fb51c967a0000854fb449298684b884c239961a4608fa1d2a712bc408084821563d400140a09884a153e4640dc99886a7bac45b56a5fb9aaa64aac6 0x1bd81bb9ca4682b0691bc0540480719a1f820be2385f3b52a133906585888a29aeaa90f9510d49152cb25d4425a4f131a818a996ba0a12141b98fa138a33473a9d8a0e3404416c415c0dbc7f059f2557fe72000050a800a7a43c0afc9b5a20b2cc153594ca50c14a82679fa20a6209ecf9036f03839d469d920a10a846bff1f 0xa07f8aaa7ba105060cdd106b3e0f900710a1f284c08403dfe2da7502918a1010404ab2ed5d252a948a29eea43d824054083384299a2caa90fb5111445524d4bef0657f2f133654b2c6a066a66a932a0914d47e4418c7ca61566c42804231409fc39f9d42651e88b95aeb1300a0204e814f6d57522ce3d82405402299e90481a3) (l 0xccf7423541b09e421acab07160093a94216ca1f34a70c728a02ec038070e4e54f27cf00401a5a3453922d4360d82115529ca8d0ec327285601c19e6239e2a28fc84272810d394730560837be443079888eccb72a54bb51156b2cb3717c62e6c1f806fe2ed4141228901503d7c2a01c6c55165545493558d7424883972aa9a888 0x3941af6560d2554340280994317900ae3cc2b0e5237441fd152ba0c82121f88137906f00568881f441ec901901c0a3647ef967b2e574813e8f272ed41c99855a301c78d21c0a364356c0144f220eecab2cf7a1a2752842d943e45feb1ae84910705bcfc126a222b22ad628540488b29eae041ad56c1483981c03876780209ca8 0x2d364942b1b76366c19f2f5732d3b50e562f7210e1d3cfc2679d16f439080002da2241b364994ca0960d1ec650f4c9015006c63dfcf5f40c12c9a864bb5b0b11955555955520d41ab25549b5a4f42488386aaa9ae268c29faaaa79b6a67ab0e8eb556d5d02ed4ae6a7902a4120648540841b4616cba60a0400ad1508881bba12 0x8e7b36a21b94073e600423d1ca6292400736d21b805034c180072c7920211a28e10a022146c0f0ab91a1dca03831fa9894422cbfa84da620c860c4268146172e54be533dc1cb9802101151ac842430d1d4381b0432845fa3284c8756992d6caa81c14b2cc267186c55af500fc865870212185dce592822d4d7a856f9904752cb 0x1853f544855f14bf727156758e9166f1561b26c46a8434356f2aeaa0540050240387ebe8a8853b8c31683343c2821f316be30cd10ca00a111019e376cb8076b4847aa07022210d418ccd678199f32033e114104ea5085c287c2b08400e1ac86015c61969c86119824bc0a00851a1c430213e27d044ee5084d86af900425c424c 0x1410c1a0c81894dc14281b381d384d507460286e036706cda83008bcb2d8c44f2216e709ffe6948a6510cf487815f936b440067960f27a10ea5328b421669e842bc09085580a6f444b7c1840ece21a1388ec5e40130361b8d251f8ab84705b52f9c4d52386901b9b46682964f6680a00e10cad9a807e3c2b36a041626c41255 0x812005c2366252896a99aa5c6356c6020a245a0640300092dea4f287ca4da00ce753454bff2b54b050016266eac0663283bb2442b07fa038690d00b4a064cc3a05010085fb4945f78544654dc50d8cda8305c8053314011785aec1db83a10bb13892c175932b1dad3130e81d98fe44cae9888868281d781d3b4b407f83ab03a3 0x224d5f93082d504c86040ff49011acd2378049550d0338a692898a151c23340387e2ae11c1794c6f10c084a5c46316453813f7132e188a2023f5f425582613188a5c865814024863a314b1062c344430c35a1f12067500a0400684983c769ab4946f2898a0f0c8e78e0a0efc80297df0a7896b89a36a61ac0663a805b0508e9a) (l 0x4b88c62c8a717145a537005036112bc18c80207daa600a02c570911944e07114da27b3054e20bec1ad7e23ca1629f68dc0402655ec8de4fca36b28d058a7c2111f420cab177988b1181003dca14999bca5f78540b150040f2c435d9d7b5086993388c120106d94f653794097048db2958bc89100e5a8b88c40867a3c51779e2b 0xc0e6561969300c331586528ebe04f8d0a50ad4073285eb056fa3fe3188b2f4417c10962340d4a2708e26196cd449f4794d553194520c1b8555880a8fd47c98451ea64103cd30c7ad15088b4e4c72f589108047c2079e3f06379580387e01e784570b162390c08240348de2ae024aa86819c5668070fc55c2382f298de218109 0xb21c602007b804a2545b621b5ea0c1b953701b00a0d6a218c80b560aca14fa3fe3188b2f4417c21be539404242a1001ebba35cd4a2510951a72d0151035385403908c2200d148832495aa26c9264526ea19204ce5ad43ad41170d141e98a2596a30b678ffa808190436cb9aae8a512884a218c82852d463168846bcb44144576 0x3c6e1219ea8201c402692d94060002b967a1c6a5f7c6686e47d0af500f2087031a83c2f9cb6509871a9f2a01f920a522900a4729eaabaab12a343b4aadd2033314a2f6dd41349990a3935d5055481713240614cc021b0dc1f8ab84706152f9c8c5050b100809ca16ae9e89af7d1a5a2f85965ffb3403835285aa50a7d0c622c 0x81ed90240f0c15418d30c6545f6752931990a745324c94a5563092c315c09345f20aca9616662979e0029300efc0f0c8e7c29e28282417d403001007514098006754e352fbc44588e40443ac8aab3ca0125d54a451114c2690cc560060401ab8395a828bbc7210e73188a5e62c6c5aea9c6f48b105ea47ab66099e5db418d412 0x245403f2fd4627e055121a52b38b1ccc6514dbc53d5c82c325000adab74a4929ec82b7119350a496c5df2509c29e6e662980a6f2890a0932d5826baa0ea68a9c6a90a84487b86e478ab240a162a310900d40f54879b524e518947ea84e424232698831a9555043bc50f83df35589ea000262a41a8cf2878a5eac82b024dabafe 0x88eb5344b7c700981a2864b4e16404ce4830a93024d4f5720d578513d4621e67b3b78a15f865c4587ca1faaa414546fd84c8716582fd450326825507c621fe9d10e00e007e43ed2e180448ab8ae386c615260311540dfb6ab6e94f31d949253d908dec9c088620383ed1f49a00cbc79a9f4a7bac38822fcb05fa8041efa1c0d8 0x257355f440887b4e30227e4e63018298002c955c539144756f542b758cc2537d52253494d856ed5a952509caa10ac90ccc692a105f60d6441d20a0c94355000192d382cc26216aca2210d729d4a7faeac972f5544d0997911357e192866baa21ed11036a684751c03450c95785a70752d4020d59b508bd5b52509c2b262cfa95) (l 0x77dd8d28a0386038519523591d34c3a018ec81f8c80fcdaba07de5cbd486bb84c98e41481a2ed5c60a0a2107b5bb08898887b4e40fac7ea1b00f9dc9895c64e4923225fce82c88c84b2e4c13da6303813003f18969c128a010845249510508bd93949f68dac9651902e47abc8a88858fa166a153c608a5f7a4b59f6a46a3e149 0x529250fbe196c835012428c898352087fd62506253ed64683718292be806b80cc3551d4d456ed42a248ad6b9c2a7329e4a6d2b646ac88d97e106445cb50ed54c04d04368941ff9875acaff837a8bc409414034c88144b55965030020e651254f256ed466fab8312eb083ff6cc3551ab0d94e153514da50a8922b6ae0fec0fdc4 0xf8de40d14b504366c9d2b5030756fba82fb8312c49b8f88bb8da6684608a5c4157d0350c25bcb8c1887b3d060d00a1ba930408890008eada3791b5840b3942b0101c1720cb6e50201b4a494a4943ef906a0248519352184b79feb4c0e30525188312a95a8ea7ab886af2896a6a285449146673015ca158080e0b93940806d292 0xda0a019145a1204bd7427421a045a6346097d808a5e1626587ab13bb273089c54516b1a901886a62286482c3756fd553f10928189c6a9eaa18a682833eb02a4ca26ab89e65aba54953a144b5224624fcd655995615371472972e66830087129cea6aa9dcacfa91ab9821417f77983909092d09803bcc25a0c0a31c05ae1bd488 0x50452266d51488a1075cbd592e5eaa9ab72684cbeec11d6a6896f8e0103c77a804235340ad9845e8a2870a001dc04c0cabea7ba10529aac1a2dd62e44c0721200abf3644ea832706cb0114bfb5870a63099c909812002844bdfb02025abbb0020d1eb01644345484c2910a2cf9eea4b2912b1127208b4e40fdc477b0001143a8 0x6e456cbba5d911571153001bfc0453c560a84070027d28e52f02ee820b88a588a38434450c44fd2623454f270826501ca1054aa0645240051b9505bd40113b7289312a872848089b80a372a44b9e5b4c3d907aa424bd73162aaaa41a89568c6c9e50a9443531155f588d43048544314d0570142276f551056511086cd45453bd 0xb715c375e4c0e386bc22a0730615214655116b098080f609011670e7e382a7ef797b1054ae9ad481b131739886a622805b322c6e0071ab14a07b9dea7e292cad02e68848cb20536240222080caa3a8457dc213ff140cb29f04835a40a00e01fe8cefdac1cfb524e517308260505420389fbb2a82070824179fc126a2b001784 0xd5895a55a35b1b36b1d2622ae65be89a07c2c5cfa10511166ea22ee40b0500d0900d459fed4302b5b4de096403ec9641720b1e320cca7ab86c1c7645cc240c45cd97b5fc89d1c925c1c68980ccb14205c65a968414060240293d7c9d50d821fec6ad5037c834240aa0482d8a3384d8a51a3c8b7872f5483505ac4354314f752) (l 0x549e5d7138c188df2b7eb3e1bc49c890448026206f90683da854e07018f850000418bfa00dda602db13cad2aeb89c60c46954000a69c1ec897507c622fe64d041b117b286280b645a898130a7ab93cb9625c4e83f5d230e233550481037c8341ed42a784c0e12ca01f910a622845ee1aa4caa910c503fd922b2a15a37b63dc6a 0xf97fcd10291ce20c802462d1188ea50a4ceae2a3e26ab88e103441b8148e700298004262a26ad5c0abcbd50888aab129ecab3b9d4a6c2b80a7afb82aa5a89ea107c8839bca49048141210bc44ea8833debc9c056fd5955c22f21000a548240caad11088a365aea7b114091cdc24230e23065d53949f038a2b0de09044c0f576e 0x1a7098d891a34a093153ed402074a5e7300e81baa1417f6c704c034941262a39a808084e233e089c2ac6208415942e58cb56d5e8233623120e83550dd48cbb6042f11dd842349e9caca947b7ac6a464c2879eca517980ab0a847e99506501208c78315008aca832980bafaff8e705e004565029b1a0ce5507560291da61d0bc3 0x88d9821782159347d8d5d0d750433698085ed89042b0fc0151583488f6e524bbacb9001b2dbdcc0f865932e8130a9c714360a454a14b4dec290773114ca55995c67235e1cbd04180a1aa88aa632ac2aa19b0a872b88ae02b2ea513b8c159466554b52bcb95b288d58204a2875f0292165521f01d1bb52914355e608507352491 0x3a9520d5843f1504a54d9543d5c65421041f220e1f05052396d18471c6901c7a364356c3cf381686a0c13a94207c4c0210c0510ffac4a0e280268c06f6349a1a08762386237e5d019ad91012e552fc0c5a0cd7877824c51aa23761c523fbd8520ee04ff1840c59f086e2752840f8842019206562400fc7a846dda22d75565c6e 0x110c151a2db3f2b577cc156011301a55c670c089c8e990551aa0d8f109e45f2886844403acab07161c51a888e784a6ca81c2c010d088a0c0cce4a02a418cab3f1c626ec0cd316870d9b44ab591c9098136a87f84c6b947e401069522d552c22f009ccb559d54c53095535087e1c473214e65501468558d4a2f6615040aea33a9 0x65647dcc4a956998447cc113c4c7844b083e396c8f78b32715a2cf3540148c52695a455914c954a951053b144f571d4bf59ccda5483619a23d6d4911e76d2b3811e31c282a36ca113844311df43810d11db14095411d72d82e0c5a27908cb2accac417da143fe60a98eab12a87b3a1090632adc3794d6cc8223822f25067ace6 0x3d0bef08c6da9045f1f8d55385f24f453b5776045b068a210246ce87ae0e128038633892aa12a22a95a994a2378a0a7ca9c2a6029b6a011216caf9a20c9ce0457000738242e086cab8e0a832ebdab12ad7a8046714dc06ce0890000030ba59e85f78d0ae70dc090aae06c3f01300e0143691704a130fb5208a61b08325ed6535))
(n (l 0x1476a0bff5890e4dbc54855225115c239893f52162ff08a46b2aaac04f09e09eacd29552128b6d9380909d0a1523f6823dbd58583c20e38890cc256652080c7640f870b2a21e0be216286aaff8473127e11bc11ac12b91ca061ce6bcb442d410c66708ce210ca21655ce090b6b4e704855702601c3691704a130e6e048000019 0x2c08fe4b0ac36c40b106f959069b125300a2c2f6048be0b3a8e7b823dc2d484c8c991207047b244a63791bb05fc51566913c2012aadb542c08fe4b0ac36c40b106f42516db959069b60149c0b0bd8122f82cea39ee08f520480d32326447fc11ec09429470037d2c2b09590a4bd89d167508ee520cda66520831143a5319cd15 0xaa594120c53ba88adfa920b42c521467f6597705b7a61120499c563258423aed890b5d189482208ca6f09a086a52a58d6651676af784773859e094833692154894c6f04d8cd9024a1456f60484e801090629de575047b7eb0b07841c90cc456652080c7640f874b2a21e0be21628aaaffcb04256dc89c5be99c56303ac51500c 0xdac71a88402112450532160e2baf0b094187724a529a4a6a2adaa1936dd255241e28bd2754995d2d235188b0a8c09e4b05154de58c32545351514f32786f2848f374bb1adc5048b685990a692a0818adca490f54cc51355695345510634319424387802c6116de8a35b19b20475961216b7042520897d04652992eea400c814 0x544354115a34ae5a45e78249118595059ba2410dea87cb611666803a9012b694487c6faacc711218b03215c5fe70792be0199b8a8d78059a551d59a563090d8415dcd208ad058ae95cb4ab2024f31656f829066d18de92a9c0aa138d62ff4794e2508849341812907c11d4535159459526880090bafc1213488508100bd4d84 0x255ec0913d7baa823e5b4aff849b178ed1ab7ab610df5e28cea0256acb69473091d824b891b8dd525d0959d4966194a70aa84e352295c6fe70a4370448cca3a922f58cd9048ac1704a51314a54410a35314e1515559a5f914752b158c0eb421e233cc56516553a5f0509c6a5e79b4a642b883a904973348913947529558c24b1 0x65104a733c99d504807000cca782a301b8342934994418f84a3049f33aa01ac04e2df43b10758f0838127d516ad69aabd2a9c2a72a962924334c55d45200812d14cb7b08b5ac81211b547951d547d71a16ea77295a9c35360b82fe1a2a472df01b8252247e548173dc094a7a00a5012a54a8ab8968925ff8065c5bb239946151 0x2b042243ab3c9a1514fc684025b8a35de904b36f2afe424a880ad434aca2954f599134825395c53354df55cb3c9a0510800685108b2f2095e1a54226f08ee53c55cb539812acd121314ba8705599134831f58cdb508fe321559e4cfa8645a6ee891f6853408655ad8120ef53c54f2572940212ac2c011399f435a8cca491c4d2) (l 0x99cee03360c682188865e7853a89a8da16c8f9280c3160340ec138018498ca72925f15e825f95f5e783d7f4092d8fef6910c6aae3b92a3406004468f16b671753099706360190cd853b151a565566200421d5b451a03229aea2c0ae4d1a4003028c4a495c494c41b924f6f69bf56654f6550940212ec207924b0e5530499ca70 0x2c321157c128098e95d11fe4a182122087830da296ea4a0cab2954a08f87c20d59a5088740e35460ad2b05703a156bf11bc31f71bc72130c49fc3e104127b0a8a6f2afea9a05156089904d43f093b8fd40f9dc9bf060827aef8a1c750d43c34a91a2c0a0010d4d50e0152ad72bec38027224e6058347926f126b069bbd93d64 0x56015d752509d21c557dd4853ad57c0a462847aaaa1138e9b26bd42d54502b549446fdfd226ab28e674011f3a151755afc31f81d1d098156043bc9e38ea7d29faad7a9608e80c8a4a2ce93a1302ac0742ad7e8724216fc910709965595c65250e6a5484382a117cd82b85b2322ba581597d048350c42b9aa8d0021acdf52c8a0 0x4842c6a57a3b0ce2e6855a13d138252ee052ace000583d8acf2b06ad731a447d4357dd7805047a8caf3a962826b8c7f2dd5801b4989047ea5aa8ca84a2705da8482504a4d047d672c02698a66dca58128f21289c6040907602638036b14bff160c3ab42ac96001c5f7955a641d6133d30a1f82aa9d4ac02b33684a0df552d55d 0xe1b7d4f51914e456014b952546579509551d423511a9605ecd471fd704128090137c832a10aa9280059140238ead0af3c04a96a6d3835be260953384462bb2c008279e296a6d383553022136ccb16973002d00229eab203545caa1eaaea8d0a842a8cabfa86473423f032704a7c76094d85a21e88951a578247a052d1a7ab6a5 0x3d7dce50084a07e34e8fd413bdc2a84cf355d04c06c3046482a289ebcb143289c957875f09d64186d1804bc1f81d056525051784e7033b0d54ca8f351f8d3a6016962a2970418b118949ad4e3f026798004e31b43a02b29dabad699631094208d0b1515684513ad2fac2263c955874f02b1083aacc88b75047ce9537d5855254 0x5613edc3268d35ca4204670537bfa3a1c710956615fa0a08f86c0e63508f8178a2f2a8ea58095f99c413dcb32a5595e9b37bd55372f54b0325caa80012872149a0bea2e292bb02c3984adcd417c0f0e8d061d2a6faac6732846aaaaacbbfa2566439ce838ea7ea84f3225e582591c917401687c16485658602a28f8169e9b24 0xca3310d26dd2ad4e3a6c9af50b56d55a502b11bcb14ae28d1eac2a26a1a863fc423a008fac675a846e379eca772cc4526959954d52f15a656006d1a95c3a52542759a64400de21060057236910af0e8ea558e2a5300662a9aa5912b61d66f15a554d060c4e58a06b64978d1e4b0c6d000115856eabaa260d6c52f1d364d7ab2a) (l 0x96096952bd64676096b8d60002c0731104a5292d32bbe582a92afeabdaaad2be4a135c63f97aad3ab70b3022c103a3b01705a314e3847a900aca0f4365908259e2596699440aa5a8758443c94a748121914655dbd14a8b01668c1577562050c92828c42c96b4bad4a001001d0a000ec0c2a5818a12c73508163a8a19398f5ab4 0x68109053b0cb0b01cc6a9162ae80645659be18459996fc3cd2d2a207f3c08b48b530e457e86d05047c360731961f01856a61c8aa9f8e64cbad4e59a5a94f250afda7574d5b854515545dd8227ac4a86ab1aa110f257d87f0b4509fe4709b01618447044a970a00094398a3379486fd56975a94020d1e922a3ab81b9aa4b6ca57 0x970d4168b12c1615882818be554151d541d6932787da8e8a4915556fd45a54404875a8e096e16c30015fac82fd4cd51bd54e54455a2569d5d35c11a9783026f911519aab0a001cd56cc12b52931b359f806e8008cc2b4c3a49228d1e016ad112a8e0b3500012fcac28f5800265c122d0b15e7873196120a7c3e805c3a153612 0x807c9127f28b03415a80a0ba03a48e53001f8139c3e097186250cc96fb62c620f0ab53cc88d451d761d6b02abea812a16a612aa8a8302838e81386b11a8a3a28783b0ca03e45a200c835210b02a14a60aaa6a4129349a62a4a84a9a897d234df51e2a001a650784628300087c6895d65a4dba0eaa4f1c28c15a5603f151454c 0x4809206683aa10a982cec8f85c0a3cf0300e61fab1ea8fcacbaa02a77a93aa90a9080eb4e83cad84fc9c50fd5e885aae151faa13b8139850f16c07809a886a9d0c3301c52303d05555d501547d49738fc541163e1568581d2a27a2e009095530081aa02ab326742821153003455ac0b0b09c4a0a16be019e801e54fc530d40ac 0x72cc9c6202571416082ab8bf6125871686c51b9622568d2b969179ec00b8584975a4ad0a528db5da76965622cae4ab1aa85ad6a0566164bf8c2bf5b54ce5047ce2b42c5fe69fca2ea91aac0a86aa1ca8155155451c947459a121c9a811ca733784144d17a8800c1b55401474525d0243584ba0484a25d55835b07a28041e134a 0xc79a930315691251f07e3586004bfc4becb723e12f70b03cd5c5f015c6ede9087c2082e0372a758c0cf00c068f40141e02428d49f5cc8c919c5ae97c033ecc28b8979b62c8452ab34150755a9f030afd3554294a25622c8b443d102a1e03e45a22394f4120a3af9909911c0a802f2cbb80006d525de1f95a076d821be35441e5 0xaaca3929f00a462014815209a0a942857eb42822e852b8ce11a463f28f81a941e0b443d214b6d2ba6c5908ab53b58b770006b5b44e152014c003c6d15b857954183740f0147c8d09f558d498b828db8e5b426943a79dfebd2881e7b2900a40a925833ccd055ed4a2742947e13133008e5130f0dcb33a26161a53c8ab738544c1) (l 0x690edc15b4b2b1218bf18c5eb6a99ca2d1227ca800b0c98f9b152cd2268221711a1f00cb067cab548b04ccb9e1d84c8eaa392aa7e811b553e014ac4c6c0f0293b220306e819749ad4ebdaa18ab42857e42286640a885355045cf5520143e431020830ac43933949203c2016ee000e78b1a9bc0a36e396d09a50e9e77faf4a207 0x132b0078847432209482e09698a0074982c2114123b078206a314180f6c53a1dd49a0deade4f92248a57b1400ca745321d56f210440d6585e42991041df67739465fb932733a8ae404a2edf23600bd2a10ab62132ab3e564ac724c8ccea421502480a93e8b7d87aa04ae25350398422b3aa852a0ea82aa25eb92ac6b7160576d 0xe7d6c4516fc1c4ae2b84cb0dc32b469c7340156bf3856a2e735f43e2853743cd491aaa4a908a8aafb83500525603708b542d0443ed518600ae15e16bf71be2ffb8af0a6dbbd6b59097f235e141526665abc7acb35e41372ad6a5154299954fe3d225ea32af0aa8a982a08baa0aa7aaaaa033a4c169830ec132f035960981052f 0xee44135705ee002922aa52a30a87a9353247be492c4aa9a9006ce5944d3ca42a45b26962c5c9a388f72686553dce52e3633bce5ab485a1290449eb521424d8bc7739682b19faa118e6802b8dfc102111aa8aaa686b90d6a4cfc4cec173a22b7321616ea14fd7c1a65266e0f0ca1582a6a45a853b0a2a5c458bf2287f5bd93d65 0x98055352008a2c6135a01077296c84b42521b859a916aed3764111435e4d162ee3785473beaa0a910b319a9048509793458ba88b17f966a2520886629bc505662056a8aba5a86b9188dea2a85332a9ea32935f5040a4150c6a034ddec0f01e029d8515c8a1fd6f64f5ad5eac1942a6b17f902a712904a4d6d0a390aa25abf02d 0x5c07254eb1800c0a351a3dac2e609db40480f23845f3cd893550d760c5cb4fa08ad02e64671d9ec5df00ccaac88568550d543950b544bc62f4b153957715115591527544a24a6c2b0ea318454951a147156089939441e02a782a59fdfe4135e92f54451608243bea111b7525d49b5c19d202959f25caa84aa1aa88aa2aa8ca0 0xfdddc7a15e9592b078eaaa1ea5f3a6aa182f2a91544dbc0bece054dd4544b7a3d50403c94305501a0600dc136b13670a485347ba8f81f872a0aa61c957322d0c007853ac708be79316105ad9c596fb4dd45447029ea8200f89e153c940a06024c6818037029a4f03e07251493e5e8562513632dc3dd4ab4376f4851f07e0f841 0x26e61495c04f0010ab67ba9f0a72a1a55b404853a97cf1626719aad8bbe0556442a1ca8979a6aa1ad5ed58ebb28a0c3cb8cf5426eb1825801828401a05d08254313c2a000f258e1cbae5902570789b534a8834ea09c74839552e108adc2b82ade2bd2a011ba0249f520948552dd234300155c760935fd42bf13d734048693cc0) (l 0x4c54d151e5ad1ad7cdae694dcb99515f90aaad2855f22c89bda584456adaa25aa4202ada1ff2194835269d2c0a3b505cb844e3a42475426eb182580050200d02e8412a188000780db689ae5d10e88344e0e552114825468600ec2fea15fa788b10f826eee610dca7baeb5de2983de8090a752f9d1546faa6ab362028182a81b8 0x71687351d5622568d2b969179f6d6bca84d3194a5aa0abfc84e1c7eaa1eae27c95b00b8b64b078e0a9700ed72c419993cc1e20c3e9748056724427065bd137f3987c50fc0c9c4a3aa8563459ed17b585cc13b096d01cdb32338d01d9ec5df02ab22d5115439512f2a140812ea0194ca53abb0a8a2acea5f3ba611508c6294555 0x76018a7e7481699135ace8521d5924fd2c197926d5ce65ad00bac4e4cdc3f3a89c789c58fe644670011cd43a57c34b155228aae781039d5e45000952856fce20e871a8eaa2a20ed1ea8000400204ba8d0d8b45d1b891019916a88aa54a897a08091e1d576e5c5aad0086f8d5107e6441d78c404ae282c10c5717da35b0926258 0xad2b035c08c128a2c5fe042ac52054b1515545d4631ca0c0200f00347d55c54611d0a090f0740c86b58ec4b843ae259a5061e590aa0168b20ad62cd139723082ada1ff4bd4842b8a7428243c056b16688006db549c1eb924dbd8b69b745e56e2e5825ea43a9002101e0f37094a27215488500b18bd1a1803b049b04ac02bf48 0xa3f2857331284ad7b5048a16812e17560f0f30954604660c0a851a3d7304d69577942bf27364394be74f95e1508bd1355395165719d302028a81fc54b558772a12a2d0002bcb202447c02484aa6035080a468c9857e0181074c2b7acacd4258468dc29ace7938ca002c36c1281e610a4508bc3e7486e9722526dd08d5279a146 0xc48d544bc00158a542ad2a7f297ce9f2bc2a1178ac02044abcca0015f54c54de1081ed48952294f81800afc0281ff09c293ab3380d553a174431112af328003dd47e50ae65ed49a47057d47b57055fc112a452f483e0600934c542bf24552430c2bbb3e32687213a713a30d4a6c2b06ce13a1e58242210aaaa181289cfaf2222 0x418337aa439819a18a46ab4ca89aa1ca7f2932a89781000ca855a554e54594be774d9950d544242d21a526812a18af328003dd4474160d1c02bf87c50af60601711344ecd61a1c6cdba51ed77d45229648a52c05ba3e0600ec126c2293af0dbe15f91aa5237a1b0a812b067960f012286f6a98433349e71983004c68fca0199 0x5210af2895edb29d06e83daad4e402914a580b74016f02a343e0600ec126c22857e46a8f429001a1aa4efc4119d5c6202573e8a745321f96f21044316585e42991041df67739465dfaf6a88ab0050bb6b2ab2e0813cc021d2cf82776072e4883c09db9c271b1511567501291154095b5a14a956b30465a9851a448f8b420ed17) (l 0x85007e520834ef5ac9f7e85740b66127061d0a3f29d01ed7a452a0fe1605593965babcbe8d127f910ee55a9e9302073aa18af3280057d42c39315e89343e4208f43bed5f54c54de1081ed566f4316b36e853a5ed42c3ae2d8154c547e5211d12687e2371147b5289c7605ce85740b66127061d0a3f2e76b3c4b979d22688107c 0x944f36250143b53a570845a85a1fab7002c5b3546f296564055be48796aa09832462d49e384ef0afdf35a804c19272c50ca270054e351cfa5426fa32a897960a592bbeaf02bc4a5f3bceaa22b8ce31a84a016997f200a870a992a56a001e854ad46e51dd58226403567cb061d0a3f290410149e18a0354ad57b04a3b3e60b4c8 0x3f09f18b243e2a4bb41576ada65861382e4989a04b410b2ea991f3a753934963874c911727be0b266b04f6c163ccb26f51c3a6539369c1adf1304a99c22315d964c6a3311c755a7d0e527ae5afc9e98f2d8b57cd4df5031d9d55cd9202615f9deae1a80462513cf0fc5d0361732796608c901341547a51d579634ca00aa1cb19 0x2ac5a0003f542cd89f9ae008472de8e90751b0098cd42d050259d8165d1f0da4e49f78834164c692b583584fac43a09b64f0c11b148ca29f643a358d8ab809e18226820d20ca336c874990785b813b0f0f27ce36939447d1af9bd12df314296a24c428dc757015cd5ecc122d3e4c37a1d0590872b16a56a9beab5fbfebc19bca 0xd0aeeaa3afd3235d48851c272464a85a74e29441c02955ed51a0123a8488fa58a9729faaeea818e195014e959b1076ab00203d8a9b29b80007ea8e649a85a30a3e8caa25f1c3974d503c728883565647aa5871d5be527fe271d22f611aa0102435cad8a926ad9aa3427f63013d0ec126c52857f8403b527ee0b3e50150e541d4 0x24bd933a10d0b050adeb2b3509611a37cbcf27316c36c1281e3c6c02126c528002a543e044bd855283ea84aa305695c1ae0475e0036187c68b3580faa04a8c2b8046092c94be70b3e50143b53701569b2a5ea872b50a41a2211aea2916ae804e6b0405a73ec007738a510700a55090962bb8000f6a91aa34022cfac341689eab 0xc6af3297ce3186492892a14e00489c514171413000c10f7a8c42d58755281e608d9aea5234a534ddc7c59d54c29f836687e16c93550756a15c1f28162c94844ea9f84c287e16c1ed508541d5a85447cb9dd6658ab2674322098e6d3aa18a420a038b1558091088388053759b6491016c21162ab1a271e619403206af1aba73a2 0x84e250f828cdee2f82c9b9756b9d49a0a11baa4507c882a2be1cb50484494053f3580ccbada0eedc2ac846bd92c735a7ce80068ebb26e9b42ba15cc130afc3a0fcae563105a0e7634122c506da163f1042a81f950d5418310a94b9b2464c13d4857e472a26ad7a846e9a24a73a9558e613cc297f1e84ffe9509be8eaa25e59ab) (l 0xb32a2a53244254a1596770ab62151256b17ab49a02d9982335b64a6e5d626b00b17c05ab05af6042d547751e54843046cd75291a529a6ee3f2c75a11e3eaa14a84ab54a88fceaa614fc1b343f0b649ea84ab54ae0f973b04d664a18754395a9508a1029959cb04255c594cc0a4db2701213a168bb9672a8f3b95d411f00a9082 0x1e0c84b0287eb8b2876255480177b9d90ebfb6a1e764216844a1f0519bca1b92c061b7097ad45c2286627070088122a74002c24326e9b64adaa92eadbaa51b7a9742b9a340b6e3013d0ec126c7282615fbc2b2f03a0fca91aa12a2d0000e4a179b253aa3a0138c106c8baa4fb4cb1f81d08054d3c943045d03caa0c289c4215e 0xa7d856abb8000257c15b16a0c6c9d54013ba058e5a9c02a55f63b8090a0aa60a582000f8a94c24d6b3419d7ac9150cc880859d0049c682681b9d521550faa7f03a27cb730621fa800868492a4ca992a5aaaffb46a2d073475def500ba6390df60e7f329685e69365f36a6e4802775d724113b21d7c2afba9442302126b59a0ce 0x85d0f352555c85735402026c82cae89412800d424410e51844058872a30ae12f3aa5d7a871d6045ea510c4fa8fca7f03a1529cacf6f42548e50809fa9b80180002349d53354b951252e1488134a000b950905ca4915d3564f73f1922b3964e0d959f87002dd8d95db52acfd300c4701fa46e2b18a16ec64036daa4e4da9e6a8d 0x9a945b14570a004d67262916a47a928a4aaa2abd8228a6088912a34a092b2ca49e0c7cc71500fe6966c6fda57b0bf60b6c7ad885944f255bab0512ca7129d85bf0788a2398f77c559551c17f368c2fd82db6ad22298f59192e285476f48e054d177945638007d944c512947354595531b55a30bf60b6d1154f1510127663822d 0xac70081e048fd0af53682822e44c07212043fe3e044334751ccea08e22f54d64ec2f9d1359a24594974517c093ea76285045c8980e424087f844f821c84b1abb0c2df92ddbe6ab3796aa5b27849cf9f4ae52a3eae6ab9eaec2ba2aea2bb4a0115157d151155901179d8ad52805ae6c9b2ea09ad4a399d0f08c68daac68c28460 0x306676b3c4b979d22688108f5210b8a895e1708e56f14b026c4687c0ec126420bd57e8281601b408a448f88ea399d411c5d9205801978ae163c111510b5f05f38ec29d2048a33942c9252454a318b814a8bbd9902cd20be170c3cee595052a0cc0c9aa4a066f7354020974e38058308e902122a47285c2c09b0f81d824c4746f 0xe0ec4095302028a81fc54b558887a3aa000b7529d42222eaad2b0600ae0b5f945ad57b15ed51684c2822a4fba25725901223e0124755301a8405128ac006293c6f14a1570551a4f4dad39c368115db5228d62e9438d98ae4c29e41156d54820197aa5f3be8ac9826cc2857ee9f668005249a62ff4c90631b67a05d0a70922bb3) (l 0xc0e83794702b58de93aaa962a64a96ac12a53269401af840153a051dc02214031acd1014731088baf73eb14a0a61a1074d93200016ae780618f97aa5f3ac68cace62996510000b28de4294940cde3959076ab569ab565157364b6614130afd53719d2454714145d7d7fc1a07f149512549850010d011528153154f5538551949 0x52d582e794582ed133c8006084295fa500b61ab8cdea716346567314ba7c181442d53f5755449542d44249fa884237b904d5a4454f4a795232615ed14e28006087e954b57d9466f6cf806e80e95a6faa8d1f0d15257b1422f6b542bb85a06fb073f92451fd81934a821089d908ded9ae4ab9a947b1bcc184eac9ea47ab428933 0x4ee9f2a72b30abccae92ba2a28f88496076a9f63b800025784ff2369361840583c11257d554b57d9468f868a92b5aa1179642dd4a418006087e9466f0009da844481569f1e8216521ec57b545a06fb073c02b1a32a74023f4dfcab07f0ae518ac0329b98ac30c201f6a4fa93aa992a7ea216cdd554e553f5000b92895eba2900 0x46ab440e256b09e800a160b96e35441e01b4b4b958154a152a5599d11a8224a4316089aa34358e10cca056694363fab230e65035148767c8ca32cb231263ec3207f092782b655492523d4a076c84a532847ab90b0d09a798562d73ed424d88be8da7d85babb800025782c74ca75e0c0a216a6baad5c7039544752330605c73 0x40ff449230f032824900d6058177e6b01e18ca300c0264a81c00bdba3d5c33148c4eac434f1a3a46165acc85300532adc84a36b0981c0990e2c00aad2833e79a845fa52c89e8ac2aa78a962ea84b945053617840718f51f8172d202f0118b3605040103959606ec61f04a5db31fd30560d52a540dfe5d293500b9e1608aa8fc9 0x42bd9b0480648570a4d875f160bf26b019cf4095e359152a87aa86525c174c524c7161e0a650a3e468600c4562151b59ed02432f12a549156b03f0b55200023b6c581ac932d434c94cff6417b845aa8aa8a55423d2fd948f340ac99958545a7ceac43c6b25fd038014197649097c5148b25ebd10985e04bd5705a73ca06c889 0x84c038af289ced2a785529577960c569940309c1ab3b21d7c11731d592212aec2bb4b162bbaaf32bcea0120156914731eb9354c6911f6d959353d9436400aab2c02abf0a4fbb944e1184a8004150a1b0121e8a175d33a4054454c01ac1ac9a80b04615c5f2a565e14caa525346d612c82815c04a073121321c5455200ae600e0 0x8000950bbe823d97502b2a957e1dabdda25fee6230a8ba80ead41ea500b4c83a44eb219875b05823ca39a54a3c0ec4d1a95e8ec338b9a15689c0b04716cae63488f94af05db30cb13ab28a52aca079eea57a3b0d536b4d1a9383802c3e814a74c6911f29466dfc2edbba4563b0cb13a979b239df816c24951c53314c014ebc9))
(n (l 0xb1c301f43f0ac14b310495ef748b3050485af128c22c1c5f0a9a0089520f665fad645546012f54e549d5299530db42e582b94a494d949f764fc2a32b1ea9eab54a6df8a582659a2458316b162a6826167d41d2e60dc25d43a0a0adc388ad4058242ae2f88de1f24f96630381307389544e7f5001f788fef2d10ca9680113e209 0x132a52ec78ab502ede64358e813a0b3544bed2eb4136a59a8fc2d535869d74416fcac145cc77a835dad3f6966138b8bed826751a19a5553c433ab0205fa91c3394a5b85546013c514d3654c765eec92ae78540981b21250607940832e56a966a198b00488f284541bdc3583c3009e2ab9f819faab22845f1d22cdc7e05e3694b 0x67e5e1faa117be05d0e60cae130a85e2976a0722a50e9592a53244954fe509159342549a57eb685caa571958d54b9410540e0a527dca5f82838b75bb04e088332ad624414840e43c234a760b47488032fd40c564959a502b11bcad52cd4333c545840692aa2a9cc01c2895842d5ac2fc8504d407836889b5ad03f0b543b6c7e 0x480bd62c1f805047b18adeac5aa390f07611a234a0976bf51de23fbc0345a21c5010013844ad50cd7e322a531c1fa68d3422cad811c59f54a719ab468b857bd64948fad285607e49482f38a6193470cb6f40b60742615a343c17c094feb6454504056e2a88dea12864c02b9e1504e76a94197148e6972ad7e3f1a75202f020c 0x973f10d7c9976a533c4bf996a54a0bee64892ab2608a954ae328a60702a1fcb152b48aa1ab1aaa528461229d800c9c0a4e052ace08a848641780504785f304c8355ac50f05ba94cb234221760cf535159954bd5aa582d44a72b55d150099ea6015cf75817bd3f22e9047be40b012560033b008a938e052ace5b28662c1225681 0x808d8dbaa96a59a82c00cd255295d80259a40d912093c50bfe7606911e4470f3449e7f5c61163103882c125534570a36066847069578a90ca6d8da3009783f03a138a9a794d7052a996210fd502d6f490dbc335436022f3184c758c117412aa830a272b03f1f000c8a69bb84c102fd90952694955128210fd583d46c06c045c1 0x6b281c4ad51a645525b2944ec1966a5ca8669e0534292a01624329428841201c10d430dd61855b989d390d6156e1750493fa458537c1523054fd67622cd385da187f844c1243d58711285717c1e678181198305094d45648198d1e6b29b0a5d15cf5a960d56c1422f065c029e2a14a180c357b70aa1ab86ab98a4132cd72622a 0xc85b89026194d8c29890c94e76e68d270470b44555d7f28070d6503ff9f5a01ac172a9fa94e30fc0c162856b41768565dfa2d5568990181caeb81cc29aa0457748f8a348d811e534032a9e66a29aca8938440818aac905541997414b50959300955cf6c142a35400f68b28789188a281c7a15e9546816dc7c0b4024060a186ea) (l 0x19b59f102ea6da8483314c2690b856a81e14423424cb41b4a072345008b72c22ada2b60341404094a0909a84850283078a77b50517792c807dbf0c2867ac1ca59a972a6027a50085344aa4f1751285c4cb5f201806c297ceb5283829d6098d51005045100211841e15023424cb4024b352e54332d95b03a4341551205d001e4 0x746088b239590cc3ad9ab0e20b04c14dd5717c2a26829d5b03044c831a0909a98222c30eac388982b8bfc98540391c2c40a6f29c0a011ce5855422f2e8ae78e69e2ad7e2960cb8e5cb55ccd317fb70a09966f9ea9480ac21029e62b9252a021fa77aa0952e3633b844a2511070e8de63402b69d5d2c46f5389c2986471032b12 0xc2ba8ba702a224a185c35781c8e155156f94230c956a784a362007cb29f69bd4bc41e09c2449a040215078291a3428b40442a064bb50cddf53195b554113414eac113206133d07e129a6ee800de5500dea82c00c46f5f02154159f42baf01504eed14f76a07600ca9a44a940431019bee61bcafe28a5233200e08bec1bd04850 0xfd4ad33544966336955156f9558531d4a7f9a151b02229033c0ce26ea980573c1c0c4b6260a5329c0a5d3932ed663739572508bc734f142a01c8d153d55afd9223ab0d284c8d95f02409cc2e845d44a0849d038202d2468b25f216af7302188574265c66a1944f0ea9b6a36022f799916c09bfa803f064a9b2a54a64899ab265 0x1997cb1a3465872bc1321255d11080240e5e0e888f2420b110393548008dd4556d9248a4e53e3fc0ac115da85140f40cac2353c949758c975ee78d0dc54e861980538d7a573c2a10024f4acc3e90cd65b1fc5c078a16a117805832ea52808eaa2b3aaa3a9b7ec913c554d2344aae49382b7805a0086da83850064abccc8b604d 0x294688e9166e9028700f0de5141cfa0c3e335497550c6678c975ee65b1080ac30cba0a5ae7c514255295af440002d5cf0a8932fc80703acbd52f951e50e01e36ca7c69c038280d65b81192ebdccb621030cba3c0af32a94a180c357ae6ae7acab0aa845e4125d50b530c0552f561a50991b2afc0c362d8942b40bb99682497aa 0x3694bb1c300e50c567c8d327c0627281e11a90586233ac09801141192eb2d86eaee6619807815e656d142a2b9e273ac69cace729590f92a20244e54704b70c017aa45f9aca130b6216a86aa36ace2a85f057d56205885402045ec5aa88a023acaba81ad537894295ea5a26752494c2f54332f97ca2466401c117c11d9203a46 0x495464bacb61baad4adcd081865d1e0579942a29c573d634e567394cf86d90a03595235192d8892960a53a950f09be070a858a8398f760c024e5725855614551d422f72d573f50013754036f0d80b4452a02025b825999e50be6210eb21b5067e694207c50ad42b5aa6f1f5566159c572d4032d114a808098faa94c2f550815) (l 0x479296bd10985e04490b3e0defd352d5705a73ca06c8f940ff1f00f17acc316049088066e2fc454e5065d485573daf562bc0d69543d5765865422f6a55a1559148ad8655616b41e6bf00e344bb419f559d617587d572090032d114a808098faa94c2f54235500188cdfa83809929a202a2600b16a0cbf54011062f254a3378a 0x48d2755d0bef0377696b199007061790e022c1a80b0115d345717d41569140ac081a2a1f25395485573dae514c2a06c8914181e660a82622130bf53154332f52e4a156ba2956a3e0c557ad52349d5745b83e25015ea4701e17ce7229244d15c5fbb81b0530991c2c74ac11900c00256a8240e43e0c5548c31992755d022a5a93 0x1c6a80c03c7e4bc2e4a113a4ad12c34abbab7ca6c2dd8380d5aa44b01639f84c43d0083d0faad069225eb120242039b64a1e876360b0eac8427001af0d01819002066f380e2f984a0cb878650970b4468a83cad22b58a05623797eb5198aa198fc0bc6d29763864a05281d0af5e583e0af52093a4ae4060cb91c2b547c004c55 0xf50e81131d4d2ebe4887083201401c83009848c3198ba0a693c0f8149162b40210cead6e0f82c54604669d6513a24305dc0391f2c48a090e658514be75ad419740e1039511688e04c14f8c50a9161cca7129c41a09b290619b8bfc52303da354615c6586d55cf5e1422f38824bedd05b72aa52915ab4ab32b10aa82aa2b29148 0x1a2465d16e3642c557348115c4ebd00180081a000cbe780f08116903c600822c238712d6c3883413650a8d1a866e2fab9f050530708c200ba6a798308994c350c02616b586d42a73054c750ccc4515115172eca20a47d64e1eea33481a64a7d01a17414d2781f058a916a8044aaba83008e06370a71e2c40a5f3c058e7e130a 0xf1524abe22891480142e0a07fc4805092ab545ad446f2f9305a4c9c472713973f0a246168f1305190021fe063b1448ed56c54c3560cf37f94a27809430098068801aa6a0011dca0f04e0bc25caa8172782a844e9a855ef5a982ae2f98ea19988a1131d6be488050e10d352fdcaf50e80a1c24a2875f34b4e1c641daa0720c026 0x8dbe117b58a4569e2982aacaacaac4aac0aeeab4572090c86450456399ccb0b2c32aa6aa8aa2c068272a11a84ae2fab9f412084436450a1b02644ea73aa6ea2538c0449468484a2c0f41523368be2af11448a400a170503fe7e151f09828901c9d354c14640084993eea922c06d8a986a18ec1526dd17fb7f818fc7a0a8d9b45 0x73b843e03b54814b153495455289de2e82d33d8d7edd285468d43e454ac4bfa62a29832f3221f0ba0b151696f17750abd60549cb47962b0e21f1e99268b151f02d3d3167d54225ea2a8f87e057aa3ae516c2fb802370aee06c14fa21323d58fd7d389946c06c3d5c7c076a58aa8aa010020cbe06bcaa28aee2b46be32143d32d) (l 0xb0b68042a121aa5521059ec56610020067381825822f36a38151b5eb0f2b06bda855eba2c3eb0a2845e0cb988a39a8aa11bd0a6d25e080bac2263c3a265815962a210d25718a2aae4623ace8f104d13ea2c1432387e69492905e7268f24a47d19ea3e03a383ebf1a85445c2255f0a2a884058691883f1a75202f0206f800640 0xae192d6b17e07bf4000340300ff319476422ad9a99aa121a04d52a1e87bdeee8b073355a0543a0c9e2c1e864bf3ac484789688a9b83c389efdafa860c04262ac954029922e702a36bd67e50c2c1485142af0d80600f4293c7485a803b3806e284800e06b1aa2654cc031b152c54842702ca2a5e270dca295c325ad62fc0f7c06 0xd147c3cc1c10169234592f90e61377519534162b3907c205dd55b551d7fc029b70806484a72a80487d5b0575d53d577951c571d708184a7028845639b8b122a69b3e80eec1bf3205a20f0a97b66ae1a99aa442ec1baa75ab60a6baaf6aa329c000151b5eb112855eeb0cd5220120ea558d513f0d1382a76908dd21651386e514 0xadb55769573717cba055eae7832e2920dc4e2123c84ba2996a08a2fd153f073b6ed196b45a2fd448a29170912512810544226bcac734962accc5711c0c5200509c29104cd4c951cd4a508ded53294bf5e420e76dda041224a2544888d58455fd5c470314801426ea441325321406354008bf2c42abb272b0501d03d52cd54752 0xaaadaa5009a0b659c83e03099e83f094d3775f0a5aa005c9442504010298c4108868a3942e865915434e410543298b2552d682e8c436f944eee2a84af1aa95e1031d411757d5cc567d0aebc05410ed55080814de84266401c117d42031b276a9dea01224508bd214398749c88b248590d4b530eb66ac3882c13f508d48577148 0xa8084d762601a06038c517400d5350008ee51384dd550782a360a6290225e24b81e05a45e1142e4eb9422a310dbeee2b6aa66a855e6528e6196c8dfa96a11c34af72be8ad12ead065773a8d852a9e2a9608462a8e0506aac18b0e28184e54480080caeea2603018eaafaad6ab32814451c121c587d6431a09fa846a42b8be719 0xe14b53bd53f508bc235215c5f3b14ba610573d2c5000ee2b6aa157c50aeb000590d7ca5ea21207aa3d018171222a2da44951052abe041028039dd213bc0ff60e8e47c2f9291e2242f069a9c4a440241e0ab4ab7aaca0d35090556cddae9946a2aae3d0554c5c29f84e1124e5b7aa07ae8e801a6b15666ab88e0122105aa68a9c 0x3413f5573c231057989b216ea55ac0d7d22a52d4ab38ab18b55475d725a411efebfac48a0e0f7489a05a069da83450966f44b7abeab5abc4af1a981b4b155ff8a94141f40711b1b04117f968bf72f125816917834157275ca1106696aba41c085dd508bc5a6273822550845970080e1401b0aa5aa42ae62a95abea8efba64340) (l 0x2c91d42325aa10e88a1bc0198d2808e0a604f832e0f39479eb8a01004865f5246c809e82a9241589d0c36c15555a0b7195955573db8548855eb3aae6ac5aabab91569432b10142066faf9c873f15894259941a2e4b0e01e11c14eee492aaaafe40797112b8cd1b538ab4ad6a957346c2ade07078ab02a6528e6a5a834f3543ea 0x58556d553573c333850f38dba5cca6402a8288690382bd53786cc498cf17854ed4fa54f143041ea6829a2afc28044c03438cde00c70157855a8612865f12ca48d9320deaf1c4500c2235f8de24ed78e18aa4018a37aa2994c2af662b408bab12bc2a3cb142845e131b0570fcabba0856cd48ad955011d2946829a2a0411e504f 0x348824af78627281e9b6cac1bd14392926e4243bd044b79e2a8a05a174c20f0ac787c8c02d05c2f168c22f25b759cc335b4a03fb70cbb159a20b998d1f2300b4108bc82c5a1e2b10aac64914d56c152f55995c5f00055fd2429640223ebc96dd5ae59ce7d4b32a208254040a7418d1460045e8a026dc42a4914d5717c197011d 0x40047855be5201c701140203378531797a4890fa0b84a40323c717f52c50048a9422f011c42d3e500104ac3ea68a9a4af9a838500092e62f8a5348d24cae9aaccaf938800094d10226a1010112c29959b24688152b2e2b2649952011db7e8e9a958f370a4c5a89310b6504a8088ac58021e8af12845eefaae6561c0cba9aa29a 0x9cfb006777aa9195539eb205149a03105aadeabaaf50911f029d83d5486284d4140900301804c456a28ba241cd42eab18ac53d582e2c56215c5f08bd23889623500966fb284fb19434b031492051ea26d019cd48a40964652b4682d582d7553dd4acf95eff4d2a9efb2808e0cbea55a557555308aa4a31048600111329c65a00 0x3554c72b12cf6220a3c045af310da8ad5bd753c24e7d8858ad41c1ee91340d42506898aad0abaac5eb18abac3e8060ca0284a97606d019dc8cafaca93505a867b2deabaaf50911f3e540a5ccec0569c0a00c194028da16354a9062e19ec2414050c0260517f55234a00ed4e2c6136d1229ea7faa04b3981ca0a7658651b14af5 0x93ca32888a0303d6c12d30a183b680d0646d5123f80cfe8cd40a060c8ce3145db3e00c4ac5aac19a4a117fb0bd4456dc36795b30228db540d4ad7833791382819cc401b438abea21797a4890f328062b20a00ff0cce143d37dea703609694408fc5aa117d30b48a10b011d4153e9192c8eb062c1ab1129a8a6aabeca01088655 0xa2028a8ab02ac6a6dfa36b231b415bb06872549124da80f439aa4d4f291b59182f2d98653aa018a4077782803fdd2d8250c7dc45378b82a2446d43adb6804525492648cf6d01e9c5546d6460bcb66194ea80629002803fd8250c7e8e439af69258feca0281801228ba06a5ca828a70a67851201e9fc14c0502f2a4d236a39a91) (l 0x2d40428ea29659aaca118a62a5ef92b2a28af84d62208e6366b33acaea130ac1cc79d434592754cc78b2a2832f0967e29eea1153949006649023bc1a73a223c91252aaac0a730d676e84ac1bdf259213303078932a56b199f6aafaa9aaaa2846edab70aaba82cad88c02349d03001b7103b74ade2c4ca1d200824a894a682aa8 0xa4197094692b529439503d45250d1e2b7e55d458230ae011ad7f122c38a6bbda61181cac118845e5bab04c349d23008c32c5c550d6b554cdbf1cc5fe023c00b032904132cff27193c3011dca250d2044020ab2d6c10a30ae0119f8bbc291d7dd45729594e601c121ee213bfa33ed4a3658371b448d3fe522c5604414e47500ba 0x865630855e295a810158a1ae8adea9b7f697d03a203ca730e1547d50842556559d56af59541e5385748526e2381c385556507944575817464656150427f29daa2b3ce439fa24a7e2ae8adeaab8a5139faa01aee65d69424e8490ae38c0f30d5951ab08d5250cc545739af23b14d8503d45155c55f5514ca8a570c07abeaa2928 0x18d5824235494331515ce0908fa536140f514556b57d54525171402150ae783e23083945c50390da81ea8028c635508bc7317fbd6a5d1737b54015accae58162103997f1a804c0392daca8a5dbcfc9c2d7e23eb7f1a8776897f3980b04171e0262065e3953056a448515c9a94840ac0468e5010a52c5aaae28cde1e20fd0ac04 0xa5d492ae801dec6175957484c859564e4574c902870ab283c9fd7bc9161185954e15d392d2942fe500e01ff3e2c3481ec1880540f10382313b1161768ba708167f5ef245846165538542a794d392c281fe0f233180b22cb4ab4a845e7f29dab414494fc55715625629144e26246b680392539654035dccbae920ac4209424e86 0xaea641181e01a4c60a495146022721472a94a337ca8a0b08c5fc6a013019f15d5049fa22c2307f282ca080e1bd408bfbeb0c6a03f942215db09008d1ca337f940387eab1480801fe90a6201503c52f2d3458462824102be4a2fa7e89202a5261300e4b0a575c34a9014fe53c5500518c6aa1179c2a4611623eaab2aceab57976 0xb159288025c0d8954bd4831ca845ee4aaf0a02384c56963e570556d53ce238254e25581556539543344d45e82e1aea4b02353915f053505a17213c3011e2a2500a5020290d20067fa97ce153b34014ad230c00d715e58d95ef57b5573350b90aef8d604c9656c390543e0041b94f957b95ec55ceb82b446095a6b87f2d046f50 0x2cc02290891f97966a3a0a89594535155b555d59753f551c546170b412c4897d2f20c088203c40956453594bb478a9a440140314b5e14be77c142a005737c54f44400b8c50f1502b7114823a05914d651d1cb44a6f201c208e62ac8a6b2a46b35678aa00a0197ce0d0c4beca0773942a2fc0d2e7114d6574041164584b9eaeda) (l 0x90857ad860b0039b0d36900bf03df038c57690d95740110227841f725548416794643266100430802abc5325065c4e704cd47415229acaaea95e7357e1330378a64a9ba8307115e755654dbf3fd51c5471b2b7cb39284c4411587c94345932578c8eb2fa832e010af18d620eb1a2c72aaca8665f3bc0accac78a296e6a9caa11 0x1c4080119b58f956a7089b4a51d87d18ecdf91fde7a1dc50dd4aff82e0bdbc18610ec126efa8007596b1b9414f984802184908021df593500c03fc7ad02764afd82a451fb89c3fb580314a76e5053eefaf9c2bee0d3e2f3647395f30feeb57c1464963d58c95f25b4961832e5a0025812552bde6cdd00e8a111bf5701426160 0x413c291396a48fc64aea285031e2a582c110a44ea28082781b2afcab929b7e5a09e35482efa08f12815330250a0928442c36581c040161a400d075f81127ea997cfd9a278e5a94880242426250a112120c035536fcb01ac30f83baa04ad0aab408bd6154615830057059956bf82540474482717f9d0a497414b3025522170b4 0x870d951e8ea2b1400cac4041cf55f96d336fe7e51ca89ce8e0b4546cb3a31b9df2088563dc4a57b86afaaad4a1300e158bc8e929b8a94a8dccc06020882529858dd42a0cde0b04e7148040032cda65f3844047148662f2d5c4114dc4c4a0ca9d4affa8b8a3328e4233b441eca0ca8b4a752af6affa8b8a332a604b86a0b440b0 0x16007361a6d2017e07be3700340700ff3714c8464aea2ba03c547a71c731539d88580855160a46aa337d30ae62f608222d3e2960cbbc8b760f257456435098dd0b0484a55184af375d49a3acb21a96029148401032066f2c0d524e36bf28f4580353a9541a8c4bf9613087ee92a58a1a439f81800d01c2c1e03fc1970b809880 0xa8a5812853c55d04bc822384a17ac583b86ae3abeaa3b02e3a8af229e2a3d2ec52c911f4315d153655795628e81aaf058b52c86a131d61609094aa30905cbcc761606a950e97e50c8b006a752a8351897f0b83b00ff7514f159792fc2c2e25fc32783ff2c1dd2577d49a1b2abcab14740d578a475964352911600d3e909e730c 0x7163f508bc2e00836551c16825951a4817d01c42942a53dd40837800d7355f94be7c88d2aae29b7efaaae6fbabc8b4b2447f860000b943a3b03b016486a23abac30950c82e3a4b43a9083b09a0a47594b0da427c2b2f401a3d0371d359098600601ff6b0060e6e3ab9b8a1aaca079906e5053fc71e25e21018010aa28cde0cbb 0xfa9bca51da430920ae04409585562d502134a08eb28388d80b02e0082d0013c54221b2b03ab7c91c12ceb951ad4a131d6182925402255158801c1208428dc03fd965e42c3e3714bb4fb2e60a6144a530a11169f0d5e298150536f0290197058921104071bc1ac4294020663f508bc032cab8a5f3a04269411d65070071020046) (l 0x4a9928b692d498a82080c01eba3635435f8140281b822b8a42fddb363d672835db3f5e3a050518dc6d157c4a106b736feae7d1c91850076ae11c06b31eca832c3aac428446297d34aa7b1eab4284769c92a3d042d59517151e85b497a8384c5513f292382c83c01620aa7aab0ea3d02221eac4afa6954f63956056894dc53e8c 0x3458dc58cc512f388c2bb8a58bc71a9caa7b07adbe6412975918b8aa68a8c2b3c5e95a7f49904bb285db388d6753bd5e2792806521555f3517cf0523a51300d35361559156a55ce508d6355b5465560c52a71944e3164820a58ac06cc712c7e95606c37c4a900289a10648c816271e877940f72c460ebd989310e48c281252ab 0xaa241c474b04e23d4092d8e72ca246168f06415054b0c0d9070182515425418045e594c4f0b2786cfe4af2ad70f253bd41a07cf9164716aac6a6dfc14130295a14682305695830057008ce354d6bf2ce2ff8f14b258b239b372c863a9c1c2a610283ea32a8dab32aac6ad9068aaaf9a8e3313e3e59054b32f9c3638b1f8b1dbe 0x18250337b34a89bc6a0a062507d58256395b2518d46d5f701b2c0a00c150558a96a9a93c090063e54cba9acb0478281b85fb8606c838278811925269509568d646514b0f8117a267c2844f4931a92e00483678b2b9fe06cb018f70ab1df5f152a0be2289148014336a07f97c982d264883a58a240285415aa32ca237c55805b0 0x8abe250835b9b7f573e8e48ca803b5708e035990851f9422314ac6286d706833684d1535546d084a00281b85fba68a89036b9234a12b9e0502208499351219189806871c8ca28bb67c0036988c794547a7d5c88ab6a8cdeb1b4ca7029f40c077abc65151300c19156a54dbf6715a3591d4132cd6a508cf2508bca40caa1801c0 0x9804a3ab050db710b56d5d62aca3d0f855f5513a4c1c2e2a1801a0464a53c94667b4d325a3d79485c519a8280585fba109009a2f7484ef0d2647059108530d58607ed3ad9fde43287d566f088c52b18a7d0b2d830498a19929534516d25a933504101803d746c7a86bf0280503704571485fbb1eb3941aed9faf1d02828c6e36 0xd1925835d2ea015c54041c60d22d558d57a50db63bd5e2260233c94b04e59858251d58288478f5b66d6af56783212640418553a9fc017506b4554f453894e7560156850890628281b840aa79b24b06b009609cb4709a2c32a96a32808203007a2b1d3bd818f9532ea6b2c11e020e38b5563558d6a53e147a17fe8478460d0480 0x310a0e85e1889f6079b2cbe31174680264d51f528c160dc2fde734902a3aa00ed5c2382c8862b1cab8aac6b72846baac80a5206956494a316d5b892d42e24b9164d6885abf0af18d0aba29f6a4d61128102a9c4ad1281417152e8b2214ac62b3ca28fb708d5402219f4939452f1824235cd64959215a550500b0147c6a204eaa))
(n (l 0x1841801b9c0cfceaa50aa2ca8c2c90a520424d61b8d26a81ded1ab54b272af0a3e6c50f00b6367845ebe2ad4ab1ae2a118cce847bc6315d146c52cc66453daa1921dd4e958ad7e74aca9908a5548f0dbe3d87e20a94aebf321bbc0a1d4fe00ca8eeb22ce2539551f52c824b8bc48573adf62b8470b1adea11cd0aeb17251a95e 0x959e258921526bd7d53509c5ad541b5280b729c8a76a9cebf4248552e4ae0b20f400d17f07089b7e831f02821a060d2975a7a26bc5c497210cff5070590b3387a17290f56454928caa36abe08326b147e51503bc525222555e16c4482b918f9b143c02d8d9e5f782671f6439d47754f10741bac6220f362114ab82c852043bcd 0x4351cd635c5423895578558966a52fbc139b55d64b0bc100a03844c304c99214ea7f006d47759167229daa73a9ec5695b75f3a320873e94932b6530b67890aaa026bcff51e81bbc59b814851242a912ab826887ab22a28fc46b18a8861b9c0cf8a5ceaaaea8f43fd58455f5414a4e2836a500e453b54e756dd1ec56950e2acad 0xe4b0164041167325c8ea528edc496a2c9ca033ea061bf40a06e17ef1a2898068195a951303bc0458838ca01d4a084cd6fbc428ed2184048e49f3a611d4a912bc428e8f5058370bf7080113a94b3792d49f2966b077e972470590b2650a0018051d800a06f3334a2128d1448115898068195a940ef6a964d508bcff51e8216522 0x1bdcad29d4a7b2994e0a1d7c45ff91160a6924c70118a984185f68307690a8f0a930c54c23b4618fa979c3a94a32cee1e169a47b12618a984185f687207e20a920de7b3b4204447e994ae2979445f6cce75269ceb54390aa9d4fe00da8eeb22d0ae1656abc123927ccea54895e214747a82c1b85fb84006890aab808a1ea28f8 0xca77a9d2ad4ab58a117c142d03cad26393ed4a4306b21a97de0504340e53500946675e957e55cd4232cf630b6663857b339d6c51b9508f080b2aa90ad228260d35363959a56f15d7504bc6419f55a324b06b6094fb5ab050a952b352836a7d0e553a54ee564d5b7594d422426a2980401122a8f0bf52f38752d8651c5ea01320 0x6ca71945f620ec528111b3eb4c283093d422f678922be74c23b14822e0a5181005022b82c41d4bf7a816933ed4a4306b21a97de7d002d86af2d2cbca0401c234a01b6e8f62b8a87156570acf12c4ae0f62b8adbaf9d190439f4a4995c2985b3c540187a46a4fa92583583aa500e653bd4e9554fc1c12aa33ec1ac1d5280b829c 0xb3ea90aa2cab160523055fd44ac62ee815c45977c02de680d8f2387196832feacba079198c09214b3fbd044b7845e2c6db81229075f3d67c22d0067b0725e712153b14a010488c7a5fa979c3b16c328e315089900dee5714ec53d94ca7050ebe22f9244c01df4d200fc88b024c7011daa870c54c2072461660eeb85570020644) (l 0x89d946f53f958f566d61351c14232ba8cce6dbbc66194c92a0e3822265a2c16a858ac7a8e0a3d2a3018de33097ce847866b82e8a2d611015da39e612495437f92c024b63611ec037d81c226a0504340d130687940955a6006b8f1925530f9142806545fb17d69f0523d5871010e5c08b439a2f5896b8561039238d3ddc9ea83a 0x1715713fa44d229c6a842278b5794ea7b3b4204447e994ae2991499f05037045758550c52fdc040940df6b1071969313c67d5023c4308d82ca6a117968f040068456b1a450554b545ad182b4c015c1ae57808d535f943e456b2f2ce0a09ce6aeb16bf419067b20d40a03af69681c11010cb2c2d51b940344d032ccf654cc1a02 0x87092ac5815f4563525c009387e050383837f92c0400496c6541842d2aa96020644b0a5a9c5a8cd4282611569581ae070b4142ccb413c1e947d564959e570158656255a750300a18f51c14b4f83838b4d83678b4b8be409261174204b902b9f5a0187092ac58153edb05c55eb4650e12558b0287030484b0ff03ddec6c2013d3 0x3338451c5465f7b04aba28e6847bc6810cafca3b2a0a9161182606b05f48827e892072048a76a9eca782aeea218540980720c50fb641c58b3ca935d02b1d2a3ea90a8c09595e33cae6a89c4422c2a8eab1920c72046a8ea2d662d5e0d5e2d5668099bc671799412118e8b26af5c6f910683293c61969300c30bee10142f35a01 0x3910441502556213dacfaa8ea230733a8238bb244182c00ac6bda8468faa66333824038cc9ea0220f566041a00bed413f9e8a61edd016b70a1ff4a20de4552560f528ed20043092babd0a117ce8aeb2625408b51501340b8219e2a0e09641eb1b1981060b0f1560c1aa4b20f50fb6d1a0149acc23d0a49022f44d635ed423ae8 0x447a84cbaf0ac7a5713d4120902b1cb5031c067e31362947d56a72d7e28dc86180e2615d502ac427b5230732fa244bc8cb0f4548174c1466021b9981a848d3d888395f95181496a2504c41511ae0d5ac140e78b5d83878839d16775008021d64c4b332ad44815002f0a4d12057e8b5105541913e1b20702ba6f5098916235886 0x232fbd8555dd47956395995423de2581542317b8c5e34cc009be5fb91067b2c05d03e6236a56a250612cab1ab322cf2b3b2a5ea5e500a04a490234156ba238a8c523c2c08a0978d22b510213454021838411325a94170f2525805ac20a16ec8338cb376b2d0412bc6897a5442f02d60a97a008f22bfca112375f7d6a04816fa2 0x63dccae2c1065b3cc5296cb07fb12b00d4832d8e6294b61ae86981c88b004f4ff63911c34045ffce439f9b00e2e2306b2761460f0e2eeae33180c4aafcac3a846117ceea97aba92facd2a0e04351e00b00806533a4c4234a495460312a1178cce91aa24a01a42a1700412c84959810601aad665504a0ca81aa38ae8492a39414) (l 0x84944f51fc50a936aa42b1009633020eaa524b7400111158e58ed48ad95596d343eb1d2845ef5297df3d2a5ea205be89106044117b53496ea2380f18a54ab0d90c5dd028fb14e40720e4470d0117fe31a60285458c411d4460e67504715f4489791961eeba60a36a1422afe28c08822f6a692ab541967a55ce4e5469d40d937b 0xdb613fe3456e569047bfa11edf2b6aad92d28811f36dd5397542a79715e354b06ac728253053790a2d680a00c290acfac14b4ba028f1a85ce320b5704848fa9faa1a28ecb0d28eea40aca6221521055cd6bf2056265889b82e85f796d776420c0213c2913cca48fd0aa419848cab441beb01faa3aa8eca3ba902ab5bb78a117d 0x27881be013ca9f46b50748024c4b3bad06ac1c78b112f30589656b84262a072050850ab56cc0c18c9c35c00ca07480206d3118f33af304282eecb6fa505ba002610a3c1f46cd7d74bd21f77cc10a49c910dba8ac8b951a7e4c140989e1273e8621a1e30502821a06b560d06670b577330d625080b9282691fde9a6541950452 0x620e9c42f1c34650c745bbc5bac05016f53553c5e90891fc10743a956a16ab88838dbb03ec0502f00c194dccc74a6ad3693c5fc91759d2ba4224538d7a7f0636c0274a4480a1fc21a95970280b7956ae220b57b0071b3ec0514da178063f24653732eb53863a2dce31b630a00a9aa9e296e37e2bf045ba31768bfc1ca03f86ea 0x2a5305d5056f522341150559e549225ea6156b15c9581d59157f0a0edc546160da906a72c28a0123c541141b5b4974573ca2f5ed708ff0c2a0605c1c4cfebc4b9414156a5c0cb110a05aa89373159150f018691ac4a81a0ca822ad58405c9413068d62b4eae4ab22b4d22dfe2a5cb7d85e16f7538a7a5642b86a12ae0748a2de 0x982c4b2b5c213352b536729014170f0183ab5e944eb98105fe880a16c843199c38fb86026917532839aa788533328074a080c16d10f018691b36ad42a10a832b20aa9a11ea71636096730b96c44a8a6dbba6abafe6a5850a9d9876420c12f1ae432c2a8fabad00c170b19471153c31d536aaad4e5fc9007b44841a9c6056541f 0xab26a63a71d29eb4f24607336cc6d008a451254929406a0e5e7fd48024ced145271918e8c64a7a805122b3e18fb8e9b453c31d254aaad4f500807b4481cadda1c648e2991b1b5d597835451f2e2e2e261afc39384ff1cd768bd9463ec1ed847b448c44535e9b36d15a250d0e0e4626bc0a4f2a0b78859728042e6a7d26458f97 0x2b522094c725240c177330c6ddc12ace2a12a83ac6ea1521555cf50022ad728087f94de04c3e15d38f95565419507585157152585d173859529406a0e5e7fd48024c2e36553c72474a5c55305029fe384266abda050b118548195aa98281045953b542817a9d2b731589d0f018691a10a832aa6c82b96a10108f6cd41a33aad4) (l 0xf2332e4ee4aeca09cb6b2caaacaa42b9aa153b1aaf42c16acaa8248ad54461147ddb6cb5a53e12151c94923c36ea512968b2daa56a94af065c8c107a85b0a9c3151b9187b981cfd503feb32c6cb052bcea0fa935c76b2229108b8fa405008a9b0eac7acbab2c2fc0893f36dd2a5981422f04b24af1b2452251fa038378a01285 0x6a75892954206f0a63f400c0445ca6f13a2aeaa02026480b132805d356142a42cb841730705ccd13a1fb61cec963905944a5cbc3eecaf55bd5a32e56450c1a38c39b81a0272dacb2a153a9c58d8459cc30554d8759614db7ec841dc0a48f5213e88a1b4e7c265d583c995460466cd0954f51b82bab572842b75018286a9945e0 0x375e60492429fb26f15b20745954f657090423322eb0968b22abe8140867b3b76a3faa87b98b4ab1ccc6a1e6c9acc442e22f086aa5d20e80a0f9b143c4300b6367b44033e3fc2f6bb54e211224071937831f71a08e7288700f030f98821003152954f553a01046178a210a01b1aae98388b02aa826a93ab3eae6ac16acaad369 0x6bf8cd502d03f8ba0c09d8e5e202d208f7f48d7b5068e02b06ad9aa10a862b58b06ac46b1228bc41d276a9c29889f623c2f0012fe2812e0a5308174cda29c14334129f49ad58342d6505748e60c6c3363146851a011c7aae2f82631b84a027d28811f423dbb50a9e65528bde378944433329888b9b90045d2a00fb05e274bad1 0x8f66bbfda90045cfcca3db49daeb40c3c36daa4f39a4e17c948f0e017848d424354b0a2c4cb15a804147e5b522001809e340405a094fa4d6b402c8ab23286eb0674e247834012c825a0d52756b15cc5c0c36106112e7691537cbac39541d0cc0a0e7e3c1c1ad66fc3809121c9828351046412eb4a79074a751ecb2718c58dd5 0x40126d522ac8cac62806a09a87886d57243aacc3b207db09168e526b42d4c20e6096c628d0a49113423ce00461b3625d15b54315ea557fea37d950d48f004dd38944d9aae30a7315dae9145d1c4180422d1e1c02f02c2e8c24002ad8ac9aa5ca8400280d0c445d0c83a008b69525a25020a8844d792fe060307e982da0095525 0x52d507e2a23e893932a32daaa4634012d029e492cfaa2a96c53cd14544143344d50d50ccbad8bab8e2218a0901d5205581508d8a52c8a531526b0092f2be52f5999400d81401144841b13356d52f4412cfcb3529e8a842b5aaf5ac1cac62a00bed413f9753187b2e9ea0d42428bb715046a1b0ba58837c547bdaaeb0ea9629ad 0xb37b068924032711472b6ab5bec8ab24a1d29e47e2a3ae71f26c328281314a297677c5d073b297ea011c854d94bb1a6350e6e62569047bf945e5d7cb3b84060541318d03362cccb322a68a153a6aa299ad4db778e42513dd50058cb90bbd01d3d6ca00a7ebf821017f0aa82668b2b38a7f2822a5520e960e8e4fd6f47ee8c845) (l 0x66d900b459240148a417ed40a8ad176b01692c59c8592ebd438e2c3fb5b60730f33e4199ec92ff29341fab3907c235e0e28e74a2c48bc9a6ca8eb8dcbf540ffc26a2162578358940e262b10ae105cc3ed906b9ad1ca1b8c4d74b2c8ea0110331aa68a89cd8a517801b65d014a23a9f420c8a9c45d61caa0e86605073f1e0e0d6 0xad08a05252d23225e031a1362a060d0225f7c66212451f28bb790a49c5bd46817dffd20e880aa2ebf965ea7194fd50e88ba8a88d2ebe488668b109ff71164422eab102ad6e55a1c3205014098e0c184d8ae42a060d0a2f5ab080c0a826816d95bb59ad5d850a9d9a524961656815a155d1098f86254d444429fcb152c28ac92c 0x5d114580dd05801106082915844328d05050cd60e50afd14524881717e885099382832a082ae8b23a906194515dac2a52e8ae7830255502517a2eb5d1f356d95bb59ad55357614bef0eb6675597448a0783033e4c8a7fa824a8ba874af9220d2d3877080a062c4300ca587571f2af4214719632e4e7f096c4b7a8753438e8b 0xda629f4ceaa24bfc471058767cd27676e8122a6aec2d10a1324303dd7ac8830ca816ed66b55855f354c941e467f56716e2f88db07fd6553828c0d69502b325fda4f09628f8149202bf96210857f540ff844a4aa7a84d6b42ed58240b16ea03050c95540cd6ab1aaa6aec2be6a9b2945ee82c0088ac833fd47c024a91a4e908f3 0x4fc6106168f141554024bfcc86ef47d46e17ee8aa82671ba6b3282433a3d68c55eb220bea834988a5226170508beff03819765ff52581d9b1b8aa7e30830b4788a29783282b2d2a26c44c4a01948d02c977f2dc1f080ac669d6677977b0e3e09062ee82e08bbb9167946754bb98e20b008c264d638a0d86a214ba3948345810e 0x4a1ac1ced5124735265e734a22a84be4ad688f0e01784b151d52201213a56cd61d5625451fa354e374d675ec839b2ab3981ee310cc683c69934907f9a9a16c44c8a119cd428bc583b19ac5072f3687617871387f95027154fc2e118a984185a3c7d88da178e414352b9cbfd854843450e42028ff3fe4bbaffa83af87628db715 0x5c5839434ba25574d675ec94807575eb220bf283430814a2dafa1284a2e24b923c2f0962a3aabd60e088172824274a9e2b66a4d629628fcb2a0a05e448eb57fe9ca4ff0be4dd20ecec089709c07bbd8cc54c211e7582f1e7d9d305e6f051154252b9dc95f321bbfd4022981502927a805c1422f824882fca1001a0bc7d940214 0x2981ee0e1c2500d130e3e48c1a179f22cad52b6cad8ac5aa011cd96520e6555afcbef0036072814a2151256ad5b7512d4a2738c1378d4271ec819a0814a2183db028b17ff27f8bc2875f4486108f0bcd92c4a12e9e8b2707089f46902892e21814a20ec0a06c33768bcb9785890e238003308478962509449707045ecbc996ae) (l 0x202b7222f660e968ad3c83a53c900546fd02c0a4de896f2f5e0b3621a060621a439f86c7028c081dac7a05545ead047800717a70bc4517a03a793f5028c1814f605e8c98251f62f2f40aaaa24d12d0880aa23e812ec0920570508bf2cafb0465260a32ef47ee900540576056e2831295bd50803abba6b42fe6a695b100723277 0xa2691d817c317bf3c7493c88400589257a03b99835ac2445083a04a1d25a395884e080e1136ad596540143a3d0e080e11369d4d00e6bf297bb23ae0517750108a01a17b70e7f33acd4a4920016bd00ccdac0003a3d540943a0140ede968e562115b4218427018071e9b84a89a24a4d69982814b6ad5b7508c8c5465465de8fa1 0x102eed22200265d054c8289a82ad11f0eee05bc12f410441c4d3328749c88b18847ca5964330f561c4ad82c18d574d6a5a515c5fa4540f7127c1f50cd5c74e95aa2d4400a801c46c2f10862d2380822b3143c066b2448a31e28085c9d70ba330a8cbef1cd9955afc2a450ab9c54a1178d728920fb20c6b2cfa15d780902418a6 0x5135055a23eb503bb816f0483800bd01f17dd49125950e9391166fc6214b2987ab0e256c160c6abb5ba6b52b8be071b54b512354f165c59215b87e1298f0fe881ab601f09bfa8086957c0eae21842ad6af0c93b5bcd22320a17ad1a82ff8be58594e402417c7025a58aec0881a410b010e42ec021c5c6094574b52f34ed61257 0x876f6106415134556315d384d6185c35781c14b6b961b508c8f54d0822ce41f0d8253b70f40120e03a4e400b1030f561c4160e2fb20ad52d060b01c490adc3f094d34208b3907c26fee02a35ea01b5491aad4119c0310fdd48220856624477b5ab0d28b28ad41212c57614322fd1a44ed40079b24021e23908438b89daa0a990 0x76725c725138d8e5453153082fa6148c82f9e01021945f51a117c6207bb90b2d284074c68547141672c8d0b105f6e82e1157814bef30b6663b1cac1488346f95c5f38c13ec8d42b64a0e026520de3b08e5a252695a9500801be50f817439879827ab604dfd745e50ba19653903299005a0ba310dbe15b842a0e0fc280108932 0x8a941c108e67c7f9ff25f56242581d9b1cfc6108f14755408da8140ef6f2100033086ed4348927515587528a36add22fd077b3fc2e1236b45a2fd4482e1512810544226bcac78ab711c0019842880303207c4c4291000c4307b6517d20050dd24b8ff363610e4a51558328cacb45aff50bceb554891650a2b9493877f85f26e9 0x1543a67a9b9747d645534baf922182a3a97fe07248d7c510e8c502883a834a8fa874af9220d2d387050e112b52fdc82321455039247522851516541a95140c550a0ec68516a047a3ce236a847cfc6101d1c32004195b0efe5f14b28e2a91b57bd82e42d88a0b8455e05571c62c43068101d31a1603059dbe52fbc3ad9a550284) (l 0x3103882c0b2ce281000d3b5400d516a00819bc0807830a3aaa80e02e42e8cc2a300b8b14025f7b1eac968d49b56a95c5f7f15b3505bc1c45809d61f56a54124190532f1da4ae32e80864000e6c53e507575aab7a10a5cea4b4a53184af7c85c65c9c5dd50950ea6871d1f50794a58102f5000b5c8af47b0465260a32e1970ab4 0x29eaa58a01b66ae2f8784754042e42e8cc22c5008865f78c5f7eb54198af41a658a92dc6b1a0120564b46a4dab54ab9807942d4f29b601f0852adc4ebd00570d0346a4dab54a01e50163c56b741663a4c28d8178569941f457192d1a936ad52a58a32b81000d3b546118550174660c926d5aa58b14025f7bb034952a2b974116 0x8d2ab9806ea6d5ae0aed69daa7aa962806d9ab4ca8aa8813980d92f0a20262185122358598902b25d31a557300dd4dab5c15dad3d54b14036cd5d236026d5aa55a9dc27348682aa324b3da2fb6078d3286c9c8025bb0348d3292088e610197738acc597d70042c7e31a61163103882c18f574c6952ca76b7536ad70576b6a959 0xa5011156b963455f5296a3a0aa013e01bcb44aca294826b71bc12c8ad4c82a720de3009b722952d1462859e5f9c03b807eb5fac6cda844bf18cbd85ae89fc0071990497df7d80294828047fd80a95af6243f0009908506d45645aa06d5220607354ac9575c1e6988ad400981e6c48995a607e614efd326a832ea86c079a23ee9 0x8a14030c7d3802c0d1f630e3aea88ac68ae8aba8a117b44ab4fb28a5205c6f583bb06fd12e93571bd7d504854f3da886f975322fd695d51f55a8a5ac4ea0e03c1a360f0059110d1c18815328b55739256ba236aa344b63545c166e378e84454041c64b0ba51886df8bd6085fbd4eea080346664723c0da2a3eae0ab76aea2b9a 0x54e0df2059d70340c7e147d512f7ad62e93510b60e788e94cd980317ff17fb03fbdeb8502e00061c088a5ee1d587954ad8d2f18a97f707870cc1077492ce2b48a893e582495ae80e6ea35ccccd83bb0cdc1edb8de4920859e17ae834293b2fe6ccfec5ac2fde24fcf0242ada2a3eae0aa88a3d12956b952a50b888ab9687a37c 0xba5d4521538e619c86d1283dba9933eab5f8d065943231301e6b9394c06a000bbb606861d53c54ad43e2b4c00d7251510878ed914aa54a9c0c0594554c54343aaa117b2ca8974a2864c039d650d1b9799fd81107824750d06fa74d52e531fd0e5a0c66366adfac40add2c6ebbd62e36ac004aea8faa54a17111572d37c8a1529 0xafa0a173105c50ea0ca89c963508bd3201f0d466a318b8deb303e0f166655c4fb2b303694942444ea007d04799bb235e3550036302e0f0e19820ec39189afa596925a554c09893f127c9c2f007373d6700ccda9bba8e0c5077619b838540c72ca09cb599a27120bc256a952841b38c882700d0a42a68aec2a6412c2a845a3544) (l 0x398be60ecdd0b57aa2a98a54949a400040ae0b26669f2986a2b59e15d9574967d59716555989451fd09489f14720a20d0008cebaa64a8974ba8cc4995b7589163b5070a818e572d0a71b138274be5a2fdc1952f12645a496013d723355c8318b808b46a076d41744bdeba5d442d839f1b0635a8d51934e01e0c8970705270628 0x1819bd64558555255d11dc570591363aab362945224009d19aa1c68908cb2941300026030006895a2941614895d612d9b5248c48c13838164441050d689fa8797357f74ac58acd2d10a418b1793040608ddc2a754f3e60ecdd0b57b989525ceb4c540054555c164bcd134308011d9574967d578c0f70684303c983c78097a9d 0xb91c2b4484621c000260221814554d81ead41abc0b31aad6b2e2cd2b472f65537058520e2002ce5030a6a0400104afaa6511c58a15c6595542e2041e146ea0004607a751aa180c2288a119bd43229a095df584b54dca433eaec2d06ab529a5c356fa80475d682530800b3168b5059c12c87a33480f3e4e0b1abb8a0d4ca079b 0x38abaec68d55a9caa10c1d005ac1e7bc699027c02119f940239c801780159344b72b9c9c047b2aa499a19139a8ce056e99200c72a3a30c7dc924518d512ad22a45c0460bc1ecc54386e844225225aa5007b82baa4329e4c00b02a044675ab0a11649d98570591363c681aa107af04de60acda2000a83c85066570e4f04755c75 0xa0a61a319422666e92ba8b1eabd6af22d1eac9030b82870ee8312c9518332daac17554c80e401996250f266d0430540208ed55f55ce1c0a166a805fd59e015fec6d18b2a8572a28256d50a003022c932c89b117f1b8520022c56c5518031531310b555a299d0c2149211330c07b70e7f1f2de60304c00ea932bdcb4c215154ac 0x8aa2aa6bdc0c1b8aa2843dfa002255c16445fd0e256a500d3272bd6b4029c53959a957959c56775aa16ab5a455ee5195e8752914928f4faba3d5c35724b57ba1405cd5e2511006022cee1644d8f32d22a3d3eae8e56cf702a957a0f76800ae0b218438b6f95a3572ee956aab105beb8a81800baea770e209185009b570591362 0x111bc514c24a01052183b5628e34e282c0f8641be1152a8fbaac0a1108201052087b701a012a9aa9f5403f0c1a98c4840003739e8c3dc3430b1d1d609da5058290614990136b22ea5ae2ab9ad98570591362a6a370c3464a8440a0ebac80a28fd22a406cc0f54de6152fde12dae579d4c770b88124650002303d3a9c55086030 0xc222430291e837c22ba9ad2e753f80bea3bac8b42b9695f754b5422002f2649344610c5539464354b94a00e8b48ab1675307e6b7c1ad932e5920946f9a8c6a93504ad2e081d040129c510c1a26ab5300fe9152036607cfcaa9b8466026c82c528110632c60010523868117d5f35e553154ad52857555f95991406406aef2caea))
(n (l 0x812f0f8e043f5354dc3277112099cd422ba27694422906e33ea5fbf061efc611c107ab82c89b153530d3aaaf72bceb40287c7021e64a8a3e1124e57ad6dd53d540c3462f14d47917d579532898aa56a942bf2b322c209de59396575088de2bc6a062ef52803900c24a010a30c9dc2c89b0c208c825592e45569d44c1c783a714 0xe2049194f2da7511826113c1d38b48a8601a1c0fdbcea837c22ae72005e00564d12f0a7b0644ab08a19c7393808f65549334322338493b9a82b74c91464351d18612e52c9460900831a0400d1f3500fec34385005309280428eb1522ad38a69058837c22a4100829043db80d00954d54faa01fd06a180bf7a4d65adb37b94c25 0x9c0ad0205c3200bac28a71c26a89861e87005dceab3da9342036607f75935e181aa754bd6a0b0a4364b01041792b7c4b95cb5008e82a80d1d20b0a43e410488ab4a8ec0b801280a2a8f45895a359cd416148ee0f1a9d0888001165900055995d29b2980160441a70e4f00f9628095abf2a3900c24a010a30c9dc449644d86102 0x2698036fab247e20fae9c17960021215b81aae34dd44c325185321801142e030b082c0404c002d4ae403015ceb196b38c05dceca8727c57217f280028173aa18325184f05c83d602014a260272400007d701a9375130c941f4c8603e780350b907ac04835413000e40ae70076898c57241bf4d42854a931374dfa62b7206122b 0xa539d4aaa161c32800e219950adf39854023d003a394161488c863e1f7c0010c354ad428f46f9150aa528443036aa63bcf0a676d9e50c87db6300b8640195a1108ac0404da455587b0c8185724c228672b35110add36294abc2c1cb01639f8059e543802ee7759f559d543064a007689924150352a15ae300b86401858416020 0x815da404f74ab92fea2200c0459dc2c89b117f4e553a5ad1172a87553947a085b62ae3ad24b3919147aa3f4ef156498ac828f92a5d648f4018249e705e5a8c33969263132ab4533a1690a1a7242266180f6e1cfc13bcc06098d4e3e4c82ac90180c92acb487b2701b28065e5a8c3382e28f59e55385210dde007e26bc7a6ec94 0x2e6afde357e95f35ccd936ad451fc255b3564b448940b2b45add46570a0fda8d6a357b99758ac688618671515e1e09a166e52cd3cadd2d0422f29149ac2563705423920652899253bc1e80310b2806e39c1de0ca47a00c42ca7b08a0c89cd4ef15649aac828f928c54bad51dc3d0060927338616c49f805b0d5c06f62bc30573 0x81d250020dafcab92a9ea59136134ed03d15f50b8e69dde15c255695147e7359e14164faba9cf2b40a87e309de32b9c6e42d284484474918634c07450c9f42280c150630a3d78432059a18043058c8db3511000dc010c162fa560a0e3c5f3462ae89cf481185009bd4b5f557f5570591362bea370c346aa8447854c2f95df0f) (l 0x733931403f189080006ee8dcf4f32afea8128c280dc058d5ae67262afaa5fbf70b0f436cc2c2fcba97556c9ab82c89b0c358c34afacecaa7a8f4088f0aad2af1ac26b41147c16196d400012dcdab77ab7cc8b1592d2a02ad1994030337940bed41c435a986727aa9baba8a9a2ce0a2120e4753a0b8e623d098a5cd7b84002a8 0x51ec85d556354ab53990498d3bb9074a9ea3d1af5010346d50d8601cf7047c36aa7ee78553b6fe793410ea73d2d0548f40545e3466501c435aa7aa9baba8a9a2ce0b4154fc161c5cfaae62a0de2a2a958713a5c302a35e045ae4b222fe518445b158e104741542180d28201fd5cbba55aaac416fb00a061e653c9dc74d5ea002 0xc1e230f6088e4286bb28e7a508b67bfa91e181af51e861dca57a9eb79aaa0a9d286010f065645324a3d51928fd438bd1a443e9050ca6e93a59954c39a8355189c236519c6a9c00608a89419f17031c9032944c929de00c0ec85d40677207e201039b88a3379e4ee2fca5913622fe3d0037cd68218fcf8a7f2925835986f19c36 0x52d4d317b6b802c2eab062baeae1e662206b59294c4383ef56153554e553e508931ae1c0a0f52a4763018d1c1eb3c02bf1ad40239a074d953a508afea140060459265913622fe37108f010181565d4e82a9b8187bd6fb54e55d750c0111ef50317da94000a9ea3d042db25721508fa097ff3e28183b53dea1806b5438620c61f 0x8804f49fc2749fc4e4a3a19c01bd381dc48b8896e2eaaae156081459d155b2ea89ca0b0ea2add07bed123a3788a629c7f1822724672975a056c339217519c04ba6aa65acba2ab649caf89306aea20b0a327f5a899c3116201dd34d22a45a480883d406060088e4280c83d678057e242b44b4bfbeafe1da86b54f553754d16615 0x18500b0451be51102f1a224cc6063270d194fbd2a0aa92e648a24c200c99dc89944dd862f91de0be2b8e9144bdab685f543799c443a0aa0a8311e78fb0625d155b24e575400960f7cfa4ea2f590a8c10061b438e9a40043686c3a8588e86702834448d932002f0a6522b4daa9c7254de6045e4c4ae088e8672f201ae507e73dc 0xc192801da261968836909c02e5fcb011dc0ec06b6297d60b14a9662e372170b352527acc9420296204447c033325215455bdd45c126a2a858a4b263518c000271e2856f6a2d6cb5bab26a6103056856085aad51c547b17096655c0de2e625d48d8ad84af15153126a25742eba6d90900189da4d90a8378da1d64c5283a9c75a 0x3ab82a98c553d55059c15d2009ea38cc0040062c5b0ca359155a51714a2b8ebe93d00b262d7bc4d8b381e2da559a57c294038298b0d284476d7b20aa9c1aba3295aeab963d6a52934400d960e289d53c4e970a0bf50694cb425a8992503f582314a863f60ad1ea233b67162c80a2e0120b2ba74666518d14027c9bfd54757915) (l 0xa96635ac1451f7c80001000533843b94a4440f916000008096a8201096e8ad15ca508bd3b50ca4d910596cb435b542c0acccc443448a8af0f0374af8aab8aff2d1eb512945195d5358d54af1a854e11f05637617f225a6d8627c626c297b48312e0fde0976211e2256ce824288c1443ae56c55f8fc2abb47a2d24daaa6040746 0xbeeaa4cd57098ad3a4a100b65487ff34433f601ee3251481fec272d484d2ead48f3e9234e9161405e540a1965fb98bb1004f532ea62dc015c62cc62bcb8a033cc558c53861440001998a52181fdc04f993b6d0fe10d4acb8201510da87f3021e01fc14a628c097d28811f8456b5508beba5b6d6945a555fe57e1720560158258 0x1719ad3eb556187805b27054bb810c6671eb33f601ee3250ff6139134523eb74eaa4e557298acc69843f378890b7640218b65dfa749227d2030997f56b74eaa4e5572912c569d2509f4802d81e4a98c9752134bab523cc678c65840181e38c63a8153186ac1072709feeaaae16240ffe2993d24e9026914cbfaa9ca317eadd07 0x91b1b5d5971b17b0952d880b0d9feca62d7040afb3380378182c118db414ae9a4e0a9770293886333985144e96c5a98d74c8b050100a800fe325349c4de29c1790807121ebc0460f1b7b932ebf1ba68f26510d40607ad029c132ee043199dfd5100e6d823151da6699953281e6c06090744d7293a41f9c99a50a70320770fa49 0xc7d83cd94c34c543c0ae79bc538a9bb1cb80fe01a414a07b860b6d4b2d9881be00e826b5004b4dca5579c1ab8bba294541be1158596b45ad575308bdd84db0c7b92c731e662d6305ae118ef0a0fc9231d6a495dad63510368b14c73abd55e264dd349ea102e1026101e31c60b05aecca555b10a7900f6637c1cadda1c64b929 0xc169a81ef4b29472338d4e08492d53cbf83295da81840c3fe00112346afe05e55da88c8cd5bf55da900249e695c61052857e232bb529934aabc74556cbaa0580a14a1d44d10f0474298fe29c5aed52d500015b8bca814bf7c8cc85841f0416ba95470d7e8a875320e7f51005c5019e640c63fd332900006662948607f7013eda 0x58102e10263c87330823075b04501a92949ba7195148f3032994f61080b0d9e67292418fc66a161364d10e253044184c6406080124e002db50ade6550450181046db808003f10b010e4a8609e94b256a3b93662f0c8799553281608a228688207caf14857c555c5579652d08f2006326294d26f1145fa271131c0103a0aa034e 0x8b32cf01e94b2447d8158ad7b64d6fc2831141f500b1cad5d8cb1629340e137a906f17362923e257d70b46aa38a8c623338b8808e82a9a82362040004d16650b8a72b7cab340209675c9b146314c1347151856e644c293521055c5a516915b2d43f184efb316ce5195c9248aa206d172d78880124e5331844caaf0134f5080f0) (l 0xd66e566d4a36d93c1e2c1fdf78088a9ee700c720a8f7b6a166c566100420c6eb0e2882773c69d70332d006344c928c72827b2089ee647c08fcdca646d572da4ad16dd554de9153081f0c837c2ca117a38aa96a371bc5c12629010d42d1c6d8ec2b854c8b92c7725402f8154db270352a9f243905ca109c37e4883c048b959343 0x5403590e4db01552c20b9382e15105eae9004f51c7651d4ee4ad86a020154017cdb27027c9a954e1421938084e285ce8d665105e9e03d22c5a59223ec0ac56bdb26b7c24d88be2110eb85a514620b2ba0ccf1728ecef0b32ce0979350bbba2c1e945247c0fdaf876d506f18d082b1aaf1aaa64883545403384031ca686c3259b 0x200207c56b5584567556c165e572d5fd50015d8401cded24b1d4c348325e32566d8bc08051c66001602114517290099978e123e1fbd70acd68d1db92a01b1962c537831538531cc5324e7f0db078d99234deabc30378b9055a859b15b3e00e826b50048456d308bca2ae2808009e9055505088091e8216e4a864037abb534254 0x55b142c42400c4d083553488b0bd0d4fcdf438c98c004f0afda833e0313066c0b157e854020ccc03f21954f5dcbd0d9450b0f004434476918678003e158ddc580153358d60c57d143201a800030f00dae9a29ca012894e01dc0114943aceeafd2ac4b05abe6affa9fcabe4080144b0abe4a00ac1ab341f44b8000096c64cc140 0xda5150f0090018081565e89343202900f7001462ab8eb1b6eb05ad78a15bb48b0c2845e002c20a32bcf8a153aceafc2c08b142ccaa397814075c0c0236cac5ab1caf90348094055139446512a010cc4af22d562958e57cad600c1202180098c8d464dd33a8833059ee7aa287f160158216b9501142b768561557756795895564 0xd2a1d41ff93f4aa2eb2841ba034b82807b089e01dc2400c060a6d5e01b5d3454d44a710d18affaa660315c70a02226a5450002ac72962f210504856f60208c3c148af0130c993b0a2a2328c5008662579182d7e85466c4c00302c42400c58ea2a2bf59b00026098df411a88c5698c5e257fd466754d772f4366142c3c0110d11 0xe025fa6398b7832aa98a8000821c58556c0502958150f8ad016586d4624200ca599f5b2b68b0a01eacee0155040ad0bc2880fe6043d7f55ed4ca3a6c576161a584d6be5ab96c850216800700100b2d1041d80802ea2eb824c6392d4921b83286a1018172c5243ca31404027319895e460a09d28ecbdcb98064fccc2865e06e6e 0x782795e2c1504783ab5e19f58f55ad500898a956d05ad946858ab1dafc609a27632f3c8d435c0717964ea03c055700274f2a230300a468442a2623a569940c1dcee8290ca780e5568c22ad4b57aaa1007f0c7b0f5e09bc654da0860a880138a97865551e300a06a820b3140c50f466901e7c141a45771622816a32a218a020f1) (l 0x9dc20b54aceab06cda84599aa102a3c2f0a215a09c9d040101618408140d59e15c35040100003bca51b4d4687248e619bdeb12adbeb712d50b4fad5ab50ad5cab5fd4aa062bc6a32bd7ca3421e5221f57632826a15ba26f62966c95b21441f8cb38cb1bff431a32be107632b632ae40d34456ecca993551eab5cb3e2824ae9af 0xcf429185009bd4b6a151e178510c328488356775147ecd5248006a947266a840aad0c2550a1c0923126a14ee178510290cb9986509106aceea9aaacbb55451f10c66732de5105161969f57796a55ab56a85e0c6875eb0cc7338818449fc81d9841982cf14865ac01062001c3589161c58416715a215d4508cbc4060041872d6a 0x4597816517804b2082c308cea99aab82b06102c4aa847848b0d411e32a2183a1d0404f93c7390847411e4f2c3504786ca43074013ead03859c6f6380d22a5451a999c00fc65465dc4320007bb0851e178510272bab7d5548fb09774ab555882df6ad40c1dc18908010860a1400ba45fb996a773a20b106f62955a06aae37885 0xce22ea88c8914cc51e2d10aea2866d35161360a272b7d6e05b8940c578d4657510a17f1ea6498271f2f74b09356a2200c0459dc2f0a20585400cb5e89783b85ba04b05861106f4084f15a44aae3784885144800c010e32fe0f662a1c37422041d8043aaa465ed62ab110e5e65a98404b0908f0423a08f9e973ac61401fc22200 0xadaaa1c284520de2e8156f5491f28d44b57ada8b7a284627bde4b532d52b5d2d86a343b18a09764aad7e498a4a10a80019d4a36a287875544e5532ae4a054dc0c6d104e5a50adce0546017b540d51a0610515d4092aab4533a18429241d40b28cc3873fbce49500898c0865a824584660c1227d56bd6c150479840081162d412 0x4880c08662bc2ad1284458541ad08a0fec242f0109ec0de2e5556f55bb5a054c21629984010413b9e378b81996821500c67515e24a046b023ed12b46b3429a44258cdd89bfdf172008b078b0786a828a0f0bc3be4f5880a5822ffd060c215350cc12b4b90d21c1e1597d3559a876d77c097c0e56b8e37b4a9b1589945c2e2af8 0xae2720106f24198f23c2f0a220c2b3e292bac657000215c960125b1a8cc9025388531aea6703e2fcac728a3e11153569801ae5780e55e7505d5c6fb095f050414682a9b7b96733c9c6111cdf357f8662ceaac484b03b3639f8a32b34d62800008188ce582a0b28ec92567e4648043c2a69d706e23d55d163559c964a538c830 0x2552b58a8cae122999b5648280880302f1c24ab00d79d9510b60909619040920f77b1a8c779300ccb90219933a89384d6a95aea967a218587550844f16afacd44800c6384f2c35047874a4307412fe0d003f72122810d46024ae30726a951a84c0a0aad50202183a003f4c06a000bbb6021e6a02a1ab54a0a219c10400d3430b) (l 0x318bc28810be567c3c4fabdb00340803c328505344a07bf582f01e1414a0250174c65098a689491f04022200041b08b195156ebda9107715a156814860e8068f9601fe467120106030d8a9dc2ca80ba63989942629a2519502080043003f68559f50836d72b5aabdaa3c2f0a2088314acc2cf6b6428a3eea2d46a802ac5aa145 0x8880011655b84818f761a823c6542190c1d00d13540ba807f612ee956aab105bed7a8183b8312100210c142801748bf75d14ee7c41620de416b957445983829066773d35aba96d62978510c529257b55eb22012198584567b579d43305d451f450001de5665443dafca0104b2f11100106030667c59b800110116d8a9dc6b544 0xae8b572d429d45031496b502518091d86ca4e120df4525ed488085bc2a015ed5d455d145a4668c0004338437d1466703b6a4b99c9f80baa95e097bc21858757a6048a415af5030773ba500b09295eba29dcf882c41bc8208a5eb22000042c44306e4208b6b544318bc28810be0cc175567c062e8ae405940965e1745abd007f0 0x1f850c0bba87db50863564557501f4c28a0f9e430ea248008f75825fc635540257da4a66ac1e0323b0c8018a022b09214e32cc13bc175391164654006a158260149bc21d560fa6430b02a99a7135f156122c44ff3ff4ef2244faa5f2729305886b328249f0207bb5193eabbc3b962a2b5dd45001611a5bb1508834b611655b 0x963260b651400584852ab414fc901650e7eea0494262f334c0498757c08bca848acd6c150478c40c0080636119c82c048661114974aa858258cae333818830dd88bf1c96a89de6a21bc69ec8b71cdf8551049838a18f852a022c1448f8600915a228bf2aa578640a4c1ae00af01f2b8dfa982723a8841555afce37d546828472 0x81680045b30aa01ec22789000ee0181405e2c67f5a9501801021dc9fa419534000d14c02900348a8cce21cc060fe4d11494a0004c0aeba68d6a8884fd045c768bc522aacfdc63320555ec50ccc5dd8eb12a838a15baf8b06ac32a8606650fbe7854cd9891f007e26be5c42078b48884d49805091052c90335e3293949d42f04c 0x483514d2af0ae951c6600aa010f42d34aac02402c199c530902949aac2ab5aa1130035caf0202beeafaace6091700124846198d05883cbd63500e86a83135d5da50a952b46a1ae38df1b181577943c0b4ab34bf2d64b5728a4abd57275ca294dc0c629c64137d941651a04198d4e0546015483aa181f951490f00448aa098485 0xf9394b4219459315ac52504b41fad411a40a290c3a832d3a8920023dd6097f20c01f54059d6aa257c9aa8020220df918042c70f0641382b093d593381518e6fe2db2a29005d863f592832b33285aa09523c667b2d56bf02f66a38b824c22e8032591a139b05f9508157858c9c8507d404b9db420081dcaca4b54b1552c0e89e0) (l 0x7851c660bc0494e4a808c8e6650b1d4af1214829a726aa98f505d25f55e35058c72866092fdc88085bd4a1c3be2cab1f2bfaa12214107d7001f89af971081e2d29a9646c22dd2a026c6ba4f97349945e65457e6d2875f2cb914d226c512bedf4bc28e33032d1c4b3520911f2f268b17047dd40701251ccb0a17d535d009b2f04 0xc12c10a21fc672c2900443cb011b8338e991580584558450f0670cca2905530d7288066012b8900eb34e4d5337e4dd67588df812b650146e09009f244a584eca3a9c7649aa6d2afaa8479aea4a2f0a3866ecca1780929c95c8e665103c0319a35404058eac24f5048e6fe2863e120cdbac0510f6985565501160914cab5ca201 0x74a9da925835b46500a555c556e562960b55a9c053820501142e2e2bdc0a01541d00d32e58b5c00095e0176da86648b81006033ed41506b28135032035826af2a8665fb94aabbaae2ab72afaa0015318aba4b1a2828b06ad04a3438f40add7f5add4720eec1bf0a9d01560165f591162c500c23b9155c7889616504804225290 0x67bd6099fc2c0ab272cb75797d1a24ff223c8abeaa76b96a99d340aeba2866220c180ce7972f2d56297f3552868329442a74a9da925835b46500a555c556e56e1434114ccfe624c3196e63b0c8416a493840a0828856b54595f98022a1c5c57b81402a83a01a65cb16b80012bc95d930f66a866196c8df80bb523f2d50b8fc2a 0x62960b525dcc24620742a000029895e0415d42e28b0a0004af08bc2e5b6a59fe2802e8f55c549638de221c89063a0827412d4615b8605d14005fc802b66a8f45c54049948f1036675d5e212142e0101d9652ab2b28ab7eb352782e2abea85ca31446080a5881111f5c5430646a024d802895f18a828acd28308d15361260939 0x6c82ed93ce160280880f96c38676cbba8062550955ab51d00d006448a122d20a0206314c1308d4286c40bdddc4f6abe0a040562bc3c0d224550eb9dd2fea0aa00be6d92513e4e62d0862964e57794bf50b93916550e4401e96dad60ae37fa5d7aa5158409c2930115950200c2b2bfad68b5ba8d0e59b262e06656eabfa80a77c 0xf320809089145615f3319405586df1d0d728340180a285c5714c2cebf0eff5049046116ce5b21508f08bd9452fdcce115da4a15bea7322c4ead9d7ea153c20b24ac36a199e711b0aac128a42754302624c51e1440819411533b61717859e041136126b4bcacb799672dac1eb132ea731aca0bf182689c34a3faaa50a821807aa 0x2f6514bf74d849ca2a099145615f31d12dab64bf62fad28c33c64e1162d8abe96118801717955ed63156a9e0753d8450644ddabbca354f4458a110b8bca940208b4b9ec1911143d95524cd0c889278f95cd41ba31955c51ca02ac36f99df482b056496110b8bcaaf6ac22ab0b92a914280f9b55f162db8b07a845eac2c0ea451) (l 0x86358bd045e4961717955ed60f500e6c5170d5392617096528a3182615ba38a8cf4002b1002e2f2b2b2dfcb9728057088f154a222c856f9d4aa019cfea4c9384a632af2ad538c6804d8062c5b716d2550b08be781045e555159354d31126107c02b84478aa511167cccf58cf3a20028a17278104b496ce5b2141a2d2f7fa8042 0x2083a806c32945f08ac50b0e28e423ba16e2514850a0b265172e5cc164d599d768607162baeb6e2d0ea117c0eafa290424b4a04b1d019f34f4a200cf7825d933fd12687e10330ae97c6a2052ea225c38019d85c30bcb510d76b4bd78a56518d082b1aaf2ea90699200ce1014b29a1ba5d41fdb6c78b70d5d0544d0b4a632928 0xd56503cc844095d648194a26494ef03b257541bf184a4a09fd8a5c5fad11ea2045aa002af4b619475fab2499151929714015b4140355e96bc50a5ef8921c948f3d87e20a957aa3141bf665c0a4a0afb518452f2cce00cb4d6e330b7cb5f150e056e020e30a9e325fc138deaaecef75dd444383ade8cb9c21d169be4a321ba030 0xbc80aa5380093975399542b70c111b0ca153868a016d963a7615d6803980b380578804d6a024aeb0805c0865752018c013035252a92445353192856e020e3b8c2a79394449841f9dd30abc72f69258e01bd5da9a12f4a01acdb10e4a4782a84e5929a2ad1c0b8eca3a9c040beb51aca1c8815b2fa5cd69584aeb0805c0840050 0xa508bd9317062030d9f0514e9252ab16a8c60305d43ab80004e8850adc92d7a55dd57c5841440daafb24fe236195aa729997aa9ea4973c17a5430de27c17186f095d4e3808caac5aa2605d43abc9cba9ccaa09a94e45159502de5e940d494aa49114d4c64b71be0ad7aaadb6f1067f35ea3a01a007e71dbaacaac5aa0305d43a 0x4540501fd6c40bdf5e145e8667fc38f8582288900832cae1958a356000446e62b040f844d8c30ce2a2bc3c049123aa56af500dc6b74a8c47314ac3aa410a54a665eaa7a8c64964b1d03b09b619fb258f471f0596150c37887379394039882d22ef520125acaaa9c20242095d4b31751bc299f929649ca67dc2ea8b55c55b7564 0x426050556a81010c1d001fa60350005ddb010f448cce0c0080444298538dd5ae2b42781f02b7af0e37a18b10a945fa9c2ab352c5aa6162d58e50cc680642d57a56bd50312c6a14f4a818a605a8128c588ec365270865f8d962059f8021f2c740c842d5ba058adaa8201d1482856a001d30176968a58a95244eb2ff0ffa80c701 0x6ca430747c006801fd46845f510b170d5ea5000030121a29254003aba46e6522001bf2a040182ba866708c530899cb6154af8dd42b734f645b874b5a26ca852e014958030020e11a1e57504e61563500492e6c6216c960287b83406106e48b2a0e1254b030ab1ef552bc124031465c63a0040c810ae4b0092d8d466480001a0d))
(n (l 0x97146392ae3b11464464a51a2418d906bf5a2d4c2b1211655222f9394982c43580c36de493bbca4d6c44ca1fe078713d8a5b11403192ac5ea56294060eaebc363bcb518f97719a070e8478020643740f0e5aa4d7b62700d0896a2162e1a893ec92bd4a0003c526bdb00340803c328505370a07ba8084440008b2f1d6153f1953 0xc9405582cf72525cd8d463fc51962252bdc1531d4d05a9456d1474034027c06078a4d7b6270779716cd2c64a38ee9c5115c37523a875e672d858dd62150adc3950e95833ccf55b1557858cac75eda920652750bc2c6552a320a47ae40c0084ca44667021061b4b96aaab08412e29c621bd69830020a20b3708d0e49caea09ec6 0x2926343c16a076d417a395ae07caf1693ef15baa95e149c59a1aa88f8eae2e1720c695a350d7063815c130adc9e57871be38588942328bc02c7a866c628d010c2cb2829a42e5342e4b831a113eb91441f8d09934459ab1b31d4013a9754312eade6260d394d40ff0f1bc1584b8acd2c64b10a8ebee429a0f073ea172ba826418 0x70005010888001165e3ac2a01d0623e051ca01f878010e5c8686d4daabaae7518c530c944138b948800686a876a15ba5cf718966a00a4ac210336b19acb6b202845ff2a021202815c7ac025d1d80aeda1c0025c25081d84fb5499292c1a809260291a6ac018010350cc12b4b92721c1fb597d3559a876d77c097f0c590b96b77 0x94514861d41969d4490011eeb04bf906d20e054728adecb51a117c3b5269ee75220019669c19380833387865097312d58420975418336b19ad98b69a8759d0b2dac20b4c184e4425bbe2e401160f0d505141e17877c9eb1014b045f6957d0e0b0705a9ccae5abb2b202d80b61addeb472cd6a702a30ed4931a1c757170c9a80a 0xd1180ff31059c0eb472c5cb39a807e153c1e02a59fdf4d1089f087b1c641b92a20013df7c5c902f875878de0ac25d566d6335889475f170498785c94da8c609856f00a874a1dab06799ecb632d1a8d74028dc12013e4893b28ea71d8c5aa11f251d451c343e38e269b5010163bf0b3029ae804d97827c9d856b1508129d93596 0xb389c36a87aa27122bf6b182d6aa1829a432f6a9fa0d0fa01db81445965f00829ea4c29014d1f8c0f06120a845f0d2c46afd2c5ea17a9a3b25ca054401a3753ca3804518d19881da5803b6a0ba95f0819872888310071d3cb322bc5d36a48fb65cc2ad9a7944278d178d159e2dd55a6d52e4dca144c0d6d8d64fb990a689db40 0x14dc0c7c904c335088007cd5c85190dcadc6e32bbc0d0a33b66c7132e270eac64a1928200511fc9f25af9370a3a01a462aa53c4aa18ab8cabe2fe61a01445f0082a0a4c29056465061212845e6a6c02001c95f80aea5fd4a0678a4d008038040bfa846a4d0c80a403dde05a4141ad925e117a91e2100fc6436eb718cc9337c54) (l 0xb9c215878123649322a6950c901ca693cab1943eeaa57887b349607a6348e503c8a0ccae3010322f95000e5ab02bf98681991a9b05117c4cdf65129c2219060d12c74b6d28843364d6ba514d5c780151450adf538d542a7a55672595d63f500e295c4e205508b58c61750d56015b4eb8371f17d55df5b1949300868a332c557d 0x6c9c1470043febc169102a34b69616c75b217a3c4b7d957ae1e2b08415ea991538678b698300200164c5c024d2bac75de00400af4b6a180d29ac75808fb2c3c9914e306004030302a81a118662b20fb2ba4b23ad8eb7aa8d0e19b26aaf25f504f174014c35156563d5625ac82d245ec40a01008e5f0282ee26f1408344b99c06 0x12b2e22ac4e22cb26d1388453828796940f2fde475001499315e6580546871903e2b8c66499beeb157352b1a94625c0091a5f122ee52beeacba8643c538bdb1383bcb8b0ebc9b4210612cab46b1dadb6a2900162710ab89e8aa91000d9450cc68056e89c6cb032854e01a59673596164058a9552390d96bb401bdf0a00d60553 0x66cb2d7aaccae261c285034ce28d1f0ae22ce82150a1a11c0373ef00dad8554cc3754b9896fbac3c561082d30600405c02422fbaa5c878ac0180102711a63237e18046198b514fbab60940f74d6c85bd94687511f192730282621cc8328ed067b4fd08af08ab138a9a08b71368e470001a0144211166060043ec045978115e6c 0x5615bcbaa99c5eece28871330c5eb1dac4cad10ed6436e0119b1b12c8511c7ea516e728cc9330ce2659895406474ac90e9445f845da1f4c9ac10a3fa2396bc2a82a08602028c48a113c115239560c36a1cabe82f8010182a36c38015069ac51a8bbc8668699807e0f2db51330b3c2c6c6e1b465dabe6011cd03b0cac52c47218 0xaae3b84b71bae81d477a775118af5500069cd3619a37085d0001186575c059a4c57d5620500858d8dc368cbe562541d477a75d3346193ba9b842e8001a6f2bae160059a4c5b38faab2aaacee23bab70ded600c04b84a516616f0044224dcc563b4844d8c38a878123aed423202bd6b782d36b032845f0eaa95ee7a9b81990c64 0xab50b0f070002b5e669fc8b3cd6a862615fb90809016f05759413d845ec4aa06a23d70cca998ac80b824d5e0289de350b202ac6c041ba9555dd469ec09abd54004d8668dc217400046195d70b002cd4d2ce3eaacaac40a16002d10d3b806dc4711aaa8e030121a0a2da8578199888158ed23c0fa18952f9ee1a8588c2219b32 0x83d478220fe9292e0503dc1c28020ba614632a8a9fa247572184998700a807ff02b32d9197b07be295a7947e50c5cae0a707abe40000830324abdaa4174c280c6ed5bd5009792845e602a15c32ab5f84db4502d2ed5ba95ba504ac70b287aa081ec50081e29a830a821812a8506a174d4200c229c4dad45000a0e56654681a73) (l 0xc260cd8162afd0a804199d928297070899ba8c0562542e45720152a82980502cc47a0896f18e185a6d646500fe2e50cbc4e6e11883d6fe220fb802dc1a1f243282c41ebfc1bd474220b059f207100015980c041f7173514ade607b918c71662188e08000d47afe30ce6a2c227857b319edc50004d26e11883d43158d4381000c 0x5881d258e2e0b3194b1ea0806fd65c5a6943f51810be828d82419d3f4fa8950a20646f969950f955457d13420d54d02c3c088b058ec2505e86a7e6fa263ac9449f718310f679296682bea51ab291a934643d5ec95e15cc630a5c4e3daadea804bc96085a6d5b84117980b901895e20000ae0a6b9a218083ee01fe306d301469e 0x3c09b15680b433409ca5857ac815d4531148c3b4c8ef150b1c124865b26ccd4bbcad5dfc0955376f97215b316da5c0544156d7e9c5c2d08441500fdfc5b455bf50097b2de6b7728a56386943211cccb2d41aaefa2293e477d08c759699ae6607012bc4677a8754f8a80be333115f8cda09a846383216c01bf0051014123bc85f 0x3100248c705d4c658fd214080e110c8037a848120be9de46a6ce923181c0466fc1199a1fa428101f10155b04fc61123191de2ae02858ec12225426b0eab82b812ca8ae37b75c9aa622bbca416cb2b20b4e2cbcb862a98ea2d2c25d3c0b4355a0037b40138a12c8144658c45230ed3a8238b43577944e4c0b4eab2c38551a725d 0xa4a3a4b16070566b980d53996298088233c21fccaaf50b0161f500c84510d624466a0194e43b45f00b21e541bc7830c0889415e50c809884a03794c972f0458916ef51080614500c626a8c70a8d5a15b1cb332cb5072bbe88a4231f25198b221a1a9f207ec9a1c1284ae64011c36c1824a8961bbc9d24090c607017d248119bf 0x981975ea0d538c08354112b55585432026952f2585d406f0889c6cb2697228cc265c4c4d00ed4a1270970f50186430262850b8005f884386a110782c2bfd0d32684cb8cc76148c215bb401191c12b7aade4b0bab84a163c53e26b88d318823104a99800fd53700c86571bc32196119256387947222a98ea857612d90a6aec05d 0xe4a8037bb0a461da0dc089862b50ae1adc4bab2b6ab122088031c235d662356625be1c55e55f430518c4f5298390c3310576953005d80318d5df46db0f21aaf295f98ad5caf0a6d54f20e010027b905b02f66a3c38b66230510a8e42f294c2503195aa84bf9811a785d5697049c8768be016442a837ad02306aaccb2fa30c4a1 0xa19819d42a8342d09b84607802c8956e4586d6c05129171bd57f3c37e88d6d003214485d446d9c1701bc02ca2d40a1aaad55960e0e8cd6194afcc0370a375141644c088460d5f8a67a85724504e6065d7a8346111b550c851006f148618050c004b12ff07ac1caed6720061a141abb3bc001e28e0f572171b9a8841ab72d0017) (l 0x2a86813288037e18ae1a96c8de367792b84a1bec34754dd4e6aca11975147122ec1044a4e255018e11aeb31438a238ce925e51828c65f48b07213d42520f528c78298521882bb41c10e2d988c1442a390bca530940c656aa12f89483d4a30588d3c42b0bacc4ab4b8cc11be10b624b9a772287884c57f170167fd2525d0a080a 0x4d91501bca60040c511b6705d9458c56a05989400d80650111bae1ca6b3c01b52baa008831788e75ccd658d638f236c785105b39107aef69ed511d66d8f0a20b6ec2c28a08333a848e3ded3daa23ad250473ac2dd8585141004058e402e652fdd70350b1a2b5be0100f0e5d65354fd50eb46600440220f57b8420a600bf00753 0x305384d73e454b7c2decb19ab6aa01c78ae42987b2fc2d50a24292ca3205c8cc6a412833a8b9e1b80aa00323c818ea5511d5bf50c8f22a451195ee0e03902520f5c48032ca2204d02e82470593dc5e8081c23bd83aa10792391882978f598cce27046f8d38a17f1102e00890b4b5989436977aa20f0dfa4a6190a216c04c635 0x9b65934ba149972cd3e1ad732ea0fad33209ee9b9696080b6d5c757994025fcad17e56aefb661178459354de3a59a96a758914325958e2257194db78ad6f6534892b8ba0a00c228d60aa0400cf0648111a2d99424615df95b28a22ed0b2e1e559a941207c8c952f58607ab8d468962d53bd2d2a34edb81ad336ae2708e5b4000 0x858c90eaa0696e506b8b9c3940a7dd8a63902471adf6b686c59481276719067423ece12b88a1912a1447915d280df23225fe13f0e14ae42bcca617e54025fca1975fa905845e662b2aacf288f731eecc2a1891912ff372b4884d6125004635b6c455e24d92807b089f312dccb9313e08f332ebd1a94ea62b958b03826e50b366 0xba8a1a50ae2ac7ab35ad52b1a288f364c5309f2b950b37a90703c484a426a1c13e6ae81f7972cf37d4923a51500d359a83800d344ca4746bac9f0c604be6b6c31d903ef1207e635fd4547902e46b9c196c7c78755034316212bf598e2809c199e4644bfcdcbe19a65982466506d92b8ccf14d71a474a2a0afe42913011fee4f0 0x27400cf408069e8e1468b6650924957e9459fb28a2acb86d1622c4838ff7860351a35473d305a4d8e435efd62d6a0403cd6d45cae27b88a950a23c80c8fca80de01c4c3940a5d9a206b22830215362fa681f534c52d54e54900534950a216ccf8b5a12060c95d2c08079b4a847022db2afcaad7e091e6530b92a0430b500f0d5 0x88bd44ad395a0b22bb390e5f9f2fa5be166257e96aa507919856e037dd5bcea301ca58b166c571940311a9c62e51294c61af342ca035c242d0c06c65062541959a351183321adfa510b624b83c1154681af7e1e3e8067adad86250138330d77a29504ef358b5737e1989b56f641edc65c3155adb0ff192c92b091c754388d647) (l 0x32de2051236df9c164a29d8eeabb8a66abb4ea08e2ec923a838b88c1aff1d4b0e2c56ae3782484e238cd5b7500e3e5078aa38917440af1aa150913131e6616811c6804621c540ee01ac3114fa5b117a9afb095b38a9cacd5890f1442d81923357e96aa5079198a1b4e7c53a1511c78d53e88c438a819af7188aa171428bf3d2d 0x856ecf2dc0a5c2238d566accafc3551c321ecae42b94a037824238b96ac56e54039015021189544c52388199831155a896b6421198837e705e369dc5df10dabb45115ab5c3d1e7842e12a0925d512b4e14d8998f76715985ccbb0962f5e70f0ab3d2148c3fc8148c6c3c6c2c6c1c247c0bdd596ce3c07383606791626b102bbb 0x62955c3cae37a5004ca22fca702c66aa9f2cc95020b690689b9fd015f87a2cc70b231162955c3cb7d2b8df71234029856e4fa12b30daa58c55201d8a3430c01b64911041815f4e803c20409174dc5a0461ad588958618ded022c58795c6f078b60029427c026950a24dc8104621e5078198c032ee18840e5011c14f3e5f8b7d2 0x11b174580d1e0ef6721df57794bc7975444b88006f8063b9c073b3cb1137d01483bca461da35ab0f2ad4eb8072225d5e285c1c0d6ab3ca233dd41aa78d55c6f4f15c0b832c47372b94ae42966aa389c34e284f8ff09226186617e52e0903144e2066634a7998cf19aaa7fd0101982e09c20d95c61a1684dc230b31ad54ab6811 0x1e547202878cd49e2ff0922100790d0070c489426e572970652f3cd8f9e8466abbab5aa956556e378448724fa363612b30daa58c55244200f211c01c601b627dc1741c312250b4118c0e764b1c70468671e0006d89f73555c8711ce1e54a400dd8bbe5e3909b63114b9860f0de14cfc8bb29041c0790403c29da45be942bb579 0x597aebd4039d09af38b91892bca98c452ecca9b27365889b390a432458a09e2b8544e1a756a978e70a63d1f86391f09684788493ae25a8619eb1b9f078b62434f890012cdaeb8c511709ab04d2a144790193200ccc6d6ad501bc1260eb11cdeae4ab96add280720ac70a19899402891354c65a08075849192c7364601ceb91ce 0xa94c36b9422282e904807e0a27e894022a070210eae3156f14034cc12b1a28d46a54231d2c86a5ba8c6010c957a8a628513d410170c314123fca302305ab95ca54882639510c4ea2728803c87e14547c2b51710401e4bed1b33373f219aa82059901a0b550d00047340ecfab36a1c070585eb8d411b2f1b2b02a764c3189f007 0x66b39ac6cbfa00380aaa4431e28e62a56ad4329f0136297bca1651256330c823b534d732e744497c88b6a2ee00cc6aa5c002e62a84f3714c101b3703c117e1500c228d3cc1176870432fe52e14638cd5bd500e0a534d732e744497c88b6a2f86dcf8c4e572e24680331da93ea3258d54b8005cc550858e090c95828c62951ab6) (l 0xc9866a8a04fadc0014f9ae025fc3144998134a2205d624a1024bc7922f1c16403bc6cfd423261e48c627cd706aae65ce8892fb5977004be6aa8a1a40420c03ab1a833393014b2cc03f1387e0d3fd0094ab1ab30e0c56b15b058dd443898a5bf500dce59196745ac963d520c56b1a2e04ab11496cf4c423676860091ee518119c 0x55831228240655a07104a1b9a09e9c2519d09c0c904a745708576095388458b802ae40229a833f01af3413d1c4003e823f3255c8044df368eb3528a988424fde006b7217624ec79049b9e6199f1aa9b430e3f1a01f5550cacd5514070690118c9624ed882804123dea117870f00c42b9024dcf2a86161958e913fe06ec5df76b 0x10505003e823f3552b53bcb1517e80079681d68e2564a00d927516f3532158609472d03895911053014f8833571c4e5e624243899499730113c460e9ab8de121c55129e18641ce32594cce4ec12a09ae1aab1941300ccc0a6016022205c697035688641317a8acbfd0101981556c33581f118180a09003712ddead16ea2804c0 0xcac82c20e6a404b0915cabb071d6c4550d2543390ceb883c631802f82adceb219b0e23786475543a1864ea8448bd67371bc12198c54738d15175ad826b9c400f215acce050580994c14819fc0893f8d143318a824bf7571cdb770c50a291615d82543696c801a26e454ae20de021b89d442eaab65680aea5d26913508330907 0x1c68b1e29afb1a7cd8701e68ad51e3c683fdd0a8489898f3304704a596c53ea3f5ecd475079042c671a2c78b357fe235f634f845eb40e20c8a9028100c8d0eeb2b8aa0186475164c5ae1640511a68714cc188211730cc664340017a159088385ba5e10a86a8ceb880466e02c400eb2ba5e10b0716545ea9b4f07deb41254eb2b 0x22571e4300e12aebae1cb9ba8b2a6c3c6cb73add6b312f4568bc6571a576540260cae98a54631928e71aa80f34088ad66e4f68ec40f1d82d84a8299988fd4d0004f376095012c530d91a008cdc5992197076095043383041a26e41c8e96355199ee343fdd825401e6cf90222b59b93da3b103c5b0470cc094b007f1fa9c5f66a 0xfb2940bd9a8ed225305d26dd6b336bedd518089e3aeb0438941c0025c253c6a3be3b6825f21504fb36b60f8f4ae601b973ab5caf01107c58c567371bc1614c00f2350cde2398cd402091696c33581f11818aa092661b571b533bcb1008ce0b7b177e09aa96080e8c032199654c4c8232d922987ab0e25641613ba89e9f65e68d 0x8955ae4721486acad9593bc4010cd5c72c777fadd4acfa36ce01864310a1ee5009625fee644ab122e46a7214830cbdd4cd509f603dd3308543703e2301f545b571bee95f4b530d7257b6377e4cbab0e256cac80184b90e2b531dcb3048e71a2bb0af920c6ea1136c675002ecf428483c93c2d86a3804a4f88246eaa08fa3d498) (l 0x57fc4f8289c34ebd5361c60192b69945e0f1fa577563f59fd5d9508bdbe500a3071bdef538959045183c094f77c01f6390254c5e3d9aa380c6502027a049cd022f7ab60c6a500b7ca19b76aed2cfeaedaab8ee5280728ac8aa0910c87098b54a22eabf2a0f00813c4914921991167e500e50500c06e602fb140a1123259cdc6f 0x972f205206601ab8e118c361e4766000115288048395de502060e365c3845e1930e5c2d6235e280df27ac70b69ac6eb172964022f280ff62001be01f6391ce0f2f0e522299eab3148590846620df9c178dac3d636b8e282436ee36e612ae123eacb671e039c1b6f3c8b1358815fdc60bbf382c48d82238ab46dad22289ebb38e 0xe6973fa80711571c3808c7991b875a284604533aeb0a040773817bcd228ed6f05c7971f5008fdabbcb85acfeb872c4422f12c6040430005344fd06879021dc257ca56e304b181010c12be71d48400020895b2c5dc53706583646f9c411be0e23ca11ddaa6c3ae4025b5d4dbfa3b570fdd75020e12802066f7391dac5cb5d4dbd 0xc1c6cb8708bd61deb84a8f217304dbd57754639ab571e3c50c92180dee62806edaca6b5fac94a0108c1317a9863320a8bea03fd8804b3a6064c12d625bde649ea8386c6e3b5dc97477eab8eaa6029bb295738712b264c7990967344a03ed04389536b81c025283534c71ddf6a68ede251429b8b344a2133b5091b3a9014520cc 0x4a38a04270e140025b0f323fd3b03f009a54330041c299a024895b6907754b81f82a1071b95199c8a7619192a6619577566aeb2236e5c01063aa3001241ea117894309c94d1fe9d81f81b0951e42c622efa965b020a1a7cb862e271c28103071b2e1ca2f5a0e70e24c807763fd1d68dc78005192a64084a68ff43639a3bea040 0x4785800004e026b15acb8b222c78b252c20b5eace0b31ae2aa302807103c8807fa2c109b12de3355a2a66032807582e79b958f16325b615b2cd8de90390a41f15d58712b21e4100239dae0e4365800a3256f5681577555c7b450328dcb9b953726c794600247f15df5901673a05422f07872a7f15df5841720502175281528bc 0x8c233fc0c0cdfa1cc0110faa0a7d6c4010221178b5c8eb1fab56b352ad7e082c4b78581b1387e9c5ca6e6cf98069192c1712fab465f78c72d2b76a192c0594d7f33995b456e55ba56c167393546350c838b18a91c8060900753ae9600883265ac5b06bc6678b546255800dfd6b16049161404e020af965d5cce51518566c50e1 0x4973284d102a125298b4529be28c064d1bab264e6e9cb213c1d4a510ce411b514231a1c5ae4758fd65f56eb5afd7f5c414420053b4310139821cfca2cdd18443d8a9025cc38fb98a99aaab8821a82d6042c8d382674780e1000de574655b51fc0d0096cee440a948b1ecdcf94a392ac57bbaca483909092d09803bee7525a529) (l 0xd71e5711556573945ac6a480a019395bc59514645108384cb771408384a00819be1a78633002084189020dd79542c88dd04c342438d1307794a219c9e440855121a7b00906142614b8b404bd87986cee1314c5978b965f50adfc398c26bfb3245b5171157314687500e6aaaaa3505ac00070b465865478949bcae860202c068a 0x524bb2018c928a631a860031f598542b7021e1500c27b0363360202a801f8d8a919ea812f19c2ab89a80422f73d46a4c58b5aaeb20ac30a09fcce856c95b656ed5bc50c927ab7ab2aad84b398caa292a13ac806050150b02021ecd8517a189730e3e2202c6209ec54870fd300099be6918b818e60539d5b556c55ba56ed67385 0xd0a821833ada49dc41423456c81d1ae59896395b6965651994639c0e15090a84bbafc08199831001f970376e1cbde653e32843a7bbca099447910e1544a4bf01bb300c2a13ac854010f050cd8b02d0c2c0309c37b019ef135009ebe2980098571f550031e4ea455b816db50adfc35b0aa32843a7bc87590580a1671ec245950a 0x3f00131d3aad312ee377e0a11c2874938d82de2b4ea00104a1380eac6ab0d2cf4b6ea8d0f232cc2ab5fd75945f84acdab8fa97418c089bd3027d237194beff190a1e192c7508be3d570965a59996de5108d4a5173d5b54a02c6596560c00e83e284108e8ada681041838107c2a0e8ac9e8423a2b27a473c0f79114685377679 0xd08285a4a21528b2a02228605db1cbd336c86420e8fdab94b232b64a7da9504cd3b43911166a874802118a5a1075861c0ab8856785b786ced60066ed50002701003ab1aac34b3d2dbaa343e60873f719dfb50216469c4800c79d0117360a3c372ff746b6db43dea6f0c487981b0402a0cf4432dd5869441df658887d5053e010 0xe8379ebb8030184116c803240cc4007e1d24656c96333ed543811e8a5d019580f303e3caa41061427042969ac02ae2159e16de0b40cfa6540f5f9196ca4fc0de59b20977050b25052e1d1b05475c0009c6e103ab95a804b4c6ab0d2cf4b6ea945e29e12b36ae3ea04fd05d9c872fc5d71856c94021548de3891fd095f000c08b 0xe8002631216e1d054e1c06020a893d28975011271f5448fe846c54163ceaa24045c080346e58a8ccc4410c40b0a5d8e3dea67a070622c7544c03f1ce465b7566158e8b5fce4a5d06328bc089bd348dc652fbc5378d6ca84bf84bd83e284aa11458d8f4fd14efa954a4656c96d3a12bd09f0442a54218050b49030a863643212 0xda28744ed0e4424bc72b7415387a6809a0d1303331118cabf6a14b80074d4ded84801819bc0608403169adb80808e566ac72a020423a6b27a03dc24533d03844c03f2a099810b234f14a46dc343d2919592232d305431f4424f82cd08d8ab66a003020dc8b543b58003832b9ad5a1816cd36a9bd71bd31dc120061b2519bdb05))
(n (l 0x16e37ce0c8e0c3fe01be309272686c5408b8545929e74d91c1f47d20590c31163a807e39cc2b172a3ae072a280118ba8046328bece4397e30af427c003028046d2510a9459501114302ed8e5e9989830ebed90c841d1fb572964656c94fb550e9a068bb56d3587042364ada2a286c966a811b5bcd614325a2768def842364a 0xf02eca52510ac0855121a01d15587c508541c6fbb8031cac4c1875f061045b200c90331163a807e1d24656c94fb550e86011b07736b0911420e7420d16f2d352d1c60b41ab6c943a068130e01d4180f8a10a80844cb1692f1cadd054e1f8806370000483833d007f23280b70684d07426c55b050001d0004c76e1d050189c382 0x1193de262c5eae712bbf182b9cb7a2811f49c0a06969c3b68adc28265151393faad7e91807c52303e2b52fbc0002008141843ab66ac072bac70a29845ea628e65859b56615088daa690415127a5454af9a8e833d188b3166051b14c2014c6facb1122ddc414239534b6c81d26b597d6295bf14b235abd082850c6c864248bf4d 0x948dd464662af973baf86192cd514c061b5b132e13f666b99c065dce5bd164404701caeab5f80403020aa287c2a128ac085b86fec09e0d1c76e165010db71d48e5b4cf8264c006c263c6fddb13404008cefa9bf31ecead66fbcaef823772071d49e454043da660972723b57395dc53da97a82ae7d57396be4881516c43d1644a 0x940008b35fea08ac5ca704c998cc8daddc6703c320ce4072ba97bb132e13f666b846337d0c4c1011b6482f5232b24465a60a863e895df6d142ae03581943a4740d0696702c0b9cf4aaf99ea6e5e2b5c99400374459548aa1513366cd506b865822b94a3ab877f000a701c1d6ce0192337fe5977796a323a305ac9bb8c36d8040 0x660396d4064e2a311c5512f421ed5785541d1595d7541c2340ea14122e6c38408d02382e228541c1f49c150706c047c65aba0ae6ac068d3b70afb28e806937aa10e67a2192ca8cccf56cf54eb6e946f53cc3e8e0b966dbcea3d528b218472150221b21548e23728993098f17588b7074d0101131a5e98834456a4f2051087b8b 0xbb84c06266540375472b7aa682baabfc20e963856108a65855afc10007f042c7448cba4a2b762cf2b94a97df12286408bdce5749463019b8b342ce8b6a2cbcb2fa92463388e8aa104070201d1f80052842a01f015da36f2baedc10ff488248e38746f94ae2060e0c40e6a994cca8464ae62d0c009c27011f57c99563a246e7a8 0xa2875f34b6c86420e92c2bf6b71b83e03010666d9052219615e151c807e0982163a17448cbef14def50005403e020961732558d4122665420b5dcd508a140315a124e48805f6eaacb4a68284454536066000d0972e54eb6f55bf575d03a9dd477a385e151508ab628b572e500075619111430d2db219083a47eb2c2b83eb5f80) (l 0xe797906724a801dacaa1a170011d55521a04c3807400a5085403e4b0aa503a37eb2839600021b60178548e1a0c816d2ce4397807912c16adb2c65850a1818a0cbc2b272443aaa682b7aaf4a778f0acf2a843bc2a11af91078cc001a12e5ca9d6dfa899f208775092f7388c7f386652916abaaa09acb94001d5866d6666222864 0x57139020e1f97450284d19602cfbf90c0a0646bcd6c63ea223b980f8c021cb605a4f0f5abe0a012255b354130bae31fee8512b08be5150151c3b1c3759493c3d6b12abf0b702568eb8ce84a08fb7866147d09433d1988b08160e382621e3a816cd52c8c60fee2e4a4b772807e046cff70c9242bb6af52b9ab692dd2aa57299b6 0xf06cd59655c1fbcf38513560157f6a0410db5b91ca1153a4668f5af06cd59654457b996fb50aa67b809e6ca142c4aac18247c956bfc28faae04be186480c082a8af12be2b6aacbeb302868388e01d3d48015a314207c1089966d2dc4bc6d95bd5998820054048c268c6d02cd82c5b1f4710d1ba134e3c1cccfb6be9d2d8c7d53 0x1f1e04d8a38964f1d00564e90534b5a12068e83fecdbd8cc6f14badc05138b1602a1356fed08a96b4e9069402a0c1e0246449de04d8a8f1740e610ac9d2714b0d71a0d345cbd40b64a9d6a3a07fb135e4106562709ff781362a3c5d039842b2749c52c6834d172e226ea05b254eb51d03fd89af20832b138aa39b7b198b16f5a 0x47395d855d0b6249540b8de048c02ab6b0866139d72bcd2a28726aa086f9413e9d2e85b124aa0445f78d09b36ca9ea4a134607c1b1b70cc7ec806481988790951ce576144bfa6ac4bd9be5121e92550201f970c814324a4aee2bd6b69aca76baa868ce409008ecab138ae7a928423f6270564714c713c7a28d069a2e5d5c5d18 0x593a41ff65c2aa5f08c57198b16c333b57b809846657e188be0159d628508be5c594d6bf7496555c15432406f2abe8b6c2cc4b31a8242201db2aa1a4a86727902e032911e158219238680cc544b3129bea31c12af7013791403b615435822be6a2e022192d75745603985402091dd572e61f045ab0204d98074f52509a303e25 0xc2d00403f1a102622fbd48fc284d181f232552822a2e0e926c614c90b42205be0835730bc2d1964c275c62a2ced5ef7b809becaecacbeae9354236efb2a24e11abaf92168440b7c106ae62741faeecae14d50dc7ac5ba498e1ae341d5e1a9f5508d6c195f86fb293fe6a2b82b2faa08eb92cc00260786a2cbeab30054b613f71 0x99f7656795a756b75b696555bc16f151ce59508cdb79857435d015d2211f5475dc74b7e2105a6041c21924dee03c8e5440618b9e283086169d59ed47b56c8453432c705493fa1331ee4b6898f70d44052cc3d73b50090bad34aeb2d44b3b28f4a09f09676b2d42b3aa804341c5f09b717004003a9b0716c50213870abcd6c024) (l 0xb56a5508be5a50536732e45647501014ed9030bfcb2adccf9402434a117b6caa9ce619752aa4717bca6f9290a8e359341c672986f95c057b8049c47f89bf0e0d9026ec0204a48eaa603aeed57194380ccf2da263cd31e01170d5c554c8a50040800e0a625e908a7156731ebf190a1f17bb35d4aa9bf85af0671c574bbd94e318 0xa603aeed57194380cce3c0e399c35138e519033b0c16095298485444024e23fe624477af80537b204e1a2c3f038de12923a9e48888fa025637372a25f02003851a809997c3d48991b9b025e95109cbccd7f0256530822ed5941425f18b199edc383e115e8cca0b1e4c5461d916e23fc276c8a71002631257e19f2860a0121a58 0xb4219571d440027b3695ee3bea49a2ead44b4a049502cfcaee2c07342cb4a9d6e4a8047e5788a406b84e5a1ae222dc4f0ba1323d44290a4a2adc85cf94120c21a500cb4b7b28cc58bac16f32cdd2e03a8d0ebeae2cfab4fadbab33a90a8e3b9344cc138e51904a93570c7e0676a61214f7009388ff98911de3836409c3458128 0x2b13869dc0a59eaea402a6af582f87ba239160a2e888f510a4721d9f2e7ea300120904dba1d5b8165d5be1422f39061d3e53f09246e4a9b8af0aa2e9694683f943804007000d4cb56a9a6094eb72d532335a6feef2ba5c07402d44b352e30a11d0d7465971664508c73012a76e0a9c8998f707f538febcce3d9587ab950c548b 0x81cab3c2b33aa90394e159097b37176850ffa24ee91c950e1e3c9550700800e00113be72d482442ecae59a8f20800e11117a100ae0f89db037b026e8b0f50e518e4f8e4d84e7946412a13ae3a9e46522bee409d300ef04a91a4273cb2a3ab199ce4b84cfa515335584599a026759196e404a8e498e47a4acf3449ce430c01eed 0x27c96b25289bb336b1d571d6f4564efc3baae0ba68396eb517f284607039664d049ccc7b812fb90ae3aa64a754c6002870a35468d88c6a55bad7a298875519280bedd29caf382ea9ce61972cac5eecd6fc35f5e4f415a1169150090f2e6cb7a2bbaa117d52a399c567d5a856de59e1473975665536dc23d2540240ac2482b314 0x5a503c7295cc5705c6647eba92e82ba12fc743283087962c5a4d6985cd96655b856be5a8d6039ad422f64e8b59d5681547d1e4398e05d070888bd0069a264cca025e02564d5d4a3f013831731c5034ffac48726fb2db879d54a0085312644dfc2248625b4207b90a9a0163484d0e428dc129ce61897f1316397e6b93cea72ec2 0x281e396ae6ab82f09d0eb19e6eb3328268257816039b165e500c4492027c266c028ceca3a9ec749123d0ef280af54ead20e65a835892ad1bf4b8fd5e254e17e2022b0879522c20ac16d302021410272d27280d7090b2781182928c961af930797516e2bdfe1248d82d3217aa91572168f5e401561c11757b8f1288c24d1756a2) (l 0x23d5784733cf2acd6b85354371ea4372536023ac55f15bf0f12c07372866425922be533408ba137e0e0f2ab8ca21cf953adcb573d532335d4cb422d62af8adf87896039b94325990a6fe099e1423302bca8cd4f70385c8a9561308ccea270d37c16fc3c2b01cdab3ba806e3504cbeb9ea906a518c8c05b891a6478d4de545d2d 0x8109df59dd6e4521d67209dc804bda16ef284729008044ef9cf5fe910bb2b966aac51e4889e03744276c04dcc3252003dda5669c50b914caf4c54d5c0224cca2204d02e81651117a00ef09d350839ae09545013869dc8b30a85670563459e9abba4c28a523d53ab21146679a16a6584df15bf01948de2580e6e590965c1f39a6 0xc4692f4b17baa880d5743fabe99148982a8799fb3280b5caaa2317a55e8a621d526466b2cd69d810e9bf8cc008266c497ac568b57816845aa16e55bf17e3d95418f2a0b7abc4a0f1234c81f018510b392ce6a6dfe94a093844a2f2eb683b939b3fdc3330cf2e0fd0432a22bbd44778164bd00383a01968916a75ab144e1a6f82 0xc73eca103e2d7b4694e0a32402a3aa13c68e5793118f5002562b45abc0b422dcaa73dc1f0e79a395118b2a134e39def3107c026e39d65ab61c2555888bd2cb405a77d164864dc3012567793d6898107b39ce6012842ab0f8e37e859ce312de29732ae02a9abbfca00bcb6a34239be9555df44521191ca9cdb0c9bfd90da38d2d 0x25c0167259cd7c241806507c528211f15089010a2557816785aa16f058580baa1009a51102c8065a222f402660089e778412ded0b2cf4a54d5ead534d32c885005c427848300ca0f8e37ccab2dade0b0b0175420134014cb0f52945e946245ef1425e3e2a11202144ab80abc0b3c2d50b72adf8a0c7b7eb12ad10b5529b7e04e 0x950081087912acf8b5528840210d5c4aaf02cf0b542abfe1c1fa504ce83846026a740d6a207946a83030d10b552d8ab742ce4b39a9cff6b00e02306dd8d084f19034d57fa218004ac546ae98506b7816845aa16fb574171655b37f1844db7a7974a52ebc514f2093c92a656dd2574d7c241806507ccf0f9accaa5404f5821f9e 0xab56b2534df650213cab3ea8248246a88473690191e406f7fb2ac5093f3e0100077c52b562806c2f5a027e791109b8b00ceeaa02d319a8014502f0968ab0b86d5f8581d4194a12fc4d0ac1a4e45592d5e557a5703593161e0108ab551c4f583e2dbb41df155ae9628580c56de273fad5ab75aceab3b2916a9118d6453a228274 0x73b11362e3dc8ca56a4a27bc746d32a9d14e8b97a28c807384eb8ea71195c8d497295610e8983bdbaabb9062450b0b5a9ca4de4cf086eef645d8520eecdac0144e5d4a210f377ad00df013f08c8e878f2f721408e85bc243ab49897b0f80ca50931aaa781abdebb4287fdc6f16b58e2ffa256bc5cd16fc3d2ae3022a1553e2a5) (l 0xe31e47c020038002e27bc74bc792745995077b4291768e958e93a13d9172c5cdd461f51102ebd373111132488aeaa8940590e0d0b1a1006222646b93aebd7a871dd7599882025fdc5310803111326dcaeaa9bdb888011c11436e54c8ea2caeb191aaf03535fdce575d666208097fc01d2309f316fe747c667a8c8b38a09ab8 0x5a0f8a11ef571bc47184f387ed8133606a3122c5d4a4a1f2f475063cb312d625bd4c5eabb21429ab8d08703c484a4aeaa2af08792415ce19c2d436df0da5090805d5120a4e41c07009235a0ae41d331bfb18afeb7218c5e8342d9144e5d4a1ead714daa0aed0878a5236e12fa78a405188882bc8a957498d5e50ccb5fd673019 0x66a699e6e4914aa401f0e1e032c1d4b16fe751c667da08ea1ae40fdb3a7e37f72c2e70d4d473b93c206a8c62f41a15fca59c5013869dd6a88abbaaed2ee674eca9388f731ef2129cd43d4c02c56a29239492a9097d3c441730a805f750213ccb3f2d5cb812844337120e4c37b6356eaaaf43a6e5194c4a2104f98ea7c9804fcf 0x1080b3d167c7a13fe6f5c29401784e7658b9d541308255327a7940f5f7615dd57a1704550c739dd7a5426f9d5720ef8ea1d7c2d1851f289b6f5004838ff71c82412433ae40259c08c562012a1080fc0038c79328514a754c25070566a69b00b2129cd62b505d1d4f0417436bc06701197848a175acc58946014cac70456b9c2d 0x1ca21445c72116e1d8950c8045201008292cd7aa1100923ed9a4141228f9a4139100e260c27c5009847209b213d6846107b02763ae6d3974f5881412418a0ca508e97a943e4073d2cf6a75bc75ac255c759d597963c00b1e04ecb76ceb183342323777262086e0f80ca27528498d662c6c6c89ea1d5f127b2cbceadb6442321a 0x3e4a395e9b8a10167a1b013bc993d33d7d0858e28660926940309e72b4ea9644671c933e3af88af5d28e44ff5d0012c8c4e990129bf8c2f0928c24b259b92452a90c84567f0ccd8b86a8c553704b89eefae 0 0) z z z))
open T8 in private def allData : T8 := n ad0 z z z z z z z
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c0_ok : checkRange allData 50 0 (BR.at allData 0 0) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c1_ok : checkRange allData 64 50 (BR.at allData 12 226) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c2_ok : checkRange allData 64 114 (BR.at allData 21 898) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c3_ok : checkRange allData 64 178 (BR.at allData 22 761) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c4_ok : checkRange allData 64 242 (BR.at allData 23 717) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c5_ok : checkRange allData 64 306 (BR.at allData 24 659) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c6_ok : checkRange allData 64 370 (BR.at allData 25 580) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c7_ok : checkRange allData 64 434 (BR.at allData 26 531) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c8_ok : checkRange allData 17 498 (BR.at allData 40 818) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c9_ok : checkRange allData 12 515 (BR.at allData 53 97) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c10_ok : checkRange allData 27 527 (BR.at allData 67 194) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c11_ok : checkRange allData 17 554 (BR.at allData 81 836) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c12_ok : checkRange allData 13 571 (BR.at allData 95 384) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c13_ok : checkRange allData 7 584 (BR.at allData 109 482) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c14_ok : checkRange allData 27 591 (BR.at allData 121 455) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c15_ok : checkRange allData 27 618 (BR.at allData 136 402) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c16_ok : checkRange allData 9 645 (BR.at allData 149 366) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c17_ok : checkRange allData 10 654 (BR.at allData 163 843) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c18_ok : checkRange allData 18 664 (BR.at allData 174 948) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c19_ok : checkRange allData 24 682 (BR.at allData 188 419) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c20_ok : checkRange allData 9 706 (BR.at allData 201 360) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c21_ok : checkRange allData 13 715 (BR.at allData 214 610) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c22_ok : checkRange allData 20 728 (BR.at allData 228 63) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c23_ok : checkRange allData 14 748 (BR.at allData 242 21) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c24_ok : checkRange allData 13 762 (BR.at allData 256 560) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c25_ok : checkRange allData 11 775 (BR.at allData 270 839) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c26_ok : checkRange allData 10 786 (BR.at allData 283 115) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c27_ok : checkRange allData 8 796 (BR.at allData 295 547) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c28_ok : checkRange allData 26 804 (BR.at allData 307 586) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c29_ok : checkRange allData 12 830 (BR.at allData 317 553) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c30_ok : checkRange allData 23 842 (BR.at allData 326 496) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c31_ok : checkRange allData 14 865 (BR.at allData 336 345) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c32_ok : checkRange allData 15 879 (BR.at allData 351 195) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c33_ok : checkRange allData 12 894 (BR.at allData 364 1) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c34_ok : checkRange allData 13 906 (BR.at allData 377 849) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c35_ok : checkRange allData 16 919 (BR.at allData 392 162) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c36_ok : checkRange allData 7 935 (BR.at allData 405 83) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c37_ok : checkRange allData 16 942 (BR.at allData 417 700) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c38_ok : checkRange allData 14 958 (BR.at allData 432 90) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c39_ok : checkRange allData 11 972 (BR.at allData 443 352) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c40_ok : checkRange allData 12 983 (BR.at allData 456 897) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c41_ok : checkRange allData 15 995 (BR.at allData 469 17) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c42_ok : checkRange allData 11 1010 (BR.at allData 483 442) = true := by decide +kernel

private theorem core_false {g : Table} (hp : Packet g) (hm : NoMono5 g)
    (hm6 : NoMono6 g) (hj44 : NoJoined44 g) (hj53 : NoJoined53 g)
    (ha : Anchors g) : False := by
  have step := fun k ci wi bit h ok => checkRange_sound hp hm hm6 hj44 hj53 ha allData k ci (BR.at allData wi bit) h ok
  have h : ∀ j < 0, Holds (val g) (unpackClause (multiLits.get 9 j)) := fun _ hj => by omega
  have h := step 50 0 0 0 h c0_ok
  have h := step 64 50 12 226 h c1_ok
  have h := step 64 114 21 898 h c2_ok
  have h := step 64 178 22 761 h c3_ok
  have h := step 64 242 23 717 h c4_ok
  have h := step 64 306 24 659 h c5_ok
  have h := step 64 370 25 580 h c6_ok
  have h := step 64 434 26 531 h c7_ok
  have h := step 17 498 40 818 h c8_ok
  have h := step 12 515 53 97 h c9_ok
  have h := step 27 527 67 194 h c10_ok
  have h := step 17 554 81 836 h c11_ok
  have h := step 13 571 95 384 h c12_ok
  have h := step 7 584 109 482 h c13_ok
  have h := step 27 591 121 455 h c14_ok
  have h := step 27 618 136 402 h c15_ok
  have h := step 9 645 149 366 h c16_ok
  have h := step 10 654 163 843 h c17_ok
  have h := step 18 664 174 948 h c18_ok
  have h := step 24 682 188 419 h c19_ok
  have h := step 9 706 201 360 h c20_ok
  have h := step 13 715 214 610 h c21_ok
  have h := step 20 728 228 63 h c22_ok
  have h := step 14 748 242 21 h c23_ok
  have h := step 13 762 256 560 h c24_ok
  have h := step 11 775 270 839 h c25_ok
  have h := step 10 786 283 115 h c26_ok
  have h := step 8 796 295 547 h c27_ok
  have h := step 26 804 307 586 h c28_ok
  have h := step 12 830 317 553 h c29_ok
  have h := step 23 842 326 496 h c30_ok
  have h := step 14 865 336 345 h c31_ok
  have h := step 15 879 351 195 h c32_ok
  have h := step 12 894 364 1 h c33_ok
  have h := step 13 906 377 849 h c34_ok
  have h := step 16 919 392 162 h c35_ok
  have h := step 7 935 405 83 h c36_ok
  have h := step 16 942 417 700 h c37_ok
  have h := step 14 958 432 90 h c38_ok
  have h := step 11 972 443 352 h c39_ok
  have h := step 12 983 456 897 h c40_ok
  have h := step 15 995 469 17 h c41_ok
  have h := step 11 1010 483 442 h c42_ok
  have hlast := h 1020 (by omega)
  have hzero : multiLits.get 9 1020 = 0 := by decide +kernel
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

end OMA.E107H3H2R2H3R1H1

open OMA.E107H3H2R2H3R1H1 in
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R2_H3_R1.H1 := by
  classical
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R2_H3_R1.H1]
  intro g hp hno5 _ hno6 hanc hsp1 hsp2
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
  have hanc : Anchors g := ⟨hanc.1, hanc.2.1, hanc.2.2.1, hanc.2.2.2.1, hanc.2.2.2.2, hsp1.1, hsp1.2, hsp2.1, hsp2.2⟩
  exact core_false hp hm5 hm6 hj44 hj53 hanc

