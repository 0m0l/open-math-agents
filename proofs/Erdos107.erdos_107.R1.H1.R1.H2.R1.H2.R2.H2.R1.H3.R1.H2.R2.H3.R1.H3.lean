import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R2_H3_R1
import Mathlib.Data.Finset.Card
import Mathlib.Order.Fin.Basic

/-!
Bitset-based SubRup and mono5 proof certificate for Erdős Problem 107
step h3h2r2h3_r1h3.
-/

namespace OMA.E107H3H2R2H3R1H3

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
  g 6 7 8 = true ∧ g 7 8 9 = false ∧ g 6 7 9 = true ∧ g 6 8 9 = true ∧ g 3 4 5 = true ∧ g 3 5 6 = true ∧ g 8 10 11 = false ∧ g 7 8 10 = true ∧ g 8 9 10 = true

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
(n (l 0x52737a4b956a92dd624479def11e737907451285d08d50712350067378459cde00527bc129def126f378459def41c508d2a483657625aa08712445c90d68f9bde41c904e074125a3a6f355c796b00677bd5b786a05277bd174523571e5a95c896a56de5a95b896a 0x9277bc01234904a737a4c956b004a7bd5c786aa7f2f7a4c978b9325eac12347e066f3793b496a00491f80249ef8a50d615d896c5722da94b795a81d048c012489a3e737801458900493bd5c896b0127378179def9725eac12358952de55a07213401277be294357 0x8d1ef009bdef048d5e53b497a57625ad5c786b92e55e01459ef414508c2347bf571e6ad9fbecd861c8d409cdef9365e324d97ab4a91cda19435841cd04a2b73580d277bd3b786a86508d55d79ac86509601249ef93255a94c7956931d626187234126f7bc49cdef 0x575e5aa4d97ac575e5b22b745908d1f7812347c535e56801249b092737801349f4f125e80124df575e1ac124589026f3794b895a86dc9620541230048d3c2459ef575e1b2071234531e5692b783a0048d1c01249e45cd0969febcd00491fd4c7b5692e55e8123479 0x916265d98bc9765eb13b49784ed21a95d8cab571eda812347b4b1e0e91a283557226ac01247b0049274014def67f36f89bcdef67ef7382347bd06737bd3b586a048d2241234ef971daac2347ef935d624124cde00491f001249c005f7bd9fbcde004927d071435 0x48d5c4578de93a5eb11a48254f125ad5e89ac865c9621972344a924d82347be00491f4034def1e6f7be4d957a57a26b65d97aba3e6f3a5e98bd4f161ac479bde93ae734478cde09162715d89ac67f7af1071234004933401349c004d22479cdef93255ea9fbcde 0x82504960912484ede5a92b493608d27bc4579ef4ad20d8029cde5762da8019bcd4ed65a94b796a11737bc059def9725e2e09123493a5e365e97ac4f1e5aa4fe9cd57631a99fcebd825c49012347d0049ef24d978b93655e24d957b04937be4c9578414904e094123 0x49f3c0134df93e63791a4723005f3bc079def5ba72b417cdef9f662f029cdef066f7be09412893a62f64e978c004d2781279ef52de560012479864916024589b531ed652b794509167792c893a931e26c7bcdef57a32b423579f93662f078cdef1e2f7be092134) (l 0x4d626c12347f00533bc478cef57a36b15e9cad08d1f3e2b936a8b65eae09435893a63353c786a41c90d52a483500493381245de004917d3d786b4f165ae3e478d93655ae4c756b048d66e0871258ae51601347ef939d6254c895a004af792b483a531e6ac012cde 0x11e6f34478bcd00492fa0951484ed65e93d786c0492f7859bcde4ad25e80124bf049226c0145ef81d04d4456abc82e45e13c496a57626ac29bcde571e2ae7e98bc52de1580129de8648d1e4e789c01e73780179ef8b1d16479bcde4ae24e94c7b5a0049ef91a4835 0x4d1e6c014bef04922793d586c865c9213c586a8a5cd622974585762eb0349cde08d5e74017cde871c9602347df08d1f364e78bd08d5f7a2b735993b26f64f758993655f12d893a005ef356f9cde97a5ef62c97ab575e1aa1942570526f3507351297fa7365d978c 0x5ef37a4b756993f677a4fd9ce4f126ac12359c936563024cdef08d5e714d79560091f7e4d97bc05177bc159def5362568124cef16737bd5d9c6a009f7bc23579b825049e094158004d26e4e9bcd9765ef13c786b00533795d79ab04917bc0134ef57a2eb61b2347 0x93255ee0951244f5e1a8049bcd86e48d0059cde004937a1b425811e2f392a4935126f37e2b45890092fbd5d796b4f1e5ae4e756c1e2f37e4e79cd93de27a4e958d051626d3b495a08d1e6d5d7bac8add2256e9bcd52e255823589d86c8d600127de1e26f7812489d 0x939d636197458535ed580149de08d1e7a7e98cd091627a2d7459091737801347b935d6720b912409f37be0911344f165ea4c95ab93656ac478def115e33447cdef4b160e907121486dca256e9cbd05e73be7f9bde535f1580bcdef4a960d859bdef009f3bd5e9d6a 0x4f525e907251382509622c947a86549221b9248115e2f24e97ad1166f355e79ac4f121ad2a57364a921592b495a0048d3a3b45898ad0d5c245bde0916fbd3d586b81d08d40479ef932d5a929345705e73796f9ecd0492f3a7fe9cd004afbe5e9bcd86e5162091347 0x49e74012def93666f14d9c560049efe4fb9de116f7be4f9cde93f277a4f9bde531ee253d49ab93de7795e79ad09e77bc245def01337bc0149df935d63079bcef1e2f3bd9fdece0052f355d7c6a01f37be7ed9bc93655aa5d978b00922715e9bad5ba76b014589d) (l 0x5b672ad1645238648d615d7cab57631ac0349ef86e4d1e7e9bcd5322d5a19723505e6f364d79bc865cd615d8b6c08d5fbe2cb3588708d611a57269fa62f65e76cd935d5ad2a7836861c9144589de0d5e2742459bc86d0d5c47bcde9fae3364cb589419144801234c 0x4689cda192348939673401245982e45225e978d93a55f401234b97a63365e97bc4691c992b586a005167a0751234a91cd62b435811e2fbd3c495a575e2b11a47251166f792c795697ae734124bef00517365fe79e004d2fa4fe79e4ace5e80123ef4ae24da7ec9bd 0xd1f3804bcde935e2723f49de00a77bc01279c0049ef40124bc004d6264f789b86e4d60079bcd46d20da5e97ad005167412359d0052f7e7f9cde579f6b014cdef4ad1ce8458bde97b26f41245cd04d1e7d4d7c5a8b2d1667f98de57a25a8129bcd4691cd62c9456 0x4acd1a92c397a004d3392934584ad58e94c9b565726da80279ef825c5212c586b1e6f37c27bcdf57672ad5e8bac935d62c349cdf8ba5174017bef04d27bc0127ef4ad25a92d586c008d1f824569b93655b12a45364a9e0d64e789d9fb62742789de935d5a64c759b 0x82e44d012349f86e4de13b587a4ad65aa19423741c548c159cde4f165ec145bce8f11aad2c497a4ee25a801245e8f116261c42589371e2d2c495a468dc951b4726048de7859bcdf009226d3c896b049177d294538048e7bc1259ef01167bc2379ef8b91e364fe79d 0x5ba6eb4245cef5faf2767fb9ce93715a8024cef08d5f3e7fcbde006f7bc02459d00937bc02489f05173be2d978c08d6270124bcd049273424589f04af3bc12cdef049e3355e8d6a0a6f7be2c94584289cd10745130926f391b28364b164ea2c936a41d148c012379 0x531e15a9edabc4b124e82389de005ef7a4d789b01e27782347ce529e15a2c7359009ef340129cd004af34012cef93b5e700134cd8724d6013589f04d6270457abd4695c8d4d79ab005e6fe1a9235005e7364ed78c11ef7bc458cef9fee7796f9bde11ef3be1c4289 0x5177a3e458d051e7be4fd79e468a0d801349d93fa6f14b785a931d6ac0179bc00d2fbe1b7359005ef3a4e759c026f37e7eb9cd8b1d16c4589ef8ae4d1e2c945b005e7792c583b116337a2c73580049f38278cde4b5e1b16d9bac048d6324e78cd05e337a4e789b) (l 0x9315e2c01279b93b27363e49cd8b11e2d3d796c82451624f97be0495e6c12349b4f12dea4e97bc4f121e93c486a04927392b57364f125ee3c478b5b632ae1b4368122af38145bde0516fbc1234bf048d3791a48264ad25e00245ef08d626d3d896c00917792b4956 0x8ae4d5c01cdef5fb366d6e9dbc82c491d4d7b8905ef7be1c9458051627c02459c052f7bd4d8b5697b66f25fd9ce8b65ef12d8b3a53671696e9dab04922725fb9de535ed6412589c08d1e7c12bdef05273be1d92ab8b652ae0952480926f34129bce4691cda2c47ab 0x67f7b34134cde01ef3780134cf5722dea4ed9bc01177be4f789d579f2b61c9378048d67a4d95ac86e48d53d597a012f7bd2c8b3a12f37bd6f9dce0d337be4d78bc935d5b012579c9fee3380147de871ca252d783a9fe633803479c8b24d1c1289ef575edaa1d9278 0x115a7364dc5890d1e2767fd89b67f7ab27fe9bc935d6b2087235009e77a2db78905e277812789e8b71164234cde8b11624145cde116f378027cde052f37801bcde9fb62f0789bcd01e27341349ce93d677801234d09e6f352d49ab09ef7be2c7489004933c13479c 0x9ffa3364e75ac09e6f791a293508d2f38245bce67f3ab61b9278004a26e4c958b539e6b12b78458b6516e2db45957a6eb15d7b6c048d62e1b4289049e3792c486a049627a7fe8bd979eb342358ce535ed694c8956531e1680239ef0d26f342789be009e27823579e 0x8b10daa1b42790052f3a2c4379048d338059bde0116fbd1b27364b1e4ea2b456a93ede792c483a005177e4c59ab4f625ac0125ef4f525ad19253893566ac2359ef4b561ae4f579e091e7bc0349de536f1580179ce4ad14e92c4936939d5a4079bde9771aac034cdf 0x8b251ee2d947a09677be2c94ab8b6515a1943578249160029bce46d1cda2c936b4f12daa4e99cd08d2fbd0a4712005226c1478de0066b353b487a93a5e2e3c47ab115eb38457bce468dc9a5c87ab4f161ea5dc7ab4f565f24d578c011627a5ed7898b5162423589e 0x93df37a19235711e73bc49bcef9ff67380249ce871cd640347cf8b24d5e2c435700527392d783b4ad60d95e8c6d93b1e34145cdf53625594d7c899ff277814589c0522f352b583a115e2f40249de9355e2e5fc9de8b526f22b73485322d6a4e97bd06f37bc127bde) (l 0x49f7d4d9b56832449024bcefa7b2f3402cdef01ef7be1b23494f12d6a3c94788f516240134bf1162f340134bc4f125e10a17234f525ec09bcef93def7a4f789c4f561aa5eb8ad4f16de8458def469208d3d79ac08e77bc1235cd005167012389c005e33412357a 0x9ff62719fdeab975daf12a784501e2f799fbdac8b5d16e2874560915a763c47890093379274536011737a4c75699fb22f67dc89b009ef784589bc01e26f034bcde82c4d1c78bcde116273402347d4b4e5ea0b94585762df12c49ab0048e250a371200492f42789df 0x8b2cd1e4e75bc1162f380789ce0916af18fceab4ad21a8179bde939e2f12c496a05e737c012bce009efbd5dbc6a049166c017cdf93a56311a24350d1e27e4e759d86dc9662d745c004af7d9fbeac825c4e00279ce08d1e256e89cd4f626b01789be00d1e240249cd 0x8f916264cb56800de7395b79684b1255a3e478c011626e2b43891162b7858abce93566f24c57ab4ad24ea4d58ab162b3793d456b009177e3d47ab53f7a7a5fd79e008d3bc0379ef11eaf363fe49d825c9200178bc4b1ed142357bf579eeb24f78be539eeb14c7b6a 0x115eb3412589b93a62f21b92570048e6e5eb7ac8fd16781359ef4f165e2194238872515a5e978c86108d84578ce4ad5daa19523786148d93c587b8f51e301459de0166f3401459b0916f364fe59d97fa6f012459e4f16da8478bde8b515a53c795a4b1e0ed2c4b56 0x97e737a1b924504af3781278bd86c91655d9b6a8b651622db45c57a71a81459cd04a73be2d947b8b251e01248de46920d82456cd0966b351924358ae5158259cde4ad1cd801245c8b922f4149ace4ed5da96e79ac8ae4d60249cdf8ae55e22b94780166b351a5826 0x8d5ef0034cef536f16a19224804d1e768f9abe8304d1e19745686dd22402489d57a76b15e8d6c05e273e1c947811e2f3e4d98ab87651ee1d947a009167c124cdf8b65e2d5ecd8a9fe6f394d9b5a536316a1c924852e25a812469d5726de858acef872de269fdbce 0x83245e24ed59c4f15dac1478bd86a08d619723887248d24ed58c8750a254c7b694b1ecea1d927b5be6f3a7fdbce15e77bc02789f935d6f27fd8ce9fef378014bcf9ff226d2c563a8b64d1c01479d93b16364c758b571eda56e8cad57a71b62c978b115ab7817bcef) (l 0x9e737a0c94788adde24249cef4b1e56a0b41274ade55a0b71240af37bd5f9cde4b1ed262c789b831c4914d7c594b5255a0c41278adcd252d7b45939ef353d495a004d2f458bdef46d6098457abc00522761d935800522721d937a4f5e6ac01459f04d62764f78de 0x8b5cd661b7249005ef3e4d75ab009e26d1a7824091e2767eb89d9fb22761c23478f71e24034cde8adcda23b47891e273780347de821c8d04789cd824c4910a34120926f7a085126115ef792d497a4f515ea2c945a00495e40127cd93f5e263d97ab8b651710a2713 0x871c8d012357e005e73c456cde4b120d90534128a4d5e14fdebd115a77812348c01e26fa8ebacd005e27a9ebacda3a6b368d9abc85c88d25d7abc09167367ed89c532256e7edabc0515a757fde8908d1e741289de9ffa2744569bd09166f57fde9c8b6cd1e4d759b 0x57671ae2dc8ab1162738789bce01e6f392a795601e737e4e758c82e49e029bcdf09e2fbc12bcdf049ef3802347c009f37d5f9cbd469e0d22e97ac8bae2b27e99bc531e5aa2e945c0e6f37e3b94788248d1c01347908d5ef65d76ac4b624f014589e468d49a5d76ab 0x8b916353c896a11e6f3a2b436a468a4d92d783c93ade364eb78c57f79e63f479e8b522ac48abde8fb1e2413789e4ace5e22e378904d27352734566ff7b352b463a5bf3af52b795a4ade4e94a7956931d5a27febcd0049e7a08713486dcd60078bce09e2f382358bc 0x8b50e256c78ab4f115a01245be97ade24024bde0052f781234be008d33a2c43ab8ad0d655e9b6a82d09e62b4379005227802489e08de77a4dc7ab8b90de63d48ab46924964e57bc4b1e1ac57abce8f926f4145bdf93adeb25db9ac46494de4e57ac4ad25622e458c 0x9fa626c024cdf8ae4de02478bc93a62b21b925a4ed25624b958a86e51ea095478011e37a1b947882e51e22e349d1166b364e99bc93ed67839bcde4b15dad2b4735051ef395e79bc051e338148cde93215a91b572600567bc0145ce9355ead3d45ac00497795dbc8a 0x49277e1c924a8b64dec1245cf04926f012459c87249165f9bde049167d7ebc8957b35aa2974788724aac129cdf4b2ad190a12340122b362a9456091e37a2d97ac8ae4dea2b947a09163793d576c091ef390a471393a55f109123782e492024bcde4b9e5b10a4912) (l 0x5e33be1c947b872516a7f98cd93b16b61c947a871d1652c453a87649612cab36876517012589f8771e261c748908d2f354d8b5a04d5f341459bc86dd1655e9dab8b6cd6014569c051e2f0048abc122f7be091357051e3352845369315aae5c96ab936d5aa4e58bd 0x8710d656e9bac875ca2e1d72599fee3782357cd8b24eac125def166f3bc12579f872495c478bdf0092f7c478cdf5bef73a7fb89d04a27364dc56ba3eeb780147cd9bdf3785789de4ad5ce80159de871091e4ec589871c9ed2d583a4b624ec2368bc871ca2c4569ef 0x8724dea07123585d48d93d497c82448d412359f00516f60b914500516fd1a79354f571e812389d97b1e365eb78d4f625a93d456a048d5ec159cef97b5e724d95bc005273518452393dd67a5f7cde535e6b21a9234048d5fc135def0495e7412589d8b655aa7d99bc 0xe737bd3d49784acd5a93d486b8f652ac347abd532ad580179bd4f165a91b78264ad15aa0c91354acdda904122357a31f53c4b780066f793c48ab1166af23c578901162723d5789005337d0a472346d24d61d93ab86e4d693d4c7a832452012349c86d0d651a5736 0x8f51e2c01289d09162761b2348092f7bc0789df8a4d1e20941378b662b12d795a429e4492d496b82e44a22b945a004a6f94c9b5a4b125ac2789bf571e1a4278cef4b6f1160c23478b1d26e0cb7898b7115a1c234904d33be4fe9ce8f252ad5e7bad048d5f64f98ce 0x92dde264cb78992dd5a027bcde932d5a42789cd9f6e2724eb7ad8b4de2401239f0048f3c03489d82e4d20039def8f651e22ed49c01162745789df86495e12c397b8fd27350a4512011627d2d4b7a4b4e5ee5db7ac011eaf00478cd4b525a8278cdf8709e264dc5ab 0x5e2752c463a5b226ad5f9dac57e76f034789c00d2f7a7ed89b092277a7fd9bc4a9e0d023789e936d624278bde09e26f412789b4a9e11a2c37899371e262c43588b11e265dc789115e2724b578915e26f25cb7890d5e26c4569bc0491ef02789bc11e26f20b4137 0x8d5ef8278bdf004922c178bde4b560f11a7925008d1ec2358be00af37a5c86ab4b121ae6e7bcd04a26fa4e75684b558f13c48698b71e262b37895b9e73445789d05e26f412789c009e2712a79360a2b3792a8935469e0964dc5694ad28da6d7abc5ff7a314c7958) (l 0x81c88d24e7abd8708d6801347e9ffa6f68feabd4ade4da5e7bcd0a2af391b482609e737c4589bfa3fab362eb78963efab403479e4b121a4078cdf05e337d4d7cab09167393c89ab066f37d5fbecd9fe62f95e79cd57f3af61b935700a6f355fdebc8b9e2755d9b6c 0x48f383789ce00de2780123bf00d2f3a3db7890de27792c563b4ade16a6e7abd115a7392b895a04a27382489ce9ffab364e76bd8a5cd22197256935d5a04568bc5be6f367fe89b4b1e51401347f81c44d0279bce4ed21a4027bce05e2f38236abc8b9d1724e759b 0x4ede5692b796a4ace5a8259bde56de62a5eb8ac8b91ef24e59bd4b52cf22d49ac8b951764e59ac9395e764eb8cd93ae2b13e45ac8b952751924380966af65dc9ab8f916755fde788f91e740139ef4b1e4ec01239e00d227849abde11eaf780123de115aaf62c3589 0x495e780145be97f66f0145bcd15e6f341235be57ef228578bcd0966f3402459e009173a2e438915e337a5fe8ab04917395fcd8a095e27a4e578993562f13c78ab5b62eb23d46bc08d5f393b79688b915a4024bce9371e6e4fe79b008d2fa9edbcd004de7812349e 0x4ad65e012379b0566b361a92360526f7c047ade0126f3a0944789fa6af4058acd0d26b341239de8f65eb001235982508d61b92584ed15e52d576c97a5f361b92388f926f13e49ac576b1ae3e47ac8f923341458ce93a56f11b45260562af0058abc93f962812389e 0x4ade1193c456909673bd5eac6d87249e15ead6c8b651695e796d8248520029acd4ed65e229447893a5674247ace46d1cd519245709233782478ce4b11cea4e97cd4ade0d92c89368b115ae095127004916d5e796c4b1e4d92e79ac8f922b1092437095eb39192437 0x916f55d9c7a87649165f98cd82449140249bd5322dea4d87ac04926f4159ace0492f3d4d8cab93b55aa2d957a8b655ec12489f04916f4127bef04a6f795e89cd9bdeb794d896a931daad5f9dae04916741245bf97e6378127bcd091e2f55f896a4b1e11856cdef 0x5227bc4569cf8725e2e0c9248115a6fe09124787652321b945a4b114ee1c7789831c9220cb248875c9241489cd86dd15814569b5faf6701489bd876d224178bcd5322d6401bcdf57a72ae1d745905e37be1c92580092f3c148def8b526ac148abd87651e00248cd))
(n (l 0x832c51d6fbcde0051e70235cde871c9652d593b979dab4047cef091737c0245bc9395e352d583b579f1b55d7c694b1e0e61b72484b66cea9fcacd8710da01289bc86d09661c428b8b10da66e9acd05227792dab368b115a8127cef925d5e24ec569052f3bc148abc 0x5faf6321d729b9355eb0015def575e6322b436983105ed1b495646d24992c6b3a936de312c573a01ef3bd6f9dbe8770a24456def049e735afbcde04962fe8fcade57a31ac1258cd57a31a95ebc6a57a71ad5e8d6b8b10d1d9fbdae9ff22f67fc8de8b70d610c1258 0x515e53c498a93e57393d78ac051ef361b9236048da2c12367b048d6ac19bcef83245151a45234b224ee5ed6ac875c9622d7358579f5b22d93574f15da908123687649e92c7a3b87509315d7b699ff627a1d728982d0d1c019bce8764a2e1d79bc57a75b27dc89c 0x46d5cd91b58364f571ed1945784f52de93d58ab4f566ad1b7836005ef7d5d9bac975e6f24f759b04e77be1d735901e73bd3a78574f115e058cdef0066b78018ade86dd16a1c923593b1674147abc048de755d9b7c93566b21b923a048d6f62d937a42450dd3d587c 0x4f1e6ae09123704de3781357de04e73793d796b4f166ac1237ac93f167a5f9bce8724dec0145bc048d2f15e78ad97b62ac12349d048d37d5e8d7b8f116ac0234cd8765eae1d47ab5362de90a1423005227e0c414b048d33c59adef048d2f53c45ab4f565ed1a5836 0x461149904121382e4de12c596b464d0963d458c4f125613c495b5b6266d3d48ab4ade1aa4f78cd4f5316a1b425793e5f793d795a864d1e11a34250e6f7be4f78bd4f52d6a1a723493de2f11b382693f567a09513782e48d53d496a825c560148cef4f121ec1359de 0x832c9e62cb4898b1de260c712886c8d660c212b4b631252d7956825c4952d4c564b531660c77894b5f1669ecacd08d273e2ec78957e6f782359bc004af3d4dab5693e5f3a4fc79e93de33a097134536f1664e79bd4b561aa4eb58d93e63356c899b86d096a0b7234 0x4b52d695d78ab4ae25592d4b56428904d2d495a8ba5ef51b29360049e7c279cef8b24d600129cf825c4a02489ef9725a6c078cef8b2d1595fbcde93256255d9c89464911e0b71284ad20e62ec4594b1ed692c4b5a4b5f1592d7c89832c49e0cb12800926f12d7945) (l 0x4d37be07512615e26fd2d596b009173e5dc78b15e273c247cef8b516b13c5a6b81c84915fcdbe004b37e2c937a8b262ad5f9dbe8b7116c01289c4b5316a07112457a72f55f9dce09227362db489936e2711a273557ef7390a173482485e001289f8b51eae2d48ac 0xd226e4db9ac464d09c245bdf4ed15a4045bdf97b5eb005789d93fa7792d596a00491612c79ab0166af20c94584b531e92c48ab4f561ed3d496c0162f792c4b7a8b10dec049bde8a54de11b293482e491402459b4b5e6ad2d48ab4b566ad0a571282515e00245bf 0xa277823489d048f3785789cd011f37a2b7568872cd600347be0d1ef344567bd00d1ef4039cde8fae734023bef4acd1e14f9c56464d11c023cdf0048e7003489c8ff526801239d0048f340123df8f65e263f978982e448c0123bc8f2de264ed7ac00d227e093478 0x49e256d79ab009e6f82389be0e2b37801289e86a08d818acde9761af24d7abc08d637856abcd63f7aad4c798b5ff7a6d4f896c00519f51b783a531e22e4c769b5be76f24db56753df5694f7d9c57df6b16f7dbc57df6f14f7dab5ff7aac234bde11626f55f9d6a 0x51e27414789c051e26c14578904de27c13789d04de27013789b04d5e24134789049e27c12789d0495e24124789049159c12378901e27bc0789bf011e27c04789e011e27404789c011e26c045789009e274024789005e27c01789c005e26c0157890051e24013789 0x11e26fc4789be11e26f4469cde1162b34458abc115e27c45789e115e26c34789e0d1e26c2789ef09e273c2789ce091e27c24789e091e27024789b0915e2424569c08de27423789c08de26c23578905e27bc1789df05e27381789cd05e26fc1789bc051e27c14789e 0x469e0d51a7826469e08d17453645d149917352645cd09917253645c90d915342341c90d907143641c48d88acdef22af7bc8abcde1e277bc789cef1e2737c789bef1e26f7c789bcf162b7bc58abcd15e27bc48acde122af344789ef11e277c4789de11e273c4789ce 0x5ba26f16e89ad5ba26b16e79bc5b626f16d89ac5b626ad6d899c5b5e6f16c79ab57631a55d8b695726e295c8b69529e15d3d456c4f115e93c456b4f115a93b457a4ed15e13b456a4e515e12a89454aa24d92a79454a9e1592945784a4d1e11a7923469e1151a7836) (l 0x86509e21924788648de2187456861c95a187246861c8da17423682dde260951788250de209427882505e209247882451e209127882445e208712681d04999fceab67f36b99ecdab67af6b19ebcad63af6b17ecd895faf6257dbc895be27796f89ce5bde7796e89bd 0x92e5e264955788fd1e263e47898f522b23d47898f122ae3945788e511e22e47898b51e262cb7898b122ae2c45698b10da22b47898ad15a62b43688a5d15a2954788a515e22943788751e261c478986d1e261b2789865d1e219547886549e219457886511e2194378 0x97a62b25dc8ab976e2b25db78997662b25d98ab9765e265c98ab9725e265b978993e5e264ed8ac93b62ae4ed78993b22b64ec78993ae2b64eb78993a62b64dc8ab936e2b24db789936d5a64d98ac9365e264d58ac9355e264c98ab9325e264c778993162ae4c5789 0x48d1e13facbe4feb2f64e756d5bf7af26d9abc00d1e756d79ac935d5e69feacda7f6b3a9fcadea7eeb7a9fbacea7b2af68f9adea3e6b3a8e9abda3a6af27fe89c9ff227a7fc89d9fee27a7fb89c9fb226e7eb89c9fa62767e989c97b62b25ec8ad97b1e265e98ad 0x939d6b5afdebca3faaf12d5a3c4ae25162e745d5362d664d859b8b5cd214e7b5911626fa4eb58901e6f3d1a793609e6f3d1c3826539e7340234799fa6b360b934747114da4e75cd63f3a6c078cde67f36f19fcdab1159fbe1935780d1e3780139df8fa52740456cd 0x97a1aac2358ef0091ef82368be4ed15a002347f049e3390912478ba52322b9348004a6f11b29788badeb14c796b8ba52b22e945b00d1e7d1a283486c8d292c8935539e5702458ce8ba5e311a2734a3e6f343478bd8ba5e358fbeac93a562e2b956a5ff7af12d593c 0xd1e7be2e745b57e6f367eb89b57e7b362eb4599fee734078bef05e2fbc2459be00d1eb81358ce67ef2b67fe8bc4ad21658fcead5ff3a6d3c4557429e091afcebd939d6ac1258ce4ad68d845abce979eaf08abcdf08e27bc28acdfa3faf36097348a7eeb35afbecd 0x53f795a3ed78953f395a2e379c8b8de362e378c0de26f207312511eaf38023bde04d2f783789df8ff92700349cd9ba2af16f9cbd09159f96f7ecd821c91a2e74bc42c90d4456bce08e2f3a6e7acd47120997fce8b5ff7a2e1b734805ef37e4e756b5befb364eb569) (l 0x97ae6b52d793c93966f219523846924d90714130566af40178df8fa62ad2d796b8f91eac0234de4b565ec459abd468e498458abd095e7be2e758d8ff9e7a3fb79e04de7bd2c346a93fa6b63fe9bc8acd6240123be8fade263fe9cd04d227a2d35898b8d62449abcd 0x8de6fa1b437900de6f00379be00de6f446bcde93fa2ad2c5a3b08de7391a382593f9e353b485a93fa2f64fe9bd004e27823489e5be27364fe7898f51e715dab6c4ede5612b386a8f922f63e478b4ede62a3e48ad4a514dc459bce57a25b15e7b6c936de70259ade 0x8f51ef001259e93f96700459de8f51ab22d478c8b51a700245be0116f380125be055e278045bde8b916257fce9d575f1ae3c758987108dc49abce126b37a2e45ac4a9255a2e43578b915b12c78564a964da1c42598b10d6a2c43594b1e1695c7b895ba2eb02379bc 0x93e56fa3b95784ad1daa4fe59e4f966f11b37264f121690735264b0e1aa3e457a8f915f0147ace93a56b11a4526048def01237ae015ef38157bce97a62f0158bce15e7378358cde008d67a4fe58b4b161aa4fe58c8f11a6d5fde8a015e27a4d57bc57ef62a2d458c 0x562b365eb9ac86a5158148acd810448e1b3579004efbe3eb4bd936d5b23e97ac0d26f3a3f49bc115eafd2b597a04967792d376c4f925f61932780d5e37a4fb58d975e2f22b3579048efbe3fb4be8ff92f803789b004d66d3e597c97adf3412389b82e44d53e5b7c 0x916b395c897b0966f3a2e94bc46c90d53b476a97a5eae2a745642c9c4e2e43bc8b10dae2943484b12cea4e95cd93a55b22b5789095e26e0b93574b926b10b4978429e048237ace4b11cd24ec7ac8f25e2c239cdf049e2f11c482593ee3353e795c4f9e52e1b9237 0x8b711622c93684ba6ce81457cd049737e5e87bd05163bc258acd42448d0247abc0915aac2456bd0915af12dab468b24d691a28568ba62b0049ace82104da4fd8ac4b5e8f21b927a93615a8248acd08de378247acd4f51db22e948d46090dd3d486c8a5115c2349cd 0x4919fd4ebc6a5326da812467d53225a8124abd0066af4127abd86a4914124579865c9141249de86509225fb9ce04916f056bcde16af378124bdf5766dea2d93788648914127def0915f362d89bc04a37be2d935a8b651ad0a12454289d14129acd091e3341457de) (l 0x5ba72ac1459bd8b6cd5d5e9b6c051677c1459cf536257048bcef41c511508143611af7be8f9acd87649201248ab57a762a5fd9de00922f54d9b6a0491a714dbc8a0566af8159bde93a5ead5d9c8a162f37e5ed8bc8724a2e5e9abd53226ac124abc872c9261c7249 0x491e765e9acd5be7ab41489bc872d2261c748b872522e1942450522f7a4d87ab877116a1dc45983049214d798c875d2321d94564b120ee1d948b57b35ae1dc489875d2714e9d5c875d26c146bcd81c491a1db7890515a7d6f9bac875d2260b12485726da61cb459 0x531e2ae2c956a979e2f61c729b9ba2f34134bce5faf2352dbc3a5baf2b56f9ebd4b626f21cb2894b5e8ee1c927a00526fe1c429b4b524ea1c927b4b5ece80249bf4b558e94e7c5a871d26d2d7c3a539f1b51a7846872d1581247de42450940456ac47eaf394a7957 0x4ba316a1d928c5bde6ba2d93bc0051e7c23cdef4b55cf12d5b3a939d6f61c725b4b564e81357be08d9fbc0379de4b55ced091278435e0922d436a4b55ce99fbead9ff22f94e7c6a57a2db55e896d871c91e1cb25882c4d622c534704973be5ec6ad579e1b41278ef 0xa3eeb3a4d76bc115af341289bf08d2f7d7fbdce5bf36f96f9cbe5fb362e0b714853631594d78ab009e3368fdabe6bf36fa4d76ac63b36ae7fd8bc67ef2ba7fb8cd8b2cda0235bcd86c8d5e9fcabe535f1a81258cf87709ee4cb567535f16d4d795b535f22e1b4347 0x4b164ee5e76ac875cd612c5b39875c96d5ebd6a876cd602368cd5722da18ecdbc4726ce59ecdbc4b26ce94e9d6c5bf3af92c9b36875ca722c46ab8b55ef21d524c00566ae4ec78b86dcda64db7ac8b655f22d958c85d095a0c42796bef73a4d76ab116277e7fd89d 0x8b64df12c573b93b55f22d59bc97f62f14d8bac4b128da1b924a46d25ea2d956c115e33e1d43685ba36b21d428b8b20ead5e7d698750a321c4369875092e1d43575be7af24ed5695faf6b21db289009e3394e7d5a86e49590b1925539f5592c5b3a97a1af01258ef 0x4f1162812389f4f162293c589a8f162ae3c56ab048d3340145cf0562f354e79584f966b53e58ad4a9e4d4128ace471e514178bcf4f966b0018ace869c8d90a23174288cd25f7ace471e48e09717882d0d5d5e8b6c9ff62f81258bd535edaa2d5347535e1694d796a) (l 0x48e3354d8c59048d22d1e9ccd048d5f16e8dbc048d6341458de8fa62b64f98bd4f971f53d598a048d6b93e587d4f916b64e58ad0166b793e79ad4f9e2b64e9578051e7781458bd57af5e8149bcf048df364d958b4f1e9ad3b458a87648e24d958a4fa35f13e5c8a 0x46114de1d937c4f5e2ae1d945a051e7361d957b86e515a5f9ade4f569f12c376a82548de0742368324de21c979b04d62794e7d894752cd60c714b536f2264f75de471e4d4018acd82048d40178ce8f25aad5e7d6a4f16628459cef0516f3e1c923805e2f7e3c86ab 0x4f925f0135cef8750d721d935c4b0d5aa1c435b8750d661d43ab46d25e012379f86d0d695d89bc87652ac0478bd0495f360c923412337be09137800de27059acef8754ead2c3a6b162b37c1458cd97b5aae1d937b115e7351c457a15ef3be0c92359725e6e071236 0x8d62401357d46d14d801357a4b0e5aa1b42394f26de8135cde052337c137abc8724eae1c94ab8710eae1c47ab0126b791a49358244d215e89bd8710d5e3c97ab4f965f40235ce46d24d91c49365b2262d3e597aa7f2f381478ef011e7793d487a4f521ed5d8b7a 0x576f1ed3d4b7c04d273d19347804d27780149bc468e09a1d42588f516ae4fdcde4f5ed6a1b42374f5f1660c42374f51eae1d9257864c95d3d4b5986dc8d13d4c59005eaf53d498b825cd625fd789048d77d3d796a4f565aa4ed59b4f565ad3d5b7a97e5e269fecde 0x82dc4d13c498b93def3a5eb8cd97adeb53b48578f255e00139cf4f1ed6a5fb8ce048d6fe3b57894f56daa4e95bd00526f65fb9cd4b5e1aa4db58a8fb5670013def57a35f13d487c4b0ddac01359c8f516b13d7c5a83104de1c42574f521a801379c004d67d3d4c5b 0x4ad21a4078bcf9bdef784589cf8b70d262cb349871cd262c734908d27394e9b5a8bb12262ec58908d26f22dc3594b5e1ad2d576b97e63391a58234f162ac5789ce04e73bc347abc004d2b53c47ab93b1e74017abc005e37801348b004d3793d4b69004def29edacd 0x97deb794c799b871cd614dbc9a4b22d255b78698add6252c89564b1ed652c7b565ba32f62c45684b12d664f79ce939eb364e76cd93b1e6d2d7c3508d22f02489bc46c91a0027bcf97def78278bcf08d633c2358bf8b712252dbc494f5251e4fc7894b52d640789cf) (l 0x922f7a2e98ad4b22d155e8bcda3aef368ebabd8bae2b66e9bcd8b2522e2e78bd865cd222c748b9ff27364f9ace93a56b40124ab4b62d152d8c4553671655e9bcd09166fc0279bfaffb3792d7c45832449e7f98bc09159fc13579f8ae4d6a5c769b4b625154d9c89 0x1e26f53d4957091f7be2d947867ef7795e8dbc9fe62f61d27ab8b6e2b20721358b6522e2d78bc8b5d22c469bcd8b50ead2b485a011f7bc238cef8b662f11b27358b51ef15d79bc4ad24d56f79ce93ede262d93ab004959e5d96ab009e7354d89ac97ddb38029bde 0x8749e261b235a8748d622ed78909e37bd5f9ebc8bb51640279df57a76f02459df57af6b15f9bce09e2f362db4588ad11664ed9ac8b50d612d7b5a01e37bc01248d01e2f7c078bcd4b5ee260b41284ad1d592d8b560d1f7be2d748904d22f62d749b09226f62db456 0x916b355e8dab009e73d5f9cbe83249292d7c5a8b1d6260c912883249e0357cde004919e0c23495be76ae2dc389091673e0a912408d673c3479cf226f7be4fb9ce4b4d2ad3d89ab821048e3f45894b4e5623d458b4acd160134bcf4b4e6ae3d978b0092f362ed8ac 0x496265db78c4b521ae1c235997f23795ebd8a0916f3c045bcf8aa11593c49578ba51e0237abc4b0e6ad4fde8a4aa255a3c45790d5f3be2d7569004915e1c27ab8bb22b61c73478b1cd1e4f7ace57e7af64fd8be4b0d2ad4ecd8a122b7bc238abc93f5e7028abcd 0x11a6f793b498a08d677a3d49ac8b916f62b53894ad21ea4c959b93256692c387b93b22f52c3978116f3bc02bdef82c8d250a48128b24de023789f83249163f57890048d7d2d4c784b125ec57bdef4f52eb12d4b3a82e44ea2d478b8f526f12d347b115ef36074136 0x97b5e324fd59c011737d1b456a4ad15a4045bcd00491742458cd46491e22d93584b521a93d457b0162b7d3dac6b465149e2c438901173be5ec7ad15e73bd5d8c7b93a5e255d8c7a4b166ae4c85ab4f55dad2c596a93b67362eb45d8a511621c234b8bb11762c937b 0x4b0d1e919345700d273e0c93488fb66f00123bd008f7bd2d3b7a8fe6f792d38ab8fe637a3fb9de57625e849adef8ff126c034bdf00d2f364ed79b53a755a3d947a00d2f3d2d78ab52a255a2ed45b8748d315fbe8a00917362ed45c8748d255fce8a57af22a1d234b) (l 0x23ec9bd93b1eb4023cef8f25e252c38ab8fa6334239cde0d2337d2c78ab0d227bd2c3b7a8fa6f3401379b67af3351b346a8ff1268349bde8ff67392d3c7a8fe737a0c91238ff277a3ed49c4b0d1ae4ed56b 0 0 0 0 0 0 0))
z
z
z
z
z
z)

open T8 in
private def pktPacked : T8 := (n (l 0x79ce79de69bc49ef89ce347979be578a59de0479478b14570137358a9bef236b36ab69ce89bd79bd01496abd134736ac45896acd12452457234969cd69de89cd89de1257123589bc236a02476bcd79cd79bc49bcabcd6abcbcef0124012359cd014749cd23470134457912349bde124745789bcd2357bcde9def9cdecdef9cef 0x3489459c3abd578b234e237a457c01279bdf8cde257abcdf478a348a8bcd2379123769bd68bc014578bc7cef04592489489b457b79ef347c235a29cd57de1249023435784bcdacde479c59bcbdef457d789b57cd479b29bc245689be9cdf357a245a3457347a1459357913579bce347b49de23483abc2478459e2459579e479e 0x258a3acd124a478c1248129b45de57bc49ce249e45be1458245845cd357c68bd57ac123603477def2789789d127b7bde789c479f0135479d135a579d489d017949bd56ab145b19bd29bd25782479249c357b47cd234b456b6bce1279abcf35897cde457e579a35ac36ad12591478047859ef2359234c59bd0357279e4bde3458 0x789f5789379a356c789e568c5abf278a378a5acd5abc127cabde2bcd8bde579c457f5bde5bcd17bd19bc17bc145a589c478d0245456a58ac459d234d349b349e02372346379e68cd359a459babce8bce278b578c48ab458b58cd78ef6abf347d58ab3789356b689c689d2356689b679b9bcf356a27bc2345249b489c489f7bcd 0x34de689e678b589a49ac4789469c3459034578be479a68cf467d4567247b127a057923782bce27cd4cdf59ce367b569b57bd58ce568b017819ad4cdeacef256a68ce569d39cd247a147967ab24bc8cef0157125b245b349c238a34be579b59ac7ace0578245d236c3bcd12895abd67ac345a58bd589b47de248a467e349d34bd 0x19cd01391349347819ac578d1378458d178b45bd34cd78cd123929de145d14cd7bce012502576cde78bd78cf47bc79cf125836bc7ade147c458c124b48cd14675cef47ac259c57ce48bc24be49be47ceabdf59ab378b4cef57ab237b379b68ab239a25679abd67bc47be47bd58bc35ab78ce45bc5ace348c358c027b7bef3bde 0x8bdf238957be245e378e389e348b236868bf349a79ae68ac279d59cf6cdf9aef9ade9ace9acd9abc8abc69ac69ab679e679d679c678d678c567c567a49ab489a467f45694568369a367a346a29ab269a246723671789134512670789035678de124669cf569c35af0248047b123d2579048956ac6bde27bd567b58de079c27ce 0x125a78bf259e47ab8acf267a569a6cef8def8ace256867ce68be69be78df9abe9abf89cf014c37bc3bdf36df367f36cd78ad4bceadef036a12ab1cde9adf45ac148b259d159c145c149c69df1bcd468b458a6abe7bcf035a457a04570235045a279a6acf257b245c4bef24ce236959df39ef256c359e48ac45ef235b34bc6ace) (l 0x34ce3cdf3cde45ce2358469b67ad7abd48bd45bf34ac278c09ab7abc1356127d027949ad012939bd049b078b4bcf345b134d459f127809bc139b39bc389c358b1367135914895abe014b345c17cd378c36ae179c568d034958ae37ac123834ab589d357d 0 0 0 0 0 0 0) z z z z z z)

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

private def initPktList : List Nat := [0x3456, 0x678a, 0x689a, 0x789a]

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
  bindOpt (addLit s (tri 7 8 10) true) fun s =>
  bindOpt (addLit s (tri 8 9 10) true) fun s =>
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
(n (l 0x426b540a807 0x11822f4448850aa13410 0x14ba133aeb2dc78a7 0x2133fa22c109ca 0x42616165b8f3fa18c45808 0xa5d0985a0b0151c79fd26818431803 0x52014 0x2302970b61646381571e118019ed) (l 0x14bc2a2641640a8dc1bc840c61a2010a4e090eb 0xcccc90630106b40e802 0x23045e8850f80405918e849c49692eb0a08723a 0x460884a5c2da3a11a044098a1 0x23029702a16cd28ed 0x8c117a2e3338a91122143e8750ad1e0080b23706f212 0x52e0242db89 0x2131e2) (l 0x46052e84c2d8ed 0x2970b2e2407803 0xa5c6e42b47611d49454 0x4608bca5c2c8dc18f0acbf212712e351e0ec0109c221454 0x8c11782da978548ed6a809 0x14b808712690d6802 0x230444148b54762d8 0x11822f05b888a5e152d5) (l 0x23005b52e83dc7847 0x4600b71114b11b08ce3c048ec 0x2da125a646c2338f042b651e221 0x2d8460424b99990d 0xb71114b11b08ce3c042d9 0x11808d8a6528cc15e9b3 0x5934ad6c07803 0xe810) (l 0x1881c 0x6a09d 0x2602f 0xf812 0x6b09f 0x10814 0x13820 0x1a820) (l 0x21820 0x21834 0x29035 0x2c03b 0x8a8cc 0x6c0a1 0x730a1 0x978a0) (l 0xcc13f 0x3105b 0x3205b 0x32063 0x47085 0x620bd 0x8c117 0x8b10d) (l 0x8d10d 0x8d117 0xba171 0xf11df 0x91916 0x8b8ce 0x740a3 0x918a2))
(n (l 0x988a2 0xa0922 0x32047 0x47047 0x63047 0x1e3bc2 0x107a0a 0x6e0a5) (l 0x750a5 0x928a4 0x998a4 0xa1924 0xa1932 0xce143 0x105143 0x9391a) (l 0xf79e2 0x6f0a7 0x760a7 0x760df 0x938a6 0x9a8a6 0xa2926 0xa2934) (l 0xc7135 0xc8183 0xc9183 0xff1f1 0x141275 0xd0183 0x1071f1 0x149275) (l 0x19832f 0xd0191 0xd2191 0x1071ff 0x1091ff 0x149283 0x14b283 0x14b293) (l 0x19932f 0xd91a1 0x11020f 0xd1992 0xd2992 0xd29a2 0x108a00 0x109a00) (l 0x109a10 0x14aa84 0x14ba84 0x14ba94 0x198b20 0x199b30 0x1f4be6 0x11ea38) (l 0x11ea3a 0x16bad4 0x1b9b70 0x1c5b88 0x22dc58 0x134018a1 0x14451805 0x29405857))
(n (l 0x29c0b85f 0x6942489f 0x84c2489f 0xa5c2489f 0x125f489f 0x2942c80d 0x6945084b 0x84c5084b) (l 0xa5c5084b 0x16c088a5 0x194118a7 0x294d2855 0x84c2a8a5 0xa5c2a8a5 0xccc2a8a5 0x2942abe9) (l 0x6960889d 0xccc4ec59 0x14c51809 0x11c07827 0x2942c80f 0x29c0d861 0x694268a1 0x135098a1) (l 0xa5c268a1 0xccc268a1 0x28426be9 0x16c098a5 0x18c0f8a7 0x694288a3 0x84c51851 0xa5c51851) (l 0x145f48a3 0x194128a7 0x294d2857 0x84c52857 0xa5c52857 0xccc52857 0x295f4857 0x6951d89f) (l 0x6955f89f 0x6960889f 0xb550989f 0xdc50989f 0xa5dc489f 0xa5c4fc3f 0xccc4fc59 0x18c108a7) (l 0x694298a3 0x14d098a3 0x14d4b8a3 0x14d998a3 0x83c23827 0x194138a7 0x69452859 0x84c2c8a5) (l 0xa5c52859 0xccc52859 0x2942cbe9 0x6951d8a1 0x6955f8a1 0xb55098a1 0xdc5098a1 0x109d098a1))
(n (l 0xa5dc48a1 0xccc50c59 0x16c529a5 0x16d098a5 0x16d4b8a5 0x16d998a5 0x8ec239a1 0x194d28a7) (l 0x195098a7 0x1954b8a7 0x195998a7 0x195f48a7 0x23d1e935 0x23d6b935 0xb55c7a0f 0x69452a3b) (l 0x69452abf 0x69452b5b 0x69452c11 0xb55098a5 0x84c52b71 0x29613a13 0xa5c52b89 0xa5e1f8a5) (l 0x116452b33 0x8f56c933 0xe3d6b933 0x6951d8a7 0x116453b33 0x8f56c935 0x11849ab8b 0x6956ca3b) (l 0x69615a3b 0x695c6abf 0x69621abf 0x695adc5d 0x84d6ab8f 0x11156aa13 0x117db8a13 0x1185c4a97) (l 0xe3d6ca3d 0x1185c6ac1 0x1185c7ad7 0x13001031 0x15805031 0x16006031 0x4810809 0x16007033) (l 0x1801981a 0x16817812 0x1881781e 0x19017824 0x19019824 0x278048fd 0x2780d90b 0x2788a82f) (l 0x2780f90d 0x2788b833 0x27887825 0x358048fd 0x1901a826 0x50508bc 0x98508c6 0x5450105))
(n (l 0x2801090d 0x2808b835 0x28087827 0x2808c83b 0x2808d843 0x3608b835 0x36087827 0x3988b835) (l 0x43c73027 0x518c6 0x45cb41b3 0x64c51968 0x6d4b4123 0x884eb117 0x8d4eb171 0x88ceb123) (l 0xb3d2d1df 0x2908d847 0x19452127 0x8e10798e 0x8e89a99e 0xa4cc72bc 0xa4cfe2d2 0x8411e9b3) (l 0x8491e9b3 0xb654a235 0xb554b20f 0x6cd4b2c1 0xb5d4b221 0xb654b235 0xdd598235 0xe3d982cf) (l 0xdcd10b32 0xcc952b8b 0xdd599235 0xe35992b9 0xe3d992cf 0x1185c1be6 0x117df436b 0x1185f4383) (l 0xa5d6c236 0xccdc62ba 0xccdc72d0 0xdcdc62bc 0xe2dba23a 0xdcdc62be 0xd75c72d4 0x11122dad4) (l 0x117a09b70 0x118209b88 0x15017803 0x2700182f 0x2a82489f 0x284258aa 0x29455055 0x29456055) (l 0x2d82489f 0x2845b04b 0x13c518b6 0x1244f8be 0x6944e976 0x15804835 0x27804835 0x2780783b))
(n (l 0x2780d843 0x27823825 0x144518ae 0x29457057 0x284268b8 0x144518b8 0x2945c057 0x29c2f8b8) (l 0x284268c0 0x2942b8c0 0x2942b8d6 0x6944f950 0x6944f95a 0x84c4f9c8 0xa5c4fa4c 0x28023827) (l 0x14c518ba 0x29c308ba 0x2942c8c2 0x11c6c027 0x69450956 0xd4c895c 0x6842195c 0x6945095c) (l 0x84c509c4 0xd4ff9ca 0x83c219ca 0x84c509ca 0x8f4979ca 0x84c50a2c 0xa5c50a4e 0xa5c50ac6) (l 0xccc50aea 0x16c528bc 0x18c5e0a7 0x694af0a3 0x84ce60a3 0x8f4e6131 0xa5d280a3 0xb5d28131) (l 0xccd760a3 0xfa5d10a3 0x194538c6 0x69452968 0x11cbf191 0x5f8239a1 0x6945297e 0x6945299c) (l 0x84c529d6 0x7591e933 0x83cf6047 0x84c529ec 0x84c52a0a 0x8f499a0a 0x11d07a30 0x84c52a30) (l 0xa5c52a5a 0x9696b933 0x11d38293 0xa5c52a8e 0xb5c99a8e 0x11d5a293 0xa5c52ab4 0xb5c99ab4))
(n (l 0x11d49aca 0xa5c52aca 0xb0499aca 0xe2c99b2a 0xccc52b50 0xe2c99b50 0xccc52b66 0xe2c99b66) (l 0xccc52b7e 0xd7499b7e 0xdcc99b7e 0x295f4be0 0x6945399e 0x84c53a0c 0x8f49aa0c 0x84c53a32) (l 0xa5c53a90 0x4d560a90 0xb5c9aa90 0xa5c53ab6 0xb5c9aab6 0xa5c53acc 0xb049aacc 0x4d5b9b2c) (l 0x4d5c5b2c 0xccc53b68 0x4d5c5b68 0x4d5b9b80 0x84d6aaba 0x6955fad0 0x84db8b30 0xe254bb30) (l 0x84db8b56 0xa5dc4b56 0x695adb6c 0xe254bb6c 0x695adb84 0x84db8b84 0x84e06427 0xcce06459) (l 0xa5e1fc22 0xcce2cc22 0x84e13c54 0xa5e2a43f 0xa596ca3d 0xcc91eb75 0xe35992c1 0xe3d6bb32) (l 0xfa22fb73 0xfa230b8b 0xe3d6bb5a 0xe3560b70 0x8f5c4375 0x117db9c10 0x1185c5c10 0x1185c5c26) (l 0x117db9c3e 0x116222ad7 0x11822f05b8886902330c4e0b454b809 0x45e0b718222047 0x17e300b5d51aba 0x1c7a3b21e4306e2d9 0x4608bc16e2238f 0x16c08a85010e1c8b802))
(n (l 0x8f1db0acd1827 0x2d81152e0208b802 0x23011b1d89c95f9b3 0x8c11782dc44 0x23045e0b6cc15e847 0x2d80308c63d6c8dd 0x611890105 0x5b88a64d1c0a5) (l 0x8bccc90811b2ea6896c0de 0x19811b14c8e56c375 0x8c11782db30 0x16e228461bcccd6a8ed 0x5b02acce2c807 0x2d846666e1cd92121d82804e285011164742d8 0x8c11782d8464666c9adb0d5a86c48b8a0 0x23005b88ae3c232016183b0d884b084835079af19e0d066ac1) (l 0x6956b01f11adcdac150 0x11782dc456621191c035 0x16c0a8421402796b21e 0x8c11782d846 0x2dc4508e8e06e034 0x2301b347668dc489d 0x16c238113408d5adabe 0x8c016e22b8f08e6cd6b2c1) (l 0x47668dc689f 0x117a228470b26cd1ab33618dc407803 0x16d988dd 0x11822f05b 0x6e8140c2b555cb8f 0x2d014666849058bd 0x288291e2d8 0x22f0a5580dc16c1b2) (l 0x5a028185c6a97 0x22f0a524a46cbaac033a3b1c79a4 0x23045e028139a89340c2b005e003 0x8c11799580908446cba9e36643785a40589adbdc38bd 0x8c117998814 0x11822f3323640086c008 0x4608bccc5992c11bc068458d8 0x2300dd656cc82c05486b13d6aac11bc4d073b271420846d003) (l 0x4601bacc5992d55823789a0e764e13050821 0x11822f33218e310b8a3d 0x45989ee1d5c86465a288298c7 0x23045e662cc960b29 0x4608bccc5992c1 0x3ac1a91734b175b980f 0x11822f332104d407ea21 0x4608bccca0380822c6940795d) (l 0x58366688070de 0x8c037598c5936a0201ab754688ec078df 0xa85d4040ba0c2468d699c 0x23045e662cc804035 0x11799900822e00cae15e2d23b4321a5 0x8c0a58ef8260fa8ed6c8c6 0x46066400cef8ba04cba83e86465a8ec512d9 0x4608bccc81091b3c6570459a5) (l 0x4608bccc599008 0x4608bccc82b0092bc6940d8de 0x2300eb0aca596000f0688ecd143770214c6d00204a3185f38e 0x8c117998b32 0x117852b2b6663788d00f5d68e56c210 0x23045e662379c78db 0x2c06371e145659cb 0x23045e662379c79a3)))
open T8 in private def ml1 : T8 := (n
(n (l 0x45e14a37598b331bce3c289a23200856a803 0x8bc2946eb2b666379c79a2010b5401220 0x4608bccc46f38f 0x46014ab64d9116 0x8c1179988de 0x1fa2085125a473111001ad 0x45e14b1111ea34 0x29c9ac445a62888ba90) (l 0x8c117998808 0x8c02942b0092bc4d4320606a6dd463a3a 0x11822f331 0x52ad5012e3d6b2370a48d51e917042230539fc 0x8c117804ad8 0x4608bc0242938f 0x169c2b87012b651e3750a4b3db991700488cce32a 0xa5660e1c048a31b6b3db98020363b46fa3a) (l 0x8c117804852 0xa5664b642ab8f 0x295982d55b2e3c128c6 0x90a645805056 0xa55b2e3cc9857 0x11822f009 0x71e64c5084d 0xa58b288db99170040d42601b) (l 0x14ab551c2d8 0x2962cad571e64c01a3b142d9d9580f 0x52ad571e64d1d859 0x8bc2959829471e64db991788a00cd2035 0x45e6da0542c366 0x52c595aae3d119936e71151db2b1780385720a 0x11601c03028858 0xa55aae3cc9859) (l 0x38f326b64298a3 0xa56dee3cfdb2a 0x8c1179c7993 0x45e8b2085c79925b045c3123c 0x4608bce3c078ba 0x8c1179c780f 0xe4008d432846 0xdd01c1840f8ba) (l 0x391e80c414488b8058 0x45e0b51656ab6f71e88c0732b1788d51e9b214e3b5b4827 0x6ea1001c8d4308ba 0x45e0b4cc00a82171e64807035 0xa58b2dbc0a80e2e28d432a0a 0x11822f38f 0x1165c4b8759eb5dba9b514e00cef8db7028ec5e027 0x528dd8b2e250938570e05410acf5aeb65b9b7536a038538033be36d7ba39) (l 0xb645385347622c0299d 0x11822f00e 0x11822f0633c48ec8b932 0x11822f0a6 0x816413810 0x8268ae 0x204e0ec8181104478c26c617128f1c61b2 0x9b185c68a1) (l 0x9b185c78a1 0x8d84d14ce3d1e0a1 0x27236134530af71f1154b118 0x102104e0ec818112365d53384d14d1822fa96 0x8020060100280701c 0xb229630b8d 0xb229630b8f 0x100400c0200500e))
(n (l 0x2980f8c209d408a3 0xf8c209dc6abf 0x78a58c209dc4abe 0xf8c209dc7ad5 0x4203c23ad54244d11a81c 0x201e30c538ae 0x21f3722363b11e1a4 0x3c528a108ee3a1f2b56e446c7623c) (l 0xa513f185c7ad9 0x8c2195c78a7 0x806a03c52c6071e09d6ca3b 0xf14b17c13a3a 0x782714e8e5c68c7 0x3c7592571e8f5c6883 0x204203c060eb0b1181c7a9608eb60d20a6 0xf2fe1951b8628b2b55c68bb) (l 0x138f14eb5445a0b 0x80d40785909a194478c78c2e394b027 0x1e23c63a977102808b027 0x100303501e03052461 0x406a03c2c88309a2bc530c78c0e3d4b027 0x1302a3f40785b1061dc57c6008e43d5281171a6c4c98eb 0x5426c608bea5c7510c21e838d2ad9 0x100400c0200500c) (l 0x1b1847591b26a63c42389718af5c7083 0x420348dabf34411c319b3 0x780d8c2295c7883 0x40841a80f01b18452a9706027c2391b2ea3147638e 0x40840400a01e036308a5 0x29671c11ceb8ea 0x100a8c22905329671e2808b11b 0x46108e84dc1825) (l 0x2b1842db895463716810f 0x863086318ea5cf18256e6778d2951 0x118463b8871c09509b5d 0x2a16dc438e36611d09b5d 0x2a16dc704736243cd2ad8 0x203e0187e80a01e036308a452e4586e38e 0x463085b102a5dc78eb 0x15014036308a452e431c7847) (l 0x100400c02005461 0x201003e3029614ab5d6cac914edcc31047 0xd40780d8c0e3c8b9258b2cc91dad9 0x40841a80a01e0363038714ae3c23917 0x14295c78656640751dad9 0xa571a8e4c6857 0x1a80f14b17c129a5 0x2983501e0363038714ae3c12917) (l 0x6a03c068a571e46c12ad58b288476883 0x201a80f8c0295c791b04acc910ad9 0x1302a3f40780d8c0a585208115e11d0910f 0x45f71a68cf39a4 0xa8fd01b1814b0590b620423aa5218b010990f 0x210231802d91b04a8488b2d6 0x38f04b165962d7 0x210231808d8250b645863a12) (l 0x10c6052e46c25c5f6e0a8d5f19e 0x80300801e036302972365d4128a4 0x20080180400a 0x4c2385b71eb64baa3b 0x20260547e80d01f18023a9614812457a12 0x362fb7124a4851e9b5 0x102101002e3004752c2962fa12 0x3e0d40580f1bae3d6a2315ac18c8dad9))
(n (l 0x80200601118023a96 0x100400c02230047 0x4c0a91b8bee3c2d88f4244648b2d9 0x27011e84d6c8ed 0x4010030088c117d4b0a4 0x1080d236e1c52a108b2b58532a5 0x100b8c0e3d4b0a5036b562c8a74e62848b065 0x38f66429c32ad9) (l 0x200801804460 0x1302a0d4078118be16c24a7008edc5c72d91ce8b8759753261dc6f1e3 0x80981506a3f4e295701604630c5f14823d4b047 0x1c4266 0xa85b08ee396c9ed 0x80f80606a02e30c5f0ae1642d84909631d4b9162365d40da13 0x100400c0222f8a4 0x7ec617126096ca1b2fe134258a1) (l 0xfd0161961fad143629c4581b 0x2008084298351fa55c05c618be29423a96 0x20080180445f 0xe3909a96 0x101f00c0d47e95716a02c08c618bc29059a13 0x404c0a8fd01604630c5e14823d0911a 0x203e0841a8fd0171862f0a503a19419a13 0x10040420d47e80b8c31785291a) (l 0x101f0420d47e80b8c317852a13 0x2008084298351fa55c05c618bc29565a96 0x401003008 0x150420242dc610161262f8fd 0x18048dc8c2125c491a 0x108093d823c24a13 0xc0242dc610926bc8cb8f 0x8404a1223645cfe221) (l 0x108094e023c24a97 0x100400c2923080b 0x246e0de8c2e24baad18bcb5c860fd 0x100400c29230a96 0x180485b093165c589e 0x108091b85f86f08f71e4656b332420e2d6010c 0x14b1842bb8f 0x300914a1623091a) (l 0x300901e29630916 0x230b893ae83405825 0x346171231153852 0x541080914a45dc7213 0x8be3b412b73 0x14b1842bb8d 0x3e0180480f14b185c7296 0x1b8a5b52317c1280b) (l 0x52c3e8bee311e1b2 0x26309176e2a5d2d8df1da1922f053 0x180480f03629630116 0x200c0240781b14a16a30296 0x802006 0x3706f3c68c24596ab8f 0x245204922ca59699b2 0x37047c61118fa15fb8d) (l 0x3809149185c49b35b25d4108ec 0x1237024917043044cf1b3 0xe02452460042458198ed 0x91b81246f45f042dc5c589f 0xf80702a124f74608be08062a13 0x801c048a4 0xe02452c6104212428a13 0x230b8f40402c63825))
(n (l 0x914b184108490a213d6ab8f 0x8c219453993 0xe0240d8a58c2084248330cab654b0a7 0x296308a704ae24059a5 0x8c229c1280b326afcc80c7 0x46114e09476ad957e6414800b 0x122942d4610920cc5398104a3b54b2d9 0xe29424a1222c29c12a97) (l 0x380914b1842485171c45c5386459aa58b889e 0x4025c70645207a891024 0x263082114ee383288f5201588ba3c 0x38a50b51840a8ed71c190d9857 0xa58c229c19825712b64b880b 0x8c214451b8d 0x8c228d5e051 0x2007013184108a771c49cf7917146e254823c) (l 0x2007013184108a771c49cf791718e28cb8b89 0x401230821 0x7c52c61236e3c058a611a315c4a3c 0x8c2e3c288a3 0x122963081514648dc4a13 0x20070131841038f 0xf8070122942d461040e3853389 0x7c0d8a58c246dc70a618b0f95a8ec01687db923c) (l 0x1f00e0245285a8c2081c70a6 0x802461 0x380914b180108a6 0x245281514e02d6c1a5 0x5b8d57e75d06825 0x52c5f71e29d6ca13 0x400e0262f82114ee1405213 0x714a169c782110829c4600a71a84a2cad8) (l 0x10038098c00854b23c 0x1c04c601daafc05a133ae19106853 0x802021 0x2948d8a65aa8f1052d8 0x75b8f016b64c6881 0x2007013180100a6 0x10038098c00815fad4 0x1004) (l 0xdc1bc99d52a94 0x5184108a4 0x518410b8f 0x101314a29d6cad4 0x8c229dc6865 0x23080b14a29dc6825 0x28c20851e38d 0x518410a3c) (l 0xa30821 0x14610ca2991e0a4 0x2c6123606c5308d478295c4ad8 0x8c22956cb8f 0x46114aafc2db8d 0x11848d9e30368f052b895b28ed5f85b 0x163081b1d6e2409b8d328b5c868bd 0x16308200362991e0a5712afc09b8d) (l 0x28c21945323c 0x128ec521a5 0x8c2125c789f 0xa308a4 0x11e37e8688edb899d 0xa30a3c 0x8c246c0d8a547ae24531b3 0x8c25d40d8a5712b605338e))
(n (l 0xa30865 0x1461 0x123c01608453a13 0x71e29c75ad571a8e4c788f 0x10130423b41a3875ab1656b2d90c864cc7934 0x20263b5c3b8d5b21909a88f 0x8058a55aadd49a825 0x2478e2409821) (l 0x1389026080478a05b284cd28a4 0x9c481304023c468a05b26c4c9a13 0x10130402996ac5914ab58769a5 0x8098205b2b59c597f100600af0bd 0x101306829c518a55b06cdc6a13 0x123c02608053ad8 0x80981b1da14852b875aa88c9396911e2348a9a5 0x404c518a55aa5a4fe9a5) (l 0x2405a9714c125c2821 0x123c 0x10a6 0x538a4 0x809a13 0x809821 0x809ac0 0x2) (l 0x4c5ea2d5b1185c4a3a 0x988f0422f5b842639a7a4f39bf45a07d6300e3666c45238d 0x4c5323c042e3d058bd 0x134043185098590b6371380ed 0x1e7b0d2a3b 0x23c042e3e30a1371ae242b8591b83b1c500f 0x5b069423827 0x1185c69a504e678bd422) (l 0xc78c2845c68bb34a67413a3b 0x4261661380f 0x14c085c7c61426e35c400f 0x29810b8f8c284509b8c36603c5d0a4 0x118508a131bce30d980f1742940d389 0x98a6042e3c5e461426b49c61b37146c4070a4 0x4c5323c042e3d05c61 0x1c7c4501e290f188b5b2694c9847) (l 0xa6478085c7a0b8c003dc4b8d 0x47918222b8c 0x98a60422f23038d01ce24522116e0a596c1a5 0x22fb8d01c20c6e2133626902384d 0x45f71a038418dc6e06c4d2047 0x18edc1c2ad96b409dc584d 0x98a6478085c7a0b 0x98a6478085c7c61) (l 0x1ef0a2cb33 0x4c5323c042e3dc480f 0x6314a074408ac 0xa647804c10b8f 0x14c8f010b8e8c2e24078a4 0x2308a557efa02ab8d 0x21174e2885a8e 0x382381b) (l 0x2991e2d9236a50c7221 0xa6043185c4ad323629508221 0x18cda8538c2e24070a557eb5c23b8d 0x268f010c61712038528fd5826c0d7a8e 0x98a647808630b89 0x1e9c15f9a5 0x98a64780863091a 0x14c8f010b8e8c2e208d80f))
(n (l 0x14c04d1e021 0x48a4 0x13041185c4abe 0xa64780248dc617126896b9170f8e315e815 0x4c6171a67051815 0x24af1a5 0x4c5323c 0x476164d280f) (l 0x109c6cad4 0x23c63a3d8c20845238d 0xc7476165c62be 0x98a68c20845211a 0x98a68c20845238f 0x2991ec610422942d38f 0x9c61012015c7a13 0x4c53461) (l 0x1314c16d09827716e3621aa3 0x4c530a4 0x8c117c6eabf426dc1b701a1166c80788217443c10b8d 0x98a6 0x9b898c2e3cd9a13 0x53b898c2b651a00f0ca67093035 0x539b55b26cd1d98e00a2e8b8808 0x14f1859938e5a61900415c22e5a4ceb8d) (l 0xa7713185c72d301e1900420a71a45cb499d 0x53b898c2b651a00f0c8021c6033 0xdf71318404a91 0x4dc49b58c2e396ca345a6b44079b3 0xa5713185c700e04ee35658ba 0x26a591e461 0xa78c003dc7b8d0c8b608b20b 0x26a5a3000f8bee340a9b322e674042d4) (l 0x1352d18007b8f71a0556c1b317445d05808 0x5380b88ae34322d836645cce809 0x539b570e03d6cacf5a2b5c043758b2a109a23b33c45c4619d 0x26a591e00f 0x29d1e00e010e3dc6865 0x1301d17dc7c4571a1916c116 0x1336b1800445f71a09dc09176d0a105dad4 0x4d4b23c) (l 0x76a3771e4d1c3ad55091150600f22e0205d060582ae55da0b 0x26a59c7865 0x26a59c780f 0x4d4b38f 0x6c94838a0c02d88a916 0x1da8d49a36f4182e8300b65d44b88b808 0x4d4b00f 0x9a96) (l 0x4e30b8f 0x9809 0x4e3080f 0x2603806116 0x138c28f06300d 0x13 0x1f 0x46) (l 0x64 0x11a 0x174 0x1e2 0x266 0x3b8 0xea 0xa4))
(n (l 0xdc 0x230a3c3382814605b 0x704d 0x230a3c 0x11854b05b 0x8c203c08b8f 0x461 0x26a13) (l 0x11e04d 0x8f105b8f 0x45e 0x38e 0x444 0x2cf 0x11e00f 0x23c) z z z z z z)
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
(n (l 0x25b945e805d979ec7004d830f0e3b2f85f7c5c8185a2d40c1c0c0c02acc9008a2c4b6a17902ff02fb19c2606f06b583a02f75fc05e60110d672d88035b622b4358c01205de179195bceb469c5178a9175ad7f98a1abe1ab6bf1982da8b5aa704c0d54011aae05d6089d6a514a05cecb9175b8cf357c18a4e2eacbd4509695972 0x2d48dd0c285c004808c9635ecb9a8019bacd92143611ae804d833b1341aeecd166aa3642d0020a019b81a02c4311aa00c6c97240cccb8a0d0040197a3651aa8d1668a334b82db8396c19581938191872d6f40c7c0c6c35cc59f831765e86044c0d645d607fb9c8c92dc86b7b33518a4287a0d3065c5f40c4c0328c1175acef18 0x1d0d9303571ec1890d8f411ee1fcd5905e72837d83531a6362c2160d3c1d06c3b8301d0e5e0c8180d2ca604403472ec81a1b3b45d7810f8472a42608067e1b067491c2c0805abf00200a4e806bf81c197b1786f00a46dabf0330da43221d3c7ac0959d23652ea8085c180e872d6c1ecce5386037e7086343125d11a00c102300 0xb217c1b1b425a0a3d8bca0715023b44c2426809280cccfd6e0c10052219c6540901030a439c180e9c32eb4ddd7c4a717b4118c881c0cc199004118ea17a411cf91bab3d4666c1ad9fac1afa442f286d385c4105d50da310df8101adb3c42e06cfa3a509f8d9b2f086cb873daeea9e1ec5b032a37101086359c21891b299af830 0x2343829640695f570603a1cbc08011855f8c091d200005204af49d41041b981b79d2478812f010bba1896a5e8a822711836bcbd2d150c88660383652e4922d7e44322944906d6e0c074396676ccdd8c88840d81cafa9754052018b53445a1a0180521b5606ce818217a57a16e2fee468c139dae0c07427f9a4049ae86559180d 0x7b0dc32d433f636fc6fa8dd69285c0dbb004475f485399c63e4273b3596636dc04ed7356bceb02367fba10e7b2a41bca3d40006146168713775a9046bda0cf47436cd51183d4b4cdc37089bca3d400061461611b8687082b18a101ee815f570603a1cb5480fb471da2cd740ddc283315a329181c6c6246f28f5000185185ad48 0x71ece90a46efa3c46bad390ddb038b2ea91df66b1cf6b52008dd753c3d832a0210c68624f9adc5a92021ba6d350958dcf6988d0de9897f41178ebb66b9ab188e63f40e1da5a0e77a524a8003081c4880dcb038368486e3a3e43a6c3ad9e0e04ed9acb3845f4942e002696839de9492a23bf399c63e479837f696839de9492a03 0x140e7c09d41406066e2302f645669f0639c82872d2c0deb298110ba2605039b0caa48074008b6180401add0a18081d1c18e720a1cb2112123814901706a353432a072e35dc0adae886f3b524a83514378d41ea08040460322b90519cd3d1800314e58d81cb48b5c9464b3746c28c903932c8e895f5035f1c08e10e8e29048000) (l 0xdb3776396c3dd86fb0df6076cdcd9b7b0f3606ec06d80db01b66d6c78dc058e58e58e59b3b0e37ad7ad66c6cd7d9adb02b6056c0ad809b01366aecd4d9a7b34b668ec77d9c081c0ccd5501a80c0dfb0cc1996e4828a805c005a81c081c0cc07468f150637dd21a5403006f99825aaa0e924352437bc687ad8dd83b6c3bdea8b5 0x70e23482870f81d3b3b4386c385c0dfc384c383c382c381c380c37fc786cefd9ddb3b76766cebd87fb0ef61def52f52f52f3af3af3acbacbacbacead9d3b1fb605ec0bd817b0336066c09d813b3a3673ece6d811b3976726c7dd8fbb03f63e6e6af83e0c3ed87db0fb671ece2d8f7b3876706c75db35b358f5b1eb63cecdfd9b 0x61dce1dc60766064e1dbe06261db65f5036b0ed70ed30c487678765817581a3818587638761b3943afc3aec3adc3acc0d4c3abc3aac3a9c3a8c3a7c3a6cbaa1d2e1d261d1e075e1d161d0e1d061cfe1cf61cee1ce61cde1cd61cce1cc61cbe1cb61cae5d10e5303ab03430e4f0e4b0e470e430e3f0e3b0e370e330e2f0e2b0e2 0x7db87d987d787d587d387d187cf87cd81d187cb819fa3c405219503570f930f8f46887c587c387c187bf87bd81cb87bb87b987b787b587b387b187af87ad87ab87a987a787a587a387a1879f879d879bb3143ccc3cbd81079596a43c9c3c8c3c7c0c7c3c6c3c5c3c4c3c3c3c2c3c1c3c0d9721dfe1df61dee060e1de61dde1dd 0x9c428c427c426c425c424c423c422c421c420c41fc41ec41dc41cc41bc41ac419c418c417c416c415c414c413c412c411c410c40fc40ec40dd1f22066205e2056204e2046203e2036202e2026201e2016200e91110030fff0ffb0ff703b70ff30fef0feb0fe70fe30fdf03770fdb0fd70fd30fcf0fcb0fc71ae87e187df87dd8 0xc6c458c457c456c455c454c453c452c451c450c44fc44ec44dc44cc0cdc0e4c44bc44ac449c448c447c30a2236222e05f605de2226221e22168c91107110310ff02ff5f805ee064621f621ee21e621de21d621ce8d96648871886f886d81df886b88698867819788658863819d8861885f885d81dd885b885988578855a38442 0x70a211ab2107d0b54f15655040b9a0ee3aa9bca3d4616b5fa9c1214e155ad74f46708ef90650008712451ccf0551d48ed88eb88e988e788e58de4471da922386237ed4511bb11b76a0b45446cc46bc46ac469c468da6206c6cdd119f67088cd88cb88c9a3040b9c463c462c461c460c45fc45ec0cac45dc45cc45bc45ac459c0 0x487fd995adabac282b6f9d52206f62cf6021ba911ba04bc005f4af6a13f0cf021c880b57e16c1ec648c69c1770ffd340941e383a523e623de1eb5a54e06143800338c8910056ab4291eb236a672974baba523d4e134a8e7d5423ce58d55b523c6525c5e550946959150a3e69a92a01bafe906f5215c67351542a61c68e240f0c) (l 0x2a147c8a5582c832a5ba96aaba2aaaa04bad3e72a0d97786b4800f58b6ab0396b282ff24260bbcd6120f078308c2224161076c1a240e38a28a480c33a0654f1537d4b552d9574555556c517940051a559011ff013f810e4405abf06ba6409817452e17d3471d6d523f623ee4b8ba2530867ad4070e1d361d6e11734844080de8 0xe8f1db0a8685861a3609302a4444339cc92825c001d85401a5b17e30c410c38ae2c84079e740003f26d67c70838dc8884f7dd80eddb56b37e04391016afc2d83d8c918d382e2f2ad5fe9a6ea69a60aa0a9c28a61be83a4848a6618bf01d166f079663bc42db0fe360f42604dd403f56d51c71895175d5d291e4b2958a118d2b2 0x8ad1631921f121b411e8e78f2a07a800a60441cc81df81d581d384ff5b550f522b41152751ad56974a14733d1422a5a8b89204a2e2061d2c4a456485cb42ac6a0f4c2ea88cdd82da88cdd9ba19337d6b88f0f920712441ada2077872304b728bd00bb2f3f0e2b8b2101e79d0000fc9b59fbd0c401aa15aa96ab60e6401a6191b 0xf2cac4ab614e50104e2b84bd50212deaf98861d16454c0b0aa94f89112501f6d170a3a0aa69a4ea35ab659ec9eb471c99503fd1a547d4af508c0340825b00f7ceb082d82f31303797f1d619c4c001f8bc8a9224ae703270a211ab2107c6c1e8640489cc420000f6c0f5c0e0e24488c330e85250e74bb2ee5814811d9b0e01baf 0x2891996353882192aa48bd5a00c4c4a24569cb62d1d48662558d8830c2f907bac95837c48cb5d40807956011cc8e15ba06552d0b3a9d296b7deb62d1d48661358d8dc905167500eec5895085073e25bce274a439cd349d46b53d93d603ed8a40920450189867a0f4643e2ad8b1d2881c7b56292d4a08aab8c4a43bc1f1892cc6 0x9a05149858a38a1d10e41419950e41443fcce03e71a88a10d295a556d40f7dd83afb2fe6b04296a8e669d267ca8e55155414a05d810001fd4e85530491d581d80faac6a530490d23a938c620195b013526091f8e2426e82e0a4e7afa0312c8a59d503894e5adea67091d8d40d295756eb5a95220425995615dd9af2045123731 0xe248516bb1c892b97a40128af63421ec335d0666c48929b72255c185c80fbc35a13d5922c2a493c0a20e894000f26b08804a2bae03ead645dd088ae009a005c925818f22be12c76385865a802a9da62c3cceb5b56357efc8287d0f67c6c2bac51c54e14b39cc03719954e2eca0425ad54afd856281a90d0df80fac427ae45c00 0x572095055097c128baa9c5ed427ee1ba58a382a1ca7d0b3dd887b8daa6f2a01b68da4421c33fd58253503f2b2081f981240ebcc7a2985d607f9d4a996415d146c69e99019c4c001fad6a300815350d40eb40aa22d5aa0d484455c80b25795d31a9eb86fc5555774696d1ac51c5da81d0e40901b0c80ce26028d2c51c14fa1675) (l 0xe424d653095f3f8f060dab24a07f6110bbaaec95773e96066959f0d0d3229e3821925b80664768933893181c03f767e892fb70608819a567c1914656baaeb0a0af62d59f74bc444dad4d051eca909bfc0cd2bc38656baaeb0a0af62d59f1136b534155224213024b64a036ad40cfd6e0c106d24eb4dde50270a3a7a30a199c58 0x66912a1aa9936544a1d31a780236448824c4c5225060494968981b6a2f51d2881c201803b0203106012d927f69c893d985724ee8a9d1df24e623143249bc102c101c49ac392902a3625e93a806e606de748dd6c15cc52e000a35c091ca32b715cbacd2d1c7d391e5b08061f164a47c3044845c576a1ec003d904bba07fe1f969 0x432aac8a3428d6a1e1623c094f960525369353e7e7428e4a6c3ac6382e8c880c8a09807f39480769be619a1ca102c37a1c95655035328993459f82488158384a5c3b2543b80c83ef1bc1b91e6ee0949a2d7251ee090701244a2cb2ae30229f42d904104c103cd606d5b3ae01d1980949b32af8599f4588cca8eaa46bf1be7098 0xb4d158374254969c200d4ca264d167e79ef0410ea4aac6c045dda6f9825e452824069670887290761664a9c080b4233e27fad8a399a6802fc66338a52a5577c6a54916130cc00f4997f3acdc601b45295451557504c620625836513568804041b4a4917684622a10a4a8c432c1c081e771b3aaf869a5ea399f6aa92cac3e940d 0xedb90676f4273b2aa586d689658211820fb6a43922177272258e0cedc85e4b03b112c30ec6c0ee2526ccb6744afc698dbe236dae24ea8e2886be6da895db8632e895b895999544abc54393db100c08367785982bb359c14d8daecb236b17d256a6713451cd00531bc227e0b4d1471439e6090056556d69dc6d4820b876525827 0x2090c0110acaa4c8452a65b308194109c0c24a17d346dd7365500c2294b33cd712238e9a28e6a610050611883b524ea5168e28f4c484b8cc1a846580f01c1705f4629220352a48b09866117ed29275da118ea3c2acca4b7c4b6dba1dc0ec25ae37d306a9faca4af8772811e0ba9603c0705d1910e185403e5e4e5c12d30ec259 0xebb8a3a11c68d303fcfdf97839a70a3e2a0aaae2b28978c32d64e7525370477a1cd1ce8217bf36dfd520cc28864d34e14734dd47b541155b58cc1823146c6343180e08a534de610ac950d31418d32f44bac7d2912a78a80c19841f10448d8830772dc90529334d3551cd0156c910a0da25cedd038a96800c9e81a4603a32cc1 0x8afc192a2530220f95425433523d6535813494223a2d766536ef0ffca499a4a919958194912f711ea436f7347caf14945106037876a4bccd5fe668bc725de2cdc63a4cd34e947e55add695471c132cc22193b51cd07557951951c912eb8304450704224a043f03c36e2821d821b8e240e24d00b6ea64a082198ce1a8dc904333) (l 0x7d9e2113d153b2c00d02081ff81ef932105b1d14a6b02111d16bb329b7787fc9803e30bc0103a10ff1d5c04206c03acdd1066a692a74a3f2a11e3a2789060bed824d679f4b49b4589fe961746da896f0896663f8600775454004580759ba20cd4d254e947e5423d02cba1103a278a9820d0a505f6c126b3cfa522548f5a4da2c 0xa003ae2b5837a4107acabbe3794115d2aa1e94100a06e5f7858e1c34bd51076771a5580609232952b30e59a39e9e2900a8dfa7aa399a6110c84aac0a099e4826709b524557403a99c43b04429884c25eee998467a916a47a8bc5814023bcdd90ea8f14109c6412e570cf04030024cda260e5abd6c0858453074260625fe2b549 0xd4abba9a42a8117c4b7a3beb53ae62810779cb348bba95408be25bc987822796afe20096c69506185f010395494df56cb421f8841882843173000010d8f17d10fb12b0637be2347d1e56e7cce364965045b56c1dd26cac1be0985a736754b0b7b4000024ae87059488648aaec959466c905f53393009b50792e01d91d49722dc 0x8abbaa1ce472ac6a31a32a73a9a8a430ad54895235c686301c328932118d8f098d91df14931714c18a5467919c2715775439cc83262b758d52155c577a4107acaab72b07bca08ae9556343180e0233952bba94c1e1120a314054d153915894c9262625bf1a18c07053062ca224550153454e4508c6c786409c5d4d09de670d42 0x6216216fa9340c4b2d26d9c8a796d1afe07a800a603354d12f15232868cd753ed50b5351442c42df526818965a4db3914fb56433b3eb88025b08e61b034a8308f2820617d295361cb4267b8275010bc33091508de4d048ade6330235a20f2236482932310de0da5dd5884cfaa0825b1b034a8304c7ccf29cb0676c2bc8c8ce13 0xfefca002eea11dcca14c0c4a8c29aea7da9a8a22023f90b5189650138a4211053386a01c7823d81c6fe8a61337101f280f2473acb884df189499999e4492a32a07f920a47289ee4cbc43795aa2820a0368995899389c5df51cea33062596936ce11ad107920a49291cbbf2800bba8477328530312a30a6ba9f6a6a289fe85ab4 0x4ba927509164280cbb5c019700a315818b934289a1a1ffe4b267e21f6d023d06c248b72b26763a9f8ac02224030121c105c362a09deb70477a849c1c1ce8915210818e6a501e48e7597109bff99ce8d64423027023ad5940656652455555189424188e56ddc33503d40053022162f9789a1941cc8d753ed50b535144ff11f640 0x663f86047754540d454a1602c126b3d974b22a1eeec04429820d0c53f157403a99c43b0442988cac4a3c278068aeec8c80bc778982849b387096b2aa39f4989feb4a8259952923c94bc910134f32c269667d452e0d6d8840c6e9c15aae1922ab5a84974ae8840d8065c9a3a5740e2100cc003cf8049308bbe09048f70295af1e) (l 0x3793121b915094042113a71210ce001ec8a67900661501e111c0b55426fb59e88a84a3049f04736d824d4e2c0e74a14f4d9fde670de5383cd6e6932265849f6d83cd1a84c8996c7a4c12532273a4a1212604ae293097d1e6a544e1667306001fc1a03bc7942f00421fe9e2900a3aba38f2a2c181aa8bc010961746da896f0896 0x9b5b8604a7150ac93672509910472330a98d0edb0704d8d3122a07923183307247c098484a7121061f6abf854ba092506f7280a81081b9222a6a2121e886c0c3f30a26beb08540a631ea501502103724454d44243d10c3ecf23c94c286c21de98003f80ae8a36024189ad9acf3db649aa8ea4d5c7aeda0738b33bc89d9353584 0xbc3a3fbc1f38d46e4950563555a52094c38d01c18c29880a9c8aba15249280574466620c4d4005eb924c19c35159075f7502f089dbbc7803aa3c51904c15c34a0981d80743811081b0108c4dec121c362995137770c8255a07f8a5e422e8a4dccd5395ea00790bb5d14a6120a873934b21213bcd4222a492805915016b1c9b78 0x78c138332de440f547822a1d109179366d2d810b2b05f78c51c746dd50565156251236883af6abba991ea9ab8bfc42233c135c8e46d7409a8ac9a937f6ec0718d1075e319029ac8050712e2137e50211e631a34cb7cb08f055cd41f458aafca3f28f6aa9c2817d66572da243ca9b294af8b51a3eb9a94c0e88928ea8462d584e 0x8d2ae312f268d32de412a202d559f511839b59bc5c512d69ac785e09048f70280dd965edcff05850a2fa2736067c205096e503f3044e5c7bec462aeab0a9a0e16a97c56bc7812cc63f88c1d52d5a72a6a2b48b1c67ca5061cc808809c9b8643a2271e1e918805d138b13872202dd4255a297c3012bcb37fa6b5616a85cb991d9 0xb939f6401dd6f28e243b2a1c828b3795c3c96f08164420a60b2a7b2999050bc3a3fbcce1a8dc94508694d9aaeaab2ac2a0cbae70507752983faccc98c535034ae25038e2d4a0c803da0976083d8a43320c30bfc52170d329190b8a25a83ea233bd65c426f9b8a5aa904a41a8cce250b812760fae20c52831232c804431a03831 0xc807ba850142c4623a8be8b55675040882510a664ecc362e204ebc7cee6755b25004bf4bc9b2614a8bc680e0c634ab8c4bc9a34cb7904a5aab3ea2307379000dd965f4d63c293ab233e25a93a7049b4ae84af7c468ff028f8d87ae7b26e7c5210284b7281ed1210a672737b434f8b8a273e85915b3d89bf8649d1842db0fec2 0xc4eec331915221c40825421cf8419e1904c70d8830246d1075dd52f52336a0a84b318fec2f8eeab4aaaeaca2ac4b2b0e004cb04cf04d30cc1ed04bb041e33084701be140cc099e0996085614465d6b50a144755b545f411bccea2e54205be210abce7b2088678804c7103b22f63620c4b08f355d941c71889db81cf0986e2d4a) (l 0x9e5b8e41079a4b563900f0040c986cd712eca012d55215209432a9f1a827185a5c81c5a278e64541e598ef0484df096a6e2904a6ca896bc6013901915a6b475ca6110e39c60ec53bd576513bd0a322a7a0e650a159425eadbb9f0826d81e9a0a346996f10b6c3fa146454e650a15940cc64544b52786371702135c837b6fe4ef 0x907915b4a048d1ccae66b07413f309ca4fbc4fac11226813cc6506d40d21c806a8a950e4815284ef1ea83e534149f391cf0098ea3007c44d09f197c534c12315554a4514066293df0242600024c9a03bb19427b627ae06ce09d6cc91a3e10a93d343de139ce1ff1c820f34ccf56509aaac61e1a74bc2f2089a0448ca13cf71e8 0x4c287a694a7072509ce70fcb64d08224502c501c3af850b1943e90f88ca0c0b1066a9f294e140323be2eb8e61603db067c9ff89fd9bd70a0e56fcb6050333ca13fc0da328aa07d5810fd427d9b7f3415345423cd352376af3ab6a65aa2abc9a6c5d5ff14b53943b507d792413f84f704de6ca93f7331e0eef8e41079a6bf2805 0x3058a1fa84fb36fe6828468fc14234d08225c825c5d81412793409d5a84145c03f9901e91343d509ea692ac666fa74a543127aa268300a0f84f53495631fd078363c523708a0c55b532d4a0d8a0b9a67421c27fb934d8b851b164a651e20bbe1928260890fcb904b8bd449a051b0f032831281e0a2edc99aa144c507f28898f2 0xe49f524be619f6601994b103e28605b0e6051338be652c40f8a180c03581307f420284a8ca6c412030102ac0d864af66abab8deafb80452d4e54f954055495f3d5d291e135c837943714330489844da26a450bc1980664ab3028563f87d03f5284e87fc8043eab1065012abaf2009de1fd4c8109d5e6889a03c66543fe25a850 0x885b08c0600090485300be507e20913e619af8ad4ae48c81880b01a0a420516c39844a9f6b9544b79d09980d322020018c986cdc886e37895b1d8a0ac269f2f048b57cc33555436020e4f04a05e61593960b428761b116c9a91cc86135a86b07f6aa284cfbd2083c13ca12ac24451ecc035016134f5772452be61986c0a3ee0e 0x5097ad639388436020f8fa4a2382919ab44709c0540887f2450190525b028f836097b0c846a972e1eec9ff9a91cc86135a86b07f6aca84cef00143c7ca00cf2886267c73287e90fb300c2ff3eb6d4a3f50489aa4db062016790ff6f53a55a8ab09a84a47abe619f84814290344382b54081b020d1600b10d3c3d97cc33ecc031 0x17cbb5878007958abd6bfa85370c1e12b85332caea9a8056a50f764ff81db143c2938a2d9143c00d0515c0976b14842a0b10d3e3e99b9606e966e08fdb088a29bb300c02f06f6d62211144f052f1b49ad01ee656c02944b143e12b96ea6c0834580a15e59104a6d4476c20f1b3c26536202b6d014ac149d9226b40fec22f0078) (l 0x5f2f161e0e7ed8a21915ea09385370c1e090994d880adb40dde2d3941f89aa4db073d98060079f7b0776517c4bf804cac905f4ac6a9ba8058489f36015a94815196130cd43587843214ce288d50a86433e7045bf93ab340ff413a08847ec0810a86d500fc83780b71ad45079188805fab60829f9af4d720a76058d6a19137a0 0xa35b3309972e92ad545007c080dca7eaecc030a66595ca3385ff00fc1336202b6d01b0107e7e25a29463666d5a2384e02a1fc8b61cc088c1a8640cbc01e1425eb58e4e3100dd5655694fd5d9806106db60e46e750b230211e1425eb58e4e29050ab2ab4a0b1ad43226f402f978ad8a878d820a7e6bd35c829d81635a8644de8 0x284c80adb4066d522300160d002734918530d7f201e654d80a1292b09866a32e264973516654cb6882a588d52455f30cf984915296e300d4550a8e0801429a82aa956a1027244c7980a43a78057a824e31088d9a28e69c1258ed8a23942a146f044c88d92283d7041b04371be7144728543219f3822dfc9e52c16681fe827526 0xb0c350aae405440058320a259d54e030d42a996e58c230037a873a2295792c9e258fcd047524b347d032906183ca3f9a8756d4d804c80ac2958b650ff6f53a55ae4a076c50f0c5ea3243663f9f8a12de015aa6c3ad4a41262148af00b6a57280912e7b300df30cc8f5188284014e68a3d9e04e09b8dc0a3b82a7ac643c3605a 0x60c0c983210340b00e7019c2940f2f34e706c0b6502b3ad5615575499fc4c92d587388a856e8151d9308940b01a0a5434e945b524b3dd6a213036060148310814300d6055b7368e80ec0c0bba9e0ee33ccc448c0188073acaab708c224600c41900b01a00ceac14d584d4a5278b0a9a2f3ba267db40e73b29c044240935c9b04 0x3ad5605068ab06064c19081a05807395be418280181526dd06c239492525958e5b1a050523d9400c7af00a02af8a45a0ac8bdb4ee632806adb2a0c44560d50f71e173c16d432da0b6504b2307ea9b536a95b501bc2940f2f34e706c0b6502b3ad5615575499fc4c47524b209310a68f920a4d2b34290e14ce476075aac0a0d15 0xa9ea4a2afcabe288406f00b6a5385f30cfb300cb2ba0075010300b65ca02faf6601be619a0a81204c9d040a0d041a00be6a82c2619a9aa8129c04320ad6e794f29b953c20d0b9ae262e28a0a497d9806159c291b84181e0046704c00855ccc2494965008092308220993680885630c805861a9049885019d595e752a0a2dabb0 0xa04fe29856f133e4a2afca373ab04ab109a2e41f42812654bc86c0216b4570188b52e58ca9795d01b008501030075756001e8173e8142c4ab328644c59d815a19d4ae5c8805286c04cd4a1e3548a4d897fa8ca4b9ba149373a9aa13ea56ac3c6a91b1eed6283b5880acd176d0b22d558dde2926c118e50daa0912a8b71aa4b09))
(n (l 0x54a4f897faf0362f4a8c250b12e80254040c0e80110322c6ab3af6601be619e264962aaaac1819306420681610481a0a6b12acca14ae912d5fcd39c1b002b6d0377e26302898a496d726c102c0aae4052048a752a95ba74688a4d823f37d1238b43de745b7008571bc2b9977540cae5361cba099015b682092c4600c41900b01 0x4da10a8b072c81ddc302c54985ea1267d3a3f77c9c5be143f2e826536202b6d0b92f284ab7cca31f5561556146ef56014ae912d5e84ae99160020056da0122d3136eb15d44f524b3657942109b54c8a8faa68fa2841d04497538aaab09f66db024536a3f506601aa4a016f958a0ca780441336202952a21088d9a880967b7427 0x14b32e8ead11c5b5426024c880c0d805ab8de150a578220b422d7287cd9151f54fe415bc4cf8040a3c322d2bd529a046208815ec582f50b224e00d885200c45b748b03c0020bd62d08b5d42049d4a3950eca52ac1502347f6ca538c7536842a2c1cb20776528d3d286058aaf8aabadc7d3a4e0130121ca82bb87650a811a31d 0xe29a63ff6533c46a2e09c0a6596b557dc1000c298e0d8402e888a052c5851594545e4904fec9a91683237690743fa858314c3068a01f973e01174539152e50d948cf9f118fe01681aa2ea076c737341d821c2826133da297e59bd9814bb3e7e660140a46c972e148a96a86445953804c0499135852dd0c06a5b0a2384e02bf86 0x18ade29f520fe6a28a61901a2008990d608eea350d825e9066014040890480e250986422404000d50b44c7954040b5b80c29be3a17af4ca0932393303300a052040bcc035041624728898fb2021f5e8dc411820279d728888608c56f14fa907f57feba0340b0e5f15095eb50a617266001a820a536d643ac44bf9900b515429a 0xa47a0ed622218650de20d955df9f50052354b8180cc1442ad54140ab566e2098640a7582c58d4539152e5c8d84559d56b5a8b5afcdc44fa846016cd4a1523d076b1110c3286f14fa836541ff82d6af2361156755ad4b97eb50a61921acc291a8602ed45214e744ce71294e312000d578028081d30987ebd00ceb5762bb0445a9 0x54228b28a82859305972b05ccd171681102c7996568874aa9a81ee82aa60a8ca8663335650fad2ab6a824160348d521816542c982c79140a8a2980c2a01b0455e28142068161c052a12bd922a0629fe40d52e2a82a09328609f91fde22acf4af0dea0297b2453ec53dc53cc53bc1901a0a5a0086b40d5175231c28f650d9a942 0x45fc630d8ad28d0be9f1411d4ea5423c044542dcf0695e29980ab56f51d4a22788ea97154150af017a2a0541cdba43118fedf22b1c362b4a84397aa942bc6557971535033d233b9513013d4253995935d0c0070314ed50e9643471c320e48c85cc039285eabc150011980ab56f508ea752a11f9700c5e8076a9dea48206d4fe9) (l 0xa5550165cac0362a0ab99dea5439208eb9302cd8160cea0d0830a9766b0c0d0a2f2c314021a1517701817a2a039243dc361d4a55a8608be5ca033acf4cb8a9a80de0a38a76ab927688bd54a15e32a014219d404174a342fa7c504753a9508f083d0348003024aa543c03154150c9986280434295ae152ecd6181a14675179714 0xb9284c3206baad7e662ba02801bc02200826144bc60a9382cf996f0cae9eb5b99829d4f2806c0602843fca91b8c0bea167ccb786574f3484c28956bf5502fa8678541523200e6d6870ab33053a9e4060286e1d77500b39d50654c5432234a6da86c5714f153a54234350caa547c546c0a1ba5b289a100151715130048e55114e 0x1fd64f087648ec23d1884e9518cc420216898f2a8080300c0a93a97ea03a86049d6814aa010442e7328403206c2ad7e010e854c94362baa792d7465550755e14c821691df3957b04080160342ed45f514808198153b373e54dcb57ae2a032953311c9980a4080032a16898f5d3c106582a5e2a85038a42a56201312890748cb0 0x6abc2824042a16898f2a80810774513fa2012a024015fcbc0e753ad543320162c6caad7e54fd653b140105a04466552e2a8320dc2e5c5add2850c054a94aa03002093ad55e50d8119baa79aa68008dea82843576c9bf4342800e33a982aca04ac91551d5540cca76aaa6ab4b86400b0ca10a07faf2ae94cd51c55b157050b463 0x82ca80eceacc80ceb11014370a47a65076ab70b970a95049baab4f86429951201006004121b02d38aa58aa3b24023b03962248ad659daa6d6b4b8640394b644491476a86c5e141202150b44c795404083bf6285a044edd332abcaba56c55c140f700b361d0854cd51c50ed42d18c7f10156b706d12080e58895431daaaa0362a 0xd1e50ed55659f118fe147a54a180c25180101c04d1a81ae8a27f44021807d032007e76aa9c0b5641d023b3794d289253b542002ea752a3bf5d17b547943b5661402003b80a83599014374a0d0757a0d664050dd2834e0c4579f0a70ed50c853a956a0111e50ed67c463f9b1e7829a0e095b957257ca14a9aa87ea41a09d8a48a 0x750b5e30946e51b16722f6a13f1154ed552beba2f6a8f2b30a792800e8828a79805a772ba002482208aa302b34a8a27f44021807d14a70c9dc221951e500fe84479acfc5617a20b6a29b82b3206292a0eaf3e2694a709253b5452154f1008601f418d57653e52dc14866174f2fd58853c1c1a38086001ce0baa94e0a05a00402 0xd1ce0aa995af003c5c53d94f7510d59c5eed350e8e3b0aae126fdc2e50b7e0bfcfd57013008ef543942dd97a730d8574502b0cc50a001a29dea0ca822a16dd0202d9a72034ca00b01a774a72060845f2b944553b546017eb9406c59e80d1c043000e729d54a70512420a10400abe1117b946bab1c8c2565146c59c8acfec68a) (l 0xf458cccc005ad3e65ac55924a22082a0378401597be46c7845c45412874172d0478aebdea3fbc2e3a2058ca19735996ac5a4516ba2feace2800eb72acaa7c2996bde20588a2974a5c2edc0b86595ca8066a1c2c90a13f6697342ac6dc86c29500cd68541c2a05b2abe6e53868aad8343c665a8e0bde29e8555c17780de382cf4 0xce312a3be6400e52b065681ca824f9455fc5c11d72af68cb71515775108523b58c2a2faa28a5f2ce29c341a1024174c33a8a40d0e1a9b89d03553e5510a267250ad70a3a44934a73bf478aa95f1412255cc78aa9c0af60d1c2a2adea0055ac173c7fff3a812173c16ad66119f61d450708b6b1aad2a559c4aaa72b9903f5885c 0x5cc850441105db02c4514bd52ed59a5e02461d6b73cd44afb040b05652e576e17ca81e9a816228a5ea976bce1c64561cad385d76dc6504ba8aea79aa11f3b26e7cea50e557f5477f721b0ae32a0c6689541a04ac9751b145753cd463148ed6cc05f558c940d0cb93b270d06822105d30cea2903438684a072a4a2a08cc103dc4 0x830240ad76514882a21a88aa16ecbd3a48a78a9c652017712a142a0e543450884b2429212a8a417ac0405319545d53dd4f852d148b5db85c286aae914e05e7428f44a2ed51452f942f1894190ea71d2047b00a049ae478af8294e09bb2dd4bd56694e00bbe34b33bc1630ea9ca87eab1a8a0f43a2b1640520882ed805f0b8659 0xcaf869421112cf3ccd03cd42fba874a70ff5e124b1c2234a9ba515c28e17cd3828b469617bcc0a959337eec4aa39e19202045a3014627eed350e16fc17f958f05be7fa9d8aba2a76a5729e670516a87417bc28a8bca45a881de23b15c24dfbf769a8730165324958ca196e490d815441412f28c99f68156bfee1376907446285 0x2850e332a743e5170243cacf8acda8d4b2a9ecab6299018cacb81d5473ece1aca7fab1682ffa885d11140c6a30a9fea2d60408b4147ec497255394620897ea11033546208a9c0bce851c2212c833459f8104e01313c06eb44245031a8c2ab8a8a1eb2a9eca6406300950669c703a5e912d5e110f325921482fd90942f29f0a7 0x5ccad78633d96714b57ad3e172d047e8713bf8091870c17624c4a8b59fea2d60401174dd48b487a0f8618c58668d6558c683300ed4ea33004168d5d4a885d30524b63b22b56660569c87a25d17be2506450d115a30607133e13dc137acaa237b661601673fd50e4c5a0bfe5c15675e888a030186551994615e4904fe602b16ad 0x3be49ec0fd9aeeb9af06493933e9ba9469ca9a7f9838a147adcab4ad86b967da8c781559613f8c330b55685b8d6b500c121f06e10aa1aa725296a6e0ae280a94ab90b035695a1c754726816a219a9eaab82221176b3b26e7c9645fa92a8d8f0c060893409645fa92aaa2111c65e225c10b2a7aab7408819a0ed6823342c56217) (l 0x14882370e5250540806c92a52c008fa6cae9d759e597400945272512c0ad52b8e475ce42f0a570c27ed6d55d146efea94d02310442097c544ca6cc3240423ae8f40cf9282b7e72915bb15b715b34b02b567820c8220b4b81ae0b22334020192a41104a39d1e819f13b79a103261166a7fa860f087e182c21787aa0f2b06abb2a 0x2c6f04aa80c0b913295459ad9804056ab06a53aa33e826c98ff217928fffd0fa2c0ac11fad0ce0cf54a94f2cba168149f43a517928fff0c362c0151e40f02d01f09a45d05ac2a15cf108a572c0722b981f5072d568f2178ea9341fb83c88a74d94e94e9d983704174925054f2c080a5e08b966a0f2854211430bbc64184c5729 0x5f350f806915db15d70d2a97a89fb0c3c30fa7a4dda4504a6d8d53eb89bd16306a04fa28f0e7a4f20b41fee3e111434a8f4a9b28a5e51d581e1c8009714da250bfc0f75e1453040373966a1ea95abf9adaa0e2b42a8cf8583094d3f2513cb307fb95d315c018a628642cd41015abe5af31064f29006a8cbf98bcb5e5200d4207 0xd5288fff120e988607f8a6286ca1f34b0d9254a58011f0c1d7852e80128a4e0f2cb0f2d7988327948035fcc6e79e9228f0ce9527a008902e8d32d083657a951609c0d2a67289c0f95629243c361497a8f82bce0c560c4e721606e96892ea889a8a8f224f5e195e315df458a5909c0f9301b64540c4644d0947252249cc51514d 0x96a557d4d075ed56e55a56e35b158e530d495d982a29782406103ab8955d42e500cb3500fc619845a3568948c457dc8a21f0db293b4a9ab5606954bd42bb831788548a0da1b0a82ecaf9a994e520d905445112423115ef298a6e0ae282a496e91547227106c8374ae08650a857ac570dc13689753b01ac834422a6132bf4c2a5 0x9522e8ca7e65560678a5c5892f52c3609bc695c4c91df27b6259d6135a56e35b14a8554d775343c533694b0b98c4584c152c7529a4583de7a559cc2eab459065a108385dc22c164bd418b830f1a550551476557b623694b038b0198c5150aff915418dcce2d03c8735035e6c1f04f2069065863313a9381642bf63883502679c 0x30d52305394b178ae0904b14b22f6a18ec29a6c72553a94f50c762c89c2a62a6b00f70e522c1ab670bd19e035b0aa622b48ad1acc688d48c24555a07352643b036a27d5388ca72288544d020d83497a1141f00078a5d582752703883502679c96a557d4b15a92589d512c462c3e14b6bd3a55c903854da2357583a8ab0065a40 0xb9c8a0035a2c6a103498d5308beab3c1b51ac3289d28a617f9ca8b1d84ff2c6e0a46a7d4dc3794ca358a46020d8da9b60241ed839e887a75a2e8fa210ad52a2c983466fb0ea2efae0ad3298cad2a800e59a84742b52c26b7a846a18296ca19f8c33149b6a352c5858cc15ac4cff32baad0847aa41d713a790d6a8ba0c7e2cdf9) (l 0x60e789fe76fa5ca36a9ace408a2182f8507d0251ccb258b2383d522d4323b384ec9b8e967f21a90a7b22d48e52c89973951b8a316ce0b01700a94305bf860342a2841d322a4601ed839e18bf5c00f8736a3715085c59e8204970335cb218d6070a58fccf01ad9473e8300f0fae0241a035837146a5c103218ca7c600927981c2 0x2a906a761b80c965f807ff5cf45143e632a39e7d06028aa6e052d7f53c1d51544c125c02a50c7253549d84909c114a2dbf5c2b8014b957d514c24d933e836d9450eb67efafea570c21700a9431c94d52761242704528b6e6ea9ca8ae1842e01528606476709d9371d2cfe435214f645a91ca590b6e342a2841d1a4ac8a91807b 0x36a8bafc806d5359aca14bc8142935a40679346a10657141e2effa48225e1f4441f6194cbd03118b2d83278fc4dcf4904489a4d09a8433a2cae1f1c81144303587ca1b54b80baf4568839058d5921e594c6d0234692d086011606d5a2bce0c1a2c9e72d1845ed492f40947308d068600a579c0b82740a5e0c5ee883e0317670a 0x1925b650fd1684edfac85e75257d5521659bc192168b7ac260079a6212ed482c62f255f5fcfe30cc3655c56e35d1403288d4f51262a110955425626332f2614a9c1e9a3880914552cd62cce2cc64214b2f838589926362f27e92359aca14bc8142935a40679346a10657141e2e38448329bc39a1083b5e833a1f1d1218720358 0xa81c89270d5540833789216425f6d5094112e7962a0f0feb81aa0cd6250590c21e58a80cd60d51840c81e18453c1c333833185a70a7d0754354730c7d8250c86b05270cbece90e04cd92eaaaa809f3a14255014a3505d6f584d7ac62f2e14b550a1435559bd4a5370bf1845020a528a8370196c4cf8b59ac3e83003552811e1e 0xb1a99e3a082212eae7a2794b3bb9615c6f0e7a153c200673033f1303c1acea01e0ae266a9fa9e58a5e612861673131e472a64b256157b584657ae8a14110d85c587219c07aa5818250c5dd330c3d5150580085a823573850c308153b011aa072249c3555020cde24859097db5425044bf2c61149956a08d5ce1430c2054ec046 0x8c298d39a9b613cbda5eca03f66bb98de1da4c81103257596837b0899f2c8b929c41a81327e20aa8b073473dab525d4023538262c0dd5288b0045e2d82502018b82406104aa83216d4ca56cd4f00bf6088266d1a547a067e90445a967f087e04108d86770bff50a17bcb3d9a875f54b32c00403a4be2880543e8110320a4e682 0xab5f9d6a095e9f996cabc29b2a5a6c84ed9d56cbc9e056ab2a8043c500c132e3dc55120980141523688c4445d5507518daadcb4f1af40aa65b96308c329e4f0845211475b3836943171a8b9a969733093f52d262d1e7457308b45806044421168736420d83222e90d50cf6a20ba3ab44718751b9c2a0e497839abdb44c7b28e) (l 0x36bb20e046fc3438a27b2964e052d5644c00766557e5b8cbd50c956c543dc065fcc43500d7c584d8150cd72618a8f225c7ba92f510a50a0b0ee5360ce0b254681a4a582c0cfe2294b84e021190b18e020c225a9c4c6cb51b2202c0d06f791dc38d1b45a7c382581b0670592a340d252c7602cecb19019fdeeaca845297060ab6 0x8b5784d7c88c161a4d6b04e338ac96458c70068f12fe823880eb048aaf5a388e1576b208a4249118108eca91765e5446d068b6444394b0099ef23b87188476765a15b393c83019db6787d125e831f8d7a36c1537110e38ab5c91cbe48f8a472bfab06ba99a2ebd08c13c6e1512ca92e34389a56befa6b3cd1f24ad5c64e3f712 0xf978664c74d135b1577d2ab4ba6a7a755d3491a5b60ba3ac6583c0037ac6c9aa08f898eca95aa24a9d7efa6b3cb5da6345911848104a56705adc0d6e922291c440d4a8a2c725616381cd44cefbacf209729b38ac96458c347897f76b049c7009c0d26f815ac169c40122a29082323c318fc6cb28d5f58653e220628267048b59 0xe48da9608df906792869733460bf855ac208697334f85764ad60fca452ae8b55668fa389dac524f4f0c06f2bd7635c909c3b871aac4753a88bd55b1504f5f96e3003c228d28b5f58b4d059c2b3c2a8914b3d39a53491a524141a0adb059c3326135b2d862c5c8a520c06768547e574d1dc559cd29a48d296bf05fe0d0160adb1 0x40d56804f65b2cf21b60bc011300d456a14e550f11640999a035191e472aa34a1a7c3b2ac682a13fc407c2834d9a445b1d450b21cabada631078a2a668678f233c1183c02c1995173c32713e3444a8a8f2064332a02f80ce096957532bd5025eaad8a4539247002c1f95d54e9ac99f12c4c8a5e4c261259a068b1e8a64ac6a90 0x7f926a1a2800e5b4ca1719b36bf988aac02af0a09012b728e54f50214e2c2adc6c1a806c96a8d620ad06c8d95a9d12810d7756217b2080395406219b43064a9dc38d1f438258127b342f22d9e22972213273485ec8c78601ccb6886a7689a82078f4f9114499a115e156090d559955b144255f96e3d4db755326e3d6bf97152a 0x587a0273ac34883558060200d362fd46e7bccb6b887532d43650d151df24d5b955dd5895067e2ae220600d4e0d0e48118436527d50c55085bf38c6e51855647250b70201c4a1801a524950ddd8c39d63adca41b22ffc9f534065aa08a3ace75a5152492e13ea200f853d94061b0e1f03d46ea1e9f2228933422bea64dc7b12a8 0xace2812a232b0cac0adc6c22806790d558a5048115bd5a2df3a051962aa8a4e8858f0c864270235525d9d50d555684421f94365008c4100c82836ad4ab54a5b7c5222db60aceaa50a42a95e8786199d4eac0db804283579b212810cc552cc2c1cea51a24937c1381ea3cd4dd4dfaa99371e73a9249cb5d12ea04f10f72494402) (l 0xc112614f457688921e9dc19c1b00d7e1282d2d58835d8965008e6abb0ea1dc40f6e3648ea704b171db24175c32005f4cd5fada05058370f850684aad95a60a5a035b8359af33902b29d0a4c2f9576c6d126aa3a0045e6b3b998aeb2aad2288c656e7ea64dc7af428913c22bc375ea89b032c58032e4dec7a065e420591800aa0 0x60d97ce8cc5ee03d1da16e71eca212280203f4b6ab041e05b8c21a30eb20c56701f32ea890a2cd43e453ab601e8817af46701f21e889228911443fc22c8af4ccd250f556550dd23be0d756226143e43d1124512228692af4451198adcf9f6a15b925e4775b44aca3b80bf9898ac62b0eb71b14a0198ca1dab20a0917550401b0 0x7ba132a4d2d9589c3b88f2d24b3e4a6092737e165becf165ff9a4a822ea91849852dee3854d84758e4364dbaa6aa10a863e52a26543c042a1b1c53aa44be74cd2ab5487f3a75d1f6a53a8ec609d96321b15049c33516463a209ca4d42998a11787aabfab73edb04043b07a16f314ea5bbc1b1c185c452a2d355085422710b2dd 0x902806a310ee0657636c6654d4578b653c9cdf85970704653049cee17033a88025fb9bcad2289cac72b12b71b18a1eab24a122b64ac0afe601b72ed9a82472090a208aaeeb115cbc814b6c1e0bb1b1510514ea5bfc1b2c3d040412ec741681086bb4869aaa4298206cb14ea111d83c1761143a9d96320ee00653049fbc5983ed 0xc77427d49e5ce091a6754761713158a5c3c3109c491a308e5a190c107241729924ece284ef3a25d4be0025c2cfd6db1ce456287c8760de93a4e80e553a836781ad9e1bcaca3b86d32a15fd093f54e855ace82e01d22951b004b441dd2746aaf43079c8a313f8287609bb1bd270a6eaa7aa4908d43f51d9b520f9754f95166ae4 0x6c012c5d7761084ab841c31bfe949d05e57484f2846af43078f1b177c6276a17cace05473d1a4777a15a76acf2b8cae001d411761570839f4a7602f2ba4e8d55e860f39d4627f050ec137637aac13c5827cad0ac44dfd08b8b8e0546936aacf2a82a0cb825e292806c8a8a5e0aab16b09b20ad93514d75f8c4450c8a2a19cc7b 0x7e982171b1840f052a0da6171d6b50afd41571952955cd6d2d23594cee72e0e00a647e2bb29da3b08425f52761380fad17005880a856e9f13a0bca52a7480963baa4890140b10152796af4307d4285ef39d5a85189c5c5e7049bb0215793471c5c5e7049bb00c7e2cdf9310903abea489825e2eb838007515cb3a0b80748a54 0x9e2baa010595b657087eb6e4b9a8ece6d55abea4e02a000dbe2b55d842126a14cbfac506db7dc8b9560933001f0f052a2e46263d6b54e9422c1a125b550580d064171f7da99e06c31ac3e87878a609ab906d70c40bbe9d091a48d57c1644a57d1450fca6cf2991e8d25e8320c2004a54610a056080b005740565415abf62485) (l 0xb54216fcb9d85af5b85cdc00f9182e66865fef41f7fb69947009f2a78a9d6a876c8af5cff300c18f9c839ab6cba6028078e081c371af32d602a9fcc4c939a8b3adb0e4daa5471db7535945353c1c175f8d8d584d9250ce82e914824b97bb0172b3580c05c9c461bc0b0ac92dc080d2ab52ac62c26c8a9aaa22a8845250ce7313 0x747e49e0560549b901e0e869141201888abea1bbc8d0562baab02b309ea0305715605fc524c80e06eb180a1b9c53afc1221b11155b58b892a3c94280050fdd258501e858aed58a5a78a9daab0b58238953e576d0809d45230cf0401ac3e9f7a90b00ccca18ed20f0012f25d0c5cfc4b7bd00ab6e6d1d01d8c9786015f6572974 0xebe94b2e1692ff4435b8aced12b32acaaa8aaa22a82a54aa84aa1aac0a28f975b09ab2e1ec14013d4a943f1c672e14280f415bd455511542550d6b04752bb6840556a2eae2ea62e9e08bd11dbb6a3bec10f1c974b7e682e06f318aa5d1c53afc108fb215e8c098aee2fc91cc129412c6a58156355854f7500b28a2904d96150b 0xdd8c502f719e2ff6955a6544f6a32a9844b6d929cc51944d57213b894652ed6030a9a3ae5d9cefa16361ba1ab578093b8160acd4244c5fb556a84b50dee04ca36704a24a84f5030a95315c850c3eb440c05654486aeb356d6ef244b40c28094aeea8bfca293a028753be17632d5e31a8c59602e54f25075352b0d62bef4370b2 0xa938d44f54a53bc111076ad70aa5450043840dfe3e1442d16656f704c0bc04d01800118053072daed324dc573796b941411d780d4a727765dec7f7a387586929aa92847c3d2fb445ddc2baa24b685dcc662c94ab8468a976f7ea843400114d9eea7c29f6a1bec753ac8aa92da6e015974056e8042c6b8403a50a08975b25a7c9 0x8a562a8aaa32ac6a28f844a359a158f614355196a2454a060a12a8ca5f3f648d3a568ad517aaed1f01616ba5a1039592822a2f06b71a42705d1750e1610d00858d708074a0104ca28a2e804a5038371c1112e44a9154a8a03c3dd54a75cd177f15880f4cb1c407071f0a190e06b69b80565d015ba010b1ae100e951452ad1f0a 0x53d54c39ab5aaee0ed1600daa3d1da3be95c51c717d4956b1432202ad5124300a4e090d83a47c86f71b0a272826690c149614149576d35ea141da3bc87051289e1da050ad159c5afd4956b146ad25429281860902eef2fb90502f1627bc92180740a4e5e1ccd289aa81bba8387812467804d75fd10d6f17fb4aace2a90aa3aa8 0x9ea3938545e1f6af72bc5f8a0dd6499179b01cfc108fb215d19492a205c8255a0301abccda9c8a5e5c70a89aa572321c4c6f80389323254bc98bc7a2e2a03ed7f14410000201e0c0b4c7578396d6ceaae5926cbab8ae55a3ed5827328a4acda9c8a8efd72a030a011a94ee33bb68281aeab22acca57a845e496a55a853b162ff))
(n (l 0xc35952b55ea7815768f80b6b5d2d081e2ec0a4a08aa9e5b8d21382e8d2870b0083ed5665f00193b55a956a14ec5233c1334958973407ad00cb3c022eae20421c1c7da8c4130e064706aabac4a107135768f856ebb442ca8b4a890bd58bd3b703248d45d0021a010000fb55997c022ea5e8d070bcf9d835c2a90087081bfc7dab 0xa350c80c609c86532f865d94432f7e03f66bb9c86dd6435d55841001589eaa80aa01355b05211e901e148f39211ea5eec5822bd536500d8094300059aca5a0595e8620a01e15fafdd7f291a5bc4b1071b4a289652f6e48d4e435eb21adabfc2fdd57c9ea6882f660a01c5dfba2f5e5354f6510156a8926d2aceab32acaa57a97 0x8283140020600983905f6c5f5cbeac061191c2f943e1dc6f573e3c48af4460024c2c2c2bd17d30c42c5192a1f1204592dc02197944aff930a012d80f2823ab8c4fed096a1e0d8fa79131b8568db1569d46e07c1794be7aba25a95c344a197f48e4372a5f2c3da871b17c74a289f5b0d5849b8f390dc2c86bb2f083615f2dc830 0x9aac63b2ad0a57a5a7d3352fe60716b151c0345d6bfb117842fde820843a02a136c0288aa24b8017a54ad5ac768e00f1a3c8f704c56c9a87c2820716f9a9eca7d2bb4a80a8260308d4a7719dc8520dc757255bd558d5e156f150057814391b402c8a87a871f01297e529d1b6a5fac5f9c2a797e30001eb2fbe64af4a322a1ea4 0xadf2ff68a5545776422f91907553a944656224b958a8e01a2ef0a7c0601c600c80aa5e80211b2eb8012b52ffe0e5e0e56b8963ab192343c56ba25a874f710c2a4055625b85915105fe91c83c81297f504bc334a154a7445512568872754434d47555ad6c44972b151c0345d4c510cbc52c17a64e2e7c8f345fec5fdd3024706 0x2031aa64a99c5484304da95302e4c105cb2501a8c470011d074a76a1701cdd2c23cd4f056c96ba56c4b54d404c395f1088ac849acf5f54c0991154494de50b853aa31fca1e8603c32a87332f8abd289ff5f21a9c216bf00068b94e8de5a30602c171a23d7fca44947a0caab1039986450115d12d43a796c0794329451c802530 0xf88485fd22994c1190574ca66932452a956a1cfc1c7c43a88180083521949e54f1722bc4672822bdb2e65c8303e30364f1172cb498a2c90506181d6f2a40b159db955cb095db4554a8caa1ed9721032954885477daf5ef51fdea5394ca242b292caee72b8ceb1390e22c860979e717fb46c128a3eb91d1439da23791262af1a8 0x1132bc5feaba050188050028dcab68b09349572d4652380503a3988388b1316750310d606bcbabfd565a4c545c0a0c303ade548162b3b72ada2ae5a8ca7ca84ae499642080c14b553d62672425d78a4e42fd66a2688187680e862695431f81e1ea10457bc43035dc5f6bd51d740d43509011866136d4a77395295719c8157997) (l 0xb187870fdb644a2a181c896a2ed54150ea61596320e862857fe5460802347b0b4fa8ead6ab9ca4f6d2c5361da74181e3349c5e2a1aa4414166251d5204122c9eab3ca79c201d3c46a918a18186382b8017e52e1495526153f553548c18aa609c8b6c8e0140e96590497bac912c2822465552d5c45898912214fe51a9567503 0x1c842b711643c4b74ad82825ee72a52aa5391caa10b7e62a91824d4c20763075f564942c40fa8fff4632c2c870adfc60109227d1450fa92abe026df6c0eb617fc9d574910084542b39121825e14ae27efa6b3cd1f3e546a53e95b156dd477584c3359d5c456d9632062826e72a52ae3392aa86059da080eae51d4001629c152 0x291e6b41c6054dc45475ca2ff24890b07928cebd914e559d54c520b7aada282789345cb2654048a7aa98a48a83c0a12068bf59a849a8d4ed135040f0ecea8c8c02419d43c27cb950c8050f25ca8e7c4c70553310c52704f12b5f84db305eed8e927244c790aa7da995d8c000627f68fa2cd76c125182b145c5f6d14c2a3a9662 0xfed38654a954a5f0ee5009aeab52d888e0386f62a345dfe541556a510812812f4555165c00bf298373e44c1608072b5c4049f09f753e94fb5779505508a94e09876a197015c15411567584fb5bc8af2a906e5ab98ae6a976a8602325554053a978a0007183322ef3903017eac02a9eb35146551d5420dc18910a4703e18aa391 0x242b292caec42bceb6187068b72aa5ab25c674f55c3f6c9c872564374d587504bf92232a5824cf6a8ed54d5344a672a94aa5aa8ea910505989204a0aa649152414b545e2b04a1011950004cae007494d1750d49c5f8bb1905c158de0b45e31d151001dac0103c000b27840c86569060fc922b292cae9aa983b03e8d754c956f5 0x6225184b131ea16e9ab0ea19881edbaa90a11801308cee33a94e8faa669324100aa5001e477cb052ad43bf848443a40525ea506c1bf2d9110a432e0028d5775308e51dde65fe24d9156a1decc105948a5e1a080552800f23be97a941b06fde74e223494875720c2183bb81650381dcd403c8114a1dbd66a2d90c5e19ef51fde 0xcb87149c15d98ae120d175d552f51a97ca014080e7a930e07000d83c39fb53f94502013ea3a06a5028005cbaa8c5af4ba196608fb061c1d45233d0059eae8096903540149e514b392f4ba1ae415540035ad9c8a01853443e7e09e078f1d79408bd64119ec40186a613efb4184f5c5b84a4cec0e0d4adcaa2fb7a10c86f05a20f 0xe54d172877021b441567faa06a2d6cd9773149c54d500c33d6d812679aa8aa5ab20ad72964003e208470ca57a9278a181dac1e0283a6411cd186528fc028616c0bfda094670f160ffc8a5361de94dcab92ae2b93ea0514364c82086615c6ba81446962e0501bd43c789ef5cb0c4001d7257682519c3c583ff715c22e32ae68c6) (l 0x329e640242ca6500460fbcc31815d98ae099b0f61a345e16d25a18e85d552f51a97ca01473d422f08098a930e1c1d45233d20372a1820f2e69d266d148210068679a98abcab20ad7ab8ca68f825228015455e54b238ca18050d4558b400617cc61ea0147ad7ae8d5592b0abd9ac9170c1214b8c618a144028f5a0f2673d49876 0x3bd395f00e5aae2b191ed42323c9482d35097802b20de6eaa7091a32c1b143cd93748d004089f1a123530d6b4d09de33283c4dd5ec4847b881d08caa18ae42b8ea85a82699a879b30ce6194061199ca26208c038410038aae32b8eba1a5ea79aa4a4d2aeeac72a68a6810358c80272f0a18100686009c110304ca89887219caa 0x4456d866eacd2dc3000382de66c3d06146c50008421fc0240a89a9f5b9eabaabe6ae72a24af92b38ad1919eed2b52a9eabdaa432d445754f74218faa7b0c3f8a855fd20de9723d15060f8a1e8c1e9c00cc93ad6c97753cd4f354a1187b187718730f8a26a41834287a3186f5aa9265005eb512508f351a157850f3e5cd5ae51 0x43d6bcc20c311ec000aa380e129a2e2e086f431508710d1eaa7da87ab16ea2b48e1d61aa8980bc7ad408a481ecceb03d7b533ed44348e1d61eaa6aa0f562dd3c88c458c5f006e310e339c63b59081e1568ced5321d6ba400fc00ec8916b731066ad401ba920f29320668343dca2ddd59a5a8aa002db2aad9110abd2ad3e0000c 0x455107c02592d440f964f51c0345cf842e0837655db5045c129dade85ba4e52f8a0aa0f8e119c6231464f1233e627c0e7a35b3136559d7756857494a4787c319fe625cf8fdb086a738d425d9a40f7e4705ba9eea9da4e916e9394e2fdae83dd83db8c49b44467faf8a07f3dd6a426a8aa529d7c2137b8201e0d6b280dc3103e0 0xab5710dc290de8aabb6aeea8469fa805dc53eb7b95b29f027c80258c598234f957a5005641bce35008e10b2b94b754ed2748b749ca717c3e5ad741eec1edc2165ba80477a65729babc218af07cf18ab154a832ea0fea9f2c7ea1c7b8e1550f3674f98a720c708b5a008605d3c883898c40f48b753c3d1c110abd2afe906f5a7d 0xd6d28b7c0e3784994029a732c907df21eaeb21405a39ad6b7103d3f451741808180932e2c6854d1f26b4595a344b0a191233dc3580c2358b8ce19907ed6a53ba2ae92a2aabc2beaafb2bbaa59a09f5a06d95a51f027c83ed8f27009e585c7272a912a700b84c3a2e563217c4b908c8fe52997ce69013107d707d3237bb1d25e9 0x99d3782d11a2e207946560063214a85aa1ea006c072075c902603f3b7c18bf21eaeb21402198bb01cd31c01c8166a0a008f70154260765df09ba0000607b571556bf0811b04442f1c85140fc6e08017c011ee3580380aa1303b2b78df0014d39c60000062f2c02d8d624c9405f5607029d9e4b8119924ca6c38f6bcd662dc015) (l 0x2b68b7604c106d843538e5f0004b288846427211d52a94344411a3d8510b4fa0ca81a87ff07fb3e41c16e2105ef4a0aa5a8e65820bf2cd4b1d388399506556b0fee5091a0918900d1771943f983f78cff4685214021ea9eaa10e09881e494995275bca0cf8c4c18cb07eb01c318e0fce6d11129e34f73b418c33e86b0071005 0x94d1700d0874a55f157894055299464546101055183b4076704c970351530489428f4a722d0c4f543c11caa10b7eb70d75ffd158a100c20763075f564942c40fd184f1e056515d6556d5e5522bf9a4be16157995c2543147c50e46d003fa98d718d317293e5e80c679f0147b00ce6596e00209710dca846117c15ac5b6d0ccaa 0x4030093c66950874b55e65025531588e86af2b16a637c009d256800b202ea130121768a35080860ba5e30cf5295400382853902062669a91295a55616725f5f3883c2a63e2b2690298a00b80732f7587c68c9596aa200c1ff84040131508636c57aac9285860ec9806b05c74b787a1440fd184e285879947b5477c024f196554 0xa40a01a8687a0262b2f04178004c2338d40493108816a72133563943743a3e2ec640d6170641309bc285f6c79d73a3e28a752e904034d7c62fab2968f6e22c39badad0a4922c6054cc718009812747768187ce8b4736f822e5440183ff2f551df0809f1dc52815325d0e30006b14585c1e84c26f16e2ed82078841394c7f5559 0x5c643055f2224a5f0bd463288075ba93b46216c57f16bfb5d18f30051fdc0831de0096f18f56792e2446a7a826e62b88e2e14d51615444e1a9f5bec0810b4a560c4178afe11018f125aead371145951181fad5402e18eb18e70aea0c21d156bf91076a28b73d4d17810f56232439510543543ff9c3040f847d7ed68b2a2aafca 0xb16a906c29da7ca437b7eaa92aa8ae4a827c0318b31025025fc1933f35650fc02a09880f0a5e640c497966d828eea2eac0cb03a98ff106d19f5b8aba10d644a2c6888bae9160008060904c5b54ed587531f62195ca32c4e1007705c51500737007205980cd39be0040e804c59577d585580d5fd531ee00de101665bede4452a4 0x9c51f7755d353eb529d1311e8bec631495541d5a14f8200ce0fbedfd097be3503f335c2606da78128290c5b81003b0037006df4882a44a01a25d41041ced5ea2615da1783ca4cf1e0c621ad7eaba80003042ab8bef0226095a6b85f2314882881357a9a1406123d9d08104641c912a0ea916d21dc3fef82fab385318a013cb0b 0x2c40f34bc0aebabe2a8aa8969a55345ca35f96f568c2a3caf52dc482151e81304a4a3294b7a95c2a6423cabe1725a4a49b102e5356e03b485bdac5f7587c3216228031f650d8f92919e452ac2a018587d5508738beea117828aa6a8403c1524419dc2ffd4285ef2d914ea602c404f88569eab30a816295e7501951d504df1571) (l 0xeac52985808bed62f2c0eb0429913106d1bdea24a4d95b847953d52cd686a6a992acb2acca000c8fab185f2a0824ab4a7aba198604242a8f2a7c4f54ab56614984731d04782a9aa45a9b0e10a904920208a558540304d08728964b140f10029aaf22b2cab8aa005c95975321e0f8d223a16a28014d530c0800f6400172a2de14 0x5acb603c4e15444f626c955357255ca51036fcd06f37d58077053b22d4664170895949cc001504567d54241007a54e1532510864b000609a10f46218553b46216c57f16bf1181f1da80c8b8015906f0f8633fcf8514c46a2254d555572578005c2214aa45574e316b6c21a9cf851c806843a3cb00aa50ae92826117bc6af22a4 0x8d0c29aa11970acaaac6a649d6428cab0a662d50324689156c1f0ba11eac985103e63549657c91183e953555560808231f0a020ccb7881f31aa01846843c02b10a906d1bdca942bdeaf828a2e0980cab82beea117a1aa00ec56af112fa25d4c8f9f6191b037e9fa8208ad4f92435403f861513bca2ddd5c458eea019d71a2196 0xc3ab0b8900299a3ca21ad7e21ec7aea026091000872a5d50325611924bb4695424ecac08918e18c74a0bf5a90ce51b91583c11788d22b0b8924403286150610fca8d78d4473d3310d6bf10f7ed64947d603521bd434018f448d5a857c541318152054a94c403091b518141942306a4908811a270968619982acaaac6a01104e8 0x9d58e425a84c48151cfaf0323994cf17c28ca0e5a5016289ee9982410d6bf12d3d5a38a912bdca46391ca8caacaa0186c0b0fdabf4afcabaead4aa4609f7597486e240ab64089315000d4982440021ca975427af4a192f1f6b332958c3246151a545d5424ecac8c70c632fd19ca56294128aa121b96a43c15282208d2a2eac 0xe14f22808b18fea8f80fb18c25539942845c2a642013c4f157651012020980308a0780e948a7105e1e514682636cbf2c3c774bb9551cc6001d70a54d51f1a9da26a081e0ba4cc12086faaad7e762dc5aac30082b260aca5088e3341072993f1f2a81664ec64dc171e255985416fc25f79140458c7f0954c998b22eca762b5586 0xe752ab015160bd20c6a12d218392c991ea019c97d7ce20f09129b1fa305cdaa4a653d81ec01009e194b0780b8450ba5328eacdf54150f957d5425f49548f5340fa2ec8be0404808061144f144f79dd133e470dd4762be684a48d2aa6f5acc81c76a929f2aa323286ec8be252ca34201bf4205df96032ca218de1ffa98cbb5e52 0x846080b32de102b7912ca6c248b8c866abe44794461847b4a3a7aba50a779a2e7fa8f597e89d536152873820cd230f74a3a293661345c5c16486f12b5e554448e799aaf925f4655d4a13b46216c57f35219530c6397c46ada826ec2ad7f082b7aadc2ab2a1949140a581d4645d50d19e6972b58aeca8a2e91986294c89ea8088) (l 0x8e8f8a3013e88047958f4f9610576556b500883b2d5eb52990ab62bf0a27bdc2bfacc051e2d944314a196176a037a95c478e820dc71b972b72247963a3e28c04a32a50a77c20ad428608195d958e0e82918fe3177504826feabeeb177996b192a89abe432ce2b528c8cb194ef10b2f8692fa58d2a5fa32bea5020cd69995b0f6 0x834d5101a08ad56c3ec54b7ab27d49d57c80fa88d5a557162b570c63c28aeaa6665bc21ad7e5fa1911a6bf96208c3f6d8ef440b61d0008332de4aa93eba3200c8ac234a1508784540b56e16285d50d19e697a8a2e0981aabba805fe548c62b148d590503141250805c2aa8a5d26a14e4543137ab2e226ab82ab098abde0608c5 0xaeea9d5d658048861582f1074dad00823d55e5c49302061124a33a9dc8194d40000d4920b12ab2a8e7a6621806021c98232ee3050969ea408ab95234ef571eaaa5f3c3ad50d4952d509eb1676aa042596774fd611532544238f357d91caa73ac462eeeca21808fd421eae2a97eab52b58b8f0174210c65cc20fc156c644afa98 0xc7ee806d498a98b9042989553b916814179b9051500c7c969ca98b91ea4ad6a9902a95a8184a14d8fb993c2ae18c609df8881f62a5884f4b5a7eaa1289ee77248941e2a3fba196498a98b90049b7e22054baa13d665ec3a3d003c98ce2dc477dd2868031e8843bdaaf72a62aca298581cb08ac24aa42d50d19e6919242209bce 0x3462d8d4103172241517549b6214c4c6cccf92a40122183afefc440956a22b8d06e35dc8afd494561f253023336bf8665cb62453cde0045e315ad7f11acb59993198f10c3316078a8fdcea3a009318092a54a01e388e9faa84b0a2b94ade2abab01abeaea2881b7e68cc3beaccc1858d997f12aa1bbc170e621ca052b1a9814c 0x45fd7b209482d50989528d68344ad2c46a4710150a8320394bf28e691bd2aefabe6a2006400c67931d142b0a4ab813e48de0208ad5eb3d2d17533662854cd78d85191f94fb060466ac7ab99a77009c3b8d239e40a8182414b6474013e01362183afb8ea8bafac1816668c7f7e500973ec20540c084f1582e53f0890527149a53 0x2f85ea31ae562b17e14f8a9aa96a09336e6c95464932914f31930ab7aaa3f1d76314b50e908572f8507df55278370995398faa030072b1a90350c54700180bd400d932a9902099f4415ec35999e05c7e90c8b60006c203e2e2750183a146508930a1b04f778d6f5149c03785508726b8715b350ca94e09c5de3148cd25902602 0x1463fd4315097d82b169f25352d772a1346750014eef923bf9f184132afaa40d4ce395c504bdcaf2ab00a01229e7744cf8e64c2adead92863e8fa2f91a02b542f558a7c54d54b5341d902f500863e97a932afa251949855bd44f733861e866fc5123376000647d58c2f95041257652c59652b8b12a96caae3c54028c7fa862a1) (l 0x2a8ca4e299cb1b284df015614bd8753712e2af9b6580645611c06eaaba8a843b2aa24a2c54dc50b8e10be4f8216c9b252d4b852e957f57d54054dea305236abc2ab0d4c020182516e751d00498c04952a500f1c478e8f8a3013e88047958f51961856c1482a5278c7378557455cd4d0510765abd725149cd755714b65571e2a0 0x2775555f7add396a21bdbfa10d62514d6571a1814b5a36a219d25a33ae3cb88feb08550306c78bc260156c04ba4c49901148829e19d36847d8218c4e28c69c172994a450ce2bf26b1f3650f880f0a5e092ca71ba90cb0aac2cb742d50d19e6717515615145dce558d5d8509b61e955314b262800401887c504519cf30fe2d6f9 0x6baaa831957158014435a4c421bc881f62a5948a8b2f1588732246851b1ea9928a2f0981ac86052d68da88677ac46fc2ad80974989d60229102d8d08fb0431952e9e14ca52294bb7314cf18cef8ced9103ec54b8c535c260f025055bea5248fa8dc80346f1960bc041267152af5086b5ffa5835b107e3cb88eb3280003093ed5 0xb686df29b6a5aed8028c100b55339562e2027c94d4b5239a302a2f4a1ca1cc31f57153e296a5aa872836782a075b143e81a9fea12fa1599e77349b258ebb18a5a874842b97c283e95a935bc4af42950b0e2c2619b66affabeaaf3a828a0d287aa362d08930486a03020ac413c95465861459d9d8a772c8ab6510c22cae629a0a 0xc0cf959ab2c267cc962fb400c6740902462cca65695ec04792ada84929dbb2f86128da4aa02bc440cf7b4a09c92457c9c3f78cff8695442800454cf583371bd43489698abcaa79c2eb74a0a00a2ea884552d5421d2e54e15b6568d237897d86a45315246c8620dc5ad85634e17884611031164a0653589f118fef738008eabe5 0x953b2b05f7c285adcd757e15d88d019041b8ac1a9848d35bad40ff482c3bb0f6a2a3708388c88cb9f86942310ee709563580dd95d49ec2e052229acac178802230d216667fc67ec070cfba2cf51570011d0dbf0d295698543d6e2aa12a91add4802fb288eac94620460329737b8d6123579d74e098acc029a9e4b908e0ebe53e 0x29a3ef72bb507d3087f4c8b4826449151a728f6cb1c46a87755c6f749566548df756755da5aa90daba2ab2a80470859a1322ee966c00da45d4484c5eda91e683cfc27c0f6a51d1a0b34aa465a61feda807238beb9606ecb2fa41760a3530d158310e60d039f036451d78c59810ac28f7a10f6738b4a9a3e6e29bab481a7451a 0x6b63ca5b54434224d16795ea912888f003f17280458c7f8b922410d6b7113eda97516955f1438e8f2a61b6b1d2fdc0ef799b0ef02bbaa68f889b088b464110e34468b7cd0f92edbe02b15e6686d5304418005e0112e5f910c1d7c44984478aa4d704458981728d0b8af5f409f2110e7c096ecac5530904220ca0a0e96fa2f8f) (l 0x8cf348cc34c8a405988627a800004115e34968b7eee498eea41a47089f1a436d44ddc45596758a523ca68fcb43de6eea9b0f520d1db6a1a37428e8eadd4bbd5dc8451845399ff1156f58c578f05e1bca701d2921aa91c26450523aa68cc229c082345e3fbc45191d52b56e8915f0092928b0534562c14c88d13b6555d7cf0bff 0xdd0698aae4d580216a75214ac69c117e2f120fe9aa804363c6e7f684d7e1f404e289c9d757200314c55100aaac6ae37bee912de955916f3f5890aadaa22ec00112018363c5e08b700b740ce5b01e10c2e53f08fe08b3389ef6a2ab7083a92aa62ba8b771c6580ddd5779508f0cdd2828030baa14a77dd5f854ed59e586d61c56 0xb2ba4b551ca523156657694a15578694c5a1984a020594d2794c5115e5150e8b6945bf7993aa453d929323dc8c09aa8182754d8f4fd5c5945bd6a071d75781780390b6178a2ccabda8095e01c0596f04f9fa30aa62942a080ea4b90b6142ab22de6adba90ba7045f907f16b66078c008a62616835315c755cc06074181ec019 0x66da8256e578556bf0251a3f51918a3a7c086ad29c3a3fbe4608cb25c84638cd54f929a8a55b65245c643d7d47410a7c1a52140428463805d93e4a6ab652459ebe5cf926e703ebb5879c2e14642c174a2cefbd0d2b8e052f892a9a3f76a2b1a50c4087f398d20566c46196bf710117795c6f59d508f4f16e850f2b8aa117a1cb 0xa69b4b86fa3fdfd312b70c0cda0def929a3e11a6aaf4add452d47ea1c734ce34c691802fcb42dc66da99aad0211964886818334be2956a2245c643d7d33d842805fa141b6a02cc9ea1185cf895bd6a3da5a950d54cb63d6c3aef42e11848b05bad40fe5ca3816a217c8505cfd245d4696d750174233d792f58620e0547058adc 0x12788d3d8d354ddc5fdd487ed2968881e1ec9ad5919b5315d46c8fdaad9ec0f64b99a776141185cfbe8af5a80c72d6a72252d0169d006ab5d4d48702de4a921585ad4e44031c05a741750d39aee579a17f6620e052b08d38bfb220a4a2f140ae05a018eba8b5aaf8a1c73915e68e053414d3794e469ac030d0f7a3810b2b05f7 0x4315d8ad148218157914d1f6e543026ab0ba918f7714f44ca847e30d955ed588580de05821508f0e0de2a46e8ac1cb06ad2cf70234c471ba57f56f557a2ba02100e02ea8aaa32a4cade628000240ae116b5351e35167555c37854d1f6b822dd750d438d41a1c734fe819c955ba8871fb40200621fe0126b340ad7792bb9548e3 0x4f82886812e024add8c1b081c4241401b50c029beea236c99a861e25a0ab28d1a006147006048003a90071bdee511ae13d25c6f9374adba0c0dd6a018955f95e35347d3454e1503091062beaa463b06f62b02a391e753395040757302adb200058a78dfb558c3c1b1e860301eaa0c284053d4fe7bc352623d7128d00e4b0dee5))
(n (l 0x8a21ffb98215730c3d4f58854f959c86a8c4f14950187f2d81264da934ac4ab00abf2bc6a68f9b6b18120040b6b0a0bf2914500401ec6c566571bcafdabcba0f42353ea8d1fea01d5862210905002d75a30ab7a2bd501cba159fb843141954b8fe211c69f152a028680a2156a381ffe576cd4d8d4b80cf4d76223bf8846f80a 0xc6f36957e5789508f8895b950c10c29a6a463bf6a4cabf8afeabaca682af4ac42ad4a0183d422f8995bd582943291ae4923f0ff53f1d409e53e8ff5239ab1fa4faa2289a2bfca87f9888a05d68c2a940a5a20807e0d457a12dc80d49e3f88a45f707e10c5278a7ad029b658e0502a6db6d9db8f0c0062bf6ad0aad6e201fa403 0x3e91afa05415f647b2eb0bc0e37bb0a6d29bcabf2a11e6827c5809ef574016bcc723f1406984f4033c8f18157954d1f08d395488032ddb23e14d01aab244b311748e4f18def53055ca91a743118fe02a9f1e90e356095e55347d2356eb918c129aa708e7084b291e86a4a54c04822bec8f8553d6b06cb1317bcbc1ae1df53795 0x1b44a298700c3fd0140a27276d5c800c541544032ab3a80d73c6042aaaa072a3471bdf657b55e649b2ff12aaa622810aa82b74a7f1e3bb829861e4d284670aaf8b01870423d4a726bd8e100c0b32b85b72ae4aaa0a201fa40308a21fefea08ecc4911bf53206311d62c17a660ab95234e86231fc0553e3d21c6af2a831ec129a 0xacce2211e601c621d6e699201be355e17fc3bb84c50381dcd403c8180a1dbd66a2d90c5e08af261d558b04153e2baaaaa988b560275a0e618fd6586b7412affabf0af7aabaac52c64d1f433c8a75554ae4c32942b612267dff56e3dbc53f1ee0a154355b75278a8280db1f476d4a15a0c8a711de2714400a1448e00207421fef 0x554484c4a978a00fc9ea44801150518db9578c4758b05e9982ae548d3a188c7f0154f8f4871abcaa0c7b04a68fd5414d2350c3fd02a0afb23d97585e093d5d655a95c6f3694de538557e5341508f2654d955e97e06e6aaa88f7274a7d2aaa622d5809d6839863e242a0d4452cbdeb43ffa813c4d54d5d8d5b96658bd50954b86 0xd63a4661401ce5c144ad745358611f6708f3a9a3eda3a6881bd8421bc2059b357e1751b2a88106290b62ce652b951c16ea02fcbfa41bd295a8870a80611ad2f81451624520918eec2ad8a015494094adab98ae8a82679b469183cbaa1fe569162257f5541588542380d32443a2d92aaa60ab10aa82b72a031e3aa829861efea5 0xb3bc528d798d77aef46bac831484e116b4d705e130dcd5ec91a735ce2a916e847f8077a2b48e0ac17de6b8c7f7a38bd917ce952d244a11bc005e35be319c13d9adb2d0fe966b5cd2a35a60ab44843007580599295fd501800d2454954237695e45785569753d542511f6359e051384bcf4809be1eb09a644d43e7aea46b2d900) (l 0x81ca7d819fab373ed25605580633a0187774a11b638b0a09baa70a0faea87c1413529dc154f161c53cda348f404932b845cd400018a2b27d4d838d818d7f937d80f35a88483a83d0003cc51a18766bedb2243fdae7068d7b82cded404520ca78a42d8b2b945e70696b5491120000307b1d66d448d5d956ddd1c00eb16ea240c 0x608c1301c149f038c3aacde840ca11c6401090b0289f252b061a91079292624d48f3a9a3f12aa0c363e36366150f595db12264815d35362e451550403dce32042ccad82304c070121ed30a8211d3dcbb0a4b81cde9ee0d898194237c242c0a27c94ac1868c45d8a49893523cea68fa0c361e4e36566d4b575218366c2d77aa8b 0xe6906488123698b7408678b81eb4514d9787b4233cc1b2b32de582ad0123e8afcf6021ba906d280fb7844d17527983cd08c4186207b4246d7520ab740867840e73aaa28d75364ef085ba11fe36464b8e810cf8ad09172387c1448da20e5f7c4ab7427315d155b55e154bd4474243da6150423a7b89979e454100f738c810b32b 0xdd0606eb63d58457a54d1f0ab28d3068187009019a74ae12a469ceca1f04d4a74f95f2500c3ab03a80f718a950425a3419711bf0ab4ccda38a15477d061b43382e248cae39b3f73c4014d9d841b8fef366e41d4d998b0dc4ca921bc53354301a8a6baa4ea11bb8a01b1aa11609580504dc1548cb05f307b0da501f6f09a93cc1 0x9aca6fa80621611582548c134906d4c92b99ca6d3c9b2a483195ee92e3a0433e2756f94306b86355e450601d1d51a4c5244828022ac5a860bd15ea80e228ab30a889283ea12f91db0bdd8800a77b82b7689283ea394eb647f8c1b081c821b4b4e69240c83193c854125c3419711bf89d44f77f55f4512d08d709e92e37c9c056 0xd03d292d5715d8d50c7d5c505959156214d1f81952d5631a61e84c827202013f4013f291202063f8512db06195eb5347c0c352a187a7aa8eba77b845e83d68b22963b100920643888c64f212e00c4f150ff08d554555d43313dd830e1082b88a91825fd57d140209824413807fa015124e2c3701aa488811a270903b30a5e67a 0x41688207b6898f0a86d9c6d8c6d7cf50821b5b45cfb1288e181e370b281ee1145085425f7f9004489460363d3cd8a5a3aeb9e2635ab0ca68f93c5015140395994ea8a2b7cab6a914e140b24ff21d00310ff6a54338ad430f36ae5914b1d880490320fa3888c64f20271a814562bceae61a02f552d505d53e2c8aae2964060410 0x2454f8ae2868a5d4411cc31fb2d18457148202eae2fb55bc698a020e2c946cb7a2bd501c451566151145085425f511c92e1611f89682ad1d70ce2a58194e2c8a74f150ff7fd5737d955c505959156214d1f040181fe5496140497849580e2f4443eb30a853aa28adf28602d059244b511cac52d519caf2a0816e20a06dac0c3b) (l 0xa84bff5a1092f440b23084284ce19a3ae4f13d52b140538dbd98852c70d55c5390041c632fb829d6e40504515be5085510512b6b6a8933074f152c0ca4539b772b8a920484249c596a5ab7e849bbe54ae288d31c870d4c75020e0a972028228a882895b5b5449983a75014071b7336e64f7609a965b0a029a90e818536de0016 0x1704c728948df25aa33943c792670816e20a000284039d4007840789144849f15c52380503a596468c29d58b56354730c7e8c2daa24bc24ac0717a221f5985429d51456f9433097f8acdbf912e065511c4362b54cac57854b54672bca8205b882818457148202ebf628b8a23fc89224dd2301b1f181224503dc228a10a9b0e11 0xa60444e40fa3dc525d3e50308ebdb44181d0ee424fcc821806b2830cc8a74cb3706561712044a97280b7389e51655ecc349f6ced48e0ac6a65f79548444017ce400e1fcc0b131ab061dae4d580206a738b2d369ea94487421ffed049d912ee944d6140085529d48510beaa2980d60452cf6a3ab54a122c4eb142ea868cf330c5 0x8dc79de5475c01781a79284a8a4b16d456180ef0917580470561e752fbe83d58252d7c201c65a06e2c086c08590e00843fd5558a95d15261572549927fb00b6370e359180ad5501145950a070b4044b7827cfd24574d4b243325615c80888fa089b098128e5c8752a6b2b14ad57a90e292e5598b91a80980e038a12864b96d45 0x6d9121fe043c29394aa920c657baa05094f22de920c657ba4b8e810cf55555858a94db5779572513df001c2ad3a80462d87aaff2beaa0908b8ab08adf09241d4af74042c253c280a5552121cf30000dcd8dcb8dc9a48516ba5ca5aae85915b717cf65484b15c26809ae1bc01e60b3683049f8c2d3770e8e19a3ed400c5d08483 0xc3aeb1baa3ab1128957012314812a63c8047c030c84046c44063d93be63a4d14aa52a540e3e8759526537461a5dd8575d55f55954c0174022e8a5533477296c839f94155754c65641541dc501d00202019ea87b98cbcacb54b729f6ae0a97cbf013e2baac82c0eb1ca9b9f282951462a4b158959f9a980403006f8113281b129 0xf094f5024e04c4219898be9011f486813ed0231528081500f2376e067d4f510c40ae729a66ecca16c88d9baf1bab4c5a358a408ba2ef00bf8a1968cf330d2320ca33003623c3203d05d20b56c560a580145ea31298ee2a1c1215a0042406a064a374e2d777ca808ffa5008d1441808f0018215ae58b14f414c7694865d84d144 0x260f550e5e18c54a9821d58f046385074cc03203d016a90651c1aad9ac62aa1ee2257414d320826c36e145c156a5a29e404048183130d9aaccab62867260165d60ddfa62d1acf25f689015ea6eec4af898771464dacaab5a8fbe092d1402d8d624c9405f5607029da56a14a8cc95f5475cb400015100a77d40f5079244a0cfe) (l 0xc3316280c3e8f62964b41a1efa704c47ca922974229c338bbfda3fca796a0901736e5442552c8098378e348a0144376a391f954106f0cdda92824d1b1f2f00257c055abc2865d98fe1f6c793da6a12fb05228ec7a1490c809211f162808ab12ac6a048c152af0a5d008b9c6f5455455015e1184417360d4a56e540353091e4bb 0x25aa281cf42a7fc40ad448095f48ea642379e1add625c8c4c5f4890486a62c025d0857379625bc32011735e56f3361d83c91418081818b1dc5347c4c3471f281ea922974229d5e5788b656a1c9c00a5a1e0398a55a72142b58d544c5f4890486a62c3f184ad819db72a5b295aa08090011f69c130b3aadaa3efac4ab1a97413d 0xe952805d356f0d92263d684b7afc555a620f50489818096b7a88ca785825bc256d55a12d629b633a50162ef5254020514e54815c057095c3571144b38c7f12c6303e9341fba52b16ac2eb0f2da491a0ac6fd5c25048d41de2e61d0482c42a86924c02c8ded8deb8de98a62dca6020e56d14093a3c41ab0028c94a75170b55329 0xa5fa8482d6f0da8644c15ee5895404f74dd958496095088a7d44f501838cae52a6e8bb5b09133e7fa85f30c69119b537d64f156b77c10108111aaa6dab44a8329be70643a55c755c9f4acba8485492c0af3237c680d1bdf5f8830791df0994e42d6ae32974f287f01e0980285b28251d54855c1570d5c557a144b38c7fa3d086 0xdcee434836d560557942756126e3cb2c54097f097b012f13c8920977064e019b3737fe3a9e044042ca4b2bb1ea04ac399bfb17ab17aa7402025ccfc18a1f8de065a81924ca4d216dddb54e8193c5eab44a18fc0aab41bf712fe6fcc4ff988a800489cc4808de08b8708bbcc15de179296404ac6fbc4bf84ea04459644257d55 0x13a2cb15025fd42a54d013335836d778566aca8a08924240c9c13166e0418f502561cf23381e3816267c0e1c076f0ace0844904c19c54043782c8248416197e07e04b9964314de06622c80c0821a07a5284ae2babee65a81924ca94a9349a655eb16de283b6a147978ad12863f400244e624046f0e008bc0e8f458195cca414f 0x9b659a71d2bcb400243b6ab22dccdcc47b93a014130e288cd22821fe9d2285c8002e4915c750abc5070481432d40c92652690b6eaa2a7d646e3aad0126c99f31117aad12eb47314730c7c48436a18a3f0050bd524093ab8ea5d03208ef138a20050a24700103a10ff149c62c18708bbe075e12433cf459e1731a41a4a6daac0a 0x675382e5809d171519d6fd5af3a82c8a58e62863e72082c940cca5119a45043fc4c59db560c380504a94bc571d6fc4147a070a2dc802905a80524549d5cb50abc483b0adf2c36ade1cf42a78400ce6899660a5530543145011d7b200100878aae605006001724eae5abb6a5d0320a70c2c4aa3165543360c380a4edda1454131) (l 0x264c4a2f3363cbc582d42426eb1642ca4cb94019d544dd983f05114673f06100a1c231988821a07a538aed12abee65a81924ca94a93497ac5b7250ad70a3c28a33ac16b661a65d6818f814130e288cd22821fe707cedab061c028f4c146752712b43836bc86da9beaa1de42592c6a4aa363dc7504a5a9c4c7867db10aeb90d4 0xae62b9aae72b9eaf92a68a098b8acd0d55026eb99e0008099f3faacfad80a0654c90a29b34f50e15b821388675568186c6da9c273d4131e54d09fb37d543bc84b258d49546c7b8ea094593ad4f4b20c5028266c346ccff249091c5481848e2b20b591773b98265c9638c5814d10b1aa04a5b6c23d8483654db5e08f50183d4f2 0x3e387f1d0470bc942b9aae7aba0af9abc0a5d0320a6f1c72a293c2cb062bbca8b22a504c5d50084aa7028b2b5f21a9c216bf3905828c4baaa9ca3c1565441790bc7549a0fdcd87cf8c21d05a88963181e18fbb8b0fa807b05c6f0a16d92ab408004553945950156262aca03009f8ba452aeeaf1c49d4527027649d184a942a56 0x12eabade054ad52743704a188b0e135587062286284d195f7ea1b014224e92c50abc94184ad3ab4458b32d1c3b256a4d20a8fc0e1bbb01c33328e250c458704a33a3684d55f35688027ba2a283c32a162b3082af86a15ab56a94b370d431f120eeac40a12280eb9221c188a18a134657dcaa314a032ae4a1caa3ae013e41fa97 0xb42aaea6c79148b070841d46a704c59052267f3a014b21293310cb3f048315afd9a500cd85028e2cd3d8a024812a11e9aa9286882d28d4f5d09431161c2eca720da5149160ce804ece824a55cd573d5d050abe0753c0e2394ef3886263ce1f85ef9a04fec3346c29b4a050ca8f9fe854009f19281078150ac28f8c152744933e 0x4252a331154f5717f3622a86a2da85a5b892b8bab460abaad0a6c7d661704d58e2b84bb946d93c8ea24eac34aaa1411248483d1635d8842a2cf661a837b669450d943e01858134e38a651ddbb57a10e539560251a2a11e713ca2ed9e738965a541fdc90a59a029e59161c326622be09039d1094367d0368816ec5a5429230250 0xde009e585dc6f5895cb54e502a8b7d88c95871ac4414e5a722ef085672540e50314205de880a9f2a832c74a7a282a3ed40f231c3cf9c6538d31e8e3397357e1532871db502a6631601540a4629530098009fa335875600517fc64b0f2c68ae22bc2a1f2b209094d320c51774ca3649c631c2bcc0319895d8d438be25fce2d9ce 0x6b13ccc33007a0ba6bca335013c13179546572d53940aa38108a9a2e26bc2e262cbf58d88f0e439cb581d42d54a95717945dac5de5ba8a0e792447314e419fb50f66250a1a3aeb02bf4a10dc08ab92b022a11e072840aa4ecaa44539c7f12649a73141c509018dd8e8e3d9e14f80e3bb56560a451d96291b6cb38e603542338) (l 0x2843914e06258954f52204438c38aacc7f1cbf84da96fb1192b0c44c8ba82d35097b90a832a11f27aa6aa80ab46996f56163a5231f7e41aa6006c2608f07a0ba6bca3358756004a539a4bed7c830d44d9895f6994987bd464dc9ea7998efa463ae7900c43fc1e5e187560044538189625220a7ab4cb534cc7c9ea9aac74a4638 0x468a02de026152890885569f0c86971bcb317fbb0a70a57544238e342eec234ca1c76d665529d27cb0128c09b70a9e1d299097353898aac9cc60800671c71564f582d1e4a609cfe9024e00c7a28eb70226d44d785c4883015ca007f1c69fa52d8b9a814731aab180c863b8b012811508f8f55f252d671a07801fc4320454d57c 0xf0aa6ca702bfa828f2ed59c58bbc50471ab54b10a8643ed5cf514904de5698d228e4829504348a723c49a5a54d8f3756024f628cd4083c2a49bd0a7a6985e29c8a7329f8acf2c42a152b87e81a8ac4e126e8c44a56e8e4722c04323151ec2267c04f02ae698ab2137e3a9c9409bb1caacaa88ce3821a558d20422a26acd0a900 0x67a0d44e6a098c8a0b23253546a121288c0206000fa1f659594a62f08c01a89c55de0305985a201464aa6eab22de6797222bc6a69cdea44006288015e62967150df63a9e230c811fa83c95cf56754031b2824131794e4bafe4b400a990d55a96355089c936c45a951e346bd3224d2d2a1965940a982eddccf01912335020267c 0x192bf2aa85b8f40fb1f94aba8d0e27b06acaabf2b3da826d323497daf9065289b312bf261f65193683bcaca01d4014d5cc95659200115e51dd09c703c806004ab42d4014d5cc877452a95c4ed6d8408fcaaaab289c718e8882bcaaaa918f0ba874121398d84c07d65998088d44e1892f64b203294ad500dc31229e5c90af3a9a 0x56ec1fc131be0ae2aaa65a8ee85342a20082a201415a83c93e5067c77429a15108c858117b8c1c50a61a50e824273f98027d301082684c03c3f92aa81eeafaac8a311cc30a21a4f95f2fd290c423cb050cc8328c23fa375529c8a774d301f5985b208bfe26589d5cae72cb3138624bcf2dea53507a23c0d8301252c96a69cecb 0x48ce379e432d5f45f69f8596d4e55895f298bc2394e541f41703444c2bc3291a0ac1a9ca32b42d08cf8e2852c9791a2ca601d0484e6486cc7f1d7c32275c1d042727c6c7ba6f202c8c9490032550d209d32f8aa0144088ac92b8de2eee1857c90651c78bf304e7a3b58f540ff0bf7232ad6aa53c86a8304e58e4db404aaae165 0xdee49d2561615b08a421f9570a1c655662178060652f69011b5c5996ae7a277c0e1e47e15fb5c0b130c22815b0d4e682aa01400226217806065261145c1a0a4801000c64b69909845864a343c1354c23e4e63afd24565fe9f856114aa2406a064a395e290a01440e4000e70f459ea4108e3b98979f520c4c229087e9486211e0) (l 0x5e10080899aaac2914fbf0b0500f1c42cae17ca606411e281fe098cea8304e584d56aa0d94da48f14f513be4e51e884ed95e74a8021ce244f4e1353794914c49b0393a465363cafdbec00ce61906297b9413f294e5fa90629f1508f835000397e73872ec72dc7a2730166fea268a98831b2df079c9eb059423c0138de72cc5c6 0x4f3e58efaa1aaf8acc4388092020b802363996136e277c2e3f6baeac0b61140ad86a7339562160ac9cc6018a001001989072579011845170672fc8c907f24c1d68c74c968b0c94687826a9847c398ec0519aa731d7c0c4092980f1de490048b82f618e972672f3060d587533551df0486460505ac8c3a0901d7e4359384425b5 0x9e601b3916281c69111aaa2aa52c08af3a6cd6880bee04c46a110bc613c63cd47592b139d6854f001150058dfc22f1e4302428a4b151480af8f6545d6e8310108a4a83013c600bae94458a1602587d4ae36cadd2bc0af62ac8a410b23d2a1e56e54561ccf3bea040021b29e6190a45bc64d7eb024255c74284e942040f056d5 0x3d2329a001cb3d278b397e28c56e40145c9628574a82aa22bccaf3abd0a27ad0427e05018a01432d09e7284a4905b73312304f0242375701418105be539b64e8caa810c0d6885f54e6b80b39a404836d4f353d557955e9427421e8b02079973b64964ac38480a99a46d56e502ce1452e4ff4799cd3033e79a9eca872bf2b67a6 0x3f9ad5f554ca26e1028492f243456880a9c6a0140c24350a2423d58ad642919a94124e24609e3c809ef7d8cd84f2b8b02e68b540e1ce301413361a3667f816f016b124848737ce2a00abae257cb0093d8908f163358a9632899a562b500be0a4ea7a80c1ec57bd5e7416dc29ad10aca9e1b9b48090318a5482b1721ac72a50a8 0x6639ba618f8908f94e798c8448063d93be0704c1bea570062b4a73bca32bd4af62c22a5d3960640c3e575038ae29ceb2a4a05dc173af0a006ca31f29259c554d57858454ae1c5ef571d431f3f8260df55195ea57b14ba0640c3f9638eb01a9ce73582b8ad2bdcb08af2c0c8715cd54a75e16415231dd3229d031aac58a91ccc2 0x12a33f82239f68dd4df5038d204245cb00a83155c5555558583d482112ce42a304425102540cdf5038d20a3062ab8aaaab38acba831e596a53bf03914fc09eb410aa757ea126e6214b164314108ac2814628490e7b84f38e45b304a0b9db36a2738dc38d640845614e290a65d418f06108a8488d94df52b8797155ef571d75a1 0x811b303c3fb8e858e838631e14802342916f1524121f2561d4224e5524f9284813e6189c08022e7dade86986caa06a902b76b51423c562ac9f051f55128d0a45bc9c8faa7dab4c40d5f25481508f6716545a8914e23a890a0989071be3e53a06067c0bda12f902079a00af8aa30b01ad9ea327996473672f21cff00572b4b30c) (l 0x7f9d17051e280c812af0a90a0607940c18f719680458ae4284fe7228c49956a14b5525442014620051495ba027fc5fbbae84fd93c2e6abc2ca8ae428308d94f2453c22a120df52b8e2abdeae3a96639bf6ae98900c7c5626e938427dc05fcd30e8980834ca08bb4ea251181d0f32c80ab9a62ac84df8ea725026ec812b64a233 0xa1bea29d0e32a3aa94af52bd8b272c58a157ca533509495450591df48140b3851413a1f54e8fae61faaf8aa30ba000e016f1d1b0a07066375b391728487cd58751f5442b9aaf0be96a55c3f14fea99c56ce54593948a7028491642a4882c2a296b27ab30ad0a02c8028a5a932ad4292a2100a2c80287e14950306249e283fca8 0x5f1a5835265044e4b0286547c5099c4f8e56e630ea962dcda4048038d03045df0df57c144a0d3b2f7c12017f94fe5150112280a0e05062e80206a3bc90aa66ce5f811165c6ab162e86e1f9b8b3b237534b25d45cb7f24b55240a0f0a094257c55125c4b0089f30c4ece2810045ca15df13a2329a001cc4d9c8e919601feb7200 0x1422d6ab87f1f2c7eb2029e771149f3308fdaa574e4c55cf7cfb8285c062c6e2a5ea8fab7caab24682b1f257d15200006fd540234a061d762410e1280053d22fe060702400f917a9388f866a1d7f6256c9f1561d612f90881479eab730505e01185c4b2294e99a2ef3a5e3a5681d20cb4478490cf45d4e93a21f6194479a7801 0x5088181c01f23252711f0cd43afa3aed6a898b1fac7cb202b87e110121162e2bc629771149d564170561d3b0a8efa29d37211e29bf0a498007154734061ca7a01fe143647559c51317bcc05422a89a8462b2ff5082b38a5212a4bc671472424adfaa11e00134338a0c2ff467a1c08d0a40ac0f8be299c89c19aa1d51d7dc5587 0xfce950284e0a20a02d08cf9d4746eb18aaf6a0128461c1ae574e40514b0326fc0db293c8ea19e8ea18802342900105b67fa9d3f34c44d30aa0945829896afc2a4818b6a32a26a2b00c7850fa4023ea400a42549012f11251310e4c1528eadfaa11e00134480060063c67a47d4702342902b03e2f8a67227066a875475f71561c 0xe0197318bcb0306c7a32a2aac190e86b0070a21c8b598143391388f83afc2cb26a8660278a231d4f019b0d5e0880c01c3a96c0b3916335c6b3ce82a5abdeaf9ac2cb310bc030032e2817162100e422aaeac28b816cea815b0d4e20a0a9c042a057806236318d715702d43a0555832288d600e014c0b3391388f809a1d7d0ef08 0x2711f075f08841a0b8bf08214563ac64901d65011959000503b4757c289c410bc0303915c5f8410a2b606882248033e0eb0288ca9d5b480143e7d561f57cfd16513d4806eb745292ae1a9a3e8b2aa2a40126a6edd15619d570000097972129b1f8d620a540754c0203b4289c5e018140900065c20a5791b35c3180b555c43bea))
(n (l 0x2a31526aa7c45aa942b8cb152a3c0108fa89ebd201870bcc4198005462a4d538bee32cf8d4c0c1b1e28284454145bd814fa0d000d18a028ceafa81c8410a2f019b286f8d6a800258602242524fe801a334057d40e420851780cd94372818d6d03e801c0f0e3f0aa20b56f5a3590aec618c5e58aa8ca70306c78e8288052335 0x35f9424046d8aca0ac7ab87e29bf8b23280432397f55b289c852201a7388a75ac2814edb90b34a146e87d51e240a27af48a5ab8ea0114551d743950d5490a4ac8010533ea069c91007f9695000e22b90a9521f500a4843d4eb39745aa9b8f215f07428cc110d37e170148b2a32af9ab80a0914b905642590d5d393d45e620cc 0xe3400f2683d1d871d830aa8183d439d5c5fe8b4594b23f50291b299c89c47c80b119c0e34000aeef8c4a81418b28f905ca784195ba5115d3638c060f168b0554d22b58a5873ad660505419c89c47c80b119cebf83ada024803875ec75dc75cc75bcd2af88989528f905c8cdb4f0832d008d14055115d60009f670b2d1d78e95 0xdd354bd5cb514963b2600ee3f82c6cc854aab49177b277cec782e2eaa75295c58d5f457d55f658694ba72c0c9292826422ab4af81d42e0e624d153553f545239adf1466141e1486147e5a0044c99281ab256efcab9eb80a45d51a5c8bc190a3b01c7e8762cd009e48b3be52c39d40a5b4a2df33913816b660789442970645d6c 0x2ba6b12c40ab5b809f022826452a2c9e9657512126a8a62321ac72a17138405bc4baa392b8a38d10b005865542e232803d95c51c2c04c20c555552850440a3e4553b3e31fc8657f54ae1d9b1602976ffab28a81aa08b7a0221669ec4882bf4a96ac064b52b898aade8ecb90d571d443125788a03404137514a6149e42d523518 0x53310f622b4a49052b9ce5471e603585c0a9598b7ed102c32cb3428205631da70c5b74a780a68334f315c0e00a81f05bf15081b440b768524604a195522bc0841aa147932ad42b4aac289c0f8f120a99f0ed1904713f675d230271094bb20e618faf8abdab8ea018569aa32cad5a8100cde84495d754bd508f91963d510aa705 0x558ed5cb58195164f8b2ca89093d5c3f1cc8413231513b49050a510c6680d780814281322d60944ea54d0d43a88b28095305347c3e2de862d945659422116a09002e3a8060954ce2f32572094b7a275328a041534296d81202c601be839023e3536205880959650a55149b94040a14147c2444d5345347c12030a782b8ea0184 0x102655a856944e07c508153b02b4a072249c501921581c383cd4cb4299cad29240f8254c16cdb0184400a823e1095f7ce8161d557d51349843348a087faf82cc730d907a9058a633e4a18f851e792b92a01b12a297c8429daf0a171dab27aa06cc74bc06acc2806f4228aecaa62a847ac8b112809f242c7eae92b72b14a8264) (l 0xea07c12889a8c585825959859dd42e006b23284a226a4c25614a1411028f64c22019c5b12ba980143257318054e60493621e6a251ad52481f2974c20e944b2b2679a900ac200dd82a07c5715d2ced995f714de06f79181b7143e18f8a844d42c330a79a8a6b40eab14153c9828a0b1abf342785208b3541334013b0d5b44d454 0x6ed62ac43b76079202c207682f4999e28120860948568a0aa99e01bf054acc3e1388f83af8a73490aa9882e11635abc6e9c7ca7aaa3aee62b9ca0186c08c1e4805888eaa3cae27a46b1d2ca504edb9575939650538dcd38194cd582a423cc397164f5013c52e0959c82647a9c40ed3a287001822969f54c55205f50171a02708 0xca118d427540ea110905048b5fa3aee6280727aa08e112065805508f3b9ec6b8411dcb2d8b1d0ee385af3d96402c44755b273b866b14b603c2a84e14fdbb4a3839496820a1b87b29cca2867a6781702a5661f22558f945bfec005fd4502e0da853ba1253b7e7eb0cb2f36131585033eaf01511f548564000533048219c4a31ad 0xd0b821ea062ddba3bc650540d98e9781d4cd4eea9b5cbcb4104c90594d4538254021115f516f61f1564171a01ddf5ec0376458e96370eed8f6539829dc29fc068c29ecb7285c14463bae3ba6405f1ac2e0a7b5a485ae5a15435fc6e1eca7306add04298c110361eaa147a5eb2e2c7cae728467128c6098f83af8a73490b1f2b9 0x6fd5987c91149c47c3bde3bd6af0779cab026366b08a033e18b5854bdde6c03860af76802e1d4459412a9ba9a3e152b30f82dfa67c201f510c8e56893186e95c21cb4c214de543622bac03dd45419ce500c2c0474d0b8018b76e8b2a12c10a497794dad538b565f55a5d1d7013d9d514e0a59514122104c91534cbcb4944f234 0x66c680070c8b24dd4d1f980b6a0f9756316a8ec18f1a84ea825492509fc1f523959b56893186e95c21ca22bd1c717e4a50c6e3dd4541a405a6139cae8280616023149e50d5de54bd402b4bc5444d03691619e82e2840a95987c3e149c1eeae728944614030b011805d758b9452b9ce5471e603585c0a8091163c58aa94249aa0 0x94902f2550d209d3350aa01440e0adf2915f31ab8dff3244502d408594965352e877cc7971529e86411e0c04eeb4990679ba6072d41a986dd2a26093f97600bf8cf4071c2a2c2a1c5ef85c458d00ea262aa103e1384555602a6006c554ada1a8090cf41700e39a00a8b21e854391afe8b458a124d50f92229388f901623381bf 0xa1438915745a1d70253178477fc5f6dac2abb6bd61296a5151e5c1422be8130016cc4c9af39567bab02a38a9194ca7fa0b80065130a999495ffc4aa9b13ae54f6c974c03a107bc8e02c41f4c077ed342861336777a4d9b96e315e1df701332bc063d52d8e2b132328a8a601d202c41f4c08d606ac5de22bb16a8ebde4cc82c8c) (l 0xb280eb9a20a970d6a50555b6b1a406d940848eb5103a675d4665200521405bc3c06140e090073cd02b6ca04000594147248ea8a29c5a65e830a72aea2861b04d69713d4fac0e591d71815bf574c32454a0130dbb544c22d8a8a93606b80f75568d3a98ea980908051568100a02d0cbae459053f14f21909500c7b277cf75038f 0x555c165259255da5088648b94c36fd513188843341d11252a32bd32a4a82a68fe148544b4a6560c2a2f02810bab51d53f5f49092789533518d1330c327c281571e073e7ed300b599a5d88042a2074c250a45bc6a8b0222c24366a98ad5a056d9408000a8a2b4c1c97a1395751430dad8aed2c62ab4b89f734c798436c8c01cf4 0x65ca6b252b87fcc2085e32620c53094783d6a092084028a37b672184d0489515915b4bcaa598e6b8ac5cb956e989000863eeda8665c50c917a8a4c37015131c884fc50076782c763f217068553a7e40b76075d42a50d0ff152e090410bc1272154938a824234b093f21eea90aa84aeda9a3ed9b48add281094c02090396a2166 0x72add31480431f975432460a3130dc1544c8339fcfa48af02199b4aace3e22a7c077cd52765fc8f099c24cc78a3f2d002266cd4b552140d592b76ed4080a29d35c5402eba8a0b0b49828c5e9b2e2581db366f3a98b72a29acaca5cd454d8a6599b4abb9b480908c1b34f0ddaf9058149120a3bc98aef2b22a4987071d5715009 0x448d28c5e9bae25a0cb039c9131f910f0d95942a6c5321426713e7834cbb9b48090050925e4868ad3036f145423ca8189092d547710d97560d0350714230e0e42cceab928a402e1f8142494b21a79ab03108b22d401caa040b7b14028492084785d05a120a8fa061225453f9503565d64b578d5e457995e752cc735c961a58bd 0xad6e2a8cd7a3c5664d690559923a3c4e5c1272f65f40980e94164107801043517290c423db3a2548a73917e6066e4acccb35a986e1f985a65966519a83d0c823c26030155292688596d65a5971402002fc6838902199b4ca7faec42a561a094bf91e233e7e456b40f0fb0352540d592b70366423dbc502028a5c9402ec28a0a0 0xb92d6e7d2c012749585856421ba58b550e7d06d55700983290aab1e2f030989162b74a2e1500b85e01daab80c1165309cdde0ebe5e16638bea1ae01a0078c010d8f0516188fa5b482b25409d6421ba501049717a8740754d1f501f505644222f5730901c6f5c03400f18025f59266f0553b3d4821ce10824b8bd43a2cc008e2f 0xfa8078153b553d240329983a05d8a1249d2da29042807895df530c08f7bd54a4012c32003824f5345c0c0709a944a390646c1356280510d4a6f04ef855991e0baa4653794905e26443fd4c4c1aa759b48d1f13b692d0bc155e3c7662b37878dc18ecdb506a24e355717d407d4159398480e37c968f199ce055bd7d000aa0ffa7) (l 0xae1fcdeb3828c50347acc4a39c50015e18813a50ed0e80605134c480a05006da88030989192e6646a70171417000920018c18dcf4e27a85e0820709bd652508d5cf50c88661530d464dcabc03b42abc0c1045fb000ed3953b04b0c35184fa139e03de157e161c55d82c5af00f58021e00f398344b153586576840c055ba4d4f9 0x7cd53657814087b22e465158e1351d8fa0791daf1f80588a02bc0303a0f2198c14403920a8142fb6036d440f1f88d5372ccdfc2feb7d0421400b1382b640020dce018e14c3328119f92aa89e93855ad578382aaa2c28833dbf40ac3618950f240e8a30c065a46eb4054ca22e94857955f5592943360cd1f94d4245108a4383a0 0x632e88d8797d0aaeb07e2c50ad24bd5fc2d049fcd7f01d5430093f2154fe0001e5b2d6e49e6013d00d323c79164d5f499814051780210ff6297101bca482f13221fe795c794c2b2c62a4d538bf3e04220bc793dac050d8f258a9dfbc63d56b77056365ccd545e80a4abceaf42c96b30acc6b1e2e169395347f0747d230cca6b8 0x663a14008256509d42334855144618948206b2f002dc18886211ee8290871140251b8de4220c54b2eba9444046ed472106a21ba2ae2fa1aa772a1cbf303374d693570fc128927a52cdcae2853006a0f43208f069d68a999955e3a496425088e721d28a51bfd1481591aac6ea4221157387a2b2549096aad2abc1c1549097a9e 0x859b1ea32745023cf3a4e3e515d047e8d681989472f9a908f322c26bb2faa8e6a39cd4a18fb66a29c4eb35a88452754d2ab4a298675504df05692c6812af28500084a9530569a5049118c500b62ea423d340acf54cd7d365d507fd38df8027b92b0b0ac84388b1baa1c41963f524cf33a4742a4c3b24255f42e0f68b9298505b 0xfa3143b04b15a515b6331394a1a256948e1e6f01403e67e84623b17415a5a45310628b210b57c559f5519cd8f5193a2d271f28ae808f5694966bc33106888e078d7879adbc1f1516fdcb57e8c50ec12c569456d8cc407ccfd08c4762e82b4b48a620c51640846115fa31403e63b04b15a503b6729456b957d89ce85abe2acfab 0x5636a42ec83b0a4289519f62ef9e7f4bea2b7c67fbaaab5bf909695ec524d3a2865c068104cc817377cfd084241955957a94d1fcc9e7b09ef66cb8b42d40e7d800769d7b20ec5a4177e5e5689492891c079dc34000f8721044d92d2c256b76cdc953cbaaae2fac0091352a8c9d15c3f30e8611c309fd6d577418812c3ce6175d 0x27750a954a4012c32003825b571bc0c34aaf72c8aa1c27654455d65670062a865c06800454f9b382b4d155855655c957f0b40d0585a1450a432aca9daa7caf2ae25e45814718471360689b372553c6e457188001f72b0ae4aab8862fee0140e2e3d0e15d394a073c07ed07aa25546703ee7294f4180e9af94520bfdd7e80e7e0) (l 0x154a582a7a964f5b41131e847a8cefc06e5ec200f528e47595c5f75543802640530d780acf018f0388a40ac1397e04396f94035c0c0bfdcb8a07001de658e052954b59e57641d85204b248504986a305df023c02293a26a121d85036e287cb370fdf351cd834ba9e67859dd5f0591d42221029440a20202d0c1cb4a15abaea1c 0x3f82397d00a2c873555d50d51e8f3f4281e6aa58c51641d8259152a65a75a61664551949c82a7962ef8aea6d596d5f754395f45023d0308c5ac7659b9616407fc2b24d4f9fbf8a653ab41729c5480392a2b0cc3a9e8b666842ab6af52c9ea847d90571510fb82100a66629235392a1722889a25a1afe2b9c75080618ac82f042 0x7db7530c539b968d50086679514d30b4caa05937c1fc05c8f4f8aa2f07f520eaf32aa65caad034542a8100a0467c8ac904032c069c9119152453d8b282a11e48a000d3a9b1e7a6c7a5c0e2d60891c9556d4dacf4997251317bc08e44571bf0746823e9186043c651fb57d953e57a1722c9315e67394577ba3258718f015d61d9 0xae25e458aeb0ec9fc11cbe80500b9802f8f578764071fa02035e4d90760960bbe7aadd50f53b037354545004bd66556a165c510c2d5032643d7f0003b3b0752f9425080234b78e3240c72585ed57ad508f221456b88f4e72ba5a9a8721ea35855c57ad40059a859794d8f7595f15921642571bd145090ecaa8c9e15c3f036e28 0x61a0b98c1555093643c4a3945df6cd6f4e828100b00a6c544d8a0995ca1130c48226e16881604a539b546cc2b4dc2b9cb2980aa731bd1214d15f955454132b14034e2cdea05dc0cfc82b956e9a26d1a4161253a97c10852e965a57c2f84bb07648cf8944c97033d6e3d661af6ae2b9aaacedfc2d03410a28fa4ad2810b27eaf4 0x576c570a600f4122a5d01039e315f7382d867159c96a15149f2add304cb1544c5261be4f6180afa8a4ad2b62a296d81202c601be839239e09960a89bc4427afd0c16d5b10e8a810ee904c9dd389e181d1338a83d76565fd8466b82657aa261948cc3748a4a63f3d01df6c44214245816c341313841285242bdca9a38815ee0b5 0x5265c632b9602c41f120b5b8afb346a6c7aa68babdca0188647502ee067e605a556465015652be31585d674529805abbc049ec2a30083aa12d422da1a5400d10ee8164b900c512139c9ce388228eae030547b094531b36894cc84a51e0232562478e022fb9901ab3228c086c0585adda35363ca648aa1d0d1f54d1753e94030a 0x2caaa849b21e2522a2ef8586f540eb9b30202bfc0b7ca60104849b3f5c22ada10c1207ea15a6f55aa1240207b1c294c341bc56cc0ed98b5ccd1f4dc2d45ba4deaab868819a80d0c5ee9a82deae0702aa948522a2ef8e619f01230f372e12a1a5a82482703e2b43a578cb3e308411dd356cd180949a205815137acdab322d66a1) (l 0x8a382a2ba9be4a0193d5c3791659530ea05c7809966b091cd8485d1bc1606bf8aeafa93120787aa908b4c445c3548abb62b956411e06c1e760a9874faa6621c9caf1a826592c04625eaf5c6f555ad95de1b5c17acaaa0210526a1d2e5008455b40903f5a8cf6da9747b5d090f698b276c94262703d9e54d057b4b95b250b87b 0xcb4518c2c005532dd4b261ca6a5570d453a116438dd6a45a994683674d1d85c08fa948406967555d53e580d51330e42e12c2e81059782309475b40761e2544a998860996aa498cfc80b94c6daa558033fae14412ab488baa7974056965c5a8567450d94128265a2c44827b7ce5018189040f0583aca74059545e4b6a3ab8b10 0xe09976a89d24f2a420c817acf4b08a3de6559d5612ab48b5aabea09972a89ce4d27bbc2c5c75058995675584aad253cba02bca09970a89cc4c24da2110aff02de19a047d5c124571bc2c7c50d101f73b4ab52918baa3c485878f758f739da56cd361ee33cc3b05eede20bbe2ba9e964d551937a8b0b19fed4abe0a633b4434b0 0x3b95058009b95c300c631596100e305348a0f3a0402b092560acaea6fd2d12a2c0c233c7bdcd22b9c0000f08410c93976c584a7a23c1e76528a2e0114a5302a11e06153aa556b725d5e39ed4527aa16aa524b87e618aef55826d1a59e4a16049581960858255df532884a8243c94704b7ac1ab05ab7eb56a859f542bc4a51810 0x4342d04c61513251027d7b4a9c4010e20d41d504c011239faa25abec21b1f850bd6a6fd2d10b44a85c96222c93ac1e1fca4203a5a727ac9000890a9678e1045db16129801b079d94a28b806390317966c7a6621d100081f1585a689515465d87bed23a5c0d123d9366011700d003c60084579662c6d8e0c00d83ceca5145dad5 0x6a04cb085eb5318cc60912157e14035791d592280248478ebe116fd2d10a7126249ea7f2aba8f7fa4442e90ef5890ba3f96c24c4cd8ef26247106a0ea9460749ce3c1801d7c12242a822806256417a9508fa8c261b0d5b606c1e76528a2ea1d04982dbe42c1cb6ad780952f00b9296aab1a775880f2d20c4aac105918476217 0x59150237d52ae3a9b1ee2aab681235aa24aa42afa280611887290ccd4b218a602aca57c76b3f2cc4769733c509c0524fa14767102608bba09305bb4adf261156d5af012a5e017252d55634ef69161598d4361a3f61d4d620244855f8500dda51cb08ab6a62b18d59580dec5423c1e4faaed2e2898999d84f652701493ea9c471 0x27c3d0567c2c6dad0ba9d449195c76496bae4e53e0eccd6d58490b1f350ab96b5bcf4b3dacf8a81c4731caab32a926a99f032d5e293abebd4044128aa1495a006b7882bdd9b1381c41a8131c75473ea30386b401ba788422cd83409b43502675c04b66eea9445248aa162eb418c1e2108b3606430d026d0d4099d7022d9bbaa) (l 0x49c0b8b80591b64244ad6aabee2efb80a82aefc00f1c372b35a868a093007a06c030f013f174040e02f6dcd58af4a81fe618afb4f8a0478265e2a27514080653602864e33f29bcbf8eb13037ebe93302b2a28fabc8eac9140121d7c02081c05ec07fd4eb49a067f0747c4cdea87af63ca8036024baca5e11508a3b4d70de42a8 0x1affca021cc0b92aa3e2e6756ad564d7660691abb4aee2bd2b7b04e798091ae48809ff23ad49c0b8b80591b640bbf8e192d46244a4327382943a8d82ce6b54483afb95d86a600f44783cecb5145dc3f78ea95aa941652980f303e60ed2a46b301dc505960b40f2150241225bd83afe483ad246ab802c53f8030c845dec9df3ad 0xacaa11ca202dbabeeaba165e3e46d80fc02c437123501ae3994502e33cd90761483c48d945df7e54030d98a29a23cbf205958fe6483e3e52d55c43eafeb520a5224525495d57ad66158096595423de959ad475f9495fb58092aa155607d61a9cf8d92354154034a9531f639455d0b271ee8843b6a8f2c9eb01bd6a84783c2d89 0x12d4ab51bb6a0024f51b11d004f804d8860ebe79b80ac1b2d6595145e6353e4e88d038e555f5ea1a050ce565235666e626654d04270e31b816276d52357e54034a91d0904a5ab945883eaa6828dd8a085f8e8a52b08abc1db5213d4823cb1c3054aeabd6b312d12b012cb2a84783c2d81528833c0407319348d5f80dcbd81f3f 0x2b5685245c2a3a68394815b057ad4f999b7f520afa8a5f29aaae2717c4d3a6d55495e051f52bca034b7ab94b914a9416ab1aa8ca0997ca91a055f8596d423552b2cb2a28041261a2761a814733e5e157e161c10782c42aec7cac2ccc91aec03d54704b82c1cb062994aa5788436bb80af1a9475729208914cb2ca1a09542a0a8 0x703e618c054286b7a0504a41e253eb372bfca11890177d937e0372f60109a0e5ad040b0a328e6299c7cec1620859cc46fb504903d42703e209e09ecf9b9846307e02506e5e8570381554637a907894facbab372bfca11890177d265717e545cab74dec5a0968c56f1432cbacaaa0930d2557e140300844132fd513b4a66e74a1 0x56ab32b2ba98619023e85510bdca2904cc1554a27798a806ecc21483c474b5cd5aac4a28ca354574a3a8587314539016ac56616565089860904cc05508840371a0d4322a14657857342849e0072419606bb2602bea04268396b4102c28ca39d40b03868077c1620859cc46fb504903d42703e209e05ac7cfc1aa81c984284785 0xe8abaa864a30b0be270583545d79055b424eb572c1cb062bd0b59ab9085738ea2e8a071c080c1e6c89a6ad09478d4354892161e1b87d0c1ca610a11be50c7c2e630d90761e228ca3967a59c1600508c54508a9428045df6ad1fc9e45b10ba290ca084ca4270580142315d508a94280504f52142c39aa298252757e940308c82b) (l 0x6a34204bccff0810caa2301e388e5ea3c85f03a36ea32a88c71d5520ebef9981b1b7669200db55661de05401459fb0e575a81fcb84c71fe43aab98b3b0f0aa878077a61c8b84c71fe17c5e55b05dcc4d570dc72242a366e2ffacd4fa5aa350cb6b02e6ba394122cdd0c2410010cbe6ab64f602841e03824a14fa384a3caaecaa 0x9a10800af216965abe5f58ccfb5810d8fb38fb1854d8b471f5f290a116b4508a6ca7d6c70000312a9b2f8800de543d895b88c4ad908be2d6a34204bccff0810caa2301e173e9aab88f2e2d38c3d25eac71fe3b0bfb2469cc0d9f570b4309fe7d4c36ec10b8d247eabacb0ea80071d562358adbab12b6428754fa78bd4790be2d 0x2a9c7dec8200358283c7bd087b39c7f16142dea117ce2aaf3930638faa9f7752eab5b98c20d0a250148388b509bee70423d2e46bf22c52a448d6b2d0a5443ee62195aa86410f8e0126a9e2e1e9315638ff17a56c570ac4e5a40087d12a8f2b50a800b4c937c95c3f1e57235f91629520ebe19ec02b0288941a0d9b3ede0cb6a 0x86919645a7b105daa6297de6b00502c284956055b965555a96e20e011184dffa9a41cc4206954fc3a1942c24ad0b1f538638b5bc1a85243075f31885128107462d78a28bd16b46a926518310383187e0c26f925fe02270058e448a0325cc822cfd872bad40fe5c2889468467fb1ca0e011184dffa9a41cc08c000b32d33efe07 0x14126facfc7ad31f849bfabd1b87f4cad34b4dad1eb472d20b5fa8862d8c2d2a40c4ab10ab0ac45378bf70fc59f3f835c025861c093a7160e5308b5f0b5b183bc4d79cd28000634e2100b570b5309bf89af3989251fc57584160abe8c45746902e0a002d3f98fdab87e4c0594ffa1c824c62145a894043b883a3568c5a396ee0 0xf4829c5c3fa3d6915717dc4468b77277554c803f6a098a659d2808adb321a42ddc79bb0aa1a6cac4b123f2e380caa89ee0031442dcdb33ce0c6a3a9a4d1f16dec490b6b022b43484430ab2e2ecc16500bb5dd4f8178e69579cbe5be8fc985b3af008972fc8860ebede28b2b762907c489563056455955d98b122114e010de003 0x4f0ad20e6196589945c0e4598003f627eb8b2115022f424ec429f03f46c19a562cdc7c10422be29d98b122156e20e6ad5751422fb4e795347d6b77f969b503bc82b9abe4f58dcac0aa22ec0000c119ee6315421fd8fc205b69fac4ca556cfcf8fcd92e51166845c05ba0677fd5c4f28821be8e9a5a71441dc0aaa45a9957e0a2 0xb73caa29170e8a94fd99c3473c5b3a9a5a6d69c5b0166a57093d29c45170c9260b03cb8fd78ad7068182b8966c2c2806f56f768a4110b2cf4a39014420b2caadcb9129d7844088c26ffd4d20e60f81fab2d6e82052b31d40b48fd3932e5e50bf6ea2ed8110128d8b21150b8327ea61ab89fb05bf9ed516f66216c14277e2ab17))
(n (l 0xd69e500c2aa4fa9e885a785cb8fdd8473b104cc2b14a616c66d851b1317bcbc1ae2e0583956459d145a504f3cd600a05851c172596556e59294a7508a10a4168f5a4566b57fd4433880de19ed8a5bc041ac8a53adda85c9bf60b8f310a2e2d8aac5d6907305f05b7a060885d92aef2eaa5698e2c68f82f0a5f3b7aab5b80431f 0x8d383c00e1a98ae1b50a1b86a05d56ae516360000f17a56ed7d61667b5347c9831c5adc864067f2c7f1c7f0d8e32c5aca630662144a041d38b4f2d22b49aafc1ef686b8f3b3bdc517a494132d144032ea8405340d00b184aea840620c404af2baa5655736bca89beeaaa50c350cc3c926b229fbf1cea5d26294161eaa4183429 0xbcf01441ea2927a6c601b304752ac75109c0d91a2dc1fdf0b9f1fdb6349e75011320a5562f218e1b58ca1691fd71fd31fdec62dc03d55c45a68b0ab64e0115803c6ed59153056505e56185347e384f0ab5b987b303f9e5b0a0a0585372c24b2daae0b00ac06b48ad26abf108f8456a058d07f3c2e6d083184d5aabaa343ac910 0x15d85548e32b30ec70a4dc388ff3886004b9ac75f70b9b16935a5569f54884be01eed3a514b65e8e9e5a8167b554f8d56105cf81e564b598d279d55dda00ba1467284cb080f31b41524790609e756417284f4a68f808b530bd266090433a54e3f71236aa94522b58f402a47f8d332ae5008b999eab5b82030f6607b88ae1aa70 0x7005c336b36aa670615a818db7aa0f1d83b0b3f266d5c89bd587117a8f2372f6ea543c42cac17c5f14b246388804668b958c5989459d9bd5f102e8c36ed40551d4d24ff342069b92822a5891a1e75078ec2a8ea5fad08089d7130e2f8ac70be4fc99b57226f561c45ea3c8dcbdba950f5250859585cd1a72c918ffb22f51e472 0xabd4a7c71747512d46b522a6451714dc3f75d6e85551302cd0b292838174e8ed5407614983c092b51d004f804d8860ebe3312810628b82371fee7fac643c46b96af6c9357d7a80cc53562d5caceaa1048c535f8037884132e94734c2d2eb4cad90ab10cb6626c4547c2347887a97044deaa9d411ba88c170cea0088132c48204 0xea86d0eaa7c1eb54ad4113a0c5601422117bdaab5b840762a86c4ff29e4845b0a9631a705d4c58b554a5021468759221f55b00d128e88d342231d45e3b20b3328041e3b8a622c00e88d358ea2f1d9050cb6366c5bd96257119e5c1138284bef91775231fe2401ec4ac6a586d086a900002432b5b9ec073748ac0743a9dc16965 0x32110d12adca066249925252e65b556e15145c11b8ff788d0324d5f5ea16850799319651880b08309950ad95b3aa6328baf1dea7571b2aecb1e2d85e3885cf4cc4370561c4cb2c3ca0f0000c420cff9917731945d79c150b36170e00f65da05855677a9faa0d2438d957658f16ee585e3885cf5ade175a9971e1fef504a2eaca) (l 0x27b48101463c85ad856392bf81635ccba9d5ef7875016a521ca585957a5ec8381594bcaa01127ffc1d24439810d201ffb0d018d44072b199a690072a032d70ad42c348be86487810a0b9f542d52ab5bbdca17ecb39c54c625077041d32b64a8a2e19b87ea9c08a037be5806985a69572ebadd0aaa235598165253fee75d65047 0xca43d8510b18cd59151776400e3bd6289fe1e58e00ca0e55cd485fd98b2045e849f0f4b1471c9388bb4e07509012f80077559f58bd6901c021bee2204d1f7bd3e4ad96075a91608504c8c736b00b62edd052cfcb542a11f4cad92ab5bc08ae1f816a0d17a5ec960a28fc5a8000860e0f0187f80bb3200304631a8acc794bea0a 0x8c6a80cc80bc129c6910159ee5047613fd40288c590b83290a61afd932a77552f42efcf9223aa148c716fe7b9503645608582967e504d08faf905ae2eb4820273984802eec7627915011900fbd027aa27240362b95c49c8000030011dd5402e0e54d22013252b4a09c9c957c9eb5550d118f46aa00f2e6e1a00b19fe516fba18 0x30f5a8002dc14b062d54a847b1c30b2ccc60cc428b51283b820c5175f8395add23a6d6a250897aa096483897971a3045c9aed42e3dfb1915171699562eb483988610b6b434a33563d71442eacff101fa19479709872a707c1c576385f1c65097f1442dcdb33ce0c6a8aabde0000c022f0bb32d6e80ece2373a01503406efe011 0x5dc2a31ceea146e033c805b8316815423c23d9f057c55d352ce735b7d4c60cc4a0ee08368ecb57cba6969c504c5174cc43798661b23701e0e6ac30ab18e0add40318cd850354582f8b542b64a8008fc8c2b23246f545823c9a248dace60112e51e0dc01c324b3d64e110add56373148c7735402cb2a39542018c623002236a0e 0x613b53c16131b41524790609f0566572815af0f2955db0471c6b5da07128043d2b40780cc4f688c7408605766b385eb53050090df57315415861403a294581b5af8b0d2d50b54a8f0ab27c85895180477899ac90840472b3d4f049c0486348b101e074471c921d075508bc12398aa0a80403b70e505e1812181740e01fb8f031 0x160e5a096ac5423e915178e33fe7e4cdab9138cb0e22f51e46e5edd4a87a92842cac508a5f185550807baf831a38f5cad74a463aa766aad6f542d3aaf974e2d3cad9145c1229925c3f04cbf50c8850035ca1b7cafeea9568f48b09d0acb0082c8c21736890812c811d6816d5330437a04173d3f5b425c1c4099f208e4daacb13 0x8c6f82c688dd4005b8176e83160e5423d964ad748ad2aa2f1c67fbe0acaaca8a3438cb0c28316dc0c68e3d3ca4d45eda91ee900c3c2b041a3517968c540218404817c06a17a64616524ac220e8ab9eae72b30e5221e0816cc105e79cf540ae99d2858bcb1c040a61b13fc67d788204f63ea4e71c41fc0370d2f4a118be436b83) (l 0x2f1d9559ad4536e20c5839508f50160f54c96be345a38f49a8bdb523dd23c2a818c020ccb78eea641a351a161868d81522213fcd2110821872534cfae3e8f0483fc3087a469a4bd0bbf3e4455e2383160e5ab1508f50160f5af95d2a38e463a6621b94049617ae048e17a66b8a2a9496aab906011675500233aab0095a60a3ab 0x9927671258111bba04967c14127ac2207730080d4031ae54731aa3e81cc81bc81acaffea896af04918aeea820f85ef994427bb57e2f6cea38441cb094d84b8389240c8436b8634ea819cd2bbf4a9604432ea6c57a95f05349fb0f8296b18af88588a87f883e129a7b171f478241fe6300c04468910fd2d8069d474469a1118ea 0xcb2ce765318b51283b820da3a7957e0661229d5a7d5d65a3d4605831523709c6afa8397c68894b7a8c81b541603434d753349412086d80404ddab049982f9c3b05f19df4820cd800229a6e14eaad9063d03f822e6d5a6541a0f01c0b575ca8c66d281eb47ad58ae72b9eab5ba86b0d28074629b5afcb0e2caeb552d56a3b103d 0x70ef0020d69920a8bd81a1f5905edab400801887fee5be4adc1920a8bd8004229ffa239e821cfa2c5def12984a635070f7ab496103e8bb188a3c06124eb1590741d3db8324599bdafe868bde6a635070c3219d3488f05e693ac5643a7a989b23f6ab67b03d92e7852915345e2ef61944642cae94f338c8c77cd433f302fdfb44 0xae1ebc183e8a61570902e8170ef0022c886b4c9012b87af5982a2343f72df259cd3245982a2008824d41914e094cdc1662b6ee02b24b496b40a8ab2208f0040100314343fffa27ab31a838b88dbac2086526ea2fac7813d54eb1590e9ea80041261d2d55347d3e598d504581c0085409f28081590e9e1d15e564a61f11501201 0x7058a54aad1c70ab77d6c255f8ef2918ec1870ad1472037d3ab4babc2a3428470a2d4ab53a8a64190fd0f9938070d45b42fbc92a4136511e5436ea92a10549ca32077ceaa5013440c3e345a2058bea9f81f80d3eb4410bc52f054aac547e1441003a0063dc0302f14326b94d04b820f7ce5817d65836507fa681817859132404 0xd8adc109517e6051b4063f60bc53a9b2318715dd655c1732d0219816159a8b9ffd21628ce82cc82bd6b3194fe242541420ab0a3b3a1b1bb487e5f4108053d34af20e5362a12a829c810675ada41466d3c101b32def7fe804cc51058566b516a33c5df4cacfc8715a459b08f2fd02d8d88a9b0d2aa09f404e6127515c0f050782 0x37d6d6599d66c5050a5a920e90201022bc030c634c62052d5705ccb7bdd3f4517616a5084da0bb325c485fd4747f428871afc0cb16159adacb4cac38b177a8cf3f06304b64793f6ad22cd8fd0292400a14553c00327058a54aaed8238e82dd65a0a052217c67a16b05fbb194411e5484accc051920e86c6ed21f97d04201418c) (l 0x31c301c4112c55caf41c25cb00e6c393bf6a412c874835fd1ac900c0312de01006028100743631f97d0420c66c505164090004e9020056384d413ec5fd90619c60186302ffd88368698fb05e1c5f05026a417e09f7af05fd80c31818853ea52893b2e0b996141022058b9f1217f54fd1458e8b0bfe8510e316159ad32b0e2c44 0xa1b4c2e3cecb302a0d769878d6f4ab51da9d65048e0a0f712952934742310698a44833cc12da0bcf4ce825f9a85f8d660a89654040d850d0f8583f2b0595958ad64a28bd3ca2fdd4caa0cb19ff0e293cb873f6350bf10c34612047681fc68467fb58a790135525ebe562b22adb038bb0d51c71083477d6c25b595de5231f2048 0x2f041278c0b3e7e2e2cb52f054a598e2ffc47cd5f557e56b07c45404810ef5955600080214343fcb31b5e99587160620df2aeed82a5880d4f228aa221975f1011da07f9d55f357d55f9554049808b4d3b5af88211c77a96a65b59451714d20db12561d8b69b8498a608edaad1288ee30387a163a8b3f28fc9057f4435b84597c 0x816b458b8306d3f2824b06e73f2ac9a127683ac305cc9a41ce7c540c1b1f1b044590a0b506db0d775ca43bc127817da587e553f5c400c34c178717c12f896f0ca94a76a78ba15412382826ca94a949a3ad9920e30c137f8181e08fcb2d8b6a2e26abb7a139cca4d41654097c1412c338812784402fbddd03004be0a09619c422 0xcc13ec9005a90ef1abc892bc030f1b189f960543f241508b2f94133859704b90c6ac03912d781e12343f04064086038b5581a058098d656d5a9a8ae128fc0eb108017ed46af225640020dce8d62007e12055121de0981546588425dcfc08bc234cac38abe280cf1129a450584808306883bc03245592d6c3b6159aa38ec18709 0xe118054d1026f38400f72b21e44998bb717d4e49e252d0169936e0931585856a726192789694847826b43de0e30a0e8e0a2008bf3420c61382b0ca835126e2fa1c60d77a320a6316a25001bd8b5b6d0e2b592d66b5a2d8aa28b88c3588b542afc288e4b462826620e107f84df3694a4028d7af1c020fb3fc84d42da95083dc83 0x655657cc2117306a0cec07dbc20b853956093c4c988c595440a1ef6a95ae58dd291fe61fb50fab68844c309cb2a3802e0d243ca437bc696b4843d6d1ae54216420e90569256b964150486335d1c7b4d0efd1119fe1efc69161547034204bd90574155e7420681809cd0413a56016350330e0c230e9ef221650c1f2c2b202a11f 0xa2d44a041b47542d54b5ead7eabf123145ea95a356aa498a29ce67b4ebadf077d4fc48020057234f9faeaa7418633ebff1862eab41a499ddb54f11d0a0d24cf91a865d4e4eba8549fd5177e32a2651ade7e45ab8d2424e315212334ca847c846c18ed5144998bb717e2a569d5a358852944980d0146b860964559c157f55f16b) (l 0xb43de5c6c1c21335b4128613546c2e17004ac2c2b1d3f3c4000120e1097855991e6d4178f5adec91a741bc1c0ba7212b29891bfa7149aba2a32ecc7f260af38b285ffa106309c25865284ab1a261882ae21de0201c2d284df183e423c9804933d6b7b2469d06f62b70949ac1a89310e835717ce859227f950e185a65ceca6310 0x8b8041326a866aa514e2ff30e58e90850c507ab4986340bc52ff8ff289ee84fce0a3f12eca7418624dfd623621de272a860127e45cb15aa3c01a6178f5a860a7c650a4d5d15579eae213b2640c118df8d20036ff298ab2834ea55618ed51449d06ae2ff3c7d924c05110a529ae227560d64659c558055f56b758d85c2a137026 0x843fcf8528ae92abcf472a1dec3a81d6c0368ab1a8182231d45e3aec95779dd5fd518568d95c2649214b40c01de018687bc139a6440a6c36dac68986202fdeae21de22a34d3c88594b1ac84ab4f8273026f029b428e1783ca01087fb15b844e958058d40cc38308c3a7d28a31927422d1cae2f82775b69ee5ad56a95aad6822 0xe5cab70e002da47295b542ae64543e97c50e3c7290a9860ba1f57929294ca8eaf8bbc5946970eac86b1028d1b33fcd1f0db71028001e528687fe86ac3c180fed24a4782224259dd4c4d8b28615ab84c9292523c018687bd635470847d802b05f786dba555ec5429ec192129a684400bb3550b293226588a8d34b1ad804705f78 0xbaadac8b5584016342a0d24320e28591d65b56056b75ff0860cde3a17f240e962075170b2a881172a001b8790d64948f10bd9d252376affabce22013da4255d92aef3babeeafcabfaa636c50da0be85ddfe23608842e66f1d0b7a77542d642ceff0247d15fba8f30b16e1f5ff2da09efb81745aa9d42163215f7b042b688109f 0x9331ca2d1044f4b1b28c6af3826a1c00c024b582b8df352b87e61c5fea32bd5af9442898a6e22d1a159e543369060cd2a703683e2c3112431e721580084fa1912030862c502c0d3741b1c53db36a2e25991b41f01c2bb504d67f44288384cf28b4b493b2955a275d2806a2672fa5a4826662a3ce48c4280cf2187350b21a972a 0xf31b6867cc023608417101fb2bc03009fcce2acca2ef3683e0962a8b90012e502d702d792a0b51205a01d6866c510d23a10ff1f0865c9c2ae063b2816b816b0b5120259eca288691d087f93e8821780395c5fac16a151c961e543bea35b0e3550c870a19563d831e16a8009a151f12902005021c02d601000546b61c6aad12a1 0x1eac2a350080083843e009f70826782812afe1664b419f56895a1516985a3411f4a78561d5845c8b88921af4dc9fc396b7d04214034c22501f808431f686ac869d11a87943df258c4a8245a2067650a7c8238be000140f8a42c967de83ef6254224b18951f12701680c102868c6d07c104027c0e5717e235417582849b3f7c75) (l 0x429190bf50a2a3212a8712a918fc16236c65d98fe1aef804c720857081d24d5a756915a414be2c9bb8d712af382621b45aa66570fac90a2d2c0d450a5e5fc43fa0953c4601582598f902900084514343fd5846aa86ccc72c28a125691a258791a7352abcf15a84c4e087257806013f99c55991b4577c021e8a2d73ba94085a05 0x4a21ad16b65019486a11185e750871d39889402a12d18808f614462569fe8c6179d4444a0150968c4047b0a2312b4fa52a92506103286bbb891d89ec005d408db575e0249c648870d397718901bd96486fc2d1d19da6b48a8bbefbaba50dda7324abe2af82da0b5f2918eb2ec9cf2f03916621b73fca49de8064097dd58745c2 0x90cf6afbb14b782c2e1a4874c087dfc290496b2b2b76a873c0a0cc52ac4b78232360acc283e9ef54396800fd6086db31624552b87e70360067b57dc86f177d33fc29021066169339428037c4cae22bf5b057be47fbdd6b91afcccb8df13294ea0fa6614f75512235b0adaa19b4e2b5347d604f9abe4b692dcab602804135aad2 0x7d1080f22a65e7cc8915c3f42039a4bd3e5a08f0805ab85a984dfc4d79cc4928feaa2e06a313ad36ab51ff46320b5423d12272a08ab959674729358c3321477041a1d7039e037c42a1114d6ab5bad6cafd280742701bb5184e93545c27aaa24acacc2a0de0e169426f8ba9985428b533203794eb11a8eeb294b951eb11abdeb2 0x3e6b09a88c814384ef04562b1434b660886b145bb8f37a11609518860066187e5cd400cd92c6ae565ca0716cc92839a12766bfd20b0037e4b1382871bce9621353c8aa28881876f89262d08b01ac0ab04acbc8915604e1fadca876c001121b1ea9227504d26a8479a42a8a205af861b8c1de26bce08c8d65b307340e235feea5 0x5f169418bac199513dd08330aaaa82821bc8f584281807b60506c78e4bb9402c6eb4e2d6eabf2aa5c41362bef2f00b97316a40ad07580281c8842ee332b402c6eacc2beaa463a11e2c2955d480df2199cb1128a7622c7ab4a28884b1782093c60585625843c6110b36d0ef8fffc99406b04ab884d12d0d7f2a10c4712de521ec 0xa41007b1e318a505978072362b1bacb6a41a11f3209ed83407103013952cae40aa0c372b6bf81815408472213c140acc794faa14fc488750e065d5f74520803d8510fa2e0ea1c1c42689687ebd9058fdc050662d5614a51b1543d6c413884d12d0d7ff7983ab16a096d2f03844aae1f825b3da81419fe60eaa510f3828dae287 0x44c912e2b29a9a3f251e05a7d56975c54075800224363d520381752d284df087e0702b4c10ec912e2578156973a1648800664726310a2d420e9f501bd5a589d56043dad3ca2114d2cb5c2d74a847845fd50cafc145c53ae540ffa5d483b9fb8c62ab895e40026a545a290a05599530ec43a985607f316890f78160dc65d46258) (l 0x55696275589579428004254051e8355db5568c92ed5ac8fa10fb983041f315d558969821c1d7e0e5f6859d22a63062b96a3b820df65aa9406fb69b8169500660f4e92943e86adc7ea1c78a1462990f99338b7cef41aef245062e9a848196778a5651503d0c4f08805166bd687518865cd3a8599462793d4ff034d8b4b71427ba 0x952200cb000363db45c2d5715156a518d5050f028f6b412c76b4fadd2b1fad2ca8478b001bc1339ad8cb63aaaca9615a511113a827b440a1efa195101896f58950ffa0658314500084a9002e428629a0d543f68314b255ca3b10503510888039a523902ccb4d8203a1583f88b12d6004ee7d96b35aa9475f070ac204d6137d56 0x30e0b12d66ac9619774aa94e882c4bfbc6376e915b81556518be4214500087052bca842e368106469f3f3451d0618937915828ff9552375a0569b5100930fa0ce95d53f93fae4a814019f41c1aa316c2007e12055121dea960c382c4abf2b35529e0a583944f708bdc141c0e8306881c5504024c050510149a5a25435fdf65aa 0x381eab12d02a0a00cf1411aae104b1123232395f05595085041d3185534510aed929d06184569314a55404f66c1637564d58d5a6d52c0207a0d92880108a5126324a884cb23c48e990b1925498201e81f6842324a883ce27f4c0407f06e76c954a2cfb999316316c2007e12055121de42bf4c2d0008c4c78293485853ea960c4 0x8ac18861c0335896e957d96b35aa954a7489ef2059321b3563541a48641bc0a3dacaeb35acbab1dac7eb4b2caea0d08c7423e3558900808e57c156542141074c61548573451d0618d82aaca317c8428a0010e0a5795085c6d020c8d3e7e68a3a0c3126fff907289ee456932aa46eac9ad36a930401440405a1830e0b12d66aa5 0xa7f17d05a144052690b0a7cb42c4a2c0a303d5625050067d54a3dad04a8478ac84534aa6d07c0b41598f29fd429f6654a410000b8dea53a8cb194c334a271aadac9681a2a15408050233e0b36ac1a5549716565a6d62e3bc85b4e10fd56295d50db6fb93aeac1266003f2a2d12a0d2915f287128459683a14a2324a718fc549c 0xfeba819e5850faaa8646390c80e2a5a85508f841611572b2ce9353183310a3b820c06fe4a94f499e6bb58a14133754125103d1a49ca08816866c1c119a885443e7502e8c4e2acca6925b55fe069b16968413de4a2c48d1e22a058a54dc50080ca97524d72b5daaa4ae9782c2aa21b22173f85992d0439350a2d0d0540ab1ab46 0x10b072cb6803e216e596d05a7000bcb4486c7abaa5b01e2a40193feb31dcc8600151bcd9222b2227245c6497d3eaba819e5850faaa867abdb0b632ac088c78a96ba5af16985423e0f55d92b28cddd564977ac9c040c9ac4b122648095c3d7c9c2a8afba2232c2affac0403c70fc2838164e1786728742d08aba3dd2baa5b01e3) (l 0xa6162c501bf005a856ba5af1792847da0b38ad3cb290d44693264189cb128c1322330c0f047f001b0225d1852976f4273abee6a2948ee28086b78f5b946585421e9290b3046605162a92da9686bfac2b8fa93d6e35728cb0a843d003994554962f7d5825a25483944f77fd4037e14d240a1c6f3a22f360f0c2a5811030ed44ac 0x8286affa9b284df7ccdc40429415b2c0308e037e140f4fd2c001100a2d282b62b44aadca4a038873401a8d5d58a95c5f83962c513dd12395e12affa8c634285b57504477c2a72aa1c54b4bac58a463a82b7228ccb3c5c5621cc891a146c7a23b041ecb2c4681e74880fc11082926efad1ab49adfea49186618ae198b5083446e 0x71402ec5b0b9f715c25dc70a8d45821008bc004890d77002040911f9f75449320d8f90d69a501bee05340d4e4015c06315b857bd7502b7e841f7550c1a00cf21ad34a46382896d66f5a1959e58f96ca5423eac58a94c2a53ceea0904cdf50cd7abd9891d218a5a69701b65e290b4a115e889ef872c4472801bdd1543ea357955 0x92a050067abeeaba7dd0b2f0f4408816203e2c40548b6010de5525a1afe46acfca2c2ca503fe93548c06f58d63a500c363f4ac5a974bc602c07930a9629b7514c1a10651b5ca0021682cacc62ac2ae061eae53e45460157d638546a2c1085dc03fee03e29714730b62b7f4d07d40026b95480b40b5402a519056dd7a641ca861 0x98ac43b0ac015e4cc04e1c68278b4bd83e1f809c052e0cc6169c29f51816ad94aafb998100cf0101cc3ed3d0999caa25bc4e485e64675401183ef44966f9fa622470e4f6c2a4c1010b010173f08adb0b4aa82078f2540678807e900c22887fafc08bd935917205db2765460da2209c25558b567569550c544884951ac2c40a5d 0x9574d80760c63150912ba43728292c77040470f8b101522d80437954968e01b05ec01cef99082a4e4ee21e861b9eb49a855e37320429fc4aa826302c7655c25b2b3ad44e548904f84951ac5f78073a4e48d746abb8ab34d8014b9db50a7c6ad12985335dea328d5f71690c3d55d10e626cab22dec1f0fc06e33aa893c8e28893 0x3f0fac670ba8d4a84058555248d9c5f080ded315c56115a3567d586518ce84bec153554005b454ca500bf8aaa30d5046e3fde2357d7a896968558f17ed5219ccee1461b04043f558a9980d2d852283c295508b675422f0fd518609dc28d506845112fad85188e25bce6360f553b6b4aa845b3aa14f9dc3a15935915c0225b3fc 0x5d8db8386a2107e59aa121aa551bc58598a00ad14a1428a6be9fb8ae203f66bd4163cc8637936402fa9044e61a54ac53128c3f128825513005e6253d56095c9d121e5b6fe00c6f185b44de70bc635913595a71c958aa2672086a16385347d52448a51ac2a2afee35eb7d64a0680a48a718d61c958a86844c6410de2b50b1c29a))
(n (l 0xe10569012002504a618f605bf3c0dfb59d34887829a898b0e2c48bb97632a475b2c90a4980aa00a8689e5650814d98554b12c2bfa168dcc018ee81fe6c466013c0b1d8ab1da867f9000505368a0b0ab66a9128c7740fe89edf9082588b557f93955f34dc118138862586a811fa025322770029b2364858117b8c62831ccdf1e2 0x3e1b850f06e18854e9264d6a2100dc52611631711b4053e4516a108a1d161801b810a283031fb1bf81097d1b854451c6b42b216d35413c9638c1a09b0526116318e67cd37c44fe8a95e85461b1b92a4e04222280978e3b216d35413c32d131616928486c1401784d580a2ca85cb482ca6a3980ea18fd92a3908d2300d432437e 0xad3501d504f718c60960d04d80958eb85929493899068053662141519d54756b4ad55fd863d7682042f119c458d006b6d5a846255f9000fa1054d913285aae2fa780908a4d0e2dac60b451e6e95c2d8725292619460342105879463f8e84d88784e042075df4fd0b3a025e38d685642de2a3e50cd04f44c32c585a4a03a802e 0xf1370879419f58eb8592941249a29f229b3aa8ead695452e27d6d0fb0c7a9783b0341ab508c20b79c3cb29c4ca16ab8be1962c2d2501d4037208b1053e0d16714ac24422b60a8b8ab85168c00da2a53c04804fe84541319ba570b61c94a49865180d0841462590b78a8f943300de1e5d8dfc4d885143c1097d3f42ce911471ad 0x3a8581b2a91da8ab18c6d10564229b351f06d05303dc805d2a02a80dfe1761aad5a08a521ec5bcae14836d2aa66f29a6a14ac64ae37812a498394fd5e4b132e5abc641be0360a962dce1252080966f2868053e52b6002120f4040555b214bd7b3801020b10b54075717ec1558eb85548b883843e0da38c6304b06826ca2d6780 0x8d60209e1203056c96815a21431f50c136a2de2acb5015406fb056b857fd48951588afc8aecf9f82cafd22b759a805f84961053b145aa51fe0032640919892a340942d5b1588accf9fd2e9157832591559fa7e03b0b4ec6826c5eb00dc495171733250283803f142c55865c40a2eaa2a70684080a9cc8a830c2922a3594ae2fc 0xac829f690b0042b18a66c084fd088a38e4050cd04f3713ca6217f2362ad12080c22540a9d1320d13710206889902a344a8182d6bf619157bdd3a314a123686882f0d6a99af652b8be3e1ba520b0c501fe356811fa2c886498155b5e3141614929afe5006479be7c09cb51083f16028df6728c8f37c1916190e0b7dcb510888a3 0x2914e718fc00d65c4a8ae40c30a4aef9beb65294659602ab8bf6a29b1e3f35e396a4166627655d752a1b8498a511d8252eb742a750b1880fc18a308b1462396b6528b8f40acaaafaaca2b612d3eb6969e05b50906c7ca6182cceb3dacdaa51863ee9259114045869c9131e325caca0d460d10f298fb8782116741237351bf3c7) (l 0x95a43ba8fe5ff5568a0f4532701142bb29da0b6a5400aaa27a7c4f1672ca5a055477b814a3229dc63181f9b9fc09d50258b8e33eebf5ae9456f8cff931493950328d90a75541eac42c1c2a522cb22c7570a6041eac42bb06b54d1f3ab04de1577f92125fe159a864f8fe5f756882f054a4b10c9b0c831fcb362b62ac829a3f70 0xf9b80d015a52b851415985a300d8c03055e13811b72a1e2b5aa1ded65a8009697b116bb55af6a939b410962156b543d5552249025f6b2814a918267c280cbe1af80e52ee6eea580c52848839a20a95f91885760d6aab4ed8a9a3e718fc00d65c4a8ae40c30a4aef9beb652965b8bea185064d07ca1254d87f2a488653850f72 0x514ac2b4dc2b78b0ba940980374b1d465595857cbd10da0008455b6540d50255ac4ae1aa05690658856d6305f4e9dadba0a456001b304753a884e0c611805180c4b356d850314c2099f4a342330d3e85540856e95bc4085d111ba5345613c2028eb795f256ed6435347eaac5848b3cd3ab1eb6ba816a598514075a6551c25b65 0x2601fd528522187455c050426138719dc5a102db6107ff8b007d473b696c95b0165b5ec885296fe161ff526d698596965856e16db50c7f92099faa91b8df68281ea7914d8cb5e2816b3b0653828f8cb9d0df3461e2b5c04c1b9f42279f68520c0312dfe1e647a1e82569670bcd6740ddb88144f7c8c0a5a380acd4ca055e0d0d 0x8c88d22631032d36288af3108198173d181268dc380a8828cf3e28451168402b3458ca5238ac430037089f782917747a194a195e7cd0429105732806f54a148861c05042613871ad0904f7455c053703e1b2288a611e62103c06605cf5cd48a74600ccdde0a45dd1e865286579f3410a4415cca453d0845a68b08e2b10c00dc2 0xc528a4a637550cb3555ed006b3c56686cd6d06783c06605cfca89c1d22d038529c4ca58adc0a01bc669c05a0f889943c59a33c1e0173c8a756d222a09173591940311556bf005023f0f01382bccf82b7cd8c5a78c95d1507ae8a800a1e0c21081981616d28b9f4222c652916d8655830f868380b6206d44a6de622d726c15d2 0xab66ccffcf0840f01981616d28b9f951383a45a07098a520d44c83420a92d5ca878a8917cf5360524e5a8c5e1a20a4dca9e5021edba9a3f299148b07086dd46a704c59052267c0a5909459f8eca08fa04a4a212f625fcea2dcb516639801a14ad0959c014a6e529586872d5b75347e7a23a9d4427156209e9988601bc671320d 0xd5aa86aa30b032826091a011108a8196e8bd72a4213bfea382465429403047e411e3358c630886412340dc136a760359068844e9d328b022e322df143ef97472195196e150276c08064828f36887a6e0046cc0f1c0b1ae68528c6019b5886db5229e33465d0f43e0080a8a39132865a6c798457ab806b0f10e06e9582b62ab66) (l 0x610254366ad32a059e04982c2da5173c6b59e32a40b7d4285ef0cb610be754c72f3824db75e4d1c70f11fe85444cb172a46453a15dc0b3a1d255b85c2d55008c48cfe84100394d329984982e780283c0d6b381369f056f9b18b4f192ba2b2ca71800a0f0590f024c173edb5a6148a7eb92aaaf896d5b851cc585b4b39a863ff1 0x4690cbb3a4ab70b822fb12ff6aacec45ee6415d2500ce820575cb5896ab05a349bb545e627fc52045b8997c3cc880af412b4a7559c123337d8e5162645de9e88bad3c26ed422d8a4cc9e1875d704090cbb6269aaca0b6d2833f61a38e3123345ce79952a824ad2ea54b6eeb86305809d220320a11ee12551d613b0967352316d 0x359b55b450c36b4bd8eb612a2ff19ff2a2885b20cacaace8b372b72a31abcf742dbaa08a94795a1881e1185d4bde3ba466a271d357495e243229e56083b015b856717ce13fe6e1031f9f1420f03b8ba2c00b652d82b532da58b9f73ace8b29d04a453840a85a938b372cb8b2dacb2a39da2b6da820a2912c5f0c3a47a2875ce8 0x15847d2099eaa518649209aa66ca5b0172b4e12970461604363494e8a8c1d9d00a192c762d55235ca6d769adbca092a440e541150441943d4096ea2d95b607008c0c87aa386c21b5798922190832ba4add20ae63605327653608c15df43d1da3be811f41953e2b8a39692d12acabdb8a13f8e03b82e780611a6c906512517ca7 0xc36b0eae7463943a46c20e6eca70674829389e052dcd1d8376b6a29a3e283a0ca842dd4a453f08360327c78a9c014ae68326cddab34a68f80be83aab68122eeb25280699892a21e7463161d504b461e0f91a89361d89e6785834868592a3832b42c2c67f9dc43946394d4036f2b1aa07a8b9e053c5f20b77ce21c504da8ab5ba 0xb594133ed42c37ca827a8c37089dc0b4f2807ebe21055e565c59cd6605979687537d4730556cc5b096cf5b1964d5ac1552be28241156f9cfa8cb197e25d3aebde0fb5dd1e868c88161c0a0fcaa25bc5266466027118b862020b93a46266397864309d836eb6a29d4970ab327437a6394760ca341c32ddd348aaf890abb360832 0x89109c464e19166f8321c16f8b4f842a7955f7c8c62466eba82ab23232f4a330c8c7d15224040610d9a872908198a794585c0b3ca8b9f6b28267da8586f940152b222827118d9f656f9b18b4f1c2baeac628a800a228c21081981617028b9f70ad3ca161be5229c06f71947c2846cd47e42511c5422c4458600e32b30138b42 0xd42519b52916f1b55fb8b0aca139ca1a00d7993571934c1c8b92aa5b9518ce84bd08100413e3f5bd962ff48ed75b8941659396b150880412595117015b85670fd01831f8ac1193a8d57a51b8417b008a2846110e3bc3b0abd2ec425d55c84a6471c2f74188eba89c3b96b2858413eab5b4b94e7955b8bb2da500b26bd282ab6c) (l 0x5345bb7701ce5095ea324aeca8cdce2fb72a3116978b55b950f55548924097da0b63ac874aaa09f19a33345417aeea9cc1935ed71845aa2519b50f105844b199e287e5436aa8cbccc7e7840b42066032c5cf5f54585c2b61a806e099f8a3121143e0da0a607b8ac054e19960d04a24081a0665866391958562f0bf819e57bde1 0xa48d3c217cac866b82045aa8d2cbdafac9d259a06e09457de085fcb5e94dd526a80708adec89136aada2b5883a50d012cda8586c510c862764d7b5f813648a0f19a68cd23470689a115ad0440c2c09457ddc45935410b80347509c0f506c08d935b9d725dc05288d0dd6225fc22de640eb6c535eb9831ea8cfc06bc1a26e233b 0xf2db8a91ba5b6164f5ac94a304d69742b3f55340ac2a115cb2642519c57b16f1945698391522c5ba588c9eb592906762ad2fbd7202db0b17f806e8504dc4a0baae6ce5b1157e50c86486fdc40b9a02c0101502519b5415cea09c0d02514ac2c440a3f2168c0363169d7a5935403055e08dc551215b950c368980096973683e32 0x95d94ed1b01a8bb8204abb0ea0ec0f90de91348d4c96386bf26818962a164c865f81d4e01e856c06a240bd0259c116ffdc06f43d0763d0a483c6cae01da36035177040961c5d6a283947bd65d6c5dffa527cb6168f504d446f64d7c57616ac43704a1b3ebdab6ab2729dc00d03db8d923a9c12c5c708c12c4942114b28a053c5 0xa843419b68cb6f86e09277ed5d15d8c52294108337cee2b96a7195eb8f5732cc2a39eb440c24386abe2cc4a827d46b72ada4a18fa476e2db6a0d2da8b65aca4ad110d81585546364a934a110597bc1f6bba3d077174644aa34ecbdf6f9197d02868ad0b7f1880aab7c19b68ed414540961c586d5244ec2be5e68ab1338a5328d 0x89600b46006d13201a00ce2a0612086444200dfac44bfc62ae8aec631fc2921e2941081d6337cb3a38caf521d32a8278f872d5461b844dfb504ec6210015e5014794675b8bb23377140148d5de509e0dc7e97eaa58b218a2044994ca8b09f945cfb99424386abe2cc4b6fa806f9f1b851711b489d460b4222c3003700104e10b 0xa300c2cb6528864da866d55b3165356096b651cdcca0dab643444e94ad80084ef8be2b88b772810150cfa920e2e2580818f836899051eca902de182c217c9eab3a878335cb723155d919bf4147628768d6dd515a5b4a2dfbc918a878960338ad206678a1f68942867840881693032c585caa2e7dbea01bc4e97c50d0e22a958b 0x4ecbdf7000ea16d4a8c85440aad176165da6a5bfb9097d546c64f8572b71693505d446fb41131e718fcdcfe035a92c704b171c2845c056e159c3f4060cc12a951b8812f94590c40e3ef0a92869572c2146abdd022311dd546be13bc420fcb716a45c31546fac56d2d035f5653091312eb498d6795a355c451cc339fd41750c7c) (l 0x1aaf959d0618ed2bacae9aa946c16214d9a84aed0aa46827dd4acf2a3af19c6aa9311b3adf5057687bdb956d941e59a1422f1008241a57294324b3219c60b7e67504ba41956fd5a60472ca838acd2805c2832e4e890f771620508f6eea7cb35959d56816505be94a651d2f7c7653b48e95c03b4177c5b52a10651316779288e3 0x15a35255398b156a51b059596b95267e6154793f06759ba44ea40ab2ca176d82d5940afdff17ac340ce7102b3706806ab057e56741863b4ae9ac429b35095e604c2a49a479dfa19d63a08dcc40a904b7c19a01374bca8dbc8dacd128c631ec0b78ce305beb4bb2ca176ef1560b56502bf0ddbff8bd61a2b4519ce50e6e0d0be0 0x9f56f167c58bfc32d9acbca2908561299a4c9390b37a0efe6817e0376b3028cef512bd36914635a5e4459ed41335288432102c068054516f659e94320fabe4124a25e552b522b128bb0343e5ab4be1256b7c06bdd9aa741863acae9a868c20a51b05413c15fada546f63a0432efd110a5e546ee0d0911d6580d59c55a5e23595 0x1c991c7a2759808e2cd9bcc8b6024780aed0f7c5de8e1cdcb8cf3512a2a504804b64d2280bf322a3c9f833ccdd19a454a09008683456a096e8aa46a280d004a383237f7f805869016389b65b4178f42e78137209e422a860aed0f785db361e61519dea257a6d2a8c6b4bb42adca88645566551d7148e6b7fe00277046e259ad5 0xcb59b567a508d697413c62e1f9a651d5ca61601c06f0c9242b53494422c83b11422152e5891d580f784c5058eadd40f3a1e41e029504924722114f10882318b547229474e108c4622910864221104e24a01cc95c4500c134b14331ab730a97c922267fe11d191cfa2a5255239b350e09472e8b5c42fa5959d134cac02d78bfe1 0x50b9f62ab8ca21097c3c43cb2847e09a318a33fd402ce0bfd0f038ca21337c4f52584516458894dc864b8823bea206c67d959710363fa19f6565cd8f8b109aa10f02902a020741850ffa352d019ee26928ac10b22af46210960759c6400385bcb37a8e4b8149a23af2087ad6735347c7f447a0305da5350b098b513d5de59fd5 0xa7862d8045a00b4c646c9a7fc8416b551084be1e14a382b10a7114d8f5895263b8b3f2cd6b3caa3b709cab223f0386e6e6d00546fb05e0fc14019267e8386c5cd82c723b309ca2c0165b2d4210b3d9156dd5020b9e9a2059e0605e06838a01347490d03053eb2203d605960489ca167a6881678181782804d012dba82cb204cb 0x774b3fa1c709a18840aa3cf0a651a3cb389ef92c8aa3f09628df73adbca57a89ea8f1cf72c8aa0b5c344c518a748abd4a343c8b390058cf9569d2d6f49df592c78568050b3ccdf308c54a700cdc1a1660d30c9155e45268dc2ad005a61080ff392924aa1db2a2329d0618f5abceaf22a3ce48e5aa3c323bf4e4a3fa6e151dd83) (l 0x349c348c64eca347ce14c68f945777142759587cd52c6f482d27452d3cb3cac40a1ef05be48dd1f1991547be1a367cfc16d868b85308d010a5e055b8fc14047b647aecb101ef02c702db40a8133859703d688d09cb5cac8a809f03ce7eb10859e5e6dc6513d5432586103c43c91e9a27413cd4da6314fc0a6f72d24b38291408 0x25009349e54d3ac54380245279097d995529ca301bc22312c85ca8134b84aa6a1c834ccf02cdea4005623f30d07148fe0e7a9050479913aad98a09160699475829e462290b54b26985901ff0ac1e07192c78964d4f9fd00acba8044261248d0b04691f789252281e01619234f72bd4a34bc507ff891547fd901b5bf634ac8fac 0xa446814e4a901c68a0402810876f166c548065a00105a632364d3fe4c89e56765b355df534eb159f16135ae1472793084be9314a502b372b94ae228f038c2365146639ba553520447fe25143a8a40dcfe1d72ca10e46397d271900421322765b354c2827cb6a0924b8de4b2485a10f1ac581088fec71a3f70201b9c780a060cb 0x8c531a3e515f354b1bd26b4982df246f372d1ab50acf8a518c492147e12c38c500f02c9520d9945482e1a367cfc16d87e4904c5200ff86e7f089d75c9207816b87231caf6a8d377a454d9c6402644ecb66a92c9214a3413f827e2cb6b49825c6f66567953ca94e1925131aa9fa8dc1e0902c35ec2858e83d4b24282df246ef3a 0x4ab30b162843caa2520300010e53c2a5ea3189cb7923a9127aa00953310c262d7e4d3a3559560d308bb2941e5413e6f500c0209a64a518a492910c14124140984e2dfa9768699ade4d02268f12d06a09a62a699462108bb2540289349e48217a8e47e4907cc6aa7ea3707802c33daa34bc507ae1bff12428d2b0d270d23193b2 0x90ca04720150eb89528904826290482621009468c2a68aa10c8a6fc2c84a3a4e4b51a7e3b95632b41e1f45484e283e4b512f6344c0b5c518d3b0a74ba8d0f22cf49be0b52ad00a790c549284787848463ab7c554a0b09ed5745470525a946790c549203783ea09a36a014c90422710167867f9c45069134601417531824228b 0x1843bfe0998d4714601337c534b969361d41202e30fc852d8d4f53686a5853a795337e969854866485e58c21da42b078fe1d1804e26c7a8467d676598c03228350c291886eac93c84582b12082442a9448cb3760da0660e220a87a53d01719f652512c6780cdf8b10d4730ca0916f528c5331914679675500c6a18421b2b04e2 0x93089225813385978590d5365a9223a244330c386c5cd8b0aed6244e92cb50d03053e354d9624886041e859206f69284be037c46ac65915013e3705999a15487e64c037eb1e0ed280438540b45829924a26675008856bf14aa522823a94ee1fa10fd8121d820da437308868bb914713ce43d205c61f90a5b1a9e1a967e969b4b) (l 0x7206ef5ad26fbad18b562d0eb402daea01471d5e724aa5621c28a432d140ae48212ffa8248a679540df8a298c47fd4a3a4e5251a7e3b9562843dab160b62e6ad0ac449cc4afbb40866989a4eeb0aa8cf77460189c38eac06c34ca308b34da4a1c2aa4921900a045212f884f2d164d06ad1119c024cf88ae914c913d962041e85 0x8d2463342a917c02ec5da5c77c9a663cb5d8d37245b0d3b0a74f2a45 0 0 0 0 0 0) z)
z)
open T8 in private def allData : T8 := n ad0 z z z z z z z
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c0_ok : checkRange allData 64 0 (BR.at allData 0 0) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c1_ok : checkRange allData 64 64 (BR.at allData 8 956) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c2_ok : checkRange allData 64 128 (BR.at allData 9 849) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c3_ok : checkRange allData 64 192 (BR.at allData 10 834) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c4_ok : checkRange allData 64 256 (BR.at allData 11 811) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c5_ok : checkRange allData 64 320 (BR.at allData 12 793) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c6_ok : checkRange allData 64 384 (BR.at allData 13 773) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c7_ok : checkRange allData 19 448 (BR.at allData 21 511) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c8_ok : checkRange allData 8 467 (BR.at allData 33 517) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c9_ok : checkRange allData 18 475 (BR.at allData 43 583) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c10_ok : checkRange allData 18 493 (BR.at allData 58 489) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c11_ok : checkRange allData 11 511 (BR.at allData 70 686) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c12_ok : checkRange allData 6 522 (BR.at allData 83 832) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c13_ok : checkRange allData 20 528 (BR.at allData 95 235) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c14_ok : checkRange allData 24 548 (BR.at allData 109 732) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c15_ok : checkRange allData 27 572 (BR.at allData 122 363) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c16_ok : checkRange allData 14 599 (BR.at allData 134 84) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c17_ok : checkRange allData 21 613 (BR.at allData 146 617) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c18_ok : checkRange allData 12 634 (BR.at allData 158 923) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c19_ok : checkRange allData 8 646 (BR.at allData 173 753) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c20_ok : checkRange allData 6 654 (BR.at allData 184 970) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c21_ok : checkRange allData 6 660 (BR.at allData 198 202) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c22_ok : checkRange allData 20 666 (BR.at allData 209 969) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c23_ok : checkRange allData 6 686 (BR.at allData 219 830) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c24_ok : checkRange allData 29 692 (BR.at allData 230 139) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c25_ok : checkRange allData 9 721 (BR.at allData 244 960) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c26_ok : checkRange allData 20 730 (BR.at allData 259 631) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c27_ok : checkRange allData 18 750 (BR.at allData 273 865) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c28_ok : checkRange allData 17 768 (BR.at allData 288 116) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c29_ok : checkRange allData 8 785 (BR.at allData 298 969) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c30_ok : checkRange allData 21 793 (BR.at allData 312 205) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c31_ok : checkRange allData 6 814 (BR.at allData 325 236) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c32_ok : checkRange allData 11 820 (BR.at allData 338 779) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c33_ok : checkRange allData 14 831 (BR.at allData 351 814) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c34_ok : checkRange allData 6 845 (BR.at allData 365 311) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c35_ok : checkRange allData 10 851 (BR.at allData 378 240) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c36_ok : checkRange allData 8 861 (BR.at allData 388 572) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c37_ok : checkRange allData 13 869 (BR.at allData 402 725) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c38_ok : checkRange allData 30 882 (BR.at allData 416 588) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c39_ok : checkRange allData 1 912 (BR.at allData 431 245) = true := by decide +kernel

private theorem core_false {g : Table} (hp : Packet g) (hm : NoMono5 g)
    (hm6 : NoMono6 g) (hj44 : NoJoined44 g) (hj53 : NoJoined53 g)
    (ha : Anchors g) : False := by
  have step := fun k ci wi bit h ok => checkRange_sound hp hm hm6 hj44 hj53 ha allData k ci (BR.at allData wi bit) h ok
  have h : ∀ j < 0, Holds (val g) (unpackClause (multiLits.get 9 j)) := fun _ hj => by omega
  have h := step 64 0 0 0 h c0_ok
  have h := step 64 64 8 956 h c1_ok
  have h := step 64 128 9 849 h c2_ok
  have h := step 64 192 10 834 h c3_ok
  have h := step 64 256 11 811 h c4_ok
  have h := step 64 320 12 793 h c5_ok
  have h := step 64 384 13 773 h c6_ok
  have h := step 19 448 21 511 h c7_ok
  have h := step 8 467 33 517 h c8_ok
  have h := step 18 475 43 583 h c9_ok
  have h := step 18 493 58 489 h c10_ok
  have h := step 11 511 70 686 h c11_ok
  have h := step 6 522 83 832 h c12_ok
  have h := step 20 528 95 235 h c13_ok
  have h := step 24 548 109 732 h c14_ok
  have h := step 27 572 122 363 h c15_ok
  have h := step 14 599 134 84 h c16_ok
  have h := step 21 613 146 617 h c17_ok
  have h := step 12 634 158 923 h c18_ok
  have h := step 8 646 173 753 h c19_ok
  have h := step 6 654 184 970 h c20_ok
  have h := step 6 660 198 202 h c21_ok
  have h := step 20 666 209 969 h c22_ok
  have h := step 6 686 219 830 h c23_ok
  have h := step 29 692 230 139 h c24_ok
  have h := step 9 721 244 960 h c25_ok
  have h := step 20 730 259 631 h c26_ok
  have h := step 18 750 273 865 h c27_ok
  have h := step 17 768 288 116 h c28_ok
  have h := step 8 785 298 969 h c29_ok
  have h := step 21 793 312 205 h c30_ok
  have h := step 6 814 325 236 h c31_ok
  have h := step 11 820 338 779 h c32_ok
  have h := step 14 831 351 814 h c33_ok
  have h := step 6 845 365 311 h c34_ok
  have h := step 10 851 378 240 h c35_ok
  have h := step 8 861 388 572 h c36_ok
  have h := step 13 869 402 725 h c37_ok
  have h := step 30 882 416 588 h c38_ok
  have h := step 1 912 431 245 h c39_ok
  have hlast := h 912 (by omega)
  have hzero : multiLits.get 9 912 = 0 := by decide +kernel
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

end OMA.E107H3H2R2H3R1H3

open OMA.E107H3H2R2H3R1H3 in
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R2_H3_R1.H3 := by
  classical
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R2_H3_R1.H3]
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

