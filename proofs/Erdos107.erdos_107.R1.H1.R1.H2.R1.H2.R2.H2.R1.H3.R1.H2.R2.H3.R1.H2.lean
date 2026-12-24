import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R2_H3_R1
import Mathlib.Data.Finset.Card
import Mathlib.Order.Fin.Basic

/-!
Bitset-based SubRup and mono5 proof certificate for Erdős Problem 107
step h3h2r2h3_r1h2.
-/

namespace OMA.E107H3H2R2H3R1H2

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
  g 6 7 8 = true ∧ g 7 8 9 = false ∧ g 6 7 9 = true ∧ g 6 8 9 = true ∧ g 3 4 5 = true ∧ g 3 5 6 = true ∧ g 8 10 11 = false ∧ g 7 8 10 = false ∧ g 8 9 10 = true ∧ g 9 10 11 = false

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
(n (l 0x815048d5d7b6a414508c459bcd4ed25a879cdef0048d3d5c8b6a931d6253b4789048d3bd4b7956414904d08241381d04964b756a4611c951845234609cd50814231e6f7be7ed9bc4611c8d284735571ee294a795685d08d53b476a571eda95b896a92dd6255b796a 0x11e6f3404bcde9fb26f67fb9de4f16da801234e052f37a7f9bde9fae734457bde81c84d15d896c1e6f379084512575ee2845bdef8ad1624247def01e6f34457def81d048e4b956a67ef3795c798a575f1a95c796a00493bc12479b4ed5da93b476911ef7bc1247de 0x932d5a99fbdce67f7af017bdef11f37bd5d7c8a8ed1624014bde006f37a29745811e77bc01479b67efb355d796c861c8d50847128add1665d78ac575edb24d75898add2255d8b6a931e26c14bdef46090d4457bcd05e6f36187234825c5219fcebd1e337bd394758 0x126f7bc7bcdef971daad1827340051ef64d79bc9ff673819bdef0491ef52a7936115e77a9fdbce931d6ae0871239ff277812357b01ef3780124bd4f12e25184735935e26c1247ef05f37bd5d8c6a9ffa7353c4b6a0091e6e071234531ed5a7e9bcd8ed15e41247bc 0x931d5ac01bdef939e2f401cdef4f1eda84589be08d626c0124be116f37a1b4257116273427bdef01e6f780124de4f15da847bcde00491ec4589de52de56812347f0491e79081235048d2f84589bc051ef793b5769932d62401234c01ef7bc017def67f36f80147de 0x57225aa4c758b865d1613b596a051f7bc14589b571ee264cb58a4f532255dbc8a45d148c24bcde0126f3412347d936d62a4ed9bc0526f341247cd091f3781247ce57225ae9fbcde4f11da8457cde0492f7a4cb5798ad0d5d5c9b6aa7f2f7801234d091ef78014bcd 0x4f12e28047bde86d08d434bcde00af37801234b004d1ec04bdef11626f4014def026f7be7fdbce0915e6d081234865c8d24c756a865c96012489b42050d67febcd4209c4c9bcdef11626fe7fbcde575ee30479cde93716260b12348ad15e55d8b6c005ef7a4e789d 0x4f55db00247df535ed5824589b0491e7d2a4836049ef7a9febcd005f37a097458460dc964db58912f37bc14cdef4f11e253c596a048d66c12589b93f9ef52b376982d04940124bc0d2f7bd3d896c4f51db24d756c0491e76197248091ef3401234901f37be7fcbde) (l 0x86d09604579bc82c84d21b2347004937c034def048d2f40147cd935e2714d7c560916f78249bcd15e6f3427bcde0491e715d9b6c8adcd6108251305ef37a5e78bd9fe737a1c725809337be9ebacd8f115ee3e45bd9fae3364ec7bd091f3be097248092f7bc1234df 0x8650d5c179bde8a50d5e4c958b02f37be5c789b579f628457bef67af2b62b435808d5ef8349bcd531e55a4db56c935d5ad4b895a975e6f0147bcd0916f342457de166f7bc2479de4ed1d611a48264f11dac479bde15ef7bc29cdef0052fbc1234bf4f5eda81234bc 0x915e7829bdef048d1e6087124531ee2a4e789b979ef3401279b048d5e4149bde0051e715d798a576f1a8124cde4acd5a13b456804af37a087134009f7bd2b34894f565b14b7958824491e5d789b976de322c748957625ac0179de0491ef93b4759066f37812349e 0x939e270127cde4205cd207413586d0e255d896a4f11ead3b796a420d44a1b4237116273a2b4359004926c0147bc4f55da8014cef41c508e4e7bcd4a9e5151724358f522724f789b0051e74459def4f5e5b0017bcd05e77be1b247909f37be2cb48909226f0127bcd 0x4211c4c29bcde865095d081723939d624147cde4ad5da93d4b894615c8c0147be051efbd3c496a825048e1b42388f116261b725886d09e63e47bd004933812347e86c8d6001247d011ef364f79de115e7361b7234935d6ac124bcd935e2b0279bde0915e702457bc 0x8d5ef01234ce009337801247e82d048e2c74590915e74012bde004d1e4347def460d094047def0166f34458acd115e6f40145bd82c491e4d78bc42090d54c8b5a09e6f362b745a975dab219235704a277a297358939d634017cef04915e41247bf52de5a94c7b5a 0x8f515ee4f7bde115ef7c079def115aaf02489bd975e2f21b235709162702459bc8b2522d5dab6c04a6f361c728901e737a4e759d4a924da0b71450515f7a1b4379026f378019cde9ffa6f40123574ed5e253d4b8a8f1226c01257b0d337bc04cdef00492fc12357c 0x82e451c49bcde469208e3c46ab4a51d60579bde86508d41234de8b1226c14579c871d2241489bc0af37bc1bcdef115e6fd2c576a08d5fbc149cde8f11a6d1847260048e2d5d7c898f916f01257bc009ef7a0921344a4d15c2457bd009ef3402bdef004d1f001347d) (l 0x116f7a4fe7cd049166c027cde8b1d16c249def97b66f21b735900515f401459b048d5f54c795a05277be4d958b97def781357bd04a26f41457cd049f7bc12bdef8ae515e297348865c8d412347c0491f3e5d76ab939e7361b72894209cd21b745986d0a252c4b8a 0x936d5e55ebd8a048d6f64db78c535f22e2d748904a27342457cd04a26f12c8a3657629b12b893a5766daa2b93579fa6b3609435782448d01479de0051e790a451212737bc09cdef4ad1da95d8cab11737be2c43570515e6c12349b575e5a80124cf0515ef23b478a 0x83048d012cdef048d22c01457b872d2241457be93ad5f64febcd4b0ee263e469b115e6fa4eb9cd048d33e4dc56a93b15ee3e457d86d0d64457cef0115ef22c437b0516f7a4fe5cd4ad5da21cb47900a6f34012bcd08d5efe5eb78d4651ce24f7cde979e2b53d586c 0x5762eb24ed7bc535ee28019def8adcd220b92475b66eb14d7b5a531ee250817350926f7a2db459096f7bc2489be00a737813479b005e6f2097124049e77a0b12794acd5a53d476a005226d2b478904d5e6c23579b979e6f52945371166f7908152315f37bd2b5769 0x4ad65a8049bde4ade5a9084523469209419cdef4b12e2412358b8f922720b41280492f3e0b1238579ee352d7b6a41d1448014cde93715e4047bce091e6f22d745900b37be087135824851c01249d0915fbc2459be0d1e77a3ed4bc8f526f14dbc560091ef13d498b 0x535f1681457bd4f629b02489cd8b7122425cdef0496f7a2b5489049e73456bdef092273a2b946a865cd6012489c57226ae2b945a00491e41279ef86e491e2b735904915f92a58368ad0da95e9bad82dc52413579e86108d6087125469e4961b94571162f78017cdf 0x93f9e753d5b6a93f1ef63e479d87108d53d5c89871096d2b3768115ef3a2cb35708d1e6c245cde091e7342357bd8b50d6c012def8edd2252b346a0d2f3bd2d796c008d3353d47ab871c8d012349d8f5226c145bcd86dc8d64db57c0091e7d4b89564a9215a7fb8de 0x8b116262c458b0495e7d3b586a575f22d2b586a048d2713b486a871095e2c457b93f2f7a4dc57b420dc492d3c894211c8c1237be872c96047bcef051ef3c047bef93ad5e53c498a116737a4fe7bc0115e6e3e457b0495ef93c5b89579f2359fcead4ad1da0017bce) (l 0x49efbc12457b8adcda92d893a4ad60ea0941274b62cea09425786d0d5c1489de86dd22401237b0049ef92a79350092f352b4589004a26c24bcdf4ed255e095147048d27c0145794f1262c1457ef0515e791b4826825049401249f93b26f53d476b4a51cd5294738 0x115e77e4d957b00517781257cd935d6f01257bd529e56001bcdf935daac279def4b22ce8456abd0066f361b4247056f7bd4d7956935d5a94d795a861c9141257df09162f41289bf8b6d2262c748b4a9e5182456ab4a924d401247f0048d1d2b483a8adcda55d9c6a 0x8f922751b25688ad15aa2b4789932de24789cde82d049d2c7b450915f3c2347de8add1620b91270049f78279cde8add6242457df8b5226c0247de09167790845138b2d1e4347cde0ef37bc3489bc8f515e64fb7de4f51e252b356a4b1edaa4ed5bc821c8d24f789d 0x51fbd1a452308d5e791945278f51aac23579c93255ec14589c8f115e40147cf0051efd08571204962f1afbcde08d5f3c12357e04d5ef814bcdf011ef3e7e98cd11e3378049cde4b16e24457bcf4b55daa5dc78a4b56da8047bdf04933be1b426887109ee5dc789 0x8770a261924578b2d2282489de04d5f7a2b935886c915d3c49ab4ed256a4e79bd865491c1279bc532256a5e76bd939d6f61cb2894b628da5e76cd049737813589b008e26c57bcde0d2f37e2b43794f1e5aa2b438986e495e1b9357166f3793c47588f915e52b396a 0x93655f15d798c93f5f393d478b04d5e755d89ab936de721b7389535f2253d49ab4f52db13d496c4f5edb24d758c939e2f00247cf0066f792b563a9ffa6f14c8b566bef73a0c124705226f67fd9bc5ba76ae1c92475362d68159bcd04922f14c7b6a08d1ef62d74ab 0x8ad15a41245bc8f92f3519273408d1ef92d7b458b5d16c01347f8acd1e4049def825c9140479de091e7be2db78c08d5f7a0b712400497792d4b8a8ad51e42457bf00937bd2b37890092f790724138b516f0349bde0d1ef78349def0d1f3be4fe9bc01177be3d47bc 0x51e7e5f7cde04d5e7001457c0515f3c5bcdef16737bd2d4c894b52e260c41238fd337801257c4f11da64fb7cd1e6b37a3f47be006f3bc14bcef116f3be4fc7be5ff7a68147bdf04d5ef0478ade0052f7e4ec57d4f56e24145bdf08d3378578ade45d149a1cb257) (l 0x48de6d5e8bad4ed1d6a0b41574f625a95e7c8a016f3792c896a4f16e2a0b4179579e63404589b004927a0b945793a55f61942588f1162e075123825055e0742350051f381457ce00495e53c576b5ff7a6c01245b0115f78047cef09273780457ce08d5e7c14579f 0x8b2d1662b746a5b62eb12b7946975daf22c74ab8248d1c25bcde8ae51591a79234a920d64e78cd93de3395e8cad048d2262b936a04a6f7a4c76ab08e26f24e78ad05e737812457c004915c127cdf8b1cd615e796d04a26fa1b7249531e5aa1b52478a50d611b2569 0x935d6721b72590495f780247bf9ff63391a48364b158e95e8d6a876cd612a45365be6f792c893a4f62db0456acd93566f21cb2470491f7d4d8c5a53229581245bd04915f412489d0515f7c13589d09162f10712358b6522e2db48a876ca282489bf83049ec125bcd 0x4b52628034bde41cd04a2d457b092f3bc01347e825c4d0347bcd004f7bd1734254acd1a52d586c4f5e1b23d45890e6f7bc234def579f6324fb9de4b0e1aa4f789c04d2f365d98ac116f37d5e9dac469e4d412359d1162f341234cd93ad6755d7bac8f51ab012579d 0x48d6f19dbcab8b11e262e47bd4f531a8034cef0052f38147bce93adf3478acde9f7226d18452608d1efc247bce8b8d1ee192347009f3be2c745883084d21c2347092737c03bdef00d1f3a09734808d5e762d437900915e42479be87491ee2cb58a09166f60b7245 0x86d09653c495701737be1c43894ee25a93d5b8a0115e701479bf832c51c1257bf87115ee4fc7de8f91f367eb9ad0115ef80234ef67ef6b001259b8f927352c398a932de284579ce08d2f3c469bcf9325e297fce9a937226c034cde5fefa68045cde0517378479ade 0x86d16261b548982dd16401257e93fa26e2e489b8b10d6001379b0495e6d3c7b8a86d15e60b457982d0de61b923586e51601479ef0e6f37a4e9bcd9ffa334059bde8f926f64e97bd4651c8c01457e825c514147cef011f37a0971259ff26f52c47ab9371e6d2b376a 0x5162f55e9d6b4205c916e79ad86c92262d458b935d62e7fc8de04922f4127bdf051e7352d8a464f561ad2d586b535f1a8127cef00491f14d7c59531e62a0b1347005efbd5eac6d8b1cda92b793a04937be2b43698b10e2d08132641c50991b27699fee3351a4925) (l 0x8d2f34013bde004d5ed4d7b8904d1f792b34578f522b00234de05177be5db8ac876c95d19473593b562a4f78be9f666f01359bd4f12d640147df4f161ad3c896b048d6241237bd00517353d5b8c5fb366d4d8b565faf6724eb79d935d6b24eb58d93ade3479bcef 0x915fe1b235946c91a62e479d8fd2f780125bd004d2f037bcde0d1efbc347bce0d2277a3c74895326d5801349b0d1e77d29345893de33401489c115f37e4f789e57a72b52d596c4b55db2097135004d5e609413793f5ef047bcdf93f55f4459cef0d5f7bd2c5b6a 0x91e712d49ab00d1e7e3db4798f711ee0b347982e4d1c03479e00d1e6e2c389b0d1e6f12d398b8fd277a3f47de004a6f002479e0049e7801279f0915e7d19243582dc9242479df86c91640127bd82c91e51b245809626f52d3b8a091e6f4247cdf0116f340457bd 0x4b1262a1cb48a004af3e7eb8ad15e2738147cdf0515a6c45789b0492f7e4fe5bd8b916f50b34688f91ef11b2368576f1a62e45bc0495f397dbc8a051e6f01459bc5ff36695fcd9a0926f7c247bcf09ef3be2e745d8b251ec029def83091ec2347df08d1e780247ce 0x1e6b7a7e98bc00492725dc78b4ede62a7f98bc832451c01457f575e62c12589c4f1162478bcef115e73e1b92340515efe4fbcde87711ec1257cf8770e261dc48967ef6ba1c23571e6b7bd3c7b6905227393c7b89872d15e2e457d8b922701258be93fa7340479be 0xef3793c8b6a08d6f795d7b6986dc8e41238ab936d5a8012bce86d51e415bcde82c51e52a8935579eeb63c478a82e44921b938a6befb3619423757671ad0a142304a2af0012358821c8d60971234b0de25194725824515e1c748b4f11e2c3579de011f37c012359 0x4927796e9dac5b672ac1248ab5baf2b414579d0922af42789de870922423589c57ab5b00347be04a77bd2c8a46825c8d0179abd4b126ae0b2347865c9161c725985d48da075124939d6f15e8b6d04a737a1cb279872ca2a17423604def781257ef41d145a7fb9cd 0x4d5efd1a493504def361c738952e25aa7db9bc93dd6f01459de1e26f3e5ed79a9ff62fa7fd89b579f5aa1b7358875ca2c0179bd1e26f7c148abd05162741459bd531e62c1489cd05e2f356f9cde832c91d6e9bcd4b628f0456bde41c50d62b438a04917341245de) (l 0x93de2f27fc9be4b625b25f79ae004de764f97de0d5ef367fd9ae93f6f3a3d45bc82d04de3d457c9fe6b793d4b8c04d1e701347bc0115f3619734804d1ef52b345804d1efd3a497804d2f781347be57af2681357cd976e6f005bdef008d5ec0789de46920d41389bd 0x8bb52f02479bf004962c0127bf4a11d58012367004933529473641d144e0b5247091efbc2457be46094d22eb45d0916fbc023def8b4d5ec0123ef46c90d63f457b414504a2d457c0d1e7bc3489bd004d37a3d74ab0d2273437bdef0d1ef7e1d327b4ad5e263b948a 0x8748d6c245def00a6f7a1c248b46c9cd51b283646c91a12d4c5a8ff91f62d389b8f5d2243479bd00d1fbe3cb47900d1ef24d98ab004a77801279d825c4a22b947a824915e09524700491767fe9ac46490de0941358ae4e282389ce82c849d2c4b5a4a92558247bdf 0x8d5f399fbcad008d2fa2cb7898b2cd624cb5698ad0da078bcde4a15cd8578acd972de24578abc4a114d82589bc67f36ac5789bc011e6f0238abc4649cd55fdeac5766eb01347ef0916f382457ce8ff91ec2479ce8ffaf362cb3474ade5150a24138b151ee2c347b 0x51e26e9feacd08d62fa5e769b0048e6e4fb9cd08d226d3c5b691e2af3e1cb23493edf3804bcef67efab65db78a42c91a1183726004def24db79a936de281237bc004d3be5db7898f11e262c435b00933bd8ebc9d8f11a2c024cdf8b90ef13dbc6a11e27795dbc89 0x575f26e0c41278b24d5e3f47ce0115e7e1c947b05737be0c7145048d5fd3d4c8b116273e3f489b4f12d617dbc894f5322a5c769b877095e3f457c979e270579ade4f12da01235be8f2de293c57895f6f2695c7b69051e6fa9fbacd1e2af78789bde4b1ee244789ce 0x8b915ee0b478a82d0d5c01245e82d44920b54794f22d695e79ad4f5e5a8134bef9fa62b20b42795b9e6f64e958d115e7be4f97be0966f7a1c74ab0115e780457ef4251c4a3f457e4b0de2c0234bc0495e723e457c05162f13c57ab8f162ac04579d93e5f3a4dc6ab 0x1e2b7878acef931d66d2c496a08d62f21c728b81c49142368bc8b24d612c583a979dab55e8c6d82d095d6e9bad4b5f15a2d458908d9ef10714364ade55a1c428b81d449a5ec78d4211c593d8b6a05166f81489be11e2b395d8c6982d451c0789be979e26c01248b) (l 0x9ff22b65e79bc876de2a2d945757aadb0145abd049e77e1d72ab04a2af412bcdf87091ec24569b051e77e1c245742448d22c54898b2515c0348ab8ae4d222cb46a8b2d16a2b746904af3be2c548b8ae55a93c496b939d5f53c486a9ff22f67ec8ab04a2738012489 0x8d5f34789cdf875c9616e9cbd00577be4db58c115a6f67ed89c4ad21a92b895a0492fbe2dc358009e77e1b945a875d1640179cd976de695e8d6c009166c178def5baf6b21d928b9fee2701489bf8b2cda14c7b9a86e49213c4568535e62a2c734886c8d214d895a 0x5277a7fb9ce876cd664d956c579f26a1d427b4f565aa1d437b4f566293d57894f566ac4589df4f55eae1d457b005e7bc1359de57a6f361d73598650d60017bdf04e27353d498a048d7367cb89b15e6af21c745b8f566f01235de095f7bc237bcd4f55e324db59c 0x115b378013cde8f2d2254ebd560d1ef3d4cab5653b355a1b34798f5162e4f7bce93f55f20c924757a26b51947284ad662a3e459d93f95f40157de57a36b24f78de93de2f40149bd8f522ad2c476a93f5e6a4fd7be57af22a4fd5bc93e6f781347cd831491e0c717b 0x1e27352d4b5a81c85162db58c0091ef80247bd00495f57ebdac8b51ef002bcdf00915f40125ef8ad4de4045bef8b2ce2402457b004afbc257bcd8b50dec0123df41cd058034bcd46cdda62e34bd9fae6b20b42374b4ee261d237b012f37d1b24370d1e7383489be 0x46c90d84569ce5ba72b61c237b015f7be2d735b01ef37d2b456900df7be3db48a00d1e740347df0d1e7352c3489531e958349cde8ff93363c74ab536ad5a2d93574b4de2e2e945d41c944c2479cf93255a82349de8b922762944578b526f208412308e26f42389cd 0x8bb11762ec7bd4b0ed1c2347bc8b2516d4d7c584b5f1162c789b8b5d1722dc45b468a0d62e347d009e77a2dc47b4a4dd2024589d8b1ce26087136091673427bcdf8bb5ef0259bcd8b111ee0c21478648d221c2479004d2262d748b874922c0247cd4e959e023479f 0x93b16f67ec89d4f5eda45789de46c9da10745268f119ec4567bc0516f38124bce8ad1e295fbc9a5fef228078abc11e2af27dc8ab5ff362a2c468b115a2f012347b09e6af10a48134249d211a2935536295a2eb79d09e26fe2b738982dc4d22e745c8b9d16d5fbecd))
(n (l 0x5faf2680137be4e51de22e437b8b922b44789be051e73a2e468b93ade6d3c49584f166292c598a9fae2b27eb89c08def3e5cb78a15e26fa7ec9ad9fb22b64ec69b115a6f04789bc09e26f15d7b9a0115a2c234bdf5ff3a2a3c567b5fef66a4fe79a051e6ad3d5c6a 0x4ace1a81479cf937162c1389bc4211c9a1cb389115a6fe3f469b004a2f15ebd6a4f5316d5d7b898fd1ef20cb124832d15c0457bf4b572260c412583115ee9fcade8310dee4dc78a83051ee1c447b9ff226e9fbade8b70d5e7fc9ae8b90d5d5dbc9a8f115e95c7b9a 0x566f793c598b93b1e292c39ab571e62c0349de0d673792a367893f95f80129cd8b122ae4fe57c93256ad3d7b8a8b1166e2c43798b10e264c978b8310d5d5e7c6a8710d5e0c413787108de1c427987115e63f4579872495d3d5c8b0115f3c01235c01162724fc9be 0x872ce2a7eb8bd04ef3793d8b690516fbd3b457882c515d2c3b694b1ee2a3e489b9fae26c578ace8b2cd665eb9ad4b16e295e7b8993ade724e5bcd9fa67364ecbcd4f12de52c7b5a4b1e6292c895a011e7bd3b495897a6b360b92340522af13c578b0116274015cef 0x4b560ed9fdeab9ffa2ad071536871c96c1358bc9ffa274127bce86e49627f98ce9fee33a2cb36a86dc9152a7956831095d5d7c698b115e62c478a11e37bd2d593a82104950714258b11e2c1249bc8b15e265e78bc86d09a64ec89b93ae26c4579ab8f2de6a3b7589 0x8ad51a41279cf8adce2813579f091a7790a12344b1ecd8128abe8ae4d690b126a871ce2e1972385ba27353c596b0049f3a1b723a9ffa6b53d476900af3be2c735957a71b55e9b6d4b564ee1c92ab4b6acd90a1934871e6ad4c89ab049627a4c769b5ba26b67c989b 0x932d5a21b945605e277a1b748a8b2d5a81249bd535eda859adef8add5a54d7b8c93662b01249cd8b2cd221b72485326d694d8b5c4b66cea1c729b939d6b61c524704915fc1789bf049162c124589531eda61dc27b871cd601358bd876d168127bcf4b1ed18125cdf 0x8750a2e4e756d11e27352d583c4b5e0f12d893c8708960027bcf0056f355e9d6c8b5cd651a79454b2acda2d735a4ad14e8145abc009e73c236abd821c9141459bf872d1661db2bc42c491c019bdf0495b361dc78b0522f361d748b865d15a1942470522f3a1c928b) (l 0x4ad1ce53d9b6c8f5e6b13d798c57af670178cde531ed612b453793b5ef64b55894b164ee1d725953631596fcdbe4b158ee1d92579fe63792c8b364ad21695e7d6c04962f55e8c6a9ff62f21d725b9fee26e5db6ac821c9196e9dbc4ae24d96f9dce5bef73a7fd89c 0x4e2af61d947b46de4d61b9358872cd661db48986d0d621d435b93b566a4b558a81c48d53d596b86d162a4d958c4f161a817bcef535ed659dbcac05e2f38178bcf871de2d3d47ac048da3412369b86088d812367b048da2d2b4937936d6f01789be465148d3b479a 0x97de26c01359b575f1a21c7359871cd6c017bcf04d1e755e9d8c876cd5e1b93470526b354f7b5604d6f34015bde41c548e1d548b4f55e281258ab46514de7db8bc4f15e2a5db89c82c48d4479ace04de7791b79364691c8e1d437c4b0dda917453604e277a5d96ac 0x831c4d53d496a469e49a3e458d004d27801357d935d668458ace575e1b13c475a4655ca24e579d004d6f61b726893def364ed79c4b165a93d45894a51de0235def8f55ef05789cd93b55f15e7b8ca7f6b3a3d459b008d2f4479aef4b161aa7fb9ae4f51e2a5db69c 0x8b522720851230096fbe7fb9ad8b6cd5e3db7bc460949a3fe4bd1166bbd2b3459825c4e21c327b0d5ef78379ade0d22b780137de0de6f3519342786cc9e52d346c53f795a1c347b0d1f37c379acd004def61b3267004ef3519342500d2f7d7ebd8c4f531692b456a 0x82504a0248bcd46c9d600247ef82c851c0127bc4b12d592d4b564a9e560258acd41c90582358bd8b2ce2a2d758c0966b342459bf09627340123de8b4d2f20751368b6ce282358bf86c962a2db58a82c915c0457df8b50d5c012bdf0916f7e4dc7bc8b55ef002457e 0x8b8def64b856a0d22738379abc00df3792d37ab4b51ead2d598b9fe6f3a09512393f5f78378acd4f5662e2d4579004a2753d45794ad24d82389de4649d61192738468a0d92b496a004a7bc0129be8f926f22e458d4ad1e2a095124979e2752b578a4e515624db9bc 0x922714d9b5a9ff66fa2d43894b525ad2d496a8b5cd620c745b82dc4a24c758a5362da92d4c56831de280789bf5be7b352c4956939d5a64e78ac535e958037bde00defbc348abd00d1f780347bd8ff11ec0347bf0df37bc03cdef0d1e6fe0b73498ed11e63b947a) (l 0x46894da2d75ac57f7af15d89ac091eaf54e7c5608d1e723d747c8b0d1e401237d8fb66f22d347b8b4d1f002457c831c91401348b86c8da4025bcd08f37be2b378a09e3378278def824849e2c756b8b9e2f61c25898b1de28278bce004d2300248bc8b5e2f002479d 0x63af2b61b23680922f395f9bde535eef02789ce08d1fbe2e347c8fae734025cdf8fef37a0cb1234b1ed1c1347cf8708d2e3fcbde0048ef11a243500496722d945b9765e2a1d23478748d5e2c759a04d5f7c01259d8b5e2ad5f9bce57a76ae2dc4599f2e2ac2458de 0x53f35ec2348bc5b2262e3c479b008d1ed6fabde82dc4a60b21798b6cd1d6dabbc82dc48d4d9b564b0ee295fcebd0048e794d8a5c4f15a6e0b91238ae4d1d2d398a8fee7795d79ac8b95f361c235b8fad1ed5fbcde009efbe0cb12786c8d691b276a09e2f3c027bce 0x8b9166e2e459c86d11e64c958a4b0ed652c3b798fd2f3a4ec79d57ef5a8234cef5fef6296f8a7b93b15e4235cde8f917353d4b6a93b1e680479ab42cdda12d796a4f52da61c437b04d2f7e2c467b0496f387abcde0491aad2fbc565fef2ad7fbc9a57f35aa4fd89b 0x5e26f01578ab051e2ac1458ab04de2ac1358ab049e2ac12456701e6b34079abd01e6af0078bde01e2f34078acd01e2af40789bd01e26f00578ab011e2ac0278ab009159c0178ab011e26d2c37684a95de20b42684b15da53c576908ef378234bef93adef64fe69b 0xde2af03578ab0d1e2ac279ade09e6b34279abd09e2f78278bcd09e2b78278acd09e2af4278abc09e26f82789bd095e2ac248abc091e2ac2458ab0915eac238abd08de2ac2358ab08d5eac179ade05e6b34179abc05e2f78178ade05e2b34178abd05e2af01789bd 0x1e277bc789cef1e26fbc789bce1e26f3459acde15e6b34578bde15e2f38578bcd15e2af45789bf15e26f4479acd11e6af0478bde11e2f3c478bce11e2f34478acd11e2af44789cf11e26fc4789bd11a6f34459acd1162af4458abc115e2ac4569de1159ef4378abd 0x4e515e12b498a4ace6292b348a4aa25192a89454aa24d928473649d14d91857364615c9918473646114d91835264609cd918253646090d917342645c94d917243642090d90823164205cd908143642048d905341226b37bc78bdef1e2b7bc78abef1e2af3878abcd) (l 0x5b9e7356d89bc5b626b16d89ab5b5e6b16c89ab57f7a695ecd9a57af6695e7d9a575f2695c7b6856de6294b798a52a25593d458b4f515b13d456a4f1162d3c456a4ed66293b578a4ed26293b478a4ed1de13b47684ed16293b45894ed15a93b45694ed159d3a5978 0x8adcda22b578a8ad162a2974568a1d15a1cb78a86e5e2a1b948a86e4a2a1b478a86c9e2a187456861c95a187246861c8da0b978a821c49a07412667f7ab19fcdae67efab19fbcae67b36ad9ebdac5ff7a297ecd9a5fb36297ebd9a5faf6297ebc8a5bde7796e89bd 0x936e6b24d79ac935e2ae4d7569931e6ae4c78ab931d5a64c75689315e2a4b978a92e562a4b957a92dd62a4b756992dd5a24b578a8f122ae3b978a8ed5e2a3b458a8bb5e2a2dc78a8b6de2a2d48ab8b2de2a2c978a8b1e2ae2b978a8ae562a2b948a8add62a2b748a 0x9ff62b27fd8ab9fe62f67ed9ac9fb62f27ed8ac9fb62ae7ed89b9fb22f67ec89b9fae2767e98bd9fa62b67e98ab9f6e6b27db8ac9f6e2727d98bc9f662b27d98ab9f262ae5ed78a979e6b65db9ac975e6b25d78ab9725e2a5c79ab971e2ae5b978a93b5e2a4e79ad 0x4ed62285789cf4f5f2253d7c594ea25620c415787116260c4789872515e0c94578725e2a0c51478715224578bcf877116e0c145797de2715e7d8b008e2701489cf4f51d6a3f48bc8fd22724fb79b04962fe0cb23493eda6e4dc789a7eeb3a7fe8bd9ffa2f27fe8ad 0x4d62713c47594245c8d06351282511600459de005273e1c548b871162d2c37ab4ace66a08412693a62f24e757c93f1f3a4fc9bd97262ad2c398b8724e2e1c948b04e27392c59ab4b15e262c4349932566c2579de53f7a6d2b483493255e4457abc4b5f1662c4359 0x93f9ef93b45794f1ed6928573582d04a62b93599fa6274049cdf5b9e6752b49586bf7b361b947a93a56f65e9bcd04d27bd3d586a8fd1e7a5e98cd97a5b364e96ab04d67be1b935a4b0d62e3f45ce05173bc045cef97fa6f65fc9bd97b26f41357ce93a5f361c9357 0x8b90d70459ade421145a2c534b972de2c234bce9fb22f00134ce8710d6d5e7c8904e26f92c796a04defbe3b479a4e9e5613d8b599fee2fa7fb8bd11e2fbd3c896a05e2b3a4eb7898fada34123bef93ad7361cb35782c44920b44798f2d6262e46bd8b92f364eb589) (l 0x57dfa6812459c08d633a4e759c15ab37a7f98be04967be5e78cd535e6f12e7b4704926fa4e76ab049e6fa7e989b5ba2f3449acde4b1ed5a0c428985d095a1c42898b10da21c424b11e2b7d5d8b6987109652b593a42094da4c778a8b11a6e2e48bc46ca1aa4ec8bc 0x86c8a242469be04a6f7c1279ce8a9cd602456ad0915ab02456cd8b2d15a3e758d4ace0d01237ef4f122ae4d757c0491ead2b495a015f3793d479b8f2562c239cde0566f7e7fc8be9ff26b55eab6d576b1ac23589e08d66f12c496b4ad20d98fdeab8714a2d2d5b3a 0x875ca6e7fb8ad5bde7361c7245872de6a19724685d491a1742460491a6d2c799a8b5e6f12b799a8b551e4125def4a55d192b794a091aaf61923584b2ad1a1d728908da77a2dc78b41c48d90712344b6f1ee2b546a8b1d1ae2cb46957a75aa2b548a4ae25192a7948 0x57af6b21d945b05e2afe1c9458531eda20b128a86dd160159bce0515eac14568e535e5ac0249bd86dd15a0b12894245c9046bdef4209cd509142792d9e2a1db289936d5a10b146804a6fbd0b243811e6f38478abe41c90d94d7c9a872c9244569cd535ee692c9b3a 0x8dab341258cd4b16ce80258cd1e2f37d2c593a9ffa2b02368de4b564f22d73ac5bf7af12d563b4ad19692b468a935daf02368bd04a277e2d789b939d5ad6fbecd00522f96e8bad4b558ea4d75684b558f11a49368b6cda22c85698750a321b428a4f1159d5e9bac 0x48da321842364f626b12945380526f381458de8f566b12b4769048ef350b236708d2f7a3d49ac08df7bd3d7b8c4188d1417bcdf048d6313e7b8c87249612c583b87109620c728904962764e756c5bf3af40279bd4b62d696fbcde8754a2d08153657a2db24d759b 0x4d627a1b735a04d63791c7b35875d2261d74ab82448e002347d876d22a1db47946d1cd60b1147051e6f61d458b8750e2e071236048e2753d5b9a93dda6c58acde871de29164523535f1a61dc78a0495a6d7fdebc4ed5e6812367d05e2f7c1256ad048d9f2172236 0x86d0d691a793604d1f394c7958005337d4ecd9b0051670138bcd9765e301359be86dc96a1d935b875d16e1d735b04d66fc13479e04d27781347df5fefa761d435704d5eae1b548a575e6f25d98ab8764e2e1d948b875ce2e4ed79a86d5e2a1db389051627a1b4368) (l 0x93fa6f55e8bac4f12d691a35269355ef15fde6a0166b34578abe97ade740145ef97f9e753d496b4f522ae3d459c9365ef25d789c875095e1d425b53af6713c478a4acd59d4b79578ee56295d7a8c4f52d6a0b71354f5ed6a3db58c8f6d5e65db68c4f15da19ecdad 0x464dca12d3b6c04df37a3dc7890d1e73d1a342504df7be3d478a93b66b049adef0126b363db78a874d2f21d32898fb56314c785604d37bc01456700516f002379c52de5a13d4c5992dd6692b896a871c9a12c486b93b5e6e5dc8ac005e6ac0157cd93715f24ed579 0x8b6da322cb4578b6d5f20b21248b4def108241646cd5a62e379d46c915e3f4bcd4b56e242379de93b56722b436700499ee1b23798b916752d5b8a0d273bd1a38258f1e2ac0137cf004de711834264a4d1e12b3468004f3be3ec4bd0d5ef3801379e82e44dc1248de 0x93f55ed3c4b678fd1e711b25679f6e26e2d459c82dc4962d468c00495fd2b35798f95e762e579d8b951ee5febcd97b6f34578cde00496f801245993d6f7801245f82d56290645120048d6d2b35890092fbe2db45793f96f8235bef8b6cd662eb47d8b6d1f22db479 0x575eda12d7b5a8bb5e316d7bac8ad56260b2137091e6ae1b23490926b342589de0962b38259ade4a925611927560055efa1d257b4f12d5e1b23675faf6264db89c8fd166e072125011e734057bcd8b54dec237bdf08d6f364db7bc011e6f42357df8b50e2e2d48bc 0x4b4d62e3f45de81d04da4d578b8750de63d478b8b5e2b21b238a86c922a9fdbde09e2afa2d59bc0966f391925370048e242349ef8b90de60b948a4ad24e12b458a4ade6292b795846c9ce12b39584acd62a3f47bd08e26f8238ace86091592b375949cd1592d7b56 0x4b378012cdf0048f3c0123cd428d0480123be831c4920b31240049f3e0c91270049f350834128fd22756d79bc936de2d2a4735935dead2d59ab4b55e24457acd9765ef12945364ade4d96d798c8fd15f55e7c9b4f55e2e3d589c0048d764e97bc8b64dec0458bd 0xd1eae3fd47c8b4e2700347cd830c4900347cf1159efd5f7b6a832cd1e3dc489830d1ee3cb48a0d1e6fa4e98ad0d22af003479c4b0d22d083416424dc4a2c49ab9365e2a0951270048ef40127df0049e7001246781c84920731240049fbc01237f0048efc012cef) (l 0x8d337d7ecdab5fb36260c74894b121aa5c86ab4b12da92a8958579f6b0078bcf46ca5aa0c71294b5326d2d4c59832de292c4b5901e2f3a2c735b01ef3bd4dbc6a9bdf378078def939d5a22b35790d1e6ae2e389d936e2ae3b748a0d22af80479df936e2b17fdeac 0x9273e4d956b87491e62d749b53a316a7fb8ae8b5d2f22c75699fb22702489ef46c916a1c734846c91e207445689d11591b244545c9098237bde46c91a91b246711e277d1c2435937166e4dc78b4b0ddae3f47cd12337be0c779a4ad25594dbc8915b37be4fc79e 0x977be5f79de8b7115e2dc4798309e28078bdf830915e07213687099ee2ed59a8bb66f0569bcd8b0de2a2c378b09e277e1c23485ba32f424568c09e33bc0129bd09159ee2844560915a3424568b8b1d26e2e74898709e2a1c9348824449e4ec5890092f391b4734 0x63f7af13d456b115eaf63ed47d4ade5224d79ab009ef7e2d947b8b1d1ec0134df009e734027cdf08d1f363dc47c0048e762d34798f651e52d39ab8fde77837bcef8f6e26e3d789b0de6af423479d8b4e6f23fdbce8fb51ee4ed56a08e2f362d738b8b64e2e2d548b 0x8b5d5a93b455a576722a0c51278b1cd5e2c9458831c4a12d8c458add1e52b894557626f109273415a77be1d23598748d265ed9ac57f3a6a2ed45c8adcd5e2c745a0916af55e9dbc1e2af7d5fbdce57f36f93c456b8b5e270258abc004a2722d745a8b1d1e67c88ab 0x4b62d155ebcad0916739082716931da2d1824260922f78279bdf8b71628245abc8b24e2e2ec9bd09e2f7e2e59cd8b95e2a2c934741c94d8025cef0096f7a5fe9cd8ad11e61c235800496f13c45798b151e423bcef832c4a22b4489092273c2459cf4f6f2261c2379 0x8b64d212b378a9feeb7a3f947b8fe6f7801239f82e44a23fe49d8b8d2755fabde9fe62ad5eabcd979eb362db79c8b6d66a2e97bd8add66a2db45c935da714c8b698adde6a2e79cd15e7378248cde8b1d62e4c7579571e66a2c958b979e734456ade932d5e95f7cde 0x8b9e26e2e79ad4609d142347cf8b6d1620cb27900926f02348ab8b6e6b22d79ac82c84a60b278a475ecde1db3478b64d1d1824348fdef7879acdf8fa6f340279ef009e73803489c8fb26f401239c008f3be3c98ab9fe6f3413479f539e55d5d8bbc8ba4d5e3e9479) (l 0x8f9e73401237c8acd22a4eb8ad8f9ef363f74be8ff11f23ec89c8fae2722e389c8f911f001237e0048f3a2c73ab08d1f391a2734468a0d15e9cbd8add15d2c8b45 0 0 0 0 0 0 0))
z
z
z
z
z
z)

open T8 in
private def pktPacked : T8 := (n (l 0xbdef57bd6bcd49bc4bcd247c79de24780147cdef25781258579a2378579bbcef8bcd358a457c1358347b457d68bc45781235479c1248247b02342357458979cd79bd0124245747bd479b013424587bde6acd489b1245012347bc6abd7bcd24791247abcd236a357879bc45792347589b457b34789bde123423589bcd6abcbcde 0x79bf235b257958bd589d2348257b368b48bdacef245a69bcabde89bd56ab127b68cd459b357b356a7bce58ac1257479e47ef47895bcd58de234947ce57bc1457568b2456479d127959bc258968bd1458489c147947be58ad589c58bcbcdf47de457e9cde2356689bacde79be024745bc347967bd234b24899bce47cd245969bd 0x89cd249b67bc248a389b047cabdf89be04795789689c268b789c234c57ab4bef4cef468b4bdf134749de0149014549bd123636ab358947cf124b456a27bd36ac69cd9def49cd89bc4bde679b457f57cd348a68de458b147b3579238a478c48bc047b68ad569b45bd7bcf45cd258a27bc279b236b127834bc236c79ce59bd7cde 0x679c289a68ab57be79ac269a567b79ef689d4cde9cef68af8abc5acd37df027b1237347c34de45de579d145978cd017b256a145b7bef456b358b2379289b379b128a234d0457147c47bf68ac13458acd9bdf0137258b78ac248b347d489d2bcd279c1249579c58ab9bef9bcf247d137834bd013513577bdf29bc279d36ad245b 0x5abc127c24cd02793bdf34cd79df014b58cd179d57de59de68ce0245246712bc67cd347a89ad13561489389a134845be1259048912389ade89ac78bd78bc69ab589a468a378a356c345834572789234579cf14bc4bce469babcf37bf24bc078c34896abe345b479f1bcd024825bc349b3459235959cd1589129a7cef125649bf 0x34ef24bd8ace134b179c1368235a47ab15780236359a69cf1268478d128978be27ab0179125a3abd3acdacdf268a02588ade259b56bd9abe46bd045b459e367a239a469d249c357a145c49cf19bc89bf8abd79ab78ad69ad67ad679d578b578a489a478b3789368a346a69ac9acd369b678d0345789d7abc4bcf4568458a2568 0x38ad135a7adeadef8bce36cd49be245c45ce5bce034b89de137b237b8bde4aef49ef49ae45ef45cf57ce459c045c9abd9abc79ae789b68ae67ac67ab678b568a567a48ab467b45694567369a356b278b23682346178b1789078b07890356124c9acf4cdf9cdf27cd123c5abd58ae27de138a0259123b248c247e7acd245d79ad 0x12937be45ab345a56bc459d59acabce58be37cd1346027c125b37bd569a1478467dabef2389237d289c07bc467f378b037b348b012749df369c257d234e05893bcd2569235e5bef24de01360125345c7abd678c569d578d014c6bde68be69de69bf3abc6ade124a145a178c478a568d149b246a24686abf03780357467c49ab) (l 0x23b37ce59ab8abf59ad7abf29de5ade6acf6cdf29bd27ce5ace57ac024929cd 0 0 0 0 0 0 0) z z z z z z)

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

private def initPktList : List Nat := [0x678, 0x1678, 0x2678, 0x3456, 0x3678, 0x689a, 0x78ab, 0x678a]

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
  bindOpt (addLit s (tri 8 9 10) true) fun s =>
  bindOpt (addLit s (tri 9 10 11) false) fun s =>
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
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 8 9 10 (by decide) (by decide)).trans ha.2.2.2.2.2.2.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 9 10 11 (by decide) (by decide)).trans ha.2.2.2.2.2.2.2.2.2)) fun s hs => ?_
    exact buildInit_sound hp hm initPktList s hs
  unfold initState
  cases h : rawInit with
  | none => rw [h] at hraw; exact hraw.elim
  | some s' => rw [h] at hraw; exact hraw

open T8 in private def ml0 : T8 := (n
(n (l 0x150685fc0785b 0xc2e3d6c84209a5ecc0a31 0x85468ca438f5b22811897b30205421061 0x844a438f5b2290af8151165fc21020 0xe3d6c98f2be04c46a2d 0x46e18c30815084734ae181 0x3465211d8a411a05401858 0x844d186571eb64308df) (l 0x2d8340b205407b0d 0x71e054079912ff18215444 0x3470a96c236 0xa80f068646229ed52edd5b68540ac57119980 0x1501e0d0c897f8c11156c237552a5c8bb75 0xa84288a8ddc6948884a5404ab501a19412181 0xe3c0a8343225fe3044546ee34a444252aa5c8bb748bea951980901abb032856 0x1e644bfb8d88445e2faa546608401980) (l 0x2a03c1a19171aaee27981 0x38f02a03cc8ad846e75d09b8d3022995d024044a94beacd 0xe3c0a80f068646302d846e8c51d2a929110cc0a97 0x3c1a237302e14328a657517d52808 0x1a1912fe8dd54c4304808401116 0x68644bfa3755310cc0b850caaea2faa501228966021 0x2a645c69487121915b82489ea9450009 0x3cc897f5b0e362198004200c8baa5) (l 0x54078343225fe304455b08dd1d2a91bb10cc0008 0xa8423225fd6c237474aa6219800c651004b8b 0x2a108c8c605b08e8a49800c60248d8dd 0x2a03c1a1918c11156c2373aeaa4c0b75 0x1c781501e0d0c897f5b08dd09b8d552525c29818bea9404c4f 0x1c781501e0d0c897f88ab611ba1371aaa4a4b8530317d52809 0x38f02a03c2c0343231821523a 0x71e054078580686463042a) (l 0x1501e0d20e9cd 0x1694748cdb82a8 0x38f3228e91b0a7 0x1531652109b758be024bd803 0x71e62c6ea1301201d1815e 0x1c781508462ca40dd30284dbab878be02410061 0xe3c07c60856604f6aa904200c8d863 0x1c798b29060432a135b28c804821) (l 0x1c79a38c088154b56 0x54211810c618404b57 0x71e03c2c034347180c0ad542037831808 0xa9a314c37c04803 0x38f347180c08655aad6954a20 0x38f02a03c2c034323180a4181 0x6818c2b11a 0x38f02a33cc8ad55b2aa004803) (l 0x71e03cc897f1ba600319fe88600c10ad7 0xd297f0c2b55ab8032b91149a0ed 0x38f2fe68e302d50aed6954a20 0xe3c0a80f0b00d0c8c2b2906016a2a8 0x71e0540785806864630148 0xe3c0a80f2ff0aca4a3614c6041080322e14d09b57 0x71e0540785a347182159495b22991918104200c8bb56 0xe3c0a85a068684bf94914c60404ad5) (l 0x38f02a0d0c5b855b2299baa3230202475a138baa9510862 0x71e054213855b219404a1354a01c8d9fd88a3a4f6a30 0xa98b01284d18003 0x71e0540785806864630236 0xe3c0a80f0b00d0c8c60 0xe3c0797f8c2b40c006304200ca4935 0x38f01e5fcd1c6146eaf8c00630c2084018ed1143740faa9 0x1c781501e1601a19146e6008d808))
(n (l 0x1a531e5fe30a375a018c04821 0x71e054d297f8c28dc7581100e2354b857 0x1c7815085184f6809116a5c2b0a4 0x38f02a108d09a531e5fe30a370123ac0880755233446a97 0xa834342694c797f8c28dd5f1800c2024f7b89 0x1c78158c2184049ef52e22874803 0x71e054211a52ff184f686152e024af02057606c521cd 0xe810) (l 0x1881c 0x6a09d 0xbb09d 0xf812 0x6b09f 0xbc09f 0x10814 0x13820) (l 0x1d834 0x1a820 0x21834 0x3e035 0x45043 0x6c0a1 0x730a1 0x730d9) (l 0xbd0a1 0x9f8e6 0x3105b 0x3205b 0x32063 0x46085 0x47085 0x4708d) (l 0x8c117 0x8d10d 0x8d117 0xba171 0xf11df 0x98916 0x8b8ce 0x6d0a3) (l 0x980a3 0x32047 0x47047 0x63047 0xc197e 0x99918 0x6e0a5 0x750dd) (l 0xbf0a5 0xc617f 0xa18ea 0xa1932 0xc6133 0x9391a 0x9a91a 0xc7974) (l 0x760a7 0x760df 0x9a0a7 0xc00a7 0xc7181 0x9a8ec 0xa28ec 0xa2934))
(n (l 0xc7135 0xc8183 0x141275 0xd0183 0xd1183 0x1081f1 0x149275 0x14a275) (l 0xd9183 0x111221 0x1532a5 0xd0191 0xd2191 0x1071ff 0x1091ff 0x149283) (l 0x14b283 0x1101ff 0x112221 0x1542a5 0x1a2341 0x1fd3f7 0xd91a1 0x11020f) (l 0x152293 0xd29a2 0x109a10 0x14ba94 0x111a00 0x112a00 0x153a84 0x154a84) (l 0x11ba00 0x11ca00 0x11ca36 0x15eaba 0xd1149 0x108149 0x198149 0x112213) (l 0x11ca24 0x11ea24 0x15eaa8 0x160aa8 0x11ea3a 0x160abe 0x16bad4 0x4f849) (l 0x3423827 0x5084b 0x52855 0x5385d 0x6944ea3b 0x6944eabf 0x11e89d 0x16089d) (l 0x8944ead7 0xb644ea39 0xe344eabd 0x5251e8d5 0x525608d5 0x5246aad7 0x3c23827 0x5084d))
(n (l 0x4d40f88d 0x51851 0x4d447825 0x52857 0x5385f 0x6951d89f 0x6955f89f 0x11e89f) (l 0x16089f 0x8956b89f 0xe2d5489f 0xe355e89f 0x5251e8d7 0x5256b8d7 0x525c58d7 0x18c10927) (l 0x849a88d 0x51853 0xb043e931 0x19413927 0x4d447827 0x52859 0x8f499883 0x53861) (l 0x69450a3b 0x69450abf 0x69450b5b 0x11e8a1 0x1608a1 0x89450ad7 0xaa5c58a1 0xb6450a39) (l 0xe3450abd 0x525608d9 0x5246cad7 0x525c58d9 0x5285b 0x53863 0x11e8a3 0x1608a3) (l 0x8dc23983 0x60d5d847 0x6851d847 0x11dc4a93 0x53865 0x4d51e88f 0x23d60935 0x31d6b945) (l 0x6856ca3b 0x6951d8a5 0x6955f8a5 0x695ad8a5 0x696088a5 0x84db88a5 0x84e138a5 0xe254b8a5) (l 0x11e8a5 0x1608a5 0x8956b8a5 0xe2d548a5 0x2956ca39 0xdd51c8a5 0x10ad1c8a5 0xe3452abd))
(n (l 0x5251e8dd 0x5256b8dd 0x525c58dd 0x69453a3b 0x69453abf 0x69453b5b 0x69453c11 0x29d4bb89) (l 0x11e8a7 0x1608a7 0x29d12ad7 0x29d54b8b 0x29d6ca39 0x29dbaa39 0x29dc6abd 0x5246fad7) (l 0xe3ca2ad7 0x6956ca3b 0x695baa3b 0x695c6abf 0x6962eb5b 0xe3d09ad5 0x117d09b71 0x1185c4a97) (l 0x16ca3d 0x1baa3d 0x215a3d 0x1c6ac1 0x22eb5d 0xe3d12ad7 0x118554b8b 0xe3d6ca39) (l 0x1185c6abd 0xe3ca4ad7 0x1185c5949 0xe3e30ad7 0xc0d810 0x83b031 0x2840031 0x27818848) (l 0x1f00302b 0x20806031 0x16007033 0x1800d033 0x16817812 0x1901202f 0x3841033 0x2280d033) (l 0x28026033 0x2300f02f 0x28817850 0x904702f 0x9047033 0xbc52056 0x2902b033 0x2981785e) (l 0x2981985e 0x1901a826 0x9847035 0x16052035 0x2981a860 0x45c73035 0x9c878e6 0x4641d8e6))
(n (l 0x4bcaf014 0x4bccd0b4 0x2e89799c 0x518c6 0x510518c4 0xc1968 0xc8968 0x33cd0968) (l 0x45cd9968 0x69474968 0x98968 0x168c897e 0x1685197e 0x168bf131 0x2f09899c 0x60031131) (l 0x3109899e 0x8848b9d6 0x62d1c9d6 0xa948ba5a 0x77d2d2cf 0x62d2d2bd 0x46c238ea 0x4ccd10dc) (l 0x3789a9a2 0x8d8c01ff 0x8d8c020f 0x8d8c0145 0x6015d145 0xb40f7145 0xb60a2a32 0xe1139145) (l 0xe30a2ab6 0x515c72cc 0x1180a2b80 0x6cd1ea12 0x8856ba94 0x6cd60a96 0x8854b2d7 0xa596ca35) (l 0xe3d67b30 0xe35992b9 0x1185c1be6 0xaa51b2d8 0x5256c236 0x8d9a2b74 0x5251b374 0xd155d38c) (l 0xae8a4b8c 0xd15c72d0 0x525c72d0 0x1111fdad0 0x1181fdb84 0x1180a4b84 0xb611d2c1 0xdd11d38b) (l 0xdcdc62be 0xd75c72d4 0x10a91d441 0x10a91d45b 0xafa21429 0xafa2145b 0xd6a2e429 0xd6a20c5c))
(n (l 0xb522245b 0x1179b8441 0x118214b88 0x1500182f 0x2700182f 0x4e994 0x27804835 0x3c4f03b) (l 0x2780d843 0x27823825 0x4f950 0x4f95a 0x4bc3b996 0x4cccb081 0x4f996 0x8944fa2a) (l 0x28023827 0x36023827 0x644ae035 0x57045935 0x5095c 0x50964 0x5e8c8835 0x5e899883) (l 0x5e89a88b 0x4cc41998 0x22c9a998 0x50998 0x8f4979e8 0x89450a06 0x89450a2c 0xb0497a4e) (l 0xaa450ab0 0xaa450ac6 0xd1450b7a 0x5789a88d 0x5195e 0x51966 0x5199a 0x7311e931) (l 0x52968 0x644bf047 0x6842397e 0x5f847935 0x1949399c 0x23c9a99c 0x5299c 0x894529d6) (l 0x7b0239ff 0x83c239ec 0x8f4999ec 0x8f4a19ec 0x895050a5 0x83d18047 0x895180a5 0x11d49a70) (l 0x4cd60a70 0xb5ca1a70 0xaa55a0a5 0xb5ca1ab4 0xaa5650a5 0xe2d86143 0xd1452b7e 0x5399e))
(n (l 0x4d4f723d 0x7b91e945 0x89453a0c 0x89453a32 0x4d560a72 0xb5d39145 0xaa453ab6 0xb5ca2ab6) (l 0xb3053aa9 0xe2d87145 0x29da2b80 0x11ea10 0x160a94 0x8956ba94 0xb651ca94 0xae909ad5) (l 0xae912ad7 0x5256baba 0x6955fad0 0x160ad0 0x1aeb30 0xaa5c5b30 0xe355eb30 0x84db8b56) (l 0xd59c4a97 0x895ab373 0xaa5c5b56 0x525c5b56 0x695adb6c 0xdb1c4a97 0xdb154b8b 0xe355eb6c) (l 0xdb0a4b8b 0x695adb84 0x1aeb84 0x895b9b84 0xdd5c2239 0x525b9b84 0x110d5ebe6 0x69611411) (l 0x209c3a 0x8961d429 0xaa62a441 0x10ae2a239 0x115221abd 0xe3d6bb5a 0x117e08373 0x1185c5c10) (l 0x1185c5c26 0x38f02a0d0d09a52d31851b9ed46260453009 0xe3c07c6146eb30c08a600657076a3a 0x38f01e1601a1a52fe68ccec6146c194c0808 0x152fe298c080946006d09c0d 0x1c781501e1601a191 0xe3c0a80f0b00d230a30 0x54214610122916a06557e3a42b38d) (l 0xe3c0a80f0b00d230809148b5032820 0x38f02a1681a4614628dc048a60423b5c61a5 0x1c78588c2024522d40ca0855e9ed22801cf7824 0x1c781501e1601a4610122916a065 0x340ac6ccd10de 0xe3c0a80f0b00d230809 0x237006b2876981476728d1865 0x8c284d660a7)))
open T8 in private def ml1 : T8 := (n
(n (l 0xe3e30a131da6c95f88f 0x71f185098de3648f476abf 0x472b28d28a5 0x1c781501e1601a461 0x5857e0848b863366e35681a3 0x38f01e1602d46057eb6001aca2e2230311b2 0x150b0b611ca30 0x158c0afd1b82182245c010091d6134311b3) (l 0x555f80947a2f1c6931 0x1c781501e1601a2bf5b008608917 0x38f5520bceb864 0x71e8e5c688c0ae02c478dd 0xe3c2c05a068afd6c23904245817b8d88a2302b824 0x15fb8d04a1946a00b 0xd9b8d04a194d12bd 0xe3c0a85a19eafd1ca372606cc03aa91083adc6c4511815c12865) (l 0xe3c0aabf4720243188c26a7bdc6803 0x71e054c846057eb60048650c62309a87c3de06c5e2bc 0x54048650c663cf7ac071a0080dabd 0x49b3004158cd0dc 0x38f02a168211908c0afd6c2310401948b88c 0x38f0b4afd6c23701246c46b8d006bb1d11a3 0x71f1815fad6236194d99a5 0x38f5ac1949aac1) (l 0x1c78150b433d5fa3946e080420652606cc8a2a93d9115c688c 0xe3c0a80f0b00d15fad8 0x1c78150b00d2302d93fce251d820 0x46033804c46117660ae1c3934 0x1c781501e1601a2bf 0x38f02b180d1ad9290375ab22588a298018561788408d809 0x1c7abe5b2522228032f622c3ea31 0x71e05407858068b6598065) (l 0xe3c0a80f0b00d16cb30 0x38f01e1601a4603470ac018084608946e8de0c67b9c3981 0xe3c07858068642301a334ae356c8030108c0bfa25290c35958de 0x17f0aa525ad2a8 0x71f180d1ad93fc00d170a20a8149072ba44a46c31877 0x321181c6b86 0xe3c0a80f0b00d16c803 0x1c7858346b659880944a0283e8840ae379ab38b) (l 0x7d52ca9474020 0x71e1601a460346695c6ad9662025128650141f44217f8bae25c2825 0x1e695c687d08e45d4b2a5 0x68c0485f2fe084a415a 0xe3c2d1828c0695c6ad9662025128a60160188b87c 0xe3c0a80f0b00d16cb5a 0x57c7f84717f46d13a08180 0x1c781501e1601a2d9) (l 0x1501e0d1b39cd 0x1602d0348c0af9abb5a47615d6836c 0x1b3426002a003 0x1e0d1c6a373421915282289e72851008 0x71e05407858069115ab81b 0x33d1b9a1042184f79ca 0x71e05407858069115ab9a1 0x1c781501e1601a445) (l 0x38f01e0d452ad8 0x1c78355b28d8d1abe44adc9188de88a46c01948 0x2ae3c07858 0x1c791b06a8f22a17e3d1111520ba 0x71eb64bf064 0x1c791b5b2a94c0330 0x38f01e1642111b06ab65182a5 0x71e03e3011b06a8c15240c46cd580da2c1b889515221))
(n (l 0xe3c078598c00d56caa42fc880d1ad6 0x1c784d8c00d46f2671b24b9672d7 0x71e03c2cc602360d56caa42fc7b1100dc 0x71e03c2cc6008446c1aad9 0x1e1648d8355b05f91d38b 0xf0b31802111b06ab60bf23a 0xb611da38 0x1c780f0b31801a8dc472b58d219f) (l 0x1c780f0b31802111b06aa95c50c70ca8454ab8c 0xf06a8ecd288e 0x1c780f0b31802111b06a370bf2a5 0x4d042cc47688d 0xe3c07c6008446c1aa251d88f4f6212 0xe3c078598c01088d835 0x38f02a03c8d834660e34bf0dd 0x150b68ecd2809) (l 0xe3c0a80f8c046c1a330 0x8c08ecd189f 0x3c2cc600688ec2d1496ae68076abe 0x2786b00900e23c05021 0x38f02a03e300422361691bad84722786b2bf 0x71e05407c6008446d1d85a 0xa80f0b20d02d9ed 0x71e056300422360d02db0c3d88056b09e422234760d61d62115f9b247a351b6802) (l 0x71e05407c6008446c2dad611a3b07588457e6c91e803 0x71e46d861ec5ac22c4211922e06c24aa5 0x38f0ca5f9861ec5b08e4462bf71a3586a1710120bc99080 0x1c781501f1802111b476b604f1a3 0x71e05407c6008446d1dad8 0x19959cb65c69a4 0x2609c52010 0x1f144284d238d5284c00e1b2) (l 0xa16b4b64a8b8f 0x4285ad11b3660956cb8f 0x407c1083507609c0884d3c699dc69a4038b66300630ca364991b2 0x1021076044f1abc33065899224 0x424c90fa24 0x102107620c0884d4ceb00d22d88c0520319b2 0x407c1083b1060442691b4ce095c69a45b1180d105b 0x40541a83b04e20c8181109a5d533ac057eb61c7a258c036108b6d13c7b8981b2) (l 0x80f8060101641d82710640c0884d2365d4f1a6704ae34d201c 0x101f07609c418112366955f23b 0x10211440ec4185702246cd2a3a5b084ca8a36 0x80f8211440ec1388314815c088a004ae34d2c60 0x101f00c0202c83b04e20c8185702228012b8d 0x103b04e1348d975718b6112c60 0x10210140ec138830221348d97504ae30d22d8 0x20d5ead98c221057a94) (l 0x100400c0200500e 0x203e0180400a01e09c2683b 0xf04ee30d208f 0x7c1a80f04e28021083 0x6a03c1384226ae34d2059 0xf04e5146e2d7 0x3c139fd71b18569865 0x3c13935553185c7865) (l 0x3501e09c2118d26ae302cad8 0x782726ab651d865 0x782719e3b5c61a5 0x10fd01e11c878591062e5c6ad8 0x3c238595b28ed9838f 0x54078473ae16441b8d5b28ecce11b 0x260540784721e164418b95b23a91d38f 0x7847106b60bf11b))
(n (l 0x3c238595b06cdc7ac1 0x2a03c2390f0b220dc62d8 0x3501e11c87859106e316c9a4 0x1fa11c2ca3a442dd55f84915f185c4239 0x3501e11c2c8eb266e356c11b 0x1a80a01e030478470b2209c6ad8 0xd40780c11e11c2c8825b246c6e460 0xd40500f01823c2381821e1644138d) (l 0xf0b24cd6c2c1 0x3c478470b246542c61442a944638f 0x1e030478470b2209c62d8 0x1e11c2c9337188f08d9a4 0x4798d5b22315ea70 0x2668f110b714770e9c20dc 0x201e1846e99d5b26cc8da3b 0xd4078a519eb65c62be) (l 0x100400c0200500c 0x3501e03423ad90b3181c791b 0x78475b2165c79a4 0x1e03423b8d0b31848dabf 0x1a80f01a11dc6a3c0b3185c711b 0x3f40780d08ee342cc6144a80542ad35aa3703b97f 0x40100300801411dc6ad9 0x6a03c23b8c0b28f23011b) (l 0xd4078477181656c460 0xf01a11dc60595b00d48d882 0x100400c02005047 0xa83501e03412858 0x1ab8d8c05e910388 0x6a1191e38d71d1851c0dc1bc23c3babf 0x80f80606a03c0684604ab65c6b8e 0x6a03c8d8250b21096cb8f) (l 0x420d43e80f01a46cba8250b2b65c6460 0x78595b24d413a3b 0xd425ad833109ca4117 0x6a03c0691b2ea0956c46171823c329a4 0x1185c638b 0x20080180400a 0x10040fa71405ad90c2b0052c6059eb251223b 0x547e80f5b211dc68590928e16a87734a5f90d9e3) (l 0xd40580f01a8f023b8d0b31816b9a5 0x802006010b6423b8d 0x206a3f405ad90c2e32308a5 0x40d47e80b5b211dc6461 0x100400c0216c847 0x42b648d84d47060046a21 0xd4f1b8d097184d287771c601102ba 0x406c9a076) (l 0x3c06b8d0b2afcce17f 0x100400c0216cb8d 0x7b8c0b237047935 0x71868d6baba 0x20420d47e80b5b246cf1b8c0b206e309a5 0x101506a3f40780d5b0e3424847 0x7ad80b3184d197f 0x1506a03d6c058) (l 0x401003008 0x6b8dc236e38f6047 0x84049df34ae343297f0a6b3cc595a 0x108095b245d1d38d8c202c47a21 0x1f0420242c08d 0x1804ad922e695c6b8e8c22300588f 0x6012b648b9a371ae3a3085a11802c9aad6 0x11e11771b1856ba21))
(n (l 0x54078340b23716b97f 0x108093fab4cbf2ba 0x2a0251e11771ab5c2d221 0x300f3beafa302d759ea4412aba 0x540783471f184f617f 0x54108095b20d1c7c61 0x2a03c1a1170b23723017f 0x21012b64f191b34ae35c78a08c05f96b08f) (l 0x1804ad934ae3230ad32f815847065 0x34ae316b8a7 0x54078347181646e17f 0x54108095b20d08ba3a718164bf2d6 0x34ae316b89f 0x2a084049a5718b5c9a85b 0xf806012b641a1a5 0x420256c91757ee356b38e) (l 0x2a08404ad908446d1db8f 0xf806012b641a38d 0x256c917476e3029864 0xa821012b648b9a457a5f8479b3 0x476dd51029544a15e308dd 0x1804ad947623dbaac10fa6c42c9a3 0x150420256c917476e309a85b 0x203e01804ad9) (l 0xa82101206d6c035 0x420256c03434a055c608f 0x2a0256c034346e304723a 0x150420256c0342368ed5fb8d 0x100a821012b608b9a426a63dc79a3 0x802006 0x1c04835 0x711e3b4d2b8d8c21ec2f935) (l 0x8f0b03b4d197f016e3630857 0x10d2ad30a23a54a15a 0x12b64122212b46048b853 0x1d6ca3b2fe1ec2b1a3 0x256c81511e085c708c476e308bad6 0x400eb640a88f042e384623b321185c617f 0x16c88f1188ecc846157a15cd1a38 0x4788edb8c6101615cd1a71) (l 0x48345b223c1088c47664230b8c01615c179a3 0x5b223c4646157a02c2b8dd 0x7012b64478211188ed5f9905aee34058df 0x48211bc5f83d856 0xd16c88f0b43b55ca70 0x70120845108d 0x480f0680540688f0b2231c6c61 0x1c078345b2054478210b23b6301a5) (l 0xf88f04023230b8d 0x400eb6447820119184289a5 0x7c0382011b184d2b8d470e395d2b5 0x8c26955a0a5 0xf8075b20548d8c54745f8c0221 0x1c048150f669405178 0x34ae316b8a5 0x68dc62205aa15e210dd) (l 0x7c0380901eb640a88f040236309a5 0x1f11b1854a8ed 0xf80701203d6c81511e08046c61 0x8c0b5d4b8a5 0x3e78c31c605aeb3d4baba 0x3eb64f188d476e25678a5 0xf80701203d6c81511e08046b8d 0xb66302950ae6091d97f))
(n (l 0x2008b640a88f 0x1c0481b043185c68621d2ad86eb88 0x980934a290bf056 0x400e0544746134ae34bf05a 0xd1b8c2fe1682b80b 0xcf34ae30bf064 0x8022d902a086309a5 0x48510c868863024) (l 0x86ccbf056 0x16c93547602c12865 0x4791851d8250ca68db8a73 0x20075b2054474614766415e80a04a5f88b065 0x481504318005b8d34a310328510b43a4efb8e 0x80256c81511d181c69a51885f8c0024 0x100481511d180059a3188191ad024 0x2460016e34d18df0b4094a2b8e) (l 0x400eb6410c60348194bf9a3 0x1c1a01526a7f48d8218c0094d299f188e3432b8e 0x380f068b640a8eb014e3c6e17f 0x2008b640a821 0x200702a23874c6171a194d297e 0x7d6c88e8c2e34319a4 0xed56ce256938e 0x40120d16c81526a08074c61718194d199f0164548b97f) (l 0xf80f068054f18208c0e343180b34667c8b97f 0xb649a9e38c0601ad2ba 0x2611c8dc6071a68cbf85b 0x200f5b20523038d 0x8022d9 0x1c04ad802b184d2b8d0ae5f85105a 0x7012b600ac6134ae302d021 0x20075b0056309a5) (l 0x901eb600a80d8c2afd1cb8d 0x11855fb8f0ca83405825 0xf01b185c785952a84c7688f 0x20075b00563085a 0x11846e1ec71eb484788c 0x26b600a38e 0x4d6c0148c016dc69a3 0x1004) (l 0x10155b3185c6821 0x8c26955b0a7 0x8db8e2923b16aaba 0x10155b3185c69a3 0x202ab6630b8d 0xd005c61576884b316946c135ba915 0x805ad98c268cbf8560c4374452bb442604b3065 0x80aad9718168d18bc0401f06eaba) (l 0x202ab663097f26a884f6a3722a59cf7345 0x80ac617183b4bf9fd34aa54319800c2314ff224 0x40556cc61040524269154426cd18981 0x805ad97185f83282144a0bc24935 0x10155b31842d1a3 0x40556cb8c344374510210c445c8a9b3 0x256cc617188ec6e85604237d101b2 0x10155b31842d17f) (l 0x40556cc61 0x80ac6034645cbf859 0x3116b8a3 0x201668cd296959e29e2ea9670e2894a1dd 0x100b042e342d23a70a1956b8dc 0x1205405b890c85206ea95 0x40556c82134a45032ad6 0x78155b3180322d6))
(n (l 0x80aa3c3460842d23b1bce15c4acf1486008b9dd 0x202ab64d1821 0x78153461696bb8f 0xd80b8c068c1005a5aeb3ccf8ec 0x1371ab5c5e0a3 0x202ab64d185a 0x20163756b916 0x40541088d) (l 0x80aad9 0x40563085a0428f51aa216b6b446f08f 0x3c0a80d8c21686eb8f 0x202b1842d021 0x80ac610b468dc7b8d 0x40563085a 0x1185381ec78423d058ed 0x1015) (l 0x51855f8dd0244d16bb8d 0x28c2e396c8ed 0xa3088b0b668dc68dd 0xa30b8e 0x8f8c2e3d6c8ed 0xa4615b016d5fb8d 0xa46171eb602d8ed 0x1461) (l 0x96c85a 0x416dc723a 0x12d971c1414b1a3 0x2 0x68c5317f71cad95d2a946406c8a958 0x5b211c4638e574aa48dab4 0x68c5317f00ce395b2ba5528c80d958 0x19f04277d67ab5186e262780f) (l 0x5b28e876847008e363001a26a78cefb8e 0xd18210c2604a415c 0x2d94743b44782171818518aba 0x5b268c3288f2d2231c62250365706d2ba 0x2d2d947422823804 0x299c68611cf184c09581440554a852 0x5b28e84506511e5a402b8d034e395d461 0x68c028613c6b3ca40dd71203031821) (l 0x11d0ed71a06e30ab630202431ab5 0x5b267d1897b574520c5c5b01317c61a13 0x2d94743b4478c714ce300d11b462884bdaba 0x5a5b28e845047 0x2a5fdc780f 0x2d2d9346119c69810ec4d4ce8210c21888bc61 0xd184630208430aba0c477e3038e 0xb4119c6b753020c89a9fd0425fd5d0631bcd6a08004) (l 0xb46947681371a4d4108632ba37a0641000a07874c61 0x2d2d9474e34c081a1ce29c8bc61 0xd299f08ce354099d04229c260043bf1815d38e 0x34a119c68a71be130efc6052aadcaf38e 0x2fe0381395c 0x1696ca3a114e34c081a 0x2d2d9474229c6981 0x16c9808c24d4feaba) (l 0x33e119c6c610ec4d4bd1760b29c954ad7 0xb4b64cfb8d0ca2823003226aaedc7027 0x5a5b28e84538d 0x68c0a98157657030948 0x5b268c0a81a19e6055d80f2b816110865 0xb651d0157180686798157603cb4ad6 0x5b28e8cfb8c0644d407a2146e5103197f3da30cae021 0x11e00f46e5fdb6a4f))
(n (l 0x1696c9a51dae30191351d660013ad6 0xcfb8c26a60013a36 0x2d2d947422a3081a 0xa86001e16004033 0x5a3471815f8a411c9cc32877 0xb4b651d08a 0xb4b651d01a8c203c5d38d14c1616b0ed 0x16ca3a8c2039c6ab62fe5ec76ab44022316b08f) (l 0x5a5b28e8c0c61 0x5b268dc78596b40cc2b8dd 0x2d2d9474604070ed5ac8840f826 0x302e356ba25 0x16ca3a11606a3038d01c3b51238e04c5206e858 0xb4b651d181 0x2d2d94743b5c6c61 0x2d2d94743b5c680f) (l 0x1a38c0b58bfad50b2d6954a20 0xb64c006157c576309a144a03910858 0x16c9a53003b55f4615761311280e44216446026 0xb4b651d0ed 0xd19a51161849a08d71b1856b8a5 0xec02ab3dc4820 0x5a5b28e9c680f 0x6944680e1d68dc5001f) (l 0xb4b651d38d 0x2d93002355dc614422902c97f 0x1696ca3a 0x2d9476e356b19d 0xb3c6fa9401014c530d8 0x2d9476375121a216d181102cf5a6e14132ea140660c088a0c42894a008 0x2d94763acb4a2416cdfc0f809 0x16ca3b6ea3acb4a2489e014100a7) (l 0x5b2e3518ab517837c5315f 0x16ca3b71a1616b8a5 0x5b28ecc09a3 0x2d9476dd45100f1403acc0a245a6376302cf03e098b4a9470a1889a99d 0xb651db7514804d120dd1be0143199d 0xb5c328d470a89476823 0x1696cb890b0b5c521808c0371c2a25 0x1696cb890b0291678dc70a89031808) (l 0xb4b65c6858 0xb4b65c6ad6 0x8edba8a2528e156786204e06819004 0xb4b65c6981 0xb4b65c6c61 0xb651db8d14804c510dd3440386ca943380848d9330c62350f2cf 0xb4b65c68dd 0x5ae1946a38526008476809) (l 0x5a5b2e340400f 0x16b86570a03912935 0xb5dc28a044a45c3b033 0x1c28a05a67f40d033 0x5a0b2361c2acf260a5819004 0x1696cb8d 0x5801e6ccd10df008054298d8 0x621bea5404865) (l 0x1b3174020b899c 0x16ca3b718160078eb5ac37431388 0x57b185c498f14036412033 0x2d9476af406c611be8e0c780503ea403099d 0xaf405c611ba1886fb8947063c04865 0x5a5b21600788c5ac37431804 0xb651d858016232309b31ba18c02a95 0x2d2d91db184d99a3422a541a062))
(n (l 0xb4b642c00f36637031808 0x23c477184d1a110c6e89b8a73 0x5b28ed1280f5ae1880417122e9cc5d0dd 0x2d2d90b0894078ed5ae1846f2716ea88160c61 0x1696c85844a03c462cf 0x5a5b21600788c8c26cc318dc 0x5b28ec46862 0x16ca3b57a16007461366194c7862) (l 0xb4b642c225 0x5a5b216007862 0xaecbd84d 0x8dc2697b 0x2103b810 0x6943b8e7 0x28827077 0x2903b854) (l 0x8847077 0xa5c73877 0x35073877 0x3c75883 0x37c3081b 0x1853981b 0x6040d861 0x6cf7861) (l 0x2704581b 0xb44269e9 0xdb4269e9 0x134f4a02 0x108c269e9 0x8ec57999 0xe25458af 0xd5cbd84d) (l 0xb2b5407a13 0xb6516951 0xdd4a8a2d 0xe3558951 0xac621951 0x1034bd84d 0x3d1895d 0x3cae976) (l 0x3d5a95d 0x3cae952 0x3d659cb 0x3ce59e4 0x3804 0x3dbfa4f 0x3e27aeb 0x24cd8b5) (l 0x24abb4f 0x3506181b 0x410080f7 0x25649c5 0x24e2c1b 0xb1e229bf 0xe3cdfac7 0x117db19bf) (l 0x24abc05 0x2429bc1 0x2524b7d 0x1185bda43 0x1175a6951 0x116457b27 0x115426b09 0x2524c33)))
open T8 in private def ml2 : T8 := (n
(n (l 0x1640797f 0x542d809 0x164079ed 0x1640784e 0x780a 0x16407a71 0x16407b0d 0x1640784a) (l 0x16407bc3 0x783b 0xd810 0x3cce8bb 0x3d058bb 0x4e02f 0x2700487d 0x8404822) (l 0x2a02f 0x3d478bb 0xcc46c84d 0x365f384d 0x1640785c 0x164078dd 0x3650884d 0x68c268d9) (l 0xa546c84d 0x2684a 0xe1426a6d 0x134ca17b 0x10ec26a6d 0x3c32827 0x3c6a0bb 0x3c4e083) (l 0x3cc6883 0x5528809 0x2572c4d 0x2559957 0x2f86c84d 0x2d9476880531b31be678048a5 0xb4b642c00f 0x3c0a38f8c0b60d19b2) (l 0x3c0a38f8c08c51d1cb 0x8dad80c2ae8e52a5 0xf028e3e302d83461847385b 0x1188a547457db838b 0x28e3d6ca21 0x1e051c7c60 0x148c216cd1b8b 0x71f1856c8dd) (l 0xa38f8c2b603b97f46f0a8bd05b 0x1471f1856c2d1 0x3c0a38f 0x28e38e52d8 0x51baa205aa16c3ba13 0x3c0a1b20b6045b9a71 0x145ae16c42811 0xf028b5c2d8e7267185c6a3a) (l 0x1e050d905b 0x7814 0x785908e8f16ca35 0x3c2d9b35b268cb8a3b 0x785908ee3dc69a41d66cc1a8d4 0x1e9c15f9a5 0x3c2d847 0x3c2db8f))
(n (l 0x40262fc9c02684b3009c9e211b71d184d2abe1048e95489d 0xf0b7185c688d034b5d51abb 0x1383c20960853911b8c2691c62204782086c08d 0x785b 0x7b0c4e82391dc60 0x4d4f623d 0x78eb11cb6230859 0x78ed) (l 0xf 0x2f06f809 0x2c2d9 0x1608da3b 0x5847418410b8c 0x58474184041ca 0x231474dc0aeaa8 0x58236378042cb) (l 0x1611d2ca 0x1611d009 0x58 0xa5 0x10f14087d6a8eb88ac2598833 0x11a04c2810fad51d711598b0d 0x43d089e9581114d888357a2ee0884d 0x11a04c5711db8f) (l 0x8d38e576e35c48dd 0x234098b323b71caed5fb8d 0x8d0a01d69c1c2a97 0x11a04c2811db710b468d08b84 0x11a04c2806ea95 0x10c21e8ec752d9 0x468878a0476e39b82d5 0x4681315c) (l 0x8d1a50b65d4d021e 0x154a3c58e15cbfad8 0x4681323a 0x8d0265b2281b888c0b40350fc61 0x234098bf2d9 0x11a5b03b406b8e 0x8f21e8e44605a01aafdc7b895806c5b31ed 0x234098bf056) (l 0x234098bf005 0x4720ccf6b6d 0x112b8f57ab01688a1 0x11a04c5f9c788c 0x11a04c5f9c7ad5 0x11a04c20dc7a1309a6c5681ec 0x4681317e71e1346e2c0 0x134765fdc7ad9) (l 0x11a 0x509b355204d6c2d0300a5c0f917 0x1c60a1 0x14001630b8f52e6f0e61ed 0x1c600522cb6409885 0x5b26751b05a 0x71801630916 0xe300917f46c66c04b45) (l 0x11d6c99d4deace2dc32 0xe3230812 0x230a115a23ac41b8f 0x23d5a236076827 0x1410a3d5a2360060ed 0x50428f5608eb0b420d1aa12 0x6cd68a3d 0x1175b26ccd185a))
(n (l 0x148b8135b26ccd1a3b 0xe3002c61 0x1c6005 0x1c6460 0x1c602747684d6808f 0xe3013a3d 0x4ee387604d1b0b54d890f 0xe3013b8e26a45ca2b85) (l 0xe3013ad1 0x1c6027 0x38c478b04d7b85 0x38c 0x2c1 0x23088211e674bfa3b 0x5a1185ba2d819e09c9aa3a 0x8c209cf7abb) (l 0x38f3db1840aad9 0x8c268c23b8b 0xd9b8f3da8f108c61 0x71e7b508c6008e5fd54a36 0xf6a1144a11caeaa86ea68d1d45f 0x1ed08cdd4bf85b 0x36609d1da370b4a94f7abe 0x1b371e84413aa988a1695f9a2) (l 0xe3d0982755269475a373428ccfe833 0x71e7b50823a 0xe3d6ac4557e3b413a3944a458bf2bb094aa579981 0xd98dd4141186fa392fc2b152865 0x6cdc79ed 0x1b371ea90bf1ef 0xd9b8f46e1951c23b 0x1b371e464088270ca16d039a2) (l 0x1b371ea911b884 0xd8b8f5488d850ad9 0x71e7b1520a05b204c1397f 0x38f3d8a911b0a05b204c13b8a 0x38f14016c098272fc8802617b5aad5cd288f 0xd9b8f5b209d6ba3b 0x1c782718e3615f2d7 0xe3d1b16904209cbf220300e2c26a3a) (l 0x758e6 0x71eb64bfa203461d96a8dd 0x6cdc7aa4 0x71e7b152847 0x6cdc7ad7 0x6cdc7ad9 0xd98460b6afc4519f 0x6cdc785b) (l 0xd9b8f 0x71c68cbf3c209620c42461 0xd98271b0b5cc0085 0x1c70273460116b98010823826a1f 0x1b3 0x183 0x191 0x1a1) (l 0x116 0x2b9 0x442 0x2a5 0x283 0x293 0x23b5ae09d9822433007d8738f 0x57e119f322433007dc708d))
(n (l 0xd12d7 0x1a271e04c1384d 0x1a2 0x1c70dd 0xe3823aa8 0x16d5da71 0x1c7047 0x4659e31d5dc61) (l 0xe39678c757607c1919f 0x1c72cf 0x1c7271 0x38e 0x1184478ed 0x1185098a1 0x431851d847 0x8630980) (l 0x60413ad8 0x10c61 0x1196cad7 0x11802305b4406951b2252f6130760a0 0x10846 0x21 0x27 0x8) (l 0x266 0x46 0x13 0x15 0xea 0x5a 0xe6 0x16ca3b) (l 0x11d8dd 0x16cb74 0x1ad2d7 0xd295e 0xe2b65 0x29b0b 0x11b17e 0x6e210) (l 0x6e148 0x8ecd29c4 0x16ca21 0xecb556c8dd 0x82 0x2d9 0x23c 0x84) (l 0x148 0xd5 0x52 0x1eb 0 0 0 0) z)
z
z
z
z)
open T8 in private def multiLits : T8 := n ml0 ml1 ml2 z z z z z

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
(n (l 0x218d37c365e1f0d4aaa5101cf6d8880d906072c233ed683dfb6a4461d1e08c1812c8bf8cedca581c719bbde8ad277901c3117b07bb07b71177085a404cf72d1afc0c8af63a81696317bc3182d0618a608b99080ac037e040843d0294c591d29e36c0782422b8da08b79883ba8746ec52801618b407c2b292c0f81c88f03d9893 0xfc12416c428500f596801f307d741403de9a829232610a1453007ac3177d2d06e08bf8c40f39df43e1683701c8ada147c4f703c611bdba3ac3083e1b80e4530077c17b87d325c56923af4b205369700ed80eb80e9852f14f61a6e02702b6463c462c1f3d2d65983c08eda88d46004ac33d87cb0dae7961f1c40ed8a3a80cfa08 0x940796e0bd42bc8224d803fe1d1b7af500f2057615074119f163fe92a201400fc4948606ac62cfac0fdb6e459ab8862dd1d61841f03900ef82f75753704b8b415a4b4f909b0d369700ed80eb80e9852f33f641ec35d919b3c09b415ca5d31003eea5d2603591c003fc834f00e78f2f1ac1d4465c3103ce5713be9685b803c645 0xa811184a2bc810fb7ac2237882024a78cd944822c0086d062de0aca6d021754436153480a6386f10410c00502c6ac62f745201334b047a2c084010983f388d183f186c6e69d80545a8083c25372401b820b0949e24b027851ae83ef802081d4ca57d0e8f593623e02031f5b85958fb8a461c3eda98447256b1ab18b10b4cea00 0x2334801ab00fc021fdc1fec2729b826a0850d835d6f08924b0a0f95120c022f09888d583fb95c410224154804eee88d39e15297bb207d4c5bc883f99e24b0204560c5c85d885d4008e9e48564925892c289045803a07c13153aa0e022754878d4c5ca5a55d407618e16a0540fdea7112284a001e1fac25a07d7c636062ea06e 0x45e4d87507d699d3cb131251bcb754088caf20890940886ea768b22a981e0494b178f08d983e5443714180a8b52d2c62c1f4f0a2c13175003a5c07991b68119ae2080348400efc0f810a13502373cebd82c4ae407434c4c4b1a799187712426fca9026223d187bf0c3070c207ff5c079507436d53e80ff3696eeb23235e081 0x290099ee69d80545a8082c083c2537248b7806e2527892cc9e141f7c6ba18ba80856b2a5891b28b05c0b782b0d85e920c638a981e2a2054028202c46fc08ed502100e2376a791648f8311da0e80a9900b21c085602db5b06c2236ef49b9aa88bab89ea9940529844729b8f423eb9ab9009989437d6e096c5505790442c91ca6e 0x1121a6c0bdfe6056dfc705f71038d5946e07ed4f208c42d334c915a84e15500d3f60470d722dad08705c1c149546851439085080f4100db6996b32deb101612900420520042d33a80b3a0486f4008fc840504f4a838b563159912496144827856f08a3210721f29d5512a4418a89542a52d2ac62c42ea02cbe203c150b235610) (l 0xe201bee2810d810ba6e11db6f5e0704012390c45de871bc29c70cbf723ae389e42a007e69048edeb53887208386474c436c3f3a9a43608e7807fdf871de1538840984a12288e584a40fa581022b062e810852c0a08094b7ac2a204214870f2b021b0b500a638439510409a0c11c754292ad65f5d5c12394e48000fe057a9937 0xdda2c89ea55303c07c24881f6f2962c8c7108a733431c5626290839571040aa41a7774206d297bb298b7913c49664092d210c2492087c23c6a69046a0e18403df744102900519b826a0850d835d6f0831f21f61becb25ffac084a4691b091040ea652be8747ac9b11f01018fadc2cac7dc5230e205c477d062a21e48af0a805 0xfa1d11f0101b714e168c3adc2c1ec012265866a20217014df0a71bc21c820e182fb9b8272985bd2e00052a25c03652cabd2418f61041ea5530561b0b1c054768b220f0151da7a410460fa610cdc713cb2f4cb0c87c24881f6f2962c8c7883c6ad0c007e24a3eb2fddeb4b2a5891b28b05c0b782b0d85e920c638a881500a4107 0x1076106e9cb1066545e08225d4aa3c634df0d97d4883ddb83f6820bc20ac070d716209c014cd42456a924c6ace15696316b327994a5821f0213098a421a5e64b32deb12944ce1020abb88ea1e3df8019b811128ed37043116c02fb5790444491c8e231a9937162db97179361d41b28561b0a0c6380a9bd6086c9156b6e7c904a 0x7c4a526a64438d03c781090812d9ef4095cc42440055b4f724b00972b98f9ac484570121288da735ab688f5b762b281298da11e7368f581939af7b401db9046970421a10083f0c5d407b51c4a6e0448535c96ea193e82a64ea193e8012597ad4e5947f17787844049a7b103c14d1269103d88224c1003dd4327d017ffb6a049e 0x41ca8e65352aa4212cdbfcc7cd6356e1750108f28ca2211d21162f2268bc481258b2e1ded2b882047191592aaa94c610ad20266599d0968550012f91af3854d58a9baa11a462ca64e00cc203081f1b41ce8100a0a9d0245450804c26014b58b529350741cc8e54b9c20df10a59c89ba6481c8a60e073589c35952eb7d49831af 0xb94ba2ab6d0c400fb88247bceeadd8491d09615c5591f039095401b95a2ff99d528c22981bbc52f96098ceb07c3ac5a512c81298955d17177ca54c0c562c0300dd2e6dc8e346b204aedf5214e098d6a50102b694c3ac5a530c25929404a6255745a2fe7226e9921ee4a62a946114c0e4e0061e01f9c48b22168c7cdc9cb54dc7 0xbbc2443208f9b7f43e2ab44b2280214d572619dd7c116a409add16827dcc4c9d9673a00dc427a70024f4e5831b1ab840a9b8aaaad55621d193043156ae25a942013159255786297bf22b80c0944752f70540b2c1e37c6d1eb000faad0a08402114b13012270b04ce4cb45dc3270022e56356c606e706b08ce95d56271e05be22) (l 0x911b18b028b16982e80a89e065000a35dcc0e8b80a8528bd81a6216d940430527014c0e8540c27b044875a34d6c5942217f0ea75ec0d35ad3c0298b129181d0d3780219c116fbbc308890b2c545ee104f770090910d5f6584a814dc2000fcc248804d6779941e0184910ef0135842b8ea4b81ee40e32407beee012e17d9612a8 0x7c0e43892b68141851f029d16e1601fae44807d6b5f9c6f2081ee4f1ae43895543b5086711f7027f385855f3706ace153575420e7686062c49599f15e5429849840762088531340bc63809ec2f1da071b128983de04404ee10c610be14b04e6e01785c203ebb4b18b12512c87c5589be368f588bbc20ab50ac8137874745b85 0x1d01504358564ec1f042b03203c2c8f422981d6c502e7080b2d63a2402801faa7e26052597dd62a2f70b529abeab569028f028b006827846c6054d8267265e26b4fe67c56311ab3eb70b3855509423164ba0481508fd84a044ba001b82831c489547725b526674256d12a8104d815d12cb763ba87c0e838de41e028712c8f31f 0xaacb2082a7428032216380a4c591da12032240a9c1210be159785c205b9556a3e03c140b53814001fcafaad5a40a3ca9b89814828b006153b1c2c8ed38141538242b2f0b840b72aad47c0782816a710a24028c71da70284a11ff4201402f26c26008801bf9589476821bd57a16b1403134317936130044768312af54b2079c0a 0xe0903a08418a981e2a2014688546c8a48aced4b6a4807424308d78042322765737e44a2060080121d37959404c21fe7520910a078e10150052e04fe2c80f2a74280623b40a957a0782b27a1420a590b5ad5e8900a0647455e8565082964762298ec1f042b03203c7a114c0eb6b9852e2b21d1360222802ad6a74c1d56ad2003c 0x8aae700877265c063718c0d5877b7c53ace110f812866382c9058595711f2cf23b1521a6a355927ad2c58b084a6d6843995026c330910584250995c1a1917508ada1ee15661a60c0e6a5628aae703e2814f8575bb0a03baa7ae3e56087c0e41611e702081e84b980c2612c5918eb9014d9654b1236548cb816f0566066c2f498 0x17502a84d918b7ad735877b189b46d1eb294485167477ae153c084e15c1653e49b431003ee9106d2945c2a2b8da18802a31b416d0302b82e22510380f7cd3b888505942aedba0e43911b416d15c0604a2331230726480f7d1234fe618243087b0e8f807325bd1a56afd86580e86987c4881838544eb15919c29910faa0ac50b4 0xa9c483db927c5006e495c898010155a65d64aa04b980c58b0e8f032c1046e1d29722e804e65c10147784c27c10ac0c80f0ec5950a60acab049d66738740c3033699532c2dc81e47cc0df044bae197ac0c83a000f4488479559004cbac954083adae603014d80f71754d58883007e070fadf145fba5c10fe60829f126357b96e) (l 0xcc12f1073f0092c8575bb16749600077750a082a2c485843e072745a2ff10f9a0380b561148d46a0a564aea03804c639102ab1866d058591854243e3c11cc912221cb56187921b0f8368485c89c8c909a9d4782541523885b5a885f7c224c0c5a41e6c514557381aaf0c8ba84a0863275f8599c29891150406299a855738042 0x77200fd32ea05372e01b29655e920c7b0821530561b0aa2265e38029090a921a99370105810784a6e4916f6e7c0370f069547c494860423a423e7038082b36f6ab2856b427ad085d400815528bff08c8ac95476a5b52404cce840138df1439aa1025f3846ac62cface14488d762b343902a02af705a24a5d3e6b6b4570ef44a2 0x2daa5ae14fe25147e2f2e84d87501eecfae6ac341674aa2d8999c2823c5686062c4953938b4225d5a23750bc8225c520993865a0620a4f5006fcfa2088067968088b8a5b54b5c29e5b1339c8225d5a21790448d0d889304c9714e1968189c4a5b1b8217877238902b743fe223caf21281126c444e24222c4baf49510120140a8 0x881734312e2c5208b34b58afbe39019e210531ab2cd0c1e684578f24ec1f54fb21581923e0adb791c20455891380209081164900999e48a03ecbd2f843ea96e0644200f01227017d71a96e270e3108a70303c507bf61bc868c451ae4027f0a4f513a0ed5c000a13097147d044f9724226c5900e67ea0523e8910024b40445c5 0xf66f6c8fd91fb23b6476d32d32c5ed9bbb3736416cdbd8bbb23766d6c8cd8b9b3676b16b1645ec5bd8b7b16f62d6c5ad8b5b0fb66c6c59d8b3b1676406cd7d8d58d59adb16362c6cd5d9a9b067669ecd2d9a3b21b6592720678f40afdc5a4e15a23750be85354aa2d8e19e49f65c23437d52dc7d10644212d629015dbda06442 0x892989278925892383e58921891f891d891b891989178915889d9d1b39f64bec97d867b0cf631ece6d877b25b6316c61d8c3b18764aec95d829b053642ef9ace5d929b22b6306c34d9c9b9cb06b60d6c37d86fbeabeab18b18b24f671ece2d925b24b61feed2ed2c87d9c3b03362fec5fd8bfb247648ec90df65f659f59c1b37 0x8999899783e38103899581418993843589918415898f898d898b8989898789858417898383f18981897f897d897b89798977897589738971896f896d896b896989678965841389638961895f895d895b89598957895589538951894f894d894b89498947894589438941893f893d893b89398937893589338931892f892d892b 0x80ef89f180e789ef89ed89eb89e9bd813cf528812189e589e389e189df9e144eec4edc4ecc4ebc4eac4e9c4e8c4e7c4e6c4e5dc4a7c5139301e3138f52c89c58147812f89c389c189bf89bd95a44ddc0a2c4dcc4dbc4dac4d9c4d8c4d7c4d6cf1203b626ae03a60fe626a6107e269e0386a81134b13471343133f133b13373d0) (l 0x2bdc5aabd14ab01fb14a714a34dca793d68a4f83df8a4d8a4b8a498a47843f8a45814fb6e4521c520c51fc51ec51dc51cc51bc51ac519c518c517c516c222c515c208c220c0a6c514c513c512c511c510c50fc50ec50dc50cc50bc50ac509c508c507c506c505c504c503c502d500a038a0189ff89fd89fb89f989f789f589f3 0x2c561c560c22ac55fc08dc55ec55dc55cd55a03d6a9d156f156b15671563155f155b15571553154f154b15471543153f153b15370408a998a978a958a938a918a8f8a8d8a8b8a898a878a858a838a818a7f8a7d83eb8a7b80f38a798a778a758a738a718a6f8a6d8a6b8a698a678a658a638a618a5f8a5d8a5b8e2452cc093c5 0x9a9da59a0e7a20bdcda46da1499720e7b4ad570c790b42593d5e590013a10b116611362c1e840582c581c580c57fc57ec227c57dc57cc57bc57ac579c578c20ec577c20dc1fec576d592df1084f15d7084b15d315cf15cb07c352a8ae38ae18adf8add8adb8ad98ad78ad58ad39664568c092c567c566c210c565c564c563c56 0x6f7c119008c708c3710191a193290a0689d82f14a15aeaa14c7c41bbc10787e20654a08ca23aba87988bf91ea22fc22ecba23d908b7424e101123d53f09f743204256287a2591c365148b4213541c42139fa0cc0710f559162028a6a0e1840cce26458a6a3c7b4148301e5420283823d31445554afa7d6fc42b5a104280ff2c 0x8dd1f01e3b0119e15819000f3b52da853148b8a9640eb65a26e02c31dc8f675d177452005d4baa929bdcb545c494860fae9545b0bf727942742161a1332cfa2cc371b96d2cd07d8d1af245578538517cee166239f598ce942a52ab128384286d353911c8aad9037b7e10c8118e1e05a2a808cb4ec42823aaa80cb20e41081b 0x98ae2a6ccd7d8d9252ced2cd072ffdf747aa388222e459e89945a9108df478f69716115b54c3751bf032c9ad84b1514bd0ad705138b7a866b8afac1076236c235d4da5b94b099e41ee842019e2703c544dd14801756e5b85ce5a95eba2ac5aeaa01bce4057ee2d270ad11ba85f429a5b8f20f74b7ab86234c19ae2a326d70524 0x47060b2fcc5a5fe2f300e2586455ee5f10aa07aa29059652bc4851254237988501e550add0f068d6e02c7720a4408eb1b4e153d03804c21e00c04855ba2400932407bec8002096c2da00fe44ec1254520917546d2447228b0ba0277eb11ce08be07fad93f5868550b4faa811c65e9432001eaa14c7c41bbfe249a2ee2ea04ee5 0xd4c0c003ae14bdfa47e3e44ec00e82d63f0cbac50324f88ca0f85416b5b820e49133b6500f03202d302cf488048050501623570be2220a8e390400fea3990d04d27e52a818c935a7f83fcac6a012494320202c3e648238c4c6d542dc060f22b740e6c783203680c2442ea81bdc0be242078bd2864003cb0d8100b69721273b3e) (l 0x97203221078cb6018e998e7e3997de68facaaf31365089f28bac6304d6400249332d41e02d70641794b13b934a30162f6a0f0122dc7900c01cdd6e8783203680c2442ea81bdc0be24224c5b4157e441e15416e0c7904206c13220da2f6ab9033115f9052216e1b4071c2a1e0c80e00250a2e49cca204ca07f825b2e40401100d 0x181887aa3751858c4e3d5c85c54622e6a590fa4302078412a1018366c3854e0b0c7b399aa9c05f467f97ee23cdf4082518171e97153d566018878a29083da7017d238e3926b791629a148bb29da81e64418108ef02be7baf4b791c2016d8421681884cf880bc520e7289b9fd8fdace57309292d9ea17255d5452162b714f6b04 0x2ecaaa3f89380beb8d4b70e20469fb5f61a3011c4e0080a5040020352bc80736e2b855fcaa3a9cbe79096c78921348a33ea1633162f136828402ac285d85b0d2405c841612ab5501810425143f739080a808cab0cc120e6ee0252bb22d80c0927d00482202c0a4fa00c1765b9076a0cc126603d51c418fa00bfc1e5c868d107 0xdc577f53c868c451ae4090302bf163b6644e15a23d10beaa44d5f8a68f74f233202db41c395cfb41b0fa423fc69f2c8f24501f65e97c216e1c405763ed3e6001f5591177419108001e021c300904a58dc1539e48643ec8e9df085b80629c408d02bb3eab222ee8322101380202940400241288fb28c0588408455b823dc7108 0x402f110bd2ce851858fc0b7dc0030f2480b0444c6210b6226b3f934a5d6e2fd3e892c10044ce52084babcc4e54523182cb20042499c4e5d1b48487ab94242c1f08650707118a3c8aa8bb2073642287c120e04023787409d5a65b2624910c2f0a392d8998881c54cff20de60c60a2c8011f65180b16e0beb937cd382ec001c7a7 0xf6bc27ed7d87f1007801c4aa8bb20e8bc20287daf507b38528080daa5f384ead39cbfcb9840b8c0c0087441c05c78899fd45405b0d238459fc135d226141c2208f049e4d28c058af78428600841cd4602d7004070fda70036a97cf916710535c523c0a40cbca8125c80e810a5a10c0108398678e0245d90747ed3801ccbe75a1 0x29e5a2824635a5c93145c185900b52a3ea4cabcc18a76a3963540009135788db4f20f44233801f68fc55da50cdb4f204898f4423fc230121a7720021d0f14229cb705f5c9aec70c73f4e0f215052c8e26f6bc2fb081639823fc00e25545d90745e10143ed7a83d9c02f4e1c622c860604e24e02fae352dc68c73f388f2150526 0x50c3c3210ea1538529338585b1c41689e0b923e9734a14f0787ea00014a033c3609c639487513819a8101501d011705d6e65055f99048babe4e203e001e43af32854074011cb2f8b2d8f6f59dc0a02eb08c020013af28b3c4f86595c277f443405689a41527e516530300483a2964f72a873f10b05ceaf504eb42b92185164b4) (l 0xacb37899f124e0cce464639b814189166b10aa6d22cce34caa1b683e08c30c30736915436d65cad541c2ffcda46da1499720e56aa3c62637793a849183e10aa247cbba009a0f4ea13fc56d966309be0eef86424791c20005d08568274b922d804281aa5f2d15988a7caa14aa72800801066a2a03a022effa05de0f800048d98e 0x513eab4f83cbc185585cab02ba814bcc30926a0a9a44750154d0530d6d20b0614342800a01b0a8c2d80b5c170e3b12cf684bc64220fb8f99e884d4f9996a550525dcc8824dc0204998cb5b013b0115e3cd1e481799f54fb20c81ca916b9904978f75ea322092b3d4b0c757001c4938b3bb63af1295f5fa14859cc65a8084f572 0x59a15929f7053161ce214bf93f8df3058af7b87e7b2118251cd0a96819542204ca230c3d781683135925dc7cda341cb3f8c6706d47850cc65dfa596c09d0943093f5789e272a8ea7791c304c439fc24e1041125527d4ac5d8d64f2eb5c9168e69429e5b017ba01499cf0118040fc4bca000080b3dc893b0a3e0028680ad4907e 0xac5d8cd8f24b30c8224aa4fa860e8d7cea5d17dc2fd7a2d0aa051c709d08b708588caed0f4a01285cb4f934a30167dc28179f4b2d87af974a652a58a6c3925986113d2cff417010004a65282fb0342d0eba0290d153114101f884a39a152d0419fc892cc6f08832afa596c4cebb43d2810363c26511861e22ec22fcb0214bc4a 0x3f8942f0a3f0400188d5e72d8998001e94080c448b8015f6b8a9d088012080ca54b14d875e96fcbcf2681628c717c6140128444879c00c810ce8441f72a5494a9a3efba3883204d48823c3803d528cbc935bc8b2d8112e8ce4f2e952c57dd1c43d56458c80892208f0213f87a2135067a2d0aa051c709d085a66230360f4a040 0x41aeb3113910848f9d5c12d1eaa901bbae511e8645d4e0d094210254d01213958687a40789129e0b15d5952af602e204ac24022825aa059fd09527365a2c4978dcfc92f1417f97801ff20287a498b8d855401100aed008b0554ab335c536674265a156116e81258bc20c9acac5d8ca17f50291f448818552d0111714b6a96b85 0xd7a52d55f54f45e9169b000108a6096999f881818081b1f11ad8bc8030f9e8002e658281a534155a50406188beb42848a156ea1647599400f24c52a3a956a9028453281adf03ca840a363f43e64ea5f1126a25a84e0ac634bc3f25585ed7e02d2e5e51f280750d8b9666b88c1f94b49b83a0b03d51d540d2c6882512ae391c6 0x3440d06c46be755d5a09e2160c0c2308050c846147bd8e7d0d3e042aa00616a6d6a7c260287c42091e6596ee253c162bab2b55ec05cb8d025612021412d50408822108056e0217de01ff7241e901ea56774357f65828ff41131a408912ea242123d4dd404b631318e0a683af4bd271a060e05ee12b69e09c2f3c9b9f03b68228) (l 0xbc215f4980a322bc031afd004a93e863482a28c9e41b2423e65a8c3617946e29ec831f8192f6846100a262363f3ae024042d05ec5c443560542a2d728e4030f12ffe9301512507d415af05ed100a6c787c1216e81007e61848a156ea030707b6922a43c6836dc1583e97807ce810303100a1902557945a7c756ca3fa2f009436 0xd5fd9022088422ea1fe98c4c636fd448ad2357dee3040042842be93414d87099447c80641b6b5113910848f52a82aa406efa14730a005881fd96ab1d28b53822140b1505c423cad5b117a603a810b04219175383425084095309cac343d203d4aa03dbff621aa6429a0a373c04a82042dc47b102a43560755ca043ee312ae25 0xc9cf4cad55f91cc57dd7a1f8a86ade45493182ca7abdc6042fa4d8742b5994f67041c18a2e31848b200fc4080fe424ec28f93bb38d0307270bcf26e7d04496aafaba249ffc12a7a000111e1950945e00f24050864c1a1e29a66bdafe00418c1febf6044b1549cf4f5256a8588e6584ba14111ec408822108056ef79c920359dd 0x74e0c4b184ff9e1ee34216aaa859750a00549c50d154e02742c0a034a67a9a0a82a83836d7ec5447a05425d095f7240717521311beaa44220a42723af606ee036d7c02919f2b5331aa0b4fd2602827800840066838eae0144ccfa08c021e9c108ad58cb5cc189922525926a05012108b195d4a8c06273539a02af9404303a465 0x83059316a556a5dd0eea3d3035f206367103a108214b9405e8b5b9095ca0b59ba540c09c41efb46023fb8fb154018b8021722cb061c3a2d5e338216d0850c3a445020619c15d768c13d1a7cd6682d0bd18258294f84983d0b3343e3314c00088a83a40977232ab2158ea4e0c4a832cd89d17f46702e2f821905a4983d0024c28 0x17aa007ca0882432002da6a80f6f0cd52508cb654ad63318c2f5064639d58044ead92964594e6412be0a84f2c14b6f40c6c36218142b229728544eb2d960636e483d0785c8ace882579916c716c310827d77c0a6aaa40c7cfea5dd6648384fabc6b3a4fc2d7e477eeafdc0967535ad3e377865995a9eb69807d2a82be5770b5d 0x593025bc3daddcf4860981437783270acacd3781381e180565a0c83a0b69816fc9901e642895e359d27e5d58967535ad3fd121ed64c006cb41501e59a09f44f2f4c9655439261f31ed73a02ff2cee0038cdbab04f2f0c361c6818394452d9e27b6a47a16a80096b0bbe998a6040f8471826a857652020245dca00855e54c65d6 0xbb143cd312c613fd7352836487aaea45384607fa44938caa4ce0a006566050641d0412914a2505be18002af117c06697a9d6b4569b2f46816554071806a719f4540612806a4ba21101c08ac544ba2100bcd56a2db612e610f60cbc2b0297bc84fecb6b89ef390023a84c5a9004992607a1665ca982b65a3380cad0c3a7450165))
(n (l 0x8549261195734146bd4abc86829c0a912898316e30c4818218844dd9884bf8865fd0652996a0ca9c4926128d4100c48b6fae041a84bd83a142a50a891f5c00e9750e9509b6fe0eee83417d02cec538fe430de355609e50629306ca8977364e0e29b6a14a854a8aaa4cab528a3ea22a3aeafb976a98282de3228c7c1a86aa2a8b 0x92a8313033319c860930b779ec08df10f82a3098b40487a16625ec22ec0252dd6066eae514668382414d263d8348383380ccc16a86001282a3098b4048b73aaa165a1287a725b570f5c467248f482d554bc806aa3be1578987028a39aabfe932c0a81dd863e1f1c4754ba05c81e30b80c28eab9a150146bd4a38c05533d4df54 0x8d8c88408675540abd027ca98d8c01aa702a466c38dbe4a18045bcc0b7804b930304c0a2790000d9d3a2802b0179a044420975d198d8c1c84081aa702a44a919b0e19b2d41e9c40641d084000f3154bd5717d5950d54424579d8ac32aaea9ba976a982863e31868a0c8d3a1500203994d550194f2432994b91d44a0e408299ea 0xb51002df698cf57035602fd338c05537d419dbac4f708616f77f427f6132de40604bae1d05421101a75d8ca0b59a112cf5ff8b0fb64f7f24ead12de0f3430113e1260f4e0c802d4a0f0175b94004aa173c0bac2f5400f941b02a53e9146a50a365610459707adf108240d2baf560cdf0100437c225e44e883c0480c04c783ffe 0x6140d5477e9afa24402c9814c1219d5428d5a30715085488b7fb2227ca51a854aa16012d002515f29e0273dc6682cb0abca352851b2b0822cb83d6f884120695d7ab066f804a4a181507a1d084000f13071b181d55795421c45f8cc6df3d7c0404545534d7356319108074eab34500560e8078ab0757df162acd089661aaace 0x71308db84cca50cc19f8b87863465a9860ca99ea6828544eb50b60559a96c4260d04c6c122000138cfa5a653a970b104ce032b430e9d0327140158192b34150a3507958ab3409c0614f671e809200b52ddc0c1032714ebd729f8b52f7084a0096b34c0a0a94001e45c1d0189ce5017a2e067f50e4a7518904f6f295483f60eb5 0x98540d0dd7a0c537c0115733305cec5cdc5ccd67250b2876e210b5400360529795363cd329947420e9814265c0718445cbc5cac542a1a9c400c059cc4019b35dd9770b1489752553e53a840a86660a97ca018cc0b541a560d099308ae49b0ea5d2f2ca0815aff82e4e2e4619019180565a2ad42a171f171b1dbb3b3643297171 0x60c02a0d3ec15860c04c568ffe008a0f173059e331672711403fe030048262808a91916a1b05d7310b621c54b9f856064079682133e7c05e285a818024131511704c4cd88b50d940142cc1565fcbe500c660c619ad9e84c988af5e94bc522d5f0500068e50b0c530a8934df01a1ace4e210b54008b50114c400aacbb82691926) (l 0x1aa030a242928743792e603294480e05caa9bb7c0c51753123fff00656f8b3a6150628a65028092730a9cba7a114620ba59555b39285943b27b6a47b88a0025ac26a85ebc92b490bbe61ad0400fc100258c05aa0e2f2cff0c1acf0333eacc8514e9308c032f142249ab4b31609747034b06c2e8648c0552917fe388b454a4133 0x6c2eb626551ae134a1661ab2fe16a0e85328100a50261f1f02a0f619603a1a61f1221ecef82ae0a597de83a066e068eca1ee1f00742cbb4105aad140508351b9cbe507083a0b94835445c315570835289038038172a23e03294cbff03e07484914483a0a4bff00a00c2fdcd30d8b9a465d5c26ab88e0d3cadf9885b105eacbb9 0xe6ad355621f009bcdf1b422ee106f231587522ec6049dd6952853eda2898ab5764850f6c54742102f546442480040709341920686ebd06280755abc0655cccc59c904509a0194644249230d93d099546b171c2e530142f50abec50e6a41a8054c5069e56fcc42d88baf948f066e190172906a5f2be008841a899f0347457e098 0x4c32e80f843922fec9a9ce866407050133eb807c0c8b511ce8500dcedb2ae8b437802f0bb5bf2c21d996e619064578a06cd40f7115ce94a229767295e51a35dcc41dca83c7f56aeaa70a62393bcb003d2e0e6792b18ad982672dea49995834f2b7ed906ae6e3d6c4a0ae2452c234997eb496580d4c0d1594c3217824a8f84391 0xe890f5c414c2e41f0eb343040850285008670aa75d40c7050e5a5074e01bc25c06cb01a0353560134e00509a3768885f1c9d864252f669b651f03910e4111b45bd0bf02854b167a2640ccbb9810025b0530db35e40980544c42ca0c3a0f8db2c2885440d6d940cc364a980544002dfd12de32170085336ca33ed744f00bb7ad4 0x15177cb8eda8668521546d14c050b911ea42ab982eeaec3740e977c0e462509b322fe722e1918851143d74e1793bcb423c24479ab4d02870f86ed44d7b23158dd28f80493d6962853e089c287a86da108036309ab3aea0810a050a018553aea5e7844b514f58f85c9c40102980a15177033c1af822de47da2217d875621465da 0x82a54d32a0f003a36ca1eb8857022eef08304074a28c0ff18c2856d96185970a75b5542e9ba014859146b3817775acaec7307a8516db28988550a0309c9de5874a29a81ee00a134ec795162528f81c8c4a439270a62117f136e06ce28d42c81b1b3804680a360b6aac9151629a8f81c8080f15daa4285704850aa048a6028551 0xba504ae137e98ce3428130704528233afca0802a5137600103732208d452800dbc0d7c0933e152bdba06d62594bbd86cf0dd7b650ca4b80e280793c8de58a5926e10cb6cbf02be47522b145456c20cd123b8b5d184a6b19d2caaf7adf976a8181e28ea5ee0a816583c6d944c0a01b9c5004a9746506d943a7b82a0596b801203) (l 0x26a0124c469331970265678eeee0377178f078bd0c60ec53856faed34bd63e16b416aaeaa79a28076218d40754c0556d82b72a0300e2e4009959ac8bc58bc384a0c0adda89bf4c6216c504348d645e0ddc24c18d6a513414c2efe13860180717217ee786cefda759ddb675e267ceba4cc255fd520188a0802b56d958c21417d5 0xae63b1f2cea5758eb14a09c71c6aa9bae885e5a89862d8a1128dde9716b41eab72a3b1694f96eb1860aa9b056bd58c29414037381c6e54762d29f2c223ac4d04cbb0c758a504e380e1c6aa9b844a9711042f0a00202f26145d20306a88ac6826cc20ab7052146df32147c505837309bb223fe18468bf97de49a70a66a806ef1b 0x967ac15986ef1905001348d1044ead55d644b8dcaad28222682816d229850270360a07099f9eb4802500a51612e63b1f2dd62445402c280c4a037f360ad7aa9403890343031ca2d844a20ab701780811148c3aeea26ac8928eb28b1c9d4a71a9a0b650bc0cd733a94763e59489d6037b09be067b60ad7ab185282800e044a4cf 0x5990a56bb06aa9fb72a6600041569814c1d68555898dde399b4a00248c1b789d586525c089452f04017ab1c0526887d34376aed2db42aa1280818c5b48f253814695e0988a9f2a22f731b30e9dd2c1c19202e8ab228a5da0c4128c71da70284a0bc4c0113aac544a9bdb48836ed455450010318e011e4a7028d2bc13114d554f 0x955c0c3a190a60e74112e270ca0c836b700942c22db1ca51be866965001005ea503804792f04c455abe2af231a76c7a8cbb43d084bcd84e780a51396287c9acae1558d1bee11797260c6b4c02a2dfd2d3e002039396a07dc46fd4594a9006016adea865955947b4c06e1b45038dcadb484a27599c501432a16556dea99826505 0x90b10ba86526dadf713ddd49700f71cdba54807219b5378160be724c527e09c813b60716137dacf1055b40e80714199add4cc064004041cc455abd01409a466f18a4081b30203425d56b14322dc49a01c384eb9aa73815af507552e179f035b13aa4a299801809b7aad82ae4298274c297a6cc0cf2d9d89134d578458356b1db 0x3707c0381715628a2dc2883e720ea90244f1857430acf5eec06f6137c7c1b44510dc3990985a7fd62d58d808f6030302e60913be22d5c25701723158e0a8f80493d699a853e54064503940a502d58304878292eb865eb0c4fc0c06116a2b0ec4f828b7ce6596032355e2b0ec4f82298540823700a5710d538645a7ce65050062 0x24c7281a4fd5d2666aad6bb9308c59a50416e21d6859523032eec1e086c1c0b5901c48061dc6160330296aaa8b61929c86d77298753801e2e230ca2da2b83704f385001c2712e80400162d030495402f04820b9510e73441d205a40cabbd01995cdf976a8181e284e18e002003fed04062816a91a938b91a5c839044a992b56a) (l 0x180740293832a0205c01b28e404824a08a8441456a9c0270c86580599ee356c9ffcb8d188716fa40139600909ef00448c082028a540c11550d1b31109fa97cf918c6c22f74897f0f7d2e04bb4215641cca55093659b808f0da06008a838f654edd1cab6f204801631946a52a888a27ac287f6ca1949718a414aae2a297a9ebf9 0x5eac28f9981c99211234feda2b88bde22fdc4f9a0a09fb2bbec1b54f7d67a6c72c64db89e05270654040b803651c809049411508828ad53865c3f5a94bd3940f2f4613ee3cf7dda16d0302b84a213e6feb11a65d0190401d0ae1288ef411ecd01281494c83303de0a065a92b9510e252b6f002f22362929965410a2cade3168 0x58815c6f827fc4bfd86c62117c3651c88ba620df0ae0e413febd961b88a0309345fb94c9a310c0f70cb828c1b74a6d1be06ca392f65860300e2de80e2e81690740cc0ff448556d1886d57805e9002c0781696f2822f0e8212f666e950e70e91656f18b40c05a4b92ea1442f5e13bca626c009c72f8847821b57039c04929c004 0xe75cfbe592023542100481c04bb8680104465804546a48002d4196090a3d86ca5807210656794a8694318d5b27fd845cb9dd225fc02013822b710eb42ca448196df03cd9c029763900e02ab77a9ba5c70ba0cdb3578808a8dc3802800e304a3917404db41d0740cc48408a95c620d9abc4547cda0dc140f11b35340bf1c45049 0x4ad92eaa05f0cc8ae2df887d2043aae045420bd57f453a0cd04bb378092840885f153f52f9d6d588ca55719875939c21081c04bb378010440381712145c837072658a8b0b50c4a1c56fa1f0390365028090330a9d2017de22b8d283af2318c8dd8d9ec22b16b2e774897f08c3dfb255459d4a0908d5084012070cc21a00420cb 0xb2cb07826abce5505006442f4d711c3e828f0ccc3117d2025c0b051aba59caa0a00c3dd412710b2c1e08a6606570ef44a207263f5cbe184208a828b9602d40901b38a350b23a961e59c23e6481854423e0721eaa1b2afca28fb87f70a2f7e6afcbdd95df06ce28d42ca1e59c0ea58f99206151f0391732f6e6afc3655f940602 0xb8036545dca8366a3918243712c1a0130031c45049553f3d77dfa2f962b9c503916728fcb2370d4db357888bb9a06cd47230492c1a0018e2285fe3701151b1c32e0a306d1886c6ab54e890eb46106ef0d941e0e42a1760be3ad6408ab66a3918243712c1a0130031c45049553f0cb828c183c5cc4c3183c557e5147c501b8656 0xd96aa6e9231121840c3ceb5898a0b147e377865c1460fd81a6911502d68a638aa36ace039d184c4c5058a3f39136aa0aac1e6e702a0f806d0584150f04732110e5ab887db552ed56f5380e540700a6f844b56b0c3c6e7448816557961aafc8cc3c0c060397371e5f3c72a078f53532c8242a242abcb0f5398164121472370078) (l 0xa24013b60b02aa1cfd340387106499d2a22ba240736141ead1c189d7354e7daf85a28a0910c83f574999eace2adabc948b1c76838a8293443e073c04b9175416a380df2b88a0300e0d6ae3a824a08aace92c0a08bb50a88ba1610e46cd5e222eea8f82aa370501c02ffc8cf6d15c451b808a860e5f4c371c452d56174e2ae3cb 0x1393a1100387f114a8181040805804d72a005a46a1a9ede28aa690784388328882fdfda19ff5328b9c1053b54ff5fa1c1a30bb6ac69be392cbebac3060d1b305fd658013ccd50c00a5dc12078590a544ead42b6a4b2b99aacc01821085a5642073e5c102970380cc12176aa83e0113e2d236867058510f99aa72a00a75db682 0x93473d23191012fb911db8b1a6460f1c4ffe105ab9015783813941498959d09a01c381841681003c1d5f8a1243854b403c87950a8042f84b6f4111340c081e08ef02be99d3088e46ba04e6619c5642201ad1c70c839b0a137060baa00a772a32a49b59ea32e05725b4fc42310ae64253884c571212848af05029e30208837282 0x31f1463ca8872e4668a61260a83a855e9988824c31f10b2b1703058633fec65ed3030c89c912cf6f08e681883a2c107b108886d026a091b30b00b2bd8802ccf774d41357d14368165048017c53da478395c51409a84ca1b4b1a05943304981805f14f68198f0d97fb4c0c3227244b6d7e74220078812854e4938346d4f053854 0xf4b9a2507a2f868be5305416fb915ecbe0580c25b8d008e590331816a617b82432e1c106f03604f5573ea60860c8c11223028861bc0d871543c1248bc558556aae00743c1484009c3e3c0ba9986b9a9a958a1451ae97752ffc32d02d5c703fd47541d551f90826258d0741450b4b802de83c01ee0804e17db1ecfe1763278da 0x25294ba8954298d5490b542b51f177b4dbf9cca5fbc8c39680790f2a150085f49e121ad6de850d892c0a0c08b2106092f941e11c8d745fac7b297e736ae6ba4301838f8a5f8d0705141e16f41e00eff0d580ade346482045e8300f259509c2fbe3651ee8e37a6d1a635a2c16f050b9d85ec2c17220f1ee3402382bf7c0c250ce 0xc572a6f08601d18623959428bfd9c4f20eea36ff09a12abb2aeea5fdc233f82831729b7102dd5094a91dea1294a5d4492ad65f58f83185460d9b0e99a38f742739ab339c0ff10b11057292681c8ae8a11b2441d8a2a156ea012d1ade400518a180991ec89258e1614ec16a07c0a8018315821ad01ee27a920aa40a1f09fe5fcc 0x671a02133c6727a55fb4830840740d68620eca2f1ec504051420ccd67844b1a020301e4114f251ed4e845a01e4250c0585e1807004a003a7029e0831a11c8f853a14c0187e50f10405158d0022701e42501d1ae547b299aa0e9c28bc40b7546f2044658d418a083784307b6e42037f17ff08732e8e16a880354c589551f33560) (l 0xe0a373cd51cf14942add4348a063e0619627ecaefb06ad62906960b5721b5fcd00800e5812687c53ee725c368165048d98580655ec4016284c896112c68727a0aa15392400f06312ba878c22d22b55e49a2732baae0401508c72d10b547e5f487b242b159b9a2390fca1e0bf77602b31c378573c5141e01d587e58202aecf7de 0x21c7808806fc79a8fea0dab90a1e03e09a9e35420f1ac1c0c3cbff0f8198315821ad01eeb1add903e83ff8af5075e05bc3053cd50a550d452f711c5250abb90ea1e3003e0e2100f826a0c1de359cc33062b0435a03dea4094a52ea2418285ca852883b14bc3c08595ea3fac1c4201f1e3513507806d5f1583849a178f82a0ab1 0xa4562554553fd4fe5f11007e9a2ac2892448294bb0bc8842c50f84ff2bd58d4c6a860a1729e6a8528745d049a0e8f4a08517fe591a32500817343abdc84cd5e941d1a359d182af32d0dc0241009e4922fd56155aa38df535cd7a05e95c850f05fba05854e08cd210027149452724d7a04411e01e6da90553cd47f506d5c4f900 0x631aab04f2930289c27f9a2e5da94685a97ca54ab951f1b2776a72a40977364e1ea876a7e294fb2ed518485a9817016e5f29fc800d9529634a700044290344f2d0b9300205119065201564513d55373e94cad221ea900bbba0fb641946555ad4c7f0f554e0cabe571039f0a9963a3892b17bad6841510d4c098f5712155a538d 0x30560db7091e4708077e303c51b8c13a1ff0ed48c556140752ed5015e08568b604e81d9919469284432145199daebf4111005250608ca479fc85e089e582e003bb008f73277d041e83283b323291423481db91940ecda18a2f019f7001a334010607c606c4d770051582231812de27d61c190a8c2ce83779fca2143af8d7b19b 0x18a51a75695568151b307646d06884e1f68f74110c1b820f30660d122805f60687fa078e60561c190a291c0f0c27004119e063954078e05f6089742124631d6f80469f3525d06507863214f756ca14863d9c1c98fd7b990a4471ee64291065ef1291e2114630eae2f9f2b596bd654a1956e7428fc7b2127e147613fcc178fef 0xe2450aca0680f2d8f05258027ba928233d0259b00162f0c1f9df467fb4aa3e0655083d7ad86526657520bd519d4c7fecc722d0798b5a0d94435072e6e3d5c503150659301faa9c19d7cad005881cfa5ff0971200066d2827c4401f896a28aa6cac4ab16a5f292512fda034af9a22b088465174ec404524c1978eb689d82a901c 0x980a1aa02bc0b3a94abd955b041420003b3086ba573c22bc03a19eea00a2a9178ab980c0052388fe52a764b7844599427da8ea463a04b7d60709f51b10e05e192afc2db29cac1e78a946803c2467ba804f753b01e00663c4b0a56067a389025005778948f3f94a9d92de960222cca13ed475231d0051f032ab0c9a65571c0148) (l 0x40a822a4a3824010c954c1ef01cf8f9d984731c81053714ed55cfb94a710f711f62ef95883347528cc00051a3a8675458f90021e073049e66f2a467128065f3d3cc6bf7808ab1c88155cc940609b0618043a946600028d16004c35ac855a00360978e688a82420152a433795233894032b5d6a56b14062e6620945629340a27a 0x58f9e084b299a80113308688d7f8a98f45706c575200d4a7a00ec56c318132f66824509555ac031cc32d53984ab9a80a798cc07a614ae3bd0faa13aae031146e003b4794468529806048a061a3508d56154283704c186a07bc51a3c8d04140e95605120b98b5d04ed9046a1e0ad5112a18772b215685278c350090f21a060018 0x3b0fa282154a000282baa615cb96318817e013da21f0e37d7a63918537bc35114fe059b59d83a5184f184b32ee76a8180514e053c55535049dca331b053a54d0f28cf35a55233994031495ca26409ed15b9f5b0d91c6ac822b853028ddd6afa008a25529b384d55f4262a761b358ebbe88fabad100a0228954a6a9bd6c319122 0x19a20f32fbc4255a3214c3180203db0cc8f809dc000302462d643282ca4a03047c3bd402190a330ab4000a940f5c919d8d08af28ccf0ff2c72a8b8da864db86e617ce279468b042db30310c520976ad7d18f8a99d26616d5207751c1643de06a3b31c8b42dc1e673a8068bf9c6a752b62ac7a0b162645727c0012903aa8daa53 0x12d5b86c8765d0cc852c10aea066cd77111c4cb8e5563d03d30eca296c0f7da181c06ae6e3d6555a9cc61867504cf1e3a0b54c4134a17281581db28df63668b2220902bd206013cd2339d4039cb503d3343dc7318b1ebc5513294cae41aeeed5e323b0190a54ae0ccaec4d4282aa06052c4853ca0813a850ac1656aa188f2437 0x781cdb350c7df20f8c63fa37e902a98b2a9f9b00846ac29e6b2298771a000966a3254d415687ac1eb83a530e61eb3500c2904a44af28a2ef87fcf653ef65624750daa298c4629e6d92ac6a11aaea1ca8158f5990b12235001163660556c6634aba121e23a91643489062030026030c37baf461ad16f8a5f0aebe4232174631e8 0x55455a9546503eb0fcba4155507ce36d44998df52591528a543014363295a65310614deae1a416337547e54e89caa94a12ab22bc944a172c53598550082ca88de3d66a2ee5142bbd0a6743df13abd0c2aab0bb904ab142250299d0f7c4e97357a1855033c020b2a652987f1568c3d812f34166a8a5c6cd81ce56248523a9f20 0x8ab82408f25600bf2f403f30dc883514fe67800380aba205c1d7f4a5107b9d00d41c0a29ece1b988b384e29dd14bdd28fa5f8540ad0815c09c61a2a7eaa829e6b98b5af8bcab40cd4fd5fd0d5a9568cc584c65431a717da9507de20db555e56e2c3c3e41cc6e52f94c4384c1919429cc0539bebe5a00ffca42201d58f653dd54) (l 0xfe53f760f5c2a1ccc3989706682a55604a01fb85358020c2e7b28258a517940211a28c54190774194c4986e442a988f244992402a4e83d66a0ce1283e81717c5a667a906aac3cd4deab80ae407a4f849909800010c56566d233b941211a13051894a115cc5acd176e15c475d957f53ccec55854322118c54a7419ca82a8a3379 0xe8a1111bcef5591462392f9d161e6cbf925bb51546153ee502a6d752152e277c1fd9b8f3c14add9408feddf4558627cc9a15262d55437203727d1cf203e8915a5f858a3b94f25101485551145951614ae4626da6054791b4023320320756e944a2fc2f814ee823c4e19ebbc0d40a8b19ff6995687aea35cd58106a2002b54fd4 0x2b40ccb21078ae90be9450b652c969ce90101cfa0cf522bf4321954553dd4007008b4aac02e5559553f01068b8dcba203f34469f400aa2c4100c442ef02a54f1546d0a7f2b1ecf22b511a4f959e1d82a9115e572cd9a50d40a8f154838d844b14bce5a81e432a84a00383ff09bf0985c5f0ac02e5048ebec6a8c2b41a6eadcaa 0xef2118ab357e00ec8d53b0060ffd858a172860aac00747af9eea356c97f219594571716a3e95475561573507de02f65723b0102cd6f98a7147eac0074628c102cd6fb1e884690be94534e748080e33d5b5fead12de5b2ca65923980116954553d5ca2d6153c568a665b007d0522ae1bc3cc42a9dd03ad4f70d4072a78a9caa11 0x94e3101793bcb3b1e3234bde855b88b50d56ec5e72255423030bca92a8e32cca05285602521368efb6721d0c478603444f82d175251f9a84d514864d25f310aa775a9ee072a78ae658ab30aaf5e08f65d8c5c83051556363fa01a808945598557af047b2c5c992d6151b76a57860a2aaca9b803b33d6fa06eab84a65b292407e 0xd151ad9551104815e90367953854c86ea0f4c0f7c00ec944f03497460a5b4608000401357c7501a8bd18af082a076df632aa2209040e53ead075e5aae846511d863d003b89906ea51b62a1103079acca36bf3c9b9f07c631fc62393b1e320076f7abb1116b13284b28c0c12aa240237a9579518942ab529803cd6652fbd6f50d 0xaa56a83d4c022486c4570c8100ab0291044956048d001e01ad015b15ac22514b261492570bbd0055b57cc8857020548a5a09cb0885705215595477c00170a683a39e0d8c1d28468a36d140c025a355414f310d793bcb2f9d695549242200425257e26d29b0a62dd3c0942f4a6981031060289cb01a31666056ba46284bf84255 0xacb24987c2bd80f852a218812f0aaeae2bf64d314d7c3f90cc807c68a0eae1907401ee3d662fcb02b00e8d7949245bc1e3bbd18ca007891b31763581d631a7ca792990a60055d84013ca8b0323164af40e8511100387f114a818524080580d172a005a1ca91ac8a18a86aaac274124fa0798c69e2cf852d5485711493410482d))
(n (l 0x80081586bc9c9055fa1ff8a5cd419c4e8832938c921eb615c2e2f838144676014d3020c56bf23997911df288512e387510be07fb040194866e6931d3013ed3561fa07a1f0a798ddb318e247cc65717e3345d7270b147d2c649824510a457a00479e80541627b0170e60a6a042183d83901f003f1d7cc619254806ca0f1b9394 0x3a2481100858ce13e0080debd04affa90a357864441c4c00cc2cc634fd51608472d120145002431165281524658a6a7d0c6595a204957516d4e310150a5601404520f6580534c8001ee040040405e8730117288512e387510bef7019db38758802fa4bbc829aa3bffd2f20c2bd96014d3200040041b1f271925e12ec90034c 0xf85d658a3987e2c4ea8a0ac73000e557f5545e354522ae092248d1e707aac2a32a824a2e907268511a27b8104cc02f14b9de866100abac5f5086466884464afe1629974633c4dafe81fbc2806767b8cba8c9136a147d4d2119a2117f2030a76b3bb2c8fb5a28c017e5aeb545cc83442888c06450215de894068a103caefca456 0xb3cb37e6c0b99567984e7424ca28196001e2b04a091bd190288111a14040148922ccb5c0041102215c1645477c7475e961a56510eaebe1bb53cc93288f588be59c24b69884d3016fd4527eaae4aa14190acb1d293a01282e2f81b94e6503146543d70a1ee46882098d02e67ebde2a2757e2344104c681733f5ef1519a211192b 0x56b818188ed1d8e8e755f09d1a6500af4861d22575c56b8860d3b0ffdee1901386986c3315a20403e832a6493158f5800ecb24993e00650d29b1e105c2020753a1bd508364193248fa4032bc91feb281985940d87699682c864689a331b631aea4b678634c216c84a3a90ad31669a2316a105c1c6c055d122b57d691a8ce0742 0xd85e802ae8915a62d49805c84ee3141445710037ed8e4b2a8182215c165554dcc3500189988ad9aeea013cc731eb84d501d9efe295ed61b53f957355489ce51b80a314585938c24864a01cde4af347faafc8e62beecc2ca0cf1a22468e60588ff5f3d0dcaf3401be947b0bd0055d122b4c529300b9718d0a2d286c46b1b92468 0x78000515515d2c335c10319a211192bf8cba26d7f4fa90a1ee32ea3244da851f53484668845fc0a76b3ba00b4518007aac1a844f94170bafa207aa1110de49005940cc2ca1a508600a98b55e8cf09805c1d7e365e8a2bb634b99028844118246850500fef24802ca06616506791b268891a2187302c4802f9e86e579a00df4a3 0xad2057183af80a08af800bd9482b957c04d09565fe8218ef145b88a57ec8ff1315f214c856f8545268523a80649c6748d06576546d429f4c38b66500c175456d8031c20cd624390a45a902a192d3c40f6816f50282a5217304826a1ac5e8835f989d2a76a060704c2280541550948c531d631ce49918e311aa637d1ba7596bc6) (l 0x423efa0149a416a8844077828a1474abac4172b0456332a1aa73a83ef390a4a3aa168871463dd1ca7f56a028c0002ea017295cb542959957cb02b7a2899756896f2b934802f6232840b35bf782210bd203f663cca728b2a93a48d535719552fd24c209656693487156f45e4225559a4586dabf690e22a3e857384c53105ca89a 0x5a51096e80b4016e3c5e9a1a148e52d93283c12b2bc20eb512990008c10a40b4342b0685a52397a61c5ca840c63a8c7a8a640001958c10a48e50c974c38b8f147699b4e62b9aacdab42a2bbca47859ea92bbeb17b8466838068628a6b5f8aa30a9f7281536ba90a9713be2bacc9a07f66e3dee4062a4c58a559a4084748080e 0x14b64a3256578059ef0ce430a30942bf0271ca5d307d11d4020022bdc4bfc14bb2c52f7c8b11e9fa1f32cd944108cc6a17d5195ea9e3a0655fd4e5a861e107c0011f5089b0e472c5e8e2d0318c12c1aaa4a683a18aefaafeb098bdc03691a719c4340ac1380c9d0baa352750960482d8005033016328a2616638057991313003 0x1348d94568950f55f9403361da6063ea562c0c312acca24ecb350f059ae000c7e42c531802f9182c57f8b1708562f1c235adc128ba934a109c542d8814972a3209ef4752950a292de8bb17a893234818dcc5107caa52c94be5059652bcc7d9acf0cd7583a55a950dd2d0ad21cb5b08272164008b4400017ba480b8a2bed1e21a 0x45706c493a64115c0a36532fa23e9de513d55c528fd7308660f569e44a982ceb58f9117ed5aa645a94034d21cd542d441f71bdf20b2a4f127436a1954a444080959d48faa781eab058e48965e8aea5e2a085e7bd0d88a2d27428ac04a27aa3e8583a1a53c0f546869c01118ff44a9322d4a01a690e6a9d6a20fb8df2c002c32c 0x24414d0f6954577948f0cc5ee299a2ead2aaca4da87aa0d6cfefa3833a972a4045c252b18d2555995cf51b51903150a2ca8b4af909639aa5428a4a2d216949a3e4278341ab54c8b52c40117ca40b486e00c1308fa299012a1eeceab114f03d5b00c163922591fa48153c4557162fc0c1752085ebd11458a2b012a3e8a678abc6 0x415cabe02689ab2fe05a1b158354112371bc925e9836a38b49d220a6c3842331a86354757c75d530203aa18f841f000fb0302a46a31361c9258bd1c5a06318a652882ad6ec3ae9c450340ac1381cea8320eea11da1988423390c28c250afc09c7394ac6988f91f40102160d6530525ade58128a2bdc4bfbe4688f4fd0f9966ca 0xd4228c2b24aca0130f03820045a20006c78c0a2f28afb016802dc78883e9a1b149252d928c3c12b2bc02c42d4c858b95056a5631a42a362aceae82968ba66a46794b00c7ee283a02d0d8a5a260d67871bc000e4b042f2f50bd179089f5aab2c36d5f843734847d01c160e208aca620c3515545756902b8c1d7d450e57c005eca) (l 0x1b0f140c49527c8c16762c7c88bff557a48587a4349e06c493a1c8b4a2da9700f140449523b1413361dac54c8b5a8069a4043b131ee72de685a883eaa2c448495432092a47629a003de690e729046395085107fe47cc71bd3833ea4147628069a40784a56001481628b0b2558240c439a7c8c162bfc58b842b178e11ad6e015f 0xc8047483481a05a51894ee5361da43a0a4118c5107dac56855c6f00b0ab39d3829ece1bd143b5504d9583e8645c48281fb05546150e15f843d4e31655235f4c78722a030182605b5698644c837c8886554a5021b031078a39ab00f9182e4245c22583a2321e031228b8b2f4060f557a48587a4349e06c493a1c8b4a2da843302 0xa5a7c5a53b94d87be8d21d05599441f55d462549542219f945d21ad79c4b2b9c47ed17684e0bc8d2046bd75f53ec42c139002087e131240342d3e18f8bdb263ea8727f63ae176b9c42978bc8ba52400d4386c49d807bc2b323e60b32362d147c983522fc04122b6305a5e90690340b4a3129dca1d79b0e680b440f7c01ee487a 0x2e551c56159e441297a95155eb48b3ca918266c3c8c91431a867556159c58f56a00d80010206b9c2b2a0b1d844745e853af03aac10a7abb2ae2f893b00f6d1aaa8a4d2928a68b992702fe648ca9aae0a27fa255a55796455e9a181502450a8c168aab0ac1788b74b4f9f41b543845e2fac8ca5010810a05d20b45d30ab0b741c 0x9079b20113ca62fb094af26962f700b48c136655545361c0d71c9484863717d57555959650896eb833a8bc8ba56324848095851b159d567906c4ad044774c8a1ab15055afcc39191f68225bd6433a8bc8ba5632484808dac7055614366a0088e001d32286ac5afc0424c80d73256589d8556350ceaac2b3ca4759e19c58f506c 0x66c3b3280c434a91ea940734202934b17fb8aafc0c3919078c00622aa2a34ad90084e2b94b8553155374391500f991572d50883a14231a559c51994542e551c5614665643d84a57934aa8b94839d4c97a5415aaceaa9aaa929c56bf0f02b6ccca03111ea34aa501cd080a4d2c5fe9325357e659003111ea202972a8e2b0a3322 0xaa4cbf9c5ee11a2ea0968d4d170c93ea5fab4c2f948c86c5bd515ea260bf5301422d9a617cbb000c1b140d79712d00308ae179188ab5b91ca48aaa4a114c1178883a159acb75c00622aa2a34ad90084e2b94b855315537439150b54220e8524542338884b4722a1cead319d55355525719cb954715853cb4cb20a62934aaa2a4 0xd75fb2898f575463504cd872f10601856ca168ba6166a48464ec0202378235bd245908ce3a11e2050262a23e26ac84c9b82318575868193334090401a8757e4efa2ceae0f845f12de31a9e0a09843b131ed20d871626749441f2b14506d48b22e835a80ca58176b24232940451490e9c16d4ba1e0a6c3b48749441ff65131e31) (l 0x34e8ab480dd5843c15995361c41f6194e308c5eeb5bb2ca7924953901401aa26195b20ee560cab8ca98d0738b329e32961955d45f69004003288f2258a72028035074bd35d9245411cca23994705ef130b332862b035b841f74c15bc8bd903e2f6c98fba11c5967d32c0193f168a3e445f80803534082338e8478814098ae0b 0xdaa902bd422d839410ccbf05f53014bc0729a242c7c837915b42af656015cf2dd40f4c16782c7c80f4782b32a6c3917ed82a645bd4c369031ba4a8f2883e018bc870d976ac40a611b058e4ac212c4e120a163608562f1cd00b173dc3c145d5be81ba18ad4ae92b48473c1df8c0f208622b24acd6718baa072189f460d51dfa0c 0x5d15c5fe0c042d2a2c8c96a5cd48a044002d4a292e13e03c00041b62157d55b51c7615bb8bfa311e4b62ad0ab4abc6a65ac353996705ce658c153952a657c67fa0bb101d7255c5422d8b7457aa4e8bf5130d32217675336a60297ca404a56362ad6a29780c2f17b22f10beacc2a1ee5bad8060bed05c2258030105600c05278c 0xea859494c5eee40b252527514042d6a2c8c96a11bd8a55d156b7bdd310ad329a2ff20cb791475954ec0d893c04772ace21aca62f75200ea250c20595a07f5b556757995b35164e4b52e4a01a7515d55670ccab2a9a4439abaeba30da5228e41d45a08781842cea5228b2725a846f4b53a8a5229e04495a352900da655adcd17 0xf35114978702c96b463bc8f155b02ccc1da05ce1850dea01577d9ace3a8c5eebcac5487754bd51df32e63485a1fe5152165e149e2e008a6382cbc8f24955d9592d0deacaa69144c1d15d85f354f836d423db46156831f00e62baae8c1d14db59580b22ff0752d8ad9aa5a97257515d5567125aec8932ba8a017e50e0a33ae8c8 0x5151ee2263e53485524531856a31069ad04469459f859d9ee17e9580bab17b8b371a81395a54120c9f0075eda08fe841d5077854764d1a0dd2eaa942805922a48298033d5a757655dd539159c24ead2a19546454588d27c390980d3abb2b15a1bd5c81648e45150467b46aac6851f5345c0394e4b54813553c964c46ca83a883 0x5929294c066b00b8ded62bbea09300cb2b3cada29a2feea4a948e537155c1c6362cc606073516a65c9422dc81648201d0b272b85197b43ffa205a7b40110b4f21a0e4090e169641f6942eb0168e64d240a8f2bb8ad5ab54ad0ab68a73a8b431977443e10dc2e6ce9f9350dea011995f622c729d30281142c76e4022c1348ce6 0x660def232fe22d5040b817979451778e6bac2ca1b6a6e2b909294c078146d4760755f41147ee424a4100eb5233cee5ee9c056d54f34a564f444a8b0ad3a4a54e649c882048b335df8009e6e37ab864b1b949653006aab48ad6ab6eaefa9d4ace089569d49e929516142418e616492255706ea99eb0b0bf4fb1a6497226959472) (l 0x7d118bad1cc0b5728ce4d2806ad02862b01a946554bd11ca200d0547140c7b89e1110ed56cc6551e8ac0ce5da8d422c4e837285c5f07ab8f43b55584442494795477c9b5008600d95d68d8a804e300d295700661cae38c6bcf15800e85118922461009953006ba818120b1b54b61a3b140751109151e14201806857d268ba50a 0x3c22b51dea780160b59c0a8e05345877a9446638de68beb46cd5e5574148d58910802e0c18eaad015c1a8a664cc8344198f0ee8bae5045f0fc7c87981a1c6f00b42a060482c6d6a8e016b67d856a3bd4f002cd684cae0c3d0e604045eed015c22c3bd4a2331c6f7015b950ff67bfab6a662c8378a6119a2e8ea919e093cdd95f 0xab08674001e1abc1f80a0f24468f5577d6f95ae1a8479ac9e9ca124a3f28403b8e4ab7caae0975361403ad1b55080600de566b04bb8a596d745388982888846d3276295209a57c2e8da6403a88d0687d90b02e5e28f5725555c1c63a28dc1e0851e8048f446b0829ca19a21f20b5f178e3b28f296af1202f002266ad6a8e07d8 0xeb26278b70d5534702498fef9317c2a8329d4ee512b05562242d9c98a92947192124c7f79fcbf0a3b951e446281c7e91f871bc5b19c4f00962f768d158905e942bf779210a78aad6e0ea20c0656d9651450a82aad9f81245854ba309053dd65602c8bfdc35345dc5f64d265709e5bc5905645425f54c12f7ce102616e646b2ab 0xc10add2b76adeabdca7caa7cace0d27116962e0d2a20152f564d0b5be416be2f1c7f51e537aab5793caae0de544b76af729f2a9f2b384f14f004976b04c902a8b1ca23422874ab909294c07b9522af1345345d4279b8beee2ca7ee2263c40f0afd6351cb6442918a0ea9313bc890529d513552b3cd9547c2b48a26120ab15c94 0x55d509d930e665c0bf89582aa092f7d102ae5103088b893d0644012ea6dac5ee010a650b8ae0ee1bca702eb46e95bb56a0126c8d38d4a2e24f42dac6b1a004029555c1dc3754df50302413e558db6510b9420d49317b919e01a6ea2920930b27af790ccbac0c29c28809886dac5eefb2df4bdd01e992d89568b2994a553b8702 0xc00c16de0436a72818982f1e5265da8028cd58c7f53848095518155b544cfe084538c303c5f1a5397426401ae4186ab5a31ea22faa8a12ab6cb9d0f752d54355ad18f5117d54594d19a719a31c5a4654af8912fe5dae10f0d5e199f199b35be68bab0a66aa9cab02ca49555631550500e2f712b6467b8bea9afb8840f2855565 0x91e09823366acb95119af281e9e09010aa422dc28c05af13247734473c269624410040170108c1904ad015c1c2a06163328013f55fa1d0a381f60181e935cad501605045949aa46638aa992b400396862b01d547054bd08036d40c1940308b1ac5508cc473efa573ad68b01d9504b86aaea8045e1fcc204caaaabad1bd576552) (l 0xc2404daa27e98cca210ce194e30c0f17c694e5d099006b9061aaf8d32aa6188bead2856aaf29a6aaa2accb29256d5ea58bdd6156f173a1faa5da86a8cdf9955117fa617a8e2ccdd95a53b1f1225fcc1548f08362a7f073e1abc1f89d29a2e8caad2a66dc5c383bb02fe467e9583bb29d592568d51a506d58457b142b74f56522 0x1221d973c008101cc138a772095100422b10a702818328b1b78ac17d06628b57316a2dccc11f419c7390211588503064afca9334402d2445836fa2866822ffbeb9e0a82a15cc138a97a3d020032dd4514dc95f91027292345cff5233dc677ad62f7b7d1fc24061936aadafc69c2570d5df54b0aea01809aa8a7610f7c7860aa9 0x5f4504bd6ae33de69aa8dc42943072004b7d695dda99a185fcc8c6156a372660b697acae414d79430bef093e3fbe9e434bed22a81cd83ff47119cb15c62d4c6516ee52bccc55c895b78d54451d1cca378a192794401c2adcab80ae12b86ae62bbea219808b250947958309e52ad440198a770e1563148557014ef570d5f45609 0xa23ccee3942297e84129d097c586401a3444cc318bd6411b85329f3a28145bf8fef3f13b1e6264aca0783d04b91204c96885d00112a52aa95110cafd35819cf0f68b83e4573dfa17095522a8251874f1e5156a01450cd0f370d5b95731445f3283c21c0fb05bd87a4140f0354058af7d2652294aaae0e454dd5b757055c2572d 0x147a4f82cc08512d4cad1a050341d140b83232a782d4b945f89c4f20d7bae9222c88825636fbf0a60a68818aa940d48cf300dbab9aa9f29a2f17b83ea01865ef5717d1d55b55f05a4924ed53001019ace37f0382a5e9f426ca81031113b611aa01477cc14c1029572770f24f28807d070a8181b51d8f41147ee424a4802881e9 0x5615659532c7477ad51e507d42b768d34abe833434159450083c21c0fb05bd8281e06a80b15ef32b2c14af53009da9dcae32bf0a76a818300651fa17095522a82518af52f9c62a940d48cf4e55e2f3afd034159a328a010af5300772b8ca60a670062aa5035233cce1a84e81717c690e910b870ec99a08be912721300e62b034 0xe8a0255935409204d0f88f5522d69239417161b7cb052bd4ee1d4ae2ab8eafc2b500936469c745e782e1fc19d31ac680100af5570770e753a540c19458d4857014542bc7d0f329c57389668ba06a467880c2872ab88afc2844d0564562f700d4157bd56bfbe95ce99a2c078d46bd9655e39aab3aabaa511456077605fcab5581 0xea1fbb27ea4c129d4a8534155c1ecac929d0ae33960a57a9803b95bb56f55c557195cf5741402c1c4b233c12202620eca12bdac1637ba80140f4d4a1d9228668a129a0ad16c96c9a80452142e1845c3f8669ae05cb9040b930281d933434bf86a141aa8dba448406140506abae45c7811f228ae0e85fa51a0b49a340a06839a2) (l 0xe7ca9b3ca79a8ab17b8448f54d906c8ec3080c0682800a50dc29e005829a78afaaa42802c53365493525d64c412dc4dacb4485502cb25589597547d42058b0d524e0692b2c25985cd961742b6676cc779a0ac10a0675cf9f189381c46a900e83b4693ea293e1a3eb4d320ed728859491f64441b7f72cb87489080e817b159a3d 0xa6cb442564bd08a2f40088d086f1a08b204b24a616c9b08075246a41804a4a46a4517a52811bcd1787863794828f52130bcd1f23064d073ea0a12880f68a48d58468c4cd10ea5229222c7282406df8bd3349740cfb1a0cda855b215523536d51e599b0826846291aadd2d0c3b8677c49797de241c45a4a9caf1aa48b012862e2 0x49f1fde2eac25ec6e54f0fd6d98ba76bc3b9a204acbef28cf3f4cb6418f9a2a1b294c90530b018c70a2568a48d58468c21d4a422c59bc9e544dcf533c617461c0e1ad247d8caa72911048007f98dbe02120552974e4401a00125e8c12885fa99256100108a2f4a5068bc3c31bc13a91de5e68cdabe460d2352904d2a32994639 0x40bf21e63284ed41154c5444825f95a7929012d8031d4cf791a7a4e7291ad808780303048686e54f095233d6295d2050d960591aa4d0b8605a40ac20044679c5db895b6703ea2354b80dca8aa094674b101d0f70080194cc2d455bcd3d511bc739ca46a37a86c88d55f847284bb0baf4aea434ef2ca6ba19b530b11bcc04df28 0xc675115b85705702eb2ca6616f1ab40a4b28bbf1d88c132a9a45130a1581567325a26d556549553742012255203f281e94e5fb51f4a0234c514b8c6d5a70ba046b4ac85dd922524d48af345fec4f02ca62edccea9859e6a3ab50a237b1abf9a3c89b5038fd23f0922a9048545d992a490ab2086f555103bbbeb29b38a6162378 0xda5512b3cd8f52494543a16e159ad45533ee098ebf92084ed480551954b5ccbbd02738085e11348cf98d01a4e9047a868178625d49a4bc2267602026591d795924aa457904b28bd3ed4131d7f24109da900aa32a96b9977a0040eae11a408502e9074aaf4558130c1ca5a7c8f5bf50bc33e895924aa263c4c7915ff6097566d5 0xa87bae854d496d8bcf7aa823185e590401ab0040a0d0f44906c8237881520940d474002d84cf0d7f7ea7d011ac117c4b7fdc898f26159c5433685ee56409af4228020001b1e5199ff19fb0bc7460826583026687c44b2930b491ca0dbea32dfe9ba5e9991761467d855b345de5594da2530ba0d4c511bc423114ad7f993cb083 0x5ef6610ac1f38384d028a7305ce2f7c681c7bffc2a4c56f2455206a822a7ca0eaa8906194a960654e10baf1c8a4aa9eabaf0be43980c1d97d284ef0c0562879662c0235e0125f8a405ed9ab42f5c9ba03508017a634061fd4835705ff04a6a8ec992d9e5fb17dea20f8714ec5c0bbd9178251521476281e839493abfca457b9a) (l 0xc02237a62ade49f2bbc906577923aa8328cde0ea06d74614aa862cac058ec29a2e952c0cacfa4e02924142f8c8ea49d43c0428f952e03aa80485d99b8517a62a1284a37abf5066927567d76c41bafa08e7aa0aa8a94584cb28cab1642f84494380a0c5ca30f05780580f2a92aa229a2ef2aca6d12985d0601fe6237b8be0bac 0x308247e1ae47e2bc78df752dd5d354895871315229155c5477d2a59611d2b7c296bdb106ebe8239efda221426984e124b7821791a489d0be74283407cab8abb190471d54154e120a67d02cb234e90a14c0f512a49d5fe522bc263afe4820825521732cfa01c94d5249592efd493aed88375f419d5719d743cab29825a2530ba 0x3117cea55d54222facec2ae2a732bacabcaadcafeaa9ab17bad2ab62974afc2bf4a96a85ca962af8affa856ea82bfcadc2bc6193d85ea92ea3ca75579e44882015cac10f60802594f2558c0c222bb9919e6515457394f38b92a21000221ed306702b008998c6b100679e7434950d54501aa265cd0583af2f57ca96a5f8912fea 0x485719e2ff6e57733cd2c1a13041e8728bf72d3f2a28f52580f0aea233d2b5341e0050bc451256f92a5857500c233c1359d4ec21eea1a874f8f2933594d456b0a70905b595ca3caae8a899fc108a1aacea76017700563c91981217e6d4da959190bef60283c53200d709ae538419aaa227e0285f7a46352a00a9192281a0990c 0xf3a2cd5cf53f13b3e63cc515562fd0fe51c0fb07a4141aa02c8b92a21000221ed306702b003c2d01ac1aace059650247945f2a64ca2aaae7a806eb2b98aefa9a3e3c1e825c94e6883282f00239ea381f60f08ad488a9e00582d6812a3814cd172077257f168a2537c943a7a4cb752e16301eeaa52b94aea2baaaef2c0eaa1bcd 0xeaf92805575555572b152545fd8d0f90dd9a838147c52b36136c1a2d388a11c47a902581d62c4fa0d43906b54f8f950503714dc5f95126a8b06dfc192d245129874e2e8da96686c098a84bd3404494af52ed4f4119f022b98100f12afaa29bb8a018c0a6ab8cff428b0129d097b20d101a0c64cc5eb342e503c820189cb5329 0x68c0221ed434b01a03583559c0a68dc6a0d19acd4bd72ca04b303515a0d178c63588f0f5514d1581e59801a84713300110f69823e40498c6b13f49651a27157b53be932fd420768b2f946e320a6623897acae120a472c14d79430ca17de8506e222a860bc00976a92bf8b451299940e9c02cb153446503c401e8ae5aba6aeaac 0xc058c07b0f853e940c19458d5957455f3f1729a28a1d3e25919eddaee679a5ea0154960056e95e34b957e5805403be9495a2817fe35d5354d62e75840ab52cd56f57555d757cd5ac0bff0fc92c2ba806234e6baa6a9406105114b355bd6035689e2abbab65fb57e54bb55c148cf5b55e300d1c40f2ce27b00ad06a1982a6a2))
(n (l 0xf152a24d5219f39845553568b03d325fdea20f5654d1f748b87f0170023c7e2c26f9144a659ec16f0e9d1404ab26a812409a1f120ca4e2d247282e2c36f972a5d2982a602c603d87ca9f6ae72bacaec2bc2b04a8403d8fa1e95a0be5de54b540f4100c053d87d2818328e8a9a3ed4024d91a721579e3f80350b6b1ac34766801 0x23c85ba6dfc344712b55cb2814533107743b686790ea40a8b87f09bfaa6ab9a08a712b5c9aacc2541720912d70823f140a13548db8283c82e1fc26ff74209862dd1c4ad572ca0514cc41dc3941a238d6a7180ef7939898859a8e7b3192da6a043a8b87f09bfe05b58af74301d310d63f83185a6da80c03425f0e384e336fe823 0x9605938a4ea9347516c043c018180d40bfb100a695c694c1a238d74e1a4f1a4b12dead2968a691cd17498803dd4404c43dd4b9f75950658295429828c17039e139c67f9a4318feb92b46ada280422f18c553518269881a2181e347e18169651c4ad5781af793982cd4f216ea66072873d868a5b439ecc64b69a8373e1ca05174 0x68168948823e79674ab82bb99e600a52d6462dea760177c1104671e4a5205f597d5b5d2f2a772945de55d9533500507801809adea7610f752d43a74b18f14e1202d948155f15133f821200530962ff52b4d158454dd5538094f2d529aa86ca38ec1cf55542b778cb2ac28869235e9b32b5495e8721a4f03f28d892a47613050d 0x2507f66e3cfc7c8799b1a9ab816c2133534b6fc900880d45c18308864020e612ed2ba20943645029e0b2c22856574bf1dc03db5c29d45183614a679d50ff09d63014869623a2a127c7f78bab102a9e1314581fac5d3b5e44493247734417de256e33ac42c026aa6493940124af4312b3281d3ab8bf99a3f79aa0b17fa6cae9aa 0x2250e40608f91f15268010c551cc683b82614ee54e513ea502d0c3b85f7a685885804d54c9272802495895b58fa1874f100ca2baaeba9a3ec1cba8a05d48ef2a1fe11a846ab53846ab33a64fd461a1c01b228149a2b8e380fd48980001809a1fe72282585461a9e00587f1943449335971254860fa0574cd590440aaa881dc3 0xa522ebcad960a9045571c5e384c2907594e34b5388a51ad4e217d1412e9d06adab3ca79589446f328ed2807b99e6f19f4a512be677101531953946a0d33a297d282fcc55267859a4cd74e0d00103abd1029051e406104d2946a8b1ca0dbec109a0e60104986a7a0403dca698ca07896a29bc8a4229a83d17a01a5f266ac225e4 0x6a100e0f8c2f2b8bf7a883d92ef41f6b8177b22f090a3ed40f41ca4d960d522bc615a5b47c28c27429e47aa588583aea3134fed48f52a1fe69ec010ee2748020c6dc55185696d1f0a47a8c27429e2e1fc2081846fcd08db1e6a69dd2fa4ed5469bb9a735e669bd10f9a6b0c65e48ea3756cc580008030ee2748ef570a4e11e6) (l 0x853cd1f32b32d4ca530084abacaf0abd4a100c0210afa00c33832909c0a3ca467aa8b17fb88b052ab2a2561d2806e2a84ef1a8f7ec9bf74d52ceb0c2c96bf148213548a2f644e1d2d5d806a2c053fc51355394c2c6940eae4aa641a72b0aab56861993749627f06a1c42afea9abffd140ff0e39eaa4928bdb0bd73568d419374 0xd0a71909e8a05c191953c16a5ca2fc4e2793cbdd7491164441b7e1353254c15a909d7028f2919e6018957494530b9459d859fb487b693e2b047112ea4b2b6af0da86e9142c4a0165ea804329440180401509577d5e1530533809d7028f2919eb0a9a3efd10a51c0fb02802c248d82700d1a7e98326c127cbe11a93565b81ffba 0xa8c6a0d4f888557942799ae57d69f15f504cb1461aa3bff826781411b4d7244542e0ebeac0a144aa83eb232b487b69b149f0d42b00297241e86a6c140c24656f42abae293b1514748ba867042d9a87b89d03b40fac6a5da43db411fd083bc2aa83b6293e1a8451c90cad7c2bae730c35186e560e407a7e091a028a6004db355b 0x80517423c85ba170fe107fa2054ab3c0c00f6c4c2f94d92bcd3774a8020e35a9c82e9998a96aa0da2512b4c846771f657ad446f0cc5fe796782b90bb99e6c5aa76a9f29a5535f94f2dc29e28e3b073c2b700c625957d56bf78d22bf2a76a1e290ca852bf5980d10141ae5d20ce3dc3501da4e89127206120d135cbf04599a1e6 0x6a100e0fb94959045f12de55a8082455ab47ea00030cc30ec12ac310c552952a55a8f8bb86a595db229082354e6784a2954844709766ad0c3f122a7ea00030ec552952a55ad9422813dccf13758311b455264c447fc5130be5208100ec2b83e3af9e42dd0281300012a4c092c42c004226ba901343fc12418013454ae7498109 0x52c5ee796113c15c85dcc4acf30f54035715c5f6794413a5d383407572e82eec5527f0d4214f69bad08453828975000d4809a1fe180f9524d496597500c861793a503d35c347c82294f56604e513b554cab55b97635cfe6b14f5436411bc4a292aa74002d84cf1d8468e9a828179ef5504630bcb208c013a6a56ecec005bc280 0x57cbc763896467c1aa1179e0ae42ee6798043c2e4870734a14f2b14fd40c7c398004ed4b8554ba6a395192b2bc02c3f818ac9487140050cd42e54f55b0517224157244429284e957341bafdd429f7164a21e23a99f49d2a701481e24142c2c940bcf0cd5cb5471c020e69a0024959946b1f430e9e830fd557511bc12ef29a3e1 0xfd545be2e1fc0c4b34e9cc180a9bb8c471dea2022e12abb109b66ab213c3441ca581511da2809f6887ffad3e05c3194c755708a2a0cae3ab8ce313c886c245afaefc2c4a4110fdfe8a07f7f0312cd3a730602a6eed7209f6887d3e0c4738ce77ab55ec49218caae16052956e2d92dc75347cce53354c0218aedabc6af72a6616) (l 0x54ed41f18c7f440172adea601c67347dd75431532152c5ee7961a2661868d55a163848b0896ca8dfa68da5eb4f8be0c75888141f326922867d3144e1bd0e2354ba301d293ed323d7dae477af484506903b41711433e98a270de8711aa5d180e8f5f0d0972fad34c83b5ca2165247d91106df186ed8b55b8ea4278688826e4955 0xa38889da958ab7ab8ceb1fe53d58654fa5081e883e58470adf0858db8e49c026984e14aa89ec5e4690d5785f3a141a04e120a67d24285303d44a93a584548af20ba6010cc5a0da2512b7614c003bf181e41046f18ae18a697d5fc9040803f9495556d732cfa1f4a52aa0ca103d10784ff71c8f6f4e956050dd325986417e54cc 0x68173861457a800a62fa7aa681526adc01edd252694900d08da5f01711b5cb211eede84d2e8da647af89588de30a2914fa1aae021b857ad4d8f208aa28c570c534beafe48204012aaadaa74a303cb02872bfad563f823d5b246acc552678130cf4a85c1d7c825b296eb142ba52043f95c955a5d3c4ae0a45c1d2788001f4363c 0x807970d5d8515bb1380900c458847296ca9c2956a5628c063544211aaef062da13008c9083fcdeb504ad6b00ab70a05010186293b76a850281a994481ba0ec84d2ade00c07784c24c954806004d625861403bcd5a5e38361b34053245d8a8b6ad5a00183410a13a5e903b29046053480c7c1a13b52914ac55bd52240228b3307 0xa8047b55e951a90804414aa5a1942a81c18ce1cc0251082182a7aabceb2825855fa47e3e4094a21b20a0d744092a318cf222ed53f5f817f0874da0ca802b668b254b9462fbf00102c5661409bdea702265638572cfea7706026ca306c09c38a85aa9831130ea9944821f4911ba1c01d8618c44ab2dd4420c00209aa8262d6b2a 0x383580aa59119291000a26ae12b8aa1f242942e4be8765f4a13bc3043cb3160045f358618de4a94c541ea1d89da5901a2b448083c0778a12a9038e2a58a14033cc4346568953b8882afcac22ec428950f5b590b0230141dc7012506f728144490d8b400068a2db856f16b618c4e143425031ac7bab76b1cac74a6afc4c22886d 0xe1d442d58c5072e447c0a054e581325aee644a6ace4a499e5d8f4ac902c41894bc52f5490767760be26c43fd131084f2b240bbcd65b2e5d81894902c42f14bd57f15405d82f89b10ff44c4213cac906949ba809f17fc3e8a14ef00210661b94a0501018622fc44ad0ac48a15b9ac7446b15a845f14aaf4ae33886e2fbe8a8a29 0x4a8e031c2f155c77f14e28da81c92204a8e00c431d4420c0020a2a8262d6b53ae832140242c01c4942e0c185804872aa86a300c7527958752401fa6e831cd84287d0c004839987418a4e540e031c2f144217defe29c4f281013c834492615b915de7f9adaabaac5fe010ee1442f1641550b405708da81812017242d4bc52f550) (l 0xb5ad4e41a2486c401a4f03c208ee559c7d469989178a5ea93ca5c0300b2b40ff2029c026114430e835d0dc2b9ca7988de0e3dac165dda321463b89ffa8cd678404942e0c1984d2fe29c4c543b0e05e4a68928ab42ad1aa099e62d500d6a720d02511de5dccf324c04f120642c928024026e4a170edd1caa98a18063a93cac3a8 0x92b31a67946438d6989ff4f57e01d37ad685aca68bd57a95b4423ec5df571ce01342f143f4e1960b38995a90fa5256534cf2942a135d04188de0278c830c7f17cee711249856f4b1de272a31ed100c85925004804dc942e0617f14d2713151701d8313f9470145546119a8268da81c92204a8e00c431d4420c0020a2a8261638 0x66a62282cac840e06a430ab42a41858e2030c3066f21a226070021447797730f56215013e2958ad5ce53cc73145472415a9c480a6aba0a213871150b5fe1190b5188060ca3b996bb3216a3eed080608c198402144779423f348903cfe312d3fc39540a21c288384cad44f50ebb3a55fe16035ae028e1a1c60cb02656a36a9122 0xb0b3a54462448c8051c33d889994a1fa191e79d5d8054e143cd6f910514cd6d8aa7380f9a268eaa3caae3a78a0278105154e38ad4035a9d638c151249d242b710d7552db6be2c5ff5a08850aa322c277940ab62ae6660c45b70b82a156335421188acc06a4a902c7100012c30ad1838688981c20c620e39c37cac96e170542ac 0xa400aa0392e0be4297a917864d65248aaa545d0d7046f14978ee84613628033132262829a1fe86115578152a2e86b805046f3d8027e148e958c8e1c56aefab44bef10831b4757e33800325c04a902c3d43b0ca531908c0284625c26cc2921aab72c383129c047551e5571d8750fa30cbe342ba56ba21442379184d8b530a584a 0xa621ce65b6e2c583d6045008462e58f969426eb570a25748d550151981d2b28a08b828869563b0605a494653c009aeca63a071f839a105a30a0aaa40d70d66c42884418457155a8150b24a0a1e32541740e0c950b00278105480100851012e98855c045130c8906a0542c929760383594805209850b004020161b335c630d155 0xde845734eb959c8254ea3fcab818fa70acaa8242f5246a0a88c0283610e2bceb90c9359c6cd3e6ae3fbe9b44b52801aeb034b08de872c95fd21f8687807f024f14ea50a2e2fbcd7389ff0a2648b1010d6a0e20043814350718422890c01cc425a48befab89c29c6a61a9543454fe02c9587822ff7fd4e2a124d7855d541215b8 0x215fe4bc7392ea100c19341cdd3f812458808680b77295f85a28822fa78a35a8e03f51e538530d5ca528395446f74ca23fea68ade6812a24164ac5c14f02f0a098bfdce0803c019656aa414ee17deff1705cd04140e02e480230d5d0238395446f61541217a92360d4350a5440bcda35e61913a0fb1312a68aad450968003835) (l 0x73890233dd051936303e495dcde75347d5b5a4dd35fa5237e842c94a6bfc7f79afb07efe220a9d105192e31fc43067d7e56881b08a27aa68a9e8ab80aa5911da9af72fc8986141002b4cbd01411410ce3288e62960a74176044f1d580ca7c259118ac2d010fed0088c96305319292a6d6692b10ab527c270a04aa59a53a055ca 0x4e503e2ff3b14ee38ae11dcab3bf0ae6aa0eafd2bb0b01ac18b022c1ab102adaa0f9cce15c5bfd472b4973548ac65193a46c3d107ba51e55700ea88010a80699c5059301889840a5c11e517ff05d2ae1c5f0f66721456516de36161254207f9083ad3c2a550c519166b3dc6f9ccd838f7f193e0e9dd753606095d5a57497cb41 0xd18000542bc7d111a816a0a2e25845e112e16b822e7cacae9c1a0020757f716b43a54f4398100203c62a92280a0622c508bdcd514cf04e66c4c9cf8c9f074ef92b8bee72ee6f3aba4be5a0b9c8cf4cd114a0807ab381cb7af05d4631ac4bd6570635a1a565b38d69af05d4f41fa60c8901704f0e5aa16b65130424132f096619 0x956716e35e1f915e350a74a933f09c5fe1c25c17c8120385214c84af13e5d7251d79b436392ff41d5c4f9446728c426c5c462c940525c44c2cc7e1a1eb50c644607608c0f501478b9707e25395361c6b53e148f258c8d170cee0865f78a4630aac14a418d16445d680920514134782923941af6e6a8503093b0b022c40b490a3 0x5a0b9d115192e31fc43e680e0d253636051ed21600aa070692994b17fa92a040022118e385a3974a0260654013a00adef341724705d1b651b268965310130460b21f2504afcb0a0cab2ec5e80a08a12615b8462ff049719443295ce504c3275a886237c4ca5d02e52e012194aceadc6d429d2a4cf9d02cd536044f2ec970090c 0xf1e4e9c05cd9617acb096618b6a0b8ca7281e237bdaba313f55755a34092d248c5050309008c2d024b491a354a018ba3a5115f737a17c44153b5e909532b731446f9f125ab8bee92b54a2a46c9c7ab89c4e0690521b232c2e252c5ef18a9b1f041e76a8ca3240a32dcdcf8cb3429e32bc7939801936303d1c774d5cf5741603e 0x6006157e5455510d425a5051898a8b06df2886daa18abd282c958780c007ca30280621c90afc28a8a0e16e051b1928d20849b748c0435110b62322faaa4a29a44a11a46a218071da944440e9a9a4365e3c9eee451042586544400498b67117782f28a632ecb578469128868e3840aaeae84d9581650355aa516022f0954d20ca 0xc098c5feaaa890471e3e5288881d75495465b9b9f250e8a9308a2004588a4197e1966853cb849ea4c22890f280498bbc8bfc48238e237846312b12a01b8bf01ac94b1d29a3e2114ce621c8416dbfc464aaed1a43ed0848845e008c240590549a50a3e1bbc08058e1a04816707aba6a510040eae0136667cd43f592543339c72a) (l 0xb80f7a40912b5b8e4e35ea68ab48a31292615bc94b85a7514a20081d5c131d288defd28aca51a880a0c3c149c0e2c2c0e4952b8cf1e38078626ace80a46469d99508ac71f2865c000e8c012410144d50a46469cc548daad819862effc9492ad3e8de4b61c47bf8c8aa514442c4d9dbbb54fa2e0b606215aa6cdd03fa301cc440 0x481754542a2c6250e2bd96fa6c0480622c4108010af5648f729b43046e8ba9a2b11008484b5714457e14026006259911eaa47a070397f630e030f0527038b0b039254a51ff003714d156515c671014fc53c0d150ad06802004227142e211f17fb64a0e55901724e2b8c35256ae339e2a6030c4950d9f9027f0e4cba59912ec04 0xa8da59ac2cc1f8732b50a7b2c6cab72ad8a4538143d83150d8c53956e3013e0d431253147e1b4746cad616e5199e10fd602d8a7b14047ea1d16678732a5e1f915e36ca457bc4a7bac48aa19caa4cfc66a1c21388d4362bc3217e419965e0331c7187084e1554a8119e284351a2e241f859a6c2317616a0c735ece6103a8f07a0 0x54020908514d1f635466b9fd530ca2288a81226021a6cc120148e960d4312cb8aca8ccf087ff91e74b315e6859f8a50a3714db54fd1d4a1c2134702982481346d2da42cb19a6b4083250175c130008248601285a11463d6134a8119e40518725d859aec0500cac90a2e5d7fa30b0e8740133055780b099927e82bd9aea0104c1 0x4995b0120b0e18564552a260ab72c15282a8ba04101c76171a057ede4b8ff5235e280674e228ce30d69ac2a0a337cdf3dc8815fbd827a500027ae04e15ae42eb09a0aaf728660145d12018874aac43015920841807f102519b62cdd0451b885140074b8d0c4c955ca241740048554705747d9e9a507f0163d01e04825c4992ab 0x42ee6240f3ff90fe8fe529d2ec0c08318336ae948a92304b0945539965749e0c04540da997546c042291085f78c0aab58f831f54930adef365d404f8cdc5f69961e564c70afc2a9596fbb0e3d57dd6732f09f2dea8da793d56ed5c35455030220dc299d4c8508b300c201811fa9030d4f856f966750b21fd1c0b9c0305ec19ce 0x6a9882780a5604d03036be36b62cb559ce75130c413c61e84bd8909b9483f990b5c21b7c43d98a5136310ceaf365d46324df650176ae3848963e0c7d50add545a84603ba3f1ff23f947f453a101f92418c197032147d56a1181ceaae3ac6b57d9806100c52087f8e6a93332c29414ae84bda783016e75e4b8ab757894bef2210 0x8825f8a410ff4fd5bd57154d81ec01154752a00823600310154cd4009e9482d4e02780bb63117dfc192615b806aa2d40ee888410a64118410a440c8190a3eab508c0e75105d6af44cb80443239aa4cccb0a5052ba12f69e0c05b9d792e2add5e252fbc480306e122a8b827862033ad87a30b1e0742ffe97e17c0187329e2b8c7) (l 0x88b85e0299964030a8427ea11fabce692b5017187236c6c411ac8b85e0299964030a8427eaaf3ee6027910acc40a191ced2240f33495a82ecc39030358d4a0c9b00b0221b31ce475060000cd4a2f00c0297bea48479a4a015d8f5204b86022c40ac40cc27096e433bc9bac46a742a90a082018ec2e340afdbc971fea46bc4f5 0x3fc4bf9daa0202958db382f476282687c45532ae4843af965b66030b322b19f69707b1ea42ea9216c30554bef36014dc0215e216ae028a3e08216261c0ffaff80c2ba258ab129d8b65067b83011036049633cdd8225fd2b542d6f36a8780fe0a60b1995b0dc5f8e159445aa096cb42b1fac74afcad942cd49081800033528c85 0x58fbe80a9e8aeb5d833fc4bf828220021a24daa0122988ab0cd0f3a06b2a809040edbb2933a0a764113423594e82809a256e910ae013b15186845894081dab5d1ca0dbe76ada402049856f0aab44b3426e90007053b202a821238020500d60208616685a114343c88414bb9809f650b352423ad40406004d0ff061f720ffe523 0x870126c0220c21a1101aa5719d8c4d62c48b39c6761c7ca68fcd6af990d5fd50c85370d0578e2aa1ca9ca9c6ab7a3ad49a270ae1ab80a740d655012081db765267414ec8226846b29d0501344add2215c02440ed58294c8230d08b12830fb907ff293b54082d8b18aae92528dbf0aa9b6f20804d1906d91949041b6b670eb152 0x2c62b4aadd68a656c3416b40b68ae1100a37072985990ad54c64342094e8de7fc8db98a8414fc802d68ad57fe45424016b42fe99814e99c53781638668184c13f2575a87952ab892000e2995b0d05ad08c2b551dd0b67226cf28d295c758c8841cbb9b54a79809e491ccef4680ae414d79433735eabd0a5f789020d4c8508608 0x20641160cf325ea3428daa33282106acf2a2c8182828683800584df1a1440c814820051b0839d6525a0aba0dbe6dfc59a1d7d7f468ab001a01b0b34d12881e0aa96c20dbdbf24440f43048395006e7d41a25013c9a0e6cba0bd5586bd165aa5b089b33b549a1668725c7506894bef360011a06b0c2a18538f95c6745366ddc4c 0x506f978e0240287b06c1dcb41ca2a36be5cae95aa9ba1205887729dea022d266e0c63fa808715be9b02800f12d1e84ab12b0161d62d58d965a5f4cb653565cb914e051f27ca8c034144235cac922ff717c3a4ca9740c5b106011ae1a3f09806a42a92615b81fe21c254388b4ea1722e8d99672e1f00547340a33dcb329258602 0xa6aaa2bfea1a1e760e9142eb9102bf7b3240ecef9054b30ead61d35c4d2a0a342c18bc56a453a18029cc1ba545a805c1b2099fec90a1f190cb4f418a0a6a3ad06361c553bd62f52c1cc03c4b528374d4404c4ae0483c5230b03c4ea0a4e5803c44a2b0eae9aba05a8c5a0499187bebdaba0aef1c2f470a0aa7aa9a213fc4c0a1) (l 0x265443172c1648b4fd8b13a0154c6e28b02a8153c21a3c94136cd8468b812312ac3a914e05100593d4b8d923e8a2854e950235c95a20278e07fd7fc6257021d0f25b4515444951156a8cfa9e03f80b053717e2ff8f9438466a950bc450b7b324280ef919843fdac054b202ac3ab12a0c7f74430050f62a0b71c8aad61424344c 0x3a17402075142c4aa005ed174fc075082dc3898141b9cf6312a7b08a72fbd005013d33c9a96b71ba2a79ab8cafba85c8f259f0feaa05af40e84325a5012b9cc1969100284f255c9514529156753d0296196f9a00cb07b170570e260502a72fbd52acac7ab17aa38013c534015c5f2a878a914fb55fe97a0743297f492d4fa5ae 0xe925a9f48986b899510c67804a60b25722d08a4e695023343d6279b4403013e2ff8f96335d48900091329a3e642884f87283629e4afb2880b4a56ea346c202d292d2350431ad42d0d0f0d8d1288394c18792ab2aac2ee679809e16ade5c6f4494f40808f562f54704d28a719aa051336ac66e2fc26917b9493b41114370e1b14 0x719d186e9aac42c04e2a6493942404ac85513d16009d67415c6720c04f4d1132c66feaba2a68fe289923f16759f8802abc0e119a9c51b58c8b119acf2e8accaa2ff451512584c4570250cd3510e80642b755615324c040296a79aa28a770f15b297fafb52f40e8db2b0c6c868d9a2594c40ac29303c55182c8a510da85575a0f 0x881002cd490875f2e80002e4d98dbe01060800de5358000cd4a347c39d981edda360a0a0416208f357196085fcc03048a64059155ff5b0f1451807e1dca172438348d6f02a71a3e4f54a46c87415d15011d6759f92198699e1040155e787fe038138ab11394a704848625677285c90e0d235bc0a9c68f93d5291b21d0521542b 0x68e46ea34ac55072c4339bbc20c6363d46df180be2824028153a26212c5510dad500162c522bfccff5359460506e8aa3aa28f97dee2fce543a0ccea29110e02cd2aa9a9503d808ae6173807069928830b80585d55430b009362c11d83f58aa2409e1ba0d273ca8115852f0ab64008120618c1164c006838dd52e8098d0010642 0x56703fd7301389e54279c300730c7d880d27051b4f00c0dc58675956752be6050392440951c03fd4602faa098b5915e2e2645425f86ef548004d1801c7804f038a9ab46a7a284a80078ff51886b2a6284038a3fae176e8a80dbe482a2c901889ba0d2f5749535097e1bbda353d144358b20abe7806b2cc68281be21472309048 0x85451f48563238681287e86479e75cc2ec158e31dac06b5156005ecc90a003cf7b54d2b6ae32204a91a0db45147d4856cb14d4d560163150495f355555651a6646fd5c78cc005028027854f62a88716297de0e39c205b85c630c20c2e0310d650455a8ef00b7c701184d6a110616f25f153153167fad46bb3915c98f0371e4c))
(n (l 0x300a003c092aaaaae38265c204a6323cd068eaec438154d585d0869ed4e22aaea5e30e6c41bbce2585d511f55d5425cc2ec146ea023426c1d866261487ff74160463c2a126b0aba85637faac05cc232a007619838f602d4e1eaf8f8e2f8ac82b1ea093983581a2637266f9d5351a1e1b1d402d464950f5d807fa9e6834756575 0xec98a2a21a87362cb4b32a9e405124a16059d8e85a4bc5c14174852020c8aec5caea34dcb5382819816cc7440e368a398056a7320498306a505811016382e81c5200b022382bf2d20d800ba31559803839f44294c8ab24a71822eda2ee61995556a700809e71381633587957e5319204ae0a97c80e223ebb1c37a9204a632095 0x439cdbe370b0c4340386fadb85297a052cc5920aae33b22ab46300b0c1ab30a0e26e54000aa028891b5531a2c051a92bcc2ec158ed9a3e94fb51b1c723250c1dce52c0bd0f888046e7c3e2e951b9b13881807be09a3f17da4b92b66820c81b973789040b936700601efaec9c9d90020c0297bea4847c6cb616c94239f948a1a1 0xbf28ac8ca61035742dd2c5fea1ea5220c1e20b6a5045706e6bca1968ac664bad08b9c20250b0159c643f84c114e50096a427085ab67cd10e306003c7fab1c571c2551baa05b00a462c25981440e22943939643566152652a025a5e950756fd53d4b628d37314bcc246312b31a779462f53d54b5a58df2b86a49aba6b5199554c 0x48a73d8172a5aa1ea2fbd0c5b3226226b3ba9259e5549e122be301459c56055235c251643844c44d5ac056b2849434460460ec67559c5d4c73a0de651a76113e730c7c0a1ec4b54bef38d131df77987a96a778b013c70144a00401acd499e507008be1086076083cf621497fb4157293b49226abd2fa6780539580b0b65342b8 0x902c27786a186240c17d5c5d032844db489c6544d452f9854bef4311476644c44d5c959dd4e802677aa7ea66482acd4b135e94140b0270041855f0b3ca0e09239863fb00b2c5287089889ab92a09a0af69f2fc93321a7e60d58253a0099deabc05827ea6644e10559a9223e1c0a360d48c5e4b3343c1250605031f6715d85901 0xc28641642173560e59dd79c564378bbaa1ab64205d02c85239aeca7b05c48160b2031448130a3167941c186f32ce6b692822e5f7863eef0838e5443347e805d0cd0ae2fb74a027904187dc83fff8a0cac2ac62a6351b7d0e506b04c081b1fe11c84ef0d430c48182fab8ba065089b691226ae32ce8a297cc4b5717a52ce5c17c 0x5347d9e507133205d5460aa374651dd0e54195c9576576300c12254ac42a1884b459d98005c1c3f4390a89aceeac1293897939400c1acf0b5182a938f23004a088282cc8a1485e96ac308bf9280304b08a41564b50e0ff0ea147570531bbd9e507049a0c030c7d2c50a2e0a2648b2b5402591945efa2244b2a1ea351c499caa4) (l 0xe5e1b599de07214c31f0094022409652616de41eac72d1c42d44b4c4ad1c1a9683d46a3ade6476f29a9418774897f83943df719e775073e3955c2531942e98957498aa1a01c447c730089026141218f8871cabbc20cd1f9d16685a01742e2faf02e81c0ea1465d0081d49ca0060d678523011050599a1eaea905e30b6218ea39 0xb0c170188722da8ef08c07340a873aaababcd0155ed2439506572546a58dd58b07189030621444d98c800b9a446d6e42a26ad7ae9528aa4e2060c1ad5c5e95820b73176f9c018308ad10815228687822a3993898453f57a5417a6bd5c428920eaae1345e950e04502c681b9a498a8aed48f2fbe6a5563f84156f93e686e9c06e 0x4dea8018ca1f93583c54434999bb33368a30ade6d5f335ed511579d4dd7892f287dac0fc8671800f9b975d944f4353ca014446600e1c601ad4f19000d8104e1a269c219de5595b94f3a140aca8f1bccd17411abe6b32acea018ce95c748daca21b7caf52c8ea34ac3963818e0af330897c5a4cf002c651242fa65b29a978c370 0x8d53260a6312f5765520041bf0d1daa09b0d1757b072248a88fe34801389a4c84255c6719d3ceaae3926010176f72fb597dee96e3ab386114d1ff91518bdca3f9401380c566008c3823ad40e13444d06527541153d85404f489296066d386c1c8c376ec112de91744d1b2832ab8e5209d53cc2a7b5d467407133500af289eb10 0xabe2857728c9454ed6357d2213c1981e03c6d40550ffd22e80e0b5ad4e89906e33915f38a809e212db518033a1cb24b2128c6837bd7d33ea863ee2f8673e2c5fe416cb86a04f886a1fc4c418c37861ab64b17fc50460967e3a46ab85bfc6d1bbf3980ae67b95c670a18da7303f0661a1e1972ca8a7272c34730dc23776b0c04d 0xae6db54106f2cbe2af6b39270b1aa768d6546b23730b039b24be7013d92520dca59097d338acfaa019a3f41bdea18f86ea8aa9d8a301d55649656238a2409250a8a7ff43c18e37c968f5f142bb86af93c3105d9981454ed6a5792009b62e269d43c4a08175f9050a85770d632782a83c6dbe476a89e8de3a4a542971648a2838 0xebacc460dcd8e510d6c5854f8a2109ec2fbda20fc2cc8a306a6f4ca221f16a5a1eb3f1bb4377b4ead42a47d2066cd7778b44c04f96964f54106f3cbe2af6b39270b1a9aca8cc82c81cc2c0880b1fec4b1ab00a07111f2f91b4620b724e12b6a242bd5057b0a06cb58d7ff4142be6b5aad8a33a571e5c5b6a5f784db10b4cad2a 0x7649483347c03013e837bd7d338acfaa18fd18a19cf8ae2f98c91851ad0d4f230ad42ec075d404f049592550e2e8194c32b30a1c22649ea8e29a2e8aab9ea042ba21ea51b7698353d0b203601044a2ea0d66c3b44228687a042f43e263555e376b3a306a598cfb01c447e5c0208bef0d88ba9e8a8d64684ca4f1008058e5cecd) (l 0x4420bab4190c60196160739bd42e4521f285289024942ae37a1cb6d46745f794bb12d04db6494839094d1fb2931ca4d2803089b453524cd5740a860afed4b22d4a3a6b9f853260d5001e8c5131aa8b293866d3440503f08a0cc343da7514d226f180545979c02c85c40ba3b940e134b30c101846f6c71dcc7364865a75909411 0x8d57055b0056281d145a3825a50c4c12d330a8a2bd8a6134bacb212d00a68f802b240a6f7c5802a184f430fab2a027848972d9157454a1588d1c574e7f52891344cd21c0bd31cac6a938e695d2ac116b2a29473f0a64dda60d55e055b6355a2114a450cd745949c734051fd2198019a1edf07222ca5d6c18f061004a63861820 0xe5a593d401ba52142cd680198be06043fd31537c60006f6b74bb0d9c318aa3212b0aa02ec03347c475be40e58f0429530406001787045f283d9bf42405c2f63709d2d9c484a872ba5826553b044bf84970a80a0299e03f80b194386b8326ed4d17b0eb2c2ab8bef7ac5ff46ae20883ccc142ccac1ab369bb48baa1eae92ec601 0x3d518506b422b670340ae263303fe0d50a14933cf63291403717e45510c00550f8a1388cb400fc096b5ac78391780505ac6492743b4b71601acfea022fe64455c943955d94e4923802e02202c0c7f1c6d1f2b311344f12fe60143d4200d6700374fc000af12d5789451f0a0bb123505010001b801db1444507e386ac2a870343 0x34218a490440c60a28903ce09529156c58c0d98306a5058110023b856d55854dd409752aaf96645c51a20c01207bee1fd02fbc922c6f4a5053acaf32c50ae338042c75cd43a5d2035bc15bcdabb00a0c22e035ac0c2148c12e3895c722008a8bd6caed323d4c8230021025e94e9c4747a851b1a45b05a01c32ea77ada828f002 0x3c507bf0b2bc4a183c36a07fa76a65a37d670db314b2fbf074f9ec401154151629a1e8babb4af52bf8b30acacae338449c50cc6621a86c537a1c4e8c0741701719c23fc817fb984fe237ce0d1362fad230ae8381f6058e4415150bd4a553c0a30fe02c6fd4030b060613846dd4bea02aa66a299100114238bd48f5320042b797 0x11695de95ea90f53600018a57f54c607bc7cbbd2408f9a5a5418052f7d4969f969260b2723010c013d561b0a49f4489400d922503911ea1d17f50b92d2489530593969c60218027ee7530da81ff0b2c4eacaab66802aecca86c0fa244a006c47aa44a37a78801b0cd701448940e447a87478886818980e41d100578ed03b1024 0x6fcc171a65ca2165247d91100038285f51824690b60b4a87a808d4830e3171a9381c46a971c8b4030fa8f10d216c59fc12d728049ace150a3e1bbc08115f39b2aae9858757a861471a862e3af868120f99661f2904205480a31c1aa687950ac52af0bec074aa97aa37de4095e2fe09da99688f4396b4ae1c6b14120140a9f528) (l 0xbf85c261212cb488677060d42e13024d65856c905cc3516fe37a343f9250240835ccb6ac5c559693e86c781ef01a4aa9a2a4ca8daac888e8c5719c8846eb69c2aa519900211275d28b50c8c645596947319c5ff4a2810a04f9444350c0954cd4dfb905500768655230301007045963d697572951150b164f9db1ec500e9650d0 0x3384f802037af412bff0d28d5e4aa914acda8882052f4a31c6708a8900b1cd0f8554932b1428533a162e2ef68da9a444d5677001c908b1cb212800705093450110a396419ff881638c95f50d21f084e076913559dc180a7fc5f51b2534940a96802944204ae4be637a03fc341662128849181a1e410dfda88306ad9296170d45 0x290c4e89317d5cd8be0935199427dce0a37a2294a053150cc32caab7ad8aa5a04e1bc9b25105051b58aa62a608f711359fefe32299f59f14230086b0921a3fc95903d607f9108dd6d31ccc8010b185ccb45aafaa9d10652719243d65cfe6c3506702e2fc8e65e4477d7c2b02183d126128a49af24665575427dd0ab382ce2a16 0x60160e09905343ec3d8b8bf7196837feaf1092f0adb7909529ecaf828568b6646992d15bdca49904a2550176fd2c92ae1a858e098bfe9855f57366300a13c110516a645881c441b7f92332ce0a452940a1e16f56087020614ceb132acaa5a3483dc62146b786b98f271aee38d405b6ae4d622bdfc64533ea11ae0a452918b39 0x812b19a8601c6d4c45c540c0047041011b50086008e0a13129a0f3f2ac0000f0f4a7ad57b5e60f725955e455bd5537bd8582e441e3dc68047760e1f86b2389555cf7c55f5508e4c00bb88d4d0f4e15ed57b94932093f4a163ff88d2068b0d13546d5d2d3b519d42000432f6a212a36a2a00238fe05011e64f15d2c02199c2f4a 0x545d66d5a0c085049971215988c06815a2c72ce019c4f46151a50abe7807c288bbf89680a32a931a38300d36795b2504890a9f0a302837cd53f5147e6d48bae5c6c170855d28713746c04812155887c28c0648336c59b88df2ca8d7b106843d2aa4cf8142a0036c231b7ca5434a44c5d42127652fbc2c7058d1844a687ce74ba 0x2af1fdfce30c20c2e0310f851afee4f67d1045778859416f8e023024e8d5045730b9c038009251067442c336a03af240a01c01d7922e26d1521534c009952038f460119c901889ba0ec48552ac601c071ece69b3ca622240dd1215c2124418136a34d9e55a3db25048153800f4f2abaab8aa5ffa2cad821c5a16c15b2534c2c 0x48c0685433115e985bcdca508846e33b4719858e0b29a50315430cafc46951853e552257897929124e8d59b5234a141cd92824028ffa16038183669402784cda16aba4ccaa34a0c29a6301b2504805073ff8d52d248b6cf7f4ed4bef2a8d18a69ca9fca4e5b5bcdc7508952859581639445654f049cb8b29b5004b0386d178c) (l 0xae988488f80012cb47988bb3f80014c962704482dad59f04b9b52a41b7f15537a381e3f153c4dc9464206f1e4c4244179b1b0e0a56e30960c21208c8acf9c0b1fdf8b2465418d8861225abde049c2620b52f18aa51845303778d832d3e960c21208c8acfccaa1fed0675e15795c0c03fcd67734db95c750c458e8d510816153f 0xe3c8bcdbd02c8daa83cdcab2e30073108541b310dcc5a39460248a27ac59b9861838dbf35aba4588a3a933ee7aaa7f45ab7c8aa7c4509f6ae428dbb52be7262a86c5a2cf4f0a32ad9310911f00cc188bb304bf80014c962704482dad59f5493916a5c550d832d3e9e1f24a32975588488f806616a59c8dcac550a04f0f925195 0x60e0db0c20c2e031033115e98568e33bcdca524c73a8d64767de011565747a845633ed5c67b504423b53208c2ea50996b74799f89d858283cae13247d94fb572161d57024c547f4a40a75292846d04182118300be6a306e60f17852001d73e29468e0ba164015c0b6c7f48cabd40c0a32c7c2c8480c6f6c11906c791a5382650 0x32130ab924a9fa1a98e084479413020cf297ce69b70a708c9f2c443374d7eae6752d95272faca4a9fa954115da38cef36a938a4f54fe058e4412c55756560a67819448ea01a71432e5aba0b4ca81aaa1884774aa0fc1c1f5c087f498a86029d640c30830b800c1f5234ab57a26ae38041203afd16b36a0096270dca82af1fdfc 0xeb82b580a964bd5b656e1402c0281eaa18c5a1fd4c8c7741ce0156b0a120ad61d8a1a34d1a14687f54429423cac9a80001809ba6a87f946ca29c2b3a6642ba1260f0067c00b1e6fd2168c8486a6157248bff46d5b650480f113109f5733afa65b22a8a9fffc078ffa1c1290be7384e267c02784cda1691e5e31f002c79bf485a 0x258b214366d481785a79412550c9241b7a87e500234005b35838761f964082cb918786907ca9d50455a38cd4320baea19800164c016c95abc09f249c25b95b941fa386e6212206cb9be1844b017fa80c7d610a795a38cd17f80969c5041431f38663a92e6a299c2f164e1dabe689afcabfaa2fb57fc7201b4aa3f3620d93147 0x6ac22ab8eef0837703f06df02807f9e779a8d4032fbc457a85415568e3350cc2eda8e5ab5a41b0017462ab3007073a4b7eaa3a828aa19642cdfec9bf78d0e02230017d002a65173f7c1b4efd90dde166dac056b306aa1a469ec05317f000f5f8d3a54fab02a2909b6a01a38cda9534c135288da3059b0d9f45deb928f3b43d60 0x2ab53c6434dc360d5be504836dc27fd0aabdaec42f18736245de29ee8f92854b22a87a97654a576ac6d9a000daf38097656196f643150d234eec1c655a9b015e56b16404982bdea290f5386b53fc700ae7cc488638e17ee36ac0d6b9abdaa694982cd297351d9871ba3ceb2241fa28c31f780bb2b65af6a29b5cb2fa880af9b0) (l 0xdbf57e9c255017c324499e24018167d003be2748bff98c4c18428e07520ce30c7c4f56a946dd92c72a8b53c647cdc344c423f0244d98dbe19854f0b0051496231a45e3900323463a3c85e0e44f6a18a1fe872b0aa5987a858118ee9f197fe39bc8bfb21b661b5e230c2a8c51a7b01022add140612ac2dab5118661a2548871b0 0x12a2227d1980b4638cd35a9e32386c1ab02adf28db709ffd32a1561a4bc2b7ab255002d60dc3358441663387ec8501c1404e023312af0b92a0cc0051100c0b4698502669a1fe9e24e917ff02298428dbe50a95f25f4c8aabb2a52bb56166e0046800b61ad38cbb01ef54c152d5b590032559125cd57856cb2f76194f16645110 0x1a49624f11386f566443947e4417002346644b11e43b921ca2c09c1068c74702af6a169caffe32897fb5922aa4ee998440e330a59a34e6d002f8f264690e5800c2a8b0ef8463e32ffe6250ca788031a2cf03999323409800a22330168d30ad4809cc2a69a1fef228359c434bc4b11dc973500c6871db2cbdd8672449e2039990 0x641f9956400244d98ebe1bace607f9e779a8d4032fbe9450502c12f502069b80b510b0a4286605ab5c0082db6f95c159854d3fe86524ed40c50a9e028345c1538b0050951ae0281600ba070160d1f4bd5485267c08171b247c8af2191b2816ad70020b6dbe57054d302071ad4f4b2d06ad3ab50ad98462200ff899710c5c031a 0xb4aa1c0e84cc8581469fa0af60912957b15fc577557c41c3234d542250b56fc81b17819083827c8a30c7f607c64ea6b144634719a86699c17fa19493b503141ac043c4ad410e5c392ec358a411c72191b2bc4a021481c601ad4f4201e4e8a40006518d4856cc4434eb41afa47e47c5001813d57dd56a7a1541e386211b2e62d1 0xa5215bf5705416f76b8655ec56414139915de501b739a1ff84a51d5c357057094be269549d469913eb0ac272020e099aa5ca9ba9248c07ab83f8ff22f0578a428a3e230d359906a5215bf5705416f0e0518e70529dca99406dce618f9c7522806292d0eab5381402541853d8d1c6607faa4b191c350cf3392cd4b2ea844a2892 0x29b0f052bbca7b1a38cc31f72557c4d2a93a8d3227f174d0a832b230cc38446972bd4a61a6eb4d2acc5217264e0ab88a09ace9302388ecc8030362c03214684f977c00ce2ffcd3a91489fa6b8294f60000c7ce30615a38cc0314956a772576005ab7e40d8bc0c841c13e451863ff1825ae511801249181186987a87382b59906 0x85419591cc8a1987088dec57a94c34dd5ed5a69566290b9327055c45a6b9bd02480358fa4310cd5a42d03c1f1026836290ba96882a52a952cd0a342e743f54c0a5c5cc9870362c03214684f977c00ce2ffea65a9142334c185227c00226a4171a0e84e482a999e54352c01f946851d4c086ef3211543ab078952bfaa09d48a0c) (l 0xd266acfa933e0901e1543abb48157a56a95ab940afc130c094aca400de7195c55a6bc9d1a600008356a6c7c16b53aca6ad52863fb310c49c2b84a21039416db84ae2accaa052863e6981404a56b6902af04d2b572815f810a9d653522be6b59795ab503fe87500865a38cc2c72cd4aa0caa868177d49d4be20fd6057f174e0a6 0x534c03227d3b4d82afebae0d62c639e14af75a9d4d1f8ed05575a0fe89fa9300d810a9a6e2281eb35abcca0b7d8e8860129a24bc3d02d08a1a6210b142a55fd69000411bef75a9d51c7029762c4303fda38cea3343c88490b132946641182c824eba538ae12a189445b304dd965e9c2bdca39905a26b1a27252911453a190a4f 0x832c41ae030130be5388a6986c0104c027b82dbb1005b336c8e279975fd09b48213354fd414600813361ec74431a24bc3d02d08a4d6a373ce32bc58a030dcb18ff902cc06001990029982d78bc45c9817205980c0d1243fc0200734003896dab5dd57a5187d040c234e40f9343e371c36fc6625e58632056600e138b2b267e97 0x126ca16ec16102cf671c0480502a71b1592a54b1f2d1aa036e7350d42c5a9198f068d888b239cd07aee80cc50d60e2a86998295b556d94325121542834aa1a251a05b7146827b876da084514e805b3130501023b6d946cbd158828877070fd2b504c00014a001b64142365e8ac41443b8320a94a930a5022bb3ead02ca6a714c 0xd8f7955ed5227d1c70b1c03ab96b050895c5f68e3350d92f429055f415003b82df86eb9a8416ed496ff1b051180900a2007390d610ab471980db9cd4360c44bb64612988a9daf38378032b20b8ac84e52d26a072986b56a83ead1c662904163c50176e32c22b39a86b15a8716c150df46e21b3ce2b86e99f55070010165d4aca 0xbe527c63382bf2ac12afcaf8a89d3223efdae3c91866298d1d460957e528c55497a8dce9828d811805362f434b21adcd5071792c06aa8789c9572d64663cc09198a74476fce0a7511c304abf2a60a360460147fd4a8268e380900a1ec1b097ad24a36b88dfa9c28a21bb80c7c3e5d8cc651cbbc20ca5434a17551eadc281034c 0x2d5b652f50a61acedf0c8c4c652a0651de02b3147efcabeaaa0a9c6335bf2305958f32946629186aae029c9572d416fd4ddc1d41555aea8750286328141b9dff52a0651b310f38ac80e3c24cc0de072a16241574c727998cab9826b53c28a49ed39f0c7c02cdb548e6a50f7663fa72a0b2d80e9a8a56a09ef05437d1b886cf38 0x2f50552e08e01905918c300524ea55a9959a50204c100002ae6ab96aaaae0c40000aca07355cb5009a6460b32184419e114227ca21e6b492cfaa298282bd45a0fc89988a199082846ac2b96a25a431272a719c2f7be2a09059282ae9ab16a212c01e23555cb5028632bfea540ca366e4a8dbe11851431f4e54164f225615d357) (l 0x1d40a3fea5406dfd88163b16a4178c2d8863a0700ba05535ca406b0d1fea52829f7592576300d5558b14a073542b3836435d2c6697a030021879a8129a20a611ec7a05a1141b9430571bcd3105038e70b99986f86f18e5592dc01c22bc23952e80bf2b9ab792709daa26aef16af97961860939a59483ad008a9a3e4401359456 0x481e717a994af4aad4f5a28875aa915ef8ab8bf592b4719a38e132ba5ec530865485004e0056281d5f54c54f61500794200751a14228907814c75e80155c4c3fa278a11eca4282a9704430094b231854ca2d08a028a9e2a000b7672d5c955215004a072d57b5f8082cba204803196460b3059cd321921a913ec5a844a036e738 0x121502c840274574d51c1641bc68c8f4182570df82c2a30ca170d952d915fa2c0591b548930253a2a382c8378d191e8304ae1bc2ab3a24d109c359dbe377c237833b047ec30c2ce6bb1863e1222cac6dda85864c33770098801110946edae0454251d6b45085fd50aacc00651a76267c3329d2b804d23378898100b01d631964 0xa2820b860a86b29d0adb5133cba89c0c0b530bdc02d82570dc0addacca9464fc1d326f0e18d820b40099ab1ea2caca5224b5d1846f957eb2a45802e19b54151121beb044a4fd04b3a29aca72a3a15b682a74495f4962cd2aa57815bb59f835ae5d44e121544875a308377b04b796e1bc2aa51c06ada21b7dce435ba2b80a73d5 0xd2900191a6453a1fe08ecd6282992dfb582d64d5d8ff300d0e39ea221345829479471bc0302c27ab1d4e8aba6a19c26401dc0de70c5f4329003bd1a02b90535e50c8bd444f74d6840d7b0c3e20048430a6528a6b455a9d90518ce35a6f55213928bbb143cd32836487925d2500ce8afea8e58656096d84faabf4affac46e9a7e 0xa80800aae7a807705cb2380b8e25bc1e74c90039c86bac94edfca107084e815851696511bdd15470cf280834c8a7ea07ba8a6f4ab47198b4198440b35717e0743f2263e6a90aa243ad1841bbd825bcb63d75ac82f18463a0cdae3b848d50003c048eae6112c00c0bfd40610ad158f51f9105e30808198985027191ae3a2a0905 0x81cf075347c884b0b519905918c2ac5088c5a38ccd0f3cbdeb5bad6aa14aa87018d549306544a59cc2b750df2e82da482d5a159cd4d309d54378c769025518a082a280a9d6d6a200bda079f8100105d64ad1c674b2a6fee9a8deb10001900834c8a757d05400ee4eb0b966b5386a78a906ac95f8100105b9c86b74541c1c7343 0x593082691011a5509582618b888281c7385cccc37c378c72ac96e00e53aa5739bc29d56cb811368e3db206248a606bbbf9962cad05cf7668e3bb0f4877e18bad5bea532b60eeacc177ea5295cb902cc06068921fe379c50f80484c0848c069553adb811bdd45009ce3205643790d03000c34c8a7d703d6e9926b53a7458cd656))
(n (l 0xd455f10c68cc4a4294723ab0dcafe4a00dbac2293a5a014383fc3a851d5c0c7c1c27a9b3586b14daf5585428b82898edf48b4e96d20146bd41d511bce259ed66e500b8be0903fc7552c94cd59b95c6f68e330b1e6359d16949404e306066cf0684eeac00ba06cd48dca90c6887a05a114199d01855ca91387514024bcb203040 0x5955451f1bbe5214381be82a274a37cc15050471fd94ace850a5695af5a1d499f0afe6d10def034b4e884340142aceea8e05352143839c86b3b7e13a61446f0cd31561016a14be07899a565752eac420844f38967b59b95c5f0796900c52903428e51d5cba244ea3a4a052d2276aff2c1cb102a189d25d98acaa90b28a4f57c5 0x6bd46f982a1bea7759c97e020b64d4eac997bc903c7496d2276aff2c1cadeaae5bfaaa42ca293d5f1751585594a63899a84559482f5401b9514165282a67470905ab19bedd297ce9d2a72b4029d45f119886345152161b514bf235854835f813d4166db3586b048a6d7a9dbe916ad2a74b562d2165ba4ab22baca892f8602a0d 0x10bfc208465a028097181524659a70028b2b0dad6ca0b3854ad1c66a1c2413082a340b9e67851a0a8ecb13e07a14b755ce744cf06fb8685104e95ea55abf4a4eeac00ba0260006fba7440034a33c0a8e6856775e7932ee4c3366c6011d5437571be6e524d6401ff4a08835eb2c2b60a519904618c2ba558a720d8c2bcb51d1d4 0x18e35522bcf35a0858757a861485a862e04a0d0723c357888dcc545120799a0b002d605d720400f68617f01bae34e92d6354a15d752711968581c8b01cb2d400fc721d616a528263c60ea025b0806036e73719c32b539a1f5d2858ad1c66a1c6422174c152859111f619ead2a85c549181d354089512658610b00b96cb5585c 0x7eb012c24a01b590970004e4175d81807b7f034d18d9cbe0e1d754a1429381742c14a539262712806a5831763aaa94289db8cb16161693ac1080a644a300acb49c2dfc134a80984e1254dd5e757b165f521956a86728526ace62378148254a80dbf61c38f7aa7eb012be0b30a9c72e2ce87f1525d7534ed284a851f0ddeaf781 0x860e93c5e80aa418ad9c28aa0a95946df5316a80660f230334a402725382392e2a8f9964f400f0a8418a36fc28a22fc808f12720451a14038cb719cd3059ebd5343c135e2d74a172b4719a872910dc4161e62aa9a2a1910ee143c1319d76a16aa8721cb52046657f82c6a65a23d0e5b22b87208519669824029552aa3aaa0b7a 0xf9720d02206374c5658dd402113495760d492a576d46f588000c804114f283fa1245696f210c8c128ab34aebaa82aaa3aeaa0a8dbf022c28b2b28d0a01b8cf0a0284198ddb3c426d1a42d8422a72a01cb91040d004063159637508bd2a692807b254a175dfc38a642a00196ac2c029812d9a566d58f537554aaec599171470fe) (l 0xd45bf8e54d503fdc834480c6f45faa9caae28d4a01ac8719cb3b2b343c884dcb2fada71ea94664118010893c396ba566a098bfc62d1c675e2d7ca182a8739babc401709811ea644396bbac38da28dc34689c964432d15404b80d9b598c997079551415811614508d65d9526ba8808549280b6108a9cabd2a6c396c4e94921a3 0xe65c846f10957ea44f97ea290e51bf95d20da4380d4960b1c0e1db5158632502e30dff05831a47085a16c29ca4bad44733988480ff47966c41a0823fc8e4f8a0597a038e885e5045ccb9175aac2612806fd886620ee0e1fc2828165e90232ab1715600420d8e4da32cb6f3e9280860567770b40d5a85c26119604aa015b24173 0x41b004980ebf55ade08cb34e03396650d4167590dbab8ce352dc5b65395e31fe6a5c88eeac283250dff1a4708270d017ea2920ac9f4235dfca5b9e623250e032888d20665a16c29ca4d757a8508703a141928d2276a0b09b45faab8b3c29cab4bc8c94160c691c236e85264000fe1ad6853cbf509be010592394e287e13363c2 0x9143d77f118010b180e6221c7558c65d96af08d9852c955357284fb34c89f1211cac7aa4991097d773343cf335142850a070382e146834177b325286a6913b559dc00042b51208212850502cbd01c7442f2822e65c8bad560000856500dfb10cc41e8aee0d5a85c26101a86a3afc2828165e90232ab170f945922eb558d12ca0 0x61300098c1640108b3c395a554e8832938c921eb2e7f362fe8ce2fc8e65e4477d7c05c218ac1260f42394e5d811fa6169952e56e32f15c1570d4441029a252001638ebf41b60a72dc0b271d4b2576d6a45119f203628e04cba96aa0130c05db1c098d565d4b45e298d50bb610532ea29bcb2a5b0e23e18608f711359fc99fb4d 0xa2ac4b0bacbcb122858f5f2864b49b09412fc280836d4509424b8aa60ca714780537bd6bf5af54315b05402d2ae6cc601410351c91cb4c2964a6428dcb3628e04cba89c65d5b1468320428608f7113661567fb4e344042c61872980689684058e5d6b1846592842b482968b4d2a746955a950cc8633c5f1d10b251bd190a1733 0xb033047f3c39a01c28459dd4be034a45735a748383c591a377d5e459dd008b05bb50d342aa9280670c099059d9312a6b403edd24ea9a2e16556d22ee95063da22ea1a00ce01161c16010e9dd4ec884466a9ad43095a59cd67540d2a5883d4624308c2164a60481d208448559238be0d7412b5c421f537700b383aa3f0d0fbe10 0x2c4ecdd2084717ea2ddb54856b39e135c648ee0024ee8844022cd1ab42aa1a6415895312a144a93ba3996398e8610d8f178011e685461501161c1650d4ee884466ad90b8099f06ba094e6185366150875014be2c4ecdd2084717d215ace785c1b5c648ee002338b015ba5227e2c5471c2ef8e5f9df579166b4384c67227d113e) (l 0x6163e2800c0ae2c2cab53e649a3591676449ea7132858f4aa8242f59fa55afc2f3ac050d16b2de2d88a1939a67a98f24896d84178d5c20eb07916ad7ea19aa87514b55ea1d0db001bd98a3ab5116295008262a16359a1b703ac286d8c280a24ac202cab3c26780b0b32286878464221c36303e774385c733d1165f19855014be 0x2edb46a9d26494060097312a785b50ce4103c22fc227c136805f2ab51c461b3dea0181c3e011e06d5b31b7c5f59ed41e45ca87bf8056976a04033d5665ebba40066ecc3017cdb0c1c5c50567b543df324acaed4db067a60c049a82bf333484381800de6f92b8bfa9c4ca8e39ce34687a8737cdf3e4c8e6d9c4f39ae16be1158 0x98028805205ef3146a9786445a4cb59b240088e3904ac755254e778280a8058a30fe58caaa192214798ca1020097290b6a2044a888075f84b70d6069828e276d84fd412d3e76c51d61a57e1403b49ceb4f2804db0a1e839cedb00a05a0500eb00de7a8a32c56a11db81401638be0980808e0154e90e1b181e03070ba78511610 0xf87158ed4d5aa4eb5988e740feb6283c8c951c7347c02672791622fb24287892b70ce10ad2a4cb1028568b62c4b0f2926f9a90482c70d13302fb843b5022d90c62c0aa4a3f0f3194006f9aad7e19b114385bcb80b6428e434294a8aab14e18e2288bd0bacc54040363c3ac28726c536c70c70c2ed8400b88aa8687ccb3343c2f 0x9a8f86e0b0aa54b122ff848038ec027c6621c663a8dfaa65e557ad416fc996609664d09d9009f1d43310e3763c8e7d87199339927955eb505bed84156687b06aa70684c885941c58756c751c5e719ef82d2b0f2ccaa49d8aa1cae062b5b2548201cd12c8a73dc5b0343d450d54b58c14120236a78452112439e67a817ec29011 0x4825b730e33846025b29432b5fd98a59b2143c550f3201dc73fc352bceab72d64b9b21c7e2cec750ed72251d8c2300a80413b500519ae66ab6a0d000b008b729988854f1ab2ca178c38dc0631e4a3aa90a03edc5559cc8e0d9c590b1a297dff22717ec650e95c25f00e6013652927138d285540e246590ce4f51e5500ae308b 0x9ea09f75b082f183ac1e46ca36fa5aab9860317cda8dc1b256617fc5f7e6e8a65e4a8517017c6e096ad669a0023b81d7f334e22a38effa8068e002141ea10a87218ba270a9a25396335fcdea238acd40238fc140723b6a2461aa150b6aa9ab3408541d7e01ff53a063d568e58254b2dc6ca36f8e430658a7f2208e9758a95c5f 0xb32a66a87d5a353a2e1ca63a263a1e2492c0ad7a8e4f388e3027b967659ca7a54ce4592f84d0a573ea712a846223c5cb0daa38eb62c42b1128642c72091883a163a0e7a8f800539fd5515444748c1324c542daaba2ceca061164eca4f2857ffe2cf5cb0662bab3d2cc96d433d670923318101ea566a21ec392c367a7ea060153) (l 0x9c5ca19361dff5711510088e9f14a5e9a8ea19715e78535140c060735caccab5ea66aacdb77cd9346a38ac17ecf2a8f5b14935ea17ec394c3d6c9242926bd5c54d22f06ce2ca5711489f0cc6cb11759b88eb828468e393a871d9ee5ce53d0a6725d972644f224cae73a3e13fdc6526229568d61d525000cc746c63fe72a765a9 0x47593d68cec0274dd982e597879b2da8a426c8021c451d5fb60a808074cc730e97897f0bb674ad61a1cae5216d474b97d7424da8180a159875823f1d273d453d6345b295c450cbfea6c39d2309fb7193641c2671936427d0c6889f150102ea10880dc34a523989e2c95c5aaa7aa463d6c2eda949a006db5cc52417fd1b2aa3fa 0x1bd5b256cd4031ca5406b68567b487200b65b62ad92b52ad7186294b61c71420d83a9673b01d436e02fb6182cd9a5394065571c02e811c705b42aceadb5cc8d911829075a28044d15aaa8661b18a335ad94434b0e9fae8094370191d8f0abe5844665412eb27ac1bd84df08a98a5f162767592ae8ad44a52a96b0e23a76c8104 0x15e571ce95478a9c8488543058e95528c32431b0b400e2e04d9520065f45b3d534018f60abd0a310c15b00a51e2a773a01560c164889b15256c55862948096d6311623e8a063a2695621060268a7964917fb8be61b1894309375629071bad74a011744ecad72b9520bacc81060f4d29a25c38c3a5c0752c0cf9d4702df472f10 0x8de3a9e780952e8026338e8d149203e589a68d56973716c1c664880e21846f789a341061334ca9b3ba4f888c17fe098812e0d908d6df45ae140c77a0d5a8a601ba0471c722300b088111e757b54ee73c55bc21c1b02027b570241e29185804253a911f10268e82bf508938abceaf6a9dcf4a2a388e14a834aad0aaa4aa9aa680 0x34bca5111f0c3662100402b82fd894b17aec32aa10e1862b281e7a98187381caf6ae02360748e91825117c622c44ab181f9a6cac92395d0d131e0185c02cd9dadd819223249780197aaae47a17122c8a7153c552a178a315ac28482b187626c43fdf2f3a4f3af74f8c8c7102ffe3a500b1081f53708f00579531d8e3a3452481 0x6d62b5cad42db5cc8565764022a213cb571ebf5b595c67d0c24dd66a41818f1f2d82a9a1c5f18ae86b8012c053c98413066ac1503580472f8a1f6cb1cb72add2d0ca41b62ad70eadb0550c9bb072d83079894d42ab2a6901661e0192981d575dc06ee758610b2360749c40c2e423aa695052066511861f46c016e01566cd6174 0xab8ee33a3c54c05b8e44a518c0870e0501e0a0f3d4c1864863e1b82d0038b813d54809703314ab9290157427d4758d3f28a5405da9817fb0a98e1ca42b003fbe15e2e7c8a578e060eed1ae56a1764476b89a846f0e18d87cc420e6353001768cc321303119c953f29f55300a86e2027f3c4251144757cb5652092c30ad7471c1) (l 0x222e8b3c2db8a782a7aa902bc528114a8087044c4dbc0d81081f1ef5b1967850454227109f91849909818842cab38ff0c319907c4c807f9d47b942f7a9163f56a155955696fc5018f7acf0aad2844188da0b21a4375088ec7cb38bac6c069b2173ac3e2644ab03fdee5e2030024dd66a4197fe252a76ac900579138bfe145032 0xd85bb0c6601863adeb89062f029f3ea0c569d52887010e6b3b0158189ce423ad6053d114920d14759d9ea19be6f9dca58096e830c8ad70a1683144607fd877c1c662443007006182ddf7c34904c72d6269ad5ee802fd3e200b95ec800cbff5c0fdae86399c0b7d7ea7976b2c7cb60ab273ea818ed928a77701bba981641f0dc0 0x851964a371b1f9a25c67955431d8f15478812f0032fc55c8f7ae245914f0a7c2ad8b1a14435abdf3ba0e0f1846b55ba56ed55c74a85e38849b10ff1c3e0236c32b8c31b936248c4d6c8267dad51b9eee9f1c82a396211871187c4c8126eb3520e144019b8230f7281ffc423e5b0567d57a103297fe132a3c015e54dad55b147b 0x722a41b168b3d5d55014ebf8fef579418db5caf926e52a4140b53cdea7228c8eac6df809d90168aa09fac5fe6b21cde2fb7dc2dc1d814a4d4115264594135d532b5ea751a60aa9ab530bfc57155d59595903988ebd803f32366d580ab0708c449115b56e966a49127f475dd372f11682a75e0875cd7314c27aa1faecda67c480 0xcaef3b2e3b261114e6ad28d773006f48b7a15d0542b152b66ad7abbaab02c4eb162ac5cd4afaaa609bf49104f42b10a39a18003ac948617820b85193a0a763c39bde223a6605153b58f0aa01e2a80b01142762c3520c7ea8d45aea9aa968505b05054220d6d8226c15b5452032557555e5719d5d5548761c760d6c38228c812e 0xff712582b2adfa80d334c208c47200bd069100559635709532922025b5ac45154e26e13213acb1ac5ee7d2a3c648fc07311bd6372bd4c3071b018ed2ea80702a85ff39c42a033c07fe864962d6430037151e957402522b5e0bcf1368ad82db5b6aa2358a162d55cee73e539a0c7e11100cb00c736a8505cf1160128f1ab3e26e 0x2b75d44e78d64db15a4747886d09ac6e0a074d4755a0413b3e34e089b656c94a42c6ab22b8ce21b0f1d4297eb14b1154d41992946d91d03238da36cb10186c2432c0f3c69fa580dc6fd4739a1ff5a0034ce62698190d21905a63f4ab1a8c5c67f1094a0c36121967888e8766d9802ad873f1e1011cc4d30321a437e95f951cc5 0x96e1112daa031d1518c50add88498006f868d864b088a734fdaa2095301bea458b55b656c9702b1ac54a41e64963719e2f5571c2400db3f2a5c27ad58c51cd00130c00c816b2522ff63152e2e2aa13527c2a8ea091376577f7abe37cd59501ae735246f62bdaac62c7092e2e2aa3a9042241c32ab1ab8e1981562f5005e4855) (l 0x8bfc0ffe200128b454ae8e4e0a6e24511485abc2545276c956355915b06603ca2887800b32d5d50c2540b5515416983245fe41f8f230b10619051d0da0ed1833b9558c58a8a10827c2b18b2a22a2a6d92bf6b12ac54a09719c4dd95dfdeaf8df3090036c5c27ad58c586547092e2e2a4151d61c3d4a39dc031c2227354beae42 0xd819276aca329cebe22dcab22acaaf2a1e00e0461a144769c1f1b0061b18893624400ddc353036a4ba980a06ecdb0061b3c04d985294651ba2661bf2a2e278d0ff50f824dc9ce53fa1901fa588d8172a329cebe22c8ab2aa98ac15c35311766d81729105adf955a9c02724815a558c074c7311b757220e23149e4a43ab6c2a64 0xbe037b9e875dd66b52ac5cad9aac8ab2ac92ae33c60a135d31a62152cb38dba9d4c29455451b66ab22acaa4974df9530c52744c69991bf11b757220ed854c8ae39db71db339c91040dbc5001b59cd4b22acaa09bdaa12207501b6478fd2914e39ecfd23b5e10bdec56354b84004c300b94a32818b17ad76a157d6814c4b103f4 0x7501b6229c3299cd460ecee59cf45c27b157f53b8e86547092e1dc32d05c9698504886a9d2649c4d54856355cd53165ca5b94c1d815aa6a9934afe2824740f62b1aaf5ad1c07d41c83e00df064f064b1dbf088a73401bd04a59fb6ea0cb84caa99dbb064b1228444318c199cd3668404fe2b6eaa1824e00b950478f1e2447d8b 0x44f09c2e4ae184d5dd5038c71131b1132ac8a48a3bb607d418a3924ae14a3a19156d111946e3c3301a4059b0a50314603680c917fbd8a7daba619dccac6ac5454d42124f95740f62bf8a0fa06e615848a3cceeb8ee991dd8653239b1ba68b95bc36ead9ab9a9b38ad62657ce2252e5460ae33879bf8c6c306ad2bc4a773c1220 0x59fa090ffa830e45392c85d4e41f818c585dea1600236764ab0683128084188b4aa94aaa06bf8eef8062e444d5c754808aa0167e8243fea4539c804c2ea0967e05c0b0bbd4960d082c31cad9b068312808444c22033d052e86063c42b17fea75f28648338bc69632c53578c6d949e5087ad49c2e6aa12583a6c1f787392489d0 0x89a2251da37aadba894e11216a742b6d44ce4e364223e056c73f8ef18fef490038c317ce1a842fbe38568df0768deab6eb740dc1386f0e1ba29b3ccca3754e265e2b24bf1300b8cf398ac6f0e520b18e07406607bb068990c8d2eea840a4d15c7019e829743b9561e5031c12320640d082b7b752e8a098108a5416affa822a80 0xb50092c54c743863c5031fc31ece71ff58a50c8313fe0379c873d5e0a9173e2a28a160023dcad9b78a1d6cb52811c280870440a5e265c4dc6702b34bbaa4d15c7ab9564a010e8304821d2e0acc1235480408af86149e12c8906f02c366ad1423a60021053a08de5b81eb1a96f0101b93b14d27fa80dee70403fea342008ba2f0) (l 0xb7ea166f6ad2446c71d440bc140a7e8297958e1402019b8c5151cc5fc709ef8a203e54c86d3802f922198349006e038c167c36fb9aa014911b27c5a0223127a855c054477c64b0c7c801b3bce379592dc4a11d354d705b750d48640008414e82b70352de1b90e9ce45dea6f2dc4160023a6a723b14d27fac529e3b9558301be0 0xe397c50f9472aa863e037bb5aa46cb7195c457254533be62c5dfc5ab548e53bde57bdd1574969e500d5c7d0cbff019e849629520d62397216814071e55090195dda2900880b0041c602607227500dd31f937a92446c4ce32e12c349bd43f2c952488d81f234537aa3b0ef59c74933bc0be1740265922c48536c0738745a22b92 0xac92f00dc0e2d4ef18e6702dfa180df2d1fa55f963d51e17c813282bd802f8eff9d3557169c58d8319f10a4581181e14438a0dc54731688254fe301bcefda3a21c832db424e0aa968d35d80500e9334c74c7440c2bc2a3a3c698d8164ce3a5f94efb982280cc62ca8a20c8da0d642327055f24dca140b3f87eb1af821b88081f 0xdcf61acc502206845f3896b49ae24158161ca4e020cd444e703a8100091021d8e3a345163ea7a08856f36aef0a86533285c2642301d3814f01c6b4d61953c0e8812bc8c7f71d0ecef941890c2428d14780c197ca7a0f946c0b3e865c6c9a2cf087636f80e71b8c483a2c8f1c32fbd5304c326e31238731b6799946e28003c4f8 0xcb9d6f1ce413020d40242b8aa820cae171da2901ac110160d34e30b300d26a0974f123b0119e158190297038056dc95b5863a51009022a7a84b72569a53b90262310c38cb0d2c95046360e9704c830f579458138447cb31b460b361b3e8bbdc351e76b02c6c3c16160a7aa40e4a81c7a151a701ce8197b3478e1d50c4c9d500 0xaaae3a6c78061c10a39cb0b11863f9d6236dc755e976adcf51b0743832fae25e0a053c915a0a7f1640582d4f0990ac8c235e6528251e2642fbc3e68286b4fea805b03af02dec0ac80b48a87cef9a027517195961431f51003ac0cf807e09ad4fc4006f2ffeae41120e9317f8065164c58ae72c0a8f07864140a08d0b4aca53ac 0x6861d0ec98521fe193cf9711e80bba07cef9a02c65544007e46073ce90b08217e318c7b524544e5a596095f291e23010b5157a573d38ea787c786c36ace22e0a9d55571d874193d34a67d5363f8a785d9d260541b590160b575d5c9550905930ec7cb4911b33a418ddf1bacc81060f4d29c45c38a6322451b65d60a198cea2ba 0x964403172234f6b294090d4043822052f4b2d1ea72044058c4863ac8c56224a14bf64850f510840075819f829408004c4811046447042d92a17b806e030135a9d938a5626037c80afea8e70b2801b2e16749e45b9940adf82a65e12a35c8d8a7ac8d1783c8b4a7b53aca5e30e6c41bbc646c8267f622beae62b71eeb2a84b0e4) (l 0x5cf5d0d4b070940e6b58a52429e86858a2920378055ac92e7a905a4853d1b8191a02f21b12925ff823ba8c63901690325b5c949763fce1651092c5fd7c61e2b0667066e6574c0adf82a67220a502001046447042d92a17b806f7dab501d3657d4646d0a406b0d66281a10e5e09d5ca010d87a1d42c1e276242ccbc398b480333 0x104d803fd6ad1ed8cae11ecc3b25412b53a3c07947352531305777316384c1c1aaadc5f64d5301eeb2d4236101be16509978acb8807993643c12e5b81d256421658416b004c40cca0dbf722860a5f2e355d5703d0c8b247e1d98a6b59ca18d2898229eeadb9537246b8294077820f428f40525c21c12027ecc48bc64d5300d4 0x95decab538a8a6e0104d803fd1e4a430ecf57a06e053179a2a1d7dd20a8b8d2d1112cb76360e30ac29e2f676832368027fd60a8b010104d803fc23dcdca7f4f410f4ac2f04808696c905e0ebf2c2aeea278dbb11fdb60ced6600c8da072d7858892c872d9a356c0e9072fb35e14be045ebf19155115e638de8a2f597b28a8b01 0x6264c7519622b0a03ecbb2aeeac168863b060f9823a298801f1e15421351d3e6657885614464086e424d31cc541264edd50080719afe6d9b95ea687a34b18ec2b53a6410c5458082f075f079473525015dd96a11717d4477c25145152114bcb8d201862880bf3c5b2c3319d7576155c7c35591545dd7e62755601d92a11ec8c3 0x85e5850ff73d69a5d15044031d7f8c67c8e9a3af10120757a444abbc88b7011cc596103bcca2ecabbae1ea3a62cf102320437621933c665f85f2c95ecec287f848239620323be74aa1904ecf98e37a063c2b042ea94a69d77063a88e62cb956c2463ab0a4c6c4543aac19886318a8b010c3d192e6c3ec00778ea7087ed31cc40 0x403fc6820c2601fe4d888a22be5e52308bfb94bdd19d5049c01718e725341061300ff26c2312f284c96d5845a0e5a3f067d412f68d71f488a64561d50adcd25a420cb68e8e3a9a6bb00a0698e9a64d845330b8042d9155e141adc759ed21c917f3c76063c4654126cb8096b3575d4f1b998f76155c74c97ca81fe03dd65aaa2 0x16065b6848464e3aa96a635e144c2fc645578506b71d67b487245fdb2eb350cc675d5d85b3955c700cb7de8cacb5231615a9cc3b3d4bc01030ebf0102514515ac148452f28ebb3a475b88c4b6a590be0677c2c00b2d0759818f6116945f20130335a8367541277fd65a438ac22ce0be40d04d2ad06a1758456e552f941a8454d 0xbc603dc037b8be21b414738901761cc62c899242132b373a802e19b92a22bb928311ad84c80f12b2f10a8bc73d638597d46c480abd28dc0cde328130f259134791ca921b8018456135063ee754289a0be2a298a4c32c70815dd9aac9aad0048bc10c30a742d60b2081da443349128a28a80ff4bca5f0d046923c86f211d0f1fb))
(n (l 0x1b0cb2b12ab42384c520576018bc5a9cd2f131d7e59557d51251a191a80ef041e08174595554af6454b001070ce71e0ee52d74abe2e349b8224a892b2ca8bbad4e8f06c187292d459906e24511485abc85474044e990083ad253c9e79959155f155f544959655a9c11d8a3ffd8f41c3479840dc2680082f075fb98b1d55b26a9 0x2bda8d8981407b81275cbb296bc53cb6729412e338ec7143f87a8e84d7d82185665057b0a05c55b653c1d8621934c73100d35048f2b993b8972055c08513408de794c50fae66d23a587d80753843f1b8db29e0a0a093f02f811049e6a0cc8da298a3a430b71074f99952c1b653c1b8b8abaeb412698034cfc022183a1fe99043 0xb102320ce2c85961e51b36073831f053c2e6a06609dc218c6cb2ad0abd7464b5661ad4e36353b5148649a15f56982226f9694a77568b90825b844400fd07712856e00ac287c30a798da4a54d6e0018e5ed476583399ce53cbe283fe3219015c547e17eaee074959087161659484cb0dd0a00b8660c3a64ac02199440c939dd40 0x2dc00d316148ac12a1039dd4684aaaa57db00aded35719dca55ed413a4282cf588340371715cf8df3475a42b6c675648a26bc79ada42b6cb102617e5a6a87f9d8a0d31601df581033cce28fc6df64f3e37cd1d690adb0240ecf33a91573b141a62c03beb019440d715c916f417c5d16fad7ac5bf8fef65d422fc755d4a4638dc 0x9114cd2c4ca035c533275268041cb0ab26a79cc8a2b30ab53dcc479856b96010507b702209934c18d784253370a9873b303c12ee15142f08343d1a5924039958afaa314c821afab3729fd3d043d704445c737311e5a4aee0d2db3c880deb115e564839a3cde1696020bc11bd28005514415103b4c177da2a96968452caabeae9 0xe9bb80adf1310865c671d8e287e2250997ea866f2269524370261261c5063cca0dbf78280c08a6410d343f067140e2e45a11205e08432b539a5906e2fe8a95146914ee4d0479dd41a88561b50985e2ef5018071f855c819ac040ce3002568b3e2ba6ac928f7b0b7618cc030d11b80873582858313806390ad80ed7029e86075b 0x75f684443ca232f18e312341244bf000a6410c6324e7d504ea76ba8bc20c035a9d937a06e053178237aa6ee006fd213b4ac990c9342cab7eab2670587974952a37037c833989a2b8f742bf0dc0e92b21112c38b5909991bb940170cc187ac065076f9815508012d757713ea824ee828045083b6cc12a23e9904324c632c2ca2a 0x6008821051b8625a8d6e55147eb6516bbcdc675a9e355b6162ff78e3d5d4ed7530c236d2907a27215f4002c26f8d01d1c9ced064d115303cd5a6b760ac6580d4c0d0f3d9124acaac012ffc4897f0cdbf503fdaf554b808d81d22c8a110424a4b2ca8c0b2fad42b71adcabc1009784c8040c011f80863afc3b6c2e2d48b162867) (l 0xcab53867b1489d0585ac66a92a1fd20cef0ce2ca4491090c508f0101c8c2d6085418213444503764f5b60e30b3282d30242a0c22b68ced064571c2c1c81094eab0aa88f807f7316318c134967d4fc3cc1dc69551489ab5741616a832d47782a1524479a3c04021113a10a400601ee31ab28f4181a56580c7054f3f940f44e023 0x3eb1826a31b82b12a9b8ac0cd28a4b01075f0bc5468586ab42dcc0892a28b4b2dacc4ad3ad46b73a8a3e042d0f2c4924a99850204a0307cc87739ab5231ce41488a4db5bee82c2d6e6274ad16e0de2c6922de12902c236b4918e535b4d1e6802b894362b4c001983a524cf43820f1f0dc022240a4b3eb2b2d46b72adcea28fc6 0x94049ca80dbe7a3c08fa1e822cd811cbd5406486ff2b8cf0b8ce198865f78c6031137996c042342b412dcea28fde71baad4fa9db4b17f826445b654c310db8a511dd62580d08e764ad56109d1ce4a4de18a11e020ea9005d352b5584274739bc3140203912902c6383d161583a22002001de083dbc23c2fbca454eab0ab212a2 0x7d2d04867948e0b8258c1a0c4a01638c67c8e9a3af10120757a444abb818ac84888d811c03bd68501f632901186561d6431085f7866b1886318648e060258940fc4a4f9d3209d8fd72e2090470323ac4068550a5a01f61b7fe63a481a334bed0eef018bc42afe94a1e1e200798087825f085e119590dc0e92b2113ad60098819 0x53752d22ae120ca080f4225a036f8780183bbccd1b65f69b953dd41a5881b8db1134043de1097ef4034c0951353a2af8be1713c1a1eeb582c8207e11b7d9c4392360473bc4a4781defeab8c90d42006198865f7ac63186621a72b4c25558ab251a3270d5fe56e0b42d81e69016b4d0acb0b412dceb74ad74be1147e3858f156a 0x6909c6487e9a1110003812ceab1b2b66a13703a4ac80343604d16a5ac142240d865f0ab8e318d05a96d80b8b322d04a28f8ef3334acc34b4918600901008e3264b2241bc948160a60e49b65880c36cb108f0903902263d2e0f1cf49b03c094337806ba7455f14726d1be67c8e9a3a6d83952d33a91571c9b46f91d1b60e47679 0x4417de0821e50add6318c635aad5af53b85629acd7079e28040ec056448b890555a10e021b365207199ce0314401eeb18c73ea1dee8d0197ce02490ec19b5158ecacd803fc5fb969fc910605f8031df41079b87594220ccb33acbab422d4eb74aea76f28a3e1cecc0f00d6a778cc3f101bc136da8c4d04db2d0681a1b0b11406 0x8a3128343600778b800d56a040ce1c5ffa420cd690cc219887f12fbc6318d42011c64daf50c03bedda163103e5200463d1906020db099d65d5a11451f38f5330ede500cc2b539780b5e78546558d641cb172b8067f211e922c508f2a453902202c0ac5911e9b1dc8bc3c2a0d663a5f96b01e067f00ef211e0903df1554694191) (l 0x13e0236c981a2ca18cdbc494025b383220e111ab3ab382c38022e25fd87514b7f8141d7111840dfdc2241505c70c0f1628eff234b0550087028c015149ece43ea116deacfe7f808da82e8afe14e4120d612c521e328432c08e08b3ba8586cc240340d0eed14028480d0eed05e0240683178908f5d14bc3c2a69ad0d0dbf3bae0 0xc838a119f98aa81dee32dbca6570320d1e24503ebe3cf127e9f3527e695115c83c4ee452ffdcc5128921d40a72faabc580e12991405501bc22e3d47f1664d01e068a1fe3c3931332cc2ad92b70a9963a3de4a11da8b27ac8ab1daf949f963e80453d3e191e9341509822f1b587067d672500d464682a1336b0e10e2c1aa41a0 0x2933f4e26104d0ec5f8aa1a348040c6b7c01a0537490b57281de6183db20d440b0fae4cbb81829e90e11843c2c17bca68f53a3051dfe469612a21a71422a119f87500ef00c10ae329861a3c22bdcaa0f6c8359823d466f5403931a150e110a1e0e189fca03db20d20aa1f50b8e181eee0700c114609c9939865bc50c963e8037 0x3265548c35400208510e7a7941bbece390808f9c94046dcd53a967008fa1c011b46107054cea0693088f08a838ba62b6047315514c0ef1e160bdece011f0480236e4a7356105b38047d0e008da30a10554c3498447d314f4885087102b78a7500241e277228a61c0a32ffe2a0017342b3a28a5f29c6ca8d21dee3d5600b7ab04 0xa08800e840cbc74520280ffca1720738801004e800a238b8cd8054e4e25e3369e3ceb78571c516915281de1a5c2521216fc8e1a84e81004ff04607c00c2ca61c9aa118c71528b40c1cb295a814a4e2054f62225c9841a280027ddd73d1602cc8a00428a43479cf512821490ea1c24b0166787682d74b6b2ca2a0101d48c1671 0x563c717fe262906b67f7b84632ffd2d51882ef07c000246d9ca861e1923257fd0e002014ace5406227ff04217dee2032486a6fd069b2440d81f030784917ff01954fab6a1600504ebc3549580b250578d2d58b15b9530c9eb722ceeab5380629846690314434e821654003c3d2f1ce7bc7452028101862b578c091a29702d49c 0xf530daf5a96c229f8187bc666fdcaa3c4c906c47d8bbe657b30384b2ad42bfc8454269c423591086499b44d9a0710ca8baedd2884c34290e6197722ceea7506c3a6d7ad4b6114fc0c3de3149edb58b178320eeb595940ef71019243539c802782c784cda08a255190616dba56111b003be124ddaffcec5350b252bc3543c07f2 0x58a31a84b6dacaca36f8848697036182086543459c4007f39820145e6e9452503bc6402ef0f1712dedd28e010861860e7aec1f7b34a551aa1fc0592b28c717f8648475e61c421a83339904645bb281973686c787543851c9655a85b0cc3b6d65650c1e5347adc39ed0ca8873c47acc59b9eaf0d6e5004a77581273849664a2ab) (l 0x94a233d866d131c50c2bfa33564f2745329f8dd28bcb07a933f07a9b09f88015e1e8337cf5f84a324a16fc5eab38ff01c374a21bc5ea28025092de1c24b01662e5b6666f809bc8d2342908c8614c393159950c1f8378ee0503bd9a580d6cc51010201586e21e364876250df40bec2241eab5a9d47515a49315e3527f1328e4c4 0xad4ac94af0d5256328941453b8d4d3517f8868195e8637628476e2caeb72acf0a692ffce2498c749a8040d5280de21a5899478fba847207400632dd2c4aaff034ba322511c3849d02009fe08c93d4cdf3910c298631c58a81860e09c794140b4fe90203d8eb0c6f7aca50cac34a4bf8672ac6814826834a820d0c78b896f8255 0xa8b4e409ec1a11c117c66585356a865749de7242db8b2ba83490314c0ef8e1426186b4e5a6a1c0232ed540c30710caf40986a339aa2d6a32bc02c65128284717fbe00d3e74d60caa6ab76a13238502d2a8832c7a521a846a54324cd27355835cb33c40698a4a1ac70b182098aa202d37e834d92206c849032e3d290c130c939a 0x4002b4d4169e97d4098dfb80157359bee159502984749db8b2baca0a22bb9aa8181de3b12e04c8e15f06a0b4f4e9aaf86216aeed57355030c1c432bd72ccf03324951c100a44c4c00c8e1426186b4e4aaa1c094026470b1ba5510f4857383c226ae3c70a130c35a725550e04a01323858dd2a887a521934571d66f198e90c702 0xd6bc4acbb962ff1d50868195eb1320be4234092631d2aa110481ead529ecf1ecb4b0b38ff07a4121cf5310c9aba69f02e6045c4bf8600cd9a46217d4072105267e43310aa2d3d027b0684700e29aa621d34f80262aaa3858417505a7a5f54483100414204c8e16374aa2c1947a52180c44d5c704d0ff34a86be984c8dd2a48e1 0x8ad4007786490d405a6ad5834deaa1aa39dc1a9c222a4d409794c4046c36438be6002ccaa4d63658fd418f7554f6b9adf73d08ca1c5659e60031d28f9b73d1c5ea284f711d1ed3007b2f54bea1212302568896205d9915000b8b3f6ad63c502d3a2b27a996e916dea8076c2a8ab6f2dc6b2a05359bcc396543076f540b4cd26a 0x98510ba6111482412515beea0471d3565d750f30cd10d53dc625fc894002c30686c35001de7b7c1ff88c8e2c47401ef5152da822a65fca2a3807a461a090045c4bf866382015a184d44576f9456523822fcb4b25aba0a8181dfa6a6f9470186183ba4a21b3ca57ad291edb5786a87f0160468924c63a594321100820be60475a 0x90514921f0e464aa09a848d4106288e011712feea28133123e88280552c33a7540998314882c32b1fa86ab3a8a3c9c3c8d93ad4161c40aa109a2cde91781aafa9c058555485b8544570c8488fd5d450ca98a395025e67908eb51465f988af942a70160950f2987732860ed02c12a3aa10e5420657a2354b8a018a611a649318e) (l 0x954e404ec22cf4450337e0e55e88e0ac0665c574d11f108a4c3be54924531f50c1e275cad5c60cc0502d3fa459eac1890463a7d4c2298072cacc6a11b4419554d0f33013b740e7018554d0ecb484b21a82eaa9a3dce905479781659604e3640f2b73c82558039c6d94f40dcb7862895d45308c63a6947233032f5ae4ca2d012a 0xd401720011026e1506960174021a1cfd006958f372a6a46502761167a22819bf07284c1cb6bd11c1583ccb8a4531f5bd543249115f0629ca0400be219007c938e41518871412406f24d11ff38eeab2c09009b113aa80adfe4bc960e4ae0c539408098a9a1e6648b6e81fe002e11026e08b150e8043439fa00099a563cdca9a91 0xb402878583c76a2b83e6e0885a1615eceac23bb1667500ce31f80ea8f3f06c46b0f80c2d452836b78322116dead4306961d5d41dd50698faa268bcf238077a46a96022a45201e71dd56581200209b113aa80adc951e1ec7d4457979ef1d1421390048d14bdc4a1219c43cec3408a42a022011a10728ea809b99c41164725c5c7 0x18fb48f1806e3d1c04ed90ab8287a192c706541ca6c56e56c552450263f554e8c537563c5bc001bc17ede352b00ddeac6b79b148c2c0491432bc01b046490a04ec1175142ad1ad43bd5688578de45005c326a48357a864037c321c159f0f79851f1b761cfd2c7bc07bbda950c01784c381eeb0a1f362b72b38272d3581d76417 0x2150707c0c3d3c1f3a056810a451d1ea102c38be90f4f3969184046cb01665dcb34abac91a409292564550794f7f83e1efb38281941926c56e547a192c70485fb01be1913828093a514010655261c26c56e563d51193e29188f147a5978396808d9602cc00d26ca2b73e1c0a3a316f55a21431f75142aed45b194f7b82979094 0x2324de4b36ab862666aa2d24211acb2b1a1607949a132a150a2147543ab2d6f8484ac0ac4aa373da4bc566c51f94c2844a7c2c041361f0704613404fcf428c67a6a04291b8e5d375b5cb7d272d0446f96805b294a9520a9b88915805d0b6ed5a43ab527e2390142f704128611df2b462de0b35abc78fa806718e47e444c3a5d4 0x60441eaeda0cfa9d00aa68a94aa0fc1b7e82daacf0a13a8b06794ba1d004d60248a19118bc0230937f2d22a1329b1e7513f43f28059a55b459dd47a9850f3c80a0f8fb2140028e971f1b4bc5e004027f901533acdca89946fc5a3d6445c454b394f643e2e161c99e40503a6db402ad945533283bb52bcf899ec1f0f07c390230 0x8911bf44429214b2eaa99ae49b401c27285228e9750c7ddf50ab87166c500dc644049d6722f50e0002b88ae99a29cb4d602b187626c2c9f5ad684dfa8ed44624424a149e2c31f34bbea156a1802ef7a9b86eb6d54aa145135cc7e060f802d26b79bc79328dbe7180671bdd56a79ad4239c96921428446f97680b0051fb01e1a3) (l 0x2d4d100832187ee2009f9a02a3ca64cd513acb5344020c8e2009fd0e09417fcde83598035809f87af9044076c06402a7a1a480ff6f13e0b61e4e8dc72e9baed01f231fdedaa8a46251d3cb93a8c870545cbaa21eb684f23d4d032b660708390647116d051c835f0c8a4a5024e945164789b660700015c4574d7848ea046c4159 0xfabcd51c0446fd5d44e8a74f265d002098fc00019363c404e73215a1d44669238e00b49ac90a01b8841441caa11698ca510612e8e91600a046424124423ab738ff00379e564850c1e895b2d5b656f106af140159a92da00a137fec811b5872144064e401910e74a2d2485c5547b1aee20a8304b3054060aee3ac8805933544eb 0x54ab53a47ba4da2fd30c8460188af37ae08b4ba858a037a46fb59d96d259098bc2d069882639687a59786989605f4b3aaa93f2e28fca296283b0a1c15374e9a50e0e32c84a61b7883578a00acd496d00509bff640cdac0cf902880c821c5966c508cf37c2ce6b510a542303a1415ac2702822b551d1c8510190747201e361286 0x89f45b0f2746e3974dd7681b9524bc6a4f9465108d44b95a8c8705464baa21eb684f23d4d032b660708390647216d452cc6c493618dcdfa4d87cbce42da00e0322f855e08d944624430c96b6829b53e569396064697655df53e4e2a51d8b262833ef1a855a26956f1601bbe6a6e1badb957cc82038c550e236fa93ef1860e71e 0x4f7c95b86b2f2222c0140b428ff60a42bd9108eae8651b7c884b012450c88c5e03c8b8e9f29488c363c7a9850f5cce3527367ccc0a6d10700de7d59314307a356cf56e947b1aee20a8304b30544d0151e534382505fe182bb8eb220164cd513acb5344020c861fb88027e6f41acc01ac04fc3d7c82203b60320153d0d2407fb7 0x7e100011c811a40edc0d1f3537149acc0880008cf3e8e565e8b57656d551f943a88c100e4037527ce308c03ca16a255a9c12312702822f5b58a3a510190e47200b14470a0b43e861ece3ab3e7e247c423f0000e4d8fa1d4473eaae601b828609045a63294420768614065e0b1087b3e76b40500f9bb6808498295f6220fb6 0xa13507f63dac500566d0d49348a740fa78132a87560007b5843d8ac065eda1a923290280104007e1a1e1914741f6c9efa4b8bff195df1440e83900828d5b3d5ba598d7ca4687116b5a8804905df0600008d20680edcb30300447656d551da688c1001fef9a9b86eb0806c615b953e96467df398d6342c0f293428b5150a21474 0x729ac9ab499cea28950de35345006f432bc12c2813b13a9243849602cc8155da57816d65147c8847576924d524e34a598fc343df45370dd6a4f84782ad30b7b2bc6f166c7dc0b7e2ceeb17fe56a11b8a640216a804c30016c0439e9e506ef0c3d5374e9b5968e22862f34228516aecabbeb4728fc158ea21f86e2849740190a0) (l 0x858140b0221014328cee22d34ade2cfeac02190e1e3e0e00ebc0b7ec01d0e4adaab202984075819f9f12484156b5bac93e44fa7254380c8a06578046480b9d726aa0a89f4e4a8701914f8af008c3893a9242c0599b0206502abb4af02dacafa28a3ef228559b86eb00ddf3c98c0278d4d1401b906a865382490b01665e00d88d 0x93090bb80475ee108ca23211562e628ae019fc222a268435027e109751420a9f5f080a7d6c1fa8ac707ca7d5c1ea94883c57d1076bc403a50cce0e560941c2840306ea04dc1b28f4706aa32034528019a9e6832543d062a7d4c1828eeb05eba420b95e95190922055ad7c9814328cee22d34ade2cfeb032a48580f4ac8ca3201 0x52443629f970d6bbc06a5c5034abc63429f930ceb77a199523432aa3c191431986353f1e189479386150c7e1814d042fa8ebb0bca7e2c2ea9f870b8a7e0c2da9f7f0b4a7dec2ca9f770b0a7dcc2ba9f6f0acb6221554fb5854504de14d44a0a4a92051550c5053ece13d407384e53ec61354dc098ae8212d5d4094a03cc24a8e 0xe0e280618283abe503241a415112a067b0089f5930895167d664d050c6cb9929fab110a7e9c43a80bb10caa2085507062116b8106a372209629440a9fa3100aaa21fd55343f2a4bb1f5409d87c5ac03da9f9f0f4a57a1e57ca43c2e9c8775d3d0eca4421d564c51d143e0e6a7207259214715e750e0b7306f5a9546e53f361b5 0xe185281006b33568fd7851f01d441dbfea8227bfd42076c1158054f488f3b506b67f7aba80fff4b75870000518fc0496c158d1e51604d0150a2147543a0003f08a5527c80040a0206d7fed05a71c851146acf404007f8289194a046cda03d5d16ab83e4420286519eb85d8b972914aaffec4b7aae7abacada8a25aea6b802c5f 0xfe4b3f6627bf1a116a727a25c0ca91d96a9f14a5e9c26ae2bc041fdd8481858c8f6f79e8055a10d76cd11e8f442f8b8d162c22586b740cb65aa5ea62105826b482e00b38a9072b5615d304063555772ea0bcc287cab975102ca169c4bf83db91978241716a8c7938656ec5cb966350d820ab8822945df00f279459bd006b4a4a 0x9a167e50c0e33566ca7259f5736442a9c97515527c02098254524e1aa91f72d75d55239e11be6e2aacfb6268a929984008904b9b53d94faa1e35559c1455d8a4b1a118ad97d48e65783c1a4eb211c935640d2c06e1aa25294a3451eee210e1a80c7b7835d8fdb88b5099f4221eec24a5259fc35ba884a42a4147b986cfcad441 0x53aa83aa1908b8ab0850b3c42a421eee88b71906c324db13f6511efe0d7e0cc60a09b895eeb11621a617da8472627d448a84be113f76053c205105e22062805d5d0147464b3f204ceaaf75bed42370c98ce942c701ffc31ef60802a1345db0538029048d0f06569655adf9e5acdb80402f809f3ab69a86ca01cd2a66abbd6735) (l 0x585d498748c34f85406c3075ff8b3d046140195a596d15341c37500c2053f8e107e0e5aa95c35012107f0d318607442a918a87195a2a1d69f14a5e9c32ae2bddc24560f47efd4d288f940c1660aed50100009e481a7195deb1f2de6b7a2e00ba9ab4ca28f850288f7f06bf066305b89024317814f9f5122a12fcd6b40a99a88e 0xa1252987f4c052ddfad6903aa1029328a62602b7f374556a17092c2ea1d3814b77e80350d860016fe83ac96f5ccbe3707fd47c3b574d99fcf032b4b2e10b091b7f334332cf57c0029d09a173e1753f960814c6188d656b0b9600fe18a001285b7084d122aca7d58b552f6289152b7f9606c70f83123e4b78083083ef80053acf 0xd7046a1028147132b85ad32bd0ae06aaa00a587c79494212806ca07c780c3fcb65af3ebf1b6927594c3384ca4c048a95bf9ba2ab8b1000805533d4c4de67086846329652f9db85308bd40a787c5820533d3303799c231817dddfa081527d860314c0817374b4ffa8ab32fbc1e5a5943afe15472586cf84557300d96b3300c66e 0x7222f86426355be573f50484cb2d7432c02a129d097e0ab02ba11e5b1332fbe2ae9b50ebe5d502d4825161901fdf0f9b04aa3c1f840def86704259602f0d962653cc11962594e4f4c10e5e17dc1a266044c608aa7e14953b003a6d56bf10f46b9a20d11f2c4aa101331f2e2d94d2904ba25521134a2935b47f6ce563e4da99f 0xce42922cf60b7859fc3036582b5e18a8c8b38811225960dffb9aaa7dd3a42716b3be575b527146845f3de62c43ca01361f3451fa8f97294825533d1feb009338027162c43cab3b8688994203f4151e1c4ca15a80c230485ef5dcc8824dc0204e600a6729d5445f08e191aac02b09bed6f95cfd7055147c0c53fce303cff18ce5 0x180684be2ef1f4e0da61f4609d404ba2e448a31ed117a757a55d715020097290826500f63ff60a1990d9e3fee409f7072f84b70d6070829ff30e276d887d412d3e76c89d6fa5b61403a717a458056355bed75b43e4c7fbc4b29beee91f84fba1e03e7de9d556ac852387e17bd84ad0ca1900002378526d42017cf798b10f2804 0x280f8b6ba9060e0573e3f57311f2a6ee15a867605105c28508be816a15d857085c4d4727c2d413b7d44206a85e7752a2903112aeb890651480f50355c44e729fd2007476ae92b34c029520e66ba850dae031142e70b26aa21043b131f4faf4ebaca60daa450baba0dae400683d61151f4ebc86c71fff123fd32c20a630b4db50 0xd61b7c498bfc301a2d787961450bd613f6dc78faf201317ae803cd6f861f354e88b852bc828e230d9f1328180a01b6d45224eb4a7145235a545214e755d713a8949f0106331c7d595ff02a600b2e9b6214502a660f6c1d0d8e2ef3ab401675144eb152a23e36f9a5bd5da4121b5c7922a50886d3647574d500c6b2a2657e80b0))
(n (l 0x263c7239238a962b5cc57ecc8e6a8354e633543407572e9252cd0b48262f708d8614803d48553200e5a2939c836d9d21262ff03113ac4ca342d0b8a87d995cf00b33d53001460a97615b48251c713f6122d42a20f8fb319e8051b005af20155c44026c055c0b036fb354340ba45ee67a1f5ecd50d02e9af271100aa055c026cc 0xa6a4fb549c502c3f811804f2132831d908a125e0fa66601802b6a60054c0d5d5aa9d09a198a0eb014e0a005ec14035c2aa8e784cbc9cc40f5db0096c0a19467402e565e3f5d2962b557fe2ffcc51d00a00a2145d08f6706df6d8707c1fd84ca055c0fef5e412ab27b83889c3f2a814053058e2fc54bf1738a0106331c7d595ff 0x1ca179c31ea9434b80951a09d7fb1ad442a2150759a0e5d07dd94f52c2e12ba52c56a34100dbf62a40afa4c50136e2a89948545218656ab152cd02150759a0fafaa46afb856b6903d66211c8814b3202b99cc0e2f6c6381fa6bab59415a804f39c84cdba4411138af7fd6eb5aa92de3edd152f6289c52b7c7c1891f0a0550280 0x23d0aac50a14a8275a545214dd4414fd00b26a445c367a525a52ed83ab5abf33404654eb8a8a41b6dad20b14295935456a1a7d3fabab7110a6396a4bdc40a9b5741d6807c51fe28b694a366239446df2cea25c316b39e10406185208553427650eb031718a162759f9020ae2a991862a68ab308117b9a1e2a0029124c2c7148 0x65be4a5e4ad2acb2d4b844251687a393a924c12302c304ca02600d1731a02d24be9d2799c4ca0bc99097421d734028015b7242c50c76028c790bc08499484799aa135db0096c1051f4670c047a275d85405fa885f8dc5d21088315bb30185f10ffa296660182117c68b5017ea2555c79e15d239586cf312bb3018a404c17c2f0 0xfbc74853581194d55e7e457d3311c570a019a6979a54f8b2280772a84aa19ec0101654180b3bc5b6ae63995c29cf353c9a840f4eb2b162e06b12fb45495488af9d015a0018475dc854eaa22bc651280ae46783ab41dcc98bd9719fc3c124c42e9359a3a8fc70fc300a8235a616fe658b3604f3524a9f079f9d3d92e679151f7e 0x2cd67e92ae978881e010caf4357898487e3a66744a696fe6588279a9450a093013cdad07523efccb7c98ab5a8e9eb52f56a60a5f95795a9d419f68556b58bdde32894057233e545345f73d9e4d6535f4b8bf4bab0014c16184877182550597b35418fd25556a25558321f9681fdd2f1103fbc5baa3caba94026a793594d7d268 0xcaa058c92a399252840c4b1fa60495c2458fa16266c45d612a8680ce661b2a411017adf510950529dbc5fa9e4d64c5d4d5e2207ebab162b2dc2202b0fcf1e2fa3289bfaaaca8a316d4171cfd3d12a02731dfb9ecc5fe01810b24a859ba4054bd6258ee7118e12a82cbd9a9bc3f0632dc7cca105c8924ad0b1b58af3f99686a0e) (l 0x3cabc5937cca7cf28e8f71adbea01d0ea80fcdcf8fd7688af17c848a80ec6f25b13ea85db082a875713cf371aee38d405b6af3eaa037082a875406605d41852b7c0243ca1d5b144a13a18cf7f163b4c33508d9141b8d9d63a7d10ad12f3cab5bd85ae56c5419fd8947493cbd4b1c87af8317bc27a35f89e7e124fd201e696622 0x75a519989287914cd003ba3780ba94cc495fc879656902180858ad787813280407d62451055ba82e520c7edb8150994a2c997021600102ea1b9d5b1537ad86f01ff953fed144df49546ab20a8e76e332b1c22b5a0d1f5cc175378156030cc0e76e10ff4e80520ad758145c22bda2217c1ff953f07166b3c3151faee5929ae88b 0x1559ff7250dc609977f520f7e51fc60b9492d7c18de812cfc214801fcfc21fbe28d43af4ab6293f94b60da58784111b71092c656283d6d4167f8904d450db8487801fc6d28a42d0dba208b1c1eb6a1677249b0a9a3ee9749d8da6203866aaa2d40ee9f2811c26f9f89d8ca362b5fdb6b9620b9e6cd5f0234a5170aa24aa65a9d 0xaf164df215a868fad4d89465bca7c20ed2b4b15ab8ae270284a300b1a6c5702c6a834498b19a8080996d95a6033369502b9029856f4af74da0d0cd60b07f182e524b0ebc50474b532c7cb62288cf5b2c7cb6228163050a354020265e296d95a6033aab36955a511bc11459ba04f725d6413514370b1c2547c928ecac4244136 0x4fa402594802a49f4ea49047616ccdd21fcea6816dc817c741404dd2c28e13c6aa495011a6033d87f40cac3c4181b29e7f9b817bc704931ccbea7f500e6287c375a9a07ca72343e3b13b4f02b85b1540220c2b106e7068a89a9054940668ea8307d543aa22fdaaeb858cac4292ee5a5280840b6853f7f570909ccca3f3c78be9 0x3abf67de0bc044a16bdb5ac3c555402036a819c1b9c371d412cbe80398a1fdb94375a9a07ca72343e3b1e0590a0715052705624ed06e36a423657d9267c385a29453ae163715e135b50491a55712d14aa97a52860d256135ed110bf556818c4cf8fcb40ffa6286ab1164e33298a440f347fa369800b17f8644251d4639f84f3b 0x41a98d574a5260bb2dc601eccaeb752ad7ed9257977159254225dad6355aad6a3591aff4b5fed4642f5103d0f7be50e63e5aa96425b2144670a9413192dc8b1aaa511904e7d5aa9400556b79dd4ad50165c4a01b8bfbb2dba832522963d53301560daa0c0e148b5b214021071928fa81292a92555550a9773ae163088a6cafb2 0x520165d36c5ba95c378cac7a42a740100326110f0d8f1a03ab8c7713fe966c385a09348f547f7b106a64239d2563b44c05a0080007d243dc01f98b4526081289508972f4ab34c44e8295b082681bd190bd440f117f53a5ac06260d870c03fadcf243dc31061ab4c130d4c6caab1035b4c538c2c453aebcb0a04df3d890f70c) (l 0x6f1dadfcba82806e62c04d215b8643458aa578881cd65a8107081a28201d494035c4e0405508da7222df8a41751ba71faac4ae91395ae5009e5f32bd14ddec050c1642931965100ac496ee963a0e80c028052711f2d54b642c845a0f2b0007d0202d4e94c19a529e80bd7725d304c0026a4ba96a252257511be138c800b09bec 0xfb88130e7dc09fe28dff84beb122f2586ca2c01c5007ecb5585825c8cab3fe189005fd655072c7f9b0c40caa54423c82e8d589163637a87f9a12f0c4950227428ff4811697c0d1045bf11e40aa57c10b2248112a220423f0389145865aac2c0ddc267b7ff0e4b07160304ba556e3c656ec504187288de8d7d198e4e29ea10280 0xf5804a1bed48fe117765e71566f64c467005537f0cd54a718c005cc54aa4e4880694af6390156a187ee40ffdc8907546a7d0d8f0377232c06014db9007e3dbe95597d782840ab5397e526eaa2554a58288f4820c240c81fdf32d0ca976c367f002039701a07b35bf4a2d2aa81dccc7c66b1b073fb0c591a4088021feec197625 0x40acf2cdefa07f5b73c97b1419392a2d46ba82f70b9171038ce1708000496d4045f8e24065cd8b5b8886c55b95067c024d282512e02dc67e089cb41ef54805d9242516988037783af7a5f8e4713e9deaa7a05151b17845dd956bf3cbe717d20e0fd5ec9662ba61bbcde259572228a825ce025a0870477b568b205423471c6fdd 0x2aecdca833e010054f2f9c5f4804a233840a822c272f06425b317bd50dde59545a044f413051525fb4e7f238900545151b156bf46bd4b000477b5a8588ab5d7961413947f7b103e84695374453d40a01f24abd2ef4b7aac5efb9e4bd8a0f7ab718b42012cafc7127a29f514546c5bb94a2c32f48ad8aee47e19ec504055d103 0x420714424b1a904708d5a80617aea0a60a71be3545193d416356a60a2492aa806292b8bef92958a01924347c5250d177aaaca28f11455497c93296a0b5d2a34aa1958a013b8ae190ac5743c74158abaf80eb158a0cf806a01fee2a002d46012f1eb893cc345361d825290630157f200ae44075cc942bf00884e200a898731426 0xb09340825d0c2d20ad8a2509d29158bdcbaed42c64917e008708824c78ba4cfa14d887e981c510906870817a967be59597aa4562807e34b92461d65d5231cc559594275a914fa5a7c7ab8ce823c690bd693df28081687a2f651b56ef500956bf020c01ba45d05377a827142ba5204a39759509d55649c0bd7505305233e058c1 0x88a79dc0b2da9c601c494226d72d24a510967a5b00c3c027e290e48a1c221421a8f070c4e02045f001beaeeeb342280fcbe1441515146f5b7d7255c41661596d4545c957115c414d8704e38aa9f94067608f88601158827c826dd0a408276e8e50114b2dac789c52605e4a10397c323a1f315580802f5e8e1eba8af6aaa82b9a) (l 0xb35dc2b2aa9c789a846090cc3836920ab08c0990861b2c291dea22acf647faa7509ffc33844242a813a2d8c624c16760a7cc000261c230ae547f2de8130524bc2ba5d314f48850c690538cef7abc2d49e43aaab001bb8c851fa1220a32c8e15a95977e5715e5c51bbd5374f9c46a21d1e82b92d71e598977e514bc046d0b8cab 0xa472189c82ece420f1bf2d806f34841b01310c060f89ad46a01cf50ed7029e0c2ef48483eeee459614e3c59719508c439eac461104aa6e9f658a5e1918cf6a8c5a596e540e8d722c18a925489872baeb732cf520b7016718fe82cc6078a3bd696e259594e3c5142386a804439ea1486523c51dbacb091057a1ef93d6a052d829 0xfaf5e6d79c5351492a1bcd2106c04c430e9e4aabd20882270a1ef1a00ef4a9941b51f7709051d8271650c7c3392aaa6c309d541869a5422010495af8e28463198965b5233e5d538c738c2e32bafadcea49cf506235c4317814f0d7ea9170c88b9d5087962a0bf02de71e30a11f6601189040b381306aca6b2ca9c78bae34a118 0x81a11cf7506f74caa1737a5e356825419e13bf0153d5fb45e057cb554fa056ddfb55f2153390c4271388f9976a6023408162e58d95031fb61ca876bf9dc94ce6a08779a7a41300261efb25f2542261051206670015055422ee35b954b39ea8071250ad1fc9cb53fd0877a04c54e55530c025b60832c087a0c7025fbf2921b14b 0x3a792942d12c13202c6ea02dcc9a08dc5fde97567f29e01308e5d0a09edbad53575d06b8e3acd7b45de96f95e1140b38c7f421c37d906fe8168255adce20f4629bd1b05b02d7d0bcf081308e5d0a3ffc130f85cca011037f96dd7d1a827b9fd6825103ea3590d55a7464124e581aa0d30ffb4c0fcba30f703d5e8d4bf53fa8ec 0xac940a79ad40b11a0053b4ab298031ae0aac18a601dfabdbafa2be52a0470494a1c0d2a3855f25462500c53b0a46830a8cc31001dfca733045e8e60078a5aa068473dd4837cdabdd4c0170158b1d1c2cab143b500d4c4ddccb742c2c30d05d36dc099e5a803e81c9c81441520d04119ad3e06ff55aa13106da0406bb4988d1 0x8bdc2c5bbd5f4d7d050b3f8c52c8dae2908c37d906f02ce31fc05b9136dfead51cf78bc52aa68e7a6721d14bd42ac4c3332aac9a751da9cc008c7d1888a5e20684712a0e587070a1fde2f4ebe7ad58bc4a965533030b5c116eb509801a9003772a81926ea5099f17f0792b7502760a0271908fee1483f90e90342384c3a3544b 0xe6d50091c049027b069505ca0b29284653534d207772808a04ec260870629ca0400bf5c28b464960411482606ff4c4f556b75ee0730420962e05c45caed7bd535de2ff0c8c733ab4e956583a84e3382ffd6732bb564960411482606ff4c4add4420a13b4790146c485c1669bffaaa2d11a4c0c3570655aff0a2acb065aa97895) (l 0xba8a57494a83bcc9a169e1015075a2cf921638002f002371abc2af30a5f7d6ca8d3b45cd8b59862b2675b280eb1eaa0e75058f6a77515940a391af45fcf80c7d7a87070a1fed2facbe9a84474713dfc05efd78f5e394e279648457054b5aacc4095ed89618b1b28f2bbe5e357d15eb14875fcb009e1ddca1304550e1641c63cd 0xf7dd6a1304af435a0d6805d217445dc17c95bc54260aca40aad94875b10371b6010f25287878801e6021e8bfc144972bc56f359456b259216475ad95a14008c010cd90d55c6afacbe9a859f21e8004914a43ab458049dd7ab52f9f01541e6c0d00eaab2bce3d5c097580b470247b53ba8aca051d310257b625872c70a3cad013 0xdca8d003199832faaa09c2d5b2e3782481a4cd0387907b88941428eea8dac72826234d6023acf025681eacd116815d196885dc97ce5e3d7dc5e61739504e16ad913ffc25f057ad5e457d8544a059658102e05a0e4620920694a8aa4bf58a29c297c151b57975ce17c344506402d140c484a03c2d013bac70101487500eeaa5 0x4e2d03105c731d68d0389b58012a05ad3108038095af151bfe4cf202801d4921d22cd4af1454f2028d890b82cd37f16988a08b02d641f6200e069578a1c4c4914540951702d082da29c58e5031b7c6308b0b1cd0ff557985ce55c5744c585d0185a8a42343bf0550e9012b5ead5ebc72c5ef79adeabc828c412d9063cc46c2b4 0x9b166c100606aaf565d604278a2d11a274a5102de068cba914a047b4a0b05a234238cbac8a84551b9655538bdb83940c6df6d148e1c5a74a3940d1a3069e28b84dfc38b825f1e160abc82f30b9cae16a2908fc668012b09917f9270e5202c74b5eaa1ced1f1ca3104b642af01d43a51d2d7aa196d1a164160a7ac2555086e6d1 0xa5054e95eac2c30d204a152209cea85c8bfd12e02d7c005085810f8e20f46c16c0b5f47325b5477ec15629bd012841c28ec0204c4206479762cd8261bf157b05f6d472f0284442f14cebe8e2054907fb5f53c07a48ca81a74b8be174cd82d812642e582a1c2d59af5cbc82a45fc1308e96bd5539606aaf5008a42304b650ef09 0xec0bc22b4e8e8ac50d9149c242c30d6dc40d42a44102e08ae5fac25480588e4a2b0e2cb6a1c5c16a2cf70add645281130126392b4226ea2e4305c0e7fbcb3012639291a6e0bb8a89be411b5d00566bbb2895af88bdf945e2d79e53d5c8a5b8a845c672296e6a072c68f84c68fc65e497dc554fb157854322900a85f2932043a6 0x9b2a257d55be9542c5212054a4c5e7d740508b84efc50095baa01f44adf4a1aa828a406d45ad2b9e10faa068d24b51e811709df8a012b75717c132baab4e8d530c9ebfda2bc8a3120847c85c357985f25623633495202e3cdc809b4d5be144e5819d1ac58a0242a5b6a8fff100b11488e08bf70040ba2e795177a100f73281cd) (l 0x2ee11671b26ac851cbc597dd554de551c924437ea867c95c397995f294031905d616206972951793204602d6b05480f8585e881a0144a179b2fc2c553099a5aa698eca1f65fefa500e6c54e98a2a1ccc3df8997784dc4fd855f899770514065faf71567738c72ec750b8be080da48068b46ad12ba577d2f3284f50e364b9068a 0xbd10340289284052423650b14541955cac6fb5d21d22170e1d9334225211709de0a26950e283555490274d5a3968a5f59798513ff6140a280cbf4b3b84612c0b999a4aaa44a0e3e1c54900d544e5a3968a5a416fb5078e1416c158581529557aa21130e2b9410270aae0c2a10f0a8e12fa072720512d8afc4e2789b7730bc7ab 0x717a55e757a65ee55c2356c3cad0400ec20f69a543d24f596d64e55cf46aef884035d2904c6964e43fec1bdd8bae36a122d30108fa8c1cc9f16fc2b4e457a4559fd1a798bcc2fbebd12e86af3a96413dd2d2ca3129279a5bfd453e5aca71a5c5966006f75181494bf45fa93979956d5e7b5f2d4a273242408c05ad612901f0b2 0x34a8d3c86e33cf0ad3a55949ab8c28c6120c7328c7462b2dfeb88ad98baa2d7ca0caa0609bfd48b41c8c3d19a7ae838da8c41cacc0a39757513fc63a8adfea112fd1eaf82053abafb4b7faa3404cc6ad3a45d15567f9f955a7baa5c557fc32217a5482e37e02a392c87070a1fe72f36bf0ace4be734f9aae9049f915e4d7e45e 0x728efb77cbdd2a12f181e84ac203d22ae92fbd6bfa4968e5d4d7545424e503d0918c7fa7d6f9538d1cbaa284cbfd4260c8b2189ee40ab114037faea8a13064520538c30b640980d2ff5be56834130345af025746ad28bbf2f36bd62e8aa27fa67525b2d56af95165a9748bddaa4beb602828a32af36a12fb661f3d0a3967e72f 0x1431b0189e8b1d72b2c8b440ad2405205cccd08941c7c140c246c109f80bbb0469eb4f2a13b1fde292d28b23ad5d509b88099b9f08a633fdc5f0e548178c62f5c48205e7e9596940815a2ff66844a0e1e0a023ad586c038f8c241a2a1331a8a2b7eaca95a08a633fe9e5a5168d5e6d693d415c57f5d752525952b5e407a58e02 0x81ca996eb368512eb142f3e3955df5b80d2a3567cd0bd8d6b69bacd8116881ba122074954296385c5138e470f6e31ff525e3d47bd91bf20662a9c45f64c200a8f1d78340c22fa4159ae9c5d557565e017d95f71412f17cd26ee5462cf90103ceb0a6c0047a8b4d78a423070d874baaad1eb217ec2a14743dee900fae99a07232 0xe954475143560a8baca92ead0a135638568a522be6854c8e7f5abd72d84b48aab8ee33db540cbef00f525a597e255afc0c582a6aa68512eb1401a5a16e1b148481c9da4ad8cab5bfc6a19adca3567cd6d6c68d8116881ba12692a81b1971f45f0c5dd6628292ea01ad7e853c70b8a3b1c8f49aea8b5ca8a6139caf7e8ebd32) (l 0x5d614006a0d582a2a39ef5669288c6a7acbebaeb4b832b3c8c2da322510081a4a62dc804bc95a0c1392f988716e2817b1a5903b032972c3958daccefbed628054e1c3c1b2a67b0e5e141400007b11d6ac1514085cca4ba8c7edaa06163f980d9a80067909c961c5b8a05ed74a9a5903b032972c3958daccefbed68341b2a1570 0x7134dc24e8e03d714c40210b3a5f5138220086c6b3e2dca352163031e3503918225ad3bed44e0040174d93e6003c86049a5648174a12528a857c607893be8c8b56303b590b38ec6502fe0d943e547ad62a1cdc1b2817f215b378f68a943e3b25a3c0ba970b50cee207ebf5418fbed004f514399b1667c8060601416935d516b9 0x1ef09456aba2096b4c4e3fc8823b3f4120bb5eba873f51c9c258c59fd0bb90b988b4ff2208ecfd0480e7ea30e12c636e8234e28d485bc26f9baffd6e1b9a02082d621fa0ae37a4cb95504beca50c7c39db7f5361ea64456b70cb22b1914da5032ce28134b11add77e542d6883c30008aabde96132086a701c5deaae36a19658b 0x12b1a5f52bb303958935c914759818f26d463ca56765e097bd5f6962218b825e01e3aa12395439f844305873f286146a22e957a8dac639b56765cb57da58481c9c292081db3a15b1143841cec0c79f4dfd73f485ec123745180e7e481068131ebae9aa8e50b2c609cc0811a92071021f95747b7a8a85c7e68241768449a2cf20 0x8fcd5340e96c88c6dc38ec922a08e6511e9d50e76063fec52b1e305a6ac2cc041a1e056790142a08581672f31333bfc8764a5e2423fa95d15423c915d3015c060e75eaf8c6c9da096136a8e3b2c7550b4979481215e32dd5018195d42a0c86090c9e0eacb040704879e21a4c858d812fe82a183217f048871702817b4d6bd0a8 0x51f9a705d0c58d0f430e46dc6a78cba969f571863fb263514554d05c028001b93cc100b6440d270fc3898f20281300015042c37276499d51bfec922a08e6511e6754d90604ad1580e8611bcbc411808ea546a78ced04b024f0b19229a3e1160971820780cf21632975b063c5a00081142a9156c8a6751f37b91eac001e454102 0x18ee523915d219b1e40c3e6e3e6601875d17c0c76865c42220ae8ab0dd43c51b14829ac95b1d44321825b70c13501f75985f37d6a3190c643b5209e0b77382b115a02193742a03ed35d831f59b6400b8cee50401501a0c79014098000a82161b93b24ceadbf847ed6863de60805b2206906936e4000351bc54d05c78026d6a30 0xf8a869c36785003017adf6a86eb811b5c1406870b8a01469d814b5750a0060334346fb574a554c19d823f8100de6c504fa25ec174355daf68a062c85b25440d9a14eba031642a19f1053072a010482aae33f2e4304b6e1891b15003ec03facc2005f37daa6c78079028c662b5fdc4aca29065314103d0d018ae940318a3f1ef6) (l 0xc64db732a88ab31905f4daa36f840a394455d6d018317de1ba8c7ed598807fa82d9ab7bacaaa415d1561f2a1c70b3e2e02053a1177a1c321bf1d5e62903d0d21bb21b708ca026c055c416c6eaa6de1fa8747510a8051700a0126300286cc1cab9480ada53517129905b051e6b3b421af7b5a1ab66682a5e0551c7ea11baa2cfe 0x6755e297aa5f6944300cd8728a056b71cb38a71e0dc4364f28f40b4f0001718598102916c21c23e9db3355d49a48a4ab003023805d6d4d35c32ce2b34ad474e509801d31999e94ac070b325a301a2c6014b575a1940c21cf10674cab36a8406850ff76ac831dcacb15622a872a2e05f54396209e20c604be8d3e00ea14265520 0xcd6c68406d6dca70040200a1b43be70963023f02f40b6aadf0ab3f859b5e6a296876d6b034183df34d20410ebea19c5a88d4d63c25c0cc0e5e50902e34241c2d442d1ca813424f9ab1d4bc41918f68103cac21d72ac408874d63ad182f1211e31a301a28f441ac9f026408e1140c560a117f64d6510bb73c27801a8167d389b5 0xbc5f814d079697c294412f409b1f942800c0846af09db2755ce16ce57cf93000bd234d1a85c11682649070c3a58815b2a4cc206b0b419a68d5c99169f30e96001813000b870e7852e9490ce501876ca9330207c1b743aa93c14e6e5011eb24716037ccb45c6ba12d3db9e11b27cabf02853be8142cf04bc43b556d2e37b26312 0x814382e532ce8a163d75edca19ea4aa9886093d3838c837891fcdd789504faa52cb64718100547caa879c5e09e45c9ed7a9500e60dd6a681f29c8d0f93c55578c1d81800608687fd95d4639807642863fae0d61f089e782bc5a8ecbb82d383e1f1a88620f805d85e006a36404ec8bcc6e443c60d804228502bb710336b001a13 0xe7c51b0ea214ca52c05c4babeca263d933a1a52ba14146e49d15c171bb65329d0099e43de9754144b8b4d08398ac355874802db409357aeb9f14d6510b51f801a93a2859edb2069018b0749a054d2044f2814708a1400c1ac43d6283e885db9e006a34080c5a9a4086582d0c7d9d5d10a652170123d94207cbaa130e81003694 0xd6765569e9cdcab5bcbea139c67fa68aeb5d4d55355829a3007ec1c435196038a8c3c410858e2edd47ad02b3b2ab4f4ce329d414780961518000190d40e9ed814ac514950ce22e9da1939f56584bea6c3ec601e52bb916bfa701c2ac57f25e2966e5ce1412f9d57f3009e6f289e4d3465841cc561aac3a4016da053a2a6ae63e 0xd2ba907b10771258ffb765050a12f8d4a95a64e7e5961302a0403c5a9c66c3ee4fce76543ee24bf39504bd228ebcdeb81e89749514220cc79da8a17410c8014ead4202be02b607d447543e65590753059e142e236b84807d5564057c40079dd14950ce22e9da03a9840f8ab09813aa9c809dcc404f295811c2a84c03131a7ca3)))
open T8 in private def ad1 : T8 := (n
(n (l 0x3ad57e32d5068ab10201f4e8155419ca8eaf532df81e5ec494705e197df508b030d013e5d8a8100fa792af32b31d1ea9108bfd2ad2775ca9413d58472ca84705d2e32a17705069892e368330a166050276a9ea8b311022b2807f39d97d338cb9f4d1502a615ccecd581d4b000003243fe2106bcd624a9fb83443f6d99088a41f 0x40100199c07692ce2b81371559dee450eb6211613d78a4232fc5c555109844f76b009c41b55574f99f400138a8757220f1d2a1d7e0ca882c15285081a51c9205440eaa1684556963202c621c268148222031feeb3f868d8c23cc2e0474f001087234f9171be795cf172c504d68a91eb138a808f117ae6deb382a65525d7073ba 0xa88423a95c8ec02fe12d68153236cda7654b4fb16fe50202c2825cf555ff70d83170210c826e65d08f6a8daea8b68a94d9074312556108f60ca1d7c887dfaa871d10d8ea7211ec1d706522bd10b88c5faa9894285a6815aa6bf96a84fb443ffd69bef7451c81b435a834eb8a19d2a01f8446341ac8e908fa116030e1107d6307 0x105aa063c4960a2635705d584d40849bf4503fcc8a15ad34765118935736b471ccad865b54b444e883c867a0525687d504fb150f7663ff7eaac26a0424dfa281fe6450ad69a22234d083af9d944624d5c32dfdea20f5204f07d5b614c9daa5824daf365010c566c7ee80bd46e50b941a790a1d0db9a88de2dab86ee33aa452d1 0x43afb541415aa163a06dcf8276ba8fab99b509896ec5ccd11b884f8bc7de17ed505056a858f2d2ff5003e461d38db72f4129e42cc141064f07d56516ef57ab52b26b0ad484d8ec5033f7411880ac62f40d0f750cec500fc2f5705c6e5fc84be08eddafe956a0277d312856b4d084b93570eae1d970954466b6888bc88aceca23 0xf9b9736b98b9689ced057b9d74259fdd0a01287f175bfd5d9547adceb8ca87488c416a8b81c970b5c6173b5bfd7015968696007c8c390a30c1f7428983c8f56a564d615a909b1d8a067ee82310158c5f82a1f549ac9e6e8447e44766a17b2dd8a082c6144c5b5d4d2c725214e213eccc851860fba1623de14a1f5200a04c5deb 0x3176741cbc8d78733470b1d46350e6e8b84d6b4fd94a0d6165c21fe5b97b3d49e502883eed41466ca8e7fdaae0b906885dc81c0001a0e4972d2ff56a15deaa82dc841d02a835cf97b15361c8c43a202b6a1312a15e66a820e16e8b9f28277fa8ec02de0e5e6a1762820ad75ccf7851317ed521560da644866e3cad5a8c0bd800 0xac169a1343dd3215e14bd3ad815b862c2835cf955ff0691e8171f918bdc1ffa95e2f735ddd7c7516d7c45ee96fac72c99fef1592c02c53cc15127948f0f9017f0ec6cbd9d0733470b1d46350e6e8b8b4fd94a0d6165c21fe5b97b3d4c6527940a8a0bc036224b2247098b350c8db07f6ad94a31adb0bd80104632ce4214e6cb1) (l 0x60d7e58254bd41ab06a532fe7a530e795115e7b59e543021fef57b93ce574fcd502bf2146ef4ad0d2ba808598465fea716ec2e2eb8cafe418f7abf20e990af0a5ea6ac5d423540eff5969f62ecc36b28c6276f9622a7b5e4d0389811afd8b8ba8b0d992f00234a90b3520aff50204a28e6a51800a68eca44a6bfd436128a2b2e 0xc5a459d55c6f008644318800a899c762a26307630e9bcc148c44f192c2d5069e42aaa9235dcd7195bfd4d20da5b1f4a967f9119f195bfd4d20da24bfa549acac008b8b8eb0d059fe4d17208897c003aa5d35485db8ae12160c295a58c80b00f245212e0eae1d542d51680a2635705dba4063c896c0d00422571589ed40026cb5 0x3c9e015d60a3eaa2775d0a152c65471574f0050eb6a014535af50fdb44e63b54e67ac147d5d8ab5e36afdca89bdd1ec4f37171425f2d0b607d50684f3ae0841a226b0dab2402a4413ab5c9540a41aaff6a7653e10768417187e3eb31fd22cd013c555076b51ca42fa30eceea5482756b92ab076279bad3fe4aee8a237dbaa01a 0xc022ea8e4015dcefa8ed58e0064d66a95cad161fed06744cc9dcb6ab05c6566455410e6a143c3f2a7bbc317185cf16f3a4d3cd903f802e04b81af58a89ec42fcb4efd58ad3bdc76813ae1562c1467ed752116ba15dac3ad8535389c52aa0233022aeb00500a6a29202161dbd802e30af1629af7ab8ca8fdb9ab33fc85b8ed503 0x2011ced1a2a05001aebde1401d8336454280d676b8b3f2f68a2f2aa77a28279929b0ed002c5a675068740325d292060a06d7008ddbd714837891f9f9413718a90802a0d8f2c173250b1d6bf2c162800472062a3b6018f156d859dd5677719c12d328e779524c4320b0782d100942f56810342176b8f0a0b85c8c77750cf5b554 0x78114181a634a2e05458492407f570c3a58393b65521840a61502ad27f59dd6f45361f625b7d40384b81981a044a888108f9a141a0b81c57424097d1a27f130a182cd0a3c2e34bc7a89db08b93931a7c6814baaa77a2f42a97a1704c2cd0a3c289db08be3d7e750309f1a052ea419d7a2f42a1679eafdb27f500fc6565d401b8 0x2884fe040151f3a845f91ac24101c030255b97ced6066c6626fa3a2b80d5a427f231f880fb01898572e5f8c040c989a5f982155d380928197003115758028752d1712c54c196d6508861710c30f01f3e4c16aa9c3f24c585217e2abe3388b0cf8a45a82411c2056ac910787fba853c29191a794cfe027a2022e60a01e4df3629 0x840f9d4524b590cb638b3e660361b1a218ec091685b52ed0a4da117dfd7062600a254ba4110c94096044e99c04b995149ac24c2aa31147a120e9e8a2d30a8b63143f44a974b0001870c41f5044b42a7e598649ad93238430c185c2ea90bf155e1dcd9ca450ecc01205210280c1b68529c0490c01fda10a4629218ebe99dccb6d) (l 0xc296c8698f65387cc0da92e2cad660603bb914b8f650ebc124e2844aa4a9d9732805fadcc531282fdb9941204a844e99cf6a43219e06b56be51237eed2219522c1a5f0ab05b997b2509a698545c57002bec016d188865bc20c7fa2df6a65ec5b50ee62ed67ccc06c3634431d8122d0b6a5da023c5201836d0b6842918a4863af 0x45461b3f0e563510db1a8972e8e5a5d77f51d5229f20781000764a590116621202c0105097ca904b600c9d7ac584d494334319440d594804a3928193470209172a6c00a5ac8229b0e2aeba52d0185c139acf6a067d2a002802b19032e0eee0c1462576d52293ed82ad2f94ead66b409d5b9d4b380d5a486002c44727921e0435 0x45870cb32a50ca63f940cfc1d4d2d1598d440cfda5ad2eb48ad34a399c486faac43428d2a642841b2f86aa9ad6b30cad028d429522d51579d754226cc1ac2308b40e632ebef968ac065a09a4055eb998a8677103f646a233a2ab7ae87451856b75ad97a65e017275cb148c5454e3f140cf2585c2ca546cd81ce6103d4353b2b5 0xa297bbd40c10e35fc033684bb6947259d24b69446a40c0c4f6b032e456e5fcae4206f304ce2977e12792a997be88caa3eec3c0a4a7d5818060c40aa4938c20f47b7aa8454fe430802a126582a985b0ef68839e422f24c0683fab402151d762b40d641354257985312a4b3c08944a2845025e67957c4ff67fa8ade79049515bac 0x83aa00046a40e7b5818061d4920e3619143bdada59ed6c452d5647255cb540817ce31858f0aae56a43ac27f888b69689440ac0c56ba495c8bd1a38e898c533ec18123a0ab70f2a0e754b460af72a163cf6b0300d5b696ef53056894066d096dbfdc8b21966433c8d3f90b396a07f62aa9b80cd0e540cf88738a651ce6815c55f 0x4fab91111882d24a0636bf782982a31853ba2b0b1c08524b230327d503461e9fa04229138a8fe10a1dfd7cae58b61af580ef691d108a19a19143c1281383d0002b5cfab3e2efc5e9447e12895462003a1679670aa8468e7920baa01a1508839fd7835eb03d3339ed742718be12894011c007515fb13545765cb0756a717845c0 0x37dc281876ca94217de79155ff65d41803cc0e284ad900515be9c5d952845cb0d804313522bc631c522c347282cf85553321de44ec2b5f886003d7515059f8611a2d20731facb842877f658b7caaa289e2aa83bd86450f0422ab5efc250272f0504373eacf8a32ac46064de12895462003b8029550f115142628a22032682a6 0x417535e014247540256b3169ab4e2843f09c9f17aa6472d5063d16b87159aa8173112864545a6b097255cb567d5459e577f2b5c8f95848ea995ae12a8b2c8b1c27f9a8813a6ad26a0129f661139e42a83b1f36a8f9027200a12faf5f9abe0a853ba2b0102a0c68f9c61a9c436c046e935e115094bcaf301e3c85c95422b86555) (l 0x642ea1013304da415516060846cc572e5c454080c7a72f0ab102801db4e2e401051409544920a7c1da56108799c032654220fac1867b5bfd733287f0850efe19172c5a9945ce8b7d99df2a32ac8e8c3462f09d609407814866bc850cf68db908ae9cf8a04aaa3f3face8a3d00022db01a32aeb00604e214fa76cebd484391a7a 0xdd0a43ec53bc32b12242c0057c199452d92b64292c2f1c23fac8520d4945cbd6905a1082545c6b11405689fe44ace540bbb7c502e6b1140568d2b97a999bbf194a818a163924ba1528443dc8dfc302b043a13572f501139ad12bbfaac662bf9588699229c22c40f021a1010ac2299865420ba8e2a39581342000b8d7c0006206 0xd512432153b5761007f110709fe89c712501490a3d8c258d9dd0a43dd79a38e942ea85aab79767411dd0b1209662c4ed46a061b189e212875c068b606a01a711035d0bc0a928ae2790ff0a4220617c61a98b3ae0c44a5615aaee29087f9295bea411614f1f547c529fc23bce2448592c6cd53f04a36e8b9c7c20218baff2a3ea 0x526bd9d07ef178f80a8468bcc442c0e289089ad7e442d3aac48029e5b11620207e16c388ea9f90aaad6b62e8500db97b185a2e8506b034e10b00368c7f0679f906090d8cb277101ab10abc907a608249630b45d0a0d68e38043b780d381b44974168bbc63f8100036f168dfc541198bab2798aa2eb02de42abb887a6080086c1 0xdc1296da034cad135d14a847c7eb33a196875713e0a788b3a28cc87042963fab64005e00468e19100ed3e4944300fa562ac4195d60516121c443c07073ad8353ce40637d5e094d54db3e6584a62ee0059cd786500bb9e0ab5ef9405ef5ea40cc553d8aaa9c394d45b52595d987bca596985c054fc2d8711c9e036a42d17bade 0x1d4d44f5c2d5b206bc432b693c2e88aa16c3155f0b040033c0cc62bb4c04e95ea41d0b2488b86a14c0693b28e48023267c1540eea4247c122c3b3990180888990753cfc7d5097d5843bec63388201cad9e2ab289d9e1a8b58e60100fa56a834ab90ece22264194f3f48b0681dac9ea9686406029d9e12db41294f81458a0bb5 0xde29f8d2940342ba39698aa97aa16bfdcb31fe6accff3e10f07b44f008ec85fd4bcca80cd035a79b80bd24984202668d7c5c98acd2f105d421521beab10f0a3ca9b0b3dabae8395355508820dd6659a82cae994c22c1f5b6945af6688750a7e278ac22f1c6850f0eb3507830efb5610fe710ea262ea4a29742ab59e0100e792a 0x2c9542b1a9dc2b88e43acdbff22aa92c1059946cc538c63029a0b2ad6e0474f83b491819c0516a5161dadaa08d523d6fc13ca12f8088797565a4d60ade2c1b48bfc237c872987e446dfba853c3b18041581595da4446c3839a50a7be4fa4a8088797575a51517d8a2dc4fd508c3878b287b0f060f0ec0c6b5d55598150892cb2) (l 0x2c424329f16b64f8a432038418a466000af94a2d1eaa9f8ee8f861ca12b8c4736890e50aed301da21825e01811e5a28a4b6d01a65689ae3f443ad24ad92387a880c4c799de4a8c1c03b42388d6fd5bf94e344fc755adc0c47098c875bc96cb508e235bf56fe538d1320f8ea27fa67122e85d9d5e4bc5a91070a4090e21978363 0x9c7ada804127980f65f211a8b5ae68c2cd03a223a819f5229db5e021b94c2ccc0300115d01970f2a23a911f5229db54728e2a296e9342ba640a4aace2ff03131ea8be7ad70a847938a09509fe3f2e2c05ff3400802a313503da472c422aaaa14f57eb21d5b2002f470ff010054626a5174a281caf858200021cf033022418a45 0x1209e632b9f280cb588c2947056d8c806e546a2d76c91c3ce422a9a83980c1b940b7b6643b31953681203c7801fa015b8461eac806ac43a6613d28d1636a124c7f79a8b6a4b2bc42f9f2e14a4b0fc1bc8908d780ed7e199fdcbcea8c4e261a629003ba04b51c713969811dd354b7504a057300847c30909175850cd10c8633f2 0xae4ca8c4c1dbc4a07154c2edc4c934b5f0a34ce2324c6efa2d426057f1a8a8b19ffaca8c5e07f40a6ad3e65b80814f5b5fc141fba7406695e78a157308a39f0167d04e5a604f43291c0d7db5a980910c67e2132e4ab9f2cf4a2a5b89125033c7ae0ac65404b623027a49c441b509540b40333c1c63f49026d8373ce535073019 0x6c1a8ee2cf941c44a2819d1d51e7e636c0acd2c020cfc6779584998204c00028e90405dc3c8c89a8ade000360d477167ea0e2251475442dc89a819fba00ac036a2958c10687a31b240bde19c195231720ee518484a121281c53ca1a80da0d8cb277101ab128a79fe4ca457e7eb6a2c3021d3aa87d5029158338933040980019f 0x8681191973a0ad0588858c23a99922a38f890203180533c1142221f714529909d41c5fcc84de4448c35077551360e206d01a7454c9d5620435f87e0a4a2475c72e74a43ec63fe7ca6f22246d250f0a3508b53337e730aca358a9ba09e2e5878df805340fe8c5e6d611a12a184389e510ea8b46733f5c9952048c7c0dadd03ea8 0xb8eb465e28fe42c6bfa15048ea9582d98a99513025a81fb1754595091d51d548cad0c065438a90e8ce744464e2b0818d6e12f9e6e1980be8d648a02169f86043a3385604c0bab5f2995d8573f54a1101709fea113005dca92b5140d6aa73f5224e07112ab01745a08b3cff3f5035a4aae08a30c180b5a5f4150ce48a02018f24 0x5358ac1208b52640737c3598802b5028fa806250f1940a92cb500b07302ba5da806002ca46543a0c1237451807132c035b823f43c460a408714a1091d52995af942a409c4c516952481c3021d19c6585600d68d6ea9224e07112aa121284eaa86032a21d19c499fa0ac048ea804ad662d856b05091d52995af942a0c7c0001f) (l 0xc783a5402a683da418c1a33318afe3113ecef3163e469fbc022b5351cb1a9656ec25a5c736c8c5607b401f000f5635ba4c8126819d74c0c697ca097806190854035a0856bb32c79474503666b52baa41e88a4f2db514f756a982ae8af38c1cc4b5a5031a5ea80608f45959c854a4f3ce01af4c4b5e5011f92d674c742a01a3e0 0x4315f8aa091d5c0f697efd02ad5e3fa7196d3dcaf74b557a60f8104353802ba05b4c252b0022dc5259e709a047c03b086a50090602288327999ab9752547a2ab269d27a5e706a2d5e12332466c8a720c9e184b572804b0793078f20cef00b22ff10ea34e93d264d83f383503c716b6b2b7617cca8cdc837f80101c4173681203 0xf9522bb58e8b74134b99f40a51b8f080c9152415e3d804544eaf901cc4c17fe41860bcc166a6a2d6032d8fa81b30f0d1166843b7c3a2225654b1dd6f55cceda120a297512f601154d42757c81d0b78af40a589400d589e0123452f562984b151835e195ad44a06dda1ad44a54adb4d500162b0484be56262454ada49603464c0 0x4acf9440c11ab0000ecba82be0dde4828d44686c2bf3854ae3eba2a86ab5b4a06cc3b2c1eb482db9532d7cd09b9038293e0023af54315ea42f1c00475e9a9280e08bfd28233f178f572943ee8a60d5cf7ab02de165476075f4b4c8972b5d15496624a05b49e43c4a0c1a26033225d11519d8751b125fd1549576b8fd0e8862f5 0x5203cda8451b76a57879b3b5848f0343e169aaa7e3badeab51a89846968fd0e89fac52da60b8a382468e287d45d922a482b648e022a9a81921ccf8047c251a8ec26c83c2221e8e0482da6b422879740fe0d39f5a8d40ef1716bc326582639312c6940613462b44cbf77e00d0c25e596f151a0fc3d84a57e7eba1ad2c535387fa 0x7411f4c2dc6b991086ca312ab081a2353019b267cb046211a7b961c754adc4b8900b0c8a4cac222948ee231b48a523b0886b219f814221eec13f6280628206060899a2244bd3235c403ec7b5141484575d1aa80c546a246eb32f941468181c117c1e069ad00275665f2811e532be659c754d0fa897b38085f2435a9d42040150 0xb791b592457bbf3e522764914aaf46ce49143af226e04f6631ac40e371557e9aead6500fe898133123eae3dc8b38a6a95e2b158bfc42acbfcca097552ed25da5015d17551b1834d91af946f0eb40c5207a858ae33d64b2a0280a616a8c4b9708bc126994a71fb6a1bae8732ed218d51ad8703542c130854b068cd2eb9417ea35 0x514c12e85aa36f830dcf948a3859f4706d854a618ab994363a4d5ac2071b8ba9e0e04cc48fd9eb3c237f375942b4ca9a4b482d755b2a0c741a6838d227e333c381b3f51c043bd29c87732ba4809112857349a8f0f22868dd554a23a34975851cab6541a6838d227e333e64237b05fb8ab1b143818700093237768891b987db91) (l 0x1e1b56da5383e10dadf4b722ec4bcb33c03410110830d40e9e4d969ebb32cad481520eea4d75f547163b0063c33a9158874a05239097fa25ac9402362d383e17d2dc8ad52225ea16d11a436bf32a22e29e4ea51865c67ca14355b2b50366d4556a52c15ccbd5a819b35dc116804128e1c41288eab25a416dcd61472b5d52a3e6 0x6948180623510c1b690492290b9412f1c904b9703bfe855cc3950bd462e37824d3b10f1622961177b52ed6a58acad6e82094a65d856945d816a1524b78b2b14a14d5942e274d6b5609b420ddb4031e08b681865b28b03955aab08731954c4022bcb194582b662ad545c51a946e5008d7fee28a64988631308a752172870a0947 0x3cf80be905f6bea2ac6b540fba508bea35818421464c6066c1a8c69a025aa9833b047f7951b7eb65f2d4728ef8341ad6a35818421464c6066c1a8d5b2f4ca8e5c6311c98130494cc5da541b6ad7f6a2ed29030a1ac2a513329885f501cca5499f06805ab99413ec8aa092ec4aca22453317ae652b8115240d2b65de57a65477f 0xf871aa8704d991a809e99aa09ed4a01804305dc9c413da5403476e228e64fc8a7b40522762abe53226eba14c6079f558a621d35b711d9aac500d381a9952850bf146d77c167ae58ca2245331413a8d68f4a30840bbf23af01fb00d381a995285064fab5ca570223ab680a8e9c8e8c2cfa39f0668e6c81b81bb07be123ab5e514 0xdba412b33d98a0154eda5bd145c7811f509d1aa3bb443fdc2d68a0632f5037a682827b6a80611e8864a21ea866a8918940afb6241d4cc1809b0c94a3c9bb141a02ed44d550a5e791c22860d5646d85509592de4bd0a81800827b5a8061da824f3c104d43152266c4912f4c8d7100fb24d6b252d548a517d448d837d508d175d0 0x50a6ee0bb4d3500c23e9a599f229146a615f9c278692806a6a00827c21fa9449e4404a00b3b2210f975a6968962c6a8a16864a0830166caa130d35811162029e02468a5c1f6a8fb043a00ec0eb5832cd7c8574830d04e85c4f173674fb98d1123bf1157155e4628661e4c1230611c12b7a5a258a8a7291153250418024c0b146 0x6137c68427a4a2957545c2b0092c7e1102f15a583500dbbce17ca5e79aaa20a21d158067a4bad10b9260849949a455ef1a0ce202b5350e9e121d559c2e5080dba962a4017d514b06a01b779c2f94bcfc10932200070623c3327ad28e4f29a84073481de0960ecf5b0d6a32cab9e09ee0ad16456c520a31482ddea031f0880a89 0x15f067c0004a38a834ba1552c354fc1394032c9179a28f0d6546b183398b25115118b3501ced34a3b0d102931d1586b519852299119ca556c91c0732695bad70af99aea395c5632ac68280b3a5a713ca07fbb4a05f69322013cf381d3c351d859a2ecc88a520fea71548d907b308555004a5f28dca38a9f02c169c7b084ff001) (l 0x25810ed93d51a6290606bc4f0196a5060efa11634ce87d54da879740fe0d13943c21a8186d82d8e4c4b0aeb95ae94738028e71c0a75571d1e984dff1162ad460105fa6aaaafe0b01221a4c1322b6dc940320884aa158fc71c57d2ff5bb1051b5276532a3cf27823948af842096d1e5885591e3b62cd4500c3201f8f6029549a1 0x48e022a1cc1868e41defe63a2b156a30082fd3554735b683c0455342225628c720ef474562ad460105fa6aaa1df5ca97ff6d07358994f823e3131e0ef6b95a6d6ea50f2e81fc4ff107eba5a701e8c459c97a8ade4b021db27aa34c520c0d789e040d4a0832c55a8c020bf4d5547be27bd5cf47b60f461c14f853847ae4bd456f 0x2423e745aac22c68e783440c6bf3e0110cc6225052b05812b8255408ca99023e9f522d67eb640a56e08f0ed5a261815c206ed6a1900d5720f28486c13808b53f40cc005239610922c609cdd411e82c0ed402511541d52cfcc03e6455fb1504b051026ea0b142010014934dac88a424c9b1c0f3676b091e069752d36a472bf5b6 0xb214fc4f15845e3d6c319782d268fc7c7e61b2a3fef50506d0763164aed221e670153ac20e54a9f0b08c9907d6002e011f99fa124a4d670a10f43b5021fb3582b68ad6eb9ef4a0b3f34c88ca6151dfe21dcd1606a9821ec58acfc522dda48fbcfd062615c86e00c3596b3017dea8d7802b613e38e26dd0f058d1f586a4ec3654 0x2d42a195502954c0ee6da8062c116b3205337047d268755800536d44239844136827d029ae114b2422f0482c085a02a890a71e1d700365a3a029347e0d9500e25d9aa7e3f399ae64a4621c9593b396c21f8fc9f00580db4c212b9b2a3e6c32fdd620af3251cd25072b74c3c52f3c04db4446550844e196d4bdaa0e7c37052a56 0xc38955a707c0963264193cac9652fbc6600e741de849d37910fc75c48e0151af071a098ccdd14de5ded56bf0890441501d512042b85f2f112d5821ab488bab60d286a36447ee0687c0f80e49acf64d02396c894b6920e3ac7a5219567d44297dbaf02b522fc6a6e2827bcaefca33062790195d224a88a860fa05706db693f000 0xf647fac47578ebe2b24bcbc774f13ee14b30cd8492d203a438796d0a2eb850d7a5a28041f6df422c699d56c8e184ab6c1a9daae46335bd57e25009f01c9772ad67b263e2f60a35f8240b6979f89f88e607322a6ecd777e04182475fb4f06a1e8c459c9c28ade10ef546aaa54248061fbe4e14c3f0f0647fedfd5acf47f627bc3 0x6b9bae6650fd8680d1957569a958022621101a818cc2bc81eaccb06a07a716a88440747a071049f610b14d574623a479bd66a904c0d0f83b89207a3a57ba972a60ad66bcfa1a7eda6aaad575aa972a5160da1ff7aa0d7f2296df543c59205b7408bb2554b95df97920f42c5415995b56bc0b684bfdea815a9abac32619815d2b))
(n (l 0xb4905c0ff573ae56b45ec5773558c0c1aa8131986faef8a11b49204aad7ea99aa8df5031d8af72b81ae08a11b409504bf3e5055a010cb4442548ba602262b24089884406a06330af207ab32c1a80d03d38ac3b88b5442203a3d038824fc11613bd50cd9302bb4d6d25034620fac32761333acd47a36ae7c14ae42cc85eb041d6 0x35f818b241b474a8f4352bad3e6f6b0239f434f973b398492e2522b2cfb95037625fc0a41ebc35f846d7c859e0429eae73085dba38e9575901e5d28342387ea915967dca81bb12fe0520f5e1afc236dd421101c0c568731105c65988ae042be40efad143303046ae9d74b4122d753f5487383c9896066cc0de4480086307ed9d 0x97ce011f55e271d591440c06ea7199869449e0e630c2813c1d211949534a41f290a61a603910d68ab100c15523509aae9198e14cea41224a8474550ad422218a4a1910c515088a0a11088242368042445aac2108090044c5aa80d5a166f96dfe066c0a8f51d20f4e03160f56811792e254f9bdaf3e869faeb037625fc0a41ebc 0x115d22ce392ed542557912aa1897d219921792159717e59602b4f86fb24506f423c72a76ecd50885db389e8ed17a1471efa5489eaf952e05c47d8e0317fb6eee96810f7e2e72ff644aa8625f4eb21c6165571744b484e38aeaf7caee51d730f24a4e262971e9490815b57e614205347d5ef94c6350ebc635261c0157cd05b3a0 0xcf57308c6a56bb7080a2fe4124f2eb81945b577e8914c83ca31aaa44672fbdc0040aae7e062f7486e38c21f65a96eaa1833c330305956d7c2259be57428e3ee51d722a64ca44cd75adf8a58085fb5095aae520a1cc3d8b2ac1be708bdf1f761499c22540cfa914edaf010dc1654e25f7f14b015abc4310f864020908f42065c1 0x921f916f487618964aa177ff02e2391572a0aa12abdca41439f880c5fe6f2025d7e70a025ef90493cbae065146be2c26522b3bc0c1654f5f3c90f021ae80ac7e296cb3550c03e1ddc2ca954e434ca82a84e1f4c124532a4ba92a028b7cec80a27e3e2c046df06152317bd66712f5c17548aa6e99824b0141dd5ac835922b1601 0x4edb0a6f488e2a9d9d451263c3a3902363a28951554851e035c2d2b55f599e4bd718c4884a35fa98b5c96204bc71c9205acf089a4020122540cfa914edaf010dc1654e249e5d7032882432211b5c574065c5da912a447d48a76d5a0a59a8a5ba4d0ae990292ab38bfcf65165420503131f2ca0476fa5c0a46028478a48a79221 0x9730a7a84ac2b84222cf84ea60ad10972210880fe1aec1adcd109d5b26b38a40240f8f5e6a3a44f504e209613f344b91080569740fd22595756c8043a3952291ee60c8246cffd5422011c9e78211471c6df50fb0a1100931fc9008a070854950945bc7d5848dbe21361317b879f28532a9ba9fb5c80) z z z z z z z)
z
z
z
z
z
z)
open T8 in private def allData : T8 := n ad0 ad1 z z z z z z
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c0_ok : checkRange allData 45 0 (BR.at allData 0 0) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c1_ok : checkRange allData 21 45 (BR.at allData 13 462) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c2_ok : checkRange allData 64 66 (BR.at allData 27 467) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c3_ok : checkRange allData 64 130 (BR.at allData 29 179) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c4_ok : checkRange allData 64 194 (BR.at allData 30 110) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c5_ok : checkRange allData 64 258 (BR.at allData 31 107) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c6_ok : checkRange allData 64 322 (BR.at allData 32 78) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c7_ok : checkRange allData 64 386 (BR.at allData 33 50) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c8_ok : checkRange allData 59 450 (BR.at allData 34 41) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c9_ok : checkRange allData 20 509 (BR.at allData 46 832) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c10_ok : checkRange allData 14 529 (BR.at allData 61 25) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c11_ok : checkRange allData 14 543 (BR.at allData 75 116) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c12_ok : checkRange allData 9 557 (BR.at allData 87 896) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c13_ok : checkRange allData 13 566 (BR.at allData 102 263) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c14_ok : checkRange allData 18 579 (BR.at allData 115 121) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c15_ok : checkRange allData 23 597 (BR.at allData 129 744) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c16_ok : checkRange allData 12 620 (BR.at allData 141 859) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c17_ok : checkRange allData 30 632 (BR.at allData 156 704) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c18_ok : checkRange allData 15 662 (BR.at allData 167 1020) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c19_ok : checkRange allData 12 677 (BR.at allData 181 936) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c20_ok : checkRange allData 7 689 (BR.at allData 195 166) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c21_ok : checkRange allData 22 696 (BR.at allData 203 301) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c22_ok : checkRange allData 9 718 (BR.at allData 214 17) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c23_ok : checkRange allData 33 727 (BR.at allData 224 632) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c24_ok : checkRange allData 8 760 (BR.at allData 237 384) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c25_ok : checkRange allData 19 768 (BR.at allData 246 153) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c26_ok : checkRange allData 9 787 (BR.at allData 259 901) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c27_ok : checkRange allData 11 796 (BR.at allData 268 434) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c28_ok : checkRange allData 13 807 (BR.at allData 280 272) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c29_ok : checkRange allData 13 820 (BR.at allData 294 746) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c30_ok : checkRange allData 7 833 (BR.at allData 308 814) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c31_ok : checkRange allData 7 840 (BR.at allData 318 764) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c32_ok : checkRange allData 12 847 (BR.at allData 328 520) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c33_ok : checkRange allData 22 859 (BR.at allData 341 845) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c34_ok : checkRange allData 17 881 (BR.at allData 356 582) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c35_ok : checkRange allData 11 898 (BR.at allData 369 588) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c36_ok : checkRange allData 13 909 (BR.at allData 383 928) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c37_ok : checkRange allData 15 922 (BR.at allData 398 86) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c38_ok : checkRange allData 27 937 (BR.at allData 409 676) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c39_ok : checkRange allData 64 964 (BR.at allData 423 91) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c40_ok : checkRange allData 52 1028 (BR.at allData 434 891) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c41_ok : checkRange allData 11 1080 (BR.at allData 446 636) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c42_ok : checkRange allData 19 1091 (BR.at allData 460 940) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c43_ok : checkRange allData 24 1110 (BR.at allData 475 526) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c44_ok : checkRange allData 12 1134 (BR.at allData 490 278) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c45_ok : checkRange allData 14 1146 (BR.at allData 505 387) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c46_ok : checkRange allData 15 1160 (BR.at allData 514 983) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c47_ok : checkRange allData 19 1175 (BR.at allData 529 777) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c48_ok : checkRange allData 10 1194 (BR.at allData 542 564) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c49_ok : checkRange allData 21 1204 (BR.at allData 552 477) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c50_ok : checkRange allData 35 1225 (BR.at allData 565 944) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c51_ok : checkRange allData 9 1260 (BR.at allData 579 50) = true := by decide +kernel

private theorem core_false {g : Table} (hp : Packet g) (hm : NoMono5 g)
    (hm6 : NoMono6 g) (hj44 : NoJoined44 g) (hj53 : NoJoined53 g)
    (ha : Anchors g) : False := by
  have step := fun k ci wi bit h ok => checkRange_sound hp hm hm6 hj44 hj53 ha allData k ci (BR.at allData wi bit) h ok
  have h : ∀ j < 0, Holds (val g) (unpackClause (multiLits.get 9 j)) := fun _ hj => by omega
  have h := step 45 0 0 0 h c0_ok
  have h := step 21 45 13 462 h c1_ok
  have h := step 64 66 27 467 h c2_ok
  have h := step 64 130 29 179 h c3_ok
  have h := step 64 194 30 110 h c4_ok
  have h := step 64 258 31 107 h c5_ok
  have h := step 64 322 32 78 h c6_ok
  have h := step 64 386 33 50 h c7_ok
  have h := step 59 450 34 41 h c8_ok
  have h := step 20 509 46 832 h c9_ok
  have h := step 14 529 61 25 h c10_ok
  have h := step 14 543 75 116 h c11_ok
  have h := step 9 557 87 896 h c12_ok
  have h := step 13 566 102 263 h c13_ok
  have h := step 18 579 115 121 h c14_ok
  have h := step 23 597 129 744 h c15_ok
  have h := step 12 620 141 859 h c16_ok
  have h := step 30 632 156 704 h c17_ok
  have h := step 15 662 167 1020 h c18_ok
  have h := step 12 677 181 936 h c19_ok
  have h := step 7 689 195 166 h c20_ok
  have h := step 22 696 203 301 h c21_ok
  have h := step 9 718 214 17 h c22_ok
  have h := step 33 727 224 632 h c23_ok
  have h := step 8 760 237 384 h c24_ok
  have h := step 19 768 246 153 h c25_ok
  have h := step 9 787 259 901 h c26_ok
  have h := step 11 796 268 434 h c27_ok
  have h := step 13 807 280 272 h c28_ok
  have h := step 13 820 294 746 h c29_ok
  have h := step 7 833 308 814 h c30_ok
  have h := step 7 840 318 764 h c31_ok
  have h := step 12 847 328 520 h c32_ok
  have h := step 22 859 341 845 h c33_ok
  have h := step 17 881 356 582 h c34_ok
  have h := step 11 898 369 588 h c35_ok
  have h := step 13 909 383 928 h c36_ok
  have h := step 15 922 398 86 h c37_ok
  have h := step 27 937 409 676 h c38_ok
  have h := step 64 964 423 91 h c39_ok
  have h := step 52 1028 434 891 h c40_ok
  have h := step 11 1080 446 636 h c41_ok
  have h := step 19 1091 460 940 h c42_ok
  have h := step 24 1110 475 526 h c43_ok
  have h := step 12 1134 490 278 h c44_ok
  have h := step 14 1146 505 387 h c45_ok
  have h := step 15 1160 514 983 h c46_ok
  have h := step 19 1175 529 777 h c47_ok
  have h := step 10 1194 542 564 h c48_ok
  have h := step 21 1204 552 477 h c49_ok
  have h := step 35 1225 565 944 h c50_ok
  have h := step 9 1260 579 50 h c51_ok
  have hlast := h 1268 (by omega)
  have hzero : multiLits.get 9 1268 = 0 := by decide +kernel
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

end OMA.E107H3H2R2H3R1H2

open OMA.E107H3H2R2H3R1H2 in
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R2_H3_R1.H2 := by
  classical
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R2_H3_R1.H2]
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
  have hanc : Anchors g := ⟨hanc.1, hanc.2.1, hanc.2.2.1, hanc.2.2.2.1, hanc.2.2.2.2, hsp1.1, hsp1.2, hsp2.1, hsp2.2.1, hsp2.2.2⟩
  exact core_false hp hm5 hm6 hj44 hj53 hanc

