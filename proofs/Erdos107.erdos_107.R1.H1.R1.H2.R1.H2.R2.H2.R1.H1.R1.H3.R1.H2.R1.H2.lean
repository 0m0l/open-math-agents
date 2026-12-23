import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H1_R1_H3_R1_H2_R1
import Mathlib.Data.Finset.Card
import Mathlib.Order.Fin.Basic

/-!
Bitset-based SubRup and mono5 proof certificate for Erdős Problem 107
step h1h3_r1h2_r1h2.
-/

namespace OMA.E107H1R1H3R1H2R1H2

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
  g 6 7 8 = false ∧ g 7 8 9 = false ∧ g 5 6 7 = true ∧ g 8 9 10 = true ∧ g 3 4 5 = false ∧ g 10 11 12 = true ∧ g 9 10 11 = false ∧ g 7 8 10 = true ∧ g 4 5 6 = false ∧ g 2 3 4 = true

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
(n (l 0x9be6f7a6fe9cd008e77a8f9cde1a6f7be19624856da5e18ebcada3e6b7a6d98bc8a4d1618f9bde571ade98e9bcd818c4940123694eda1290613249ba62f53b694a9b662b28e9acd63a76f18e9cada3a6f35273645a3e6f798e9dac63a6eb517264556da5e98d9bac 0xa7aeb355d697a9ba6f34239def026f3798f9dce63ef3780239bc9ba62b51736240048dba9fdbce5b671ea06312445c8d153b794a26f37bc0129ef1a6f3798f9ecd4ed9d298f9ebc0da77bd8ebdac8ee51e1071324026f7bd8e9cbd825848d8f9cde8ee51e93a6847 0x571ade15c6b8a575a5f16c9b7a04e6f7a6d97bc4188c515d69ab1a737be5c678b86588d55d6c7a00495a58fbecd0048e7e196245824c4922b9368979a6f4239bdea7faf3617624505a6f7a3b957a5726de8369bde01a6f793b784a9ba5ef507231463ef7396c9b8a 0x9b65ead8fdebc9719e6d5c69785b66de92b394a08e6f342369de004a778139bcd67f7af1071245004a6f14b597a575a6b2076125575adea3b95784f1ad2839bdefa7eeb78069bcd0048dbd5d9b7a864c9626d97ac9bb66f25d678b63f7ab107361257671e94b695a 0x5ba72362b9578048e6f0139def4f1a52819bdef63ef2b4369bcd41c8d14039bde0e6f37806bdef9be637801269b0048fbe093126979a2f40123890daf7be1962478ee59e92b364a06737bc2369bc4a0d91c0239ef41cd048169bcd975a2b15c697aa7ef3793b594a 0x4ef7bc13cdef19ef7be6ec9bd575a5e0369cde8f1966c01269e08da7be3e96bd575ae295d79ac864c958019bcd008da7d3d784c01af37806cdef9bae735afbdce4f26d29293648460991d173625975a6f2193246004e6f26f9cde0e737bc19bcde04a77bd3d9b4a 0x41c4d16176235464d4a01369bc86588e01239cf8ed91ea5d67ab9759eb20761230048e795c698a9be62f012369f5f62eb0169def08ef37a096125a3e6f38039bcd45cd91401236b08ef7bd3c9b579be62f801cdef08f37bd6e9b8d9bfa6f5173524006737a3d968b 0x8da755d6c8a9bee7796e9d8c004a6f4129bcd86e49a21b9236048da6e5e68ad0049bbc019bde00491a62b957a004e7bc2369df8a4d15c0369de008da6e0b912605af37816cdef02737bd05132446099141239ef005a7793b584a0049a7401236d008f7bd3a6857) (l 0x9759e6c01369b0a6f7bc12369c02f37bc01239d05af7bd3b685a9bf2779afbecd8f9a6f51925489799eb40129ce4ad15ea196258864c95e6fe9bc5726e2a3d98ac4f1ad680129be86e59e801236c008e6f80169bc46499212b684a4a0d9166e98bc04916265d68bc 0x5b6722e09612741cd890239cde0049b3c12358904e73bc01256e4acdd28345789824c5180239bd00495ad3c7b4a8f5962c6bcdef00ef7be6f97bc004a6fc01bdef09a77bc0369bc8658d6001269f9ba5eb40129cf575ade26e97bc4ace5ea5d678c0da6f3867bcde 0x97daf7a6fd9ce8ae4de02369bd9b6e2b16d9b8c82e448d7e8bad00677bc69bcef0048e6e09123657a26f63c967b9799e34012cef979a6f11936285b6f1e80139cf004da781369ef576f1ea3c968b0048e723d64ac04da77a6febcd575adf0012def4a0d95c0129df 0x495b4069def005a6f436bcde67af2b66eb8ad67af6b067cdefabef3793d6b5a5fa2f341bcdef579e6f55d9c8a4ee25281236ef09a6f7a1924585faf2b55e9c8d0d26f796d9c8a00a6f361924568f5a6f15d89ac4a4d91c236bcd008da781239de4b5e1313c794a 0x49afc29bcde5762df18f9eac63a6eb002cdef004b37a1b93685ba76f21c92364b26d5d3d684a048e6f41369bd004da740126bc52da1694d9b5a004f37801256f4ace5e0139cde8fa5ef4012589579a6f53d6b4a8b64da012369e8e591e2396458004e7780123be 0x49a702368bd08da6f96d9b7c8f65aad7eabcd8f652ae1b92384eda52012369da7f2f78239bef4f5ed291925478f1962c169bce4ace12801369f571a62d5e6c8d824d1592b584a8a58d623b945a41cd85229345600e77bd4c6b5a575ae318fcdae4f16d295d8bac 0x63e6f380123bc4ace51519234841c5914023cef4ad6528016cde0da2f78136bde08da73e2c968b4148c50039cef8b255e1293645004e77d5d89bc08daf780126de8fa5af0016def4ade5294c5b7a00ef3780123df0048efd5d9b8a97db3793c6b589bf6f380126df 0x571a5ed3d9c4a824c9190745124ad9d2a3e968d8f655e15d78ac09a6f340136de4588d163d659b8f996360b61230da6fbc0239df5326dea5e6bcd8ad96263d95ac4f26d680126be08e6f7c236def08da6fd7fabde004e6f4139bcf006f37a6f97de05a6fbc012bef) (l 0x97da77a3d98bc575a62c29cdef0db37be3b65894f5e52a1b236967efb342bcdef4f26d1d5c9b7800af7bd2c684a4a9a11e3d968c4f5b1693c684a8ba5a34012bcd048e6fe3f69de08e6f3d294658048e6fa3cb68a81d84923c947b52da5615d6c784a4d5213b675a 0x8fa5a2e6f98bd4b5a12a2d968b048e77d3b6958575a5ed9fbdce9bf2f7803cdef4184c961932480d1e2f1192347004f3bc0123cf048db3e3e68bd8f996f40136ef048daf26f98ce08e73bc139bce8a4d5e23d96bc08e6f395d69bc4ad25621b6237004f7bd2b6958 0x5366de929354704da73d2b694a00da7bd18234500673be0931288f251e16d9b8a5b6f2291b35288e591595b687a8e595e14b795a08d9e241245698ee51580169be8fada740239cd52da5e95d7bac1a2f7bc029def049b7be2b63794f1ed6a3db58a4a8e11413bcde 0x575a6312c6b589bef37a2b63894208c503bcdef08da7380126bd8f711e00139be8f655f18f9dbc82e44e23e98ad4a9a1166f9bce8bada362d9578048e7353c784a04da6fc26cdef09af7bd07241500a6f78023bde63e7ab62c639b4f5652a2c659b8b0d26c129bde 0x579e2f50716244f5a5292d9b4a424491e3e69cd4ed65223c678b82584d52b784a00e73780239cf87249a11b6724004e6fe3c948b4acd5295d79bc0d15a761b624586d89293d6c58460d8955e6d8c8f2da6a3ed6bc008ef360b92384ada5695e69ad63f3ab52a5847 0x8f6562d9fdeac4f1e56a0b61274f5ed6802bcde048ef793c8a47536257026bcde4f66d313d684757a6e363db68a004ef341369be04e6fbd3c6b478ae4da93d684c8f655ed2a38574b26d292d9b5705a2f363db69c08da73402369c00db7be3ec9bd01a737a196237 0x4daf11b26478b24da22c957b8b24dae3c945b9ba5f363e95bd4f56d2812356904daf34036bcd01a6f3a6db7ac52de16a3b94580d15a7a5f6ade8f5926c369bcf0e6f3be0b91368fe6f780369bd0048ef66f9ade00495b15e9d8a05a6f7d5e9d7a4f22d2a3d678b 0xda2f366db9ac4204c92091248576adf0368acd4a8e11c139bdf535e170012bde5faf6b23d95ab4f6716a2e968b8b2cda22d968c4f5ad60168def579b5e99fbcde57a36b23fe9cd52e25692b685a01a737e3c649b8ae51ea09612841cd4494b59788ba5af56e9c7d) (l 0x49a2518234757631e9182547576f2286789cf4b56d28349bce0d62f3616324504da77d3b67458f596300236de4b165280169bf8b0d1a60b314682cc4995d6bac86cc91a5f69be86d88d55e6b8d4f161293d584c0049b393c6b57004da7068bcde4f629313c695a 0x83048e63dc578579b6281369cd04db7bc039bcf82484d907261481d85162c637982584e23c978b0d9ef792d6b5a0d66f78136cde8fb1a765e69cd82584de0963585762dea3c958b87249ae6e98cd4f1652d5e69bc08e737d2b497a00492253b574a08da2f15d9b78 0x575e6ad5d698a8f5a2b0359bcd8f651e23d68bc82e44de2d937b5ba76280126cd5ba75f119263782d84dd7e8dac4b5ad5c2368cd8f6d6301236bd53225698fbdac8b0ce6e3db48a63e6f363d97ac8ae51697fdeac0daf3be3c957a4a9a15d7fbdce8b655ee3e9bcd 0x82491580369df005a77e0612358a595e0269bce9bb5ef21934560d15b7a0b61358f99674016bde8f592ae3dc69b4ace5615d9b8c4b515f15fdeac00daf794d597c004efbe0b936882cc4916ebd8a0d277bc0369bf0d1e2f55f6c8a9799e2e6fd9bc4f1652a6fb9cd 0x4f1a56e1c93784b5ed294c697b864c91e2c63594f5e1292b594857671e10924178b0d66c1259ce005b3bd2b3948004ef7a3c9578049a7be5f679e4204916091458005a7be3e98cd5fa32b63c945846c9520349cef4ad25e12b36784ad15e12835474188d165e6789 0x8b70e6c0136bd09a6b363db67a04da37a3cb48a5766df11a38258f719e94c9b5a4f15d2a2e96ad4f1a11c012bdf4f59d322db3694f66d6a2ec36946c995e2d96bc004a7353c9b68066f3bc1368bd9ba62b14c695a8f59ead2d6b5846c99600123ce4648d61192357 0x575aa30023bef8b4d26c0239bf97da6f25f68de979ab355e9cad9bee73a5f69bd57a2eb66e9acd4e9611d5e7bad57a2df55e8bcd9765eb13d6b578b64e2e1d23698f651ed3d6b7a005af7e3cb4784f5e1693d7c5a8b58e6e3db4784208d163cb58a8f6d5e13c6857 0x8f2515a6c978b46ce4a15fbcad4acd9222e95bd048da265e679d0048d5a3d67bc059ef341236de19e2f341367890d16276091456870c8da3f6bde8f59e6e0c9236049a7792a39478fb66f002358900da6f92d584c5766a312d3c584b0ede12c3b580da6f7e6fbade) (l 0x46ce094169cde059ef3a1c937b46ce4951a672446cdc94367bce41c50941249bc0d1e6f109132753165e8359bce864d1623e69bc04d673d18352705a73bd3b59788fd96703456ef979a2f23c957b004ef3a2b94584ace1163e98bd08da3392c385b4eda11d5e8c7d 0x4f5a9322db3684f19d2a2e967d8b70da21b92584f66d712c685a04daf3d7f9bde8f659ed7f8cde8fe5a2c036bcf8b659ee3db68c4b0e52a296458048f7bc0139cd531e16a6ed8bc1a337bd5d78ab0d26f3c368cde535ad6a2c346b0d1e33a192457424515e2c658b 0x57af5e95c8b7a9be5efa2b935857af6b0169acd4f5a53109235783244993b785a4eda5693d8b5a8f65ef27e9acd4f26e293d795aaffb378358acd26b37bc123bcd0da2f3c136bce9bb62b0236bef8b2cda63cb47a870ce6c136bef8fe63791a26458b64dad1a2647 0x4d15a54d69ac86d89261b6259005af3c016bcd8f9af352d39ab4b1ed281358bd049a6fa3b657a8ffaf3519462846499612c794a5fe2f780123ab00da7362d359b04915ed8fbead9bf1e6c069bcf009a77a6eb7ad8b58d653c9b7a8ad8d655e9d8c4f22d1e6f9bcd 0x8fe5b392c398b5baf2356dbc7800e6f3a3b958a8b24d6e09245804915b812356e04915bd5b677a9bf9e74367acd08de276296378099ef366e978d575e2f0367bcd00d9e243469de0d9e3343478cd8e5915e3e679d019e7794b675a52d61ea6d978c4acd914023569 0x4b5e529094517005a73d3b597a8708e6c2359ce464d09d4e9c8d0966f3a5e67bd46d60925e678c82585615ebcad8ed91e12d6b4a82448e0134789979a3365f69cd97d9e70029cde4ad65e21924788ba5af15e9c8a4f56d20014569576f1e12b567a460d09d083412 0x48e7393d6b5c9fe737a6f97bd4f26d222b94574f5b1ee1c93684b2695e1c967b87709a013789c824c49d2d3b584f2695d4d695a8b8daf62e34694b1a56e0932688acd1622b345a8b24dee3f679e4f1a5620912479bfa3361c327b4ad1969092457424495d4d785a 0x8f6d6b035adef82485182368be8f2d5e13d685c824852118364508da3783678be536256869acde04da7398fbeac0d9eaf56d9c7b04da2fa3cb57a0d5eb363d968a4a8e5162d96ab5ba75e97e8dbc8bb5a322db68a832cda61cb3688b71a2e3d957a9ba6af4123579) (l 0x1a6f7d5e6dbc049af360b61254b1ad692d6c5883259e15e697d8648d602359bd57a35f0369ade19eaf7a1b93788b70de20c23698bb66f0268bcd0d5e334269cde4f625315d9bac009af793c675a048e26c12379b8ad91616ebd9c4f5a5693c785a82c84d96e9dac 0x8fada714d685c86e49e013459b8f2d66a3cb46900491ae2b34698b4de2d4c697a82e48d92d3b5a82c48e63fdbce00da6ae1d329b4b1e12a0cb2390d1e6f4169bcf9bf26f82359bc8718d652c695a9759ef21b63599bfa2b16fdebc5befb355ebd8a57a71e98fbcae 0x8f59e306789de19e6f34124579535e2b23e659b9799e6e5f678b8fda6f14d597a04d66f63e678d8f9962d0736158f19e6c1245ab4eda5e23ec69b830c4992c457a52da5e039bcdf0d26f352c8b4a86e49141268bd8ff9a752b395a53561f12a36470d9e6f95e698d 0x5be7b34348bde0d15a7c3468bc579a2f53d8b4a8b24e2c029cef5b671e16fbead00915a56f9e8a4ad162801356900d15a43459cf0d5a73e1c925b00a6f3a5d97ab56da2295d68bc008dbbc2379de0d9e77c369acd0d1e2763b645a8f59e263d96788f591642378cd 0x464d9220621458bb1a740269bc464991e1c629b9bb1e350913478bb16761c329b0d16738369cef004e73a3c648b8ad91ea5f69ce049a6f209627852d66294d5b7a9799e721962784244de01368ab53a26f40169ce00da73c1357894ada1140135890d162f12b3658 0x4b4ede23dc69a0d15eac34bdef049a2ae3eb68d0d1a339192457008f37d2c497b0d27378012479870926c0679ef4f1e56106231508de2792c395b41c99140679cf8b18dee3e67bc57e3b355e8cbd4ede1155f89cd4b5ed691b682552da55d0913244b66d6a6ec79d 0x82c84a51c9b688184494168bde8fe5a317f8bce832c4a62cb68aa7eeb3a2cb5788b659e13d9b4587719e13d9c57872c8e4123bdf049a3362d369c86cd9e13d695b049226c136bdf04da26e0b1369872cda412469d04da27c23789f19e2f3e0963784a9e1163dc68a 0x8f65630358abd048daf98f9cad535a5714d795c9bae6b401279b22b37bc68acde09a6f7d3d6c788770da01368bc0da2af8368abd86e49aa3d947a4f66d5c168abd0d163363cb67a468d9154d7a5c05a2b350a36124a8dd162d957c8b6d5e22b967a872da2a0b1129) (l 0x57629f02359ab53569f15e6bad4eda15e2e678d8b71a6e1c237983084d93b795a8b6562d3d685a04af378678bce8b18e2e2e679d67efab0026bef8b2cde60cb1264f6256a1b62399bb5e702679bd4f22d691b2637005a73401379b5b66eb01236bf4f5a15d3d8a57 0x8b4d62e3ed69b82cc9194c795a82488d94c6b8a049a6f4348acd4695c921c62355bf7a298fbdae162b7bc678bef579e6b52b79584eda5e8069bef8b996362b63589bede726ed7ac87491596ebd7a82c84993c597a048db356f9ebc5fef37a3d948b5fefb353d9c68 0x4b0ed6a3f96bc4acd9e91a672586e4e295fcdae4ada5ea1932360d677be0b91684ace51d2c3b570d1a6fa2e369d00daf3a3f96be9baeb363e945d97662b25db8ac0048f794d697c8f651ae1b3256008de6d4c685a8fef37a3f96de8fe5af52d3b570da6af63fd69b 0x9bb26b55fcead57dbab4358bde004d5ad4d587a8f991763b649a8ed95e11934288f992754c5b8a0d673792d594a04d66f14d6b8a53571ea3d659c87189660c669b575b26c1358cd005afbd1935274f1ad213d6c9b87189e402789b8f59624036cdf831848e3f6cde 0xd16f3a3944564ad1a292b467846d18a25d67890d5e27825789e0d1677c3569df535e6b22964785bf7a6e293478008db7c36789e19e277c13789d0d1e378345abd019e2763d64588a4d9e01378cd048de760762350d9e2763d94568ee515c3468cd8f656f21b9456 0x86595e15e8cad86cc9281267894184d1401678946da4901269cf41849152d8b4a4f1a12d4e79bd46098d4268bde08d5e240124564b0e15e3e968c8fa55e03459bc0d1a2ae3f968e4ace15e1923568ae5628346bde4b0da2d2c498b4ad59e15ebc8d0d15af0346bce 0x19e737d4c69580099e252b485a870c9ad294657048f378679cef049e6f1194578004db3c236cdf4f5b1290923474b5e1293b79488184d15093427870d26d094527465149e3b548a8fda73a1c624901a73be0962350966f7a1c625b82595e13b587a8658de0578bde 0x4ade56a3fc69b8ff2f78123bef4f269a1192657535ed6919234600da7398f9ebd099ef391b29488b24de22ec3bd0048de53c69788b259ed2c395808db37a2e67bc8b99ef62c678b059e73e1763458f99ef61c927b9be5e3813789e8fa51615e89cd04da33a6fe789) (l 0x5fe373a1b93584f6719e3a94574b5612a3e958d0da2fbd7e8bac0066fbe3ec68b832448e3f9cde026f3bc167bde4f59d292d9c574f671ad3d9b678fb5a721db69c82c48d81237bd059e7361c96788304da58f9dae876cde26ed78b08daf3e6c97898b18e252d395b 0x4b5b1e22d638b4f2256a2b64578b59e722db3780d62b7a0b23690d22af41236ab8708da53c699a08daf3a1b346908daf7e2ed3bc876ce2a1d93ab4284c913a58454a8d9163e96ad4b5a9329febde4f62d9e0cb1394b4e2ae3c947a8f652b22a94568f2515e0c2129 0x5fe7b353d8a478ba56356f9bde63e76b012bdef5ba6df53d9b8a8708ded3c6b7a09a337a6e97ac099e37812379c19ef3bd3d6c7a8308e6e2d93ab4288c501236df8b59e2c2379cd4f229153c685a0d737be1b23798b2d9e42679de099e2f53d785c87188e60c6127 0x8b5962d2d695a9bf5e795e79ac832d9e13d59ab429a4492d59ab8b5963069bcdf08d67355e9c8b9bede242578bd4f16de91935488bb5af16ebd8c00515ae2d659c9bf6f7a3db789579f6b13d5a4c099e27e2b935a9fa6f355e698b579a6b20b91354b5b15e2e957d 0x8acd2263db69b8f6da692d3a588feeb7a2b34798fb5a281279be04e6b366ec7ad8719a6d5e6c9d9bf26f66fc7894b571e20c6125095e2722d659b019e6f95e89ad4f6252a6fb79e9bf9e6c0678de19eb37a6eb8cd8b996753d794c9bade300678bd19e2f7e6fd79b 0x491af94c6b584b12e2834bcde00dafbc0236be872c9a12c3a588fada6a3ebacd8ff9a6e2e368d86e4a292d8a4c008e2ae3fe6bd8acd164013bcf86cc91e2b367882cd1a55fabde0d26f7e1b345657a76b14c587a048d66d2d3c7800e6f7e2d346b8ff6f78036bdf 0x82449195f698c008daf13d6c5783244da1dc2390d9eb792d587c4b5e1703456ad874c9a63e967d4b59d312d574c008db361d92364b1612a1d928b469a0914d5bac8fb5a315e6dac0da37bd2d385b00da27e3fe9bc8fa516d5fbecd00e6fbd5e9a8d0d1e2f94c7b5a 0x57626ae0731254f26d615e9bad86d89e52c3b7a0048f363e679b9bb1ef43678cf46cd8943679ce049a7380136ce9bb1e24136cef004dafe1cb23657e27780136df8b0de2e1c3469870c9a62c379b535b16034cdef46ce5ea0c3146870d15a0c31249be5e312b587a))
(n (l 0x57ef6b23dc459975a6ad5e6d9a83184d53d5c4804916f61d639b53566ae3f659b82d8d655f6ebd004d5bc01356c4f16d225f679b04d62f11a3524832c5a41235bf5356e2806bcdf8fda6f54d5c8a8f7166c13459d87589254e9d8c8f5915a3d65bc97daf391a3724 0x8f651603469df4e99d1434789f008de2416789d0d9e77a6ed78c8f591722d6379059e334678cde019e3366db78c059e77812456d04d15b66ed7890d15a6e3e659c05a6b794e69ad4b525f14d9b7c5356a325f68ab536adf23d65ab9bee6b803456c00d15b65e6abd 0x8da241257898ae51582368ab5fe3b357e9cad575a1e86789bc8e611597e8cbd4acd5216d9b78864c9e0039cdf0d15af95b678a0d15aad5b698a0d162ad1b25470d1627c34589e464d9e03456bd0d1677a09345897d9e755d68ac0d15b7c02356e818c9141679df 0x4ace1e93d9c8b8f2522a196478424588d2c397b4f671e90715238258d152936780d1a6fe2e65bd8b18d6e196345048d5bc0268ce429e0923e94568ee522a1b924a864c9a0138bde8724dac1247894f1612d3b69478724a2d1b3724004de240136898fe6338014589 0x4b1a5614d685a5359d68129cde8fd9e72096238099e73c269cdf059e7be1c935b04da2795f9ecd8f991723e645986cd1614c695b8f259e9091357870da6c2578de0962f79afbccd009b37e1c639b464d89d0914278fda73402456e048d6f10916788f19628129bce 0x49a2f13d9c785ba72f52d3c578b652ad3c9b674b6719e8f9bcd87099e21b26784f5a5613c7b488f191621dc37804de2f00236cf8b19e250a37124b5ade22c679b4b5ed62296457099e2f02578bc8b0da6c269bcf4b5a130368ade091a2f93d9c45019ef78267bde 0x83048d8168abf86e4da81368cd006f37d5e9b7d051a2f93c8b570da2afc3459bf051a3363db468051a2f51a3624468dd14267cdf4f55d322db67c87659ee2c968a4b6695d2c9b585ba722d3d9b68468e11e1b92355ba762d3e9d5a63e72b95f8bce059e2fc0236bf 0x4ee256a1b92374f5ed723c65894f62d642379be8b98e6c2679be8b596ae2cb378009b7bd2c7b390049ef61db3798ad8de22db6784f26de13d675a872c8e13d8c5a4f62970029bdf4f5a1f22cb38a4248c5d3c6a478b6ce282468cd8f711e9192356004db361d249b) (l 0x82e44953cab474b26d6a2e957b8ae4da62cb3565fa76b17d9bac048e2701236ce08de6f22ec9bd9ba5e2426789e8b24da52c6b570d5e6f22b937a4f5e9302378cf0d15e7d1a394508e2af62dc37908da2722d637b8b59ef26dc9bc4f1e1161d237b0d15f342378bd 0x8ad92252c7b5919e6f7c0679cd8b596248bcdef4695c8d0a57126366ef22d635b8b596f0259bcd009a6f55e6d9c8bb56726fd9be009a7366fe9de8b6cd662db59c4f161e93c7b455759eac26789d9be5e268ebacd4f55d293b58474f5ad1d7fdebc8b64d6e2d95bc 0xd5e6f62d379b8b4d6320b33698fedb7a3fb9de8b4d1643679cd4f5a95c0236ab870c9194d6c7a049e6f54d6b7a8f6d1e91a69244f5a12d3d685b9bb22f412356c9725e2e2dc59b4f571ea2e679b8b9962e5e67ac8b9966c259cde5bf7a68269cef8bad6342679bf 0x92d9e261cb2560491a2509135604926f61b326957e2f7a6f978b5baf6b15e9bac46514a20b34564b52e2a1b32895bef6b8013bdf8f6d1a63db4595319d6803689b8feda720cb1238b4de321b32790d9e6fc0236bd9ae5e252c364a876c9a13d9a688b4e2ac3578bd 0xd1a2f93c6a450d16af92c6b788b8da6e2e346b4b12de23e957b5fa2b356e9b8a4f26da83578be67efab69feacd0da6afa2e34568acd6695e6a8d8fedaba3fb6ce8fae7363eb69b8b8d62e2e358c4b5a1716f9eac4b559f16fdeac86cc9655d9a7c8f6d1700368ab 0x51e252d497b8b4daf23ed67a8ff67392d69ab9b61eb0346def4b4e62d4b698a82e45212d49ab4b4e5312c5b4a87649a14b687a4b1ad2a1d926b00e6b352a69458764ded2b37454b5a56e3d657c8fe5a352b3847008e2f62e358d008e7380368bd0d26fbc3458de 0x491a7d0512238b0d62d2d4c788ff27794d6c78830c91a1c32564f5a1153d7c454f5b1152b467a460d89e0c93684f671621b937a97662ad1a352757f7af11a692557e373a6f978d535a56d4d69ab874c9ad4b795886e4d151a3925468d8956fcdae00da37a2e378d 0x8defa1b62898758a2e1d629b83188de3b6489049af793d6b4c00da278345bcd8b0d1ed1924588f6d2b13d6b78019e73a3e679c4ede5613d7c5887188dd5e9cbd57e77395e9dbc4f5ed153d794557e6f795f89ce57a26f26fd789004daf92c785a0d1a7392b4957) (l 0x57dba763d648b935a2ac01359b5316de13c5b7882d8d1639557886d8d1413456c57db26d0612230d66fbe3ec59d82d85a53d5b8a8f9a3352c384a04d677a8fbcde00492ae1c624587709661dc2368771a6e6ed9bd0496734135bcd8fb56721d627b4f66d613c7b59 0x4d62ae3eb45a16b37be3eb45d4f569214e9b8d53561ed4cab7a469609003456f0d6f37a1b6378830515a1db2368f596695f6eac8fad63412589b8fad6761cb2598f591ea09612400491b95f6dae8318d141349bd4f5652d4d59bc048d6f53b59474f1a52e3e648d 0x8b251593d9c478b2562c346bdf5719e28129cdf00915b65d978c5bef2754b67564ad9d693b67480d15ef52d36ab099e3360763450d19e24345689979a2b18d9aac1a2b7bc1358be57dba6c359bcf8fb162d0936788fad1723ec4568f9922d2c3b8a579a7353c8b45 0x4915b012456b048e6ac123789048d5b412356b019e6f40679bc019e27c06789e019e27006789b00d15b803456b008e6ac0169ab00515b801456c004e6ac01356e004d5b4013456004a6ac0127895be79e90912454f165214e69bd4ada11d1b2645579a632093125 0xd15b343456bf0d15a702679bc099e26c25789d095e26c24789b08de27023789b08da6ac23689f08da27823689d08da26c1679be059e6f41679bc059e3781678bd059e2f016789f059e27816789c059e26c13789b04da6ac1345ab04d162413456e04d15ac12789b 0xd9e27c36789c0d9e26c35789f0d5e27435789c0d5e26c34789e0d1e27034789b0d1af343469ef0d1a73c3469cd0d1a6f43469bc0d1a6ac3468de0d1a2f4345cde0d16f78345bcf0d16b343459cd0d166f83459bd0d166ac3458bd0d1627034589b0d15b3c3456ce 0x46519e1192678464999d1925784648de1192367460999d1746254248de107461219e77bc679cde19e6fbc679bde19e6f3c679bce19e37bc678bde19e27bc6789ce19e27346789bf19e26f86789bd0d9e7bc3679cf0d9e6f43679bc0d9e3783678ce0d9e2f43678bc 0x81884d60612456bef3797dab895b26de15d68ab575a1f15d687b571a1e93dbc454f5ad153d69454f26d153c79454f1ad153c69454f1a1153b79454eda5153b68454ea25153a79454e9e1153a69454e9a1152b398a4acda292956784a519e12945784a4d5e1293478) (l 0x8b4d15a2cb6788b259e22c34568ae5a2a2b96788ae4e2a2b67898acde262b358a8acd15a293468872d9e21c245686e5a2a1b967886d99e21b378986c915a193678864d1e219346886499e21923788648da20b9678824d9e2093468824c5a20923688244da2063145 0x8f651723d945b8f6516a3d94578f5916e3cb7898f2d9e23cb4688f2d16a3cb4598f2d1623cb4568f259e23c945a8f19e263c645b8f1916a3c64598ee5a2a3b96788ee51aa3b94688ed9e263b659a8ed962a3b648a8ed91663b64588ed915e3a94568e551622d3789 0x9bade766eb79c9bade366eb7899ba62ae6e978c9ba5e2e6dc79b9b71e2e6dc7899b6de726db7899b662ae6d978b9b2de265f6789979a2ae5d68ab9719e265b67898fd9e263e96788f99e263e64568f719e23dc4698f711a23dc45a8f7115a3db6788f6d16a3db456 0x48def21b93488f991614c795b4a99d161b32580da2f7c034789858c8d54d9b788a555e22953780d22b791935474b5a5280349bc41c504a2c358a864c9154b588a824c9e14e6c564f6712209634881d44912b357aa3a6af66fe79c9bede766f98ab9bb5e6e6ec79b 0x48ef3e3dc68b876d9e41679bf8764d6d3c694887659e01378bd04da2752d79ab4ade5160c339b0049ef12936588f2da6d2d4b6800492f14dbc684184c491b23485362d691b46588acd1e104231200515e61924689b25e6d1946574ada51519465808de33a1c627b 0xd1eaf63d96ac8fa62b01678be86c9a298f9bae46c99695e78ad8ba59e01678ce09a2fbe1db678460959d6f9e8d8b719e21b958a82449a28f9abe04a6fbe1b939a86e59e51a38270055e263e94cd048d5e26f97ce4b0eda1183667818448c129cef8b65a2a3eb67d 0x4af3a3db8ac4f625723b74598f2d6260cb127048e2f60b112608de6fe3cb4570dab3793d9c8a420d850358abf4f6695d6f9bac870de250716128a4cda119233708db3bd6ecd8a8749e261b278909a6b7a1c367887719ee0c139b04daaf55d8b7857aadf4168abe 0x4b269616e9b8c08d66fe2d93584f26da55e6d7c876d15a8f9acd8f6d160357bde4f22d9c357cde08de2f13d8b4c8fa56b54d687c08e6b342468dea3f2f7a0c91274f2ad5d5cab7a572ade11923458b719ee1c24698b0d9e0368cef8a4cde16e9bad0d15e6d2c6b39) (l 0x57db5e15e6d7809af3bc01456d00496f61d239b8b996713d697c4b56de13d699a8b6da722d95ab8b6515e7f9bde86488d812379e091627412389e83044a62dc5785fe73797f9ebc8f651f22d958c9be62b812389f46c98d52b6837468a51425789f4f62d1d0a3614 0x8b19a6d2d7c598ad91656dbc8c8f5a6b01578de4b1ed692c795a4b1ed612c79589bade6e0b23798b2cd60268acd4b16d2119263509a6fbe2b6578095e2fa0b625941c945023589b8badb362eb59d57a2eb13b695704de6f62db379004de762db6798b5916068bcef 0x49a77c1269cd579ae323fd6be420d44a3fb69a63e6b792d395a8feda763ed58c4f6699e3dc67986cc9e14d78bc8f191ea2ec69b8bb11592d7c584f5b1e62c66784f571e0026cef00496700125ac9bf27355e9d8b8b70d653d9b7a4f5612a6fd9de4b671e20c2456 0xd1a26c1246bd82cc5a54d6b58535ed610716254b52de20b1368876cda11836244f669161d325957a6e321d349b874d15a0b345857ef73812479b82cde266ba78986ccda53dbc58535a5e92d397a8b2d158369abf0091e2402469b009162402456b00915b25d978b 0x8b4d2252b385a4acd96a2b94784f269156e9bcd0d1e6f83458be0d1633a1b3478872cde21cb38a8b8de2d072615535e568246bef8fae3352c387a4b0e5e0346bef872cd60358abe5f22a258e9acd4b0da2801289b8feda792c395a86e51623d969b4b565f22e359d 0x8fe1e2403689d4299c4a2d368c824c55e2d347b8b4d1a50a39124b4ede92b498a4b51a2e3d94684b5262d0a341200d1a7d3d5b4c8fa55f41268de5be7af43578de87649ee1d327b876496c12689f57da62c24789d57da77a2d39bc4ada5223fd69e4b4da2d5e6d8b 0x8f711620c34568ee5a692b568a4b5a5612d4c6857e33795fbcde87248de3c946b8724e6d3d6c478770e6d1a68254b515ee3d967c4ada6695e8dbc46d9c954d697b4244958126abd93662b11b39785be76b8348bcd04e2af61d34695362eb14dab5c0d1a27c01238f 0x8d5ae09623782d88e60b6235008db380235ab008def40237bc008de7206223541c588c24789e5bf3ab63dc59a870c9663e946b4acd91e3f96cd8fa562e3c968a8b8de263fc6be8b0d1662c37898fb1af43578bc535f1621c3247830d1a60c336b830d9e21c3279) (l 0x8fd9e760c61374ee25140678ce019e2f03678ef83048dd4c675b46d1c943458cf0491a783478cf0d1af3d5f9cde9b1de241237ab059e73813689c52de1595e9bcd85cc9153c6b789b666f12d365c82e59e801249e0051a7801257b008d5b002356d008d5be0c6239 0x4f1ed623e69ad41c98492d894a4b625313c7b494f22d662d679b8b592263d679c82d99e13d7c598718a2c126cef009e270678cef4b1e5221db279872c9e53c794882c88d96ecd9b0049e713d697aa7eeb362e38bd46ca1691b23588fe5a7a3f679b019e6fc0679df 0x4b0ed140125bc8f997352c354a9799f340269bf4f5ae292d3b8a004d6f406bcef04d6f794d89568f1915a0c62350492b36295478875896c1259bd82e492a0b914a4f5ed613d7c8b87709e53d699b049e7351a392486d89ea3dc789049e2715e89ac4b56d311a3824 0x82448d52d457a162af795d9c8b57ef6b92d397b4b565ee0c63594ade5226f98cd53626ad3e6d458fb515a1c634546d5c922d98bc4f565223d648c4b521ed4d79ab8fd91594d5b7800915bd4d9b8a4b525e93d5b7a86d8d60016bce04d15bc1259bf4a8d51c1259bc 0x4f5e12d5e69ab04d637a8f9abd469a0d20b915804de6f21c6378424589d2c36454a4d95e3b959a53225595e6c7a579ae292b894a870c8e61dc36b876c9663db59c8fad1596fbeac4f5a52d4d69bc57ef2b95fbeac8fb516d3d6956535ad595f6e8a8f5916a1cb235 0x8f992314c9b788f9926d8f9bad04916f93c6a480d16b796ebcad57efab63e645b579b2b63e945c5be7ab56e9cad4b521f14d5b7c4a8d1213b598a04922ae3e65894f1a96035bdef5356e311a69341a6b7be3f69be0d16afc169abf0d66afd3d6a584f169223d97ab 0xa3eeb780135ab975a6b26fd8ac4f9a55a3f68ab8ed915a6ec78b8f9a2ad2a69470d62f3a3e658c0491eac13459c97a5eac12459e04d66f81359ab 0) z z)
z
z
z
z
z
z)

open T8 in
private def pktPacked : T8 := (n (l 0x9bcf589b8bde169b239c2359bdef58ac69cd8bcf69be368b3bcd68bd125789cd78bd13677acd236769de12399cde8acd248a2379578b01261457bcef236b4acd9cdf369c89de01366bcdacde39bd0123123612560134bcde9bde369d9cefcdef23571369245a8bcd69bd39bc458a245769bc239b89bd457a89bc369b9bcd2369 0x89cf79bc379c59bc34780457245689df478a069b47ac56ac5abd78bc69ce69cf58bd68bc6bde59bd0235129b0369578c36bc359b12455acd8ade369e78cd45ac35780129579b6cef458b8bce39cd69ef12471235569b47ad5789145a58ad9ade2458478b234a9def139b7abd02392358458901242368457c357a269b489bbcdf 0x234589c678b239d039b12676bce02369acd129c2469278b1269245912582578239e136b6bdf369a69bf247a78de68de016925691237359c289b23560237237babde148aabcd1359578a34575bcd7bcd367a9bef57ad57ab0139567a568a2347589d235a4abd9bceabdf56ad389b8cde9bdf379b014658bc257a67ab4569abcf 0x2789278a34693679579a379d258a68be246b389f36de39be79bdacef57bc8abc237c36ab029b57ac67bd267b269d89ce1246479a57bd279a48bd2349789d58ab3789568b78ad345868ab568d145635673678236d358939de36bd358a235b456a458c019b168c139c4579468a458d345a4578689e14588bdf0247459a367b69df 0x167b19bc014724791259569e39cf349b78ac789b678a568c48ab378a35692679246714671345015645bd258b8cef679c589a47ab59ac237a036b39bf789c1348569c59cd68ad58ae36be1347569a47cd259b67bc478c345b89bf78ce29bd69ac6cde039c1379346c248901359abd8abd7abc4789346b34591567136836891234 0x12b68cd1279679a024678ab69ab689d689c689b679b678d5abc568956794abc467a456b39ab379a356c346726782567234504562589689f567d2348178a0359457b467b567bacdfabef136c89ae456e59bfabce356d48ac45ad58de169c245c128a0567468956ae069c79cd56bc147a78cf68ac368a56cd2389236a4568367c 0x89ac689a679f679e679d678c567c4679389a356e356b234c167916781356078a067958cf358b48ad59ad6abc6abd23466def248b56bd06bc35bc6bef1bcd068b356f59de456c57cd019c1349478d3468369f9abe3bef3bce56de49bd126c268989af7cde9abf57ae126b236c01370167137c256b23bd129d1357235c012c269c 0x367469e79ad0346389e34bc246c38bd016c1346468b279b27bc359d37ab45bc268a5bde368d89be58cd39ef58ce1789035636bf158a367d48bc359a0467789e2cde29ab146a7ace789f23bc137b016b569d13787ade013b249b8abe8cdf15684bcd68bf045a579c1578578d237868ef5bce489d28bd349c59ab47bd9abc89ad) (l 0x59be25686acd46ac346a49ab247816cd3cde56bf8ace346d026b345c389c378b238b0678067c368c 0 0 0 0 0 0 0) z z z z z z)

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

private def initPktList : List Nat := [0x3456, 0x6789, 0x789a]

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
(n (l 0x9b 0x6f 0x2302d987d0a89ba92 0x1181baad944a6849aa3b 0x3755b30a91d8d319e4d02199c71263dc685a 0x4605b30911d8d11a64d9c699b 0x16cc2a47660c32b8f 0x7122d457a8d) (l 0x1b51da638528ce 0x16cc2a47629cc9b8f 0x1182153752690f91bb82 0x1a38921c0e5468b5 0x1941a90201209dc4a95 0x32835204024138df 0x11810942a4771105343e 0x2302128548ee220a6) (l 0x6d4539a004e030bf8b4 0x23042a476b65ba8a77121b41390e 0x11821523b822b65ba8a771209ccd1a1 0xd78a7340498070ce 0x8c10a91dc115b2dd453c3f 0x2150a787c66811827072681c48d2 0x8c10a91dc115b2dd453934 0x2302128548ee08c44) (l 0x35ee3469b7531a5fc312350862d40705710716457a06408a8430233 0x190c49930440e01d172 0x29c0d0a0 0x8ec9a8d316a03852802 0x23042785429cd0135 0x46036a8ec5380319e09c0d08b4728d55e2d26dc821b88af 0x2d871a190018e93200943085b40c800c536e 0x38d00634c139363f115d19809) (l 0xd7c455b000d9723514a640128af0aedd5b7808 0x8c0e250703a2528e1ba370 0x2319e2d62cb2f 0x23042785429cd0003 0x71a34007859057165982b5 0x1c68d20b68006780f0665a15ea33146b602c005 0x1181c78a7004348c92a70468e5070cf206165042bc 0x6bdc680919e4155e835) (l 0x23042785429cd00d2 0x8c109dc48ed268838c8abc11e4a50483403603553374 0x46084f0a8539a0 0x35ee355f8c804206c21803 0x2139af88ab61c68a71a03395eabf19032830126 0xd78ed0c4330c7008 0xc4320650c50a03ac5200f 0x348b61c68ce3bc188640ca33c314519688a600807993) (l 0x476778312a757c3742c820 0x38d84200c8282131a3ac6601a466a8629881 0x6806 0x64067 0x8e89c 0x7808 0x980e 0x1201f) (l 0x1901f 0x2b838 0x34838 0x34856 0x2f840 0x3485e 0x49069 0x65069))
(n (l 0x8f89e 0x13021 0x13021 0x2d059 0x82103 0xe61cb 0x1a021 0x21035) (l 0x1d027 0x21027 0x2103b 0x2c83a 0x35858 0x30842 0x35860 0x4a06b) (l 0x6606b 0x6c0a1 0x730a1 0x908a0 0x978a0 0x3185a 0x3285a 0x46884) (l 0x47884 0x4788c 0x628bc 0x638bc 0x638c4 0x87904 0x3685a 0x678bc) (l 0x688ce 0xb9970 0x36862 0x678c4 0x698c4 0x698ce 0xba970 0xf19de) (l 0x181afe 0x4b06d 0x5106d 0x51097 0x6706d 0x6d0cf 0x67097 0x740cf) (l 0x740a3 0x918a2 0x988a2 0x98922 0xa08da 0xa0922 0xa0930 0xcd141) (l 0x698c6 0x698d0 0xba968 0xba972 0x6e0d1 0x94125 0x6e0a5 0x750a5))
(n (l 0x928a4 0x998a4 0x99924 0xd7133 0xd718d 0x10e9ae 0x6f0d3 0x9311b) (l 0x94127 0xf81ef 0x13a273 0x760d3 0x760d3 0x9b135 0xc7175 0xff1fd) (l 0x141281 0x6f0a7 0x760a7 0x938a6 0x9a8a6 0x9a926 0xa2926 0xa2934) (l 0xd8135 0xd818f 0x10f9b0 0x1199b0 0x9b928 0xc8982 0xc9982 0xc9990) (l 0xff9f0 0x141a74 0xd0982 0xd19a0 0x1079f0 0x108a0e 0x14aa92 0x198b2e) (l 0x1f3be4 0xa3936 0xd0990 0xd29a0 0x1079fe 0x109a0e 0x149a82 0x14ba92) (l 0x199b2e 0x1f4be4 0xc8137 0xd9137 0xd9191 0xd0147 0xd91a1 0xd1992) (l 0xd2992 0xd29a2 0x14ba84 0xda193 0xda193 0x111201 0x112201 0x112223))
(n (l 0x153285 0x154285 0x1542a7 0x1119b4 0x11ba22 0x113225 0x1552a9 0x15eaa8) (l 0x160abc 0x11da26 0x160abe 0x16b2c1 0x16c2c1 0x16c2d7 0x215429 0x1c00a) (l 0x1d00c 0x1d00e 0x94038 0x9403a 0xc103a 0x9b042 0x112136 0x154136) (l 0x1a2136 0x11c190 0x15e190 0x1691fe 0x1b71fe 0x2121fe 0x1c3282 0x21e282) (l 0x2401821 0x9c0180f 0xc17895 0xc5084d 0xc5793f 0x9805 0x34c0f805 0x99c0281f) (l 0xc0c0f805 0x25c19805 0x1451851 0x1459941 0x34c1280b 0x94059e3 0x958180b 0x3482b) (l 0x32c15947 0x34c10807 0x1c4b835 0x14c038a3 0x1c5a941 0x69811 0xba811 0x181811) (l 0x36831 0xd2867 0x109867 0x14b867 0x199867 0x1f4867 0x8ec339a3 0xafc339a3))
(n (l 0x2469821 0x24ba821 0x2410a67 0x2581821 0x2410bb9 0x244b835 0x2451853 0x245a941) (l 0x34c1380f 0x3c13975 0x3c139e3 0x3c13a67 0xc0c1380f 0x9c07bb9 0x3c52859 0x29c0d861) (l 0x3582f 0x6945084d 0x69813 0xba813 0x133813 0x181813 0x3b447813 0x6c487813) (l 0x29c0f863 0x36833 0x4dc19897 0x33c19947 0x69451851 0xd2869 0x109869 0x14b869) (l 0x199869 0x1f4869 0x64d1c869 0xaf4c9869 0xb4d00869 0xe1d42869 0x8ecd1869 0xafcd1869) (l 0xd6cd1869 0xe254a869 0x10fd4a869 0x29c31821 0x36835 0x6944b835 0xa5c1a897 0xccc1a897) (l 0xd5f4897 0xd44b937 0x33c1a947 0x69451853 0x28d09853 0x69452859 0x69453861 0x29c30a97) (l 0x29c30b33 0xd286b 0x8ec359a3 0xd08d3 0x1078d3 0x1498d3 0x1978d3 0x1f28d3))
(n (l 0xd991b 0x11a975 0x15c975 0x1aa975 0x205975 0x1679e3 0x1b59e3 0x2109e3) (l 0x1c1a67 0x21ca67 0x229b03 0x53865 0x6947688f 0x3b447a13 0x3b447a97 0x3b447b33) (l 0x3b447be9 0x9a88f 0x23d5e98f 0xa28c7 0x8ec6399f 0xafc6399f 0xd6c6399f 0xb5463a0d) (l 0x109c63a0d 0xe2463a91 0x87c87ad7 0xdd519969 0x5a615a33 0xe34b4ab7 0xe3d669d7 0x9b899) (l 0x6451c899 0x6455e899 0xe1d41899 0xa38d1 0x8ecd08d1 0xafcd08d1 0x1044689a1 0xb55078d1) (l 0x109c68a0f 0xe25498d1 0x10fc68a93 0x1165978d1 0xb651a973 0xe355c973 0x6945285b 0x2942da13) (l 0xa5c2d8a5 0x16c52b33 0x2942dbe9 0x69453863 0x29c31a13 0x29c31a97 0x29c31b33 0x29df4863) (l 0xd286d 0x10986d 0x14b86d 0x19986d 0x1f486d 0x8e4c986d 0xaf436993 0xb4c36a01))
(n (l 0x1b5b7a01 0xe1d4286d 0x8ec369a3 0x1b55f9a3 0x109c36a11 0xe2436a95 0x116436b31 0x11d9a5) (l 0x15f9a5 0x1ad9a5 0x2089a5 0x16aa13 0x1b8a13 0x213a13 0x1c4a97 0x21fa97) (l 0x22cb33 0xb651c993 0xe355e993 0xe3d69a01 0x1185c3a85 0x8ed6c9a3 0x8edba9a3 0x10ad1d9a3) (l 0xe355f9a3 0xd6e2e9a3 0xe3d6aa11 0xe2630a95 0x8c0102e 0x8c19004 0x8c03034 0xc26836) (l 0x2d00309d 0x9404034 0x1840d838 0xb84a069 0x205a069 0x2d00409f 0x684f8c2 0x33017069) (l 0x3304f82e 0x3381909f 0x3404f838 0x508bc 0x80508c4 0x3381a0a1 0x28463026 0x3405083a) (l 0x34850842 0x5c01a12f 0x6685a12f 0x5a01312f 0x1b087928 0x4d887896 0x518878ce 0x878a2) (l 0x878da 0x878e8 0x6404b169 0x680b48ce 0x6886d169 0x258ff1d7 0x838671d7 0x8d0b81d7))
(n (l 0x8406d1d7 0x8e8eb99a 0x3392da92 0x5c15c25b 0xb612da2e 0x6d493990 0x6809a8d2 0x49d119fe) (l 0xa9c93a82 0x605412bb 0x7bd412d1 0x6c560a82 0x87d6ba82 0x8e9009a0 0x6815f285 0x83942ad4) (l 0xb6142a34 0xa5d601b4 0x10aa30b8b 0x840382a 0x9c0682a 0x7c0282c 0x941800b 0x9c1800d) (l 0x25c55031 0x34c118aa 0x25c188ac 0x2c015893 0x2c01b899 0x338b0 0x31c64011 0x64cca067) (l 0x3c13832 0xcc4b8ae 0x28c57051 0x34c128ae 0x2942b8ae 0x348ae 0xbc59095 0x134590a1) (l 0x34c128b2 0x2c81c899 0x2942b8b2 0x348b2 0x328268a1 0x328098c7 0x32851851 0x29c6505f) (l 0x94ba950 0x6944f954 0x64c3496c 0x64ccb069 0x6589b893 0x94df1e3 0x80434a2a 0x34c138b4) (l 0x2d01d899 0x2d052859 0x29c5a061 0x358b4 0x330298a3 0x33052859 0x29c66061 0x9cba956)))
open T8 in private def ml1 : T8 := (n
(n (l 0x4d445956 0x69450956 0x6945096e 0x6603e931 0x9cba998 0x6609a88b 0x64ccc06b 0x6609b895) (l 0x9ce21e3 0x8050306b 0x80435a2c 0x9d33a48 0xa5c50a48 0x3b4478c4 0x1946f8ce 0x3b4478ce) (l 0x3382d8a5 0x29c67063 0x8d940 0x194c0970 0x23cb818f 0x5c0cf8c7 0x6c4b810f 0x5c042933) (l 0x5c09a88d 0x5c062945 0x69451970 0xba99a 0x194c099a 0x6684798f 0x6c48799a 0x644cd099) (l 0x6cc8c99a 0x66842933 0x6689a88d 0x668c986d 0x6689b897 0x77863a0d 0x43d0f9de 0x778b4a33) (l 0x28cef213 0xf1a08 0x820479fd 0x82087a1f 0x82119969 0x8210086d 0xf1a2e 0x23cfea2e) (l 0x31d1720d 0x43d0fa2e 0x7fd17099 0x80436a2e 0x28d17213 0x23d31281 0x98863a91 0x988b4ab7) (l 0x988ebacd 0x28d31297 0x133a8c 0x19539a8c 0xa3047a81 0x43d51a8c 0xa30b4ab7 0xa31669d7))
(n (l 0xa314286d 0x133ab2 0xa8c87ab2 0xa1436ab2 0x133ac8 0x43d51ac8 0xa0c4cac8 0xa4c68ac8) (l 0xa1436ac8 0x181afe 0x28d99afe 0xca036b21 0x28dda3e9 0x69453974 0x78853a13 0x29d33297) (l 0x4d5332c1 0x29d81333 0xc089ab5d 0x29ddc3e9 0x8391c993 0x109a34 0xa495e993 0xa4969a01) (l 0x4dd492c1 0x14bab8 0xb4d00ab8 0xb555c211 0x14bace 0x64d5eace 0xafcd1ace 0x64d97359) (l 0x8059736f 0xe1d97285 0xcb89bb5d 0x199b54 0xe1d42b54 0xdc5aa211 0xe25aa295 0xd6cd1b6a) (l 0x199b82 0xd6cd1b82 0x104c9bbe4 0x10fd4ac0a 0x109e29211 0xcc9c6ac1 0x10a96038d14e684f10ce2e0a995f808 0x46084f0a853a08) (l 0x213a3b3428255338714201c46120 0x46084f0a853aa6 0x213c2a88ae34539a154ee2c300ea 0x1091b54771143220f54ee2c0485a 0x84e6bd1dc455b0e34539a154ee2c048601d616cc90ce 0x476685b88cf 0x6bd1dc2101218181b756e239c6ea0d19c328b4002 0x23b0c8348682a70c000ce2058060af86b8a1) (l 0x23b71a29cd08d0344a9c300033881602b0cf 0x2139b5477115c7ad871a29cd0a0954e88c04803 0x8edc4b8d0c8684d12a75422d0010cf 0x8edc7c21344a9c048b419c49567abe 0x84e6d51dc4571eb61c68a734282553809004339810a5 0x109cd7a3b88a29cd0aa701033997b03 0x8ee22b8971aa84019050aa15d810dd59e7786199f 0x46084f0a853b87))
(n (l 0xe347580957e4c81399f 0x8c109e150a7 0x328020b20c81a06c 0x230212476e249a0655520095f0ce 0x11dabe19e0d153833 0x46084f0a8012be 0x6c4da8650680309499a 0xd88020182c8d0026) (l 0x46084f0a801032 0x109cd79b14771156c38d268194a205b004afc198b2 0x11143282611f149080ce 0x1c7b8d0121b11b82601a6495e8042fcb546932e 0x445067161b7897 0x1115c782618ebf8761d6 0x109e1544571ee34530020662cccd026 0x8c109e15002) (l 0x23042785409c67105 0x427006025da211 0x71e00c0487c410b4cb2a33 0x35ee340190519aaf43e82f 0xd7b8f71a2980190519a60d1b82506614d6a992 0x42735f115c7b8d14c33c828b506a02c47abd1468dc282d5 0x5300b06834076806 0x47666db88b1) (l 0x11db8d0c216c6803a 0x23b11e34818abe 0x8c084a1523b7122980190f34083866abe 0xd8b8d0b643cd0abf 0x118213c2a 0x23042b21e66c1d8343483b4c8ad90c809cabad6 0x1181ae19b01c2941a1a40c8b5d0009f26ee2dc78b5 0x23019b01c2941a1a40c855c9bb8b596b445a809) (l 0x62f6300ed11eaf96c03a 0x4762d5b899b 0x8ec5e99b04caf9c7aa98c2e28018d1 0x11dabe007184d08cd 0x476af801c61342e185308e 0x7184d0a8511e8ecb72be 0x38c268447a3b718134672d9 0x60d509809) (l 0x6b60d08ec1480d630a3b 0xb607646101084d670a3 0x16c0ec8c228404213 0xa68c2e3d040a5 0x5346171e81851853 0xa68c2e3d0406d 0xcb184c900935ee3d1a86c5984382cad3 0x11cad90680cc67805) (l 0xd230a3906633dbaa93 0xd23086c01e16467a93 0x8c21b05203319ea48138d27705d0f1034 0x2308a47d0b5434b8f 0x461012349c70a40d2010328351bc600ef20e 0x1184522d90d219507a00 0x1a436b880122996a8b5 0x348270dae20048a6) (l 0x3486d16a40e2fc3e 0x6916a00d452a936a1b01a824 0x1a45a9058be021450a6 0x6920b17c01a8a0c229c1a999 0xd24162f8030b61843203533064a22b8b 0x6920b17c018353305d2303875420c4b7b71 0xd241401a8a0c21914203533064a30b70 0x349058be0b94506c2e918502190))
(n (l 0x415450954002596b38e 0x348b520717e1f808 0xd22d481c5f87e66830803 0x34c5f5186495e83404eb60c18a6 0xd22d62f8096e88d56009521c5c5c7c4505e60c11aa72164350406d 0x41401445410e2a15460 0x212012644871265a8dc0c906306a5c0020a7 0x6920aa500499171eb00d7a3521c4996a37032418cbe835) (l 0x6916a40e2fc3f330184c8ad8 0x1a481c5f012660cd1835b28e01a8a6 0x4980906a190c906321a8d1ac196 0xd22d481c5f87e66030a8a 0x6916a025461740c200945a0521ce3d5eb45524080b8c61 0x3e820717d4617426cb655e834 0xd240e2f809518660cd1965b2e21c6063 0x2430862) (l 0x1a45a9038bf0fccc061 0xd317ccb0636ea025ac035 0x348b520717ccc1960c6a311db75 0x1090b53346494623932202630897 0x5414893062 0xd22d481c5f32c6461fa39 0x1a45a9038be65a1f863 0x1a4c92a987c0111c90e00666831991) (l 0x34a833fe0d401897 0x6916a40e2f996 0x1a4040358be29dc7199 0xd20201aabc71429c94998 0x1a40406c8beaf1c50a7 0x6901117d5e0a6 0x3480806b17c322d93306490043e 0xd20203645f) (l 0xd2020360a6 0xd210527c2543083540c1910036f820d69a638f 0x690101b0ccad0 0x4f830864820a11c5b86 0x690101b035999 0x348080d843835b8784edcd6b990 0x348080d85d1452d05ac6bcb7990 0x690101b08706b) (l 0x1a4041292de8e55e974514459602d9 0x2d8cd12a1841a8642526451d198 0x34808 0x6921e2996cabd 0x3490f14caf0cdad7 0xd2660878a6 0x6933043c36ad8 0x6933043c36c61) (l 0x66425d6cc603df0ac1d19a 0x1a48792524e16c31897064b663022501a7bc0da22 0xd26608786d 0x19821e3b407827 0xd266087c60 0x19c6132425d5f991 0x59929067185c719b12eaf0cbabf 0x1a4cc10f) (l 0xd243a3083312ce3cd799a11e64964065 0x6921d1841989671e8eccd08f 0x1a630b8f06a28c03a85 0x531290da55d6cb8f 0x8945a9a458066dc7460 0x5312916a1b4d023a 0x310f00629815034 0x10f44a2d41a99b2e2b01c7460))
(n (l 0x21e894abad957ce3a309a4 0x14c4a41a8cf5b3041c7c61 0x43c478a625227c5a8350648e8cdad9 0x2f41300324caa4948b547666c68c61 0x43d129b52520d4678cb4766c15fc61 0x87a255520d467a3b43cb65c5b8f 0x8f0668ec692be 0xa62528e95f1a0) (l 0x10f11e00ceb8a625227c668b506a0cd1d460 0x11e75c530a32520d419a3a2af1856cb8f 0x11e2989483347466e309a0 0x2d90f11e00d1283506666cabc61342b65c70cf 0xb643c478033ae96c5312913e3341a83347455e30ad9 0x23c0180847436630ad8 0x43c479d714c8e81a9578c2b6402833 0x2991d19b2522d44f1a0) (l 0x310f11e8951d19b06a55e30ad900a0c8d0b8e 0x8788f44a8e8cd83516b180d0b8e 0x621e00c5323a3360d05ac61 0xc43c478033ae96c5323a 0x21e298d986d22e2d63099a 0x310f3ae2991d8340da2d6302d9 0x621e75c531340100ad1d834 0x87a2506b1855f9b05ae33cc8ac0) (l 0x8788f14c8ec1ac6157e6c16b8ed 0x43cb48a64760d630abf360b5c760cf 0x8788f2d22980423b06a2d630ad9 0x310f11e00ceb96924c89554a3b06a2d6302d9 0x1807026 0x191d10f0682985ac61 0x1da3a21e25cd229614e66c5ac6118e0e1c7225 0x30630686443219b16b1816bb8e) (l 0x323a21e298d2808 0x43c1ac6114ce3cd0ad9 0xc8e88783516b184cd8a6 0x60408e81a8b58c266c538a571c89047803 0x30a306a2d4cd8cf366e3a14809 0x358c233dc59a1 0x1ac6119ee3d071a1 0xc8e8878358c055c531a5) (l 0xc8e88783516b180cd8a6 0x3519ee3d6b9a1 0x664889c78a6 0x601c0811d10f 0x601c0811d034 0x18138634744381a8b4 0x828358c26906799971c00dc6ad65088002b9a1 0xc0811d10e06a2d6308a7) (l 0x30358c2298ab9a157c02c028cf 0x60244351d10e06b184531573421a15f024 0x23080334ae34bdab9 0x4143622571c68168abe 0x1ac6171e685160cf 0x353420bd078cf 0x300e0408ea3099b 0xc04887035342e3c531a45b23b517024) (l 0x301221a8e88718371e298d2824 0x4690d21c60e3038f2aeaa445b8d34a3790f82f00614d07ad9 0x60240811d10e06a2d6301a1 0x31ad7334af0930a7 0x2418c46a3a21c0d45ac60340e3ccd824 0x16a66c57b5b 0xc0381023a 0x8c245d4b3e816a6c0d9990))
(n (l 0x4615910a8c8899 0x604e7543188d21a8ee30834 0x23083557e6384b991 0x10d8c20d466b8d328a8c17803 0x3188d4771841aad933422c8700a14eaf44b1ff710dc80198f 0x31a3b06ab64cd13404a29dc6224 0x6a0954b0cf47225db7b88 0x23b06a0ccc8897) (l 0x621b1841aabf04a194679932faa8d53b8d 0x8ee309a105e00db8a61 0x60240811dc6106ae385a90e 0x191dc6106ab645a90f11eb5c53169 0xc09c31a3b8c20d5c78b4 0x3190d8c20d5c79b116a29c308250aea8d5e803 0xb60491dc610d8e3c5a8a604833cd019b 0x301221a8ee3083571e2d453024) (l 0x476e3c5a86504a2ccd119b 0x11841ab8f306194128cf300afc01a0f 0x8ee30b8f57e00cf49a3 0x41486a3b8c20d5c78a604a3385208157eaed51808 0xc03810461 0x23028306b0ad5e897 0x4a33447998716aa401937 0x11dad904a1944a99b) (l 0x11dc6004a1961583516a9d401897 0xe690d477181c70cf04a2981a808 0xc09d1dc605b2b356b8ce5264d215824 0xc0381038e 0x23b71e29836ad9 0xc1646e8b4 0x38f06ab64cc097 0x180910d477181c78cf0482981aad9) (l 0x33c5338d00a8e4c8833 0x180923b71e33c120a606ab61c690e 0x601c08067824 0x476e3c678256640d56c9344444ddc5aa9 0x1c786419ab64ca1b426e0bc30803 0x11d82516a681c699b 0x1050c64363038f19e094538355b0648872350c2a9c2b808 0x86b8f04a2981a8cd5b2660ca008) (l 0x1286119a00cc9a39 0x250ca33401b33 0x434671a0 0x18298b4 0x1807020 0x18108cf4740900d0a7 0x606a33d1d00314ce3a3019b 0x6a33d1d00814c23dc7c61) (l 0x16b184f62d1524f90c8b7358023cc71ef 0x16d1d44534025911225 0xd467a3a04a299c7c61 0xc03867a3a 0x2d924ea48c7223 0x181a8cf2888ec768640c4e3a30824 0x4314e49801be9 0xc038678a771d18469225) (l 0x5244a5a28a42487fe22388 0x20a0d46782552cb4cc8388 0x302119e8ec53b8e8c2a49f20af01400c0d225 0x5b06a190cd1328c0b456ba9265c888c1824 0x601c33c53b8e 0x1a8cf1da191c7c613023495f926472fa001b8d 0x5b06a33d1d8640c4e3e30a0e7c834493b8d 0x32461302f91080030c22bccc0573248d51cb8d))
(n (l 0x601c33c53c61 0x16c108cf4763b43206271f180691b4 0x19ae3d6c994006184f782f 0x302119e8ec53b8f8c0349c6ad9 0xe3e3038c 0x2db8f65c66911193 0x604233d1d8a771f18069ad9 0xc038678a7) (l 0x20a084668610caaa4692bf8c2b65c718071aa4801993 0x60422986946171c838c0002 0x1219e4d02999a0d0e30c9824 0x20a0481a8cf4764d032a250a634a30ad90061a1c6193 0x16c532395a6e221f0a5 0x2d81204233d1d8a657f1856c18371864d00803 0x604233d1d8a68c0b651919371c8789b003 0x181a8cf4764989a22555214e302d98568c91cacb5ae87801824) (l 0xc038678d2 0x20a084328537c8f980181a5b2afcc0461714e38c9b8d 0xc03867ad9 0x18070cf 0x2308a704a685c68035aa83d428cd 0x29dbaa13 0x300e5b318453993474e39c6803 0x5238e7184a507975) (l 0x156308df04a6851d00341edd55fad53368d40f8cd 0x29053993342e20d2222 0x41452442578dc851200 0x601d18412a3a006afcba223102e0a1c127 0xc0396cc6114e64d1d38e 0x5246171e8d0f1127 0xc0396c99200668446052 0x601cb66308a7) (l 0x553185ad38b 0x180746114c1a0d0a3a7180b8ababe 0x6746114c00cd0b8f450848ee40a 0x6723a71ed68fe1a4 0x10544ab66308a60a6024349a3 0x8282706a3396cc6114c14cc9003 0xc0396cc61 0x2d724e4a5c6a23) (l 0x8c0e3d09388 0x53a3a71e849078ea 0x828218c000dc7b8924e30cf12d488ad50a8b8a 0x18072d900629cc982e 0x3485246071c8e893a23 0x601cb64018a7 0xc33a3000814cb5d1d02e 0x601cb6401b8e) (l 0xc0396c803 0x1cd19c2916cc6001299965ad34241f51d8a7 0x856c80971e88c31123 0x20a08554c60012e3d1d0a6 0x348522d9604e3cd00a7 0x18072d9 0x19cb60d2ad414c00e30a12 0x180723a) (l 0x300e14e0b8758cc 0x47600e3082f57230d3019f 0x601c29c01c61 0x601c29c01a12 0x2171e6851d8a701236e30a85 0x10504e084670a45b08ec53461 0x20a084672a95b08ec9a0610ca2d630003 0x300e))
(n (l 0x1853a3a 0xc29dc70a5 0x3c538d206b184520cf 0x30a7 0x18269a5 0xc8ed6c9a1 0xc8ed6c925 0x6) (l 0x11d46101009c53034 0xcf47443d12835 0x46147433c07008 0x16c82712e8d09aa25 0x13ab826ab4c0d156 0x70a7060b545a23400a88d0e974 0x23a8c20380482771c19006030064235ba971168afe212b37103746b935 0x14b0b544adbd0e28d) (l 0xcf475184072d904ee38100a70181b0948b4 0x67a3a8c20396c82771c0d05380c 0x46106aafcba171 0x101745ae5c151ab8 0x11856c8355242d5f200a18e0802d99114e7b168a2526c235c6222 0x33d1d46101cb6413b8e 0xcf8c2e3c692d7 0xcf8c20248780314ce38d0993348dd54b2d7) (l 0x60c0ab1a5 0x46111ee3d091a5 0x19e8ea3080e 0x19e8ea30827 0x1337318ee2151ab2 0x67c6101e099c71a5 0x131914445a49b36957b109c328c 0x1184103e45a64cd5fb8d) (l 0x681226e7f8f6804 0xcf475185c70a7 0xcf8c203c132d93483acc88a654e685c6a1f1460104c03b 0x3c769340860c068003 0x11840782632623c2dbe4578afc0299a 0x19e8ea30b8e 0x33d1d461 0x67c605a2b5cc89a104e29c071a5) (l 0x2302d78565d09aa25 0x8c0b5e15ac12e889d97935 0x19e8e9c71a1 0xe98c0b456b9911a68d05a8a7302afc9b13426000c0d034 0xcf8c0b2d68ad730634d1a02714e66912003 0x2cb0ca09542008 0x5a2645971ef57e23c59b8d 0x5ea3a8c0b456b991340098b4864) (l 0x33d1d38e 0x71eaf912ad7 0x19f180139a114e00d6b2a92686916ca388568d1c4a93 0x19f180139a114e00d6b2a92686916ca388568d149127 0x67a3a04e68453803 0x2714e008529a5 0x67827004295c4a93 0x19e8e8139a1) (l 0x23a71e669ac06d 0x4b5b2e80d455971 0x33d1d027 0x130d2006894539a5 0x320b680407a2e 0x1b68ea3038d04c0d0b8803064b59ad2a911e16c9b9a5 0x67a3a34200d12b5a 0x679a10066922e03032602622ad3)))
open T8 in private def ml2 : T8 := (n
(n (l 0x19e8e86922724e06cba80541e87e2ea2e 0x33d1d1a1 0x11d46071e098d035a 0x23a71e099f21916b623c59c5d 0x33d1d13601a2cdac99b 0x67a3a 0xcf5b210c698b53268d453803 0x19eb6413b5a) (l 0xcf0060945aa93 0xcf0064d892835 0x15fc6132264818897 0x678030c8896308d26ea2d54b293 0xcf5b209c018a744a5d2309915ae64847a9243ca322e90e 0x678030c86696ba920404d829035 0x272166289807c 0x16ca39524fa1b9127) (l 0xcf71c09c018a7 0x4e64085894 0xde0da8e5b7b88 0x33d6c82700629a308b4 0x67ad904e00c53461518af40d06d 0x19e00e30a921a4af4c8035 0x19ee3813803 0x19e6801380214ea4d1c858) (l 0x476e38138028c229d46834710af45a9918bcdbd1281a 0x270684d0cd224 0xe38138028c21942c83541c600ef102 0x19ee3813c61 0x33dc7027 0x679a014f1855e293 0xafc0180f8c2af04b992 0xce00301e364c98b0) (l 0x476b64ce1a000629c078b44444946c993 0x19ee38018a78c2b5d5e8d2 0x188233404097224 0x19ee38018a7 0xcf57e00c9322555318487ac032264d6bb8d 0x23b00629a30abd31c66c18238 0xe30abd5ae25c9038d 0x66d4d9c6157ab5d4938912e668d80b4) (l 0x19ee3801c61 0x33dc7003 0xcf71d18549abc 0x67b8e526e215e8a7 0x67b8e8c2a4c1906c 0x19ee3a30a93 0x19ee3a308a7 0x1235e60806804) (l 0x33dc7461 0x67b8e 0xcf8c22cc13a93 0xcf8c209c0199a70c644100b5034b3826127 0x71f18401a7316a18431809 0x19f18413a9214e00ccd386 0x33e30827006669c3927 0x67c6116609c7699b) (l 0xcf8c209d490a7004669c30b4 0x38f8c234c93aa7 0x71f1856c19a70c34c2d927 0x1c7c611660245aa8d 0x19f1843219a70e34c2d927 0xcf8c22cc138a7 0x1c7c6104e299c386d 0x19f18459827))
(n (l 0x67c61166a0c3219b 0x19f18459b86 0x1a0d002128 0x33e308b3 0xcf8c2a0d072d459466c07803 0xcf8c200cd08cd 0xcf8c283cb882711ca04019a1 0x19f184320d22e8b38029713420080d935) (l 0xcf8c2e181a0a7 0xcf8c20d053208 0x67c6170c0d05a027 0x33e30b86 0xcf52400c079a1 0x19f18401834 0x67c61 0xcf14e00c13b86) (l 0x679a131e22d54b8b 0x6786400664830b3201225d942d9 0x6783501088cc92d9 0x19e29c01827 0x19e00c0799b41c13141aa6 0x33c53803 0x678a704e68554b8b 0x19e29c0d8d2342e2c9aaa9) (l 0x33c5399b 0x19e29c1393424ee2cda01a 0xa700409c52b33 0x33c53827268e2d111255b20bd54834 0xcf14e09c692a6 0xcf14e09c69127 0x678095b24350f835 0xcf14e09c692d9) (l 0x1a830 0x1a897 0x33c1a8aa 0x2003 0x2d4150ca 0xb64aba2f 0xe3559957 0xd3e2e957) (l 0xd55c971 0x8d41a971 0xd4b894c 0xd4b8c0b 0x6501a971 0xd5aa971 0x108d3 0x33c1a9a1) (l 0x10b03 0x15021 0x314108c8 0x1a015053 0x18c33021 0x16021 0x36c29a11 0x3b446821) (l 0x36c299a3 0x51853 0x33c1aa0f 0x33c1abe5 0x33c1ab2f 0x8ec5a99b 0x6cc1a917 0x8dcbe853))
(n (l 0xaecbe853 0x2d5b8a09 0x2d56aa09 0xaf4c587d 0x1115649c5 0xd5679df 0x2d62cb29 0xe245aa8d) (l 0x6c486821 0xafccd8b5 0xd4ef9ba 0xd4efc21 0xd4efb6b 0x59c1096a 0x1185bea49 0xd5c1a63) (l 0xd61ca63 0xd629aff 0x2784a 0x66c5a96a 0x1780b053 0x36c298c8 0x3a43e8c8 0xba821) (l 0x2d5049d8 0x10bb9 0x10a67 0x109e3 0x5b01e00c478ce 0xa601e00e2cb2f 0x14ce35092bf14a8262f8b1 0x29807803) (l 0x14cb64678a5 0x532d919e0cd19034 0x14c03d6c8cf 0xcd079a1476dc402a63 0x1eb649905906683cd08261463b0cda3b 0x298078ce06a3b16a971 0x19b7147698c029a1 0x5b20d451a13) (l 0x12b646703511a238f11df 0x329020123781a82752c87dc7460 0x532d919c0d434b8f 0x14c40807ad9 0x2996c08f1480d457971 0x5300f5b009851a13 0x14cb6047a1271b0985299a 0x531af01eb601305271a77e30426) (l 0x1c782611e849c6c61 0x14cb606f06910ae36300ce 0x2988100f 0x29801827362b61c6c6019e1b4c019a 0x5300304e6c56c38d8c033c3699b 0xca6bd50b8d19c66812808 0x6b61c68de06a20ccd809 0x150ad80d8a9c04234) (l 0xa620409d6c38d 0xa6006e3e30809424ed0ef2d4 0x14c40813ad8 0x1a9a141e8edb8a63 0x531025b2e301a808 0x6024b81a5 0x14c40813b8c 0x2996c86d))
(n (l 0x14c00d6c80919c378b82fe11628c6db8f 0x14c40813809 0x2988102719ce38d22b9 0x29881027 0x14c40867ad9 0x1d80321ee36229b1412025979a0 0x5310219e024d01c5 0x14c8eccd92965cdb91c38b) (l 0x2a921e4dc1aad8 0x53102 0x60d0180ce 0x14c00d1d98e71ee34d000921eb01662a3 0xa60063491d98e57e33c0490f14242622a09 0xa60063491d98e57e0d01806c 0x5520c487ad919e651c5c59 0x2e2298018ec) (l 0x298b8803 0x14c1b51cb6e 0x14c0081a10e 0x40c0110f336afd1d8cf 0x5300206866c762bf 0x298b8834 0x298b890f 0x53171) (l 0x14c64d5f05331cdc51b38c 0x2986723a8c2691ad38f 0x298521a31da238c7abf71087169a62 0x531835b266c29940056989c5a1d 0x2996c99b8c06954b008 0x2986723a 0x14c3381aad704e14d1c821 0x14c320341301d2140eb00f) (l 0xa619c6681aad7 0x476b58d09ae 0x818353426bc5aabf0124811cb8d 0x530ce3340d41390c 0x2986719a 0x530ce 0xa657e00cd7034 0xa6) (l 0xde 0xec 0x65 0x35e5c081826 0x1af06a6908182757e0090906219888e30a1d6e48d4b723a 0xd78352060096cad50c46846646143adc8dab8c41e8d51d820 0x5d15f8090c46856bad3438291c123a 0x6bc828095b28ec65021) (l 0x6bc1a97420609d5f8025b2188d0b8e5aeb4d0e0a4 0x17011c80160020521109c4224 0x7146bc1a970206afc012d9 0xaa41aabf71e8ecd08cb 0x1c7a97 0xe295fb8f34249d67460 0xd7835206afc01b8d 0xe28d797020aafc01b8f8c26d51d821) (l 0x6bc82abf006e31c7021 0x1c51af06a5c081abf 0x17057c038101ef5fc331c7460 0xaa4b80e771a00cd0aa304118559224 0x170040894fea34 0x38a2e04155f02101015d6b460 0xaa4b81051d200cd0bb805a02153ad6470d6230ab8 0x17420b1855b1665ac292072d9))
(n (l 0xd79031d209dc68eb0040815c8c4 0x2e8af819c6054eae46712718c3156c96d 0x38a35e0d4b8103 0x2e03ac078ce3422156b02b7d118493a34 0x7140d4b82be01203c622b8 0x348af80100f18899813a2571e88d1aad9 0x1680f9e3 0x132350b407dc7ad9) (l 0x1680fbb9 0x7145c150abe00403c624612d85a96c85a 0xaf8078c534209c0f96c 0x7140d4b82be01203c62c61 0x1a97457c024078c58c0a9c9a027 0x1c50352e04095f002 0x5525c15f00318b184103b43bcb591a921 0xc42080f0a4) (l 0x15497471a3ac018c4119185dc020 0xd401bb9 0x6915f00310413451b023c4e3d0096a 0x38a06a5c0812be 0x6bd5f8c460518131105 0xd783518899815b027d0848d88eb8c000807b8c 0xc404318007b8d0b28e518a0e 0xc40431810e80f71a63052082) (l 0xd7abf18808630b8d 0x1aabf0431849280f4745a1baa23 0x718af1110a0 0xe28d78352e0310108eb 0x348f102b604290c62d58b2e349101f71e03d182d8 0x219a457e310cf92e03683c07b8d 0x3114980f52d1843b9e3 0x2bf1880815380f71f18428077) (l 0x6a6915f8c401267c5a14525c12c2681b1b683da3ad94251851185a 0x15f8c404003d6c859 0x38a35e0d4b80c4 0xaa4d78352e0afc628204cc29007c60 0xd20c50409985200f0c4e316ca3b 0xe28d78352e0081330a4 0x57e081330a58c2b65090034c4ed0508e733c87cd09b5 0x57e081330a58c2b6509003214989da0a11ce6790f9a1) (l 0xe28d78352e008133461 0x1aabf474025c6803 0x5520d55f8a58c06791db8d8a46d49a9a1 0x14ae34012c1 0x8c0a9d7f02643e2300f224 0x1af770788158d26051800f8cb01e6814212271a2142d8ce 0xd7835204afc6282121d18153809 0x2e26551a19a) (l 0x1548352e31856c974 0xe28d7835 0x342e833931a34 0xd0b89a419cae51aa125808ec13032 0x17124ea9da3ab946ab0063033 0x9a06d09803 0x40680daa13 0x1a46000468150823324dd02cabc) (l 0xe28d7971 0x1c51af24e008cd46057ee3d1c2d8 0x11a927476e3cdaad9 0x80079b50c43386518e 0x7146bc938778c2e3c650c7 0x38a35e49c0119a 0x61340db03 0xe28d7927))
(n (l 0x68a8413aa719ecc8268d20662391ca0e 0x1c51af 0x1ae01249a30992 0x1ae24f184c90a4 0x6ba3085a01e32dc69a0 0x1c5002 0x1c5460 0x38a) (l 0x1c3a67 0x2c1 0x38c 0x49b40b4b5c82821 0xb431419ad1712a4cd08cb 0x24da1ed5ae314674605a23280799f 0x24da1ed5ae080674605a26846500f 0x3480816988e8c26848b40a) (l 0x508585ae081c7c61 0x368b5dc7b8719c4d4f1026 0x24d0803768afa2eb5b 0x6d02d2d771e33c0d934 0x93681696ba1c 0x126d02d2d7 0x24e33c07827 0xcd1940368e01318e00aca11a1d7) (l 0x5b2169c7c4519e06c1308f 0x242c22506a09c9a971 0x26483847026 0x1b419e8e09908e 0x6d02d80e 0x49b4 0x25c7826 0x904e33954b038b0ae4749af476b5106a12) (l 0x213c2a 0x1c792719caa62f07c24888c07453 0x4e3395593211a3ae29aff 0x271a44981a820 0x971e348932a910a0d46723b 0x38f04e2396ba0014a4d45e9a119c0d41899f22c0adae00f 0x25c78c6 0x971e339ad80f) (l 0x12e3c671a0 0x4b8f19cd6d54935 0x12e3c6735b 0x4b8f 0x2413aa834803e30821 0x4b2e 0x2401026 0x2401034) (l 0x904e894d219f 0x12009128a0 0x4802 0x9 0xf 0x2 0xcf 0xa5) (l 0x34 0x2a8 0x20 0x175 0x303 0x285 0x1a5 0x131))
(n (l 0x35a 0x19b 0x1c72ca 0x6855f8c9 0x1658a2 0x748c8 0x512a1 0xb64d038f) (l 0x6bd5f903 0x2bf 0x1a0 0x192 0xc8 0x23b 0 0) z z z z z z)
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
(n (l 0x92c0871be2b0408c33881ab15822fc1abd088109979422ec316411e867a0c826a168952835833041dcf8bb10083c952404d89a941204165e12543b0960132350842344f1666984b0a513a1a0b965029aa040040e0406c08b204e5a61784f82119ceddd008f3a0bb4b04e7f48317746505a09a87a25433d08b702c80b227e2276 0x3c20061f1545196008d38601dc5149f1408ba60e60236c087c3012e2269124086c01781801143ac10333eba88d43163afa9c5dd0261dee824451c235c234c450c233ce07b75d128465a885697f563930d687845e02e2340edac206b8a8754326b03509408c750abea164b101d3ea164b101d34c6045300e0127acc10b84f4f 0xe08b19472d79022b6c283bd824e892a350d58ac451180f0f3020c8070455cef0113823b1211cea11385d18810b84f4f92a2d18435f0c93bb94df35b1af288a988a78d2d6ac47191244200c6c086c5c7f6153d850223098fb0452d61818250237cd61124356443604fa2d7d0c40a1c19f65808f9a29337cd6bc8eedfe5fc6e3 0x26011db654a579a76969878237385fa623cc68a0466b4b21bec3449608b19472d79022b6c283bda60ffd7f8364564019f3c1b2ac18420f0030fb948aa41051e023983e8816daf4a9040c1237d9260e4426e08ef518220d6363408bc091ab205e874fb27f889200bf64564094018b4b04bdf5547a2d0396b04a363423ac08bc09 0xf92a2d08ff074a3900667ac10122e7146a45116894df35b1d04b04738455228883820642a077145366545219becc2d5ea47823f06affd669824f6530648430023edcd0cc1a4847b9f3529ec7462a2506be950505422d4008cdb2240f5d56964378c5807eac8261ad0f6d701669c11b1a48f040c8540ee28a6cca8a4337fd81b0 0x4f9240980e27a4c01e6c483a8b479049610c72c02064d3136032ef3624b43f001cd8df3529ec7462303f67544a048613d11c822091ab1588a2041e0956982d07106050c82235640bed28123b6843012e004e4a2934240cb430450e9e0001bb3008fca4790503d75181e060357879cf01c0c8d892d0fc1492039b1ecea894090c 0xed320939441605804b600881dad5b5d15a6499f80b26b7dd0d583014523004ae7e13ee8485b54390801b1e0c881a90436b8230a00253084390dd723202d107910a717b428a5dd210168bd234d484049e26b9b02909922c13504a8034620076113f604e81139aa7e8450132fc82906360bec59fda97d427f64f6e944456d36116 0x4522a8e2091709c91654aa10c06f12269b0b57924e09461005bd4026a391d01ae02470a2a426a845d22c8ce0443551a8832046010cf7e8ee2ca0da65a9c121e22be00367134c04e92a59c3c876198199ee567902a6a024c229803cd82fb063736035f19f63169943bc161c4a2682d8c2c415825b0044c1b6214960804be9b033) (l 0x97c54bac18091450443d013a24a2c9237707828a3958cde78018302802710c02135cd8d407902a6a024c4e1e48b1b6304be1e87f02c0a6a0accf4096c0105254974b29c0c0204ce04c6038510b06e01e0d5bf28d641601e278c28770a6040b40007eda97f4660e20443d013a20a46bf27800ced48f00afa9182f8812bb060301 0xe660927db50f44cafe84e467a23500442e1609ada804d4e56993826b2ee832093c67f833b119ca1d89277d86b9716996a70514bba908093d8976435422e9164670221aa8d441900208be11b9599ee248c59eacd8d0216133b622350a4848f80226012367c56080eb11bc274952ce1e43b0cc202c13333c9ae6c025528c1ca3f0 0x6103c1ab7e51ac81e278c28770a6040b4000799832dc5241608d4110f404e8a291bb83c14528a401068710c0472bd40f8a70b125e03824ac097a6034160810f65401072c8d41908d4647da038805c3f149648b381099775b1858a0909c448586c14570568c20f7708b8a482c1b8078356fca3590580789e30a1dc298102d0001 0xe484e107b8a9fd6a0049c9009aadac535b1c901286331d18502223127e9b145609ecdcfee081a41599eb6f424edb5a126e18b7ceeac02c43f9a349b34d2609274359627c17fc013b8139813791946c2db911e9cc1aca9946ba080fdae58fd2deb126617053053400791a802285336d745601088e50380b5891a82c0041495a4a 0xc8f619028b27c9fd0a687ad417050ea75538919706b641cd8a2bdc5027b1b288b7a02c860943024e89acc278c2add909470aa8141823fd26a69809d2f0b5604a82854da46d067a230422d6b40f82dd10dcb5119ba5b7589c109cb1844d5020007ba0b0b1c4e5baad30e56fea7886c2dd10a8858f428c1adcd027f3f891b48c3e 0x3fa163c0070536a4dfe525377551abcd0ac4a9aa24253cb3272444a851b4890481b920ba454085854fa289ac29e4ffae904f014b81498c3f080206c00f0ff6252c2bad596a10a7f0b5809b0a89e74836930684ff9a8961fd4bc27886c21516e48da42ba9c82c7826f1173009b5a82b20fb7390da4b318340a3c27f800fb1bfc8 0x96a0dc8cdd2dbac5170814ca7ed54a96c3f4b7ad8742e3785682a44bfa8cdd2dbac4e30896c040430163c94a39283e29a04bfe918f2414d213514614ab6b6dfca6001eff29b145664789cb4c395f4815d6ac429fc2d630a89e748369306986427fa589a8fea04de0fb6bc2598c1a051e13fde21b08544c1adcd6e48da42ba9c9 0x5dda005463980a7c02ec9055220a55b0471088e2128054fa052ed60ffae2b2881028e08581ef4d214d198e5300379edc91942ca7c154c86e2369d2c42c4e1b0a9a5416255ce613a1ac8e6029f5a0b61bbaa4e80427014591b551aa7d6b04eb288102804c225b01010c2b7e2729946ba080fda5b0fd2deb61d0b8de15a0a912fe) (l 0xb00b2cfe68d226b18c4468f9b0c0a430b7112c15783027c199bbaa4e0353a3790b81612411f42b203415627a0788f2fa8036df3bda05568091440808e0534257da60a6395bc4dd5f520148e01538dc4256ce9de96f285a4c4a801145bc8475125ed90db410142e0631088bba241cc9b1481c3682d81cc0a50c65192082956c00 0xa6fc84823a9884212a85682a3149cc79154228f625ac702ff045ec2102027ca4c68db6ef4804b3aa856804227c93014aecdb4207e15281179987bea575c4af8a2d8f589a851f4851be8b22a6b97be24f9680e60a69020a50c6118e02605184a84b18ccf01b6272321ca669872bdc50a6812f0eb056604f682b33d6de862df3ba 0x25a44830737174489029206f76801a09036b1cb01f625bc0afc19629502815d815bb963540808e0d6411c3070a3795b437110c47d0ac0ab36d09e81e7d40c9b5c04b7b40aad02a2881011c6183851bcada1b888623e8560559b684f40f3ea006e2378d3b629054843022deb17089b342937bea8bbfa2448b4152210c5240dec1 0x36b341702814985844f1865d213e14bb241408df12f598ce0d052549691a7980e6c301bce58b63804d502040c93c09773f48d742e37f54ca93854292264a4b1086e08bfa06431a78930356c037399680b202af09730204f814a38cf624089143809814612aa4b54cd0408bca6ff213d0acfa819056e6296f58b82182c0200d5e 0xe43976d3fe10c47d0ac0ab13d03c605055ffd625fc0f3ea23880931488c3843022de121812b00bc1a1b588cf8700289883b12f66e5d7b413a04c6241375c442ff088a5613a1296495207fad0f85d58059651a44d621a0ce7905862ab0c8011245fc29213cd5809fd4da46155288c1bf86acb580984689e30c844fe90096e5ca3 0x44c40b182c774c059e5480b2dd42aa4e7298423783c80d58c721f505835400ae044ba9d118b0b847d5b8e0d1b5c0849932ce697012130e815084a22388116183851bcada1b888623e8560559b684f40f05a5f50037940a902a42930fa82e5834e0b31ff7ac5c6f0adc0983530807d82c7704ba62a6e430c1c28db42e24c5508d 0xb7c556190025d5805a051a44d7360420f01a3f2b085b405b6810265cc13087fc63531890e520bcc9ae6c6b494d2c12b60a940284c9b1202d740284c79e21fce35ec1a61c49952838c4c5b5c457ec5a460464c0b4c13aa39f50223c7d53854100b2f844430200d5e25a448307ff8463c0d05802530b697032dec02a2d23ea700 0x2f89c305d624902d73f280042b212c6bd90c4a161ca51ff0580e5be498054ba145cdad165011bac4301bc8631689240b9c267c1963902eb55a858300bfe2f8a7452ea95583142266c0c05141eec43199f5a1f0160c720d00b4dc3a49d119755891815405cee190905f160c06028a6010baaab54ba45952a85c40b8cdd621a0de) (l 0x3c42070394f93929819c0c00e38849f0104e4a60673815be2469237e0eee8292a0496048b0438c7aeb80d15df8216d3fe56096c72c218e618f42c093494a6087a29acb609af7ec05e69c893e8a0177973135610b7af2af591b04eb0269c8a18140104e2838c41d831e099d3a1c80b886ac233a3844e41d0002e268ced7572e11 0x5415a9ccd37fd09b76a01353684e801e2582ef530e2119c4f8083a45368a33d8902d41496f40d320c4d984e48637f4b60a81bc4c8270dc3fc90e520321dff42104d44a21c1417a60067450c0ad580cb919b2fe9f05b820737f560878c5be64d7b7a056682b203cc306869df518fe036cd6429a33d0246375601691fcd1a53629 0xc34001e2540e8284dcf82f709bf1e800f4c04e9b41466d2ac94085eb4751a0b503108a340de92d13bfaaa9304938540c2524a4b3709e36d502248304132e6357f805b64a931299046e1195b72609130c25243cc30736109bb3980a922635647a8bbe004c420a9254a042640a9408801310ab14a9b92028b549db250586589cb7 0x81817f900134e8e703ee99c09c3119f0b0430697cb2b04b61294e6059489db46e5e0848a181443023043f60d5b6805e613969805be7c109007b62920a940805f64751a0b503108a31b8671660508d0502003351020a6cbc2fe9ab0de702b1412a814392b46129a2a5e01b6818b7cc9af6f5b8282ba4b20d03f139322b894c996 0xe3b1b76206c40d9e1b3bf7fd66ba13a6139e7a93b1875051721a017905a82c42a2a704badcd1401396c1871200815e35930818384c12e9840686ebd48e41274396392275aa4783963924e85856aab4504a34b601373f562e2d230e29154138ea590067023ce296a8259101f8322056686cdb9594db86b10c9ae6c0a284823481 0x76e0ae0acadd9efb2b36566c72d8e5b1cb60fec41d883b0f361e6c17d82fb05f67b6cabd9ebb1c7638ec71d831b11761eec3dd955b071408d889b1136226c1cd839b07376976961f6c3ed87fb0ff6386ca9d951b2a3637ec0a51bf604ab95b95b95e25e259e9b1aba0b29f653eca1d9e7b3cb621ec43d8ddbe48ddbe08ddbdc9 0x610ec76d8edb1db65cecb9d837b06f60deca4d80db2e365c6cb7d96fb2db65b6cfed9fbb3f367dec68d8d1b2d765aecb4d9f5bfabfabfab1d7659ecb3d841b083633ec3bddb5db5db5935935835b13d474d89ca0f6c4d5a2b1314b2d965b1294a3d9f3ba4ba4b2c76586c73d8e7b6eb6eb6eb11b6236cafd876a7c6c3a52bb65 0xac88f388f188ef88ed811788eb88e9a8b4473c472db8a238e11de12fea0111c302eb11bf11bb54888db84c784c588d988d7b72446ac469c468c8fa05867dd13ca4ea938a4da934a4ca930a4ba92ca4aa928a492922a48291ea47291ab01775775775624ed01d891b1236806cffd88fb11f60eec1dd83bb1df63bec77d975b2eb) (l 0xe1246050e127edf519e88d449dc22dc49cc49bc098c49ac499c498c497c496c495c25cc494c493c492c491c27a058e1206118e2486247e2476246e11ae2466245e2456244e11d62446243e2436242ee213e4b844484c483c482c22fc481d3fa240605e612f61346a5552e846188ff88fd84e447dc47ccfca138ea5911ef11eb1 0x131b13171313130f130b51289838981897f8121810b897d897b8979813389778975897384798971b6544b7c4b6c0a6c4b5c4b4c23ed452259e259613ae258e2586257e2576256edf102af12b312af12ab027f12a7091f6e08951894f894d8159894b8949849b849784959f144a3c4a2d3620a4243cbba250e250624fe24f6128 0x7b627ae27a6279e2796278e2786277e2776276e2766275e2756274e2746273e11eedcd139b13971393138f138b09db13871383137f0927137b13771373136f136b136713632c0bf509af89ad95d560502ef02df13571353134f134b134713436ba899f8469899d9f344cdc08fdaf24691333132f132b132713230963131f08e7 0xbe28b628ae5ed025352081138274092c514da60a278a258a238a218a1f8a1d8a1b817f818384e5b8a450cc50bc50acbc2129e135e284eaa15a02846283e459141b09df14171413140f140b3e08a0384838a0189ff89fd97c44fdc4fcd4e2ddd095313ef0913316a4facc5293e7312a4f8cc42896730ea4f7cc32893b0a498452 0x43c542c541c540db1229fe29f629ee11fe29e60426d8d08df14ef6c281158a758a738a718a6f8a6d8a6b8a698a678da4532cc427fd14c714c314bf14bb14b714b353484db8a578a55b501a0810784d4529c528c527c526db22292e2926291e291614560cc1143a290e290628fe28f628ee28e628de28d6053e12ee28ce28c628 0x177567d09ac514a97846f194653aac4a0170ba942a73ab058e7022fe68f0e352b0c31324b583aad9200566d41c5b78565c564c563c562c561c22ec560c55fc55ec55dc55cc55bd4722ad62ace2ac62abe2ab62aae11962aa62a9ea09154b15473fc8aa18a9f980454ec09ac54dc54cc54bc54ac549c548c547c546c545c544c5 0x7bd4007b934061e0bdede124228af7e45f466103c52ca0a4c07807e71a4b109eb08c7dd402a397132d6c91e41483c52088808c13ce5a5f22fa33081e2965052060e13c612b759aad524e8aa5589c8030b4a44614aa40b6c2072f5444ca106eb648f38b582017f9807880003d45c04abdab784908a030309014c4eb95df07770 0x1c4f461fe0302f8b60418193dfe530905a1791a47dd001e563060be878d806116c135ed158c184ca391c6a11365519244c26eba7962c391175897b13e611b628fd3c8e44c1a0ff68530609df159f02c300de230acd82d5c62b81c5213b6c18ffaa32818982d5d82e009ef2283d047a203c0070f0610da5917132921503cc02da) (l 0x2b81af114308948db1c85c4478516d728a2e4d0e458a3cac237e010c16de12422901704783aa0fab38aaf7adcb4824b510854dfd50636265134829078ff19164ca3080c5c1e228414af2e2629ef4917b501a95a35bc228682b7514270338a791318075ed2f48d35796181402bce056990ac6258c013eec18a006acaa53c0c113 0x8b62ebdb0c8be8c5b503141e504106ad8106064f07d403f14c134c9c7213fdfc40129407fd4e2418aa6428072a390f621f783144018165588ca8c425918eda820a4d0e4523fe22244a012bd846d126569c1a0e5430211951809b96b6181e228702b30c4ff84fd9b64b5b0c0f050046444918012c45884a7211e062a0f2c4ca17 0xf2b64e452644a9244b7212250095fc51101270c5442554dc12c501b22fa338b4ad4ad59b473916b85c82241242a5022206810943150096095116560a01ca9ec53c14060c1c82a7890a9400095fc5110127ae101aa1a031510953243fe8dbb00e062db00400c7d05a34d7466904629ca007f1e973a8c105133677f9c601a09b0 0xf0a2ce658a3db2040a167856819fe681100dc21507d5c752484508c647d7018185380b823d865577f9a0448c647d70532b099020510921025414a040aeb96423d510040a432aa6e4a26d072ab0ca6528b3e3a7ae0a54aac8a0170ca946acf29d2ac1639c0cbf9826d841e8835e902e2c1834d41c84352b5e15df8e431b9584c8 0xa65ba8a30bc4449148cb6107a9c84228baae19c7b020c0c9e010254375081762445ae67322154c870bd056883508541f5199ce551e761b2900a7aa902a990ac3baa27b994a01fc04a56cc4c7c50a8f09a1ccac325ac4257756c355041abd4b11124596b1a8c30d359c9ccabd68f22857b565ad8605cae06bc611291b6390b888 0x532dd453555fc5110adb86a420a01534804a9c5831f0327028b372fc9ab61ac04353614e2455172040a30f8a0b028f6c20f53908451755c338f60418193c02281c1ba920a991854b12cc6efaae60d29cc885587ff16158064e8411a41a96c0a01b0a720aa2e464d03236b0ae1013be4972083402704a2682eaaa0a962a5aa422 0xc1182cdb0502b6c54ac2647c148b5845530b611560e0d858304129beb6c0d858804128c8191c5053906c2db0655114a56ec110304151625019c3752194107289b84a890896a908b4f1725c8280ca23895528ce70f03536941bac20b603646c143002064d03236b0ae1013b0656107f9041a013a784d050795054b152d578b211 0x5a89d2b1320752484505320db252b14e853357f360b1cc1014ca28ba147795ba10cb092391caa18bd4a53081e0e2d2f547553b53a1626086c560817058156261cea5603c1242284600adb252914aa500b32d4ea560b1cff32590d820d7ac5c0b81af114308948db1c85c44787329242ddf9a04403707d5c257114ac14593483) (l 0xa59422d6422263503c184c2c7adde54153b94fd5603c30476a9f43c5582c731e761f2b6838d4197b32c61508856fd0ea8048c4a83b14fc5659120a30a6550be85f53403202210ea432b7484929aa412a52a12af645c817a179230b2815fb2892054c97954317f28a420e611af646512e41a817a0052a83081e12751426017d3 0x2c517230dc2544843f978f41f2b2a8d06c80884625418482d1348d20d423148b530905a1791a4550506c9a12a8135a7eab58c0e350f2956a27b84eaac28cceababdca41bdaadbaa1416948b584d1a44b90a171ce82f473222d48d52b86ae5214097c5f44d0e41c0a61027556155355a5c2850089ca1fa9a4bf9d3060c51f0a15 0xc94af51cdf255ad60750ad71ae9c15879d48e50b15c02690783082729c6a7209a1240095010d1e466a15a968ad4a9e0a7d0f4560b1cdaa56d017a39911aa47a8a23428bb02aaa0cfc0a3d72819d8e64982143e13dc5f40cdc286c18a18d49c5065e0666e4b22d4e554bd1a01f02ca880a18ae5925e89c4571c2ca938a419369d 0xf452a9062269130aa53c898af3b00f31ec006860136180ac52b0dea9442e52c9844456d001f96ead62a82e16a9258ac102f8ae278c5be6b928059e6a81a9b0a7d0f7560b1ce1456b54f3699a451596af89d7f32c56bb5503985cba1a14634572c289ca01720c4818ba9e07ca6117a55bad90802ba4162a0be8987840985ce03 0xed4b35bad90802705749f750b94037d80cba0f09138b30ea4f451466a895e2062eae9450b901e15053d1451791e184425845440584d6de11414c88426ace29e2bcf130f450950648d056ea284e06714f226300f796a00cc76181e1229900ae28710157a469a0136180ac52b0647c66573c172e25840f07285e93b5b28c31221e 0x76a3d6cf45ec1cd2069e2713f4a8c2bd435ac1ca17a26d034b594618026ee023c24562a6a8068e3d0fc2dc0b8b2696280f155a4c551830801be20134248af7906116b158070b5442290b950a59424546a104e35d812119741e122717a951d4f45e65368f51aa88a0f888ada003f6513309720d40bd0bc9185942b0dea9442e54 0xf55daa81cf2013d4073ab9c56f17a53c04052bae181c4458355861582113c004dd240636e8d1e200109611584d49a5bc229cda9d96f19a4681000076413450080064507a9d8596b1819e0d4c610a815d30f7b06b249e4c4f0ecc32436fb58afa2c12a17bb32aa202633acdbd527505ca16a8cce4138d760184a488987848985a 0xb19a4089f51a552f4461104a8908337becab7ac16a39b4c51596afa8d566bb1055003f1ac02411ed06da0bbf4d1ac12bf29e5127d0f9560b1ce1653d55af52e54b157cd74500b8a57f32cd4014284c02fa78a98a26831ed022a888a502c38b5f206b613bce654bd5666107c4668993aaba08c220908680020d3c0d5c34af30b9) (l 0xa2170955432899747161e2e0454661324819f7e96e05c5934b14078aad266a8c18400de0120dbf5145d78124a8d08caaf785ea316d1cf2144e83d59a55d244cc2e28765d4989e1d9f4680042585549a5bc229b21400c8a0f53b0b2d63033c2219265d240813579e336fd41a983218285ebda0614512b2cabe4576c0d6c2779d8 0xdd40c06009d64820cb817ab78c230a1417528da755a95d7540dc13818a60997aa016316f9c5abf996ead8ab60af7a864f63704a941057eba04a4f836336fe0d7c4e2e6902009364f7836336fe0d7cc9aed8da79283a08e2958a19a868a09976a0606c138b9a48c3b057a86d584142f56501a589b41828a4a272ab2e8e2c3c1ec 0x2e018590beac2402bd8293205485506684b501f6e328060e2c0495a8603d8142a60a61326044d542169833681c3bcb01184a08022796e067f806fca843b527c22881b8186bcca6d1d183bc309422881b83784fbe055c700e06143e6dde63406cef0984a11440dc1f9504106a146ed8106064f60b1d54765507c5176d1002ff88 0xcc7c160f55cd4a31754344e42aa5e30ad301bf7232869e6b2803e69aa00a5451f8a37fd503737d48c15e300fe1baae8afe2af2afd2dac7b54aef80ff6c55b45071c05f5cdb357c946257a8457b500b8c17f32e94c02985d940c22c09d57155307b0f20831a72cbf3d0a34e1e2a1f4c2721b8b11a836b2e2adbb8380a10a3b00 0x70523099a45861aa9eaedabbcb0962e286be2c3927eaead860ddc1a7977b07199eb811a1797a245b1162f0a1aa54ca551794e840d06e1b8b991952640cd15eb15e742ea6a0bca99a7794a5554018033499236941419b9fdf958681b9884f06de6451d5e34ccc3006693246d28283373fbf2b0d0373036f63487837799592aa9a 0xa82a662bbaa49ba581b161b5d22148616060a99cb99530cc556bc1bd97475c8786529a601a3010d25302e2836a4fa865787123c4161520d306942950ad69816c331458f1c148c186aa7a979b28bc75d935e69aa00308b02952d86008c1a6a603755400605236293cba44ce21486eb9ca2878652c30825d9a601ae8d180fe8960 0x4614c06ea06052bba86ae30a898a5b0981460984b731890585480695b44dc3d033a852a15a96cb111d0e950a47264c699932b3ab05c628dde33aac458d030195e66185521740c0a75789c3c033d914c9f5c4cd0b88f4410fd857bc4a0e941a2049c61570c4c5a8c5c5301432cc3502b63aec9af2bf7232917e460bcd945e2c3 0x670ed41c19f3f2297a641e01c19f3f0b10a530a4f1d5e292ccafafce83ed132e16a615f343682c42603c09bb78e32e2a146667837f20fe698a083954601e1c3700738a82e23d04a00c025e1c28061d29c7518baa5da960a97ae34b11154a7419d50320c199181430b9afae195ae81714103ab77833a8048c2668c3576d5de530))
(n (l 0x5198b4bf5281c798df2415cc58a8585a508df50b7b526ab1ce49a8346756962c8a0d003a580e0cf9fac8a2cb846b4c001fe49c62ea781433098a1eaac30534cc0500b6e55b756e95f854d142f50c54bc5071614a61496657e2b75c145803870a57331ec121c43928989e8431445451180e482f4e8507c380d03c74c88b50e950 0xfc3a913a50718cdec121c563213005edc7521811659d344022005f140ba83e5198b4bbbab61832ec133ad9e44f21302bab150261d489d286090e2b1909802f6e3a90c08b2cf3180611a808982438ac64262c32191328ac02f69dab8ea116099d6cf227909815d58a8130eab0d13b18c7a86d596f5cc03011046a2cfe28899537 0xa50287911aa47a837f20fe260021f287aa333c3e82150b954c4d526880357754a050f239d11aa47a8041bf907f0f949054a1752ad20e5d157f5089f449a834e4eb844b17515f731be337846b4c001fb80a42c3e82154d51ceaa607cb4b01a05c80350b12c8a9a217d44c43c83d51602ba37159e4c10586758393331e4f213015 0x6b70d827f8aa09721c457fdb31e815fb550205dbe002e7403150c043248745b155d1452d87b570d5f56084a2e65509054945829408d90be0d22755255a75577db4352b84003175064a49860a06066f008c0aa32d8295cd3551892582500b8dd7f33055ba56e15bb57e54d29da8462658995375198b4b8089b47240344b1750be 0xe654c67d58ea1e449a8f6a4901d3907f4b955f583d41d183374d105cae040c83c37c7abd78302b683d02cb92828136c83d49271e873060302e218ea5b2818207cb018e833a83150c09a20b975481cfae04dcd79d803c1409b66e7060737ab060302e2414a4a15f5a60e198ea5b2864a06001f101582039b7f8675414a4a15f5a 0xb8e17f33095bb510540c3c6a710c0a022045ba972a300bd54d90c88884ec14d79c40212e75a8e00a67069fd620cbc405ee1b303003b303af03ab745f568884f87a93b053598c040c40e57ac0c03ab7fd4b32dd43c0a631ce8135a7d82c73060a9b06c1a805c70bf9984adda882ae7287ea71005e1955b94022c052fa2bf0fd6 0x65ed60537bac41978b0b21080b732a675c81dd8055ee8701ac0c01190e2c542dd49a473a04d69f3483502e44c214d6da51080ed4620a6a1caa5ab9a0c0076e2ccb75dcc3c0a631ce8130c0a022045ba972a300bd54d90c88887709d829af388040c4eb51c04dd0a67069fd620cbc405739582d6970fd6e2190a01b8e60c18350 0xd899005542b645a8a6692b8ca51876b2a049534548c42a847506d68317a45368a32c162c9d82705619558948403c068430580ae8e35210b72c632de581c2c1135b95521e974e59281e034218cb3f5e998f0a3c044152cf07fd456250a39283c14e60596077e81140400509d9100780d02ad702e0ac526a9012eb935814deeb10) (l 0xc50a0f1cd605859084c5b99533ae40eeddd0e008c8a16e659085833e81e18a0528511418fc1152694541a8143be5944d22f6a5903026abdea333c4aabd2b90a09798606571d5a2c7a8c5805be681c88a6a2fe6672d94e682528a08b3230612888a12a0a50bca9f053d810526dbb8faa90053ba58538106008d36857f96141a73 0xda043029062cb8b035542a5cca9966a2c1e14fe481d70de5b31093e9c2b2d0087c96ca40b38c4a302f78255147dd093730d551615202e528d0373ab20ce05088b1ac1caba08c3bc815404a044c5227d070a08285cb551aa368088b1ac1ca2cf9aea6ca8184700f1c101ee57b1403f161d928afc4c5b995319f450a27d7b14afa 0x472c2e343d107544bd6a003cb766b1c032b10a2c879a8cc2c2662541b704014a4950e018c2544c0a34302c3125480b9568525116462551607aa1fabe0a702998f8910c2d0a2c0b2312a172d484581eacf0260756f829c0a3739aea6ca974a0cb8063322c9d70de5b31093e9c2b2d154ec9a58141064a2253655732e9462500 0x3ac90b250e6aa47562a1c9caa58587c9ba188cb05636ca08faa7b321c4df0303044e50a8303d76758ce80476c07a6e6b1d94306cc92043170008b250aab260e60ade1f280ea3904c0752201801e7a484984756225fe3036d9569738c6232c0f543f513ee28d3224286614ca53ae3c2c3612fc7859316a3b3495318a81fb1aa2b 0xc8c95120618a701aabbfd322754a14af2c50a02a345192a4c2076e4b513ebb99ce80755eb575d530746023d6c58ab30d6225f8c4c512d45301d4981c67b14a1304c88db87aaa9881b023e265441d500308097a8cde83a833f002b8aae42809eb9283c1993f0635561ea9305c54532212980ea719ec5284c03e54c88db860d980 0x13cc77d467f5c941a32ce8628c83c145b4430bc51fd7b640d26a13c3c14954ce20112b8eb1a8c861d4c07a987528345c96940d8a98b1aabea320055082857e3abf6a801f489672069d726a0c6a7524b04c0a33001eab14a0338c6a14ac782a2c81bb14a2bae904f3b44037b0c8d2fb28eacfcc0db655a5c73419c73d931f29ef 0x6bf708615dba1482cb8e0104c48c098bf1ca8551a71da50cd1bca8df9803a50cee1eab14b0faa0ea033cc5541803a50c807be23026280aa28512d4e74ba169f01bcf3560cb11802788d1a58b044fb44782bbeb11a160898d816d2c6a3201bd8677a584306c2c6a3230e3389e2507b62f147f5ed94d42784aa011457e431875ed 0x4f559e6a6018c56294a30f54cf73a506580ebc2a00d098a02a8a144b539d2d3f2a07333fc640642347009e0fca962d61ec13899188501d7b44f30f553cd5df519fc981ec685312a593b04c1962b0d0a244589d4d2225fe9dba199195b26330f6312b350429f053d88c504149b6ee31a8e028c02ff8d3200ea7aa9e6b0aa09b63) (l 0xad59e03eb73a8b1baa0634ecd0337442a154eeaf66aa003cb1aea6ca963377006ceedd0c2826d941eed2bb6a28bda08165c700ca962f0206e131ea8262804c9523025a8a668a321cf551cd2259c8ea40d27e00ea3eed0bd9bc9a3567a89503e749c2196724891223a9534198991c8546df1e34492003e30c6a30294492c1300 0x9153ed4226658c4084f32a1ca85a8cee91a63158e581d51250eb615453445513504cc25eed02de2a5c4a2f7499d507e64380300755501f798254383f0242aca03aaa87d2966a912b102c8b4ada287e6d08991648391622d767145498bc585d4fe500dd815291dca3fbc5478b24465daed083803a018c2a80c82a40c24d22f83 0xa9f026337ad42f76482ac67306942a6c92332c12c70d8d6e299b6a93aa42a39a4019953a404a3d83900d5ef5125e8b2a402c8613b658fc1b22c7606d58351c84f13a513a853d01579851b0ebde21e36037a4aa2b224d4fd514cda504c29412a28d8648c2278414f81f2a00abe2b10a4f1184410c02029fea080564a9fa46a7b 0xaab2f4719589514cdc51ce13500b9ea942c448044941c8020553834f154646fcde3c4a292ae6592c29ada482a03f7060bbc0e045d41fbad24182ef060a8e02c8151175b708aa88dfe027e54e0528c01db8aac42ad4a1af9641c05eaa2ea72a982a18207f61c8141c2f07eeefd060bbc034aa0ff7c8b2391004613ecb353f958a 0x29455d9a541629468ca784826f13d4ae53454eb51420c14a34652ac3c0a30263cab08060297380b1446358348e2003f07fe2cae819e0a21bdf753414e0025e02a9f11929a88d40e7092b04a621f95155610574d45650d91653038a712da685773102adc8d0231554b209a52a6ea8ab34ec0dd164f34885578e03e5acab900040 0xdf840f1d88e25da9f19a2e0629100081aa352157e3b5c1453c14dc534510802d4a440c36a007e3081e3b109ca70a9a3e31134536d4205906704d4ef53e55d650314840ac30c40fd46b58b92b0880a0e68a02940b51a90abf1dae352080e0294883eab6a2143ee265584be015b54b30d8573e31cce0575543e5840d616c52cb63 0xe2a4aa41824e9e206d4d5411e480217c757429371bccffc88e8a8413357eb5fc54af829c62911b7b0def5323f42d3b5e3245524699ab84b12aac4a3622a4597c257a768122462902c64461546c78a818f03010a9a46b02839288a541e160a9eaae0aa62833eb961c22941c03f53c143803cf7889f3f0e07c28aea1551557c348 0x8a46a95dd5149cac2cca4a3cb4dc0c0028a9821304c2158e37d40229322024ea728184f927a8ed4162af8083603360a299589fba4d2456e00a280684fd88df15a69d020a262943508b3186856580681bd80c27893304caa50c9d624a046ab3a8180e134cbca4d3aa500ba898f25095eaa2a48b2c020bbc842627a34c8001a2ee) (l 0xb3c237966b1667286e61a15a9eaf929fff1aab08aab2aa8aa92bbea942adca866c213907f55542119120702d01ca0e005072cf80641750d684405008d41e50915760183e09e21d027ec215009044ab2aacca41a4aa0130c56598c041f0baa12f448cf2b51211ee3782230e8047652bc4c4f4300dc00219b70b61818771722105 0x296772acea4a8103b93407154a0515ae4d81406452ce681fc00268db859b8ae40283aa502f98818172a8400a0586f14c872c01227c94bd51436a438142cdeab9540a05079180b017ca5cab82a1220b0e2ba5c5b546c42b28a0aa0d4a4d0b20d2c80507d41d5323ca378dee6d819bc21592e5504d15705698b43dcdb0402baca2 0x5563b1e7207028aafc8b54588d35658532086e78ca549e2421b714d55b946c4970ef410bc50a805e5fee58464717c0c0caa332c10af02a858ccea8a904be6a2a5c56d8a778ad024020d020d47720866dcc28d97dbc0df358a563658d55575559555522562ad8558ed529572142178ef52c232298a398748a052055360241d032 0x5140d08eb6a9043b0a8a2e2918a663ab4b0aac1cacdabacacc2807e3a1c2d59556149258ab62163d552d6430103a22f424ac5894c53655de116a04080f0a83da804a751b5181b0a917236562c4be00cdbc6ac2922a45aa0de172bc4ac3ac14a4b2abaae9aaeb9317e0a4be6a2a5c120e812143b436a56143550c95d355954d51 0x9090fe076a61a988b1571f29e5926bf1614ecd152d0e3556436255ab4c63b33077382894a2b7c6f386ebe9a585d2c53597d25e8a4097412c58c1068a222f748b41bd0459fc0fcc3181680759313a318b5527e8db536552c5820012cf618b5f14700cd890087e44df36ad4db54b17cf51a2082a6a13229d1871caad7e69920165 0x978067940c5df152e144b4398aeab2ca4aa9aeb21b16a97a8dc86f503177c54b968730631202ca8c55ac8563341cd4060505010a25a0a3b32fc5d556d55853cbf55283e6638080080c0a10a25a0c6cd05b51594cc70f14d850e554d556162ae3f50d7de65571494590d8a5f8b7a02d2fa895e718c060508512d15b532fd9a5c2 0x1b524c7500f118ff3179510acf04d0a851b57d498536964363959a346b192271863281c280d50117089ab6a4bab62a0a1035715a651d54d9590d8d5791580401e489c344a2b8d6d2d64cd1e40ac5adc5c0b2913040aeaab4a7964b2a9ead228e8a6c2c86c6284437b290246cd2bca037a0a0e1780cf617aead74296cf14782f5 0x4d72ca15009c765b4ca2b9c242930cb5aa12044b3d01584ea27104474d58a5885b5505081ac4ab0aac0ad52c5eed4a8f8a3caa7814aa8a6fac663724d546389853b3754d9558e365a0079721b5eb25ac8ab21ab22aafa936a0723c10706b1346a156ed840f0564241fb6cd03369556155756e31112619f5375614079a5654211) (l 0x4d9422b9a65748114c1c04fda044132d782bbc8a19a34ead42a808f045a5cd2ad64130e089e057e15d64d97da519aa401e21794c7f1516e365d51c42cb0929693094e6f2806e1d00288d528e4865a3cc1b24ab02938a1da008ccb952ea0bc00b44379190400ffb3c97502701e278d413d105945a2c111703161714451709f00d 0xae58d8b24aa06f02a9a621ac2af206956ed64855a95695271643557543b42918e2e16617a0603c2db29d44709f9ee214e5300b8615a5cd9755a556850376b97242dd815ee0413f1c358e0b6a8e8a9d2ff87cf521c16c350a99273049a4a5226c11f33cd5b4a914d6732ad4ab12930a242725488d501894d64525d63442bcdeda 0xce82085803d4aaefa46018066e1e6c0a91059546c5ecd1bf98b6d1390caf2c22403d1e69d4045894d302a4d219040c012cb2c8955e153c278a2bec772449ee2c8c882cab06a1cf6e0f2a5c28e444811970d21e319bc30236f6b28755b49ea57ab180293b86b98c8a062905044f0297d0410b000c55ea5577d2300c19766140dd 0x95ea69a900f08117c0320305081c92ab42c5ee033c25d02ed492580f03eeb92556a570d5697b6d1529a9511c0ea27165525546c58cd56b559d5f54c1ab4024859edc1e56386504f8220b85419d8250300813c09c1917f407a9cc6d4acbe85045b020041f9c6c8a844e2f690a7b8eb599607715feed0e2a9d6a74ad045e153c5b 0x89c8b6293ea81fce59d8abdaa7ea39fd8bd2888120da2720bab892a43981b50b00e181ad4ab47db493f5f55283e042ae6772ad8a4fa82ce132d4b451370f334c436155845790362c10078440180aef3346c15b157815eb55a564650ed0dea4131de4c5248c6118d0b1c01a8af809556115a45b887a52089a1615000b22aa50dd 0xb62ad2b03b8467366b11b00d0c66564ba08bdaa781b927eab6a87686f5209e7222c65c3aa018a5f751038c96f216060f921db2036a12f69169b5ba8c955795e258bff2a352802c70704d218451e962350548ea59641af6a9e13f504b86b9b36a3fec19f7d514e822f6af65123e71ba134e199718c5e3b55358ac60440904fd36 0x346cd5804e58b132f8a2c3cda0bc5087e53d5d3028891422daab62ad4a5328b0b0daa64a8186a50cea4ba8b0740de372beca1ea7c9580ee51c91548de125ffa05e4302a92888ee57c8d12384a1a1c510624b8209b45719f700da9a9409be450d268000d11033b96ea6542a5368a8e3ad8731597f9c6cb2a15089c5ed214f71d6 0x77503e4c71424a829568c2d825965922ac02a78511458587250303628b0740de317ed45277d53e4b11b6ca672e540cd1c75c54a4592d4caf109a651594157255b956550ed1c474518cb2d7f53cd7553d10240caeaaa12e5c162e29d2460f0560309257c3939561535bd6e570d736794d856214024d28e4ab62932b27a84c9143) (l 0xb00aa229871239844edf4241715668e2fa289b879b14ac4aa470401e36ab091e40e2a4401809b30e5c3592d5b755adc9c526d7c35114c2792c6eb12000ae629ad137a02403337114492a91b12ac528a6dba8302200f1b557755e557c14722c4c5b2b1eb541422468a103060132510b21082d7e69bc81c57720fdb6a547293420 0x2b01e6a3922a91bc24bf702d8fd1a184671ade87ed8e0a5a4033f70a2d46759c9a06a101299b86e896e62b2e62c131f558856e17f2494a95719ca8ac963fedf25473db6588d9a28404ee450e4b56e5e72c7e56015445078c52844a74cd24b5149d9a0a9b2cfc8e42c6d7022d3e03fc0279a92694456d1582190e0a10b339679a 0x543540e00175156879804201690c703f4d5fbe4f752c6e60805fc8a328e4b89a26c96dc282502113d31711b341a12b2887b07de54568957051d94632795bb56f149d594d46238270da42e7292b42aa2aaf0a3fab345bd49d57c8a1a000d11033cd6ea6542a5372a11638c70520cfaa0a398e48aa5583702d8d0c233a6ac3d4f9 0x2d9374cc3d4d5bbe456bf75627232884604a025752bd56a5bccfad7c55a55c475257dc4112ce42beeb17b8060c56396120eca4401827429d3340cda555dd57655cd6505f0e5552855bd528165650ed264c0506b16466d176a0886d148180424163e860d101240821785aad092b00e483d5fa2ea16a7015e81c5ee39a0451202c 0xa96af1a1e512b7eb17baf0aba2960b28af872b2b7aa50acaea1da508b282119017164eaa0be2c70aeb9f88932c07c03d5d88e0d21f0386ea00ddae581cf15a8242e0708215beada02038be689be070c05588c3f4d218e07ea2df730116dda3b3349e5f315089ae8ab9715bb98acb4f889826ad31b7f8e0d223a5fa0237823591 0x703f4d5f908b118203173f19a94a0128965a50b8df2b9818b31feb04b61294e605956d0b5f8547a91fb247514a276fa4503021213728a7041bb51e94029d018065f4320ba803a6381215656e97de48e3a94ade2c46cd1b9f848c8374064b5d9adf2d6e01d446032125c48239831f8354b5989ff2a95be524bdca505081aeeaba 0x49ab5536eac604427e9b44e45dd4aa540fc2bdab5fec91d5ba50e017ba2820c9eac82a4669c2434141e410171030dc83baa7402829b340cc1edd2aa5cfb76ade2865f406a87342c7c552128c821800002d77c0e0dcab74bef26fd770238e130de2ac02d77c0e0dcab74bef20cda4473c4ada21eea493ad85156879808221690c 0x93302c7082b5cb71e262130f679831b0d7c43d83ee5b0c4cfa21ba61443781959256fd59a0861056496121106e5c22b95dd61ef70d5c152954a45f0e5b596965956a557a55e54b35951732765b56a3b46ea5e54b256bd475afcb71acc8083b2e2475029d4b0abc2962a79ac86d3aa94a7cabc5294a109209628ec529944811dc) (l 0x4d77c78fbea5a3ec5f1503e88d5a5ed4b45c4d6390daa593d5c8599165c5f11ad6542271475dc6b32020b4b0c7fb2e24027a814e81e00463c4ce67baa4344a26f9b98a161f250793736c326ac928859250c1c1811084141018b9f8ab979403f391612386343de4fbadc6de2b72b011d0e1611ec62ac042eb100698228e357c90 0xa2d408905b1ca0fe64ecb178372ca97500d479225545c405133b9498ae77507e9502771bd7d53e15505ca04e202d13b8e16e9b78adeaaf6abd29eeaa03b82a1a7cbaabf2af8a5b2e26b1c86d62ca2ae52cccb2f2dc6f40f64241009e09c126a0967965aa9e6a7bae26b1c86d5aca0ae4accab2eab80ad825794895ad0dead000 0xdcf18123be02603f028512d0e6005b04b02916b5a1bf5a0009aef901f7d4b47d8d9a00d123aca84f234ac405e64e09552514cb72495ab477240c0d42e0b659d2d7225549d5010a77401a2e162e15f503527cda8a03c46b595089c51d6f41b81e5b442240792aa319cc3b9018d9953d948e3b5c88b508fe930fd2c3aebd29eea7 0xacd2b30a8a5ec0aafeabea972a7d29f6b21b8771b5ea53a0783432a0a452db82adf28e870b97d57e5c4d6390dae594d5cc59a166051656590fb18c183b9602b7c6f3af0be9a585cb6995672ff63a1c2ca9515b629dcee50088afeabea9f0a7965ba96cf088eb1c86d6aca4ae5accea332e5445ac6c10149fc28a55b91506dfa9 0x58444002cb1382dae74b8ab118054325d4ff70399a0241ae35d401e09018a26e12b7eaf98e870b1653e603096b54247a02400a044b0a6e2fb80b8501e07886e5401d27964d28ac87bc23116015d35050e4292eab5ba785f94cb71653e6021e21b9500008442e38ebd109a54f04bab5684281b00a796e33aa6add2e26b1ca8ae6 0x8b815001aafea366c645a615facb6d8fff34b8bde28475afaa941ff89008989dc048be2b00abf29e5c18a422906a31abbe2ccc7e2996e121c7b7b04b15732ac86d82f6712002c0a974a7da8e41e1d2a316684ba8c6e12b7eafb074385af6a29d0004c84597a34488ec82dc2ca85089dca01e30240a719f81428398fb192eb014 0xca21165e359a56771f81e09b351f26c1386a48a8501576d927d801f00a970a25a2aca7f2b7aac22f4404c4808b06a5e2e26b1c86d92caeae82cd8b3228b330fc0196baca037a0a0e23c0690adc5509121612059d89650111ea1d15b259b152e143ec010752932a4e1c551582cdd5700a54e8b7380e16e33628223a3c45b7cc7f 0x238547e9b1517bc6282adcd2a56a0916233dc052815595303c5c670da9548a8c79b0a6ca8a817004281a8ee4a07b94ae5ab06ab1cb4ae9acdea213b8e997ea0a184573949d500c86daa95886f4140037325c95cd5cd91ea167604847e35e01b24a970a25a3ec6195bf54015585e8819890c2a97cb89ac721b68b2caba4b372cc) (l 0x4f0fd6e4aa1ae782f91215b8771944a77167fa7d5d361958554095d0573d49f570bc22c3a9e5a06aadaf4418c486214c15c4d6390db759715d559c566951c8b8a9d0a80d940e20720a2b90146b138cefd6e429ba81e396ae62b0aac22f6712062c3a980a80a8a459f825daf2afd2028002159f123d50146d14808de7c494651e 0xb98aaebc85b90b9196412772110172d3091e050156c022b00e39aa792170118c4b04075027063fe50ac006a3c90b8258f21033c14c40e4203a813800855b15910aa1be9e0a253b99516a702920a858071ac4e62b9aa156d8e52702d0c2b1b54072091e8f5205c42af21a20800f1138048adb158071cd53c90b816861617516a7 0x93120a335ab18ac5ab8aa832e26b1c872fabb0b3a2cd8a1aba0aac52b12ac42988b156dd2cdeaf204017027050a825b68a3f42e00a4808540a5c246b12c8039362b0eac32c86dc29e5984a19b14a2cdd572015742c283723b8091cd50395cea840103b8626c3c44e1d0527d4c7ff4e63401a24759509e4695880bcc9c140a4fa 0xf2a8493087d9895e14000396ae9ac7c97856c15d29361dca496eb0003036202e64312b10de828385ff1a129c83e00f64a970a25a3ec00c24100512ac82702579cc3cbb8d3c1cc5adfa8239ef42122860937970a4245902001e3eea25395a8ee1cc14c120660f6ea952e7dcf57414f2c24588cf6b543a8c7708a04a433f445794 0xad58d562d58a52fd62adbb59c164d5955623585d40a0d4bbb2a2504807086522d463ccc7853176d9230e6c14d52c63850731f6318a65fd15d52a467abcaac2a10abea8c4ac437a0a0e17dccbe34123c036490ac730a25a3ec2dde29dca253d1412e7aba0b75251d1382954ad477214010cd8e9aaf0a122c467c84a6e51f95ad4 0x7ba2c567a30aa6929983f0b228a014f153e7e7f3a317fc24b8da550d5eeb457acf41ad4d255906600a78a9f3f3f917fc24031718497486be648e0a20b4b6ecdc80506b570141c0b471d4ff2a5213aea352a2c6455b256254f156914f350d7d23b10d2a80459f0487a2c20a7aabeaa4628848cd5f854207600e14e83361d66c59 0x213b2a0e2c24c2aafc0d566689ee2c43dab6c881564d4ec38ce012257cd454b86be896dadf2e54b799abf7495e4504cdcac62caeab5fcbea49c30b0cab1eac72982a11208280f845b1875545400506c72980b8114840e1c050702d1c79a920e58a9ee98550707e39e0d6a3a23abc5a5b766e44e00518958bfe4375d516322a 0x4d46554e0be0b63266017050a15b80cc0d5c1013ab3921360f140c722a528142f2051a7461949652395474f02fd0a7a49cd4cd459113d04cd3401866bd0da751384728843dd403f3a0000a32413aabf0b81d81016664728f6b092dd02d94062928b0435a2754b828848b439fcd454bad4e7c2dc657a0905207951ed4404a3a97))
(n (l 0x5563358d41339a805cf51c833aa9abe0236d57c2e2a9f14955394fe57595ec50407b0335711cb631eac72b0ea9d2720508a38bdc1c065c8a94a7903a148f551d3c2ac82984b156df2ce6b182886b1280644590559455214084b82838381584a164542c7029dd55aa72e5b32362971e0e43b9168aeca8c8adba5f1372c5fe1aa6 0xf81feaf82c5ce0ccc7faab2aa4ac3420088fae2afc14953fd5587cebeb47ef91c0512b2a1d62379f0987550d7e2702c95d884b7445674564555f7070126d1b1020007614b25f5297848a2c5229bf28c8a803f382c62aeaa86676190554fcce52ebc4cb552d146316b9c562e5333d8f530d4430e2887262c8aaed72829eebf4a6 0x50b8ebab1aa00f91caf5abb0a49938a48292022948d58dd4d61229c35071182bb80321ed7335f82d7d047a9eb7d6eba891b57fd4d5fb1135ef32ba6a1207c52bd6660008e726bf0b60b5b19dfe98507415d850eb7494820b5711c16563e12b2aa18a00d52fc7655d850eb57545a99587503c5a794f5207757288ceac17155255 0xa803f3b2b26a62a9caaa6a9f8038eb2920a45a8244e0eaa96fb11ea0e024fb702680287ca861bb3620403b562145f0a8672b1aa0978bc641f6a891511560cb7b8414f1153b80251934049f043b0144577bb3ee5b10201dab10a2f85434c68010e789c1c3fdd8dc286039a4e0127c25133028e2f8bc641f6a89152ac8b5049e51 0x6b109772bb53dca88784432cc2c90b27aca6ae12b24a632c62a21acca21290eaa95e87e516ce018eca80c8405698002d82d6210b7f8eb51011f4806403052caf4f42a9ea2d9cecabe8a4d3baea199d816b00b24ac829b2e0e0724dc278839a2583b1d95640492918aeca80c80616287642d66678b6301c0503aa1cd702320ac8 0xa4aedab980956150129cec2fdeb434557702383e53d0860001cc0b00fd3b0b7500e02871bd8c485611639273020a259b805b194401c0503aa6407b79a2a014ab369405f7694938d50e2a3a291ca4808d524149f5b1031b54a013454baf132e14b759d1459765159151c9f0b0fab72aed67d2fd2a339d9401dbdaa88fbe8a2021 0x562c15e9acf6655f5571be2a500974a5b063321583333cb819adf2fd7ec4affbccaeeacf0a88bceaacb2b2aac9a9262158d94435a1462e4adc6093f149386960228e87e0ec9c65070bb28fc62057a8b11325395025071d0ac35480aaeca2bef026f06e50eaa28559fd5e540d4d152e16432d831a1ca46a954bf8a6b7ff04affa 0x8c4792845f288cc177a0187f2bb8aa208017ea4d7846ed2948a07122e5324d9ae19586961b52554cc77a14144f0a642c68b19ab06ca2b8de5c1cc8058d82ab742886313d03ed16a9c679d0cead45c36a4aad0c31b681af5804b5e149d5de07da42b5e1588168998529159d52cd0b6b0afb1f8b02a0aae17848ad058241961327) (l 0x948070e2e0732c461420c0680b0457a5755acffc95de9dc59c89f028451aeea4012045825755881caa7e203b6dd2019e304043e1b82f0a67fb58ff0a66549af167745198528d61367149d53f100c03b658216de201f0a2bd5de8061fcaee2934edd229165b51011d894d9ae19586961b535dd7357fd402eca8a65d296c18c5ad 0x639560dcc53fd4c2e33846e310c6ca21ad6a499ed67856654cb576545b98821703a14506483e12683b123abbeacdaa68cc0d426a13b4a5c2c7e1bb42ddcc627a065784af08ca74a9d4a4aaa80e4b2bb4ad420ccec16c3214ccf05d5fadf54eb2b3aa2dccd729267f2c4cb45759a919ff3a0003e1b82f0a7b2e44ec280c090ec2 0x5f5ce8633bf2bf3a0b3642ae66bf053579fec4affa02a253865dd50ccbd520f67606316b3ed02abed409a68f306128b7b411ff6257fd015ab812ec7e2096e9cc257882dee42e1eba92844e0050123b8aeea824003c0ace2b62acbab2ab1ba895e4aace868165e594c259845724ea2e1c587561e529149858fd4cc76614fd5891 0x25e41b8352a121e2a4c2a8e893ba114adc899c5921639540d7c18fbbc10b2bb6a1c19556c14ff530895f232ccd7e00000b40b14abc0ad426715583f05e54801d2b920a6584d9f52815381f09934d12c025f80ed9fa8fc4a5235835a5ed59b5ad084ac26cfa940b0eacb0097e03b67ea3f12948d60d697b5ad0d9a66d4a756816 0x5275428765949b53887065d45e4f41dd018083e3b947063191de08b8b81e0ac2a15a15448891d228c17839909bdcc74dd6ea787fe5c52bf18eae050211901726d66155b159a56654d2cf2b86e42ba803761c19659e557a50096a1b814ca722e2816b7e40a367d4985ba1f0abb82ded047a02bfd0b8998c0e0bf9a761472006bf 0x78a18d16452a000987d499e02889d53f516fe631fa2f4d2c2eea00ddbbca1c19859ed57c004b8d8e0701f6ed6d92d05858f91165224cb007a68158c5215184728cc475460a4979ccad302b51c1a45a85f15121158041fb6622c0c59d4197078211b8344b582c4ca03ec02be0c7dcfaacd2b86e4adc6cfaa0778218575006ee7a 0x7e948e5ccd920004255915ad9cd0223327802028c1c53c80160558256f13240b82e0d421b64130d10afa9524827500b5617f549d28a04556434fd433715c121188504ebd9a5656a06380796260c51b74de20400e29e452d276a0e28eae8e7a8aaa0ade28631a1d16288b152a30a646d32c19b00002813e500824b8066a22a86b 0x1a1e81e0246d00fe3d2a0509c326a87282c68099c74717c5e452a3c186564c66040a3da9e0ac514b404a9e0519e4da1792cd83129705d5583561963659215e805d328abaa80c00a45920a3f19e070af204c7234ad84829628d056514121129532aafbab8cf5c37a79c7f14631a1c331b16c845ca11a30a332474810d602ca2d5) (l 0xfdd46ab7b085592918bb1c94f645c8c53baf6a58a826fdac88af402e912566947e00c2c1318a01bcd222a5c7c08122d08525949352605b2678a1ad2a882c04a096b5fb14b920fe3faa4108d1156f5404ae33c68b00a8c68328002e10dac66a5b2b704f950f56557f640a09613843d5eb51b80716e268b15fe784395955925010 0xac5f2a30b1e1e451086516543151956854225fe1300a0984c35086254b9392071c949a5b2058acac6f5212a8aa978a0108a28b0328250a50e15e4f29234ad8238de835f53922b44faa26a877a2abf96ceaafcaae2c8e875528818ac864806104671c0aac7a8104e0bdab2671844b843cb1b295c4294b951ad0e466f2e04a2b3c 0x1ce283d2130539512a9a866e33ae6aaaab2ac18c7cd0b655214fe48d2982b032a26b8046337a32b05a870af204c7234ad8132c58a69913ca877d2ca52a689583558547a53cd90ae011870af204c72343f929ab9f43d2d90210ce296aaa3ac9ca5fa980a8c28ccf052a988785f48c8a866392e111ac76b5b1be453a966a2e1c5c 0x7d45908214d052e154a5cab4514c3535952a500ca28113bd1e56994635afcae186be711233793cacf0221910993b45b6fd0795cf83c234172ad10530d4d654a94723120925022778a51e569966318e2ff167d1b546960d5831419f445581560e96531d43802c962a17fd56c52c81dac42a840b8304c336c8a0516fd525209c1a 0x45ecbd556c1e579a15c1f542364042298bffb81083454b8552554a59454c9da3aa612986b956134c5cdc25780731a5aa5ccc2e2d602e65283e5cbd7b0267a7ac7d51e579a275b0cab22978a87282703282ea4845c2a92bfcabd1238a61ade892123aa0ba6954060fc1e56f408d97519bc10245942a4f2b3c5d1412195683eaa6 0xab0a390b2406a2e3c46ab6e98a2940251e452d0242e2b2b17f8b3ee1aa6aadaab8bd825ce055a8d6425a6568aed55233d4e53c16cd53dd12aaa9a9643f00720251088b0b152d94f2482aacaab4bbb07801404858296aaacaaaebb40a404828549f56780a16201829463bd9357eaa2b4283355d55a5ec102e94d43eac908267af 0xfe350a051f3752551e58e563ac12afbc8aa922b58b1f28d0020f00521fc00c70a7f0f0014048643990ac3ab12b222a46ad5ac7aa90a82c270f023a475c96b1e2541f76590325fd23e9260ae33872a7fa55d71e28c36117faa0b78af8da146eab408da53d901aae2a5903f58850337634c704828200d149816eb04a804d1475a 0xfaa458b45f14844143795bd4652a48a780b4d9eeaf747b2a4aa0b0cc290fcc117dcf5c9cab724e67066b3307f0f0196ac5a8ebe0b6ed35fa116e8a2526d523585552656b954c5605402dc86ac4ab8ce7524052e5442178a791a55e80dd50d8651bd48f2a46a0104c7ea5da8bc04cf2244b232c28b24a48d5aa51a1e81e024629) (l 0xb359fca287524155ca40a5ea827f70f22d7e8e7e705c15ac5939fdafa1198058b166b3f8780ea2e6415f512bce210bd521d59f514cf62944c88db9306098083d4094791545333d1012cb8d2f6173f1c0e18ac0e8ea563d517504d928d2c2aa8e3b52a992b5ea0c3ba53654cd64332365ced89921414760d8a548d5905aa55528 0x914b74a6a9d4f40652ce2543a57702112d2996a11807319ec441fe233158e50fd40944c0bd583d40218a874a843998a880bdd980398c118cbd504cc717fc90a93ab5ea2cf8a554520862ac7a826794c8c68d2998a135c3c33237e898326a967d6d424ca7d28feb3c0e603b714631a7598aa5eaa2eb07a9f4b6a2a4ca4e282c58 0xba54ae33c38a49c9ab272a5aadaa95c1436562a54a68a8f4bce3e466f4a552c56d149393161b5308c424e4b5210b8ab58a942b46b5a0ba1305d57f04affafea9a2c10abeac2cb113e9223e5913d5b103aa599540559160152082e4cbe29f480802888e0f0f48c42b26e981143310d92518c24384a9501d64c931144632e54335 0x24956b40ac8b842e5c3da1d50f0738a92e64d82be55f082dd83081347b255fd4a5a566b028248f38d3a806d8299fee0ada0c93937e0ac1c04452b4ab6e0783ecae1e919357bd5ac6365d4d155bd62456c560c523142b4096554cb504c025c24d55b0b6553936804918b6412c531d5b456554081701e15c1933495935848c668 0xa4f08a866b92a98b0d2d70a0cbf8284f74cd4e20a25651f9bd1ad56d949840543018917bd01416ca6c2b30acf0cff00ca5aa53f90ead04236f5444a0c7b05632a2b8ce49ca6a99ab76a31948b7a0b95fea4c5462662b72aaf2a5ea813ce354a6b3ce352ad92ef020362e6c5d0cf7026d80b5931dd56dd7f32d1fe56216e2fa4e 0xff257fdc672e96823eee0b5f411e0322e160f50e03d27e0d6aab06157d23241e11820417e095ff62d5405e0e1458b14c2cca875b8ce237964525423bbd14812e85461452c91acf4117473c6a05ac99302807eb82adcb17f8c6b7acdaa2cfb209a944367d7681480905ca96eacf0145c4d231c44a150c75bd9357eb62cacab7a8 0x111c1e15c3d232aac9d4402d8b3b6a95b85447c635d566a510d9f58d961150cdc6736557355dd482667ab5c5fe98aa6cadf28b3e2e7cb3ad459e28aa26ad949839394a4add224cf1552942a098bf8a6b7e145050d19662d5a4909aae12bb83d27e0d6aab06157d20f0649ffa53d280b162d7c81ad84ef59d4c351447c81d897f 0xa9920088fc72add42104367d5327f2332ba970149e4256ad5ad508e2e46dac22a49867eb129564064a998b2577708056ad4800853553c548ea0f505907001d65a40cae0241d58856814df480fda9e9c14212da0c93937013f06b550755603c1f6570f48c9abde137caff9263918b72b0a2c58a4120e5df0a824d540810000b05) (l 0x9e28683acc2b0a1886f04717a67801bd2a5b9cb71292f801bd2a5aa4419422cd7f0183e3ce6f46e17fac07f04b58e4241970dab54a0239745d8921af510ccff2605622495b9518c28bbe13558894165c511f00cf02eab1b2c22a19b8ce6caaeeacfa84463333dd83e0738a8ab79002a1f04a2688e9e608052496145df1112a6a 0x4aed74001c856c407e048819614165a0ea2e9d68a6203f1e3501d3c8a01fc58da15a188380800381172215ac5471412dcac28b01a83d4a4447b42fc403135584d48017485d18271800187b45d3c5d2f617be9ce5b8047d24372b09aef47b803122f7a336aa9f807352b74893e0cb9533fe2a5b4c00422a19c8c843447efb44c1 0xc8cff590928662cf85db5cd54d5043645f805fa122a002ca720c944e9534142a1272b2a466ca8069aa910b7e2dd1750420866e19f5008dc175e1c51cea00a8ce8ab456adc6a83ab86a984cfac44afd430217562709aa928a0b2575149cb5494abe5c65a64b28a998aad665a9e06715c676b14b80466dab36b08a92619b203256 0x7668415925d00e0cf14383d4820b93314a59080294b802f4993078000f7b06b94b823ca5914155295865c98c92ff5772ccd9200065948e57caab55054b201052947830cb931935a1571557bd11f33fe635719da052c90cadc54a515554a56194cffc98c914a502d1640a10cab788a859615587149efe4b7ac5fe31d72ad16086 0x596166348cdc536d762e7759e154c500c261d8b7c19e1bc3b151a3248bfd685173e5195833c95d2da0509ce10949c9c252b2caeb5ba85452d6105291dca3fbc5478b2294a0bec03ada05e280c22b019384ad3fa9175733c30b8cf31ab40a03a5294241642e1619567981bcc46ab6a8a4e5d4c813d142edc05a5294b2172a5921 0x8a82df0471c0332a85aceca04080242a0163c1f6570f48c9c20b1f20a07b2968a9607242d6b4007a65dcafb5232705666c90002bcebcac2aa19801e88f821b22fdc6718dc255ed4ccf3eb375577568d55acee05ab1f26c11ec952d09554907a850491e71b2500d5a3f425d4fe449a856800594e5fea34946205409a621097227 0x6bdaa23f1ca0e0d7ab62a85aa158462efdeb12d53315905dc2114800443204f654b4176ef102ecc2eec85a85c70042ec9a76bd48278a91d426b7423602c838016b052cb4701216ac42b45f489207ec424a7abfd382b68324e4dc04fc1b1542d5580f07d95c3d2326af7ffc95ff2cb7aa5186163052e15d6001ee64c7a1612520 0xf700391d1a63d5bc00048ea5e23bd5280d295345da4a0bd0db56f912eaaaa8328009ae36f54841c2a7129c0a01bf92a649600271165c596965d5210de2b02a09a09c609d6d38421c44c90281a2f71c78f38e1abb07c0e715156f239d43e0944d11d3cc120259484586162f554924c7017d227028eff22841e0040802f2b0aa86) (l 0x5a93e4d2b48aec04ef17ab80178800d8445b56940694adfe02aec37c04d0d2907509d6178e143e42d687c0b002edccbad8f6f10d76c401667616d1b245e87328000ccd1759163e539d45e19b243900075ab78a0200c4920184018cdecb3a60c41080084398955ac0b5579c6300de6158c162f533fdc95719ebf5189049251df8 0x760a82798f351f10f089c526970445028f0ac87b40690ebe007c802bc89997a85e5808134afd25867c2ec62816136ceec138a19c0b2ed2f4717f03541a808358e12b78ab5a936a13bc5eae005e200361116d5a501a52b7f8120a05d7d80abb0df013434a41d427585e3941f07f63638a1f9f1544fd25676285e5bb152c118dee 0xf0f484c1930893eaa16dc2866942c94a5d9c007c70ad06b7901a46dac6453937c7655a95a0d5fa60e80058017aec138ac1ab6f8324b85ea2696321cca00033345d6458f9703473a9ac7b800ac05ac98009dc10bd50b336088a132314785c005eb80475a92e0023069e7329cea199675c1c54b6aaf284542f4c13ec2f3cb5284f 0x5c0503132a00bc79a8f88cad803301ea360fa9255cf9900b6f71d506a17edc2518801be06802e323cd00810a04358de2bb0ab5a84ff0fa8019b3e176b38e82fd8bdb7a292e1e68ae1cca80204808109d6a7fab8ca13090032166d0ba11b01653024f468bcc2b17a8c7783085fba7255ba533fc78526c9826af7aaab084410500 0x95e1eca51ae12b0327d54afc0b10d480678b7ac7eb21acab812715553421a579200e2537d144aaea97a8009ae37115ab5210a9cc6b30acc8b1f2bb4ac4a8fc5b963252e904e30bdb69c210e4209171ef48f073aaa6e52cc4a1c24456d95285069132a99a9c9d44646f8ecab52b41abf4c1d000b002f5d827158356dc28380159 0x1ba33b71959145dcc5ebdfeb0a44215362d4117f4c68b31acccbe006f4a96a91155e98a9809e1165d0ac492176390a782235de8f7003000742b08ac32b5cbfd603fb7ca297c5ea31abce19adca667ab5b8ce5e23d955e64028d417422200762f52b457962df5a7cc9504049aca0801b8925031197b543d5a7a82edef683af978 0x9c7b8019d0ac22b0cad72b7ca2978c6af3999fcc1b60bdf5f4ed80216157494011834fd0b31928a3ad6fa4b8a9d0b45a96a823f58482f30010143c1a79d6bff2267cea53a1793ae0e2a261931715c2d2d6b83a2f9177b5fe8b943e200762eee25556b5007e3185f2c2513ea3e2c0904f721de142d43ac86e328c45c1404380a0 0xbf828b9157858030b64144ca4f8be3359f86204b0110501674011d4a75a9dea0200c412124030b7a0063378c40cf02c43520196006fd3022cf0000a6499a2e0027356635999665556b8d163350317b08184e72f84e42c44a033280de8f15e000c4a96a9115510c7c388fd30061158f8045dc250f2a485d97da0907819e2077a7) (l 0x2b32a00b02543a806e32a481885e1c377c80acb004380a01b8256751f8ee2c82ab82ca0b06449aa5c16f70b01f98ea53ad5d600c7b800ac03aa20afa8fc8bd5ea1ea0beb6a62f9c010cf50bc54415e4a08bc18445282006e24d40c5ea0cbd96de79a111003b17a95a2beab4f80c90dac759970247eaa486f980a0a369411748b 0x21b233dcf54b962250ce505260a1b3c18da21b86bd4002e0ab0a8fc3ad4e8550c23f58a19305c56f65d800966e7dc95db0e5539141a4eb02b4df1dd56b5687556983aff504f742c291583465d004f700158025af61caa00bd09fb41f102071d128a94a948bea32016deb5a9caa011c2fccab24c175817dec0c9d52815c3704c0 0x93565658915bf50ce5250cbb001099217f617ee3dd43e0944d0bd23a05c14126294eadf2b80be80945988280ee53bd4360479b175533fc338e52e4a973baff75eb13c51cc70a7156b0013a2b17fa051291b1d6130a0074318ec8e30907b1b05aab8814a4406b6802fb178b5f88f6380bb94e6a497998a401c24003cd17296a98 0x5b101f90ca965806ed929003c544cb11280531e2a225018c4153f09001009e54b46941297a93018d305333c1a286b009c5ae86312e044fa570d20286e10070171224bc9c0ce81a1e8af655fd0aae8d296abd61b6adf254f7c14aa8d2deca4c1936210a0ac48d2b98ac989d708497a94778021b22fdd1518d5e708cccf7015c67 0x51b06afa9641e1ec01244eb1ea9c2a8b22e506df833714de53754f20084694841fe9075609443e71f1cdca0102a598a9d29b03b05e3c147ac0a84aa0ab672af2a2cbd2caf3a90ce9801361d58656115c67f0b589472442acfa972bbb078014049122c4abba090136ad92c4ea0a2525eb1900ba75a29880fc7d95f75b5d000721 0xa36e946598ab02a0aa2cbdfc98752f26895438308a8190ce0da0a3e178340080768786ec8603c3702669a1c5f57d4b21c2ba1825b55b0c54b3329dca6e29c4b44a9e43fd304b8f0d87c7372de282a598a9d2946842ac0a84aa0ab182d9cabca8b2f18a94d2841e00504953915b55458340080768787b051112024bdc31b53f4b 0x5c012024bc02b9174d8a9c2a6e0033c970d461dd884c3e3b09411d09c6f8009644ed4436d54025a88a4fe0222b4b955f50252740b8dba519662a0aac3ab88eb02b08a2cb976ac511ad947652389444170ada18a2bea5e5c70b8a6a591b558b9516120681472276b112974adba8b94b278098a2bea04a52d274333dfc1f0ac502 0xc1821aa4212d47ca9a8fb8980cff3b17831736a99258009dd5045e6300b617fe6094135d14e8539d4f2194af022ae0039b9483e3e017f66902101080a8944d11d00339892a9388055225a00f007461489d4123a7002b8cdb0e70ac53f55f4120b71172c8ab392b72a019e6ae31523f0b9d5081a0626e8023ea218d0780aba901) (l 0x257e191084522828f6654743c0048a53908a216c08fff210300c270c8fb8f222aea6d526bdc3730c84574138aca2ed0948e823a5e8e2f852303c11925eaac2d384204345a1cb52b0780e878174a048e1bc5aaa8202861c5eb1828e62057655db512bcccdca73b282c700f037c0d08c14120101e1a03d848ca4819456f9452f00 0x6c3c0523edc445a36f0b32e29cb6c0a51740438331bd523641d1641c63c0048b961630e50b32e37cb225f091b714b0604383007f0d46185236f870ddca41f1f0406ad2062a9049550892a8493347ec0cad92c78138b0b4cc4a2688e823a5e8e2fceea7d6877ab598fe019b83e159256515be53b94004eea8a5fd30b350b12b0b 0xe59568900842d07a29583c03316ac4eaa820ab81140a1871822f58c14f5455a7000b0b44ac1e004043be00a6e018ca882e0baf05271d5e832b869ce204ad3a700b709c04a30944d11d0e2aebb9a9c34a12dc120003e0b05fa3d14ac1e0a91c63641d16436c3c0048b961630e54014e520a1a10b32e3f073973a71942068398b 0x5eb182a3582575592545fb828586078eafae91d17a164a2812e506302d421be61e93940f4c232508ac208564b8762825a3f603c2800d0561042b24caaaa4b8301c7b7d859d8a99b86e21a2d13b2e1090ef2cd42c574a0230e4e330f547a40d40438ca10e62323f6c006a4798fe0023b55963baa3379eaa16358a414a11255379 0x697528c0317881b4abd01940d9022a9eb81c4aa6b913b14f20273bad7832814cde815a4653d01809785323cec54b8f565026d836a0a5e00cac90d54d90c49f0ab260c00f10d0c1b0c17007a2e7c052b14092e1d8a280361daaaeb808ae546099081a8fb8399f6b2aa50918a0c8088b56275028a824a142ae0457655db530e304 0x25404a4e851a062f27a58ed45cb9a0440483498ea8220f8250a94a8ace9f2629d99baa30195b95d01e9d22909f92837e2a4930223a20a2e1e2509d50441f04a15295159ff20f0cd171a0906548942a7c98a6fcece7e1e69d3a4d97570dc0331fd9853ed63150e0caac5c2bd42f40d4c30a9c6a1512e615ceeb31a8c48cfa5a59 0xd0c6acfaa0628f8f0cd1882c4569c2103bad0b629e83b348cf342c9c2c5d49b86f9198ff2b278c1b45d2962a647908ae82715945da1291d17a468ad7a575d8354c32cf153c94f0500a20158f128cdf6e2b0ea2f27a5cc8dfa2f361987b0c02b2b1f28eeb4e6209d3cd03c1bf4c98cc3d871a9454d8a2968b151a90c8804f4ed5 0x6a5188142b16b3f2b2c7994ae208a59b8caf04dca39caa85e05030ab32b81a9166a5e7c023326d4df8135dd51963c8a01c449bf47333257693a0c67c2ffa832f531994ff59551fcba731059a07751da8c1444754bc13140717666ea8cd40a070183e423dde57cfe30622b34088c417549f80e27694625d38423aa0889f892a56))
(n (l 0x28a5f3c2cf2a49abea7aaab8a493c569c53c95e02998bd182a1faa4212e5905711949fd47398fd0206a812846134d197670035f95885165c139295e75719d236eaee552e9cac00becd0df3114922a83e8b2cac8b552d962e4ec828308c019d990031802fb3437cc45248a287815de61b15d703d0d4936430003063b6206a17ec 0x98739152a1f1f0348b7905271d5e1f2134416503b016939c43140378f544a268f0c72b25aabaff4a2b53e8b70232be5053b5e585376e41e00923a5448c270f6808085b1a1911e01e02ed55e5129c0a220a3da2e1474f0e748e564b5575d532f5e355cf252f56443c11710821875c5c8bd38fff370812b38acf2b90b40aa02b3d 0x1f0a94ad76b3208810dbf5d5002260bd323b59a029f8724d44855a838d32ebaa945394022a6a0a822e9f2398c5125404a52d27418ca367d4ccf56b79d59c5219d10204ae42a062978e64751787181eaaeab7a91754b830ac41a016ea52121190248c54f2e3a544c1ca38a5795ce5ce9c65081a0e62db0f00bb521b64d79c40a7 0x6179f2f6bd2bcf78056d9eea7aa9f0a199c14e34402b1963cea337f4c10cfeb1dacd014fc3926a24295e54c16d41cc4cbaeaa0ab1449529ca010094a5a4e85198010d4747aaa24cb03302a1abae0d58e07d6a414e4d206205112658198150d5d706ac70520f81a46f2a4c23c92f500df6a2689512baed7a0b9d3251537048042 0xe75333cae0e7492a0ab2aa40d72c224b654fc5211820d5bb16383488396f040e22f6e19d4380c337889f3f847c223100379593c60da2fd4b65323cc344996144503d0e40b85faa90971312c70690180bf509fe5212ba9400210a52f660713a4bcef045da2caf4717c2fdd55b8c803188a8784403730e8050a8e40d5d746f6170 0x4161e03a984aa06c6ac7885c1b8a2a004620b1f2c6aa9b2a042ade853a8cb1eb5010982a36a760f22e07383710e58ed4fc6f8bdd208a9722e054b05e86001e8b552dd5d40507004f357d65986c50557c56bd2bce7ba9eaadf0031802f860664cd05aab7e9c74bfaa2ea37a8e0aaf381e89341146b550546a43100943224e8cb1 0xd62dd1c2a7ba2108eac38fb9e0a13dd625579400dd989ebe70852d30a84ab16a7516355815d0b757d0b839ac0437cc492729605a40a9e507d1250d3d64675f6c46b5919d78926f8e3a4e5054f283f690c6224a0239acca7ed8b422245ba98c5c0e3a011ec2ba224b88abe815bd50f0b118272538c2e5188433804036c532c7b1 0x7280aa5924854580e2808ac19645a09a2cb0922547d4ec1e49296e853e9785999ecaa832e7506038f6fc2d6865a1d4c25068e000378539d0fd57714421f0a5d0f21e000cfc482a5eec7daea0c2549ae1473d94f853c891a9746c54b2494b742832f76a5416336955cf5d990a5f722822e337b1ea81fc6515708c5ea4140a6600) (l 0xe72dc2e01b80b1c0490b43bf1095e01cc296481f3202ca4a7fa915abaf296d1aaa1ed8a37001b9680011f5bdca7808674214f852f7e3c801a42b620754c1ba5af2abe2832ed22b4aae7ad10aad7d3052fb4830eca028c37108d392716e670fcb35c2aaf5a9fc3313faacaab329f8a71e04331ec02cdaa6433884058790f0006f 0xe0ca91ae5355b832a1b880a1004e11757d04811e49b2be6405575c03b95252f8edeb8f128c82a9910f170b72385c282a0e851824155c0e701a0788c7f9317d81e88ee626b6e05c3689365901534aa929201711e24e55464154c887adc2f865394540a6385c0d42ac53dc60c4d53652fd0800b1be0c7f05840ec4bf119d1357d0 0x3a985ad0ea371655c210aa8b86d10a8909482b1c2a64714e0042007a02917570d47ebe943aa3754ad589abe8b70498867e2ee0590e1a63102c2f967000d1485ec0f4401bd622145c210aac7e9b4456a170fa1365901534a4805c47893955190553221ea72c70b7ba3a1460c4d4f456e31354d94bf42002c6f8119c1a18fe3716 0x3c25404e8b57c940391140e1387b941a592353e152a01c68155d4db1f443111e596937a964558d55d4db1f446300359684f8581b4298d1e57a831004594a01bc384206a3ee4aa802d9855431486700e16ab36314ea616b432cb290955805cac28a6312e7b05956c46108554120b0f0006a42b108b0330a29f4ab055e57c2c197 0xfa68cdad56ad5d6514beeb501559a58c9a462421ec56c548417cf09c1203ca19845a998af9ae85a7d087b8c020f08b57cc660f284848cb1b2a42a375183e423eb5512bd0354114e33d8a5098199f556a9d1ab462be8a01a2032d41a206a96032acd789a3cd50055a9484574138812078aca10d48054c004496433806782863b3 0xaa00b242cf050f3c25403809ad7e8800379553e37aae12c94b30a820aab340e6a82022ba295bd579553e2d4928f02d3aa9c48cb8bbba51499f94b785550f2cc98100a12a57905460552a5165dcd53415f2c514b6a4617755dd55376e15e45523c904aaa8129fab242a54038b5f96460d68f5187e6b15830cbbbd4197a6569752 0xd84c080540d56d500caaa1144001beaa2f6c23502d4eaf9e09d042518a090356f548b53d84c128545927add0b556591a85219c532b2b90a0a19f56995a75a2d419720e8d5a395f052d1494a9f0101c095353d8f2a93020140212095551e51ed17081c51ed23ca000ca9b9eca4b16e0281b9c191590cee0052c9c2888b452407f 0xe1e5112a2a1ae4b71e7565bc1e5d8b6870ac154de43970422182e16e0b092564a536d1babb38903ca12125ac86a90a0ab12bdda56bd5b159656635fc98f28901e510c5b9042150522cf01cb5095da56bd50675055b159654567158fca806d82a82a7309827418f740c43182a3d1d82e0c204b0142dc308079e000f1b8081d453) (l 0x4ac6ab6aadb2832e7d6f028a5fd309207a8cde815cb48b6956bbd56b6598d7359554e8ab80040c4f32ce312c1a7efc34d4040aa7069e2a8c0b3ae0010313ccb38c4b069e070144ecab82164263d1d82e043bc042dea902d741886479b8a4c5b4ff101a85c2a4df8f4aa7c44f7952611e5097ca88029950f2190201a540ecb188 0x8258155ca92164263d1d82e005bd4750a46003c144d8a21ee8411192a3d1f06101c8003250ae1a73845641491452dc02888904f004c92fbccbed992c0e10ce5f29a4dc212a852d68aa18eccf09514436aab5fa2000dff51c9398259b80beb81401c5112a2caab342dc490754596213a264b51ab06e96992d881d5306e96b3fb1 0x208b10f542164b4a2a91ea5b3e30a92c24c153a199ee1cbeb12ab06796a55b258496c156297c2d8d5a5d6985065c663e75d647ab4c07912ac706911328a4421204354dc220a3197d7742088c951e8f83080003250a3916939c491403720b35884109772bb54d0a887aeca498c2b21aa21855b0f47c112ae1000a6ac006a3c90b 0x2ea440e05bf22400807a649542af9be5404e50c530ce8cbfb251769af42eec12ec3010c920157d500bb42a0c0f5cdf0040caa962e06b92dc65bd0e543543211323c6252ea01b8ac97d5745ae8156d0b00e02800547a4f6af830808476678510b5fa1ea852b64e3a2159622000dff53f96df5892a43981b50b0c0e0b5829568f1 0x2a0a8040c573e2a298c889800462006e667dc497d45a0e60965897aa5a8842a6302de11424159350612faaeaa422ba20481e2b284352015300112590cf3b28eccf09505a57aab5fa38a8da822e8ead2ab4bad30a8d2d7eb632e504f8ae286044df335d48f59f965c490c11638348c21132a90b1201e7879424303a45295efba9 0xaa807b143f64a85cae013083c22ea8e2a06a970a04301b60c5b326a491780c5f150a158cc9b06af397683003af03b33d40f00eadd17d5a4d920aa7c4c6bc08a0c0415188b1020189902556bd326aca29a1eccacac92f518886a808b6d5f150116f38f432f806e11a1ea81a944a316c5b178238a970029d18394100ce81293e62 0x54f7a9c63c08e028bca7a464eb862c9b355a1fb501d403fa5550012b28ac8b85f282dd83081347b2172e7ed4b852b2800c55050411e71f1533fd4a552297df27fea9f885a949a800eaf8ad68a75405dbb6a4cfb90b336491d0b2dc5f18cccf1cca54f16eaac5fe01b78adf2ca6a19b7aae33d44b51ac661d700abc2b4d2dccb7 0x6300dbb594d4336f55436f94f05dc3094800807b54b81e2b8328a82c838374adf2c5ff522b78a667c34017687ae7442d41a130100b93515c57c596f07b95f152e8e7a5895d353c0772cb68781a8b2b2ef8991577520088fa1ca873aaa83e3daaf7aa39ba1813023055222a6a2ab07e04015f72080425059595504fdaef812bd5) (l 0x4383bcab0ad06bd1059042b31d82a019aeb32abe0a18ad04afa2859b349008e68920230d1c0057033fc05500e9a50cda257b94d941182a8b44c402b3b68458200652d68100d9a80d4a2b11948da0030144aab2b2df89fb512bdee53d8af2ef02e02e8c5d210b616edfb5be50f6a555018dd21f11e0035de8f8a99fee426784c0 0x9a96a915508d71510cb2a19b4eba017d53717032cabeabf90cc8022ab25611aac641e53f271a859705954025ae067f859b54c10518efc5a7d4ccf8bfcb2efb53cdc67a794529560b2d86a08bdd0b312e00b0328077628c438500af92ac8afc2808059787d205a99fe200bf18804feaf8a8f03cd55558aa5609303e4b2ae74a99 0xbbac94e557f15c45b995f082dd83081347b255fdce056b36094255792d4267e0155294b8bcd1920000354d17441d634907c2b83dc7dd6fc52951bab6402333fc63333ec55b0d62ffb3d5c6781d5e7514bcd357d15d0419a2ab25611ae2bd9678ffadc71e153d8814a31df8a79864b2efb5333d7b5ae833ad006e2dfa9f552008 0x2840ee6428aca5c518c6fcb72964593955e729879741ad18b2cac8caa7ac64af9abeaa19be58e60a292b8cb08cbf795602a932d17513d45645fad9b1b34072ef91f22fce4cbe54595941352c02805735685914a67bebe052d1f649cba953d632559568750117e34a9856b030a3c000be95fc510d044e6af002b78d952e8f828a 0x563e68922b86f4f38f71f75bf150333fc6308db14667be5cb2a39d1aa1994a9a755453b01281f3cc3c808a2aaa912d54ad4c8536951c52e2e2a8bf9958005707c84642800824c0f87f16a57906f08e554a2002e1002f141d02a4e111f5092a494143721d0319d40142289e93052d87cb236899513c124efb3cc3c82a14b413d4 0xa06a99fe81d9eb17fa569c28aa83440525ea96a9b4a8f24714b8a83297105776741700d33818cdb13c82394128802005e1d9527088f834688a0a4f049394c3b8fb246553d63257d15f552d50460aa4cb45d4b4500ab109717f2b2285673ecd4a9eb192aa42b10de849f8057c02a72e2830a3c66cbe95fc508b5d8710ba1e0365 0x48e94256a05e099f01900a9a2e4d79baa133d7b07c012b002925ebb0f01b2ab1f3449031bc11d70de9e71ee3eeb7e299fe642ddc0491cca92d0bfb8f14170a8080200110c020d2a2ddc0a11b240866ee08fa3d687552103bcaebd994c0e16eaf650c6b1e1f40ad14b1b0164a7ac64af9ad347c56b253955c457e54165e9f8818 0x5d17fb168aa2542b6203f024358e370d0580555b4d1cb8b0a0062841369cb6a0a080504a88f970aa964e5cad492f2987728b5965646553d63257cd5f457d54337cba1d68f5f596501bd1e2bc02a5aa4539443147c02795395d41851e006048be967057f1504564a3ca71141000c96d6f43dea72ab88a013dec206139cbe1004f) (l 0xaf9abeaa19be59005956875a3d44317866c9008a0012857e540401892403082af54c1058f031bc11d707b97e299fe0b2c5ff62a9e6e33b2c18e6170021c15fcc72b06544f10a006406ab3285c8a575f18c4006048f816a463333efa59c1652437279001fdba1d14c722c65459dd1550af64bd52d547923881550a3530022ffeb 0xb8500314209b4c14100441cd35a0954f58c95f357d14337cb5956875a3d52850310480616f47e54042487b867f804c61a2ab017d51215742708b290c7d82137154f58c95f457d57f24004211bdc33fe5957cb0cc2959a752096e21409927602421281f17a38be0217d5558962938b690c6fb3f25302e1b8b40acb2aa16a7ac64 0xa3a674a6d55d7184e1ed085b1a1911e01e037155ff4596035e0e5e51192b4a14ec600c14ddb900a6a65a5459463d8d57c88803885d0160f0148341e001070dd225af55175447d042dca0111014a8687138e22b84b552875c677ea82689a9e400c2c2dcb2f29c15d252ea29031dd01a2caab17e5851a918cccf2e05301404890 0x1d51b54554f20060982d5eb5a91403d8a1fb4d4322203e052a04c3378294718180b05fe7128e68c0384a08e9315b48212f943da9d54045805d8f00f88bae5c6ce5e41302c02c465511f371682518f65a9429db0a08cafd414dc8eef720f00280925a596d72220042005175a9d51454896bd5269fc4576afaabeea0513151ed17 0xea770e62a7880cede2eb8242165d230541d1829b54160160fe8743c0048a912f5220aa2e1e9f4197effaac6e3153a11911cc5b60f04ccb822d34aa47d08b802935f7f2d86a0d621dd48ee4848c078b001497149c23db27bcb01276e23a3e832fe5450ab1000b0520d0780041c379d0e32b88ae9aad95040044916bf55c1492fb 0xa2b588c0982c1b430568438920a7351dc3d562e83945a1c824485603aa5c5028a8a0f8ec2500eca77063f8cede2e811d97441d6846d534411d5e47f4250c7f717c03332e08b052848800f2c0a8296941e0e80492ea8d01a173a0396f8437f0e463f8107fd563719421337316d8780782665c11548f760a8a1281f2502a473525 0xd5b97109c14138ad62aaeb8802706f25f50f80502e4c4ae2f90bbab16615508015c8e2cb9a106438641a5f4a11874aba303e38d44e191e1f1b3092697904c0b00b287546149af2b524eb612925e8f29e48395ee5a9d403d8a1fb5968a5a215f4766d5a04c03bcd65c5c8aa081e02497d4e05d10fc2e9405088181b460a605d2 0xb4c685007e0e6a03918290df020e1ba4c2d01f2c8c2c138a714c7f84dd81b45483ca9386cda24beaa103e01412899b8be217d113c087522c8496e595d70a055dd48402e8a493f8a1a9850800f10582702900ae31fdcd4a10122e8b30284ccb82002c13831fc08386e71acbe8643b44684304619065080941d4c08cc04c5c9442) (l 0x403438c403d8a1fb616a9548162ff4a56c456c14f202778acd6b84a8077aa905f058414f2f4a80bbe0c16080bdd238b799f68865c28404a4e25715c4209c5c16334a16c3554924c5b959a568a0f0da35896d53791ea94149125b96575c28156257c8286e4a1003302a84be4460a9852a49414e6a56d2841e0a12f91282a800d0 0xe21745d8780ea64aabaaa20aa55031a1c59f8ff51e0aaa4d97155592a389aad5824c7902103e591f985453c8a18ec1ce17093854d9442f4607c1293ea9a2a9a2b8be71a89c98966559f1430da37e09298fa24f556163b57f15fe55453b00f8253cc17438d4d15719280b84e7310270a9a2be80082173a2dc4cab3e28857554 0xf456a717c5c057767031883297108494e805323c1620ca2d67753b888f9827202b9a2be893d558500c25b9eab354695e25b0d492f2994a29c8b1dabfaaff2adcce18c2ebd331ea329f141ac439482c1702a1b45312c80b432ca88050d394b5da934f1fa40515ab10270aa9be810be0962ea741009d343e00260ab81a925e116b 0xf881d26b4ff9312f54029b5003170160c60ac322ca0ac280f16f59ab28b51905830b8151312834b85516ae2f974afd643eda27c893c1dcb48ac2afe855710d2b48f28dc06880a4d9538538d51c48f298966550c368df880c28b929fc90136885c4b2a2a0114296bb2cc4a83297105776741719c1e40800684e0c7fbcc865c2a3 0x26b7ca985f4585153219ea0a924c640da8a8a2a1498371182f008f383ed326450f80528d5ac534c081e0b8b5a9bc108912b06d403896b536d1be9a6242972c2dd826afd51f21597a4e31c8b5ae664c14a0c604a28c4e0668c8f649098c8f788acd633c1941170f801a20a315785178023c161cd31484aea50750aa939ca6102c 0x9492f9914a6070521472d24b4d2c7eb002c06b260dd42201e402b0a4c2ae13878816782c3a574e93c4290941bf016f509883174216324c0ea0af6110e55c695203c8ed183323fb58d53a10e9a66e33223988f0522b84a88783ad2294af523e6450e105af889f3f8e541ac880042ab0c801a20ab546874890ac1797aacdeb86ac 0x873d4ea0eccf0a1ba6ac059f54035e95105f4bf9a98558c088306e9306ea078a92575d419e4e901c48927e18fe161de202bd804882784ed4e64b2b83aca6aae28860d73c1165198540420c67315c5108540a34596784fc9a814fd6a0f95cd0c51464c2adfa52d147e989c3895b85323fc456ab19af4a08bdf5826b7500e735b1 0xf42058b111b16b61539dcd08162c446d60557945670500720a55d8a18488f04873c1f05d00985ff392e20a0188741aa663b000fb4d43259ea0d601012fbad60a882fc585d462187a3b05c18c20af670ae074b9c1cd076b30a2e122aa5d0962dc0503738322b219e33c2567802608ba72a9ea88014bc40070f0444d35971085ce) (l 0x1c0b2e1e83b33c1e400eff57e961a504c0cb042d3cb4aac0ea532455bed6755c4d464d8421caa2728959dd54303860ed1e285935600386bac3878a823b5c1383100c7f2c6c7250447751b54163c015c158064b8f258c2170b709601c8f0510b893e6ca00ae0a8955210db4ed49af2582e00d4155ca90020726d54065165a24df 0xb0e8a365250a71a945d78b27014346f21aadd1415ecc7212371524b88e354f95d35f7210021091f501542547123c8734a1282cf0859784213b0921426ea22b94c285cd86e6e838d53e5fb908010856aa4542a7cf954251ed0e686e4c2852cd9420042578ab0aac4a0a8c0779b0a9228acf798042657aa49790c22765f2729528 0xcc40b1819f092c80bd7a663c88244832192d3506b00829ad14687088c4a30dabf6b7e2cecb8a2daea01a204ce00ad118e6010e170c70585d442b6d5066b00c971e482c185c12c0391e0a217127c960b803505570640e4daa80ca2cb449bf9b283352aaa421b69f2935f799dc4f1a102c5888d8b5b0a9d62594950ca21835b1c8 0xd0c8f60560752182b21a524bd224012994cac8cb042c12b0529b8a240901cbc316d0e1553a36b8109326e7c00d89046daecffe4481e5650fccd8a0804836ee06a549422e1cabb0f0266556a9e20a218b8147cc55810d30a55d6859aca0df932282df503b2c62387945528a86b92dc65bd645d68e41035c12c39401fd6859aef 0x5895fb30860ac86954ff1b92784ad4ee1cc98170e584cb4ab1ad08b69a8860d758a9cc790b1ad78a7022d127c44caa5810d31215798e08814181fa42e0d74024d4ca35d45399f39e127066524af9552f61d4b4a732c662704224aaa128c67321559bd53e0605e14e338cf62a5e4c14a14aa12a13919ac6a0a8c0778ace792986 0x7900354f225c6c928c031e6a962bb5928a025d212b78b813078129e62fed3242425e86d1b30b90987ca595d84a001132159471092f105045c2cd99053805a2ba282ab42d52b80a9e62523a0e5e4cb022da31289046e2e89d9c48041bca891bd24f80d32803c17070a2e970c650a6dae891204d5800d84836ef362cc8b7bafc85 0x5ae96b953cf1a4a42575280e0008c65065e0efce901c4beaf653054bd7d3f098671c8596047e208b8c4b362c40a01d52a883065ae14f31d0092884eda9c4990ac24b15427358a0a094041683d16641c418166f94212c5c3d25aa9ca141412da4a3d050f2bbea22869f87aa3d288a021c65087316d8523d96006ac587945e25ca 0xa0e52642916e266128ca1b8be32acdea314cd4a542f0f202619ad78ab5fc5ff8cac46a01a2070e12b5da9e6418c8c3b5a4186e5d164e2dcd382a19accc1fc87d43354c159a56516225108790030b0780ea6249602c83b173ad6e76c30f79c0c6011b21bce390e85962e6ba72d2574661432565944e1e4045c6359b5621500f07) (l 0x58056336b18af89069ea11f42be99a5078b72c44856707953aa3c02c552ab1c390ca3295f80280871878148f658ac29902325d574e4b6892cb4222a1aab2aa8a2301dcb43c02c0488746c0a914a579106556215810091264dcfbc03c0a47adc39d4c1fbd002448d1318b8adc11730c420225032ab0fa8c9f3e2e167c1a788e80 0x23c0750b35295027712d78ab5fe9cc416681dd6228447540236437b1400141c5d98388380c337889f3f847fe208fc36b24a946a4425327144e53cade13a470690118a52e5d60a556647b48872264b2e03e1c0c812817053ed4041106f00efc51adac81c4892e3d514756d2261b523a0940cd4aadc5f1585801e0e282ae6d5010 0x965c53154cd4f01304cc561659b52c07f1601dcb24ae102094d5adc0782a0e250b46dccc762019bd5b1471000ff4dc5f98984332aa906d977c481ccf0e378582094078da369098f4760b801400898cc85651c424bc6141170b36380cc2b785c16ba292aae28eccf0a20c6454ab019a59255bc494a09058711c672d158a991e12 0xa9e6518516a458556a1584d6a058494a64a2b29c1d6815c7d4126d2137609927602425abc046cc565125e32a08b859b332ad9d7452943e184b474129852d64a3ca1210da976a441ab5cd7bf004292b64a0abe6f9501394314c33a32ff6606092043026baa02260f5c0217035c96e32de992ce4c8f1fd6480c09bc610308e001d 0x69c7429bd59a008f1132231415ecb4181eac2309e508c15b97185bf539684643c15840926752d0440562a64976c2822e7f012266acea90de1600a187321584a10705970821b41f9232f098f0804296afa13455b96dc428072012d07dad66a30bcf97d96a33a8262f0c8f0b98da86ab512a6ca9aa9e48bfe25500f0b578d7cb5e 0x205af962ff15801a956135851616508966265c3166274203515885c72782b72847f051a8f053f02a1b15a128ae301c0b05213459753aa9d25019b41f9636a13760cd28085650cab17aee82c8a68b8d2e36a5a0117ae8a5a8f40503b33c0644840b031d968719c861e4a7dad66a9aa9e4323c2d3bc418530ca7272ecd2cc51581 0x2a1c1cbe568329feab1ac943d90d28c2b812d132d965c49012129b06acca7ccb650c12e2485744d94e65a56f52e14980129355c4e38b5f2c2aa08b9fca01a207c9e7292991e71bc10388a65028442530f829691308a3925c6400110325316da4a729cc5bd535501141173f94034401c0c8fc7143657c9e750a94c9497085a097 0x10858456b37e92b148fc7125030be3795f2666308a016cc026dc0263416bc34a3ed7444c48c2432dc026c32cc15acb025956115928adb8c1e32bd05352025041a0020e9905d1eb052b86e93a85ab295f99835a88aac3bf43f1611508d508530b6ee147a8b2e4230aed459d5692143e16b42ae46b6aaa8aabd2b750d97828440))
(n (l 0xf004f8b6f9103626b905157504a40a2801074d065451592605f45a0df9dae38811da50d09250003a7656842a08b5f2664e0c60067aa69284c8928001d342150450b6e2e7e67554c04f04a6c74c0075e998f5656225143f1f5a4da8b19c14b616e1bd4463648c98abb0786dccc31b1845007d05b30bdb013698d11c11567c8280 0x20b76014640561258516155b596aa59985d108587d400355a6cdcf1845007d18670bdb5854c69537a98ea4b52a88be028ac00d8800210b08a8cbb3f4bf12b31f5a4da8b49915b6e9548f4d9b9cac000acac44a287a58a6563c10401041961f5451400324c0b4d9d17c002d982d796142add31a3090cb72c2b440cb32c081359 0x115a2d7295529400f90bd1925232212b4220eacac0057c4396744aeb2d28a436592ae2fde6db552d6ca5bd9482331d142845fc014e481ced4b0a0cb7c1316402ac1308e5a4b882d14b942dc6da552947219ba4a4106c5792198608266afe0f584150950219b2d85014e8f94202df8c35b9854218250b7e197e1b7c12f441f8ab 0xadf89583c13370fcb374d442822d35998872c4ab792965579f033221402f9c641ea426b053e232ed59cac2cdd350cf699b80ae9ade408a080b8ec7973004777f20a186f450ccb58b715508014e481c6638665b82700e6105032026c170d8b271504c183c8e4c8823dc033439443082cf6b5d717aa0df4b2b86e0d6422da50a1f 0xecbe10fb0481030fe30f6320862dfc00f0011538abd2199eafac14575556064c3b8be025795020172d122b0ca0d6d715600a7265e19a10170c16fd8b209847092f58df67ea865f92402582632ff9455826ec082beb1f10c5199e30e64cbf9e40abaa77961fbe4ab6d2c67082c32a8378450a4ce318446d70502ac320aeab2690 0x135a3572b5b716dd57494131cc335354a352a9500b83ea0b9e7cfe18509926aa5d6dc504986a5556d922264528ab6d64cf8c7c1406410e596565a5670eb2c7d024081904316fe63057d55d5048105e542e5a2456195637d8333dfaa49009632f835a083e0ce31f4eb2048109106410c5bf98c003092c26ad7092f5596dae0834 0xae559642a0a015d78c812c48ca42ab0b28e6997835908c2b5354609b52050f8a2d1cb6eae58ae6abaea176c6a1605fb800786c420098443207042d4be4b0b2d2cbab330be7ac83850400f06b048c6b1e1e0b29818a2d1cb962a9aae37991e21c26b662e46f95b7954e52ca0019a60bae8a0174d5e0ca5fc85161558000c2c423 0xc334d90a8a00575e3204b123290aac2cbcc265476a3096889103622654146b86414e21ea294c9c7370dd9846414e338bf8067834325a86cf1837942b92a1fbdd8ab12e642efb44644a5f4336c171c335c0aad27cc265476a30968891132a0556624146db6f83121ea19b86f0506579874056ce0505528c829c189450bf90620b) (l 0x80087ace896965c50bc6670179c0fabf00910f5bf98c160589d563048e32560cbe5800a50402030aa542f181f4ce3180ce30106c087ac2cb5622a56ca9105894020c3c16fea45814361a8fb95a2866337d53299ff8a2d1cb962801e4ca320a70aa4b8b2fa19b6d11a12440cd70d88155828d71874056280c8248a3c293400175 0x41ad5cc556850d86a3ee574a67fdfeb682d5aaab28ceb2daa122e8580084e41fe455719c0060ca3b58f1646554d4246348441c0015e84bd5250bde0cbd020701f56b585cf3e7f66aaa6a028cdf23336a5adc617ae52a0222d589d43e5ca971a5b296cd5d49e7a17554061aca6542f586738aa2dea0fa680d80b0024028e410b5 0x1eaba991e798c4495e4e00aaaaa44c43867785405f7457e7e2f0011525fe75a0be63803426957554121069c957415c62bea284583f01c074166753a17a6050474e2fd04a0215f4e4a814048167cf9f8ca3295e1a7925dbead72f441855ea97a9d686778120bdf392ae82f30f40afa8a11883454adf524b551008c5141673804 0x6c9302c557a0a2aca041d150876a0ba94f616852d80441408366862a5054d6cc311ebcb18361fbb5cb79aad2adf028db015600da0268f64000c4595778b140432c42955654415b3431469492012c65f20b8e5442dc37b0033cc83fcc6003f8535acd8b899c0033dcc50d8e9aaf4e4ec75717f2f5b917a2e33a38e67fda2aea28 0x9b08ada1bf9f1fa088b73b009b20a00022b668b8328009af2c60d87ee29c55404458ab400026cdce56248197dae5bcd5366e72b0002d2b1928a1e9e29958f0a4dca5d0002cd323a55817ed03351a50a68628e83e973e216a3e20cd40050613bdc00bc56002d79280889a44624d600134852809f0d28b6f437c20395649bae6 0x267000cfbc999ad9eb6928f6b42ade6a998fcbbe704cd8180d03f9f8bc0045417fc177dc03821042083f2465c502baf41f04004e6dff8008a9c546d2c02ac437e131e10085594e0066625c33dd107ccca59bbaaaf7ad2b8aaaaca020011834f77544309a4804b1ed6855197f3e2649fa066a17edd2a010b433e3f4551088b73b 0x1309017bc7ffcd8a701027b476d4223f2113f3e06401995a26c00764e12aca496020167408145c83f8d0340fe1a7b46294415cc511163602ca6049ea4d4181c02cc1c2f6833fc3a0fa542d50c5cf83c22dbdda5eeba0c454bca09f619f6179e545561531a84c2799635f68852e0891051e163a8b6f30526cb1d50df108c7362e 0xe813050826701ceb4627c341d65559420441a380e52ba2ae30305832f57d4508b03a5c61068e030ca242128bd2c75717c044740a1e577d5f50d3c92ee05178d7af676e189b030ac16ac4c8140305c306c14bdd160e2cf80a5698cbf50bfe0a5e071662c1a18600d8e30092d544023155059ce035cb992ad2a7561b0d47dc7414) (l 0xe48a2258a15b03c4bcdab78e928001a0ef008325e9401f8c5591d57854d1f419112d66630be419a9571c5717c2f796538cf19c3ea8e3ac7902d34b9c2fc6ea533f6febab4a21b6143260aab96690c68c538c51bc06468c215089555a236b81d26b570f29a49ae482a582b78708046758c394c1826842009a7564255c972656f1 0x92c68a0ca0026bcb18377c2bd87e12dcb3e29088285e14f52d96658076ea999e09632fe68b74aec82976af02618b305b7173e62bd050814342d332040010c1e6dbd7a589d4266065b2c310258cbe9e2b3c18c57df4774ae38a3078250411c0bdc007ea9e155310fcbd154aa883bb8a11761552a1dbc000172cb62c68a8909959 0xbc6a68fa989061908916b33185f200d4eb19c42a063cb291c7419206edaadcba92da5719d24024325d6a3156d4c8fc8969c5ce97075bb155c564e488263c6b11aa850435c10dc6b51220558192a3190623186538d72225d9d4687b522d8a686c49f40fee0b44d85230c462fd818485e940c45f3d647ff96c81418bb18b72d8b1 0xc3d48896880d130c1eb0a990f62225a2101a1af31a5783c22f0b533652e5edf5267c32d2aa0823919c42ba92da590167288572b53dc8b53aadcaed2818ea18b431802dce7a0c2e67154a9f13186133f09ea444b0e363910a711d5bd9624504b6653695350ce08a1340008fa9909997f27030c7a800005b8683bc02f8a00fc8fa 0x404778e257813068d88e125e0a11f5f70b1a46d6664e0c60c314c400222578d51b50c3e1f80a0814eba9990200c1e6dbc22186cad17c58a1629518d00c0c2e1a2e7a94406899614345c031ea51080d0d7c993ac0988fa972e9f2b3c18c57df476aa8462827cacf2f42b40b6e013d7c55b5629554d0888842a7b22280c6830b9e 0x8040382d1605445c14fc030b67ea21704a719882702c6b82b14acbacce8ee053b197d600a331f83a801005f818444b5121c1f8580b82e4e8e3122ea45b94ca7dc1cb33fc0c79652060cec1f7ccd463462db4aadab8ce19d68a0310a511c07a10c63811de3895e5688be02899c214805d8a40481b11feeb82835a1480644701e8 0x69ef02828a7535f5318b410a54217d40f8b0b4f02e0abda680c2522aa5f270dddc579979820aa17fdc9abeaeb2800345d6036eab92b8c90c0219885a38f772d1cb6d2a06f1a818f2ca149419d83ef9aaabca413cc025581412d9c252d6a8a2a70acc7a589aaaf28088d15e55010af28023069e0015f5345d5d5b65670236b1a2 0x526a287b30b40835a92cc20c805b81ff9ea06130043006b2d09f0b03685318d9ef50d40d7f0e1d9533fc7447e15f5b3010220d0613004318c00d65a13e1606d0a631b3dea43835067fd9857d41ff806186b776551b76dd572571802160054f283ec62b32b33a3b814ec50f31802280bf372ab43ee18cb0513293f8f2e3eb8028) (l 0x8120289949f17c66b3e3650118624d8b02925822edc2b7cc05051b17480c4cb0c67b842c0a6111d45f5a32e3c53eb07f6363e72b21ab3c84c50f1ca34a5b204b197c1347a82ceeba8a6b6cadb8a8e3db6aa1818e0101156153cc2201aabeae12498c5a0188ce17d0a949f581e0a21bd725a2d6735719899c058c05b9064f5352 0xe520c6d9d651a3e1a46018f52884076010771112bc2d90328060037212ba9974bd4009f0fcbd40fc95a26c5a7d074f5068f8313a287290a4a1f97a87594c6b9a9701901a1ae8cba04ac55345f522c0a3afbc2a3910bae1508790166ab70ab9aa485a9d1a52d92daaeaad805815544496dc2fa58085cd71f531a62e9032965501 0xbcca0007e3b0bfc0bd318e70cfb17896d55785b20cd1a578d5e45019675502e8c71ac07f08317b0542221f12daa031c18accbfb32b28485aab44317d467c2dbdd5579967ac19408001b90a50c56018e16194214fe80d5a2b441d26c437d0c55a7d0952e97a8cf8027c5b2f680ca018010c348c5e27a8637d441dc5755461d9fe 0xa949c51b36190021deae51083f5b6cc2d48848555f5c2d6f0529b60f3a43bdbd41a7965032a63019fc20c6e6b3c76320b42a527c0e0e67359d56765c4ce00e8a9350f7bbab12ae805a0eca0811068065050b0286330408834b831b43d0824cb3bb0010b4a81c77d496407852e781d8b53925dd4adcabc2a02a830ae953316809 0x84563493aac6b39aa04aca5bd156a748d41271471cc649eab4160496a3eacdca751bc5c08f3d95432fa00049ab2bab78b8136c248000c824ea29786739aa38f51aba8c779e9540eaf57d14e4a71719e71510810b87aac8b09038191225065492a030a383292965459555bc5c08f375884a098171c0d7382fb89b94c759601f89 0x11ea82ce90a806f05a4b702dc6b17f9c0c1164355a15bc1e7712bae88140829a5dca183cdb7ccc31e648567558c963358d564054a56f65b29452f96567d5af9413cb16a65d1145a50296b055996320911002bd097b4ab9f320008f68b32c78ab3a9c09f16e15038c0aca8ade002a205a028291e10240d88be3acf0db64dcb80a 0x3010dceab42c67172ad2b31a6540d50dd4ec0c761893e2aaa21807d17b5a29484414bd9422018ce2c559d642ab2008e46977a418bd7b00259b9f0166f683e2c8090a820665222ad32fa8c81ed1087a686faaab58543e5cfd404680b1eadc0b71a8acb7182cef2285032b831f64694ec5e1a853c0598c7bbda2e8b900695f4b01 0x9d932a6692000088a93d49aab14ecfb845013ce210143abc96a5c8031c06788aee45267f038a559aa572ac207a91087d3157b5490019c090dd45c3783e33223aad3ab08b192c68bf9a56a18fc17fbd8a01232063c3dd3cd12b00338b31a91aca63fc09c0dd2e29566a95c421d63059f2f5aa57475c516f95be15f258e1473088) (l 0xb8ac64a541000c4b294352750b379508c95000c4b294352750b37c5c1f0e1f9843793b2204192d07b8600b8e27dc4a063e06a096e639f0349c191c616c32188bd8c05707d0a870c76918ab186c800a6c9000c06691f49d9192f008b8642c300fa08db518bb2228005004ca84549ea4d558a766641c62274f5f570dc0e58b8622 0x22e40034ac193d140375170de0f84d57323144755a756114c55462ae2b192c68bf9a56af62b38ec934276d0e42b04417d5ec8b16541000c4b294ea166f3083e060f322606b243c6453b0c8781f4c16ed274c4406474f80c8622f6ae0024a0fcc63002e1f449978618ab184ca8454800c2476a1a564d54587b323140dd305b08a 0x3d5564647c1e0a15b9827a22be6a39a4497c5d48b4fe9aa92243ca91a00b8669579847d2bb4c2ad40e75280275020ff10d0b1bcbcf2013ede0a9b2f4b9c411d35469792e48f00ae30508ba4a1e1f3531bf0c4b4f8e71982ce91cc16aa5c556f95d21418066e855a54438bd6fa55a967356ad34a072ec4022901a632061232363 0x71ab15c68a081645b206247d276466b07ff2eaa045062b61568d58d15645b206247d276466b07f8c6b2a4a7ff10a316281340c76400cd24152f057bf98566035d7215e576a933ef9ac66be2e06063902aac44c0c1a4ad24711d5325d756884093309d3692bb30d74273cf611b44cf815d689000d2f1864d12e48f2b64f52305d 0x3f864eeacc26714f0d34180635007308a0f7b670cc23256191065328018d53c26995233bd4ff48b771a83aa3225004d1984ab2324e7b0fe2e4133e56272d1e1f432469c062a8c16b450e0814990c2574aac2000c03122b082a8d158af53040032a072e8d1d8c6ab74312ca91a00c76400cd24152f057bf985663e0c2388e28bd 0x50a966f11727666400c61846527d364300c9d8e0054b3f29a1ef42de65986c8814ec9a541ee700720509f95e553615f55579c8839009e660175264049002002f9be19370063664cd12b00338b31a90c032663b5e425cb1434f658b6a9a8b282e6cb742de0b616295682801e5707306079adca64bc50201b60cae7500121a663c 0x6a19e8887345ab974c5c656fe5079882c6719a801f762ddab7ea8a5f711f751c83024adcb5904946250c1b301d981d79ea078ead03ab26cba2d054aa29f0442636054eac605bc228f2aaf0415040722ca0800620a8645d026d1d4003294ff10b010899c038556e518ae79d64359fd5e6514d5e71cc185c47d94f35bd79230256 0xac60c09d02154e810aa8053fd001543f94922bde0565611e744ac03a872340cb136c04b6456ed274c238cacf4a97acf8a3022ff7207d2744f6a34cc787cd4b2b4196c03397468ec634312ca91a0e61598f8308e238c40613a8ca1b9d432fac68c9f980fbd96285401a6e5e0912b12a62aa4563758e16395a4a60a18fc17fbe) (l 0xda80974ecba5accead02c6aba72824a47841b10489e54be1a5d60002485f0383ac209221565b6b26044a2823e18683668c2f883a6ce32000579e7438ce962ce4b17ff875ba868320b1abf96ff55b956f57b819e94b3bace6b3a2a64b3b2cccacfac68ba6a804920c5f1f6a158cc9b06af3e7ea9d1bc007a20904d4f3ba95b66c 0x906a1832030b355b000df2002a8c9a86c420a70135c54cff008878128245e2d7f782a68a97aceaa99aceea7d0233c2c5ff34acf4b3cab44b1baea0ba6a8649254928d3f35ca5a0ca5824434ec0f1b85c8cb007027f6051260e58867c0322ec8d97015b4176c470690f727c5d31416374a200ca3b6c3dc5c16725809772cf0b3 0x1b00922bde1a00acac23c7213a1715441782ceca9aa9f408cf0ab5a99ff3a2b640ad7c55aff2b92c748e2de2a88168071439f15484b0176004db1e7113f9bf5abab025910094d16785b11671f4499aceeae33c04bc152ad3159d9422b5f9581c80eacb13400d0e9b909d0570627c0182e2a019d15b22d6a15a1801c0b0340028 0x65c2b82966d5b0fc2e76509f75b2e0ca0cbd5aa19844bae5859332d4352c85a468bf2b656c8351c172145717c424f0b0c2e10b79a8a3e8e3b06197792c5fe19d45473aa2a983b024a1095aaea6a31bc942201c2b9f95cd56614bac9468aaba2a104c1a92e9ea2904ca0ae62e159289c96665d4544201d6d4180645009d02550c 0x412fc1546ab97c0d530b8f0369e30b86dacf0b0a2d6cb79a8a3effa8cdf3129a2a692a47b2c368bf80976dc061e94f100971a4a9e203dc1319be6d59ad1289f167e5d7134ca392876b762ad0a7619f5c2ba015cf5bfd6f352eb049e785008245e2d7ee8acfca401ee4452e1285dd5785199e8151a9e9612fc6f10d2a653c171a 0x4075834485a16b1015f09193641082e2cf0b0aae0eb5b2de6a28fcfcae2a80e764c00c32f8344000225d65b0000689654272185c1d451f0cc0719fb509f75b2d82ae33de4a8e3ad7e196337a5c0a9623546027498143a5250b828568ae0e6bc2830c614ca99382f80a54039152745a14e941a2161e381a6b32acdaa4a27e5699 0xd6a7e54ab699412f7b9072a38e01292864d5c750383d2d657c18402a5510760345620b74a3aac0a0166154b8631d15a054e202c52158845817ad00a7d2c717c2c197a284a27e54ab6996f3504bdf853a9bbaa06fda827822805c6796100e8331806245aaaa202c2b0502d7402c6eae2ab9eaf726d59f95a6504bc344112ebc15 0x25f5c2b8ceb5f844803a6aed296504a88a3320a031bb8a682c8a1503383d5e65bcd402492605d1d4942e0a15a1cc18004ac9a81c510b0261508f7356afa99965d5a014941d407176e00bf396a0c01379aad7e0ca97540660ca5e599d52e1285dd6f2508975aeca8e3af0a7fa96c231022cb08034e8b429d4b2e23834815936ac) (l 0x951a324717c333a4e4212bf1749564142a388ef228b2f7fa64828fc31894a6832c9dd596af78e10de314a8d19238be199d2721095f8ba4ab20a151e45165efe5082e02a433dfeac823383561157a17435bdd41978f94057140253d6108a684a885654cd42e3a8a42ed42e9850ced85200de2dbcab10037f8ed29759754122938 0x3428195a14d021ac641fe105165c05783561155cc0211decae42c70b1f2bb4a455b25dd50d1f6f20a4e3abc3e426c32bb016939c60944a0bab12059d5904d0159262a400c64e006af8b8788aeb49374b28d5b1f5aeeb4c2d2aab100778037f8ed29759756b352c9112ac90d619570c6ee2a5566805c6593bab2d5ef1c21bc62 0xd55b25a45423b90265c9dc4171964eeacb57bc708c91c5f0cce939084afc5d2559050a8e23bc8a2cbdfeac823383561157a17435bdd4057f4946c9023b89905baa985b8572e5732ac400dda033f1f28a5e097bbc87a51b24f444a8c734007ba2552f11a40ca92eda14d02165dbc40ddc1a7977b0b844a8c73400798335889500 0xeac88a411d0043e00741ccd886b39c24c48cad98d579d4c7411194556167ae608a944da0850447c17643a5b28acb27753cebef022056f3627084322f10d24e488fffc95ffd0d6bc592d4b365946316269562f597a0890d6130be576ac92e8c62d58c562d48545e00657ea865da422a121565845434db90a0d2c7ca0d282ea09b 0xc4421ade781246efa1fd196b19673fae6b0339833794f49ff884845f53978a18ea664dca5a5b4566d45ca05df825324106920202907c61eacb299630d6b1c41d0040caf852291ea7a24d043503e0532e2863a9980079ac21d594a9b2c9aa9d2c9ca88fc98990592d61c55096055347e4f5b654232b766ab8546617455af94537 0x3d9e146422cf241ac5a8b32cc5145f330227ae833b888435bcf0248ddf43fa0ce60cde53d084845f0a0316d26da9cbc50b94199b9018ecb2da2a001383a6d42b82a1af2f4820f814c823b96c82afc2e52b1e656cb2c5e8a64820b94c8284408b06007b2cae0a10d0405097936a5990d7302fecaaad4ed9a3414c33579fd7419d 0xa2191040897cc3d5197020360c35fd0d2952b3044da6b91f184508538421904c24bf62cb2b2cbb21964eea7a57de056f3621af6708432238131c2308a4324185e1845708d70864a2a441f8c010300ff77c209c6332435dcf123f7c2617c465c44f5abdc2306a03ec04336371e110c74621955003c33447e4d549f606f8a448c3 0x9e8425c50b942108937265d6d2514933ed9a34579c2a32caccaceea7d6176edc5165cccfd0eb750ce1458596185a617275cb97325d196bf50d7f21518e94b22a926624359cac26c4361caffb845604421b0e57fd845e30041cac3d7465dc040c65cd0c380fb06bb6f5de9508865bc0965971154a36353da2a54acc11368214a2) (l 0xed7342aa66686d405a12ba715c24d888e044be5485454acc1136800708528a88649d6410325f11978497105239362708a2a219718020601feef84138c66486bb9e247ef84c2f88cbbd4a63a0883eeda6565d5ba5147fca3e6a040232728a41afe0cf6785166cbac8c94d50a12622e56b5b22b262865f3500019cc19bc14062da 0x7b620b2da9ac4dd53b593964f5aa92aac3aaa1ac958d9719ef0329a3fb1601d38a01b0cf95b80de2684682aab0004aacd314085ab219284a4de9804668224682880079448cd0d934de8abd9dde00239410ecaf385c945568b5cad74ad525b156d505539eac817557d146c78124a220015d29648d646086c5a58564b2f16350a1 0x58362c5924380010e382a304820f84aaa0922e0b538d8f4b0ac965e050f6b9a199a02d095999fa6ae98a442022656009ec087b462dcb0313855b16ba520828008791a668ab219284a21895b7ad158035482e082880000945223e530b8246ab28bbf046baa86db8d15511c144d196bf5003c7378c6d55ba86615bc65fc3e10419 0x50332608cc84b32cc5145ea3aa8cadea998f198b173fbaa1a3ccc38f0f0ce04b61a8a5e0cb944d211a97e8bf4160467330604be51ffe00a002015bce00fe5c8b242880a854c37610c42506cdb354515b150e574a210502343e56e04d06f15b7b21580026b456a905c05941ca2b435d56e15447edf5de128aca6a5c0154ab0233 0xbc0000c6336680e55a15e79256a25d456bb514bc26db50560969450cdf2c32ee35a815c75ba56f15080d20037f8ed268554565e050f6b9a005a12b1b469c11d069121a822001ebf25e2a2a8d028000010367d03fc22a151de332ba52d86b802d38a358c83fe875dae56a2cbae2a19c38a063364665c15f800928b511a4da8d60 0x73110ba904e0e1850d7c0818e852067b3c28c8459c78b418003336bb926a2096e21401f01211558bc2af2b3406154f942e16542dce41f3cc12009157755c952a54f158256aaa84952455a56d0a452d87c8dc320165426005266461f01217080178a0cb239dcab8e2a23e110552ac5e56681207717988d90d5f18c8564952e16b 0x3cbc17c7f0f22022e3581438a0fab5ae66334b2aa973e121e4422008b86d79fc7141f54cc66965553588114c583d4d1f1b565114874d028540917da8997c228be0eba7ad90bd186452ff88d128062cb999f1e1e3d28d80b298127a10825eb5f9e736548a0493160e5310cb2c3ea4106d3b375c63325c63374040c413be3c6916 0x8cbe86a1199ff9d2e0cacf2b42b552c85719dd8593964e5d59420050a1319035497e5c454b87a48285d594041abb5bb91b2408140cddc11f5500b57b2ddca667a074cadbaaf15af96c35bb897a90026bc3170e1742b98b2d2cbca05a408118d0ef1e5c8242ccb10ab40a0608340972a599248088b1bc882801170c5be28f1211))
(n (l 0x640405219a76708c74351cb2a0b924a856e3420cd69c503eb79cb8c21a807b8343a5e66603ccd325a173844ca8004f94b331b78f2caeba7a973f25a87083418c429a833f998531d5e404f68d06b5b8a19a3330a6206d9817f7914d240b05245693f55015e5556df185fcbe4c56b26ac42b082c22b6a29a3eb96a22c90ac1ddea 0x2d5ea1aa85cb8a19b98b772e5a826d8dafdc277536c9c204486525a866092152344eb351367992086ee3116a77579cb9b403cdc610d49f286874bc468e2f86fbccf4836c82658b14d32419d68508ec0a136ca0fc655a05cc904377188b5068b4e2bce4342e3086a01ee0d0e9781bedc5fd20412884f0a8fd683000b57c8cb3 0xe0cd58d60881b5e21d2d6bc53bc598a007d3451159a596164d55317075031082c1eb10a825e9ea8369e37692f2869704609b98a1c1025ca9664920c47a5bc6b8a188b9506932040a0045c316e0175994247c497959e5aa836ac67fc92a0151147a51b26049e9674fc0d2def002366d90db7730a7bba400d1e2085c0501b08fd4 0x6165a596d483941666553d6515c296d2585165c53366361c52fa015da4c2a047c365c67bc48b71ae5eaa90d3e56546dd947ff1d204ba0e828250d36410a7a29938ce0028c55a9250be2fc4686aa0a10114c55357085031aa29ac1ad648335e8f011bb49fd6815a416925a455ba500a64131923b17785115d559357938cacc8af 0x6fcf42abeab0ab00c414079ab6282a262938f1e4a12bcb31b075a99bb45cba3aab00b761b869780122b7810a477d0fe9ee56ad4cdb8a87b7974851b9666d4b1442a1b8e5a10dc32fc2336048cb5a90e9167148532dcf836a16baa86b87aa23e3fa3e036fca47e74906f31d4989ed566d50a672b215a99400f8b970d551d68959 0x8c86ce3959b57f01ba6043e5e3e2b9ca2ce39529964ab2f2978465da84347c5464476a642468b51694373d2f3bc5c5659ccc9794b9f10915905bca85249aa3fa7c15f25b89445d95ce3d688b86588ce91a003c23769aa2b24687c5d718520e555d0575e59816ec5b1d4330c8a46342ab6681c480ba3ae8c5f558350f86c0eb46 0x3c4d421a133e8200014c993561d11f23925a810468291454d9ee6b429792f299c37f0088f8a81088dd897e3223959b514c993561d1971911da9908000a1b4116daa0cef8a8c88ed4c84373c2c25a57b5cbcef138bea523591d2c7aa0421906b166598a28bc17f713c45d95ce88b875ca4ba42c9eb0ea832f18892d5f15468e52 0xb424fd94b712a346ce4b59c921cb4c57c54351811f42d4bc5f859e4ab2f2c72a13104232e4708249ca673ca0100702923b5785167923eb47efecc8005c6b6daca4a883e12b0ea8333406a10a14368f8672c671c997a44ee528dd7698af92f25c96a8d0864d99789c921cb4c57c54351811f42d4bc5f859e4ab2f2973f1cacda9) (l 0x2a5c1d35a39728598566359955f15071e523b5c911820706b06b542a831e6b362c9155aa803e076cfc52c23c1fa889412fc592559d4a4a9fafc90545adc5ff0e2019cd2164f51bb6f8808cc437c46ac0214674c03ed312339e6dbc1c3e2b25ac76af0ac90048da317e234717c42456416291e543fac215f059355f25119c2afb 0x3cc48d6d6a39c82a007a90b652aac0203a13873c007d12114981f24a7791b06aefab0ab62290416ae169e070552b50b30031f68a81054d380067c2f28c9cd064999edc21cd686c12bd6a0aa43150c94530aa1f04a1b0717d6613c0d4e0d1e208282c453611fa820b1fdec0abcc003feb47efd96b89a80020155ade2a88fbc5c9 0x76cd1a047a51625c014b69a2d8257754ca41aacc1282a8ced90c5430121f04a26cac2aaf8ae2f805f82aa958270f287c297946efaa24b31b95161cd832666786ab7a892cf6094ceb8d3d9ac0ae624556aa66780652d6618c9a2c007ab40acb7826caaf3812746861549e1a5bd28b3a7e0e1bab02781a9c1a3d107b26667826b4 0xe778b93570e5d895da046e9579f5759594cffa3974f523b60f3e20b88a866cb50cc725124bc0a6520f82506c0de730ca2718051bc681bc0841106400eb0380d1216b72c5ad7e4b0082ef210989e8e220a035a5c15bc4592ccf4c5c1555870701a2dcb16b5f93d0cf1a583888cef8280d6a885070b82e67a62ab0e056dda3449a 0x85d19f721c835ba5e2fc33e633de58542819eb0d9f40fe6721e372aa806c2c2ae220a0bf09142d62c7c785e983a803f61d28ab1c04b1eae50808437ac85a5f81acc1a7e66522e905cd4d3031c08411205533ce0d5e5a54bc7110508f9467fd654643888284bc1b0b321ae6ab1417f8f0c1801ed9a34ef1000da142e4a8a2a6ca 0xef58481c010a215895482707132a1ce1aa33f61af6093635bd82b30410a70843218eed2041288541aca86c44aa41383899435f92956af34dd25c3810a215878a800cff2811824c8400f8101491fabc28b3c9011960105de421313d1c44b9ab788b2599e10a4d78b53097f632afc0a0132d1f286a93c40420891bb12fc67713e6 0x5a59956ef514be6a533fc02512c838a2d63d4aaa02367e0411381f09931bee12fed152e0280d83deab521212f41293d15630ea2718156215e35c1d4cc71be62e168aa98141e50d8006655007e8b5070019229dc4379cc3afa892cf331c280db7746a437a98b455d65001bc09d51bc681be65574abcea72a85ccea401d756d90d 0x122823163d7550919daf883d28d927a21d06bb1ac74d6e80dfb0aa9fc630aa9f8fa90b59ca1eb98566451bfe2e1e59556161b5d6d4d1fd095033ce26a00fa04ce920df1fa90e87a57406fd8554fe0d6484a2aa1e910e9f6519df3a5de1f6569150a001e3eaabd661599150246eb2caab0a67fc25fc36b89a9a3fb829e41c720e) (l 0x102b98914126c00fa984752ecaf22d2eb2d2ae6b652e30a426c382eeb7713b52004d7a90bd147a574236526b332bb0a813c7435a1b0e425c94384aaa3d2ba07628dd0d83d1550530c6eb16abb408de268fea0b88ae78a375ba1e3a4082cec6b5452838b90ec2e512e86a0ba2f06bb299c40972a59924819013ec00f78d02049b 0x25a5ad5a6b7528a60007642d7e5058f007d0a582147c1742e81178020456c145971b7e523ed35ba9466429800ce1488a33f846d05d854067979763514bc12f08dda4dca19c3ca1988d665f2981558500e48a5f52f0832f25932ce2b801de425a2e81c6cd24a6ab4eb31acc8b19aab2b172cd6bb02bb47c880b91038151634f68 0x16d3514c002bcec1a461d0ba4b6a152114082d67e99854c80d83360a04bc03fd042844003c0203eda98107145f33af27340b33211186c143a246680c9116c41b0c1afce980d44b5801b052abe0450881d1dc246dca08b003c095bff4e9a8741c0605fdb05438c123d5dbf5b4d453000af3ec0a233a14a31c10ad828f82e804ac 0x46af397420c317ad9d63c942578d88ed75450cee1c16007e9595914b5a7ed5b8512d476a04cd262aa0a5d2965cbd667520e5d557165e5c5d620514bd5052dd2da833f91233201c61c0e561f51597940678c56215347c8c0008ad6315030e8291508ba6d686758000ae2e488f1502b92ae96d82c18b34324214b7620e831a1c6c 0xaab372c858d5ce94316c1549a228293c124ed511c1dc8255c759b1411f19d30012b0e936acbeac7acd08c988cdd0c8020e28bcc85222812f24eb15aaca814d9a0b6482312da800c5575359796575339e50023201c6a6041c517ccebc9c88a642c90460d0387079c255ad6041900e1fa594d650512d480aee28a3f6adca14c002 0x71d5660b0e7da5596d85bbd0800718124d55615705e4c02b32d95026e20088fa5864d49e50c9056d62aca4f12c5ac93558f512fde6001fbc325573d107372df4a39ce0b4e2caab38ae6cb3964173a16c0695caac01892940506c712fe3705a4182dc498956294202d8a18d5282032e5326d5ae943a368ac82dd8b302b0eaa9ad 0x84a6430af14fac00f1c900bfd57550e8f96ca2a23f3418841c152e2d5776849fda96135081410b54c5ad7aa56283958855483866794c003f265b657783c2a0015e7991452f6e16a7578969d5af9682097913b9c567251cf045c31453892daca19cd4b122ea0a4902765bd2181c36a852dc9a2d8d564147acb60066651c2e1c26 0xcf55843a010022a7298c7a131aa00604844318c564d6682b2a00142c367836598d43733a2568d079e855063550e304832c320d18b555d6d95bc14ab4d80745700860235b3818c799474826674ca8c80f6f7a00d0674256e2f880aa15eabd0dc157a3e51201d1738218098b62863203dbc917601a1c30065f6c59913800815ea8) (l 0x8fe200cb4cbe04c6c9700420adba8540881d1dc096923da15da63eb5189d4000fcbad7303f4af406c58c8484c6289c64d5ee52d86324d52e0387d6e2b92aa61660b0ed4a8c0ac144f12c5ac6415e62444ab61b4d9c0c6170cf92406dd45c59b454b01a6e683dcb6f2dfea99d04067003c862b2a000806c4bb9ae38bacacc8a01 0x3bb0e2f208cfd0201f025a02d70071454155e5aa849ccc6d167059c966759f556658ed4d1fc996dc5269c2288fda4bb52cf0a119180bd43269db55da642b342d85220e2706d71485252449cd0e233c48fdfc0108a97c0981502244737ac1c1c5679d7c4d4c060f89dd5da047902d65220e2706d71485252449cd0e233c48fdf8 0x24c719b5867e9c24c2ae00e29de1e36d15a8504bc133e42a0190c70302a08debb300368b412f0090a81d123265c4b4a47816b7c0331c66d619fa343e6a0e12bd0686c3e1766c2a25a61540b5e65700714ef0af2ccc6d167059c9667590156658ed4d1f0905f1e7533022374adcad54849443008240b5be0199a171048581a130 0x25a69558547238a2f6b7d2206c30e432e2fa32ad4b47a441c865c5c3619ec2d454fdb356d1471f8a1fc0106ac1ca150220747715989692302d4d13908f523c371871d871b8d11968f0dbed8b0db69b9600e288573307e364a6199d56658ed62a5c2567350bb77ea9a3ed1dbab7aa8482f8f3a998111ba56e56aa424a2180492f 0x55acfeab3aa2aa68acd6fc1cbf122c1858e4b4d2ab0a8e47145ed6f86bf16687e358fa021c7e287e72d9ae000dc642104816f61b6c1a6da6783566e4176efd51c761c6e0dc60dbe0db60903f300714027ed4db459c167359b905dbbf54b9f00fc220fc79d6628a2f05fff148aac0c0a8237aec2cc35f8b343f3e2458bc94c2c7 0xedbad5ab39aaec9ed4b9f291f1292123031ca62f8131de5a9b6eb39a973f0caba5e6cadeabaca1d28a3b812d246a47df014c330403e33f425a77910a9885a68540727b23516bae8411782e6cb40a81cab0ab6eb56ace6b3aac86ab4ac7cb16acf6a68f8a48c064bb82e48a88f8466b514bc237688118de5bc575543a51448ee3 0x3cd961956f542a3acb071e75f10b05f7274036ec08f01868bd1e2a85808eb2c34a1b9c1ea1f0032df5ee900c90e00cfe31de442accd0c61d1d053ca218f88f0eb280c6f542a0b2f6da8485d93dab58e5f0bc434a1b9c1ea2a0030beddbea2dbddd201966690e37aae422a1b99f0bed00c145edb5621773509042ad4dde5a9b4d 0xf84ab84b58ad90b3d2cf6a19be5bd8b872e2ca114c92722117cf80375b1375194515d61b462c557e98350181221953a1a0a6b3d0d5c707e4c1a848011a0a6b3dbb50895f2edaa007854778c1a90a8240c707059f8c56f801caeb2c7ab1f2d3aa063225fc5230a871bd575947e160a9b59ed418f04b47702df0a520729a921330) (l 0x201410023d66e5dd048190040028642145865d4a2250a0633cacaa832f070205a281f7ade51cbe59fd880481f8396cd63df0a37157568ee35be97d6040c080735a6050c520b8027d607eade5288d51aa412bd702b3ca395cd3a832f072c75ca10c2d5464198ab103d8856f5a80c09099822ad63dc4a0a080223e39d8aa18b801 0xb4503ef5bca397cb3fb100903f072d9ac71b8abab0495b4d1dc6b7d28e63008721863815fd580dc3202385c0485b1d43f4094302c0b85bcad52d090e5734ea0cbc06ab26358390ea86e778c0f5666b315620a00f65bcaf5a80c09099b58f712828201a0ae24a88fcdcb702d8aa1d0115dd9452fdd57d6040815413070b82b4a1 0x25616f4352f3d7211992da82d5958758d54af1b1b8ae76a047d272ce0b222d06b81adecba91b0e4262173a5de20b56e550a350ce5588a37fc5c3c98b372adab942f0aa41cdeae92975148f5901aac675605504c1c2e0ad284805047aba29900b1bba8c7003fa7451622d700b38b5410e32ea1a282a995567960e056765ea5a2 0x7c41aa621a2ee2545523f5451f12a2c1cb7a3f806f70b0848d8d199a9f5a57b5f1c1900321c0605fc4afd9977b548d106d17712a28f801937add0b732934e4cb82aa1bcd7c03308ce4b4128a5fa82e9ca1976822ecae708e3c306612301caae4d3b105d2ceba400a3837ddecf51e977aa0cfe6ed64380243800377a2df16f76 0x8202b66aed0d59c27154d4df1c0df63320e8c62e905ed5805bb17145019d22c1550de6be00302406668fc68ec68dd3321c5e16f6bdab12b800c75de2aa23894cf431036cc0bfc9eb38ac8aba929a3f952934fb42ee0b94ae748875c7254583955e5fc037b8584374c087ad2bdaca87ce5684ad40bc06f70b09695ed7c71ba403 0x61009198f563948759dad71592295d0793117b20d7d221a4f06d729284ff2910f286af0e6734569431ef8e025a14910d2580a5a6743420cd69c503eb0cae691d682357603dc86a55d7384e129a9be381becd2186641d18c5d20bdab00b76280ce9160aa86f35f00181203300c3ca1abc399cd15a50c7be3809ee09100a590e56 0x4ce6922e73491073597469069921dfc70c43c698d504b1ea8b3a1a873987378c42449016735c1ce69220e6b2e8d20d3243bc08d8131325a3f8e18878d31aa0963d5167237625fe2ea4d3e00d053408037be967557497888ef84faa19c1c029e19fc7159e75f13538dd42279769c9447e855003c8c0461e2a05a23176167e96b4 0x25750988ea1f16980cccd6e95c5d49a7459c185be0120337f0393d91a0090e992573d60754eaa71372e2aadb146e59bf52c549896bf45bd74660bc1b50ccd56b5ab567d59fd65259d15735347c839d572e5a15452fc795ac73cbb4e4a23e3f00a79acf97561151913aa8fc79d6628a2f05fc73990d4620737b5754898a215260) (l 0xaf8f15228d8dd573f5023e94967459217075d4d6fa5347f6b5cb16724872db165d58414351811f0246d154bc4aeb3921f08720181bec291c1cec9973382d6202e3979a76118400b1eaba3836a05e0fd4694c7e203b7e3114fa291e05afc301844a3391011d4dd26457695df942afbb424fee8a4cbb20baba80cb3b5aeab22b45 0x7ef84c2f8e32ceab07052f2f111df09f5433029e19ffe26a65828dd61748723390f2caea17ec042031cd2d90b41adda40381837d90e46721e534e1144338deb0b586b3069e20293171cf18695de421313d2c38f0c6ab1eae4210a2ce9160c2df0900030240660bad20b5ac94af606ff488af4352f7aaf2d4f5acea263ac79284 0x947e160aa55a15418fc0953e590162345238334ce06d642d06b76900e060df643919c8794d384510cf81ae80dfe879a0a343d50038ca16902e1d0679018f2cea9c55839c705ac4050f34146878ec950038ca16905d0523030dfe1090e8539d538ab07116743bd3e50e0ebd906bed5fed6a520d319abf3383b207108aedaa697c 0x53a838b59426d8d3789f71cf6229c7e000f298201312dd4a03084df18afca835bf05532f6213b2be6a120d359337d14195c356e850cf1655c14581cee6b7e6f5ca14ce0ec81c614a1159a940a7867ff88b5a8b01b7c383c1c2c59a7954dea672d55bfd41c5f4b08ae28b62e5d51f86b6dadfa155a39b55ac720e755cb96b2584 0x438b838990c406a012902c168f88c12b33b9574a94888c9e070f0e8745be39fcd5fb4aaf3000f1d064fff045b4c8e678a41ddab77a9000c5e1a028c556875c517d288fbc5cdca11a117105bad6b25d316855a194337dd71950c94542f1d956ef40e0375876411824929974871b1cfe12feea50cf18508f85d04d2ac02a57a639 0x5ac68080530dc0e000da8bf1cad5a650495ea2c2509a65048eca439aa9fceb322c13c0e1e1d0e8b7da454a13cc003d5241b45ac4b32acf2aea2bb96ab5070018eca0e326ad3a946523140254c1480e1e48115a72d5c958382cfc06b082bccd1d400fbc57032e0b2a934b3ca838716cbe541c006011d941c80d7b9425fa57bba5 0x8197130604c621d61727b5a0c166201eb091e023640bbd0b725431596210a99ca808a82068010f801114891bc63a3d3162900d44a0e8b2d4840040b5940158996343fc48c0051394e5469cc01cf94dc4c09aa5b48d5a8958e00b05a3295ba95cf5af96d55a1d6895f194c770a36966e62d338fd530476a098277d5fc84c9845d 0x521b08bfcd8174029601fe08118de040d3f922012f3acba82871b3d28cb5a7ae18a0122e524c22412a1914add550a8ec2806cc0705dca667ec0b22282688fd08b9eae0ca980a3c32810acd209516941edf9ca63785834f6105198aeb24019081502ee6d30f8118cd577618e04420725622d8cd156432509456dca23008a94d3b) (l 0x1c40581ca10895d02a150d418a357f0222e2872918c5d65b9483e0c7d2d101d40b2500e4031a0bf269d02ce40eb2f7400c5971485c4992f8a2dac60b1844008d102e06db2899a2ac864a128862288b63804a87c5ca31365c1d40b0b00e50c2e280c78afc938256dc5119d92c320d0eb57decada2a36f772c5fe3a4da1a3f0580 0x20a2116800c90ce253936010c2ed43422e5021f023469412b517e536c97432fd468cd15643250944311445b1c02717c820a0021effd668ab219284a21896c38be130a2468249b85e57b55323daa45ca4985cc796905a0ca608ce11b714faf425059902bb0b6f2d24a010f55c99600c8942116861e2869471420a21be1808c83a 0x512342f5807e054d99810b4de980466a341ece64a14d642888722e51281a6c133463661f1c5f065c467b71592c26124dc191e531d85b796905a495cd4007c2d2080f42818c001d4e520f8103d2b100a9b3302169bd3008cd1ece110c9429ac85110e45ca250197717c4641d04ac42eb2cbeb6e2886010320d0ed8ae18b9aab46 0x3c2a1675e317f28751a0e1ab00b202a95fbe2804441f4448babad3aaa15003e8f6c582545976f575855abc68730c74b8c142d20811a18045cb03019772907c081e902a6ccc085a6f4c023351a0f673250a6b2144439172894065dc5f10e5e4d9297e83a07ccb9760da040f4b5ab172811363c8d43b90715b22ac1210b2fd32aa 0xd281573acaeaa807d1ed8a2cb814165443009a52e18a5800a434a0f31e5058160202c47f96eaa8e89058b951c0261803c83a1c4008211ca91e7fac410328159fd47af5e0140db60f240b2891a11c1603891728e4938254467b482560cb8e8048bf2148662d7575942261aa5a5a0d004c31438f80a0442c07102c0a40486a2c16 0x10f81a504ad45f240482c5ca11fd7421d502a77e4b4c021cac044c3a7c1c9c96ee03504c3007932aa5123423800fc22deaeb0b902e3ab6e29f5ed6bcf5267d6af0298f2858298ec2dbcb482d24a0f0205baa110391ad7590d5d08b4072874da0545111c45ca122065c1e41d1760581c9680e50e8048bf2148a47daea1130d52 0x2268a9dc291eeaa85400f585165c7447e002344075100b10128a5526008e22e5089e617f8459740590c1230e8ee02217408b5c53aca150597b716f650c88dbc82a753b858256ee51a1d03078102dd508fe1d3eba15e2a1c8db52f3d518f90d24c70bc7556160a9c3a6d02afc80f22891a11c45ca0cb8860168f0453d15da868 0x358157f42180790a83f1215cb64bbd951b75395faef25041046dc53eb861a12874c7d4162f0a531d85b796915a4942d1a30040b754824660237802680970100839ddaeab1e20088117a15b8a832581a028b97ad54702a0134baaec031c22d02ce21740581619058600f248c3a006660025aeaf520881165d1ea5a1a0083a4c91) (l 0xa86c720285a43702058c2e83e206246d5a8741c01520951a1cbe4e720f9e6090040f49109580113010f027b879746715b2aae52b5aa5123440c6ad4197b48da28958e05955775298ec2dbcb482d24ae720f9e616555dd4207a5623fc818d5a8e00a8f4200855704a8d0e09c5ff992e02b7b2df2b882e22a186d1bf470098b960 0x3231bcd499c211c814d8a48dd4744a6a090c30811a8f240011b3a87bc2a4b0ba8ade2ae1b9b00d36cc0134c0692cbb4bc52bb2a41e7ca05a999e112565b6940c3bc00dd75e2573f51d1b3a87bc124aea7421c563ca80a0d8e25fc6e0b4ae24d6a8ea3224820715b94b0f2c0c065c265922b49196ad43a0958e0298ec2dbcb48 0xe3162ff20c53b32a609294134081ca5801e014c8d61f5080b12e25c8940d50e46da97a6a8c7c869261afb2888e0755a5351aa029702b26b2baed2bb22b6ea38002710315206941d4e08062390a48dd40329a81430d1635ebdd2cc49c2e0d0ea77069200f6a02011f8ad63c5187f07b5bc141251a1ce1625355f14c3010900205 0x951b708001adc6a06074024f81a5012d42b64a1afe48a532e45a595ba508809b7540c0042c09aa596252924a2521e511144a5b8940465aa0638c40f9092b70a08b85c352ec91420006ab100c3c4ae7ab64abfaf3eb7a2e82a01b72b691641558488c8f0e8343e4ca3a012350ad92cb6a063e00a47f891a91e79625212b1c011 0xdda5c3178c5165c16468bfd20c92444e1014b4ce875988359028cafa2a5a1282bb8aef1da50880603a3b87f891f18aa479d4f195038c07f00a024d095b75885486f0b1222a5db65d43e07c6e15bf77290c4b8944343abc28022783e108aec4a8a1e5d8d4507ab81d216440b970082ae9c370c765a17f5ce174156e542e084d 0xe7502a55d18bc8a8948138b57c5820ae82be51250041d130ea8aac89e32b2d5f65e396995e415fe01eb722fb0388ba298ca0a1cf102840b1971a8184703952103cbf0044b895955458d92dbabb5af18ba12c300d7c3a0e0bad688875b9981eea5453189c2b3102be66004240d5545771d6620d640a32b844b754e20187715de5 0xa01261aa655008f52785433c800863c8683a062d53b48aac8967abf4b3b278551b7ee8153485d8d459704932aea845d0047854804671fa538de053b0383485333cc34cf9458514320a47f891d3aa98132a47d1ea297826a910826ae1a4ab752d96a4a0b1d8d1fe62ae7031b45c0963b5d192888901e424bc1241cbc04272e821 0x955c28a1902a3c0af1a807d1eeea983485dcc597cad4026b4b352ccab040ff5662a1cf3d5fca3a012294eb1c7cbe7abf94020e8249fe812504a8d40c7e5d4320418b5b3d5d066ca7641cad913c65012cf57e9792543bc1241cbc05ad98a870d4d94af0aff464b18474850d7716af8bc05468236e093e0f1fc01293f4a8aa3d03))
(n (l 0xec5410f3e5140c7a0c130a289495d7065c394c9780ae90ae42dcca191301f0dcd12d0c0c5a36ff01760488687b48dfa8958e07855d0250a95ad82b66abf4b6129e8a0d004028f5200966acc6ac3abe7e8ba30c3e194b5c3a0f29717505811ec72aa68128fd283a9e1564bc0551b7d8d75403a9fa5338719b03b066796024c5fd 0xda72cb662f2ea1cdc056d86207501d4399816720191e9bd1a9f68e8e7580815b85ca0f295447db30f98704a624b0a2810aaebfde9f255c590b9ac4aa10318003a9a2004049022810576243966287c3296b8741c8016047b1caba3a808fd2f28a2502b77c89a16386055251147caf91a2470943438a20c497041108934094d0e 0xabd04ca6e6bc4505823e510c026ecd091b2e86a80ce051aac1143329743546127ecd598d58750b3e0d3df3fb9d76f5e5176b54c1a42b62a2527216e6588b079032f94285830ccc004635073b690a5e4b53b04b9f29c43d5690802073b02292fd8e289a78080d01d435295c9ce5cbaf98008deac049d0b82e36a2009c1bc6880b 0x9818e6f0e546e31f5323c2e506096e174617c6cc3a07c4cd3438bf892abaf80a894819d83ef85aa36e0cbf2ebcb2865e52b692dd2b4da8d3f24c1326bc16e8529aab9011eed61ca0616015cb283c1d862c005130de52b12ac40a6c6c4bf589742ba0b096834010b0598a942a56b60a9ceb012cd57e94f543afc1ca1d76ab929a 0x947443ce091c37b2963e58054430e9bb3424a2b8108554b2e42dcca186d11724bf28560d40a05830f464b1824839780b5125c2316a1a1f17f034a30004a1cefd58356114c3d2831284ca60413213514072a7ed09c6dd4dc36ca870de34404502481044d3be458e1815494451f2be46891c250d0e2849704110884a687762a087 0x17313524bfbf54981f2c8c1a168cf569c561151b730fff5a232252fa354e1d96040eab81d039f8625981426a660260a08e96a4a72a12ae1389e0dc07c5c17cc4e89c013eae72a18572368d9ab6f892abaeb20085aa17429ea8ab43afc5a0265fb11441ea3b1c93152507a824a08092e3aec86a820bf255c0e886afc0821e7abf 0xa832e41fe454924c8554fe41eacd35550e820225507830ae50a1600a2848751ad3a30a92635073b69096a70e862ad2b68bf55703a156be02848682088da0c6765ccd15c37c55355ab039512aa0b18251a976c4d56e0040134ed2a8ccb2f25a9c3a18bf55703a015f0d4adea92aa0b1574c1284c1000409a72b91b4cb8e1beeea 0x8954238006ff2e8583d7e5537131dca68393a354cd287490d0d5f803a21e70480b7a48b302e50a7fa70dd160e02c175a3d1b1a9d87d14b041024892e29082ef1e3577d4ff42cbe98b29cb6a0525c530cd55a77410a8f54e83d28cb565a3ab14042a7786c0a31c14626dd73d5c016455d1955d77e96e759796c15dc17715031a3) (l 0x5d2577854c0297a060114edcb282826b105142d3ae95f10cfa960194e4e5d9a016baaa83ce594031802c1fc049a3ab78b132d5ca437b06ac2281430e7746abd570705970827083688cb9d0b7137aa28225505899c7401d4da3661f1c5fe595bc1282d0f3ae7aba32b7eaf802e2bae1d1cd8ab7ca71e52ab204a43832b502c65 0x3e0026d8a497a18151812b0059157a7c87ca0450042817015db155d70e9eb2d66558fd4161c42e90c1230e875023e22c2aa343b92b73a80ce380cc514b095fb5a511f2e30b9e3e8a1d2c3b3d610e4f36762a0d59a65586b0083a23f1adaba0b0d6f2508b7ed41617494bc4a28fc9aa753c458554320547855e45165f955065e9 0xb612da6b682bf6a1d4ca323302184ab684a135859492f094e0e9efbd596ab223f580960f58457f42181507e302560008a7c8b209047eb012d0c4306adcb615bf6899c10c2d873d50c1086e3205323f437017985c056825d8d55d75695faefe504102cf0142288b874cad69d5a7943a9946466043fbd2c8094eabd04ab1f2b424 0xc6a4ad5a5be5f015e6411ad1d24319d0c667050d12073d013708005888f940a493be4cad55d7ba941a4602c05028861b3cc6a0d961b80b1c00f824be7420cb404710ba2ec85546872b1730bcb2ae6381a15019d9c54cb61d1645a461140b1ac655001de00dfe5d2b66aeb6ae8002586b7928459982e8ce282ca281d0230aab18 0x3b1611f459694e818c1c53eaa2c38ecf2d02393f6a7d29596c25dc940c3bc00de05165cea798b042dd8b0d28c00d3b45330d100208005858102c22ce21748554324043a16d35ca541a080100c1ab8ae0d1b042ca6cf874b1abf598a322c860541440378ab45a01a67ca63fab4afd643ecd5d8755f932b50c3c3658367896f1b8 0x81aa661905253eb183dc5042abe9683d0b762f3abae2251f82302f4a160fc30ab6133d4bd29d03182422199f2abaf7528348c19ea1636b086b0cbd2e1c3a0630b01c4e594687393d6444cb632a85d2a062cb50e9e8fd43a990c7ca854290bf03f6b742b36adc2a2c9816c25dc574850d7c16340a91875b6fd43a0e08f97ba73c 0xccc0a432d5d75abc597dcd413e81483081d6a836b17feb4a91a0eba5d7505d25706a98062ae2dfd5d35027017d2bf29d946801023f63b4c2c2279a5372706a710522ceb81570fe7309be263f8e5029c6ad24b482f10b8ea804869530246a9550ebd39442ae2df55b28504248c66001ba9432648ac2ab4d13c6e55be51906c133 0x6f96ff5c31732cd0d8cbf86a9acb4f0b7269423f63b4c2c22782bbace8082661d5c2546430681531fe7301c6ccd4d8d882e39782cbb5511f12bc0a662ac62998a8d6a5504844035e454161f4b0d5ccbe45470d8cbe1110895f51a974c956a046b1c03fb82a01a8edb0cee0b076ba3051286c042114d3792aa67bb4ec2e4d559d) (l 0x82cc954263661f110f717de65dabb4a82c00d4427c1040641a1dc35c2155d7709436d9afb48da8578dc757414a24681290e0bb96a04022c3b7da50d6785844f057759d65c099502f20b91a14c58271987f00ceac043c577323c26366e3a87c360e2f858bb56a35a9561d50098fa93c6609229197fab14a1612444f1987e095ff 0x85844f0577059402f20b79a14c58271987f00ceac043c577323c59779976aed2b52a806a7952e90e28d0f9d053c2141320c1b5575e18540c7718d6b88855021c1008b38aa372a65a3059c2aee485961d59ccd69940f600056c9a75abc0209dc4b7bccbb57695c5d412010687024e2e3d8b5028c6298685013984e0127171e01a 0xdd93c2515eee53f801918f5ade8bb7a8ee71880e4e0e3e05fe695f4c0a5e6a0f2e6e9c21887a54cca0ea9adf05c32506db2898b0c42d4ab202c3306628a47015c554cc4a1b0dd14fc612b402d02ac529fca0141a7a6e2fbccda56a45a957f2ee27953a9e5a97487165751a1c0209dc4b782c9d5686386ae3a8e000c60acc0d6d 0x8106c6b9d3eaa91e903fa3d8bd574029b06601d1c25232b300e4ab82ade2e9abc606d3a9243bbc696901ec532d5a6a805055598146380204030c01a74d5ca514019a3568394971f55abc5fd955a60a4155c5c22a558a7a52e1aa343987cd2abaf8b2ef0a09ec0a033e92b88588b07aa2ea6a59e494421028eeb24035c6d29f32 0xf545b530068a310edacdaae10123d29b9f959422a56980c3148a47b30333e95535e6d10b4201460d16d203bdce1014db20ba21f85d29c3768d011b1aef2407bd5ec5361a5266025232b7255bc5d354cb4696e528a064143346ad078fae1aab57e65d54bb0a8d08d759a34d6a1deed201a2ce1014d8703168e303bbc3bccf4a70 0x888e1a75bbd7761fc360613fe35fe799e6b504814717c1e41d0037aa8588c9416322b1828d0e69ac687081aeddb58a9024c58622494340a34bf205ff7e50d76e100559db5310340d7d817f9b56585049872988c5934a8e8b1fe8c7f9182578a4165dfe246a47e9aae4a8442c2958eeb24035ee3f98f20a57bd5ec5360380c779 0xceebcd28a4147d3659a55654647a91e3bed242acea0b5310edacdaae10123d29c370b05a05b59f5452291f89a8446400a89e295c14a6c198026980ccf30c6c6b871144e006a6c013575e5308d1c0279052b307294c6f081d928497486be64d3addea5111c1fc0e8542814008240b067ad2eb192eb8a0b1915ce1424ba435f322 0x523f3e4f8286b3069e1d06646c2cd4a8e072b0f8ba80e3720b90280cfaa29855d73a9ecaa0601e4d755514b07a4ae255304baa09c64215d28e5a0485a06c295ddea4f077db4a2ce9cb4090c40eff055e5a116626b8a2f38a32032c17702832038f817f360e12fdf3f0b09c2b22b9c2ddea321365e7140455f90b6a2dacfaa33f) (l 0x899d47447e337404bc6226a5323cf74f7a8929dc4feb2d2829b523f3e4f82806f6a8746a571753080ce361c55139062c92a32092a5778282fecc0ccfbfd6335058321dc4feaa47e8008d1c027905ab3072d4c6f361e6491e83186603699222400e3666066783e375582cfed0f03244311a2a99d63ad7acf7401ad2d3b89fd403 0xb2ac4a71bdcb3faf8c8ec0e000d398bab298453c85413d25714b2a28053314911ad58a9824269089477386c0f075e0a320cc62abcea838e21198492b062998c5552443209e2958aee9ca9f8058c92840190ee27f5523fb353306226753dd3deb2303699222400e366606678ec30f0703e30583f1d57fda058c92a44d150f0318 0xa5595191fcb2bfc089e402091481228d0e780e00838ca44a3f51b17079e0406822ab22031e7602acce68ca895c45426f898f04993a804e79483a7169f5d6141291bfc4cf925a616245ab55304a4e211a80c306aa14410a08148ea1d5c6c4c913c04a10a0eaee89016730a82571de67a5042a7d50eaeb0d04095015586ae106d8 0xdb50eb6233c5dde1eae9905893b551d5d704f3e5e8548370dea254c1414488402132838e783a1ce521bf19504936aa2c9c16725b4d46054550053b50d5cec43c06e6688688124dab392804e33636e516265abd5300b0e9dacdcab2a323f975d6541261844523fc48e72194084aa600121a62fad02a33fcf6aa816954c13130d3 0x67572db6a1d6c4678bbbc3d5d320b1276aa386af8a281078861b445f3c5ab951bf7494cb4fc02c7daa7f3fdaa63bacc3b0667b2cacba986d72816b698a605cf0161788391b231b1f6009574466da2f07572d760573d44e3a0ae92f95d50a65aa054785832dfa8b353004abac616055599fd356021e7634a4cc0ccfc95533ab96 0x832d8ddf2d0aab5a057d459a98c2ff48155666ac043f4b4190d81d8d29330ab57395c4d4ccf04f5b520d675c72abae3439e038005c082cc600e4a84cb517845e2d72e68ca8c503d79e0d08b941b5020201cf51736aba65549af3e179e0d00218bab007254894b9830e106c99fc0134597873d69b5d514c6f59813089de5c0f92 0xdcf5d000b08959d07957315d05b5d7955ab940e505998284c6cdd250f8887be2f13a8f5f56a233b92a25134135f1dabfaaa36b940b5b4c5302364e01d6cf54b6b224d7a8a88103a3a52cdd640127171f4d69c058f039416660a131b30f8887b8bfb02e0ea3d6e7adb6b572ba0b516270324a7992f56ae92991fe575429968785 0xfb5dc91c2f20bbb0b01c4008343875ab8b8a5e8540adb9aaeda8f2ae82a8ae0529d5c617605d6d483dd949a7a892cc819402556b9185865573b52c001166073bc617605269cce1b03b009eb6a41999ecba99c7415380e681c370b433e1638573d7404301e55d057397135128a2bec0a1aad152b06a1f35c19480b78b847ea005) (l 0xb8a09d25422982a2314cdaaa2b01c634b032c8c4e01d2a14022d111af51eb5eba6d5457059c18f2a106c99f319edb573d40208e82c32ab9da960008b3078993855c09763f104b74e78228f0f105bdc86cadbb2fb58e15cf5e4140f50f9445e28af13ad35ca93122e2156c550efab96ae04bb1f8825ba734f9714520b63c3cc02 0x9d4ccf02c638cdad816bae312436213000bb88a0b01c5368d987c755016a0eaac48e97ad538dd4501966aff93cc0142934ecc28f17011e36134445863b32b73144e3a4ae9aa703b0099865a3525c55458f8e1330ba21f85d28fef3318e2a9882561e1d8d293d2ae92be8365e02099827a0291db079dc37d25720badaf34aaebe 0x47293561e2d0a7421e465310d2c714fe2bff04ac08afa29b03b0cc070026142999e1625366556d573144e42ea6a19c935478fb1b410aa0d7a2561a08d3e8b51818eb420416d111c20146935478f82158da54e83593572054d76adfc0cb04abe8b51897e662055c7154c336968500d0f1b7c628014d9b064f4a4cc268504e5a5c 0x4182aa80a00fdfab1aab62bd3a141dcb41429a70d2dc87f1d15411792521bc7978795a1df36766c16b0596d6cac24546a6cd75b52cdd38464b7ea8f2f35ead9af3c009687454740f2b43bf6ead60afc0123a7a02eb6a142b86fcd2b30a618b1e053c54361a44faa327cf8bce6bcd2be7e4f22d10a29b3774887938d9994c40ca 0x167696b5d5a954c06745ebd019daabaf02a806a2a5161df41b3f13def5a09f61d28a50ea753d957f891d66b32a82681852aa4780472a14c193ad654c0f2740ca47286d49ab0f34443c8ca621a58e29fc81155ffa8e1759e8b22d651e2e329eae428fa6db061e940eaf55c1310bad873d19678d516800aa6316043ca6a3550ca5 0x1f2a11cc49783872981032f8e33b178a02e65411420ebe5b966f5046e507cfc2dca1c1d7b20d7cc8fe4c9e5f420ecea4939402e61e6666b5406029350ebefc146a5b966f5046e507fd3ced4494e2fc12a059dcdaebaa1d8c3a0c9ffc08a7e39d5729156670024229f65a9575e514bdca0f3313c83afbfa537acd6b04a8d866d0 0xfc5bd0f3b013b259e3cdd852bc48d9440376bf43c4061fd81b43376803c080e01870e9bbaa8be2a31e456b9f2d1ca7daa3941c7069e9dc2b675899409d96f4f12a14e7a8e1b2dc9a2c09b87add250094fb58b2e50aaebbbcae2fe80b6f2d64b96297473d6d0a41d2eaae2e3543177d0197d519c676265504d030a5458fd29516 0xc67c9bb56baa2c70c1873e55bb5122838219e6300f02074e0d545f3f0cd293cb3af3e4b21bb59806c476a7cab9aa2717af403a6bae2abae37dc25f998c757a55071c4202cf854239892fe696a55368e02764b3de20f3b0a83d10f37445eaab852b64ae5a3f18bab769a840e100500f020748995de5661545ffad1fbe3cfc4cf9) (l 0xe50aa8eb7076701732a036961e262436602d0424afed2981c3e93968e581d60a57d56a312fd4c63ab682330456631c27878b40d3219c166bab5428e170e13412b58282ccf571b55985d1f65a956a314bce381547a196409886170759e8a811619802e6bf563b53e55d258e558f5ac97f01c443bc90db62ab207a1a1851313d0c 0x80453392a5128e040240eba8bcb4825a95030c613f41dacfc2b453e461a84020469bed8c3f0b0eaa7c843051cda780208497e4a8bdcaae49b84d4a67fc3ea1526316b529e4070708a48ece3333df854f952459f12500408d4a307882c9ab2856a9400fa9945e587ab514bdd365557c03680cdbc6657498a47f891d68a010a949 0x4f30bfdf757ed701510f4ac022ecc61642c68746bcb54755bcce61b8c21611510c1388afb4aa434f5298feae06b5aad70a872900eea4a27ed76a5e63f2886190022ecd894687c695d95575f535c597ab5aa5713508dd65179790c85aa115c2bcce90229bd245128e520b2d40c08ae748f221e8e4ffdfc77888153ac0bd80bb8a 0x2807d1f28a2f063562846c988497e4b2bdf2ae49b84dea67fa705f11228547fd64542d6a53c80e0c48a44217a8e402f6a41a1944a38101263fcb822d6ca48230500811bb4a2f302210b94a7594d403842886098bd492fc457da5f10a40a63fab81ad6aa150cf620808707a59d2290941bf163088f6203d3a4520b10a4529a80 0xb02af46218b2f90a85c0e19d2926432ecea311cbbca11a9460f1b5e654e3ecd400fac576a5179b92ce9aa510d55d75c9147d50b9e9e46112411b2d7ebc12e94a932bc51082f362514fd195b18a4c3b5938066ad304e44eb9ca806345ae944228c73d466150af1548572bb82876f3a4521ae1034e82df5ba5617510c022ec3d10 0xbc795e15709c52014c1030a58d1107db451211f96d419764112884424cd3d4a6616b5ead80b391e96177791ba4499ad07ae506fcc40b1844c8d264e5627b68a250496d41971fd690504065ef3c8955d78d13d880f4e91482c496d48279a71f84a9f078c94422031f908f147623212b0bfc32006343d7a8441f0f75510b01ac04 0x487731b888d660508f72be214869eb7a2e16b5ead80bdc2b907a15dca1dcc6d4d96112290d68b123827e804198c224fcd5b090e4beae803b79d2290d7081a1e9e871608626a94a895e3b1d5729ae60586bbb568227e804198c224b55126ab294a895f302818f46afc0007ee45ed9419710f4ac320045d8118d0e21c8175b590 0xa1f05891c30a5d70e821c54988725f5b61438b0431354a5401f24d095e89190590a82e3128838088a156e45a217b6500c197499ae2d84e8112406a2ea5296e3511190ade4b77ac38b722d10a1c28556a55f3f3d001f47ccaf0aaf0a8b2f30288619002046343a7074e7e07c448e72cb01ddc871295820c60dbddaa893424ffe4) (l 0x709c122f392690dd5de4f2a4a2518221505a114365821008f5e6d3323000e079852843f014449912cbeb6c282189a803e49a98150174a55143c2b90a870065cdc004945dcaf70a22126696ba7ac0ab7a2e16b5ead80bff00479a65b2a084dc8081ded1a20ee69d1772c6883bdbb8572022be12a49acb05a20e089126290d2d75 0x901c4891e050c865a908bd47303adecb86ad7eb612ee6b82a6a9488114bba5fd137825094acb0a5aa24521a6aac4291018f55069edf2ab694227030f52b518d0e07a080f6203161832efaaaa2ae901c4891462908bd70d5afd6c2503d021b3d8b194197ba45201016214880c37cbcf0c2343bc0aa518346b003e2e590bda9483 0x4546d5ca53c81463805e744e2010e15aa51c991cb8079fb3ba5fc55aa51c991cb8821fb09412694b554d51228c0e1a6aad3ef12ddca9335951c0b9ac42910078628180092ca496393239700f3280ac0b89334d5080b1003c3140c530110a8ad0aa1afbc4af02a9460c00fc15354a441294452fd13d880c5860cbbeaadf2f74ae 0xdcd67e5a8a60a308954803c19e357f0ebaa06e6fa02ee065c532329acc64a4252c6239bb96c15b114023c4a11bcaa0136b65183d4d6a0c64851e64a58c47385af0eb60ad88a011e1578942379554a306007c76be5a907602e44a18bc858bcec9e4121cab1836f7f9a0efe0716a2c350080e1b8536a67ff7c9b955f116aa8c00e 0x451949de0d8172455a7ef0558cd3789538326a7a9f4b622b70a3ba8c557c28c00e454a50a31c06678d86e14774be1034066e31515f6015632832f5555d228c5a7c1e3bcb578954a307c9a801fa02f88bb62f54b5aac7aa1f092db88af1aee6b3f2d4396a496dfc07436581eae3b9dbf775d6ae22451949ad3e1dddb51e351646 0x5add47af8db1a9034c7595e558894c3725110632499aaaca58c493782d86b632804791423071f92a8947200611529e4070199f1ead84a2f3d218b82432890ed6e850719728981596630107c2ea84bed4484784fe81a9e8a81b851dd2f8033761bc65228c55487e8b5c076f0986791b5f0f5b1e8e496d50388aaaaaa6a9c1d222 0x9e46e6c4c5e055d5555090e3dbdae5448a31743ceaf2aad3f61de4ab1b069335c632aa815453736aba84871eded7280ab194197aaeae90fff518f3abcaa0078cca4d4440d8a6081a78d06fbc14c0442aab44a86be00ff58be329a7556f22d0aabf2a71b1c9182b26a53c84958e0e4d5383a7a42cdca667f7a892f179e9065f6e 0x4fcb8d21cc16f36de8bd5724c511a3faab51fc4fcb6228e64cf804224a86a541b4f1a87bc554fccc4002b145c92c2ab1b8a9f7e5324f13a513a36118adf5da836d64801e2c276c364dea934fd22e6ea2f0a3f8a98009b670787423eec292887af92cf0e0221266a2baaaac4291007882898b5104ff49a8881750cc458015515) (l 0x2cc3195a8cc96c85081ec751014ccf0f36133672b9c77388161f5b2963853191c6c8594b009519e5222929304bde950f2e28d4658eab4f8e62f0025ca55067af15626d6fa8538c43e0ace483c98db9896f1ec60f1e047c3658d17248d0ddd9dee2916a3f85794feaa96a96a258d14cc400ac66b05093148b924681b269169ab2 0x69c906c83cf8dbf9637ae961141cec02670dbd8025fc0365df2961464001f1aaca8331546a010022e493e4c51ff5468012929072804a0e531508601013df2854003e275a01412f8354231c02f3755b2d57458ca39804a202803e01231541cb06a9e8a8e66589d443008119b77145e2f2cb5331c1b4f1d47230900660d5841470 0xbe42958de5454cb217deae88a67fc74a11801e0183d470199e1e6d1da83684cd9caea31e304f6abbb284419717802ab24e31c886a6e0dc90e8634b4d411000f010150364be1c15a1d6905c455de0182502f0045879463baaf78aa301b4f180412c183946c0187a955d556d4a317801aae4e314878f2f800937eaa9f1284df0f2 0xceebe06c384a3ba58dc6c384a3ba0d94d6a6e3c3dcc3203c58dc58df71ede0c1386ae12b1443d180ce56ce5019d938f169b509d40546e1c1978a49c50f9bb4d0a09ac509fe59574d40dbc0b7ce2b4d49cee9b51ed6147f9b428284543d18685e9738a1ecec6969a82202de1e7d3d69ff89db5f0c51ae51480ce1b2c80b2aae4b 0x38c92091912a2a7501963b5748a97b13d8beaaa901c0058cb10a4401bfc0f3e3383d9d48a87ab2a09a1516188cdd4640f73078b001ea56276c364be06c384a3ba58dcd3629d9b84a01030097bd8a11cd0a41a0f56a9943d38ce1a66e5c282a216915372666d310a1e4d0ba9a14084355d4da8f6b440a28f86caf06d4b972c858 0x73101ebd47a86097314c721660fec399506620a142a8a433ff785ef5125fdb2d82a3909e274a2750a7d58a6c3d37993f08368280400c8ea2903cd93ad8f1beb543170307152bd28111930083ddc1829ad453088390b307f618ca8331050a1545219fe152125de9423f0d61551c022a8a5e097a8c28dd3d496785333c5e00ead9 0x497f6cb60aa144ca07175009232a3f5d431703071e150443e1092c26b51cd6b1228880e14c292cb60af86be32886b18b1452f04bdee508c44548b4ea8c8015295c5eba5193b4146605cce56bc5799afaa0ce1821ede58d6bf564c4421eaa45b4156a50b86c2bc5f4e7e6bebd6ae3c85147008aa833980ced44ddf3ea0da78c06 0xaa56d25a194523a7a9acf2a6737b508c1b4f199fea30a384d6a3333ec25b35452f030791f06e6c3906d53317c40c9c9fa60ead50672135ded4523a7a9acf2be3ac2cbc6ac28b16ad46297825e01498b131b5119419f089c651178042b869d51103638558a28c81114ead48be0a838e3302e672b5e2bccd7d506751819de17bd4))
(n (l 0x40870044b3548c0472a2420e7552da6b61ae9ca67fde7e9812a452805d3e2a88ea222895a5155043c34cc02981114f2d4abe12838e3302e674b5eaa98d81506762d69050cd0a6390b333150ca291d3d4d679533fd46770a21de577a53194a5a86ce5008f7a8797046632b519c2d9cab32d15009c0a1883814c72598a59998873 0x2a46254484675473ab968b50c94611854e014cff86d61854a83800d52394ccff2561221b1d44b5c7942adb3543d00e0ec031603b0ad8c1296ea07e80a9b375ac8a020383b00b57cf68d390f7700c0c1442c8402944850818eab545b0c22f2141979286e1f35fd147014c85d43242aacbaec80f46655768ef54dcfa145fd164a2 0x152442586ebcb8bd04ba221d101cbad2e282a736b4228b2e3b013d3d402267c9931492f0c9fc28d0fd1a81aa472f98a063f00b98a832e11beeaa561112c0043756d39060bb41ba732a8e174215b08497bc4d8b36ac32acda856fb201007a31ba3211ecaaed097ae20af214fc1554ffb432a92f46807c0477b514c997fe14225a 0xa54a2354a39b99ecfb516609abce6cae2543397aff0a256ec2874e2942f7119ed5524bf625d9561b5b516d656017375f6d1fdf40ad8c0bd812c8ae1c44b78ca2354a388e282430b38ad38a05fd5904144121c9225a808844863432599cae76a070141bb3586b0300bf88240a112d4049deeb23549c5493119c7c2473c03a1c4d 0x96a938abe0a6e090085d043cf82cddd814b8a830880bba9f5cb13acb7f1e8050c8428b09426c15ee5cf14bc17c465f583d2a511aa51ce2b06906abe0bb5a025a63b860379cb16c254b8040d1b049aaaef80730143148b4cddb826017f3c4ab20f450101c1d8b5f9446a947271505049932e33a7c14106b044e9f4bb2817b72c7 0x672a4b00e0ecd3d47c00424bc143b81a964c57055c451ebc694a64e031562058c2202ab096f6f68096b1ce0afcc02b14b3750576fd162440a848408b385a4063f82b7025904511aa51c470732824e2b17a9b8ef568e52024126a817f5641053aa8724a020fd21821112cd0ed3ce549e50383b16bfced4143dcbc97d5606582a0 0x4f9a9af68a294a8072c44a6158a01371932e42ad301e0059150c99029489620d0e21a08b355ba07a0ec6c15c0120c855045ba3354f426c147a0ec74d012a0124c5e0146870357205b18497840377e8c92d490e672a2f281c1d8b5fcb86456506fc00c860b016d2e065bffe1f007be1202f28157432a472864165c431b8b5216d 0xc8fed5258b58330d00078aeb5585178754ad24882344f12c5ac5d14997c4fbc1460d1e6736a063d80bce2daab6b2db0a0124f54a9daa81ea482c64ccf67171450aaed1a72a144bd4caa298c84f3603f91820ca8909582d1aa07a920b191dfe0abc4d533fd235caa840e31432fdf520c1231e096c9544d77546144e92444f17c5) (l 0x7cd46e778a3b5d69a48a5e02601c1e83b00f5d914d95c5aba89f4580979d58cad7ef331f5e6d6d55b596d851b954a8c82583716a42da2583b017f7d5414676a071f351f162af78a321dc556aa47a67a8ac9ca0109058c8d0efcab4c64d7f86a756021e647be6962d60cc34198a8dc00aa4e0535407cfd4a6029313cd4eac043c 0x8908dc00271eb482925e152205e157a3ed1412f87552a0e0049493524cc6cc5088a0a18a1ec6d39390b8a209ce018083505a3d5a15f795b84840457b441aba7271d406020a395a0590808289ca8504e028f34c64d5f3198850422a4f512298d301399935a9d5f3378331aa1bc3326e3d4d2300399527c4ffa52415f65031e4f5 0xf2f3eb6c2db6b8d03c78e073e94aa8dd733aa683807c3537969a543aec353409eed547d554315a72378e2cd038b0d66859a54036c2c655280e0ce4d0a082ca5265f575acd5a25908a938a6461b8004ed16905e15468794978f525946eb1829c65b03233aa0933fc61faa2586be097b441ea97a3e83e19d5341c130f28a71ba91 0x51c92182a912c2116860a2827e47643cb9fa81c065ee050cb4ab54fcf31ef6b3543201d555444e41351457fe59a8d32aa565962f5fe9ab010f378f996c4b16b28cc3414d0de7ad1532d53a9b3b596a2405f5407599182838bf553e226bda850bc829400eb85163f4059c8142599a128201b851db2bb52aa7fabadaeaa93d86bc 0xa01153328f42093e02e16c6652a01d61476255be458c22a9fe84a07012a239b50095134f12b6828c655508c322a2c74a08acc0f906e31e896028005422a20155d0540e0079a514d24031b94a096660d0541401c72570e58e940157a90a7a3508a88a482aa2cbe1aa6f4c15fb90bba1044db28f47c1632063e8ba0ab802d5726 0x52182581ea258863f4281e082a091c27c9f934550e80a00e4e59a7122dcca3dec99ebeb4129f05d009818e0cba8850ed281e31492190231888609b4d45758583d1f058c511610614565e7142651f00107299846212614e35900ba29044c7058dee82b9372a3d3d857c16316240c9d0ff2c047dd744502b60e6e9214da42c24f6 0x62dad5016972e51657c2c5856395822380cda7b4b7502c9b105808037858f68aa5720392921e83d6f6e5ddd5f058c58809289912c4301faac04b10c020bf402483d5812f8502ab52d0e0351d91baaec0a153380d4ff89563e5cc03d0ca54b1d00f4f21c1d8253be4d1541401caa17065f6175f5a094f82e804e1af0f5057662 0x8741fd50c0fca1d1c3eaf6e87c51d2e1ed44a43d28e8f0f2a6f9c3c29be30eea356c3b28e01d56c60e8ab107352910e4ba2a8e2a047c382bd086f537be1b94ded86d504361b14deb86b506361a965d51a54485868576833ae78a33286eb0cab9aa19145818635085e18943bb86151b361815de42fa8cc85e52150baa27bc2e2b) (l 0xa744809ce90960046b88a322f1516d0aea6c281ca15a8077b5f21403ef4ca9d5285540a6a39c2d7faf2ec0bb0aec4a0a34055262c96bbd29c0f126a702c4929c07122a700c4829bff11ea29ac4729bfb11aa278c4629bf7116b856452ed28895048e221512443ab842194df9885537de2114561883516fe209668102a6fac402 0x577ed52d3fc5a889edf2813d071c125acd9670cb571fb200f7c8536970f5c457105afd7b6541293c2550f7f00899c40d0860265c384aba3b5553033577addaa02a1b1ae25c548150e011384a4aaa9940aec4bb22f6432f3abf8c9ac6ef007b6bae14be429b4a3ab820ab5becca3238a5301c2005aa2ca8477d5f297cb5013a0 0xa59902857b4cd10c07b60e0e1f0608d5659c1b578b6b1334fb6705cdf2b8ca04f41edb4b5d1a1b12a3665190f301cf04d2c1b00140d3c7ae06c4b870959c5f2aa0cf2414af665e8d0c8798010114909a8704d5e28cc1f0e41bc81419a120c3208d13c00dac15d45deff2e0721280892c12aa825afd41a76c83343e0c11a2796b 0x66a88067c6c0264554a882a860a2e2bb4a2619acca43707a52876944c78cb4b37444b3f6515be24b3070ea295c8120388dfe2680c587e6a824a822a5450d440ec0bd45b50081c13977280ad4a81728b4a0704e5daa02a383e1d89510250fd52c00c309c120898668d2d1bf88d5acb19458166a806c55ca6207b57717aaa91e09 0x8ba4af077a5f5542e6ad0e11e90c36eed7c6795b661eecd988bc7096ce3e584542239d4ca0e2cad2a250f6e7e8173cf9fc5ff572ad03f92d5e4a34757f960152ce0b5e4ee7c211cacb6aa96e8ea2768ca06893544c0067553555b0b671080b41cc133295e3ec07b3063b90001741488a4a20259b96a250383d3b157c129f3541 0xa1a1e45130708c1b1b84b9a575498a03747c581e49c21f50da30106cb3119ac62a067a1dfafa1ca6a8d47e5dbea09803e652bc7d80f6613118abc8bce3cf5b7d413463e7d59f15080b45c516403af542accc796d40c587fe2fd2a3625a502ba0cbffca41f597d45f5d41aef8cfcce6bc2142cc65d055d62889dd67650392dae9 0x8fafa130d99f16b318a10384e1ceaf5e3909ff57a9a818ff9c5b8bf4acaca01edc3f91146c4a45fdfe5805d43bf9c5b8b57ad262d1c6f2ccb4a0577fa5049e505149e7891d5c32287f9694d4261fa2b4ad908a8f8f37c83df801f91102e95a56c0e15e4f2975856fd0e78554d55282e9cb70adc4a31b714b747513b5460ca7a0 0xb8de5997165a502bbb0acd6815ee96a8174b2ef6a498476053eb465f4a52512daf9880a3400396634f4802d5ebce108692ba52e96a0af494121b6e1464a9aa1301b28c2ba9734d93293e29a8969200b2a2d68a0376ac5af03e6c3e5d57a8847c99f3f80944c345b208ec13fc62a9aa1f1607927087d4368c041b2cc466a06787) (l 0xd8a681a32ee6daa8a0b29084e41fc120140ba59793a5ae98bbda82bdd8166b44a0b32e2cb4a0576b3504be7857580734358c88427850e9186088cdaa8a0a092ccb8b2d2815d385e9ad02bdd3574b540ba5977b524c23b029f5b66e33b6aa282824e158219a580a0a86200140252dffc6000b3a2f0850b31d7425169a7a039a6a 0xf1f5651deaf51f5e1f568d1632510d958c0ab96d55b8947d397a0448dedb92962d5e7f214cffb7d6455955652012821f41cb08a843b525edb5b716e051f3eb4d47d192cfab94a055428f9f2fa9104327db2b2b2caab67af4e8c87abd45349d98e7159aa94e3625a502ba0e8c047b8cfb9abd508738d2d74d5057a19fcb6a087d 0xc7d6fd585d42059067bcd6df5b816e15f6540bef4cbec2dc40319965c504c605e98c70729c37190f282d36ad9c2ca012c270aa8a4015758112aad46558bd738669554b77b856400b4451180f57af381f4e5e811237b6e4a58bf2165550095338456dc552bd431f361f2eaa947c99f3f004e41fe02568b66345aa947d781b1907 0xf89fadf3043a79f69409efb0bedadc0a6328251312069627250588d3f5818d7994b609838f22862d62b592d4c5e01f1ccc787c34c5867722d80b994a0f87c3098bd86fa9294a4ab32abcf1ba9494ec4b32ed48bfeaa50f6e8b8192cf9f835709834541ebf1abaf72283ca999d0ae2bcf5c20a982387612bc6c660b222da8827f 0x8f42bf12178a87d336fe3c6c36bddcb20add8ba12eaab2d2c34a11cc96a37a9568538c6c6c0b8d396514af428d3040fcaaa03d8f52d82803c4c2a80206742b714c3141e9c1f3c41a198a80e300ca245b312011980f7c24023e8ac709844c48795f28a1f2c872803f3d250594565352d8718d8d6142bf230af7d861ab8d2b2faf 0x92ca10a846ba241aac6982a85fb598a1e9c1eac703876736e866736aa634b578aa26240d2cc8779d48c5acc69cb28a57a140f2a98c294f63acbcda819d071cd3bc5451da1e582853579f0a53d8eb2858a0e21642fab0900aea50b6019d163c0208b79342401c496b28296c66d6380c00e0284a5216578ac96a3e6d9b429abce0 0x6a03341c7ba9559160303c757c22bd42072e8abe47527d5be84874e8b3ff0561d5f114ed5d4ec77201846a337cbab2e28a424d93de9feec3193601f76353886e0d05856e910a3fdb5f7946ac7df049c63eeadcc14be65fd9f42a21e4ea29c3f20fe2434e5db95aaea4ba82fe78152480c774a5d4d6b1507162b96fad65cc0bc9 0x4c50ebf1a74bc8186270334b2a323c12eec6b572023f005f19451ffd57ea5b8d4c9519fccf775542317b9dde073522e2f8847d1ad650f6e0c967cfe15598d87b00fb70f572cce3d6c7a39c4b498a773de03b56521f1cda3c98b5307d9ab55b655c5ff8f64e238f77d4d6e45b955c250aac56b35791602f3adaeab4fbb0b312cc) (l 0x68c8f34cc0006ba358aa93ea195132e24789c3a85eb961826061e1c7ffc25d8cb63970024c69ca6b2a2caab2b2f9038ae1efe66d026d27d62ab132c32b2c624608f138750efe10979d521869808a5351098a0b659eb4429d094c516a2c3e060d306538a614c546c72999688141829a1c4f233f61a85d4d433967a819fcf2c469 0xc50f428d804de3989661500ba6621b1466f27952cb43aa748e2fa1b5d2267162aaba24b42c2eb5339732a65ecaad7ddaa02355043c7a168651300e4c13fe00a2a294038bd94542a07894b112c01f94b15e24865548c48f7ac32b88504142bf789c3aeb0a0e1e65005f155add71433881a61c62bfe15967163c481c5b1fbfb1f8 0xd722538c60e1b53080ddeca1f5ca804c039304ff802d2ca500c7bccbc42eb0a1f5d8aad6ea0d30e32ceeaafcaa3aba6880449d669ca6b2a2caab2b2946f18d8b8aac3eaa605ca2754d505884c506a50a8793c8b01acd50674d11a729afc78a3c83ceb74abd0aeaadaea098d8989661500ba0074667048acf1fbea31e39894235 0x105d2d40c386002927ac2d0cbaa2f04a0cb7635d414d6b695a45494107ae279160359abcea572d7598942353b57a855bac22aa06f335e5967e607d4a072e8abeb45071e637c9f4942788082884a8a22cfc3c38fff971992bccbc42e2ab5ba834c38343d2838d503c4879132dcc27d62aa1f5d75aeb0a1af8a8d8dd557cd69fd6 0x86548303c9dd973ecb3803dbdd42220ce1f4c83f89093d5ec5f7d7465be569b5de9452d80056b2d1d61c608f435207aee4021d25e140a046ba82c5fe5b0927647df97752a9450fbcf4f5074e1a761107725dd52e1c673181f76f4d2c2e2201d3a12f221b5ade0f45428f36b94c19eb0ea643cc4a1c1be508d4ed5d4d7505715c 0xd564d2c1189e95de4f8b3c2ec483015b7c2de2a372844ded4136fbeaef312ba1e3b352e0b98ef3ba4eeb61bb14543aca8979a2a4ca7b5ee8f02a38a0513eb9644eb61c48b0167ef2534b78151c0eab624b0e2520748b353c0bdd083dceea2cb93e8e3598ff1a761f6c7ffec6eb2a27c9011b177a40b35748ee93ba84bbc4c308 0x9711e2cb6a111c2b303d1ecf84037f8582a91fe90800607250d5cd319bfe358bdc1168a7d35d6ccaa69532b58d456eea33fd900138a803f5738403519439caf9180452dc5060a006259ab8349039154e1598815f0100b3c4cae607db1fff76ac96b6315002120040acb4637baea102df80204807d336fe151745f4a837d9480 0x52c8b1a9473975f857e45b2135834801a9b0bb24197e262bfb9801f84bb96d44acb05155d5af0516f0546fee6764997f67d0a82853b6a3f1c83f89038de323f7b5089b732c85d72150285ceda8fc309026145aad60e0064f080d20d47417975649774165ccc71894582ebfb2feea06269599d405e812d10cb6a1944ddb538149) (l 0x8d456f2a4521008c08edc9696621e02e527a93092d559848c08b92f0b78452df5500117794dac8a12084651c00fc73af14e3b87371f8e6b0241eae68528533e92a4e8288ca39cba844b378b907893d6623102d511ac8c02280961f7c33ab7d536172a0c05628016071cc7ffef6aeda8a81f868b55ac064e69772aa26bd63ecc9 0xf2f46f05f8d51cfe0a80d9932286c5e80728301580128bfdd403705d7f6503134accea02f4096852a1524f576d46243898eb331181715e1152df504c31787c574ae4098d4023956498217de86d61e570dc045c62d298965d5069006b9f2efca9baee1bcabbcbd1bc151cfb916e5518767fbf80a09fc2bf22abce0728041211b5 0xc1ccae3a40082661a826af3f0c37f6edf818d840691943a4aa1ff0b34a824d00fc0c00dd0ad6fac13d6afccbf2a82ca3934de447000c3941dab82290889a55e75f51409ecd4a152f30bf228183440a764d2a0f7380390286f2b702ba6bf1a8a6ef2b3e8ae578af3286cda95f0dfdbb7fcbaabdf782825733492eaa6ebb86f2ae 0xe700075305684bc1286609cdaaaf3ccebc1305034aea5220027412501d41350c4cbc0ade0a847a6c061f3a9244a550ebc194a8d655c1c7b43ab2fa8349334995375352ba2a09ff0b34aabdee3201577f549d46005fb00d5c64310bc59a941330d55e79a54ae26c9ad50879996f0020b1ea060116b04401e1b194197b96b12aed 0x871fc89a9b94c0461840311c80a5712b87ec92ee82cba864456b0700d27d2b6703276b1bf2bda8d0f00a05b88651cea827fc503137acdaa04744c550c146964d30cb5898978353012b48032935133acd8a3100255586a3232900da02740568a0e09adc42cef35011102e088785643da034816f9b178202766759854135c110ea 0xa07f3bd0944a150a9c1be9940a706b17fa05f40aa16c477e1d7855e11432f7106906a3280e7a103ec5057a7134c220601231f90af1e25c20dc50fc6169a7a9e501ce7d7eb508c6aa91289aa3ca812d1d0720d0f7824a15387fe62bf0472525c4678fff0c16323cc3db9612a84d4704a12b7cc57e08e5612875b3511a0460e804 0xe685188143c95f92a3100a59cd6c044ea59804339d14181a2e60a1093a9aac016ce4a8db83c0855c674d9f728cce090301920a0462010b392aa6b662500d8bd28c6456afed50794f2191581106001f90942d243f2c14271539160d9a7a7b90145c8064758d15ac1c00cce0a18dc6eaf081d8af2a153837d3a81c5c8509c54e43 0x50254266cc89002b0915ba945a0309d144269e92a0729c0e25428f36961c58d80aae5c8bb544dcda7f8579742aa68195600076814a04a8c49cd43307d50240f0215991200560b40613a29a2e01c8fca530ef158b562756cd280fcf038b7950f7600076810d02940957e939a9a481750696bacaa51992da82d595878a54bb552b) (l 0xbf15bf950150dd4a399d7aacc002423da2a64ea487a488d12b391448c04ccba32e2c3105100e0b68e47af355f964e12c0c3e66bfa55aaca2e655007b67aa548c8847e5c994ff50d5452500a24da02ca3d07600ca28a8faaad27350555b33428c48d99722ed51375257fc008ba162d5579742aa69539cd492c117b0003b702c0a 0xd2448952403a944892c0cca698e013a920407b1f154b0a560bfc68beda8c290f4118a14c3069d56193000228c2a435c700807e9b3b5d4911895109ae02a67f9461aba55807f8f290500c0b59a9442822874a2ba906bdba8cde0af452b1fd1419ef84a0f2ce2a2aa20519683049cfcd5eb5ce17495fcc79d944a3e50c134481b3 0x3c281ad039a3423926a3d4225fe86030b50c93269608c0a0bae60cad02185770b1c11830087a011643562b0403e1d6723000803850cca3d29596f713d203e2a090403421fae68d35aacf49122547528910cca68903fa25807cec7099aa11087d301c61411eab300e238408323994746ae10a61a0cf85af5cc1970f503fb67a68 0x2d55a45ea3e3cdf20f7e063eff560c66aa18b435104ab682de8838579034196d47f2c0154d439c66a6a2719d6bfbe94b74750a354605a194fb94b339296ee622db555146262520805c44201a8ca2d15b4152ae7a5067e8c0b4e4ad5cdcb8615a1a481b50814b7f9894035dce126100da2a9b2d456ab011a01b807db4d6795061 0x60ec9b94a300c43e09cb97135a92310063f95b4ca646108516d43e50881cbed71612c4a887a6891448e4d8e4b9220b0a3753a912a9742d3e600f4047ba5b091841d43d55ade8e0b4a0e741a46ca29c7887aa4952a4bea1f9d1a0c04d8a91722ac9aacd7dcad64c45b8a0774ec57aa8b140c5af6602a051d1924eb3a50aaac452 0x97095a29885cfe4a6a5500600c58095dcde33bbe7ae3555b51358ddf832e0ab17bc72a762bd5464a062d7b154018028e8c91a893ac255467ffb5c117d55069795501bb902839dbc82fe44ae2cb83a9a3eb52b617b451b80705b57ea8b8b231aa061f2259b2bf259b9431da541fb6463c3f5a4e280912daa62c58940e5f8b5909 0x31ef9656cb469657b5459fc7938290df25a7c94f38aa825d04a14a2028baa2114f7aa00b65305dffb5bc832e0037e3b854c405ca1c2bc81a0cb6a3f960caa6a550062d650597034728cfd235508d42656500cf96aa6b1004ca2d851436ad03778174727c81942b6c29fc9680285689b16a78a962b588d421508d5941fc86c981 0xe014a9d6060e558a308e805a0545e5719efa504ffc5473d03fda83ad097b815afc023108c5d528c76052b0984aa112fec87ef84af2580197543389ae38a18eccc144051754733510340f5ec78d12a594a2449a39dea918429440508d94394ec7d461da0eef92a8c421c505c92305031628e3249d7382f82a0e745200b56b7030) (l 0x500167a9cb35808d140198041daa81028b907f1a0681fc34f8d80ca8a562f72f5036b152f2ca08006389e5d227975371bc0de82ea0b29671b2c74a310e578c85299c225091427509959401824c076d00b40acfea452a8083f59aa62c939a8a98808824967eaa21050b2a81ccc567159c97405c4d56403011a846a18ec4a82d05 0x93fed41d6f7cb81f0d41ae849dfe57fc5fe8600684fa2a58a595a04192685024a2829c55c339ab6412fc3544152297fb5ef9703e1a806e43782ca3101038ea2a5afd63a5f50283808d596805a0548a504c125019762eda5f997833a28aaa13099594022a172ff6a0237fc5067c56b9fa18c02115a850b7b030141b550be59635 0x6a5118507e70fd3638929752408254434a67fe0629827a1aabce30a0fcec7125287ea414818e13a513a7d5753528d28a67bf7086843f5cd1a6b559e92244a8ea512207ce1994d083fd10f4900a26005c4d127d152c144a9454cd5088476980eaf7e1eb892987d730d504da1afa55e3c28c2a52ea20a914b553425d0568059c54 0xf51d7c32e6e78ab5d2886a0c2a47165c617195e65412e827d051a0604334c8212f7fb5ff95f4544c481a5c24fb187db423f8ba884a0937c4544e26ae19cd5b220af86a08f40c1a767a48912a3a944886653420b46a2f50f5e30c1a21e9206a48a26005c569a52b6897247d152c144af7520a40c709d289d3eab4a2c76b17aea 0x30ab27892a4016a36a3d155ad2ca960b6028a667c4ca08622b25a00beaa757f19358ddeef19d56220c50608611d586aa1e1448b6705f4aac4418a0c10c26f8740eacce09bb778150a245b044f4c57faa11377854cd7e8aaf7828b372e24a9005a8da82a548fd9162e056aa5bd16f553a1bc292c810f16181e22a0194f14546ff 0x5591102e95a56c0e15e4f2975856fd4d51fa9aa8139cad6fe5a84967304da04f40c11eb932e38b85ae1aa0107fa3abc24aa9ccff2ba973b284621000e83fd331c1b524edd508800d23b60f39644274abcaa8845673025bd0283504fa01c2d41f6946dc500b609ff54006f12991426fc26b82f7416b6520b14b611843952a088a 0x48c5410466a01713ce35f1852ad84e1563253a0630946f2ab40001a601719e3050b14a30c562f72cc23a217d158f546677c0b5fc82a14ac2615a85ca16a86aa0918802d0a5a695d144751d929acc8a5ca0c16f42d0ab61a6e0514868a14a85ab09850a011be60d76f2066233fdf859482f72758544a85182ea09119463523d68 0x337826c9972bd3c8e7b5079632a8819549151d163a4d9822a1d62b58ed7f37913350ce850eb1e28e8397e9c1456a72ec0427324e3b5097c225e755680004d9b9e069fa5f6ae1f88822900af425f43ab784083eab0b8de1eec70ee581ac0b1403ad6e2f9d0a1d4e5b95a26cafd4062c0315a2bfa1d40638319ac748024d910bab)))
open T8 in private def ad1 : T8 := (n
(n (l 0x85c4d4275e89414e826d055be96064c27f812b40a88762508900eb3215e48068e7a5460da056d44864e618ff50200fec50f44d4c4031e7b520467ba20f09579a500ba12285ef065fc2142cf558d9300026827e15a297f659901c205d4303a20fbc9e92853d38d08a01068ee154100883a118a80af425e39d0eb442832a01922a 0x606b5b20a404e830d065f0b51fde35555c1cd3480b780ec4f9399e008e64d1ccb07df6f4b6602db614a0ab4295dfd62f7bd9e1a853c0259b9fa2142469cc709fe0d20100ea814a142d0ea3fad412ec6bd1a8adb04c036836da2540d6b6414809d5adfe55fe94046858d4cd18a11f68e51f10fe761687f1a162bc2a96e4571bc0 0xff19ae6ce0919aa33e06281aa112537382004e41fc6a78e870471006281aaf6a0716641b4437fb826e8285c0579d50cf609aa8610efbf40527b97c83487403f7a704736c112ee065717a4dd012a735c1979469282d5c646ce641b40ce06a00393c115c5fa2551a7a354339cc0d6b6414809d0f14d17fc962ff333e825b0d544e 0x9097bae47518767fbe22bb1a82ad00da14aefea12340c984ff029508f05d647530d66038de3a6c4e69e1f117442834813edcaa0af42851fd6a097a35c5141b681ad6c829013ae23e26a3fcc54a6b1dc024d93de041c54738c737cf6a4dd602a22ae5051aed833cc1978085e819ec2a39794faa7cba3d480b0bef99b384060340 0xb852dcaa0af4285a097635e8d7145149a3e7e28448bb404ae808c89417a08e8c95108adb3682422ed4c8089012a9417a085f23fdc0ca82ad00df48460abc9ca17a05472f2ac2c246819309fe052a35f3d26cc73a254295dfd519f7c8ff704fb0bd77285e8bcab0b5a941c50894ee8e75a89509b6507a34fd6ad211ce74eeb3d2 0xb15e680c25486a5f25abf0e50254e7b80332240407a00be58729cf30ffb0449f21235745860295dfd403f05d50ea032d16f87f33aa8434400d202163a4a7b43ffc6aab55e112a254bdf2ad47fd974473bc3f8c15f564f7c80413872905e26a01b404e852a4a37f5091ae2781aa0d6c4e6a65ebd7442819309fe0d234c0a504f 0xd83f1b535c2288292a705812c42e198c189d03f9d002d46a0a57ef0356335c0d406604b3820fdea207400b51a81f8df21e347403f7abf54329e5016aa16716cf956b1c224af2641b45ab5d140786052a7ff6c3d14e95c8c80f4543324d6a736901abc018003d4502560e1aaad67826a0ca828d055a122846a3105325601bd1ab 0x8523534a4a0cc60c4e81fce8016a35052bf787f7050a18dc197e06a19fac6b3e035a9e8d50fe67550868801a47530d66045ff200b5415f4fc56b12a28e56802ad56aff8c1a49978529280a1540495efebd1ae26b8a2806d013a2934cd1fb91632edb555806acc48cd5bc727baae08a000a41cff0fff1aaa112a254525ef824e7) (l 0x94e8c531bc265075a49851f3981dd6c841019a12b7d250018c280bd119deac1d5908c03d00c28c26c035b852fa4a86ff7585bd58d22a111309aa3a06251a96d907202f424eaa43119601f83e1414378e857ae50a542c5221862fa0a122859d508a098806ac4719ae06a180ddf00c508e6c4cdac70fee0a179d5c116830001901 0x99acf87298ce7d60bf4623cca207cc76539403975553f0162928a4d450f822eeca3a204817dc2a02f9a37503d41051a0063d882a95ed601250a9c3fe91432f5a071272c132b222187286232c0b0144842517a001d8bfc23dcd5edc061eba828350021bc060b2bbfd1a86cd06ee0d3fb050ad42a50b940a53503efc1d2c29445f 0x353a0f562301d5a3168324c73167d44d928f0904dedb03069a84202d03a48ba94ce8566a230d42102591e80611822a408285f70a80be68dd40f5041468620a877818f0241d101cb49a8a1e8650f7e22ae1fbcca2007fb7cc24555d4ad2250072f84826f6d8082861d8706a10808ea2a453a40926ab183d35a0afa525c18e9267 0x12b7f550c1a06f46cf03961c558d51584acd4361d003961c180841566266556908cd78052812a45a1817127a41da9ade4a6c59f0ad66a557506cd909a84202d073019b8c2e14be92d16a41c514cffa416c26a8836047b30101ea07287fb5585894385c5324b166a8ac218c0d82800e55a10e2ac075b3415f64063c89a301486b 0xea8a6750c1a04a82fd8bdfc24137d62a132805b014b7428a0e7530b5c454eb5663f021de072c38ab07a0ea616b88a9d6acc7e000b6b9d4475fd26951d28d300a3010060d04a0e83a1f416a11d26a9be07ff122a20a019d5a46023a159ad84105006605d5106c08f6aebd0c8d05b31ce0464ccb58a812a05283fb1cdf52e736c8 0xb82fd06b01fa17b59347a966945c6d45211259130ab5503144602aa300921145e184a85dd16806f41058dd66a53a163a985ae22a75afc09fb8d0c416cc05a300c7094ec932ff3576028280ffe6f1d1af48bd82824f30ad42e5c6140ff34ee954d54187d4b3c20290abb1a41006f9534a83ff8364ccb612b35c4c3fdb44420a00 0xbc90601145e1852abdf2988c9cb2291002b514f54390319e0c76cc4820d6c9ebac5ef49284dd8194e559a1750a18285ca8024555704b20294e8784ff5176571fa5479402326e72c0f7f8e8e5a4d41eed24a137442511bc076ad6e7a2e202473a4d431983a586a98de172e20b61ae9e80e624a4b05e0ec9ab03ba0c0076faea67 0x8f5606a818a1f28c00814d421016986a8260badb2a2e2b802966e075b7ab0b14600f47050761cbd83b65e7222ef8bf5a9a1e1b0b305d669507bec40a03930b5200e14d5e719d6a33954ae02cbb123b50c00302e5c317a45500cea0c00e7dd52073604558207864d042a065cf5683fd35930a7a5ad1446546326e6e01aa06282c) (l 0x714dc70b54f34570460c43a0402d432f283286029dd3ec95a5419b9af1eac0e503543f50854d421016809ad7f7d61b22ffe483029054010bff1e8089669ca9a0fec2e1095ef06d40269d1aa02742fe83eda5571c510d50ef0c833e0b3407efbcba9739821d6c861021a13b5a20df41ae8c794100b1949dd3eca7223064dcdc0d 0x2a0f7d8814072618a401d17fc14aa00537190fef1b8a7a7de05717d722ae16b197872b3a830039f75481cd81256081e012c9a08940cb9ead07f3a2e3a14d6232a36f83102e4092a6883c044b47ad28a237ae8a6e6bc9ed6b550fd40e50354175248451780b41881dad4a2875b8b80c2db28e8994af5700fab189b805af669fa3 0x55632f1953516730f504d6bf2dd62ca750a34d10155021d6652ce5e88320615422801da0e371d5065c73005a13a846011cd2ca04369159cc116b6434811d09fad96950803276a2157f5436430c0826042746c5bac554ea45ef5aa864d3286a2f452d208855d86061545eca01a28168d94e56ee505d762478a1800661aa0c2cd 0xe48c622e48cb242834a0ca83ea748c7778501f969a540fe1ba0657514af395cafd00c06bee81293f1ea9d0061751505a8a671609aaf08a8af7a40a222c5ee1439c5826abc22a416a3102b5065b7148142b5065a312b2feac2034857003fa555fc5a5162ff111483ddc4003c30683fdc7562ef710740621d1f724a554ca01eb49 0x65c743b05c7b60c4a5540cda630f00c2f248cbc614135875795e1cb31708250f6600c0fbe8f5418517e688545338b04d57845457bd205065669507bec40a0390e9797a416a29d20a74ac3eec3edd882ba8bce4650cf66c15efbc12560034445c3562ff6f1bf28c02213184aa15a9d0a5540cb9d47249f140cdb5147429553a4e 0x3fe824d6c804f428e807e2e2450192c2cb1d6f150380a1a743d3f650a942008aa011d80875d252ea0c9448591d6c7568ef150380a02cb9a75fb2ffea152856a22a8180114764e410e822d001cd6748955efa4d632c1ce8471738b0a3aa942a093c862d748fdf028fd912c16d306915d9d4d31e806008e9c4a051d14020836620 0x64ac1be846af3ce4045065c1462ca4b1430419413e5aeae23a26f9c14b2e3f9515815a858a22aef4a8a29355add03921b42867b04d3f53a660c96e7536963a8f41d80a01a490fd976d40f056054a03bc6fa8aae22aef4ae92975090a5218323292c80c0cf8da0f41d8de252559ac8eb241215ffd5e80ac0a942b51114465de94 0xf2075416d900f7d0187c32d925fa1040390940928bcbe8036bc122ef4450c0e5ab8ff3136a632a5044aab033e9a0f572f229dc5fa140675cc760f2a52ad36a04b69453a6e34c1201d7942205b41205b403019b41c142c7494ba87044e2f151b8b7086fa4d73c4460277cd50c96c750383b1c4f0ad4020611402629d26b1960e7) (l 0x41e4aed32fc81642962589071530f1d9688b461eaf5e45116a7a58ea0bb6d501cfd100320a790177640346c01480995c4f1667791e8346ae6eeaa10e498ba807bbfd45e5aaa2396bab861d2cf6a3e116ba05201e0754015c11115502822bb129d3b47c3abd5511c0053861d2cf688e4f8ba31996e5008abaebca0ed41d2822a2 0x79307d997b235c0346c0d480995c4f1667791e803aa096db71f1039219442039e34a0904c62e03ce60bb417edc49895e05400a70aa028aeb2208550085f43212225e50f141350517826c8a02acd7026025d24bd1450ce605accb33b17167a048570f1b50ba6c8164296240e2a36f89101634b91156344065be5074fc76a97d3 0xf01ce2cde25061512d40a6d2031e8d186aa31a900a337cc8a12f436e8c573289066254c2ab07591042a8282fa1548bd49238be1f282cbf31e64630344400794361869860a053135c41807b9900cfe63cc8c606c079450438611b1cc4948d715a5aa35e0062036c420830628e7c880817675c7942e9b20590a589236f5e080b84 0x3401a74f697457d0286f48ab560a7867312a38eb9a08948b4e07c88e996a15ad14196824ca20682a884539328278ea8bfc055814e91090752203a505d40ff6ab063a406d5a2844b460da26c3a8e099a86fd068014e15405d442840538ea3689b0367dcad1e4ca09ad4e750c45a1ef64da75830236854a80f1950d8a1b462d1c6 0xc25ca20a901f065712483059d46a21a92479f80241276406ac041064c4a88f881b28ffaaac15403ddbaae1880a19986afa21056044203f68326157591274d2f1a8ce79cca0068e914647accf409ab3d2b388407320889a98804106005a01868921409ed7e860aa01eedd51014cd4205d832881303e962c075a9a5e5139c46500 0x50c963e8d40c7e280c8037da9d6000c07211f3d7510141d5060312a04f2710093a6ae2fc01b32b83a963bd4eb7035e1a4e400222842bc301d51811f01c5388c6ed92a65f5941b52cc180c2a113ca0026821a88aa7a22a08c1a801f914a914180c0a1c74e3b729505e0982ed6a27ee64595d4c24527f012f5d39594285680ea18 0x5606ddb13b0066ab37f64989f40295accc24409c034dd9262081f10232f8630193cf7a0b942d5036e751d908a4b90ee765d100abb50d0e9d2699b86e47a2cf54440043b291c3051c0f79cc9310d52a79265c535d2d4ea3980e7092ab999fe319ad429683c15d4d2003874d4485ca19299129c40022a844b220824c8adb4ab02e 0xb9d729d4f1dcfb8abf875006dc307dc80a3e0d85704259c5fe71ec8f55da8689cc4119da5c30fc52b8a36ceaf4d1406d89a760180801fc4d4b1f0aa090a23a83aa0f283ea45607fa36811ed76a1a0fc52b8ed24d167ac9a2c58c0401352c7c2a824283aa0f283ea4520b57d38b81b03216a46504ea1e0ae0313184a484020d00) (l 0xc2a4847a12953c1b80c8192809334c608f9aff80dd457bb0c0ce93450f143d515940778f15155c3e51a94f403008cb65c59e81515c3ec013a85a83c232ae4031301b71d8fd900d1b0c53aae4c52c599dfc932050ca68aea08159fc082375cb399903aa64cbc0ac96400ac31440f5f0f7a103e5c830ff643111027576ac602e58 0x8629e81193e078431bf245692e69ed53faebc348e21734707991eae24d6a14b4555aa54b3060798bfc02722935b915dabc8834999c01873a7d915c014972019b3278629e81193e08a4fe1d35717e00d9828e8c7fc900c19ed4039d080d23885ccf30495c1cd43fb5442d1cd6a14b4817aa952cc181e5c6f08d4ea31aa32b6e46 0x898a5a39b480d404dea15b421550aa4bc7080aba758c722f90d96940e750a9b54a8caab625d5578b86ad48adca00029cd8a14f522b9a710068d8629d5f7d058b1cd04b0d01446739d5b11c209c20da232ff4262010043a4cbdf86cbc7d1a80bbee01c10821041f9232e28262518026e1cb38a0948e00582880a5f40413ace327 0x17ab05aad4146d64a07b8d8a29801e4158dc40fbb3a285bd6884c758002b05d591037386ba214e735abd59201eeeb56092e881f6916a73005626a0aecbe4c02066d09656b92f802ec520241feed9aacafd6684ee23d94ccf3ad611142750a039023eb948eb3a4a1bc9c142bed5aa342ac43241fa9f45787d3dc064b42052a17a 0xc40fd17a3ae62076aa813119501a80b4cd008cd5d4d08726c42292b85a8726d2862ab3e1720e4b496c4671c40ce7d5d08cf90d967d02d6968f300521c1ee53aac5fe75bcd1d62b09a037674fbf58aa8148cacbc5f222f4942aa558ad9aac9dd11c09800062f721cbec813719c2d4167524420348351c42e68e21a59b87991e88 0x170013981c34945a89410551c8eda3e811d61158b114340009cc4178821854d967e551b6025868a411ca3ecb47af818342850d1a252c5fe2928a2a2628a6a28284ca29b240ff20860ad43456cb4a019af82158d1580001076b15f85451513142650a16b1578d01bf0a7d3afec717c810569e50a7dc554ebd9725245adc9a475d 0x5488a03969f106613203b4c00588a45a0086288259ef4072c071d0925c8760c8e7826ac5340f9293a9eb53aa197eb0508f0c28014d738bdc9b5cd23e9ee34276080c00034f06ab62286530c6909445a2a8e4a72933ac304ea27108372048d9a30be20e9b3719d1050603411683f6d62a11106625f6eda2a88820a03935845605 0x88038e9cd4ec5841dbb750a0761c77a379760ee55a919111406ed301724e6a1b2ef4a18a84c0dd6d59bc0001076c45e6b9f1116bc320a6059cb57209ee4df25ac16ab5051b5928e6a298c3e8f2f086cc8e658872083f083b1deaec7848c81a08b41fb6b15083b3980024cd0710e4eb05aad4146d64a39a8a6673d100c140e797) (l 0x2302f8d9848d651f46c9a1f59a8d4b068f0c385e4910570e40a0203d4a9db484a0e17924415c3902854a8340a0f41878b9ed16bed980443acd51822084218280a2e29c943977382b262ff149400772bdbaf6ca070cb50316d6ca0aee7650bba1835c2d109881041b91041a236019f07071bc2e6ad40482bb4797842229b383d0 0x1776a097cc0148733720105eb2b35d57c9d55094462eed45058147c7171a5129a1d77c30cbaf1549e7b50c5a1b3612213c763c047fb8f795765ee082f8b3fec5408f758af0426884b105b011f6b28985d9044842385698246b2918374ad1673e40074c1a08c5e1abc759ee3274187653add453ee15c2e92f8af0241047098a0c 0x30586e83f578ceef70cb2f881543b2ec997871912753884c6cf2c4393c21dea52083f1d934181c95416540ff0000103865a9c9ab6f3ba8440ef10eba51655182208421828029e6f24a46400f7aac2083095a28bd68a0c76bb5ae547c51a9434e8a73ea864dac560309281932f0d764417c047d7c00b740e9b8d2886de3157c23 0x32950610462048b4b060a01a0038e7582622a82d28480985f11976115da9cc9d608ca130a80be84384923e1c74b5fb4eba50002e2c04f057c35efd67e590c44724f6873b10ef47ba81c32d48c9300bc000e4020bd6564625c95aaf10e41302cad720e4001402311264cb868f0ebe16af3baf7abc42b55049c444f8a77af0156a 0x88ad945422d8b3e7170b20ca62a02fad590875e28b6b0605e48c02bf3e94f073aca0908c2bc57282da886130bc17c465ed3000075c1da9d9f08531d9b4faae054250be9ca39285b5af14535c81721501ba88bf84be0282bb2cf835dab14c12f0e1b5fac5ee4120c60c3c34ec446175cc016cfea19b653ee3901a05c88e7d76a2 0x88824e29609acd6de513079aec83f5a95670a8c0421828282f5f0ed39dbfbe158410612f6bc50cd4ab9243902827ce768cedaaf884a39977eb902e42b1103ce845b9456164354c2fa54bebc546015fd4aaf167d0d0f53829f06bb57c2a899b3bfc4150dd239e1a3c34a11925155911503e82918b740015e29780f1bd1e3ca41 0xa76bcecbd7ea3dad2483390a1dab57ea015d92507692d4005646a362d7ca3d2d7ca0b0809bbf212807eb667300aa76cc464d0b574390ef4940725a4b574ce0467c86cb2d1f627105c95f28a6b5bd78a3c2bdca8050cfb310ed42d4214dc62af1584118822595c88e788ea9975bace885d57f0b5388037d00f84be22f80b5ba9a 0x88ad4f34a1861b2c605fc940ff54d84a003f2510c1eeaa68c584a71a78d08577c8578132c259e5346123564c15c9ad25d524884035173fc96bd520e634037a807e212ed59bc24be8317bfe2bc42bd5049eb95b056bc5073b61a8a630f8faa29a154366d6483390a106f582a115d9106b7b83e93e1b2c6e5b0147c5a4d44d206e) (l 0x36c757e150aaa46d31f1156c369ac9345cd20054d18b094435fc57f250e1448ed84a2f295d4fa082b0052e556a5911500001af43569788403522b53cc015932f4760ad440f71155281aeb0c7e4a11af917f82415df7e8e3414042b842d8d0584bf21284c0037684d2e4af54d0123e6f0421c162131197000b9a195ee5080d238 0xd0e9a1cf4675a1143e5c0b1c81698544aaa93a7cd2e48c386401039ada39b7c5aa88356c487a68f07ac4ae87aa32ad10a1dad0aa332dc6f22c758e42a2545210e0e5b05633f879d0f14645a114655b4dc4edb8841ae8510d440e907f1f81d150685ee8a7b80019d88a41ec1a11839420ee263c42f8ed98b0206a82878d0e3a1c 0x8b44921512ca887fe70c80e090388191ca1240d0192116b2949947238d44c78a59349b5453fd2a058c44b5a1d68b5a3143f5a2546a534c4cec5ee396087ed0efa1db44151017eb51a57039914021b7f35ae5428b2d510c6335728125422d8b3f8f21bdee41ef06758f81f2e045e014d39163a8733064c7141857c0284d03607b 0xa0120102655f40d18a2a22e7238d44c799cf66aa8661a20e423c219cbd6c9664088407ec40b8cd5ca04b5cbd5c0f1026b0d5580847080710424d060a0447c02077412016423c219c1a14e3ac962efa418832012db3555d7c9d51aa1d356bf76903ea7ace42c585eb28ef517fd28874161478d58fbe1fad16a69899d0b1c22431 0x293e182975c6f8f94628049d30fd406f020352d16ae1b849b27bf52c2ce85adb29443584118815806d834760be806bc010e470c04a9c39005f6c357592b0a29549d99a840baee5cbd4409883b95ff3b76e503b8c98f896a44282b19fc6a503f6db79f9e830740847001b100e129483d8081264cb868be90014e155fc6bea1a01 0x56eec5acd0017142bfe5d8ac5a3b8e2195b22497d8aae7d6a91e1581cbc8e24b40729ca0682491cdb212e3b862126110bb2bd4e52ab422118068191cae1f00e143ad18a1fab8dea10c87f4a4ca21163b7e18d2c583e8138ca5ca22b0afe94740243e019000b97d57d07448804861932848b94e2300d032386810d62476036dd8 0x7f4b7f1c40f8a263400f05b6774c9838a2a73ecee79bd72636bd3f2aac07f0c10def4544c1061776ce53b9610de037ee18b10b1c014dd1d42b8035ea414021ef4b32aba895c6a011f73250f5ba1dcae6cd56e841c5cf4d79650f5b990f0a71ba7e8b662d1ca41f28bcb2fa0b383c75e49480d9781340f3a5561e372376a88ea2 0xe5960076bc4640634b160fa24d1ca242fe4a39717fbf0830e9dd701588db1b7c3168c6905a4d69251c5470511944750fba07f9063061e1fb44d6d28a1ef4e2f9e8a9c8f9eaa8bc883d8b74fe16bc796bcb2d3c539ca0431819f8147851033b087347c2136f2d4505335087301db7f0bfd2803edd3de6e51c7335572bde29c7b5) (l 0x99504a0c10ee57fd434c9ed1500874a85084f807fb4555c01af107c30c5400350211bcd6e2aea955ee56b7108b3b11ba1535a804ad0fba4ceda2733f6feb80de31f447680679e6abd18b44b545293a4b9165801d04aeaf11a78744d05253e0570385e6a26a895bbc96b34d02fc1680e56e5487ad5124884b8849a00085de0ad7 0xf7a3c91bfb290a012450db000461168a906a430925f9a82d73862a6cae73bb600de177b8701a1f019946751a146dd811e077d68af94a5600ad1e0b4dbd1652114bcb080093a2f614f3f4d52ae9550f9a497abca40a904a2b77d655adfe80a6a18b7da520f93c100503e830688772bfe4d2a85b916fe4e0710812eb04c928687b 0x738638df54a1cb6617259de32b82b9000c87259ddf4f84b11c6825f6714aa819e6a15c5f80366c0b8de31f86c8f803ec7c1508bfef552397d03ee87cdfa0d7104360009080d20d47111ea9e769a87fd70daad3247a902a422863dec80ce41864da5d43f6a262211e89908000562d76525eaa6a1081e7ea2a55b08009eda90618 0x99fabd6001c81bba2176d65b516d5525d436787e394a308ea0ae00473680a5a94023819a38e1b35545407c00461169a92ca09f697dc538d09eb258819384823c2b1d52649015708c1691508a56c80a4090ef5b16015759cc9d52aa23044069341680c38c22b82b8060ce37e2632b40af8ef381264e8444168323832195c283e5 0xf56b7b5d6d85b594995a69440ea8652078c50788dd14d30a11f8800a47ee784722118052350090339881cee965055a010d94badaeb6aa930bf9f488c104ec7d10414163acd90e7310460827031f1040a3689a05111cc58232ce1a8473c504c450d06f029188876fb33539108cc58230c8fb386a193118052bf01a7d0d11c72cc 0x2fe8528a25ecd2388589a65d61a3443e882d149a2029e7e9019c0c395c3c880cd9715e99df35c8670232c252293f874d5c5f80366101a31f818342034850392e22560b0723bde311087b28fe408c212c077af86311703279fc4207bd0baa2e28c4b612dc8b3d4127be94e415cd086c2cd7c3de840f97219de398dfd1255a2a21 0x323dc0b5a5b5912ac145446410a024d25f6a25744053cc4ff1016cd16224002cdd30725d140c256fa5b454e4545885f015f1400214bad58049a6cb9a80bb6420b906256cd1cf50c3616650042f9a0015f0240293f2a5143a5ed2824d17824ac85418087d105a67bcf082f3846014afc0240293f20e9024d17824ac8541968050 0x35ca5d40fe81cd22159eaac2b23a382010447c837b9008672c581ab0e84181a7db140b103651ff13570efa14005111cb454ce7dab00378f2acc57516148201ab4ec8086c61a133ee1b4030d5f4ac54a002888e7d04c1d73ac1458596d072b3c5c34b496d15049ece557dc3321464f50aea2c2e98aaf5418093497da895d1014f))
(n (l 0x6e8a8a2928fea3ea8ecbe129dff24ca2a3ffca3e29a62b369e514d403501148438646a058e42c0f8270bc32121adab714186dc119b4f2d36a1900450154efd80f392cf8392dc8166920bcdacfaa77dc4cf806a00abe7722c451cda722685037a7162eadb2b0e1780f4a012c541183508a1c6b591d1c1008001bacc575161662 0xd406503dce2e9b896ee04a80ea1a0435841b8f0187e522946c1f570c4081303dd9940862b36df53876002581261414adc945a951290ab70296643aeb58464ba80486520d4845015408501947617aa74a84769a924a5c099f077b0c936c7ad06bdcd8b8708e51c547251cd403a3a7a00d6219265807c2ec0c993ab94be8550b2c 0x28c454e868d267f2b58a1c52c520038cbdd1d6b47a07c09152394765740077d6fafb0bf42c0410d73a0b0a3c9273a360e399a85defc4ae2f9a6c305f510fe03ce5f9f9355b92de8a00e70452490d2a052804908a4c4265ed323970adbeaf16199d6a8e3fd0a8d445680de781c4378c2a410e3a59a8540f18a0f12da99388fdb5 0xa20c1092e8645ea97035b81578124228918041f0343a3cb614346824e3e1fe252aa47db8a95a069f42f64a347dc2bcfa88de2faf4cb95a9c8281702dc2a491230083e2dc54ad034fa17b251a3f3d4782c26ecc07b4c888352cdeb64aefe9f3a483d0bc150cb163ab047a0d1e282394032fd4662ccfa14534333f62bd92f68b95 0xfca625c0b70a890d2fd5735502ad8b4f239113485a30a84f6a0c42821c494974230855ae41144796c2d96b952931b603ee05b85445ec201a8429c03f49b52354e414024970280424d7e85015a2a2ac505a9a667ab37ad92af9d241e85e32c346c10bf50efe19829a199fde50efbd8af64bda2958151608a16acf5622592b4905 0x6fcaa316e22b33c26521ee15b7d445ea065faad8b51a88ad5ab8bdc16d9e0f2b6f562880f260fee2f4ebd42d3c89a5ee39020cc58b8aee99f2c8c6707221184511e09287468a588834543f1f3262360a815c5730965af25eac97542234bac0f5a100d415bb702dc2b6fa890d12f64da8bea617f30541f8a7d40f5be45acc746c 0x670436030717dd340434067570726f826d05de9546cbbe81b1fc654a4cf890d28947f52094795a856a251554675e8e2ff34c7e5159457ec441fb62cfe0e4787d53212956246506618f0d86ed8f0b9a8f868f168e3809db696e05ca96d850b1b65adb6a41fcaa35ab66e217352f770adbea22f462528950751976652da5ca942c 0x351e54825165457e914a07fc261c6c0b68a74ba906a032c5ee59910ab5f8e770adbea11930a0921d48452280c17344da8446151a00417d4d00e266c8494789c4923c462d01ca0194c0f1d00917d4d0148f028266d702d3aa2ba801d0c87c02cf002e0093a811048eebd47c2e051250701794ea8aeae37a05830be85505def255) (l 0xb109107f3a802885b80e588952166c8d18456901f8c68c5668c3ea3ab500266217e22542378c65e4885d800288a42dc072c44a90b36468c22b44d901f8c68c566b8de1674997215ebcd456e9e60338d6a542c2522d5eb5eea8f83781a357365022f4865a6d4e5d821b233eae51856af5229424000b81434d88644a9bc5a85f2a 0x427340b5ab85d31188aba5839684a27fa60e466d605652b50140e5a9c0f780ef7e9702861d579115863d20fdd501941271ad7e7515bafe2e051f52a6a28bb8de1a35941e62ca806c2522d485584c865a6d6975117ba9906bd829d3b075a78bc430c44a8bea78ac2102666e827373b5a12d96a6115a35068dc6f03de03bee0568 0x950b1622a1aee5264aa4952d25504997809839d48b712883db81455e89ed059ba22810a052870da687da868d65018f459515568844d1848c441cfc78dd10111410cc432c78cd2c08a5565560469241000a020fd07c070db81456efceaac02ddbd04452a28ba12d2cb5b283abd7d04428c371cb42960432c30290c7574add0c4 0xed69503f4397981cd009dcaf02a102c83381ca418abde154c54850445807fa9940a5035486784398a855eac613b49825f04d6fac1e3b1aa813da7594696d4142d383206c077ec00ea160941e16b72b88f200158ea14e2d455d62c5dec578d605a8e4fd52d38af0850443807fea54ca27aae2520c085701c2313dba2a827bb8d4 0x3d06e7503de03bd0a128a36ed9da645162b72dba5383093f4b1d48638b15f6372dba538308ad006ba2f703de03bee7520fee5ed17e450354007550fd14e51d1c447899db44eb42ad82aa147a293473d296e65113a4fad3cb512db8a0077b35ed57b65163a5cf8c4105a41596382845b310fd018ad6543d478fdf92bf57e8515f 0xc815cbf005754281cab6abf871a0b57921f43c9e3c3d545050e175e2ea287c2ff433d005769e4b6243e189bdc888df525210dcea791c41dd0a9d6072824e2274166b5af5e0ca75cbd7aa0cc5d4f21a9c05aa6aa35102adba140e55abd0870b569c49480a391c714827b3784ceda27065a377451e8a4dd296e65163b55281aa33 0x852f82a23251c547653d02cf7175e59252be13162caa6b4a5546b60715ac116ce7a3175d6963753b2a26240026fa7418ba856fefab72e09467cdc702bada8862c74f2500d603035492714bb4c166ae6ad18464fa944a54a98cb65388502f61937d53820b6023c23170025a6d4727059bd82f64a09f75d52bb6292db68e002588 0x424801a8467c0321b08544f10096d62acc5c5041ee88667e0bf32f74bde281ca347bf69844feac6b30e920b2daad4496d8600ee12c386a28d1d6745a182dd68c02390455fd5a2abc41c540499a64ecaf98ccbe0b63ac770bdcaf76a8b0261bccc940206fd4384b10c020bf4260a25787a8124ada7c838281edc017ef5038a209) (l 0x5874d3ab66c3a28d2d442590554135c684d6c43d9637a70622a7d47278b9da2dd6a5401b5652d65c397a0017bab944ae866ec5308570546e9ca56a9441150494145611290796822a013bb51683d04c5c2b742bb59c826985afc6a163f18ae853081e2d350b11c482d49962a26e8ad7d249a12e808681de00fda2a982c2969c11 0x333bd5f01432010239ba8a5831d2cda308ccb53dd40361072252740538d73b451f3a65054ecb4b4f5bb56eb540ccb5a194c21061e0e2d645cfafe0bd92af5a3c03e6048902b1572f6eba7aaf024803a846820024f6af9b4c199deaf80a347864233a2cdd452ed3063abc2b47812824ae37885d165e2f716db57a896db0c01dc2 0x2eb225762d4c8676f4ab87a875f40141a0575ba5d8b5e0f29861f20cca7e2bf42f66bda29c49830014e264e0928c4e09c3977154206a01322f633b55c5d8a542ae5fc94e400532dd3872887b5c6a612219e043de25409bdba85f0c61a07840cae146e203e021496db5bea18c9e571c6f0d82a774f500eed5bad4ae59ed5f3698 0x59c089c66c13d4993f94311270103651fee2c017bb9593e2174aabcf653a0017bead462f473eef505562ff157ba8a9e575daa24342304a28d354007b0c01dc25876d171b58a898d3ab66c38c4d20a282ea41ddaa2d350a4e000da542826a0b2d8aa202c2b2d381516359908002b2d78110e01ffb3532841824a0c3f68a9979 0x26af3886f01bf70cd8b74571772a99b5c9ca01abaca1e5f2d586ea9c02606fc796d7728b871500a3ec797f4561071eee2d32ee557cd243893460029c5afcd8014d0cabde71a94007c375dbac7c3e8687d5ebb9a826dd00bebe45adddcb5e2e5520cca2d5fe6bf52f6abdb2a65f532e9d6bc02665023daaf6ca71e35990a71f62 0x6ae9534048fde5ba57c5d9084f3b7e07787b3250dab000af387cb098b9d6ee576bd4e4c8869a32250341772ba7ea5d5547c3ab067ee500cec76a2136f78034d21321f52ddca218c7c2851594360683abde00bd38f2b55019864e24d1800a70c6f420f9ca51e633a88a515c71bca85cab01fd14f0f360ea0a80a2376eb0a20dd0 0xa70397fbcc955ac0b101db538033a8e3ddcb582b08ee14324d097405b40ef8a84517812457bc0a6ddeb57a82aa00fb60ed9406b88399d2d01655280473f6520cce7bcddca66af789da4f520c02fa19f5ba5d2b0d3f3532076afcd7ec7d0ba548e00d34855d7b95461ff79210d4e0c0e577e20f03b6033a48f9b0bb966001bb42 0x517c99786434cd96eb15e2d7e680000a601d5eaaf3f20a0510d7265dcabb96e9c9185eee5e490634345176cb5787d04258f0fb2979bb95ba104b7043145409ada609184732d590be885780ed80ce923e8e780edfb0e1dd2aaa29c1a00008f3b452b01e12a20cc7943c59c0b17d8063f1acc2078b654e459c4c505883e5bec374) (l 0x1341a6c8505deddea010b1ee9555068000640a850e25772de5fb45611e1341688312c44d0974077cf8ee148a2f08f84da80415557bdb076ca035c01890d8bdc9271a1c9a2af7515bb543452a5459e8b4d84ddcb7167209a622bf4a858e5b092506ab222a07d382799c262ca5ceb772bb5aa80b3c33e81c75dcbb9e4858fc920c 0x7f00ee8b4d20c59edceb772bb5e40a6a14e0c4e66aae57bc471c84fb862b821b676fdc6f28d27a90647c2a00774443932f11163c3cbac7b6a14177a06749b5bbd41550b1c3621421b601feee5b8de52c4215d5f1764213cedf81ded96941541a026d55e703ba41dceb772bb59f4a0d44159645612a007752e556a11163c3cbae 0x1285602640bfc2af8a55a84659299ea7da81df718bc52ddebf4281770860945041175a79059417506541a5281511bac6156c0f2b5823d05b3a282594108866281cba5071ba002dbf8a8a3e0378a87cc43d8d7b452a96e4528143204653afcea2e74a2512be7e5d68bda99ca58afcca0c2aa8800962320572fc015d5ea0aa8e8f 0x924e1ff673103a1906d41d53cde02b6058256c92568079ac437c2f1331299ea87499950fda27b414e814ac17f651eb9cc406de8a5aa834a0e2b60ee556241b002066337c20b56d513bb5aa888d36bbcd4b450fda0da832a17ac339c5531256805801f40501209cdbc5443ab94685ac94675bc14b3505d49224262dd05e690340 0x3bcfa5517a2885d0482ca653bc56c01b00004c980d1b8df7a28cdb0c8127494d89fdbcd6b75323c4568f59b5deaa5b2880dbcb8bfcbe10334c00001b3584640320446a51ad6f45bcd44fe96ca0d1d5131853f0e50c856ab0d64a2926a352c6ab7a293aaf3534d5a3079b01cd5c5ef5ba889d27b640f4b8f19b6117443101a0d2 0xe29f83cee9d9126a20ece504498340eaa2177575c1d40f584268b1d7ad568ad82b55079a498b6d8d55327f0947ace9d93aaf55bcd4d350eb6233da3a0c1d6c073579e2800bc98c861af0c03c98d05f55f49d901ab38649a828e0900834030cf39a20fad14b0039d13fb79a9275bad6aae2bd62a1a3f95fdd466d90e3221ea118 0x5d4ac6f65143b5ca88cd36b105a0100dd32717ba3d77badeaa58a82673107a2907d41d52315995511a547e042e92aa3b2deaa220c7e3e64c4ad55c5713ba353ec6b0bae281eb0b2d18bad8012e944a49deca20b41c500fcc83884ce4886b5ef5445e9b5deca20741c54cbc1eecd5886f452c14020f282cbca28c1d3a959ff2bd 0x1b093ae5401425ec12ea9db283d622334dac416bdc8871910fbd9411ea9bb33fc0a566b080d26a554087d0001b0264c068dc6f0c81910da2076b95119a6d620b4517143a01717c136a501e5408501d40006cd6106401966afcc3af9c98140bc6670338c0c3c16fe10a0fabf12b065f048641b016007da49d6eaaffd66a21b491) (l 0x4ff50db0088de495d34dab8be0f3400703deb8500efaa8d6417dd6246d5371276aa383dd07d41210ae85f7ea0d6c83ea80facab881d9b7f06c5101e4c1dc44f082f3846014afc051d048f99cbfa13104499715add6b95119a6d658093143b5b28877143e1932020b4022d34d2260faca8b3d6c1a02874b821c00a5465c00016a 0x9642e83a8824b412d8f2a01bb942c049d36a170259886f15fb5bad6aa48a930a4d292ea37a8c2dbdd4873844182e7cc141b5aa8d4dcdf0bada888d16ba49b60be56f7500fcb356c17ba8b5d35d7e60eea439c6162a0ce5fdacc41126c2d47952b96f857ad685888d3cf62c19eab6020a6059c93d6d6f95bdd451e9aeb7d61034 0x3f0142208626b22ff035a1a044b84369ace412871d112e7200520001c30c705add471546fc58ed72a55a82ad24d49a527149951cd464e88bd18fa11619085420504df58440339868cc889d201088d6c0037c0ca8676135b58e2df0b0d6219902a56a2028c6570a599d126a0f2924f100aa165828d3d0623d53953cfea30e9ade 0x44101ad03ae114e1e567d407dce4a00eea18228c14097d883310ef032b164e227c6721c562ff7b00009a2000d18f2954ce54296ebea3137504c9613b447da35e323cfa80f18a0f034e275508443ac04ecf4387e0484292000d05507e784035a327ddc1136823eb857650280a5a13b42568a5ebea2df46268e2ae37830d1144c4 0x31b94556010d023b446eec2a2a37605cf14fb4117a1abf9452137452f215175a21091423503ee1ed403b9ec2eab50400356c5af2adc88799bff5bd6acbfca29559413eb098e0b140ed96f75ee5462f00098a0a9a1436fd5d7d73b53ed045e40a2e74521128642355b1678862f206e70db94e50920b6d08b04842b431c946b3c3 0x87d99ef111e197654a8fc84ca55ee96fb533beeb50e162117bd5d61b12858d0a9b80aec6a2f743c6e94a2af42751c9403d2e21bfe37f20efa7a4c3279e8f143e226cedbec4b8028aadbb843ddfba935182bb1a9042653d160a0efad6b78179ca39d6d4eb5118b7a03ce4b3d6e597a940418b628a8baaf997ba8f8a52ab0c2294 0x2958bdf665c1145769c4ac9615f447da35e303482610a95c671a1b2228bed0b14b757510b7752c2255dca0f3414786bfe2e00a26f4ba50a5446f74131c8097f2d60a0e741e6ea6a070140f40c5a53292ca4ba8ec0a5419f09faa210d5b0caad86be4ca8a1d2f5467e9642b511802ec7a6cc33c65c293b2afa528d50845562e6c 0xf5436a7ec8bf25545a060dd354436ecea190a7a2962bb4a24cfeccb8228c0d20854a333806d0094ce5a6ab52a7aad7e29ea7118834448a348216c7a8d7f2c646806b0f4fb460fe856eab4e996416b827955f6b7d2950a210004aa86c0bba16f76752499fe0ca83aaca06a0a472f5a06004ac225da12ecea2cf573da9469e944) (l 0xa21f4b2e378d1d001c3e68d4d183a11601289a42a5267e45517fa16ab45ba8805efaab7aae9aa1ef40380a89cd08cbb52f946a172a7acc0a2fe52cd0fc04d82b7dadf4a2af6a2ca0d20d43d5e421013f14cb7d2ae0a3f08278b359e233bc87f845f70fc20fcf0808f414f280317d82a01f405685bd0afbb528d3d01bc226eecf 0xb840f3391d9b24f7460835215486196ad0c5612bd841802f403e808d013a39209ac16b681ff0a43130d06c57bc82cebdf82bb42ecca34b76b5049fba5d0d76959f90b4dd39457e9650efd9d4e350c808d21ee765205dfca53af9ea04fca8ed02c73d8eaf68b43dc965d9d5d44d17eb2a05e9cb7b28465e28cde153452fd450c3 0xba347402690ad4b2e339e4bb12e6ca2322a11406956c44118e86a5901bd7545f23d7e103cce432edd94766dec011b217d065fca2b368c12bb4cbdc65f6a01ab281a8e2173d3967e5b42ecebb5a8afd169a0d34bf52b96131f9ebf945bea05cfa8451845389a1ebb19cf942954034e72851a90463b42ed6a07b81d7145b0f7cf5 0x540ff43f579291287346522206311f57507ba7901ba5c285ca092fd46a594a5d2828d9d7055183a28f42b5199c835210620fe3d8e5b11400d1942b9428d44298f618835d657e60c4c3467fe8680f7339007d011ba1af9867200d46a034d003c93dd1821563af42c82c0023584ed0cda49cfcb675c1545a69c6a17342c68c1d12 0xb14422ca10b7ca5291552d91bd081efe500df4aed62ab4c35039d529d4b85a89bd0c55421a2864b1d230548043ff72351097aa01135a62aa885d009a2aa74aa64335f6d46e350119a3d69101fa5e19415ebec2b1c0e267413e2e441c011e88961c5cd47bc43391177d2801d2fd47603ed039c3a92c44942e50c16f856e10e49d 0x10578eb0bc0b6d0ceaca32b499f7613aeaec5bad4b75cd909962be32e0eb0d05a6acad4383db94326860d049f6f5c3545be8bcd1e9ef29786a02118ae8c054133114c7545d466f1cc9aa367463e8c9d13baa90b1c4e68abd0b3a19a864a1aaba2858da088ae4c70af5dd0872b95bdd4114f907a2c7ee2fbaa61297ca66a98ca3 0x9ca75aa2ebd5ad5c808fc315dac1807370dc115662d015b0682ad4960ecdb81d2131156a1a0205033e161440c2c8b51310682ad4887b534bf394042978401fb16f95eba98b4018193430699fe10f40e184b99288b40e96a680e5a4a6906a03cd0181934306a4400f24c8858e45f200e9834118806f9e57b87b045afa4ad97e1d 0x1017ea843d269d12c52f101c6601007ea02de0f3cca444a1b97c2aa49af2112aaa1ef9103188faea91070f41d97ea843d659d8e07133a0838b9a8f14bc42580e3300281007ea02de0f3cca444a1b97c2aa49af2112aaa1efcc28ae49728f4f757de504c765faa10f622d2234799c20c6203b4037fa826fb55107500e188a63a9) (l 0xfb5648f699b3fbc5497527162248cd315428f6786e5f8a056efe5263c486b4eb0051c1408ac95e2bc9a8881e5c8838a4bc04c8ca30ab5f8847510349387b2d296d1602f7de5f7d7e150097fae04a1198aa642895dd61466ff75612e944603d459060158a643450cd40b78b847ea0504b0ba528a594508957c2bc42580e330028 0x6895d13dc1aedc8214e0f0616023498dafefe9a80cf3d83a360e3aa7f53af84b72164567a87838bf5d5f3e9a81ff08af2369ec057d207bb82832f67ad47d75eb007fcb502beee0a5a296fe5a2ee0b83a915aa0f83a968a412659ed05f715428cfb50e0c28688dd5adc486804c3570e5171b78af26ab24672042f5e00a191c101 0xa5aa1f657b7ae58a912f80a0980ad147becafb4a2aa1cec8503f6149e6cfeac564acaf2b47b7c4929edb351f7b2a31fe02986b31558b88859b918a18a7bd784b7b2ac59113362e0235fc48c3b0c03ee87114387f3610bb7acb585bdccf10579f085f2976f5195065b07c7331febaae46e9caa18bc9150407b5d67a9e0e327465 0xc14b252d17085868d409cde1498678ebe9a8fc7650cbb5abfc4520b3af62e6c447887d99ef0e165ad45834860de0c2cddd8bc7030db72c63d960a592e0ea39dcd6f806dd9d486ff297705dbd7745223605de5ac2e68dbd11daa154dd885168a1e96a1aed03aa755389b978bdeec575d01fb3b0888b9b3fbb556b503add91ee34 0x2c68da267acb882872ac9a7974d50e1583092ec80f2b28a024137b232886a424b715dc964f5c3544ff44c105aaa572812d5086eab9c115ba5f02f0f9207a32776f510fef01586710868f17e3af2a905f3dce21bc8ace2dfa6a317835db417da5011a082f43d875d01fb3b0888b9b3fbb556b503add94a5e78808f17b6b02dcb2 0x92b24817cdd4aa41849d558b8741a11802e7018bb1d48dfd061b72d256499ee17a964b5138b4082d5525142e5a0a452b651acfa110ab5b80ce714b3506b86b9517f85087a01c4d44370872b181a60448246e0a6529d4a8530d4ca5c454433055b21c2858b41594822bcaa0905c41438568874a47aee6a40fd97aad1103b1028a 0xb2b2e28ad954fc02190a4124bde21daa23e1d62b74721f2878b77009f8b753dd6c3567d4078c50781a706ef2108875809da7de3f02401fbab561ab160b754296a6d678681f80d344c4327b85e18f444da08f7b097a817d031a06f421e8a5d7487aab7a8b42b01829e0a607aa4eb87403a868150062864994f9d5889a2301bfb6 0x5a4996447db17da1b1fcad01ff0d372f00cb6c7540de914bef2fbeac82daebb0280ce79508f473d6b724c476f68c755905b5d4621e11153e21a8073dbc2ef2a073c88a09567c539217a28344f76416883ac168a180cf5b8a06756bf2f0b52d8530bf89442cb5522266c5fdb5bd03710604e73d86a02635d28d64cf90585fd13b) (l 0x2ac25a680800e691cbf12fc8ac82db0b7b01344ea4576d53c28b400720ce72a817226418b494b552d148c58983196b6181e0c2c42c231552cce44a46d9092ab1b03785259178ac202e57035e228610db11e62aa5bb9459c8224614c4c949eda958835226716183df562b6e5c15d858d1cf53019cf2b840f7040f522a166a4353 0x4949828d4b1d208419c32ca130506900c84d7c2ab02b61406443e22cc837eb497e71c5b8aa8a6d14ba4a2970b612852a32aa2162a30b8a1e5202ca22bcaa0197f8556056c280c1166d692fcec56be2939b411af2e2aa48ba68a435c98a4cb0d2e04030f805b4096c0aa93b20a2d1431953d48c2ca451a84a2e45ec588b3315ff 0x39f60df40ce96ab6e2fb6bf12d6713266527118084a41eff110f357e1a0f7dbde1f2852e923e7bdc4a2819f0b0a201a17353e51ef31859127450edb2232e144c4852d656a60a006025bb516d8508ba57296aa5a2918a4728dfd32d46541134696aa8de14295b15510e407bbc5c2aa7bd4c06260a35019f30b62b0f3a449c0675 0x62f0fdc3ac06463993268995d615c20277872a261a2a45d4d60c3b6a9e6f4a4d1b28e7845d2d148a5231453681fe4a2fb6a04ef0e5d607161a29e41808ba5aa968a45281bdd610809955c9bca81efa9ac38a2029b62872f185ae1aa2ff4c2720716e2abbc2939ba0c326a2280e7a8804c9f15a61228d44d179f4aa13146f2d85 0x3eb1bfa5232f484a75841ac5f3dc1ffe5024619caa1484c5aca58d00cb614332394138aab90d6822ac190a952ad4c6508ccd582b19fc66f86b0512b2da8b6ba845dfe94ae52d54b4522948c5089260cf88624375352246037bac210132ab91c2f22163917c803a60d046201bdb2fc39e57b8578eb069e8a6d5aff79503a60d04 0xc1db4d40206775a5bca8d408ba007e18bbcab2808ba011f86b6dadf6b1c7e1f071f03143fbcab865a2828e53a8e2ddf1488d8177de17155c5145a18cbafa872dde942c684fd0cfa2a29652814c9c94de68066e8aba976d3fe24c98f44318f5fb00aeb655cf1506d629d681f3c2e2203cdc712a080c6508ccd53417b15ebd7145 0xd496340d28a7e1092064a32b4a03d8035a172d35033a1fab85f267f8a4d031a7c5dc20a43ac239b0030083f112b6c0835434a99350267c142e0b0e58b01a351173e26417c9bdb865aa972be104c5e1924d4cf8780262ca47b7165d4b123a21878a493e2ab8baae7cea9f0b140b5540d6be5c21ea87ea15b927a0104aafd05008 0x63d88aa7f9eacea9f227fb6c22569a97106c9962b87219a014fc20988920f3d9d53e464f173a798988aa170a07f978ba9847d353086aa337792f185c69573e80590c82442510145a078868d432b5b9181a8d42716df5f795783d8e2030f7d2504cea802b9f4028845e3090cec2a3b6c4c7804288c7d185b8c2924121f2844024))
(n (l 0x101579c6a658a19f66a4447c7c8c18a03fecad4207bd13aa4f29f1f6c420d5887047132100a201f1b14805111c8411480fee23869a118663c46b9d4d1a41a80078604e151b734029c8c89915060e88c1a9efab0cb6154c40a08e18496b0f0c30821736ac0e62d2028e7860d8807cc1e0c402880003e08a4ea9145e0af7ca4008 0xb44ea93cbb10830e2ac2640c08db91c4e14d00a6a6261807cdefadb0a81260941405cdd881835418496b0f0c308356073169016e7c485239115a9f0456704ea9145e01ff450ebe55ef201004baf82c87e8d6d9182322a11411908234d41289311a271778b4b610d170516035ea22fc9ae4346862dc454d20c1d3e4e6b7f04584 0x45a9aa8c9b054d040ca2c650e377a2c7565572ac10e926a7cbc5bbfccbf3adec033b6eaf46ac5280c46b0c9a3177195e8020346546164962b9993ae9040a2d0450202eb10bbd163ab2aa0874935f997e75bd96eaf46a030326a72bc1635f4a9d893e31771954ce0227b80553f08e36a33b44220a8cce6110d6333523e566aff2 0xa2137140ff34882a202932e119a4a6aaa4ab0d20c0fc075a2625abc34b8b952cd6788cef21fe117dc31f80eb414f1aba3175a3ac2966b2c50d3125c5551288fae7d0034e8040f72809aa88cd5d4d0a1a5dcd614b35892e2aa7ccd047b283488e0256f4000869d175a0078e7dc69492616eba19563090460ea6646cec5568bad1 0x216d628b10828347368e7d068d815df240a1d954a451cc60afe010e6386d10443d02cb80e054a042e583c5adc736d60625022d03be6410e652498a952a28b406096b49c0d1bd1a885d107a1eb552fbc14a352b94af53214032c14c95f594426e286cb87a833fa172039b42c9bc3580259886f0c8672996a572966a5e28e4d19d 0xd6c9c0d1bc729b824148300580125482a5021b6f129f96148a180654270ac191f80a952a70228b1088a07368e7dccd7eb5fb941a49c5099abb2a831b0d7cdc580860eb5b8280f5b87ab2ce88a9028705652860ac5158c0160049520a94086dbcc8730c7a31c745007f4588b5f0d5b2146e0282b904c0f5a8cbe02a54aa62a70 0x6a1b768368f50424f71c53e94022128dc21fb99afd8aa1d9144ae89dd74151a5979ad2940b385c5172288a863d07cf0cbe083b45025bc72868d0c865a99abf62a5081244b0a450fd5601b8f90dc068de394261ca8be666a08b428e8f4cf0a20cb50382c0a4509fbcb04e1ada410625548a40c822a57f61e8451a52811d1b8080 0x866d3057145748068668c047ab56117a995ca3a74376ecca1e75375c716830abaa9b8ccd97571b504bf145d18b5603037eea6d70020dea31b495da65eca1c404cdc6d400f20961c3e6e603cf2d18c7dc754fb504ca442588886a14097d883310ef032b164e227c6722494e40682806b01dea20864f28d4ba5388acdd954636e3) (l 0xe54632e82bed2eeca13c0aefeb7a1e055b2d4584cc053094c551d7b8ea9063fa2dfd73a8b0083235df41c37ed584ba51180e81067d865141a2975a3c794fc508c64435111662efa7817d8a60a86ed0d9b0978b28133680a265288c07a8b86903dd0e963305dad55d443200470941808ab1adfa99742556df5631406358f59905 0x1ae83c814fe5000d188653411194e430894898a001610f9f9465b856a27c8bf32fd8b2d20c1a44bc8d792a92556c0d3ac3a8dbde057a00e8d44b4630b4606e3aa7ea8640222ac844759cfc8a7cec8306d6f00ac309c510fe03ce5f9fd055bd444d0556e4490362e0b185dfd5067caab57a3317518fab7221e66fff7755bd7f29 0x59c8189c02490003d6ae353214b3fb94716f05a05fae44336aa1ce55bf8bdc43ed6689c521beaf1082a550bf5187e523086ab3905034152284909a00c001612a25c6bf32fdca44bd92aad84d7b5c0093124be13f1bba32f71f520b2266551ca15d0b01b6c738641249a0ca0a35d06d1e42a7fa8a69223288eb57aa9c24d064e5 0x8d1d199b912a00a319cd44475121406fac2038a5534150b80035b5511ca5bab71ae40a60297ea4ba932a21b5c3880e280df154d056c2316b3805c001adaa896fadbab71ae40a60297ea4ba932a21f4ea0019050d9612cc504fbf6adc6a000b361871f98202e5e9e6599a9542801d635340d510541c51a86b09513e65c8161c35 0xecca5217ebc90763071b163a4d2fdcb982820d21764f16e45001c8a280a62870c33632817e601f32268aa400af107630783655c40d1547f389216609ea5471e944ba16036d8e710abdf312e40a83003b62b5c59fc02670388c5a729a2adc0a60a980b0d7312e40a2120b2266551c9341801249e445251ae8368d11f5cc221950 0xa312144958bdf6d50a5a01c8550151caa44b5acd04453a7d5a2a88a33945d11343014e419cfc2a8d5d5b11405d54a461f03ae28140fba86012b00773400d04163fa795634b8c2e32a632889f4478553390a439e8b2d4f14b350fda16f4126c5fef62265c4ba8204ba0a341368458cdb1ddbb5a899dc8578650e5a0013c50d82a 0x1b0020cdd12544ff1d3b8ea87bf708bc4abc080679704efac8d4cf5fc9612e944603875d62d4556b461b0020cdd125412711d10ab24888a19a97058eab2871013f7855e117875226ed0918d13dc8a0004b15cab33089bb4271a231b230464542281c2ae06503517309fbc2a8a44ff0a3a3a7412f40f23500833743aeb16a2ab5 0x530925dbf7cfe0e2f2a01348cad0493fe2cb80c18f0412096dec6e45211267cc7515544222fde0a2b2846a200455546bd4865c2732d41251a804639428a4a190c3c122104e4ca010c858e70289ca01048fed00eb0b181f47118d358216cf2a5c1634a7d0c170ce5732e32a10ab28349c32f0ab91a99eb51679875d62d4556b46) (l 0xcaa0946fdb97189a42239ba6453bed46352c1502997a95e09577d3201017eb0a85521639b2e9114aa49070c99ea3634122900f1c863718a848072d9442113594e229168090093430fc4cef18a84807108444f7141c51548fa4f2c929e470ea0468f17d4a2cca20a448172b9512290f5d60204e5718914e085ce8906ee5169430 0x1625f066548abc2c96a9a272b98442b27b8ced961904968e7900ad6e8cf9ffe52005d8d21904c5beb1a448cca116afc002c51173c88556185a240b8050df885d68f34d004221813202a9582c55227878 0 0 0 0 0 0) z z z z z)
z
z
z
z
z)
open T8 in private def allData : T8 := n ad0 ad1 z z z z z z
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c0_ok : checkRange allData 28 0 (BR.at allData 0 0) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c1_ok : checkRange allData 14 28 (BR.at allData 11 545) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c2_ok : checkRange allData 64 42 (BR.at allData 24 1021) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c3_ok : checkRange allData 64 106 (BR.at allData 29 780) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c4_ok : checkRange allData 64 170 (BR.at allData 30 766) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c5_ok : checkRange allData 64 234 (BR.at allData 31 674) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c6_ok : checkRange allData 64 298 (BR.at allData 32 632) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c7_ok : checkRange allData 64 362 (BR.at allData 33 597) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c8_ok : checkRange allData 64 426 (BR.at allData 34 599) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c9_ok : checkRange allData 64 490 (BR.at allData 35 665) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c10_ok : checkRange allData 64 554 (BR.at allData 36 612) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c11_ok : checkRange allData 21 618 (BR.at allData 37 585) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c12_ok : checkRange allData 15 639 (BR.at allData 51 342) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c13_ok : checkRange allData 14 654 (BR.at allData 64 394) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c14_ok : checkRange allData 21 668 (BR.at allData 72 347) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c15_ok : checkRange allData 26 689 (BR.at allData 86 542) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c16_ok : checkRange allData 17 715 (BR.at allData 100 213) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c17_ok : checkRange allData 17 732 (BR.at allData 113 341) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c18_ok : checkRange allData 12 749 (BR.at allData 126 480) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c19_ok : checkRange allData 42 761 (BR.at allData 140 919) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c20_ok : checkRange allData 19 803 (BR.at allData 155 356) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c21_ok : checkRange allData 14 822 (BR.at allData 168 12) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c22_ok : checkRange allData 16 836 (BR.at allData 182 871) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c23_ok : checkRange allData 16 852 (BR.at allData 192 485) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c24_ok : checkRange allData 15 868 (BR.at allData 207 128) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c25_ok : checkRange allData 7 883 (BR.at allData 217 326) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c26_ok : checkRange allData 13 890 (BR.at allData 230 194) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c27_ok : checkRange allData 15 903 (BR.at allData 242 648) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c28_ok : checkRange allData 16 918 (BR.at allData 254 1011) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c29_ok : checkRange allData 10 934 (BR.at allData 266 906) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c30_ok : checkRange allData 15 944 (BR.at allData 280 251) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c31_ok : checkRange allData 17 959 (BR.at allData 294 696) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c32_ok : checkRange allData 10 976 (BR.at allData 307 992) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c33_ok : checkRange allData 11 986 (BR.at allData 318 227) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c34_ok : checkRange allData 15 997 (BR.at allData 331 731) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c35_ok : checkRange allData 13 1012 (BR.at allData 345 506) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c36_ok : checkRange allData 15 1025 (BR.at allData 358 40) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c37_ok : checkRange allData 8 1040 (BR.at allData 367 433) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c38_ok : checkRange allData 4 1048 (BR.at allData 381 901) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c39_ok : checkRange allData 13 1052 (BR.at allData 392 874) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c40_ok : checkRange allData 8 1065 (BR.at allData 407 584) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c41_ok : checkRange allData 16 1073 (BR.at allData 420 554) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c42_ok : checkRange allData 18 1089 (BR.at allData 435 227) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c43_ok : checkRange allData 64 1107 (BR.at allData 449 712) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c44_ok : checkRange allData 31 1171 (BR.at allData 464 309) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c45_ok : checkRange allData 12 1202 (BR.at allData 478 367) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c46_ok : checkRange allData 18 1214 (BR.at allData 492 499) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c47_ok : checkRange allData 13 1232 (BR.at allData 503 744) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c48_ok : checkRange allData 7 1245 (BR.at allData 513 128) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c49_ok : checkRange allData 21 1252 (BR.at allData 528 118) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c50_ok : checkRange allData 20 1273 (BR.at allData 542 159) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c51_ok : checkRange allData 24 1293 (BR.at allData 556 77) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c52_ok : checkRange allData 12 1317 (BR.at allData 570 187) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c53_ok : checkRange allData 12 1329 (BR.at allData 577 921) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c54_ok : checkRange allData 10 1341 (BR.at allData 592 904) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c55_ok : checkRange allData 22 1351 (BR.at allData 606 740) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c56_ok : checkRange allData 9 1373 (BR.at allData 621 263) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c57_ok : checkRange allData 5 1382 (BR.at allData 630 821) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c58_ok : checkRange allData 33 1387 (BR.at allData 642 49) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c59_ok : checkRange allData 3 1420 (BR.at allData 656 935) = true := by decide +kernel

private theorem core_false {g : Table} (hp : Packet g) (hm : NoMono5 g)
    (hm6 : NoMono6 g) (hj44 : NoJoined44 g) (hj53 : NoJoined53 g)
    (ha : Anchors g) : False := by
  have step := fun k ci wi bit h ok => checkRange_sound hp hm hm6 hj44 hj53 ha allData k ci (BR.at allData wi bit) h ok
  have h : ∀ j < 0, Holds (val g) (unpackClause (multiLits.get 9 j)) := fun _ hj => by omega
  have h := step 28 0 0 0 h c0_ok
  have h := step 14 28 11 545 h c1_ok
  have h := step 64 42 24 1021 h c2_ok
  have h := step 64 106 29 780 h c3_ok
  have h := step 64 170 30 766 h c4_ok
  have h := step 64 234 31 674 h c5_ok
  have h := step 64 298 32 632 h c6_ok
  have h := step 64 362 33 597 h c7_ok
  have h := step 64 426 34 599 h c8_ok
  have h := step 64 490 35 665 h c9_ok
  have h := step 64 554 36 612 h c10_ok
  have h := step 21 618 37 585 h c11_ok
  have h := step 15 639 51 342 h c12_ok
  have h := step 14 654 64 394 h c13_ok
  have h := step 21 668 72 347 h c14_ok
  have h := step 26 689 86 542 h c15_ok
  have h := step 17 715 100 213 h c16_ok
  have h := step 17 732 113 341 h c17_ok
  have h := step 12 749 126 480 h c18_ok
  have h := step 42 761 140 919 h c19_ok
  have h := step 19 803 155 356 h c20_ok
  have h := step 14 822 168 12 h c21_ok
  have h := step 16 836 182 871 h c22_ok
  have h := step 16 852 192 485 h c23_ok
  have h := step 15 868 207 128 h c24_ok
  have h := step 7 883 217 326 h c25_ok
  have h := step 13 890 230 194 h c26_ok
  have h := step 15 903 242 648 h c27_ok
  have h := step 16 918 254 1011 h c28_ok
  have h := step 10 934 266 906 h c29_ok
  have h := step 15 944 280 251 h c30_ok
  have h := step 17 959 294 696 h c31_ok
  have h := step 10 976 307 992 h c32_ok
  have h := step 11 986 318 227 h c33_ok
  have h := step 15 997 331 731 h c34_ok
  have h := step 13 1012 345 506 h c35_ok
  have h := step 15 1025 358 40 h c36_ok
  have h := step 8 1040 367 433 h c37_ok
  have h := step 4 1048 381 901 h c38_ok
  have h := step 13 1052 392 874 h c39_ok
  have h := step 8 1065 407 584 h c40_ok
  have h := step 16 1073 420 554 h c41_ok
  have h := step 18 1089 435 227 h c42_ok
  have h := step 64 1107 449 712 h c43_ok
  have h := step 31 1171 464 309 h c44_ok
  have h := step 12 1202 478 367 h c45_ok
  have h := step 18 1214 492 499 h c46_ok
  have h := step 13 1232 503 744 h c47_ok
  have h := step 7 1245 513 128 h c48_ok
  have h := step 21 1252 528 118 h c49_ok
  have h := step 20 1273 542 159 h c50_ok
  have h := step 24 1293 556 77 h c51_ok
  have h := step 12 1317 570 187 h c52_ok
  have h := step 12 1329 577 921 h c53_ok
  have h := step 10 1341 592 904 h c54_ok
  have h := step 22 1351 606 740 h c55_ok
  have h := step 9 1373 621 263 h c56_ok
  have h := step 5 1382 630 821 h c57_ok
  have h := step 33 1387 642 49 h c58_ok
  have h := step 3 1420 656 935 h c59_ok
  have hlast := h 1422 (by omega)
  have hzero : multiLits.get 9 1422 = 0 := by decide +kernel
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

end OMA.E107H1R1H3R1H2R1H2

open OMA.E107H1R1H3R1H2R1H2 in
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
  classical
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H1_R1_H3_R1_H2_R1.H2]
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

